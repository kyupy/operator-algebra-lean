import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The norm distance bound for two vector states

For arbitrary complex inner product spaces and arbitrary bounded complex-linear operators.
Mathlib's inner product is linear in the second variable, so the evaluation is
`⟪x, T x⟫_ℂ` (or `⟨T x, x⟩` in the first-variable-linear convention).
-/

namespace VectorStateDistance

open scoped InnerProductSpace
open ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The vector functional; when `‖x‖ = 1` this is a vector state. -/
noncomputable def vectorFunctional (x : H) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x)

@[simp] theorem vectorFunctional_apply (x : H) (T : H →L[ℂ] H) :
    vectorFunctional x T = ⟪x, T x⟫_ℂ := rfl

private lemma phase_exists (z : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · subst z
    exact ⟨1, by simp, by simp⟩
  · refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ h⟩
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]

private lemma functional_phase (x : H) {u : ℂ} (hu : ‖u‖ = 1) :
    vectorFunctional (u • x) = vectorFunctional x := by
  ext T
  simp only [vectorFunctional_apply, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
  simp [RCLike.mul_conj, hu]

private lemma mixed_le (T : H →L[ℂ] H) (u v : H) :
    ‖⟪u, T v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ * ‖T‖ :=
  calc
    _ ≤ ‖u‖ * ‖T v‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg u)
    _ = _ := by ring

/-- Basic two-term polarization bound; no normalization or angle hypothesis is needed. -/
theorem norm_vectorFunctional_sub_le_product (x y : H) :
    ‖vectorFunctional x - vectorFunctional y‖ ≤ ‖x + y‖ * ‖x - y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro T
  change ‖⟪x, T x⟫_ℂ - ⟪y, T y⟫_ℂ‖ ≤ _
  have he : (2 : ℂ) * (⟪x, T x⟫_ℂ - ⟪y, T y⟫_ℂ) =
      ⟪x+y,T (x-y)⟫_ℂ + ⟪x-y,T (x+y)⟫_ℂ := by
    simp only [map_sub, map_add, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring
  have h := norm_add_le (⟪x+y,T (x-y)⟫_ℂ) (⟪x-y,T (x+y)⟫_ℂ)
  rw [← he, norm_mul, Complex.norm_ofNat] at h
  linarith [mixed_le T (x+y) (x-y), mixed_le T (x-y) (x+y)]

/-- Uniform vector-state distance estimate in the operator dual norm. -/
theorem norm_vectorFunctional_sub_le (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖vectorFunctional x - vectorFunctional y‖ ≤ 2 * Real.sqrt (1 - ‖⟪x,y⟫_ℂ‖ ^ 2) := by
  obtain ⟨u, hu, huz⟩ := phase_exists (⟪x,y⟫_ℂ)
  let v := u • y
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hu, hy]
  have hvf : vectorFunctional v = vectorFunctional y := functional_phase y hu
  have hri : RCLike.re (⟪x,v⟫_ℂ) = ‖⟪x,y⟫_ℂ‖ := by
    change Complex.re (⟪x,u • y⟫_ℂ) = _
    rw [inner_smul_right, huz, Complex.ofReal_re]
  have hA := norm_add_sq (𝕜 := ℂ) x v
  have hB := norm_sub_sq (𝕜 := ℂ) x v
  rw [hx, hv, hri] at hA hB
  have hw : ‖⟪x,y⟫_ℂ‖ ≤ 1 := by simpa [hx, hy] using (norm_inner_le_norm (𝕜 := ℂ) x y)
  have hn : 0 ≤ 1 - ‖⟪x,y⟫_ℂ‖^2 := by nlinarith [norm_nonneg (⟪x,y⟫_ℂ)]
  have hs : (‖x+v‖ * ‖x-v‖)^2 = (2 * Real.sqrt (1 - ‖⟪x,y⟫_ℂ‖^2))^2 := by
    rw [mul_pow, hA, hB, mul_pow, Real.sq_sqrt hn]
    ring
  rw [← hvf]
  refine (norm_vectorFunctional_sub_le_product x v).trans ?_
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hs.le


/-- Precomposition with a contraction preserves the bound. In particular this applies to
the bounded-linear operator underlying a contractive representation. -/
theorem norm_vectorFunctional_comp_sub_le {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] (ρ : A →L[ℂ] (H →L[ℂ] H)) (hρ : ‖ρ‖ ≤ 1)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖(vectorFunctional x).comp ρ - (vectorFunctional y).comp ρ‖ ≤
      2 * Real.sqrt (1 - ‖⟪x,y⟫_ℂ‖^2) := by
  rw [← ContinuousLinearMap.sub_comp]
  calc
    _ ≤ ‖vectorFunctional x - vectorFunctional y‖ * ‖ρ‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖vectorFunctional x - vectorFunctional y‖ := by
      simpa using mul_le_mul_of_nonneg_left hρ (norm_nonneg (vectorFunctional x - vectorFunctional y))
    _ ≤ _ := norm_vectorFunctional_sub_le x y hx hy

/-- The same estimate when the comparison vector is obtained by normalizing a
nonzero orthogonal projection. The mass is the squared norm of the projection. -/
theorem norm_vectorFunctional_sub_normalizedProjection_le
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (x : H) (hx : ‖x‖ = 1)
    (hpx : K.starProjection x ≠ 0) :
    ‖vectorFunctional x -
        vectorFunctional (((‖K.starProjection x‖ : ℂ)⁻¹) • K.starProjection x)‖ ≤
      2 * Real.sqrt (1 - ‖K.starProjection x‖^2) := by
  let p := K.starProjection x
  have hp : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hpx
  have hnorm : ‖(‖p‖ : ℂ)‖ = ‖p‖ := Complex.norm_of_nonneg (norm_nonneg _)
  have hv : ‖((‖p‖ : ℂ)⁻¹) • p‖ = 1 := by
    rw [norm_smul, norm_inv, hnorm, inv_mul_cancel₀ hp]
  have ho := K.starProjection_inner_eq_zero x p (K.starProjection_apply_mem x)
  change ⟪x-p,p⟫_ℂ = 0 at ho
  rw [inner_sub_left, sub_eq_zero] at ho
  have hang : ‖⟪x,((‖p‖ : ℂ)⁻¹) • p⟫_ℂ‖ = ‖p‖ := by
    rw [inner_smul_right, ho, inner_self_eq_norm_sq_to_K, norm_mul, norm_inv, norm_pow]
    change ‖(‖p‖ : ℂ)‖⁻¹ * ‖(‖p‖ : ℂ)‖ ^ 2 = ‖p‖
    rw [hnorm]
    calc
      _ = (‖p‖⁻¹ * ‖p‖) * ‖p‖ := by ring
      _ = _ := by rw [inv_mul_cancel₀ hp, one_mul]
  simpa only [hang] using norm_vectorFunctional_sub_le x (((‖p‖ : ℂ)⁻¹) • p) hx hv

end VectorStateDistance

#print axioms VectorStateDistance.norm_vectorFunctional_sub_le_product
#print axioms VectorStateDistance.norm_vectorFunctional_sub_le
#print axioms VectorStateDistance.norm_vectorFunctional_comp_sub_le
#print axioms VectorStateDistance.norm_vectorFunctional_sub_normalizedProjection_le
