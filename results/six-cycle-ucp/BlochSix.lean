import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Algebra.Order.Star.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Matrix
open scoped Matrix ComplexOrder BigOperators CStarAlgebra Matrix.Norms.L2Operator MatrixOrder

namespace BlochSix

abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def block (a b p q : ℝ) : M₂ :=
  !![(a : ℂ), (p : ℂ) + (q : ℂ) * Complex.I;
     (p : ℂ) - (q : ℂ) * Complex.I, (b : ℂ)]

theorem block_isHermitian (a b p q : ℝ) : (block a b p q).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, Matrix.conjTranspose_apply, sub_eq_add_neg]

theorem block_quadratic (a b p q : ℝ) (u v : ℂ) :
    (star (![u, v] : Fin 2 → ℂ) ⬝ᵥ ((block a b p q) *ᵥ ![u, v])) =
      ((a * (u.re ^ 2 + u.im ^ 2) + b * (v.re ^ 2 + v.im ^ 2) +
        2 * (p * (u.re * v.re + u.im * v.im) +
            q * (u.im * v.re - u.re * v.im)) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [block, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, pow_two] <;> ring

theorem block_psd_iff (a b p q : ℝ) :
    (block a b p q).PosSemidef ↔ 0 ≤ a ∧ 0 ≤ b ∧ p ^ 2 + q ^ 2 ≤ a * b := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, h⟩
    have htest (u v : ℂ) :
        0 ≤ a * (u.re ^ 2 + u.im ^ 2) + b * (v.re ^ 2 + v.im ^ 2) +
            2 * (p * (u.re * v.re + u.im * v.im) +
                q * (u.im * v.re - u.re * v.im)) := by
      simpa only [block_quadratic, Complex.nonneg_iff, Complex.ofReal_re,
        Complex.ofReal_im, and_true] using h (![u,v] : Fin 2 → ℂ)
    have ha : 0 ≤ a := by simpa using htest 1 0
    have hb : 0 ≤ b := by simpa using htest 0 1
    refine ⟨ha, hb, ?_⟩
    rcases ha.eq_or_lt with hza | hpa
    · rcases hb.eq_or_lt with hzb | hpb
      · have t := htest (-(p : ℂ) - (q : ℂ) * Complex.I) 1
        simp [← hza, ← hzb, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im] at t ⊢
        nlinarith [sq_nonneg p, sq_nonneg q]
      · have t := htest (b : ℂ) (-(p : ℂ) + (q : ℂ) * Complex.I)
        simp [← hza, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at t ⊢
        by_contra! ht
        have ht' := mul_pos hpb ht
        nlinarith
    · have t := htest (-(p : ℂ) - (q : ℂ) * Complex.I) (a : ℂ)
      simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im] at t
      by_contra! ht
      have ht' := mul_pos hpa (sub_pos.mpr ht)
      nlinarith
  · rintro ⟨ha, hb, hd⟩
    refine ⟨block_isHermitian a b p q, fun x ↦ ?_⟩
    have hx : x = ![x 0, x 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hx, block_quadratic]
    simp only [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im, and_true]
    rcases ha.eq_or_lt with hza | hpa
    · have hz : p = 0 ∧ q = 0 := by
        rw [← hza, zero_mul] at hd
        constructor <;> nlinarith [sq_nonneg p, sq_nonneg q]
      simp [← hza, hz, mul_nonneg hb (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    · apply nonneg_of_mul_nonneg_right _ hpa
      calc
        0 ≤ (a * (x 0).re + p * (x 1).re - q * (x 1).im) ^ 2 +
            (a * (x 0).im + p * (x 1).im + q * (x 1).re) ^ 2 +
            (a * b - p ^ 2 - q ^ 2) * ((x 1).re ^ 2 + (x 1).im ^ 2) := by
          exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
            (mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        _ = _ := by ring

noncomputable def bloch (w x y z : ℝ) : M₂ :=
  block (w + z) (w - z) x (-y)

theorem bloch_psd_iff (w x y z : ℝ) :
    (bloch w x y z).PosSemidef ↔ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ≤ w := by
  rw [bloch, block_psd_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    apply (Real.sqrt_le_iff).2
    exact ⟨by linarith, by nlinarith⟩
  · intro h
    obtain ⟨hw, hsq⟩ := Real.sqrt_le_iff.1 h
    have habs : |z| ≤ w := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    rcases abs_le.mp habs with ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith, by nlinarith⟩

theorem exists_bloch_of_isHermitian (A : M₂) (hA : A.IsHermitian) :
    ∃ w x y z : ℝ, A = bloch w x y z := by
  have hs (i j : Fin 2) : star (A j i) = A i j := by
    exact congrFun (congrFun hA i) j
  refine ⟨((A 0 0).re + (A 1 1).re) / 2, (A 0 1).re, -(A 0 1).im,
    ((A 0 0).re - (A 1 1).re) / 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · apply Complex.ext
    · simp [bloch, block]; ring
    · have h := congrArg Complex.im (hs 0 0)
      simp [bloch, block ] at h ⊢
      linarith
  · apply Complex.ext <;>
      simp [bloch, block]
  · change A 1 0 = _
    rw [← hs 1 0]
    apply Complex.ext <;>
      simp [bloch, block, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  · apply Complex.ext
    · simp [bloch, block]; ring
    · have h := congrArg Complex.im (hs 1 1)
      simp [bloch, block ] at h ⊢
      linarith

/-- A finite POVM is extracted from a unital Mathlib completely positive map. -/
theorem effects_of_ucp {n : ℕ} (φ : (Fin n → ℂ) →CP M₂)
    (hφ : φ 1 = 1) :
    (∀ j : Fin n, (φ (Pi.single j 1)).PosSemidef) ∧
      (∑ j : Fin n, φ (Pi.single j 1)) = 1 := by
  constructor
  · intro j
    apply Matrix.nonneg_iff_posSemidef.mp
    apply map_nonneg φ
    intro i
    rw [Pi.single_apply]
    split <;> simp
  · rw [← map_sum φ]
    convert hφ using 2
    ext i
    simp [Pi.single_apply]

/-- The linear map associated with a finite family of effects. -/
noncomputable def povmLinear {n : ℕ} (E : Fin n → M₂) : (Fin n → ℂ) →ₗ[ℂ] M₂ where
  toFun f := ∑ j, f j • E j
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum, smul_smul]

/-- Every finite family of positive effects induces a Mathlib completely positive map. -/
noncomputable def povmCP {n : ℕ} (E : Fin n → M₂)
    (hE : ∀ j, (E j).PosSemidef) : (Fin n → ℂ) →CP M₂ where
  toLinearMap := povmLinear E
  map_cstarMatrix_nonneg' k M hM := by
    classical
    let ev (j : Fin n) : (Fin n → ℂ) →⋆ₙₐ[ℂ] M₂ :=
      (StarAlgHom.ofId ℂ M₂).toNonUnitalStarAlgHom.comp
        (Pi.evalStarAlgHom ℂ (fun _ : Fin n ↦ ℂ) j).toNonUnitalStarAlgHom
    choose K hK using fun j ↦
      CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr (hE j))
    let D (j : Fin n) : CStarMatrix (Fin k) (Fin k) M₂ :=
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ ↦ K j)
    have hs : M.map (povmLinear E) =
        ∑ j, star (D j) * CStarMatrix.mapₙₐ (ev j) M * D j := by
      apply CStarMatrix.ext
      intro a b
      rw [CStarMatrix.map_apply]
      have eval_sum (S : Finset (Fin n)) (F : Fin n → CStarMatrix (Fin k) (Fin k) M₂) :
          (∑ j ∈ S, F j) a b = ∑ j ∈ S, F j a b := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert j S hj ih => simp [Finset.sum_insert hj, ih]
      rw [eval_sum]
      rw [show povmLinear E (M a b) = ∑ j, M a b j • E j from rfl]
      apply Finset.sum_congr rfl
      intro j _
      rw [hK j]
      simp [D, ev, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        CStarMatrix.mapₙₐ, CStarMatrix.map, Matrix.diagonal, Algebra.algebraMap_eq_smul_one,
        apply_ite]
      change M a b j • (star (K j) * K j) = star (K j) * (M a b j • (1 : M₂)) * K j
      rw [mul_smul_comm, smul_mul_assoc, mul_one]
    rw [hs]
    exact Finset.sum_nonneg fun j _ ↦
      star_left_conjugate_nonneg (map_nonneg (CStarMatrix.mapₙₐ (ev j)) hM) (D j)

theorem povmCP_unital {n : ℕ} (E : Fin n → M₂) (hE : ∀ j, (E j).PosSemidef)
    (hE_sum : ∑ j, E j = 1) : povmCP E hE 1 = 1 := by
  change (∑ j, (1 : ℂ) • E j) = 1
  simpa using hE_sum

/-- Real coordinates of a regular hexagon on the unit equator. -/
noncomputable def hexX : Fin 6 → ℝ := ![1, 1/2, -1/2, -1, -1/2, 1/2]

noncomputable def hexY : Fin 6 → ℝ :=
  ![0, Real.sqrt 3 / 2, Real.sqrt 3 / 2, 0, -(Real.sqrt 3 / 2), -(Real.sqrt 3 / 2)]

theorem hex_unit (j : Fin 6) : (hexX j) ^ 2 + (hexY j) ^ 2 = 1 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases j <;> simp [hexX, hexY] <;> nlinarith

/-- Positive, unital six-outcome equatorial measurement. -/
noncomputable def hexEffect (j : Fin 6) : M₂ :=
  bloch (1/6) (hexX j / 6) (hexY j / 6) 0

theorem hexEffect_psd (j : Fin 6) : (hexEffect j).PosSemidef := by
  rw [hexEffect, bloch_psd_iff, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  nlinarith [hex_unit j]

theorem hexEffect_sum : ∑ j, hexEffect j = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [hexEffect, bloch, block, Fin.sum_univ_succ, hexX, hexY] <;> ring

/-- Genuine unital CP encoding on the cyclic six-point algebra. -/
noncomputable def hexEncoder : (Fin 6 → ℂ) →CP M₂ := povmCP hexEffect hexEffect_psd

theorem hexEncoder_unital : hexEncoder 1 = 1 :=
  povmCP_unital hexEffect hexEffect_psd hexEffect_sum

theorem povmCP_apply {n : ℕ} (E : Fin n → M₂) (hE : ∀ j, (E j).PosSemidef)
    (f : Fin n → ℂ) : povmCP E hE f = ∑ j, f j • E j := rfl

/-- A complex-linear map from the finite diagonal algebra is determined by its effects. -/
theorem from_effects {n : ℕ} (φ : (Fin n → ℂ) →CP M₂) (f : Fin n → ℂ) :
    φ f = ∑ j, f j • φ (Pi.single j 1) := by
  have hf : (∑ j : Fin n, f j • (Pi.single j (1 : ℂ))) = f := by
    ext i
    simp [Pi.single_apply, Pi.smul_apply, apply_ite]
  rw [← hf]
  simp only [map_sum, map_smul]
  rw [hf]

abbrev R₃ := EuclideanSpace ℝ (Fin 3)

/-- Real-linear assembly of the scalar and vector coordinates of a qubit effect. -/
noncomputable def blochLinear : (ℝ × R₃) →ₗ[ℝ] M₂ where
  toFun u := bloch u.1 (u.2 0) (u.2 1) (u.2 2)
  map_add' u v := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [bloch, block, PiLp.add_apply] <;> ring
  map_smul' c u := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [bloch, block, PiLp.smul_apply] <;> ring

theorem blochLinear_injective : Function.Injective blochLinear := by
  intro u v h
  have h00 := congrArg (fun A : M₂ ↦ (A 0 0).re) h
  have h11 := congrArg (fun A : M₂ ↦ (A 1 1).re) h
  have h01r := congrArg (fun A : M₂ ↦ (A 0 1).re) h
  have h01i := congrArg (fun A : M₂ ↦ (A 0 1).im) h
  simp [blochLinear, bloch, block] at h00 h11 h01r h01i
  apply Prod.ext
  · linarith
  · ext i
    fin_cases i
    · exact h01r
    · exact h01i
    · change u.2 2 = v.2 2
      linarith

theorem blochLinear_psd_iff (u : ℝ × R₃) :
    (blochLinear u).PosSemidef ↔ ‖u.2‖ ≤ u.1 := by
  have hn : ‖u.2‖ = Real.sqrt ((u.2 0)^2 + (u.2 1)^2 + (u.2 2)^2) := by
    rw [← Real.sqrt_sq (norm_nonneg u.2), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp [Fin.sum_univ_succ, add_assoc]
  rw [hn]
  exact bloch_psd_iff u.1 (u.2 0) (u.2 1) (u.2 2)

theorem blochLinear_scalar (w : ℝ) :
    blochLinear (w, (0 : R₃)) = (w : ℂ) • (1 : M₂) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [blochLinear, bloch, block]

theorem exists_blochLinear_of_isHermitian (A : M₂) (hA : A.IsHermitian) :
    ∃ u : ℝ × R₃, A = blochLinear u := by
  obtain ⟨w,x,y,z,h⟩ := exists_bloch_of_isHermitian A hA
  exact ⟨(w, !₂[x,y,z]), h⟩

/-- Every positive unital scalar-linear evaluation has the Bloch lower bound. -/
theorem eval_ge_bloch_low {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ψ : M₂ →CP A) (unit : A) (hψ : ψ 1 = unit)
    (u : ℝ × R₃) : (↑(u.1 - ‖u.2‖) : ℂ) • unit ≤ ψ (blochLinear u) := by
  have hpos : (0 : M₂) ≤ blochLinear (‖u.2‖, u.2) := by
    rw [Matrix.nonneg_iff_posSemidef, blochLinear_psd_iff]
  have hle := map_nonneg ψ hpos
  have hsplit : (‖u.2‖, u.2) = u - (u.1 - ‖u.2‖, (0 : R₃)) := by
    apply Prod.ext
    · change _ = _ - _
      ring
    · simp
  rw [hsplit, map_sub, blochLinear_scalar, map_sub, map_smul, hψ, sub_nonneg] at hle
  exact hle

end BlochSix
