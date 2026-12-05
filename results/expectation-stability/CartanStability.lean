import StateCompression
import WeakStarUnique
import CutoffNet
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option linter.unusedSectionVars false
open scoped ComplexOrder Topology
open Set Filter TopologicalSpace
namespace CartanSharp
noncomputable section
variable {X A : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The continuous linear map underlying the injective unital inclusion. -/
def inclusionCLM (j : C(X,ℂ) →⋆ₐ[ℂ] A) (hj : Function.Injective j) : C(X,ℂ) →L[ℂ] A :=
  j.toAlgHom.toLinearMap.mkContinuous 1 (fun b => by simpa using (NonUnitalStarAlgHom.norm_map j hj b).le)

@[simp] lemma inclusionCLM_apply (j : C(X,ℂ) →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (b : C(X,ℂ)) : inclusionCLM j hj b = j b := rfl

def complexCut (f : C(X,ℝ)) : C(X,ℂ) := ⟨fun y => (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

@[simp] lemma complexCut_apply (f : C(X,ℝ)) (x : X) : complexCut f x = (f x : ℂ) := rfl

lemma cut_nonneg {f : C(X,ℝ)} (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) : 0 ≤ complexCut f := by
  intro y
  change (0 : ℂ) ≤ (f y : ℂ)
  exact ⟨(hf y).1, rfl⟩

lemma cut_norm {f : C(X,ℝ)} (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) : ‖complexCut f‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).2
  intro y
  change ‖(f y : ℂ)‖ ≤ 1
  rw [Complex.norm_of_nonneg (hf y).1]
  exact (hf y).2

lemma cut_test_norm {f : C(X,ℝ)} (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) :
    ‖(2:ℂ) • complexCut f - 1‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun y => ?_
  change ‖(2:ℂ)*(f y:ℂ)-1‖ ≤ 1
  rw [show (2:ℂ)*(f y:ℂ)-1 = ((2*f y-1 : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(hf y).1, (hf y).2]

lemma state_norm (Φ : A →P[ℂ] ℂ) (hΦ : Φ 1 = 1) : ‖Φ.toContinuousLinearMap‖ = 1 := by
  have he := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mp (show Monotone Φ.toContinuousLinearMap from Φ.mono)
  change (‖Φ.toContinuousLinearMap‖ : ℂ) = Φ 1 at he
  rw [hΦ] at he
  exact_mod_cast he

/-- Applying the defect to the selfadjoint contraction 2f−1 halves the
mass loss, the step responsible for the optimal constant. -/
lemma cutoff_mass (j : C(X,ℂ) →⋆ₐ[ℂ] A) (x : X) (Φ : A →P[ℂ] ℂ) (hΦ : Φ 1 = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdef : ∀ b : C(X,ℂ), ‖Φ (j b) - b x‖ ≤ ε*‖b‖)
    (f : C(X,ℝ)) (fx : f x = 1) (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) :
    1-ε/2 ≤ (Φ (j (complexCut f))).re := by
  let b := (2 : ℂ) • complexCut f - 1
  have hh : ‖Φ (j b) - b x‖ ≤ ε := (hdef b).trans <| by
    simpa using mul_le_mul_of_nonneg_left (cut_test_norm hf) hε
  have hb : b x = 1 := by
    change (2:ℂ) * (f x : ℂ) - 1 = 1
    rw [fx]; norm_num
  have he : Φ (j b) - b x = (2 : ℂ) * (Φ (j (complexCut f)) - 1) := by
    rw [hb]
    simp [b, hΦ, smul_eq_mul]
    ring
  rw [he, norm_mul, Complex.norm_ofNat] at hh
  have hre := (abs_le.mp (Complex.abs_re_le_norm (Φ (j (complexCut f))-1))).1
  simp only [Complex.sub_re, Complex.one_re] at hre
  linarith


/-- Scalar unique-extension estimate at x. -/
theorem scalar_unique_sharp
    (j : C(X,ℂ) →⋆ₐ[ℂ] A) (hj : Function.Injective j) (x : X)
    (Φ : A →P[ℂ] ℂ) (hΦ : Φ 1 = 1) (η : StrongDual ℂ A)
    {ε : ℝ} (hε : 0 ≤ ε) (h2 : ε < 2)
    (hdef : ∀ b : C(X,ℂ), ‖Φ (j b) - b x‖ ≤ ε*‖b‖)
    (unique : ∀ ν : StrongDual ℂ A, ‖ν‖ ≤ 1 → ν 1 = 1 →
      (∀ a, 0 ≤ a → 0 ≤ ν a) → (∀ b, ν (j b) = b x) → ν = η)
    :
    ‖η-Φ.toContinuousLinearMap‖ ≤ Real.sqrt (2*ε) := by
  classical
  obtain ⟨f, hfx, hfr, hsup, hshrink⟩ := exists_shrinking_cutoffs x
  let u (i : OpenNhdsOf x) := complexCut (f i)
  let p (i : OpenNhdsOf x) := j (u i)
  let g (i : OpenNhdsOf x) := u i * u i
  let Λ := Φ.toContinuousLinearMap.comp (inclusionCLM j hj)
  have hφn := state_norm Φ hΦ
  have hΛ : ‖Λ‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro b
    change ‖Φ.toContinuousLinearMap (j b)‖ ≤ 1*‖b‖
    simpa [hφn, NonUnitalStarAlgHom.norm_map j hj] using Φ.toContinuousLinearMap.le_opNorm (j b)
  have hp (i) : 0 ≤ p i := map_nonneg j (cut_nonneg (hfr i))
  have hpn (i) : ‖p i‖ ≤ 1 := by simpa [p, NonUnitalStarAlgHom.norm_map j hj] using cut_norm (hfr i)
  have hm (i) := cutoff_mass j x Φ hΦ hε hdef (f i) (hfx i) (hfr i)
  choose s hsval hsu hsmono hsn hsd _ using fun i =>
    StateCompression.exists_normalized_compression Φ hΦ (hp i) (hpn i) hε h2 (hm i)
  have hsp (i) (a : A) (ha : 0 ≤ a) : 0 ≤ s i a := by simpa using hsmono i ha
  let δ := (1-ε/2)^2
  have hd : 0 < δ := sq_pos_of_pos (by linarith)
  have hmass (i) : δ ≤ ‖Λ (g i)‖ := by
    have hc := Φ.norm_map_sq_le_opNorm_mul (p i)
    rw [hφn, one_mul, (hp i).star_eq] at hc
    have hlow : 1-ε/2 ≤ ‖Φ (p i)‖ := (hm i).trans (RCLike.re_le_norm (Φ (p i)))
    have hh := sq_le_sq₀ (by linarith : 0 ≤ 1-ε/2) (norm_nonneg (Φ (p i)))
    calc δ ≤ ‖Φ (p i)‖^2 := hh.mpr hlow
         _ ≤ ‖Φ (p i * p i)‖ := hc
         _ = ‖Λ (g i)‖ := by simp [Λ, g, p]
  have hgn (i) : ‖g i‖ ≤ 1 := by
    have hn := cut_norm (hfr i)
    exact (norm_mul_le _ _).trans (by simpa using mul_le_mul hn hn (norm_nonneg _) zero_le_one)
  have hgs (S) (hS : S ∈ 𝓝 x) : ∀ᶠ i in atBot, Function.support (g i) ⊆ S := by
    filter_upwards [hshrink S hS] with i hi
    intro y hy
    apply hi
    change f i y ≠ 0
    intro hz
    apply hy
    change (f i y : ℂ)*(f i y : ℂ) = 0
    simp [hz]
  apply unique_extension_distance_of_net j (fun b => b x) Φ.toContinuousLinearMap η
    (Real.sqrt (2*ε)) atBot s hsn hsu hsp hsd _ unique
  intro b
  apply (cutoff_restriction_tendsto x atBot g Λ hΛ hd hgn hmass hgs b).congr
  intro i
  rw [hsval]
  congr 1
  · change Φ (j (b * (u i * u i))) = Φ (j (u i) * j b * j (u i))
    rw [← map_mul, ← map_mul]
    congr 2
    ring
  · change Φ (j (u i * u i)) = Φ (j (u i) * j (u i))
    rw [map_mul]


/-- Evaluation of a positive map at a point gives a positive functional. -/
def evalState (F : A →P[ℂ] C(X,ℂ)) (x : X) : A →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.mk₀ ((ContinuousMap.evalCLM ℂ x).comp F.toContinuousLinearMap)
    (fun _a ha => (map_nonneg F ha) x)

@[simp] lemma evalState_apply (F : A →P[ℂ] C(X,ℂ)) (x : X) (a : A) :
    evalState F x a = F a x := rfl

/-- If a dense set of evaluation characters on C(X) extend uniquely to
states of A, any positive unital approximate retraction is within the sharp
square-root distance of the exact positive unital retraction. -/
theorem dense_unique_extension_stability
    (j : C(X,ℂ) →⋆ₐ[ℂ] A) (hj : Function.Injective j)
    (T E : A →P[ℂ] C(X,ℂ)) (hT : T 1 = 1) (hE : E 1 = 1)
    (hEj : ∀ b, E (j b) = b)
    (D : Set X) (hD : Dense D)
    (uep : ∀ x ∈ D, ∀ ν ω : A →P[ℂ] ℂ, ν 1 = 1 → ω 1 = 1 →
      (∀ b, ν (j b) = b x) → (∀ b, ω (j b) = b x) → ν = ω)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hdef : ‖T.toContinuousLinearMap.comp (inclusionCLM j hj) -
      ContinuousLinearMap.id ℂ C(X,ℂ)‖ ≤ ε)
    :
    ‖T.toContinuousLinearMap - E.toContinuousLinearMap‖ ≤ Real.sqrt (2*ε) := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro a
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2
  let S := {x : X | ‖T a x - E a x‖ ≤ Real.sqrt (2*ε) * ‖a‖}
  have hs : IsClosed S := isClosed_le ((T a).continuous.sub (E a).continuous).norm continuous_const
  suffices D ⊆ S from fun x => (hs.closure_subset_iff.mpr this) (hD x)
  intro x hx
  let Φ := evalState T x
  let η := evalState E x
  have hφ : Φ 1 = 1 := by simp [Φ, hT]
  have hη : η 1 = 1 := by simp [η, hE]
  have hpoint : ‖η.toContinuousLinearMap - Φ.toContinuousLinearMap‖ ≤ Real.sqrt (2*ε) := by
    by_cases h2 : ε < 2
    · apply scalar_unique_sharp j hj x Φ hφ η.toContinuousLinearMap hε h2
      · intro b
        let K := T.toContinuousLinearMap.comp (inclusionCLM j hj) - ContinuousLinearMap.id ℂ C(X,ℂ)
        calc
          ‖Φ (j b) - b x‖ ≤ ‖K b‖ := (K b).norm_coe_le_norm x
          _ ≤ ‖K‖ * ‖b‖ := K.le_opNorm b
          _ ≤ ε * ‖b‖ := mul_le_mul_of_nonneg_right hdef (norm_nonneg _)
      · intro ν _ hv1 hvpos hvfix
        let ν' := PositiveContinuousLinearMap.mk₀ ν hvpos
        have heq : ν' = η := uep x hx ν' η hv1 hη hvfix (fun b => by simp [η, hEj])
        exact congrArg PositiveContinuousLinearMap.toContinuousLinearMap heq
    · calc
        _ ≤ ‖η.toContinuousLinearMap‖ + ‖Φ.toContinuousLinearMap‖ := norm_sub_le _ _
        _ = 2 := by rw [state_norm η hη, state_norm Φ hφ]; norm_num
        _ ≤ Real.sqrt (2*ε) := Real.le_sqrt_of_sq_le (by linarith)
  change ‖T a x - E a x‖ ≤ _
  rw [norm_sub_rev]
  exact ((η.toContinuousLinearMap - Φ.toContinuousLinearMap).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right hpoint (norm_nonneg _))


#print axioms scalar_unique_sharp
#print axioms dense_unique_extension_stability
end
end CartanSharp
