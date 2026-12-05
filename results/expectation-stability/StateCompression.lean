import VectorStateDistance
import DominatedGNSForm
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Tactic.FieldSimp

/-!
# Compression of a state by a positive contraction

The normalized GNS vector of the cutdown is compared with the cyclic
vector using the sharp vector-functional distance estimate. The positive
contraction inequality `p * p ≤ p` is essential for the constant.
-/

noncomputable section

open scoped ComplexOrder InnerProductSpace
open VectorStateDistance

namespace StateCompression

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (Φ : A →P[ℂ] ℂ)

private abbrev G := Φ.toPositiveLinearMap.GNS

private def ξ : G Φ := Candidate2DominatedGNS.cyclicVector Φ.toPositiveLinearMap

private def ρ : A →L[ℂ] (G Φ →L[ℂ] G Φ) :=
  Φ.toPositiveLinearMap.gnsStarAlgHom.toAlgHom.toLinearMap.mkContinuous 1 (by
    intro a
    change ‖Φ.toPositiveLinearMap.gnsStarAlgHom a‖ ≤ 1 * ‖a‖
    simpa only [one_mul] using
      NonUnitalStarAlgHom.norm_apply_le Φ.toPositiveLinearMap.gnsStarAlgHom a)

private lemma norm_ρ_le : ‖ρ Φ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  change ‖Φ.toPositiveLinearMap.gnsStarAlgHom a‖ ≤ 1 * ‖a‖
  simpa only [one_mul] using
    NonUnitalStarAlgHom.norm_apply_le Φ.toPositiveLinearMap.gnsStarAlgHom a

private lemma ρ_apply_rep (a b : A) :
    ρ Φ a (Φ.toPositiveLinearMap.toPreGNS b : G Φ) =
      (Φ.toPositiveLinearMap.toPreGNS (a * b) : G Φ) := by
  change Φ.toPositiveLinearMap.gnsStarAlgHom a
      (Φ.toPositiveLinearMap.toPreGNS b : G Φ) = _
  simp [PositiveLinearMap.gnsStarAlgHom_apply]

private lemma ρ_apply_ξ (a : A) : ρ Φ a (ξ Φ) =
    (Φ.toPositiveLinearMap.toPreGNS a : G Φ) :=
  Candidate2DominatedGNS.gns_apply_cyclicVector Φ.toPositiveLinearMap a

private lemma inner_rep (a b : A) :
    ⟪(Φ.toPositiveLinearMap.toPreGNS a : G Φ),
      (Φ.toPositiveLinearMap.toPreGNS b : G Φ)⟫_ℂ = Φ (star a * b) := by
  rw [UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def,
    PositiveLinearMap.ofPreGNS_toPreGNS, PositiveLinearMap.ofPreGNS_toPreGNS]
  rfl

private lemma recover (a : A) : ⟪ξ Φ, ρ Φ a (ξ Φ)⟫_ℂ = Φ a := by
  rw [ρ_apply_ξ]
  change ⟪(Φ.toPositiveLinearMap.toPreGNS 1 : G Φ),
    (Φ.toPositiveLinearMap.toPreGNS a : G Φ)⟫_ℂ = Φ a
  rw [inner_rep, star_one, one_mul]

/-- Normalized compression of a state by a positive contraction, with its
quantitative norm estimate. The denominator is nonzero under the stated hypotheses. -/
theorem exists_normalized_compression (hΦ : Φ 1 = 1) {p : A} (hp : 0 ≤ p)
    (hpN : ‖p‖ ≤ 1) {ε : ℝ} (_hε0 : 0 ≤ ε) (hε : ε < 2)
    (hmass : 1 - ε / 2 ≤ (Φ p).re) :
    ∃ s : A →L[ℂ] ℂ, (∀ a, s a = Φ (p * a * p) / Φ (p * p)) ∧
      s 1 = 1 ∧ Monotone s ∧ ‖s‖ ≤ 1 ∧ ‖s - Φ.toContinuousLinearMap‖ ≤ Real.sqrt (2 * ε)
        ∧ Φ (p * p) ≠ 0 := by
  let x := ξ Φ
  let u := ρ Φ p x
  let d : ℝ := ‖u‖
  let t : ℝ := (Φ p).re
  have ht : 0 < t := by dsimp [t]; linarith
  have hx : ‖x‖ = 1 := by
    have he : ⟪x, x⟫_ℂ = 1 := by
      change ⟪(Φ.toPositiveLinearMap.toPreGNS 1 : G Φ),
        (Φ.toPositiveLinearMap.toPreGNS 1 : G Φ)⟫_ℂ = _
      rw [inner_rep, star_one, one_mul, hΦ]
    have hsq : ‖x‖ ^ 2 = 1 := by
      simpa only [he, RCLike.one_re] using (norm_sq_eq_re_inner (𝕜 := ℂ) x)
    nlinarith [norm_nonneg x]
  have hdu : (d : ℂ) ^ 2 = Φ (p * p) := by
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u).symm.trans ?_
    change ⟪ρ Φ p (ξ Φ), ρ Φ p (ξ Φ)⟫_ℂ = _
    rw [ρ_apply_ξ, inner_rep, hp.star_eq]
  have hdp : 0 < d := by
    have h := norm_inner_le_norm (𝕜 := ℂ) x u
    change ‖⟪ξ Φ, ρ Φ p (ξ Φ)⟫_ℂ‖ ≤ ‖x‖ * d at h
    rw [recover, hx, one_mul] at h
    exact ht.trans_le ((Complex.re_le_norm _).trans h)
  have hdt : d ^ 2 ≤ t := by
    have h := Φ.monotone (CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hp hpN)
    have h' := (Complex.le_def.mp h).1
    change (Φ (p * p)).re ≤ (Φ p).re at h'
    rw [← hdu, ← Complex.ofReal_pow, Complex.ofReal_re] at h'
    exact h'
  let c : ℂ := (d : ℂ)⁻¹
  let v := c • u
  have hcnorm : ‖c‖ = d⁻¹ := by
    dsimp [c]
    rw [norm_inv, Complex.norm_of_nonneg hdp.le]
  have hv : ‖v‖ = 1 := by
    change ‖c • u‖ = 1
    rw [norm_smul, hcnorm]
    exact inv_mul_cancel₀ hdp.ne'
  have hang : ‖⟪x,v⟫_ℂ‖ = t / d := by
    change ‖⟪ξ Φ, c • ρ Φ p (ξ Φ)⟫_ℂ‖ = _
    have hh : ‖Φ p‖ = t := by
      simpa only [Complex.ofReal_re] using
        congrArg Complex.re (Complex.norm_of_nonneg' (Φ.map_nonneg hp))
    rw [inner_smul_right, recover, norm_mul, hcnorm, hh]
    ring
  have hangle : t ≤ ‖⟪x,v⟫_ℂ‖ ^ 2 := by
    rw [hang, div_pow, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hdt ht.le).trans_eq (by ring)
  have hδ : 1 - ‖⟪x,v⟫_ℂ‖ ^ 2 ≤ ε / 2 := by
    dsimp [t] at hangle
    linarith
  let s := (vectorFunctional v).comp (ρ Φ)
  have hξeq : (vectorFunctional x).comp (ρ Φ) = Φ.toContinuousLinearMap := by
    ext a
    exact recover Φ a
  have hden : Φ (p * p) ≠ 0 := by
    rw [← hdu]
    exact pow_ne_zero _ (by exact_mod_cast hdp.ne')
  have happly (a : A) : s a = Φ (p * a * p) / Φ (p * p) := by
    have hpu : ⟪u, ρ Φ a u⟫_ℂ = Φ (p * a * p) := by
      change ⟪ρ Φ p (ξ Φ), ρ Φ a (ρ Φ p (ξ Φ))⟫_ℂ = _
      rw [ρ_apply_ξ, ρ_apply_rep, inner_rep, hp.star_eq, mul_assoc]
    have hcstar : (starRingEnd ℂ) c = c := by
      dsimp [c]
      simp
    change ⟪c • u, ρ Φ a (c • u)⟫_ℂ = _
    rw [map_smul, inner_smul_left, inner_smul_right, hcstar, hpu, ← hdu]
    dsimp [c]
    ring
  have hunit : s 1 = 1 := by
    rw [happly, mul_one, div_self hden]
  have hsn : ‖s‖ ≤ 1 := by
    apply s.opNorm_le_bound zero_le_one
    intro a
    change ‖⟪v, ρ Φ a v⟫_ℂ‖ ≤ 1 * ‖a‖
    calc
      _ ≤ ‖v‖ * ‖ρ Φ a v‖ := norm_inner_le_norm _ _
      _ ≤ ‖a‖ := by
        rw [hv, one_mul]
        have h := (ρ Φ a).le_opNorm v
        rw [hv, mul_one] at h
        exact h.trans (NonUnitalStarAlgHom.norm_apply_le Φ.toPositiveLinearMap.gnsStarAlgHom a)
      _ = _ := (one_mul _).symm
  have hpos : Monotone s := by
    apply ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr
    have : Nontrivial A := nontrivial_of_ne (0 : A) 1 (fun h => by
      have he := congrArg Φ h
      rw [map_zero, hΦ] at he
      exact zero_ne_one he)
    have hw : 1 ≤ ‖s‖ := by simpa [hunit] using s.le_opNorm (1 : A)
    rw [le_antisymm hsn hw, hunit, Complex.ofReal_one]
  refine ⟨s, happly, hunit, hpos, hsn, ?_, hden⟩
  have hprod := norm_vectorFunctional_comp_sub_le (ρ Φ) (norm_ρ_le Φ) v x hv hx
  rw [hξeq] at hprod
  have hswap : ‖⟪v,x⟫_ℂ‖ = ‖⟪x,v⟫_ℂ‖ := by
    rw [← inner_conj_symm x v, RCLike.norm_conj]
  rw [hswap] at hprod
  refine hprod.trans ?_
  calc
    _ ≤ 2 * Real.sqrt (ε / 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ) (by norm_num)
    _ = Real.sqrt (2 * ε) := by
      have hfour : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show 2 * ε = 4 * (ε / 2) by ring, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), hfour]

end StateCompression

#print axioms StateCompression.exists_normalized_compression
