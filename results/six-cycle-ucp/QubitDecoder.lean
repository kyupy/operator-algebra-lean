import BlochSix
import ClassicalUCP

set_option autoImplicit false
open scoped Matrix ComplexOrder BigOperators CStarAlgebra Matrix.Norms.L2Operator MatrixOrder
open Matrix
namespace BlochSix

/-- A positive, star-preserving complex-linear functional is completely positive. -/
noncomputable def scalarCP (f : M₂ →ₗ[ℂ] ℂ)
    (hf : ∀ a : M₂, 0 ≤ a → 0 ≤ f a)
    (hstar : ∀ a, f (star a) = star (f a)) : M₂ →CP ℂ where
  toLinearMap := f
  map_cstarMatrix_nonneg' k M hM := by
    classical
    let Q : Matrix (Fin k) (Fin k) ℂ := CStarMatrix.ofMatrix.symm (M.map f)
    have hQ : Q.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      constructor
      · apply Matrix.ext
        intro i j
        have hs := congrArg (fun T : CStarMatrix (Fin k) (Fin k) M₂ ↦ T i j)
          (IsSelfAdjoint.of_nonneg hM).star_eq
        change star (M j i) = M i j at hs
        change star (f (M j i)) = f (M i j)
        rw [← hstar, hs]
      · intro a
        by_cases hk : 0 < k
        · let t : Fin k := ⟨0, hk⟩
          let D : CStarMatrix (Fin k) (Fin k) M₂ :=
            CStarMatrix.ofMatrix (fun i j ↦ if j = t then a i • (1 : M₂) else 0)
          have hC := star_left_conjugate_nonneg hM D
          have diag_nonneg (X : CStarMatrix (Fin k) (Fin k) M₂) (hX : 0 ≤ X) :
              0 ≤ X t t := by
            rw [StarOrderedRing.nonneg_iff] at hX
            induction hX using AddSubmonoid.closure_induction with
            | mem X hX =>
                obtain ⟨K, rfl⟩ := hX
                change 0 ≤ (star K * K) t t
                rw [CStarMatrix.mul_apply]
                exact Finset.sum_nonneg fun j _ ↦ star_mul_self_nonneg (K j t)
            | zero => simp
            | add X Y _ _ hX hY => simpa using add_nonneg hX hY
          have hD (i : Fin k) : D i t = a i • (1 : M₂) := by
            change (if t = t then a i • (1 : M₂) else 0) = _
            simp
          convert hf _ (diag_nonneg _ hC) using 1
          simp only [Q, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.map_apply,
            dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, CStarMatrix.mul_apply,
            CStarMatrix.star_apply, hD, map_sum, star_smul, star_one,
            smul_mul_assoc, one_mul, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro l _
          apply Finset.sum_congr rfl
          intro i _
          ring
        · have h : k = 0 := by omega
          subst k
          simp [dotProduct]
    exact map_nonneg (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin k) (A := ℂ))
      (Matrix.nonneg_iff_posSemidef.mpr hQ)

/-- Bundle any finite family of scalar CP maps as a CP map into the finite diagonal algebra. -/
noncomputable def piCP {n : ℕ} (f : Fin n → M₂ →CP ℂ) : M₂ →CP (Fin n → ℂ) where
  toLinearMap := LinearMap.pi fun i ↦ (f i).toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    classical
    have hn (i : Fin n) : 0 ≤ M.map (f i) := (f i).map_cstarMatrix_nonneg M hM
    let instr (i : Fin n) : ℂ →⋆ₙₐ[ℂ] (Fin n → ℂ) :=
      { toFun := fun x ↦ Pi.single i x
        map_zero' := by simp
        map_add' := by intro x y; ext z; by_cases hz : z = i <;> simp [hz]
        map_mul' := by intro x y; ext z; by_cases hz : z = i <;> simp [hz]
        map_star' := by intro x; ext z; by_cases hz : z = i <;> simp [hz]
        map_smul' := by intro x y; ext z; by_cases hz : z = i <;> simp [hz] }
    let T (i : Fin n) := CStarMatrix.mapₙₐ (instr i) (M.map (f i))
    have hT : M.map (LinearMap.pi fun i ↦ (f i).toLinearMap) = ∑ i, T i := by
      apply CStarMatrix.ext
      intro a b
      funext j
      have eval_sum (S : Finset (Fin n)) : (∑ i ∈ S, T i) a b j = ∑ i ∈ S, T i a b j := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert i S hi ih => simp [Finset.sum_insert hi, ih]
      rw [eval_sum]
      change f j (M a b) = ∑ i, Pi.single i (f i (M a b)) j
      simp [Pi.single_apply]
    rw [hT]
    exact Finset.sum_nonneg fun i _ ↦ map_nonneg (CStarMatrix.mapₙₐ (instr i)) (hn i)

/-- Evaluation in an unnormalized vector, with the global normalization factor one half. -/
noncomputable def vecEval (a : ℂ) : M₂ →ₗ[ℂ] ℂ where
  toFun T := ((1/2 : ℂ) * (star (![1,a] : Fin 2 → ℂ) ⬝ᵥ T *ᵥ ![1,a]))
  map_add' T S := by rw [add_mulVec, dotProduct_add, mul_add]
  map_smul' r T := by
    rw [smul_mulVec, dotProduct_smul]
    simp [smul_eq_mul]
    ring

theorem vecEval_nonneg (a : ℂ) (T : M₂) (hT : 0 ≤ T) : 0 ≤ vecEval a T := by
  change 0 ≤ (1/2 : ℂ) * _
  exact mul_nonneg (Complex.nonneg_iff.mpr (by norm_num [Complex.div_re, Complex.div_im]))
    ((Matrix.nonneg_iff_posSemidef.mp hT).dotProduct_mulVec_nonneg ![1,a])

theorem vecEval_star (a : ℂ) (T : M₂) : vecEval a (star T) = star (vecEval a T) := by
  simp [vecEval, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.star_apply]
  ring

noncomputable def hexDecoder : M₂ →CP (Fin 6 → ℂ) :=
  piCP fun i =>
    let a := (hexX i : ℂ) + (hexY i : ℂ) * Complex.I
    scalarCP (vecEval a) (vecEval_nonneg a) (vecEval_star a)

theorem hexDecoder_unital : hexDecoder 1 = 1 := by
  funext i
  change vecEval ((hexX i : ℂ) + (hexY i : ℂ) * Complex.I) 1 = 1
  have hs := hex_unit i
  apply Complex.ext <;>
    simp [vecEval, dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;>
    nlinarith

theorem vecEval_bloch_re (p q w x y : ℝ) :
    (vecEval ((p : ℂ) + (q : ℂ) * Complex.I) (bloch w x y 0)).re =
      w * (1 + p ^ 2 + q ^ 2) / 2 + p * x + q * y := by
  simp [vecEval, bloch, block, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im]
  ring

theorem hexDecoder_effect (i j : Fin 6) :
    (hexDecoder (hexEffect j) i).re =
      (![1/3, 1/4, 1/12, 0, 1/12, 1/4] : Fin 6 → ℝ) (j - i) := by
  change (vecEval ((hexX i : ℂ) + (hexY i : ℂ) * Complex.I) (hexEffect j)).re = _
  rw [hexEffect, vecEval_bloch_re]
  have hi := hex_unit i
  have he : (1/6 : ℝ) * (1 + hexX i ^ 2 + hexY i ^ 2) / 2 = 1/6 := by linarith
  rw [he]
  have hh := CycleSix.fourier_probability i j
  rw [CycleSix.fourierVectors, real_inner_smul_left, PiLp.inner_apply] at hh
  have hcoord (k : Fin 6) : (CycleSix.hexagon k) 0 = hexX k ∧
      (CycleSix.hexagon k) 1 = hexY k := by
    fin_cases k <;> constructor <;> simp [CycleSix.hexagon, hexX, hexY] <;> ring
  simp only [Fin.sum_univ_two, CycleSix.fourierWeights, RCLike.inner_apply,
    (hcoord i).1, (hcoord i).2, (hcoord j).1, (hcoord j).2] at hh
  rw [← hh]
  simp only [starRingEnd_apply, star_trivial]
  ring

theorem hexEncoder_basis (j : Fin 6) : hexEncoder (CycleSix.coordinate j) = hexEffect j := by
  rw [hexEncoder, povmCP_apply]
  simp [CycleSix.coordinate, Pi.single_apply]

/-- The composite of the explicit two UCP maps. -/
noncomputable def hexComposite : (Fin 6 → ℂ) →CP (Fin 6 → ℂ) where
  toLinearMap := hexDecoder.toLinearMap.comp hexEncoder.toLinearMap
  map_cstarMatrix_nonneg' _ M hM := by
    change 0 ≤ (M.map hexEncoder).map hexDecoder
    exact hexDecoder.map_cstarMatrix_nonneg _ (hexEncoder.map_cstarMatrix_nonneg _ hM)

theorem hexComposite_unital : hexComposite 1 = 1 := by
  change hexDecoder (hexEncoder 1) = 1
  rw [hexEncoder_unital, hexDecoder_unital]

theorem hex_row_cost (i : Fin 6) :
    CycleSix.rowCost (CycleSix.transition hexComposite.toLinearMap i) i = 5/36 := by
  have h (j : Fin 6) : CycleSix.transition hexComposite.toLinearMap i j =
      (![1/3, 1/4, 1/12, 0, 1/12, 1/4] : Fin 6 → ℝ) (j - i) := by
    change (hexDecoder (hexEncoder (CycleSix.coordinate j)) i).re = _
    rw [hexEncoder_basis, hexDecoder_effect]
  simp only [CycleSix.rowCost, h]
  fin_cases i <;> norm_num [CycleSix.distance, Fin.sum_univ_succ, Fin.sub_def]

/-- Genuine unital CP maps through M₂ attain scalar Lipschitz defect at most 5/36. -/
theorem qubit_cycle_attaining :
    ∃ φ : (Fin 6 → ℂ) →CP M₂, ∃ ψ : M₂ →CP (Fin 6 → ℂ),
      φ 1 = 1 ∧ ψ 1 = 1 ∧ ∀ i (f : Fin 6 → ℝ), CycleSix.IsCycleLipschitz f →
        |(ψ (φ (fun j => (f j : ℂ))) i).re - f i| ≤ 5/36 := by
  refine ⟨hexEncoder, hexDecoder, hexEncoder_unital, hexDecoder_unital, ?_⟩
  exact (CycleSix.cp_lipschitz_iff_coordinate_cost hexComposite hexComposite_unital _).2
    (fun i ↦ (hex_row_cost i).le)

#print axioms qubit_cycle_attaining

end BlochSix
