import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact two-dimensional vector-state distance with a selfadjoint unitary
extremizer, using the L² operator norm on complex matrices. -/
namespace CartanSharp

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ

/-- Hermitian reflection in the real plane inside ℂ². -/
def W (r c : ℝ) : M₂ := !![-(r : ℂ), (c : ℂ); (c : ℂ), (r : ℂ)]

/-- The vector functional at (c,r), written entrywise. -/
def phi (r c : ℝ) (A : M₂) : ℂ :=
  (c : ℂ) * (A 0 0 * c + A 0 1 * r) +
  (r : ℂ) * (A 1 0 * c + A 1 1 * r)

lemma W_selfadj (r c : ℝ) : (W r c)ᴴ = W r c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W, Matrix.conjTranspose_apply]

lemma W_sq {r c : ℝ} (h : r^2 + c^2 = 1) : W r c * W r c = 1 := by
  have hC : (r : ℂ)^2 + (c : ℂ)^2 = 1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination hC | ring

lemma W_norm {r c : ℝ} (h : r^2 + c^2 = 1) : ‖W r c‖ = 1 := by
  have he := Matrix.l2_opNorm_conjTranspose_mul_self (W r c)
  rw [W_selfadj, W_sq h, norm_one] at he
  nlinarith [norm_nonneg (W r c)]

set_option maxHeartbeats 800000 in
lemma entry_le (A : M₂) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A
  let x : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 j (1 : ℂ)
  have hx : ‖x‖ = 1 := by simp [x]
  have h1 := PiLp.norm_apply_le (T x) i
  have h2 := T.le_opNorm x
  rw [hx, mul_one] at h2
  have hx' : T x = WithLp.toLp 2 (A.col j) := by
    change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A (WithLp.toLp 2 (Pi.single j (1 : ℂ))) = _
    rw [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one]
  rw [hx'] at h1 h2
  rw [show ‖T‖ = ‖A‖ from Matrix.l2_opNorm_toEuclideanCLM A] at h2
  exact h1.trans h2

lemma diff_eq {r c : ℝ} (h : r^2 + c^2 = 1) (A : M₂) :
    phi r c A - A 0 0 = (r : ℂ) * (W r c * A).trace := by
  have hC : (r : ℂ)^2 + (c : ℂ)^2 = 1 := by exact_mod_cast h
  simp [phi, W, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (A 0 0) * hC

lemma diff_bound {r c : ℝ} (hr : 0 ≤ r) (h : r^2 + c^2 = 1) (A : M₂) :
    ‖phi r c A - A 0 0‖ ≤ (2 * r) * ‖A‖ := by
  rw [diff_eq h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  let B := W r c * A
  have htr : ‖B.trace‖ ≤ 2 * ‖B‖ := by
    calc
      ‖B.trace‖ = ‖B 0 0 + B 1 1‖ := by simp [Matrix.trace, Fin.sum_univ_two]
      _ ≤ ‖B 0 0‖ + ‖B 1 1‖ := norm_add_le _ _
      _ ≤ 2 * ‖B‖ := by linarith [entry_le B 0 0, entry_le B 1 1]
  have hBA : ‖B‖ ≤ ‖A‖ := by simpa [B, W_norm h] using (norm_mul_le (W r c) A)
  calc
    r * ‖B.trace‖ ≤ r * (2 * ‖A‖) := by gcongr; linarith
    _ = _ := by ring

lemma diff_at_W {r c : ℝ} (h : r^2 + c^2 = 1) :
    phi r c (W r c) - W r c 0 0 = (2 : ℂ) * r := by
  rw [diff_eq h, W_sq h]
  simp [Matrix.trace]
  ring

/-- The approximate retraction M₂(ℂ) → ℂ ⊕ ℂ.  Its first coordinate is
the vector functional at (c,r); its second is evaluation at e₂. -/
def E (r c : ℝ) : M₂ →L[ℂ] ℂ × ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun A => (phi r c A, A 1 1)
    map_add' := by
      intro A B
      apply Prod.ext
      · change phi r c (A + B) = phi r c A + phi r c B
        simp [phi, Matrix.add_apply]; ring
      · rfl
    map_smul' := by
      intro z A
      apply Prod.ext
      · change phi r c (z • A) = z * phi r c A
        simp [phi, Matrix.smul_apply]; ring
      · rfl }

/-- The usual conditional expectation to diagonal coordinates. -/
def P : M₂ →L[ℂ] ℂ × ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun A => (A 0 0, A 1 1)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Diagonal inclusion ℂ ⊕ ℂ ↪ M₂(ℂ). -/
def J : (ℂ × ℂ) →L[ℂ] M₂ := LinearMap.toContinuousLinearMap
  { toFun := fun z => !![z.1, 0; 0, z.2]
    map_add' := by
      intro z w
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    map_smul' := by
      intro z w
      ext i j
      fin_cases i <;> fin_cases j <;> simp }

lemma E_unital {r c : ℝ} (h : r^2 + c^2 = 1) : E r c 1 = 1 := by
  have hC : (r : ℂ)^2 + (c : ℂ)^2 = 1 := by exact_mod_cast h
  change (phi r c 1, (1 : M₂) 1 1) = (1, 1)
  congr 1
  simp [phi]
  linear_combination hC

open scoped ComplexOrder MatrixOrder in
lemma E_positive (r c : ℝ) {A : M₂} (hA : 0 ≤ A) : 0 ≤ E r c A := by
  change 0 ≤ (phi r c A, A 1 1)
  have hv := hA.posSemidef.dotProduct_mulVec_nonneg ![(c : ℂ), (r : ℂ)]
  exact ⟨by simpa [phi, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv,
    hA.posSemidef.diag_nonneg⟩

lemma norm_diff_apply (r c : ℝ) (A : M₂) :
    ‖(E r c - P) A‖ = ‖phi r c A - A 0 0‖ := by
  change ‖(phi r c A - A 0 0, A 1 1 - A 1 1)‖ = _
  simp

theorem full_norm {r c : ℝ} (hr : 0 ≤ r) (h : r^2 + c^2 = 1) :
    ‖E r c - P‖ = 2 * r := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro A
    rw [norm_diff_apply]
    exact diff_bound hr h A
  · have hw := (E r c - P).le_opNorm (W r c)
    rw [norm_diff_apply, diff_at_W h, W_norm h, mul_one, norm_mul] at hw
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] using hw

lemma diag_diff {r c : ℝ} (h : r^2 + c^2 = 1) (z : ℂ × ℂ) :
    ((E r c).comp J - ContinuousLinearMap.id ℂ (ℂ × ℂ)) z =
      ((r : ℂ)^2 * (z.2 - z.1), 0) := by
  have hC : (r : ℂ)^2 + (c : ℂ)^2 = 1 := by exact_mod_cast h
  apply Prod.ext
  · change phi r c !![z.1, 0; 0, z.2] - z.1 = _
    simp [phi]
    linear_combination z.1 * hC
  · change z.2 - z.2 = 0
    exact sub_self _

theorem diag_norm {r c : ℝ} (h : r^2 + c^2 = 1) :
    ‖(E r c).comp J - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖ = 2 * r^2 := by
  have hh : ‖(r : ℂ)^2‖ = r^2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    rw [diag_diff h]
    simp only [Prod.norm_mk, norm_zero, norm_mul, hh]
    rw [max_eq_left (by positivity)]
    calc
      r^2 * ‖z.2-z.1‖ ≤ r^2 * (‖z.2‖ + ‖z.1‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ r^2 * (‖z‖ + ‖z‖) := by gcongr; exacts [norm_snd_le z, norm_fst_le z]
      _ = _ := by ring
  · have hw := ((E r c).comp J - ContinuousLinearMap.id ℂ (ℂ × ℂ)).le_opNorm ((-1, 1) : ℂ × ℂ)
    rw [diag_diff h] at hw
    norm_num [norm_mul, hh, Prod.norm_mk] at hw
    linarith

open scoped ComplexOrder MatrixOrder in
/-- The exact square-root modulus is attained for every ε∈[0,2]. -/
theorem positive_unital_sharp_family (ε : ℝ) (h0 : 0 ≤ ε) (h2 : ε ≤ 2) :
    ∃ F : M₂ →L[ℂ] ℂ × ℂ, F 1 = 1 ∧
      (∀ A : M₂, 0 ≤ A → 0 ≤ F A) ∧
      ‖F.comp J - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖ = ε ∧
      ‖F - P‖ = Real.sqrt (2 * ε) := by
  let r := Real.sqrt (ε / 2)
  let c := Real.sqrt (1 - ε / 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = ε / 2 := Real.sq_sqrt (by linarith)
  have hc2 : c^2 = 1 - ε / 2 := Real.sq_sqrt (by linarith)
  have hu : r^2 + c^2 = 1 := by linarith
  refine ⟨E r c, E_unital hu, ?_, ?_, ?_⟩
  · exact fun _ hA => E_positive r c hA
  · rw [diag_norm hu, hr2]; ring
  · rw [full_norm hr hu]
    symm
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    nlinarith

@[simp] lemma J_apply (z : ℂ × ℂ) : J z = !![z.1,0;0,z.2] := rfl

/-- The diagonal coordinate inclusion used to measure defects is isometric. -/
lemma J_isometric (z : ℂ × ℂ) : ‖J z‖ = ‖z‖ := by
  have he : J z = Matrix.diagonal ![z.1,z.2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  rw [he, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
    intro i
    fin_cases i
    · exact norm_fst_le z
    · exact norm_snd_le z
  · rw [Prod.norm_def]
    exact max_le (norm_le_pi_norm ![z.1,z.2] 0) (norm_le_pi_norm ![z.1,z.2] 1)

@[simp] lemma P_apply (A : M₂) : P A = (A 0 0, A 1 1) := rfl

@[simp] lemma P_J (z : ℂ × ℂ) : P (J z) = z := by
  simp

/-- An exact bimodular retraction to the diagonal must be P. The diagonal
corner identity here is implied by ordinary left and right bimodularity. -/
theorem eq_P_of_corner_retraction (F : M₂ →L[ℂ] ℂ × ℂ)
    (fixes : ∀ z, F (J z) = z)
    (corner : ∀ z A, F (J z * A * J z) = z * F A * z) : F = P := by
  ext A
  · have hh : J (1,0) * A * J (1,0) = J (A 0 0,0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hc := congrArg Prod.fst (corner (1,0) A)
    rw [hh, fixes] at hc
    simpa using hc.symm
  · have hh : J (0,1) * A * J (0,1) = J (0,A 1 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hc := congrArg Prod.snd (corner (0,1) A)
    rw [hh, fixes] at hc
    simpa using hc.symm

#print axioms eq_P_of_corner_retraction


open scoped ComplexOrder MatrixOrder in
/-- A positive functional annihilating a projection ignores its multiples. -/
private lemma ignores_projection
    (F : M₂ →P[ℂ] ℂ) (q : M₂) (hstar : star q = q) (hsq : q*q=q)
    (hz : F q = 0) (A : M₂) : F A = F ((1-q)*A*(1-q)) := by
  have hL (B : M₂) : F (q*B) = 0 := by
    have he := PositiveLinearMap.norm_map_star_mul_sq_le F q B
    rw [hstar, hsq, hz, norm_zero, zero_mul] at he
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (F (q*B))])
  have hR (B : M₂) : F (B*q) = 0 := by
    have he := PositiveLinearMap.norm_map_star_mul_sq_le F (star B) q
    rw [star_star, hstar, hsq, hz, norm_zero, mul_zero] at he
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (F (B*q))])
  simp only [mul_sub, sub_mul, mul_one, one_mul, map_sub]
  simp only [hL, hR, sub_zero, sub_self]

private lemma J_idem (z : ℂ × ℂ) (h : z*z=z) : J z * J z = J z := by
  ext i j
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | exact h0 | exact h1

open scoped ComplexOrder MatrixOrder in
/-- The first diagonal character has exactly one positive extension to M₂. -/
theorem first_uep (F : M₂ →P[ℂ] ℂ) (h : ∀ z, F (J z) = z.1) (A : M₂) :
    F A = A 0 0 := by
  let q := J (0,1)
  have hs : star q = q := by
    change qᴴ = q
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q, Matrix.conjTranspose_apply]
  have h1 : (1-q)*A*(1-q) = J (A 0 0,0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [ignores_projection F q hs (J_idem _ (by ext <;> simp)) (h (0,1)) A, h1, h]

open scoped ComplexOrder MatrixOrder in
/-- The second diagonal character also has exactly one positive extension. -/
theorem second_uep (F : M₂ →P[ℂ] ℂ) (h : ∀ z, F (J z) = z.2) (A : M₂) :
    F A = A 1 1 := by
  let q := J (1,0)
  have hs : star q = q := by
    change qᴴ = q
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q, Matrix.conjTranspose_apply]
  have h1 : (1-q)*A*(1-q) = J (0,A 1 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [ignores_projection F q hs (J_idem _ (by ext <;> simp)) (h (1,0)) A, h1, h]

#print axioms first_uep
#print axioms second_uep

#print axioms positive_unital_sharp_family

end
end CartanSharp
