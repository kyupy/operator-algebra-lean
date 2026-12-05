import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CycleSix
open scoped InnerProductSpace BigOperators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem self_inner_one (u : H) (hu : ‖u‖ = 1) : ⟪u,u⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu]
  norm_num

/-- The signed three-edge version of the antipodal six-cycle spectral gap. -/
theorem signed_triangle_gap (u v w : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    3 / 2 ≤ (1 - ⟪u,v⟫_ℝ) + (1 - ⟪v,w⟫_ℝ) + (1 + ⟪w,u⟫_ℝ) := by
  have h := real_inner_self_nonneg (x := u - v + w)
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    self_inner_one u hu, self_inner_one v hv, self_inner_one w hw] at h
  linarith [real_inner_comm u v, real_inner_comm v w, real_inner_comm w u]

/-- For three unit vectors and radii at least r, the antipodal discrete
Laplacian controls 3r on the first half of the cycle. -/
theorem radial_laplacian_bound (u v w : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (a b c r : ℝ) (hr : 0 ≤ r) (ha : r ≤ a)
    (hb : r ≤ b) (hc : r ≤ c) :
    3 * r ≤ ‖b • v - c • w - (2 : ℝ) • (a • u)‖ +
      ‖c • w + a • u - (2 : ℝ) • (b • v)‖ +
      ‖-(a • u) + b • v - (2 : ℝ) • (c • w)‖ := by
  let L₀ := b • v - c • w - (2 : ℝ) • (a • u)
  let L₁ := c • w + a • u - (2 : ℝ) • (b • v)
  let L₂ := -(a • u) + b • v - (2 : ℝ) • (c • w)
  change 3 * r ≤ ‖L₀‖ + ‖L₁‖ + ‖L₂‖
  have huv : 0 ≤ 1 - ⟪u,v⟫_ℝ := by
    linarith [real_inner_le_norm u v, show ‖u‖ * ‖v‖ = 1 by rw [hu, hv, mul_one]]
  have hvw : 0 ≤ 1 - ⟪v,w⟫_ℝ := by
    linarith [real_inner_le_norm v w, show ‖v‖ * ‖w‖ = 1 by rw [hv, hw, mul_one]]
  have hwu : 0 ≤ 1 + ⟪w,u⟫_ℝ := by
    have hh := abs_real_inner_le_norm w u
    rw [hw, hu, mul_one] at hh
    linarith [(abs_le.mp hh).1]
  have h₀ : -⟪u,L₀⟫_ℝ ≤ ‖L₀‖ := by
    have hh := abs_real_inner_le_norm u L₀
    rw [hu, one_mul] at hh
    linarith [(abs_le.mp hh).1]
  have h₁ : -⟪v,L₁⟫_ℝ ≤ ‖L₁‖ := by
    have hh := abs_real_inner_le_norm v L₁
    rw [hv, one_mul] at hh
    linarith [(abs_le.mp hh).1]
  have h₂ : -⟪w,L₂⟫_ℝ ≤ ‖L₂‖ := by
    have hh := abs_real_inner_le_norm w L₂
    rw [hw, one_mul] at hh
    linarith [(abs_le.mp hh).1]
  have hmain : -(⟪u,L₀⟫_ℝ + ⟪v,L₁⟫_ℝ + ⟪w,L₂⟫_ℝ) =
      (a+b) * (1 - ⟪u,v⟫_ℝ) + (b+c) * (1 - ⟪v,w⟫_ℝ) +
      (c+a) * (1 + ⟪w,u⟫_ℝ) := by
    simp only [L₀, L₁, L₂, inner_add_right, inner_sub_right, real_inner_smul_right,
      inner_neg_right, self_inner_one u hu, self_inner_one v hv, self_inner_one w hw]
    rw [real_inner_comm v u, real_inner_comm u w, real_inner_comm w v]
    ring
  calc
    3 * r = (2 * r) * (3 / 2) := by ring
    _ ≤ (2 * r) * ((1 - ⟪u,v⟫_ℝ) + (1 - ⟪v,w⟫_ℝ) + (1 + ⟪w,u⟫_ℝ)) :=
      mul_le_mul_of_nonneg_left (signed_triangle_gap u v w hu hv hw) (by positivity)
    _ ≤ (a+b) * (1 - ⟪u,v⟫_ℝ) + (b+c) * (1 - ⟪v,w⟫_ℝ) + (c+a) * (1 + ⟪w,u⟫_ℝ) := by
      rw [mul_add, mul_add]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (show 2*r ≤ a+b by linarith) huv)
        (mul_le_mul_of_nonneg_right (show 2*r ≤ b+c by linarith) hvw))
        (mul_le_mul_of_nonneg_right (show 2*r ≤ c+a by linarith) hwu)
    _ = -(⟪u,L₀⟫_ℝ + ⟪v,L₁⟫_ℝ + ⟪w,L₂⟫_ℝ) := hmain.symm
    _ ≤ _ := by linarith

private theorem unit_decomp (v : H) (hv : 0 < ‖v‖) :
    ∃ u : H, ‖u‖ = 1 ∧ v = ‖v‖ • u := by
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  · rw [smul_smul, mul_inv_cancel₀ hv.ne', one_smul]

/-- The first-half signed Laplacian of the three antipodal convolution vectors
is exactly one third of the three paired coefficient differences. -/
theorem convolution_radius (v₀ v₁ v₂ : H)
    (h : ‖v₀‖ + ‖v₁‖ + ‖v₂‖ ≤ 1) :
    let b₀ := (-1/4 : ℝ) • v₀ - (1/12 : ℝ) • v₁ + (1/12 : ℝ) • v₂
    let b₁ := (-1/12 : ℝ) • v₀ - (1/4 : ℝ) • v₁ - (1/12 : ℝ) • v₂
    let b₂ := (1/12 : ℝ) • v₀ - (1/12 : ℝ) • v₁ - (1/4 : ℝ) • v₂
    min ‖b₀‖ (min ‖b₁‖ ‖b₂‖) ≤ 1 / 9 := by
  dsimp
  let b₀ := (-1/4 : ℝ) • v₀ - (1/12 : ℝ) • v₁ + (1/12 : ℝ) • v₂
  let b₁ := (-1/12 : ℝ) • v₀ - (1/4 : ℝ) • v₁ - (1/12 : ℝ) • v₂
  let b₂ := (1/12 : ℝ) • v₀ - (1/12 : ℝ) • v₁ - (1/4 : ℝ) • v₂
  let r := min ‖b₀‖ (min ‖b₁‖ ‖b₂‖)
  change r ≤ 1 / 9
  by_contra! hbig
  have hr : 0 < r := by linarith
  have hr₀ : r ≤ ‖b₀‖ := min_le_left _ _
  have hr₁ : r ≤ ‖b₁‖ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₂ : r ≤ ‖b₂‖ := (min_le_right _ _).trans (min_le_right _ _)
  have e₀ : b₁ - b₂ - (2 : ℝ) • b₀ = (1/3 : ℝ) • v₀ := by
    dsimp [b₀, b₁, b₂]
    module
  have e₁ : b₂ + b₀ - (2 : ℝ) • b₁ = (1/3 : ℝ) • v₁ := by
    dsimp [b₀, b₁, b₂]
    module
  have e₂ : -b₀ + b₁ - (2 : ℝ) • b₂ = (1/3 : ℝ) • v₂ := by
    dsimp [b₀, b₁, b₂]
    module
  obtain ⟨u, hu, hbu⟩ := unit_decomp b₀ (hr.trans_le hr₀)
  obtain ⟨v, hv, hbv⟩ := unit_decomp b₁ (hr.trans_le hr₁)
  obtain ⟨w, hw, hbw⟩ := unit_decomp b₂ (hr.trans_le hr₂)
  have hl := radial_laplacian_bound u v w hu hv hw ‖b₀‖ ‖b₁‖ ‖b₂‖ r hr.le hr₀ hr₁ hr₂
  rw [← hbu, ← hbv, ← hbw, e₀, e₁, e₂] at hl
  have hthird : ‖(1/3 : ℝ)‖ = 1 / 3 := by norm_num [Real.norm_eq_abs, abs_of_nonneg]
  simp only [norm_smul, hthird] at hl
  linarith

#print axioms signed_triangle_gap
#print axioms radial_laplacian_bound
#print axioms convolution_radius

/-- Distance on the six cycle, with each edge of length 1/6. -/
noncomputable def distance (i j : Fin 6) : ℝ :=
  ((min (i.val - j.val + (j.val - i.val)) (6 - (i.val - j.val + (j.val - i.val))) : ℕ) : ℝ) / 6

theorem distance_opposite (i j : Fin 6) : distance i j + distance (i + 3) j = 1 / 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [distance, Fin.add_def]

/-- The off-diagonal/Bloch part of the ith cost. -/
noncomputable def vecCost (v : Fin 6 → H) (i : Fin 6) : H := ∑ j, distance i j • v j

private theorem vecCost_center (v : Fin 6 → H) (hv : ∑ j, v j = 0) (i : Fin 6) :
    vecCost v i = ∑ j, (distance i j - 1/4) • v j := by
  simp [vecCost, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hv]

theorem vecCost_opposite (v : Fin 6 → H) (hv : ∑ j, v j = 0) (i : Fin 6) :
    vecCost v (i + 3) = -vecCost v i := by
  rw [← add_eq_zero_iff_eq_neg, vecCost, vecCost, ← Finset.sum_add_distrib]
  simp_rw [← add_smul, add_comm (distance (i + 3) _), distance_opposite]
  rw [← Finset.smul_sum, hv, smul_zero]

theorem exists_small_vecCost (weights : Fin 6 → ℝ) (v : Fin 6 → H)
    (hweight : ∑ j, weights j = 1) (hv : ∑ j, v j = 0)
    (hdom : ∀ j, ‖v j‖ ≤ weights j) :
    ∃ i : Fin 6, ‖vecCost v i‖ ≤ 1/9 := by
  let p := v 0 - v 3
  let q := v 1 - v 4
  let s := v 2 - v 5
  have hn : ‖p‖ + ‖q‖ + ‖s‖ ≤ 1 := by
    have hweight' : weights 0 + weights 1 + weights 2 + weights 3 + weights 4 + weights 5 = 1 := by
      simpa [Fin.sum_univ_succ, add_assoc] using hweight
    dsimp only [p, q, s]
    linarith [hdom 0, hdom 1, hdom 2, hdom 3, hdom 4, hdom 5,
      norm_sub_le (v 0) (v 3), norm_sub_le (v 1) (v 4), norm_sub_le (v 2) (v 5)]
  have h₀ : vecCost v 0 = (-1/4 : ℝ) • p - (1/12 : ℝ) • q + (1/12 : ℝ) • s := by
    rw [vecCost_center v hv]
    norm_num [p, q, s, distance, Fin.sum_univ_succ]
    module
  have h₁ : vecCost v 1 = (-1/12 : ℝ) • p - (1/4 : ℝ) • q - (1/12 : ℝ) • s := by
    rw [vecCost_center v hv]
    norm_num [p, q, s, distance, Fin.sum_univ_succ]
    module
  have h₂ : vecCost v 2 = (1/12 : ℝ) • p - (1/12 : ℝ) • q - (1/4 : ℝ) • s := by
    rw [vecCost_center v hv]
    norm_num [p, q, s, distance, Fin.sum_univ_succ]
    module
  have hb := convolution_radius p q s hn
  dsimp only at hb
  rw [← h₀, ← h₁, ← h₂, min_le_iff, min_le_iff] at hb
  rcases hb with hb | hb | hb
  · exact ⟨0, hb⟩
  · exact ⟨1, hb⟩
  · exact ⟨2, hb⟩

/-- Cost of a real Bloch effect family, with input states given by vectors in
the closed unit ball. This is a real inner-product theorem, not an assertion
about complete positivity of maps of C*-algebras. -/
noncomputable def expectedCost (weights : Fin 6 → ℝ) (v states : Fin 6 → H) (i : Fin 6) : ℝ :=
  ∑ j, distance i j * (weights j + ⟪v j, states i⟫_ℝ)

private theorem expectedCost_split (weights : Fin 6 → ℝ) (v states : Fin 6 → H) (i : Fin 6) :
    expectedCost weights v states i =
      (∑ j, distance i j * weights j) + ⟪vecCost v i, states i⟫_ℝ := by
  simp only [expectedCost, vecCost, mul_add, Finset.sum_add_distrib, sum_inner, real_inner_smul_left]

/-- Every real Bloch factorization has a row of expected cost at least 5/36. -/
theorem real_bloch_lower_bound (weights : Fin 6 → ℝ) (v states : Fin 6 → H)
    (hweight : ∑ j, weights j = 1) (hv : ∑ j, v j = 0)
    (hdom : ∀ j, ‖v j‖ ≤ weights j) (hstate : ∀ i, ‖states i‖ ≤ 1) :
    ∃ i : Fin 6, 5 / 36 ≤ expectedCost weights v states i := by
  obtain ⟨i, hi⟩ := exists_small_vecCost weights v hweight hv hdom
  have hpair : ((∑ j, distance i j * weights j) +
      ∑ j, distance (i+3) j * weights j) = 1 / 2 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← add_mul, distance_opposite]
    rw [← Finset.mul_sum, hweight, mul_one]
  have hlower (b z : H) (hz : ‖z‖ ≤ 1) : -‖b‖ ≤ ⟪b, z⟫_ℝ := by
    have h₁ := (abs_le.mp (abs_real_inner_le_norm b z)).1
    have h₂ := mul_le_mul_of_nonneg_left hz (norm_nonneg b)
    linarith
  have h₀ := hlower (vecCost v i) (states i) (hstate i)
  have h₁ := hlower (vecCost v (i+3)) (states (i+3)) (hstate (i+3))
  rw [vecCost_opposite v hv i, norm_neg] at h₁
  have hs : 5 / 18 ≤ expectedCost weights v states i + expectedCost weights v states (i+3) := by
    rw [expectedCost_split, expectedCost_split, vecCost_opposite v hv i]
    linarith
  by_cases h : 5 / 36 ≤ expectedCost weights v states i
  · exact ⟨i,h⟩
  · exact ⟨i+3, by linarith⟩

#print axioms distance_opposite
#print axioms exists_small_vecCost
#print axioms real_bloch_lower_bound


/-- Six equally spaced unit vectors, written in two real coordinates. -/
noncomputable def hexagon (i : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  (![!₂[1, 0], !₂[1/2, Real.sqrt 3/2], !₂[-1/2, Real.sqrt 3/2], !₂[-1, 0],
    !₂[-1/2, -Real.sqrt 3/2], !₂[1/2, -Real.sqrt 3/2]] :
    Fin 6 → EuclideanSpace ℝ (Fin 2)) i

noncomputable def fourierWeights (_ : Fin 6) : ℝ := 1/6

noncomputable def fourierVectors (i : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  (1/6 : ℝ) • hexagon i

private theorem hexagon_unit (i : Fin 6) : ‖hexagon i‖ = 1 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> norm_num [hexagon, Fin.sum_univ_succ] <;> nlinarith

theorem fourierWeights_sum : ∑ j, fourierWeights j = 1 := by
  norm_num [fourierWeights, Fin.sum_univ_succ]

theorem fourierVectors_sum : ∑ j, fourierVectors j = 0 := by
  ext i
  fin_cases i <;> norm_num [fourierVectors, hexagon, Fin.sum_univ_succ]; ring

theorem fourierVectors_norm (j : Fin 6) : ‖fourierVectors j‖ = fourierWeights j := by
  rw [fourierVectors, norm_smul, hexagon_unit, fourierWeights]
  norm_num [Real.norm_eq_abs]

theorem fourierStates_unit (j : Fin 6) : ‖hexagon j‖ = 1 := hexagon_unit j

/-- Pairwise probabilities for the attaining real Bloch construction. -/
theorem fourier_probability (i j : Fin 6) :
    fourierWeights j + ⟪fourierVectors j, hexagon i⟫_ℝ =
      (![1/3, 1/4, 1/12, 0, 1/12, 1/4] : Fin 6 → ℝ) (j - i) := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  rw [fourierVectors, real_inner_smul_left, PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [fourierWeights, hexagon, Fin.sum_univ_succ, Fin.sub_def, RCLike.inner_apply] <;>
    nlinarith

/-- Every row of the Fourier construction has cost exactly 5/36. -/
theorem real_bloch_attaining (i : Fin 6) :
    expectedCost fourierWeights fourierVectors hexagon i = 5/36 := by
  simp only [expectedCost, fourier_probability]
  fin_cases i <;> norm_num [distance, Fin.sum_univ_succ, Fin.sub_def]

/-- One classical latent probability distribution, evaluated at an input. -/
noncomputable def rowCost (weights : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  ∑ j, distance i j * weights j

/-- Factorization of a stochastic 6-by-6 matrix through a classical two-point system. -/
noncomputable def twoPointCost (fst snd mix : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  mix i * rowCost fst i + (1 - mix i) * rowCost snd i

private theorem cost_pair_le (weights : Fin 6 → ℝ)
    (hw : ∀ j, 0 ≤ weights j) (hsum : ∑ j, weights j = 1) (a b : Fin 6)
    (hd : ∀ j, (1/3 : ℝ) ≤ distance a j + distance b j) :
    1/3 ≤ rowCost weights a + rowCost weights b := by
  simp only [rowCost, ← Finset.sum_add_distrib, ← add_mul]
  calc
    _ = ∑ j, (1/3 : ℝ) * weights j := by rw [← Finset.mul_sum, hsum, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hd j) (hw j)

/-- The three alternating vertices 0, 2, 4 force a classical two-point
factorization to have a row of cost at least 1/6. -/
theorem classical_two_point_lower_bound (fst snd mix : Fin 6 → ℝ)
    (hf : ∀ j, 0 ≤ fst j) (hs : ∀ j, 0 ≤ snd j)
    (hfsum : ∑ j, fst j = 1) (hssum : ∑ j, snd j = 1)
    (hm : ∀ i, 0 ≤ mix i ∧ mix i ≤ 1) :
    ∃ i : Fin 6, 1/6 ≤ twoPointCost fst snd mix i := by
  by_contra! bad
  have fast (i : Fin 6) : rowCost fst i < 1/6 ∨ rowCost snd i < 1/6 := by
    by_contra! h
    have h₀ := mul_le_mul_of_nonneg_left h.1 (hm i).1
    have h₁ := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr (hm i).2)
    have hb := bad i
    dsimp only [twoPointCost] at hb
    linarith
  have t₀ (j : Fin 6) : (1/3 : ℝ) ≤ distance 0 j + distance 2 j := by
    fin_cases j <;> norm_num [distance]
  have t₁ (j : Fin 6) : (1/3 : ℝ) ≤ distance 0 j + distance 4 j := by
    fin_cases j <;> norm_num [distance]
  have t₂ (j : Fin 6) : (1/3 : ℝ) ≤ distance 2 j + distance 4 j := by
    fin_cases j <;> norm_num [distance]
  have f₀ := cost_pair_le fst hf hfsum 0 2 t₀
  have f₁ := cost_pair_le fst hf hfsum 0 4 t₁
  have f₂ := cost_pair_le fst hf hfsum 2 4 t₂
  have s₀ := cost_pair_le snd hs hssum 0 2 t₀
  have s₁ := cost_pair_le snd hs hssum 0 4 t₁
  have s₂ := cost_pair_le snd hs hssum 2 4 t₂
  rcases fast 0 with h0 | h0 <;> rcases fast 2 with h2 | h2 <;>
    rcases fast 4 with h4 | h4 <;> linarith

noncomputable def classicalFst : Fin 6 → ℝ := ![1,0,0,0,0,0]
noncomputable def classicalSnd : Fin 6 → ℝ := ![0,0,0,1,0,0]
noncomputable def classicalMix : Fin 6 → ℝ := ![1,1,0,0,0,1]

theorem classical_two_point_attaining :
    (∀ j, 0 ≤ classicalFst j ∧ 0 ≤ classicalSnd j) ∧
    (∑ j, classicalFst j = 1) ∧ (∑ j, classicalSnd j = 1) ∧
    (∀ i, 0 ≤ classicalMix i ∧ classicalMix i ≤ 1) ∧
    (∀ i, twoPointCost classicalFst classicalSnd classicalMix i ≤ 1/6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [classicalFst, classicalSnd]
  · norm_num [classicalFst, Fin.sum_univ_succ]
  · norm_num [classicalSnd, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [classicalMix]
  · intro i
    fin_cases i <;> norm_num [twoPointCost, rowCost, classicalFst, classicalSnd,
      classicalMix, distance, Fin.sum_univ_succ]

#print axioms fourier_probability
#print axioms real_bloch_attaining
#print axioms classical_two_point_lower_bound
#print axioms classical_two_point_attaining

end CycleSix

