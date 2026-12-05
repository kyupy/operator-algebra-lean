import CycleSix
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Pi

namespace CycleSix
open scoped BigOperators CStarAlgebra ComplexOrder

/-- A real test function that is 1-Lipschitz on the six-cycle. -/
def IsCycleLipschitz (f : Fin 6 → ℝ) : Prop :=
  ∀ i j, |f j - f i| ≤ distance i j

theorem distance_nonnegative (i j : Fin 6) : 0 ≤ distance i j := by
  unfold distance
  positivity

theorem distance_self (i : Fin 6) : distance i i = 0 := by
  simp [distance]

theorem distance_function_lipschitz (i : Fin 6) : IsCycleLipschitz (distance i) := by
  intro a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [distance, abs_of_nonneg, abs_of_nonpos]

/-- For a stochastic row at i, every real 1-Lipschitz observable has error
bounded by the expected distance of that row. -/
theorem lipschitz_error_le_rowCost (weights : Fin 6 → ℝ)
    (hw : ∀ j, 0 ≤ weights j) (hs : ∑ j, weights j = 1)
    (f : Fin 6 → ℝ) (hf : IsCycleLipschitz f) (i : Fin 6) :
    |(∑ j, weights j * f j) - f i| ≤ rowCost weights i := by
  have he : (∑ j, weights j * f j) - f i =
      ∑ j, weights j * (f j - f i) := by
    simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
  rw [he]
  calc
    _ ≤ ∑ j, |weights j * (f j - f i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hw j), mul_comm (distance i j)]
      exact mul_le_mul_of_nonneg_left (hf i j) (hw j)

/-- The distance from i attains the expected row error. -/
theorem lipschitz_error_attained (weights : Fin 6 → ℝ) (hw : ∀ j, 0 ≤ weights j)
    (i : Fin 6) : ∃ f : Fin 6 → ℝ, IsCycleLipschitz f ∧
      |(∑ j, weights j * f j) - f i| = rowCost weights i := by
  refine ⟨distance i, distance_function_lipschitz i, ?_⟩
  rw [distance_self, sub_zero, abs_of_nonneg]
  · simp [rowCost, mul_comm]
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (distance_nonnegative i j)

/-- The basis vector for the jth outcome of a finite diagonal algebra. -/
def coordinate {n : ℕ} (j : Fin n) : Fin n → ℂ := Pi.single j 1

theorem coordinate_nonnegative {n : ℕ} (j : Fin n) : 0 ≤ coordinate j := by
  intro k
  by_cases h : k = j
  · subst k
    simp [coordinate]
  · simp [coordinate, Pi.single_eq_of_ne h]

private theorem coordinate_sum {n : ℕ} : ∑ j : Fin n, coordinate j = (1 : Fin n → ℂ) := by
  ext j
  simp [coordinate]

/-- Stochastic matrix attached to a positive linear map between finite diagonals. -/
noncomputable def transition {n m : ℕ} (A : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (i : Fin m) (j : Fin n) : ℝ := (A (coordinate j) i).re

theorem transition_nonnegative {n m : ℕ} (A : (Fin n → ℂ) →CP (Fin m → ℂ))
    (i : Fin m) (j : Fin n) : 0 ≤ transition A.toLinearMap i j :=
  (Complex.nonneg_iff.mp ((map_nonneg A (coordinate_nonnegative j)) i)).1

private theorem transition_im_zero {n m : ℕ} (A : (Fin n → ℂ) →CP (Fin m → ℂ))
    (i : Fin m) (j : Fin n) : (A (coordinate j) i).im = 0 :=
  (Complex.nonneg_iff.mp ((map_nonneg A (coordinate_nonnegative j)) i)).2.symm

theorem transition_sum {n m : ℕ} (A : (Fin n → ℂ) →CP (Fin m → ℂ))
    (hA : A 1 = 1) (i : Fin m) : ∑ j, transition A.toLinearMap i j = 1 := by
  have he : ∑ j : Fin n, A (coordinate j) = 1 := by
    rw [← map_sum, coordinate_sum, hA]
  have hi := congrFun he i
  rw [Finset.sum_apply] at hi
  change ∑ j : Fin n, A (coordinate j) i = 1 at hi
  have hh := congrArg Complex.re hi
  simp only [Complex.re_sum, Complex.one_re] at hh
  calc
    _ = ∑ j : Fin n, (A (coordinate j) i).re := by
      apply Finset.sum_congr rfl
      intro j _
      rfl
    _ = _ := hh

theorem finite_diagonal_expansion {n m : ℕ} (A : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (f : Fin n → ℂ) (i : Fin m) :
    A f i = ∑ j, f j * (A (coordinate j) i) := by
  have hf : (∑ j, f j • coordinate j) = f := by
    ext i
    simp [coordinate, Pi.single_apply]
  have h := congrArg (fun g => A g i) hf
  simpa only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] using h.symm

theorem finite_real_expansion {n m : ℕ} (A : (Fin n → ℂ) →CP (Fin m → ℂ))
    (f : Fin n → ℝ) (i : Fin m) :
    (A (fun j => (f j : ℂ)) i).re = ∑ j, transition A.toLinearMap i j * f j := by
  have h := finite_diagonal_expansion A.toLinearMap (fun j => (f j : ℂ)) i
  change A (fun j => (f j : ℂ)) i = _ at h
  rw [h]
  simp [transition, Complex.mul_re, mul_comm]

/-- Evaluation of a UCP map on the distance-from-i tests characterizes its
Lipschitz defect. This also serves as a common interface for nonclassical
factorizations whose composite lands in the finite diagonal. -/
theorem cp_lipschitz_iff_coordinate_cost (A : (Fin 6 → ℂ) →CP (Fin 6 → ℂ))
    (hA : A 1 = 1) (ε : ℝ) :
    (∀ i (f : Fin 6 → ℝ), IsCycleLipschitz f →
      |(A (fun j => (f j : ℂ)) i).re - f i| ≤ ε) ↔
    (∀ i, rowCost (transition A.toLinearMap i) i ≤ ε) := by
  constructor
  · intro h i
    obtain ⟨f, hf, he⟩ := lipschitz_error_attained _ (transition_nonnegative A i) i
    rw [← he, ← finite_real_expansion A f i]
    exact h i f hf
  · intro h i f hf
    rw [finite_real_expansion A f i]
    exact (lipschitz_error_le_rowCost _ (transition_nonnegative A i) (transition_sum A hA i)
      f hf i).trans (h i)

/-- Evaluating a composition through the two-point diagonal is exactly the
convex combination of the two classical row costs. -/
theorem classical_cp_cost_eq (A : (Fin 6 → ℂ) →CP (Fin 2 → ℂ))
    (B : (Fin 2 → ℂ) →CP (Fin 6 → ℂ)) (hB : B 1 = 1) (i : Fin 6) :
    (B (A (fun j => (distance i j : ℂ))) i).re =
      twoPointCost (transition A.toLinearMap 0) (transition A.toLinearMap 1)
        (fun k => transition B.toLinearMap k 0) i := by
  have hAreal (k : Fin 2) :
      (A (fun j => (distance i j : ℂ)) k).re = rowCost (transition A.toLinearMap k) i := by
    simpa only [rowCost, mul_comm] using finite_real_expansion A (distance i) k
  have him (k : Fin 2) : (B.toLinearMap (coordinate k) i).im = 0 := transition_im_zero B i k
  have hre (k : Fin 2) :
      (B.toLinearMap (coordinate k) i).re = transition B.toLinearMap i k := rfl
  have hsum := transition_sum B hB i
  simp only [Fin.sum_univ_two] at hsum
  have hsecond : transition B.toLinearMap i 1 = 1 - transition B.toLinearMap i 0 := by linarith
  have h := finite_diagonal_expansion B.toLinearMap (A (fun j => (distance i j : ℂ))) i
  change B _ _ = _ at h
  rw [h]
  simp only [Fin.sum_univ_two, Complex.add_re, Complex.mul_re, him, mul_zero, sub_zero,
    hAreal, hre, hsecond, twoPointCost]
  ring

/-- An actual unital CP factorization through C² has Lipschitz diagonal
defect at least 1/6, witnessed by a distance function. -/
theorem classical_ucp_lipschitz_lower (A : (Fin 6 → ℂ) →CP (Fin 2 → ℂ))
    (B : (Fin 2 → ℂ) →CP (Fin 6 → ℂ)) (hA : A 1 = 1) (hB : B 1 = 1) :
    ∃ i : Fin 6, ∃ f : Fin 6 → ℝ, IsCycleLipschitz f ∧
      1/6 ≤ |(B (A (fun j => (f j : ℂ))) i).re - f i| := by
  obtain ⟨i, hi⟩ := classical_two_point_lower_bound
    (transition A.toLinearMap 0) (transition A.toLinearMap 1)
    (fun k => transition B.toLinearMap k 0)
    (transition_nonnegative A 0) (transition_nonnegative A 1)
    (transition_sum A hA 0) (transition_sum A hA 1) (fun i => by
      refine ⟨transition_nonnegative B i 0, ?_⟩
      have hs := transition_sum B hB i
      simp only [Fin.sum_univ_two] at hs
      linarith [transition_nonnegative B i 1])
  refine ⟨i, distance i, distance_function_lipschitz i, ?_⟩
  rw [distance_self, sub_zero, classical_cp_cost_eq A B hB]
  exact hi.trans (le_abs_self _)

/-- Reindexing functions is a unital *-homomorphism. -/
noncomputable def pullback {n m : ℕ} (f : Fin m → Fin n) :
    (Fin n → ℂ) →⋆ₐ[ℂ] (Fin m → ℂ) where
  toFun g := g ∘ f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Actual unital CP maps attaining the classical bound by using the two
opposite centers and the deterministic nearest-center assignment. -/
theorem classical_ucp_lipschitz_attaining :
    ∃ A : (Fin 6 → ℂ) →CP (Fin 2 → ℂ),
    ∃ B : (Fin 2 → ℂ) →CP (Fin 6 → ℂ),
      A 1 = 1 ∧ B 1 = 1 ∧ ∀ i (f : Fin 6 → ℝ), IsCycleLipschitz f →
        |(B (A (fun j => (f j : ℂ))) i).re - f i| ≤ 1/6 := by
  let centers : Fin 2 → Fin 6 := ![0, 3]
  let assignment : Fin 6 → Fin 2 := ![0, 0, 1, 1, 1, 0]
  let A : (Fin 6 → ℂ) →CP (Fin 2 → ℂ) := (pullback centers)
  let B : (Fin 2 → ℂ) →CP (Fin 6 → ℂ) := (pullback assignment)
  refine ⟨A, B, rfl, rfl, ?_⟩
  intro i f hf
  change |f (centers (assignment i)) - f i| ≤ 1/6
  refine (hf i _).trans ?_
  fin_cases i <;> norm_num [distance, centers, assignment]

#print axioms lipschitz_error_le_rowCost
#print axioms lipschitz_error_attained
#print axioms cp_lipschitz_iff_coordinate_cost
#print axioms classical_ucp_lipschitz_lower
#print axioms classical_ucp_lipschitz_attaining
end CycleSix
