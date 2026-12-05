import BlochSix
import ClassicalUCP

set_option autoImplicit false

open scoped ComplexOrder BigOperators CStarAlgebra Matrix.Norms.L2Operator MatrixOrder
open Matrix
namespace BlochSix

noncomputable def cycleTest (i : Fin 6) (j : Fin 6) : ℂ := CycleSix.distance i j

/-- True unital CP maps through (M₂(ℂ)) have a cycle-distance test with
pointwise error at least 5/36. -/
theorem qubit_cycle_lower (φ : (Fin 6 → ℂ) →CP M₂)
    (ψ : M₂ →CP (Fin 6 → ℂ)) (hφ : φ 1 = 1) (hψ : ψ 1 = 1) :
    ∃ i : Fin 6, (5/36 : ℝ) ≤ (ψ (φ (cycleTest i)) i).re := by
  classical
  rcases effects_of_ucp φ hφ with ⟨hp, hE⟩
  choose u hu using fun j ↦ exists_blochLinear_of_isHermitian _ (hp j).isHermitian
  have hsum : (∑ j : Fin 6, u j) = ((1 : ℝ), (0 : R₃)) := by
    apply blochLinear_injective
    rw [map_sum, blochLinear_scalar]
    simp only [Complex.ofReal_one, one_smul]
    simpa only [← hu] using hE
  have hw : ∑ j : Fin 6, (u j).1 = 1 := by
    simpa only [Prod.fst_sum] using congrArg Prod.fst hsum
  have hv : ∑ j : Fin 6, (u j).2 = 0 := by
    simpa only [Prod.snd_sum] using congrArg Prod.snd hsum
  have hdom (j : Fin 6) : ‖(u j).2‖ ≤ (u j).1 := by
    exact (blochLinear_psd_iff _).mp (hu j ▸ hp j)
  obtain ⟨i, hi⟩ := CycleSix.exists_small_vecCost (fun j ↦ (u j).1)
    (fun j ↦ (u j).2) hw hv hdom
  let t (k : Fin 6) : ℝ := ∑ j, CycleSix.distance k j * (u j).1
  let b (k : Fin 6) : R₃ := CycleSix.vecCost (fun j ↦ (u j).2) k
  have hpart (k : Fin 6) : φ (cycleTest k) = blochLinear (t k, b k) := by
    rw [from_effects]
    have hulp : (t k, b k) = ∑ j : Fin 6, CycleSix.distance k j • u j := by
      apply Prod.ext <;> simp [t, b, CycleSix.vecCost, Prod.fst_sum, Prod.snd_sum]
    rw [hulp, map_sum]
    simp only [← hu, map_smul, cycleTest, Complex.coe_smul]
  have hto (k : Fin 6) : t k + t (k+3) = 1/2 := by
    simp only [t, ← Finset.sum_add_distrib, ← add_mul, CycleSix.distance_opposite,
      ← Finset.mul_sum, hw, mul_one]
  have hbo : b (i+3) = -b i := CycleSix.vecCost_opposite _ hv i
  have hrow (k : Fin 6) : t k - ‖b k‖ ≤ (ψ (φ (cycleTest k)) k).re := by
    have h := eval_ge_bloch_low ψ 1 hψ (t k, b k)
    rw [← hpart] at h
    have hk := Complex.le_def.mp (h k)
    simpa using hk.1
  have h0 := hrow i
  have h1 := hrow (i+3)
  rw [hbo, norm_neg] at h1
  change ‖b i‖ ≤ 1/9 at hi
  by_cases hi' : (5/36 : ℝ) ≤ (ψ (φ (cycleTest i)) i).re
  · exact ⟨i, hi'⟩
  · exact ⟨i+3, by linarith [hto i]⟩

/-- Genuine unital CP factorizations through M₂ have scalar Lipschitz defect
at least 5/36, witnessed by a distance function. -/
theorem qubit_cycle_lipschitz_lower (φ : (Fin 6 → ℂ) →CP M₂)
    (ψ : M₂ →CP (Fin 6 → ℂ)) (hφ : φ 1 = 1) (hψ : ψ 1 = 1) :
    ∃ i : Fin 6, ∃ f : Fin 6 → ℝ, CycleSix.IsCycleLipschitz f ∧
      (5/36 : ℝ) ≤ |(ψ (φ (fun j => (f j : ℂ))) i).re - f i| := by
  obtain ⟨i, hi⟩ := qubit_cycle_lower φ ψ hφ hψ
  refine ⟨i, CycleSix.distance i, CycleSix.distance_function_lipschitz i, ?_⟩
  rw [CycleSix.distance_self, sub_zero]
  exact hi.trans (le_abs_self _)

#print axioms qubit_cycle_lipschitz_lower

end BlochSix
