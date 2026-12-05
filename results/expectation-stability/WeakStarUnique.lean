import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.FunProp

/-! Banach–Alaoglu passage from approximate restrictions to a unique state
extension. The estimate here is in the true strong dual norm, even though the
compactness argument runs in the weak-star topology. -/
namespace CartanSharp

open Set Filter
open scoped Topology ComplexOrder

variable {A B ι : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [One A] [LE A]

/-- Norm-bounded normalized positive functionals whose restrictions converge
pointwise to χ and which lie R-close to φ force the unique state extension
of χ to lie R-close to φ. No sequential compactness assumption is used. -/
theorem unique_extension_distance_of_net
    (j : B → A) (χ : B → ℂ) (φ η : StrongDual ℂ A) (R : ℝ)
    (L : Filter ι) [NeBot L] (s : ι → StrongDual ℂ A)
    (hsnorm : ∀ i, ‖s i‖ ≤ 1)
    (hsunit : ∀ i, s i 1 = 1)
    (hspos : ∀ i a, 0 ≤ a → 0 ≤ s i a)
    (hsclose : ∀ i, ‖s i - φ‖ ≤ R)
    (hsconv : ∀ b, Tendsto (fun i => s i (j b)) L (𝓝 (χ b)))
    (unique : ∀ ν : StrongDual ℂ A, ‖ν‖ ≤ 1 → ν 1 = 1 →
      (∀ a, 0 ≤ a → 0 ≤ ν a) → (∀ b, ν (j b) = χ b) → ν = η) :
    ‖η - φ‖ ≤ R := by
  let w : ι → WeakDual ℂ A := fun i => (s i).toWeakDual
  have hcen : Filter.map w L ≤ 𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall φ R) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall fun i => by
      change dist (s i) φ ≤ R
      simpa [dist_eq_norm] using hsclose i
  obtain ⟨v, hv, hcl⟩ := (WeakDual.isCompact_closedBall φ R).exists_mapClusterPt hcen
  have hnorm : ‖v.toStrongDual‖ ≤ 1 := by
    have hh := (WeakDual.isClosed_closedBall (0 : StrongDual ℂ A) 1).mem_of_mapClusterPt hcl
      (Filter.Eventually.of_forall fun i => by
        change dist (s i) 0 ≤ 1
        simpa using hsnorm i)
    simpa [Metric.mem_closedBall] using hh
  have hone : v 1 = 1 := by
    exact (isClosed_eq (WeakDual.eval_continuous (1 : A)) continuous_const).mem_of_mapClusterPt
      hcl (Filter.Eventually.of_forall hsunit)
  have hpos (a : A) (ha : 0 ≤ a) : 0 ≤ v a := by
    exact (isClosed_le continuous_const (WeakDual.eval_continuous a)).mem_of_mapClusterPt
      hcl (Filter.Eventually.of_forall fun i => hspos i a ha)
  have hres (b : B) : v (j b) = χ b := by
    have hmap := hcl.continuousAt_comp (WeakDual.eval_continuous (j b)).continuousAt
    exact eq_of_nhds_neBot (hmap.clusterPt.mono (hsconv b)).neBot
  have hu := unique v.toStrongDual hnorm hone hpos hres
  change dist v.toStrongDual φ ≤ R at hv
  simpa [← hu, dist_eq_norm] using hv

#print axioms unique_extension_distance_of_net

end CartanSharp
