import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Shrinking cutoff convergence on C(X).  Take gᵢ=fᵢ² for a real positive
GNS cutoff fᵢ.  No representing measure or metrizability of X is required. -/
namespace CartanSharp

open Set Filter
open scoped Topology
variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X]

/-- For normalized cutoffs whose support shrinks to x and whose masses
stay above δ>0, normalized weighted functionals converge pointwise to
evaluation at x.  The functional is only assumed contractive. -/
theorem cutoff_restriction_tendsto (x : X) (L : Filter ι) (g : ι → C(X,ℂ))
    (Λ : C(X,ℂ) →L[ℂ] ℂ) (hΛ : ‖Λ‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hn : ∀ i, ‖g i‖ ≤ 1) (hm : ∀ i, δ ≤ ‖Λ (g i)‖)
    (hs : ∀ U ∈ 𝓝 x, ∀ᶠ i in L, Function.support (g i) ⊆ U) (b : C(X,ℂ)) :
    Tendsto (fun i => Λ (b * g i) / Λ (g i)) L (𝓝 (b x)) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  let t := e * δ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hU : {y : X | dist (b y) (b x) < t} ∈ 𝓝 x := by
    exact b.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ ht)
  filter_upwards [hs _ hU] with i hi
  have hsmall : ‖b * g i - b x • g i‖ ≤ t := by
    apply (ContinuousMap.norm_le _ ht.le).mpr
    intro y
    change ‖b y * g i y - b x * g i y‖ ≤ t
    rw [← sub_mul, norm_mul]
    by_cases hgy : g i y = 0
    · simpa [hgy] using ht.le
    · have hby : ‖b y - b x‖ ≤ t := by
        have := hi (show y ∈ Function.support (g i) from hgy)
        exact le_of_lt (by simpa [dist_eq_norm] using this)
      have hgy' : ‖g i y‖ ≤ 1 := ((g i).norm_coe_le_norm y).trans (hn i)
      exact (mul_le_mul hby hgy' (norm_nonneg _) ht.le).trans_eq (mul_one t)
  have hnumer : ‖Λ (b * g i) - b x * Λ (g i)‖ ≤ t := by
    change ‖Λ (b * g i) - b x • Λ (g i)‖ ≤ t
    rw [← map_smul, ← map_sub]
    exact (Λ.le_opNorm _).trans <| (mul_le_mul hΛ hsmall (norm_nonneg _) zero_le_one).trans_eq (one_mul t)
  have hp : 0 < ‖Λ (g i)‖ := hδ.trans_le (hm i)
  have hne : Λ (g i) ≠ 0 := norm_pos_iff.mp hp
  have hid : Λ (b * g i) / Λ (g i) - b x =
      (Λ (b * g i) - b x * Λ (g i)) / Λ (g i) := by field_simp
  rw [dist_eq_norm, hid, norm_div, div_lt_iff₀ hp]
  exact lt_of_le_of_lt hnumer <| calc
    t < e * δ := by dsimp [t]; linarith [mul_pos he hδ]
    _ ≤ e * ‖Λ (g i)‖ := mul_le_mul_of_nonneg_left (hm i) he.le


open TopologicalSpace

/-- Actual positive cutoffs for the shrinking-support filter. This provides
a net indexed by the open neighborhoods of x ordered by reverse inclusion,
without a countability or separability assumption. -/
theorem exists_shrinking_cutoffs [T2Space X] (x : X) :
    ∃ f : OpenNhdsOf x → C(X,ℝ),
      (∀ U, f U x = 1) ∧
      (∀ U y, f U y ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ U, Function.support (f U) ⊆ (U : Set X)) ∧
      (∀ S ∈ 𝓝 x, ∀ᶠ U in atBot, Function.support (f U) ⊆ S) := by
  classical
  have hlocal (U : OpenNhdsOf x) :
      ∃ f : C(X,ℝ), f x = 1 ∧ (∀ y, f y ∈ Set.Icc (0:ℝ) 1) ∧
        Function.support f ⊆ (U : Set X) := by
    have hd : Disjoint ({x} : Set X) (U : Set X)ᶜ := by simpa using U.mem
    obtain ⟨f, h1, h0, _, hr⟩ :=
      exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := x)) U.isOpen.isClosed_compl hd
    refine ⟨f, h1 (Set.mem_singleton x), hr, ?_⟩
    intro y hy
    by_contra h
    exact hy (h0 h)
  choose f hfx hfval hsup using hlocal
  refine ⟨f, hfx, hfval, hsup, ?_⟩
  intro S hS
  obtain ⟨U, _, hUS⟩ := (OpenNhdsOf.basis_nhds (x := x)).mem_iff.mp hS
  filter_upwards [Filter.eventually_le_atBot U] with V hVU
  exact (hsup V).trans ((show (V : Set X) ⊆ U from hVU).trans hUS)

#print axioms exists_shrinking_cutoffs

#print axioms cutoff_restriction_tendsto

end CartanSharp
