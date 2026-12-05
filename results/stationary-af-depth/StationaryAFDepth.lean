import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-block stationary AF benchmark: multiplicity arithmetic

The source block sizes are (5ⁿ − 1)/2 and (5ⁿ + 1)/2. The target block sizes
are (5ᴺ − 1)/4 and (3·5ᴺ + 1)/4. In the trace-preserving multiplicity model,
each source column has sum 5ᴺ / 5ⁿ. This file verifies the arithmetic
obstruction and gives a closed-form witness. It makes no claims about
operator-algebraic realization or extension of the finite-stage maps.
-/

namespace StationaryAFDepth

def power (n : ℕ) : ℤ := 5 ^ n
def sourceLeft (n : ℕ) : ℤ := (power n - 1) / 2
def sourceRight (n : ℕ) : ℤ := (power n + 1) / 2
def targetLeft (N : ℕ) : ℤ := (power N - 1) / 4
def targetRight (N : ℕ) : ℤ := (3 * power N + 1) / 4

/-- The exact integer model: four nonnegative entries, two row-dimension
constraints, and two column trace constraints with denominators cleared. -/
def multiplicityFeasible (n N : ℕ) : Prop :=
  ∃ r s r' s' : ℤ,
    0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ r' ∧ 0 ≤ s' ∧
    power n * (r + r') = power N ∧ power n * (s + s') = power N ∧
    r * sourceLeft n + s * sourceRight n = targetLeft N ∧
    r' * sourceLeft n + s' * sourceRight n = targetRight N

private lemma power_pos (n : ℕ) : 0 < power n := by
  unfold power
  positivity

private lemma power_mono : Monotone power := by
  intro n N h
  exact pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 5) h

private lemma power_strictMono : StrictMono power := by
  intro n N h
  exact pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 5) h

private lemma power_add (n m : ℕ) : power (n + m) = power n * power m := by
  simp [power, pow_add]

private lemma power_one : power 1 = 5 := by norm_num [power]

private lemma power_congr (n : ℕ) : ∃ a : ℤ, power n = 4 * a + 1 := by
  induction n with
  | zero => exact ⟨0, by norm_num [power]⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨5 * a + 1, ?_⟩
    rw [power_add, ha, power_one]
    ring

private lemma power_split {n N : ℕ} (h : n ≤ N) :
    power N = power n * power (N - n) := by
  conv_lhs => rw [← Nat.add_sub_of_le h]
  rw [power_add]

private lemma source_doubles (n : ℕ) :
    2 * sourceLeft n = power n - 1 ∧ 2 * sourceRight n = power n + 1 := by
  obtain ⟨a, ha⟩ := power_congr n
  unfold sourceLeft sourceRight
  omega

private lemma target_quadruples (N : ℕ) :
    4 * targetLeft N = power N - 1 ∧ 4 * targetRight N = 3 * power N + 1 := by
  obtain ⟨a, ha⟩ := power_congr N
  unfold targetLeft targetRight
  omega

private lemma target_sum (N : ℕ) : targetLeft N + targetRight N = power N := by
  obtain ⟨hl, hr⟩ := target_quadruples N
  omega

private lemma source_sum (n : ℕ) : sourceLeft n + sourceRight n = power n := by
  obtain ⟨hl, hr⟩ := source_doubles n
  omega

private lemma first_row_small_impossible {q C r s : ℤ} (hq : 5 ≤ q)
    (hC : 5 * C ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrC : r ≤ C) (hsC : s ≤ C)
    (he : 2 * r * (q - 1) + 2 * s * (q + 1) = q * C - 1) : False := by
  have hd : q ∣ 2 * (r - s) - 1 := by
    refine ⟨2 * (r + s) - C, ?_⟩
    linarith only [he]
  have habs : |2 * (r - s) - 1| < q := by
    rw [abs_lt]
    omega
  have hz := Int.eq_zero_of_abs_lt_dvd hd habs
  omega

/-- No feasible matrix can occur at any target stage smaller than twice the source stage. -/
theorem twice_le_of_feasible {n N : ℕ} (hn : 1 ≤ n) (h : multiplicityFeasible n N) :
    2 * n ≤ N := by
  obtain ⟨r, s, r', s', hr, hs, hr', hs', hcr, hcs, hrow, _⟩ := h
  have hqpos := power_pos n
  have hNpos := power_pos N
  have hsum : 1 ≤ r + r' := by
    by_contra! h
    have hz : r + r' = 0 := by omega
    rw [hz, mul_zero] at hcr
    omega
  have hqN : power n ≤ power N := by
    rw [← hcr]
    nlinarith only [mul_nonneg hqpos.le (show 0 ≤ r + r' - 1 by omega)]
  have hle : n ≤ N := power_strictMono.le_iff_le.mp hqN
  let C := power (N - n)
  have hp : power N = power n * C := power_split hle
  have hc1 : r + r' = C := by
    exact mul_left_cancel₀ (ne_of_gt hqpos) (hcr.trans hp)
  have hc2 : s + s' = C := by
    exact mul_left_cancel₀ (ne_of_gt hqpos) (hcs.trans hp)
  by_contra! hlt
  have hsmall : 5 * C ≤ power n := by
    have hh : 1 + (N - n) ≤ n := by omega
    rw [← power_one, ← power_add]
    exact power_mono hh
  have hq5 : 5 ≤ power n := by
    rw [← power_one]
    exact power_mono hn
  have hdoub := source_doubles n
  have hquad := (target_quadruples N).1
  have he : 2 * r * (power n - 1) + 2 * s * (power n + 1) = power n * C - 1 := by
    rw [← hdoub.1, ← hdoub.2, ← hp, ← hquad, ← hrow]
    ring
  exact first_row_small_impossible hq5 hsmall hr hs (by omega) (by omega) he

/-- An explicit witness at every stage at or beyond the sharp depth. -/
theorem feasible_of_twice_le {n N : ℕ} (h : 2 * n ≤ N) :
    multiplicityFeasible n N := by
  have hnN : n ≤ N := by omega
  let C := power (N - n)
  have hp : power N = power n * C := power_split hnN
  have hqC : power n ≤ C := power_mono (by omega)
  obtain ⟨a, ha⟩ := power_congr n
  obtain ⟨b, hb : C = 4 * b + 1⟩ := power_congr (N - n)
  have hapos : 0 ≤ a := by have := power_pos n; omega
  let r := a + b + 1
  let s := b - a
  have hr : 0 ≤ r := by dsimp [r]; omega
  have hs : 0 ≤ s := by dsimp [s]; omega
  have hrc : r ≤ C := by dsimp [r]; omega
  have hsc : s ≤ C := by dsimp [s]; omega
  have hfirst : r * sourceLeft n + s * sourceRight n = targetLeft N := by
    have hl : sourceLeft n = 2 * a := by
      have := (source_doubles n).1
      omega
    have hr' : sourceRight n = 2 * a + 1 := by
      have := (source_doubles n).2
      omega
    rw [hl, hr']
    have h4 : 4 * (r * (2 * a) + s * (2 * a + 1)) = power N - 1 := by
      rw [hp, ha, hb]
      dsimp [r, s]
      ring
    have htl := (target_quadruples N).1
    omega
  refine ⟨r, s, C - r, C - s, hr, hs, sub_nonneg.mpr hrc, sub_nonneg.mpr hsc, ?_, ?_, hfirst, ?_⟩
  · rw [show r + (C - r) = C by ring, hp]
  · rw [show s + (C - s) = C by ring, hp]
  · have htotal : C * sourceLeft n + C * sourceRight n = power N := by
      rw [← mul_add, source_sum, hp, mul_comm]
    linarith only [htotal, hfirst, target_sum N]

theorem multiplicityFeasible_iff {n N : ℕ} (hn : 1 ≤ n) :
    multiplicityFeasible n N ↔ 2 * n ≤ N :=
  ⟨twice_le_of_feasible hn, feasible_of_twice_le⟩

end StationaryAFDepth

#print axioms StationaryAFDepth.twice_le_of_feasible
#print axioms StationaryAFDepth.feasible_of_twice_le
#print axioms StationaryAFDepth.multiplicityFeasible_iff
