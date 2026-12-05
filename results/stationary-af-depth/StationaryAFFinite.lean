import StationaryAFDepth
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FieldSimp

/-!
# Exact depth for trace-preserving finite C*-matrix embeddings

Necessity extracts natural multiplicities from the traces of idempotent
matrix-unit images. Sufficiency constructs the two block-diagonal maps and
checks injectivity and trace preservation. The threshold is supplied by
the integer multiplicity theorem in `StationaryAFDepth`.
-/

open scoped BigOperators Matrix

namespace StationaryAFDepth

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Pair (d e : ℕ) := Mat d × Mat e
abbrev CMat (d : ℕ) := CStarMatrix (Fin d) (Fin d) ℂ
abbrev CPair (d e : ℕ) := CMat d × CMat e

private lemma trace_idempotent_nat {d : ℕ} (P : Mat d) (hP : P * P = P) :
    ∃ k : ℕ, P.trace = (k : ℂ) := by
  let T := Matrix.toLinAlgEquiv' P
  have hT : IsIdempotentElem T := by
    change T * T = T
    simpa only [T, map_mul] using congrArg Matrix.toLinAlgEquiv' hP
  refine ⟨Module.finrank ℂ (LinearMap.range T), ?_⟩
  have he := (LinearMap.isProj_range_iff_isIdempotentElem T |>.mpr hT).trace
  change LinearMap.trace ℂ (Fin d → ℂ) P.toLin' = _ at he
  simpa using he

private def diagU {d : ℕ} (i j : Fin d) : Mat d := Matrix.single i j 1

private lemma diagU_mul {d : ℕ} (i j k : Fin d) :
    diagU i j * diagU j k = diagU i k := by simp [diagU]

private lemma trace_diagU {d : ℕ} (i : Fin d) : (diagU i i).trace = 1 := by
  simp [diagU, Matrix.trace_single_eq_same]

private lemma image_diag_multiplicity {d e : ℕ} (i₀ : Fin d)
    (g : Mat d →⋆ₙₐ[ℂ] Mat e) :
    ∃ m : ℕ, (∀ i, (g (diagU i i)).trace = (m : ℂ)) ∧
      (g 1).trace = (d : ℂ) * (m : ℂ) := by
  have hid : g (diagU i₀ i₀) * g (diagU i₀ i₀) = g (diagU i₀ i₀) := by
    rw [← map_mul, diagU_mul]
  obtain ⟨m, hm⟩ := trace_idempotent_nat _ hid
  have hconst (i : Fin d) : (g (diagU i i)).trace = (m : ℂ) := by
    calc
      _ = (g (diagU i i₀) * g (diagU i₀ i)).trace := by rw [← map_mul, diagU_mul]
      _ = (g (diagU i₀ i) * g (diagU i i₀)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [← map_mul, diagU_mul, hm]
  refine ⟨m, hconst, ?_⟩
  have hsum : (∑ i : Fin d, diagU i i) = 1 := Matrix.sum_single_one
  rw [← hsum, map_sum, Matrix.trace_sum]
  simp [hconst, nsmul_eq_mul]

private def leftHom {d e f : ℕ} (g : Pair d e →⋆ₐ[ℂ] Mat f) :
    Mat d →⋆ₙₐ[ℂ] Mat f := g.toNonUnitalStarAlgHom.comp (.inl ℂ _ _)

private def rightHom {d e f : ℕ} (g : Pair d e →⋆ₐ[ℂ] Mat f) :
    Mat e →⋆ₙₐ[ℂ] Mat f := g.toNonUnitalStarAlgHom.comp (.inr ℂ _ _)

private lemma row_dim {d e f : ℕ} (g : Pair d e →⋆ₐ[ℂ] Mat f)
    (r s : ℕ) (hl : (leftHom g 1).trace = (d : ℂ) * (r : ℂ))
    (hr : (rightHom g 1).trace = (e : ℂ) * (s : ℂ)) :
    r * d + s * e = f := by
  have he : (d : ℂ) * (r : ℂ) + (e : ℂ) * (s : ℂ) = (f : ℂ) := by
    rw [← hl, ← hr, ← Matrix.trace_add]
    change (g (1, 0) + g (0, 1)).trace = _
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
    change (g 1).trace = _
    simp
  exact_mod_cast (show (r : ℂ) * (d : ℂ) + (s : ℂ) * (e : ℂ) = (f : ℂ) by
    simpa [mul_comm] using he)

private lemma mult_of_tracePreserving
    {n N d e f h : ℕ} (hd : 0 < d) (he : 0 < e)
    (g : Pair d e →⋆ₐ[ℂ] Pair f h)
    (ht : ∀ x : Pair d e,
      (power n : ℂ) * ((g x).1.trace + (g x).2.trace) =
      (power N : ℂ) * (x.1.trace + x.2.trace)) :
    ∃ r s r' s' : ℕ, r * d + s * e = f ∧ r' * d + s' * e = h ∧
      power n * ((r : ℤ) + r') = power N ∧ power n * ((s : ℤ) + s') = power N := by
  let g₁ : Pair d e →⋆ₐ[ℂ] Mat f := (StarAlgHom.fst ℂ _ _).comp g
  let g₂ : Pair d e →⋆ₐ[ℂ] Mat h := (StarAlgHom.snd ℂ _ _).comp g
  let il : Fin d := ⟨0, hd⟩
  let ir : Fin e := ⟨0, he⟩
  obtain ⟨r, hr, hra⟩ := image_diag_multiplicity il (leftHom g₁)
  obtain ⟨s, hs, hsa⟩ := image_diag_multiplicity ir (rightHom g₁)
  obtain ⟨r', hr', hra'⟩ := image_diag_multiplicity il (leftHom g₂)
  obtain ⟨s', hs', hsa'⟩ := image_diag_multiplicity ir (rightHom g₂)
  refine ⟨r, s, r', s', row_dim g₁ r s hra hsa, row_dim g₂ r' s' hra' hsa', ?_, ?_⟩
  · have ht' := ht (diagU il il, 0)
    change (power n : ℂ) * ((leftHom g₁ (diagU il il)).trace
      + (leftHom g₂ (diagU il il)).trace) =
        (power N : ℂ) * ((diagU il il).trace + (0 : Mat e).trace) at ht'
    rw [hr, hr', trace_diagU, Matrix.trace_zero, add_zero, mul_one] at ht'
    exact_mod_cast ht'
  · have ht' := ht (0, diagU ir ir)
    change (power n : ℂ) * ((rightHom g₁ (diagU ir ir)).trace
      + (rightHom g₂ (diagU ir ir)).trace) =
        (power N : ℂ) * ((0 : Mat d).trace + (diagU ir ir).trace) at ht'
    rw [hs, hs', trace_diagU, Matrix.trace_zero, zero_add, mul_one] at ht'
    exact_mod_cast ht'


private abbrev Copies (r s : ℕ) := Fin r ⊕ Fin s
private def Piece (d e : ℕ) {r s : ℕ} (i : Copies r s) : Type :=
  match i with
  | .inl _ => Fin d
  | .inr _ => Fin e

private instance (d e : ℕ) {r s : ℕ} (i : Copies r s) : DecidableEq (Piece d e i) := by
  cases i <;> exact inferInstanceAs (DecidableEq (Fin _))
private instance (d e : ℕ) {r s : ℕ} (i : Copies r s) : Fintype (Piece d e i) := by
  cases i <;> exact inferInstanceAs (Fintype (Fin _))

private abbrev Total (d e r s : ℕ) := Σ i : Copies r s, Piece d e i

private def blocks {d e r s : ℕ} (x : Pair d e) (i : Copies r s) :
    Matrix (Piece d e i) (Piece d e i) ℂ :=
  match i with
  | .inl _ => x.1
  | .inr _ => x.2

private def blocksHom (d e r s : ℕ) :
    Pair d e →⋆ₐ[ℂ] (∀ i : Copies r s, Matrix (Piece d e i) (Piece d e i) ℂ) where
  toFun := blocks
  map_one' := by funext i; cases i <;> rfl
  map_zero' := by funext i; cases i <;> rfl
  map_add' x y := by funext i; cases i <;> rfl
  map_mul' x y := by funext i; cases i <;> rfl
  commutes' c := by funext i; cases i <;> rfl
  map_star' x := by funext i; cases i <;> rfl

private def diagonalHom (d e r s : ℕ) :
    (∀ i : Copies r s, Matrix (Piece d e i) (Piece d e i) ℂ) →⋆ₐ[ℂ]
      Matrix (Total d e r s) (Total d e r s) ℂ where
  __ := Matrix.blockDiagonal'RingHom (Piece d e) ℂ
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    change Matrix.blockDiagonal' (c • (1 : ∀ i : Copies r s,
      Matrix (Piece d e i) (Piece d e i) ℂ)) = c • 1
    rw [Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one]
  map_star' x := (Matrix.blockDiagonal'_conjTranspose x).symm

private lemma cardTotal (d e r s : ℕ) :
    Fintype.card (Total d e r s) = r * d + s * e := by
  rw [Fintype.card_sigma]
  change (∑ i : Fin r ⊕ Fin s, Fintype.card (Piece d e i)) = _
  rw [Fintype.sum_sum_type]
  change (∑ _ : Fin r, Fintype.card (Fin d)) +
    (∑ _ : Fin s, Fintype.card (Fin e)) = _
  simp

private noncomputable def copyRow {d e r s f : ℕ} (h : r * d + s * e = f) :
    Pair d e →⋆ₐ[ℂ] Mat f :=
  let E : Total d e r s ≃ Fin f := Fintype.equivFinOfCardEq ((cardTotal d e r s).trans h)
  (Matrix.reindexStarAlgEquiv ℂ ℂ E).toStarAlgHom.comp
    ((diagonalHom d e r s).comp (blocksHom d e r s))

private lemma trace_copyRow {d e r s f : ℕ} (h : r * d + s * e = f) (x : Pair d e) :
    (copyRow h x).trace = (r : ℂ) * x.1.trace + (s : ℂ) * x.2.trace := by
  unfold copyRow
  rw [StarAlgHom.comp_apply]
  change ((Matrix.reindexStarAlgEquiv ℂ ℂ _)
    (((diagonalHom d e r s).comp (blocksHom d e r s)) x)).trace = _
  rw [Matrix.trace_map]
  change (Matrix.blockDiagonal' (blocks x : ∀ i : Copies r s, Matrix _ _ ℂ)).trace = _
  rw [Matrix.trace_blockDiagonal']
  change (∑ i : Fin r ⊕ Fin s, (blocks x i).trace) = _
  rw [Fintype.sum_sum_type]
  change (∑ _ : Fin r, x.1.trace) + (∑ _ : Fin s, x.2.trace) = _
  simp [nsmul_eq_mul]

private lemma copyRow_detect_left {d e r s f : ℕ} (h : r * d + s * e = f)
    (hr : 0 < r) {x y : Pair d e} (he : copyRow h x = copyRow h y) : x.1 = y.1 := by
  unfold copyRow at he
  simp only [StarAlgHom.comp_apply] at he
  have he' := (Matrix.reindexStarAlgEquiv ℂ ℂ _).injective he
  change Matrix.blockDiagonal' (blocks x : ∀ i : Copies r s, Matrix _ _ ℂ) =
    Matrix.blockDiagonal' (blocks y : ∀ i : Copies r s, Matrix _ _ ℂ) at he'
  let k : Copies r s := Sum.inl ⟨0, hr⟩
  have eq := congrArg (fun X => Matrix.blockDiag' X k) he'
  rw [Matrix.blockDiag'_blockDiagonal', Matrix.blockDiag'_blockDiagonal'] at eq
  exact eq

private lemma copyRow_detect_right {d e r s f : ℕ} (h : r * d + s * e = f)
    (hs : 0 < s) {x y : Pair d e} (he : copyRow h x = copyRow h y) : x.2 = y.2 := by
  unfold copyRow at he
  simp only [StarAlgHom.comp_apply] at he
  have he' := (Matrix.reindexStarAlgEquiv ℂ ℂ _).injective he
  change Matrix.blockDiagonal' (blocks x : ∀ i : Copies r s, Matrix _ _ ℂ) =
    Matrix.blockDiagonal' (blocks y : ∀ i : Copies r s, Matrix _ _ ℂ) at he'
  let k : Copies r s := Sum.inr ⟨0, hs⟩
  have eq := congrArg (fun X => Matrix.blockDiag' X k) he'
  rw [Matrix.blockDiag'_blockDiagonal', Matrix.blockDiag'_blockDiagonal'] at eq
  exact eq

private lemma tracePreserving_of_mult
    {n N d e f h r s r' s' : ℕ}
    (hdim : r * d + s * e = f) (hdim' : r' * d + s' * e = h)
    (hr : power n * ((r : ℤ) + r') = power N)
    (hs : power n * ((s : ℤ) + s') = power N) :
    ∃ g : Pair d e →⋆ₐ[ℂ] Pair f h, Function.Injective g ∧ ∀ x : Pair d e,
      (power n : ℂ) * ((g x).1.trace + (g x).2.trace) =
      (power N : ℂ) * (x.1.trace + x.2.trace) := by
  have hp : 0 < power N := by
    unfold power
    positivity
  refine ⟨(copyRow hdim).prod (copyRow hdim'), ?_, ?_⟩
  · intro x y hxy
    have hl : copyRow hdim x = copyRow hdim y := congrArg Prod.fst hxy
    have hr' : copyRow hdim' x = copyRow hdim' y := congrArg Prod.snd hxy
    apply Prod.ext
    · by_cases h : 0 < r
      · exact copyRow_detect_left hdim h hl
      · apply copyRow_detect_left hdim' _ hr'
        by_contra! hz
        have heq : (r : ℤ) + r' = 0 := by omega
        rw [heq, mul_zero] at hr
        omega
    · by_cases h : 0 < s
      · exact copyRow_detect_right hdim h hl
      · apply copyRow_detect_right hdim' _ hr'
        by_contra! hz
        have heq : (s : ℤ) + s' = 0 := by omega
        rw [heq, mul_zero] at hs
        omega
  · intro x
    change (power n : ℂ) * ((copyRow hdim x).trace + (copyRow hdim' x).trace) = _
    rw [trace_copyRow, trace_copyRow]
    have hrc : (power n : ℂ) * ((r : ℂ) + r') = (power N : ℂ) := by exact_mod_cast hr
    have hsc : (power n : ℂ) * ((s : ℂ) + s') = (power N : ℂ) := by exact_mod_cast hs
    calc
      _ = ((power n : ℂ) * ((r : ℂ) + r')) * x.1.trace
          + ((power n : ℂ) * ((s : ℂ) + s')) * x.2.trace := by ring
      _ = _ := by rw [hrc, hsc, mul_add]


def sourceSize (n : ℕ) := (sourceLeft n).toNat
def sourceSize' (n : ℕ) := (sourceRight n).toNat
def targetSize (N : ℕ) := (targetLeft N).toNat
def targetSize' (N : ℕ) := (targetRight N).toNat

private lemma pp (n : ℕ) : 0 < power n := by
  unfold power
  positivity
private lemma pp5 {n : ℕ} (hn : 1 ≤ n) : (5 : ℤ) ≤ power n := by
  simpa only [power, pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 5) hn

private lemma cs (n : ℕ) : (sourceSize n : ℤ) = sourceLeft n := by
  apply Int.toNat_of_nonneg
  have := pp n
  unfold sourceLeft
  omega
private lemma cs' (n : ℕ) : (sourceSize' n : ℤ) = sourceRight n := by
  apply Int.toNat_of_nonneg
  have := pp n
  unfold sourceRight
  omega
private lemma ct (N : ℕ) : (targetSize N : ℤ) = targetLeft N := by
  apply Int.toNat_of_nonneg
  have := pp N
  unfold targetLeft
  omega
private lemma ct' (N : ℕ) : (targetSize' N : ℤ) = targetRight N := by
  apply Int.toNat_of_nonneg
  have := pp N
  unfold targetRight
  omega

private lemma ps {n : ℕ} (hn : 1 ≤ n) : 0 < sourceSize n := by
  have := pp5 hn
  have hh := cs n
  unfold sourceLeft at hh
  omega
private lemma ps' {n : ℕ} (hn : 1 ≤ n) : 0 < sourceSize' n := by
  have := pp5 hn
  have hh := cs' n
  unfold sourceRight at hh
  omega

abbrev PlainSource (n : ℕ) := Pair (sourceSize n) (sourceSize' n)
abbrev PlainTarget (N : ℕ) := Pair (targetSize N) (targetSize' N)

private lemma plain_exists_iff {n N : ℕ} (hn : 1 ≤ n) :
    (∃ g : PlainSource n →⋆ₐ[ℂ] PlainTarget N, Function.Injective g ∧ ∀ x : PlainSource n,
      (power n : ℂ) * ((g x).1.trace + (g x).2.trace) =
      (power N : ℂ) * (x.1.trace + x.2.trace)) ↔ 2 * n ≤ N := by
  constructor
  · rintro ⟨g, _, hg⟩
    obtain ⟨r, s, r', s', hdim, hdim', hcol, hcol'⟩ :=
      mult_of_tracePreserving (ps hn) (ps' hn) g hg
    apply twice_le_of_feasible hn
    refine ⟨(r : ℤ), (s : ℤ), (r' : ℤ), (s' : ℤ), by positivity, by positivity,
      by positivity, by positivity, hcol, hcol', ?_, ?_⟩
    · rw [← cs, ← cs', ← ct]
      exact_mod_cast hdim
    · rw [← cs, ← cs', ← ct']
      exact_mod_cast hdim'
  · intro hh
    obtain ⟨r, s, r', s', hr, hs, hr', hs', hcol, hcol', hdim, hdim'⟩ :=
      feasible_of_twice_le hh
    apply tracePreserving_of_mult (r := r.toNat) (s := s.toNat)
      (r' := r'.toNat) (s' := s'.toNat)
    · rw [← cs, ← cs', ← ct, ← Int.toNat_of_nonneg hr, ← Int.toNat_of_nonneg hs] at hdim
      exact_mod_cast hdim
    · rw [← cs, ← cs', ← ct', ← Int.toNat_of_nonneg hr', ← Int.toNat_of_nonneg hs'] at hdim'
      exact_mod_cast hdim'
    · simpa only [Int.toNat_of_nonneg hr, Int.toNat_of_nonneg hr']
    · simpa only [Int.toNat_of_nonneg hs, Int.toNat_of_nonneg hs']

/-- The stationary benchmark's source and target are products of finite C*-matrix algebras. -/
abbrev A (n : ℕ) := CPair (sourceSize n) (sourceSize' n)
abbrev B (N : ℕ) := CPair (targetSize N) (targetSize' N)

private def toPlain (d e : ℕ) : CPair d e →⋆ₐ[ℂ] Pair d e :=
  (CStarMatrix.ofMatrixStarAlgEquiv.symm.toStarAlgHom.comp (StarAlgHom.fst ℂ _ _)).prod
    (CStarMatrix.ofMatrixStarAlgEquiv.symm.toStarAlgHom.comp (StarAlgHom.snd ℂ _ _))

private def ofPlain (d e : ℕ) : Pair d e →⋆ₐ[ℂ] CPair d e :=
  (CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp (StarAlgHom.fst ℂ _ _)).prod
    (CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp (StarAlgHom.snd ℂ _ _))

private lemma ofPlain_toPlain {d e : ℕ} (x : CPair d e) : ofPlain d e (toPlain d e x) = x := rfl
private lemma toPlain_ofPlain {d e : ℕ} (x : Pair d e) : toPlain d e (ofPlain d e x) = x := rfl

private lemma toPlain_injective (d e : ℕ) : Function.Injective (toPlain d e) := by
  intro x y h
  simpa only [ofPlain_toPlain] using congrArg (ofPlain d e) h

private lemma ofPlain_injective (d e : ℕ) : Function.Injective (ofPlain d e) := by
  intro x y h
  simpa only [toPlain_ofPlain] using congrArg (toPlain d e) h

/-- Each matrix summand has the same per-diagonal scaling, namely 1 / 5ⁿ. -/
noncomputable def τA (n : ℕ) (x : A n) : ℂ :=
  (((toPlain _ _ x).1).trace + ((toPlain _ _ x).2).trace) / (power n : ℂ)

/-- Each matrix summand has the same per-diagonal scaling, namely 1 / 5ᴺ. -/
noncomputable def τB (N : ℕ) (x : B N) : ℂ :=
  (((toPlain _ _ x).1).trace + ((toPlain _ _ x).2).trace) / (power N : ℂ)

private lemma power_cast_ne_zero (n : ℕ) : (power n : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (pp n))

/-- Exact depth threshold for a trace-preserving unital *-algebra embedding
between the two prescribed products of finite C*-matrix algebras. -/
theorem tracePreserving_embedding_iff {n N : ℕ} (hn : 1 ≤ n) :
    Nonempty {g : A n →⋆ₐ[ℂ] B N // Function.Injective g ∧ ∀ x, τB N (g x) = τA n x}
      ↔ 2 * n ≤ N := by
  constructor
  · rintro ⟨g, hi, ht⟩
    apply (plain_exists_iff hn).mp
    let f := (toPlain _ _).comp (g.comp (ofPlain _ _))
    refine ⟨f, (toPlain_injective _ _).comp (hi.comp (ofPlain_injective _ _)), ?_⟩
    intro x
    have hx := ht (ofPlain _ _ x)
    change (((f x).1).trace + ((f x).2).trace) / (power N : ℂ) =
      (((toPlain _ _ (ofPlain _ _ x)).1).trace + ((toPlain _ _ (ofPlain _ _ x)).2).trace)
        / (power n : ℂ) at hx
    rw [toPlain_ofPlain] at hx
    have h := (div_eq_div_iff (power_cast_ne_zero N) (power_cast_ne_zero n)).mp hx
    simpa only [mul_comm] using h
  · intro h
    obtain ⟨g, hg, ht⟩ := (plain_exists_iff hn).mpr h
    let f := (ofPlain _ _).comp (g.comp (toPlain _ _))
    refine ⟨f, (ofPlain_injective _ _).comp (hg.comp (toPlain_injective _ _)), ?_⟩
    intro x
    unfold τB τA
    change (((toPlain _ _ (ofPlain _ _ (g (toPlain _ _ x)))).1).trace
      + ((toPlain _ _ (ofPlain _ _ (g (toPlain _ _ x)))).2).trace) / (power N : ℂ) = _
    rw [toPlain_ofPlain]
    apply (div_eq_div_iff (power_cast_ne_zero N) (power_cast_ne_zero n)).mpr
    simpa only [mul_comm] using ht (toPlain _ _ x)

end StationaryAFDepth

#print axioms StationaryAFDepth.tracePreserving_embedding_iff
