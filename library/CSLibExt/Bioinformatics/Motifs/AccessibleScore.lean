/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Motifs.PWM
public import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Accessible scores of two-letter position weight matrices

A column lists the coefficients of the letters `true` and `false`, in that order. The binary
input contains both rows in full. In the reduction from SUBSET-SUM, choosing the first letter
selects the item at that position; the second letter contributes zero. Positions, not distinct
coefficient values, are selected. Binary encoding matters: a bound polynomial in the numeric
score range need not be polynomial in the input length.

Source: H. Touzet and J.-S. Varré, *Efficient and accurate P-value computation for Position
Weight Matrices*, Algorithms for Molecular Biology 2:15 (2007), Theorem 1 and Lemma 1,
<https://doi.org/10.1186/1748-7188-2-15>.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Motifs.PWM

open Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.CookLevin Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-- A target is accessible if a word of the matrix width attains it under `score`: the sum of
the entries selected at its positions, in an additive commutative monoid. -/
def Accessible {R : Type*} [AddCommMonoid R] {m : ℕ} {α : Type*}
    (W : Fin m → α → R) (t : R) : Prop := ∃ w, score W w = t

/-- Read an explicit two-letter matrix stored in column order; `true` reads the first entry. -/
def twoLetterMatrix {R : Type*} (cols : List (R × R)) (i : Fin cols.length) (b : Bool) : R :=
  if b then (cols.get i).1 else (cols.get i).2

/-- The two-letter matrix for an indexed list of natural numbers: column `i` has coefficient
`as.get i` for `true` and zero for `false`. -/
def itemMatrix (as : List ℕ) (i : Fin as.length) (b : Bool) : ℕ := if b then as.get i else 0

/-- In the two-letter matrix with columns `(aᵢ, 0)`, the score of a word equals the sum of the
indexed natural numbers selected by its `true` letters. -/
theorem score_itemMatrix (as : List ℕ) (w : Fin as.length → Bool) :
    score (itemMatrix as) w = (SSVerify.pick as (List.ofFn w)).sum := by
  induction as with
  | nil => simp [score, SSVerify.pick]
  | cons a as ih =>
    erw [score, Fin.sum_univ_succ (fun i : Fin (as.length + 1) => itemMatrix (a :: as) i (w i)),
      List.ofFn_succ (n := as.length) (f := w)]
    change (if w 0 then a else 0) + score (itemMatrix as) (fun i => w i.succ) = _
    rw [ih]
    cases w 0 <;> simp [SSVerify.pick]

/-- A natural target is accessible for columns `(aᵢ, 0)` over two letters if and only if some
sublist of the natural-number items sums to it. Repeated values are separate occurrences. -/
theorem accessible_itemMatrix_iff (as : List ℕ) (t : ℕ) :
    Accessible (itemMatrix as) t ↔ ∃ l : List ℕ, l.Sublist as ∧ l.sum = t := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, SSVerify.pick_sublist as (List.ofFn w), (score_itemMatrix as w).symm.trans hw⟩
  · rintro ⟨l, hl, ht⟩
    obtain ⟨mask, hm, hp⟩ := SSVerify.exists_pick hl
    refine ⟨fun i => mask.get (Fin.cast hm.symm i), ?_⟩
    rw [score_itemMatrix, ← List.ofFn_congr hm mask.get, List.ofFn_get, hp, ht]

/-- The framed numerals of a row.

Source: derived here. -/
def row (ns : List ℕ) : List Bool := ns.flatMap fun n => delimit (encodeNat n)

/-- Encode a two-letter matrix of natural numbers and its natural target as bits. The first
outer frame holds the target followed by the first row, each number in its own canonical binary
frame. The suffix contains the framed entries of the second row in the same position order. -/
def encodeNatTable (cols : List (ℕ × ℕ)) (t : ℕ) : List Bool :=
  delimit (encodeSS (cols.map Prod.fst) t) ++ (cols.map Prod.snd).flatMap (fun n =>
    delimit (encodeNat n))

/-- Parse a bit string as a two-letter matrix of natural numbers and a natural target, or
return `none` for unequal row widths, noncanonical numbers, a missing target, or broken frames. -/
def decodeNatTable (x : List Bool) : Option (List (ℕ × ℕ) × ℕ) := do
  let (left, right) ← undelimit x
  let (as, t) ← SSVerify.decodeSS left
  let bs ← SSVerify.numsAux right.length right
  if as.length = bs.length then some (as.zip bs, t) else none

/-- Decoding the binary encoding of any two-letter table of natural-number columns and natural
target recovers the same columns, in order, and the same target. -/
@[simp] theorem decodeNatTable_encode (cols : List (ℕ × ℕ)) (t : ℕ) :
    decodeNatTable (encodeNatTable cols t) = some (cols, t) := by
  have hr (bs : List ℕ) : SSVerify.numsAux (row bs).length (row bs) = some bs :=
    (SSVerify.numsAux_eq_some _ _ _ le_rfl).2 rfl
  simp only [decodeNatTable, encodeNatTable, undelimit_delimit, Option.bind_eq_bind,
    Option.bind_some, SSVerify.decodeSS_eq_some.mpr rfl]
  erw [hr (cols.map Prod.snd)]
  simpa using (show (cols.map Prod.fst).zip (cols.map Prod.snd) = cols by
    simpa only [List.unzip_eq_map] using List.zip_unzip cols)

private theorem accessible_reindex {R : Type*} [AddCommMonoid R] {m n : ℕ}
    {W : Fin m → Bool → R} {V : Fin n → Bool → R} (h : m = n)
    (he : ∀ i b, W i b = V (Fin.cast h i) b) (t : R) : Accessible W t ↔ Accessible V t := by
  subst n
  have : W = V := funext fun i => funext (he i)
  rw [this]

private theorem accessible_itemCols (as : List ℕ) (t : ℕ) :
    Accessible (twoLetterMatrix (as.map fun a => (a, 0))) t ↔ Accessible (itemMatrix as) t := by
  apply accessible_reindex (List.length_map ..)
  intro i b
  simp [twoLetterMatrix, itemMatrix, List.get_eq_getElem]

open Classical in
/-- The decision problem on bit strings encoding a two-letter matrix of nonnegative integer
coefficients and a nonnegative integer target in binary. It accepts exactly when some word of
the matrix width scores the target; malformed encodings are rejected. -/
noncomputable def natAccessibleDec : DecisionProblem := fun x =>
  match decodeNatTable x with
  | some (cols, t) => decide (Accessible (twoLetterMatrix cols) t)
  | none => false

/-- Emit one explicit zero in the second row per item frame, excluding the target frame.
The first field preserves the raw input, so an invalid SUBSET-SUM code remains invalid. -/
def subsetSumToTable (x : List Bool) : List Bool :=
  delimit x ++ marks [false] (field false true x)

/-- The bit-string map from SUBSET-SUM to nonnegative two-letter tables is computable in
polynomial time in the input length, including on malformed inputs. -/
theorem isPolyTime_subsetSumToTable : IsPolyTime subsetSumToTable :=
  polyAppend polyDelimit ((polyField false true).comp (polyBlocks ..))

private theorem marks_row (ns : List ℕ) :
    marks [false] (row ns) = List.replicate ns.length false := by
  have he : row ns = ((ns.map encodeNat).map delimit).flatten := by
    simp [row, List.flatMap_def, Function.comp_def]
  rw [he, marks_frames, List.flatten_replicate_singleton, List.length_map]

/-- On a valid source the output encodes every column `(aᵢ, 0)` and the original target. -/
theorem subsetSumToTable_encode (as : List ℕ) (t : ℕ) :
    subsetSumToTable (encodeSS as t) = encodeNatTable (as.map fun a => (a, 0)) t := by
  have zeros : ((as.map fun a => (a, (0 : ℕ))).map Prod.snd).flatMap
      (fun n => delimit (encodeNat n)) = List.replicate as.length false := by
    induction as with
    | nil => rfl
    | cons a as ih => exact congrArg (false :: ·) ih
  rw [subsetSumToTable, encodeNatTable, zeros]
  change delimit _ ++ marks [false] (field false true (delimit (encodeNat t) ++ row as)) = _
  simp [field_delimit, marks_row, List.map_map, Function.comp_def]

/-- If the SUBSET-SUM decoder rejects a bit string, decoding its translation as a nonnegative
two-letter table fails, rather than producing an instance with a different target. -/
theorem decode_subsetSumToTable_of_invalid {x : List Bool} (h : SSVerify.decodeSS x = none) :
    decodeNatTable (subsetSumToTable x) = none := by
  simp [decodeNatTable, subsetSumToTable, h]

/-- SUBSET-SUM has a polynomial-time many-one reduction to exact-score accessibility for
two-letter matrices with binary nonnegative integer entries and targets, on all bit strings
(Touzet and Varré, Lemma 1). -/
theorem subsetSum_polyManyOneRed_natAccessible : PolyManyOneRed subsetSumDec natAccessibleDec := by
  refine ⟨subsetSumToTable, isPolyTime_subsetSumToTable, fun x => ?_⟩
  cases hd : SSVerify.decodeSS x with
  | none =>
    have bad (as : List ℕ) (t : ℕ) : encodeSS as t ≠ x := fun h => by
      have := SSVerify.decodeSS_eq_some.mpr h
      simp [hd] at this
    simp [subsetSumDec, natAccessibleDec, decode_subsetSumToTable_of_invalid hd, bad]
  | some p =>
    obtain ⟨as, t⟩ := p
    rw [← SSVerify.decodeSS_eq_some.mp hd, subsetSumToTable_encode]
    apply Bool.eq_iff_iff.mpr
    simp [subsetSumDec_encodeSS_eq_true, natAccessibleDec, accessible_itemCols,
      accessible_itemMatrix_iff]

/-- Exact-score accessibility for two-letter matrices with binary nonnegative integer entries
and targets is NP-hard under polynomial-time many-one reductions. This is the two-letter case of
Touzet and Varré, Theorem 1, by the reduction in the proof of Lemma 1. -/
theorem natAccessibleDec_npHard :
    ∀ L : DecisionProblem, L ∈ NP → PolyManyOneRed L natAccessibleDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed subsetSumDec_npHard
    subsetSum_polyManyOneRed_natAccessible

/-- A bit string decodes to given nonnegative two-letter columns and target if and only if it
is their canonical encoding. -/
theorem decodeNatTable_eq_some {x : List Bool} {cols : List (ℕ × ℕ)} {t : ℕ} :
    decodeNatTable x = some (cols, t) ↔ encodeNatTable cols t = x := by
  refine ⟨fun h => ?_, fun e => e ▸ decodeNatTable_encode cols t⟩
  simp only [decodeNatTable, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨left, right⟩, hframe, ⟨⟨as, u⟩, hleft, bs, hright, h⟩⟩ := h
  split at h
  · rename_i hlen
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    dsimp only at hleft hright hlen ⊢
    rw [(undelimit_eq_some_iff ..).mp hframe, ← SSVerify.decodeSS_eq_some.mp hleft,
      (SSVerify.numsAux_eq_some _ _ _ le_rfl).mp hright, encodeNatTable,
      List.map_fst_zip hlen.le, List.map_snd_zip hlen.ge]
  · contradiction

/-- Signed binary tables: frame the magnitudes and append one sign bit for the target,
then for each entry of the first row, then the second. Only negative numbers have a set bit. -/
def encodeIntTable (cols : List (ℤ × ℤ)) (t : ℤ) : List Bool :=
  delimit (encodeNatTable (cols.map fun c => (c.1.natAbs, c.2.natAbs)) t.natAbs) ++
    (decide (t < 0) :: ((cols.map fun c => decide (c.1 < 0)) ++
      cols.map fun c => decide (c.2 < 0)))

open Classical in
/-- The decision problem for a two-letter matrix with binary signed integer entries and target.
It accepts a bit string exactly when it encodes such a table and some word of the matrix width
scores the target. Malformed encodings are rejected. -/
noncomputable def intAccessibleDec : DecisionProblem := fun x =>
  decide (∃ cols t, encodeIntTable cols t = x ∧ Accessible (twoLetterMatrix cols) t)

/-- Embed a nonnegative table in the signed format by emitting one clear sign bit per number. -/
def natTableToIntTable (x : List Bool) : List Bool :=
  delimit x ++ (marks [false] (field true false x) ++ marks [false] (field false true x))

/-- The bit-string map embedding nonnegative two-letter tables in signed two-letter tables
is polynomial-time in the input length. The bound applies to every raw bit string. -/
theorem isPolyTime_natTableToIntTable : IsPolyTime natTableToIntTable :=
  polyAppend polyDelimit (polyAppend ((polyField true false).comp (polyBlocks ..))
    ((polyField false true).comp (polyBlocks ..)))

/-- Embed nonnegative columns in the signed format.

Source: derived here. -/
def castCols (cs : List (ℕ × ℕ)) : List (ℤ × ℤ) := cs.map (Prod.map Nat.cast Nat.cast)

/-- The signed embedding of the encoding of a nonnegative table is the signed encoding of the
same table.

Source: derived here. -/
theorem natTableToIntTable_encode (cs : List (ℕ × ℕ)) (t : ℕ) :
    natTableToIntTable (encodeNatTable cs t) = encodeIntTable (castCols cs) t := by
  have ht : encodeSS (cs.map Prod.fst) t = row (t :: cs.map Prod.fst) := rfl
  simp only [natTableToIntTable, encodeIntTable, encodeNatTable, field_delimit,
    Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append, ht]
  erw [marks_row, marks_row (cs.map Prod.snd)]
  have hn (n : ℕ) : decide ((n : ℤ) < 0) = false := by simp
  simp [castCols, List.map_map, Function.comp_def, List.replicate_succ, hn, row, encodeSS]

private theorem int_eq_of_abs_sign {a b : ℤ} (hm : a.natAbs = b.natAbs)
    (hs : decide (a < 0) = decide (b < 0)) : a = b := by
  cases a <;> cases b <;> simp_all <;> omega

/-- Signed table encodings distinguish the target, the order of the columns and both letters. -/
theorem encodeIntTable_inj {cs ds : List (ℤ × ℤ)} {t u : ℤ}
    (h : encodeIntTable cs t = encodeIntTable ds u) : cs = ds ∧ t = u := by
  have hparts := congrArg undelimit h
  simp only [encodeIntTable, undelimit_delimit, Option.some.injEq, Prod.mk.injEq,
    List.cons.injEq] at hparts
  obtain ⟨hm, ht, hs⟩ := hparts
  have hmag := congrArg decodeNatTable hm
  simp only [decodeNatTable_encode, Option.some.injEq, Prod.mk.injEq] at hmag
  have hl : cs.length = ds.length := by simpa using congrArg List.length hmag.1
  obtain ⟨hx, hy⟩ := List.append_inj hs (by simpa using hl)
  refine ⟨List.ext_getElem hl (fun i hi hj => ?_), int_eq_of_abs_sign hmag.2 ht⟩
  have atIndex {α : Type} {f : ℤ × ℤ → α} (e : cs.map f = ds.map f) : f cs[i] = f ds[i] := by
    exact ((List.getElem_map f (l := cs) (i := i)).symm.trans
      (List.getElem_of_eq e (by simpa using hi))).trans (List.getElem_map f)
  have hc := atIndex hmag.1
  exact Prod.ext (int_eq_of_abs_sign (congrArg Prod.fst hc) (atIndex hx))
    (int_eq_of_abs_sign (congrArg Prod.snd hc) (atIndex hy))

/-- The signed two-letter decision problem accepts the encoding of given integer columns and
an integer target exactly when a word of their width scores that target. -/
@[simp] theorem intAccessibleDec_encode (cs : List (ℤ × ℤ)) (t : ℤ) :
    intAccessibleDec (encodeIntTable cs t) = true ↔ Accessible (twoLetterMatrix cs) t := by
  simp only [intAccessibleDec, decide_eq_true_eq]
  constructor
  · rintro ⟨ds, u, he, hu⟩
    obtain ⟨rfl, rfl⟩ := encodeIntTable_inj he
    exact hu
  · exact fun h => ⟨cs, t, rfl, h⟩

/-- Accessibility does not change when nonnegative columns are read as signed ones.

Source: derived here. -/
theorem accessible_castCols (cs : List (ℕ × ℕ)) (t : ℕ) :
    Accessible (twoLetterMatrix (castCols cs)) (t : ℤ) ↔ Accessible (twoLetterMatrix cs) t := by
  have h := accessible_reindex (W := twoLetterMatrix (castCols cs))
    (V := fun i b => ((twoLetterMatrix cs i b : ℕ) : ℤ)) (List.length_map ..) (fun i b => by
      change Fin ((cs.map (Prod.map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ))).length) at i
      cases b <;> simp [twoLetterMatrix, castCols, List.get_eq_getElem]) (t : ℤ)
  simpa only [Accessible, score, ← Nat.cast_sum, Int.natCast_inj] using h

/-- Exact-score accessibility for binary nonnegative two-letter tables and targets reduces by
a polynomial-time many-one reduction to the signed integer problem on the same two letters. -/
theorem natAccessible_polyManyOneRed_intAccessible :
    PolyManyOneRed natAccessibleDec intAccessibleDec := by
  refine ⟨natTableToIntTable, isPolyTime_natTableToIntTable, fun x => Bool.eq_iff_iff.mpr ?_⟩
  cases hd : decodeNatTable x with
  | some p =>
    obtain ⟨cs, t⟩ := p
    rw [← decodeNatTable_eq_some.mp hd, natTableToIntTable_encode, intAccessibleDec_encode,
      accessible_castCols]
    simp [natAccessibleDec]
  | none =>
    simp only [natAccessibleDec, hd, Bool.false_eq_true, intAccessibleDec, decide_eq_true_eq,
      false_iff]
    rintro ⟨cs, t, he, -⟩
    have hm := congrArg undelimit he
    simp only [encodeIntTable, natTableToIntTable, undelimit_delimit, Option.some.injEq,
      Prod.mk.injEq] at hm
    have h := decodeNatTable_eq_some.mpr hm.1
    simp [hd] at h

/-- Exact-score accessibility for a two-letter matrix with binary signed integer entries and a
binary signed integer target is NP-hard under polynomial-time many-one reductions. -/
theorem intAccessibleDec_npHard :
    ∀ L : DecisionProblem, L ∈ NP → PolyManyOneRed L intAccessibleDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed natAccessibleDec_npHard
    natAccessible_polyManyOneRed_intAccessible

/-- For an integer matrix on a finite alphabet and arbitrary real letter weights, the exact
weighted tail at `t` minus that at `t + 1` equals the weight of words scoring `t`.
For context, if the letter weights are nonnegative and sum to one, the product weights of all
words sum to one (`sum_bgLik`). The tail sums the weights of the words meeting its threshold
(`pValue_eq`), so it is a probability. -/
theorem pValue_sub_succ {α : Type*} [Fintype α] {m : ℕ} (q : α → ℝ)
    (W : Fin m → α → ℤ) (t : ℤ) : pValue q W t - pValue q W (t + 1) = scoreDist q W t := by
  classical
  simp only [pValue_eq, scoreDist_apply, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases lt_trichotomy (score W w) t with h | h | h
  · simp [h.not_ge, show ¬ t + 1 ≤ score W w by omega, h.ne]
  · simp [h]
  · simp [h.le, show t + 1 ≤ score W w by omega, h.ne']

/-- For an integer matrix on a finite alphabet with strictly positive letter weights, a target
`t` is accessible exactly when the product-weighted tail at `t + 1` is less than that at `t`.
No normalization is needed for this exact comparison; it is not a complexity bound. -/
theorem accessible_iff_pValue_drop {α : Type*} [Fintype α] {m : ℕ} (q : α → ℝ)
    (hq : ∀ b, 0 < q b) (W : Fin m → α → ℤ) (t : ℤ) :
    Accessible W t ↔ pValue q W (t + 1) < pValue q W t := by
  classical
  have hpos (w : Fin m → α) : 0 < bgLik q w := Finset.prod_pos fun i _ => hq (w i)
  rw [← sub_pos, pValue_sub_succ, scoreDist_apply,
    Finset.sum_pos_iff_of_nonneg (fun w _ => (hpos w).le)]
  simp [Accessible, hpos]

end Cslib.Bioinformatics.Motifs.PWM
