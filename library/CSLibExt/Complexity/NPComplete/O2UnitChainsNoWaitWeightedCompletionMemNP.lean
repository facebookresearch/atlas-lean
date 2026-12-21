/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# NP membership for the two-machine no-wait open shop with chains and weighted completion

The certificate gives a list of indices, two start-time columns and a column of running
costs. The verifier checks that the indices cover both input lists by requiring zero and
closure under successor up to each list length. It never loops up to a binary value.
All column lookups are total: even a malformed certificate defines candidate times and costs.
Injectivity of both arc columns excludes duplicate arcs and branching, and increasing times
exclude cycles. Ranking the occupied time slots preserves consecutive operations and bounds
the time columns independently of the weights.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyEncode polyDecode)
open F3UnitChainsWeightedCompletion (F3UnitChainsWeightedCompletionInstance WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)

private abbrev Word := List Bool

private def tags (t : Word) := (bitDecode (α := List ℕ) t).getD []

private def sweep (t d : Word) (P : ℕ → Prop) : Prop :=
  0 ∈ tags t ∧ ∀ i ∈ tags t, frameLt (encodeNat i) d = true → i + 1 ∈ tags t ∧ P i

private def separate (t d : Word) (f : ℕ → ℕ) : Prop :=
  sweep t d fun i => sweep t d fun j => f i = f j → i = j

private def cell (c : Word) (i : ℕ) := decodeNat (frameAt (encodeNat i) c)
private def src (e : Word) (i : ℕ) := decodeNat (firstFrame (frameAt (encodeNat i) e))
private def dst (e : Word) (i : ℕ) := decodeNat (afterFrame (frameAt (encodeNat i) e))

private def inspect (d e : Word) (K : ℕ) (t a b p : Word) : Prop :=
  separate t d (cell a) ∧ separate t d (cell b) ∧
  separate t e (src e) ∧ separate t e (dst e) ∧
  (sweep t e fun i =>
    frameLt (encodeNat (src e i)) d = true ∧ frameLt (encodeNat (dst e i)) d = true ∧
    max (cell a (src e i)) (cell b (src e i)) < min (cell a (dst e i)) (cell b (dst e i))) ∧
  (sweep t d fun i =>
    (cell a i + 1 = cell b i ∨ cell b i + 1 = cell a i) ∧
    cell p i + cell d i * (max (cell a i) (cell b i) + 1) ≤ cell p (i + 1) ∧
    cell p (i + 1) ≤ K)

open Classical in
private noncomputable def verify (q : Word × Word) : Bool :=
  let r := afterFrame q.1
  let s := afterFrame q.2
  (bitDecode (α := F3UnitChainsWeightedCompletionInstance) q.1).isSome &&
    decide (inspect (firstFrame q.1) (firstFrame r) (decodeNat (afterFrame r))
      (firstFrame q.2) (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)))

/-! ### Compiling the bounded checks on bit strings -/

open Classical in
private def Query (P : Word → Prop) : Prop := IsPolyTime fun s => decide (P s)

private theorem Query.join {P Q : Word → Prop} (hp : Query P) (hq : Query Q) :
    Query fun s => P s ∧ Q s := by
  classical
  unfold Query at *
  convert IsPolyTime.combine Bool.and hp hq using 2 with x
  simp

private theorem Query.not {P : Word → Prop} (hp : Query P) : Query fun s => ¬ P s := by
  unfold Query at *
  convert polyNotB hp using 2 with x
  simp

private theorem Query.imp {P Q : Word → Prop} (hp : Query P) (hq : Query Q) :
    Query fun s => P s → Q s := by
  simpa [not_and] using (hp.join hq.not).not

private theorem Query.either {P Q : Word → Prop} (hp : Query P) (hq : Query Q) :
    Query fun s => P s ∨ Q s := by
  simpa [imp_iff_not_or] using hp.not.imp hq

private theorem number {f : Word → Word} (hf : IsPolyTime f) :
    IsPolyTime fun s => decodeNat (f s) := by
  apply polyDecode
  simpa only [Function.comp_def, normalizeNat_eq_encode_decode, BinaryNatEncoding.bitEncode_nat]
    using hf.comp NormalizeMachine.isPolyTime_normalizeNat

private theorem one : IsPolyTime (fun _ : Word => (1 : ℕ)) := polyDecode (polyConst (encodeNat 1))

section
variable {f g : Word → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g)
include hf hg

private theorem plus : IsPolyTime fun s => f s + g s := by
  apply polyDecode
  simpa only [Function.comp_def, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
    using polyEncodeAdd (hf.comp polyEncode) (hg.comp polyEncode)

private theorem times : IsPolyTime fun s => f s * g s := by
  apply polyDecode
  simpa only [Function.comp_def, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
    using polyEncodeMul (hf.comp polyEncode) (hg.comp polyEncode)

private theorem same : Query fun s => f s = g s := by
  unfold Query
  convert polyNatEq (hf.comp polyEncode) (hg.comp polyEncode) using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp [BinaryNatEncoding.bitEncode_nat, decode_encodeNat]

private theorem less : Query fun s => f s < g s := by
  unfold Query
  convert polyNatLt (hf.comp polyEncode) (hg.comp polyEncode) using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp [BinaryNatEncoding.bitEncode_nat, decode_encodeNat]

private theorem atMost : Query fun s => f s ≤ g s := by
  simpa using (less hg hf).not

private theorem larger : IsPolyTime fun s => max (f s) (g s) := by
  apply polyDecode
  convert polyIte (less hf hg) (hg.comp polyEncode) (hf.comp polyEncode) using 2 with s
  simp only [Function.comp_apply, decide_eq_true_eq]
  split <;> simp_all only [max_eq_left, max_eq_right, not_lt, le_of_lt]

end

private theorem within {d : Word → Word} {i : Word → ℕ} (hd : IsPolyTime d) (hi : IsPolyTime i) :
    Query fun s => frameLt (encodeNat (i s)) (d s) = true := by
  unfold Query
  convert polyFrameLt (hi.comp polyEncode) hd using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp [BinaryNatEncoding.bitEncode_nat]

private theorem someTag {t : Word → Word} {P : Word → ℕ → Prop} (ht : IsPolyTime t)
    (hp : Query fun s => P (firstFrame s) (decodeNat (afterFrame s))) :
    Query fun s => ∃ i ∈ tags (t s), P s i := by
  classical
  have hid : IsPolyTime (fun s : Word => s) := polyDecode polyEncode
  unfold Query at *
  convert polyAnyF (P := fun s b => decide (P s (decodeNat b))) hp hid ht using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp only [tags, anyF, decode_list_nat, decide_eq_true_eq]
  cases undelimitBlocks (t s) <;> simp

private theorem hasTag {t : Word → Word} {i : Word → ℕ} (ht : IsPolyTime t) (hi : IsPolyTime i) :
    Query fun s => i s ∈ tags (t s) := by
  simpa using someTag (P := fun s j => j = i s) ht
    (same (number polyAfterFrame) (polyFirstFrame.comp hi))

private theorem sweepTime {t d : Word → Word} {P : Word → ℕ → Prop}
    (ht : IsPolyTime t) (hd : IsPolyTime d)
    (hp : Query fun s => P (firstFrame s) (decodeNat (afterFrame s))) :
    Query fun s => sweep (t s) (d s) (P s) := by
  have hz : IsPolyTime (fun _ : Word => (0 : ℕ)) := polyDecode (polyConst (encodeNat 0))
  have hi := number polyAfterFrame
  have h := someTag (P := fun s i => ¬ (frameLt (encodeNat i) (d s) = true →
    i + 1 ∈ tags (t s) ∧ P s i)) ht (((within (polyFirstFrame.comp hd) hi).imp
      ((hasTag (polyFirstFrame.comp ht) (plus hi one)).join hp)).not)
  simpa [sweep] using (hasTag ht hz).join h.not

private theorem separateTime {t d : Word → Word} {f : Word → ℕ → ℕ}
    (ht : IsPolyTime t) (hd : IsPolyTime d)
    (hf : ∀ {s : Word → Word} {i : Word → ℕ}, IsPolyTime s → IsPolyTime i →
      IsPolyTime fun r => f (s r) (i r)) : Query fun s => separate (t s) (d s) (f s) := by
  unfold separate
  apply sweepTime ht hd
  apply sweepTime (polyFirstFrame.comp ht) (polyFirstFrame.comp hd)
  have h := polyFirstFrame.comp polyFirstFrame
  have hi := number (polyFirstFrame.comp polyAfterFrame)
  have hj := number polyAfterFrame
  exact (same (hf h hi) (hf h hj)).imp (same hi hj)

private theorem readTime {d : Word → Word} {i : Word → ℕ} (hd : IsPolyTime d) (hi : IsPolyTime i) :
    IsPolyTime fun s => cell (d s) (i s) := number (polyFrameAt (hi.comp polyEncode) hd)

private theorem inspectTime {d e t a b p : Word → Word} {K : Word → ℕ}
    (hd : IsPolyTime d) (he : IsPolyTime e) (hk : IsPolyTime K) (ht : IsPolyTime t)
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hp : IsPolyTime p) :
    Query fun s => inspect (d s) (e s) (K s) (t s) (a s) (b s) (p s) := by
  unfold inspect
  refine (separateTime (f := fun s => cell (a s)) ht hd
    (fun hs hi => readTime (hs.comp ha) hi)).join ?_
  refine (separateTime (f := fun s => cell (b s)) ht hd
    (fun hs hi => readTime (hs.comp hb) hi)).join ?_
  refine (separateTime (f := fun s => src (e s)) ht he (fun hs hi =>
    number ((polyFrameAt (hi.comp polyEncode) (hs.comp he)).comp polyFirstFrame))).join ?_
  refine (separateTime (f := fun s => dst (e s)) ht he (fun hs hi =>
    number ((polyFrameAt (hi.comp polyEncode) (hs.comp he)).comp polyAfterFrame))).join ?_
  have hi := number polyAfterFrame
  have x := polyFirstFrame.comp ha
  have y := polyFirstFrame.comp hb
  have z := polyFirstFrame.comp hp
  have w := polyFirstFrame.comp hd
  apply Query.join
  · apply sweepTime ht he
    have r := polyFrameAt (hi.comp polyEncode) (polyFirstFrame.comp he)
    have u := number (r.comp polyFirstFrame)
    have v := number (r.comp polyAfterFrame)
    have m := larger (readTime x u) (readTime y u)
    simp only [lt_min_iff]
    exact (within w u).join ((within w v).join
      ((less m (readTime x v)).join (less m (readTime y v))))
  · apply sweepTime ht hd
    have l := readTime x hi
    have r := readTime y hi
    have next := readTime z (plus hi one)
    have cost := times (readTime w hi) (plus (larger l r) one)
    exact ((same (plus l one) r).either (same (plus r one) l)).join
      ((atMost (plus (readTime z hi) cost) next).join (atMost next (polyFirstFrame.comp hk)))

private theorem verifyTime : IsPolyTime verify := by
  classical
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have c := polyAfterFrame.comp hu
  have r := x.comp polyAfterFrame
  have s := c.comp polyAfterFrame
  have v := s.comp polyAfterFrame
  have dec : PolyDecodable F3UnitChainsWeightedCompletionInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat)
  have h := inspectTime (x.comp polyFirstFrame) (r.comp polyFirstFrame)
    (number (r.comp polyAfterFrame)) (c.comp polyFirstFrame) (s.comp polyFirstFrame)
    (v.comp polyFirstFrame) (v.comp polyAfterFrame)
  unfold Query at h
  refine polyFromRaw (IsPolyTime.combine Bool.and (dec _ x) h) ?_
  rintro ⟨u, w⟩
  have enc : bitEncode (u, w) = delimit (bitEncode u) ++ bitEncode w := rfl
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, enc, Function.comp_apply, firstFrame_delimit,
    afterFrame_delimit, unframeBits_encode, verify]

/-! ### Reading a successful scan -/

section
variable {α : Type} [BitstringEncoding α] {d t : Word} {ds : List α} {P : ℕ → Prop}
    (hd : bitDecode d = some ds)
include hd

private theorem inBounds (i : ℕ) : frameLt (encodeNat i) d = true ↔ i < ds.length := by
  simp [frameLt_decode hd, decode_encodeNat]

private theorem visit (h : sweep t d P) (i : Fin ds.length) : P i := by
  have step : ∀ j < ds.length, j ∈ tags t → j + 1 ∈ tags t ∧ P j := fun j hj hmem =>
    h.2 j hmem ((inBounds hd j).mpr hj)
  have covered (j : ℕ) (hj : j ≤ ds.length) : j ∈ tags t := by
    induction j with
    | zero => exact h.1
    | succ j ih => exact (step j hj (ih (by omega))).1
  exact (step i i.isLt (covered i i.isLt.le)).2

private theorem visitAll {m : ℕ} (hm : ds.length ≤ m) (hp : ∀ i : Fin ds.length, P i) :
    sweep (bitEncode (List.range (m + 1))) d P := by
  simp only [sweep, tags, bitDecode_bitEncode, Option.getD_some, List.mem_range, inBounds hd]
  exact ⟨by omega, fun i _ hi => ⟨by omega, hp ⟨i, hi⟩⟩⟩

private theorem distinct {f : ℕ → ℕ} (h : separate t d f) :
    Function.Injective (fun i : Fin ds.length => f i) :=
  fun i j he => Fin.ext (visit hd (visit hd h i) j he)

private theorem distinctAll {f : ℕ → ℕ} {m : ℕ} (hm : ds.length ≤ m)
    (hf : Function.Injective (fun i : Fin ds.length => f i)) :
    separate (bitEncode (List.range (m + 1))) d f :=
  visitAll hd hm fun _ => visitAll hd hm fun _ he => congrArg Fin.val (hf he)

private theorem atIndex (i : Fin ds.length) :
    bitDecode (frameAt (encodeNat i) d) = some (ds.get i) := by
  simpa [decode_encodeNat] using frameAt_decode hd (j := encodeNat i)
    (by simp [decode_encodeNat])

end

private theorem weight {d : Word} {ds : List ℕ} (hd : bitDecode d = some ds)
    (i : Fin ds.length) : cell d i = ds.get i := Option.some.inj (atIndex hd i)

private theorem ends {e : Word} {es : List (ℕ × ℕ)} (he : bitDecode e = some es)
    (i : Fin es.length) : src e i = (es.get i).1 ∧ dst e i = (es.get i).2 := by
  have h := decode_pair_fields (a := (es.get i).1) (b := (es.get i).2) (atIndex he i)
  exact ⟨Option.some.inj h.1, Option.some.inj h.2⟩

private theorem sound {d e t a b p : Word} {ds : List ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (hd : bitDecode d = some ds) (he : bitDecode e = some es) (h : inspect d e K t a b p) :
    WellFormed (ds, es, K) ∧ O2UnitChainsNoWaitWeightedCompletionFeasible (ds, es, K) := by
  obtain ⟨ha, hb, hu, hv, hedges, hjobs⟩ := h
  have left : Function.Injective fun i => (es.get i).1 := by
    simpa only [(ends he _).1] using distinct he hu
  have right : Function.Injective fun i => (es.get i).2 := by
    simpa only [(ends he _).2] using distinct he hv
  have edge : ∀ z ∈ es, z.1 < ds.length ∧ z.2 < ds.length ∧
      max (cell a z.1) (cell b z.1) < min (cell a z.2) (cell b z.2) := by
    rw [List.forall_mem_iff_get]
    intro i
    simpa only [(ends he i).1, (ends he i).2, inBounds hd] using visit he hedges i
  have rising {i j : ℕ} (hij : Relation.TransGen (fun i j => (i, j) ∈ es) i j) :
      cell a i < cell a j := by
    induction hij using Relation.TransGen.trans_induction_on with
    | single h => exact (le_max_left _ _).trans_lt ((edge _ h).2.2.trans_le (min_le_left _ _))
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  constructor
  · refine ⟨List.nodup_iff_injective_get.mpr (fun i j h => left (congrArg Prod.fst h)),
      fun z hz => ⟨(edge z hz).1, (edge z hz).2.1⟩, ?_, ?_, fun i hi => lt_irrefl _ (rising hi)⟩
    · rw [List.forall_mem_iff_get]
      intro i
      rw [List.forall_mem_iff_get]
      exact fun j h => congrArg es.get (left h)
    · rw [List.forall_mem_iff_get]
      intro i
      rw [List.forall_mem_iff_get]
      exact fun j h => congrArg es.get (right h)
  · let σ : Fin 2 → Fin ds.length → ℕ := fun k i => if k = 0 then cell a i else cell b i
    have hjob := visit hd hjobs
    refine ⟨σ, ⟨?_, ?_, ?_⟩, fun j => (hjob j).1, ?_⟩
    · intro k
      fin_cases k
      · exact distinct hd ha
      · exact distinct hd hb
    · intro j k l hkl
      have hne : cell a j ≠ cell b j := by have := (hjob j).1; omega
      fin_cases k <;> fin_cases l
      · rfl
      · exact (hne hkl).elim
      · exact (hne hkl.symm).elim
      · rfl
    · intro i j hij k l
      have hlt : max (cell a i) (cell b i) < min (cell a j) (cell b j) :=
        (edge (i.val, j.val) hij).2.2
      change (if k = 0 then cell a i else cell b i) + 1 ≤
        (if l = 0 then cell a j else cell b j)
      split_ifs <;> omega
    · let cost (i : ℕ) := cell d i * (max (cell a i) (cell b i) + 1)
      have total (n : ℕ) (hn : n ≤ ds.length) :
          ∑ i ∈ Finset.range n, cost i ≤ cell p n ∧ ∑ i ∈ Finset.range n, cost i ≤ K := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ]
          have step := (hjob ⟨n, hn⟩).2
          have le := (Nat.add_le_add_right (ih (by omega)).1 (cost n)).trans step.1
          exact ⟨le, le.trans step.2⟩
      have hsum := (total ds.length le_rfl).2
      rw [← Fin.sum_univ_eq_sum_range] at hsum
      change ∑ i : Fin ds.length, ds.get i * (max (cell a i) (cell b i) + 1) ≤ K
      simpa only [cost, weight hd] using hsum

/-! ### Compact schedules and short certificates -/

private theorem compact {ds : List ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (hf : O2UnitChainsNoWaitWeightedCompletionFeasible (ds, es, K)) :
    ∃ σ : Fin 2 → Fin ds.length → ℕ, IsUnitOpenShopSchedule 2 ds.length es σ ∧
      (∀ j, σ 0 j + 1 = σ 1 j ∨ σ 1 j + 1 = σ 0 j) ∧
      (∑ j, ds.get j * (max (σ 0 j) (σ 1 j) + 1)) ≤ K ∧ ∀ k i, σ k i ≤ 2 * ds.length := by
  obtain ⟨s, hs, hw, hc⟩ := hf
  let slots := Finset.univ.image fun q : Fin 2 × Fin ds.length => s q.1 q.2
  let below (x : ℕ) := slots.filter (· < x)
  let rank (x : ℕ) := (below x).card
  have mem (k i) : s k i ∈ slots := Finset.mem_image.mpr ⟨(k, i), Finset.mem_univ _, rfl⟩
  have lt {x y : ℕ} (hx : x ∈ slots) (h : x < y) : rank x < rank y := by
    apply Finset.card_lt_card
    refine ⟨fun z hz => ?_, fun hsub => ?_⟩
    · obtain ⟨hm, hz⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hm, lt_trans hz h⟩
    exact lt_irrefl x (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hx, h⟩))).2
  have inj {x y : ℕ} (hx : x ∈ slots) (hy : y ∈ slots) (h : rank x = rank y) : x = y := by
    rcases lt_trichotomy x y with hlt | he | hgt
    · exact ((lt hx hlt).ne h).elim
    · exact he
    · exact ((lt hy hgt).ne h.symm).elim
  have next {x y : ℕ} (hx : x ∈ slots) (h : x + 1 = y) : rank x + 1 = rank y := by
    subst y
    refine le_antisymm (lt hx (Nat.lt_succ_self _)) ?_
    apply le_trans _ (Finset.card_insert_le x (below x))
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hm, hz⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun hne =>
      Finset.mem_filter.mpr ⟨hm, by omega⟩)
  have le (x : ℕ) : rank x ≤ x := by
    apply le_trans _ (Finset.card_range x).le
    exact Finset.card_le_card fun _ hz => Finset.mem_range.mpr (Finset.mem_filter.mp hz).2
  refine ⟨fun k i => rank (s k i), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun k i j h => hs.1 k (inj (mem k i) (mem k j) h)
  · exact fun i k l h => hs.2.1 i (inj (mem k i) (mem l i) h)
  · exact fun i j h k l => lt (mem k i) (hs.2.2 i j h k l)
  · exact fun i => (hw i).imp (next (mem 0 i)) (next (mem 1 i))
  · exact le_trans (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _
      (Nat.add_le_add_right (max_le_max (le _) (le _)) 1)) hc
  · intro k i
    apply (Finset.card_filter_le slots _).trans
    simpa using (Finset.card_image_le (s := Finset.univ) (f := fun q : Fin 2 × Fin ds.length =>
      s q.1 q.2))

private def column {n : ℕ} (f : Fin n → ℕ) : Word := bitEncode (List.ofFn f)

private theorem entry {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : cell (column f) i = f i := by
  simpa [column, List.get_eq_getElem] using weight (bitDecode_bitEncode (List.ofFn f))
    ⟨i, by simp⟩

private theorem columnSize {n m : ℕ} (f : Fin n → ℕ) (h : ∀ i, (f i).size ≤ m) :
    (column f).length ≤ n * (2 * m + 1) := by
  simpa only [column, List.length_ofFn] using list_nat_encode_length_le (List.ofFn f) m (by
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact h i)

private theorem complete {d e : Word} {ds : List ℕ} {es : List (ℕ × ℕ)} {K m : ℕ}
    (hd : bitDecode d = some ds) (he : bitDecode e = some es)
    (hn : ds.length ≤ m) (hl : es.length ≤ m) (hk : K.size ≤ m + 1)
    (hw : WellFormed (ds, es, K)) (hf : O2UnitChainsNoWaitWeightedCompletionFeasible (ds, es, K)) :
    ∃ a b p : Word, inspect d e K (bitEncode (List.range (m + 1))) a b p ∧
      a.length ≤ m * (4 * m + 1) ∧ b.length ≤ m * (4 * m + 1) ∧
      p.length ≤ (m + 1) * (2 * (m + 1) + 1) := by
  obtain ⟨σ, hs, hwai, hcost, ht⟩ := compact hf
  let a := column (σ 0)
  let b := column (σ 1)
  let cost (i : ℕ) := cell d i * (max (cell a i) (cell b i) + 1)
  let total (i : ℕ) := ∑ j ∈ Finset.range i, cost j
  have sum (i : ℕ) (hi : i ≤ ds.length) : total i ≤ K := by
    apply le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hi) (f := cost))
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [cost, weight hd, a, b, entry] using hcost
  let f (i : Fin (ds.length + 1)) := total i
  have bound (k : Fin 2) : (column (σ k)).length ≤ m * (4 * m + 1) := by
    refine (columnSize (m := 2 * m) (σ k) (fun i => Nat.size_le.mpr
      (((ht k i).trans (Nat.mul_le_mul_left 2 hn)).trans_lt Nat.lt_two_pow_self))).trans ?_
    exact Nat.mul_le_mul hn (by omega)
  refine ⟨a, b, column f, ?_, bound 0, bound 1, ?_⟩
  · obtain ⟨hnd, hr, hsrc, hdst, _⟩ := hw
    refine ⟨distinctAll hd hn ?_, distinctAll hd hn ?_, distinctAll he hl ?_,
      distinctAll he hl ?_, visitAll he hl ?_, visitAll hd hn ?_⟩
    · simpa only [a, entry] using hs.1 0
    · simpa only [b, entry] using hs.1 1
    · intro i j hij
      simp only [(ends he i).1, (ends he j).1] at hij
      exact hnd.injective_get (hsrc _ (List.get_mem _ i) _ (List.get_mem _ j) hij)
    · intro i j hij
      simp only [(ends he i).2, (ends he j).2] at hij
      exact hnd.injective_get (hdst _ (List.get_mem _ i) _ (List.get_mem _ j) hij)
    · intro i
      simp only [(ends he i).1, (ends he i).2, inBounds hd]
      obtain ⟨hu, hv⟩ := hr _ (List.get_mem es i)
      let u : Fin ds.length := ⟨(es.get i).1, hu⟩
      let v : Fin ds.length := ⟨(es.get i).2, hv⟩
      have hprec := hs.2.2 u v (List.get_mem es i)
      refine ⟨hu, hv, ?_⟩
      change max (cell a u) (cell b u) < min (cell a v) (cell b v)
      simp only [a, b, entry, lt_min_iff, max_lt_iff]
      exact ⟨⟨hprec 0 0, hprec 1 0⟩, ⟨hprec 0 1, hprec 1 1⟩⟩
    · intro i
      refine ⟨by simpa only [a, b, entry] using hwai i, ?_⟩
      rw [show cell (column f) i = total i from entry f ⟨i, by omega⟩,
        show cell (column f) (i + 1) = total (i + 1) from entry f ⟨i + 1, by omega⟩]
      exact ⟨(Finset.sum_range_succ cost i).symm.le, sum _ i.isLt⟩
  · have hbits (i : Fin (ds.length + 1)) : (f i).size ≤ m + 1 :=
      (Nat.size_le_size (sum i (Nat.le_of_lt_succ i.isLt))).trans hk
    exact (columnSize f hbits).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hn))

private theorem budgetSize (x : Word) :
    (decodeNat (afterFrame (afterFrame x))).size ≤ x.length + 1 := by
  have h := length_normalizeNat_le (afterFrame (afterFrame x))
  rw [normalizeNat_eq_encode_decode, ← BinaryNatEncoding.bitEncode_nat,
    BinaryNatEncoding.length_bitEncode] at h
  exact h.trans (Nat.add_le_add_right ((length_afterFrame_le _).trans (length_afterFrame_le x)) 1)

/-- **NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|Σw_iC_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem o2UnitChainsNoWaitWeightedCompletion_mem_NP :
    o2UnitChainsNoWaitWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify, verifyTime, fun x => ?_⟩
  cases hx : bitDecode (α := F3UnitChainsWeightedCompletionInstance) x with
  | none => simp [o2UnitChainsNoWaitWeightedCompletionDec, hx, verify]
  | some inst =>
    obtain ⟨ds, es, K⟩ := inst
    obtain ⟨hd, hr⟩ := decode_pair_fields hx
    obtain ⟨he, hk⟩ := decode_pair_fields hr
    have hK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hk
    simp only [o2UnitChainsNoWaitWeightedCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      have hk' := budgetSize x
      rw [hK] at hk'
      obtain ⟨a, b, p, h, ha, hb, hp⟩ := complete hd he (decoded_fst_list_length_le hx)
        (decoded_middle_list_length_le hx) hk' hw hf
      let t := bitEncode (List.range (x.length + 1))
      have ht : t.length ≤ (x.length + 1) * (2 * (x.length + 1) + 1) :=
        bounded_nat_list_encode_length_le _ _ (by simp) (fun _ => List.mem_range.mp)
      refine ⟨delimit t ++ (delimit a ++ (delimit b ++ p)), ?_, ?_⟩
      · simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith
      · simpa only [verify, hx, Option.isSome_some, Bool.true_and, decide_eq_true_eq,
          afterFrame_delimit, firstFrame_delimit, hK] using h
    · rintro ⟨w, -, hw⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, decide_eq_true_eq, hK] at hw
      exact sound hd he hw

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletion
