/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DiscreteTimeCostTradeoffDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# DISCRETE TIME-COST TRADEOFF belongs to NP

A certificate is a list of records `(j, S, A, B)`, one per activity and in the order of the
activities: the chosen alternative `j`, the start time `S`, and two bounds `A` and `B` on the
running cost. The check `check i T` asks that the instance is well formed, that there are as many
records as activities, that the record of each activity `v` has `j < m(v)`, `S + t(v, j) ≤ d` and
`A + c(v, j) ≤ B`, that every arc `(u, v)` has `u < v < n` and `S_u + t(u, j_u) ≤ S_v`, and that
the `B` of each record is at most the `A` of the next one and the `B` of the last record is at most
the budget `b`. The alternatives of an activity are checked one consecutive pair at a time, which
suffices since their order is transitive. Times and costs are only added and compared, never
enumerated, so the certificate stays short when `d` and `b` are large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and a
  realization with start times that meet every precedence arc, the due date and the budget (the
  chosen costs of the activities up to `v` sum to at most the `B` of record `v`); a well-formed
  instance with a feasible realization `σ` and start times `S` passes the certificate whose record
  of activity `v` is `σ v`, `S v` and the sums of the chosen costs of the activities before `v` and
  up to `v`. On an encoding `x` of the instance, this certificate has at most `20 (|x| + 1)²` bits
  (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. Sums of two binary naturals are compared with a binary natural by `polyAddLe`, a
  bit-serial addition and comparison private to this module, built as the binary comparison of
  `FrameLoop` is. The consecutive pairs of a list `x` of frames are read in lockstep with the list
  `afterFrame x ++ delimit []`, whose last frame, the empty one, marks the end
  (`all2_next_decode`).
* `discreteTimeCostTradeoff_mem_NP`: DISCRETE TIME-COST TRADEOFF belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DiscreteTimeCostTradeoff

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

/-! ### Comparing a sum of two binary naturals with a binary natural

`polyAddLe` tests `a + b ≤ c` for binary naturals. The bits of `a`, `b` and `c` are read from the
low end, one per step, carrying the sum and remembering whether the low part of the sum read so far
is at most the low part of `c`, as the private comparison of
`Cslib.Complexity.PolynomialEncoding.FrameLoop` reads two numbers. Other membership proofs carry
the same test as private glue (the comparison kernel of
`CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership` decides it on a Turing machine), so
it can be folded with them into one shared lemma. -/

private theorem bitsVal_eq (a : List Bool) :
    bitsVal a = (a.headD false).toNat + 2 * bitsVal a.tail := by
  cases a with
  | nil => rfl
  | cons b l => cases b <;> simp [bitsVal]; omega

-- The state `delimit a ++ delimit b ++ delimit c ++ [le, cy]` of the comparison of `a + b` with
-- `c`, read from the low bits: the bits of `a`, `b` and `c` still to read, whether the low part of
-- the sum read so far is at most the low part of `c`, and the carry into the next bit.
private def stepA (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let c := firstFrame (afterFrame (afterFrame s))
  let v := afterFrame (afterFrame (afterFrame s))
  let x := a.headD false
  let y := b.headD false
  let z := c.headD false
  let le := v.headD false
  let cy := v.tail.headD false
  delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
    [if ((x ^^ y) ^^ cy) == z then le else z, (x && y) || (cy && (x ^^ y))]))

private theorem add_bit (x y z cy le : Bool) (A B C : ℕ) :
    (x.toNat + 2 * A + (y.toNat + 2 * B) + cy.toNat < z.toNat + 2 * C ∨
        (x.toNat + 2 * A + (y.toNat + 2 * B) + cy.toNat = z.toNat + 2 * C ∧ le = true)) ↔
      (A + B + ((x && y) || (cy && (x ^^ y))).toNat < C ∨
        (A + B + ((x && y) || (cy && (x ^^ y))).toNat = C ∧
          (if ((x ^^ y) ^^ cy) == z then le else z) = true)) := by
  cases x <;> cases y <;> cases z <;> cases cy <;> cases le <;> simp <;> omega

private theorem stepA_iterate : ∀ (k : ℕ) (a b c : List Bool) (le cy : Bool),
    a.length ≤ k → b.length ≤ k → c.length ≤ k →
      stepA^[k + 1] (delimit a ++ (delimit b ++ (delimit c ++ [le, cy]))) =
        delimit [] ++ (delimit [] ++ (delimit [] ++
          [decide (bitsVal a + bitsVal b + cy.toNat < bitsVal c ∨
            (bitsVal a + bitsVal b + cy.toNat = bitsVal c ∧ le = true)), false])) := by
  intro k
  induction k with
  | zero =>
    intro a b c le cy ha hb hc
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : b.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : c.length = 0)]
    cases cy <;> cases le <;> simp [stepA, bitsVal]
  | succ k ih =>
    intro a b c le cy ha hb hc
    rw [Function.iterate_succ_apply]
    have hs : stepA (delimit a ++ (delimit b ++ (delimit c ++ [le, cy]))) =
        delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
          [if ((a.headD false ^^ b.headD false) ^^ cy) == c.headD false then le
            else c.headD false,
            (a.headD false && b.headD false) || (cy && (a.headD false ^^ b.headD false))])) := by
      simp [stepA]
    rw [hs, ih _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega), bitsVal_eq a,
      bitsVal_eq b, bitsVal_eq c]
    congr 4
    exact decide_eq_decide.mpr (add_bit _ _ _ _ _ _ _ _).symm

private theorem length_stepA (s : List Bool) : (stepA s).length ≤ s.length + 6 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  simp only [stepA, List.length_append, length_delimit, List.length_tail, List.length_cons,
    List.length_nil]
  omega

private theorem polyStepA : IsPolyTime stepA := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hx := polyHead hF
  have hy := polyHead (hA.comp hF)
  have hz := polyHead ((hA.comp hA).comp hF)
  have hle := polyHead ((hA.comp hA).comp hA)
  have hcy := polyHead (((hA.comp hA).comp hA).comp polyTail)
  have hxy := combine (fun p q => p ^^ q) hx hy
  have hsum := combine (fun p q => p ^^ q) hxy hcy
  have heq := combine (fun p q => p == q) hsum hz
  have hnew := polyIteB heq hle hz
  have hcout := combine Bool.or (combine Bool.and hx hy) (combine Bool.and hcy hxy)
  have h := polyPack (hF.comp polyTail) (polyPack ((hA.comp hF).comp polyTail)
    (polyPack (((hA.comp hA).comp hF).comp polyTail)
      (polyAppend (hnew.comp isPolyTime_singleton) (hcout.comp isPolyTime_singleton))))
  convert h using 2 with s
  simp only [stepA, Function.comp_apply, List.singleton_append]

-- The comparison of `normalizeNat a + normalizeNat b` with `normalizeNat c` on
-- `delimit a ++ delimit b ++ c`.
private def addCompare (s : List Bool) : List Bool :=
  let t := delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)) ++
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame s))) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame s))) ++
        [true, false]))
  afterFrame (afterFrame (afterFrame (stepA^[(bitEncode t).length + 1] t)))

private theorem polyAddCompare : IsPolyTime addCompare := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hinit := polyPack (polyFirstFrame.comp hN)
    (polyPack ((polyAfterFrame.comp polyFirstFrame).comp hN)
      (polyPack ((polyAfterFrame.comp polyAfterFrame).comp hN) (polyConst [true, false])))
  have hiter := IsPolyTime.iterate polyStepA 18 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepA t
    omega)
  exact (hinit.comp hiter).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)

private theorem addCompare_eq (s : List Bool) :
    addCompare s = [decide (decodeNat (firstFrame s) + decodeNat (firstFrame (afterFrame s)) ≤
      decodeNat (afterFrame (afterFrame s))), false] := by
  have hval (p : List Bool) :
      bitsVal (Cslib.Complexity.FramedCNF.normalizeNat p) = decodeNat p := by
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, bitsVal_encodeNat]
  simp only [addCompare]
  rw [stepA_iterate]
  · simp only [afterFrame_delimit, hval, Bool.toNat_false, add_zero, and_true, List.cons.injEq]
    exact decide_eq_decide.mpr le_iff_lt_or_eq.symm
  all_goals rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega

/-- Comparing a sum of two binary naturals with a binary natural is polynomial-time. -/
private theorem polyAddLe {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) ≤ decodeNat (c s)) := by
  have h := (polyPack ha (polyPack hb hc)).comp (polyHead polyAddCompare)
  simpa [Function.comp_def, addCompare_eq] using h

/-! ### Checks on consecutive pairs

A list of frames `x` is read one consecutive pair at a time by the lockstep check of `x` against
`afterFrame x ++ delimit []`. Like `polyAddLe`, this reading is private glue that other membership
proofs which check consecutive pairs can share once it is folded into one shared lemma. -/

/-- `nextAll P l` asks `P a (some a')` of each element `a` of `l` followed by `a'`, and
`P a none` of the last element `a`; it is `false` on the empty list. -/
private def nextAll {α : Type} (P : α → Option α → Bool) : List α → Bool
  | [] => false
  | [a] => P a none
  | a :: b :: l => P a (some b) && nextAll P (b :: l)

private theorem nextAll_iff {α : Type} (P : α → Option α → Bool) :
    ∀ l : List α, nextAll P l = true ↔ l ≠ [] ∧ ∀ k (hk : k < l.length), P l[k] l[k + 1]? = true
  | [] => by simp [nextAll]
  | [a] => by
    constructor
    · intro h
      refine ⟨List.cons_ne_nil a [], fun k hk => ?_⟩
      obtain rfl : k = 0 := by simpa using hk
      simpa [nextAll] using h
    · rintro ⟨-, h⟩
      simpa [nextAll] using h 0 (by simp)
  | a :: b :: l => by
    rw [nextAll, Bool.and_eq_true, nextAll_iff P (b :: l)]
    constructor
    · rintro ⟨h0, -, h⟩
      refine ⟨List.cons_ne_nil a _, fun k hk => ?_⟩
      cases k with
      | zero => simpa using h0
      | succ k => simpa using h k (by simp at hk ⊢; omega)
    · rintro ⟨-, h⟩
      refine ⟨h 0 (by simp), List.cons_ne_nil b l, fun k hk => ?_⟩
      exact h (k + 1) (by simp at hk ⊢; omega)

private theorem zip_next_all {α : Type} [BitstringEncoding α] {P : List Bool → List Bool → Bool}
    {Q : α → Option α → Bool}
    (hsome : ∀ y z a b, bitDecode (α := α) y = some a → bitDecode (α := α) z = some b →
      P y z = Q a (some b))
    (hnone : ∀ y a, bitDecode (α := α) y = some a → P y [] = Q a none) {b : List Bool} {a : α}
    {bs : List (List Bool)} {as : List α} (hb : bitDecode (α := α) b = some a)
    (hf : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as) :
    (((b :: bs).zip (bs ++ [[]])).all fun p => P p.1 p.2) = nextAll Q (a :: as) := by
  induction hf generalizing b a with
  | nil => simp [nextAll, hnone b a hb]
  | @cons b' a' bs' as' hb' _ ih =>
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, ih hb', hsome _ _ _ _ hb hb']
    rfl

/-- **Consecutive pairs of a decoded list.** On a bit string `x` that decodes as the list `as`, the
lockstep check of `x` against `afterFrame x ++ delimit []` reads each element of `as` with the next
one, and the last element with the empty end marker. -/
private theorem all2_next_decode {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → List Bool → Bool} {Q : α → Option α → Bool} {c x : List Bool}
    {as : List α} (hx : bitDecode (α := List α) x = some as)
    (hsome : ∀ y z a b, bitDecode (α := α) y = some a → bitDecode (α := α) z = some b →
      P c y z = Q a (some b))
    (hnone : ∀ y a, bitDecode (α := α) y = some a → P c y [] = Q a none) :
    all2 P c x (afterFrame x ++ delimit []) = nextAll Q as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs]
  cases hf with
  | nil => rfl
  | @cons b a bs' as' hba hrest =>
    have hafter : afterFrame ((b :: bs').map delimit).flatten = (bs'.map delimit).flatten := by
      simp [afterFrame_delimit]
    have hys : (bs'.map delimit).flatten ++ delimit [] = ((bs' ++ [[]]).map delimit).flatten := by
      simp
    rw [hafter, hys, all2_frames]
    simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add, decide_true,
      Bool.true_and]
    exact zip_next_all (P := P c) hsome hnone hba hrest

/-! ### The check on decoded instances -/

/-- A record of the certificate: the chosen alternative `j`, the start time `S` and the bounds
`A` and `B` on the running cost of an activity. -/
private abbrev Rec := ℕ × ℕ × ℕ × ℕ

/-- The certificate: one record per activity. -/
private abbrev Certificate := List Rec

/-- An alternative `p` is followed by `q` with a larger time and a smaller cost, or is the last
one. -/
private def altStep (p : ℕ × ℕ) : Option (ℕ × ℕ) → Bool
  | none => true
  | some q => decide (p.1 < q.1) && decide (q.2 < p.2)

/-- The `B` of a record `r` is at most the `A` of the next record, or, for the last record, at
most the budget `b`. -/
private def recStep (b : ℕ) (r : Rec) : Option Rec → Bool
  | none => decide (r.2.2.2 ≤ b)
  | some r' => decide (r.2.2.2 ≤ r'.2.2.1)

/-- The record `r` of an activity with alternatives `l`: `j < m`, `S + t_j ≤ d` and
`A + c_j ≤ B`. -/
private def recOk (d : ℕ) (l : List (ℕ × ℕ)) (r : Rec) : Bool :=
  decide (r.1 < l.length) && decide (r.2.1 + (l.getD r.1 (0, 0)).1 ≤ d) &&
    decide (r.2.2.1 + (l.getD r.1 (0, 0)).2 ≤ r.2.2.2)

/-- An arc `(u, v)` has `u < v < n` and `S_u + t(u, j_u) ≤ S_v`. -/
private def arcOk (n : ℕ) (alts : List (List (ℕ × ℕ))) (T : Certificate) (a : ℕ × ℕ) : Bool :=
  decide (a.1 < a.2) && decide (a.2 < n) &&
    decide ((T.getD a.1 (0, 0, 0, 0)).2.1 +
        ((alts.getD a.1 []).getD (T.getD a.1 (0, 0, 0, 0)).1 (0, 0)).1 ≤
      (T.getD a.2 (0, 0, 0, 0)).2.1)

/-- The check of a certificate against a decoded instance. -/
private def check (i : DiscreteTimeCostTradeoffInstance) (T : Certificate) : Bool :=
  decide (i.2.2.1.length = i.1) && i.2.2.1.all (nextAll altStep) &&
    (decide (i.2.2.1.length = T.length) &&
      (i.2.2.1.zip T).all fun p => recOk i.2.2.2.1 p.1 p.2) &&
    i.2.1.all (arcOk i.1 i.2.2.1 T) && (T.isEmpty || nextAll (recStep i.2.2.2.2) T)

private theorem nextAll_altStep_iff (l : List (ℕ × ℕ)) :
    nextAll altStep l = true ↔ l ≠ [] ∧ l.Pairwise fun x y => x.1 < y.1 ∧ y.2 < x.2 := by
  have htrans : Trans (fun x y : ℕ × ℕ => x.1 < y.1 ∧ y.2 < x.2)
      (fun x y : ℕ × ℕ => x.1 < y.1 ∧ y.2 < x.2) (fun x y : ℕ × ℕ => x.1 < y.1 ∧ y.2 < x.2) :=
    ⟨fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩
  rw [nextAll_iff, ← @List.isChain_iff_pairwise _ _ _ htrans, List.isChain_iff_getElem]
  refine and_congr_right fun _ => ⟨fun h k hk => ?_, fun h k hk => ?_⟩
  · have := h k (by omega)
    rw [List.getElem?_eq_getElem hk] at this
    simpa [altStep] using this
  · by_cases hk' : k + 1 < l.length
    · rw [List.getElem?_eq_getElem hk']
      simpa [altStep] using h k hk'
    · rw [List.getElem?_eq_none (by omega)]
      rfl

private theorem recOk_at {d : ℕ} {alts : List (List (ℕ × ℕ))} {T : Certificate}
    (hlen : alts.length = T.length) (h : ∀ p ∈ alts.zip T, recOk d p.1 p.2 = true) {v : ℕ}
    (hv : v < alts.length) : recOk d (alts.getD v []) (T.getD v (0, 0, 0, 0)) = true := by
  rw [List.getD_eq_getElem _ _ hv, List.getD_eq_getElem _ _ (hlen ▸ hv)]
  have hz : v < (alts.zip T).length := by simp [hv, ← hlen]
  simpa [List.getElem_zip] using h _ (List.getElem_mem hz)

-- The costs of the first `k + 1` activities sum to at most the `B` of record `k`.
private theorem sum_le_of_chain {n : ℕ} {T : Certificate} {c : ℕ → ℕ}
    (hrec : ∀ v < n, (T.getD v (0, 0, 0, 0)).2.2.1 + c v ≤ (T.getD v (0, 0, 0, 0)).2.2.2)
    (hnext : ∀ k, k + 1 < n →
      (T.getD k (0, 0, 0, 0)).2.2.2 ≤ (T.getD (k + 1) (0, 0, 0, 0)).2.2.1) :
    ∀ k < n, ∑ v ∈ Finset.range (k + 1), c v ≤ (T.getD k (0, 0, 0, 0)).2.2.2 := by
  intro k
  induction k with
  | zero =>
    intro hk
    have := hrec 0 hk
    rw [Finset.sum_range_succ, Finset.sum_range_zero]
    omega
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ]
    have h₁ := ih (by omega)
    have h₂ := hnext k hk
    have h₃ := hrec (k + 1) hk
    omega

/-- **Soundness.** A passing certificate gives a well-formed instance with a realization and start
times that meet every precedence arc, the due date and the budget. -/
private theorem check_sound {i : DiscreteTimeCostTradeoffInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ DiscreteTimeCostTradeoffFeasible i := by
  obtain ⟨n, arcs, alts, d, b⟩ := i
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hn, halts⟩, hlen, hrec⟩, harcs⟩, hchain⟩ := h
  simp only [arcOk, Bool.and_eq_true, decide_eq_true_eq] at harcs
  have hrec' : ∀ v < n, (T.getD v (0, 0, 0, 0)).1 < (alts.getD v []).length ∧
      (T.getD v (0, 0, 0, 0)).2.1 +
        ((alts.getD v []).getD (T.getD v (0, 0, 0, 0)).1 (0, 0)).1 ≤ d ∧
      (T.getD v (0, 0, 0, 0)).2.2.1 +
        ((alts.getD v []).getD (T.getD v (0, 0, 0, 0)).1 (0, 0)).2 ≤
          (T.getD v (0, 0, 0, 0)).2.2.2 := by
    intro v hv
    have := recOk_at hlen hrec (v := v) (by omega)
    simp only [recOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  refine ⟨⟨fun a ha => (harcs a ha).1, hn, fun l hl => (nextAll_altStep_iff l).mp (halts l hl)⟩,
    fun v => (T.getD v (0, 0, 0, 0)).1, fun v hv => (hrec' v hv).1,
    ⟨fun v => (T.getD v (0, 0, 0, 0)).2.1, fun a ha => (harcs a ha).2,
      fun v hv => (hrec' v hv).2.1⟩, ?_⟩
  -- The running cost bounds chain up to the budget.
  dsimp only
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have hT : T.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]
    omega
  rw [hT, Bool.false_eq_true, false_or, nextAll_iff] at hchain
  obtain ⟨-, hstep⟩ := hchain
  have hnext : ∀ k, k + 1 < n →
      (T.getD k (0, 0, 0, 0)).2.2.2 ≤ (T.getD (k + 1) (0, 0, 0, 0)).2.2.1 := by
    intro k hk
    have := hstep k (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at this
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simpa [recStep] using this
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hlast : (T.getD m (0, 0, 0, 0)).2.2.2 ≤ b := by
    have := hstep m (by omega)
    rw [List.getElem?_eq_none (by omega)] at this
    rw [List.getD_eq_getElem _ _ (by omega)]
    simpa [recStep] using this
  exact (sum_le_of_chain (fun v hv => (hrec' v hv).2.2) hnext m (by omega)).trans hlast

/-- The certificate of a realization `σ` and start times `S`: the record of activity `v` is
`σ v`, `S v` and the sums of the chosen costs of the activities before `v` and up to `v`. -/
private def certificateOf (i : DiscreteTimeCostTradeoffInstance) (σ S : ℕ → ℕ) : Certificate :=
  List.ofFn fun v : Fin i.1 =>
    (σ v, S v, ∑ u ∈ Finset.range v, cost i σ u, ∑ u ∈ Finset.range (v + 1), cost i σ u)

private theorem length_certificateOf (i : DiscreteTimeCostTradeoffInstance) (σ S : ℕ → ℕ) :
    (certificateOf i σ S).length = i.1 := by
  simp [certificateOf]

private theorem getD_certificateOf (i : DiscreteTimeCostTradeoffInstance) (σ S : ℕ → ℕ) {v : ℕ}
    (hv : v < i.1) : (certificateOf i σ S).getD v (0, 0, 0, 0) =
      (σ v, S v, ∑ u ∈ Finset.range v, cost i σ u, ∑ u ∈ Finset.range (v + 1), cost i σ u) := by
  rw [List.getD_eq_getElem _ _ (by rw [length_certificateOf]; exact hv)]
  simp [certificateOf]

/-- **Completeness.** A well-formed instance with a realization and start times that meet every
precedence arc, the due date and the budget passes their certificate. -/
private theorem check_complete {i : DiscreteTimeCostTradeoffInstance} (hw : WellFormed i)
    {σ : ℕ → ℕ} (hσ : ∀ v < i.1, σ v < (alternatives i v).length) {S : ℕ → ℕ}
    (hS : ∀ a ∈ i.2.1, S a.1 + time i σ a.1 ≤ S a.2)
    (hd : ∀ v < i.1, S v + time i σ v ≤ i.2.2.2.1)
    (hb : ∑ v ∈ Finset.range i.1, cost i σ v ≤ i.2.2.2.2) :
    check i (certificateOf i σ S) = true := by
  obtain ⟨harcs, hlen, halts⟩ := hw
  have hT := length_certificateOf i σ S
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨hlen, fun l hl => (nextAll_altStep_iff l).mpr (halts l hl)⟩, by rw [hlen, hT],
    fun p hp => ?_⟩, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk₁ : k < i.2.2.1.length := by simp at hk; omega
    have hk₂ : k < i.1 := by omega
    rw [List.getElem_zip, ← List.getD_eq_getElem _ [] hk₁,
      ← List.getD_eq_getElem _ (0, 0, 0, 0) (by rw [hT]; exact hk₂), getD_certificateOf i σ S hk₂]
    simp only [recOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hσ k hk₂, hd k hk₂⟩, ?_⟩
    rw [Finset.sum_range_succ]
    rfl
  · obtain ⟨h₁, h₂⟩ := harcs a ha
    simp only [arcOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨h₁, h₂⟩, ?_⟩
    rw [getD_certificateOf i σ S (by omega), getD_certificateOf i σ S h₂]
    exact hS a ha
  · by_cases hn : i.1 = 0
    · left
      rw [List.isEmpty_iff, ← List.length_eq_zero_iff, hT, hn]
    · right
      rw [nextAll_iff]
      refine ⟨fun h => hn (by rw [← hT, h, List.length_nil]), fun k hk => ?_⟩
      rw [hT] at hk
      rw [← List.getD_eq_getElem _ (0, 0, 0, 0), getD_certificateOf i σ S hk]
      by_cases hk' : k + 1 < i.1
      · rw [List.getElem?_eq_getElem (by rw [hT]; exact hk'),
          ← List.getD_eq_getElem _ (0, 0, 0, 0), getD_certificateOf i σ S hk']
        simp [recStep]
      · rw [List.getElem?_eq_none (by rw [hT]; omega)]
        have hk'' : k + 1 = i.1 := by omega
        simpa [recStep, hk''] using hb

/-! ### The check on raw bit strings -/

/-- `altStep`, read on alternatives `p` and `q`, where `q = []` marks the end of the list. -/
private def altStepRaw (_c p q : List Bool) : Bool :=
  q.isEmpty || (decide (decodeNat (firstFrame p) < decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame q) < decodeNat (afterFrame p)))

/-- The alternatives `l` of an activity, read on `delimit c ++ l`. -/
private def altsOkRaw (_c l : List Bool) : Bool :=
  all2 altStepRaw [] l (afterFrame l ++ delimit [])

/-- `recOk`, read on the due date `D`, the alternatives `l` of an activity and its record `r`. -/
private def recOkRaw (D l r : List Bool) : Bool :=
  frameLt (firstFrame r) l &&
    decide (decodeNat (firstFrame (afterFrame r)) +
      decodeNat (firstFrame (frameAt (firstFrame r) l)) ≤ decodeNat D) &&
    decide (decodeNat (firstFrame (afterFrame (afterFrame r))) +
      decodeNat (afterFrame (frameAt (firstFrame r) l)) ≤
        decodeNat (afterFrame (afterFrame (afterFrame r))))

/-- `arcOk`, read on `delimit (delimit N ++ delimit L ++ w) ++ a`, where `N` is the number of
activities, `L` the list of their alternatives and `w` the certificate. -/
private def arcOkRaw (c a : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) < decodeNat (afterFrame a)) &&
    decide (decodeNat (afterFrame a) < decodeNat (firstFrame c)) &&
    decide (decodeNat (firstFrame (afterFrame
          (frameAt (firstFrame a) (afterFrame (afterFrame c))))) +
        decodeNat (firstFrame (frameAt
          (firstFrame (frameAt (firstFrame a) (afterFrame (afterFrame c))))
          (frameAt (firstFrame a) (firstFrame (afterFrame c))))) ≤
      decodeNat (firstFrame (afterFrame (frameAt (afterFrame a) (afterFrame (afterFrame c))))))

/-- `recStep`, read on the budget `Bud` and records `r` and `r'`, where `r' = []` marks the end of
the certificate. -/
private def recStepRaw (Bud r r' : List Bool) : Bool :=
  if r'.isEmpty then !decide (decodeNat Bud < decodeNat (afterFrame (afterFrame (afterFrame r))))
  else !decide (decodeNat (firstFrame (afterFrame (afterFrame r'))) <
    decodeNat (afterFrame (afterFrame (afterFrame r))))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  frameCountEq (firstFrame x) (firstFrame (afterFrame (afterFrame x))) &&
    allF altsOkRaw [] (firstFrame (afterFrame (afterFrame x))) &&
    all2 recOkRaw (firstFrame (afterFrame (afterFrame (afterFrame x))))
      (firstFrame (afterFrame (afterFrame x))) w &&
    allF arcOkRaw
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame (afterFrame x))) ++ w))
      (firstFrame (afterFrame x)) &&
    (w.isEmpty || all2 recStepRaw (afterFrame (afterFrame (afterFrame (afterFrame x)))) w
      (afterFrame w ++ delimit []))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := DiscreteTimeCostTradeoffInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem isEmpty_of_decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {y : List Bool} {p : α × β} (h : bitDecode y = some p) : y.isEmpty = false := by
  obtain ⟨a, b⟩ := p
  obtain ⟨q, r, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  cases q <;> rfl

private theorem isEmpty_of_decode_list {α : Type} [BitstringEncoding α] {w : List Bool}
    {T : List α} (h : bitDecode (α := List α) w = some T) : w.isEmpty = T.isEmpty := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some T at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  cases hf with
  | nil => rfl
  | @cons b a bs' as' _ _ => cases b <;> rfl

-- Past the end of a decoded list, `frameAt` is the empty bit string.
private theorem frameAt_of_le {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) {j : List Bool} (hj : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  simp only [frameAt, hb]
  exact List.getD_eq_default _ _ (by omega)

-- The time and the cost of the alternative at an index of a decoded list of alternatives.
private theorem alt_fields {l : List Bool} {L : List (ℕ × ℕ)} (h : bitDecode l = some L)
    (j : List Bool) :
    decodeNat (firstFrame (frameAt j l)) = (L.getD (decodeNat j) (0, 0)).1 ∧
      decodeNat (afterFrame (frameAt j l)) = (L.getD (decodeNat j) (0, 0)).2 := by
  by_cases hj : decodeNat j < L.length
  · have hp := frameAt_decode h hj
    rw [List.getD_eq_getElem _ _ hj]
    generalize L[decodeNat j] = p at hp ⊢
    obtain ⟨t, c⟩ := p
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    exact ⟨Option.some.inj h₁, Option.some.inj h₂⟩
  · rw [frameAt_of_le h (by omega), List.getD_eq_default _ _ (by omega)]
    exact ⟨rfl, rfl⟩

-- The alternative and the start time of the record at an index of a decoded certificate.
private theorem rec_fields {w : List Bool} {T : Certificate} (h : bitDecode w = some T)
    (u : List Bool) :
    decodeNat (firstFrame (frameAt u w)) = (T.getD (decodeNat u) (0, 0, 0, 0)).1 ∧
      decodeNat (firstFrame (afterFrame (frameAt u w))) =
        (T.getD (decodeNat u) (0, 0, 0, 0)).2.1 := by
  by_cases hu : decodeNat u < T.length
  · have hp := frameAt_decode h hu
    rw [List.getD_eq_getElem _ _ hu]
    generalize T[decodeNat u] = r at hp ⊢
    obtain ⟨j, S, A, B⟩ := r
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    obtain ⟨h₃, -⟩ := decode_pair_fields h₂
    exact ⟨Option.some.inj h₁, Option.some.inj h₃⟩
  · rw [frameAt_of_le h (by omega), List.getD_eq_default _ _ (by omega)]
    exact ⟨rfl, rfl⟩

-- The alternatives of the activity at an index of a decoded list of alternative lists.
private theorem alts_frameAt {A : List Bool} {alts : List (List (ℕ × ℕ))}
    (h : bitDecode A = some alts) (u : List Bool) :
    bitDecode (α := List (ℕ × ℕ)) (frameAt u A) = some (alts.getD (decodeNat u) []) := by
  by_cases hu : decodeNat u < alts.length
  · rw [List.getD_eq_getElem _ _ hu]
    exact frameAt_decode h hu
  · rw [frameAt_of_le h (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

private theorem altsOkRaw_eq (c : List Bool) {l : List Bool} {L : List (ℕ × ℕ)}
    (hl : bitDecode l = some L) : altsOkRaw c l = nextAll altStep L := by
  refine all2_next_decode hl (fun y z p q hy hz => ?_) (fun y p hy => ?_)
  · obtain ⟨t, k⟩ := p
    obtain ⟨t', k'⟩ := q
    obtain ⟨hy₁, hy₂⟩ := decode_pair_fields hy
    obtain ⟨hz₁, hz₂⟩ := decode_pair_fields hz
    simp only [altStepRaw, altStep, isEmpty_of_decode_pair hz, Bool.false_or, Option.some.inj hy₁,
      Option.some.inj hy₂, Option.some.inj hz₁, Option.some.inj hz₂]
  · simp [altStepRaw, altStep]

private theorem recOkRaw_eq (D : List Bool) {l r : List Bool} {L : List (ℕ × ℕ)} {R : Rec}
    (hl : bitDecode l = some L) (hr : bitDecode r = some R) :
    recOkRaw D l r = recOk (decodeNat D) L R := by
  obtain ⟨j, S, A, B⟩ := R
  obtain ⟨hj, hr₁⟩ := decode_pair_fields hr
  obtain ⟨hS, hr₂⟩ := decode_pair_fields hr₁
  obtain ⟨hA, hB⟩ := decode_pair_fields hr₂
  have ej := Option.some.inj hj
  obtain ⟨et, ec⟩ := alt_fields hl (firstFrame r)
  simp only [recOkRaw, recOk, frameLt_decode hl, et, ec, ej, Option.some.inj hS,
    Option.some.inj hA, Option.some.inj hB]

private theorem arcOkRaw_eq (N : List Bool) {A w a : List Bool} {alts : List (List (ℕ × ℕ))}
    {T : Certificate} {arc : ℕ × ℕ} (hA : bitDecode A = some alts) (hw : bitDecode w = some T)
    (ha : bitDecode a = some arc) :
    arcOkRaw (delimit N ++ (delimit A ++ w)) a = arcOk (decodeNat N) alts T arc := by
  obtain ⟨u, v⟩ := arc
  obtain ⟨hu, hv⟩ := decode_pair_fields ha
  have eu := Option.some.inj hu
  have ev := Option.some.inj hv
  obtain ⟨eju, eSu⟩ := rec_fields hw (firstFrame a)
  obtain ⟨-, eSv⟩ := rec_fields hw (afterFrame a)
  obtain ⟨et, -⟩ := alt_fields (alts_frameAt hA (firstFrame a))
    (firstFrame (frameAt (firstFrame a) w))
  simp only [arcOkRaw, arcOk, firstFrame_delimit, afterFrame_delimit, et, eju, eSu, eSv, eu, ev]

private theorem recStepRaw_eq {Bud r : List Bool} {R : Rec} (hr : bitDecode r = some R) :
    (∀ r' R', bitDecode (α := Rec) r' = some R' →
      recStepRaw Bud r r' = recStep (decodeNat Bud) R (some R')) ∧
      recStepRaw Bud r [] = recStep (decodeNat Bud) R none := by
  obtain ⟨j, S, A, B⟩ := R
  obtain ⟨-, hr₁⟩ := decode_pair_fields hr
  obtain ⟨-, hr₂⟩ := decode_pair_fields hr₁
  obtain ⟨-, hB⟩ := decode_pair_fields hr₂
  refine ⟨fun r' R' hr' => ?_, ?_⟩
  · obtain ⟨j', S', A', B'⟩ := R'
    obtain ⟨-, hr₁'⟩ := decode_pair_fields hr'
    obtain ⟨-, hr₂'⟩ := decode_pair_fields hr₁'
    obtain ⟨hA', -⟩ := decode_pair_fields hr₂'
    simp only [recStepRaw, recStep, isEmpty_of_decode_pair hr', Bool.false_eq_true, ite_false,
      Option.some.inj hB, Option.some.inj hA']
    rw [Bool.eq_iff_iff]
    simp
  · simp only [recStepRaw, recStep, List.isEmpty_nil, ite_true, Option.some.inj hB]
    rw [Bool.eq_iff_iff]
    simp

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : DiscreteTimeCostTradeoffInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨n, arcs, alts, d, b⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hArcs, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hAlts, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hD, hB⟩ := decode_pair_fields hx₃
  simp only [checkRaw, check]
  rw [frameCountEq_decode hAlts, allF_decode hAlts (fun l L hl => altsOkRaw_eq [] hl),
    all2_decode hAlts hw (fun l r L R hl hr => recOkRaw_eq _ hl hr),
    allF_decode hArcs (fun a arc ha => arcOkRaw_eq _ hAlts hw ha),
    all2_next_decode hw (fun r r' R R' hr hr' => (recStepRaw_eq hr).1 r' R' hr')
      (fun r R hr => (recStepRaw_eq hr).2),
    isEmpty_of_decode_list hw, Option.some.inj hN, Option.some.inj hD, Option.some.inj hB]

private theorem verify_of_decode {x w : List Bool} {i : DiscreteTimeCostTradeoffInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := DiscreteTimeCostTradeoffInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- On `delimit c ++ delimit x ++ y`: the context, the middle frame and the rest.
  have hc := hF
  have hx := hA.comp hF
  have hy := hA.comp hA
  have hAltStep : IsPolyTime fun s => altStepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (hy.comp polyIsEmpty) (combine Bool.and
      (polyNatLt (hx.comp hF) (hy.comp hF)) (polyNatLt (hy.comp hA) (hx.comp hA)))
  have hAltsOk : IsPolyTime fun s => altsOkRaw (firstFrame s) (afterFrame s) :=
    polyAll2 hAltStep (polyConst []) hA (polyAppend (hA.comp hA) (polyConst (delimit [])))
  -- The fields of a record `r = delimit j ++ delimit S ++ delimit A ++ B`.
  have hJ := hy.comp hF
  have hS := hy.comp (hA.comp hF)
  have hAr := hy.comp ((hA.comp hA).comp hF)
  have hBr := hy.comp ((hA.comp hA).comp hA)
  have halt := polyFrameAt hJ hx
  have hRecOk : IsPolyTime fun s => recOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyFrameLt hJ hx) (polyAddLe hS (halt.comp hF) hc))
      (polyAddLe hAr (halt.comp hA) hBr)
  -- On `delimit (delimit N ++ delimit L ++ w) ++ delimit u ++ v`.
  have hN := hF.comp hF
  have hL := (hF.comp hA).comp hF
  have hw := (hF.comp hA).comp hA
  have hu := hA.comp hF
  have hv := hA.comp hA
  have hru := polyFrameAt hu hw
  have hrv := polyFrameAt hv hw
  have hArcOk : IsPolyTime fun s => arcOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt hu hv) (polyNatLt hv hN))
      (polyAddLe (hru.comp (hA.comp hF)) ((polyFrameAt (hru.comp hF) (polyFrameAt hu hL)).comp hF)
        (hrv.comp (hA.comp hF)))
  have hRecStep : IsPolyTime fun s => recStepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB (hy.comp polyIsEmpty) (polyNotB (polyNatLt hc (hx.comp ((hA.comp hA).comp hA))))
      (polyNotB (polyNatLt (hy.comp ((hA.comp hA).comp hF)) (hx.comp ((hA.comp hA).comp hA))))
  have hXN := hX.comp hF
  have hXArcs := hX.comp (hA.comp hF)
  have hXAlts := hX.comp ((hA.comp hA).comp hF)
  have hXD := hX.comp (((hA.comp hA).comp hA).comp hF)
  have hXB := hX.comp (((hA.comp hA).comp hA).comp hA)
  have h₁ := polyFrameCountEq hXN hXAlts
  have h₂ := polyAllF hAltsOk (polyConst []) hXAlts
  have h₃ := polyAll2 hRecOk hXD hXAlts hW
  have h₄ := polyAllF hArcOk (polyPack hXN (polyPack hXAlts hW)) hXArcs
  have h₅ := combine Bool.or (hW.comp polyIsEmpty)
    (polyAll2 hRecStep hXB hW (polyAppend (hW.comp hA) (polyConst (delimit []))))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h₁ h₂) h₃) h₄) h₅

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hpair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinst : PolyDecodable DiscreteTimeCostTradeoffInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hpair)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list hpair)) hpair))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat hpair))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_certificate_le (T : Certificate) (B : ℕ)
    (h : ∀ r ∈ T, (bitEncode r).length ≤ B) : (bitEncode T).length ≤ T.length * (2 * B + 1) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons r T ih =>
    have hr := h r (by simp)
    have hT := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode r) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, the certificate of
a realization and start times that meet the due date and the budget is at most `20 (|x| + 1)²`
bits long. -/
private theorem length_certificateOf_le {x : List Bool} {i : DiscreteTimeCostTradeoffInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {σ : ℕ → ℕ}
    (hσ : ∀ v < i.1, σ v < (alternatives i v).length) {S : ℕ → ℕ}
    (hd : ∀ v < i.1, S v + time i σ v ≤ i.2.2.2.1)
    (hb : ∑ v ∈ Finset.range i.1, cost i σ v ≤ i.2.2.2.2) :
    (bitEncode (certificateOf i σ S)).length ≤ 20 * (x.length + 1) ^ 2 := by
  obtain ⟨n, arcs, alts, d, b⟩ := i
  obtain ⟨Np, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ap, r₂, rfl, -, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Lp, r₃, rfl, hLp, hr₃⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  obtain ⟨Dp, Bp, rfl, hDp, hBp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₃
  obtain ⟨-, hlen, -⟩ := hw
  dsimp only at hσ hd hb hlen
  have hsize (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
    rw [← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  have hsd : d.size ≤ Dp.length + 1 := Option.some.inj hDp ▸ hsize Dp
  have hsb : b.size ≤ Bp.length + 1 := Option.some.inj hBp ▸ hsize Bp
  have hn : n ≤ Lp.length := hlen ▸ Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hLp
  -- Each alternative list is no longer than the encoding of all of them.
  have hm : ∀ v < n, (alts.getD v []).length ≤ Lp.length := by
    intro v hv
    have hsum := sum_le_of_decode List.length
      (fun _ _ hq => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hq) hLp
    have hmem : alts.getD v [] ∈ alts := by
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hv)]
      exact List.getElem_mem _
    exact (List.le_sum_of_mem (List.mem_map_of_mem hmem)).trans hsum
  -- The partial sums of the costs are at most the budget.
  have hpart : ∀ k ≤ n, ∑ u ∈ Finset.range k, cost (n, arcs, alts, d, b) σ u ≤ b := fun k hk =>
    (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hk)).trans hb
  set X := 2 * Np.length + 1 + (2 * Ap.length + 1 + (2 * Lp.length + 1 + (2 * Dp.length + 1 +
    Bp.length))) with hX
  have hrec : ∀ r ∈ certificateOf (n, arcs, alts, d, b) σ S,
      (bitEncode r).length ≤ 8 * (X + 1) := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    have hk' : k < n := by rw [length_certificateOf] at hk; exact hk
    rw [← List.getD_eq_getElem _ (0, 0, 0, 0) hk, getD_certificateOf _ σ S hk']
    have hj : (σ k).size ≤ Lp.length :=
      Nat.size_le.mpr (((hσ k hk').trans_le (hm k hk')).trans Nat.lt_two_pow_self)
    have hs : (S k).size ≤ d.size := Nat.size_le_size (by have := hd k hk'; omega)
    have ha : (∑ u ∈ Finset.range k, cost (n, arcs, alts, d, b) σ u).size ≤ b.size :=
      Nat.size_le_size (hpart k hk'.le)
    have hb' : (∑ u ∈ Finset.range (k + 1), cost (n, arcs, alts, d, b) σ u).size ≤ b.size :=
      Nat.size_le_size (hpart (k + 1) hk')
    change (delimit (bitEncode (σ k)) ++ (delimit (bitEncode (S k)) ++
      (delimit (bitEncode (∑ u ∈ Finset.range k, cost (n, arcs, alts, d, b) σ u)) ++
        bitEncode (∑ u ∈ Finset.range (k + 1), cost (n, arcs, alts, d, b) σ u)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have h := length_encode_certificate_le _ _ hrec
  rw [length_certificateOf] at h
  simp only [List.length_append, length_delimit]
  rw [← hX]
  have hnX : n ≤ X := by omega
  calc (bitEncode (certificateOf (n, arcs, alts, d, b) σ S)).length ≤ _ := h
    _ ≤ X * (2 * (8 * (X + 1)) + 1) := Nat.mul_le_mul hnX le_rfl
    _ ≤ 20 * (X + 1) ^ 2 := by nlinarith

/-- **DISCRETE TIME-COST TRADEOFF belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem discreteTimeCostTradeoff_mem_NP :
    discreteTimeCostTradeoffDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DiscreteTimeCostTradeoffInstance) x with
  | none =>
    simp [discreteTimeCostTradeoffDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [discreteTimeCostTradeoffDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hσ, ⟨S, hS, hd⟩, hb⟩
      refine ⟨bitEncode (certificateOf i σ S), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw hσ hd hb
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hσ hS hd hb
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.DiscreteTimeCostTradeoff
