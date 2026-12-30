/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ViewSerializabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Sort

/-!
# VIEW SERIALIZABILITY belongs to NP

An instance `(n, S)` asks whether the schedule `S` of single-variable reads and writes by
transactions `0, ..., n - 1` is view serializable
(`CSLibExt.Complexity.NPComplete.ViewSerializabilityDefs`), that is, whether some serial schedule
`serial S π` of the same transactions agrees with `S` on the final symbolic value of every variable
and on the symbolic value obtained by every read.

Because every write at step `k` of transaction `t` produces an uninterpreted function term
`Value.app t k args` tagged by `(t, k)` and every transaction keeps its steps in order in
`serial S π`, view equivalence of `S` and `serial S π` holds if and only if they have the same
reads-from source for every read and the same final write for every variable. In particular, a
polynomial-time verifier never constructs symbolic value trees or explicitly builds `serial S π`.

A certificate `(M, C)` consists of a bound `M` and an annotated copy `C` of `S` whose entries
`(a, p, r)` pair each schedule action `a` with a strictly increasing position tag `p < M` and a
transaction rank `r < M`. The check `check` asks that:

* the instance is well formed (every action belongs to a transaction below `n`);
* `C` has the same actions as `S` in order, its position tags strictly increase below `M`, its
  ranks are below `M`, and two entries share a rank if and only if they belong to the same
  transaction;
* under the serial order induced by `(r, p)`, every read that sees the initial value in `S` has no
  earlier write of its variable in the serial order, every read whose latest earlier write in `S` is
  `q` still has `q` as its latest earlier write in the serial order, and every final write of a
  variable in `S` remains the final write of that variable in the serial order.

Transactions with no action in `S` contribute nothing to `serial S π`, so the certificate sizes
`M = S.length`, `p < S.length`, and `r < S.length` stay bounded by the raw input length even when
the binary transaction count `n` is exponential in the input length.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed view-serializable
  instance, and every well-formed view-serializable instance passes a certificate of length at most
  `15 (|x| + 1)²` bits on an encoding `x` (`length_certificate_le`).
* `verify`: the check on bit strings, built from the polynomial-time frame loops of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates it to
  `check`. The raw-verifier layout follows `CSLibExt.Complexity.NPComplete.BanksWinnerMemNP` and
  `CSLibExt.Complexity.NPComplete.BoyceCoddNormalFormViolationMemNP`.
* `viewSerializability_mem_NP`: VIEW SERIALIZABILITY belongs to NP.

The reads-from and final-write certificate and polynomial-time verification are derived here. For
the problem statement and schedule semantics, see `ViewSerializabilityDefs` and:
D. S. Johnson, *The NP-completeness column: an ongoing guide*, J. Algorithms 4 (1983), 286-300,
doi:10.1016/0196-6774(83)90028-7, Section 3 (not read; unverified);
M. Yannakakis, *Serializability by locking*, J. ACM 31 (1984), 227-244,
doi:10.1145/62.322425 (not read; unverified);
C. H. Papadimitriou, *The serializability of concurrent database updates*, J. ACM 26 (1979),
631-653, doi:10.1145/322154.322158 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ViewSerializability

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
  (Value Schedule MultiversionSerializabilityInstance WellFormed action standard stepValue values
    finalValue serial)

/-! ### Certificate and decoded check -/

-- One annotated schedule entry: `(action, positionTag, txnRank)`.
private abbrev Entry := (ℕ × ℕ × Bool) × ℕ × ℕ

-- A certificate `(M, C)`: upper bound `M` on position tags and ranks, and annotated schedule `C`.
private abbrev Certificate := ℕ × List Entry

-- Serial-order comparison on entries: smaller rank first, breaking ties by position tag.
private def beforeEntry (e₁ e₂ : Entry) : Bool :=
  decide (e₁.2.2 < e₂.2.2) || (decide (e₁.2.2 = e₂.2.2) && decide (e₁.2.1 < e₂.2.1))

-- Whether entry `e` is a write of variable `x`.
private def writesVar (e : Entry) (x : ℕ) : Bool :=
  e.1.2.2 && decide (e.1.2.1 = x)

-- Decidable equality of schedule actions.
private def actEq (a b : ℕ × ℕ × Bool) : Bool :=
  decide (a.1 = b.1) && decide (a.2.1 = b.2.1) && (a.2.2 == b.2.2)

-- Sentinel entry appended to `C.tail` to check strictly increasing position tags below `M`.
private def sentinel (M : ℕ) : Entry := ((0, 0, false), M, 0)

-- Position tags of `C` strictly increase and lie below `M`.
private def posStrict (M : ℕ) (C : List Entry) : Bool :=
  C.isEmpty ||
    (decide (C.length = (C.tail ++ [sentinel M]).length) &&
      (C.zip (C.tail ++ [sentinel M])).all fun z => decide (z.1.2.1 < z.2.2.1))

-- The check of a certificate `(M, C)` against a decoded instance `(n, S)`.
private def check (i : MultiversionSerializabilityInstance) (c : Certificate) : Bool :=
  let (n, S) := i
  let (M, C) := c
  S.all (fun a => decide (a.1 < n)) &&
  (decide (S.length = C.length) && (S.zip C).all fun z => actEq z.1 z.2.1) &&
  posStrict M C &&
  C.all (fun e => decide (e.2.2 < M)) &&
  C.all (fun e₁ => C.all fun e₂ => decide (e₁.2.2 = e₂.2.2) == decide (e₁.1.1 = e₂.1.1)) &&
  C.all (fun p => p.1.2.2 ||
    C.any (fun q => decide (q.2.1 < p.2.1) && writesVar q p.1.2.1) ||
    C.all (fun q => !(beforeEntry q p && writesVar q p.1.2.1))) &&
  C.all (fun p => p.1.2.2 ||
    C.all fun q => !(decide (q.2.1 < p.2.1) && writesVar q p.1.2.1) ||
      C.any (fun q' => decide (q.2.1 < q'.2.1) && decide (q'.2.1 < p.2.1) &&
        writesVar q' p.1.2.1) ||
      (beforeEntry q p &&
        C.all fun q' => !(beforeEntry q q' && beforeEntry q' p && writesVar q' p.1.2.1))) &&
  C.all (fun q => !q.1.2.2 ||
    C.any (fun q' => decide (q.2.1 < q'.2.1) && writesVar q' q.1.2.1) ||
    C.all (fun q' => !(beforeEntry q q' && writesVar q' q.1.2.1)))

private theorem actEq_eq_true (a b : ℕ × ℕ × Bool) : actEq a b = true ↔ a = b := by
  obtain ⟨t₁, x₁, w₁⟩ := a
  obtain ⟨t₂, x₂, w₂⟩ := b
  simp [actEq, Prod.mk.injEq, and_assoc]

private theorem beforeEntry_eq_true (e₁ e₂ : Entry) :
    beforeEntry e₁ e₂ = true ↔ e₁.2.2 < e₂.2.2 ∨ (e₁.2.2 = e₂.2.2 ∧ e₁.2.1 < e₂.2.1) := by
  simp [beforeEntry]

private theorem writesVar_eq_true (e : Entry) (x : ℕ) :
    writesVar e x = true ↔ e.1.2.2 = true ∧ e.1.2.1 = x := by
  simp [writesVar]

private theorem posStrict_lt {M : ℕ} {C : List Entry} (h : posStrict M C = true) :
    (∀ i j (hi : i < C.length) (hj : j < C.length), i < j → C[i].2.1 < C[j].2.1) ∧
    (∀ i (hi : i < C.length), C[i].2.1 < M) := by
  cases C with
  | nil => simp
  | cons e es =>
    simp only [posStrict, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      List.tail_cons, List.all_eq_true] at h
    have hstep : ∀ k (hk : k < (e :: es).length),
        (e :: es)[k].2.1 < ((es ++ [sentinel M])[k]'(by simpa using hk)).2.1 := by
      intro k hk
      have hmem : ((e :: es)[k], (es ++ [sentinel M])[k]'(by simpa using hk)) ∈
          (e :: es).zip (es ++ [sentinel M]) := by
        rw [List.mem_iff_getElem]
        exact ⟨k, by simpa using hk, by simp⟩
      simpa using h.2 _ hmem
    have hmono : ∀ i j (hi : i < (e :: es).length) (hj : j < (e :: es).length),
        i < j → (e :: es)[i].2.1 < (e :: es)[j].2.1 := by
      intro i j hi hj hij
      induction j with
      | zero => omega
      | succ j ih =>
        have hstepj := hstep j (by omega)
        have hnext : (es ++ [sentinel M])[j]'(by simp at hj ⊢; omega) = (e :: es)[j + 1] := by
          rw [List.getElem_append_left (by simp at hj; omega)]
          rfl
        rw [hnext] at hstepj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
        · exact (ih (by omega) hlt).trans hstepj
        · exact hstepj
    refine ⟨hmono, fun i hi => ?_⟩
    have hlast := hstep es.length (by simp)
    have hsent : (es ++ [sentinel M])[es.length]'(by simp) = sentinel M := by
      simp
    rw [hsent] at hlast
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi : i < es.length + 1)) with
      hlt | rfl
    · exact (hmono i es.length hi (by simp) hlt).trans hlast
    · exact hlast

private theorem posStrict_iff {M : ℕ} {C : List Entry} (h : posStrict M C = true)
    {i j : ℕ} (hi : i < C.length) (hj : j < C.length) :
    C[i].2.1 < C[j].2.1 ↔ i < j := by
  have hm := (posStrict_lt h).1
  constructor
  · intro hlt
    rcases lt_trichotomy i j with h' | rfl | h'
    · exact h'
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (hlt.trans (hm j i hj hi h')) (lt_irrefl _)
  · exact hm i j hi hj

/-! ### Schedule semantics and serial position bijection -/

-- Value at position `p` of `S` under the standard interpretation.
private def valAt (S : Schedule) (p : ℕ) : Value :=
  (values S (standard S)).getD p (.init 0)

-- Actions of transaction `t` in `S`, in schedule order.
private def txnBlock (S : Schedule) (t : ℕ) : Schedule :=
  S.filter fun a => a.1 == t

-- Number of earlier actions of transaction `(action S p).1` before position `p`.
private def stepIdx (S : Schedule) (p : ℕ) : ℕ :=
  ((S.take p).filter fun a => a.1 == (action S p).1).length

-- Starting index of transaction `t`'s block inside `serial S π`.
private def blockOffset (S : Schedule) (π : List ℕ) (t : ℕ) : ℕ :=
  ((π.take (π.idxOf t)).map fun u => (txnBlock S u).length).sum

-- Position in `serial S π` corresponding to position `p` in `S`.
private def serialPos (S : Schedule) (π : List ℕ) (p : ℕ) : ℕ :=
  blockOffset S π (action S p).1 + stepIdx S p

-- Appending one value per step in `foldl` keeps the initial prefix and adds `L.length` entries.
private theorem foldl_step_prefix (S : Schedule) (V : ℕ → Option ℕ) (L : Schedule)
    (acc : List Value) :
    (L.foldl (fun vs a => vs ++ [stepValue S V vs a]) acc).take acc.length = acc ∧
      (L.foldl (fun vs a => vs ++ [stepValue S V vs a]) acc).length = acc.length + L.length := by
  induction L generalizing acc with
  | nil => exact ⟨List.take_length, by simp⟩
  | cons a L ih =>
    obtain ⟨ht, hl⟩ := ih (acc ++ [stepValue S V acc a])
    simp only [List.length_append, List.length_singleton] at ht hl
    refine ⟨?_, by rw [List.foldl_cons, hl, List.length_cons]; omega⟩
    rw [List.foldl_cons]
    have h1 := congrArg (List.take acc.length) ht
    rw [List.take_take, min_eq_left (Nat.le_succ _), List.take_append, List.take_length,
      Nat.sub_self, List.take_zero, List.append_nil] at h1
    exact h1

private theorem values_length (S : Schedule) (V : ℕ → Option ℕ) :
    (values S V).length = S.length := by
  simpa [values] using (foldl_step_prefix S V S []).2

private theorem valAt_step {S : Schedule} {p : ℕ} (hp : p < S.length) :
    valAt S p = stepValue S (standard S) ((values S (standard S)).take p) (action S p) := by
  let F := fun vs a => vs ++ [stepValue S (standard S) vs a]
  let v := (S.take p).foldl F []
  have hvlen : v.length = p := by
    have h := (foldl_step_prefix S (standard S) (S.take p) []).2
    rw [List.length_nil, Nat.zero_add, List.length_take, min_eq_left hp.le] at h
    exact h
  have hS : S = S.take p ++ action S p :: S.drop (p + 1) := by
    rw [action, List.getD_eq_getElem _ _ hp, ← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have hvals : values S (standard S) =
      (S.drop (p + 1)).foldl F (v ++ [stepValue S (standard S) v (action S p)]) := by
    change S.foldl F [] = _
    conv_lhs => rw [hS]
    rw [List.foldl_append, List.foldl_cons]
  have htake1 : (values S (standard S)).take (p + 1) =
      v ++ [stepValue S (standard S) v (action S p)] := by
    have h := (foldl_step_prefix S (standard S) (S.drop (p + 1))
      (v ++ [stepValue S (standard S) v (action S p)])).1
    simpa [hvals, hvlen] using h
  have htake0 : (values S (standard S)).take p = v := by
    have h := congrArg (List.take p) htake1
    rw [List.take_take, min_eq_left (Nat.le_succ _), List.take_append, hvlen,
      List.take_of_length_le hvlen.le, Nat.sub_self, List.take_zero, List.append_nil] at h
    exact h
  have hget := congrArg (fun l => l[p]?) htake1
  rw [List.getElem?_take_of_lt (Nat.lt_succ_self p),
    List.getElem?_append_right hvlen.le, hvlen, Nat.sub_self] at hget
  rw [htake0, valAt, List.getD_eq_getElem?_getD, hget]
  rfl

private theorem valAt_read {S : Schedule} {p : ℕ} (hp : p < S.length)
    (hr : (action S p).2.2 = false) :
    valAt S p = match standard S p with
      | none => .init (action S p).2.1
      | some q => valAt S q := by
  rw [valAt_step hp, stepValue, hr]
  have hlen : ((values S (standard S)).take p).length = p := by
    rw [List.length_take, values_length, min_eq_left hp.le]
  rw [hlen]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hq : standard S p with
  | none => rfl
  | some q =>
    have hqmem : q ∈ (List.range p).filter fun r =>
        (action S r).2.2 && (action S r).2.1 == (action S p).2.1 := by
      obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hq
      simp [hl]
    have hqp : q < p := List.mem_range.mp (List.mem_filter.mp hqmem).1
    have hqS : q < (values S (standard S)).length := by
      rw [values_length]; exact hqp.trans hp
    dsimp only [valAt]
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hqp), List.getElem_take,
      List.getD_eq_getElem _ _ hqS]

private theorem valAt_write {S : Schedule} {p : ℕ} (hp : p < S.length)
    (hw : (action S p).2.2 = true) :
    valAt S p = .app (action S p).1 (stepIdx S p)
      (((List.range p).filter fun q =>
        (action S q).1 == (action S p).1 && !(action S q).2.2).map (valAt S)) := by
  rw [valAt_step hp, stepValue, hw]
  have hlen : ((values S (standard S)).take p).length = p := by
    rw [List.length_take, values_length, min_eq_left hp.le]
  rw [hlen]
  simp only [↓reduceIte, stepIdx]
  congr 1
  apply List.map_congr_left
  intro q hq
  have hqp : q < p := List.mem_range.mp (List.mem_filter.mp hq).1
  have hqS : q < (values S (standard S)).length := by
    rw [values_length]; exact hqp.trans hp
  rw [valAt, List.getD_eq_getElem _ _ (by rw [hlen]; exact hqp), List.getElem_take,
    List.getD_eq_getElem _ _ hqS]

-- Characterization of `getLast?` on a filtered range.
private theorem filter_range_getLast?_none {n : ℕ} {P : ℕ → Bool} :
    ((List.range n).filter P).getLast? = none ↔ ∀ q < n, P q = false := by
  rw [List.getLast?_eq_none_iff, List.eq_nil_iff_forall_not_mem]
  simp only [List.mem_filter, List.mem_range, not_and, Bool.not_eq_true]

private theorem filter_range_getLast?_some {n : ℕ} {P : ℕ → Bool} {q : ℕ} :
    ((List.range n).filter P).getLast? = some q ↔
      q < n ∧ P q = true ∧ ∀ q', q < q' → q' < n → P q' = false := by
  have hpw : ((List.range n).filter P).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter P
  constructor
  · intro h
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp h
    have hqmem : q ∈ (List.range n).filter P := by simp [hl]
    obtain ⟨hqn, hPq⟩ := List.mem_filter.mp hqmem
    refine ⟨List.mem_range.mp hqn, hPq, fun q' hqq' hq'n => ?_⟩
    by_contra hPq'
    have hPq't : P q' = true := by cases h : P q' <;> simp_all
    have hq'mem : q' ∈ l ++ [q] := hl ▸ List.mem_filter.mpr ⟨List.mem_range.mpr hq'n, hPq't⟩
    rw [hl] at hpw
    rcases List.mem_append.mp hq'mem with hq'l | hq'r
    · have := List.pairwise_append.mp hpw |>.2.2 q' hq'l q (by simp)
      omega
    · simp only [List.mem_singleton] at hq'r
      omega
  · rintro ⟨hqn, hPq, hmax⟩
    have hne : (List.range n).filter P ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hqn, hPq⟩)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hr
    have hrmem : r ∈ (List.range n).filter P := by simp [hl]
    obtain ⟨hrn, hPr⟩ := List.mem_filter.mp hrmem
    have hrn' := List.mem_range.mp hrn
    have hqr : q ≤ r := by
      have hqmem : q ∈ l ++ [r] := hl ▸ List.mem_filter.mpr ⟨List.mem_range.mpr hqn, hPq⟩
      rw [hl] at hpw
      rcases List.mem_append.mp hqmem with hql | hqr'
      · exact (List.pairwise_append.mp hpw |>.2.2 q hql r (by simp)).le
      · simp only [List.mem_singleton] at hqr'; omega
    have hreq : q = r := by
      by_contra hne'
      have := hmax r (by omega) hrn'
      rw [this] at hPr
      exact Bool.false_ne_true hPr
    rwa [hreq]

private theorem stepIdx_lt_and_getElem {S : Schedule} {p : ℕ} (hp : p < S.length) :
    stepIdx S p < (txnBlock S (action S p).1).length ∧
      (txnBlock S (action S p).1)[stepIdx S p]? = some (action S p) := by
  have hS : S = S.take p ++ action S p :: S.drop (p + 1) := by
    rw [action, List.getD_eq_getElem _ _ hp, ← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have hblk : txnBlock S (action S p).1 =
      ((S.take p).filter fun a => a.1 == (action S p).1) ++
        action S p :: ((S.drop (p + 1)).filter fun a => a.1 == (action S p).1) := by
    unfold txnBlock
    conv => lhs; arg 2; rw [hS]
    simp [List.filter_append]
  refine ⟨?_, ?_⟩
  · rw [hblk, List.length_append, List.length_cons, stepIdx]; omega
  · rw [hblk, stepIdx, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

private theorem stepIdx_strictMono {S : Schedule} {p₁ p₂ : ℕ} (h12 : p₁ < p₂)
    (h2 : p₂ < S.length) (ht : (action S p₁).1 = (action S p₂).1) :
    stepIdx S p₁ < stepIdx S p₂ := by
  have h1 : p₁ < S.length := h12.trans h2
  have hpre : S.take p₂ = S.take p₁ ++ action S p₁ :: (S.drop (p₁ + 1)).take (p₂ - (p₁ + 1)) := by
    have h₁ : S.take p₂ = S.take (p₁ + 1) ++ (S.drop (p₁ + 1)).take (p₂ - (p₁ + 1)) := by
      have := List.take_append_drop (p₁ + 1) (S.take p₂)
      rw [List.take_take, min_eq_left (by omega : p₁ + 1 ≤ p₂), List.drop_take] at this
      exact this.symm
    rw [h₁, List.take_succ_eq_append_getElem h1, action, List.getD_eq_getElem _ _ h1,
      List.append_assoc, List.singleton_append]
  simp only [stepIdx, ← ht]
  rw [hpre, List.filter_append, List.filter_cons]
  simp only [beq_self_eq_true, ↓reduceIte, List.length_append, List.length_cons]
  omega

private theorem serial_split (S : Schedule) {π : List ℕ} {t : ℕ} (ht : t ∈ π) :
    serial S π = serial S (π.take (π.idxOf t)) ++ txnBlock S t ++
      serial S (π.drop (π.idxOf t + 1)) := by
  have hi : π.idxOf t < π.length := List.idxOf_lt_length_iff.mpr ht
  have hπ : π = π.take (π.idxOf t) ++ t :: π.drop (π.idxOf t + 1) := by
    have h := List.take_append_drop (π.idxOf t) π
    rw [List.drop_eq_getElem_cons hi, List.getElem_idxOf hi] at h
    exact h.symm
  unfold serial txnBlock
  conv_lhs => rw [hπ]
  simp [List.flatMap_append, List.append_assoc]

private theorem serial_length_prefix (S : Schedule) (π : List ℕ) (t : ℕ) :
    (serial S (π.take (π.idxOf t))).length = blockOffset S π t := by
  simp [serial, blockOffset, txnBlock, List.length_flatMap]

private theorem serial_length_eq {S : Schedule} {π : List ℕ} (hnd : π.Nodup)
    (hmem : ∀ a ∈ S, a.1 ∈ π) : (serial S π).length = S.length := by
  induction S with
  | nil =>
    simp only [serial, List.filter_nil, List.length_nil, List.length_flatMap]
    induction π with
    | nil => rfl
    | cons _ _ ih => simp
  | cons a S ih =>
    have ha : a.1 ∈ π := hmem a (by simp)
    have hS : ∀ b ∈ S, b.1 ∈ π := fun b hb => hmem b (by simp [hb])
    have hadd : ∀ l : List ℕ, l.Nodup → a.1 ∈ l →
        (serial (a :: S) l).length = (serial S l).length + 1 := by
      intro l hl hmeml
      induction l with
      | nil => simp at hmeml
      | cons t l ihl =>
        obtain ⟨htl, hnd'⟩ := List.nodup_cons.mp hl
        simp only [serial, List.flatMap_cons, List.length_append]
        by_cases hat : a.1 = t
        · subst hat
          have heq : ∀ u ∈ l, ((a :: S).filter fun b => b.1 == u) = S.filter fun b => b.1 == u := by
            intro u hu
            have hne : a.1 ≠ u := fun h => htl (h ▸ hu)
            simp [hne]
          have hfl : (l.flatMap fun u => (a :: S).filter fun b => b.1 == u) =
              l.flatMap fun u => S.filter fun b => b.1 == u :=
            List.flatMap_congr heq
          rw [hfl, List.filter_cons]
          simp [Nat.add_right_comm]
        · have hmem' : a.1 ∈ l := (List.mem_cons.mp hmeml).resolve_left hat
          have hrec := ihl hnd' hmem'
          simp only [serial] at hrec
          rw [List.filter_cons]
          simp [hat, hrec, Nat.add_assoc]
    rw [hadd π hnd ha, ih hS, List.length_cons]

private theorem serialPos_props {S : Schedule} {π : List ℕ} (hnd : π.Nodup)
    (hmem : ∀ a ∈ S, a.1 ∈ π) {p : ℕ} (hp : p < S.length) :
    serialPos S π p < (serial S π).length ∧
    action (serial S π) (serialPos S π p) = action S p ∧
    stepIdx (serial S π) (serialPos S π p) = stepIdx S p := by
  have hat : (action S p).1 ∈ π := by
    apply hmem
    rw [action, List.getD_eq_getElem _ _ hp]
    exact List.getElem_mem hp
  have hsp := serial_split S hat
  have hpre := serial_length_prefix S π (action S p).1
  obtain ⟨hlt, hget⟩ := stepIdx_lt_and_getElem hp
  have hposlt : serialPos S π p < (serial S π).length := by
    rw [hsp, List.length_append, List.length_append, hpre, serialPos]
    omega
  have hact : action (serial S π) (serialPos S π p) = action S p := by
    rw [action, List.getD_eq_getElem?_getD, hsp, List.append_assoc,
      List.getElem?_append_right (by rw [hpre, serialPos]; omega), hpre, serialPos,
      Nat.add_sub_cancel_left, List.getElem?_append_left hlt, hget]
    rfl
  have hidx : stepIdx (serial S π) (serialPos S π p) = stepIdx S p := by
    unfold stepIdx
    rw [hact, hsp, List.append_assoc, serialPos, List.take_append,
      List.take_of_length_le (hpre ▸ Nat.le_add_right _ _), hpre, Nat.add_sub_cancel_left,
      List.take_append, Nat.sub_eq_zero_of_le hlt.le, List.take_zero, List.append_nil,
      List.filter_append]
    have hnot : (action S p).1 ∉ π.take (π.idxOf (action S p).1) := by
      intro hmem'
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem'
      rw [List.getElem_take] at hjeq
      rw [List.length_take, min_eq_left (List.idxOf_le_length)] at hj
      have hi : π.idxOf (action S p).1 < π.length := List.idxOf_lt_length_iff.mpr hat
      have hne := (List.nodup_iff_injective_getElem.mp hnd).ne (a₁ := ⟨j, hj.trans hi⟩)
        (a₂ := ⟨π.idxOf (action S p).1, hi⟩) (by simp; omega)
      exact hne (hjeq.trans (List.getElem_idxOf hi).symm)
    have hfil1 : (serial S (π.take (π.idxOf (action S p).1))).filter
        (fun a => a.1 == (action S p).1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      simp only [serial, List.mem_flatMap, List.mem_filter, beq_iff_eq] at ha
      obtain ⟨u, hu, -, rfl⟩ := ha
      simp [show a.1 ≠ (action S p).1 from fun h => hnot (h ▸ hu)]
    have hfil2 : ((txnBlock S (action S p).1).take (stepIdx S p)).filter
        (fun a => a.1 == (action S p).1) = (txnBlock S (action S p).1).take (stepIdx S p) := by
      rw [List.filter_eq_self]
      intro a ha
      have ha' := List.mem_of_mem_take ha
      exact (List.mem_filter.mp ha').2
    rw [hfil1, hfil2, List.nil_append, List.length_take, min_eq_left hlt.le]
    rfl
  exact ⟨hposlt, hact, hidx⟩

private theorem blockOffset_add_le (S : Schedule) {π : List ℕ} {t₁ t₂ : ℕ}
    (h1 : t₁ ∈ π) (h2 : t₂ ∈ π) (hidx : π.idxOf t₁ < π.idxOf t₂) :
    blockOffset S π t₁ + (txnBlock S t₁).length ≤ blockOffset S π t₂ := by
  have hi1 : π.idxOf t₁ < π.length := List.idxOf_lt_length_iff.mpr h1
  have hi2 : π.idxOf t₂ < π.length := List.idxOf_lt_length_iff.mpr h2
  have hpre : π.take (π.idxOf t₂) =
      π.take (π.idxOf t₁) ++
        t₁ :: (π.drop (π.idxOf t₁ + 1)).take (π.idxOf t₂ - (π.idxOf t₁ + 1)) := by
    have h := List.take_append_drop (π.idxOf t₁ + 1) (π.take (π.idxOf t₂))
    rw [List.take_take, min_eq_left (by omega : π.idxOf t₁ + 1 ≤ π.idxOf t₂), List.drop_take] at h
    rw [← h, List.take_succ_eq_append_getElem hi1, List.getElem_idxOf hi1, List.append_assoc,
      List.singleton_append]
  unfold blockOffset
  rw [hpre, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

private theorem serialPos_lt_iff {S : Schedule} {π : List ℕ}
    (hmem : ∀ a ∈ S, a.1 ∈ π) {q p : ℕ} (hq : q < S.length) (hp : p < S.length) :
    serialPos S π q < serialPos S π p ↔
      π.idxOf (action S q).1 < π.idxOf (action S p).1 ∨
        ((action S q).1 = (action S p).1 ∧ q < p) := by
  have hqt : (action S q).1 ∈ π :=
    hmem _ (by rw [action, List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq)
  have hpt : (action S p).1 ∈ π :=
    hmem _ (by rw [action, List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp)
  have hqlt := (stepIdx_lt_and_getElem hq).1
  have hplt := (stepIdx_lt_and_getElem hp).1
  rcases lt_trichotomy (π.idxOf (action S q).1) (π.idxOf (action S p).1) with hlt | heq | hgt
  · have hle := blockOffset_add_le S hqt hpt hlt
    have hsp : serialPos S π q < serialPos S π p := by unfold serialPos; omega
    simp [hsp, hlt]
  · have hteq : (action S q).1 = (action S p).1 := (List.idxOf_inj hqt).mp heq
    have hiff : stepIdx S q < stepIdx S p ↔ q < p := by
      rcases lt_trichotomy q p with h | rfl | h
      · simp [h, stepIdx_strictMono h hp hteq]
      · simp
      · have h' := stepIdx_strictMono h hq hteq.symm
        constructor <;> intro <;> omega
    simp only [serialPos, hteq, Nat.add_lt_add_iff_left, hiff, lt_irrefl, false_or, true_and]
  · have hle := blockOffset_add_le S hpt hqt hgt
    have hsp : serialPos S π p < serialPos S π q := by unfold serialPos; omega
    have hne : (action S q).1 ≠ (action S p).1 := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
    constructor <;> intro h
    · omega
    · rcases h with h' | ⟨h', -⟩
      · omega
      · exact absurd h' hne

private theorem serialPos_surj {S : Schedule} {π : List ℕ} (hnd : π.Nodup)
    (hmem : ∀ a ∈ S, a.1 ∈ π) {p' : ℕ} (hp' : p' < (serial S π).length) :
    ∃ p < S.length, serialPos S π p = p' := by
  have hlen := serial_length_eq hnd hmem
  let f : Fin S.length → Fin S.length := fun i =>
    ⟨serialPos S π i.1, (serialPos_props hnd hmem i.2).1.trans_eq hlen⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : serialPos S π i.1 = serialPos S π j.1 := congrArg Fin.val hij
    apply Fin.ext
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · by_cases ht : (action S i.1).1 = (action S j.1).1
      · have := (serialPos_lt_iff hmem i.2 j.2).mpr (Or.inr ⟨ht, hlt⟩); omega
      · rcases lt_trichotomy (π.idxOf (action S i.1).1) (π.idxOf (action S j.1).1) with h | h | h
        · have := (serialPos_lt_iff hmem i.2 j.2).mpr (Or.inl h); omega
        · have hi : (action S i.1).1 ∈ π :=
            hmem _ (by rw [action, List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem i.2)
          exact absurd ((List.idxOf_inj hi).mp h) ht
        · have := (serialPos_lt_iff hmem j.2 i.2).mpr (Or.inl h); omega
    · exact heq
    · by_cases ht : (action S j.1).1 = (action S i.1).1
      · have := (serialPos_lt_iff hmem j.2 i.2).mpr (Or.inr ⟨ht, hgt⟩); omega
      · rcases lt_trichotomy (π.idxOf (action S j.1).1) (π.idxOf (action S i.1).1) with h | h | h
        · have := (serialPos_lt_iff hmem j.2 i.2).mpr (Or.inl h); omega
        · have hj : (action S j.1).1 ∈ π :=
            hmem _ (by rw [action, List.getD_eq_getElem _ _ j.2]; exact List.getElem_mem j.2)
          exact absurd ((List.idxOf_inj hj).mp h) ht
        · have := (serialPos_lt_iff hmem i.2 j.2).mpr (Or.inl h); omega
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj ⟨p', hp'.trans_eq hlen⟩
  exact ⟨i.1, i.2, congrArg Fin.val hi⟩

private theorem reads_before_serialPos {S : Schedule} {π : List ℕ} (hnd : π.Nodup)
    (hmem : ∀ a ∈ S, a.1 ∈ π) {p : ℕ} (hp : p < S.length) :
    ((List.range (serialPos S π p)).filter fun q' =>
        (action (serial S π) q').1 == (action S p).1 && !(action (serial S π) q').2.2) =
      (((List.range p).filter fun q =>
        (action S q).1 == (action S p).1 && !(action S q).2.2)).map (serialPos S π) := by
  have h1 : (((List.range (serialPos S π p)).filter fun q' =>
      (action (serial S π) q').1 == (action S p).1 && !(action (serial S π) q').2.2)).Pairwise
      (· < ·) := List.pairwise_lt_range.filter _
  have h2 : ((((List.range p).filter fun q =>
      (action S q).1 == (action S p).1 && !(action S q).2.2)).map (serialPos S π)).Pairwise
      (· < ·) := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp_of_mem ?_
    intro q₁ q₂ hq₁ hq₂ hlt
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hq₁ hq₂
    exact (serialPos_lt_iff hmem (hq₁.1.trans hp) (hq₂.1.trans hp)).mpr
      (Or.inr ⟨hq₁.2.1.trans hq₂.2.1.symm, hlt⟩)
  have hperm : (((List.range (serialPos S π p)).filter fun q' =>
      (action (serial S π) q').1 == (action S p).1 && !(action (serial S π) q').2.2)).Perm
      ((((List.range p).filter fun q =>
        (action S q).1 == (action S p).1 && !(action S q).2.2)).map (serialPos S π)) := by
    refine (List.perm_ext_iff_of_nodup h1.nodup h2.nodup).mpr fun q' => ?_
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      List.mem_map]
    constructor
    · rintro ⟨hq'lt, hqt, hqw⟩
      have hq'len : q' < (serial S π).length := hq'lt.trans (serialPos_props hnd hmem hp).1
      obtain ⟨q, hq, rfl⟩ := serialPos_surj hnd hmem hq'len
      have hact := (serialPos_props hnd hmem hq).2.1
      rw [hact] at hqt hqw
      have hqp : q < p := by
        rcases (serialPos_lt_iff hmem hq hp).mp hq'lt with hidx | ⟨-, hlt⟩
        · rw [hqt] at hidx; exact absurd hidx (lt_irrefl _)
        · exact hlt
      exact ⟨q, ⟨hqp, hqt, hqw⟩, rfl⟩
    · rintro ⟨q, ⟨hqp, hqt, hqw⟩, rfl⟩
      have hq := hqp.trans hp
      have hact := (serialPos_props hnd hmem hq).2.1
      exact ⟨(serialPos_lt_iff hmem hq hp).mpr (Or.inr ⟨hqt, hqp⟩), hact ▸ hqt, hact ▸ hqw⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ hlt hgt => absurd (hlt.trans hgt) (lt_irrefl _)) h1 h2

private theorem all_reads_serialPos {S : Schedule} {π : List ℕ} (hnd : π.Nodup)
    (hmem : ∀ a ∈ S, a.1 ∈ π) (t : ℕ) :
    ((List.range (serial S π).length).filter fun q' =>
        (action (serial S π) q').1 == t && !(action (serial S π) q').2.2) =
      (((List.range S.length).filter fun q =>
        (action S q).1 == t && !(action S q).2.2)).map (serialPos S π) := by
  have h1 : (((List.range (serial S π).length).filter fun q' =>
      (action (serial S π) q').1 == t && !(action (serial S π) q').2.2)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have h2 : ((((List.range S.length).filter fun q =>
      (action S q).1 == t && !(action S q).2.2)).map (serialPos S π)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp_of_mem ?_
    intro q₁ q₂ hq₁ hq₂ hlt
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hq₁ hq₂
    exact (serialPos_lt_iff hmem hq₁.1 hq₂.1).mpr (Or.inr ⟨hq₁.2.1.trans hq₂.2.1.symm, hlt⟩)
  have hperm : (((List.range (serial S π).length).filter fun q' =>
      (action (serial S π) q').1 == t && !(action (serial S π) q').2.2)).Perm
      ((((List.range S.length).filter fun q =>
        (action S q).1 == t && !(action S q).2.2)).map (serialPos S π)) := by
    refine (List.perm_ext_iff_of_nodup h1.nodup h2.nodup).mpr fun q' => ?_
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      List.mem_map]
    constructor
    · rintro ⟨hq'len, hqt, hqw⟩
      obtain ⟨q, hq, rfl⟩ := serialPos_surj hnd hmem hq'len
      have hact := (serialPos_props hnd hmem hq).2.1
      rw [hact] at hqt hqw
      exact ⟨q, ⟨hq, hqt, hqw⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hqt, hqw⟩, rfl⟩
      have hpr := serialPos_props hnd hmem hq
      exact ⟨hpr.1, hpr.2.1 ▸ hqt, hpr.2.1 ▸ hqw⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ hlt hgt => absurd (hlt.trans hgt) (lt_irrefl _)) h1 h2

/-! ### Soundness and completeness of the decoded check -/

-- Build a full transaction permutation `π` of `0, ..., n - 1` whose order on active transactions
-- matches the ranks in `C`.
private theorem build_perm_of_ranks {n M : ℕ} {S : Schedule} {C : List Entry}
    (hwf : WellFormed (n, S)) (hlen : S.length = C.length)
    (hactC : ∀ p (hp : p < S.length), (C[p]'(hlen ▸ hp)).1 = action S p)
    (hrklt : ∀ p (hp : p < S.length), (C[p]'(hlen ▸ hp)).2.2 < M)
    (hrkeq : ∀ {p q : ℕ} (hp : p < S.length) (hq : q < S.length),
      (C[p]'(hlen ▸ hp)).2.2 = (C[q]'(hlen ▸ hq)).2.2 ↔ (action S p).1 = (action S q).1) :
    ∃ π : List ℕ, π.Perm (List.range n) ∧
      ∀ {q p : ℕ} (hq : q < S.length) (hp : p < S.length),
        π.idxOf (action S q).1 < π.idxOf (action S p).1 ↔
          (C[q]'(hlen ▸ hq)).2.2 < (C[p]'(hlen ▸ hp)).2.2 := by
  let pickTxn (k : ℕ) : Option ℕ := (C.find? fun e => e.2.2 == k).map fun e => e.1.1
  let πAct : List ℕ := (List.range M).filterMap pickTxn
  have hpick_of_mem : ∀ p (hp : p < S.length),
      pickTxn (C[p]'(hlen ▸ hp)).2.2 = some (action S p).1 := by
    intro p hp
    have hex : ∃ e ∈ C, (e.2.2 == (C[p]'(hlen ▸ hp)).2.2) = true :=
      ⟨C[p]'(hlen ▸ hp), List.getElem_mem (hlen ▸ hp), by simp⟩
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have herk : e.2.2 = (C[p]'(hlen ▸ hp)).2.2 := by
      have hfe := List.find?_some he
      simpa using hfe
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some he)
    have hqS : q < S.length := hlen.symm ▸ hq
    have hteq : (action S q).1 = (action S p).1 := (hrkeq hqS hp).mp herk
    simp only [pickTxn, he, Option.map_some, hactC q hqS, hteq]
  have hpick_some : ∀ {k t : ℕ}, pickTxn k = some t →
      ∃ p, ∃ hp : p < S.length, (C[p]'(hlen ▸ hp)).2.2 = k ∧ (action S p).1 = t := by
    intro k t hkt
    simp only [pickTxn, Option.map_eq_some_iff] at hkt
    obtain ⟨e, he, rfl⟩ := hkt
    have herk : e.2.2 = k := by
      have hfe := List.find?_some he
      simpa using hfe
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some he)
    have hpS : p < S.length := hlen.symm ▸ hp
    exact ⟨p, hpS, herk, by rw [hactC p hpS]⟩
  have hπAct_nd : πAct.Nodup := by
    have hgen : ∀ l : List ℕ, l.Nodup → (l.filterMap pickTxn).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons k l ih =>
        obtain ⟨hkl, hnd'⟩ := List.nodup_cons.mp hl
        cases hpk : pickTxn k with
        | none => simpa [hpk] using ih hnd'
        | some t =>
          rw [List.filterMap_cons_some hpk, List.nodup_cons]
          refine ⟨fun hmem' => ?_, ih hnd'⟩
          obtain ⟨k', hk', hpk'⟩ := List.mem_filterMap.mp hmem'
          obtain ⟨p, hp, rfl, rfl⟩ := hpick_some hpk
          obtain ⟨q, hq, rfl, hteq⟩ := hpick_some hpk'
          have := (hrkeq hq hp).mpr hteq
          exact hkl (this ▸ hk')
    exact hgen (List.range M) List.nodup_range
  have hπAct_mem : ∀ a ∈ S, a.1 ∈ πAct := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ha
    refine List.mem_filterMap.mpr ⟨(C[p]'(hlen ▸ hp)).2.2, List.mem_range.mpr (hrklt p hp), ?_⟩
    have h := hpick_of_mem p hp
    rwa [action, List.getD_eq_getElem _ _ hp] at h
  have hπAct_sub : ∀ t ∈ πAct, t < n := by
    intro t ht
    obtain ⟨k, -, hpk⟩ := List.mem_filterMap.mp ht
    obtain ⟨p, hp, -, rfl⟩ := hpick_some hpk
    exact hwf _ (by rw [action, List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp)
  let π : List ℕ := πAct ++ (List.range n).filter fun t => !πAct.contains t
  have hπ_perm : π.Perm (List.range n) := by
    apply (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr
    · intro t
      simp only [π, List.mem_append, List.mem_filter, List.mem_range, Bool.not_eq_true']
      constructor
      · rintro (ht | ⟨ht, -⟩)
        · exact hπAct_sub t ht
        · exact ht
      · intro ht
        by_cases hmem' : t ∈ πAct
        · exact Or.inl hmem'
        · refine Or.inr ⟨ht, Bool.eq_false_iff.mpr fun hc => hmem' (List.contains_iff_mem.mp hc)⟩
    · rw [List.nodup_append]
      refine ⟨hπAct_nd, List.nodup_range.filter _, fun t ht u hu htu => ?_⟩
      subst htu
      have hnc : (!πAct.contains t) = true := (List.mem_filter.mp hu).2
      rw [Bool.not_eq_true'] at hnc
      exact Bool.false_ne_true (hnc.symm.trans (List.contains_iff_mem.mpr ht))
  have hfm_idx : ∀ (l : List ℕ) (t₁ t₂ : ℕ), l.Nodup →
      ∀ k₁ ∈ l, ∀ k₂ ∈ l, pickTxn k₁ = some t₁ → pickTxn k₂ = some t₂ →
      l.idxOf k₁ < l.idxOf k₂ →
        (l.filterMap pickTxn).idxOf t₁ < (l.filterMap pickTxn).idxOf t₂ := by
    intro l
    induction l with
    | nil => intro _ _ _ _ h; simp at h
    | cons k l ih =>
      intro t₁ t₂ hl k₁ hk₁ k₂ hk₂ hp₁ hp₂ hlt
      obtain ⟨hkl, hnd'⟩ := List.nodup_cons.mp hl
      have hne12 : t₁ ≠ t₂ := by
        intro heq
        subst heq
        obtain ⟨p₁, hp₁', rfl, rfl⟩ := hpick_some hp₁
        obtain ⟨p₂, hp₂', rfl, hteq⟩ := hpick_some hp₂
        have hk_eq := (hrkeq hp₂' hp₁').mpr hteq
        rw [hk_eq] at hlt
        exact lt_irrefl _ hlt
      cases hpk : pickTxn k with
      | none =>
        have hk₁ne : k ≠ k₁ := fun h => by rw [h, hp₁] at hpk; cases hpk
        have hk₂ne : k ≠ k₂ := fun h => by rw [h, hp₂] at hpk; cases hpk
        have hk₁' : k₁ ∈ l := (List.mem_cons.mp hk₁).resolve_left (Ne.symm hk₁ne)
        have hk₂' : k₂ ∈ l := (List.mem_cons.mp hk₂).resolve_left (Ne.symm hk₂ne)
        rw [List.idxOf_cons_ne _ hk₁ne, List.idxOf_cons_ne _ hk₂ne, Nat.succ_lt_succ_iff] at hlt
        simpa [hpk] using ih t₁ t₂ hnd' k₁ hk₁' k₂ hk₂' hp₁ hp₂ hlt
      | some t =>
        rw [List.filterMap_cons_some hpk]
        by_cases hk₁eq : k = k₁
        · subst hk₁eq
          have ht₁ : t = t₁ := Option.some.inj (hpk.symm.trans hp₁)
          subst ht₁
          simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hne12]
        · have hk₂ne : k ≠ k₂ := by
            intro h; subst h
            simp [List.idxOf_cons_self] at hlt
          have hk₁' : k₁ ∈ l := (List.mem_cons.mp hk₁).resolve_left (Ne.symm hk₁eq)
          have hk₂' : k₂ ∈ l := (List.mem_cons.mp hk₂).resolve_left (Ne.symm hk₂ne)
          have htne1 : t ≠ t₁ := by
            intro h; subst h
            obtain ⟨p₁, hp₁', rfl, rfl⟩ := hpick_some hp₁
            obtain ⟨p, hp', rfl, hteq⟩ := hpick_some hpk
            exact hk₁eq ((hrkeq hp' hp₁').mpr hteq)
          have htne2 : t ≠ t₂ := by
            intro h; subst h
            obtain ⟨p₂, hp₂', rfl, rfl⟩ := hpick_some hp₂
            obtain ⟨p, hp', rfl, hteq⟩ := hpick_some hpk
            exact hk₂ne ((hrkeq hp' hp₂').mpr hteq)
          rw [List.idxOf_cons_ne _ hk₁eq, List.idxOf_cons_ne _ hk₂ne, Nat.succ_lt_succ_iff] at hlt
          rw [List.idxOf_cons_ne _ htne1, List.idxOf_cons_ne _ htne2]
          exact Nat.succ_lt_succ (ih t₁ t₂ hnd' k₁ hk₁' k₂ hk₂' hp₁ hp₂ hlt)
  have hdir : ∀ {q p : ℕ} (hq : q < S.length) (hp : p < S.length),
      (C[q]'(hlen ▸ hq)).2.2 < (C[p]'(hlen ▸ hp)).2.2 →
        π.idxOf (action S q).1 < π.idxOf (action S p).1 := by
    intro q p hq hp hlt
    have hqa : (action S q).1 ∈ πAct :=
      hπAct_mem _ (by rw [action, List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq)
    have hpa : (action S p).1 ∈ πAct :=
      hπAct_mem _ (by rw [action, List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp)
    rw [List.idxOf_append_of_mem hqa, List.idxOf_append_of_mem hpa]
    refine hfm_idx (List.range M) _ _ List.nodup_range _ (List.mem_range.mpr (hrklt q hq)) _
      (List.mem_range.mpr (hrklt p hp)) (hpick_of_mem q hq) (hpick_of_mem p hp) ?_
    have h1 := List.Nodup.idxOf_getElem (List.nodup_range (n := M)) (C[q]'(hlen ▸ hq)).2.2
      (by simpa using hrklt q hq)
    have h2 := List.Nodup.idxOf_getElem (List.nodup_range (n := M)) (C[p]'(hlen ▸ hp)).2.2
      (by simpa using hrklt p hp)
    rw [List.getElem_range] at h1 h2
    rw [h1, h2]
    exact hlt
  refine ⟨π, hπ_perm, fun {q p} hq hp => ⟨fun hlt => ?_, hdir hq hp⟩⟩
  rcases lt_trichotomy (C[q]'(hlen ▸ hq)).2.2 (C[p]'(hlen ▸ hp)).2.2 with h | h | h
  · exact h
  · rw [(hrkeq hq hp).mp h] at hlt; exact absurd hlt (lt_irrefl _)
  · exact absurd (hlt.trans (hdir hp hq h)) (lt_irrefl _)

-- Matching reads-from sources implies equal symbolic values at every position.
private theorem valAt_eq_of_standard {S : Schedule} {π : List ℕ} (hnd : π.Nodup)
    (hmem : ∀ a ∈ S, a.1 ∈ π)
    (hstd : ∀ p, p < S.length → (action S p).2.2 = false →
      standard (serial S π) (serialPos S π p) = (standard S p).map (serialPos S π))
    (p : ℕ) (hp : p < S.length) : valAt S p = valAt (serial S π) (serialPos S π p) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    have hpr := serialPos_props hnd hmem hp
    cases hw : (action S p).2.2 with
    | false =>
      rw [valAt_read hp hw, valAt_read hpr.1 (hpr.2.1 ▸ hw), hpr.2.1, hstd p hp hw]
      cases hq : standard S p with
      | none => rfl
      | some q =>
        have hqp : q < p := (filter_range_getLast?_some.mp hq).1
        exact ih q hqp (hqp.trans hp)
    | true =>
      rw [valAt_write hp hw, valAt_write hpr.1 (hpr.2.1 ▸ hw), hpr.2.1, hpr.2.2,
        reads_before_serialPos hnd hmem hp, List.map_map]
      congr 1
      apply List.map_congr_left
      intro q hq
      have hqp : q < p := List.mem_range.mp (List.mem_filter.mp hq).1
      exact ih q hqp (hqp.trans hp)

-- Soundness: a passing certificate witnesses well-formedness and view serializability.
private theorem check_sound {i : MultiversionSerializabilityInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ ViewSerializabilityFeasible i := by
  obtain ⟨n, S⟩ := i
  obtain ⟨M, C⟩ := c
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hwfB, hlenB, hzipB⟩, hposB⟩, hrkltB⟩, hrkeqB⟩, hrfNoneB⟩, hrfSomeB⟩, hfwB⟩ := h
  have hwf : WellFormed (n, S) := fun a ha => by
    simpa using List.all_eq_true.mp hwfB a ha
  have hlen : S.length = C.length := of_decide_eq_true hlenB
  have hactC : ∀ p (hp : p < S.length), (C[p]'(hlen ▸ hp)).1 = action S p := by
    intro p hp
    have hmem : (S[p], C[p]'(hlen ▸ hp)) ∈ S.zip C := by
      rw [List.mem_iff_getElem]
      exact ⟨p, by simp [hlen]; omega, by simp⟩
    have heq := (actEq_eq_true _ _).mp (List.all_eq_true.mp hzipB _ hmem)
    rw [← heq, action, List.getD_eq_getElem _ _ hp]
  have hpos_iff : ∀ {p q : ℕ} (hp : p < S.length) (hq : q < S.length),
      (C[p]'(hlen ▸ hp)).2.1 < (C[q]'(hlen ▸ hq)).2.1 ↔ p < q :=
    fun hp hq => posStrict_iff hposB (hlen ▸ hp) (hlen ▸ hq)
  have hrklt : ∀ p (hp : p < S.length), (C[p]'(hlen ▸ hp)).2.2 < M := fun p hp =>
    of_decide_eq_true (List.all_eq_true.mp hrkltB _ (List.getElem_mem (hlen ▸ hp)))
  have hrkeq : ∀ {p q : ℕ} (hp : p < S.length) (hq : q < S.length),
      (C[p]'(hlen ▸ hp)).2.2 = (C[q]'(hlen ▸ hq)).2.2 ↔ (action S p).1 = (action S q).1 := by
    intro p q hp hq
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hrkeqB _ (List.getElem_mem (hlen ▸ hp)))
      _ (List.getElem_mem (hlen ▸ hq))
    rw [beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hactC p hp, hactC q hq]
      at h1
    exact h1
  obtain ⟨π, hπ_perm, hidx_lt⟩ := build_perm_of_ranks hwf hlen hactC hrklt hrkeq
  have hπ_nd : π.Nodup := hπ_perm.nodup_iff.mpr List.nodup_range
  have hπ_mem : ∀ a ∈ S, a.1 ∈ π := fun a ha =>
    hπ_perm.mem_iff.mpr (List.mem_range.mpr (hwf a ha))
  have hbef_iff : ∀ {q p : ℕ} (hq : q < S.length) (hp : p < S.length),
      beforeEntry (C[q]'(hlen ▸ hq)) (C[p]'(hlen ▸ hp)) = true ↔
        serialPos S π q < serialPos S π p := by
    intro q p hq hp
    rw [beforeEntry_eq_true, serialPos_lt_iff hπ_mem hq hp, hidx_lt hq hp, hrkeq hq hp,
      hpos_iff hq hp]
  have hstd : ∀ p, p < S.length → (action S p).2.2 = false →
      standard (serial S π) (serialPos S π p) = (standard S p).map (serialPos S π) := by
    intro p hp hread
    have hactp := (serialPos_props hπ_nd hπ_mem hp).2.1
    cases hs : standard S p with
    | none =>
      simp only [Option.map_none]
      rw [standard, filter_range_getLast?_none] at hs ⊢
      intro q' hq'lt
      have hq'len : q' < (serial S π).length := hq'lt.trans (serialPos_props hπ_nd hπ_mem hp).1
      obtain ⟨q, hq, rfl⟩ := serialPos_surj hπ_nd hπ_mem hq'len
      rw [(serialPos_props hπ_nd hπ_mem hq).2.1, hactp]
      by_contra hne
      have htrue := Bool.eq_true_of_not_eq_false hne
      have hwv : writesVar (C[q]'(hlen ▸ hq)) (action S p).2.1 = true := by
        rw [writesVar_eq_true, hactC q hq]
        exact ⟨((Bool.and_eq_true _ _).mp htrue).1,
          beq_iff_eq.mp ((Bool.and_eq_true _ _).mp htrue).2⟩
      have hcl := List.all_eq_true.mp hrfNoneB _ (List.getElem_mem (hlen ▸ hp))
      rw [hactC p hp, hread] at hcl
      simp only [Bool.false_or, Bool.or_eq_true] at hcl
      rcases hcl with hany | hall
      · obtain ⟨e, he, hqe⟩ := List.any_eq_true.mp hany
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he
        have hrS : r < S.length := hlen.symm ▸ hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, writesVar_eq_true, hactC r hrS] at hqe
        have hbad := hs r ((hpos_iff hrS hp).mp hqe.1)
        simp [hqe.2.1, hqe.2.2] at hbad
      · have hbad := List.all_eq_true.mp hall _ (List.getElem_mem (hlen ▸ hq))
        rw [(hbef_iff hq hp).mpr hq'lt, hwv] at hbad
        simp at hbad
    | some q =>
      simp only [Option.map_some]
      rw [standard, filter_range_getLast?_some] at hs ⊢
      obtain ⟨hqp, hqprop, hqmax⟩ := hs
      have hq : q < S.length := hqp.trans hp
      simp only [Bool.and_eq_true, beq_iff_eq] at hqprop
      have hcl := List.all_eq_true.mp hrfSomeB _ (List.getElem_mem (hlen ▸ hp))
      rw [hactC p hp, hread] at hcl
      simp only [Bool.false_or] at hcl
      have hclq := List.all_eq_true.mp hcl _ (List.getElem_mem (hlen ▸ hq))
      have hwvq : writesVar (C[q]'(hlen ▸ hq)) (action S p).2.1 = true := by
        rw [writesVar_eq_true, hactC q hq]; exact hqprop
      have hqpPos : (C[q]'(hlen ▸ hq)).2.1 < (C[p]'(hlen ▸ hp)).2.1 := (hpos_iff hq hp).mpr hqp
      simp only [hqpPos, hwvq, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
        Bool.or_eq_true] at hclq
      rcases hclq with hany | hok
      · obtain ⟨e, he, hmid⟩ := List.any_eq_true.mp hany
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he
        have hrS : r < S.length := hlen.symm ▸ hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, writesVar_eq_true, hactC r hrS] at hmid
        have hbad := hqmax r ((hpos_iff hq hrS).mp hmid.1.1) ((hpos_iff hrS hp).mp hmid.1.2)
        simp [hmid.2.1, hmid.2.2] at hbad
      · obtain ⟨hbef, hall⟩ := Bool.and_eq_true _ _ |>.mp hok
        refine ⟨(hbef_iff hq hp).mp hbef, ?_, fun r' hqr' hr'p => ?_⟩
        · rw [(serialPos_props hπ_nd hπ_mem hq).2.1, hactp]
          simp [hqprop.1, hqprop.2]
        · have hr'len : r' < (serial S π).length := hr'p.trans (serialPos_props hπ_nd hπ_mem hp).1
          obtain ⟨r, hr, rfl⟩ := serialPos_surj hπ_nd hπ_mem hr'len
          rw [(serialPos_props hπ_nd hπ_mem hr).2.1, hactp]
          by_contra hne
          have htrue := Bool.eq_true_of_not_eq_false hne
          have hwvr : writesVar (C[r]'(hlen ▸ hr)) (action S p).2.1 = true := by
            rw [writesVar_eq_true, hactC r hr]
            exact ⟨((Bool.and_eq_true _ _).mp htrue).1,
              beq_iff_eq.mp ((Bool.and_eq_true _ _).mp htrue).2⟩
          have hbad := List.all_eq_true.mp hall _ (List.getElem_mem (hlen ▸ hr))
          rw [(hbef_iff hq hr).mpr hqr', (hbef_iff hr hp).mpr hr'p, hwvr] at hbad
          simp at hbad
  have hval := valAt_eq_of_standard hπ_nd hπ_mem hstd
  refine ⟨hwf, π, hπ_perm, fun x => ?_, fun t => ?_⟩
  · unfold finalValue
    cases hf : ((List.range S.length).filter fun q =>
        (action S q).2.2 && (action S q).2.1 == x).getLast? with
    | none =>
      rw [filter_range_getLast?_none] at hf
      have hf' : ((List.range (serial S π).length).filter fun q' =>
          (action (serial S π) q').2.2 && (action (serial S π) q').2.1 == x).getLast? = none := by
        rw [filter_range_getLast?_none]
        intro q' hq'
        obtain ⟨q, hq, rfl⟩ := serialPos_surj hπ_nd hπ_mem hq'
        rw [(serialPos_props hπ_nd hπ_mem hq).2.1]
        exact hf q hq
      rw [hf']
    | some q =>
      rw [filter_range_getLast?_some] at hf
      obtain ⟨hq, hqprop, hqmax⟩ := hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hqprop
      have hf' : ((List.range (serial S π).length).filter fun q' =>
          (action (serial S π) q').2.2 && (action (serial S π) q').2.1 == x).getLast? =
          some (serialPos S π q) := by
        rw [filter_range_getLast?_some]
        refine ⟨(serialPos_props hπ_nd hπ_mem hq).1, ?_, fun r' hqr' hr'len => ?_⟩
        · rw [(serialPos_props hπ_nd hπ_mem hq).2.1]
          simp [hqprop.1, hqprop.2]
        · obtain ⟨r, hr, rfl⟩ := serialPos_surj hπ_nd hπ_mem hr'len
          rw [(serialPos_props hπ_nd hπ_mem hr).2.1]
          by_contra hne
          have hcl := List.all_eq_true.mp hfwB _ (List.getElem_mem (hlen ▸ hq))
          rw [hactC q hq, hqprop.1, hqprop.2] at hcl
          simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hcl
          rcases hcl with hany | hall
          · obtain ⟨e, he, hgt⟩ := List.any_eq_true.mp hany
            obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp he
            have huS : u < S.length := hlen.symm ▸ hu
            simp only [Bool.and_eq_true, decide_eq_true_eq, writesVar_eq_true, hactC u huS] at hgt
            have hbad := hqmax u ((hpos_iff hq huS).mp hgt.1) huS
            simp [hgt.2.1, hgt.2.2] at hbad
          · have htrue := Bool.eq_true_of_not_eq_false hne
            have hwvr : writesVar (C[r]'(hlen ▸ hr)) x = true := by
              rw [writesVar_eq_true, hactC r hr]
              exact ⟨((Bool.and_eq_true _ _).mp htrue).1,
                beq_iff_eq.mp ((Bool.and_eq_true _ _).mp htrue).2⟩
            have hbad := List.all_eq_true.mp hall _ (List.getElem_mem (hlen ▸ hr))
            rw [(hbef_iff hq hr).mpr hqr', hwvr] at hbad
            simp at hbad
      rw [hf']
      dsimp only
      have hqV : q < (values S (standard S)).length := by rw [values_length]; exact hq
      have hq'V : serialPos S π q < (values (serial S π) (standard (serial S π))).length := by
        rw [values_length]; exact (serialPos_props hπ_nd hπ_mem hq).1
      have hv := hval q hq
      dsimp only [valAt] at hv
      rw [List.getD_eq_getElem _ _ hqV, List.getD_eq_getElem _ _ hq'V] at hv ⊢
      exact hv
  · simp only [readValues]
    rw [all_reads_serialPos hπ_nd hπ_mem t, List.map_map]
    apply List.map_congr_left
    intro p hp
    exact hval p (List.mem_range.mp (List.mem_filter.mp hp).1)

-- Position tags `0, ..., m - 1` pass `posStrict m`.
private theorem posStrict_range (f : ℕ → ℕ × ℕ × Bool) (g : ℕ → ℕ) (m : ℕ) :
    posStrict m ((List.range m).map fun p => (f p, p, g p)) = true := by
  cases m with
  | zero => rfl
  | succ m =>
    set C := (List.range (m + 1)).map fun p => (f p, p, g p)
    have hne : C.isEmpty = false := by
      simp [C, List.range_succ_eq_map]
    have hlenC : C.length = m + 1 := by simp [C]
    have htail : C.tail = (List.range m).map fun p => (f (p + 1), p + 1, g (p + 1)) := by
      simp [C, List.range_succ_eq_map, List.map_map, Function.comp_def]
    simp only [posStrict, hne, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by simp [hlenC, htail], List.all_eq_true.mpr fun z hz => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hkm : k < m + 1 := by simp [hlenC, htail] at hk; omega
    rw [List.getElem_zip]
    have h1 : C[k]'(by omega) = (f k, k, g k) := by simp [C]
    rw [h1]
    by_cases hkl : k < m
    · rw [List.getElem_append_left (by simp [htail, hkl])]
      simp [htail]
    · have hkeq : k = m := by omega
      subst hkeq
      rw [List.getElem_append_right (by simp [htail])]
      simp [htail, sentinel]

-- Completeness: a well-formed view-serializable instance has a passing certificate with small
-- position tags and ranks.
private theorem check_complete {i : MultiversionSerializabilityInstance}
    (hwf : WellFormed i) (hfeas : ViewSerializabilityFeasible i) :
    ∃ C : List Entry, check i (i.2.length, C) = true ∧ C.length = i.2.length ∧
      ∀ e ∈ C, e.1 ∈ i.2 ∧ e.2.1 < i.2.length ∧ e.2.2 < i.2.length := by
  obtain ⟨n, S⟩ := i
  obtain ⟨π, hπ_perm, hfin, hreads⟩ := hfeas
  have hπ_nd : π.Nodup := hπ_perm.nodup_iff.mpr List.nodup_range
  have hπ_mem : ∀ a ∈ S, a.1 ∈ π := fun a ha =>
    hπ_perm.mem_iff.mpr (List.mem_range.mpr (hwf a ha))
  -- Compress `π` to the active transactions so every rank is below `S.length`.
  let πAct : List ℕ := π.filter fun t => S.any fun a => a.1 == t
  have hπAct_nd : πAct.Nodup := hπ_nd.filter _
  have hπAct_len : πAct.length ≤ S.length := by
    have hsub : πAct ⊆ S.map Prod.fst := by
      intro t ht
      simp only [πAct, List.mem_filter, List.any_eq_true, beq_iff_eq] at ht
      obtain ⟨-, a, ha, rfl⟩ := ht
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    exact (List.subperm_of_subset hπAct_nd hsub).length_le.trans (by simp)
  have hπAct_mem : ∀ a ∈ S, a.1 ∈ πAct := fun a ha =>
    List.mem_filter.mpr ⟨hπ_mem a ha, List.any_eq_true.mpr ⟨a, ha, by simp⟩⟩
  have hπAct_idx_lt : ∀ {t₁ t₂ : ℕ}, t₁ ∈ πAct → t₂ ∈ πAct →
      (πAct.idxOf t₁ < πAct.idxOf t₂ ↔ π.idxOf t₁ < π.idxOf t₂) := by
    have hsub : ∀ {l : List ℕ} (P : ℕ → Bool), l.Nodup → ∀ {a b : ℕ},
        a ∈ l.filter P → b ∈ l.filter P →
        ((l.filter P).idxOf a < (l.filter P).idxOf b ↔ l.idxOf a < l.idxOf b) := by
      intro l P hl
      induction l with
      | nil => intro _ _ h; simp at h
      | cons x l ih =>
        intro a b ha hb
        obtain ⟨hxl, hnd'⟩ := List.nodup_cons.mp hl
        by_cases hPx : P x = true
        · rw [List.filter_cons_of_pos hPx] at ha hb ⊢
          by_cases hxa : x = a
          · subst hxa
            by_cases hxb : x = b
            · subst hxb; simp
            · simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hxb]
          · by_cases hxb : x = b
            · subst hxb; simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hxa]
            · simp only [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb,
                Nat.succ_lt_succ_iff]
              exact ih hnd' ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa))
                ((List.mem_cons.mp hb).resolve_left (Ne.symm hxb))
        · rw [List.filter_cons_of_neg (by simpa using hPx)] at ha hb ⊢
          have hxa : x ≠ a := fun h => hxl (h ▸ (List.mem_filter.mp ha).1)
          have hxb : x ≠ b := fun h => hxl (h ▸ (List.mem_filter.mp hb).1)
          simp only [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb, Nat.succ_lt_succ_iff]
          exact ih hnd' ha hb
    intro t₁ t₂ h1 h2
    exact hsub _ hπ_nd h1 h2
  let C : List Entry := (List.range S.length).map fun p =>
    (action S p, p, πAct.idxOf (action S p).1)
  have hClen : C.length = S.length := by simp [C]
  have hCmem : ∀ {e : Entry}, e ∈ C ↔
      ∃ p, p < S.length ∧ e = (action S p, p, πAct.idxOf (action S p).1) := by
    intro e
    simp only [C, List.mem_map, List.mem_range, eq_comm]
  have hCget : ∀ p (hp : p < S.length),
      C[p]'(by simp [C, hp]) = (action S p, p, πAct.idxOf (action S p).1) := by
    intro p hp; simp [C]
  have hbef : ∀ {q p : ℕ} (hq : q < S.length) (hp : p < S.length),
      beforeEntry (action S q, q, πAct.idxOf (action S q).1)
        (action S p, p, πAct.idxOf (action S p).1) = true ↔
        serialPos S π q < serialPos S π p := by
    intro q p hq hp
    have hqa : (action S q).1 ∈ πAct :=
      hπAct_mem _ (by rw [action, List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq)
    have hpa : (action S p).1 ∈ πAct :=
      hπAct_mem _ (by rw [action, List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp)
    rw [beforeEntry_eq_true, serialPos_lt_iff hπ_mem hq hp, hπAct_idx_lt hqa hpa,
      List.idxOf_inj hqa]
  -- Two writes with the same symbolic value must be the same position in `S`.
  have hwrite_inj : ∀ {q₁ q₂ : ℕ}, q₁ < S.length → q₂ < S.length →
      (action S q₁).2.2 = true → (action S q₂).2.2 = true →
      valAt S q₁ = valAt (serial S π) (serialPos S π q₂) → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₂ hw₁ hw₂ hv
    have hpr₂ := serialPos_props hπ_nd hπ_mem hq₂
    rw [valAt_write hq₁ hw₁, valAt_write hpr₂.1 (hpr₂.2.1 ▸ hw₂), hpr₂.2.1, hpr₂.2.2] at hv
    obtain ⟨ht, hk, -⟩ := Value.app.inj hv
    rcases lt_trichotomy q₁ q₂ with h | h | h
    · exact absurd (stepIdx_strictMono h hq₂ ht) (by omega)
    · exact h
    · exact absurd (stepIdx_strictMono h hq₁ ht.symm) (by omega)
  -- Every read position has the same symbolic value in `S` and `serial S π`.
  have hread_val : ∀ p (hp : p < S.length), (action S p).2.2 = false →
      valAt S p = valAt (serial S π) (serialPos S π p) := by
    intro p hp hread
    let t := (action S p).1
    have hr := hreads t
    simp only [readValues] at hr
    rw [all_reads_serialPos hπ_nd hπ_mem t, List.map_map] at hr
    have hpmem : p ∈ (List.range S.length).filter fun q =>
        (action S q).1 == t && !(action S q).2.2 :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hp, by simp [t, hread]⟩
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hpmem
    have hget := congrArg (fun l => l[k]?) hr
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hk, hkeq] at hget
    simpa [valAt] using hget
  refine ⟨C, ?_, hClen, fun e he => ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨?_, hClen.symm, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact List.all_eq_true.mpr fun a ha => decide_eq_true (hwf a ha)
    · refine List.all_eq_true.mpr fun z hz => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
      have hkS : k < S.length := by simp only [List.length_zip, hClen, min_self] at hk; exact hk
      rw [List.getElem_zip, hCget k hkS, actEq_eq_true, action, List.getD_eq_getElem _ _ hkS]
    · exact posStrict_range (action S) (fun p => πAct.idxOf (action S p).1) S.length
    · refine List.all_eq_true.mpr fun e he => ?_
      obtain ⟨p, hp, rfl⟩ := hCmem.mp he
      have hpa : (action S p).1 ∈ πAct :=
        hπAct_mem _ (by rw [action, List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp)
      exact decide_eq_true ((List.idxOf_lt_length_iff.mpr hpa).trans_le hπAct_len)
    · refine List.all_eq_true.mpr fun e₁ he₁ => List.all_eq_true.mpr fun e₂ he₂ => ?_
      obtain ⟨p₁, hp₁, rfl⟩ := hCmem.mp he₁
      obtain ⟨p₂, hp₂, rfl⟩ := hCmem.mp he₂
      have h1 : (action S p₁).1 ∈ πAct :=
        hπAct_mem _ (by rw [action, List.getD_eq_getElem _ _ hp₁]; exact List.getElem_mem hp₁)
      rw [beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact List.idxOf_inj h1
    · -- Clause 6: `RF-none`
      refine List.all_eq_true.mpr fun e he => ?_
      obtain ⟨p, hp, rfl⟩ := hCmem.mp he
      cases hwr : (action S p).2.2 with
      | true => simp
      | false =>
        simp only [Bool.false_or, Bool.or_eq_true]
        cases hst : standard S p with
        | some q =>
          left
          rw [standard, filter_range_getLast?_some] at hst
          obtain ⟨hqp, hqprop, -⟩ := hst
          simp only [Bool.and_eq_true, beq_iff_eq] at hqprop
          refine List.any_eq_true.mpr ⟨(action S q, q, πAct.idxOf (action S q).1),
            hCmem.mpr ⟨q, hqp.trans hp, rfl⟩, ?_⟩
          simp [writesVar, hqp, hqprop.1, hqprop.2]
        | none =>
          right
          have hvalp := hread_val p hp hwr
          have hpr := serialPos_props hπ_nd hπ_mem hp
          rw [valAt_read hp hwr, hst, valAt_read hpr.1 (hpr.2.1 ▸ hwr), hpr.2.1] at hvalp
          have hst' : standard (serial S π) (serialPos S π p) = none := by
            cases hq' : standard (serial S π) (serialPos S π p) with
            | none => rfl
            | some q' =>
              simp only [hq'] at hvalp
              rw [standard, filter_range_getLast?_some] at hq'
              have hq'len : q' < (serial S π).length := hq'.1.trans hpr.1
              have hq'w : (action (serial S π) q').2.2 = true :=
                (Bool.and_eq_true _ _).mp hq'.2.1 |>.1
              rw [valAt_write hq'len hq'w] at hvalp
              cases hvalp
          rw [standard, filter_range_getLast?_none] at hst'
          refine List.all_eq_true.mpr fun e' he' => ?_
          obtain ⟨q, hq, rfl⟩ := hCmem.mp he'
          rw [Bool.not_eq_true', Bool.and_eq_false_iff]
          by_cases hlt : serialPos S π q < serialPos S π p
          · right
            have hfalse := hst' (serialPos S π q) hlt
            rw [(serialPos_props hπ_nd hπ_mem hq).2.1, hpr.2.1] at hfalse
            simpa [writesVar] using hfalse
          · left
            exact Bool.eq_false_iff.mpr fun h => hlt ((hbef hq hp).mp h)
    · -- Clause 7: `RF-some`
      refine List.all_eq_true.mpr fun e he => ?_
      obtain ⟨p, hp, rfl⟩ := hCmem.mp he
      cases hwr : (action S p).2.2 with
      | true => simp
      | false =>
        simp only [Bool.false_or]
        refine List.all_eq_true.mpr fun eq heq => ?_
        obtain ⟨q, hq, rfl⟩ := hCmem.mp heq
        by_cases hcond : q < p ∧ (action S q).2.2 = true ∧ (action S q).2.1 = (action S p).2.1
        · obtain ⟨hqp, hqw, hqx⟩ := hcond
          by_cases hmid : ∃ r, q < r ∧ r < p ∧ (action S r).2.2 = true ∧
              (action S r).2.1 = (action S p).2.1
          · obtain ⟨r, hqr, hrp, hrw, hrx⟩ := hmid
            simp only [Bool.or_eq_true]
            left; right
            exact List.any_eq_true.mpr ⟨(action S r, r, πAct.idxOf (action S r).1),
              hCmem.mpr ⟨r, hrp.trans hp, rfl⟩, by simp [writesVar, hqr, hrp, hrw, hrx]⟩
          · simp only [Bool.or_eq_true]
            right
            have hst : standard S p = some q := by
              rw [standard, filter_range_getLast?_some]
              refine ⟨hqp, by simp [hqw, hqx], fun r hqr hrp => ?_⟩
              by_contra hne
              have hrt : ((action S r).2.2 && ((action S r).2.1 == (action S p).2.1)) = true := by
                cases h : ((action S r).2.2 && ((action S r).2.1 == (action S p).2.1)) <;> simp_all
              simp only [Bool.and_eq_true, beq_iff_eq] at hrt
              exact hmid ⟨r, hqr, hrp, hrt.1, hrt.2⟩
            have hvalp := hread_val p hp hwr
            have hpr := serialPos_props hπ_nd hπ_mem hp
            rw [valAt_read hp hwr, hst, valAt_read hpr.1 (hpr.2.1 ▸ hwr), hpr.2.1] at hvalp
            have hst' : standard (serial S π) (serialPos S π p) = some (serialPos S π q) := by
              cases hq' : standard (serial S π) (serialPos S π p) with
              | none =>
                simp only [hq'] at hvalp
                rw [valAt_write hq hqw] at hvalp
                cases hvalp
              | some q' =>
                simp only [hq'] at hvalp
                have hq'info := filter_range_getLast?_some.mp hq'
                have hq'len : q' < (serial S π).length := hq'info.1.trans hpr.1
                obtain ⟨q₂, hq₂, rfl⟩ := serialPos_surj hπ_nd hπ_mem hq'len
                have hq₂w : (action S q₂).2.2 = true := by
                  have h := (Bool.and_eq_true _ _).mp hq'info.2.1 |>.1
                  rwa [(serialPos_props hπ_nd hπ_mem hq₂).2.1] at h
                have hqq₂ := hwrite_inj hq hq₂ hqw hq₂w hvalp
                subst hqq₂
                rfl
            rw [standard, filter_range_getLast?_some] at hst'
            rw [Bool.and_eq_true]
            refine ⟨(hbef hq hp).mpr hst'.1, List.all_eq_true.mpr fun er her => ?_⟩
            obtain ⟨r, hr, rfl⟩ := hCmem.mp her
            rw [Bool.not_eq_true']
            by_cases h1 : serialPos S π q < serialPos S π r
            · by_cases h2 : serialPos S π r < serialPos S π p
              · have hfalse := hst'.2.2 (serialPos S π r) h1 h2
                rw [(serialPos_props hπ_nd hπ_mem hr).2.1, hpr.2.1] at hfalse
                simp only [writesVar, Bool.and_eq_false_iff, decide_eq_false_iff_not]
                right
                rcases Bool.and_eq_false_iff.mp hfalse with h | h
                · exact Or.inl h
                · exact Or.inr (beq_eq_false_iff_ne.mp h)
              · have hf : beforeEntry (action S r, r, πAct.idxOf (action S r).1)
                    (action S p, p, πAct.idxOf (action S p).1) = false :=
                  Bool.eq_false_iff.mpr fun h => h2 ((hbef hr hp).mp h)
                simp [hf]
            · have hf : beforeEntry (action S q, q, πAct.idxOf (action S q).1)
                  (action S r, r, πAct.idxOf (action S r).1) = false :=
                Bool.eq_false_iff.mpr fun h => h1 ((hbef hq hr).mp h)
              simp [hf]
        · have hf : (decide (q < p) && writesVar (action S q, q, πAct.idxOf (action S q).1)
              (action S p).2.1) = false := by
            rw [Bool.eq_false_iff]
            intro h
            simp only [Bool.and_eq_true, decide_eq_true_eq, writesVar_eq_true] at h
            exact hcond h
          simp [hf]
    · -- Clause 8: `FW`
      refine List.all_eq_true.mpr fun eq heq => ?_
      obtain ⟨q, hq, rfl⟩ := hCmem.mp heq
      cases hqw : (action S q).2.2 with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true]
        by_cases hlater : ∃ r < S.length, q < r ∧ (action S r).2.2 = true ∧
            (action S r).2.1 = (action S q).2.1
        · obtain ⟨r, hr, hqr, hrw, hrx⟩ := hlater
          left
          exact List.any_eq_true.mpr ⟨(action S r, r, πAct.idxOf (action S r).1),
            hCmem.mpr ⟨r, hr, rfl⟩, by simp [writesVar, hqr, hrw, hrx]⟩
        · right
          let x := (action S q).2.1
          have hfinS : ((List.range S.length).filter fun r =>
              (action S r).2.2 && (action S r).2.1 == x).getLast? = some q := by
            rw [filter_range_getLast?_some]
            refine ⟨hq, by simp [hqw, x], fun r hqr hr => ?_⟩
            by_contra hne
            have hrt : ((action S r).2.2 && ((action S r).2.1 == x)) = true := by
              cases h : ((action S r).2.2 && ((action S r).2.1 == x)) <;> simp_all
            simp only [Bool.and_eq_true, beq_iff_eq] at hrt
            exact hlater ⟨r, hr, hqr, hrt.1, hrt.2⟩
          have hfx := hfin x
          unfold finalValue at hfx
          rw [hfinS] at hfx
          have hfinS' : ((List.range (serial S π).length).filter fun r' =>
              (action (serial S π) r').2.2 && (action (serial S π) r').2.1 == x).getLast? =
              some (serialPos S π q) := by
            cases hq' : ((List.range (serial S π).length).filter fun r' =>
                (action (serial S π) r').2.2 && (action (serial S π) r').2.1 == x).getLast? with
            | none =>
              simp only [hq'] at hfx
              have hqV : q < (values S (standard S)).length := by rw [values_length]; exact hq
              have hv : valAt S q = .init x := by
                rw [valAt, List.getD_eq_getElem _ _ hqV]
                rwa [List.getD_eq_getElem _ _ hqV] at hfx
              rw [valAt_write hq hqw] at hv
              cases hv
            | some q' =>
              simp only [hq'] at hfx
              have hq'info := filter_range_getLast?_some.mp hq'
              obtain ⟨q₂, hq₂, rfl⟩ := serialPos_surj hπ_nd hπ_mem hq'info.1
              have hq₂w : (action S q₂).2.2 = true := by
                have h := (Bool.and_eq_true _ _).mp hq'info.2.1 |>.1
                rwa [(serialPos_props hπ_nd hπ_mem hq₂).2.1] at h
              have hqV : q < (values S (standard S)).length := by rw [values_length]; exact hq
              have hq₂V : serialPos S π q₂ <
                  (values (serial S π) (standard (serial S π))).length := by
                rw [values_length]; exact hq'info.1
              have hv : valAt S q = valAt (serial S π) (serialPos S π q₂) := by
                rw [valAt, valAt, List.getD_eq_getElem _ _ hqV, List.getD_eq_getElem _ _ hq₂V]
                rwa [List.getD_eq_getElem _ _ hqV, List.getD_eq_getElem _ _ hq₂V] at hfx
              have hqq₂ := hwrite_inj hq hq₂ hqw hq₂w hv
              subst hqq₂
              rfl
          rw [filter_range_getLast?_some] at hfinS'
          refine List.all_eq_true.mpr fun er her => ?_
          obtain ⟨r, hr, rfl⟩ := hCmem.mp her
          rw [Bool.not_eq_true', Bool.and_eq_false_iff]
          by_cases hlt : serialPos S π q < serialPos S π r
          · right
            have hfalse := hfinS'.2.2 (serialPos S π r) hlt (serialPos_props hπ_nd hπ_mem hr).1
            rw [(serialPos_props hπ_nd hπ_mem hr).2.1] at hfalse
            simpa [writesVar, x] using hfalse
          · left
            exact Bool.eq_false_iff.mpr fun h => hlt ((hbef hq hr).mp h)
  · obtain ⟨p, hp, rfl⟩ := hCmem.mp he
    have ha : action S p ∈ S := by
      rw [action, List.getD_eq_getElem _ _ hp]
      exact List.getElem_mem hp
    exact ⟨ha, hp, (List.idxOf_lt_length_iff.mpr (hπAct_mem _ ha)).trans_le hπAct_len⟩

/-! ### Certificate size bound -/

private theorem length_bitEncode_action_le {b : List Bool} {a : ℕ × ℕ × Bool}
    (hb : bitDecode b = some a) : (bitEncode a).length ≤ b.length + 5 := by
  obtain ⟨t, v, w⟩ := a
  obtain ⟨tp, r, rfl, htp, hr⟩ := decoded_pair_parts hb
  obtain ⟨vp, wp, rfl, hvp, hwp⟩ := decoded_pair_parts hr
  have ht : t.size ≤ tp.length + 1 := by
    rw [← (Option.some.inj htp : decodeNat tp = t), ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le tp
  have hv : v.size ≤ vp.length + 1 := by
    rw [← (Option.some.inj hvp : decodeNat vp = v), ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le vp
  change (delimit (bitEncode t) ++ (delimit (bitEncode v) ++ [w])).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    List.length_singleton]
  omega

private theorem length_certificate_le {x : List Bool} {i : MultiversionSerializabilityInstance}
    (hx : bitDecode x = some i) {C : List Entry} (hClen : C.length = i.2.length)
    (hC : ∀ e ∈ C, e.1 ∈ i.2 ∧ e.2.1 < i.2.length ∧ e.2.2 < i.2.length) :
    (bitEncode ((i.2.length, C) : Certificate)).length ≤ 15 * (x.length + 1) ^ 2 := by
  obtain ⟨n, S⟩ := i
  obtain ⟨Np, Sp, rfl, -, hSp⟩ := decoded_pair_parts hx
  have hSlen : S.length ≤ Sp.length := decoded_list_length_le hSp
  have hL : Sp.length ≤ (delimit Np ++ Sp).length := by simp
  set L := (delimit Np ++ Sp).length
  have hS_le_L : S.length ≤ L := hSlen.trans hL
  have hsum : (S.map fun a => (bitEncode a).length - 5).sum ≤ Sp.length :=
    sum_le_of_decode (fun a => (bitEncode a).length - 5)
      (fun _ _ hb => by have := length_bitEncode_action_le hb; omega) hSp
  have hact_le : ∀ a ∈ S, (bitEncode a).length ≤ L + 5 := by
    intro a ha
    have hle : (bitEncode a).length - 5 ≤ (S.map fun a => (bitEncode a).length - 5).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)
    omega
  have hnat_size : ∀ k, k ≤ L → k.size ≤ L := fun k hk =>
    Nat.size_le.mpr (hk.trans_lt Nat.lt_two_pow_self)
  have hCenc : ∀ cs : List Entry, (∀ e ∈ cs, e.1 ∈ S ∧ e.2.1 < S.length ∧ e.2.2 < S.length) →
      (bitEncode cs).length ≤ cs.length * (10 * L + 25) := by
    intro cs hcs
    induction cs with
    | nil => simp; rfl
    | cons e cs ih =>
      obtain ⟨ha, hp, hr⟩ := hcs e (by simp)
      have ha' := hact_le e.1 ha
      have hp' := hnat_size e.2.1 (by omega)
      have hr' := hnat_size e.2.2 (by omega)
      have ht := ih fun e' he' => hcs e' (by simp [he'])
      change (delimit (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++ bitEncode e.2.2)) ++
        bitEncode cs).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        List.length_cons, Nat.add_mul] at ht ⊢
      omega
  dsimp only at hClen hC
  have hCbound := hCenc C hC
  have hMsize := hnat_size S.length hS_le_L
  change (delimit (bitEncode S.length) ++ bitEncode C).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hmul : C.length * (10 * L + 25) ≤ L * (10 * L + 25) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-! ### Raw bitstring verifier -/

-- Raw accessors for an action `(t, x, w)` and an entry `(a, p, r)`.
private def actTxnR (a : List Bool) : List Bool := firstFrame a
private def actVarR (a : List Bool) : List Bool := firstFrame (afterFrame a)
private def actWrR (a : List Bool) : Bool := (afterFrame (afterFrame a)).headD false

private def entActR (e : List Bool) : List Bool := firstFrame e
private def entPosR (e : List Bool) : List Bool := firstFrame (afterFrame e)
private def entRankR (e : List Bool) : List Bool := afterFrame (afterFrame e)

private def actEqRaw (a b : List Bool) : Bool :=
  decide (decodeNat (actTxnR a) = decodeNat (actTxnR b)) &&
    decide (decodeNat (actVarR a) = decodeNat (actVarR b)) &&
    (actWrR a == actWrR b)

private def beforeRaw (e₁ e₂ : List Bool) : Bool :=
  decide (decodeNat (entRankR e₁) < decodeNat (entRankR e₂)) ||
    (decide (decodeNat (entRankR e₁) = decodeNat (entRankR e₂)) &&
      decide (decodeNat (entPosR e₁) < decodeNat (entPosR e₂)))

private def writesVarRaw (e x : List Bool) : Bool :=
  actWrR (entActR e) && decide (decodeNat (actVarR (entActR e)) = decodeNat x)

private def sentinelRaw (M : List Bool) : List Bool :=
  delimit (bitEncode ((0 : ℕ), (0 : ℕ), false)) ++ (delimit M ++ [])

private def posStrictRaw (M C : List Bool) : Bool :=
  C.isEmpty ||
    all2 (fun _ e₁ e₂ => decide (decodeNat (entPosR e₁) < decodeNat (entPosR e₂)))
      [] C (afterFrame C ++ delimit (sentinelRaw M))

private def rankMatchInnerRaw (e₁ e₂ : List Bool) : Bool :=
  decide (decodeNat (entRankR e₁) = decodeNat (entRankR e₂)) ==
    decide (decodeNat (actTxnR (entActR e₁)) = decodeNat (actTxnR (entActR e₂)))

private def rankMatchOuterRaw (C e₁ : List Bool) : Bool :=
  allF rankMatchInnerRaw e₁ C

private def earlierWriteRaw (p q : List Bool) : Bool :=
  decide (decodeNat (entPosR q) < decodeNat (entPosR p)) &&
    writesVarRaw q (actVarR (entActR p))

private def beforeWriteRaw (p q : List Bool) : Bool :=
  !(beforeRaw q p && writesVarRaw q (actVarR (entActR p)))

private def rfNoneRaw (C p : List Bool) : Bool :=
  actWrR (entActR p) || anyF earlierWriteRaw p C || allF beforeWriteRaw p C

-- Context `pq = delimit p ++ q`, element `q'`.
private def betweenOrigRaw (pq q' : List Bool) : Bool :=
  decide (decodeNat (entPosR (afterFrame pq)) < decodeNat (entPosR q')) &&
    decide (decodeNat (entPosR q') < decodeNat (entPosR (firstFrame pq))) &&
    writesVarRaw q' (actVarR (entActR (firstFrame pq)))

-- Context `pq = delimit p ++ q`, element `q'`.
private def notBetweenSerRaw (pq q' : List Bool) : Bool :=
  !(beforeRaw (afterFrame pq) q' && beforeRaw q' (firstFrame pq) &&
    writesVarRaw q' (actVarR (entActR (firstFrame pq))))

-- Context `Cp = delimit C ++ p`, element `q`.
private def rfSomeInnerRaw (Cp q : List Bool) : Bool :=
  !(decide (decodeNat (entPosR q) < decodeNat (entPosR (afterFrame Cp))) &&
      writesVarRaw q (actVarR (entActR (afterFrame Cp)))) ||
    anyF betweenOrigRaw (delimit (afterFrame Cp) ++ q) (firstFrame Cp) ||
    (beforeRaw q (afterFrame Cp) &&
      allF notBetweenSerRaw (delimit (afterFrame Cp) ++ q) (firstFrame Cp))

private def rfSomeOuterRaw (C p : List Bool) : Bool :=
  actWrR (entActR p) || allF rfSomeInnerRaw (delimit C ++ p) C

private def laterWriteRaw (q q' : List Bool) : Bool :=
  decide (decodeNat (entPosR q) < decodeNat (entPosR q')) &&
    writesVarRaw q' (actVarR (entActR q))

private def notAfterWriteRaw (q q' : List Bool) : Bool :=
  !(beforeRaw q q' && writesVarRaw q' (actVarR (entActR q)))

private def fwRaw (C q : List Bool) : Bool :=
  !actWrR (entActR q) || anyF laterWriteRaw q C || allF notAfterWriteRaw q C

private def checkRaw (x w : List Bool) : Bool :=
  allF (fun N a => decide (decodeNat (actTxnR a) < decodeNat N)) (firstFrame x) (afterFrame x) &&
  all2 (fun _ a e => actEqRaw a (entActR e)) [] (afterFrame x) (afterFrame w) &&
  posStrictRaw (firstFrame w) (afterFrame w) &&
  allF (fun M e => decide (decodeNat (entRankR e) < decodeNat M)) (firstFrame w) (afterFrame w) &&
  allF rankMatchOuterRaw (afterFrame w) (afterFrame w) &&
  allF rfNoneRaw (afterFrame w) (afterFrame w) &&
  allF rfSomeOuterRaw (afterFrame w) (afterFrame w) &&
  allF fwRaw (afterFrame w) (afterFrame w)

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MultiversionSerializabilityInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check agrees with the decoded check -/

private theorem decode_action_fields {a_raw : List Bool} {a : ℕ × ℕ × Bool}
    (h : bitDecode a_raw = some a) :
    decodeNat (actTxnR a_raw) = a.1 ∧ decodeNat (actVarR a_raw) = a.2.1 ∧
      actWrR a_raw = a.2.2 := by
  obtain ⟨t, v, w⟩ := a
  obtain ⟨h1, hr⟩ := decode_pair_fields h
  obtain ⟨h2, h3⟩ := decode_pair_fields hr
  refine ⟨Option.some.inj h1, Option.some.inj h2, ?_⟩
  simp [actWrR, bool_eq_of_decode h3]

private theorem decode_entry_fields {e_raw : List Bool} {e : Entry}
    (h : bitDecode e_raw = some e) :
    bitDecode (entActR e_raw) = some e.1 ∧ decodeNat (entPosR e_raw) = e.2.1 ∧
      decodeNat (entRankR e_raw) = e.2.2 := by
  obtain ⟨a, p, r⟩ := e
  obtain ⟨h1, hr⟩ := decode_pair_fields h
  obtain ⟨h2, h3⟩ := decode_pair_fields hr
  exact ⟨h1, Option.some.inj h2, Option.some.inj h3⟩

private theorem beforeRaw_eq {e₁_raw e₂_raw : List Bool} {e₁ e₂ : Entry}
    (h1 : bitDecode e₁_raw = some e₁) (h2 : bitDecode e₂_raw = some e₂) :
    beforeRaw e₁_raw e₂_raw = beforeEntry e₁ e₂ := by
  obtain ⟨-, hp1, hr1⟩ := decode_entry_fields h1
  obtain ⟨-, hp2, hr2⟩ := decode_entry_fields h2
  simp [beforeRaw, beforeEntry, hp1, hr1, hp2, hr2]

private theorem writesVarRaw_eq {e_raw : List Bool} {e : Entry} (he : bitDecode e_raw = some e)
    (x_raw : List Bool) : writesVarRaw e_raw x_raw = writesVar e (decodeNat x_raw) := by
  obtain ⟨ha, -, -⟩ := decode_entry_fields he
  obtain ⟨-, hv, hw⟩ := decode_action_fields ha
  simp [writesVarRaw, writesVar, hv, hw]

private theorem decode_sentinelRaw (M_raw : List Bool) :
    bitDecode (α := Entry) (sentinelRaw M_raw) = some (sentinel (decodeNat M_raw)) := by
  have hmk : ∀ {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
      {x y : List Bool} {a : A} {b : B},
      bitDecode x = some a → bitDecode y = some b → bitDecode (delimit x ++ y) = some (a, b) := by
    intro A B _ _ x y a b hx hy
    change (match undelimit (delimit x ++ y) with
      | none => none
      | some (u, v) => match bitDecode (α := A) u, bitDecode (α := B) v with
        | some a, some b => some (a, b)
        | _, _ => none) = _
    rw [undelimit_delimit]
    simp only [hx, hy]
  exact hmk (bitDecode_bitEncode ((0 : ℕ), (0 : ℕ), false))
    (hmk (show bitDecode (α := ℕ) M_raw = some (decodeNat M_raw) from rfl)
      (show bitDecode (α := ℕ) [] = some 0 from rfl))

private theorem posStrictRaw_eq {M_raw C_raw : List Bool} {M : ℕ} {C : List Entry}
    (hM : bitDecode M_raw = some M) (hC : bitDecode C_raw = some C) :
    posStrictRaw M_raw C_raw = posStrict M C := by
  change (undelimitBlocks C_raw).bind (List.mapM bitDecode) = some C at hC
  obtain ⟨bs, hbs, hmap⟩ := Option.bind_eq_some_iff.mp hC
  have hfa := List.mapM_eq_some_iff_forall₂.mp hmap
  have hCr : C_raw = (bs.map delimit).flatten := blocks_decode_sound hbs
  cases hfa with
  | nil =>
    rw [hCr]
    rfl
  | @cons b0 e0 bs' es' hb0 hfa' =>
    have hCne : C_raw.isEmpty = false := by
      rw [hCr, List.map_cons, List.flatten_cons]
      cases b0 <;> rfl
    have hafter : afterFrame C_raw = (bs'.map delimit).flatten := by
      rw [hCr, List.map_cons, List.flatten_cons, afterFrame_delimit]
    have htail_dec : bitDecode (α := List Entry)
        (afterFrame C_raw ++ delimit (sentinelRaw M_raw)) = some (es' ++ [sentinel M]) := by
      rw [hafter]
      have hflat : (bs'.map delimit).flatten ++ delimit (sentinelRaw M_raw) =
          ((bs' ++ [sentinelRaw M_raw]).map delimit).flatten := by
        simp [List.map_append, List.flatten_append]
      change (undelimitBlocks _).bind (List.mapM bitDecode) = _
      rw [hflat, undelimitBlocks_flatten_delimit]
      change (bs' ++ [sentinelRaw M_raw]).mapM bitDecode = _
      rw [List.mapM_eq_some_iff_forall₂]
      have hsent : bitDecode (α := Entry) (sentinelRaw M_raw) = some (sentinel M) := by
        rw [decode_sentinelRaw, Option.some.inj hM]
      clear hmap hbs hCr hCne hafter hflat hb0 hC
      induction hfa' with
      | nil => exact .cons hsent .nil
      | cons h _ ih => exact .cons h ih
    have hC_dec : bitDecode (α := List Entry) C_raw = some (e0 :: es') := by
      change (undelimitBlocks C_raw).bind (List.mapM bitDecode) = _
      rw [hbs]
      exact List.mapM_eq_some_iff_forall₂.mpr (.cons hb0 hfa')
    simp only [posStrictRaw, posStrict, hCne, List.isEmpty_cons, Bool.false_or, List.tail_cons]
    refine all2_decode (Q := fun a1 a2 => decide (a1.2.1 < a2.2.1)) hC_dec htail_dec
      fun x1 x2 a1 a2 hx1 hx2 => ?_
    obtain ⟨-, hp1, -⟩ := decode_entry_fields hx1
    obtain ⟨-, hp2, -⟩ := decode_entry_fields hx2
    simp [hp1, hp2]

private theorem checkRaw_eq {x w : List Bool} {i : MultiversionSerializabilityInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, S⟩ := i
  obtain ⟨M, C⟩ := c
  obtain ⟨hN, hS⟩ := decode_pair_fields hx
  obtain ⟨hM, hC⟩ := decode_pair_fields hw
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have eM : decodeNat (firstFrame w) = M := Option.some.inj hM
  have h1 : allF (fun N a => decide (decodeNat (actTxnR a) < decodeNat N)) (firstFrame x)
      (afterFrame x) = S.all fun a => decide (a.1 < n) := by
    rw [allF_decode hS]
    intro a_raw a ha
    rw [(decode_action_fields ha).1, en]
  have h2 : all2 (fun _ a e => actEqRaw a (entActR e)) [] (afterFrame x) (afterFrame w) =
      (decide (S.length = C.length) && (S.zip C).all fun z => actEq z.1 z.2.1) := by
    refine all2_decode (Q := fun a e => actEq a e.1) hS hC fun a_raw e_raw a e ha he => ?_
    obtain ⟨ht1, hv1, hw1⟩ := decode_action_fields ha
    obtain ⟨ha2, -, -⟩ := decode_entry_fields he
    obtain ⟨ht2, hv2, hw2⟩ := decode_action_fields ha2
    simp [actEqRaw, actEq, ht1, hv1, hw1, ht2, hv2, hw2]
  have h3 := posStrictRaw_eq hM hC
  have h4 : allF (fun M e => decide (decodeNat (entRankR e) < decodeNat M)) (firstFrame w)
      (afterFrame w) = C.all fun e => decide (e.2.2 < M) := by
    rw [allF_decode hC]
    intro e_raw e he
    rw [(decode_entry_fields he).2.2, eM]
  have h5 : allF rankMatchOuterRaw (afterFrame w) (afterFrame w) =
      C.all fun e₁ => C.all fun e₂ => decide (e₁.2.2 = e₂.2.2) == decide (e₁.1.1 = e₂.1.1) := by
    rw [allF_decode hC]
    intro e₁_raw e₁ he₁
    rw [rankMatchOuterRaw, allF_decode hC]
    intro e₂_raw e₂ he₂
    obtain ⟨ha1, -, hr1⟩ := decode_entry_fields he₁
    obtain ⟨ha2, -, hr2⟩ := decode_entry_fields he₂
    rw [rankMatchInnerRaw, hr1, hr2, (decode_action_fields ha1).1, (decode_action_fields ha2).1]
  have h6 : allF rfNoneRaw (afterFrame w) (afterFrame w) =
      C.all fun p => p.1.2.2 ||
        C.any (fun q => decide (q.2.1 < p.2.1) && writesVar q p.1.2.1) ||
        C.all (fun q => !(beforeEntry q p && writesVar q p.1.2.1)) := by
    rw [allF_decode hC]
    intro p_raw p hp
    obtain ⟨hap, hpp, -⟩ := decode_entry_fields hp
    obtain ⟨-, hvp, hwp⟩ := decode_action_fields hap
    rw [rfNoneRaw, hwp, anyF_decode hC, allF_decode hC]
    · intro q_raw q hq
      rw [beforeWriteRaw, beforeRaw_eq hq hp, writesVarRaw_eq hq, hvp]
    · intro q_raw q hq
      rw [earlierWriteRaw, (decode_entry_fields hq).2.1, hpp, writesVarRaw_eq hq, hvp]
  have h7 : allF rfSomeOuterRaw (afterFrame w) (afterFrame w) =
      C.all fun p => p.1.2.2 ||
        C.all fun q => !(decide (q.2.1 < p.2.1) && writesVar q p.1.2.1) ||
          C.any (fun q' => decide (q.2.1 < q'.2.1) && decide (q'.2.1 < p.2.1) &&
            writesVar q' p.1.2.1) ||
          (beforeEntry q p &&
            C.all fun q' => !(beforeEntry q q' && beforeEntry q' p && writesVar q' p.1.2.1)) := by
    rw [allF_decode hC]
    intro p_raw p hp
    obtain ⟨hap, hpp, -⟩ := decode_entry_fields hp
    obtain ⟨-, hvp, hwp⟩ := decode_action_fields hap
    rw [rfSomeOuterRaw, hwp, allF_decode hC]
    intro q_raw q hq
    obtain ⟨-, hpq, -⟩ := decode_entry_fields hq
    simp only [rfSomeInnerRaw, firstFrame_delimit, afterFrame_delimit]
    rw [hpq, hpp, writesVarRaw_eq hq, hvp, beforeRaw_eq hq hp, anyF_decode hC, allF_decode hC]
    · intro r_raw r hr
      simp only [notBetweenSerRaw, firstFrame_delimit, afterFrame_delimit]
      rw [beforeRaw_eq hq hr, beforeRaw_eq hr hp, writesVarRaw_eq hr, hvp]
    · intro r_raw r hr
      simp only [betweenOrigRaw, firstFrame_delimit, afterFrame_delimit]
      rw [hpq, (decode_entry_fields hr).2.1, hpp, writesVarRaw_eq hr, hvp]
  have h8 : allF fwRaw (afterFrame w) (afterFrame w) =
      C.all fun q => !q.1.2.2 ||
        C.any (fun q' => decide (q.2.1 < q'.2.1) && writesVar q' q.1.2.1) ||
        C.all (fun q' => !(beforeEntry q q' && writesVar q' q.1.2.1)) := by
    rw [allF_decode hC]
    intro q_raw q hq
    obtain ⟨haq, hpq, -⟩ := decode_entry_fields hq
    obtain ⟨-, hvq, hwq⟩ := decode_action_fields haq
    rw [fwRaw, hwq, anyF_decode hC, allF_decode hC]
    · intro r_raw r hr
      rw [notAfterWriteRaw, beforeRaw_eq hq hr, writesVarRaw_eq hr, hvq]
    · intro r_raw r hr
      rw [laterWriteRaw, hpq, (decode_entry_fields hr).2.1, writesVarRaw_eq hr, hvq]
  rw [checkRaw, check, h1, h2, h3, h4, h5, h6, h7, h8]

/-! ### The raw verifier is polynomial-time -/

private theorem polyActTxnR : IsPolyTime actTxnR := polyFirstFrame
private theorem polyActVarR : IsPolyTime actVarR := polyAfterFrame.comp polyFirstFrame
private theorem polyActWrR : IsPolyTime actWrR := polyHead (polyAfterFrame.comp polyAfterFrame)
private theorem polyEntActR : IsPolyTime entActR := polyFirstFrame
private theorem polyEntPosR : IsPolyTime entPosR := polyAfterFrame.comp polyFirstFrame
private theorem polyEntRankR : IsPolyTime entRankR := polyAfterFrame.comp polyAfterFrame

private theorem polyBeforeRaw {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun s => beforeRaw (f s) (g s) :=
  combine Bool.or (polyNatLt (hf.comp polyEntRankR) (hg.comp polyEntRankR))
    (combine Bool.and (polyNatEq (hf.comp polyEntRankR) (hg.comp polyEntRankR))
      (polyNatLt (hf.comp polyEntPosR) (hg.comp polyEntPosR)))

private theorem polyWritesVarRaw {fe fx : List Bool → List Bool} (he : IsPolyTime fe)
    (hx : IsPolyTime fx) : IsPolyTime fun s => writesVarRaw (fe s) (fx s) :=
  combine Bool.and ((he.comp polyEntActR).comp polyActWrR)
    (polyNatEq ((he.comp polyEntActR).comp polyActVarR) hx)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  let N (s : List Bool) := firstFrame (X s)
  let S (s : List Bool) := afterFrame (X s)
  let M (s : List Bool) := firstFrame (W s)
  let C (s : List Bool) := afterFrame (W s)
  have hN : IsPolyTime N := hX.comp hF
  have hS : IsPolyTime S := hX.comp hA
  have hM : IsPolyTime M := hW.comp hF
  have hC : IsPolyTime C := hW.comp hA
  have h1 : IsPolyTime fun s =>
      allF (fun n a => decide (decodeNat (actTxnR a) < decodeNat n)) (N s) (S s) :=
    polyAllF (polyNatLt (hA.comp polyActTxnR) hF) hN hS
  have h2 : IsPolyTime fun s =>
      all2 (fun _ a e => actEqRaw a (entActR e)) [] (S s) (C s) := by
    have ha := hA.comp hF
    have he := (hA.comp hA).comp polyEntActR
    have hEq : IsPolyTime fun s => actEqRaw (firstFrame (afterFrame s))
        (entActR (afterFrame (afterFrame s))) :=
      combine Bool.and (combine Bool.and
        (polyNatEq (ha.comp polyActTxnR) (he.comp polyActTxnR))
        (polyNatEq (ha.comp polyActVarR) (he.comp polyActVarR)))
        (combine (fun u v => u == v) (ha.comp polyActWrR) (he.comp polyActWrR))
    exact polyAll2 hEq (polyConst []) hS hC
  have h3 : IsPolyTime fun s => posStrictRaw (M s) (C s) := by
    have hSent : IsPolyTime fun s => sentinelRaw (M s) :=
      polyPack (polyConst (bitEncode ((0 : ℕ), (0 : ℕ), false))) (polyPack hM (polyConst []))
    have hLt : IsPolyTime fun s => decide (decodeNat (entPosR (firstFrame (afterFrame s))) <
        decodeNat (entPosR (afterFrame (afterFrame s)))) :=
      polyNatLt ((hA.comp hF).comp polyEntPosR) ((hA.comp hA).comp polyEntPosR)
    exact combine Bool.or (hC.comp polyIsEmpty)
      (polyAll2 hLt (polyConst []) hC (polyAppend (hC.comp hA) (hSent.comp polyDelimit)))
  have h4 : IsPolyTime fun s =>
      allF (fun m e => decide (decodeNat (entRankR e) < decodeNat m)) (M s) (C s) :=
    polyAllF (polyNatLt (hA.comp polyEntRankR) hF) hM hC
  have h5 : IsPolyTime fun s => allF rankMatchOuterRaw (C s) (C s) := by
    have hIn : IsPolyTime fun s => rankMatchInnerRaw (firstFrame s) (afterFrame s) :=
      combine (fun u v => u == v)
        (polyNatEq (hF.comp polyEntRankR) (hA.comp polyEntRankR))
        (polyNatEq ((hF.comp polyEntActR).comp polyActTxnR)
          ((hA.comp polyEntActR).comp polyActTxnR))
    have hOut : IsPolyTime fun s => rankMatchOuterRaw (firstFrame s) (afterFrame s) :=
      polyAllF hIn hA hF
    exact polyAllF hOut hC hC
  have h6 : IsPolyTime fun s => allF rfNoneRaw (C s) (C s) := by
    have hEar : IsPolyTime fun s => earlierWriteRaw (firstFrame s) (afterFrame s) :=
      combine Bool.and (polyNatLt (hA.comp polyEntPosR) (hF.comp polyEntPosR))
        (polyWritesVarRaw hA ((hF.comp polyEntActR).comp polyActVarR))
    have hBef : IsPolyTime fun s => beforeWriteRaw (firstFrame s) (afterFrame s) :=
      polyNotB (combine Bool.and (polyBeforeRaw hA hF)
        (polyWritesVarRaw hA ((hF.comp polyEntActR).comp polyActVarR)))
    have hOut : IsPolyTime fun s => rfNoneRaw (firstFrame s) (afterFrame s) :=
      combine Bool.or (combine Bool.or ((hA.comp polyEntActR).comp polyActWrR)
        (polyAnyF hEar hA hF)) (polyAllF hBef hA hF)
    exact polyAllF hOut hC hC
  have h7 : IsPolyTime fun s => allF rfSomeOuterRaw (C s) (C s) := by
    have hBetO : IsPolyTime fun s => betweenOrigRaw (firstFrame s) (afterFrame s) :=
      combine Bool.and (combine Bool.and
        (polyNatLt ((hF.comp hA).comp polyEntPosR) (hA.comp polyEntPosR))
        (polyNatLt (hA.comp polyEntPosR) ((hF.comp hF).comp polyEntPosR)))
        (polyWritesVarRaw hA (((hF.comp hF).comp polyEntActR).comp polyActVarR))
    have hNotBet : IsPolyTime fun s => notBetweenSerRaw (firstFrame s) (afterFrame s) :=
      polyNotB (combine Bool.and (combine Bool.and
        (polyBeforeRaw (hF.comp hA) hA) (polyBeforeRaw hA (hF.comp hF)))
        (polyWritesVarRaw hA (((hF.comp hF).comp polyEntActR).comp polyActVarR)))
    have hIn : IsPolyTime fun s => rfSomeInnerRaw (firstFrame s) (afterFrame s) :=
      combine Bool.or (combine Bool.or
        (polyNotB (combine Bool.and
          (polyNatLt (hA.comp polyEntPosR) ((hF.comp hA).comp polyEntPosR))
          (polyWritesVarRaw hA (((hF.comp hA).comp polyEntActR).comp polyActVarR))))
        (polyAnyF hBetO (polyPack (hF.comp hA) hA) (hF.comp hF)))
        (combine Bool.and (polyBeforeRaw hA (hF.comp hA))
          (polyAllF hNotBet (polyPack (hF.comp hA) hA) (hF.comp hF)))
    have hOut : IsPolyTime fun s => rfSomeOuterRaw (firstFrame s) (afterFrame s) :=
      combine Bool.or ((hA.comp polyEntActR).comp polyActWrR)
        (polyAllF hIn (polyPack hF hA) hF)
    exact polyAllF hOut hC hC
  have h8 : IsPolyTime fun s => allF fwRaw (C s) (C s) := by
    have hLat : IsPolyTime fun s => laterWriteRaw (firstFrame s) (afterFrame s) :=
      combine Bool.and (polyNatLt (hF.comp polyEntPosR) (hA.comp polyEntPosR))
        (polyWritesVarRaw hA ((hF.comp polyEntActR).comp polyActVarR))
    have hNotAft : IsPolyTime fun s => notAfterWriteRaw (firstFrame s) (afterFrame s) :=
      polyNotB (combine Bool.and (polyBeforeRaw hF hA)
        (polyWritesVarRaw hA ((hF.comp polyEntActR).comp polyActVarR)))
    have hOut : IsPolyTime fun s => fwRaw (firstFrame s) (afterFrame s) :=
      combine Bool.or (combine Bool.or (polyNotB ((hA.comp polyEntActR).comp polyActWrR))
        (polyAnyF hLat hA hF)) (polyAllF hNotAft hA hF)
    exact polyAllF hOut hC hC
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and h1 h2) h3) h4) h5) h6) h7) h8

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hact : PolyDecodable (ℕ × ℕ × Bool) :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_bool)
  have hinst : PolyDecodable MultiversionSerializabilityInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list hact)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod hact (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Membership in NP -/

/-- **VIEW SERIALIZABILITY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem viewSerializability_mem_NP :
    viewSerializabilityDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 15 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MultiversionSerializabilityInstance) x with
  | none => simp [viewSerializabilityDec, verify, hx]
  | some i =>
    simp only [viewSerializabilityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hfeas⟩
      obtain ⟨C, hcheck, hClen, hC⟩ := check_complete hwf hfeas
      refine ⟨bitEncode ((i.2.length, C) : Certificate), ?_, ?_⟩
      · simpa using length_certificate_le hx hClen hC
      · simpa [verify, hx, checkRaw_eq hx (bitDecode_bitEncode _)] using hcheck
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, checkRaw_eq hx hw, Option.isSome_some, Bool.true_and] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ViewSerializability
