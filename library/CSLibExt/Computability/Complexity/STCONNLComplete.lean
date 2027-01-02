/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.NLToFOTC
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Cslib.Foundations.Data.List.IsChainFromTo
import Mathlib.Data.List.Nodup
import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.FOTCToNL
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import MathlibExt.Computability.TuringMachine.Recursive.BitsVal
import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.LogSpaceSim
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Concatenate
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Directed reachability is NL-complete

Directed reachability on the encoded edge list is in `NL`, and every decision problem in `NL`
reduces to it under `LogSpaceRed`.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
  (2009, Chapter 4)][arora2009complexity] (not read; unverified)
* [C. H. Papadimitriou, *Computational Complexity*
  (1994, Theorem 7.3)][papadimitriou1994complexity] (not read; unverified)
* [S. A. Cook, *A hierarchy for nondeterministic time complexity*
  (1973)][cook1973hierarchy] (not read; unverified)
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.STCONNLComplete

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

open Classical in
/-- **Directed $s$-$t$ connectivity.** The decision problem of directed $s$-$t$ connectivity
accepts a bitstring $x$ exactly when decoding $x$ with the canonical bitstring encoding of
tuples $(n, E, s, t)$, where $n$, $s$ and $t$ are natural numbers and $E$ is a list of pairs of
natural numbers, succeeds and gives a tuple such that $s < n$, $t < n$, and there are pairwise
distinct natural numbers $v_0, \dots, v_k$, all less than $n$, with $v_0 = s$, $v_k = t$ and
$(v_j, v_{j+1}) \in E$ for every $j < k$. Bitstrings that do not decode are rejected. -/
noncomputable def stconDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x with
  | some i => decide (i.2.2.1 < i.1 ∧ i.2.2.2 < i.1 ∧
      ∃ path : List ℕ, path.Nodup ∧
      path.getD 0 0 = i.2.2.1 ∧
      path.getD (path.length - 1) 0 = i.2.2.2 ∧
      (∀ v ∈ path, v < i.1) ∧
      ∀ j, j + 1 < path.length →
        (path.getD j 0, path.getD (j + 1) 0) ∈ i.2.1)
  | none => false

open Relation

private theorem simpleChain {α : Type*} {r : α → α → Prop} {s t : α}
    (h : ReflTransGen r s t) :
    ∃ l : List α,
      (s :: l).Nodup ∧ (s :: l).IsChain r ∧ (s :: l).getLast (by simp) = t := by
  obtain ⟨l, hc, ht⟩ := List.exists_isChain_cons_of_relationReflTransGen h
  have path : (s :: l).IsChainFromTo r s t := ⟨hc, List.cons_ne_nil _ _, rfl, ht⟩
  obtain ⟨p, hp, hn⟩ := path.exists_nodup
  obtain ⟨u, tail, rfl⟩ := List.exists_cons_of_ne_nil hp.ne_nil
  obtain rfl : u = s := hp.head_eq
  exact ⟨tail, hn, hp.isChain, hp.getLast_eq⟩

open MetaMathlibExt.BitstringEncoding

private abbrev BEdge (n : ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) :=
  (a, b) ∈ E ∧ a < n ∧ b < n

private theorem decoded_iff {x : List Bool} {n s t : ℕ} {E : List (ℕ × ℕ)}
    (hd : bitDecode x = some (n, E, s, t)) :
    stconDec x = true ↔ s < n ∧ t < n ∧ ReflTransGen (BEdge n E) s t := by
  classical
  simp only [stconDec, hd, decide_eq_true_eq, and_congr_right_iff]
  intro hs ht
  constructor
  · rintro ⟨p, _, h0, hlast, hbound, hedge⟩
    by_cases he : p = []
    · subst p
      have h : s = t := h0.symm.trans hlast
      exact h ▸ ReflTransGen.refl
    have hlen : 0 < p.length := List.length_pos_iff.mpr he
    have hc : p.IsChain (BEdge n E) :=
      List.isChain_iff_getElem.mpr fun j hj => by
        exact
          ⟨by
            simpa only [List.getD_eq_getElem p 0 (n := j) (by omega),
              List.getD_eq_getElem p 0 hj] using
              hedge j hj,
            hbound _ (List.getElem_mem (by omega : j < p.length)),
            hbound _ (List.getElem_mem hj)⟩
    have hh := List.relationReflTransGen_of_exists_isChain p hc he
    rwa [List.head_eq_getElem, List.getLast_eq_getElem, ← List.getD_eq_getElem p 0 hlen,
      ← List.getD_eq_getElem p 0 (n := p.length - 1) (by omega), h0, hlast] at hh
  · intro hr
    obtain ⟨l, hnd, hc, ht'⟩ := simpleChain hr
    refine ⟨s :: l, hnd, rfl, ?_, ?_, ?_⟩
    · rw [List.getD_eq_getElem (s :: l) 0 (n := (s :: l).length - 1) (by simp),
        ← List.getLast_eq_getElem (List.cons_ne_nil s l)]
      exact ht'
    · exact hc.induction (· < n) _ (fun _ _ h _ => h.2.2) (fun _ => hs)
    · intro j hj
      rw [List.getD_eq_getElem (s :: l) 0 (n := j) (by omega),
        List.getD_eq_getElem (s :: l) 0 hj]
      exact (List.isChain_iff_getElem.mp hc j hj).1

private noncomputable def edges {α : Type} {n : ℕ} (e : α ≃ Fin n) (r : α → α → Prop) :
    List (ℕ × ℕ) := by
  classical
    exact
    (List.finRange n).flatMap fun i =>
      ((List.finRange n).filter (fun j => decide (r (e.symm i) (e.symm j)))).map
        fun j => (i.val, j.val)

private theorem mem_edges {α : Type} {n : ℕ} (e : α ≃ Fin n) (r : α → α → Prop)
    (u v : ℕ) : (u, v) ∈ edges e r ↔ ∃ a b, (e a).val = u ∧ (e b).val = v ∧ r a b := by
  classical
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, j, hr, hi, hj⟩
    exact ⟨e.symm i, e.symm j, by simpa using hi, by simpa using hj, hr⟩
  · rintro ⟨a, b, rfl, rfl, hr⟩
    exact ⟨e a, e b, by simpa using hr, rfl, rfl⟩

private theorem reach_edges {α : Type} {n : ℕ} (e : α ≃ Fin n) (r : α → α → Prop)
    (a b : α) :
    ReflTransGen (BEdge n (edges e r)) (e a).val (e b).val ↔ ReflTransGen r a b := by
  constructor
  · intro h
    have liftBack (v : ℕ) (hr : ReflTransGen (BEdge n (edges e r)) (e a).val v) :
      ∃ z, (e z).val = v ∧ ReflTransGen r a z := by
      induction hr with
      | refl => exact ⟨a, rfl, .refl⟩
      | tail _ hst ih =>
        obtain ⟨z, hz, hp⟩ := ih
        obtain ⟨x, y, hx, hy, hxy⟩ := (mem_edges e r _ _).mp hst.1
        obtain rfl : x = z := e.injective (Fin.ext (hx.trans hz.symm))
        exact ⟨y, hy, hp.tail hxy⟩
    obtain ⟨z, hz, hp⟩ := liftBack _ h
    exact e.injective (Fin.ext hz) ▸ hp
  · intro h
    induction h with
    | refl => exact .refl
    | @tail u v _ huv ih =>
      exact
        ih.tail ⟨(mem_edges e r _ _).mpr ⟨u, v, rfl, rfl, huv⟩, (e u).isLt, (e v).isLt⟩

private def sinkStep {α : Type} (r : α → α → Prop) (accept : α → Prop) :
    Option α → Option α → Prop
  | some a, some b => r a b
  | some a, none => accept a
  | none, _ => False

private theorem reach_sink {α : Type} (r : α → α → Prop) (accept : α → Prop) (a : α) :
    ReflTransGen (sinkStep r accept) (some a) none ↔
      ∃ b, ReflTransGen r a b ∧ accept b := by
  constructor
  · intro h
    have inv (z : Option α) (hz : ReflTransGen (sinkStep r accept) (some a) z) :
      z.elim (∃ b, ReflTransGen r a b ∧ accept b) (ReflTransGen r a) := by
      induction hz with
      | refl => exact ReflTransGen.refl
      | @tail u v _ hstep ih =>
        cases u with
        | none => exact False.elim hstep
        | some u =>
          cases v with
          | none => exact ⟨u, ih, hstep⟩
          | some v => exact ReflTransGen.tail ih hstep
    exact inv _ h
  · rintro ⟨b, h, hb⟩
    have lift : ReflTransGen (sinkStep r accept) (some a) (some b) := by
      clear hb
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail hstep
    exact lift.tail hb

open Cslib.Complexity.FOTC.Internal
open _root_.Turing

private def digitPair {α β : Type} {m n : ℕ} (ea : α ≃ Fin m) (eb : β ≃ Fin n) :
    α × β ≃ Fin (m * n) :=
  (ea.prodCongr eb).trans finProdFinEquiv

private def digitVec {α : Type} {m : ℕ} (k : ℕ) (ea : α ≃ Fin m) :
    (Fin k → α) ≃ Fin (m ^ k) :=
  (Equiv.piCongrRight fun _ => ea).trans finFunctionFinEquiv

private def withLast {α : Type} {m : ℕ} (ea : α ≃ Fin m) : Option α ≃ Fin (m + 1) :=
  ea.optionCongr.trans finSuccEquivLast.symm

private abbrev vertexCount (q k m s : ℕ) :=
  (q + 1) * (3 * ((m + 2) * ((2 * s + 1) ^ k * (3 ^ (2 * s + 1)) ^ k))) + 1

private def coreId {Q : Type} {q : ℕ} (eq : Q ≃ Fin q) (k m s : ℕ) :
    WinCfg k Q m s ≃
      Fin ((q + 1) * (3 * ((m + 2) * ((2 * s + 1) ^ k * (3 ^ (2 * s + 1)) ^ k)))) :=
  (show WinCfg k Q m s ≃ _ from
        ⟨fun c => (c.state, c.out, c.inputPos, c.workPos, c.workTape), fun p =>
          ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩, fun _ => rfl, fun _ =>
          rfl⟩).trans
    (digitPair (withLast eq)
      (digitPair (withLast finTwoEquiv.symm)
        (digitPair (Equiv.refl _)
          (digitPair (digitVec k (Equiv.refl _))
            (digitVec k (digitVec (2 * s + 1) (withLast finTwoEquiv.symm)))))))

private def winId {Q : Type} {q : ℕ} (eq : Q ≃ Fin q) (k m s : ℕ) :
    Option (WinCfg k Q m s) ≃ Fin (vertexCount q k m s) :=
  withLast (coreId eq k m s)

private noncomputable def configWord {k q : ℕ} {Q : Type} (eq : Q ≃ Fin q)
    (M : MultiTapeNTM k Bool Q) (s : ℕ → ℕ) (x : List Bool) : List Bool :=
  let S := s x.length
  let e := winId eq k x.length S
  bitEncode
    (vertexCount q k x.length S, edges e (sinkStep (WinStep M x S) winAccepts),
      (e (some (winInit M x.length S))).val, (e none).val)

private theorem configWord_correct {k q : ℕ} {Q : Type} (eq : Q ≃ Fin q)
    (M : MultiTapeNTM k Bool Q) (s : ℕ → ℕ) (x : List Bool)
    (hspace : ∀ p : M.ComputationPath x, p.space ≤ s x.length) :
    stconDec (configWord eq M s x) = true ↔
      ∃ p : M.ComputationPath x, p.last.Halted ∧ p.last.output = [true] := by
  unfold configWord
  rw [decoded_iff (bitDecode_bitEncode _), and_iff_right (Fin.isLt _),
    and_iff_right (Fin.isLt _), reach_edges, reach_sink,
    accepts_iff_winReach M x _ hspace]

private theorem vertexCount_size (q k m s : ℕ) :
    (vertexCount q k m s).size ≤ q + Nat.log 2 (m + 1) + 3 * (2 * s + 1) * k + 6 := by
  let w := 2 * s + 1
  let l := Nat.log 2 (m + 1)
  have hm : m + 2 ≤ 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by decide) (m + 1)
  have hq : q + 1 ≤ 2 ^ (q + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hw : w ^ k ≤ 2 ^ (w * k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
  have h3 : (3 ^ w) ^ k ≤ 2 ^ (2 * w * k) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) _) _
  have h :=
    Nat.mul_le_mul hq
      (Nat.mul_le_mul (show 3 ≤ 2 ^ 2 by decide)
        (Nat.mul_le_mul hm (Nat.mul_le_mul hw h3)))
  simp only [← pow_add] at h
  let B := (q + 1) + (2 + (l + 1 + (w * k + 2 * w * k)))
  change (q + 1) * (3 * ((m + 2) * (w ^ k * (3 ^ w) ^ k))) ≤ 2 ^ B at h
  have hcount : vertexCount q k m s ≤ 2 ^ (B + 1) := by
    unfold vertexCount; change _ * (_ * (_ * (w ^ k * (3 ^ w) ^ k))) + 1 ≤ _
    rw [pow_succ 2 B]
    exact (Nat.add_le_add_right h 1).trans (by have := Nat.two_pow_pos B; omega)
  apply (Nat.size_le_size hcount).trans
  rw [Nat.size_pow]; dsimp [B, w, l]; exact le_of_eq (by ring)

private theorem vertexCount_log (q k a b : ℕ) :
    ∃ c : ℕ,
      ∀ m,
        (vertexCount q k m (a * Nat.log 2 (m + 1) + b)).size ≤
          c * Nat.log 2 (m + 1) + c := by
  let A := 1 + 6 * k * a
  let B := q + 3 * (2 * b + 1) * k + 6
  refine ⟨A + B, fun m => (vertexCount_size q k m _).trans ?_⟩
  calc
    _ = A * Nat.log 2 (m + 1) + B := by dsimp [A, B]; ring
    _ ≤ (A + B) * Nat.log 2 (m + 1) + (A + B) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        (Nat.le_add_left _ _)

private theorem configWord_spec {L : DecisionProblem} (hL : L ∈ NL) :
    ∃ q k a b : ℕ,
      ∃ (Q : Type) (e : Q ≃ Fin q) (M : MultiTapeNTM k Bool Q),
        ∀ x,
          L x = true ↔
            stconDec (configWord e M (fun m => a * Nat.log 2 (m + 1) + b) x) = true := by
  obtain ⟨c, c₁, c₂, k, Q, hQ, M, hspace, hacc⟩ := hL
  let stateEnum : Fintype Q := Fintype.ofFinite Q
  refine ⟨_, k, c₁ * c, c₁ * c + c₂, Q, Fintype.equivFin Q, M, fun x => ?_⟩
  rw [configWord_correct]
  · exact hacc x
  · intro p
    simpa only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using hspace x p

private def occurrence (s : ℕ) (E : List (ℕ × ℕ)) : Option (Fin E.length) → ℕ
  | none => s
  | some i => E[i].2

private def occurrenceStep (n s : ℕ) (E : List (ℕ × ℕ)) (i j : Option (Fin E.length)) :
    Prop :=
  ∃ h : Fin E.length, j = some h ∧ E[h].1 = occurrence s E i ∧ E[h].1 < n ∧ E[h].2 < n

private theorem occurrences_iff (n s t : ℕ) (E : List (ℕ × ℕ)) :
    ReflTransGen (BEdge n E) s t ↔
      ∃ i, ReflTransGen (occurrenceStep n s E) none i ∧ occurrence s E i = t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨none, .refl, rfl⟩
    | @tail u v _ hstep ih =>
      obtain ⟨i, hr, hi⟩ := ih
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hstep.1
      have he : E[j] = (u, v) := hj
      refine ⟨some j, hr.tail ⟨j, rfl, ?_, ?_, ?_⟩, ?_⟩
      · rw [he, hi]
      · simpa only [he] using hstep.2.1
      · simpa only [he] using hstep.2.2
      · simp only [occurrence, he]
  · rintro ⟨i, hr, rfl⟩
    apply ReflTransGen.lift (occurrence s E) _ none i hr
    rintro j _ ⟨a, rfl, h, h1, h2⟩
    change BEdge n E (occurrence s E j) E[a].2
    rw [← h]
    exact ⟨List.getElem_mem _, h1, h2⟩

-- A simple path needs no more hops than there are edge occurrences in the input.
private theorem bounded_occurrences {x : List Bool} {n s t : ℕ} {E : List (ℕ × ℕ)}
    (hd : bitDecode x = some (n, E, s, t)) :
    stconDec x = true ↔
      s < n ∧
        t < n ∧
          ∃ l : List (Option (Fin E.length)),
            l.length ≤ x.length ∧
              (none :: l).IsChain (occurrenceStep n s E) ∧
                occurrence s E ((none :: l).getLast (by simp)) = t := by
  rw [decoded_iff hd, occurrences_iff]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · rintro ⟨i, hr, ht⟩
    obtain ⟨l, hnd, hc, he⟩ := simpleChain hr
    have hlen : l.length ≤ E.length := by simpa using hnd.length_le_card
    exact
      ⟨l,
        hlen.trans
          (Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hd),
        hc, he ▸ ht⟩
  · rintro ⟨l, _, hc, ht⟩
    exact ⟨_, List.relationReflTransGen_of_exists_isChain_cons l hc rfl, ht⟩

private def edgeChunk (u v : ℕ) : List Bool :=
  (delimit (bitEncode (u, v))).flatMap fun b => [true, b]

private theorem framed_edges (E : List (ℕ × ℕ)) :
    delimit (bitEncode E) = (E.flatMap fun e => edgeChunk e.1 e.2) ++ [false] := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change delimit (delimit (bitEncode e) ++ bitEncode E) = _
    rw [Cslib.Complexity.PolynomialEncoding.FrameMap.delimit_append, ih]
    simp only [List.flatMap_cons, List.append_assoc, edgeChunk]

private def emitRows {m : ℕ} (adj : Fin m → Fin m → Bool) : List Bool :=
  (List.finRange m).flatMap fun i =>
    (List.finRange m).flatMap fun j => if adj i j then edgeChunk i j else []

private theorem edgeChunks_eq_rows {α : Type} {m : ℕ} (e : α ≃ Fin m) (r : α → α → Prop)
    (adj : Fin m → Fin m → Bool)
    (ha : ∀ i j, adj i j = true ↔ r (e.symm i) (e.symm j)) :
    (edges e r).flatMap (fun p => edgeChunk p.1 p.2) = emitRows adj := by
  classical
  unfold edges emitRows
  rw [List.flatMap_assoc]
  congr 1
  funext i
  simp only [List.flatMap_map]
  induction (List.finRange m) with
  | nil => rfl
  | cons j js ih =>
    by_cases h : r (e.symm i) (e.symm j)
    · simp [h, (ha i j).mpr h, ih]
    · have hn : adj i j = false := Bool.eq_false_iff.mpr fun h' => h ((ha i j).mp h')
      simp [h, hn, ih]

private abbrev Entry (k : ℕ) (Q : Type) :=
  Q × Option Bool × (Fin k → Option Bool) × Action k Bool Q

private noncomputable def transitions {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeNTM k Bool Q) : List (Entry k Q) := by
  classical
  let actionEnum := actionFintype k Q
  exact
    (Finset.univ.filter (fun p : Entry k Q => M.Tr p.1 p.2.1 p.2.2.1 p.2.2.2)).toList

private def matchStep {k S : ℕ} {Q : Type} [DecidableEq Q] (x : List Bool)
    (u v : WinCfg k Q x.length S) (p : Entry k Q) : Bool :=
  let a := p.2.2.2
  decide
    (u.state = some p.1 ∧
      inputTapeAt x u.inputPos.val = p.2.1 ∧
        (fun i => u.workTape i (u.workPos i)) = p.2.2.1 ∧
          v.state = a.state ∧
            v.out = emitOut u.out a.output ∧
              v.inputPos = moveInputPos u.inputPos a.inputTape ∧
                (∀ i,
                    ((v.workPos i).val : ℤ) =
                      ((u.workPos i).val : ℤ) + (a.workTapes i).2.cast) ∧
                  ∀ i j,
                    v.workTape i j =
                      if j = u.workPos i then (a.workTapes i).1.getD (u.workTape i j)
                      else u.workTape i j)

private theorem table_step {k S : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeNTM k Bool Q) (x : List Bool) (u v : WinCfg k Q x.length S) :
    (transitions M).any (matchStep x u v) = true ↔ WinStep M x S u v := by
  classical
  simp only [transitions, List.any_eq_true, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, matchStep, decide_eq_true_eq, WinStep]
  constructor
  · rintro ⟨⟨q, h, w, a⟩, hTr, hq, hi, hw, ha⟩
    exact ⟨q, hq, a, hi ▸ hw ▸ hTr, ha⟩
  · rintro ⟨q, hq, a, hTr, ha⟩
    exact ⟨⟨q, _, _, a⟩, hTr, hq, rfl, rfl, ha⟩

private def localAdj {k S : ℕ} {Q : Type} [DecidableEq Q] (T : List (Entry k Q))
    (x : List Bool) :
    Option (WinCfg k Q x.length S) → Option (WinCfg k Q x.length S) → Bool
  | none, _ => false
  | some u, none => decide (u.state = none ∧ u.out = some true)
  | some u, some v => T.any (matchStep x u v)

private def outputWord {k q : ℕ} {Q : Type} [DecidableEq Q] (e : Q ≃ Fin q)
    (T : List (Entry k Q)) (M : MultiTapeNTM k Bool Q) (s : ℕ → ℕ) (x : List Bool) :
    List Bool :=
  let S := s x.length
  let id := winId e k x.length S
  let src := (id (some (winInit M x.length S))).val
  let dst := (id none).val
  delimit (bitEncode (vertexCount q k x.length S)) ++
      emitRows (fun i j => localAdj T x (id.symm i) (id.symm j)) ++
    false :: (delimit (bitEncode src) ++ bitEncode dst)

private theorem outputWord_eq {k q : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (e : Q ≃ Fin q) (M : MultiTapeNTM k Bool Q) (s : ℕ → ℕ) (x : List Bool) :
    configWord e M s x = outputWord e (transitions M) M s x := by
  let S := s x.length
  let id := winId e k x.length S
  let r := sinkStep (WinStep M x S) winAccepts
  let a := localAdj (S := S) (transitions M) x
  have h (u v : Option (WinCfg k Q x.length S)) : a u v = true ↔ r u v := by
    cases u with
    | none => cases v <;> simp [a, r, localAdj, sinkStep]
    | some u =>
      cases v with
      | none => simp [a, r, localAdj, sinkStep, winAccepts]
      | some v => exact table_step M x u v
  change delimit _ ++ (delimit (bitEncode (edges id r)) ++ _) = _
  rw [framed_edges,
    edgeChunks_eq_rows id r (fun i j => a (id.symm i) (id.symm j)) (fun i j => h _ _)]
  simp only [outputWord, id, a, S, List.append_assoc, List.cons_append, List.nil_append]
  rfl

open Cslib.Complexity.FOTC.Internal _root_.Turing

-- Finite pointer programs for navigating the input without storing vertex labels.

private abbrev Word (x : List Bool) :=
  Fin (2 ^ x.length.size)

private def evalInst {R : ℕ} {L : Type} {x : List Bool} (i : RegInst R L)
    (p : Fin (x.length + 2)) (r : Fin R → Word x) (choice : Word x) :
    Option (RegCfg R L x) :=
  match i with
  | .accept | .reject => none
  | .zero j k => some ⟨k, p, Function.update r j ⟨0, Nat.two_pow_pos _⟩⟩
  | .inc j ok ov =>
    if h : (r j).val + 1 < 2 ^ x.length.size then
      some ⟨ok, p, Function.update r j ⟨_, h⟩⟩
    else some ⟨ov, p, Function.update r j ⟨0, Nat.two_pow_pos _⟩⟩
  | .copy a b k => some ⟨k, p, Function.update r b (r a)⟩
  | .eq a b y n => some ⟨if r a = r b then y else n, p, r⟩
  | .lt a b y n => some ⟨if r a < r b then y else n, p, r⟩
  | .guess j k => some ⟨k, p, Function.update r j choice⟩
  | .inMoveLeft k => some ⟨k, moveInputPos p .neg, r⟩
  | .inMoveRight k => some ⟨k, moveInputPos p .pos, r⟩
  | .inBranch nn nf nt =>
    some ⟨(inputTapeAt x p.val).elim nn (fun b => if b then nt else nf), p, r⟩
  | .parseN a k =>
    (parseNOutcome x p x.length.size).map (fun u => ⟨k, u.1, Function.update r a u.2⟩)

private theorem evalInst_iff {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c d : RegCfg R L x} :
    RegStep P x c d ↔ ∃ v, evalInst (P.inst c.label) c.inPos c.regs v = some d := by
  constructor
  · intro h
    cases h with
    | guess hi v => exact ⟨v, by rw [hi]; rfl⟩
    | incOv hi hov => refine ⟨0, ?_⟩; simp [hi, evalInst, hov]
    | @ltYes a b y n hi hl =>
      exact
        ⟨0, by simp only [hi, evalInst, ite_eq_left (show c.regs a < c.regs b from hl)]⟩
    | @ltNo a b y n hi hl =>
      exact
        ⟨0, by
          simp only [hi, evalInst, ite_eq_right (show ¬c.regs a < c.regs b from hl)]⟩
    | _ => exact ⟨0, by simp_all [evalInst]⟩
  · rintro ⟨v, he⟩
    cases hi : P.inst c.label <;> rw [hi] at he
    case accept | reject => contradiction
    case zero => cases he; exact .zero hi
    case copy => cases he; exact .copy hi
    case guess => cases he; exact .guess hi v
    case inMoveLeft => cases he; exact .inMoveLeft hi
    case inMoveRight => cases he; exact .inMoveRight hi
    case inc j ok ov =>
      simp only [evalInst] at he
      split at he <;> cases he
      · exact .incOk hi (by assumption)
      · exact .incOv hi (by have := (c.regs j).isLt; omega)
    case eq a b y
      n =>
      by_cases h : c.regs a = c.regs b <;>
          simp only [evalInst, h, ite_true, ite_false, Option.some.injEq] at he <;>
        subst d
      · exact .eqYes hi h
      · exact .eqNo hi h
    case lt a b y
      n =>
      by_cases h : c.regs a < c.regs b <;>
          simp only [evalInst, h, ite_true, ite_false, Option.some.injEq] at he <;>
        subst d
      · exact .ltYes hi h
      · exact .ltNo hi h
    case inBranch =>
      cases h : inputTapeAt x c.inPos.val with
      | none =>
        simp only [evalInst, h, Option.elim, Option.some.injEq] at he; subst d
        exact .inBranchNone hi h
      | some
        b =>
        cases b <;>
            simp only [evalInst, h, Option.elim_some, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq] at he <;>
          subst d
        · exact .inBranchFalse hi h
        · exact .inBranchTrue hi h
    case parseN =>
      obtain ⟨⟨_, _⟩, h, rfl⟩ := Option.map_eq_some_iff.mp he
      exact .parseNOk hi h

private theorem detEval {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c d : RegCfg R L x}
    (h : ∀ v, evalInst (P.inst c.label) c.inPos c.regs v = some d) :
    DetStepTo P x c d := by
  constructor
  · intro u
    rw [evalInst_iff]
    exact
      ⟨fun ⟨v, hv⟩ => Option.some.inj (hv.symm.trans (h v)), fun h' => h' ▸ ⟨0, h 0⟩⟩
  · intro hi
    have hh := h 0
    rw [hi] at hh
    contradiction

private inductive PeekL
  | left
  | test
  | right
  | reset
  | cmp
  | inc
  | next
  | out
  deriving DecidableEq

private instance peekFintype : Fintype PeekL :=
  Fintype.ofList [.left, .test, .right, .reset, .cmp, .inc, .next, .out] fun i => by
    cases i <;> decide

private def peekCode {R : ℕ} {L : Type} (src tmp : Fin R) (out : Option Bool → L)
    (fail : L) (e : PeekL → L) : PeekL → RegInst R L
  | .left => .inMoveLeft (e .test)
  | .test => .inBranch (e .right) (e .left) (e .left)
  | .right => .inMoveRight (e .reset)
  | .reset => .zero tmp (e .cmp)
  | .cmp => .eq tmp src (e .out) (e .inc)
  | .inc => .inc tmp (e .next) fail
  | .next => .inMoveRight (e .cmp)
  | .out => .inBranch (out none) (out (some false)) (out (some true))

private def atOffset (x : List Bool) (j : ℕ) : Fin (x.length + 2) :=
  ⟨min j x.length + 1, by omega⟩

private theorem nextOffset (x : List Bool) (j : ℕ) :
    moveInputPos (atOffset x j) .pos = atOffset x (j + 1) := by
  by_cases hj : j < x.length
  · rw [moveInputPos_pos_of_ne_right _
        (by simp [atOffset, Nat.min_eq_left hj.le]; omega)]
    apply Fin.ext; simp [atOffset, Nat.min_eq_left hj.le, Nat.min_eq_left hj]
  · have he : atOffset x j = ⟨x.length + 1, by omega⟩ := by
      apply Fin.ext
      simp [atOffset, Nat.min_eq_right (by omega : x.length ≤ j)]
    rw [he, show SignType.pos = 1 from rfl, moveInputPos_rightBoundary]
    apply Fin.ext; simp [atOffset, Nat.min_eq_right (by omega : x.length ≤ j + 1)]

private theorem offsetSymbol (x : List Bool) (j : ℕ) :
    inputTapeAt x (atOffset x j).val = x[j]? := by
  simp only [atOffset, inputTapeAt, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
  by_cases h : j ≤ x.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.getElem?_eq_none (Nat.le_refl _),
      List.getElem?_eq_none (by omega)]

private theorem rewindRun {R : ℕ} {L : Type} {x : List Bool} (P : RegProg R L)
    (src tmp : Fin R) (out : Option Bool → L) (fail : L) (e : PeekL → L)
    (hc : ∀ l, P.inst (e l) = peekCode src tmp out fail e l) (p : Fin (x.length + 2))
    (r : Fin R → Word x) : DetRun P x ⟨e .left, p, r⟩ ⟨e .reset, atOffset x 0, r⟩ := by
  let left (v : Fin (x.length + 2)) :
    DetStepTo P x ⟨e .left, v, r⟩ ⟨e .test, moveInputPos v .neg, r⟩ :=
    detEval fun _ => by rw [hc]; rfl
  have seek (k : ℕ) (v : Fin (x.length + 2)) (hv : v.val = k) (hk : k ≤ x.length) :
    DetRun P x ⟨e .test, v, r⟩ ⟨e .reset, atOffset x 0, r⟩ := by
    induction k generalizing v with
    | zero =>
      have h0 : v = 0 := Fin.ext hv
      subst v
      apply DetRun.head (c₂ := ⟨e .right, 0, r⟩)
      · exact detEval fun _ => by simp [hc, peekCode, evalInst, inputTapeAt]
      · apply detRun_one; apply detEval; intro _; rw [hc]
        simp only [peekCode, evalInst]
        congr 2
    | succ k
      ih =>
      have hsym : inputTapeAt x v.val = some x[k] := by
        simp [inputTapeAt, hv, List.getElem?_eq_getElem (by omega : k < x.length)]
      apply DetRun.head (c₂ := ⟨e .left, v, r⟩)
      · apply detEval; intro _; rw [hc]
        cases h : x[k] <;> simp [peekCode, evalInst, hsym, h]
      · apply DetRun.head (left v)
        apply ih _ _ (by omega)
        rw [moveInputPos_neg_of_ne_left v (fun h => by simp [h] at hv)]
        simp [hv]
  apply DetRun.head (left p)
  have hp := val_moveInputPos_eq p .neg
  change
    ((moveInputPos p .neg).val : ℤ) =
      min ((x.length : ℤ) + 1) (max 0 ((p.val : ℤ) + (-1))) at hp
  apply seek _ _ rfl
  have := p.isLt
  omega

private theorem peekRun {R : ℕ} {L : Type} {x : List Bool} (P : RegProg R L)
    (src tmp : Fin R) (hne : src ≠ tmp) (out : Option Bool → L) (fail : L)
    (e : PeekL → L) (hc : ∀ l, P.inst (e l) = peekCode src tmp out fail e l)
    (p : Fin (x.length + 2)) (r : Fin R → Word x) :
    DetRun P x ⟨e .left, p, r⟩
      ⟨out x[(r src).val]?, atOffset x (r src).val, Function.update r tmp (r src)⟩ := by
  apply detRun_trans (rewindRun P src tmp out fail e hc p r)
  apply DetRun.head (c₂ := ⟨e .cmp, atOffset x 0, Function.update r tmp 0⟩)
  · apply detEval; intro _; rw [hc]; rfl
  let target := r src
  have walk (fuel : ℕ) (j : Word x) (hj : j.val + fuel = target.val) :
    DetRun P x ⟨e .cmp, atOffset x j.val, Function.update r tmp j⟩
      ⟨out x[target.val]?, atOffset x target.val, Function.update r tmp target⟩ := by
    induction fuel generalizing j with
    | zero =>
      obtain rfl : j = target := Fin.ext (by omega)
      apply
        DetRun.head (c₂ :=
          ⟨e .out, atOffset x target.val, Function.update r tmp target⟩)
      · exact detEval (fun _ => by simp [hc, peekCode, evalInst, hne, target])
      · apply detRun_one; apply detEval; intro _; rw [hc]
        cases h : x[target.val]? with
        | none => simp [peekCode, evalInst, offsetSymbol, h]
        | some b => cases b <;> simp [peekCode, evalInst, offsetSymbol, h]
    | succ fuel
      ih =>
      have hjt : j ≠ r src := fun h =>
        by
        have hh : j.val = target.val := congrArg Fin.val h
        omega
      let j' : Word x := ⟨j.val + 1, by have := target.isLt; omega⟩
      apply DetRun.head (c₂ := ⟨e .inc, atOffset x j.val, Function.update r tmp j⟩)
      · exact detEval (fun _ => by simp [hc, peekCode, evalInst, hne, hjt])
      apply DetRun.head (c₂ := ⟨e .next, atOffset x j.val, Function.update r tmp j'⟩)
      · exact detEval (fun _ => by simp [hc, peekCode, evalInst, j'.isLt, j'])
      apply DetRun.head (c₂ := ⟨e .cmp, atOffset x j'.val, Function.update r tmp j'⟩)
      · exact
          detEval (fun _ => by rw [hc]; simp only [peekCode, evalInst, nextOffset]; rfl)
      apply ih j' (by dsimp [j']; omega)
  exact walk target.val 0 (by simp)

private inductive Op (R : ℕ) (L : Type) where
  | accept
  | reject
  | zero (a : Fin R) (k : L)
  | inc (a : Fin R) (ok ov : L)
  | copy (a b : Fin R) (k : L)
  | eq (a b : Fin R) (yes no : L)
  | lt (a b : Fin R) (yes no : L)
  | guess (a : Fin R) (k : L)
  | load (a tmp : Fin R) (hne : a ≠ tmp) (k : Option Bool → L)

private abbrev Store (R : ℕ) (x : List Bool) :=
  Fin R → Word x

private def tick {R : ℕ} {L : Type} {x : List Bool} (op : Op R L) (r : Store R x)
    (v : Word x) : Option (L × Store R x) :=
  match op with
  | .accept | .reject => none
  | .zero a k => some (k, Function.update r a 0)
  | .inc a ok ov =>
    if h : (r a).val + 1 < 2 ^ x.length.size then some (ok, Function.update r a ⟨_, h⟩)
    else some (ov, Function.update r a 0)
  | .copy a b k => some (k, Function.update r b (r a))
  | .eq a b y n => some (if r a = r b then y else n, r)
  | .lt a b y n => some (if r a < r b then y else n, r)
  | .guess a k => some (k, Function.update r a v)
  | .load a tmp _ k => some (k x[(r a).val]?, Function.update r tmp (r a))

private abbrev Tags (L : Type) :=
  L ⊕ (L × PeekL)

private def embedPeek {L : Type} (l : L) (j : PeekL) : Tags L :=
  .inr (l, j)

private def lower {R : ℕ} {L : Type} (code : L → Op R L) (start : L) :
    RegProg R (Tags L) where
  start := .inl start
  inst
    | .inl l =>
      match code l with
      | .accept => .accept
      | .reject => .reject
      | .zero a k => .zero a (.inl k)
      | .inc a k f => .inc a (.inl k) (.inl f)
      | .copy a b k => .copy a b (.inl k)
      | .eq a b y n => .eq a b (.inl y) (.inl n)
      | .lt a b y n => .lt a b (.inl y) (.inl n)
      | .guess a k => .guess a (.inl k)
      | .load _ tmp _ _ => .zero tmp (embedPeek l .left)
    | .inr (l, j) =>
      match code l with
      | .load a tmp _ k => peekCode a tmp (Sum.inl ∘ k) (.inl l) (embedPeek l) j
      | _ => .reject

private abbrev Go {R : ℕ} {L : Type} (code : L → Op R L) (x : List Bool)
    (c d : L × Store R x) :=
  ∃ v, tick (code c.1) c.2 v = some d

private def liftCfg {R : ℕ} {L : Type} {x : List Bool} (p : Fin (x.length + 2))
    (c : L × Store R x) : RegCfg R (Tags L) x :=
  ⟨.inl c.1, p, c.2⟩

private theorem lowEval {R : ℕ} {L : Type} {x : List Bool} (code : L → Op R L)
    (start : L) (p : Fin (x.length + 2)) (c : L × Store R x) (v : Word x)
    (h : ∀ a b ne k, code c.1 ≠ .load a b ne k) :
    evalInst ((lower code start).inst (.inl c.1)) p c.2 v =
      (tick (code c.1) c.2 v).map (liftCfg p) := by
  cases e : code c.1
  case load => exact (h _ _ _ _ e).elim
  all_goals simp [lower, e, evalInst, tick, liftCfg]
  all_goals split <;> rfl

private theorem loadRun {R : ℕ} {L : Type} {x : List Bool} (code : L → Op R L)
    (start l : L) {a tmp : Fin R} {hne : a ≠ tmp} {k : Option Bool → L}
    (hi : code l = .load a tmp hne k) (p : Fin (x.length + 2)) (r : Store R x) :
    ∃ u,
      DetStepTo (lower code start) x (liftCfg p (l, r)) u ∧
        DetRun (lower code start) x u
          (liftCfg (atOffset x (r a).val)
            (k x[(r a).val]?, Function.update r tmp (r a))) := by
  let r' := Function.update r tmp 0
  refine
    ⟨⟨embedPeek l .left, p, r'⟩,
      detEval fun _ => by simp [lower, hi, liftCfg, evalInst, r'], ?_⟩
  have hr :=
    peekRun (lower code start) a tmp hne (Sum.inl ∘ k) (.inl l) (embedPeek l)
      (fun j => by simp [lower, embedPeek, hi]) p r'
  simpa [r', Function.update_of_ne hne, liftCfg] using hr

open Relation

private theorem trimRun {R : ℕ} {L : Type} {x : List Bool} {P : RegProg R L}
    {a b z : RegCfg R L x} {n : ℕ} (hd : DetRun P x a b)
    (hp : RelatesInSteps (RegStep P x) a z n) (hz : P.inst z.label = .accept) :
    ∃ m ≤ n, RelatesInSteps (RegStep P x) b z m := by
  induction hd generalizing n with
  | refl => exact ⟨_, le_rfl, hp⟩
  | head hs _ ih =>
    cases n with
    | zero => exact (hs.2 (hp.zero.symm ▸ hz)).elim
    | succ n =>
      obtain ⟨_, hstep, htail⟩ := hp.succ'
      obtain rfl := (hs.1 _).mp hstep
      obtain ⟨m, hm, hp'⟩ := ih htail
      exact ⟨m, Nat.le_succ_of_le hm, hp'⟩

private theorem lowAccept {R : ℕ} {L : Type} (code : L → Op R L) (s l : L) :
    (lower code s).inst (.inl l) = .accept ↔ code l = .accept := by
  cases e : code l <;> simp [lower, e]

private abbrev HighAcc {R : ℕ} {L : Type} (code : L → Op R L) {x : List Bool}
    (c : L × Store R x) :=
  ∃ z, ReflTransGen (Go code x) c z ∧ code z.1 = .accept

private theorem lowSound {R : ℕ} {L : Type} {x : List Bool} (code : L → Op R L)
    (start : L) (c : L × Store R x) (p : Fin (x.length + 2)) (z : RegCfg R (Tags L) x)
    (n : ℕ) (hp : RelatesInSteps (RegStep (lower code start) x) (liftCfg p c) z n)
    (hz : (lower code start).inst z.label = .accept) : HighAcc code c := by
  induction n using Nat.strong_induction_on generalizing c p with
  | _ n ih =>
    cases n with
    | zero =>
      have he := hp.zero
      subst z
      exact ⟨c, .refl, (lowAccept _ _ _).mp hz⟩
    | succ m =>
      obtain ⟨u, hstep, htail⟩ := hp.succ'
      have continueTo (d : L × Store R x) (hd : Go code x c d) (p' : Fin (x.length + 2))
        (j : ℕ) (hj : j ≤ m)
        (hr : RelatesInSteps (RegStep (lower code start) x) (liftCfg p' d) z j) :
        HighAcc code c := by
        obtain ⟨z', hpath, hz'⟩ := ih j (by omega) d p' hr
        exact ⟨z', hpath.head hd, hz'⟩
      by_cases h : ∃ a b ne k, code c.1 = .load a b ne k
      · obtain ⟨a, b, ne, k, hk⟩ := h
        obtain ⟨_, hfirst, hrest⟩ := loadRun code start c.1 hk p c.2
        obtain rfl := (hfirst.1 u).mp hstep
        obtain ⟨j, hj, hr⟩ := trimRun hrest htail hz
        exact continueTo _ ⟨0, by simp [hk, tick]⟩ _ j hj hr
      · obtain ⟨v, hv⟩ := evalInst_iff.mp hstep
        change evalInst ((lower code start).inst (.inl c.1)) p c.2 v = some u at hv
        rw [lowEval code start p c v (fun a b ne k he => h ⟨a, b, ne, k, he⟩)] at hv
        obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hv
        exact continueTo d ⟨v, hd⟩ p m le_rfl htail

private theorem lowComplete {R : ℕ} {L : Type} {x : List Bool} (code : L → Op R L)
    (start : L) (c : L × Store R x) (p : Fin (x.length + 2)) (h : HighAcc code c) :
    AcceptsFrom (lower code start) x (liftCfg p c) := by
  obtain ⟨z, hr, hz⟩ := h
  induction hr using ReflTransGen.head_induction_on generalizing p with
  | refl => exact ⟨_, .refl, (lowAccept _ _ _).mpr hz⟩
  | @head c d hs _ ih =>
    obtain ⟨v, hv⟩ := hs
    by_cases h : ∃ a b ne k, code c.1 = .load a b ne k
    · obtain ⟨a, b, ne, k, hk⟩ := h
      simp only [hk, tick, Option.some.injEq] at hv
      subst d
      obtain ⟨_, h1, h2⟩ := loadRun code start c.1 hk p c.2
      exact (detRun_acceptsFrom_iff (.head h1 h2)).mpr (ih _)
    · obtain ⟨z', hr', hz'⟩ := ih p
      refine ⟨z', hr'.head (evalInst_iff.mpr ⟨v, ?_⟩), hz'⟩
      change evalInst ((lower code start).inst (.inl c.1)) p c.2 v = some (liftCfg p d)
      rw [lowEval code start p c v (fun a b ne k he => h ⟨a, b, ne, k, he⟩), hv]; rfl

private inductive Straight {R : ℕ} {L : Type} (code : L → Op R L) (x : List Bool) :
    L × Store R x → L × Store R x → Prop where
  | refl (c) : Straight code x c c
  |
  head {c d t} (h : ∀ v, tick (code c.1) c.2 v = some d) (rest : Straight code x d t) :
    Straight code x c t

private theorem Straight.trans {R : ℕ} {L : Type} {code : L → Op R L} {x : List Bool}
    {a b c : L × Store R x} (ab : Straight code x a b) (bc : Straight code x b c) :
    Straight code x a c := by
  induction ab with
  | refl => exact bc
  | head h _ ih => exact .head h (ih bc)

private structure TMProg (R : ℕ) (A : Type) where
  Lab : Type
  [fin : Finite Lab]
  enter : Lab
  emit {T : Type} : (Lab → T) → (A → T) → Lab → Op R T

attribute [local instance] TMProg.fin

private def TMProg.Runs {R : ℕ} {A : Type} (P : TMProg R A) {x : List Bool}
    (s : Store R x) (a : A) (t : Store R x) :=
  ∀ (T : Type) (code : T → Op R T) (e : P.Lab → T) (k : A → T),
    (∀ j, code (e j) = P.emit e k j) → Straight code x (e P.enter, s) (k a, t)

private def seqP {R : ℕ} {A B : Type} [Finite A] (P : TMProg R A) (F : A → TMProg R B) :
    TMProg R B where
  Lab := P.Lab ⊕ (Σ a, (F a).Lab)
  enter := .inl P.enter
  emit e
    k
    | .inl j => P.emit (fun l => e (.inl l)) (fun a => e (.inr ⟨a, (F a).enter⟩)) j
    | .inr ⟨a, j⟩ => (F a).emit (fun l => e (.inr ⟨a, l⟩)) k j

private theorem seq_runs {R : ℕ} {A B : Type} [Finite A] {P : TMProg R A}
    {F : A → TMProg R B} {x : List Bool} {s t u : Store R x} {a : A} {b : B}
    (h : P.Runs s a t) (g : (F a).Runs t b u) : (seqP P F).Runs s b u := by
  intro T code e k he
  exact
    Straight.trans (h T code _ _ (fun j => he (.inl j)))
      (g T code _ k (fun j => he (.inr ⟨a, j⟩)))

private def iterP {R : ℕ} {I A : Type} [Finite I] (P : I → TMProg R (I ⊕ A)) (ini : I) :
    TMProg R A where
  Lab := Σ i, (P i).Lab
  enter := ⟨ini, (P ini).enter⟩
  emit e k
    j :=
    (P j.1).emit (fun l => e ⟨j.1, l⟩) (Sum.elim (fun i => e ⟨i, (P i).enter⟩) k) j.2

private inductive LoopRun {R : ℕ} {I A : Type} (P : I → TMProg R (I ⊕ A))
    {x : List Bool} : I → Store R x → A → Store R x → Prop where
  | done {i s a t} (h : (P i).Runs s (.inr a) t) : LoopRun P i s a t
  |
  next {i s j t a u} (h : (P i).Runs s (.inl j) t) (rest : LoopRun P j t a u) :
    LoopRun P i s a u

private theorem iter_runs {R : ℕ} {I A : Type} [Finite I] {P : I → TMProg R (I ⊕ A)}
    {x : List Bool} {i : I} {s u : Store R x} {a : A} (h : LoopRun P i s a u) :
    (iterP P i).Runs s a u := by
  induction h with
  | @done i s a t h =>
    intro T code e k he
    exact
      h T code (fun l => e ⟨i, l⟩) (Sum.elim (fun j => e ⟨j, (P j).enter⟩) k)
        (fun l => he ⟨i, l⟩)
  | @next i s j t a u h _ ih =>
    intro T code e k he
    exact
      Straight.trans
        (h T code (fun l => e ⟨i, l⟩) (Sum.elim (fun j => e ⟨j, (P j).enter⟩) k)
          (fun l => he ⟨i, l⟩))
        (ih T code e k he)

private def atomP {R : ℕ} {A : Type} (op : ∀ {T : Type}, (A → T) → Op R T) : TMProg R A
    where
  Lab := Unit
  enter := ()
  emit _ k _ := op k

private theorem atom_runs {R : ℕ} {A : Type} {op : ∀ {T : Type}, (A → T) → Op R T}
    {x : List Bool} {s t : Store R x} {a : A}
    (h : ∀ {T : Type} (k : A → T) v, tick (op k) s v = some (k a, t)) :
    (atomP @op).Runs s a t := by
  intro T code e k he
  exact .head (fun v => (he ()).symm ▸ h k v) (.refl _)

private def retP {R : ℕ} {A : Type} (z : Fin R) (a : A) : TMProg R A :=
  atomP fun k => .eq z z (k a) (k a)

private theorem ret_runs {R : ℕ} {A : Type} {x : List Bool} (z : Fin R) (a : A)
    (s : Store R x) : (retP z a).Runs s a s :=
  atom_runs fun _ _ => by simp [tick]

private def bumpP {R : ℕ} (a : Fin R) : TMProg R Unit :=
  atomP fun k => .inc a (k ()) (k ())

private def addP {R : ℕ} (a : Fin R) : ℕ → TMProg R Unit
  | 0 => retP a ()
  | d + 1 => seqP (addP a d) (fun _ => bumpP a)

private theorem add_runs {R : ℕ} {x : List Bool} (a : Fin R) (s : Store R x) (d : ℕ)
    (h : (s a).val + d < 2 ^ x.length.size) :
    (addP a d).Runs s () (Function.update s a ⟨_, h⟩) := by
  induction d with
  |
    zero =>
    have h0 : Function.update s a (⟨(s a).val + 0, h⟩ : Word x) = s := by simp
    rw [h0]; exact ret_runs a () s
  | succ d ih =>
    let v : Word x := ⟨(s a).val + d, by omega⟩
    let s' := Function.update s a v
    apply seq_runs (P := addP a d) (t := s') (ih (by omega))
    apply atom_runs
    intro T k _
    simp [tick, s', v, h, Nat.add_assoc]

private def eqP {R : ℕ} (a b : Fin R) : TMProg R Bool :=
  atomP fun k => .eq a b (k true) (k false)

private theorem eq_runs {R : ℕ} {x : List Bool} (a b : Fin R) (s : Store R x) :
    (eqP a b).Runs s (decide (s a = s b)) s :=
  atom_runs fun _ _ => by by_cases h : s a = s b <;> simp [tick, h]

private def loadP {R : ℕ} (a tmp : Fin R) (hne : a ≠ tmp) : TMProg R (Option Bool) :=
  atomP fun k => .load a tmp hne k

private theorem load_runs {R : ℕ} {x : List Bool} (a tmp : Fin R) (hne : a ≠ tmp)
    (s : Store R x) :
    (loadP a tmp hne).Runs s x[(s a).val]? (Function.update s tmp (s a)) :=
  atom_runs fun _ _ => rfl

private inductive Phase
  | raw
  | extra
  | ended
  deriving DecidableEq

private instance phaseFintype : Fintype Phase :=
  Fintype.ofList [.raw, .extra, .ended] fun i => by cases i <;> decide

private def lastPhase (b : Bool) : Phase :=
  if b then .ended else .extra

private def digitP {R : ℕ} (cur last tmp : Fin R) (h : cur ≠ tmp) (stride : ℕ) :
    Phase → TMProg R (Bool × Phase)
  | .ended => retP cur (false, .ended)
  | .extra => retP cur (true, .ended)
  | .raw =>
    seqP (loadP cur tmp h) fun val =>
      let b := val.getD false
      seqP (eqP cur last) fun atLast =>
        if atLast then retP cur (b, lastPhase b)
        else seqP (addP cur stride) (fun _ => retP cur (b, Phase.raw))

private inductive Field (x : List Bool) (d last : ℕ) :
    Phase → ℕ → List Bool → Prop where
  | ended (j) : Field x d last .ended j []
  | extra (j) : Field x d last .extra j [true]
  |
  final {b} (hb : x[last]? = some b) :
    Field x d last .raw last (b :: (if b then [] else [true]))
  |
  more {j b bs} (hj : j < last) (hn : j + d ≤ last) (hb : x[j]? = some b)
    (tail : Field x d last .raw (j + d) bs) : Field x d last .raw j (b :: bs)

private abbrev Outside {R : ℕ} {x : List Bool} (cur tmp : Fin R) (s t : Store R x) :=
  ∀ i, i ≠ cur → i ≠ tmp → t i = s i

private theorem digit_runs {R : ℕ} {x : List Bool} (cur last tmp : Fin R)
    (hc : cur ≠ tmp) (hl : last ≠ tmp) (hd : last ≠ cur) (d : ℕ) (s : Store R x)
    {p : Phase} {w : List Bool} (hw : Field x d (s last).val p (s cur).val w) :
    ∃ q t,
      (digitP cur last tmp hc d p).Runs s (w.headD false, q) t ∧
        Field x d (t last).val q (t cur).val w.tail ∧ Outside cur tmp s t := by
  generalize hpos : (s cur).val = j at hw
  cases hw with
  | ended => exact ⟨_, s, ret_runs cur _ _, .ended _, fun _ _ _ => rfl⟩
  | extra => exact ⟨_, s, ret_runs cur _ _, .ended _, fun _ _ _ => rfl⟩
  | @final b hb =>
    let t := Function.update s tmp (s cur)
    have hl' : t last = t cur := by simp [t, hl, hc, Fin.ext hpos]
    refine
      ⟨lastPhase b, t,
        seq_runs (load_runs cur tmp hc s) (seq_runs (eq_runs cur last t) ?_), ?_, ?_⟩
    · rw [hpos, hb]
      simp only [Option.getD_some, decide_eq_true hl'.symm, ite_true, List.headD_cons]
      exact ret_runs cur _ _
    · cases b <;> constructor
    · intro i _ h; exact Function.update_of_ne h _ _
  | @more j b bs hj hn hb
    htail =>
    let t := Function.update s tmp (s cur)
    have htc : t cur = s cur := Function.update_of_ne hc _ _
    have htl : t last = s last := Function.update_of_ne hl _ _
    have ne : t cur ≠ t last := fun he => by
      have he' := congrArg Fin.val he
      rw [htc, htl, hpos] at he'; omega
    have hbnd : (t cur).val + d < 2 ^ x.length.size := by
      rw [htc, hpos]
      exact lt_of_le_of_lt hn (s last).isLt
    let u := Function.update t cur (⟨_, hbnd⟩ : Word x)
    refine
      ⟨.raw, u, seq_runs (load_runs cur tmp hc s) (seq_runs (eq_runs cur last t) ?_),
        ?_, ?_⟩
    · rw [hpos, hb]
      simp only [Option.getD_some, decide_eq_false ne, Bool.false_eq_true, ite_false,
        List.headD_cons]
      exact
        seq_runs (F := fun _ : Unit => retP cur (b, Phase.raw)) (add_runs cur t d hbnd)
          (ret_runs cur (b, Phase.raw) u)
    · simpa only [u, Function.update_of_ne hd, Function.update_self, htl, htc, hpos,
        List.tail_cons] using htail
    · intro i h₁ h₂; simp [u, t, h₁, h₂]

open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_nil bitsVal_cons bitsVal_encodeNat)

private def initialPhase (w : List Bool) : Phase :=
  if w.isEmpty then .ended else .raw

private theorem field_of_raw (x w : List Bool) (start d : ℕ) (hd : 0 < d)
    (hv : ∀ i (h : i < w.length), x[start + d * i]? = some w[i]) :
    Field x d (start + d * (w.length - 1)) (initialPhase w) start (normalizeNat w) := by
  induction w generalizing start with
  | nil => exact .ended _
  | cons b w
    ih =>
    have h0 : x[start]? = some b := by
      have hh := hv 0 (by simp)
      change x[start + d * 0]? = some b at hh
      simpa using hh
    cases w with
    | nil =>
      cases b <;> simpa [initialPhase, normalizeNat] using Field.final (d := d) h0
    | cons c
      cs =>
      have hn : normalizeNat (b :: c :: cs) = b :: normalizeNat (c :: cs) := by
        simp only [normalizeNat, List.getLast?_cons_cons]; split <;> rfl
      have he :
        start + d * ((b :: c :: cs).length - 1) =
          start + d + d * ((c :: cs).length - 1) :=
        by simp [Nat.mul_add]; omega
      rw [hn, he]
      apply Field.more (by omega) (by omega) h0
      apply ih
      intro i hi
      have hh := hv (i + 1) (by simpa using hi)
      change x[start + d * (i + 1)]? = some (c :: cs)[i] at hh
      simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

private def overrideOrder (lo hi : Ordering) :=
  if hi = .eq then lo else hi

private def updateOrder (o : Ordering) (a b : Bool) : Ordering :=
  if a = b then o else if a then .gt else .lt

private theorem order_step (a b : List Bool) (o : Ordering) :
    overrideOrder o (compare (bitsVal a) (bitsVal b)) =
      overrideOrder (updateOrder o (a.headD false) (b.headD false))
        (compare (bitsVal a.tail) (bitsVal b.tail)) := by
  have H (w : List Bool) : bitsVal w = (w.headD false).toNat + 2 * bitsVal w.tail := by
    cases w <;> simp [bitsVal_nil, bitsVal_cons]
  conv_lhs => rw [H a, H b]
  generalize a.headD false = aa; generalize b.headD false = bb
  generalize bitsVal a.tail = u; generalize bitsVal b.tail = v
  rcases lt_trichotomy u v with h | rfl | h
  · have h' : aa.toNat + 2 * u < bb.toNat + 2 * v := by
      cases aa <;> cases bb <;> simp <;> omega
    rw [Nat.compare_eq_lt.mpr h', Nat.compare_eq_lt.mpr h]; rfl
  · cases aa <;> cases bb <;>
      simp [overrideOrder, updateOrder, Nat.compare_eq_lt, Nat.compare_eq_gt]
  · have h' : bb.toNat + 2 * v < aa.toNat + 2 * u := by
      cases aa <;> cases bb <;> simp <;> omega
    rw [Nat.compare_eq_gt.mpr h', Nat.compare_eq_gt.mpr h]; rfl

private abbrev OrderState :=
  Ordering × Phase × Phase

private def cmpBody {R : ℕ} (e : Fin 5 ↪ Fin R) (d₁ d₂ : ℕ) (q : OrderState) :
    TMProg R (OrderState ⊕ Ordering) :=
  if q.2.1 = .ended ∧ q.2.2 = .ended then retP (e 0) (.inr q.1)
  else
    seqP (digitP (e 0) (e 1) (e 4) (e.injective.ne (by decide)) d₁ q.2.1) fun a =>
      seqP (digitP (e 2) (e 3) (e 4) (e.injective.ne (by decide)) d₂ q.2.2) fun b =>
        retP (e 0) (.inl (updateOrder q.1 a.1 b.1, a.2, b.2))

private theorem ended_iff {x w : List Bool} {d last j : ℕ} {p : Phase}
    (h : Field x d last p j w) : p = .ended ↔ w = [] := by cases h <;> simp

private abbrev Stable {R : ℕ} {x : List Bool} (e : Fin 5 ↪ Fin R) (s u : Store R x) :=
  ∀ i, i ≠ e 0 → i ≠ e 2 → i ≠ e 4 → u i = s i

private theorem cmp_loop {R : ℕ} {x : List Bool} (e : Fin 5 ↪ Fin R) (d₁ d₂ : ℕ)
    (a b : List Bool) (o : Ordering) (p q : Phase) (s : Store R x)
    (ha : Field x d₁ (s (e 1)).val p (s (e 0)).val a)
    (hb : Field x d₂ (s (e 3)).val q (s (e 2)).val b) :
    ∃ t,
      LoopRun (cmpBody e d₁ d₂) (o, p, q) s
          (overrideOrder o (compare (bitsVal a) (bitsVal b))) t ∧
        Stable e s t := by
  by_cases done : p = .ended ∧ q = .ended
  · obtain ⟨hp, hq⟩ := done
    obtain rfl := (ended_iff ha).mp hp
    obtain rfl := (ended_iff hb).mp hq
    refine ⟨s, .done ?_, fun _ _ _ _ => rfl⟩
    subst p; subst q
    exact ret_runs (e 0) (Sum.inr (α := OrderState) o) s
  have less : a.tail.length + b.tail.length < a.length + b.length := by
    have hn : ¬(a = [] ∧ b = []) := fun h =>
      done ⟨(ended_iff ha).mpr h.1, (ended_iff hb).mpr h.2⟩
    cases a <;> cases b <;> simp_all; omega
  obtain ⟨p', s₁, step₁, ha', unchanged₁⟩ :=
    digit_runs (e 0) (e 1) (e 4) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) d₁ s ha
  have reg₁ (i : Fin 5) (h : i ≠ 0) (h' : i ≠ 4) : s₁ (e i) = s (e i) :=
    unchanged₁ _ (e.injective.ne h) (e.injective.ne h')
  have hb₁ : Field x d₂ (s₁ (e 3)).val q (s₁ (e 2)).val b := by
    rw [reg₁ 3 (by decide) (by decide), reg₁ 2 (by decide) (by decide)]; exact hb
  obtain ⟨q', s₂, step₂, hb', unchanged₂⟩ :=
    digit_runs (e 2) (e 3) (e 4) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) d₂ s₁ hb₁
  have reg₂ (i : Fin 5) (h : i ≠ 2) (h' : i ≠ 4) : s₂ (e i) = s₁ (e i) :=
    unchanged₂ _ (e.injective.ne h) (e.injective.ne h')
  have ha₂ : Field x d₁ (s₂ (e 1)).val p' (s₂ (e 0)).val a.tail := by
    rw [reg₂ 1 (by decide) (by decide), reg₂ 0 (by decide) (by decide)]; exact ha'
  let o' := updateOrder o (a.headD false) (b.headD false)
  obtain ⟨t, rest, ht⟩ := cmp_loop e d₁ d₂ a.tail b.tail o' p' q' s₂ ha₂ hb'
  rw [order_step]
  refine ⟨t, LoopRun.next (j := (o', p', q')) ?_ rest, ?_⟩
  · simp only [cmpBody, done, ite_false]
    apply seq_runs step₁
    apply seq_runs step₂
    exact ret_runs _ _ _
  · intro i h0 h2 h4
    rw [ht i h0 h2 h4, unchanged₂ i h2 h4, unchanged₁ i h0 h4]
termination_by a.length + b.length

private theorem compare_fields {R : ℕ} {x : List Bool} (e : Fin 5 ↪ Fin R) (d₁ d₂ : ℕ)
    (rawA rawB : List Bool) (s : Store R x) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha : ∀ i (h : i < rawA.length), x[(s (e 0)).val + d₁ * i]? = some rawA[i])
    (hb : ∀ i (h : i < rawB.length), x[(s (e 2)).val + d₂ * i]? = some rawB[i])
    (hla : (s (e 1)).val = (s (e 0)).val + d₁ * (rawA.length - 1))
    (hlb : (s (e 3)).val = (s (e 2)).val + d₂ * (rawB.length - 1)) :
    ∃ t,
      (iterP (cmpBody e d₁ d₂) (.eq, initialPhase rawA, initialPhase rawB)).Runs s
          (compare (Computability.decodeNat rawA) (Computability.decodeNat rawB)) t ∧
        Stable e s t := by
  obtain ⟨t, h, hf⟩ :=
    cmp_loop e d₁ d₂ (normalizeNat rawA) (normalizeNat rawB) .eq _ _ s
      (hla ▸ field_of_raw _ rawA _ _ hd₁ ha) (hlb ▸ field_of_raw _ rawB _ _ hd₂ hb)
  have he (v : Ordering) : overrideOrder .eq v = v := by cases v <;> rfl
  rw [he, normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode,
    bitsVal_encodeNat, bitsVal_encodeNat] at h
  exact ⟨t, iter_runs h, hf⟩

open MetaMathlibExt.BitstringEncoding

private structure Scan (Q : Type) where
  start : Q
  step : Q → Bool → Q
  accept : Q → Bool

private def Scan.check {Q : Type} (A : Scan Q) (x : List Bool) : Bool :=
  A.accept (x.foldl A.step A.start)

private abbrev Accurate {Q α : Type} [MetaMathlibExt.BitstringEncoding α]
    (A : Scan Q) :=
  ∀ x, A.check x = (bitDecode (α := α) x).isSome

private theorem frame_run {Q S : Type} (A : Scan Q) (step : S → Bool → S)
    (tag data close : Q → S) (h0 : ∀ q, step (tag q) false = close q)
    (h1 : ∀ q, step (tag q) true = data q)
    (hd : ∀ q b, step (data q) b = tag (A.step q b)) (p rest : List Bool) (q : Q) :
    (delimit p ++ rest).foldl step (tag q) =
      rest.foldl step (close (p.foldl A.step q)) := by
  induction p generalizing q with
  | nil => simp [delimit, h0]
  | cons b p ih => simp [delimit, h1, hd, ih]

private theorem incomplete_frame {Q S : Type} (A : Scan Q) (step : S → Bool → S)
    (tag data : Q → S) (bad : S → Bool) (h1 : ∀ q, step (tag q) true = data q)
    (hd : ∀ q b, step (data q) b = tag (A.step q b)) (ht : ∀ q, bad (tag q) = false)
    (hv : ∀ q, bad (data q) = false) (x : List Bool) (q : Q) (hx : undelimit x = none) :
    bad (x.foldl step (tag q)) = false := by
  induction x using List.twoStepInduction generalizing q with
  | nil => exact ht _
  | singleton b => cases b <;> simp_all [undelimit]
  | cons_cons a b r ih _ =>
    cases a with
    | false => simp [undelimit] at hx
    | true =>
      simp only [List.foldl_cons, h1, hd]
      exact ih _ (by simpa [undelimit] using hx)

private abbrev PairQ (A B : Type) :=
  (Bool × A) ⊕ Option B

private def pairScan {Q R : Type} (A : Scan Q) (B : Scan R) : Scan (PairQ Q R)
    where
  start := .inl (false, A.start)
  step
    | .inl (true, q), b => .inl (false, A.step q b)
    | .inl (false, q), true => .inl (true, q)
    | .inl (false, q), false => .inr (if A.accept q then some B.start else none)
    | .inr o, b => .inr (o.map (fun q => B.step q b))
  accept
    | .inr (some r) => B.accept r
    | _ => false

private theorem pair_stop {Q R : Type} (A : Scan Q) (B : Scan R) (x : List Bool)
    (q : Option R) :
    x.foldl (pairScan A B).step (.inr q) = .inr (q.map (fun r => x.foldl B.step r)) := by
  induction x generalizing q with
  | nil => cases q <;> rfl
  | cons b x ih =>
    cases q <;>
        simp only [pairScan, List.foldl_cons, Option.map_none,
          Option.map_some] at ih ⊢ <;>
      apply ih

private theorem pairScan_ok {Q R α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] {A : Scan Q} {B : Scan R}
    (ha : Accurate (α := α) A) (hb : Accurate (α := β) B) :
    Accurate (α := α × β) (pairScan A B) := by
  intro x
  let P := pairScan A B
  let tag (q : Q) : PairQ Q R := .inl (false, q)
  let data (q : Q) : PairQ Q R := .inl (true, q)
  let close (q : Q) : PairQ Q R := .inr (if A.accept q then some B.start else none)
  change
    P.accept (x.foldl P.step (tag A.start)) =
      (match undelimit x with
        | none => none
        | some (p, r) =>
          match bitDecode (α := α) p, bitDecode (α := β) r with
          | some a, some b => some (a, b)
          | _, _ => none).isSome
  cases hu : undelimit x with
  | none =>
    exact
      incomplete_frame A P.step tag data P.accept (fun _ => rfl) (fun _ _ => rfl)
        (fun _ => rfl) (fun _ => rfl) x A.start hu
  | some z =>
    obtain ⟨p, r⟩ := z
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    rw [he,
      frame_run A P.step tag data close (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)]
    dsimp only [P, close]
    rw [pair_stop]
    have hp := ha p
    have hr := hb r
    unfold Scan.check at hp hr
    rw [hp]
    cases hp' : bitDecode (α := α) p <;> cases hr' : bitDecode (α := β) r <;>
      simp_all [pairScan]

private abbrev ListQ (Q : Type) :=
  (Bool × Q) ⊕ Bool

private def listMove {Q : Type} (A : Scan Q) (q : Q) : Bool → ListQ Q
  | false => .inr (A.accept q)
  | true => .inl (true, q)

private def listScan {Q : Type} (A : Scan Q) : Scan (ListQ Q)
    where
  start := .inr true
  step
    | .inl (true, q), b => .inl (false, A.step q b)
    | .inl (false, q), b => listMove A q b
    | .inr true, b => listMove A A.start b
    | .inr false, _ => .inr false
  accept
    | .inr ok => ok
    | _ => false

private theorem list_dead {Q : Type} (A : Scan Q) (x : List Bool) :
    x.foldl (listScan A).step (.inr false) = .inr false := by
  induction x with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem listScan_ok {Q α : Type} [MetaMathlibExt.BitstringEncoding α]
    {A : Scan Q} (ha : Accurate (α := α) A) : Accurate (α := List α) (listScan A) := by
  let P := listScan A
  let tag (q : Q) : ListQ Q := .inl (false, q)
  let data (q : Q) : ListQ Q := .inl (true, q)
  let close (q : Q) : ListQ Q := .inr (A.accept q)
  suffices H :
    ∀ fuel (x : List Bool),
      x.length ≤ fuel →
        P.check x =
          ((undelimitBlocksAux fuel x).bind (List.mapM (bitDecode (α := α)))).isSome
    from fun x => H _ x le_rfl
  intro fuel
  induction fuel with
  | zero =>
    intro x hx; obtain rfl : x = [] := List.length_eq_zero_iff.mp (by omega)
    rfl
  | succ fuel ih =>
    intro x hx
    cases x with
    | nil => rfl
    | cons b xs =>
      let x := b :: xs
      have hstart : P.check x = P.accept (x.foldl P.step (tag A.start)) := rfl
      change
        P.check x =
          (((undelimit x).bind fun u =>
                  (undelimitBlocksAux fuel u.2).map (u.1 :: ·)).bind
              (List.mapM _)).isSome
      rw [hstart]
      cases hu : undelimit x with
      | none =>
        exact
          incomplete_frame A P.step tag data P.accept (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => rfl) (fun _ => rfl) x A.start hu
      | some z =>
        obtain ⟨p, r⟩ := z
        have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        have hlen := congrArg List.length he
        simp only [x, List.length_cons, List.length_append, length_delimit] at hlen hx
        have hi := ih r (by omega)
        rw [he,
          frame_run A P.step tag data close (fun _ => rfl) (fun _ => rfl)
            (fun _ _ => rfl)]
        change P.accept (r.foldl P.step (.inr (A.check p))) = _
        rw [ha]
        simp only [Option.bind_some]
        have hdead : r.foldl P.step (.inr false) = .inr false := list_dead A r
        have hrest : P.accept (r.foldl P.step (.inr true)) = _ := hi
        cases hp : bitDecode (α := α) p with
        | none =>
          rw [show (none : Option α).isSome = false from rfl, hdead]
          cases hr : undelimitBlocksAux fuel r <;> simp [List.mapM_cons, hp] <;> rfl
        | some a =>
          rw [show (some a).isSome = true from rfl, hrest]
          cases hr : undelimitBlocksAux fuel r with
          | none => rfl
          | some bs =>
            cases ht : bs.mapM (bitDecode (α := α)) <;> simp [List.mapM_cons, hp, ht]

private def natScan : Scan Unit :=
  ⟨(), fun _ _ => (), fun _ => true⟩

private theorem natScan_ok : Accurate (α := ℕ) natScan := fun _ => rfl

private abbrev GraphTuple :=
  ℕ × List (ℕ × ℕ) × ℕ × ℕ

private abbrev GraphQ :=
  PairQ Unit (PairQ (ListQ (PairQ Unit Unit)) (PairQ Unit Unit))

private def graphScan : Scan GraphQ :=
  pairScan natScan
    (pairScan (listScan (pairScan natScan natScan)) (pairScan natScan natScan))

private theorem graphScan_ok : Accurate (α := GraphTuple) graphScan :=
  pairScan_ok natScan_ok
    (pairScan_ok (listScan_ok (pairScan_ok natScan_ok natScan_ok))
      (pairScan_ok natScan_ok natScan_ok))

private abbrev Reg :=
  Fin 27

private abbrev Cmd :=
  TMProg 27

private def thenP {A : Type} (a : Cmd Unit) (b : Cmd A) : Cmd A :=
  seqP a (fun _ => b)
local infixr:55 " ▸ₚ " => thenP

private def pureP {A : Type} (a : A) : Cmd A :=
  retP 4 a

private def stopP {A : Type} : Cmd A :=
  atomP (fun _ => .reject)

private def copyP (a b : Reg) : Cmd Unit :=
  atomP fun k => .copy a b (k ())

private def guessP (a : Reg) : Cmd Unit :=
  atomP fun k => .guess a (k ())

private def mark (first : Bool) (a lo hi : Reg) : Cmd Unit :=
  copyP a hi ▸ₚ (if first then copyP a lo else pureP ())

private def validateBody (q : GraphQ) : Cmd (GraphQ ⊕ Bool) :=
  seqP (loadP 9 4 (by decide)) fun b =>
    match b with
    | none => pureP (.inr (graphScan.accept q))
    | some c =>
      bumpP 9 ▸ₚ
        pureP
          (.inl (graphScan.step q c))

-- 5 is the raw group cursor; 6 receives the beginning of the terminating group.

private def frameBody (d : ℕ) (lo hi : Reg) (first : Bool) : Cmd (Bool ⊕ Phase) :=
  copyP 5 6 ▸ₚ
    addP 5 (d - 1) ▸ₚ
      seqP (loadP 5 4 (by decide)) fun tag =>
        match tag with
        | none => stopP
        | some false => bumpP 5 ▸ₚ pureP (.inr (if first then .ended else .raw))
        | some true => addP 5 d ▸ₚ mark first 5 lo hi ▸ₚ bumpP 5 ▸ₚ pureP (.inl false)

private def frameP (d : ℕ) (lo hi : Reg) : Cmd Phase :=
  copyP 5 lo ▸ₚ copyP 5 hi ▸ₚ iterP (frameBody d lo hi) true

private def plainBody (d : ℕ) (limit lo hi : Reg) (first : Bool) : Cmd (Bool ⊕ Phase) :=
  seqP (eqP 5 limit) fun done =>
    if done then pureP (.inr (if first then .ended else .raw))
    else addP 5 (d - 1) ▸ₚ mark first 5 lo hi ▸ₚ bumpP 5 ▸ₚ pureP (.inl false)

private def plainP (d : ℕ) (limit lo hi : Reg) : Cmd Phase :=
  copyP 5 lo ▸ₚ copyP 5 hi ▸ₚ iterP (plainBody d limit lo hi) true

private def cmpSlots : Fin 5 ↪ Reg :=
  Fin.castLEEmb (by decide)

private def compareP (a aLast b bLast : Reg) (da db : ℕ) (pa pb : Phase) :
    Cmd Ordering :=
  copyP a 0 ▸ₚ
    copyP aLast 1 ▸ₚ
      copyP b 2 ▸ₚ
        copyP bLast 3 ▸ₚ
          iterP (cmpBody cmpSlots da db)
            (.eq, pa, pb)

-- 12..13 delimit the edge stream, 20 is the guessed entry's starting group.

private def findBody (_ : Unit) : Cmd (Unit ⊕ Unit) :=
  seqP (eqP 5 13) fun atEnd =>
    if atEnd then stopP
    else
      seqP (eqP 5 20) fun chosen =>
        if chosen then pureP (.inr ()) else seqP (frameP 2 7 8) fun _ => pureP (.inl ())

private def parseEdgeP : Cmd (Phase × Phase) :=
  copyP 5 20 ▸ₚ
    seqP (frameP 2 7 8) fun _ =>
      copyP 6 21 ▸ₚ
        copyP 20 5 ▸ₚ
          seqP (frameP 4 22 23) fun p => seqP (plainP 4 21 24 25) fun q => pureP (p, q)

private def edgeRest : Cmd (Phase × Phase) :=
  copyP 12 5 ▸ₚ iterP findBody () ▸ₚ parseEdgeP

private def edgeP : Cmd (Phase × Phase) :=
  guessP 20 ▸ₚ edgeRest

private def testHop (d : ℕ) (cur t : Phase) : Cmd (Option Bool) :=
  seqP (compareP 18 19 16 17 d 1 cur t) fun o =>
    if o = .eq then pureP (some true)
    else seqP (eqP 26 9) fun exhausted => pureP (if exhausted then some false else none)

private def testEdge (d : ℕ) (cur n : Phase) (ps : Phase × Phase) : Cmd Bool :=
  seqP (compareP 18 19 22 23 d 8 cur ps.1) fun o =>
    if o ≠ .eq then pureP false
    else seqP (compareP 24 25 10 11 4 2 ps.2 n) fun o' => pureP (o' = .lt)

private def advanceHop (p : Phase) : Cmd ((Bool × Phase) ⊕ Bool) :=
  copyP 24 18 ▸ₚ copyP 25 19 ▸ₚ bumpP 26 ▸ₚ pureP (.inl (false, p))

private def hopBody (n t : Phase) (flag : Bool × Phase) : Cmd ((Bool × Phase) ⊕ Bool) :=
  let d := if flag.1 then 2 else 4
  seqP (testHop d flag.2 t) fun r =>
    match r with
    | some b => pureP (.inr b)
    | none =>
      seqP edgeP fun ps =>
        seqP (testEdge d flag.2 n ps) fun ok =>
          if ok then advanceHop ps.2 else pureP (.inr false)

private def prepareP : Cmd (Phase × Phase × Phase) :=
  seqP (frameP 1 10 11) fun n =>
    copyP 5 12 ▸ₚ
      seqP (frameP 1 7 8) fun _ =>
        copyP 6 13 ▸ₚ
          seqP (frameP 1 14 15) fun s =>
            seqP (plainP 1 9 16 17) fun t => pureP (n, s, t)

private def endsP (n s t : Phase) : Cmd Bool :=
  seqP (compareP 14 15 10 11 2 2 s n) fun sn =>
    if sn ≠ .lt then pureP false
    else seqP (compareP 16 17 10 11 1 2 t n) fun tn => pureP (tn = .lt)

private def startHopP : Cmd Unit :=
  copyP 14 18 ▸ₚ copyP 15 19

private def launchP (n s t : Phase) : Cmd Bool :=
  seqP (endsP n s t) fun ok =>
    if ok then startHopP ▸ₚ iterP (hopBody n t) (true, s) else pureP false

private def walkProg : Cmd Bool :=
  seqP (iterP validateBody graphScan.start) fun valid =>
    if !valid then pureP false else seqP prepareP fun ph => launchP ph.1 ph.2.1 ph.2.2

private def closeProg {R : ℕ} (P : TMProg R Bool) : P.Lab ⊕ Bool → Op R (P.Lab ⊕ Bool)
  | .inl j => P.emit Sum.inl Sum.inr j
  | .inr true => .accept
  | .inr false => .reject

private def walkTM :=
  compile (by decide : 0 < 27) (lower (closeProg walkProg) (.inl walkProg.enter))

private theorem walk_space (x : List Bool) :
    walkTM.RunsInSpace x (54 * Nat.log 2 (x.length + 1) + 81) :=
  compile_runsInSpace _ _ _

private theorem bump_runs {R : ℕ} {x : List Bool} (s : Store R x) (i : Fin R)
    (h : (s i).val + 1 < 2 ^ x.length.size) :
    (bumpP i).Runs s () (Function.update s i ⟨_, h⟩) :=
  atom_runs fun _ _ => by simp [tick, h]

private theorem validate_loop (x : List Bool) (tail : List Bool) (q : GraphQ)
    (s : Store 27 x) (atTail : x.drop (s 9).val = tail) (hlen : (s 9).val ≤ x.length) :
    ∃ t,
      LoopRun validateBody q s (graphScan.accept (tail.foldl graphScan.step q)) t ∧
        (t 9).val = x.length ∧ Outside 9 4 s t := by
  induction tail generalizing q s with
  | nil =>
    have hge : x.length ≤ (s 9).val := by simpa using atTail
    have hn := List.getElem?_eq_none hge
    let t := Function.update s 4 (s 9)
    refine ⟨t, .done (seq_runs (load_runs 9 4 (by decide) s) ?_), ?_, ?_⟩
    · rw [hn]; exact ret_runs 4 _ t
    · change (Function.update s 4 (s 9) 9).val = x.length
      rw [Function.update_of_ne (by decide : (9 : Reg) ≠ 4)]; omega
    · intro i _ h; exact Function.update_of_ne h _ _
  | cons b tail ih =>
    have hlen' := congrArg List.length atTail
    simp only [List.length_drop, List.length_cons] at hlen'
    have hlt : (s 9).val < x.length := by omega
    have hb : x[(s 9).val]? = some b := by
      have hh := congrArg List.head? atTail
      simpa only [List.head?_drop, List.head?_cons] using hh
    let t := Function.update s 4 (s 9)
    have ht9 : t 9 = s 9 := Function.update_of_ne (by decide) _ _
    have hu : (t 9).val + 1 < 2 ^ x.length.size := by
      rw [ht9]
      exact lt_of_le_of_lt hlt (Nat.lt_size_self _)
    let u := Function.update t 9 (⟨_, hu⟩ : Word x)
    have hu9 : (u 9).val = (s 9).val + 1 := by simp [u, ht9]
    have hh : x.drop (u 9).val = tail := by rw [hu9, ← List.tail_drop, atTail]; rfl
    obtain ⟨z, rest, hz, frame⟩ := ih (graphScan.step q b) u hh (by rw [hu9]; omega)
    refine
      ⟨z,
        .next (j := graphScan.step q b) (t := u)
          (seq_runs (load_runs 9 4 (by decide) s) ?_) rest,
        hz, ?_⟩
    · rw [hb]
      exact
        seq_runs (F := fun _ => pureP (Sum.inl (β := Bool) (graphScan.step q b)))
          (bump_runs t 9 hu) (ret_runs 4 _ u)
    · intro i h9 h4; rw [frame i h9 h4]; simp [u, t, h9, h4]

private theorem straight_acc {R : ℕ} {L : Type} {x : List Bool} {code : L → Op R L}
    {c d : L × Store R x} (h : Straight code x c d) : HighAcc code c ↔ HighAcc code d := by
  induction h with
  | refl => rfl
  | @head c d _ hs _ ih =>
    refine Iff.trans ?_ ih
    constructor
    · rintro ⟨z, hr, ha⟩
      rcases hr.cases_head with he | ⟨u, ⟨v, hv⟩, hrest⟩
      · subst z; have h0 := hs 0; rw [ha] at h0; contradiction
      · obtain rfl := Option.some.inj (hv.symm.trans (hs v)); exact ⟨_, hrest, ha⟩
    · rintro ⟨z, hr, ha⟩; exact ⟨z, hr.head ⟨0, hs 0⟩, ha⟩

private theorem walkTm_accepts (x : List Bool) :
    (∃ p : walkTM.ComputationPath x, p.last.Halted ∧ p.last.output = [true]) ↔
      x ≠ [] ∧
        HighAcc (x := x) (closeProg walkProg) (.inl walkProg.enter, fun _ => 0) := by
  unfold walkTM
  rw [compile_accepts_iff]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨z, hr, hz⟩
    obtain ⟨n, hp⟩ := hr.relatesInSteps
    exact lowSound _ _ _ 1 z n hp hz
  · exact lowComplete _ _ _ 1

private abbrev GraphInst :=
  ℕ × List (ℕ × ℕ) × ℕ × ℕ

private theorem walk_no_malformed {x : List Bool}
    (bad : bitDecode (α := GraphInst) x = none) :
    ¬∃ p : walkTM.ComputationPath x, p.last.Halted ∧ p.last.output = [true] := by
  rintro h
  obtain ⟨_, hc⟩ := (walkTm_accepts x).mp h
  let s : Store 27 x := fun _ => 0
  obtain ⟨t, hr, _, _⟩ :=
    validate_loop x x graphScan.start s (by simp [s]) (by simp [s])
  have hz : graphScan.check x = false := by rw [graphScan_ok, bad]; rfl
  change graphScan.accept (x.foldl graphScan.step graphScan.start) = false at hz
  rw [hz] at hr
  have full : walkProg.Runs s false t := seq_runs (iter_runs hr) (ret_runs 4 false t)
  have hh := full _ (closeProg walkProg) Sum.inl Sum.inr (fun _ => rfl)
  obtain ⟨z, hpath, hacc⟩ := (straight_acc hh).mp hc
  rcases hpath.cases_head with he | ⟨u, ⟨_, hv⟩, _⟩
  · subst z; contradiction
  · contradiction

private abbrev Raw :=
  List Bool

private abbrev RawEdge :=
  Raw × Raw

private def pairWire (e : RawEdge) :=
  delimit e.1 ++ e.2

private def edgeWire (E : List RawEdge) :=
  E.flatMap (fun e => delimit (pairWire e))

private def wire (n s t : Raw) (E : List RawEdge) :=
  delimit n ++ (delimit (edgeWire E) ++ (delimit s ++ t))

private def valueEdge (e : RawEdge) :=
  (Computability.decodeNat e.1, Computability.decodeNat e.2)

private theorem blocks_wire (m : ℕ) (x : Raw) (blocks : List Raw)
    (hb : undelimitBlocksAux m x = some blocks) : x = blocks.flatMap delimit := by
  induction m generalizing x blocks with
  | zero => cases x <;> simp_all [undelimitBlocksAux]
  | succ m ih =>
    cases x with
    | nil =>
      simpa [undelimitBlocksAux] using
        congrArg (Option.map (List.flatMap delimit)) hb |>.symm
    | cons b
      x =>
      change
        ((undelimit (b :: x)).bind fun p => (undelimitBlocksAux m p.2).map (p.1 :: ·)) =
          _ at hb
      obtain ⟨⟨a, r⟩, hu, hz⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨l, hr, rfl⟩ := Option.map_eq_some_iff.mp hz
      rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu, ih r l hr]; rfl

private theorem edges_raw (bs : List Raw) (es : List (ℕ × ℕ))
    (h : bs.mapM bitDecode = some es) :
    ∃ E : List RawEdge, bs = E.map pairWire ∧ es = E.map valueEdge := by
  induction bs generalizing es with
  | nil => exact ⟨[], rfl, by simpa using h.symm⟩
  | cons b bs ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hf : bitDecode (α := ℕ × ℕ) b with
    | none => simp [hf] at h
    | some e =>
      cases ht : bs.mapM (bitDecode (α := ℕ × ℕ)) with
      | none => simp [hf, ht] at h
      | some
        et =>
        obtain ⟨ep, er, hb, hn, hm⟩ :=
          Cslib.Complexity.PolynomialEncoding.decoded_pair_parts (a := e.1) (b := e.2)
            hf
        obtain ⟨E, hb', he'⟩ := ih et ht
        have hval : e = valueEdge (ep, er) :=
          Prod.ext (Option.some.inj hn).symm (Option.some.inj hm).symm
        refine ⟨(ep, er) :: E, by simp [pairWire, hb, hb'], ?_⟩
        have he : e :: et = es := by simpa [hf, ht] using h
        simp [← he, hval, he']

private theorem decode_raw {x : Raw} {n s t : ℕ} {E : List (ℕ × ℕ)}
    (h : bitDecode x = some (n, E, s, t)) :
    ∃ nr sr tr : Raw,
      ∃ es : List RawEdge,
        x = wire nr sr tr es ∧
          n = Computability.decodeNat nr ∧
            s = Computability.decodeNat sr ∧
              t = Computability.decodeNat tr ∧ E = es.map valueEdge := by
  obtain ⟨nr, r, hx, hn, h₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  obtain ⟨ew, r', hr, hE, h₂⟩ :=
    Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h₁
  obtain ⟨sr, tr, hr', hs, ht⟩ :=
    Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h₂
  change (undelimitBlocks ew).bind (List.mapM bitDecode) = _ at hE
  obtain ⟨bs, hbs, hv⟩ := Option.bind_eq_some_iff.mp hE
  obtain ⟨es, he, hs'⟩ := edges_raw bs E hv
  exact
    ⟨nr, sr, tr, es, by
      rw [hx, hr, hr', blocks_wire _ ew bs hbs, he]
      simp [wire, edgeWire, List.flatMap_map], (Option.some.inj hn).symm,
      (Option.some.inj hs).symm, (Option.some.inj ht).symm, hs'⟩

private structure Slice (x : Raw) (q d : ℕ) (w : Raw) : Prop where
  bound : q + d * w.length ≤ x.length
  read : ∀ i (h : i < w.length), x[q + d * i + (d - 1)]? = some w[i]

private theorem Slice.start (x : Raw) : Slice x 0 1 x :=
  ⟨by simp, fun i h => by simp [List.getElem?_eq_getElem h]⟩

private theorem Slice.left {x a b : Raw} {q d : ℕ} (h : Slice x q d (a ++ b)) :
    Slice x q d a := by
  have hb := h.bound; simp only [List.length_append, Nat.mul_add] at hb
  refine ⟨by omega, fun i hi => ?_⟩
  exact (h.read i (by simp; omega)).trans (congrArg some (List.getElem_append_left hi))

private theorem Slice.right {x a b : Raw} {q d : ℕ} (h : Slice x q d (a ++ b)) :
    Slice x (q + d * a.length) d b := by
  refine ⟨by simpa [Nat.mul_add, Nat.add_assoc] using h.bound, fun i hi => ?_⟩
  have g := h.read (a.length + i) (by simpa using hi)
  simpa [Nat.mul_add, Nat.add_assoc,
    List.getElem_append_right (Nat.le_add_right _ _)] using g

private theorem Slice.tail {x : Raw} {q d : ℕ} {b : Bool} {w : Raw}
    (h : Slice x q d (b :: w)) : Slice x (q + d) d w := by
  simpa using (Slice.right (a := [b]) h)

private theorem Slice.payload {x w : Raw} {q d : ℕ} (hd : 0 < d)
    (h : Slice x q d (delimit w)) : Slice x q (2 * d) w := by
  have hb := h.bound; rw [length_delimit] at hb
  refine ⟨by nlinarith only [hb], ?_⟩
  intro i hi
  have bit (v : Raw) (j : ℕ) (hj : j < v.length) :
    (delimit v)[2 * j + 1]? = some v[j] := by
    induction v generalizing j with
    | nil => simp at hj
    | cons b v ih =>
      cases j with
      | zero => rfl
      | succ j =>
        simpa only [Nat.mul_succ, delimit, List.getElem?_cons_succ,
          List.getElem_cons_succ] using ih j (by simpa using hj)
  have hj : 2 * i + 1 < (delimit w).length := by rw [length_delimit]; omega
  have hx := h.read (2 * i + 1) hj
  rw [← List.getElem?_eq_getElem hj, bit w i hi] at hx
  have he : q + (2 * d) * i + (2 * d - 1) = q + d * (2 * i + 1) + (d - 1) := by
    rw [Nat.mul_add, Nat.mul_one, show 2 * d * i = d * (2 * i) by ring]; omega
  rwa [he]

private abbrev Mem (x : Raw) :=
  Store 27 x

private abbrev V {x : Raw} (s : Mem x) (i : Reg) :=
  (s i).val

private def put {x : Raw} (s : Mem x) (i : Reg) (v : ℕ) : Mem x :=
  Function.update s i (Fin.ofNat _ v)

private theorem put_self {x : Raw} (s : Mem x) (i : Reg) (v : ℕ)
    (h : v < 2 ^ x.length.size) : V (put s i v) i = v := by
  simp [V, put, Fin.ofNat, Nat.mod_eq_of_lt h]

private theorem put_ne {x : Raw} {s : Mem x} {i j : Reg} {v : ℕ} (h : j ≠ i) :
    put s i v j = s j :=
  Function.update_of_ne h _ _

private abbrev Keeps {x : Raw} (mods : List Reg) (s t : Mem x) :=
  ∀ j, j ∉ mods → t j = s j

private abbrev Fits (x : Raw) (z : ℕ) :=
  z < 2 ^ x.length.size

private theorem fits_le {x : Raw} {z : ℕ} (h : z ≤ x.length) : Fits x z :=
  lt_of_le_of_lt h (Nat.lt_size_self _)

private theorem copy_runs {x : Raw} (s : Mem x) (a b : Reg) :
    (copyP a b).Runs s () (Function.update s b (s a)) :=
  atom_runs fun _ _ => rfl

private theorem add_put {x : Raw} (s : Mem x) (a : Reg) (d v : ℕ) (he : V s a + d = v)
    (hv : Fits x v) : (addP a d).Runs s () (put s a v) := by
  subst v
  have h := add_runs a s d hv
  convert h using 2
  apply congrArg (Function.update s a); apply Fin.ext
  simp [Fin.ofNat, Nat.mod_eq_of_lt hv]

private theorem bump_put {x : Raw} (s : Mem x) (a : Reg) (v : ℕ) (he : V s a + 1 = v)
    (hv : Fits x v) : (bumpP a).Runs s () (put s a v) := by
  subst v
  have h := bump_runs s a hv
  convert h using 2
  apply congrArg (Function.update s a); apply Fin.ext
  simp [Fin.ofNat, Nat.mod_eq_of_lt hv]

private abbrev markStore {x : Raw} (s : Mem x) (first : Bool) (lo hi : Reg) :=
  let z := Function.update s hi (s 5)
  if first then Function.update z lo (z 5) else z

private theorem mark_runs {x : Raw} (s : Mem x) (first : Bool) (lo hi : Reg) :
    (mark first 5 lo hi).Runs s () (markStore s first lo hi) := by
  cases first
  · exact seq_runs (copy_runs s 5 hi) (ret_runs 4 () _)
  · exact seq_runs (copy_runs s 5 hi) (copy_runs _ 5 lo)

private abbrev DistSlots (lo hi : Reg) :=
  7 ≤ lo.val ∧ 7 ≤ hi.val ∧ lo ≠ hi

private theorem frame_true {x : Raw} (s : Mem x) (d : ℕ) (hd : 0 < d) (lo hi : Reg)
    (slots : DistSlots lo hi) (first : Bool) (bound : V s 5 + 2 * d ≤ x.length)
    (bit : x[V s 5 + (d - 1)]? = some true) :
    ∃ t,
      (frameBody d lo hi first).Runs s (.inl false) t ∧
        V t 5 = V s 5 + 2 * d ∧
          V t hi = V s 5 + 2 * d - 1 ∧
            V t lo = (if first then V s 5 + 2 * d - 1 else V s lo) ∧
              Keeps [4, 5, 6, lo, hi] s t := by
  obtain ⟨hl, hh, lh⟩ := slots
  have no45 : (5 : Reg) ≠ 4 := by decide
  have lo4 : lo ≠ 4 := fun he => by subst lo; contradiction
  have lo5 : lo ≠ 5 := fun he => by subst lo; contradiction
  have lo6 : lo ≠ 6 := fun he => by subst lo; contradiction
  have hi5 : hi ≠ 5 := fun he => by subst hi; contradiction
  let b := V s 5
  let i := b + (d - 1)
  let j := b + 2 * d - 1
  let k := b + 2 * d
  have fi : Fits x i := fits_le (by dsimp [i, b]; omega)
  have fj : Fits x j := fits_le (by dsimp [j, b]; omega)
  have fk : Fits x k := fits_le bound
  let s₁ := Function.update s 6 (s 5)
  let s₂ := put s₁ 5 i
  let s₃ := Function.update s₂ 4 (s₂ 5)
  let s₄ := put s₃ 5 j
  let s₅ := markStore s₄ first lo hi
  let t := put s₅ 5 k
  have vi : V s₂ 5 = i := put_self _ _ _ fi
  have vj : V s₄ 5 = j := put_self _ _ _ fj
  have v₅ : V s₅ 5 = j := by
    cases first <;>
      simpa [V, s₅, markStore, Function.update_of_ne (Ne.symm hi5),
        Function.update_of_ne (Ne.symm lo5)] using vj
  refine
    ⟨t,
      seq_runs (copy_runs s 5 6)
        (seq_runs (add_put s₁ 5 (d - 1) i (by simp [V, s₁, i, b]) fi)
          (seq_runs (load_runs 5 4 no45 s₂) ?_)),
      put_self _ _ _ fk, ?_, ?_, ?_⟩
  · change (s₂ 5).val = i at vi
    rw [vi, show x[i]? = some true from bit]
    apply
      seq_runs
        (add_put s₃ 5 d j
          (by simp only [V, s₃, Function.update_of_ne no45, vi]; dsimp [i, j]; omega)
          fj)
    exact
      seq_runs (mark_runs _ first lo hi)
        (seq_runs (F := fun _ => pureP (Sum.inl (β := Phase) false))
          (bump_put s₅ 5 k (by rw [v₅]; dsimp [j, k]; omega) fk) (ret_runs 4 _ t))
  · cases first <;>
      simpa only [V, t, put_ne hi5, s₅, markStore, Bool.false_eq_true, ite_false,
        ite_true, Function.update_of_ne (Ne.symm lh), Function.update_self] using vj
  · cases first <;>
      simp only [V, markStore, Bool.false_eq_true, ↓reduceIte, Fin.isValue, put_ne lo5,
        ne_eq, lh, not_false_eq_true, Function.update_of_ne, Function.update_of_ne lo4,
        Function.update_of_ne lo6, t, s₅, s₄, s₃, s₂, s₁,
        Function.update_of_ne (Ne.symm hi5), Function.update_self]
    exact vj
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨h4, h5, h6, hlo, hhi⟩
    cases first <;> simp [t, s₅, markStore, s₄, s₃, s₂, s₁, put_ne h5, h4, h6, hlo, hhi]

private theorem frame_false {x : Raw} (s : Mem x) (d : ℕ) (hd : 0 < d) (lo hi : Reg)
    (first : Bool) (bound : V s 5 + d ≤ x.length)
    (bit : x[V s 5 + (d - 1)]? = some false) :
    ∃ t,
      (frameBody d lo hi first).Runs s (.inr (if first then .ended else .raw)) t ∧
        V t 5 = V s 5 + d ∧ t 6 = s 5 ∧ Keeps [4, 5, 6] s t := by
  let i := V s 5 + (d - 1)
  let j := V s 5 + d
  have fi : Fits x i := fits_le (by dsimp [i]; omega)
  have fj : Fits x j := fits_le bound
  let s₁ := Function.update s 6 (s 5)
  let s₂ := put s₁ 5 i
  let s₃ := Function.update s₂ 4 (s₂ 5)
  let t := put s₃ 5 j
  have vi : (s₂ 5).val = i := put_self _ _ _ fi
  refine
    ⟨t,
      seq_runs (copy_runs s 5 6)
        (seq_runs (add_put s₁ 5 (d - 1) i rfl fi)
          (seq_runs (load_runs 5 4 (by decide) s₂) ?_)),
      put_self _ _ _ fj, ?_, ?_⟩
  · rw [vi, show x[i]? = some false from bit]
    exact
      seq_runs (F := fun _ =>
        pureP (Sum.inr (α := Bool) (if first then Phase.ended else Phase.raw)))
        (bump_put s₃ 5 j (by change (s₂ 5).val + 1 = j; rw [vi]; dsimp [i, j]; omega)
          fj)
        (ret_runs 4 _ t)
  · simp [t, s₃, s₂, s₁, put_ne (by decide : (6 : Reg) ≠ 5)]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases hr with ⟨h4, h5, h6⟩
    simp [t, s₃, s₂, s₁, put_ne h5, h4, h6]

private def lowEndpoint (q d : ℕ) (w : Raw) :=
  if w.isEmpty then q else q + d - 1

private def highEndpoint (q d : ℕ) (w : Raw) :=
  if w.isEmpty then q else q + d * w.length - 1

private structure Marked {x : Raw} (s : Mem x) (lo hi : Reg) (base stride : ℕ)
    (w : Raw) : Prop where
  low : V s lo = lowEndpoint base stride w
  high : V s hi = highEndpoint base stride w

private theorem frame_loop {x : Raw} (w : Raw) (base d : ℕ) (hd : 0 < d)
    (sl : Slice x base d (delimit w)) (lo hi : Reg) (hs : DistSlots lo hi)
    (first : Bool) (s : Mem x) (hc : V s 5 = base) :
    ∃ t,
      LoopRun (frameBody d lo hi) first s (if first && w.isEmpty then .ended else .raw)
          t ∧
        V t 5 = base + d * (2 * w.length + 1) ∧
          V t 6 = base + (2 * d) * w.length ∧
            V t lo = (if first && !w.isEmpty then base + 2 * d - 1 else V s lo) ∧
              V t hi = (if w.isEmpty then V s hi else base + (2 * d) * w.length - 1) ∧
                Keeps [4, 5, 6, lo, hi] s t := by
  induction w generalizing base first s with
  | nil =>
    have bound := sl.bound
    have bit := sl.read 0 (by simp [delimit])
    change x[base + d * 0 + (d - 1)]? = some false at bit
    obtain ⟨t, hr, h5, h6, hf⟩ :=
      frame_false s d hd lo hi first (by simpa [hc, delimit] using bound)
        (by simpa [hc] using bit)
    have outside (i : Reg) (hi : 7 ≤ i.val) : i ∉ ([4, 5, 6] : List Reg) := by
      intro he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> contradiction
    have hlo := outside lo hs.1
    have hhi := outside hi hs.2.1
    refine
      ⟨t, by simpa using LoopRun.done hr, by simpa [hc] using h5, by simp [V, h6, hc],
        by simp [V, hf lo hlo], by simp [V, hf hi hhi], ?_⟩
    intro r h; exact hf r (by simp_all)
  | cons b w ih =>
    have bound := sl.bound
    rw [length_delimit, List.length_cons] at bound
    have bit := sl.read 0 (by simp [delimit])
    change x[base + d * 0 + (d - 1)]? = some true at bit
    have newBound : V s 5 + 2 * d ≤ x.length := by
      rw [hc]
      nlinarith only [bound, Nat.zero_le (d * w.length)]
    obtain ⟨t, step, h5, hhi, hlo, hf⟩ :=
      frame_true s d hd lo hi hs first newBound (by simpa [hc] using bit)
    have nextView : Slice x (base + 2 * d) d (delimit w) := by
      convert sl.tail.tail using 1; omega
    obtain ⟨u, rest, h5', h6', hlo', hhi', hf'⟩ :=
      ih (base + 2 * d) nextView false t (by simpa [hc] using h5)
    refine
      ⟨u, by simpa using LoopRun.next step rest, ?_, ?_, ?_, ?_, fun r h =>
        (hf' r h).trans (hf r h)⟩
    · simp only [List.length_cons] at *; rw [h5']; ring
    · simp only [List.length_cons]; rw [h6']; ring
    · cases first <;> simp_all
    · cases w <;> simp_all [Nat.mul_add]; omega

private def initMark {x : Raw} (s : Mem x) (lo hi : Reg) :=
  let s₁ := Function.update s lo (s 5)
  Function.update s₁ hi (s₁ 5)

private theorem initMark_spec {x : Raw} (s : Mem x) (lo hi : Reg)
    (h : DistSlots lo hi) :
    let t := initMark s lo hi
    t 5 = s 5 ∧ t lo = s 5 ∧ t hi = s 5 ∧ Keeps [lo, hi] s t := by
  obtain ⟨hl, hh, hne⟩ := h
  have l5 : (5 : Reg) ≠ lo := fun he => by subst lo; contradiction
  have h5 : (5 : Reg) ≠ hi := fun he => by subst hi; contradiction
  simp only [initMark, Function.update_self, Function.update_of_ne hne,
    Function.update_of_ne h5, Function.update_of_ne l5, true_and]
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Function.update_of_ne hr.1, Function.update_of_ne hr.2]

private theorem frame_runs {x : Raw} (w : Raw) (base d : ℕ) (hd : 0 < d)
    (sl : Slice x base d (delimit w)) (lo hi : Reg) (hs : DistSlots lo hi) (s : Mem x)
    (hc : V s 5 = base) :
    ∃ t,
      (frameP d lo hi).Runs s (initialPhase w) t ∧
        V t 5 = base + d * (delimit w).length ∧
          V t 6 = base + (2 * d) * w.length ∧
            Marked t lo hi base (2 * d) w ∧ Keeps [4, 5, 6, lo, hi] s t := by
  let t := initMark s lo hi
  obtain ⟨h5, hl, hh, hf⟩ := initMark_spec s lo hi hs
  obtain ⟨u, hr, hu5, hu6, hlo, hhi, hu⟩ :=
    frame_loop w base d hd sl lo hi hs true t (by simpa [V, t, h5] using hc)
  refine
    ⟨u, seq_runs (copy_runs s 5 lo) (seq_runs (copy_runs _ 5 hi) (iter_runs hr)), by
      simpa using hu5, hu6, ⟨?_, ?_⟩, ?_⟩
  · cases w <;> simp_all [lowEndpoint, V, t]
  · cases w <;> simp_all [highEndpoint, V, t]
  · intro r h; exact (hu r h).trans (hf r (by simp_all))

private theorem plain_step {x : Raw} (s : Mem x) (d : ℕ) (hd : 0 < d)
    (lo hi limit : Reg) (hs : DistSlots lo hi) (first : Bool)
    (bound : V s 5 + d ≤ x.length) (ne : s 5 ≠ s limit) :
    ∃ t,
      (plainBody d limit lo hi first).Runs s (.inl false) t ∧
        V t 5 = V s 5 + d ∧
          V t hi = V s 5 + d - 1 ∧
            V t lo = (if first then V s 5 + d - 1 else V s lo) ∧
              Keeps [5, lo, hi] s t := by
  obtain ⟨hl, hh, lh⟩ := hs
  have lo5 : lo ≠ 5 := fun he => by subst lo; contradiction
  have hi5 : hi ≠ 5 := fun he => by subst hi; contradiction
  let i := V s 5 + (d - 1)
  let k := V s 5 + d
  have fi : Fits x i := fits_le (by dsimp [i]; omega)
  have fk : Fits x k := fits_le bound
  let a := put s 5 i
  let b := markStore a first lo hi
  let t := put b 5 k
  have ha : V a 5 = i := put_self _ _ _ fi
  have hb : V b 5 = i := by
    cases first <;>
      simpa [V, b, markStore, Function.update_of_ne (Ne.symm hi5),
        Function.update_of_ne (Ne.symm lo5)] using ha
  have hik : i = V s 5 + d - 1 := by dsimp [i]; omega
  refine ⟨t, seq_runs (eq_runs 5 limit s) ?_, put_self _ _ _ fk, ?_, ?_, ?_⟩
  · rw [decide_eq_false ne]
    exact
      seq_runs (add_put s 5 (d - 1) i rfl fi)
        (seq_runs (mark_runs a first lo hi)
          (seq_runs (F := fun _ => pureP (Sum.inl (β := Phase) false))
            (bump_put b 5 k (by rw [hb]; dsimp [i, k]; omega) fk) (ret_runs 4 _ t)))
  · cases first <;>
      simpa only [V, t, put_ne hi5, b, markStore, Bool.false_eq_true, ite_false,
        ite_true, Function.update_of_ne (Ne.symm lh), Function.update_self] using
        ha.trans hik
  · cases first <;>
      simp only [V, markStore, Bool.false_eq_true, ↓reduceIte, Fin.isValue, put_ne lo5,
        ne_eq, lh, not_false_eq_true, Function.update_of_ne, t, b, a,
        Function.update_of_ne (Ne.symm hi5), Function.update_self]
    exact ha.trans hik
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h5, hlo, hhi⟩ := hr
    cases first <;> simp [t, put_ne h5, b, markStore, hhi, hlo, a]

private theorem plain_loop {x : Raw} (k base d : ℕ) (hd : 0 < d)
    (bound : base + d * k ≤ x.length) (lo hi limit : Reg) (hs : DistSlots lo hi)
    (safe : limit ∉ [5, lo, hi]) (first : Bool) (s : Mem x) (hc : V s 5 = base)
    (hEnd : V s limit = base + d * k) :
    ∃ t,
      LoopRun (plainBody d limit lo hi) first s
          (if first && (k == 0) then .ended else .raw) t ∧
        V t 5 = base + d * k ∧
          V t lo = (if first && (k != 0) then base + d - 1 else V s lo) ∧
            V t hi = (if k = 0 then V s hi else base + d * k - 1) ∧
              Keeps [5, lo, hi] s t := by
  induction k generalizing base first s with
  | zero =>
    have he : s 5 = s limit := Fin.ext (by simpa [hc] using hEnd.symm)
    refine
      ⟨s, .done (seq_runs (eq_runs 5 limit s) ?_), by simpa using hc, by simp, by simp,
        fun _ _ => rfl⟩
    rw [decide_eq_true he]; cases first <;> exact ret_runs 4 _ s
  | succ k ih =>
    rw [Nat.mul_succ] at bound hEnd
    have ne : s 5 ≠ s limit := fun he => by
      have he' := congrArg Fin.val he
      change V s 5 = V s limit at he'; omega
    obtain ⟨t, step, h5, hhi, hlo, hf⟩ :=
      plain_step s d hd lo hi limit hs first (by rw [hc]; omega) ne
    have hEnd' : V t limit = base + d + d * k := by
      dsimp [V]; rw [hf limit safe]
      change V s limit = _; omega
    obtain ⟨u, rest, h5', hlo', hhi', hu⟩ :=
      ih (base + d) (by omega) false t (by rwa [hc] at h5) hEnd'
    refine
      ⟨u, by simpa using LoopRun.next step rest, ?_, ?_, ?_, fun j hj =>
        (hu j hj).trans (hf j hj)⟩
    · rw [h5']; ring
    · cases first <;> simp_all
    · cases k <;> simp_all [Nat.mul_succ]; omega

private theorem plain_runs {x : Raw} (w : Raw) (base d : ℕ) (hd : 0 < d)
    (sl : Slice x base d w) (lo hi limit : Reg) (hs : DistSlots lo hi)
    (safe : limit ∉ [5, lo, hi]) (s : Mem x) (hc : V s 5 = base)
    (hEnd : V s limit = base + d * w.length) :
    ∃ t,
      (plainP d limit lo hi).Runs s (initialPhase w) t ∧
        V t 5 = base + d * w.length ∧ Marked t lo hi base d w ∧ Keeps [5, lo, hi] s t := by
  let t := initMark s lo hi
  obtain ⟨h5, hl, hh, hf⟩ := initMark_spec s lo hi hs
  have hEnd' : V t limit = base + d * w.length := by
    dsimp [V, t]
    rw [hf limit (by simp_all)]; exact hEnd
  obtain ⟨u, hr, hu5, hlo, hhi, hu⟩ :=
    plain_loop w.length base d hd sl.bound lo hi limit hs safe true t
      (by simpa [V, t, h5] using hc) hEnd'
  have hp :
    (if true && (w.length == 0) then Phase.ended else Phase.raw) = initialPhase w := by
    cases w <;> rfl
  rw [hp] at hr
  refine
    ⟨u, seq_runs (copy_runs s 5 lo) (seq_runs (copy_runs _ 5 hi) (iter_runs hr)), hu5,
      ⟨?_, ?_⟩, ?_⟩
  · cases w <;> simp_all [lowEndpoint, V, t]
  · cases w <;> simp_all [highEndpoint, V, t]
  · intro r h; exact (hu r h).trans (hf r (by simp_all))

private structure Location where
  base : ℕ
  stride : ℕ
  bits : Raw

private abbrev Location.On (l : Location) (x : Raw) :=
  0 < l.stride ∧ Slice x l.base l.stride l.bits

private abbrev Location.Held (l : Location) {x : Raw} (s : Mem x) (lo hi : Reg) :=
  Marked s lo hi l.base l.stride l.bits

private theorem loc_read {x : Raw} {l : Location} (h : l.On x) {s : Mem x} {lo hi : Reg}
    (m : l.Held s lo hi) (i : ℕ) (h₁ : i < l.bits.length) :
    x[V s lo + l.stride * i]? = some l.bits[i] := by
  have hn : l.bits.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (by intro he; simp [he] at h₁)
  rw [m.low, lowEndpoint, hn]; simp only [Bool.false_eq_true, ite_false]
  have hp := h.1
  convert h.2.read i h₁ using 2; omega

private theorem loc_last {x : Raw} {l : Location} (h : l.On x) {s : Mem x} {lo hi : Reg}
    (m : l.Held s lo hi) : V s hi = V s lo + l.stride * (l.bits.length - 1) := by
  rw [m.high, m.low]
  cases hw : l.bits with
  | nil => simp [highEndpoint, lowEndpoint]
  | cons b
    w =>
    simp only [highEndpoint, lowEndpoint, List.isEmpty_cons, Bool.false_eq_true,
      ite_false, List.length_cons, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
    have := h.1; omega

private def setupCmp {x : Raw} (s : Mem x) (a al b bl : Reg) :=
  let s₁ := Function.update s 0 (s a)
  let s₂ := Function.update s₁ 1 (s₁ al)
  let s₃ := Function.update s₂ 2 (s₂ b)
  Function.update s₃ 3 (s₃ bl)

private theorem cmpSetup_spec {x : Raw} (s : Mem x) (a al b bl : Reg) (sal : 5 ≤ al.val)
    (sb : 5 ≤ b.val) (sbl : 5 ≤ bl.val) :
    let t := setupCmp s a al b bl
    t 0 = s a ∧
      t 1 = s al ∧ t 2 = s b ∧ t 3 = s bl ∧ ∀ i : Reg, 5 ≤ i.val → t i = s i := by
  have ne (u : Reg) (hu : 5 ≤ u.val) : u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 2 ∧ u ≠ 3 := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst u <;>
      contradiction
  obtain ⟨ha, _, _, _⟩ := ne al sal
  obtain ⟨hb0, hb1, _, _⟩ := ne b sb
  obtain ⟨hd0, hd1, hd2, _⟩ := ne bl sbl
  simp only [setupCmp, Fin.isValue, Function.update_of_ne ha, Function.update_of_ne hb1,
    Function.update_of_ne hb0, Function.update_of_ne hd2, Function.update_of_ne hd1,
    Function.update_of_ne hd0, ne_eq, Fin.reduceEq, not_false_eq_true,
    Function.update_of_ne, zero_ne_one, Function.update_self, true_and]
  intro i hi; obtain ⟨h0, h1, h2, h3⟩ := ne i hi; simp [h0, h1, h2, h3]

private theorem compare_runs {x : Raw} (s : Mem x) {l m : Location} (ls : l.On x)
    (ms : m.On x) (a al b bl : Reg) (sal : 5 ≤ al.val) (sb : 5 ≤ b.val)
    (sbl : 5 ≤ bl.val) (ha : l.Held s a al) (hb : m.Held s b bl) :
    ∃ t,
      (compareP a al b bl l.stride m.stride (initialPhase l.bits)
              (initialPhase m.bits)).Runs
          s (compare (Computability.decodeNat l.bits) (Computability.decodeNat m.bits))
          t ∧
        Keeps [0, 1, 2, 3, 4] s t := by
  let u := setupCmp s a al b bl
  obtain ⟨h0, h1, h2, h3, hkeep⟩ := cmpSetup_spec s a al b bl sal sb sbl
  have H0 : u (cmpSlots 0) = s a := h0
  have H1 : u (cmpSlots 1) = s al := h1
  have H2 : u (cmpSlots 2) = s b := h2
  have H3 : u (cmpSlots 3) = s bl := h3
  obtain ⟨t, cmp, frame⟩ :=
    compare_fields cmpSlots l.stride m.stride l.bits m.bits u ls.1 ms.1
      (fun i h => by rw [H0]; exact loc_read ls ha i h)
      (fun i h => by rw [H2]; exact loc_read ms hb i h)
      (by rw [H0, H1]; exact loc_last ls ha) (by rw [H2, H3]; exact loc_last ms hb)
  refine
    ⟨t,
      seq_runs (copy_runs s a 0)
        (seq_runs (copy_runs _ al 1)
          (seq_runs (copy_runs _ b 2) (seq_runs (copy_runs _ bl 3) cmp))),
      ?_⟩
  intro i hi
  simp only [Fin.isValue, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
  have hv :=
    (show ∀ z : Reg, (z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 3 ∧ z ≠ 4) → 5 ≤ z.val by decide) i hi
  exact (frame i hi.1 hi.2.2.1 hi.2.2.2.2).trans (hkeep i hv)

private theorem stop_acc {L : Type} {x : Raw} {code : L → Op 27 L} {l : L} (s : Mem x)
    (he : code l = .reject) : ¬HighAcc code (l, s) := by
  rintro ⟨z, hr, ha⟩; rcases hr.cases_head with h | ⟨u, ⟨_, h⟩, _⟩
  · subst z; simp [he] at ha
  · change tick (code l) _ _ = _ at h; rw [he] at h; contradiction

private def Crashes {A : Type} {x : Raw} (P : Cmd A) (s : Mem x) :=
  ∀ (T : Type) (code : T → Op 27 T) (e : P.Lab → T) (k : A → T),
    (∀ j, code (e j) = P.emit e k j) → ¬HighAcc code (e P.enter, s)

private theorem stop_crashes {x : Raw} {A : Type} (s : Mem x) :
    Crashes (stopP (A := A)) s := fun _ _ _ _ he => stop_acc s (he ())

private theorem seq_crashes {A B : Type} [Finite A] {P : Cmd A} {F : A → Cmd B}
    {x : Raw} {s t : Mem x} {a : A} (h : P.Runs s a t) (hb : Crashes (F a) t) :
    Crashes (seqP P F) s := by
  intro T code e k he
  change ¬HighAcc code (e (.inl P.enter), s)
  rw [straight_acc (h T code _ _ (fun j => he (.inl j)))]
  exact hb T code _ k (fun i => he (.inr ⟨a, i⟩))

private theorem pass_iter {I A : Type} [Finite I] {P : I → Cmd (I ⊕ A)} {x : Raw}
    {s t u : Mem x} {i j : I} {a : A} (h : (P i).Runs s (.inl j) t)
    (hg : (iterP P j).Runs t a u) : (iterP P i).Runs s a u := by
  intro T code e k he
  exact
    Straight.trans
      (h T code _ (Sum.elim (fun j => e ⟨j, (P j).enter⟩) k) (fun l => he ⟨i, l⟩))
      (hg T code e k he)

private theorem dead_iter {I A : Type} [Finite I] {P : I → Cmd (I ⊕ A)} {x : Raw}
    {s t : Mem x} {i j : I} (h : (P i).Runs s (.inl j) t) (hg : Crashes (iterP P j) t) :
    Crashes (iterP P i) s := by
  intro T code e k he
  change ¬HighAcc code (e ⟨i, (P i).enter⟩, s)
  rw [straight_acc
      (h T code _ (Sum.elim (fun j => e ⟨j, (P j).enter⟩) k) (fun l => he ⟨i, l⟩))]
  exact hg T code e k he

private theorem abort_iter {I A : Type} [Finite I] {P : I → Cmd (I ⊕ A)} {x : Raw}
    {s : Mem x} {i : I} (h : Crashes (P i) s) : Crashes (iterP P i) s :=
  fun T code e k he =>
  h T code (fun l => e ⟨i, l⟩) (Sum.elim (fun j => e ⟨j, (P j).enter⟩) k)
    (fun l => he ⟨i, l⟩)

private def nextEdge (b : ℕ) (e : RawEdge) :=
  b + 2 * (delimit (pairWire e)).length

private def pickAt (target : ℕ) : ℕ → List RawEdge → Option RawEdge
  | _, [] => none
  | b, e :: es => if b = target then some e else pickAt target (nextEdge b e) es

private theorem next_gt (b : ℕ) (e : RawEdge) : b < nextEdge b e := by simp [nextEdge]

private theorem pick_sound {x : Raw} (es : List RawEdge) {b z : ℕ}
    (sl : Slice x b 2 (edgeWire es)) {e : RawEdge} (h : pickAt z b es = some e) :
    e ∈ es ∧ Slice x z 2 (delimit (pairWire e)) := by
  induction es generalizing b with
  | nil => contradiction
  | cons a es
    ih =>
    change Slice x b 2 (delimit (pairWire a) ++ edgeWire es) at sl
    rw [pickAt] at h; split at h
    · rename_i he; subst z; cases h; exact ⟨List.mem_cons_self, sl.left⟩
    · obtain ⟨hm, hw⟩ := ih sl.right h; exact ⟨List.mem_cons_of_mem _ hm, hw⟩

private theorem pick_complete {x : Raw} (es : List RawEdge) {b : ℕ}
    (sl : Slice x b 2 (edgeWire es)) {e : RawEdge} (he : e ∈ es) :
    ∃ z, b ≤ z ∧ z ≤ x.length ∧ pickAt z b es = some e := by
  induction es generalizing b with
  | nil => contradiction
  | cons a es
    ih =>
    change Slice x b 2 (delimit (pairWire a) ++ edgeWire es) at sl
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨b, le_rfl, (Nat.le_add_right _ _).trans sl.bound, by simp [pickAt]⟩
    · obtain ⟨z, hb, hz, hp⟩ := ih (b := nextEdge b a) sl.right he
      have hlt : b < z := (next_gt b a).trans_le hb
      exact ⟨z, hlt.le, hz, by simpa [pickAt, hlt.ne] using hp⟩

private theorem find_runs {x : Raw} (es : List RawEdge) {b : ℕ}
    (sl : Slice x b 2 (edgeWire es)) (s : Mem x) (h5 : V s 5 = b)
    (h13 : V s 13 = b + 2 * (edgeWire es).length) :
    match pickAt (V s 20) b es with
    | none => Crashes (iterP findBody ()) s
    | some _ =>
      ∃ t,
        (iterP findBody ()).Runs s () t ∧ V t 5 = V s 20 ∧ Keeps [4, 5, 6, 7, 8] s t := by
  induction es generalizing b s with
  | nil =>
    have he : s 5 = s 13 := Fin.ext (by simpa [edgeWire, h5] using h13.symm)
    apply abort_iter
    apply seq_crashes (eq_runs 5 13 s); rw [decide_eq_true he]; exact stop_crashes s
  | cons a es
    ih =>
    change Slice x b 2 (delimit (pairWire a) ++ edgeWire es) at sl
    change V s 13 = b + 2 * (delimit (pairWire a) ++ edgeWire es).length at h13
    simp only [List.length_append, Nat.mul_add] at h13
    have hlt := next_gt b a
    have ne : s 5 ≠ s 13 := fun he => by
      have he' := congrArg Fin.val he
      change V s 5 = V s 13 at he'; unfold nextEdge at hlt; omega
    rw [pickAt]
    by_cases yes : b = V s 20
    · rw [ite_eq_left yes]
      refine ⟨s, iter_runs (LoopRun.done ?_), h5.trans yes, fun _ _ => rfl⟩
      apply seq_runs (eq_runs 5 13 s); rw [decide_eq_false ne]
      apply seq_runs (eq_runs 5 20 s); rw [decide_eq_true (Fin.ext (h5.trans yes))]
      exact ret_runs 4 _ s
    · rw [ite_eq_right yes]
      obtain ⟨t, hf, ht, _, _, keep⟩ :=
        frame_runs (pairWire a) b 2 (by decide) sl.left 7 8 (by decide) s h5
      have next : (findBody ()).Runs s (.inl ()) t := by
        apply seq_runs (eq_runs 5 13 s); rw [decide_eq_false ne]
        apply seq_runs (eq_runs 5 20 s)
        rw [decide_eq_false (fun he => yes (h5.symm.trans (congrArg Fin.val he)))]
        exact seq_runs hf (ret_runs 4 _ t)
      have h13' : V t 13 = nextEdge b a + 2 * (edgeWire es).length := by
        change (t 13).val = _; rw [keep 13 (by decide)]; change V s 13 = _; rw [h13]
        dsimp [nextEdge]; omega
      have h20 : V t 20 = V s 20 := congrArg Fin.val (keep 20 (by decide))
      have hrec := ih (b := nextEdge b a) sl.right t ht h13'
      rw [h20] at hrec
      cases h : pickAt (V s 20) (nextEdge b a) es with
      | none => rw [h] at hrec; exact dead_iter next hrec
      | some e =>
        rw [h] at hrec; obtain ⟨u, hu, h5', hf'⟩ := hrec
        exact ⟨u, pass_iter next hu, h5', fun i hi => (hf' i hi).trans (keep i hi)⟩

private def fromLoc (z : ℕ) (e : RawEdge) : Location :=
  ⟨z, 8, e.1⟩

private def toLoc (z : ℕ) (e : RawEdge) : Location :=
  ⟨z + 4 * (delimit e.1).length, 4, e.2⟩

private theorem edge_locs {x : Raw} {z : ℕ} {e : RawEdge}
    (sl : Slice x z 2 (delimit (pairWire e))) : (fromLoc z e).On x ∧ (toLoc z e).On x := by
  have hs : Slice x z 4 (delimit e.1 ++ e.2) := sl.payload (by decide)
  exact
    ⟨⟨(by decide : 0 < 8), hs.left.payload (by decide)⟩, (by decide : 0 < 4), hs.right⟩

private theorem parse_edge_runs {x : Raw} (s : Mem x) {z : ℕ} {e : RawEdge}
    (h5 : V s 5 = z) (sl : Slice x z 2 (delimit (pairWire e))) :
    ∃ v,
      parseEdgeP.Runs s (initialPhase e.1, initialPhase e.2) v ∧
        (fromLoc z e).Held v 22 23 ∧
          (toLoc z e).Held v 24 25 ∧
            Keeps [4, 5, 6, 7, 8, 20, 21, 22, 23, 24, 25] s v := by
  let s₁ := Function.update s 20 (s 5)
  obtain ⟨t₁, par, _, ht6, _, keep₁⟩ :=
    frame_runs _ z 2 (by decide) sl 7 8 (by decide) s₁ (by simpa [s₁, V] using h5)
  let s₂ := Function.update t₁ 21 (t₁ 6)
  let s₃ := Function.update s₂ 5 (s₂ 20)
  have raw : Slice x z 4 (delimit e.1 ++ e.2) := sl.payload (by decide)
  have pos : V s₃ 5 = z := by
    simp only [V, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true,
      Function.update_of_ne, keep₁ 20 (by decide), Function.update_self, s₃, s₂, s₁]
    exact h5
  obtain ⟨t₂, hu, hu5, _, hul, keep₂⟩ :=
    frame_runs _ z 4 (by decide) raw.left 22 23 (by decide) s₃ pos
  have finish : V t₂ 21 = z + 4 * (delimit e.1).length + 4 * e.2.length := by
    change (t₂ 21).val = _; rw [keep₂ 21 (by decide)]; change V t₁ 6 = _
    rw [ht6]; simp [pairWire, Nat.mul_add, Nat.add_assoc]
  obtain ⟨v, hv, _, hvl, keep₃⟩ :=
    plain_runs _ _ 4 (by decide) raw.right 24 25 21 (by decide) (by decide) t₂ hu5
      finish
  refine
    ⟨v,
      seq_runs (copy_runs s 5 20)
        (seq_runs par
          (seq_runs (copy_runs t₁ 6 21)
            (seq_runs (copy_runs _ 20 5)
              (seq_runs hu (seq_runs hv (ret_runs 4 _ v)))))),
      ?_, hvl, ?_⟩
  · exact
      ⟨(congrArg Fin.val (keep₃ 22 (by decide))).trans hul.low,
        (congrArg Fin.val (keep₃ 23 (by decide))).trans hul.high⟩
  · intro i hi; rw [keep₃ i (by simp_all), keep₂ i (by simp_all)]
    have h5 : i ≠ 5 := by simp_all
    have h21 : i ≠ 21 := by simp_all
    have h20 : i ≠ 20 := by simp_all
    simp [s₃, s₂, h5, h21, keep₁ i (by simp_all), s₁, h20]

private theorem seq_crashes_left {A B : Type} [Finite A] {P : Cmd A} {F : A → Cmd B}
    {x : Raw} {s : Mem x} (h : Crashes P s) : Crashes (seqP P F) s :=
  fun T code e _k he =>
  h T code (fun l => e (.inl l)) (fun a => e (.inr ⟨a, (F a).enter⟩))
    (fun l => he (.inl l))

private abbrev EMods : List Reg :=
  [4, 5, 6, 7, 8, 20, 21, 22, 23, 24, 25]

private theorem edge_rest {x : Raw} (s : Mem x) (es : List RawEdge) (b : ℕ)
    (sl : Slice x b 2 (edgeWire es)) (hb : V s 12 = b)
    (he : V s 13 = b + 2 * (edgeWire es).length) :
    match pickAt (V s 20) b es with
    | none => Crashes edgeRest s
    | some a =>
      ∃ t,
        edgeRest.Runs s (initialPhase a.1, initialPhase a.2) t ∧
          (fromLoc (V s 20) a).Held t 22 23 ∧
            (toLoc (V s 20) a).Held t 24 25 ∧ Keeps EMods s t := by
  let r := Function.update s 5 (s 12)
  have h := find_runs es sl r (by simpa [r, V] using hb) (by simpa [r, V] using he)
  have hv : V r 20 = V s 20 := rfl
  rw [hv] at h
  cases hp : pickAt (V s 20) b es with
  | none => rw [hp] at h; exact seq_crashes (copy_runs s 12 5) (seq_crashes_left h)
  | some e =>
    rw [hp] at h; obtain ⟨t, hr, h5, hf⟩ := h
    obtain ⟨v, parse, hu, hw, hv'⟩ := parse_edge_runs t h5 (pick_sound es sl hp).2
    refine ⟨v, seq_runs (copy_runs s 12 5) (seq_runs hr parse), hu, hw, ?_⟩
    intro i hi; unfold EMods at hi
    rw [hv' i hi, hf i (by simp_all)]
    exact Function.update_of_ne (by simp_all : i ≠ 5) _ _

private theorem guess_acc {T : Type} {code : T → Op 27 T} {x : Raw} {l next : T}
    {a : Reg} (h : code l = .guess a next) (s : Mem x) :
    HighAcc code (l, s) ↔ ∃ v, HighAcc code (next, Function.update s a v) := by
  constructor
  · rintro ⟨z, hz, ha⟩; rcases hz.cases_head with he | ⟨u, ⟨v, hs⟩, hr⟩
    · subst z; simp [h] at ha
    · change tick (code l) _ _ = _ at hs; simp only [h, tick, Option.some.injEq] at hs
      subst u
      exact ⟨v, z, hr, ha⟩
  · rintro ⟨v, z, hr, ha⟩; exact ⟨z, hr.head ⟨v, by simp [h, tick]⟩, ha⟩

private theorem edge_obs {x : Raw} (s : Mem x) (es : List RawEdge) (b : ℕ)
    (sl : Slice x b 2 (edgeWire es)) (hb : V s 12 = b)
    (he : V s 13 = b + 2 * (edgeWire es).length) {T : Type} (code : T → Op 27 T)
    (e : edgeP.Lab → T) (k : Phase × Phase → T)
    (impl : ∀ l, code (e l) = edgeP.emit e k l) (post : RawEdge → Prop)
    (cont :
      ∀ (a : RawEdge),
        a ∈ es →
          ∀ (z : ℕ) (t : Mem x),
            Slice x z 2 (delimit (pairWire a)) →
              (fromLoc z a).Held t 22 23 →
                (toLoc z a).Held t 24 25 →
                  Keeps EMods s t →
                    (HighAcc code (k (initialPhase a.1, initialPhase a.2), t) ↔
                      post a)) :
    HighAcc code (e edgeP.enter, s) ↔ ∃ a ∈ es, post a := by
  let inner (j : edgeRest.Lab) := e (.inr ⟨(), j⟩)
  have hi (l) : code (inner l) = edgeRest.emit inner k l := impl (.inr ⟨(), l⟩)
  have hg : code (e edgeP.enter) = .guess 20 (inner edgeRest.enter) := impl (.inl ())
  rw [guess_acc hg]
  have key (v : Word x) :
    HighAcc code (inner edgeRest.enter, Function.update s 20 v) ↔
      ∃ a, pickAt v.val b es = some a ∧ post a := by
    let u := Function.update s 20 v
    have hr := edge_rest u es b sl (by simpa [V, u] using hb) (by simpa [V, u] using he)
    have huv : V u 20 = v.val := congrArg Fin.val (Function.update_self ..)
    rw [huv] at hr
    cases hp : pickAt v.val b es with
    | none => rw [hp] at hr; simpa using hr _ code inner k hi
    | some a =>
      rw [hp] at hr; obtain ⟨t, run, h₁, h₂, hf⟩ := hr
      have hc := straight_acc (run T code inner k hi)
      have parts := pick_sound es sl hp
      have keep : Keeps EMods s t := fun i hh =>
        (hf i hh).trans
          (Function.update_of_ne
            (fun heq => hh (heq ▸ (by decide : (20 : Reg) ∈ EMods)) : i ≠ 20) _ _)
      simpa using hc.trans (cont a parts.1 v.val t parts.2 h₁ h₂ keep)
  constructor
  · rintro ⟨v, hv⟩; obtain ⟨a, hp, ha⟩ := (key v).mp hv
    exact ⟨a, (pick_sound es sl hp).1, ha⟩
  · rintro ⟨a, ha, hp⟩; obtain ⟨z, _, hz, hs⟩ := pick_complete es sl ha
    exact
      ⟨⟨z, fits_le hz⟩, (key _).mpr ⟨a, hs, hp⟩⟩

-- Parsing and walking a graph use physical occurrences of labels.

private structure GraphRaw where
  n : Raw
  s : Raw
  t : Raw
  es : List RawEdge

private def GraphRaw.x (g : GraphRaw) :=
  wire g.n g.s g.t g.es

private def GraphRaw.eb (g : GraphRaw) :=
  (delimit g.n).length

private def GraphRaw.sb (g : GraphRaw) :=
  g.eb + (delimit (edgeWire g.es)).length

private def GraphRaw.tb (g : GraphRaw) :=
  g.sb + (delimit g.s).length

private def GraphRaw.nLoc (g : GraphRaw) : Location :=
  ⟨0, 2, g.n⟩

private def GraphRaw.sLoc (g : GraphRaw) : Location :=
  ⟨g.sb, 2, g.s⟩

private def GraphRaw.tLoc (g : GraphRaw) : Location :=
  ⟨g.tb, 1, g.t⟩

private theorem wire_parts (g : GraphRaw) :
    Slice g.x 0 1 (delimit g.n) ∧
      Slice g.x g.eb 1 (delimit (edgeWire g.es)) ∧
        Slice g.x g.sb 1 (delimit g.s) ∧ Slice g.x g.tb 1 g.t := by
  have H := Slice.start g.x
  change
    Slice g.x 0 1
      (delimit g.n ++ (delimit (edgeWire g.es) ++ (delimit g.s ++ g.t))) at H
  have H1 : Slice g.x g.eb 1 (delimit (edgeWire g.es) ++ (delimit g.s ++ g.t)) := by
    simpa [GraphRaw.eb] using H.right
  have H2 : Slice g.x g.sb 1 (delimit g.s ++ g.t) := by
    simpa [GraphRaw.sb] using H1.right
  exact ⟨H.left, H1.left, H2.left, by simpa [GraphRaw.tb] using H2.right⟩

private theorem on_input (g : GraphRaw) :
    g.nLoc.On g.x ∧ g.sLoc.On g.x ∧ g.tLoc.On g.x ∧ Slice g.x g.eb 2 (edgeWire g.es) := by
  obtain ⟨a, b, c, d⟩ := wire_parts g
  exact
    ⟨⟨Nat.zero_lt_succ _, a.payload (by decide)⟩,
      ⟨Nat.zero_lt_succ _, c.payload (by decide)⟩, ⟨Nat.zero_lt_succ _, d⟩,
      b.payload (by decide)⟩

private theorem marked_move {x : Raw} {s t : Mem x} {lo hi : Reg} {b d : ℕ} {w : Raw}
    (h : Marked s lo hi b d w) (hl : t lo = s lo) (hh : t hi = s hi) :
    Marked t lo hi b d w :=
  ⟨(congrArg Fin.val hl).trans h.low, (congrArg Fin.val hh).trans h.high⟩

private structure Known (g : GraphRaw) (s : Mem g.x) : Prop where
  n : g.nLoc.Held s 10 11
  t : g.tLoc.Held s 16 17
  len : V s 9 = g.x.length
  eb : V s 12 = g.eb
  ee : V s 13 = g.eb + 2 * (edgeWire g.es).length

private abbrev fixedRegs : List Reg :=
  [9, 10, 11, 12, 13, 16, 17]

private theorem known_move {g : GraphRaw} {s t : Mem g.x} (h : Known g s)
    (hf : ∀ i ∈ fixedRegs, t i = s i) : Known g t :=
  ⟨marked_move h.n (hf 10 (by decide)) (hf 11 (by decide)),
    marked_move h.t (hf 16 (by decide)) (hf 17 (by decide)),
    (congrArg Fin.val (hf 9 (by decide))).trans h.len,
    (congrArg Fin.val (hf 12 (by decide))).trans h.eb,
    (congrArg Fin.val (hf 13 (by decide))).trans h.ee⟩

private theorem prepare_runs (g : GraphRaw) (s : Mem g.x) (start : V s 5 = 0)
    (len : V s 9 = g.x.length) :
    ∃ t,
      prepareP.Runs s (initialPhase g.n, initialPhase g.s, initialPhase g.t) t ∧
        Known g t ∧ g.sLoc.Held t 14 15 ∧ t 26 = s 26 := by
  obtain ⟨sn, se, ss, st⟩ := wire_parts g
  obtain ⟨r₁, h₁, hn5, _, hn, kn⟩ :=
    frame_runs g.n 0 1 (by decide) sn 10 11 (by decide) s start
  have hbase : V r₁ 5 = g.eb := by simpa [GraphRaw.eb] using hn5
  let u₁ := Function.update r₁ 12 (r₁ 5)
  have hstart : V u₁ 5 = g.eb := by simpa [V, u₁] using hbase
  obtain ⟨r₂, h₂, he5, he6, _, ke⟩ :=
    frame_runs _ g.eb 1 (by decide) se 7 8 (by decide) u₁ hstart
  let u₂ := Function.update r₂ 13 (r₂ 6)
  have hs5 : V u₂ 5 = g.sb := by simpa [V, u₂, GraphRaw.sb] using he5
  obtain ⟨r₃, h₃, hr5, _, hr, ks⟩ :=
    frame_runs _ g.sb 1 (by decide) ss 14 15 (by decide) u₂ hs5
  have ht5 : V r₃ 5 = g.tb := by simpa [GraphRaw.tb] using hr5
  have initLen : r₃ 9 = s 9 := by
    rw [ks 9 (by decide)]; change r₂ 9 = _
    rw [ke 9 (by decide)]; exact kn 9 (by decide)
  have total : V r₃ 9 = g.tb + 1 * g.t.length := by
    change (r₃ 9).val = _; rw [initLen]; change V s 9 = _; rw [len]
    simp [GraphRaw.x, wire, GraphRaw.tb, GraphRaw.sb, GraphRaw.eb, List.length_append,
      Nat.add_assoc]
  obtain ⟨v, h₄, _, ht, kt⟩ :=
    plain_runs _ g.tb 1 (by decide) st 16 17 9 (by decide) (by decide) r₃ ht5 total
  refine
    ⟨v,
      seq_runs h₁
        (seq_runs (copy_runs r₁ 5 12)
          (seq_runs h₂
            (seq_runs (copy_runs r₂ 6 13)
              (seq_runs h₃ (seq_runs h₄ (ret_runs 4 _ v)))))),
      ⟨?_, ht, ?_, ?_, ?_⟩, marked_move hr (kt 14 (by decide)) (kt 15 (by decide)), ?_⟩
  · apply marked_move hn <;> rw [kt _ (by decide), ks _ (by decide)] <;>
          change r₂ _ = _ <;>
        rw [ke _ (by decide)] <;>
      rfl
  · exact (congrArg Fin.val ((kt _ (by decide)).trans initLen)).trans len
  · have h : v 12 = r₁ 5 := by
      rw [kt _ (by decide), ks _ (by decide)]
      change r₂ 12 = _; rw [ke _ (by decide)]; simp [u₁]
    exact (congrArg Fin.val h).trans hbase
  · have h : v 13 = r₂ 6 := by rw [kt _ (by decide), ks _ (by decide)]; simp [u₂]
    exact (congrArg Fin.val h).trans he6
  · rw [kt 26 (by decide), ks 26 (by decide)]; change r₂ 26 = _; rw [ke 26 (by decide)]
    exact kn 26 (by decide)

private structure Site {T : Type} (code : T → Op 27 T) {A : Type} (P : Cmd A) where
  emb : P.Lab → T
  exit : A → T
  impl : ∀ l, code (emb l) = P.emit emb exit l

private abbrev Site.In {T A : Type} {code : T → Op 27 T} {P : Cmd A} (C : Site code P)
    {x : Raw} (s : Mem x) :=
  HighAcc code (C.emb P.enter, s)

private abbrev Site.Out {T A : Type} {code : T → Op 27 T} {P : Cmd A} (C : Site code P)
    {x : Raw} (a : A) (s : Mem x) :=
  HighAcc code (C.exit a, s)

private theorem Site.runs {T A : Type} {code : T → Op 27 T} {P : Cmd A}
    (C : Site code P) {x : Raw} {s t : Mem x} {a : A} (h : P.Runs s a t) :
    C.In s ↔ C.Out a t :=
  straight_acc (h T code C.emb C.exit C.impl)

private def Site.right {T A B : Type} [Finite A] {code : T → Op 27 T} {P : Cmd A}
    {F : A → Cmd B} (C : Site code (seqP P F)) (a : A) : Site code (F a) :=
  ⟨fun j => C.emb (.inr ⟨a, j⟩), C.exit, fun j => C.impl (.inr ⟨a, j⟩)⟩

private def Site.left {T A B : Type} [Finite A] {code : T → Op 27 T} {P : Cmd A}
    {F : A → Cmd B} (C : Site code (seqP P F)) : Site code P :=
  ⟨fun j => C.emb (.inl j), fun a => (C.right a).emb (F a).enter, fun j =>
    C.impl (.inl j)⟩

private theorem Site.after {T A B : Type} [Finite A] {code : T → Op 27 T} {P : Cmd A}
    {F : A → Cmd B} (C : Site code (seqP P F)) {x : Raw} {s t : Mem x} {a : A}
    (h : P.Runs s a t) : C.In s ↔ (C.right a).In t :=
  C.left.runs h

private def Site.iterAt {T I A : Type} [Finite I] {code : T → Op 27 T}
    {P : I → Cmd (I ⊕ A)} {i : I} (C : Site code (iterP P i)) (j : I) :
    Site code (iterP P j) :=
  ⟨C.emb, C.exit, C.impl⟩

private def Site.body {T I A : Type} [Finite I] {code : T → Op 27 T}
    {P : I → Cmd (I ⊕ A)} {i : I} (C : Site code (iterP P i)) : Site code (P i) :=
  ⟨fun l => C.emb ⟨i, l⟩, Sum.elim (fun j => C.emb ⟨j, (P j).enter⟩) C.exit, fun j =>
    C.impl ⟨i, j⟩⟩

private def Site.castP {T A : Type} {code : T → Op 27 T} {P Q : Cmd A} (C : Site code P)
    (h : P = Q) : Site code Q :=
  h ▸ C

private abbrev rawVal (w : Raw) :=
  Computability.decodeNat w

private def WalkFuel (g : GraphRaw) : ℕ → ℕ → Prop
  | 0, v => v = rawVal g.t
  | n + 1, v =>
    v = rawVal g.t ∨
      ∃ a ∈ g.es, rawVal a.1 = v ∧ rawVal a.2 < rawVal g.n ∧ WalkFuel g n (rawVal a.2)

private theorem fuel_done (g : GraphRaw) (k : ℕ) : WalkFuel g k (rawVal g.t) := by
  cases k <;> simp [WalkFuel]

private theorem fuel_sound (g : GraphRaw) (k v : ℕ) (hv : v < rawVal g.n)
    (h : WalkFuel g k v) :
    ReflTransGen (BEdge (rawVal g.n) (g.es.map valueEdge)) v (rawVal g.t) := by
  induction k generalizing v with
  | zero => change v = _ at h; subst v; exact .refl
  | succ k ih =>
    rcases h with rfl | ⟨e, he, hu, hv', hh⟩
    · exact .refl
    · apply (ih _ hv' hh).head
      exact ⟨List.mem_map.mpr ⟨e, he, Prod.ext hu rfl⟩, hv, hv'⟩

private theorem fuel_of_chain (g : GraphRaw) (k : ℕ)
    (i : Option (Fin (g.es.map valueEdge).length))
    (l : List (Option (Fin (g.es.map valueEdge).length))) (hlen : l.length ≤ k)
    (hc :
      (i :: l).IsChain (occurrenceStep (rawVal g.n) (rawVal g.s) (g.es.map valueEdge)))
    (ht :
      occurrence (rawVal g.s) (g.es.map valueEdge) ((i :: l).getLast (by simp)) =
        rawVal g.t) :
    WalkFuel g k (occurrence (rawVal g.s) (g.es.map valueEdge) i) := by
  induction l generalizing k i with
  | nil => simp only [List.getLast_singleton] at ht; rw [ht]; exact fuel_done _ _
  | cons j l ih =>
    obtain ⟨seg, tl⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨off, rfl, hsrc, _, hdst⟩ := seg
    obtain ⟨a, ha, he⟩ :=
      List.mem_map.mp (List.getElem_mem (l := g.es.map valueEdge) off.isLt)
    cases k with
    | zero => simp at hlen
    | succ k =>
      right; refine ⟨a, ha, (congrArg Prod.fst he).trans hsrc, ?_, ?_⟩
      · change (valueEdge a).2 < _; rw [he]; exact hdst
      · change WalkFuel g k (valueEdge a).2; rw [he]
        exact ih k (some off) (by simpa using hlen) tl ht

private theorem wire_iff_fuel (g : GraphRaw)
    (hd :
      bitDecode g.x = some (rawVal g.n, g.es.map valueEdge, rawVal g.s, rawVal g.t)) :
    stconDec g.x = true ↔
      rawVal g.s < rawVal g.n ∧
        rawVal g.t < rawVal g.n ∧ WalkFuel g g.x.length (rawVal g.s) := by
  constructor
  · intro h; obtain ⟨hs, ht, l, hlen, hc, he⟩ := (bounded_occurrences hd).mp h
    exact ⟨hs, ht, fuel_of_chain g _ none l hlen hc he⟩
  · rintro ⟨hs, ht, h⟩; exact (decoded_iff hd).mpr ⟨hs, ht, fuel_sound g _ _ hs h⟩

private abbrev Temps : List Reg :=
  [0, 1, 2, 3, 4]

private theorem marked_keep {x : Raw} {l : Location} {s t : Mem x} {lo hi : Reg}
    {regs : List Reg} (h : l.Held s lo hi) (hf : Keeps regs s t) (hl : lo ∉ regs)
    (hh : hi ∉ regs) : l.Held t lo hi :=
  marked_move h (hf _ hl) (hf _ hh)

private theorem known_temps {g : GraphRaw} {s t : Mem g.x} (h : Known g s)
    (hf : Keeps Temps s t) : Known g t :=
  known_move h (fun i hi => hf i ((by decide : ∀ j ∈ fixedRegs, j ∉ Temps) i hi))

private theorem known_edge {g : GraphRaw} {s t : Mem g.x} (h : Known g s)
    (hf : Keeps EMods s t) : Known g t :=
  known_move h (fun i hi => hf i ((by decide : ∀ j ∈ fixedRegs, j ∉ EMods) i hi))

private def hopResult (v t cnt len : ℕ) : Option Bool :=
  if v = t then some true else if cnt = len then some false else none

private theorem testHop_runs (g : GraphRaw) (cur : Location) (hc : cur.On g.x)
    (s : Mem g.x) (known : Known g s) (held : cur.Held s 18 19) :
    ∃ t,
      (testHop cur.stride (initialPhase cur.bits) (initialPhase g.t)).Runs s
          (hopResult (rawVal cur.bits) (rawVal g.t) (V s 26) g.x.length) t ∧
        Keeps Temps s t := by
  obtain ⟨t, hr, k⟩ :=
    compare_runs s hc (on_input g).2.2.1 18 19 16 17 (by decide) (by decide) (by decide)
      held known.t
  change
    (compareP 18 19 16 17 cur.stride 1 (initialPhase cur.bits) (initialPhase g.t)).Runs
      s (compare (rawVal cur.bits) (rawVal g.t)) t at hr
  by_cases he : rawVal cur.bits = rawVal g.t
  · rw [Nat.compare_eq_eq.mpr he] at hr; refine ⟨t, seq_runs hr ?_, k⟩
    simpa [pureP, hopResult, he] using (ret_runs (4 : Reg) (some true) t)
  · refine ⟨t, seq_runs hr ?_, k⟩
    rw [ite_eq_right (fun hh => he (Nat.compare_eq_eq.mp hh))]
    apply seq_runs (eq_runs 26 9 t)
    have iff : t 26 = t 9 ↔ V s 26 = g.x.length := by
      rw [k 26 (by decide), k 9 (by decide), ← known.len]; exact Fin.ext_iff
    by_cases hlen : V s 26 = g.x.length
    · rw [decide_eq_true (iff.mpr hlen)]
      simpa [pureP, hopResult, he, hlen] using ret_runs (4 : Reg) (some false) t
    · rw [decide_eq_false (fun hh => hlen (iff.mp hh))]
      simpa [pureP, hopResult, he, hlen] using ret_runs (4 : Reg) (none : Option Bool) t

private theorem testEdge_runs (g : GraphRaw) (cur : Location) (hc : cur.On g.x)
    (s : Mem g.x) (known : Known g s) (held : cur.Held s 18 19) (e : RawEdge) (z : ℕ)
    (sl : Slice g.x z 2 (delimit (pairWire e))) (hu : (fromLoc z e).Held s 22 23)
    (hv : (toLoc z e).Held s 24 25) :
    ∃ t,
      (testEdge cur.stride (initialPhase cur.bits) (initialPhase g.n)
              (initialPhase e.1, initialPhase e.2)).Runs
          s (decide (rawVal e.1 = rawVal cur.bits ∧ rawVal e.2 < rawVal g.n)) t ∧
        Keeps Temps s t := by
  obtain ⟨s₁, r₁, k₁⟩ :=
    compare_runs s hc (edge_locs sl).1 18 19 22 23 (by decide) (by decide) (by decide)
      held hu
  by_cases he : rawVal e.1 = rawVal cur.bits
  · obtain ⟨s₂, r₂, k₂⟩ :=
      compare_runs s₁ (edge_locs sl).2 (on_input g).1 24 25 10 11 (by decide)
        (by decide) (by decide) (marked_keep hv k₁ (by decide) (by decide))
        (known_temps known k₁).n
    change (compareP ..).Runs _ (compare (rawVal cur.bits) (rawVal e.1)) _ at r₁
    rw [Nat.compare_eq_eq.mpr he.symm] at r₁
    refine ⟨s₂, seq_runs r₁ (seq_runs r₂ ?_), fun i hi => (k₂ i hi).trans (k₁ i hi)⟩
    simp only [he, true_and, Nat.compare_eq_lt]; exact ret_runs 4 _ s₂
  · refine ⟨s₁, seq_runs r₁ ?_, k₁⟩
    change
      (if compare (rawVal cur.bits) (rawVal e.1) ≠ .eq then pureP false else _).Runs _ _
        _
    rw [ite_eq_left (fun ht => he (Nat.compare_eq_eq.mp ht).symm),
      decide_eq_false (fun h => he h.1)]
    exact ret_runs 4 false s₁

private theorem advance_runs (g : GraphRaw) (e : RawEdge) (z : ℕ) (s : Mem g.x)
    (known : Known g s) (v : (toLoc z e).Held s 24 25) (room : V s 26 < g.x.length) :
    ∃ t,
      (advanceHop (initialPhase e.2)).Runs s (.inl (false, initialPhase e.2)) t ∧
        Known g t ∧ (toLoc z e).Held t 18 19 ∧ V t 26 = V s 26 + 1 := by
  let u := Function.update s 18 (s 24)
  let w := Function.update u 19 (u 25)
  let j := V s 26 + 1
  have hj : Fits g.x j := fits_le room
  let t := put w 26 j
  refine
    ⟨t,
      seq_runs (copy_runs s 24 18)
        (seq_runs (copy_runs u 25 19)
          (seq_runs (bump_put w 26 j rfl hj) (ret_runs 4 _ t))),
      ?_, ?_, put_self _ _ _ hj⟩
  · apply known_move known; intro i hi
    obtain ⟨a, b, c⟩ := (by decide : ∀ j ∈ fixedRegs, j ≠ 26 ∧ j ≠ 19 ∧ j ≠ 18) i hi
    simp [t, w, u, put_ne a, b, c]
  · exact
      ⟨by simpa [V, t, w, u, put_ne (by decide : (18 : Reg) ≠ 26)] using v.low, by
        simpa [V, t, w, u, put_ne (by decide : (19 : Reg) ≠ 26)] using v.high⟩

private theorem run_hops (g : GraphRaw) {T : Type} {code : T → Op 27 T} (fuel : ℕ)
    (cur : Location) (first : Bool) (stride : cur.stride = if first then 2 else 4)
    (valid : cur.On g.x) (s : Mem g.x) (known : Known g s) (held : cur.Held s 18 19)
    (budget : V s 26 + fuel = g.x.length)
    (C :
      Site code
        (iterP (hopBody (initialPhase g.n) (initialPhase g.t))
          (first, initialPhase cur.bits)))
    (hend : ∀ b (t : Mem g.x), C.Out b t ↔ b = true) :
    C.In s ↔ WalkFuel g fuel (rawVal cur.bits) := by
  induction fuel generalizing cur first s with
  | zero =>
    obtain ⟨t, h, k⟩ := testHop_runs g cur valid s known held
    rw [stride] at h
    by_cases yes : rawVal cur.bits = rawVal g.t
    · rw [show hopResult (rawVal cur.bits) (rawVal g.t) (V s 26) g.x.length = some true
          by simp [hopResult, yes]] at h
      exact
        (C.body.after h).trans
          (((C.body.right (some true)).runs (ret_runs 4 _ t)).trans
            ((hend true t).trans ⟨fun _ => yes, fun _ => rfl⟩))
    · have he : V s 26 = g.x.length := by omega
      rw [show hopResult (rawVal cur.bits) (rawVal g.t) (V s 26) g.x.length = some false
          by simp [hopResult, yes, he]] at h
      exact
        (C.body.after h).trans
          (((C.body.right (some false)).runs (ret_runs 4 _ t)).trans
            ((hend false t).trans ⟨fun h => by contradiction, fun h => (yes h).elim⟩))
  | succ fuel
    ih =>
    obtain ⟨t, h, k⟩ := testHop_runs g cur valid s known held
    rw [stride] at h
    by_cases yes : rawVal cur.bits = rawVal g.t
    · rw [show hopResult (rawVal cur.bits) (rawVal g.t) (V s 26) g.x.length = some true
          by simp [hopResult, yes]] at h
      exact
        (C.body.after h).trans
          (((C.body.right (some true)).runs (ret_runs 4 _ t)).trans
            ((hend true t).trans ⟨fun _ => Or.inl yes, fun _ => rfl⟩))
    · have ne : V s 26 ≠ g.x.length := by omega
      rw [show hopResult (rawVal cur.bits) (rawVal g.t) (V s 26) g.x.length = none by
          simp [hopResult, yes, ne]] at h
      apply (C.body.after h).trans
      let E := C.body.right (none : Option Bool)
      let S := E.left
      have kt := known_temps known k
      change E.In t ↔ _
      rw [WalkFuel, or_iff_right yes]
      apply edge_obs t g.es g.eb (on_input g).2.2.2 kt.eb kt.ee code S.emb S.exit S.impl
      intro a _ z u span hu hv keep
      let P := E.right (initialPhase a.1, initialPhase a.2)
      have ku := known_edge kt keep
      have cu : cur.Held u 18 19 :=
        marked_keep (marked_keep held k (by decide) (by decide)) keep (by decide)
          (by decide)
      obtain ⟨r, test, frame⟩ := testEdge_runs g cur valid u ku cu a z span hu hv
      rw [stride] at test
      change P.In u ↔ _
      by_cases allowed : rawVal a.1 = rawVal cur.bits ∧ rawVal a.2 < rawVal g.n
      · rw [decide_eq_true allowed] at test
        apply (P.after test).trans
        have cnt : V r 26 = V s 26 :=
          congrArg Fin.val
            ((frame 26 (by decide)).trans
              ((keep 26 (by decide)).trans (k 26 (by decide))))
        obtain ⟨v, step, kv, hv', inc⟩ :=
          advance_runs g a z r (known_temps ku frame)
            (marked_keep hv frame (by decide) (by decide)) (by omega)
        apply ((P.right true).runs step).trans
        exact
          (ih (toLoc z a) false rfl (edge_locs span).2 v kv hv' (by omega)
                (C.iterAt (false, initialPhase a.2)) hend).trans
            ⟨fun h => ⟨allowed.1, allowed.2, h⟩, fun h => h.2.2⟩
      · rw [decide_eq_false allowed] at test
        apply (P.after test).trans
        exact
          ((P.right false).runs (ret_runs 4 _ r)).trans
            ((hend false r).trans
              ⟨fun h => by contradiction, fun h => (allowed ⟨h.1, h.2.1⟩).elim⟩)

private theorem ends_runs (g : GraphRaw) (s : Mem g.x) (known : Known g s)
    (held : g.sLoc.Held s 14 15) :
    ∃ t,
      (endsP (initialPhase g.n) (initialPhase g.s) (initialPhase g.t)).Runs s
          (decide (rawVal g.s < rawVal g.n ∧ rawVal g.t < rawVal g.n)) t ∧
        Keeps Temps s t := by
  obtain ⟨hn, hs, ht, _⟩ := on_input g
  obtain ⟨u, hr, ku⟩ :=
    compare_runs s hs hn 14 15 10 11 (by decide) (by decide) (by decide) held known.n
  change
    (compareP 14 15 10 11 2 2 _ _).Runs s (compare (rawVal g.s) (rawVal g.n)) u at hr
  by_cases h : rawVal g.s < rawVal g.n
  · rw [Nat.compare_eq_lt.mpr h] at hr
    have k := known_temps known ku
    obtain ⟨v, ht', kv⟩ :=
      compare_runs u ht hn 16 17 10 11 (by decide) (by decide) (by decide) k.t k.n
    refine ⟨v, seq_runs hr (seq_runs ht' ?_), fun i hi => (kv i hi).trans (ku i hi)⟩
    simp only [h, true_and, Nat.compare_eq_lt]; exact ret_runs 4 _ v
  · refine ⟨u, seq_runs hr ?_, ku⟩
    rw [ite_eq_left (fun he => h (Nat.compare_eq_lt.mp he)),
      decide_eq_false (fun he => h he.1)]
    exact ret_runs 4 false u

private theorem launch_correct (g : GraphRaw) (s : Mem g.x) (known : Known g s)
    (held : g.sLoc.Held s 14 15) (h0 : V s 26 = 0) {T : Type} {code : T → Op 27 T}
    (C : Site code (launchP (initialPhase g.n) (initialPhase g.s) (initialPhase g.t)))
    (hend : ∀ b (v : Mem g.x), C.Out b v ↔ b = true) :
    C.In s ↔
      rawVal g.s < rawVal g.n ∧
        rawVal g.t < rawVal g.n ∧ WalkFuel g g.x.length (rawVal g.s) := by
  obtain ⟨u, hr, keep⟩ := ends_runs g s known held
  by_cases ok : rawVal g.s < rawVal g.n ∧ rawVal g.t < rawVal g.n
  · rw [decide_eq_true ok] at hr
    apply (C.after hr).trans
    let a := Function.update u 18 (u 14)
    let v := Function.update a 19 (a 15)
    have init : startHopP.Runs u () v :=
      seq_runs (copy_runs u 14 18) (copy_runs a 15 19)
    apply ((C.right true).after init).trans
    have kv : Known g v :=
      known_move (known_temps known keep) fun i hi => by
        obtain ⟨n18, n19⟩ := (by decide : ∀ j ∈ fixedRegs, j ≠ 18 ∧ j ≠ 19) i hi
        simp [v, a, n18, n19]
    have hv : g.sLoc.Held v 18 19 :=
      ⟨(congrArg Fin.val
              (show v 18 = s 14 by simpa [v, a] using keep 14 (by decide))).trans
          held.low,
        (congrArg Fin.val
              (show v 19 = s 15 by simpa [v, a] using keep 15 (by decide))).trans
          held.high⟩
    have cnt : V v 26 = 0 := by
      simp only [V, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne, keep 26 (by decide), Fin.val_eq_zero_iff, v, a]
      exact Fin.ext h0
    apply
      (run_hops g g.x.length g.sLoc true rfl (on_input g).2.1 v kv hv (by omega)
          ((C.right true).right ()) hend).trans
    exact ⟨fun h => ⟨ok.1, ok.2, h⟩, fun h => h.2.2⟩
  · rw [decide_eq_false ok] at hr
    exact
      (C.after hr).trans
        (((C.right false).runs (ret_runs 4 false u)).trans
          ((hend false u).trans
            ⟨fun h => by contradiction, fun h => (ok ⟨h.1, h.2.1⟩).elim⟩))

private theorem walk_graph (g : GraphRaw)
    (hd :
      bitDecode g.x = some (rawVal g.n, g.es.map valueEdge, rawVal g.s, rawVal g.t)) :
    (∃ p : walkTM.ComputationPath g.x, p.last.Halted ∧ p.last.output = [true]) ↔
      stconDec g.x = true := by
  let s : Mem g.x := fun _ => 0
  let root : Site (closeProg walkProg) walkProg := ⟨Sum.inl, Sum.inr, fun _ => rfl⟩
  have hx : g.x ≠ [] := by
    have h : 0 < g.x.length := by simp [GraphRaw.x, wire]
    exact List.ne_nil_of_length_pos h
  rw [walkTm_accepts, and_iff_right hx, wire_iff_fuel g hd]
  change root.In s ↔ _
  obtain ⟨u, scan, len, ku⟩ :=
    validate_loop g.x g.x graphScan.start s (by simp [s]) (by simp [s])
  have hok : graphScan.check g.x = true := by rw [graphScan_ok, hd]; rfl
  change graphScan.accept (g.x.foldl graphScan.step graphScan.start) = true at hok
  rw [hok] at scan
  apply (root.after (iter_runs scan)).trans
  obtain ⟨v, prep, known, held, h26⟩ :=
    prepare_runs g u
      (by
        rw [show V u 5 = V s 5 from congrArg Fin.val (ku 5 (by decide) (by decide))]
        rfl)
      len
  apply ((root.right true).after prep).trans
  apply
    launch_correct g v known held
      (by
        rw [show V v 26 = V s 26 from
            congrArg Fin.val (h26.trans (ku 26 (by decide) (by decide)))]
        rfl)
  intro b t
  cases b with
  | false => exact iff_of_false (stop_acc t rfl) (by decide)
  | true => exact iff_of_true ⟨_, .refl, rfl⟩ rfl

private theorem walk_correct (x : Raw) :
    stconDec x = true ↔
      ∃ p : walkTM.ComputationPath x, p.last.Halted ∧ p.last.output = [true] := by
  cases h : bitDecode (α := GraphInst) x with
  | none => exact iff_of_false (by simp [stconDec, h]) (walk_no_malformed h)
  | some g =>
    rcases g with ⟨n, E, s, t⟩
    obtain ⟨nr, sr, tr, es, rfl, rfl, rfl, rfl, rfl⟩ := decode_raw h
    exact (walk_graph ⟨nr, sr, tr, es⟩ h).symm

private theorem stcon_mem_nl : stconDec ∈ NL := by
  refine ⟨81, 1, 0, 27, _, inferInstance, walkTM, fun x p => ?_, walk_correct⟩
  exact (walk_space x p).trans (by dsimp; omega)

open Cslib.Complexity.FOTC.Internal _root_.Turing Relation

-- Compile a finite, deterministic register program with a write-only output stream.

private def mapMicro {R : ℕ} {L K : Type} (f : L → K) : CompState R L → CompState R K
  | .initScan => .initScan
  | .initInc => .initInc
  | .initIncRew => .initIncRew
  | .initInRew => .initInRew
  | .initFmtRight => .initFmtRight
  | .initFmtLeft => .initFmtLeft
  | .exec l => .exec (f l)
  | .zeroRun r l => .zeroRun r (f l)
  | .incRun r c a b => .incRun r c (f a) (f b)
  | .copyRun a b k => .copyRun a b (f k)
  | .eqRun a b c y n => .eqRun a b c (f y) (f n)
  | .ltRun a b c y n => .ltRun a b c (f y) (f n)
  | .guessRun a k => .guessRun a (f k)
  | .parseTag r last k => .parseTag r last (f k)
  | .parseBit r k => .parseBit r (f k)
  | .parseFinish r need k => .parseFinish r need (f k)
  | .parseClear r k => .parseClear r (f k)
  | .rew1 r k => .rew1 r (f k)
  | .rew2 a b k => .rew2 a b (f k)

private def emitAt {R : ℕ} {L : Type} (out : L → Option Bool) :
    CompState R L → Option Bool
  | .exec l => out l
  | _ => none

private def liveOK {R : ℕ} {L : Type} (w : List Bool) : CompState R L → Prop
  | .initScan | .initInc | .initIncRew | .initInRew | .initFmtRight | .initFmtLeft =>
    w = []
  | .guessRun _ _ => False
  | _ => True

-- The unbounded log is a proof device. Only the finite control of `printTM` is executed.
private def logged {R : ℕ} {L : Type} (P : RegProg R L) (out : L → Option Bool)
    (y : List Bool) : RegProg R (L × List Bool)
    where
  start := (P.start, [])
  inst
    lw :=
    let w := lw.2 ++ (out lw.1).toList
    let f (l : L) := (l, w)
    match P.inst lw.1 with
    | .accept => if w = y then .accept else .reject
    | .reject => .reject
    | .zero r k => .zero r (f k)
    | .inc r ok ov => .inc r (f ok) (f ov)
    | .copy a b k => .copy a b (f k)
    | .eq a b yes no => .eq a b (f yes) (f no)
    | .lt a b yes no => .lt a b (f yes) (f no)
    | .guess r k => .guess r (f k)
    | .inMoveLeft k => .inMoveLeft (f k)
    | .inMoveRight k => .inMoveRight (f k)
    | .inBranch a b c => .inBranch (f a) (f b) (f c)
    | .parseN r k => .parseN r (f k)

private def printTM {R : ℕ} {L : Type} (h : 0 < R) (P : RegProg R L)
    (out : L → Option Bool) : MultiTapeTM R Bool (CompState R L) :=
  MultiTapeTM.ofTr .initScan fun q i w =>
    { compileDet h P q i w with output := emitAt out q }

private abbrev NoGuess {R : ℕ} {L : Type} (P : RegProg R L) :=
  ∀ l r k, P.inst l ≠ .guess r k

private structure AuditAction {R : ℕ} {L : Type} (w' y : List Bool)
    (b : Action R Bool (CompState R L))
    (a : Action R Bool (CompState R (L × List Bool))) : Prop where
  inp : a.inputTape = b.inputTape
  work : a.workTapes = b.workTapes
  ctrl : a.state = b.state.map (mapMicro (fun l => (l, w')))
  live : ∀ q, b.state = some q → liveOK w' q
  silent : b.state ≠ none → a.output = none
  valid : a.output = some true → w' = y

set_option maxHeartbeats 1200000 in
-- The finite-control simulation splits on every register instruction and microstate.
private theorem audit_action {R : ℕ} {L : Type} (h : 0 < R) (P : RegProg R L)
    (hn : NoGuess P) (out : L → Option Bool) (w y : List Bool) (q : CompState R L)
    (inp : Option Bool) (work : Fin R → Option Bool) (ok : liveOK w q) :
    AuditAction (w ++ (emitAt out q).toList) y (compileDet h P q inp work)
      (compileDet h (logged P out y) (mapMicro (fun l => (l, w)) q) inp work) := by
  cases q
  case' guessRun => exact ok.elim
  case' exec l =>
    cases hi : P.inst l
    case guess a k => exact (hn _ _ _ hi).elim
    case accept =>
      by_cases he : w ++ (out l).toList = y <;>
            simp [compileDet, logged, hi, he, mapMicro, emitAt, stayAct] <;>
          constructor <;>
        simp_all
    case inBranch =>
      cases inp with
      | none =>
        constructor <;> simp [compileDet, logged, hi, mapMicro, liveOK, emitAt, stayAct]
      | some b =>
        cases b <;> constructor <;>
          simp [compileDet, logged, hi, mapMicro, liveOK, emitAt, stayAct]
    all_goals
      constructor <;> simp [compileDet, logged, hi, mapMicro, liveOK, emitAt, stayAct]
  case' initScan => cases hi : inp <;> cases hw : work ⟨0, h⟩
  case' initInc => cases hw : work ⟨0, h⟩; case' some b => cases b
  case' initIncRew => cases hw : work ⟨0, h⟩
  case' initInRew => cases hi : inp
  case' initFmtRight => cases hw : work ⟨0, h⟩
  case' initFmtLeft => cases hw : work ⟨0, h⟩
  case' zeroRun r dst => cases hw : work r
  case' incRun r c yes no => cases hw : work r <;> cases c
  case' copyRun s d dst => cases hw : work s
  case' eqRun r s c yes no => cases hw : work r <;> cases hw' : work s <;> cases c
  case' ltRun r s c yes no => cases hw : work r <;> cases hw' : work s <;> cases c
  case' parseTag r prev l => cases hi : inp; case' some b => cases b
  case' parseBit r dst => cases hi : inp <;> cases hw : work r
  case' parseFinish r need dst => cases need <;> cases hw : work r
  case' parseClear r dst => cases hw : work r
  case' rew1 r dst => cases hw : work r
  case' rew2 r s dst => cases hw : work r
  all_goals
    simp_all only [mapMicro, compileDet, liveOK, emitAt, stayAct, Option.toList_none,
      List.append_nil]
  all_goals constructor <;> simp [liveOK, mapMicro, logged]

private structure Mirrors {R : ℕ} {L : Type} {x : List Bool} (y : List Bool)
    (c : Cfg R Bool (CompState R L) x)
    (a : Cfg R Bool (CompState R (L × List Bool)) x) : Prop where
  state : a.state = c.state.map (mapMicro (fun l => (l, c.output)))
  inp : a.inputPos = c.inputPos
  tape : a.workTapes = c.workTapes
  pos : a.workTapePos = c.workTapePos
  live : ∀ q, c.state = some q → liveOK c.output q
  silent : c.state ≠ none → a.output = []
  valid : a.output = [true] → c.output = y

private theorem mirror_step {R : ℕ} {L : Type} {x : List Bool} (h : 0 < R)
    (P : RegProg R L) (hn : NoGuess P) (out : L → Option Bool) (y : List Bool) {c a a'}
    (hm : Mirrors (x := x) y c a) (hs : (compile h (logged P out y)).Step a a') :
    Mirrors y ((printTM h P out).step c) a' := by
  cases hq : c.state with
  | none =>
    have ha : a.Halted := hm.state.trans (by rw [hq]; rfl)
    rw [(MultiTapeNTM.step_of_halt ha).mp hs, MultiTapeTM.step_of_halt hq]; exact hm
  | some q =>
    let qa := mapMicro (fun l => (l, c.output)) q
    have hqa : a.state = some qa := hm.state.trans (by rw [hq]; rfl)
    have hok := hm.live q hq
    have hng : ∀ r next, qa ≠ .guessRun r next := by
      cases q <;> simp_all [qa, mapMicro, liveOK]
    have he := (detStep_of_ne_guess h (logged P out y) hqa hng _).mp hs
    have hip : a.inputSymbol = c.inputSymbol := by simp only [Cfg.inputSymbol, hm.inp]
    have hw : a.workTapeSymbols = c.workTapeSymbols := by
      funext i
      simp only [Cfg.workTapeSymbols, hm.tape, hm.pos]
    rw [hip, hw] at he
    subst a'
    let b := compileDet h P q c.inputSymbol c.workTapeSymbols
    let aa := compileDet h (logged P out y) qa c.inputSymbol c.workTapeSymbols
    let w' := c.output ++ (emitAt out q).toList
    have H : AuditAction w' y b aa := audit_action h P hn out c.output y q _ _ hok
    rw [MultiTapeTM.step_of_state hq]
    simp only [printTM, MultiTapeTM.tr_ofTr]
    change
      Mirrors y
        (({ b with output := emitAt out q } : Action R Bool (CompState R L)).apply c)
        (aa.apply a)
    have hsile := hm.silent (by simp [hq])
    constructor
    · exact H.ctrl
    · simp only [Action.apply, H.inp, hm.inp]
    · simp only [Action.apply, H.work, hm.tape, hm.pos]
    · simp only [Action.apply, H.work, hm.pos]
    · exact H.live
    · intro hh
      simp only [Action.apply, hsile, H.silent hh, Option.toList_none, List.append_nil]
    · intro hh; apply H.valid; simpa [Action.apply, hsile] using hh

private theorem path_refines {R : ℕ} {L : Type} {x : List Bool} (h : 0 < R)
    (P : RegProg R L) (hn : NoGuess P) (out : L → Option Bool) (y : List Bool)
    (p : (compile h (logged P out y)).ComputationPath x) (hz : p.last.Halted)
    (hy : p.last.output = [true]) :
    (printTM h P out).ComputesInTimeAndSpace x y p.toRunPath.length
      (2 * R * Nat.log 2 (x.length + 1) + 3 * R) := by
  let M := printTM h P out
  let c := M.initCfg x
  have inv (j : ℕ) (hj : j < p.toRunPath.length + 1) :
    Mirrors y (M.runFrom c j) (p.toRunPath ⟨j, hj⟩) := by
    induction j with
    | zero =>
      change Mirrors y c p.toRunPath.head
      rw [p.head_eq]
      constructor
      · rfl
      · rfl
      · rfl
      · rfl
      · rintro q hq; cases hq; rfl
      · intro _; rfl
      · intro hh; contradiction
    | succ j ih =>
      rw [MultiTapeTM.runFrom_succ]
      exact mirror_step h P hn out y (ih (by omega)) (p.toRunPath.step ⟨j, by omega⟩)
  let q := MultiTapeNTM.ComputationPath.ofDeterministic M x p.toRunPath.length
  have hm : Mirrors y q.last p.last := inv _ (Nat.lt_succ_self _)
  have hh : q.last.Halted := Option.map_eq_none_iff.mp (hm.state.symm.trans hz)
  apply MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mpr
  refine ⟨q.toRunPath, q.head_eq, hh, hm.valid hy, le_rfl, ?_⟩
  apply le_trans _ (compile_runsInSpace h (logged P out y) x p)
  change
    ∑ i, MultiTapeNTM.RunPath.spaceUsedByTape q.toRunPath i ≤
      ∑ i, MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  apply Finset.image_subset_iff.mpr
  intro j _
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, congrFun (inv j j.isLt).pos i⟩

private def withLog {R : ℕ} {L : Type} {x : List Bool} (c : RegCfg R L x)
    (w : List Bool) : RegCfg R (L × List Bool) x :=
  ⟨(c.label, w), c.inPos, c.regs⟩

private theorem reg_logged_step {R : ℕ} {L : Type} {x : List Bool} (P : RegProg R L)
    (out : L → Option Bool) (y w : List Bool) {c d : RegCfg R L x}
    (hs : RegStep P x c d) :
    RegStep (logged P out y) x (withLog c w) (withLog d (w ++ (out c.label).toList)) := by
  let f (l : L) := (l, w ++ (out c.label).toList)
  cases hs with
  | zero hi => exact .zero (by simp [logged, withLog, hi])
  | @incOk r ok ov hi hb =>
    exact .incOk (ov := f ov) (by simp [logged, withLog, hi, f]) hb
  | @incOv r ok ov hi hb =>
    exact .incOv (ok := f ok) (by simp [logged, withLog, hi, f]) hb
  | copy hi => exact .copy (by simp [logged, withLog, hi])
  | @eqYes a b y n hi he =>
    exact .eqYes (no := f n) (by simp [logged, withLog, hi, f]) he
  | @eqNo a b y n hi he =>
    exact .eqNo (yes := f y) (by simp [logged, withLog, hi, f]) he
  | @ltYes a b y n hi he =>
    exact .ltYes (no := f n) (by simp [logged, withLog, hi, f]) he
  | @ltNo a b y n hi he =>
    exact .ltNo (yes := f y) (by simp [logged, withLog, hi, f]) he
  | guess hi v => exact .guess (by simp [logged, withLog, hi]) v
  | inMoveLeft hi => exact .inMoveLeft (by simp [logged, withLog, hi])
  | inMoveRight hi => exact .inMoveRight (by simp [logged, withLog, hi])
  | @inBranchNone n a b hi hb =>
    exact .inBranchNone (nf := f a) (nt := f b) (by simp [logged, withLog, hi, f]) hb
  | @inBranchFalse n a b hi hb =>
    exact .inBranchFalse (nn := f n) (nt := f b) (by simp [logged, withLog, hi, f]) hb
  | @inBranchTrue n a b hi hb =>
    exact .inBranchTrue (nn := f n) (nf := f a) (by simp [logged, withLog, hi, f]) hb
  | parseNOk hi ho => exact .parseNOk (by simp [logged, withLog, hi]) ho

private abbrev OutputStep {R : ℕ} {L : Type} (P : RegProg R L) (out : L → Option Bool)
    (x : List Bool) (a b : RegCfg R L x × List Bool) :=
  RegStep P x a.1 b.1 ∧ b.2 = a.2 ++ (out a.1.label).toList

private def Writes {R : ℕ} {L : Type} (P : RegProg R L) (out : L → Option Bool)
    (x y : List Bool) :=
  ∃ z : RegCfg R L x × List Bool,
    ReflTransGen (OutputStep P out x) (regInitCfg P x, []) z ∧
      P.inst z.1.label = .accept ∧ z.2 ++ (out z.1.label).toList = y

private theorem writes_computes {R : ℕ} {L : Type} (h : 0 < R) (P : RegProg R L)
    (hn : NoGuess P) (out : L → Option Bool) {x y : List Bool} (hx : x ≠ [])
    (hw : Writes P out x y) :
    ∃ t,
      (printTM h P out).ComputesInTimeAndSpace x y t
        (2 * R * Nat.log 2 (x.length + 1) + 3 * R) := by
  obtain ⟨z, hr, ha, hy⟩ := hw
  have hh : RegAccepts (logged P out y) x := by
    refine ⟨hx, withLog z.1 z.2, ?_, by simp [logged, withLog, ha, hy]⟩
    apply
      ReflTransGen.lift (fun p : RegCfg R L x × List Bool => withLog p.1 p.2) _ _ _ hr
    intro u v hstep
    change RegStep _ _ _ (withLog v.1 v.2)
    rw [hstep.2]
    exact reg_logged_step P out y u.2 hstep.1
  obtain ⟨p, hz, ho⟩ := (compile_accepts_iff h (logged P out y) x).mpr hh
  exact ⟨_, path_refines h P hn out y p hz ho⟩

private theorem empty_computes {R : ℕ} {L : Type} (h : 0 < R) (P : RegProg R L)
    (out : L → Option Bool) :
    (printTM h P out).ComputesInTimeAndSpace [] [] 1 (3 * R) := by
  let M := printTM h P out
  let c := M.initCfg []
  have hq : c.state = some .initScan := rfl
  have hi : c.inputSymbol = none := inputSymbol_eq_none_of_boundary (.inr rfl)
  have hw : c.workTapeSymbols ⟨0, h⟩ = none := rfl
  have hr : (M.runFrom c 1).Halted ∧ (M.runFrom c 1).output = [] := by
    change (M.step c).Halted ∧ (M.step c).output = []
    rw [MultiTapeTM.step_of_state hq, hi]
    simp only [M, printTM, MultiTapeTM.tr_ofTr, compileDet, hw, stayAct, emitAt,
      Cfg.Halted, Action.apply]
    exact ⟨trivial, rfl⟩
  have ht := MultiTapeTM.runsInTime_of_halted hr.1
  exact
    ⟨⟨1, hr⟩, ht,
      (Cslib.Turing.MultiTapeTM.runsInSpace_of_runsInTime ht).mono (by omega)⟩

private theorem writes_logSpaceComputable {R : ℕ} {L : Type} [Finite L] (h : 0 < R)
    (P : RegProg R L) (hn : NoGuess P) (out : L → Option Bool)
    (f : List Bool → List Bool) (hf : ∀ x, x ≠ [] → Writes P out x (f x)) :
    Cslib.Complexity.Classes.LogSpaceComputable f := by
  classical
  let E := Function.Embedding.refl (List Bool)
  let M := printTM h P out
  let main (x : List Bool) := if x = [] then [] else f x
  let pre (x : List Bool) := if x = [] then f [] else []
  let S (n : ℕ) := 2 * R * Nat.log 2 (n + 1) + 3 * R
  have runs (x : List Bool) : ∃ t, M.ComputesInTimeAndSpace x (main x) t (S x.length) := by
    by_cases hx : x = []
    · subst x; exact ⟨1, by simpa [main, S, M] using empty_computes h P out⟩
    · simpa only [main, hx, ite_false, M, S] using
        writes_computes h P hn out hx (hf x hx)
  choose times htimes using runs
  let T (n : ℕ) := Finset.univ.sup (fun v : Fin n → Bool => times (List.ofFn v))
  have Hmain :
    MultiTapeTM.ComputableInTimeAndSpace main E E (fun x => T x.length)
      (fun x => S x.length) := by
    refine
      ⟨R, _, inferInstance, M, fun x =>
        ⟨(htimes x).1, (htimes x).2.1.mono ?_, (htimes x).2.2⟩⟩
    simpa only [List.ofFn_get] using
      Finset.le_sup (f := fun v : Fin x.length → Bool => times (List.ofFn v))
        (Finset.mem_univ x.get)
  obtain ⟨t₀, Hpre⟩ :=
    MultiTapeTM.computableInTimeAndSpace_of_exists_finite_ne (encIn := E) (encOut := E)
      (f := pre)
      (by
        exact
          ⟨[],
            Set.Finite.subset (Set.finite_singleton [])
              (by intro x hx; by_contra h; exact hx (ite_eq_right h))⟩)
  have HH :=
    Hpre.concatenate (f := f) (encOut := E) Hmain
      (fun x => by cases x <;> simp [E, pre, main])
  refine ⟨9 * R, fun n => 2 * t₀ + T n + 2, HH.mono (fun _ => le_rfl) ?_⟩
  intro x
  change
    3 * (0 + (2 * R * Nat.log 2 (x.length + 1) + 3 * R)) ≤
      9 * R * Nat.log 2 (x.length + 1) + 9 * R
  nlinarith only [Nat.zero_le (R * Nat.log 2 (x.length + 1))]

private structure Fragment (R : ℕ) (A : Type) where
  Lab : Type
  [fin : Finite Lab]
  enter : Lab
  inst {T : Type} : (Lab → T) → (A → T) → Lab → RegInst R T
  emit : Lab → Option Bool
  det {T : Type} (e : Lab → T) (f : A → T) (l r k) : inst e f l ≠ .guess r k
attribute [local instance] Fragment.fin

private def joinF {R : ℕ} {A B : Type} [Finite A] (p : Fragment R A)
    (q : A → Fragment R B) : Fragment R B
    where
  Lab := p.Lab ⊕ (Σ a, (q a).Lab)
  enter := .inl p.enter
  inst e
    f
    | .inl j => p.inst (fun l => e (.inl l)) (fun a => e (.inr ⟨a, (q a).enter⟩)) j
    | .inr ⟨a, j⟩ => (q a).inst (fun l => e (.inr ⟨a, l⟩)) f j
  emit := Sum.elim p.emit (fun ⟨a, l⟩ => (q a).emit l)
  det := by
    intro T e f l
    cases l with
    | inl j => exact p.det _ _ _
    | inr t => exact (q t.1).det _ _ _

private def loopF {R : ℕ} {I A : Type} [Finite I] (p : I → Fragment R (I ⊕ A)) (i : I) :
    Fragment R A where
  Lab := Σ i, (p i).Lab
  enter := ⟨i, (p i).enter⟩
  inst e f
    j :=
    (p j.1).inst (fun l => e ⟨j.1, l⟩) (Sum.elim (fun i => e ⟨i, (p i).enter⟩) f) j.2
  emit j := (p j.1).emit j.2
  det := fun _ _ j => (p j.1).det _ _ _

private abbrev NativeStore (R : ℕ) (x : List Bool) :=
  Fin R → Fin (2 ^ x.length.size)

private def Executes {R : ℕ} {A : Type} (p : Fragment R A) {x : List Bool}
    (s : NativeStore R x) (a : A) (t : NativeStore R x) (word : List Bool) :=
  ∀ (T : Type) (P : RegProg R T) (out : T → Option Bool) (e : p.Lab → T) (f : A → T),
    (∀ j, P.inst (e j) = p.inst e f j) →
      (∀ j, out (e j) = p.emit j) →
        ∀ pos pre,
          ∃ pos',
            ReflTransGen (OutputStep P out x) (⟨e p.enter, pos, s⟩, pre)
              (⟨f a, pos', t⟩, pre ++ word)

private theorem join_exec {R : ℕ} {A B : Type} [Finite A] {p : Fragment R A}
    {q : A → Fragment R B} {x : List Bool} {s t u : NativeStore R x} {a b} {w v}
    (h : Executes p s a t w) (g : Executes (q a) t b u v) :
    Executes (joinF p q) s b u (w ++ v) := by
  intro T P out e f he ho pos pre
  obtain ⟨pos', hr⟩ :=
    h T P out _ _ (fun j => he (.inl j)) (fun j => ho (.inl j)) pos pre
  obtain ⟨p', hg⟩ :=
    g T P out _ f (fun l => he (.inr ⟨a, l⟩)) (fun l => ho (.inr ⟨a, l⟩)) pos'
      (pre ++ w)
  exact ⟨p', by rw [← List.append_assoc]; exact hr.trans hg⟩

private inductive IterExec {R : ℕ} {I A : Type} (p : I → Fragment R (I ⊕ A))
    {x : List Bool} : I → NativeStore R x → A → NativeStore R x → List Bool → Prop where
  | done {i s a t w} (h : Executes (p i) s (.inr a) t w) : IterExec p i s a t w
  |
  next {i s j t a u w v} (h : Executes (p i) s (.inl j) t w)
    (hr : IterExec p j t a u v) : IterExec p i s a u (w ++ v)

private theorem loop_exec {R : ℕ} {I A : Type} [Finite I] {p : I → Fragment R (I ⊕ A)}
    {x : List Bool} {s t : NativeStore R x} {i a w} (h : IterExec p i s a t w) :
    Executes (loopF p i) s a t w := by
  induction h with
  | @done i s a t w h =>
    intro T P out e f he ho
    exact
      h T P out _ (Sum.elim (fun j => e ⟨j, (p j).enter⟩) f) (fun l => he ⟨i, l⟩)
        (fun l => ho ⟨i, l⟩)
  | @next i s j t a u w v h _
    ih =>
    intro T P out e f he ho pos pre
    obtain ⟨pos', hr⟩ :=
      h T P out _ (Sum.elim (fun j => e ⟨j, (p j).enter⟩) f) (fun l => he ⟨i, l⟩)
        (fun l => ho ⟨i, l⟩) pos pre
    obtain ⟨p', hg⟩ := ih T P out e f he ho pos' (pre ++ w)
    exact ⟨p', by rw [← List.append_assoc]; exact hr.trans hg⟩

private def atomF {R : ℕ} {A : Type} (ins : ∀ {T : Type}, (A → T) → RegInst R T)
    (b : Option Bool) (safe : ∀ {T : Type} (f : A → T) r k, ins f ≠ .guess r k) :
    Fragment R A where
  Lab := Unit
  enter := ()
  inst _ f _ := ins f
  emit _ := b
  det _ f _ := safe f

private def pureF {R : ℕ} {A : Type} (i : Fin R) (a : A) (b : Option Bool := none) :
    Fragment R A :=
  atomF (fun f => .eq i i (f a) (f a)) b (by simp)

private def incF {R : ℕ} (i : Fin R) : Fragment R Bool :=
  atomF (fun f => .inc i (f false) (f true)) none (by simp)

private def zeroF {R : ℕ} (i : Fin R) : Fragment R Unit :=
  atomF (fun f => .zero i (f ())) none (by simp)

private def eqF {R : ℕ} (i j : Fin R) : Fragment R Bool :=
  atomF (fun f => .eq i j (f true) (f false)) none (by simp)

private def copyF {R : ℕ} (i j : Fin R) : Fragment R Unit :=
  atomF (fun f => .copy i j (f ())) none (by simp)

private theorem pure_exec {R : ℕ} {A : Type} {x : List Bool} (s : NativeStore R x)
    (i : Fin R) (a : A) (b : Option Bool) : Executes (pureF i a b) s a s b.toList := by
  intro T P out e f he ho pos pre
  exact
    ⟨pos,
      .single
        ⟨RegStep.eqYes (r₁ := i) (r₂ := i) (no := f a) (he ()) rfl, by rw [ho]; rfl⟩⟩

private theorem zero_exec {R : ℕ} {x : List Bool} (s : NativeStore R x) (i : Fin R) :
    Executes (zeroF i) s () (Function.update s i 0) [] := by
  intro T P out e f he ho pos pre
  exact ⟨pos, .single ⟨RegStep.zero (r := i) (he ()), by rw [ho]; rfl⟩⟩

private theorem copy_exec {R : ℕ} {x : List Bool} (s : NativeStore R x) (i j : Fin R) :
    Executes (copyF i j) s () (Function.update s j (s i)) [] := by
  intro T P out e f he ho pos pre
  exact ⟨pos, .single ⟨RegStep.copy (src := i) (dst := j) (he ()), by rw [ho]; rfl⟩⟩

private theorem eq_exec {R : ℕ} {x : List Bool} (s : NativeStore R x) (i j : Fin R) :
    Executes (eqF i j) s (decide (s i = s j)) s [] := by
  intro T P out e f he ho pos pre
  by_cases h : s i = s j
  · rw [decide_eq_true h]
    exact
      ⟨pos,
        .single
          ⟨RegStep.eqYes (r₁ := i) (r₂ := j) (no := f false) (he ()) h, by
            rw [ho]
            rfl⟩⟩
  · rw [decide_eq_false h]
    exact
      ⟨pos,
        .single
          ⟨RegStep.eqNo (r₁ := i) (r₂ := j) (yes := f true) (he ()) h, by rw [ho]; rfl⟩⟩

private theorem inc_ok {R : ℕ} {x : List Bool} (s : NativeStore R x) (i : Fin R)
    (h : (s i).val + 1 < 2 ^ x.length.size) :
    Executes (incF i) s false (Function.update s i ⟨_, h⟩) [] := by
  intro T P out e f he ho pos pre
  exact
    ⟨pos, .single ⟨RegStep.incOk (r := i) (ov := f true) (he ()) h, by rw [ho]; rfl⟩⟩

private theorem inc_wrap {R : ℕ} {x : List Bool} (s : NativeStore R x) (i : Fin R)
    (h : (s i).val + 1 = 2 ^ x.length.size) :
    Executes (incF i) s true (Function.update s i 0) [] := by
  intro T P out e f he ho pos pre
  exact
    ⟨pos, .single ⟨RegStep.incOv (r := i) (ok := f false) (he ()) h, by rw [ho]; rfl⟩⟩

private def closeF {R : ℕ} (p : Fragment R Unit) : RegProg R (p.Lab ⊕ Unit)
    where
  start := .inl p.enter
  inst := Sum.elim (p.inst Sum.inl Sum.inr) (fun _ => .accept)

private def outF {R : ℕ} (p : Fragment R Unit) : p.Lab ⊕ Unit → Option Bool :=
  Sum.elim p.emit (fun _ => none)

private theorem fragment_computable {R : ℕ} (hR : 0 < R) (p : Fragment R Unit)
    (f : List Bool → List Bool)
    (h : ∀ x, x ≠ [] → ∃ t : NativeStore R x, Executes p (fun _ => 0) () t (f x)) :
    Cslib.Complexity.Classes.LogSpaceComputable f := by
  let finCtrl := p.fin
  apply writes_logSpaceComputable hR (closeF p) (out := outF p)
  · rintro (j | _) <;>
      first
      | exact p.det _ _ j
      | simp [closeF]
  · intro x hx
    obtain ⟨t, hs⟩ := h x hx
    obtain ⟨pos, hr⟩ :=
      hs _ (closeF p) (outF p) Sum.inl Sum.inr (fun _ => rfl) (fun _ => rfl) 1 []
    exact ⟨_, hr, rfl, by simp [outF]⟩

private abbrev Rad (x : List Bool) :=
  2 ^ x.length.size

private def wideVal {R : ℕ} {x : List Bool} (s : NativeStore R x) : List (Fin R) → ℕ
  | [] => 0
  | i :: is => (s i).val + Rad x * wideVal s is

private theorem wide_congr {R : ℕ} {x : List Bool} {s t : NativeStore R x}
    (rs : List (Fin R)) (h : ∀ i ∈ rs, s i = t i) : wideVal s rs = wideVal t rs := by
  induction rs with
  | nil => rfl
  | cons i is ih =>
    rw [wideVal, wideVal, h i List.mem_cons_self,
      ih (fun j h' => h j (List.mem_cons_of_mem _ h'))]

private theorem wide_lt {R : ℕ} {x : List Bool} (s : NativeStore R x)
    (rs : List (Fin R)) : wideVal s rs < Rad x ^ rs.length := by
  induction rs with
  | nil => simp [wideVal]
  | cons i is ih =>
    have hv := (s i).isLt
    have hmul := Nat.mul_le_mul_left (Rad x) ih
    simp only [wideVal, List.length_cons, pow_succ']; rw [Nat.mul_succ] at hmul
    change (s i).val < Rad x at hv; omega

private abbrev FrameOnly {R : ℕ} {x : List Bool} (s t : NativeStore R x)
    (is : List (Fin R)) :=
  ∀ j, j ∉ is → t j = s j

private def incWide {R : ℕ} (d : Fin R) : List (Fin R) → Fragment R Bool
  | [] => pureF d true
  | i :: is => joinF (incF i) fun carry => if carry then incWide d is else pureF d false

private theorem incWide_spec {R : ℕ} {x : List Bool} (d : Fin R) (rs : List (Fin R))
    (nd : rs.Nodup) (s : NativeStore R x) :
    ∃ c t,
      Executes (incWide d rs) s c t [] ∧
        FrameOnly s t rs ∧
          wideVal t rs + (if c then Rad x ^ rs.length else 0) = wideVal s rs + 1 := by
  induction rs generalizing s with
  | nil => exact ⟨true, s, pure_exec s d true none, fun _ _ => rfl, rfl⟩
  | cons i is ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp nd
    by_cases h : (s i).val + 1 < Rad x
    · let t := Function.update s i (⟨_, h⟩ : Fin (Rad x))
      have hr : Executes (incWide d (i :: is)) s false t ([] ++ []) :=
        join_exec (q := fun b : Bool => if b then incWide d is else pureF d false)
          (inc_ok s i h) (pure_exec t d false none)
      refine
        ⟨false, t, hr, fun j hj =>
          Function.update_of_ne (fun h' : j = i => hj (List.mem_cons.mpr (.inl h'))) _
            _,
          ?_⟩
      have hh :=
        wide_congr (s := t) (t := s) is
          (fun j hj => Function.update_of_ne (fun he : j = i => hn (he ▸ hj)) _ _)
      simp only [wideVal, hh, Bool.false_eq_true, ite_false, add_zero]
      simp only [t, Function.update_self]; omega
    · have ho : (s i).val + 1 = Rad x := by have := (s i).isLt; dsimp [Rad] at *; omega
      let t := Function.update s i 0
      obtain ⟨c, u, hr, hf, ha⟩ := ih hd t
      refine
        ⟨c, u,
          join_exec (q := fun b : Bool => if b then incWide d is else pureF d false)
            (inc_wrap s i ho) hr,
          ?_, ?_⟩
      · intro j hj; have hn : j ≠ i ∧ j ∉ is := by simpa using hj
        exact (hf j hn.2).trans (Function.update_of_ne hn.1 _ _)
      · have hh :=
          wide_congr (s := t) (t := s) is
            (fun j hj => Function.update_of_ne (fun he : j = i => hn (he ▸ hj)) _ _)
        have hz : u i = 0 := (hf i hn).trans (Function.update_self ..)
        rw [hh] at ha
        cases c <;>
          simp only [wideVal, hz, Fin.val_zero, zero_add, List.length_cons, pow_succ',
            Bool.false_eq_true, ite_false, ite_true, add_zero] at ha ⊢
        all_goals
          have H := congrArg (Rad x * ·) ha
          simp only [Nat.mul_add, Nat.mul_one] at H; omega

private def zeroWide {R : ℕ} (d : Fin R) : List (Fin R) → Fragment R Unit
  | [] => pureF d ()
  | i :: is => joinF (zeroF i) (fun _ => zeroWide d is)

private theorem zeroWide_spec {R : ℕ} {x : List Bool} (d : Fin R) (rs : List (Fin R))
    (s : NativeStore R x) :
    ∃ t, Executes (zeroWide d rs) s () t [] ∧ (∀ i ∈ rs, t i = 0) ∧ FrameOnly s t rs := by
  induction rs generalizing s with
  | nil => exact ⟨s, pure_exec s d () none, by simp, fun _ _ => rfl⟩
  | cons i is ih =>
    let t := Function.update s i 0
    obtain ⟨u, h, k, f⟩ := ih t
    refine ⟨u, join_exec (q := fun _ => zeroWide d is) (zero_exec s i) h, ?_, ?_⟩
    · intro j hj; rcases List.mem_cons.mp hj with hji | hj
      · subst j; by_cases hi : i ∈ is
        · exact k i hi
        · exact (f i hi).trans (Function.update_self ..)
      · exact k j hj
    · intro j hn; obtain ⟨h1, h2⟩ : j ≠ i ∧ j ∉ is := by simpa using hn
      exact (f j h2).trans (Function.update_of_ne h1 _ _)

private theorem wide_zero {R : ℕ} {x : List Bool} (rs : List (Fin R))
    (s : NativeStore R x) (h : ∀ i ∈ rs, s i = 0) : wideVal s rs = 0 := by
  induction rs <;> simp_all [wideVal]

private def eqWide {R : ℕ} (d : Fin R) : List (Fin R) → List (Fin R) → Fragment R Bool
  | [], [] => pureF d true
  | i :: is, j :: js =>
    joinF (eqF i j) (fun b : Bool => if b then eqWide d is js else pureF d false)
  | _, _ => pureF d false

private theorem eqWide_spec {R : ℕ} {x : List Bool} (s : NativeStore R x) (d : Fin R)
    (xs ys : List (Fin R)) (h : xs.length = ys.length) :
    Executes (eqWide d xs ys) s (decide (wideVal s xs = wideVal s ys)) s [] := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ys = [] := List.length_eq_zero_iff.mp h.symm
    exact pure_exec s d true none
  | cons i is ih =>
    cases ys with
    | nil => simp at h
    | cons j
      js =>
      have he :
        wideVal s (i :: is) = wideVal s (j :: js) ↔
          s i = s j ∧ wideVal s is = wideVal s js := by
        constructor
        · intro eq
          have hm := congrArg (· % Rad x) eq
          have hd := congrArg (· / Rad x) eq
          have hpos : 0 < Rad x := Nat.two_pow_pos _
          have H (u : Fin R) : (s u).val < Rad x := (s u).isLt
          simp only [wideVal, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (H _)] at hm
          simp only [wideVal, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (H _),
            zero_add] at hd
          exact ⟨Fin.ext hm, hd⟩
        · rintro ⟨hne, hh⟩; simp only [wideVal, hne, hh]
      simp only [he]
      by_cases hj : s i = s j
      · have hh := eq_exec s i j; rw [decide_eq_true hj] at hh
        simp only [hj, true_and]
        exact
          join_exec (q := fun b : Bool => if b then eqWide d is js else pureF d false)
            hh (ih js (by simpa using h))
      · have hh := eq_exec s i j; rw [decide_eq_false hj] at hh
        rw [decide_eq_false (fun he => hj he.1)]
        exact
          join_exec (q := fun b : Bool => if b then eqWide d is js else pureF d false)
            hh (pure_exec s d false none)

private def counted {R : ℕ} (d : Fin R) (idx lim : List (Fin R))
    (body : Fragment R Unit) : Fragment R Unit :=
  joinF (zeroWide d idx) fun _ =>
    loopF
      (fun _ : Unit =>
        joinF (eqWide d idx lim) fun same =>
          if same then pureF d (Sum.inr (α := Unit) ())
          else
            joinF body fun _ =>
              joinF (incWide d idx) fun _ => pureF d (Sum.inl (β := Unit) ()))
      ()

private theorem count_runs {R : ℕ} {x : List Bool} (d : Fin R) (idx lim : List (Fin R))
    (hn : idx.Nodup) (hlen : idx.length = lim.length) (dis : ∀ i ∈ lim, i ∉ idx)
    (p : Fragment R Unit) (N : ℕ) (f : ℕ → List Bool) (W : NativeStore R x → Prop)
    (hc : ∀ ⦃s t⦄, W s → FrameOnly s t idx → W t)
    (body :
      ∀ s,
        W s →
          wideVal s lim = N →
            wideVal s idx < N →
              ∃ t,
                Executes p s () t (f (wideVal s idx)) ∧
                  W t ∧ wideVal t idx = wideVal s idx ∧ wideVal t lim = N)
    (s : NativeStore R x) (hw : W s) (hN : wideVal s lim = N) :
    ∃ t,
      Executes (counted d idx lim p) s () t ((List.range N).flatMap f) ∧
        W t ∧ wideVal t idx = N ∧ wideVal t lim = N := by
  let step := fun _ : Unit =>
    joinF (eqWide d idx lim) fun same =>
      if same then pureF d (Sum.inr (α := Unit) ())
      else
        joinF p fun _ => joinF (incWide d idx) fun _ => pureF d (Sum.inl (β := Unit) ())
  have H (n i : ℕ) (r : NativeStore R x) (h : i + n = N) (wr : W r)
    (hi : wideVal r idx = i) (hl : wideVal r lim = N) :
    ∃ t,
      IterExec step () r () t ((List.range n).flatMap (fun j => f (i + j))) ∧
        W t ∧ wideVal t idx = N ∧ wideVal t lim = N := by
    induction n generalizing i r with
    | zero =>
      have he : wideVal r idx = wideVal r lim := by omega
      have hq := eqWide_spec r d idx lim hlen; rw [decide_eq_true he] at hq
      exact
        ⟨r,
          .done
            (join_exec (q := fun same : Bool =>
              if same then pureF d (Sum.inr (α := Unit) ()) else _) hq
              (pure_exec r d _ none)),
          wr, by omega, hl⟩
    | succ n ih =>
      have ne : wideVal r idx ≠ wideVal r lim := by omega
      have hq := eqWide_spec r d idx lim hlen; rw [decide_eq_false ne] at hq
      obtain ⟨u, action, wu, hui, hul⟩ := body r wr hl (by omega)
      obtain ⟨carry, v, bump, hv, hv'⟩ := incWide_spec d idx hn u
      have hncap : N < Rad x ^ idx.length := hlen ▸ (hul ▸ wide_lt u lim)
      obtain rfl : carry = false := by cases carry <;> simp_all; omega
      simp only [Bool.false_eq_true, ite_false, add_zero] at hv'
      have wv := hc wu hv
      have hvl : wideVal v lim = N :=
        (wide_congr lim (fun j hj => hv j (dis j hj))).trans hul
      obtain ⟨t, rest, wt, ti, tl⟩ := ih (i + 1) v (by omega) wv (by omega) hvl
      have body' : Executes (step ()) r (.inl ()) v (f i) := by
        let inc :=
          joinF (incWide d idx) (fun _ : Bool => pureF d (Sum.inl (β := Unit) ()))
        have hinc : Executes inc u (.inl ()) v [] :=
          join_exec (q := fun _ : Bool => pureF d (Sum.inl (β := Unit) ())) bump
            (pure_exec v d _ none)
        have hb := join_exec (q := fun _ : Unit => inc) action hinc
        simp only [hi, List.append_nil] at hb
        exact
          join_exec (q := fun same : Bool =>
            if same then pureF d (Sum.inr (α := Unit) ()) else joinF p (fun _ => inc))
            hq hb
      refine ⟨t, ?_, wt, ti, tl⟩
      have rr := IterExec.next body' rest
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simpa only [Nat.add_zero, Function.comp_def, Nat.add_assoc, Nat.add_comm 1] using
        rr
  obtain ⟨z, init, hzero, frame⟩ := zeroWide_spec d idx s
  obtain ⟨t, run, hw', ht, hl⟩ :=
    H N 0 z (by omega) (hc hw frame) (wide_zero idx z hzero)
      ((wide_congr lim (fun i hi => frame i (dis i hi))).trans hN)
  refine ⟨t, ?_, hw', ht, hl⟩
  change Executes (joinF (zeroWide d idx) (fun _ => loopF step ())) s () t _
  simpa only [Nat.zero_add, List.nil_append] using
    join_exec (q := fun _ : Unit => loopF step ()) init (loop_exec run)

private theorem rows_exec {R : ℕ} {x : List Bool} (d : Fin R)
    (row col lim : List (Fin R)) (hr : row.Nodup) (hv : col.Nodup)
    (nr : row.length = lim.length) (nv : col.length = lim.length)
    (dlr : ∀ i ∈ lim, i ∉ row) (dlc : ∀ i ∈ lim, i ∉ col) (drc : ∀ i ∈ row, i ∉ col)
    (p : Fragment R Unit) (N : ℕ) (f : ℕ → ℕ → List Bool) (W : NativeStore R x → Prop)
    (wr : ∀ ⦃s t⦄, W s → FrameOnly s t row → W t)
    (wc : ∀ ⦃s t⦄, W s → FrameOnly s t col → W t)
    (inner :
      ∀ s,
        W s →
          wideVal s lim = N →
            wideVal s row < N →
              wideVal s col < N →
                ∃ t,
                  Executes p s () t (f (wideVal s row) (wideVal s col)) ∧
                    W t ∧
                      wideVal t row = wideVal s row ∧
                        wideVal t col = wideVal s col ∧ wideVal t lim = N)
    (s : NativeStore R x) (hw : W s) (hn : wideVal s lim = N) :
    ∃ t,
      Executes (counted d row lim (counted d col lim p)) s () t
          ((List.range N).flatMap fun u => (List.range N).flatMap (f u)) ∧
        W t ∧ wideVal t row = N ∧ wideVal t lim = N := by
  apply count_runs d row lim hr nr dlr _ N _ W wr _ s hw hn
  intro u hwu hlu hru
  let i := wideVal u row
  let Z (v : NativeStore R x) := W v ∧ wideVal v row = i
  have keep ⦃a b : NativeStore R x⦄ (h : Z a) (hf : FrameOnly a b col) : Z b :=
    ⟨wc h.1 hf, (wide_congr row (fun j hj => hf _ (drc _ hj))).trans h.2⟩
  obtain ⟨v, run, hz, _, hl⟩ :=
    count_runs d col lim hv nv dlc p N (f i) Z (fun {_ _} h hf => keep h hf)
      (fun r hz hl hc =>
        by
        obtain ⟨v, run, hw, hr, hc', hl'⟩ := inner r hz.1 hl (hz.2 ▸ hru) hc
        exact ⟨v, hz.2 ▸ run, ⟨hw, hr.trans hz.2⟩, hc', hl'⟩)
      u ⟨hwu, rfl⟩ hlu
  exact
    ⟨v, run, hz.1, hz.2, hl⟩

-- Decode configuration identifiers numerically to inspect the finite transition table.

private structure NView where
  ctrl : ℕ
  out : ℕ
  inp : ℕ
  head : ℕ → ℕ
  cell : ℕ → ℕ → ℕ

private def digitsAt (m b j : ℕ) :=
  m / b ^ j % b

private def view (k m s id : ℕ) : NView :=
  let W := 2 * s + 1
  let tape := 3 ^ W
  let tapes := tape ^ k
  let storage := W ^ k * tapes
  let coreRad := (m + 2) * storage
  let ro := id % (3 * coreRad)
  let ri := ro % coreRad
  let rs := ri % storage
  ⟨id / (3 * coreRad), ro / coreRad, ri / storage, fun i => digitsAt (rs / tapes) W i,
    fun i j => digitsAt (digitsAt (rs % tapes) tape i) 3 j⟩

private def trit (b : Option Bool) :=
  ((withLast finTwoEquiv.symm) b).val

private structure IsView {Q : Type} {q k m s : ℕ} (e : Q ≃ Fin q) (w : WinCfg k Q m s)
    (a : NView) : Prop where
  ctrl : a.ctrl = ((withLast e) w.state).val
  out : a.out = trit w.out
  inp : a.inp = w.inputPos.val
  head : ∀ i, a.head i.val = (w.workPos i).val
  cell : ∀ i j, a.cell i.val j.val = trit (w.workTape i j)

private theorem digitPair_fst {α β : Type} {m n : ℕ} (a : α ≃ Fin m) (b : β ≃ Fin n)
    (u : Fin (m * n)) : (a (((digitPair a b).symm u).1)).val = u.val / n := by
  change (a (a.symm u.divNat)).val = _; rw [Equiv.apply_symm_apply]; rfl

private theorem digitVec_get {A : Type} {m k : ℕ} (a : A ≃ Fin m) (u : Fin (m ^ k))
    (i : Fin k) : (a ((digitVec k a).symm u i)).val = digitsAt u.val m i.val := by
  change (a (a.symm (finFunctionFinEquiv.symm u i))).val = _
  rw [Equiv.apply_symm_apply]; rfl

private theorem view_core {Q : Type} {q : ℕ} (e : Q ≃ Fin q) (k m s : ℕ) (j : Fin _) :
    IsView e ((coreId e k m s).symm j) (view k m s j.val) := by
  let W := 2 * s + 1
  let ea := withLast e
  let eb := withLast finTwoEquiv.symm
  let en := Equiv.refl (Fin (m + 2))
  let ep := digitVec k (Equiv.refl (Fin W))
  let ec := digitVec W eb
  let et := digitVec k ec
  let e₁ := digitPair ep et
  let e₂ := digitPair en e₁
  let e₃ := digitPair eb e₂
  let e₄ := digitPair ea e₃
  let o := j.modNat
  let i := o.modNat
  let t := i.modNat
  constructor
  · exact (digitPair_fst ea e₃ j).symm
  · exact (digitPair_fst eb e₂ o).symm
  · rfl
  · intro a; exact (digitVec_get (Equiv.refl (Fin W)) t.divNat a).symm
  · intro a b
    have h := digitVec_get ec t.modNat a
    have h' := digitVec_get eb (ec (et.symm t.modNat a)) b
    rw [h] at h'
    exact
      h'.symm.trans
        (congrArg (fun f : Fin W → Option Bool => trit (f b))
          (ec.symm_apply_apply (et.symm t.modNat a)))

private def tag {Q : Type} {q : ℕ} (e : Q ≃ Fin q) (u : Option Q) :=
  ((withLast e) u).val

private theorem tag_none {Q : Type} {q : ℕ} (e : Q ≃ Fin q) : tag e none = q := by
  simp [tag, withLast]

private theorem trit_inj : Function.Injective trit := fun _ _ h =>
  (withLast finTwoEquiv.symm).injective (Fin.ext h)

private theorem tag_inj {Q : Type} {q : ℕ} (e : Q ≃ Fin q) :
    Function.Injective (tag e) := fun _ _ h => (withLast e).injective (Fin.ext h)

private def inputMove (m p : ℕ) : SignType → ℕ
  | .neg => p - 1
  | .zero => p
  | .pos => min (p + 1) (m + 1)

private theorem inputMove_eq {n : ℕ} (p : Fin (n + 2)) (d : SignType) :
    inputMove n p.val d = (moveInputPos p d).val := by
  have h := val_moveInputPos_eq p d; have := p.isLt
  cases d <;> simp [inputMove, SignType.cast] at * <;> omega

private def workMove (old new : ℕ) : SignType → Prop
  | .neg => old = new + 1
  | .zero => old = new
  | .pos => new = old + 1

private instance workMove_dec (old new : ℕ) (d : SignType) :
    Decidable (workMove old new d) := by cases d <;> apply Nat.decEq

private theorem workMove_iff (a b : ℕ) (d : SignType) :
    workMove a b d ↔ (b : ℤ) = (a : ℤ) + d.cast := by
  cases d <;> simp [workMove, SignType.cast] <;> omega

private def nTest {Q : Type} {q k : ℕ} (eq : Q ≃ Fin q) (x : List Bool) (s : ℕ)
    (u v : NView) (p : Entry k Q) : Bool :=
  let a := p.2.2.2
  decide
    (u.ctrl = tag eq (some p.1) ∧
      inputTapeAt x u.inp = p.2.1 ∧
        (∀ i : Fin k, u.cell i.val (u.head i.val) = trit (p.2.2.1 i)) ∧
          v.ctrl = tag eq a.state ∧
            v.out =
                (if let some b := a.output then if u.out = 2 ∧ b then 1 else 0
                else u.out) ∧
              v.inp = inputMove x.length u.inp a.inputTape ∧
                (∀ i : Fin k,
                    workMove (u.head i.val) (v.head i.val) (a.workTapes i).2) ∧
                  ∀ (i : Fin k) (j : Fin (2 * s + 1)),
                    v.cell i.val j.val =
                      if j.val = u.head i.val then
                        ((a.workTapes i).1.map trit).getD (u.cell i.val j.val)
                      else u.cell i.val j.val)

private theorem trit_emit (p b : Option Bool) :
    trit (emitOut p b) =
      (if let some t := b then if trit p = 2 ∧ t then 1 else 0 else trit p) := by
  cases b with
  | none => rfl
  | some b =>
    cases p with
    | none => cases b <;> decide
    | some p => cases p <;> cases b <;> decide

private theorem nTest_eq {Q : Type} {q k s : ℕ} [DecidableEq Q] (eq : Q ≃ Fin q)
    (x : List Bool) {u v : NView} {a b : WinCfg k Q x.length s} (hu : IsView eq a u)
    (hv : IsView eq b v) (p : Entry k Q) : nTest eq x s u v p = matchStep x a b p := by
  apply Bool.eq_iff_iff.mpr
  simp only [nTest, matchStep, decide_eq_true_eq]
  have mapget (o : Option (Option Bool)) (v : Option Bool) :
    (o.map trit).getD (trit v) = trit (o.getD v) := by cases o <;> rfl
  have iteT (c : Prop) [Decidable c] (a b : Option Bool) :
    (if c then trit a else trit b) = trit (if c then a else b) := by split <;> rfl
  simp only [hu.ctrl, hv.ctrl, hu.inp, hv.inp, hu.head, hv.head, hu.cell, hv.cell,
    hu.out, hv.out, ← trit_emit, mapget, iteT, trit_inj.eq_iff, tag,
    Equiv.apply_eq_iff_eq, Fin.val_inj, inputMove_eq, workMove_iff, funext_iff]

-- A halted configuration reaches the extra sink only when its output is exactly `[true]`.
private def nAdj {Q : Type} {q k : ℕ} (e : Q ≃ Fin q) (T : List (Entry k Q))
    (x : List Bool) (s u v : ℕ) : Bool :=
  let N := vertexCount q k x.length s - 1
  let a := view k x.length s u
  if u = N then false
  else
    if v = N then decide (a.ctrl = q ∧ a.out = 1)
    else T.any (nTest e x s a (view k x.length s v))

private theorem trit_true : trit (some true) = 1 :=
  rfl

private theorem core_none {Q : Type} {q : ℕ} (eq : Q ≃ Fin q) (k n s : ℕ) :
    ((winId eq k n s) none).val = vertexCount q k n s - 1 := by
  simp [winId, withLast, vertexCount]

private theorem core_some {Q : Type} {q : ℕ} (eq : Q ≃ Fin q) {k n s : ℕ}
    (a : WinCfg k Q n s) :
    ((winId eq k n s) (some a)).val = ((coreId eq k n s) a).val := by
  simp [winId, withLast]

private theorem nAdj_eq {Q : Type} {q k : ℕ} [DecidableEq Q] (eq : Q ≃ Fin q)
    (T : List (Entry k Q)) (x : List Bool) (s : ℕ)
    (i j : Fin (vertexCount q k x.length s)) :
    nAdj eq T x s i.val j.val =
      localAdj T x ((winId eq k x.length s).symm i) ((winId eq k x.length s).symm j) := by
  let E := winId eq k x.length s
  suffices H : ∀ a b, nAdj eq T x s (E a).val (E b).val = localAdj T x a b by
    simpa only [Equiv.apply_symm_apply] using H (E.symm i) (E.symm j)
  intro a b
  cases a with
  | none => cases b <;> simp [nAdj, E, core_none, localAdj]
  | some a =>
    have u := ((coreId eq k x.length s) a).isLt
    have hu : (E (some a)).val ≠ vertexCount q k x.length s - 1 := by
      rw [core_some]
      exact u.ne
    have va : IsView eq a (view k x.length s (E (some a)).val) := by
      rw [core_some]
      simpa only [Equiv.symm_apply_apply] using
        view_core eq k x.length s (coreId eq k x.length s a)
    cases b with
    |
      none =>
      simp only [nAdj, hu, ite_false,
        show (E none).val = _ from core_none eq k x.length s, ite_true, localAdj,
        va.ctrl, va.out]
      change decide (tag eq a.state = q ∧ trit a.out = 1) = _
      have h1 : tag eq a.state = q ↔ a.state = none :=
        ⟨fun h => tag_inj eq (h.trans (tag_none eq).symm), fun h =>
          (congrArg (tag eq) h).trans (tag_none eq)⟩
      have h2 : trit a.out = 1 ↔ a.out = some true :=
        ⟨fun h => trit_inj (h.trans trit_true.symm), fun h =>
          (congrArg trit h).trans trit_true⟩
      simp only [h1, h2]
    | some
      b =>
      have hv : (E (some b)).val ≠ vertexCount q k x.length s - 1 := by
        rw [core_some]
        exact ((coreId eq k x.length s) b).isLt.ne
      have vb : IsView eq b (view k x.length s (E (some b)).val) := by
        rw [core_some]
        simpa only [Equiv.symm_apply_apply] using
          view_core eq k x.length s (coreId eq k x.length s b)
      simp only [nAdj, hu, hv, ite_false, localAdj]
      exact congrArg T.any (funext (fun p => nTest_eq eq x va vb p))

private def numStart (q₀ k m s : ℕ) :=
  let W := 2 * s + 1
  let T := 3 ^ W
  let heads := ((List.range k).map fun i => s * W ^ i).sum
  let blanks := ((List.range W).map fun j => 2 * 3 ^ j).sum
  let tapes := ((List.range k).map fun i => blanks * T ^ i).sum
  let work := tapes + T ^ k * heads
  let radix := W ^ k * T ^ k
  (work + radix) + (m + 2) * radix * 2 + (3 * ((m + 2) * radix)) * q₀

private theorem digitPair_val {α β : Type} {m n : ℕ} (a : α ≃ Fin m) (b : β ≃ Fin n)
    (x : α × β) : ((digitPair a b) x).val = (b x.2).val + n * (a x.1).val :=
  rfl

private theorem digitVec_val {A : Type} {m : ℕ} (k : ℕ) (a : A ≃ Fin m)
    (f : Fin k → A) : ((digitVec k a) f).val = ∑ i : Fin k, (a (f i)).val * m ^ i.val :=
  finFunctionFinEquiv_apply _

private theorem tag_some {Q : Type} {q : ℕ} (eq : Q ≃ Fin q) (a : Q) :
    tag eq (some a) = (eq a).val := by simp [tag, withLast]

private theorem trit_none : trit none = 2 :=
  rfl

private theorem sumRange (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [← List.map_coe_finRange_eq_range (n := n), List.map_map, ← Fin.sum_ofFn]
  apply congrArg List.sum; apply List.ext_getElem <;> simp

private theorem numStart_eq {Q : Type} {q k : ℕ} (e : Q ≃ Fin q)
    (M : MultiTapeNTM k Bool Q) (m s : ℕ) :
    ((winId e k m s) (some (winInit M m s))).val = numStart (e M.q₀).val k m s := by
  rw [core_some]
  simp only [coreId, Equiv.trans_apply, Equiv.coe_fn_mk, digitPair_val, digitVec_val,
    winInit, Equiv.refl_apply]
  simp only [show ((withLast e) (some M.q₀)).val = _ from tag_some e M.q₀,
    show ((withLast finTwoEquiv.symm) none).val = 2 from trit_none]
  simp only [numStart, sumRange]
  ring

private def numWord {k q : ℕ} {Q : Type} (eq : Q ≃ Fin q) (T : List (Entry k Q))
    (q₀ : Q) (x : List Bool) (s : ℕ) : List Bool :=
  let N := vertexCount q k x.length s
  delimit (bitEncode N) ++
      ((List.range N).flatMap fun u =>
        (List.range N).flatMap fun v =>
          if nAdj eq T x s u v then edgeChunk u v else []) ++
    false ::
      (delimit (bitEncode (numStart (eq q₀).val k x.length s)) ++ bitEncode (N - 1))

private theorem numWord_eq {k q : ℕ} {Q : Type} [DecidableEq Q] (e : Q ≃ Fin q)
    (T : List (Entry k Q)) (M : MultiTapeNTM k Bool Q) (s : ℕ → ℕ) (x : List Bool) :
    numWord e T M.q₀ x (s x.length) = outputWord e T M s x := by
  unfold numWord outputWord emitRows
  simp only [← nAdj_eq, core_none, numStart_eq, ← List.map_coe_finRange_eq_range,
    List.flatMap_map]

private inductive BinN
  | add
  | sub
  | mul
  | pow
  | div
  | mod
  | min
  | max

private def BinN.apply : BinN → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .pow => (· ^ ·)
  | .div => (· / ·)
  | .mod => (· % ·)
  | .min => Nat.min
  | .max => Nat.max

private inductive ValE
  | lit (n : ℕ)
  | var (r : ℕ)
  | length
  | bin (op : BinN) (left right : ValE)
  | input (pos : ValE)
  | size (arg : ValE)
  | sumN (idx : ℕ) (count arg : ValE)

private abbrev EnvN :=
  ℕ → ℕ

private def ValE.run (x : List Bool) (env : EnvN) : ValE → ℕ
  | .lit n => n
  | .var r => env r
  | .length => x.length
  | .bin op a b => op.apply (a.run x env) (b.run x env)
  | .input p => trit (inputTapeAt x (p.run x env))
  | .size a => (a.run x env).size
  | .sumN idx n a =>
    ((List.range (n.run x env)).map fun j => a.run x (Function.update env idx j)).sum

private inductive TestE
  | constant (b : Bool)
  | eq (a b : ValE)
  | lt (a b : ValE)
  | and (p q : TestE)
  | or (p q : TestE)
  | ite (p q r : TestE)
  | allN (idx : ℕ) (n : ValE) (body : TestE)

private def TestE.run (x : List Bool) (env : EnvN) : TestE → Bool
  | .constant b => b
  | .eq a b => decide (a.run x env = b.run x env)
  | .lt a b => decide (a.run x env < b.run x env)
  | .and a b => a.run x env && b.run x env
  | .or a b => a.run x env || b.run x env
  | .ite p a b => if p.run x env then a.run x env else b.run x env
  | .allN i n b =>
    (List.range (n.run x env)).all fun j => b.run x (Function.update env i j)

private def allCode {A : Type} (l : List A) (f : A → TestE) : TestE :=
  l.foldr (fun a t => .and (f a) t) (.constant true)

private def anyCode {A : Type} (l : List A) (f : A → TestE) : TestE :=
  l.foldr (fun a t => .or (f a) t) (.constant false)

private theorem allCode_run {A : Type} (l : List A) (f : A → TestE) (x : List Bool)
    (env : EnvN) : (allCode l f).run x env = true ↔ ∀ a ∈ l, (f a).run x env = true :=
  by induction l <;> simp_all [allCode, TestE.run]

private theorem anyCode_run {A : Type} (l : List A) (f : A → TestE) (x : List Bool)
    (env : EnvN) : (anyCode l f).run x env = true ↔ ∃ a ∈ l, (f a).run x env = true :=
  by induction l <;> simp_all [anyCode, TestE.run]

private def escape (n : ℕ) (w : List Bool) : List Bool :=
  w.flatMap fun b => List.replicate (2 ^ n - 1) true ++ [b]

private abbrev Vadd :=
  ValE.bin .add

private abbrev Vsub :=
  ValE.bin .sub

private abbrev Vmul :=
  ValE.bin .mul

private abbrev Vpow :=
  ValE.bin .pow

private abbrev Vdiv :=
  ValE.bin .div

private abbrev Vmod :=
  ValE.bin .mod

private abbrev K :=
  ValE.lit

private def winSizeE (s : ValE) :=
  Vadd (Vmul (K 2) s) (K 1)

private def capE (q k : ℕ) (s : ValE) : ValE :=
  let w := winSizeE s
  Vadd
    (Vmul (K (q + 1))
      (Vmul (K 3)
        (Vmul (Vadd .length (K 2)) (Vmul (Vpow w (K k)) (Vpow (Vpow (K 3) w) (K k))))))
    (K 1)

-- Each register bank has a fixed number of radix-2^size(length) digits.
private def budgetE (a b : ℕ) : ValE :=
  Vadd (Vmul (K a) (Vsub (.size (Vadd .length (K 1))) (K 1))) (K b)

private theorem capE_run (q k : ℕ) (s : ValE) (x : List Bool) (env : EnvN) :
    (capE q k s).run x env = vertexCount q k x.length (s.run x env) :=
  rfl

private theorem budgetE_run (a b : ℕ) (x : List Bool) (env : EnvN) :
    (budgetE a b).run x env = a * Nat.log 2 (x.length + 1) + b := by
  change a * ((x.length + 1).size - 1) + b = _
  let n := x.length + 1
  have a : n.size ≤ Nat.log 2 n + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n)
  have b : Nat.log 2 n < n.size :=
    Nat.lt_size.mpr (Nat.pow_log_le_self 2 (by dsimp [n]; omega))
  have hh : n.size - 1 = Nat.log 2 n := by omega
  rw [hh]

private structure ViewE where
  ctrl : ValE
  out : ValE
  inp : ValE
  head : ValE → ValE
  cell : ValE → ValE → ValE

private def digitsE (m b j : ValE) :=
  Vmod (Vdiv m (Vpow b j)) b

private def unpackE (k : ℕ) (s u : ValE) : ViewE :=
  let W := winSizeE s
  let tape := Vpow (K 3) W
  let tapes := Vpow tape (K k)
  let storage := Vmul (Vpow W (K k)) tapes
  let coreRad := Vmul (Vadd .length (K 2)) storage
  let ro := Vmod u (Vmul (K 3) coreRad)
  let ri := Vmod ro coreRad
  let rs := Vmod ri storage
  ⟨Vdiv u (Vmul (K 3) coreRad), Vdiv ro coreRad, Vdiv ri storage, fun i =>
    digitsE (Vdiv rs tapes) W i, fun i j =>
    digitsE (digitsE (Vmod rs tapes) tape i) (K 3) j⟩

private def inputMoveE (p : ValE) : SignType → ValE
  | .neg => Vsub p (K 1)
  | .zero => p
  | .pos => .bin .min (Vadd p (K 1)) (Vadd .length (K 1))

private def workMoveE (a b : ValE) : SignType → TestE
  | .neg => .eq a (Vadd b (K 1))
  | .zero => .eq a b
  | .pos => .eq b (Vadd a (K 1))

private theorem inputMoveE_run (p : ValE) (d : SignType) (x : List Bool) (env : EnvN) :
    (inputMoveE p d).run x env = inputMove x.length (p.run x env) d := by
  cases d <;> rfl

private theorem workMoveE_run (a b : ValE) (d : SignType) (x : List Bool) (env : EnvN) :
    (workMoveE a b d).run x env = true ↔ workMove (a.run x env) (b.run x env) d := by
  cases d <;> exact decide_eq_true_iff

private def outE (u v : ViewE) (o : Option Bool) : TestE :=
  match o with
  | none => TestE.eq v.out u.out
  | some false => .eq v.out (K 0)
  | some true => .ite (.eq u.out (K 2)) (.eq v.out (K 1)) (.eq v.out (K 0))

private def entryCode {Q : Type} {q k : ℕ} (e : Q ≃ Fin q) (w : ValE) (u v : ViewE)
    (p : Entry k Q) : TestE :=
  let a := p.2.2.2
  let tracks := List.finRange k
  allCode
    [TestE.eq u.ctrl (K (tag e (some p.1))), .eq (.input u.inp) (K (trit p.2.1)),
      allCode tracks
        (fun i => .eq (u.cell (K i.val) (u.head (K i.val))) (K (trit (p.2.2.1 i)))),
      .eq v.ctrl (K (tag e a.state)), outE u v a.output,
      .eq v.inp (inputMoveE u.inp a.inputTape),
      allCode tracks
        (fun i => workMoveE (u.head (K i.val)) (v.head (K i.val)) (a.workTapes i).2),
      allCode tracks
        (fun i =>
          .allN 2 w
            (let old := u.cell (K i.val) (.var 2)
            let new := v.cell (K i.val) (.var 2)
            .ite (.eq (.var 2) (u.head (K i.val)))
              (.eq new (((a.workTapes i).1.map (fun b => K (trit b))).getD old))
              (.eq new old)))]
    id

private def adjCode {Q : Type} {q k : ℕ} (e : Q ≃ Fin q) (T : List (Entry k Q))
    (s : ValE) : TestE :=
  let sink := Vsub (capE q k s) (K 1)
  let u := unpackE k s (.var 0)
  let v := unpackE k s (.var 1)
  .ite (.eq (.var 0) sink) (.constant false) <|
    .ite (.eq (.var 1) sink) (.and (.eq u.ctrl (K q)) (.eq u.out (K 1)))
      (anyCode T (entryCode e (winSizeE s) u v))

private def startCode (q₀ k : ℕ) (s : ValE) : ValE :=
  let W := winSizeE s
  let t := Vpow (K 3) W
  let heads := ValE.sumN 3 (K k) (Vmul s (Vpow W (.var 3)))
  let blank := ValE.sumN 4 W (Vmul (K 2) (Vpow (K 3) (.var 4)))
  let tapes := ValE.sumN 3 (K k) (Vmul blank (Vpow t (.var 3)))
  let work := Vadd tapes (Vmul (Vpow t (K k)) heads)
  let radix := Vmul (Vpow W (K k)) (Vpow t (K k))
  let core := Vmul (Vadd .length (K 2)) radix
  Vadd (Vadd (Vadd work radix) (Vmul core (K 2))) (Vmul (Vmul (K 3) core) (K q₀))

private theorem startCode_run (q₀ k a b : ℕ) (x : List Bool) (env : EnvN) :
    (startCode q₀ k (budgetE a b)).run x env =
      numStart q₀ k x.length (a * Nat.log 2 (x.length + 1) + b) :=
  by simp [startCode, ValE.run, BinN.apply, winSizeE, budgetE_run, numStart]

private theorem allN_run (i : ℕ) (n : ValE) (b : TestE) (x : List Bool) (env : EnvN) :
    (TestE.allN i n b).run x env = true ↔
      ∀ j : Fin (n.run x env), b.run x (Function.update env i j.val) = true :=
  by simp [TestE.run, Fin.forall_iff]

private theorem trit_eq_true_iff (a b : Option Bool) : trit a = trit b ↔ a = b :=
  trit_inj.eq_iff

private theorem outE_run (u v : ViewE) (o : Option Bool) (x : List Bool) (env : EnvN) :
    (outE u v o).run x env = true ↔
      v.out.run x env =
        (match o with
        | some bit => if u.out.run x env = 2 ∧ bit then 1 else 0
        | none => u.out.run x env) := by
  cases o with
  | none => exact decide_eq_true_iff
  | some b =>
    cases b <;> by_cases h : u.out.run x env = 2 <;>
        simp only [outE, TestE.run, ValE.run, h, Bool.false_eq_true, and_false,
          ↓reduceIte, and_self, decide_true, decide_false, and_true] <;>
      exact decide_eq_true_iff

private theorem expr_get (o : Option (Option Bool)) (v : ValE) (x : List Bool)
    (env : EnvN) :
    (((o.map fun b => K (trit b)).getD v).run x env) =
      ((o.map trit).getD (v.run x env)) :=
  by cases o <;> rfl

private theorem eqE (a b : ValE) (x : List Bool) (env : EnvN) :
    (TestE.eq a b).run x env = true ↔ a.run x env = b.run x env :=
  decide_eq_true_iff

private theorem cellIte (p : TestE) (a b c : ValE) (x : List Bool) (env : EnvN) :
    (p.ite (.eq a b) (.eq a c)).run x env = true ↔
      a.run x env = (if p.run x env then b.run x env else c.run x env) :=
  by cases h : p.run x env <;> simp [TestE.run, h]

set_option backward.isDefEq.respectTransparency false in
private theorem entry_run {Q : Type} {q k : ℕ} (e : Q ≃ Fin q) (p : Entry k Q) (a b : ℕ)
    (x : List Bool) (env : EnvN) :
    let s := budgetE a b
    let space := a * Nat.log 2 (x.length + 1) + b
    (entryCode e (winSizeE s) (unpackE k s (.var 0)) (unpackE k s (.var 1)) p).run x
        env =
      nTest e x space (view k x.length space (env 0)) (view k x.length space (env 1))
        p := by
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [entryCode, allCode_run, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, id_eq, List.mem_finRange, true_implies, allN_run, eqE,
    cellIte, outE_run, expr_get, workMoveE_run, inputMoveE_run, nTest,
    decide_eq_true_eq]
  simp only [Fin.forall_iff]
  simp only [unpackE, digitsE, ValE.run, winSizeE, budgetE_run, BinN.apply,
    Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), view, digitsAt, trit_eq_true_iff]
  cases hh : p.2.2.2.output <;> rfl

private theorem adjCode_run {Q : Type} {q k : ℕ} (e : Q ≃ Fin q) (T : List (Entry k Q))
    (a b : ℕ) (x : List Bool) (env : EnvN) :
    (adjCode e T (budgetE a b)).run x env =
      nAdj e T x (a * Nat.log 2 (x.length + 1) + b) (env 0) (env 1) := by
  let s := a * Nat.log 2 (x.length + 1) + b
  let sink := vertexCount q k x.length s - 1
  let u := unpackE k (budgetE a b) (.var 0)
  let v := unpackE k (budgetE a b) (.var 1)
  let sk := Vsub (capE q k (budgetE a b)) (K 1)
  have hsk : sk.run x env = sink := by
    change (capE ..).run x env - 1 = _
    rw [capE_run, budgetE_run]
  have hctrl : u.ctrl.run x env = (view k x.length s (env 0)).ctrl := by
    simp [u, s, unpackE, ValE.run, BinN.apply, view, winSizeE, budgetE_run]
  have hout : u.out.run x env = (view k x.length s (env 0)).out := by
    simp [u, s, unpackE, ValE.run, BinN.apply, view, winSizeE, budgetE_run]
  change
    (TestE.ite (.eq (.var 0) sk) (.constant false)
            (.ite (.eq (.var 1) sk) (.and (.eq u.ctrl (K q)) (.eq u.out (K 1)))
              (anyCode T (entryCode e (winSizeE (budgetE a b)) u v)))).run
        x env =
      _
  change
    _ = if env 0 = sink then false else if env 1 = sink then decide (_ ∧ _) else T.any _
  simp only [TestE.run, hsk, ValE.run, decide_eq_true_eq, hctrl, hout, Bool.decide_and]
  split <;> try rfl
  split <;> try rfl
  apply Bool.eq_iff_iff.mpr
  simp only [anyCode_run, List.any_eq_true, u, v, entry_run]

private theorem escape_one (x : List Bool) : escape 1 x ++ [false] = delimit x := by
  induction x with
  | nil => rfl
  | cons b x ih => exact congrArg (fun w => true :: b :: w) ih

private theorem escape_zero (x : List Bool) : escape 0 x = x := by
  induction x with
  | nil => rfl
  | cons b x ih => exact congrArg (b :: ·) ih

private theorem count_fits_fixed_registers (q k a b : ℕ) :
    ∃ D : ℕ,
      ∀ m, 0 < m → vertexCount q k m (a * Nat.log 2 (m + 1) + b) < (2 ^ m.size) ^ D := by
  obtain ⟨c, hc⟩ := vertexCount_log q k a b
  refine ⟨2 * c, fun m hm => ?_⟩
  rw [← pow_mul]; apply Nat.size_le.mp
  have hs : 0 < m.size := by apply Nat.lt_size.mpr; simp only [pow_zero]; omega
  have hl : Nat.log 2 (m + 1) ≤ m.size := by
    apply Nat.le_of_not_gt; intro h
    have he := Nat.pow_log_le_self 2 (by omega : m + 1 ≠ 0)
    have he' := Nat.pow_le_pow_right (n := 2) (by decide) h
    have hl' := Nat.lt_size_self m
    rw [pow_succ] at he'; omega
  have h1 := Nat.mul_le_mul_left c hl
  have h2 := Nat.mul_le_mul_left c hs
  exact (hc m).trans (by nlinarith only [h1, h2])

private abbrev Bank (R : ℕ) :=
  List (Fin R)

private abbrev Value {R : ℕ} {x : List Bool} (s : NativeStore R x) (a : Bank R) :=
  wideVal s a

private abbrev DisB {R : ℕ} (a b : Bank R) :=
  ∀ i ∈ a, i ∉ b

private theorem dis_sym {R : ℕ} {a b : Bank R} (h : DisB a b) : DisB b a :=
  fun i hi hj => h i hj hi

private theorem sameV {R : ℕ} {x : List Bool} {s t : NativeStore R x} {a b : Bank R}
    (hf : FrameOnly s t a) (hd : DisB b a) : Value t b = Value s b :=
  wide_congr b (fun i hi => hf i (hd i hi))

private abbrev unchanged {R : ℕ} {x : List Bool} (skip : List (Bank R))
    (s t : NativeStore R x) :=
  ∀ i, (∀ b ∈ skip, i ∉ b) → t i = s i

private theorem sameU {R : ℕ} {x : List Bool} {s t : NativeStore R x}
    {skip : List (Bank R)} (hf : unchanged skip s t) (a : Bank R)
    (hd : ∀ b ∈ skip, DisB a b) : Value t a = Value s a :=
  wide_congr a (fun i hi => hf i (fun b hb => hd b hb i hi))

private def copyDigits {R : ℕ} (d : Fin R) : Bank R → Bank R → Fragment R Unit
  | i :: is, j :: js => joinF (copyF i j) (fun _ => copyDigits d is js)
  | _, _ => pureF d ()

private theorem copyDigits_spec {R : ℕ} {x : List Bool} (d : Fin R) (a b : Bank R)
    (s : NativeStore R x) (hlen : a.length = b.length) (dis : DisB a b) (nd : b.Nodup) :
    ∃ t,
      Executes (copyDigits d a b) s () t [] ∧ Value t b = Value s a ∧ FrameOnly s t b := by
  induction a generalizing b s with
  | nil =>
    obtain rfl : b = [] := List.length_eq_zero_iff.mp hlen.symm
    exact ⟨s, pure_exec s d () none, rfl, fun _ _ => rfl⟩
  | cons i is ih =>
    cases b with
    | nil => simp at hlen
    | cons j js =>
      let s' := Function.update s j (s i)
      obtain ⟨t, hr, ht, hf⟩ :=
        ih js s' (by simpa using hlen)
          (fun z hz ha => dis z (List.mem_cons_of_mem _ hz) (List.mem_cons_of_mem _ ha))
          (List.nodup_cons.mp nd).2
      have hv : Value s' is = Value s is :=
        wide_congr is
          (fun k hk =>
            Function.update_of_ne
              (fun h : k = j =>
                dis k (List.mem_cons_of_mem _ hk) (List.mem_cons.mpr (.inl h)))
              _ _)
      have hj : t j = s i :=
        (hf j (List.nodup_cons.mp nd).1).trans (Function.update_self ..)
      refine
        ⟨t, join_exec (q := fun _ : Unit => copyDigits d is js) (copy_exec s i j) hr,
          ?_, ?_⟩
      · change (t j).val + Rad x * Value t js = _; rw [ht, hv, hj]; rfl
      · intro k hk; obtain ⟨hn, ht⟩ : k ≠ j ∧ k ∉ js := by simpa using hk
        exact (hf k ht).trans (Function.update_of_ne hn _ _)

private def halfBank {R : ℕ} (d : Fin R) (src dst idx : Bank R) : Fragment R Bool :=
  joinF (zeroWide d dst) fun _ =>
    joinF (zeroWide d idx) fun _ =>
      loopF
        (fun odd : Bool =>
          joinF (eqWide d idx src) fun atEnd =>
            if atEnd then pureF d (Sum.inr odd)
            else
              joinF (incWide d idx) fun _ =>
                if odd then joinF (incWide d dst) (fun _ => pureF d (Sum.inl false))
                else pureF d (Sum.inl true))
        false

private theorem half_spec {R : ℕ} {x : List Bool} (d : Fin R) (src dst idx : Bank R)
    (hi : idx.Nodup) (hd : dst.Nodup) (hlen : idx.length = src.length)
    (hlend : dst.length = src.length) (hsi : DisB src idx) (hsd : DisB src dst)
    (hdi : DisB dst idx) (s : NativeStore R x) :
    ∃ b t,
      Executes (halfBank d src dst idx) s b t [] ∧
        Value t dst = Value s src / 2 ∧
          b = decide (Value s src % 2 = 1) ∧ unchanged [dst, idx] s t := by
  let n := Value s src
  let step := fun odd : Bool =>
    joinF (eqWide d idx src) fun atEnd =>
      if atEnd then pureF d (Sum.inr (α := Bool) odd)
      else
        joinF (incWide d idx) fun _ =>
          if odd then
            joinF (incWide d dst) (fun _ => pureF d (Sum.inl (β := Bool) false))
          else pureF d (Sum.inl true)
  have limit := wide_lt s src
  have H (rem v : ℕ) (odd : Bool) (r : NativeStore R x) (he : v + rem = n)
    (hi' : Value r idx = v) (hd' : Value r dst = v / 2) (hs' : Value r src = n)
    (ho : odd = decide (v % 2 = 1)) :
    ∃ b t,
      IterExec step odd r b t [] ∧
        Value t dst = n / 2 ∧ b = decide (n % 2 = 1) ∧ unchanged [dst, idx] r t := by
    induction rem generalizing v odd r with
    | zero =>
      have eq : Value r idx = Value r src := by omega
      have stop := eqWide_spec r d idx src hlen; rw [decide_eq_true eq] at stop
      refine
        ⟨odd, r,
          .done
            (join_exec (q := fun atEnd : Bool =>
              if atEnd then pureF d (Sum.inr (α := Bool) odd) else _) stop
              (pure_exec r d _ none)),
          by omega, ?_, fun _ _ => rfl⟩
      simpa only [Nat.add_zero] using he ▸ ho
    | succ rem ih =>
      have no : Value r idx ≠ Value r src := by omega
      have stop := eqWide_spec r d idx src hlen; rw [decide_eq_false no] at stop
      obtain ⟨carry, u, inc, fu, vu⟩ := incWide_spec d idx hi r
      have hcap : n < Rad x ^ idx.length := hlen ▸ limit
      obtain rfl : carry = false := by cases carry <;> simp_all; omega
      simp only [Bool.false_eq_true, ite_false, add_zero] at vu
      have ud : Value u dst = v / 2 := (sameV fu hdi).trans hd'
      have us : Value u src = n := (sameV fu hsi).trans hs'
      have ui : Value u idx = v + 1 := vu.trans (congrArg (· + 1) hi')
      have go (w : NativeStore R x) (wd : Value w dst = (v + 1) / 2)
        (wi : Value w idx = v + 1) (ws : Value w src = n) (fw : FrameOnly u w dst)
        (hodd : (!odd) = decide ((v + 1) % 2 = 1))
        (hr : Executes (step odd) r (.inl (!odd)) w []) :
        ∃ b t,
          IterExec step odd r b t [] ∧
            Value t dst = n / 2 ∧ b = decide (n % 2 = 1) ∧ unchanged [dst, idx] r t := by
        obtain ⟨b, t, ht, hd'', hb, hf⟩ := ih (v + 1) (!odd) w (by omega) wi wd ws hodd
        exact
          ⟨b, t, .next hr ht, hd'', hb, fun i hh =>
            (hf i hh).trans ((fw i (hh _ (by simp))).trans (fu i (hh _ (by simp))))⟩
      cases odd with
      |
        false =>
        have hn : v % 2 ≠ 1 := fun h => Bool.false_ne_true (ho.trans (decide_eq_true h))
        apply
          go u (by rw [ud]; omega) ui us (fun _ _ => rfl)
            (by simp [show (v + 1) % 2 = 1 by omega])
        exact
          join_exec (q := fun atEnd : Bool =>
            if atEnd then pureF d (.inr false : Bool ⊕ Bool) else _) stop
            (join_exec (q := fun _ : Bool => pureF d (.inl true : Bool ⊕ Bool)) inc
              (pure_exec u d _ none))
      | true =>
        have hv := of_decide_eq_true ho.symm
        obtain ⟨c, w, add, fw, hw⟩ := incWide_spec d dst hd u
        have hcapd : n < Rad x ^ dst.length := hlend ▸ limit
        obtain rfl : c = false := by
          cases c with
          | false => rfl
          | true =>
            change Value w dst + Rad x ^ dst.length = Value u dst + 1 at hw
            omega
        simp only [Bool.false_eq_true, ite_false, add_zero] at hw
        apply
          go w (by change Value w dst = Value u dst + 1 at hw; rw [hw, ud]; omega)
            ((sameV fw (dis_sym hdi)).trans ui) ((sameV fw hsd).trans us) fw
            (by simp [show (v + 1) % 2 ≠ 1 by omega])
        exact
          join_exec (q := fun atEnd : Bool =>
            if atEnd then pureF d (.inr true : Bool ⊕ Bool) else _) stop
            (join_exec (q := fun _ : Bool =>
              joinF (incWide d dst) (fun _ => pureF d (.inl false : Bool ⊕ Bool))) inc
              (join_exec (q := fun _ : Bool => pureF d (.inl false : Bool ⊕ Bool)) add
                (pure_exec w d _ none)))
  obtain ⟨u, hz, zu, fu⟩ := zeroWide_spec d dst s
  obtain ⟨v, hz', zv, fv⟩ := zeroWide_spec d idx u
  obtain ⟨b, t, run, ht, ho, hf⟩ :=
    H n 0 false v (by omega) (wide_zero _ _ zv)
      ((sameV fv hdi).trans (wide_zero _ _ zu)) ((sameV fv hsi).trans (sameV fu hsd))
      rfl
  exact
    ⟨b, t,
      join_exec (q := fun _ => joinF (zeroWide d idx) fun _ => loopF step false) hz
        (join_exec (q := fun _ : Unit => loopF step false) hz' (loop_exec run)),
      ht, ho, fun i hh =>
      (hf i hh).trans ((fv i (hh _ (by simp))).trans (fu i (hh _ (by simp))))⟩

private def writeBits {R : ℕ} (d : Fin R) : List Bool → Fragment R Unit
  | [] => pureF d ()
  | b :: w => joinF (pureF d () (some b)) (fun _ => writeBits d w)

private theorem bits_exec {R : ℕ} {x : List Bool} (d : Fin R) (w : List Bool)
    (s : NativeStore R x) : Executes (writeBits d w) s () s w := by
  induction w with
  | nil => exact pure_exec s d () none
  | cons b w ih =>
    exact join_exec (q := fun _ : Unit => writeBits d w) (pure_exec s d () (some b)) ih

private def BitWord (depth : ℕ) (b : Bool) :=
  List.replicate (2 ^ depth - 1) true ++ [b]

private def rawEscape (depth : ℕ) (n : ℕ) :=
  (Computability.encodeNat n).flatMap (BitWord depth)

private theorem raw_next (depth n : ℕ) (hn : n ≠ 0) :
    rawEscape depth n = BitWord depth (decide (n % 2 = 1)) ++ rawEscape depth (n / 2) := by
  simp only [rawEscape, MetaMathlibExt.TM2Recursive.encodeNat_eq_cons hn,
    List.flatMap_cons]

private structure Arena (R D : ℕ) where
  dummy : Fin R
  slots : ℕ → Bank R
  num : ℕ
  nd (a : ℕ) (h : a < num) : (slots a).Nodup
  length (a : ℕ) (h : a < num) : (slots a).length = D
  dis (a b : ℕ) (ha : a < num) (hb : b < num) (hne : a ≠ b) : DisB (slots a) (slots b)

private def mkArena (N D : ℕ) : Arena (N * D + 1) D
    where
  dummy := ⟨N * D, by omega⟩
  num := N
  slots a := (List.finRange D).map (fun j => Fin.ofNat (N * D + 1) (a * D + j.val))
  length _ _ := by simp
  nd a
    ha := by
    refine List.Nodup.map ?_ (List.nodup_finRange D)
    intro i j h
    have H (v : Fin D) : a * D + v.val < N * D + 1 := by
      have hh := Nat.mul_le_mul_right D ha; rw [Nat.succ_mul] at hh; have := v.isLt
      omega
    have hh := congrArg Fin.val h; simp only [Fin.ofNat, Nat.mod_eq_of_lt (H _)] at hh
    exact Fin.ext (by omega)
  dis a b ha hb
    ne := by
    intro z hz hz'
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    obtain ⟨j, _, he⟩ := List.mem_map.mp hz'
    have H (v : Fin D) (u : ℕ) (hu : u < N) : u * D + v.val < N * D + 1 := by
      have hh := Nat.mul_le_mul_right D hu; rw [Nat.succ_mul] at hh; have := v.isLt
      omega
    have hh := congrArg Fin.val he
    simp only [Fin.ofNat, Nat.mod_eq_of_lt (H _ _ ha),
      Nat.mod_eq_of_lt (H _ _ hb)] at hh
    rcases lt_or_gt_of_ne ne with h | h <;> have hv := Nat.mul_le_mul_right D h <;>
            rw [Nat.succ_mul] at hv <;>
          have := i.isLt <;>
        have := j.isLt <;>
      omega

private def Arena.get {R D} (A : Arena R D) {x} (s : NativeStore R x) (i : ℕ) :=
  wideVal s (A.slots i)

private def Arena.Frame {R D} (A : Arena R D) {x} (s t : NativeStore R x)
    (mods : List ℕ) :=
  ∀ i, i < A.num → i ∉ mods → A.get t i = A.get s i

private theorem Arena.from_frame {R D} (A : Arena R D) {x} {s t : NativeStore R x}
    (ms : List ℕ) (hf : unchanged (ms.map A.slots) s t) (hvalid : ∀ j ∈ ms, j < A.num) :
    A.Frame s t ms := by
  intro i hi hn
  apply sameU hf
  intro b hb; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
  exact A.dis _ _ hi (hvalid j hj) fun he => hn (he ▸ hj)

private def emitNat {R D} (A : Arena R D) (depth arg work : ℕ) : Fragment R Unit :=
  let reg := A.slots
  let d := A.dummy
  let u := reg work
  let v := reg (work + 1)
  let idx := reg (work + 2)
  let z := reg (work + 3)
  joinF (copyDigits d (reg arg) u) fun _ =>
    joinF (zeroWide d z) fun _ =>
      loopF
        (fun _ : Unit =>
          joinF (eqWide d u z) fun done =>
            if done then pureF d (Sum.inr (α := Unit) ())
            else
              joinF (halfBank d u v idx) fun b =>
                joinF (writeBits d (BitWord depth b)) fun _ =>
                  joinF (copyDigits d v u) fun _ => pureF d (Sum.inl (β := Unit) ()))
        ()

private theorem emitNat_spec {R D} (A : Arena R D) {x} (s : NativeStore R x)
    (depth arg f : ℕ) (ha : arg < f) (cap : f + 3 < A.num) :
    ∃ t,
      Executes (emitNat A depth arg f) s () t (rawEscape depth (A.get s arg)) ∧
        A.Frame s t [f, f + 1, f + 2, f + 3] := by
  let u := A.slots f; let v := A.slots (f + 1); let idx := A.slots (f + 2)
  let z := A.slots (f + 3); let d := A.dummy
  let step := fun _ : Unit =>
    joinF (eqWide d u z) fun done =>
      if done then pureF d (Sum.inr (α := Unit) ())
      else
        joinF (halfBank d u v idx) fun b =>
          joinF (writeBits d (BitWord depth b)) fun _ =>
            joinF (copyDigits d v u) fun _ => pureF d (Sum.inl (β := Unit) ())
  have hlen (i j : ℕ) (hi : i < A.num) (hj : j < A.num) :=
    (A.length i hi).trans (A.length j hj).symm
  have dis_uv : DisB u v := A.dis _ _ (by omega) (by omega) (by omega)
  have dis_iu : DisB u idx := A.dis _ _ (by omega) (by omega) (by omega)
  have dis_vi : DisB v idx := A.dis _ _ (by omega) (by omega) (by omega)
  have dis_zu : DisB z u := A.dis _ _ (by omega) (by omega) (by omega)
  have dis_zv : DisB z v := A.dis _ _ (by omega) (by omega) (by omega)
  have dis_zi : DisB z idx := A.dis _ _ (by omega) (by omega) (by omega)
  have hu := A.nd f (by omega); have hv := A.nd (f + 1) (by omega)
  have hi := A.nd (f + 2) (by omega)
  have H (n : ℕ) (r : NativeStore R x) (hn : Value r u = n) (hz : Value r z = 0) :
    ∃ t, IterExec step () r () t (rawEscape depth n) ∧ unchanged [u, v, idx] r t := by
    induction n using Nat.strong_induction_on generalizing r with
    | _ n ih =>
      have eq := eqWide_spec r d u z (hlen _ _ (by omega) (by omega))
      by_cases h0 : n = 0
      · rw [decide_eq_true ((hn.trans h0).trans hz.symm)] at eq; rw [h0]
        exact
          ⟨r,
            .done
              (join_exec (q := fun done : Bool =>
                if done then pureF d (Sum.inr (α := Unit) ()) else _) eq
                (pure_exec r d _ none)),
            fun _ _ => rfl⟩
      · rw [decide_eq_false (fun he => h0 (hn.symm.trans (he.trans hz)))] at eq
        obtain ⟨b, t, hf, ht, hb, hkeep⟩ :=
          half_spec d u v idx hi hv (hlen _ _ (by omega) (by omega))
            (hlen _ _ (by omega) (by omega)) dis_iu dis_uv dis_vi r
        obtain ⟨w, copy, hw, wkeep⟩ :=
          copyDigits_spec d v u t (hlen _ _ (by omega) (by omega)) (dis_sym dis_uv) hu
        obtain ⟨k, hr, ff⟩ :=
          ih (n / 2) (Nat.div_lt_self (by omega) (by decide)) w (by rw [hw, ht, hn])
            (by
              rw [sameV wkeep dis_zu,
                sameU hkeep z
                  (fun j hj => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
                    rcases hj with rfl | rfl <;> assumption),
                hz])
        let afterB (b : Bool) :=
          joinF (writeBits d (BitWord depth b)) fun _ : Unit =>
            joinF (copyDigits d v u) (fun _ => pureF d (Sum.inl (β := Unit) ()))
        have cpy :
          Executes
            (joinF (copyDigits d v u) (fun _ => pureF d (Sum.inl (β := Unit) ()))) t
            (.inl ()) w [] :=
          join_exec (q := fun _ : Unit => pureF d (Sum.inl (β := Unit) ())) copy
            (pure_exec w d _ none)
        have hprint : Executes (afterB b) t (.inl ()) w (BitWord depth b) := by
          simpa only [List.append_nil, afterB] using
            join_exec (q := fun _ : Unit =>
              joinF (copyDigits d v u) (fun _ => pureF d (Sum.inl (β := Unit) ())))
              (bits_exec d _ t) cpy
        have nxt : Executes (step ()) r (.inl ()) w (BitWord depth b) :=
          join_exec (q := fun done : Bool =>
            if done then pureF d (Sum.inr (α := Unit) ())
            else joinF (halfBank d u v idx) afterB)
            (w := []) (v := BitWord depth b) eq
            (join_exec (q := afterB) (w := []) (v := BitWord depth b) hf hprint)
        refine
          ⟨k, ?_, fun i H =>
            (ff i H).trans
              ((wkeep i (H _ (by simp))).trans
                (hkeep i (fun j hj => H j (List.mem_cons_of_mem _ hj))))⟩
        rw [raw_next depth n h0, ← hn, ← hb, hn]; exact .next nxt hr
  obtain ⟨a, cp, h1, k1⟩ :=
    copyDigits_spec d (A.slots arg) u s (hlen _ _ (by omega) (by omega))
      (A.dis _ _ (by omega) (by omega) (by omega)) hu
  obtain ⟨b, clear, zc, k2⟩ := zeroWide_spec d z a
  obtain ⟨t, hr, k3⟩ := H _ b ((sameV k2 (dis_sym dis_zu)).trans h1) (wide_zero _ _ zc)
  refine
    ⟨t,
      join_exec (q := fun _ : Unit => joinF (zeroWide d z) fun _ => loopF step ()) cp
        (join_exec (q := fun _ : Unit => loopF step ()) clear (loop_exec hr)),
      ?_⟩
  apply A.from_frame
  · intro i h
    apply
      (k3 i (fun j hj => ?_)).trans
        ((k2 i (h z (by simp [z]))).trans (k1 i (h u (by simp [u]))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> apply h <;> simp [u, v, idx]
  · intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> omega

private def chunkN {R D} (A : Arena R D) (u v scratch : ℕ) : Fragment R Unit :=
  joinF (emitNat A 3 u scratch) fun _ =>
    joinF (writeBits A.dummy [true, true, true, false]) fun _ =>
      joinF (emitNat A 2 v scratch) fun _ => writeBits A.dummy [true, false]

private theorem edgeChunk_bits (a b : ℕ) :
    edgeChunk a b =
      rawEscape 3 a ++ [true, true, true, false] ++ rawEscape 2 b ++ [true, false] := by
  let esc := fun w : List Bool => w.flatMap fun b => [true, b]
  have H (v : List Bool) :
    MetaMathlibExt.BitstringEncoding.delimit v = esc v ++ [false] := by
    induction v with
    | nil => rfl
    | cons b v ih => exact congrArg (fun w => true :: b :: w) ih
  change
    esc
        (MetaMathlibExt.BitstringEncoding.delimit
          (MetaMathlibExt.BitstringEncoding.delimit (Computability.encodeNat a) ++
            Computability.encodeNat b)) =
      _
  simp only [H, esc, List.flatMap_append, List.flatMap_assoc, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.append_assoc]
  rfl

private theorem chunkN_spec {R D} (A : Arena R D) (u v f : ℕ) (hu : u < f) (hv : v < f)
    (hm : f + 3 < A.num) {x} (s : NativeStore R x) :
    ∃ t,
      Executes (chunkN A u v f) s () t (edgeChunk (A.get s u) (A.get s v)) ∧
        A.Frame s t [f, f + 1, f + 2, f + 3] := by
  obtain ⟨t₁, h₁, k₁⟩ := emitNat_spec A s 3 u f hu hm
  obtain ⟨t, h₂, k₂⟩ := emitNat_spec A t₁ 2 v f hv hm
  have hval :=
    k₁ v (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rw [hval] at h₂
  rw [edgeChunk_bits, List.append_assoc, List.append_assoc]
  refine
    ⟨t,
      join_exec (q := fun _ : Unit =>
        joinF (writeBits A.dummy [true, true, true, false]) fun _ =>
          joinF (emitNat A 2 v f) fun _ => writeBits A.dummy [true, false])
        (w := rawEscape 3 (A.get s u)) h₁ ?_,
      fun i hi hn => (k₂ i hi hn).trans (k₁ i hi hn)⟩
  exact
    join_exec (q := fun _ : Unit =>
      joinF (emitNat A 2 v f) fun _ => writeBits A.dummy [true, false]) (w :=
      [true, true, true, false]) (bits_exec A.dummy _ t₁)
      (join_exec (q := fun _ : Unit => writeBits A.dummy [true, false]) (w :=
        rawEscape 2 (A.get s v)) h₂ (bits_exec A.dummy _ t))

private def Arena.Below {R D} (A : Arena R D) {x} (s t : NativeStore R x) (n : ℕ) :=
  ∀ i, i < n → A.get t i = A.get s i

private def Arena.C {R D} (_A : Arena R D) (x : List Bool) :=
  Rad x ^ D

private theorem val_ltC {R D} (A : Arena R D) {x} (s : NativeStore R x) {r}
    (h : r < A.num) : A.get s r < A.C x := by
  simpa only [Arena.get, Arena.C, ← A.length r h] using wide_lt s (A.slots r)

private theorem below_trans {R D} {A : Arena R D} {x} {s t u : NativeStore R x} {j k n}
    (h : A.Below s t j) (g : A.Below t u k) (a : n ≤ j) (b : n ≤ k) : A.Below s u n :=
  fun i hi => (g i (hi.trans_le b)).trans (h i (hi.trans_le a))

private abbrev ACalc {R D} (A : Arena R D) {x} (p : Fragment R Unit)
    (s : NativeStore R x) (dst : ℕ) (value : ℕ) :=
  ∃ t, Executes p s () t [] ∧ A.get t dst = value ∧ A.Below s t dst

private def resetA {R D} (A : Arena R D) (i : ℕ) :=
  zeroWide A.dummy (A.slots i)

private def bumpA {R D} (A : Arena R D) (i : ℕ) :=
  joinF (incWide A.dummy (A.slots i)) fun _ => pureF A.dummy ()

private def cpA {R D} (A : Arena R D) (src dst : ℕ) :=
  copyDigits A.dummy (A.slots src) (A.slots dst)

private def eqA {R D} (A : Arena R D) (a b : ℕ) :=
  eqWide A.dummy (A.slots a) (A.slots b)

private def repA {R D} (A : Arena R D) (i n : ℕ) (p : Fragment R Unit) :=
  counted A.dummy (A.slots i) (A.slots n) p

private theorem reset_spec {R D} (A : Arena R D) {x} (s : NativeStore R x) {dst}
    (hv : dst < A.num) : ACalc A (resetA A dst) s dst 0 := by
  obtain ⟨t, hr, hv', hf⟩ := zeroWide_spec A.dummy (A.slots dst) s
  exact
    ⟨t, hr, wide_zero _ _ hv', fun i hi =>
      sameV hf (A.dis i dst (by omega) hv (by omega))⟩

private theorem bump_spec {R D} (A : Arena R D) {x} (s : NativeStore R x) {dst}
    (hv : dst < A.num) : ACalc A (bumpA A dst) s dst ((A.get s dst + 1) % A.C x) := by
  obtain ⟨b, t, h, k, ht⟩ := incWide_spec A.dummy (A.slots dst) (A.nd dst hv) s
  have H := wide_lt t (A.slots dst)
  have eq : A.get t dst = (A.get s dst + 1) % A.C x := by
    change wideVal t _ = (wideVal s _ + 1) % (Rad x ^ D); rw [← ht, A.length dst hv]
    rw [A.length dst hv] at H; cases b <;> simp [Nat.mod_eq_of_lt H]
  exact
    ⟨t,
      join_exec (q := fun _ : Bool => pureF A.dummy ()) h (pure_exec t A.dummy () none),
      eq, fun i hi => sameV k (A.dis i dst (by omega) hv (by omega))⟩

private theorem cp_spec {R D} (A : Arena R D) {x} (s : NativeStore R x) {src dst}
    (hs : src < A.num) (hd : dst < A.num) (ne : src ≠ dst) :
    ∃ t,
      Executes (cpA A src dst) s () t [] ∧
        A.get t dst = A.get s src ∧ ∀ i, i < A.num → i ≠ dst → A.get t i = A.get s i := by
  obtain ⟨t, h, v, f⟩ :=
    copyDigits_spec A.dummy (A.slots src) (A.slots dst) s
      ((A.length _ hs).trans (A.length _ hd).symm) (A.dis _ _ hs hd ne) (A.nd _ hd)
  exact ⟨t, h, v, fun i hi h' => sameV f (A.dis _ _ hi hd h')⟩

private theorem eq_spec {R D} (A : Arena R D) {x} (s : NativeStore R x) {src dst}
    (hs : src < A.num) (hd : dst < A.num) :
    Executes (eqA A src dst) s (decide (A.get s src = A.get s dst)) s [] :=
  eqWide_spec _ _ _ _ ((A.length _ hs).trans (A.length _ hd).symm)

private def repeatLit {R D} (A : Arena R D) (i : ℕ) : ℕ → Fragment R Unit
  | 0 => resetA A i
  | n + 1 => joinF (repeatLit A i n) (fun _ => bumpA A i)

private theorem repeatLit_spec {R D} (A : Arena R D) {x} (s : NativeStore R x) {dst}
    (hv : dst < A.num) (n : ℕ) : ACalc A (repeatLit A dst n) s dst (n % A.C x) := by
  induction n with
  | zero => simpa only [repeatLit, Nat.zero_mod] using reset_spec A s hv
  | succ n ih =>
    obtain ⟨t, h₁, hv', fk₁⟩ := ih
    obtain ⟨u, h₂, he, fk₂⟩ := bump_spec A t hv
    exact
      ⟨u, join_exec (q := fun _ : Unit => bumpA A dst) h₁ h₂, by
        rw [he, hv', Nat.mod_add_mod], below_trans fk₁ fk₂ le_rfl le_rfl⟩

private def halfA {R D} (A : Arena R D) (i : ℕ) :=
  joinF (halfBank A.dummy (A.slots i) (A.slots (i + 1)) (A.slots (i + 2)))
    (fun _ => cpA A (i + 1) i)

private theorem halfA_spec {R D} (A : Arena R D) {x} (s : NativeStore R x) {i}
    (hi : i + 2 < A.num) : ACalc A (halfA A i) s i (A.get s i / 2) := by
  obtain ⟨b, t, h, ht, _, hf⟩ :=
    half_spec A.dummy (A.slots i) (A.slots (i + 1)) (A.slots (i + 2))
      (A.nd _ (by omega)) (A.nd _ (by omega))
      ((A.length _ (by omega)).trans (A.length _ (by omega)).symm)
      ((A.length _ (by omega)).trans (A.length _ (by omega)).symm)
      (A.dis _ _ (by omega) (by omega) (by omega))
      (A.dis _ _ (by omega) (by omega) (by omega))
      (A.dis _ _ (by omega) (by omega) (by omega)) s
  obtain ⟨u, hc, hu, fu⟩ :=
    cp_spec A t (src := i + 1) (dst := i) (by omega) (by omega) (by omega)
  refine ⟨u, join_exec (q := fun _ : Bool => cpA A (i + 1) i) h hc, hu.trans ht, ?_⟩
  intro j hj
  apply (fu j (by omega) (by omega)).trans
  apply sameU hf
  intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;>
    exact
      A.dis _ _ (by omega) (by omega)
        (by omega)

-- The counted loop adds one index bank and leaves the limit bank unchanged.

private theorem rep_spec {R D} (A : Arena R D) {x} (s : NativeStore R x) {idx lim}
    (hi : idx < A.num) (hl : lim < A.num) (hne : idx ≠ lim) (P : Fragment R Unit)
    (N : ℕ) (val : A.get s lim = N) (Inv : ℕ → NativeStore R x → Prop) (h0 : Inv 0 s)
    (hframe : ∀ n {a b}, Inv n a → FrameOnly a b (A.slots idx) → Inv n b)
    (F : ℕ → List Bool)
    (body :
      ∀ n r,
        n < N →
          Inv n r →
            A.get r idx = n →
              A.get r lim = N →
                ∃ u,
                  Executes P r () u (F n) ∧
                    Inv (n + 1) u ∧ A.get u idx = n ∧ A.get u lim = N) :
    ∃ t, Executes (repA A idx lim P) s () t ((List.range N).flatMap F) ∧ Inv N t := by
  let d := A.dummy; let I := A.slots idx; let L := A.slots lim
  let step := fun _ : Unit =>
    joinF (eqWide d I L) fun same =>
      if same then pureF d (Sum.inr (α := Unit) ())
      else
        joinF P fun _ => joinF (incWide d I) fun _ => pureF d (Sum.inl (β := Unit) ())
  have H (m n : ℕ) (r : NativeStore R x) (he : n + m = N) (iv : Inv n r)
    (pv : Value r I = n) (lv : Value r L = N) :
    ∃ t,
      IterExec step () r () t ((List.range m).flatMap (fun j => F (n + j))) ∧ Inv N t := by
    induction m generalizing n r with
    | zero =>
      have hh : Value r I = Value r L := by omega
      have test := eq_spec A r hi hl
      rw [decide_eq_true (show A.get r idx = A.get r lim from hh)] at test
      exact
        ⟨r,
          .done
            (join_exec (q := fun b : Bool =>
              if b then pureF d (Sum.inr (α := Unit) ()) else _) test
              (pure_exec r d _ none)),
          (show n = N by omega) ▸ iv⟩
    | succ m
      ih =>
      have test := eqWide_spec r d I L ((A.length _ hi).trans (A.length _ hl).symm)
      rw [decide_eq_false (fun h => by omega : ¬Value r I = Value r L)] at test
      obtain ⟨u, b, ivu, pu, lu⟩ := body n r (by omega) iv pv lv
      obtain ⟨c, w, inc, fr, vw⟩ := incWide_spec d I (A.nd _ hi) u
      have cap : N < Rad x ^ I.length := by
        rw [A.length _ hi]
        exact val ▸ val_ltC A s hl
      change Value w I + (if c then Rad x ^ I.length else 0) = A.get u idx + 1 at vw
      obtain rfl : c = false := by
        cases c with
        | false => rfl
        | true => simp only [ite_true] at vw; omega
      simp only [Bool.false_eq_true, ite_false, add_zero, pu] at vw
      have wl := (sameV fr (A.dis _ _ hl hi hne.symm)).trans lu
      obtain ⟨t, rest, ht⟩ := ih (n + 1) w (by omega) (hframe _ ivu fr) vw wl
      let inc' := joinF (incWide d I) (fun _ : Bool => pureF d (Sum.inl (β := Unit) ()))
      have add : Executes inc' u (.inl ()) w [] :=
        join_exec (q := fun _ : Bool => pureF d (Sum.inl (β := Unit) ())) inc
          (pure_exec w d _ none)
      have b' := join_exec (q := fun _ : Unit => inc') b add
      simp only [List.append_nil] at b'
      have go : Executes (step ()) r (.inl ()) w (F n) :=
        join_exec (q := fun same : Bool =>
          if same then pureF d (Sum.inr (α := Unit) ()) else joinF P (fun _ => inc'))
          (w := []) test b'
      refine ⟨t, ?_, ht⟩
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simpa only [Nat.add_zero, Function.comp_def, Nat.add_assoc, Nat.add_comm 1] using
        IterExec.next go rest
  obtain ⟨u, z, zu, fu⟩ := zeroWide_spec d I s
  obtain ⟨t, hr, ht⟩ :=
    H N 0 u (by omega) (hframe _ h0 fu) (wide_zero _ _ zu)
      ((sameV fu (A.dis _ _ hl hi hne.symm)).trans val)
  refine ⟨t, ?_, ht⟩
  change Executes (joinF (zeroWide d I) (fun _ => loopF step ())) s () t _
  simpa only [Nat.zero_add, List.nil_append] using
    join_exec (q := fun _ : Unit => loopF step ()) z (loop_exec hr)

private abbrev Silent {R : ℕ} {L : Type} {x : List Bool} (P : RegProg R L)
    (out : L → Option Bool) (a b : RegCfg R L x) :=
  ∀ pre : List Bool, ReflTransGen (OutputStep P out x) (a, pre) (b, pre)

private theorem quiet {R : ℕ} {L : Type} {x : List Bool} {P : RegProg R L}
    {out : L → Option Bool} {a b : RegCfg R L x} (h : RegStep P x a b)
    (o : out a.label = none) : Silent P out a b := fun _ => .single ⟨h, by rw [o]; simp⟩

private theorem quiet_trans {R : ℕ} {L : Type} {x : List Bool} {P : RegProg R L}
    {out : L → Option Bool} {a b c : RegCfg R L x} (h : Silent P out a b)
    (g : Silent P out b c) : Silent P out a c := fun pre => (h pre).trans (g pre)

private inductive ScanOp
  | left
  | check
  | reset
  | read
  | test
  | bump
  | right
  | hit
  | over
  deriving DecidableEq

private instance scanOps : Fintype ScanOp :=
  Fintype.ofList [.left, .check, .reset, .read, .test, .bump, .right, .hit, .over]
    fun i => by
    cases i <;>
      decide

-- Read a position (0 is the leading blank), or count the input if no position is supplied.

private def scanInst {R : ℕ} {T : Type} (idx : Fin R) (arg : Option (Fin R))
    (e : ScanOp → T) (k : Option Bool → T) : ScanOp → RegInst R T
  | .left => .inMoveLeft (e .check)
  | .check => .inBranch (e .reset) (e .left) (e .left)
  | .reset => .zero idx (e .test)
  | .test =>
    match arg with
    | some a => .eq a idx (e .hit) (e .right)
    | none => .inMoveRight (e .read)
  | .right => .inMoveRight (e .bump)
  | .bump => .inc idx (e .test) (e .over)
  | .read => .inBranch (k none) (e .bump) (e .bump)
  | .hit => .inBranch (k none) (k (some false)) (k (some true))
  | .over => .reject

private def scanF {R : ℕ} (idx : Fin R) (arg : Option (Fin R)) :
    Fragment R (Option Bool) where
  Lab := ScanOp
  enter := .left
  inst e k := scanInst idx arg e k
  emit _ := none
  det e k l := by cases l <;> cases arg <;> simp [scanInst]

private theorem goLeft {R : ℕ} {L : Type} {x : List Bool} {P : RegProg R L}
    {out : L → Option Bool} {left test fin : L} (hl : P.inst left = .inMoveLeft test)
    (hb : P.inst test = .inBranch fin left left) (o₁ : out left = none)
    (o₂ : out test = none) (p : Fin (x.length + 2)) (s : NativeStore R x) :
    Silent P out ⟨left, p, s⟩ ⟨fin, 0, s⟩ := by
  have l (v : Fin (x.length + 2)) :
    Silent P out ⟨left, v, s⟩ ⟨test, moveInputPos v .neg, s⟩ :=
    quiet (.inMoveLeft hl) o₁
  have back (i : ℕ) (h : i ≤ x.length) (v : Fin (x.length + 2)) (hp : v.val = i) :
    Silent P out ⟨test, v, s⟩ ⟨fin, 0, s⟩ := by
    induction i generalizing v with
    | zero =>
      obtain rfl : v = 0 := Fin.ext hp
      exact quiet (.inBranchNone hb (by simp [inputTapeAt])) o₂
    | succ i
      ih =>
      have hs : inputTapeAt x v.val = some x[i] := by
        simp [inputTapeAt, hp, List.getElem?_eq_getElem h]
      have br : RegStep P x ⟨test, v, s⟩ ⟨left, v, s⟩ := by
        cases he : x[i] <;> rw [he] at hs <;>
          first
          | exact .inBranchFalse hb hs
          | exact .inBranchTrue hb hs
      apply quiet_trans (quiet br o₂) (quiet_trans (l v) (ih (by omega) _ ?_))
      rw [moveInputPos_neg_of_ne_left v (fun h => by simp [h] at hp)]; simp [hp]
  apply quiet_trans (l p) (back _ ?_ _ rfl)
  have h := val_moveInputPos_eq p .neg
  change ((moveInputPos p .neg).val : ℤ) = min _ (max 0 ((p.val : ℤ) + (-1))) at h
  have := p.isLt; omega

private def seekPos (x : List Bool) (i : ℕ) : Fin (x.length + 2) :=
  ⟨min i (x.length + 1), by omega⟩

private theorem seekPos_succ (x : List Bool) (i : ℕ) :
    moveInputPos (seekPos x i) .pos = seekPos x (i + 1) := by
  apply Fin.ext; have h := val_moveInputPos_eq (seekPos x i) .pos
  change
    ((moveInputPos (seekPos x i) .pos).val : ℤ) =
      min _ (max 0 (((seekPos x i).val : ℤ) + 1)) at h
  simp only [seekPos] at h ⊢; omega

private theorem seekSymbol (x : List Bool) (i : ℕ) :
    inputTapeAt x (seekPos x i).val = inputTapeAt x i := by
  by_cases h : i ≤ x.length + 1
  · simp [seekPos, Nat.min_eq_left h]
  · simp [seekPos, Nat.min_eq_right (by omega : x.length + 1 ≤ i), inputTapeAt,
      show i ≠ 0 by omega, List.getElem?_eq_none (by omega : x.length ≤ i - 1)]

private theorem readOne {R : ℕ} {x : List Bool} (idx arg : Fin R) (ne : arg ≠ idx)
    (s : NativeStore R x) :
    Executes (scanF idx (some arg)) s (inputTapeAt x (s arg).val)
      (Function.update s idx (s arg)) [] := by
  intro T P out e k ins outp pos pre
  let S (v : Fin (Rad x)) := Function.update s idx v
  let n := (s arg).val
  have go (rem : ℕ) (v : Fin (Rad x)) (hv : v.val + rem = n) :
    Silent P out ⟨e .test, seekPos x v.val, S v⟩
      ⟨k (inputTapeAt x n), seekPos x n, S (s arg)⟩ := by
    induction rem generalizing v with
    | zero =>
      have h : v = s arg := Fin.ext (by omega); subst v
      apply
        quiet_trans
          (quiet (RegStep.eqYes (no := e .right) (ins .test) (by simp [S, ne]))
            (outp .test))
      have he := seekSymbol x n
      cases hs : inputTapeAt x n with
      | none => exact quiet (.inBranchNone (ins .hit) (he.trans hs)) (outp .hit)
      | some b =>
        cases b <;>
          first
          | exact quiet (.inBranchFalse (ins .hit) (he.trans hs)) (outp .hit)
          | exact quiet (.inBranchTrue (ins .hit) (he.trans hs)) (outp .hit)
    | succ rem
      ih =>
      have hlt : v.val + 1 < Rad x := by have h : n < Rad x := (s arg).isLt; omega
      let v' : Fin (Rad x) := ⟨_, hlt⟩
      have hh : S v arg ≠ S v idx := by
        simp only [ne_eq, ne, not_false_eq_true, Function.update_of_ne,
          Function.update_self, S]
        intro he; have hh := congrArg Fin.val he; change n = v.val at hh; omega
      apply
        quiet_trans (quiet (RegStep.eqNo (yes := e .hit) (ins .test) hh) (outp .test))
      apply quiet_trans (quiet (RegStep.inMoveRight (ins .right)) (outp .right))
      rw [seekPos_succ]
      have hs :
        RegStep P x ⟨e .bump, seekPos x v'.val, S v⟩
          ⟨e .test, seekPos x v'.val, S v'⟩ := by
        have hh :=
          RegStep.incOk (P := P) (x := x) (c := ⟨e .bump, seekPos x v'.val, S v⟩) (r :=
            idx) (ok := e .test) (ov := e .over) (ins .bump)
            (by change (S v idx).val + 1 < _; simpa [S] using hlt)
        simpa [S, v'] using hh
      exact quiet_trans (quiet hs (outp .bump)) (ih v' (by dsimp [v']; omega))
  refine ⟨seekPos x n, ?_⟩
  have hr :=
    goLeft (x := x) (P := P) (out := out) (ins .left) (ins .check) (outp .left)
      (outp .check) pos s
  have hz : RegStep P x ⟨e .reset, 0, s⟩ ⟨e .test, 0, S 0⟩ := .zero (ins .reset)
  rw [List.append_nil]
  exact (quiet_trans hr (quiet_trans (quiet hz (outp .reset)) (go n 0 (by simp)))) pre

private theorem scanLength {R : ℕ} {x : List Bool} (idx : Fin R) (s : NativeStore R x) :
    Executes (scanF idx none) s none
      (Function.update s idx ⟨x.length, Nat.lt_size_self _⟩) [] := by
  intro T P out e k ins outp pos pre
  let S (i : ℕ) (hi : i ≤ x.length) :=
    Function.update s idx (⟨i, lt_of_le_of_lt hi (Nat.lt_size_self _)⟩ : Fin (Rad x))
  have go (rem i : ℕ) (he : i + rem = x.length) :
    Silent P out ⟨e .test, seekPos x i, S i (by omega)⟩
      ⟨k none, seekPos x (x.length + 1), S x.length le_rfl⟩ := by
    apply quiet_trans (quiet (RegStep.inMoveRight (ins .test)) (outp .test))
    rw [seekPos_succ]
    induction rem generalizing i with
    | zero =>
      obtain rfl : i = x.length := by omega
      exact
        quiet (.inBranchNone (ins .read) (by rw [seekSymbol]; simp [inputTapeAt]))
          (outp .read)
    | succ rem ih =>
      have hi : i < x.length := by omega
      have hs : inputTapeAt x (seekPos x (i + 1)).val = some x[i] := by
        rw [seekSymbol]
        simp [inputTapeAt, List.getElem?_eq_getElem hi]
      have br :
        RegStep P x ⟨e .read, seekPos x (i + 1), S i hi.le⟩
          ⟨e .bump, seekPos x (i + 1), S i hi.le⟩ := by
        cases hb : x[i] <;> rw [hb] at hs <;>
          first
          | exact .inBranchFalse (ins .read) hs
          | exact .inBranchTrue (ins .read) hs
      have inc :
        RegStep P x ⟨e .bump, seekPos x (i + 1), S i hi.le⟩
          ⟨e .test, seekPos x (i + 1), S (i + 1) hi⟩ := by
        have hb :=
          RegStep.incOk (P := P) (x := x) (c := ⟨e .bump, seekPos x (i + 1), S i hi.le⟩)
            (r := idx) (ok := e .test) (ov := e .over) (ins .bump)
            (by
              change (S i hi.le idx).val + 1 < _; simp only [S, Function.update_self]
              exact lt_of_le_of_lt hi (Nat.lt_size_self _))
        simpa [S] using hb
      have move :
        RegStep P x ⟨e .test, seekPos x (i + 1), S (i + 1) hi⟩
          ⟨e .read, seekPos x (i + 1 + 1), S (i + 1) hi⟩ := by
        have hs :=
          RegStep.inMoveRight (P := P) (x := x) (c :=
            ⟨e .test, seekPos x (i + 1), S (i + 1) hi⟩) (next := e .read) (ins .test)
        simpa only [seekPos_succ] using hs
      exact
        quiet_trans (quiet br (outp .read))
          (quiet_trans (quiet inc (outp .bump))
            (quiet_trans (quiet move (outp .test)) (ih (i + 1) (by omega))))
  refine ⟨seekPos x (x.length + 1), ?_⟩; rw [List.append_nil]
  have hr :=
    goLeft (x := x) (P := P) (out := out) (ins .left) (ins .check) (outp .left)
      (outp .check) pos s
  have hz : RegStep P x ⟨e .reset, 0, s⟩ ⟨e .test, 0, S 0 (by omega)⟩ :=
    .zero (ins .reset)
  exact
    (quiet_trans hr (quiet_trans (quiet hz (outp .reset)) (go x.length 0 (by omega))))
      pre

private def countLen {R D} (A : Arena R D) (dst : ℕ) : Fragment R Unit :=
  match A.slots dst with
  | [] => pureF A.dummy ()
  | i :: _ =>
    joinF (resetA A dst) (fun _ => joinF (scanF i none) (fun _ => pureF A.dummy ()))

private theorem length_spec {R D} (A : Arena R D) {x} (s : NativeStore R x) (hD : 0 < D)
    {dst} (h : dst < A.num) : ACalc A (countLen A dst) s dst x.length := by
  obtain ⟨i, is, hs⟩ :=
    List.exists_cons_of_ne_nil
      (show A.slots dst ≠ [] from fun he => by
        have hh := A.length dst h; rw [he] at hh
        change 0 = D at hh; omega)
  have nd := A.nd dst h; rw [hs] at nd
  obtain ⟨u, hz, z, f⟩ := zeroWide_spec A.dummy (A.slots dst) s
  let t := Function.update u i (⟨x.length, Nat.lt_size_self _⟩ : Fin (Rad x))
  have hz' : wideVal t is = 0 :=
    wide_zero _ _
      (fun j hj =>
        (Function.update_of_ne (fun he : j = i => (List.nodup_cons.mp nd).1 (he ▸ hj)) _
              _).trans
          (z j (hs ▸ List.mem_cons_of_mem _ hj)))
  rw [countLen, hs]
  refine
    ⟨t,
      join_exec (q := fun _ : Unit => joinF (scanF i none) (fun _ => pureF A.dummy ()))
        hz
        (join_exec (q := fun _ : Option Bool => pureF A.dummy ()) (scanLength i u)
          (pure_exec t A.dummy () none)),
      ?_, ?_⟩
  · simp [Arena.get, hs, wideVal, hz', t]
  · intro j hj; apply sameV _ (A.dis j dst (by omega) h (by omega)); intro l hl
    have hn : l ≠ i := fun he => hl (hs ▸ (he ▸ List.mem_cons_self))
    exact (Function.update_of_ne hn _ _).trans (f l hl)

private def symbolN : Option Bool → ℕ
  | none => 2
  | some b => b.toNat

private def readAtBank {R D} (A : Arena R D) (f : ℕ) : Fragment R Unit :=
  match A.slots f, A.slots (f + 1) with
  | i :: is, j :: js =>
    joinF (resetA A (f + 1)) fun _ =>
      joinF (eqWide A.dummy is js) fun small =>
        if small then joinF (scanF j (some i)) (fun o => repeatLit A f (symbolN o))
        else repeatLit A f 2
  | _, _ => pureF A.dummy ()

private theorem readAt_spec {R D} (A : Arena R D) {x} (s : NativeStore R x) (hD : 0 < D)
    {f} (h : f + 1 < A.num) :
    ACalc A (readAtBank A f) s f ((symbolN (inputTapeAt x (A.get s f))) % A.C x) := by
  have non (i : ℕ) (hi : i < A.num) : A.slots i ≠ [] := by
    intro he
    have hh := A.length i hi; rw [he] at hh; change 0 = D at hh; omega
  obtain ⟨i, is, hs⟩ := List.exists_cons_of_ne_nil (non f (by omega))
  obtain ⟨j, js, hs'⟩ := List.exists_cons_of_ne_nil (non (f + 1) h)
  obtain ⟨t, z, zero, hf⟩ := zeroWide_spec A.dummy (A.slots (f + 1)) s
  have dis := A.dis f (f + 1) (by omega) h (by omega)
  have nonj : j ∈ A.slots (f + 1) := hs' ▸ List.mem_cons_self
  have disi : i ∉ A.slots (f + 1) := dis i (hs ▸ List.mem_cons_self)
  have ne : i ≠ j := fun he => disi (he ▸ nonj)
  have hz := wide_zero js t (fun a ha => zero a (hs' ▸ List.mem_cons_of_mem _ ha))
  have hl := (A.length f (by omega)).trans (A.length (f + 1) h).symm
  rw [hs, hs', List.length_cons, List.length_cons] at hl
  have test := eqWide_spec t A.dummy is js (Nat.succ.inj hl)
  have zBelow : A.Below s t f := fun l hl =>
    sameV hf (A.dis l (f + 1) (by omega) h (by omega))
  have val : A.get s f = (t i).val + Rad x * wideVal t is := by
    unfold Arena.get
    rw [← show wideVal t (A.slots f) = wideVal s (A.slots f) from sameV hf dis]
    rw [hs]; rfl
  rw [readAtBank, hs, hs']
  by_cases sm : wideVal t is = wideVal t js
  · rw [decide_eq_true sm] at test
    have hp : A.get s f = (t i).val := by rw [val, sm, hz]; simp
    let u := Function.update t j (t i)
    have r := readOne j i ne t
    obtain ⟨v, set, hv, setFrame⟩ :=
      repeatLit_spec A u (dst := f) (by omega) (symbolN (inputTapeAt x (t i).val))
    refine
      ⟨v,
        join_exec (q := fun _ : Unit =>
          joinF (eqWide A.dummy is js) fun small =>
            if small then joinF (scanF j (some i)) (fun o => repeatLit A f (symbolN o))
            else repeatLit A f 2)
          z
          (join_exec (q := fun small : Bool =>
            if small then joinF (scanF j (some i)) (fun o => repeatLit A f (symbolN o))
            else repeatLit A f 2)
            test (join_exec (q := fun o => repeatLit A f (symbolN o)) r set)),
        hp ▸ hv, ?_⟩
    intro l hl; rw [setFrame l hl]; apply Eq.trans _ (zBelow l hl)
    apply wide_congr; intro k hk
    exact
      Function.update_of_ne
        (fun he : k = j => A.dis l (f + 1) (by omega) h (by omega) k hk (he ▸ nonj)) _ _
  · rw [decide_eq_false sm] at test
    have pos : 0 < wideVal t is := Nat.pos_of_ne_zero (fun he => sm (he.trans hz.symm))
    have hmul := Nat.mul_le_mul_left (Rad x) pos
    have hlen : x.length < Rad x := Nat.lt_size_self _
    have high : x.length < A.get s f := by rw [val]; omega
    have hp : inputTapeAt x (A.get s f) = none := by
      simp [inputTapeAt, show A.get s f ≠ 0 by omega,
        List.getElem?_eq_none (by omega : x.length ≤ A.get s f - 1)]
    obtain ⟨v, set, hv, keep⟩ := repeatLit_spec A t (dst := f) (by omega) 2
    refine
      ⟨v,
        join_exec (q := fun _ : Unit =>
          joinF (eqWide A.dummy is js) fun small =>
            if small then joinF (scanF j (some i)) (fun o => repeatLit A f (symbolN o))
            else repeatLit A f 2)
          z
          (join_exec (q := fun small : Bool =>
            if small then joinF (scanF j (some i)) (fun o => repeatLit A f (symbolN o))
            else repeatLit A f 2)
            test set),
        by rw [hp]; exact hv, below_trans zBelow keep le_rfl le_rfl⟩

-- Compile bounded arithmetic and input reads into fixed banks of machine registers.

private inductive Expr
  | lit (n : ℕ)
  | v (i : ℕ)
  | len
  | succ (a : Expr)
  | half (a : Expr)
  | read (a : Expr)
  | branch (a b yes no : Expr)
  | call (a b logic : Expr)
  | fold (ix acc : ℕ) (n init step : Expr)

private def timesV {A : Type} (z : A) (f : ℕ → A → A) : ℕ → A
  | 0 => z
  | n + 1 => f n (timesV z f n)

private abbrev bind2 {A : Type} (r : ℕ → A) (i a : ℕ) (iv av : A) :=
  Function.update (Function.update r i iv) a av

private def Expr.val (C : ℕ) (x : List Bool) (r : ℕ → ℕ) : Expr → ℕ
  | .lit n => n % C
  | .v i => r i
  | .len => x.length
  | .succ t => (t.val C x r + 1) % C
  | .half t => t.val C x r / 2
  | .read t => symbolN (inputTapeAt x (t.val C x r)) % C
  | .branch a b yes no =>
    if a.val C x r = b.val C x r then yes.val C x r else no.val C x r
  | .call a b logic =>
    logic.val C x (fun j => if j = 0 then a.val C x r else b.val C x r)
  | .fold i a n z body =>
    timesV (z.val C x r) (fun j v => body.val C x (bind2 r i a j v)) (n.val C x r)

private def Expr.room : Expr → ℕ
  | .lit _ | .v _ | .len => 1
  | .succ t | .half t | .read t => t.room + 3
  | .branch a b y n => a.room + b.room + y.room + n.room + 2
  | .call a b logic => a.room + b.room + logic.room + 3
  | .fold _ _ n z p => n.room + z.room + p.room + 4

private def Expr.lower {R D} (A : Arena R D) (f : ℕ) (v : ℕ → ℕ) :
    Expr → Fragment R Unit
  | .lit n => repeatLit A f n
  | .v i => cpA A (v i) f
  | .len => countLen A f
  | .succ t => joinF (t.lower A f v) (fun _ => bumpA A f)
  | .half t => joinF (t.lower A f v) (fun _ => halfA A f)
  | .read t => joinF (t.lower A f v) (fun _ => readAtBank A f)
  | .branch a b y n =>
    joinF (a.lower A f v) fun _ =>
      joinF (b.lower A (f + 1) v) fun _ =>
        joinF (eqA A f (f + 1)) fun yes => if yes then y.lower A f v else n.lower A f v
  | .call a b logic =>
    joinF (a.lower A f v) fun _ =>
      joinF (b.lower A (f + 1) v) fun _ =>
        joinF (logic.lower A (f + 2) (fun j => if j = 0 then f else f + 1))
          (fun _ => cpA A (f + 2) f)
  | .fold i acc n z p =>
    joinF (z.lower A f v) fun _ =>
      joinF (n.lower A (f + 1) v) fun _ =>
        repA A (f + 2) (f + 1)
          (joinF (p.lower A (f + 3) (bind2 v i acc (f + 2) f))
            (fun _ => cpA A (f + 3) f))

private abbrev Agrees {R D} (A : Arena R D) {x} (s : NativeStore R x) (v env : ℕ → ℕ) :=
  ∀ i, A.get s (v i) = env i

private theorem agr_next {R D} {A : Arena R D} {x} {s t : NativeStore R x}
    {v env : ℕ → ℕ} {f : ℕ} (agr : Agrees A s v env) (frame : A.Below s t f)
    (live : ∀ i, v i < f) : Agrees A t v env := fun i =>
  (frame _ (live i)).trans (agr i)

private theorem Expr.correct {R D} (A : Arena R D) (hD : 0 < D) {x : List Bool}
    (p : Expr) (f : ℕ) (v env : ℕ → ℕ) (s : NativeStore R x) (lim : f + p.room ≤ A.num)
    (live : ∀ i, v i < f) (agr : Agrees A s v env) :
    ACalc A (p.lower A f v) s f (p.val (A.C x) x env) := by
  induction p generalizing f v env s with
  | lit n => exact repeatLit_spec A s (by simp [Expr.room] at lim; omega) n
  | len => exact length_spec A s hD (by simp [Expr.room] at lim; omega)
  | v i =>
    have hf : f < A.num := by simp [Expr.room] at lim; omega
    obtain ⟨t, h, ht, k⟩ :=
      cp_spec A s (src := v i) (dst := f) ((live i).trans hf) hf (live i).ne
    exact ⟨t, h, ht.trans (agr i), fun j hj => k _ (hj.trans hf) hj.ne⟩
  | succ a ih
  | half a ih
  | read a ih =>
    simp only [Expr.room] at lim
    obtain ⟨t, h1, hv, k1⟩ := ih f v env s (by omega) live agr
    first
    | obtain ⟨u, h2, hu, k2⟩ := bump_spec A t (dst := f) (by omega)
      exact
        ⟨u, join_exec (q := fun _ : Unit => bumpA A f) h1 h2, by rw [hu, hv]; rfl,
          below_trans k1 k2 le_rfl le_rfl⟩
    | obtain ⟨u, h2, hu, k2⟩ := halfA_spec A t (i := f) (by omega)
      exact
        ⟨u, join_exec (q := fun _ : Unit => halfA A f) h1 h2, by rw [hu, hv]; rfl,
          below_trans k1 k2 le_rfl le_rfl⟩
    | obtain ⟨u, h2, hu, k2⟩ := readAt_spec A t hD (f := f) (by omega)
      exact
        ⟨u, join_exec (q := fun _ : Unit => readAtBank A f) h1 h2, by rw [hu, hv]; rfl,
          below_trans k1 k2 le_rfl le_rfl⟩
  | branch a b y n ia ib iy
    ino =>
    simp only [Expr.room] at lim
    obtain ⟨u, ha, va, fa⟩ := ia f v env s (by omega) live agr
    obtain ⟨t, hb, vb, fb⟩ :=
      ib (f + 1) v env u (by omega) (fun i => by have := live i; omega)
        (agr_next agr fa live)
    have frame := below_trans (n := f) fa fb le_rfl (by omega)
    have ag := agr_next agr frame live
    have comp := eq_spec A t (src := f) (dst := f + 1) (by omega) (by omega)
    rw [fb f (by omega), va, vb] at comp
    let F (same : Bool) := if same then y.lower A f v else n.lower A f v
    let tail := joinF (eqA A f (f + 1)) F
    have assemble {o : Bool} {z : NativeStore R x}
      (hc : Executes (eqA A f (f + 1)) t o t []) (hz : Executes (F o) t () z []) :
      Executes ((Expr.branch a b y n).lower A f v) s () z [] :=
      join_exec (q := fun _ : Unit => joinF (b.lower A (f + 1) v) (fun _ => tail)) ha
        (join_exec (q := fun _ : Unit => tail) hb (join_exec (q := F) hc hz))
    by_cases h : a.val (A.C x) x env = b.val (A.C x) x env
    · obtain ⟨z, hz, vz, kz⟩ := iy f v env t (by omega) live ag
      rw [decide_eq_true h] at comp
      exact
        ⟨z, assemble comp hz, by simpa only [Expr.val, ite_eq_left h] using vz,
          below_trans frame kz le_rfl le_rfl⟩
    · obtain ⟨z, hz, vz, kz⟩ := ino f v env t (by omega) live ag
      rw [decide_eq_false h] at comp
      exact
        ⟨z, assemble comp hz, by simpa only [Expr.val, ite_eq_right h] using vz,
          below_trans frame kz le_rfl le_rfl⟩
  | call a b logic ia ib il =>
    simp only [Expr.room] at lim
    obtain ⟨t, ra, va, fa⟩ := ia f v env s (by omega) live agr
    obtain ⟨u, rb, vb, fb⟩ :=
      ib (f + 1) v env t (by omega) (fun i => by have := live i; omega)
        (agr_next agr fa live)
    let reg (i : ℕ) := if i = 0 then f else f + 1
    let arg (i : ℕ) := if i = 0 then a.val (A.C x) x env else b.val (A.C x) x env
    have hl (i : ℕ) : reg i < f + 2 := by dsimp [reg]; split <;> omega
    have ha : Agrees A u reg arg := by
      intro i
      by_cases h : i = 0 <;> simp [reg, arg, h, fb f (by omega), va, vb]
    obtain ⟨w, rw', vw, fw⟩ := il (f + 2) reg arg u (by omega) hl ha
    obtain ⟨z, rz, vz, fz⟩ :=
      cp_spec A w (src := f + 2) (dst := f) (by omega) (by omega) (by omega)
    let last := joinF (logic.lower A (f + 2) reg) (fun _ : Unit => cpA A (f + 2) f)
    exact
      ⟨z,
        join_exec (q := fun _ : Unit => joinF (b.lower A (f + 1) v) (fun _ => last)) ra
          (join_exec (q := fun _ : Unit => last) rb
            (join_exec (q := fun _ : Unit => cpA A (f + 2) f) rw' rz)),
        vz.trans vw, fun i hi =>
        (fz i (by omega) hi.ne).trans
          ((fw i (by omega)).trans ((fb i (by omega)).trans (fa i hi)))⟩
  | fold i acc n z b ic iz ib =>
    simp only [Expr.room] at lim
    obtain ⟨u, hz, vz, kz⟩ := iz f v env s (by omega) live agr
    obtain ⟨t, hn, vn, kn⟩ :=
      ic (f + 1) v env u (by omega) (fun j => by have := live j; omega)
        (agr_next agr kz live)
    let S :=
      timesV (z.val (A.C x) x env) (fun j a => b.val (A.C x) x (bind2 env i acc j a))
    let I (j : ℕ) (r : NativeStore R x) := A.get r f = S j ∧ A.Below s r f
    let v' := bind2 v i acc (f + 2) f
    let pp := joinF (b.lower A (f + 3) v') (fun _ : Unit => cpA A (f + 3) f)
    have loop :=
      rep_spec A t (idx := f + 2) (lim := f + 1) (by omega) (by omega) (by omega) pp _
        vn I (⟨(kn f (by omega)).trans vz, below_trans kz kn le_rfl (by omega)⟩ : I 0 t)
    obtain ⟨last, hr, vlast⟩ :=
      loop
        (fun j {r r'} h fr =>
          by
          have hf (l : ℕ) (hl : l ≤ f) : A.get r' l = A.get r l :=
            sameV fr (A.dis _ _ (by omega) (by omega) (by omega))
          exact ⟨(hf f le_rfl).trans h.1, fun l hl => (hf l hl.le).trans (h.2 l hl)⟩)
        (fun _ => [])
        (fun j r _ wr hi hl =>
          by
          let env' := bind2 env i acc j (S j)
          have ag : Agrees A r v' env' := by
            intro l; by_cases e : l = acc
            · subst l; simpa only [v', env', bind2, Function.update_self] using wr.1
            · by_cases e' : l = i
              · subst l
                simpa only [v', env', bind2, Function.update_of_ne e,
                  Function.update_self] using hi
              · simpa only [v', env', bind2, Function.update_of_ne e,
                  Function.update_of_ne e'] using (wr.2 (v l) (live l)).trans (agr l)
          have li (l : ℕ) : v' l < f + 3 := by
            by_cases H : l = acc
            · subst l; simp [v', bind2]
            · rw [show v' l = (Function.update v i (f + 2)) l from
                  Function.update_of_ne H _ _]; by_cases H' : l = i
              · subst l; simp
              · rw [Function.update_of_ne H']; have := live l; omega
          obtain ⟨mid, hcalc, hval, fm⟩ := ib (f + 3) v' env' r (by omega) li ag
          obtain ⟨last, copy, hval', ff⟩ :=
            cp_spec A mid (src := f + 3) (dst := f) (by omega) (by omega) (by omega)
          have hfr (l : ℕ) (hl : l < f + 3) (hne : l ≠ f) :=
            (ff l (by omega) hne).trans (fm l hl)
          exact
            ⟨last, join_exec (q := fun _ : Unit => cpA A (f + 3) f) hcalc copy,
              ⟨hval'.trans hval, fun l h => (hfr l (by omega) h.ne).trans (wr.2 l h)⟩,
              (hfr _ (by omega) (by omega)).trans hi,
              (hfr _ (by omega) (by omega)).trans hl⟩)
    have emp (l : List ℕ) : l.flatMap (fun _ => ([] : List Bool)) = [] := by
      induction l <;> simp_all
    rw [emp] at hr
    exact
      ⟨last,
        join_exec (q := fun _ : Unit =>
          joinF (n.lower A (f + 1) v) (fun _ => repA A (f + 2) (f + 1) pp)) hz
          (join_exec (q := fun _ : Unit => repA A (f + 2) (f + 1) pp) hn hr),
        vlast⟩

private def plusI : Expr :=
  .fold 2 3 (.v 0) (.v 1) (.succ (.v 3))

private def mulI : Expr :=
  .fold 2 3 (.v 0) (.lit 0) (.call (.v 1) (.v 3) plusI)

private def powI : Expr :=
  .fold 2 3 (.v 1) (.lit 1) (.call (.v 0) (.v 3) mulI)

private def predI : Expr :=
  .fold 2 3 (.v 0) (.lit 0) (.v 2)

private def subI : Expr :=
  .fold 2 3 (.v 1) (.v 0) (.call (.v 3) (.lit 0) predI)

private def ltI : Expr :=
  .fold 2 3 (.v 1) (.lit 0) (.branch (.v 2) (.v 0) (.lit 1) (.v 3))

private def minI : Expr :=
  .branch ltI (.lit 1) (.v 0) (.v 1)

private def maxI : Expr :=
  .branch ltI (.lit 1) (.v 1) (.v 0)

private def modI : Expr :=
  .branch (.v 1) (.lit 0) (.v 0) <|
    .fold 2 3 (.v 0) (.lit 0) (.branch (.succ (.v 3)) (.v 1) (.lit 0) (.succ (.v 3)))

private def divI : Expr :=
  .branch (.v 1) (.lit 0) (.lit 0) <|
    .fold 2 3 (.v 0) (.lit 0)
      (.branch (.succ (.call (.v 2) (.v 1) modI)) (.v 1) (.succ (.v 3)) (.v 3))

private def shiftI : Expr :=
  .fold 2 3 (.v 1) (.v 0) (.half (.v 3))

private def sizeI : Expr :=
  .fold 2 3 (.v 0) (.lit 0)
    (.branch (.call (.v 0) (.v 2) shiftI) (.lit 0) (.v 3) (.succ (.v 3)))

private theorem times_spec {A : Type} (f : ℕ → A → A) (Z : ℕ → A) {n : ℕ} (z : A)
    (hz : z = Z 0) (step : ∀ i < n, f i (Z i) = Z (i + 1)) : timesV z f n = Z n := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [timesV, ih (fun i h => step i (by omega)), step n (by omega)]

private theorem plus_val (C : ℕ) (x : List Bool) (r : ℕ → ℕ) (hb : r 1 < C) :
    plusI.val C x r = (r 0 + r 1) % C := by
  apply
    times_spec _ (fun j => (j + r 1) % C) _ (by simp [Expr.val, Nat.mod_eq_of_lt hb])
  intro i _; simp [Expr.val, bind2, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1]

private theorem mul_val (C : ℕ) (x : List Bool) (r : ℕ → ℕ) (hc : 0 < C) :
    mulI.val C x r = (r 0 * r 1) % C := by
  apply times_spec _ (fun j => (j * r 1) % C) _ (by simp [Expr.val])
  intro i _
  simp only [Expr.val, bind2, Function.update_self,
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 3)]
  rw [plus_val]
  · simp [Nat.succ_mul, Nat.add_comm]
  · simp [Nat.mod_lt _ hc]

private theorem pow_val (C : ℕ) (x : List Bool) (r : ℕ → ℕ) (hc : 0 < C) :
    powI.val C x r = (r 0 ^ r 1) % C := by
  apply times_spec _ (fun j => (r 0 ^ j) % C) _ (by simp [Expr.val])
  intro i _
  simp only [Expr.val, bind2, Function.update_self,
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 2)]
  rw [mul_val _ _ _ hc]; simp [pow_succ', Nat.mul_mod_mod]

private theorem pred_val (C : ℕ) (x : List Bool) (r : ℕ → ℕ) :
    predI.val C x r = r 0 - 1 := by
  apply times_spec _ (fun j => j - 1) _ (by simp [Expr.val])
  intro i _; simp [Expr.val, bind2]

private theorem sub_val (C : ℕ) (x : List Bool) (r : ℕ → ℕ) :
    subI.val C x r = r 0 - r 1 := by
  apply times_spec _ (fun j => r 0 - j) _ (by simp [Expr.val])
  intro i _; simp [Expr.val, pred_val, bind2, Nat.sub_sub]

private theorem lt_val (C : ℕ) (x : List Bool) (r : ℕ → ℕ) (hc : 1 < C) :
    ltI.val C x r = (decide (r 0 < r 1)).toNat := by
  apply times_spec _ (fun j => (decide (r 0 < j)).toNat) _ (by simp [Expr.val])
  intro i _
  simp only [Expr.val, bind2, Function.update_self,
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
    Function.update_of_ne (by decide : (2 : ℕ) ≠ 3), Nat.mod_eq_of_lt hc]
  by_cases he : i = r 0
  · subst i; simp
  · by_cases h : r 0 < i
    · have h' : r 0 < i + 1 := by omega
      simp only [he, ite_false, h, h', decide_true]
    · have h' : ¬r 0 < i + 1 := by omega
      simp only [he, ite_false, h, h', decide_false]

private theorem rem_inc (n d : ℕ) (hd : 0 < d) :
    (n + 1) % d = if n % d + 1 = d then 0 else n % d + 1 := by
  rw [← Nat.mod_add_mod n d 1]
  split
  · rename_i he; rw [he]; simp
  · rename_i hn; exact Nat.mod_eq_of_lt (by have := Nat.mod_lt n hd; omega)

private theorem quo_inc (n d : ℕ) (hd : 0 < d) :
    (n + 1) / d = if n % d + 1 = d then n / d + 1 else n / d := by
  have hv := rem_inc n d hd
  split <;> rename_i h
  · exact Nat.succ_div_of_mod_eq_zero (by simpa only [ite_eq_left h] using hv)
  · exact Nat.succ_div_of_mod_ne_zero (by rw [hv, ite_eq_right h]; omega)

private theorem mod_val (C : ℕ) (x : List Bool) (r : ℕ → ℕ) (hb : r 1 < C) :
    modI.val C x r = r 0 % r 1 := by
  by_cases h : r 1 = 0
  · simp [modI, Expr.val, h]
  · simp only [modI, Expr.val, Nat.zero_mod, ite_eq_right h, bind2,
      Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
    apply times_spec _ (fun j => j % r 1) _ (by simp)
    intro i _; have hl := Nat.mod_lt i (Nat.pos_of_ne_zero h)
    rw [Nat.mod_eq_of_lt (by omega : i % r 1 + 1 < C),
      rem_inc i _ (Nat.pos_of_ne_zero h)]

private theorem div_val (C : ℕ) (x : List Bool) (r : ℕ → ℕ) (ha : r 0 < C)
    (hb : r 1 < C) : divI.val C x r = r 0 / r 1 := by
  by_cases h : r 1 = 0
  · simp [divI, Expr.val, h]
  · simp only [divI, Expr.val, Nat.zero_mod, ite_eq_right h, bind2,
      Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 3)]
    apply times_spec _ (fun j => j / r 1) _ (by simp)
    intro i hi; rw [mod_val _ _ _ (by simpa using hb)]
    simp only [ite_true, Nat.one_ne_zero, ite_false]
    have h₁ := Nat.mod_lt i (Nat.pos_of_ne_zero h); have h₂ := Nat.div_le_self i (r 1)
    rw [Nat.mod_eq_of_lt (by omega : i % r 1 + 1 < C),
      Nat.mod_eq_of_lt (by omega : i / r 1 + 1 < C), quo_inc _ _ (Nat.pos_of_ne_zero h)]

private theorem shift_val (C : ℕ) (x : List Bool) (r : ℕ → ℕ) :
    shiftI.val C x r = r 0 / 2 ^ (r 1) := by
  apply times_spec _ (fun j => r 0 / 2 ^ j) _ (by simp [Expr.val])
  intro i _; simp [Expr.val, bind2, Nat.div_div_eq_div_mul, pow_succ]

private theorem size_val (C : ℕ) (x : List Bool) (r : ℕ → ℕ) (ha : r 0 < C) :
    sizeI.val C x r = (r 0).size := by
  suffices hh : sizeI.val C x r = min (r 0) (r 0).size by
    simpa [Nat.min_eq_right ((Nat.size_le.mpr Nat.lt_two_pow_self))] using hh
  apply times_spec _ (fun j => min j (r 0).size) _ (by simp [Expr.val])
  intro i hi
  simp only [Expr.val, bind2, Function.update_self,
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by decide : (2 : ℕ) ≠ 3), Nat.zero_mod, shift_val, ite_true,
    Nat.one_ne_zero, ite_false]
  change i < r 0 at hi
  have iff : r 0 / 2 ^ i = 0 ↔ (r 0).size ≤ i :=
    (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).trans Nat.size_le.symm
  by_cases h : (r 0).size ≤ i
  · rw [ite_eq_left (iff.mpr h)]; omega
  · rw [ite_eq_right (fun he => h (iff.mp he)), Nat.mod_eq_of_lt (by omega)]; omega

private def binI : BinN → Expr
  | .add => plusI
  | .sub => subI
  | .mul => mulI
  | .pow => powI
  | .div => divI
  | .mod => modI
  | .min => minI
  | .max => maxI

private theorem binI_val (op : BinN) (C : ℕ) (x : List Bool) (r : ℕ → ℕ) (ha : r 0 < C)
    (hb : r 1 < C) (hc : 1 < C) : (binI op).val C x r = op.apply (r 0) (r 1) % C := by
  cases op with
  | add => exact plus_val C x r hb
  | mul => exact mul_val C x r (by omega)
  | pow => exact pow_val C x r (by omega)
  | div =>
    rw [binI, div_val C x r ha hb]
    exact (Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt ha)).symm
  | mod =>
    rw [binI, mod_val C x r hb]
    exact (Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt ha)).symm
  | sub =>
    rw [binI, sub_val]
    exact (Nat.mod_eq_of_lt ((Nat.sub_le ..).trans_lt ha)).symm
  | min
  |
    max =>
    simp only [binI, minI, maxI, Expr.val, lt_val C x r hc, Nat.mod_eq_of_lt hc,
      BinN.apply]
    by_cases h : r 0 < r 1
    · simp [h, Nat.min_eq_left h.le, Nat.max_eq_right h.le, Nat.mod_eq_of_lt ha,
        Nat.mod_eq_of_lt hb]
    · simp [h, Nat.min_eq_right (Nat.le_of_not_gt h),
        Nat.max_eq_left (Nat.le_of_not_gt h), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private def addr (i : ℕ) :=
  2 * i + 1

private def ValE.code : ValE → Expr
  | .lit n => .lit n
  | .var r => .v (addr r)
  | .length => .len
  | .input a => .read a.code
  | .size a => .call a.code (.lit 0) sizeI
  | .bin op a b => .call a.code b.code (binI op)
  | .sumN i n a => .fold (addr i) 0 n.code (.lit 0) (.call a.code (.v 0) plusI)

private def ValE.safe (C : ℕ) (x : List Bool) (env : EnvN) (a : ValE) : Prop :=
  a.run x env < C ∧
    match a with
    | .bin _ u v => u.safe C x env ∧ v.safe C x env
    | .input u | .size u => u.safe C x env
    | .sumN i n b =>
      n.safe C x env ∧ ∀ j < n.run x env, b.safe C x (Function.update env i j)
    | _ => True

private theorem ValE.safe.safe_lt {a : ValE} {C x env} (h : a.safe C x env) :
    a.run x env < C := by cases a <;> exact h.1

private abbrev EMatch (r env : EnvN) :=
  ∀ i, r (addr i) = env i

private theorem matches_bind (r env : EnvN) (i j a : ℕ) (h : EMatch r env) :
    EMatch (bind2 r (addr i) 0 j a) (Function.update env i j) := by
  intro l; have h0 : addr l ≠ 0 := by simp [addr]
  by_cases he : l = i
  · subst l; simp [bind2, h0]
  · have hn : addr l ≠ addr i := fun eq => he (by unfold addr at eq; omega)
    simp [bind2, h0, hn, he, h]

private theorem sum_range_le (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    ((List.range a).map f).sum ≤ ((List.range b).map f).sum := by
  induction h with
  | refl => rfl
  | step h ih => simp [List.range_succ, List.map_append, List.sum_append]; omega

private theorem value_code (C : ℕ) (hc : 2 < C) (x : List Bool) (env r : EnvN)
    (hm : EMatch r env) (a : ValE) (safe : a.safe C x env) :
    a.code.val C x r = a.run x env := by
  induction a generalizing env r with
  | lit n => exact Nat.mod_eq_of_lt safe.1
  | var i => exact hm i
  | length => rfl
  | input v
    ih =>
    change
      symbolN (inputTapeAt x (v.code.val C x r)) % C =
        trit (inputTapeAt x (v.run x env))
    rw [ih _ _ hm safe.2]
    cases inputTapeAt x (v.run x env) with
    | none => exact Nat.mod_eq_of_lt hc
    | some b => cases b <;> exact Nat.mod_eq_of_lt (by dsimp [symbolN]; omega)
  | size a ih =>
    simp only [ValE.code, Expr.val, ValE.run]; rw [size_val]
    · simp [ih env r hm safe.2]
    · simpa [ih env r hm safe.2] using safe.2.safe_lt
  | bin op a b ia ib =>
    have ha := ia _ _ hm safe.2.1; have hb := ib _ _ hm safe.2.2
    simp only [ValE.code, Expr.val, ha, hb, ValE.run]
    rw [binI_val]; · exact Nat.mod_eq_of_lt safe.1
    · exact safe.2.1.safe_lt
    · exact safe.2.2.safe_lt
    · omega
  | sumN i n a ihN ihA =>
    let k := n.run x env
    let f (j : ℕ) := a.run x (Function.update env i j)
    let S (j : ℕ) := ((List.range j).map f).sum
    have hS : S k < C := safe.1
    have hidx := ihN _ _ hm safe.2.1
    change timesV _ _ (n.code.val C x r) = S k
    rw [hidx]; apply times_spec _ S _ (by simp [S, Expr.val])
    intro j hj
    simp only [Expr.val]
    let r' := bind2 r (addr i) 0 j (S j)
    have hv : a.code.val C x r' = f j :=
      ihA _ _ (matches_bind r env i j _ hm) (safe.2.2 j hj)
    have hs : S (j + 1) = f j + S j := by simp [S, List.range_succ, Nat.add_comm]
    have hle (i : ℕ) (hi : i ≤ k) : S i < C := (sum_range_le f hi).trans_lt hS
    rw [plus_val]
    · change (a.code.val C x r' + r' 0) % C = _
      rw [hv, show r' 0 = S j from Function.update_self .., ← hs,
        Nat.mod_eq_of_lt (hle _ hj)]
    · change r' 0 < C; rw [show r' 0 = S j from Function.update_self ..]
      exact hle _ hj.le

private def TestE.code : TestE → Expr
  | .constant b => .lit b.toNat
  | .eq a b => .branch a.code b.code (.lit 1) (.lit 0)
  | .lt a b => .call a.code b.code ltI
  | .and p q => .branch p.code (.lit 1) q.code (.lit 0)
  | .or p q => .branch p.code (.lit 1) (.lit 1) q.code
  | .ite p a b => .branch p.code (.lit 1) a.code b.code
  | .allN i n p =>
    .fold (addr i) 0 n.code (.lit 1) (.branch (.v 0) (.lit 1) p.code (.lit 0))

private def TestE.safe (C : ℕ) (x : List Bool) (env : EnvN) : TestE → Prop
  | .constant _ => True
  | .eq a b | .lt a b => a.safe C x env ∧ b.safe C x env
  | .and p q | .or p q => p.safe C x env ∧ q.safe C x env
  | .ite p q s => p.safe C x env ∧ q.safe C x env ∧ s.safe C x env
  | .allN i n p =>
    n.safe C x env ∧ ∀ j < n.run x env, p.safe C x (Function.update env i j)

private theorem test_code (C : ℕ) (hc : 2 < C) (x : List Bool) (env r : EnvN)
    (hm : EMatch r env) (p : TestE) (safe : p.safe C x env) :
    p.code.val C x r = (p.run x env).toNat := by
  have h1 : 1 % C = 1 := Nat.mod_eq_of_lt (by omega)
  induction p generalizing env r with
  | constant b => cases b <;> simp [TestE.code, Expr.val, TestE.run, h1]
  | eq a b =>
    simp [TestE.code, Expr.val, value_code _ hc _ _ _ hm _ safe.1,
      value_code _ hc _ _ _ hm _ safe.2, TestE.run, h1, Bool.toNat]
  | lt a b =>
    simp [TestE.code, Expr.val, lt_val _ _ _ (by omega : 1 < C),
      value_code _ hc _ _ _ hm _ safe.1, value_code _ hc _ _ _ hm _ safe.2, TestE.run]
  | and p q ip iq
  | or p q ip
    iq =>
    simp only [TestE.code, Expr.val, ip _ _ hm safe.1, iq _ _ hm safe.2, TestE.run, h1,
      Nat.zero_mod]
    cases p.run x env <;> cases q.run x env <;> rfl
  | ite p q b ip iq
    ib =>
    simp only [TestE.code, Expr.val, ip _ _ hm safe.1, iq _ _ hm safe.2.1,
      ib _ _ hm safe.2.2, TestE.run, h1]
    cases p.run x env <;> rfl
  | allN i n p iP =>
    let f (j : ℕ) := p.run x (Function.update env i j)
    let b (j : ℕ) := (List.range j).all f
    change timesV _ _ (n.code.val C x r) = (b _).toNat
    rw [value_code _ hc _ _ _ hm n safe.1]
    apply times_spec _ (fun j => (b j).toNat) _ (by simp [b, Expr.val, h1])
    intro j hj
    have hp := iP _ _ (matches_bind r env i j (b j).toNat hm) (safe.2 j hj)
    change
      (if (bind2 r (addr i) 0 j (b j).toNat) 0 = 1 % C then _ else 0 % C) =
        (b (j + 1)).toNat
    rw [show (bind2 r (addr i) 0 j (b j).toNat) 0 = (b j).toNat from
        Function.update_self ..,
      h1, hp, show b (j + 1) = (b j && f j) by simp [b, List.range_succ]]
    change (if (b j).toNat = 1 then (f j).toNat else 0 % C) = _
    cases b j <;> cases f j <;>
      simp

-- Bound every intermediate value of the configuration-graph generator.

private abbrev Dom :=
  List Bool → EnvN → Prop

private abbrev NumFn :=
  List Bool → EnvN → ℕ

private def PBound (K : Dom) (f : NumFn) : Prop :=
  ∃ d, ∀ x v, x ≠ [] → K x v → f x v < Rad x ^ d

private def LBound (K : Dom) (f : NumFn) : Prop :=
  ∃ c, ∀ x v, x ≠ [] → K x v → f x v ≤ c * x.length.size

private def CBound (K : Dom) (f : NumFn) : Prop :=
  ∃ c, ∀ x v, x ≠ [] → K x v → f x v ≤ c

private abbrev VFn (e : ValE) : NumFn := fun x v => e.run x v

private theorem rad_two {x : List Bool} (h : x ≠ []) : 2 ≤ Rad x := by
  have hp := List.length_pos_iff.mpr h
  have hs : 1 ≤ x.length.size := Nat.lt_size.mpr (by simp only [pow_zero]; omega)
  exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs)

private theorem bound_const (K : Dom) (n : ℕ) : PBound K (fun _ _ => n) :=
  ⟨n, fun _ _ hx _ => Nat.lt_pow_self (rad_two hx)⟩

private theorem cb_const (K : Dom) (n : ℕ) : CBound K (fun _ _ => n) :=
  ⟨n, fun _ _ _ _ => le_rfl⟩

private theorem PBound.le {K : Dom} {f g : NumFn} (hf : PBound K f)
    (h : ∀ x v, x ≠ [] → K x v → g x v ≤ f x v) : PBound K g :=
  let ⟨d, H⟩ := hf
  ⟨d, fun x v hx hv => (h x v hx hv).trans_lt (H x v hx hv)⟩

private theorem CBound.poly {K : Dom} {f : NumFn} (h : CBound K f) : PBound K f :=
  let ⟨c, hc⟩ := h
  (bound_const K c).le hc

private theorem bound_len (K : Dom) : PBound K (fun x _ => x.length) :=
  ⟨1, fun x _ _ _ => by rw [pow_one]; exact Nat.lt_size_self _⟩

private theorem PBound.mul {K : Dom} {f g : NumFn} (hf : PBound K f) (hg : PBound K g) :
    PBound K (fun x v => f x v * g x v) := by
  obtain ⟨d, a⟩ := hf; obtain ⟨n, b⟩ := hg
  exact
    ⟨d + n, fun x v hx hv => by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt (a x v hx hv) (b x v hx hv)⟩

private theorem PBound.add {K : Dom} {f g : NumFn} (hf : PBound K f) (hg : PBound K g) :
    PBound K (fun x v => f x v + g x v) := by
  obtain ⟨d, a⟩ := hf; obtain ⟨n, b⟩ := hg
  refine ⟨max d n + 1, fun x v hx hv => ?_⟩
  have H := rad_two hx
  have ha :=
    (a x v hx hv).trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_max_left d n))
  have hb :=
    (b x v hx hv).trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_max_right d n))
  change f x v + g x v < _
  rw [pow_succ]; have := Nat.mul_le_mul_left ((Rad x) ^ max d n) H; omega

private theorem LBound.poly {K : Dom} {f : NumFn} (h : LBound K f) : PBound K f := by
  obtain ⟨c, H⟩ := h
  exact
    ((bound_const K c).mul (bound_len K)).le
      (fun x v hx hv =>
        (H x v hx hv).trans
          (Nat.mul_le_mul_left _ (Nat.size_le.mpr Nat.lt_two_pow_self)))

private theorem CBound.logB {K : Dom} {f : NumFn} (h : CBound K f) : LBound K f := by
  obtain ⟨c, H⟩ := h
  refine ⟨c, fun x v hx hv => (H x v hx hv).trans ?_⟩
  have hz := List.length_pos_iff.mpr hx
  have hs : 1 ≤ x.length.size := Nat.lt_size.mpr (by simp only [pow_zero]; omega)
  simpa using Nat.mul_le_mul_left c hs

private theorem LBound.add {K : Dom} {f g : NumFn} (hf : LBound K f) (hg : LBound K g) :
    LBound K (fun x v => f x v + g x v) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact
    ⟨a + b, fun x v hx hv => by
      rw [Nat.add_mul]
      exact Nat.add_le_add (ha x v hx hv) (hb x v hx hv)⟩

private theorem CBound.mulLog {K : Dom} {f g : NumFn} (hf : CBound K f)
    (hg : LBound K g) : LBound K (fun x v => f x v * g x v) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact
    ⟨a * b, fun x v hx hv => by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (ha x v hx hv) (hb x v hx hv)⟩

private theorem LBound.le {K : Dom} {f g : NumFn} (hf : LBound K f)
    (h : ∀ x v, x ≠ [] → K x v → g x v ≤ f x v) : LBound K g :=
  let ⟨d, H⟩ := hf
  ⟨d, fun x v hx hv => (h x v hx hv).trans (H x v hx hv)⟩

private theorem PBound.sizeB {K : Dom} {f : NumFn} (hf : PBound K f) :
    LBound K (fun x v => (f x v).size) := by
  obtain ⟨d, h⟩ := hf
  exact
    ⟨d, fun x v hx hv =>
      Nat.size_le.mpr (by rw [Nat.mul_comm, pow_mul]; exact h x v hx hv)⟩

private theorem PBound.powC {K : Dom} {f g : NumFn} (hf : PBound K f)
    (hg : CBound K g) : PBound K (fun x v => f x v ^ g x v) := by
  obtain ⟨d, ha⟩ := hf; obtain ⟨c, hb⟩ := hg
  refine ⟨d * c + 1, fun x v hx hv => ?_⟩; have h := rad_two hx
  have H : 1 ≤ Rad x ^ d := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (Rad x ^ d) ^ g x v := Nat.pow_le_pow_left (ha x v hx hv).le _
    _ ≤ (Rad x ^ d) ^ c := Nat.pow_le_pow_right H (hb x v hx hv)
    _ = Rad x ^ (d * c) := (pow_mul ..).symm
    _ < _ := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)

private theorem CBound.powL {K : Dom} {f g : NumFn} (hf : CBound K f)
    (hg : LBound K g) : PBound K (fun x v => f x v ^ g x v) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  refine ⟨a * b + 1, fun x v hx hv => ?_⟩
  calc
    _ ≤ (2 ^ a) ^ g x v :=
      Nat.pow_le_pow_left ((ha x v hx hv).trans (Nat.lt_two_pow_self.le)) _
    _ ≤ (2 ^ a) ^ (b * x.length.size) :=
      Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) (hb x v hx hv)
    _ = Rad x ^ (a * b) := by simp only [Rad, ← pow_mul]; congr 1; ring
    _ < _ := Nat.pow_lt_pow_right (by have := rad_two hx; omega) (Nat.lt_succ_self _)

private abbrev under (K : Dom) (i : ℕ) (e : ValE) : Dom := fun x v =>
  ∃ r j, K x r ∧ j < e.run x r ∧ v = Function.update r i j

private def WFVal (K : Dom) (e : ValE) :=
  ∃ d, ∀ x v, x ≠ [] → K x v → e.safe (Rad x ^ d) x v

private def WFTest (K : Dom) (p : TestE) :=
  ∃ d, ∀ x v, x ≠ [] → K x v → p.safe (Rad x ^ d) x v

private theorem WFVal.pbound {K : Dom} {e : ValE} (h : WFVal K e) : PBound K (VFn e) :=
  let ⟨d, H⟩ := h
  ⟨d, fun x v hx hv => (H x v hx hv).safe_lt⟩

private theorem ValE.safe.safe_mono {C B : ℕ} (h : C ≤ B) {x v} {e : ValE}
    (hs : e.safe C x v) : e.safe B x v := by
  induction e generalizing v with
  | lit _
  | var _
  | length => exact ⟨hs.1.trans_le h, trivial⟩
  | size _ ih
  | input _ ih => exact ⟨hs.1.trans_le h, ih hs.2⟩
  | bin _ _ _ i j => exact ⟨hs.1.trans_le h, i hs.2.1, j hs.2.2⟩
  | sumN _ _ _ i j => exact ⟨hs.1.trans_le h, i hs.2.1, fun _ hv => j (hs.2.2 _ hv)⟩

private theorem TestE.safe.safe_mono {C B : ℕ} (h : C ≤ B) {x v} {e : TestE}
    (hs : e.safe C x v) : e.safe B x v := by
  induction e generalizing v with
  | constant _ => trivial
  | eq _ _
  | lt _ _ => exact ⟨hs.1.safe_mono h, hs.2.safe_mono h⟩
  | and _ _ i j
  | or _ _ i j => exact ⟨i hs.1, j hs.2⟩
  | ite _ _ _ i j k => exact ⟨i hs.1, j hs.2.1, k hs.2.2⟩
  | allN _ _ _ i => exact ⟨hs.1.safe_mono h, fun _ hv => i (hs.2 _ hv)⟩

private theorem rad_mono (x : List Bool) {d n : ℕ} (h : d ≤ n) :
    Rad x ^ d ≤ Rad x ^ n :=
  Nat.pow_le_pow_right (Nat.two_pow_pos _) h

private theorem WFVal.lit (K : Dom) (n : ℕ) : WFVal K (.lit n) := by
  obtain ⟨d, h⟩ := bound_const K n; exact ⟨d, fun x v hx hv => ⟨h x v hx hv, trivial⟩⟩

private theorem WFVal.len (K : Dom) : WFVal K .length := by
  obtain ⟨d, h⟩ := bound_len K; exact ⟨d, fun x v hx hv => ⟨h x v hx hv, trivial⟩⟩

private theorem WFVal.var {K : Dom} (i : ℕ) (h : PBound K (fun _ v => v i)) :
    WFVal K (.var i) := by
  obtain ⟨d, h⟩ := h
  exact ⟨d, fun x v hx hv => ⟨h x v hx hv, trivial⟩⟩

private theorem WFVal.bin {K : Dom} {a b : ValE} {op : BinN} (ha : WFVal K a)
    (hb : WFVal K b) (h : PBound K (fun x v => op.apply (a.run x v) (b.run x v))) :
    WFVal K (.bin op a b) := by
  obtain ⟨d, ha⟩ := ha; obtain ⟨e, hb⟩ := hb; obtain ⟨n, h⟩ := h
  exact
    ⟨d + e + n, fun x v hx hv =>
      ⟨(h x v hx hv).trans_le (rad_mono x (by omega)),
        (ha x v hx hv).safe_mono (rad_mono x (by omega)),
        (hb x v hx hv).safe_mono (rad_mono x (by omega))⟩⟩

private theorem WFVal.plus {K : Dom} {a b : ValE} (ha : WFVal K a) (hb : WFVal K b) :
    WFVal K (Vadd a b) :=
  ha.bin hb (ha.pbound.add hb.pbound)

private theorem WFVal.times {K : Dom} {a b : ValE} (ha : WFVal K a) (hb : WFVal K b) :
    WFVal K (Vmul a b) :=
  ha.bin hb (ha.pbound.mul hb.pbound)

private theorem WFVal.sub {K : Dom} {a b : ValE} (ha : WFVal K a) (hb : WFVal K b) :
    WFVal K (Vsub a b) :=
  ha.bin hb (ha.pbound.le (fun _ _ _ _ => Nat.sub_le ..))

private theorem WFVal.divB {K : Dom} {a b : ValE} (ha : WFVal K a) (hb : WFVal K b) :
    WFVal K (Vdiv a b) :=
  ha.bin hb (ha.pbound.le (fun _ _ _ _ => Nat.div_le_self ..))

private theorem WFVal.modB {K : Dom} {a b : ValE} (ha : WFVal K a) (hb : WFVal K b) :
    WFVal K (Vmod a b) :=
  ha.bin hb (ha.pbound.le (fun _ _ _ _ => Nat.mod_le ..))

private theorem WFVal.minB {K : Dom} {a b : ValE} (ha : WFVal K a) (hb : WFVal K b) :
    WFVal K (.bin .min a b) :=
  ha.bin hb (ha.pbound.le (fun _ _ _ _ => Nat.min_le_left ..))

private theorem WFVal.powK {K : Dom} {a : ValE} (ha : WFVal K a) (k : ℕ) :
    WFVal K (Vpow a (.lit k)) :=
  ha.bin (.lit K k) (ha.pbound.powC (cb_const K k))

private theorem WFVal.powCL {K : Dom} (c : ℕ) {b : ValE} (hb : WFVal K b)
    (hl : LBound K (VFn b)) : WFVal K (Vpow (.lit c) b) :=
  (WFVal.lit K c).bin hb ((cb_const K c).powL hl)

private theorem WFVal.powBound {K : Dom} {a b : ValE} (ha : WFVal K a) (hb : WFVal K b)
    (hc : CBound K (VFn b)) : WFVal K (Vpow a b) :=
  ha.bin hb (ha.pbound.powC hc)

private theorem WFVal.sz {K : Dom} {a : ValE} (h : WFVal K a) : WFVal K (.size a) := by
  obtain ⟨e, z⟩ := h.pbound.sizeB.poly; obtain ⟨d, h⟩ := h
  exact
    ⟨d + e, fun x v hx hv =>
      ⟨(z x v hx hv).trans_le (rad_mono x (by omega)),
        (h x v hx hv).safe_mono (rad_mono x (by omega))⟩⟩

private theorem WFVal.inputB {K : Dom} {a : ValE} (h : WFVal K a) :
    WFVal K (.input a) := by
  obtain ⟨d, h⟩ := h; obtain ⟨e, z⟩ := bound_const K 2
  refine ⟨d + e, fun x v hx hv => ⟨?_, (h x v hx hv).safe_mono (rad_mono x (by omega))⟩⟩
  change trit _ < _
  exact
    lt_of_le_of_lt (Nat.le_of_lt_succ ((withLast finTwoEquiv.symm) _).isLt)
      ((z x v hx hv).trans_le (rad_mono x (by omega)))

private theorem sum_leK (n : ℕ) (f : ℕ → ℕ) (m : ℕ) (h : ∀ i < n, f i ≤ m) :
    ((List.range n).map f).sum ≤ n * m := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem WFVal.sum {K : Dom} (i : ℕ) {n b : ValE} (hn : WFVal K n)
    (hb : WFVal (under K i n) b) : WFVal K (.sumN i n b) := by
  obtain ⟨k, hn⟩ := hn; obtain ⟨j, hb⟩ := hb
  refine
    ⟨k + j + 1, fun x v hx hv =>
      ⟨?_, (hn x v hx hv).safe_mono (rad_mono x (by omega)), fun t ht =>
        (hb x (Function.update v i t) hx ⟨v, t, hv, ht, rfl⟩).safe_mono
          (rad_mono x (by omega))⟩⟩
  have H := (hn x v hx hv).safe_lt
  apply
    lt_of_le_of_lt
      (sum_leK _ _ (Rad x ^ j)
        (fun t ht => (hb x (Function.update v i t) hx ⟨v, t, hv, ht, rfl⟩).safe_lt.le))
  rw [pow_succ, pow_add]; have h := rad_two hx
  have := Nat.mul_le_mul_right (Rad x ^ j) H.le
  have hpos : 0 < Rad x ^ k * Rad x ^ j :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  nlinarith only [this, hpos, Nat.mul_le_mul_left (Rad x ^ k * Rad x ^ j) h]

private theorem WFTest.two {K : Dom} {a b : ValE} (ha : WFVal K a) (hb : WFVal K b) :
    WFTest K (.eq a b) ∧ WFTest K (.lt a b) := by
  obtain ⟨d, ha⟩ := ha; obtain ⟨e, hb⟩ := hb
  constructor <;>
    exact
      ⟨d + e, fun x v hx hv =>
        ⟨(ha x v hx hv).safe_mono (rad_mono x (by omega)),
          (hb x v hx hv).safe_mono (rad_mono x (by omega))⟩⟩

private theorem WFTest.andOr {K : Dom} {a b : TestE} (ha : WFTest K a)
    (hb : WFTest K b) : WFTest K (.and a b) ∧ WFTest K (.or a b) := by
  obtain ⟨d, ha⟩ := ha; obtain ⟨e, hb⟩ := hb
  constructor <;>
    exact
      ⟨d + e, fun x v hx hv =>
        ⟨(ha x v hx hv).safe_mono (rad_mono x (by omega)),
          (hb x v hx hv).safe_mono (rad_mono x (by omega))⟩⟩

private theorem WFTest.iteB {K : Dom} {c a b : TestE} (hc : WFTest K c)
    (ha : WFTest K a) (hb : WFTest K b) : WFTest K (.ite c a b) := by
  obtain ⟨d, hc⟩ := hc; obtain ⟨e, ha⟩ := ha; obtain ⟨n, hb⟩ := hb
  exact
    ⟨d + e + n, fun x v hx hv =>
      ⟨(hc x v hx hv).safe_mono (rad_mono x (by omega)),
        (ha x v hx hv).safe_mono (rad_mono x (by omega)),
        (hb x v hx hv).safe_mono (rad_mono x (by omega))⟩⟩

private theorem WFTest.allB {K : Dom} (i : ℕ) {n : ValE} {b : TestE} (hn : WFVal K n)
    (hb : WFTest (under K i n) b) : WFTest K (.allN i n b) := by
  obtain ⟨d, h⟩ := hn
  obtain ⟨e, g⟩ := hb
  exact
    ⟨d + e, fun x v hx hv =>
      ⟨(h x v hx hv).safe_mono (rad_mono x (by omega)), fun j hj =>
        (g x (Function.update v i j) hx ⟨v, j, hv, hj, rfl⟩).safe_mono
          (rad_mono x (by omega))⟩⟩

private theorem WFTest.constB (K : Dom) (b : Bool) : WFTest K (.constant b) :=
  ⟨0, fun _ _ _ _ => trivial⟩

private theorem WFTest.all_static {K : Dom} {A : Type} (l : List A) (p : A → TestE)
    (h : ∀ a ∈ l, WFTest K (p a)) : WFTest K (allCode l p) := by
  induction l with
  | nil => exact .constB K true
  | cons a l ih =>
    exact
      (WFTest.andOr (h _ List.mem_cons_self)
          (ih (fun a ha => h _ (List.mem_cons_of_mem _ ha)))).1

private theorem WFTest.any_static {K : Dom} {A : Type} (l : List A) (p : A → TestE)
    (h : ∀ a ∈ l, WFTest K (p a)) : WFTest K (anyCode l p) := by
  induction l with
  | nil => exact .constB K false
  | cons a l ih =>
    exact
      (WFTest.andOr (h _ List.mem_cons_self)
          (ih (fun a ha => h _ (List.mem_cons_of_mem _ ha)))).2

private theorem budget_ok (S : Dom) (a b : ℕ) :
    WFVal S (budgetE a b) ∧ LBound S (VFn (budgetE a b)) := by
  let base := Vadd .length (K 1)
  have hb : WFVal S base := (WFVal.len S).plus (.lit S 1)
  have hs := hb.sz
  have hl : LBound S (VFn (Vsub (.size base) (K 1))) :=
    hb.pbound.sizeB.le (fun _ _ _ _ => Nat.sub_le ..)
  exact
    ⟨((WFVal.lit S a).times (hs.sub (.lit S 1))).plus (.lit S b),
      ((cb_const S a).mulLog hl).add ((cb_const S b).logB)⟩

private theorem width_ok (S : Dom) (a b : ℕ) :
    WFVal S (winSizeE (budgetE a b)) ∧ LBound S (VFn (winSizeE (budgetE a b))) :=
  let ⟨hs, hl⟩ := budget_ok S a b
  ⟨((WFVal.lit S 2).times hs).plus (.lit S 1),
    ((cb_const S 2).mulLog hl).add ((cb_const S 1).logB)⟩

private theorem cap_ok (S : Dom) (q k a b : ℕ) : WFVal S (capE q k (budgetE a b)) := by
  obtain ⟨w, l⟩ := width_ok S a b
  exact
    ((WFVal.lit S (q + 1)).times
          ((WFVal.lit S 3).times
            (((WFVal.len S).plus (.lit S 2)).times
              ((w.powK k).times ((WFVal.powCL 3 w l).powK k))))).plus
      (.lit S 1)

private theorem under_indexC (S : Dom) (i n : ℕ) :
    CBound (under S i (K n)) (fun _ env => env i) :=
  ⟨n, fun x v _ ⟨r, j, _, hn, he⟩ => by
    change v i ≤ n; rw [he, Function.update_self]
    exact hn.le⟩

private theorem under_indexL (S : Dom) (i a b : ℕ) :
    LBound (under S i (winSizeE (budgetE a b))) (fun _ v => v i) := by
  obtain ⟨c, h⟩ := (width_ok S a b).2
  refine ⟨c, fun x v hx ⟨r, j, hr, hj, he⟩ => ?_⟩; change v i ≤ _
  rw [he, Function.update_self]; exact hj.le.trans (h x r hx hr)

private theorem start_ok (S : Dom) (q k a b : ℕ) :
    WFVal S (startCode q k (budgetE a b)) := by
  let s := budgetE a b; let W := winSizeE s
  have sizeOK (K : Dom) : WFVal K s := (budget_ok K a b).1
  have w (K : Dom) : WFVal K W := (width_ok K a b).1
  have t (K : Dom) : WFVal K (Vpow (.lit 3) W) := WFVal.powCL 3 (w K) (width_ok K a b).2
  have blank (K : Dom) : WFVal K (.sumN 4 W (Vmul (.lit 2) (Vpow (.lit 3) (.var 4)))) := by
    let C := under K 4 W
    have log : LBound C (fun _ env => env 4) := under_indexL K 4 a b
    exact
      WFVal.sum 4 (w K) ((WFVal.lit C 2).times (WFVal.powCL 3 (.var 4 log.poly) log))
  let C := under S 3 (.lit k)
  have idx := under_indexC S 3 k
  have heads :=
    WFVal.sum 3 (WFVal.lit S k)
      ((sizeOK C).times ((w C).powBound (.var 3 idx.poly) idx))
  have tapes :=
    WFVal.sum 3 (WFVal.lit S k) ((blank C).times ((t C).powBound (.var 3 idx.poly) idx))
  have radix := ((w S).powK k).times ((t S).powK k)
  have ctl := ((WFVal.len S).plus (.lit S 2)).times radix
  exact
    (((tapes.plus (((t S).powK k).times heads)).plus radix).plus
          (ctl.times (.lit S 2))).plus
      (((WFVal.lit S 3).times ctl).times (.lit S q))

private structure ViewSafe (S : Dom) (v : ViewE) : Prop where
  ctrl : WFVal S v.ctrl
  out : WFVal S v.out
  inp : WFVal S v.inp
  head (i : ℕ) : WFVal S (v.head (.lit i)) ∧ LBound S (VFn (v.head (.lit i)))
  cell (i : ℕ) (j : ValE) : WFVal S j → LBound S (VFn j) → WFVal S (v.cell (.lit i) j)

private theorem unpack_ok (S : Dom) (k a b : ℕ) {u : ValE} (hu : WFVal S u) :
    ViewSafe S (unpackE k (budgetE a b) u) := by
  let s := budgetE a b; let W := winSizeE s; let T := Vpow (.lit 3) W
  obtain ⟨hw, lw⟩ := width_ok S a b
  have ht : WFVal S T := WFVal.powCL 3 hw lw
  have tapes := ht.powK k
  have storage := (hw.powK k).times tapes
  have cr := ((WFVal.len S).plus (.lit S 2)).times storage
  have total := (WFVal.lit S 3).times cr
  have ro := hu.modB total; have ri := ro.modB cr; have rs := ri.modB storage
  refine
    ⟨hu.divB total, ro.divB cr, ri.divB storage, fun i =>
      ⟨((rs.divB tapes).divB (hw.powK i)).modB hw, ?_⟩, fun i j hj lj => ?_⟩
  · apply lw.le
    intro x v _ _
    apply (Nat.mod_lt _ (by change 0 < 2 * (budgetE a b).run x v + 1; omega)).le
  · exact
      ((((rs.modB tapes).divB (ht.powK i)).modB ht).divB (WFVal.powCL 3 hj lj)).modB
        (WFVal.lit S 3)

private abbrev Coords (S : Dom) :=
  PBound S (fun _ v => v 0) ∧ PBound S (fun _ v => v 1)

private theorem coords_under {S : Dom} (h : Coords S) (w : ValE) :
    Coords (under S 2 w) := by
  have H (i : ℕ) (ne : i ≠ 2) (p : PBound S (fun _ v => v i)) :
    PBound (under S 2 w) (fun _ v => v i) := by
    obtain ⟨d, p⟩ := p
    exact
      ⟨d, fun x v hx ⟨r, j, hr, _, he⟩ => by
        change v i < _
        rw [he, Function.update_of_ne ne]; exact p _ _ hx hr⟩
  exact ⟨H 0 (by decide) h.1, H 1 (by decide) h.2⟩

private theorem out_ok {S : Dom} {u v : ViewE} (hu : ViewSafe S u) (hv : ViewSafe S v)
    (o : Option Bool) : WFTest S (outE u v o) := by
  cases o with
  | none => exact (WFTest.two hv.out hu.out).1
  | some b =>
    cases b with
    | false => exact (WFTest.two hv.out (.lit S 0)).1
    | true =>
      exact
        WFTest.iteB (WFTest.two hu.out (.lit S 2)).1 (WFTest.two hv.out (.lit S 1)).1
          (WFTest.two hv.out (.lit S 0)).1

private theorem inputMove_ok {S : Dom} {p : ValE} (h : WFVal S p) (d : SignType) :
    WFVal S (inputMoveE p d) := by
  cases d with
  | neg => exact h.sub (.lit S 1)
  | zero => exact h
  | pos => exact (h.plus (.lit S 1)).minB ((WFVal.len S).plus (.lit S 1))

private theorem workMove_ok {S : Dom} {p q : ValE} (h : WFVal S p) (g : WFVal S q)
    (d : SignType) : WFTest S (workMoveE p q d) := by
  cases d with
  | neg => exact (WFTest.two h (g.plus (.lit S 1))).1
  | zero => exact (WFTest.two h g).1
  | pos => exact (WFTest.two g (h.plus (.lit S 1))).1

private theorem entry_ok {Q : Type} {q k : ℕ} (e : Q ≃ Fin q) (S : Dom)
    (coords : Coords S) (a b : ℕ) (p : Entry k Q) :
    let s := budgetE a b
    WFTest S
      (entryCode e (winSizeE s) (unpackE k s (.var 0)) (unpackE k s (.var 1)) p) := by
  let s := budgetE a b; let W := winSizeE s; let u := unpackE k s (.var 0)
  let v := unpackE k s (.var 1)
  have U : ViewSafe S u := unpack_ok S k a b (.var _ coords.1)
  have V : ViewSafe S v := unpack_ok S k a b (.var _ coords.2)
  let C := under S 2 W
  have c := coords_under coords W
  have U' : ViewSafe C u := unpack_ok C k a b (.var _ c.1)
  have V' : ViewSafe C v := unpack_ok C k a b (.var _ c.2)
  have ll : LBound C (VFn (.var 2)) := under_indexL S 2 a b
  have ji : WFVal C (.var 2) := .var 2 ll.poly
  have cells (i : Fin k) :
    WFTest S
      (.allN 2 W
        (let old := u.cell (K i.val) (.var 2)
        let new := v.cell (K i.val) (.var 2)
        .ite (.eq (.var 2) (u.head (K i.val)))
          (.eq new (((p.2.2.2.workTapes i).1.map (fun b => K (trit b))).getD old))
          (.eq new old))) := by
    apply WFTest.allB _ (width_ok S a b).1
    have ho := U'.cell i.val _ ji ll; have hn := V'.cell i.val _ ji ll
    apply WFTest.iteB (WFTest.two ji (U'.head i.val).1).1 _ (WFTest.two hn ho).1
    cases H : (p.2.2.2.workTapes i).1 <;>
      first
      | exact (WFTest.two hn ho).1
      | exact (WFTest.two hn (.lit C _)).1
  dsimp only; unfold entryCode
  apply WFTest.all_static
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    id_eq]
  exact
    ⟨(WFTest.two U.ctrl (.lit S _)).1, (WFTest.two U.inp.inputB (.lit S _)).1,
      WFTest.all_static _ _
        (fun i _ =>
          (WFTest.two (U.cell i.val _ (U.head i.val).1 (U.head i.val).2) (.lit S _)).1),
      (WFTest.two V.ctrl (.lit S _)).1, out_ok U V _,
      (WFTest.two V.inp (inputMove_ok U.inp _)).1,
      WFTest.all_static _ _
        (fun i _ => workMove_ok (U.head i.val).1 (V.head i.val).1 _),
      WFTest.all_static _ _ (fun i _ => cells i)⟩

private def grid (q k a b : ℕ) : Dom := fun x v =>
  let N := vertexCount q k x.length (a * Nat.log 2 (x.length + 1) + b)
  v 0 < N ∧ v 1 < N

private theorem grid_coords (q k a b : ℕ) : Coords (grid q k a b) := by
  obtain ⟨d, h⟩ := count_fits_fixed_registers q k a b
  constructor <;> refine ⟨d, fun x v hx (hv : _ ∧ _) => ?_⟩ <;>
    first
    | exact hv.1.trans (h _ (List.length_pos_iff.mpr hx))
    | exact hv.2.trans (h _ (List.length_pos_iff.mpr hx))

private theorem adj_ok {Q : Type} {q k : ℕ} (e : Q ≃ Fin q) (T : List (Entry k Q))
    (a b : ℕ) : WFTest (grid q k a b) (adjCode e T (budgetE a b)) := by
  let S := grid q k a b; have h := grid_coords q k a b
  have row : WFVal S (.var 0) := .var 0 h.1
  have col : WFVal S (.var 1) := .var 1 h.2
  have sk := (cap_ok S q k a b).sub (.lit S 1)
  have U := unpack_ok S k a b row
  exact
    WFTest.iteB (WFTest.two row sk).1 (.constB S false)
      (WFTest.iteB (WFTest.two col sk).1
        (WFTest.andOr (WFTest.two U.ctrl (.lit S q)).1
            (WFTest.two U.out (.lit S 1)).1).1
        (WFTest.any_static T _ (fun p _ => entry_ok e S h a b p)))

-- Run the generator and match the output to the canonical encoded graph.

private def inputReg (i : ℕ) :=
  if i = addr 1 then 1 else 0

private def nativeEnv {R D} (A : Arena R D) {x} (s : NativeStore R x) (i : ℕ) :=
  A.get s (inputReg (addr i))

private def calcV {R D} (A : Arena R D) (e : ValE) (dst : ℕ) :=
  e.code.lower A dst inputReg

private def calcT {R D} (A : Arena R D) (e : TestE) (dst : ℕ) :=
  e.code.lower A dst inputReg

private theorem map_live {f : ℕ} (hf : 2 ≤ f) (i : ℕ) : inputReg i < f := by
  unfold inputReg; split <;> omega

private theorem calcV_spec {R D} (A : Arena R D) {x} (s : NativeStore R x) (e : ValE)
    (dst : ℕ) (hd : 0 < D) (hc : 2 < A.C x) (hl : 2 ≤ dst)
    (hr : dst + e.code.room ≤ A.num) (hs : e.safe (A.C x) x (nativeEnv A s)) :
    ACalc A (calcV A e dst) s dst (e.run x (nativeEnv A s)) := by
  let v (i : ℕ) := A.get s (inputReg i)
  rw [← value_code _ hc x (nativeEnv A s) v (fun _ => rfl) e hs]
  exact e.code.correct A hd dst _ v s hr (map_live hl) (fun _ => rfl)

private theorem calcT_spec {R D} (A : Arena R D) {x} (s : NativeStore R x) (e : TestE)
    (dst : ℕ) (hd : 0 < D) (hc : 2 < A.C x) (hl : 2 ≤ dst)
    (hr : dst + e.code.room ≤ A.num) (hs : e.safe (A.C x) x (nativeEnv A s)) :
    ACalc A (calcT A e dst) s dst (e.run x (nativeEnv A s)).toNat := by
  let v (i : ℕ) := A.get s (inputReg i)
  rw [← test_code _ hc x (nativeEnv A s) v (fun _ => rfl) e hs]
  exact e.code.correct A hd dst _ v s hr (map_live hl) (fun _ => rfl)

private def thenF {R} (p q : Fragment R Unit) :=
  joinF p (fun _ => q)

private theorem then_exec {R} {x} {s t u : NativeStore R x} {p q : Fragment R Unit}
    {w v} (h : Executes p s () t w) (g : Executes q t () u v) :
    Executes (thenF p q) s () u (w ++ v) :=
  join_exec (q := fun _ => q) h g

private def edgeF {R D} (A : Arena R D) (adj : TestE) :=
  thenF (calcT A adj 3) <|
    thenF (resetA A 4) <|
      joinF (eqA A 3 4) fun skip => if skip then pureF A.dummy () else chunkN A 0 1 3

private theorem edgeF_spec {R D} (A : Arena R D) {x} (s : NativeStore R x) (adj : TestE)
    (hd : 0 < D) (hc : 2 < A.C x) (hn : 6 < A.num) (hr : 3 + adj.code.room ≤ A.num)
    (hs : adj.safe (A.C x) x (nativeEnv A s)) :
    ∃ t,
      Executes (edgeF A adj) s () t
          (if adj.run x (nativeEnv A s) then edgeChunk (A.get s 0) (A.get s 1)
          else []) ∧
        A.Below s t 3 := by
  obtain ⟨t, test, hv, hf⟩ := calcT_spec A s adj 3 hd hc (by decide) hr hs
  obtain ⟨u, z, zu, fu⟩ := reset_spec A t (dst := 4) (by omega)
  have comp := eq_spec A u (src := 3) (dst := 4) (by omega) (by omega)
  rw [fu 3 (by decide), hv, zu] at comp
  have gate := below_trans (n := 3) hf fu le_rfl (by decide)
  let branch (skip : Bool) := if skip then pureF A.dummy () else chunkN A 0 1 3
  cases H : adj.run x (nativeEnv A s) with
  | false =>
    rw [H] at comp
    exact
      ⟨u,
        then_exec test
          (then_exec z (join_exec (q := branch) comp (pure_exec u A.dummy () none))),
        gate⟩
  | true =>
    rw [H] at comp
    obtain ⟨v, run, k⟩ := chunkN_spec A 0 1 3 (by decide) (by decide) (by omega) u
    rw [gate 0 (by decide), gate 1 (by decide)] at run
    exact
      ⟨v, then_exec test (then_exec z (join_exec (q := branch) (w := []) comp run)),
        fun i hi =>
        (k i (by omega)
              (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans
          (gate i hi)⟩

private def tableF {R D} (A : Arena R D) (adj : TestE) :=
  repA A 0 2 (repA A 1 2 (edgeF A adj))

private theorem tableF_spec {R D q k} {Q : Type} (A : Arena R D) (e : Q ≃ Fin q)
    (T : List (Entry k Q)) (a b : ℕ) {x} (s : NativeStore R x) (hd : 0 < D)
    (hc : 2 < A.C x) (hn : 6 < A.num)
    (hr : 3 + (adjCode e T (budgetE a b)).code.room ≤ A.num)
    (hs : ∀ v, grid q k a b x v → (adjCode e T (budgetE a b)).safe (A.C x) x v)
    (letS : ℕ) (hS : letS = a * Nat.log 2 (x.length + 1) + b) (N : ℕ)
    (hN : N = vertexCount q k x.length letS) (lim : A.get s 2 = N) :
    ∃ t,
      Executes (tableF A (adjCode e T (budgetE a b))) s () t
        ((List.range N).flatMap fun u =>
          (List.range N).flatMap fun v =>
            if nAdj e T x letS u v then edgeChunk u v else []) := by
  let adj := adjCode e T (budgetE a b)
  let f (u v : ℕ) := if nAdj e T x letS u v then edgeChunk u v else []
  have ok (r : NativeStore R x) (_ : True) (l : A.get r 2 = N) (h : A.get r 0 < N)
    (h' : A.get r 1 < N) :
    ∃ t,
      Executes (edgeF A adj) r () t (f (A.get r 0) (A.get r 1)) ∧
        True ∧ A.get t 0 = A.get r 0 ∧ A.get t 1 = A.get r 1 ∧ A.get t 2 = N := by
    have g : grid q k a b x (nativeEnv A r) := by subst N; subst letS; exact ⟨h, h'⟩
    obtain ⟨t, run, fr⟩ := edgeF_spec A r adj hd hc hn hr (hs _ g)
    rw [show adj.run x (nativeEnv A r) = nAdj e T x letS (A.get r 0) (A.get r 1) from
        hS ▸ adjCode_run ..] at run
    exact
      (⟨t, run, trivial, fr 0 (by decide), fr 1 (by decide),
          (fr 2 (by decide)).trans l⟩ :
        ∃ t,
          Executes (edgeF A adj) r () t (f (A.get r 0) (A.get r 1)) ∧
            True ∧ A.get t 0 = A.get r 0 ∧ A.get t 1 = A.get r 1 ∧ A.get t 2 = N)
  obtain ⟨t, h, _⟩ :=
    rows_exec A.dummy (A.slots 0) (A.slots 1) (A.slots 2) (A.nd _ (by omega))
      (A.nd _ (by omega)) ((A.length _ (by omega)).trans (A.length _ (by omega)).symm)
      ((A.length _ (by omega)).trans (A.length _ (by omega)).symm)
      (A.dis _ _ (by omega) (by omega) (by decide))
      (A.dis _ _ (by omega) (by omega) (by decide))
      (A.dis _ _ (by omega) (by omega) (by decide)) (edgeF A adj) N f (fun _ => True)
      (fun {_ _} _ _ => trivial) (fun {_ _} _ _ => trivial) ok s trivial lim
  exact ⟨t, h⟩

private def printV {R D} (A : Arena R D) (e : ValE) (depth : ℕ) :=
  thenF (calcV A e 2) (emitNat A depth 2 3)

private theorem printV_spec {R D} (A : Arena R D) {x} (s : NativeStore R x) (e : ValE)
    (depth : ℕ) (hd : 0 < D) (hc : 2 < A.C x) (hn : 6 < A.num)
    (hr : 2 + e.code.room ≤ A.num) (hs : e.safe (A.C x) x (nativeEnv A s)) :
    ∃ t,
      Executes (printV A e depth) s () t (rawEscape depth (e.run x (nativeEnv A s))) ∧
        A.get t 2 = e.run x (nativeEnv A s) := by
  obtain ⟨u, hv, val, _⟩ := calcV_spec A s e 2 hd hc le_rfl hr hs
  obtain ⟨t, run, keep⟩ := emitNat_spec A u depth 2 3 (by decide) (by omega)
  rw [val] at run
  exact ⟨t, then_exec (w := []) hv run, (keep 2 (by omega) (by decide)).trans val⟩

private def wordF {R D} (A : Arena R D) (count start sink : ValE) (adj : TestE) :=
  thenF (printV A count 1) <|
    thenF (writeBits A.dummy [false]) <|
      thenF (tableF A adj) <|
        thenF (writeBits A.dummy [false]) <|
          thenF (printV A start 1) <|
            thenF (writeBits A.dummy [false]) (printV A sink 0)

private theorem word_computable {q k : ℕ} {Q : Type} (e : Q ≃ Fin q)
    (T : List (Entry k Q)) (q₀ : Q) (a b : ℕ) :
    LogSpaceComputable (fun x => numWord e T q₀ x (a * Nat.log 2 (x.length + 1) + b)) := by
  let count := capE q k (budgetE a b); let st := startCode (e q₀).val k (budgetE a b)
  let sk := Vsub count (K 1); let adj := adjCode e T (budgetE a b)
  let ok := fun (_ : List Bool) (_ : EnvN) => True
  obtain ⟨dc, Hc⟩ := cap_ok ok q k a b
  obtain ⟨dt, Ht⟩ := start_ok ok (e q₀).val k a b
  obtain ⟨ds, Hs⟩ := (cap_ok ok q k a b).sub (.lit ok 1)
  obtain ⟨da, Ha⟩ := adj_ok e T a b
  let D := dc + dt + ds + da + 2
  let B := 7 + count.code.room + st.code.room + sk.code.room + adj.code.room
  let A := mkArena B D
  have room : A.num = B := rfl
  apply fragment_computable (R := B * D + 1) (by omega) (wordF A count st sk adj)
  intro x hx
  let n := x.length; let z := a * Nat.log 2 (n + 1) + b; let N := vertexCount q k n z
  let sink := N - 1; let start := numStart (e q₀).val k n z
  let rf := fun u v => if nAdj e T x z u v then edgeChunk u v else []
  let E := (List.range N).flatMap (fun u => (List.range N).flatMap (rf u))
  have hd : 0 < D := by dsimp [D]; omega
  have hn : 6 < A.num := by rw [room]; dsimp [B]; omega
  have hc : 2 < A.C x := by
    have hrad := rad_two hx
    calc
      2 < 2 ^ 2 := by decide
      _ ≤ Rad x ^ 2 := Nat.pow_le_pow_left hrad _
      _ ≤ _ := rad_mono x (by dsimp [D]; omega)
  have C (v : EnvN) : count.run x v = N := by
    simp [count, capE_run, budgetE_run, N, n, z]
  have St (v : EnvN) : st.run x v = start := startCode_run ..
  have Sk (v : EnvN) : sk.run x v = sink := congrArg (· - 1) (C v)
  have pc (s : NativeStore _ x) :=
    printV_spec A s count 1 hd hc hn (by rw [room]; dsimp only [B]; omega)
      ((Hc x _ hx trivial).safe_mono (rad_mono x (by dsimp [D]; omega)))
  have pt (s : NativeStore _ x) :=
    printV_spec A s st 1 hd hc hn (by rw [room]; dsimp only [B]; omega)
      ((Ht x _ hx trivial).safe_mono (rad_mono x (by dsimp [D]; omega)))
  have ps (s : NativeStore _ x) :=
    printV_spec A s sk 0 hd hc hn (by rw [room]; dsimp only [B]; omega)
      ((Hs x _ hx trivial).safe_mono (rad_mono x (by dsimp [D]; omega)))
  obtain ⟨u, hcu, hu⟩ := pc (fun _ => 0); rw [C] at hcu hu
  obtain ⟨v, hv⟩ :=
    tableF_spec A e T a b u hd hc hn (by rw [room]; dsimp only [B, adj]; omega)
      (fun env h => (Ha x env hx h).safe_mono (rad_mono x (by dsimp [D]; omega))) z rfl
      N rfl hu
  obtain ⟨w, hw, _⟩ := pt v; rw [St] at hw
  obtain ⟨last, hl, _⟩ := ps w; rw [Sk] at hl
  have H :=
    then_exec hcu
      (then_exec (bits_exec A.dummy [false] u)
        (then_exec hv
          (then_exec (bits_exec A.dummy [false] v)
            (then_exec hw (then_exec (bits_exec A.dummy [false] w) hl)))))
  refine ⟨last, ?_⟩
  change
    Executes (wordF A count st sk adj) _ () last
      (delimit (bitEncode N) ++ E ++
        false :: (delimit (bitEncode start) ++ bitEncode sink))
  change
    Executes (wordF A count st sk adj) _ () last
      (escape 1 (bitEncode N) ++
        ([false] ++
          (E ++
            ([false] ++
              (escape 1 (bitEncode start) ++
                ([false] ++ escape 0 (bitEncode sink))))))) at H
  simpa only [← escape_one, escape_zero, List.append_assoc, List.cons_append,
    List.nil_append] using H

private theorem stcon_hard {L : DecisionProblem} (hL : L ∈ NL) :
    LogSpaceRed L stconDec := by
  classical
  obtain ⟨q, k, a, b, Q, e, M, he⟩ := configWord_spec hL
  let stateEnum : Fintype Q := Fintype.ofEquiv (Fin q) e.symm
  refine ⟨_, word_computable e (transitions M) M.q₀ a b, fun x => (he x).trans ?_⟩
  rw [outputWord_eq, ← numWord_eq]

/-- **ST-connectivity is NL-complete.** Directed $s$-$t$ connectivity is in NL, and every
decision problem in NL is log-space many-one reducible to directed $s$-$t$ connectivity.

Source: S. A. Cook, "A hierarchy for nondeterministic
time complexity" (1973) and the standard NL-completeness of directed reachability; see S.
Arora and B. Barak, Computational Complexity: A Modern Approach, 2009, Chapter 4, and C.
H. Papadimitriou, Computational Complexity, 1994, Theorem 7.3. -/
public theorem stcon_nl_complete :
    stconDec ∈ NL ∧ ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ NL → LogSpaceRed L stconDec :=
  ⟨stcon_mem_nl, fun _ hL => stcon_hard hL⟩

end MetaMathlibExt.Complexity.KeyTheorems.STCONNLComplete
