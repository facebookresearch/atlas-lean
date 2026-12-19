/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StorageTimeSequencingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# STORAGE-TIME SEQUENCING belongs to NP

A certificate for an instance `(L, E, K)` has three parts:

* `sched`: a list of entries `(k, t, pre, post)`, one per position `k = 0, …, |L| - 1` of a
  schedule `perm`, recording the task `t = perm[k]`, the prefix sum `pre` of lengths before
  position `k`, and the prefix sum `post = pre + L[t]` up to position `k`;
* `pos`: an inverse table assigning to each task `t` its position in `sched`;
* `edges`: one entry `(S, P, acc, T)` per edge `(t₁, t₂, w)` of `E`, recording the interval length
  sum `S`, the weighted product `P = w * S`, the running total `acc` of edge products, and the
  doubling list `T = [S, 2S, …, 2^{w.size - 1} S]`.

The check `check i c` verifies that every task length and `K` are positive, that no arc `(t₁, t₂)`
repeats in `E`, that `sched` lists `|L|` tasks with contiguous positions `0, …, |L| - 1` and
consistent prefix sums, that `pos[t] = k` for every entry `(k, t, pre, post)` (which forces `perm`
to be a permutation of `0, …, |L| - 1` with `perm.idxOf t = pos[t]`), that every edge `(t₁, t₂, w)`
has valid endpoints obeying `pos[t₁] < pos[t₂]` (which also forces the precedence digraph to be
acyclic), that `pre[pos[t₁]] + S = post[pos[t₂]]`, that `T` starts at `S`, doubles at each step, has
length `(encodeNat w).length` and yields `P = w * S` when masked by `encodeNat w`, and that the
running total of edge products ends at most `K`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance, and
  a well-formed feasible instance passes `certificateOf i perm`, whose encoding has at most
  `100 (|x| + 1)³` bits on an encoding `x` of the instance (`length_certificateOf_le`).
* `verify`: the check on bit strings, built from `Cslib.Complexity.PolynomialEncoding.FrameLoop`,
  the multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on canonical
  arc codes (adapted from the arc-canonicalization scans of
  `CSLibExt.Complexity.NPComplete.BanksWinnerMemNP` and
  `CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP`), the frame-normalization scan
  adapted from `CSLibExt.Complexity.NPComplete.ThreePartitionMemNP`, the binary-addition check
  adapted from `CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP` and
  `CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP`, the list-encoding size
  helpers adapted from `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP` and
  `CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP`, and the SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck` (`polyVerify`); `checkRaw_eq` relates it to `check`.
* `storageTimeSequencing_mem_NP`: STORAGE-TIME SEQUENCING belongs to NP.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (pick ssCheck)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

-- Schedule entry `(k, t, pre, post)`: position `k`, task `t`, sum of lengths of tasks before
-- position `k`, and sum of lengths of tasks up to and including position `k`.
private abbrev SchedEntry := ℕ × ℕ × ℕ × ℕ

-- Edge entry `(S, P, acc, T)`: interval length sum `S`, weighted storage-time product `P = w * S`,
-- running total `acc` of edge products up to this edge, and doubling list `T`.
private abbrev EdgeEntry := ℕ × ℕ × ℕ × List ℕ

-- Certificate `(sched, pos, edges)`.
private abbrev Certificate := List SchedEntry × List ℕ × List EdgeEntry

private def schedStepOk (s s' : SchedEntry) : Bool :=
  decide (s.1 + 1 = s'.1) && decide (s.2.2.2 = s'.2.2.1)

private def schedTailOk : List SchedEntry → Bool
  | [] => true
  | [_] => true
  | s :: s' :: rest => schedStepOk s s' && schedTailOk (s' :: rest)

private def schedChainOk : List SchedEntry → Bool
  | [] => true
  | s :: rest => decide (s.1 = 0) && decide (s.2.2.1 = 0) && schedTailOk (s :: rest)

private def schedEntryOk (L pos : List ℕ) (s : SchedEntry) : Bool :=
  decide (s.2.1 < L.length) && decide (s.2.1 < pos.length) &&
    decide (s.2.2.1 + L.getD s.2.1 0 = s.2.2.2) && decide (pos.getD s.2.1 0 = s.1)

private def doubleTailOk : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a + a = b) && doubleTailOk (b :: rest)

private def mulOk (w S P : ℕ) (T : List ℕ) : Bool :=
  decide (T.length = (encodeNat w).length) && T.all (fun x => decide (0 < x)) &&
    (T.isEmpty || (decide (T.headD 0 = S) && doubleTailOk T)) &&
    ((pick T (encodeNat w)).sum == P)

private def edgeEntryOk (L pos : List ℕ) (sched : List SchedEntry)
    (e : ℕ × ℕ × ℕ) (ec : EdgeEntry) : Bool :=
  decide (e.1 < L.length) && decide (e.2.1 < L.length) &&
    decide (e.1 < pos.length) && decide (e.2.1 < pos.length) &&
    decide (pos.getD e.1 0 < sched.length) && decide (pos.getD e.2.1 0 < sched.length) &&
    decide (pos.getD e.1 0 < pos.getD e.2.1 0) &&
    decide ((sched.getD (pos.getD e.1 0) (0, 0, 0, 0)).2.2.1 + ec.1 =
      (sched.getD (pos.getD e.2.1 0) (0, 0, 0, 0)).2.2.2) &&
    mulOk e.2.2 ec.1 ec.2.1 ec.2.2.2

private def edgeSumTailOk (K : ℕ) : List EdgeEntry → Bool
  | [] => true
  | [e] => decide (e.2.2.1 ≤ K)
  | e :: e' :: rest => decide (e.2.2.1 + e'.2.1 = e'.2.2.1) && edgeSumTailOk K (e' :: rest)

private def edgesChainOk (K : ℕ) : List EdgeEntry → Bool
  | [] => true
  | e :: rest => decide (e.2.2.1 = e.2.1) && edgeSumTailOk K (e :: rest)

private def check (i : StorageTimeSequencingInstance) (c : Certificate) : Bool :=
  i.1.all (fun x => decide (0 < x)) && decide (0 < i.2.2) &&
    decide ((i.2.1.map fun e => (e.1, e.2.1)).Nodup) &&
    decide (c.1.length = i.1.length) && schedChainOk c.1 &&
    c.1.all (schedEntryOk i.1 c.2.1) &&
    (decide (i.2.1.length = c.2.2.length) &&
      (i.2.1.zip c.2.2).all fun p => edgeEntryOk i.1 c.2.1 c.1 p.1 p.2) &&
    edgesChainOk i.2.2 c.2.2

/-! ### Soundness -/

-- A doubling list masked by binary bits `bs` sums to `bitsVal bs * S`.
private theorem sum_pick_doubling : ∀ (bs : List Bool) (T : List ℕ) (S : ℕ),
    T.length = bs.length → (T = [] ∨ T.headD 0 = S) → doubleTailOk T = true →
      (pick T bs).sum = MetaMathlibExt.TM2Recursive.bitsVal bs * S
  | [], [], _, _, _, _ => by simp [pick, MetaMathlibExt.TM2Recursive.bitsVal]
  | b :: bs, t :: T, S, hlen, hhead, hdbl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ht : t = S := by
      rcases hhead with h | h
      · cases h
      · simpa using h
    subst ht
    have hT : T = [] ∨ T.headD 0 = t + t := by
      cases T with
      | nil => exact Or.inl rfl
      | cons t' T' =>
        simp only [doubleTailOk, Bool.and_eq_true, decide_eq_true_eq] at hdbl
        exact Or.inr (by simpa using hdbl.1.symm)
    have hdbl' : doubleTailOk T = true := by
      cases T with
      | nil => rfl
      | cons t' T' => exact (Bool.and_eq_true _ _ |>.mp hdbl).2
    have ih := sum_pick_doubling bs T (t + t) hlen hT hdbl'
    rw [Cslib.Complexity.Karp.SSVerify.sum_pick_cons, List.tail_cons, ih]
    simp only [MetaMathlibExt.TM2Recursive.bitsVal, List.foldr_cons, List.headD_cons]
    cases b <;> simp <;> ring

private theorem mulOk_sound {w S P : ℕ} {T : List ℕ} (h : mulOk w S P T = true) : P = w * S := by
  simp only [mulOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨hlen, -⟩, hhd⟩, hpick⟩ := h
  have hhead : T = [] ∨ T.headD 0 = S := by
    rcases hhd with rfl | ⟨h₁, -⟩
    · exact Or.inl rfl
    · exact Or.inr h₁
  have hdbl : doubleTailOk T = true := by
    rcases hhd with rfl | ⟨-, h₂⟩
    · rfl
    · exact h₂
  have hs := sum_pick_doubling (encodeNat w) T S hlen hhead hdbl
  rw [MetaMathlibExt.TM2Recursive.bitsVal_encodeNat] at hs
  omega

private theorem schedTailOk_step {sched : List SchedEntry} (h : schedTailOk sched = true) :
    ∀ j (hj : j + 1 < sched.length), schedStepOk sched[j] sched[j + 1] = true := by
  induction sched with
  | nil => intro j hj; simp at hj
  | cons s rest ih =>
    cases rest with
    | nil => intro j hj; simp at hj
    | cons s' rest =>
      simp only [schedTailOk, Bool.and_eq_true] at h
      intro j hj
      cases j with
      | zero => simpa using h.1
      | succ j => exact ih h.2 j (by simpa using hj)

private theorem edgeSumTailOk_le {K : ℕ} : ∀ {e : EdgeEntry} {rest : List EdgeEntry},
    edgeSumTailOk K (e :: rest) = true → e.2.2.1 + (rest.map (·.2.1)).sum ≤ K
  | e, [], h => by simpa [edgeSumTailOk] using h
  | e, e' :: rest, h => by
    simp only [edgeSumTailOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := edgeSumTailOk_le h.2
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem edgesChainOk_le {K : ℕ} {edges : List EdgeEntry} (h : edgesChainOk K edges = true) :
    (edges.map (·.2.1)).sum ≤ K := by
  cases edges with
  | nil => simp
  | cons e rest =>
    simp only [edgesChainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have := edgeSumTailOk_le h.2
    simp only [List.map_cons, List.sum_cons]
    omega

-- Soundness: a passing certificate gives a well-formed feasible instance.
private theorem check_sound {i : StorageTimeSequencingInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ StorageTimeSequencingFeasible i := by
  obtain ⟨L, E, K⟩ := i
  obtain ⟨sched, pos, edges⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hLpos, hKpos⟩, hEnodup⟩, hSlen⟩, hSchain⟩, hSent⟩, hElen, hEzip⟩, hEsum⟩ := h
  set perm : List ℕ := sched.map (·.2.1)
  have hplen : perm.length = L.length := by simp [perm, hSlen]
  -- Entry `j` of `sched` records position `j` and the prefix sums of lengths along `perm`.
  have hsched_spec : ∀ j (hj : j < sched.length),
      sched[j].1 = j ∧
      sched[j].2.2.1 = ∑ m ∈ Finset.range j, L.getD (perm.getD m 0) 0 ∧
      sched[j].2.2.2 = ∑ m ∈ Finset.range (j + 1), L.getD (perm.getD m 0) 0 := by
    intro j
    induction j with
    | zero =>
      intro hj
      obtain ⟨s₀, rest, hsc⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hj)
      have hSchain' := hSchain
      rw [hsc] at hSchain'
      simp only [schedChainOk, Bool.and_eq_true, decide_eq_true_eq] at hSchain'
      have hs₀ := hSent s₀ (by simp [hsc])
      simp only [schedEntryOk, Bool.and_eq_true, decide_eq_true_eq] at hs₀
      have h0 : sched[0] = s₀ := by simp [hsc]
      have hp0 : perm.getD 0 0 = s₀.2.1 := by simp [perm, hsc]
      simp only [h0, Finset.range_zero, Finset.sum_empty, Nat.zero_add, Finset.range_one,
        Finset.sum_singleton, hp0]
      refine ⟨hSchain'.1.1, hSchain'.1.2, ?_⟩
      omega
    | succ j ih =>
      intro hj
      have hj' : j < sched.length := by omega
      obtain ⟨hkj, -, hpostj⟩ := ih hj'
      have hstep := schedTailOk_step (by cases hsc : sched with
        | nil => simp [hsc] at hj
        | cons s₀ rest => rw [hsc] at hSchain; exact (Bool.and_eq_true _ _ |>.mp hSchain).2) j hj
      simp only [schedStepOk, Bool.and_eq_true, decide_eq_true_eq] at hstep
      have hsj := hSent sched[j + 1] (List.getElem_mem hj)
      simp only [schedEntryOk, Bool.and_eq_true, decide_eq_true_eq] at hsj
      have hpj : perm.getD (j + 1) 0 = sched[j + 1].2.1 := by
        rw [List.getD_eq_getElem _ _ (by simp [perm, hj])]
        simp [perm]
      refine ⟨by omega, by rw [← hstep.2, hpostj], ?_⟩
      rw [Finset.sum_range_succ, hpj, ← hpostj, hstep.2]
      exact hsj.1.2.symm
  -- Every task in `perm` is below `L.length`, and `pos` sends `perm[j]` back to `j`.
  have hperm_lt : ∀ x ∈ perm, x < L.length := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    have hse := hSent s hs
    simp only [schedEntryOk, Bool.and_eq_true, decide_eq_true_eq] at hse
    exact hse.1.1.1
  have hpos_perm : ∀ j (hj : j < perm.length), pos.getD perm[j] 0 = j := by
    intro j hj
    have hjs : j < sched.length := by simpa [perm] using hj
    have hse := hSent sched[j] (List.getElem_mem hjs)
    simp only [schedEntryOk, Bool.and_eq_true, decide_eq_true_eq] at hse
    have hpj : perm[j] = sched[j].2.1 := by simp [perm]
    rw [hpj, hse.2, (hsched_spec j hjs).1]
  have hnodup : perm.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    apply Fin.ext
    have h₁ := hpos_perm a.1 a.2
    have h₂ := hpos_perm b.1 b.2
    dsimp only at hab
    rw [hab] at h₁
    omega
  have hperm : perm.Perm (List.range L.length) :=
    (List.subperm_of_subset hnodup fun x hx => List.mem_range.mpr (hperm_lt x hx)).perm_of_length_le
      (by simp [hplen])
  have hidxOf : ∀ t < L.length, perm.idxOf t = pos.getD t 0 := by
    intro t ht
    obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mpr (List.mem_range.mpr ht))
    rw [← hjt, hnodup.idxOf_getElem j hj, hpos_perm j hj]
  -- Extract edge properties from the lockstep check over `E` and `edges`.
  have hedge_at : ∀ r (hr : r < E.length),
      let e := E[r]
      let ec := edges[r]'(hElen ▸ hr)
      e.1 < L.length ∧ e.2.1 < L.length ∧ perm.idxOf e.1 < perm.idxOf e.2.1 ∧
      ec.2.1 = e.2.2 * ∑ k ∈ Finset.Icc (min (perm.idxOf e.1) (perm.idxOf e.2.1))
        (max (perm.idxOf e.1) (perm.idxOf e.2.1)), L.getD (perm.getD k 0) 0 := by
    intro r hr
    have hrz : r < (E.zip edges).length := by simp [List.length_zip, hElen]; omega
    have hmem : (E[r], edges[r]'(hElen ▸ hr)) ∈ E.zip edges := by
      have := List.getElem_mem hrz
      rwa [List.getElem_zip] at this
    have he := hEzip _ hmem
    simp only [edgeEntryOk, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht₁, ht₂⟩, -⟩, -⟩, hp₁s⟩, hp₂s⟩, hlt⟩, hsum⟩, hmul⟩ := he
    have hi₁ := hidxOf E[r].1 ht₁
    have hi₂ := hidxOf E[r].2.1 ht₂
    have hlt' : perm.idxOf E[r].1 < perm.idxOf E[r].2.1 := by rw [hi₁, hi₂]; exact hlt
    refine ⟨ht₁, ht₂, hlt', ?_⟩
    rw [min_eq_left hlt'.le, max_eq_right hlt'.le, mulOk_sound hmul]
    congr 1
    rw [List.getD_eq_getElem _ _ hp₁s, List.getD_eq_getElem _ _ hp₂s] at hsum
    have h₁ := (hsched_spec _ hp₁s).2.1
    have h₂ := (hsched_spec _ hp₂s).2.2
    rw [h₁, h₂, ← hi₁, ← hi₂] at hsum
    have hdisj : Disjoint (Finset.range (perm.idxOf E[r].1))
        (Finset.Icc (perm.idxOf E[r].1) (perm.idxOf E[r].2.1)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_range, Finset.mem_Icc] at hx hy
      omega
    have hunion : Finset.range (perm.idxOf E[r].1) ∪
        Finset.Icc (perm.idxOf E[r].1) (perm.idxOf E[r].2.1) =
        Finset.range (perm.idxOf E[r].2.1 + 1) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      omega
    have hsplit : (∑ m ∈ Finset.range (perm.idxOf E[r].1), L.getD (perm.getD m 0) 0) +
        (∑ k ∈ Finset.Icc (perm.idxOf E[r].1) (perm.idxOf E[r].2.1), L.getD (perm.getD k 0) 0) =
        ∑ m ∈ Finset.range (perm.idxOf E[r].2.1 + 1), L.getD (perm.getD m 0) 0 := by
      rw [← Finset.sum_union hdisj, hunion]
    omega
  have hEbounds : ∀ e ∈ E, e.1 < L.length ∧ e.2.1 < L.length := by
    intro e he
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he
    have := hedge_at r hr
    exact ⟨this.1, this.2.1⟩
  have hEprec : ∀ e ∈ E, perm.idxOf e.1 < perm.idxOf e.2.1 := by
    intro e he
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he
    exact (hedge_at r hr).2.2.1
  -- The topological order `perm` rules out directed cycles in `Graph (L, E, K)`.
  have hacyc : ∀ v, ¬ Relation.TransGen (Graph (L, E, K)).Adj v v := by
    have hmono : ∀ u v, Relation.TransGen (Graph (L, E, K)).Adj u v →
        perm.idxOf (u : ℕ) < perm.idxOf (v : ℕ) := by
      intro u v huv
      induction huv with
      | single h =>
        obtain ⟨e, he, h1, h2⟩ := h
        rw [← h1, ← h2]
        exact hEprec e he
      | tail _ h ih =>
        obtain ⟨e, he, h1, h2⟩ := h
        have := hEprec e he
        rw [h1, h2] at this
        omega
    intro v hv
    exact lt_irrefl _ (hmono v v hv)
  -- The total storage-time product equals the sum of the edge products in `edges`.
  have hst : storageTime (L, E, K) perm = (edges.map (·.2.1)).sum := by
    unfold storageTime
    congr 1
    refine List.ext_getElem (by simp [hElen]) fun r hr₁ hr₂ => ?_
    have hr : r < E.length := by simpa using hr₁
    simp only [List.getElem_map]
    exact (hedge_at r hr).2.2.2.symm
  refine ⟨⟨hLpos, hEbounds, hEnodup, hacyc, hKpos⟩, perm, hperm, hEprec, ?_⟩
  rw [hst]
  exact edgesChainOk_le hEsum

/-! ### Completeness -/

-- The doubling list `[S, 2S, …, 2^{k - 1} S]`.
private def doublingList : ℕ → ℕ → List ℕ
  | _, 0 => []
  | S, k + 1 => S :: doublingList (S + S) k

private theorem length_doublingList (S k : ℕ) : (doublingList S k).length = k := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih => simp [doublingList, ih]

private theorem pos_doublingList {S : ℕ} (hS : 0 < S) (k : ℕ) :
    ∀ a ∈ doublingList S k, 0 < a := by
  induction k generalizing S with
  | zero => simp [doublingList]
  | succ k ih =>
    intro a ha
    simp only [doublingList, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hS
    · exact ih (by omega) a ha

private theorem doubleTailOk_doublingList (S k : ℕ) :
    doubleTailOk (doublingList S k) = true := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [doublingList, doubleTailOk, decide_true, Bool.true_and]
      exact ih (S + S)

private theorem le_doublingList (S k : ℕ) : ∀ a ∈ doublingList S k, a ≤ 2 ^ k * S := by
  induction k generalizing S with
  | zero => simp [doublingList]
  | succ k ih =>
    intro a ha
    simp only [doublingList, List.mem_cons] at ha
    rcases ha with rfl | ha
    · have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
      calc a = 1 * a := (Nat.one_mul a).symm
        _ ≤ 2 ^ (k + 1) * a := Nat.mul_le_mul_right a h1
    · have h := ih (S + S) a ha
      calc a ≤ 2 ^ k * (S + S) := h
        _ = 2 ^ (k + 1) * S := by ring

private theorem mulOk_doublingList {w S : ℕ} (hS : 0 < S) :
    mulOk w S (w * S) (doublingList S (encodeNat w).length) = true := by
  set T := doublingList S (encodeNat w).length
  have hlen : T.length = (encodeNat w).length := length_doublingList S _
  have hdbl : doubleTailOk T = true := doubleTailOk_doublingList S _
  have hhead : T = [] ∨ T.headD 0 = S := by
    cases hk : (encodeNat w).length with
    | zero => exact Or.inl (by simp [T, hk, doublingList])
    | succ k => exact Or.inr (by simp [T, hk, doublingList])
  have hpick := sum_pick_doubling (encodeNat w) T S hlen hhead hdbl
  rw [MetaMathlibExt.TM2Recursive.bitsVal_encodeNat] at hpick
  simp only [mulOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.isEmpty_iff]
  refine ⟨⟨⟨hlen, fun a ha => pos_doublingList hS _ a ha⟩, ?_⟩, hpick⟩
  rcases hhead with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hdbl⟩

-- The schedule entries built from `perm`.
private def schedOf (L perm : List ℕ) : List SchedEntry :=
  (List.range L.length).map fun k =>
    (k, perm.getD k 0,
      ∑ m ∈ Finset.range k, L.getD (perm.getD m 0) 0,
      ∑ m ∈ Finset.range (k + 1), L.getD (perm.getD m 0) 0)

private def edgeTerm (L perm : List ℕ) (e : ℕ × ℕ × ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc (perm.idxOf e.1) (perm.idxOf e.2.1), L.getD (perm.getD k 0) 0

-- The edge entries built along `E`, starting from running total `acc`.
private def edgesOfAux (L perm : List ℕ) : ℕ → List (ℕ × ℕ × ℕ) → List EdgeEntry
  | _, [] => []
  | acc, e :: es =>
    let S := edgeTerm L perm e
    let P := e.2.2 * S
    (S, P, acc + P, doublingList S (encodeNat e.2.2).length) :: edgesOfAux L perm (acc + P) es

private def certificateOf (i : StorageTimeSequencingInstance) (perm : List ℕ) : Certificate :=
  (schedOf i.1 perm, (List.range i.1.length).map perm.idxOf, edgesOfAux i.1 perm 0 i.2.1)

private theorem length_edgesOfAux (L perm : List ℕ) :
    ∀ (acc : ℕ) (es : List (ℕ × ℕ × ℕ)), (edgesOfAux L perm acc es).length = es.length
  | _, [] => rfl
  | acc, e :: es => by simp [edgesOfAux, length_edgesOfAux L perm _ es]

private theorem edgeSumTailOk_edgesOfAux (L perm : List ℕ) (K : ℕ) :
    ∀ (acc : ℕ) (es : List (ℕ × ℕ × ℕ)),
      acc + (es.map fun e => e.2.2 * edgeTerm L perm e).sum ≤ K →
      edgeSumTailOk K (edgesOfAux L perm acc es) = true
  | _, [], _ => rfl
  | acc, [e], h => by
    simp only [List.map_singleton, List.sum_singleton] at h
    simpa [edgesOfAux, edgeSumTailOk] using h
  | acc, e :: e' :: es, h => by
    simp only [List.map_cons, List.sum_cons] at h
    have ih := edgeSumTailOk_edgesOfAux L perm K (acc + e.2.2 * edgeTerm L perm e) (e' :: es)
      (by simp only [List.map_cons, List.sum_cons]; omega)
    simp only [edgesOfAux, edgeSumTailOk, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
    exact ⟨trivial, ih⟩

private theorem edgesChainOk_edgesOfAux (L perm : List ℕ) (K : ℕ) (es : List (ℕ × ℕ × ℕ))
    (h : (es.map fun e => e.2.2 * edgeTerm L perm e).sum ≤ K) :
    edgesChainOk K (edgesOfAux L perm 0 es) = true := by
  cases es with
  | nil => rfl
  | cons e es =>
    have ht := edgeSumTailOk_edgesOfAux L perm K 0 (e :: es) (by simpa using h)
    simp only [edgesOfAux, edgesChainOk, Nat.zero_add, decide_true, Bool.true_and] at ht ⊢
    exact ht

private theorem schedTailOk_of_getElem {sched : List SchedEntry}
    (h : ∀ j (hj : j + 1 < sched.length), schedStepOk sched[j] sched[j + 1] = true) :
    schedTailOk sched = true := by
  induction sched with
  | nil => rfl
  | cons s rest ih =>
    cases rest with
    | nil => rfl
    | cons s' rest =>
      simp only [schedTailOk, Bool.and_eq_true]
      exact ⟨h 0 (by simp), ih fun j hj => h (j + 1) (by simpa using hj)⟩

-- Completeness: a well-formed feasible instance passes `certificateOf i perm`.
private theorem check_complete {i : StorageTimeSequencingInstance} (hw : WellFormed i)
    {perm : List ℕ} (hperm : perm.Perm (List.range i.1.length))
    (hprec : ∀ e ∈ i.2.1, perm.idxOf e.1 < perm.idxOf e.2.1)
    (hK : storageTime i perm ≤ i.2.2) :
    check i (certificateOf i perm) = true := by
  obtain ⟨L, E, K⟩ := i
  obtain ⟨hLpos, hEbounds, hEnodup, -, hKpos⟩ := hw
  dsimp only at hLpos hEbounds hEnodup hKpos hperm hprec hK
  set sched := schedOf L perm
  set pos := (List.range L.length).map perm.idxOf
  set edges := edgesOfAux L perm 0 E
  have hplen : perm.length = L.length := by simpa using hperm.length_eq
  have hnd : perm.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hSlen : sched.length = L.length := by simp [sched, schedOf]
  have hpos_len : pos.length = L.length := by simp [pos]
  have hpos_getD : ∀ t < L.length, pos.getD t 0 = perm.idxOf t := by
    intro t ht
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [pos]
  have hidx_lt : ∀ t < L.length, perm.idxOf t < L.length := fun t ht => by
    have hmem : t ∈ perm := hperm.mem_iff.mpr (List.mem_range.mpr ht)
    have := List.idxOf_lt_length_of_mem hmem
    omega
  have hsched_getD : ∀ k < L.length, sched.getD k (0, 0, 0, 0) =
      (k, perm.getD k 0,
        ∑ m ∈ Finset.range k, L.getD (perm.getD m 0) 0,
        ∑ m ∈ Finset.range (k + 1), L.getD (perm.getD m 0) 0) := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [sched, schedOf]
  have hSchain : schedChainOk sched = true := by
    cases hL : L.length with
    | zero =>
      have : sched = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this, schedChainOk]
    | succ n =>
      have hne : sched ≠ [] := fun h => by simp [h] at hSlen; omega
      obtain ⟨s₀, rest, hs⟩ := List.exists_cons_of_ne_nil hne
      have hs₀ : s₀ = sched[0]'(by omega) := by simp [hs]
      have h0 : sched[0]'(by omega) = (0, perm.getD 0 0, 0, L.getD (perm.getD 0 0) 0) := by
        simp [sched, schedOf]
      rw [hs]
      simp only [schedChainOk, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨by rw [hs₀, h0], by rw [hs₀, h0]⟩, ?_⟩
      rw [← hs]
      refine schedTailOk_of_getElem fun j hj => ?_
      have hj' : j + 1 < L.length := by omega
      simp [sched, schedOf, schedStepOk]
  have hSent : sched.all (schedEntryOk L pos) = true := by
    rw [List.all_eq_true]
    intro s hs
    simp only [sched, schedOf, List.mem_map, List.mem_range] at hs
    obtain ⟨k, hk, rfl⟩ := hs
    have hkt : perm.getD k 0 < L.length := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem (by omega)))
    have hidx : perm.idxOf (perm.getD k 0) = k := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hnd.idxOf_getElem k (by omega)
    simp only [schedEntryOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hkt, by omega⟩, ?_⟩, ?_⟩
    · rw [Finset.sum_range_succ]
    · rw [hpos_getD _ hkt, hidx]
  have hEzip : ∀ r (hr : r < E.length),
      edgeEntryOk L pos sched E[r] (edges[r]'(by rw [length_edgesOfAux]; exact hr)) = true := by
    -- Extract the `r`-th entry of `edgesOfAux` by induction on `E`.
    have hedge_val : ∀ (acc : ℕ) (es : List (ℕ × ℕ × ℕ)) (r : ℕ) (hr : r < es.length),
        let ec := (edgesOfAux L perm acc es)[r]'(by rw [length_edgesOfAux]; exact hr)
        ec.1 = edgeTerm L perm es[r] ∧ ec.2.1 = es[r].2.2 * edgeTerm L perm es[r] ∧
          ec.2.2.2 = doublingList (edgeTerm L perm es[r]) (encodeNat es[r].2.2).length := by
      intro acc es
      induction es generalizing acc with
      | nil => intro r hr; simp at hr
      | cons e es ih =>
        intro r hr
        cases r with
        | zero => simp [edgesOfAux]
        | succ r => exact ih _ r (by simpa using hr)
    intro r hr
    obtain ⟨hS, hP, hT⟩ := hedge_val 0 E r hr
    have hemem : E[r] ∈ E := List.getElem_mem hr
    obtain ⟨ht₁, ht₂⟩ := hEbounds E[r] hemem
    have hlt := hprec E[r] hemem
    have hp₁ := hpos_getD E[r].1 ht₁
    have hp₂ := hpos_getD E[r].2.1 ht₂
    have hi₁ := hidx_lt E[r].1 ht₁
    have hi₂ := hidx_lt E[r].2.1 ht₂
    have hSpos : 0 < edgeTerm L perm E[r] := by
      have hp1mem : perm.idxOf E[r].1 ∈ Finset.Icc (perm.idxOf E[r].1) (perm.idxOf E[r].2.1) :=
        Finset.mem_Icc.mpr ⟨le_rfl, hlt.le⟩
      have hterm : L.getD (perm.getD (perm.idxOf E[r].1) 0) 0 ≤ edgeTerm L perm E[r] :=
        Finset.single_le_sum (f := fun k => L.getD (perm.getD k 0) 0)
          (fun _ _ => Nat.zero_le _) hp1mem
      have hget : perm.getD (perm.idxOf E[r].1) 0 = E[r].1 := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_idxOf (by omega)
      have hLgt : 0 < L.getD E[r].1 0 := by
        rw [List.getD_eq_getElem _ _ ht₁]
        exact hLpos _ (List.getElem_mem ht₁)
      rw [hget] at hterm
      omega
    simp only [edgeEntryOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨ht₁, ht₂⟩, by omega⟩, by omega⟩, by rw [hp₁]; omega⟩,
      by rw [hp₂]; omega⟩, by rw [hp₁, hp₂]; exact hlt⟩, ?_⟩, ?_⟩
    · rw [hp₁, hp₂, hsched_getD _ hi₁, hsched_getD _ hi₂, hS]
      have hdisj : Disjoint (Finset.range (perm.idxOf E[r].1))
          (Finset.Icc (perm.idxOf E[r].1) (perm.idxOf E[r].2.1)) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_range, Finset.mem_Icc] at hx hy
        omega
      have hunion : Finset.range (perm.idxOf E[r].1) ∪
          Finset.Icc (perm.idxOf E[r].1) (perm.idxOf E[r].2.1) =
          Finset.range (perm.idxOf E[r].2.1 + 1) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
        omega
      dsimp only [edgeTerm]
      rw [← Finset.sum_union hdisj, hunion]
    · rw [hS, hP, hT]
      exact mulOk_doublingList hSpos
  have hst_eq : (E.map fun e => e.2.2 * edgeTerm L perm e).sum = storageTime (L, E, K) perm := by
    unfold storageTime edgeTerm
    congr 1
    refine List.map_congr_left fun e he => ?_
    have hlt := hprec e he
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
  simp only [certificateOf, check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨fun x hx => hLpos x hx, hKpos⟩, hEnodup⟩, decide_eq_true hSlen⟩, hSchain⟩,
    fun s hs => List.all_eq_true.mp hSent s hs⟩,
    decide_eq_true (length_edgesOfAux L perm 0 E).symm, fun p hp => ?_⟩,
    edgesChainOk_edgesOfAux L perm K E (hst_eq.symm ▸ hK)⟩
  obtain ⟨r, hr, hpr⟩ := List.mem_iff_getElem.mp hp
  have hrE : r < E.length := by
    rw [List.length_zip, length_edgesOfAux, Nat.min_self] at hr
    exact hr
  rw [List.getElem_zip] at hpr
  rw [← hpr]
  exact hEzip r hrE

/-! ### Canonical arc codes and raw bit-string transforms -/

-- The trailing bit that makes a binary natural canonical: the decoder reads a missing top bit as 1.
private def closeBit (l : Option Bool) : List Bool := if l = some false then [true] else []

-- Finite-state scan that turns a raw triple `(t₁, t₂, w)` (`delimit p₁ ++ (delimit p₂ ++ p₃)`)
-- into `delimit (normalizeNat p₁) ++ normalizeNat p₂`, dropping the weight `p₃`. State `(0, d, l)`
-- reads `delimit p₁`, `(1, d, l)` reads `delimit p₂`, and `(2, _, _)` skips `p₃`.
private def arcStep :
    Fin 3 × Bool × Option Bool → Bool → (Fin 3 × Bool × Option Bool) × List Bool
  | (0, true, _), b => ((0, false, some b), [true, b])
  | (0, false, l), true => ((0, true, l), [])
  | (0, false, l), false => ((1, false, none), delimit (closeBit l))
  | (1, true, _), b => ((1, false, some b), [b])
  | (1, false, l), true => ((1, true, l), [])
  | (1, false, l), false => ((2, false, none), closeBit l)
  | (2, _, _), _ => ((2, false, none), [])

private theorem scan_arc_skip (r : List Bool) (d : Bool) (l : Option Bool) :
    scan arcStep (fun _ => []) (2, d, l) r = [] := by
  induction r generalizing d l with
  | nil => rfl
  | cons b r ih => simp [scan, arcStep, ih]

private theorem scan_arc_snd (q r : List Bool) (l : Option Bool) :
    scan arcStep (fun _ => []) (1, false, l) (delimit q ++ r) =
      q ++ closeBit (q.getLast?.or l) := by
  induction q generalizing l with
  | nil => simp [delimit, scan, arcStep, scan_arc_skip]
  | cons b q ih =>
    simp only [delimit, List.cons_append, scan, arcStep, List.nil_append, ih, List.getLast?_cons,
      Option.some_or, Option.or_some]

private theorem scan_arc_fst (p r : List Bool) (l : Option Bool) :
    scan arcStep (fun _ => []) (0, false, l) (delimit p ++ r) =
      delimit (p ++ closeBit (p.getLast?.or l)) ++
        scan arcStep (fun _ => []) (1, false, none) r := by
  induction p generalizing l with
  | nil => simp [delimit, scan, arcStep]
  | cons b p ih =>
    simp only [delimit, List.cons_append, scan, arcStep, List.nil_append, ih, List.getLast?_cons,
      Option.some_or, Option.or_some]

private theorem append_closeBit (p : List Bool) :
    p ++ closeBit p.getLast? = bitEncode (decodeNat p) := by
  rw [BinaryNatEncoding.bitEncode_nat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, closeBit,
    Cslib.Complexity.FramedCNF.normalizeNat]
  split_ifs <;> simp

private theorem scan_arc_triple {r : List Bool} {e : ℕ × ℕ × ℕ} (h : bitDecode r = some e) :
    scan arcStep (fun _ => []) (0, false, none) r = bitEncode (e.1, e.2.1) := by
  obtain ⟨t₁, t₂, w⟩ := e
  obtain ⟨p₁, r₁, rfl, hp₁, hr₁⟩ := decoded_pair_parts h
  obtain ⟨p₂, p₃, rfl, hp₂, -⟩ := decoded_pair_parts hr₁
  rw [scan_arc_fst, scan_arc_snd, Option.or_none, Option.or_none, append_closeBit, append_closeBit,
    Option.some.inj hp₁, Option.some.inj hp₂]
  rfl

-- Canonical `(t₁, t₂)` codes of the triples in a raw edge list, framed.
private def arcCodes : List Bool → List Bool :=
  frameMap arcStep (fun _ => []) (0, false, none)

private theorem countCheck_arcCodes {r : List Bool} {E : List (ℕ × ℕ × ℕ)}
    (h : bitDecode r = some E) :
    FrameCount.countCheck false (arcCodes r) [true, true] =
      decide (E.map fun e => (e.1, e.2.1)).Nodup := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some E at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [blocks_decode_sound hps, arcCodes, frameMap_frames]
  have hmap : (ps.map fun p => delimit (scan arcStep (fun _ => []) (0, false, none) p)) =
      ((E.map fun e => (e.1, e.2.1)).map bitEncode).map delimit := by
    clear h hps hm
    induction hf with
    | nil => rfl
    | cons ha _ ih => simp [scan_arc_triple ha, ih]
  have hinj : Function.Injective (bitEncode (α := ℕ × ℕ)) := fun a b hab => by
    simpa using congrArg (bitDecode (α := ℕ × ℕ)) hab
  rw [hmap]
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro hall s
    by_cases hs : s ∈ (E.map fun e => (e.1, e.2.1)).map bitEncode
    · have := hall s hs
      omega
    · rw [List.count_eq_zero_of_not_mem hs]
      omega
  · intro hc s _
    have := hc s
    omega

-- Delimit each frame's payload after normalizing it as a binary natural.
private def normFrames : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun o => if o = some false then [true, true, false] else [false])

private theorem normFrames_frames (bs : List (List Bool)) :
    normFrames (bs.map delimit).flatten =
      (bs.map fun p => delimit (Cslib.Complexity.FramedCNF.normalizeNat p)).flatten := by
  have hdel (c : List Bool) : delimit c = c.flatMap (fun b => [true, b]) ++ [false] := by
    simpa [delimit] using delimit_append c []
  induction bs with
  | nil => simp [normFrames]
  | cons p bs ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [normFrames, blocks_frame, ← normFrames, ih, List.nil_append,
      Cslib.Complexity.FramedCNF.normalizeNat]
    congr 1
    split
    · simp [hdel, List.flatMap_append]
    · simp [hdel]

-- Wrap each bit of a bit string as a one-bit frame, so `all2` can compare a bit length with a
-- frame count.
private def frameEachBit : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), [true, b, false])) (fun _ => []) ()

private theorem frameEachBit_eq (bs : List Bool) :
    frameEachBit bs = ((bs.map fun b => [b]).map delimit).flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change [true, b, false] ++ frameEachBit bs = _
    rw [ih]
    simp [delimit]

/-! ### Testing `a + b = c` with the SUBSET-SUM verifier -/

private theorem polyAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hin : IsPolyTime fun s => delimit (Cslib.Complexity.FramedCNF.normalizeNat (c s)) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (a s)) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat (b s))) :=
    polyPack (hc.comp hn) (polyPack (ha.comp hn) ((hb.comp hn).comp polyDelimit))
  have h := (polyPair hin (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  convert h using 1
  funext s
  have he : delimit (Cslib.Complexity.FramedCNF.normalizeNat (c s)) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (a s)) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat (b s))) =
      encodeSS [decodeNat (a s), decodeNat (b s)] (decodeNat (c s)) := by
    simp [encodeSS, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  simp only [Function.comp_apply, he]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [pick]

/-! ### The check on raw bit strings -/

-- The four fields of a raw 4-tuple (`SchedEntry` or `EdgeEntry`).
private def fld₀ (q : List Bool) : List Bool := firstFrame q

private def fld₁ (q : List Bool) : List Bool := firstFrame (afterFrame q)

private def fld₂ (q : List Bool) : List Bool := firstFrame (afterFrame (afterFrame q))

private def fld₃ (q : List Bool) : List Bool := afterFrame (afterFrame (afterFrame q))

private def posRaw (_c b : List Bool) : Bool := !b.isEmpty

private def schedChainStepRaw (_c p q : List Bool) : Bool :=
  if p.isEmpty then q.isEmpty || ((fld₀ q).isEmpty && (fld₂ q).isEmpty)
  else q.isEmpty || (decide (decodeNat (fld₀ p) + decodeNat [true] = decodeNat (fld₀ q)) &&
    decide (decodeNat (fld₃ p) = decodeNat (fld₂ q)))

private def schedEntryRaw (c s : List Bool) : Bool :=
  frameLt (fld₁ s) (firstFrame c) && frameLt (fld₁ s) (afterFrame c) &&
    decide (decodeNat (fld₂ s) + decodeNat (frameAt (fld₁ s) (firstFrame c)) =
      decodeNat (fld₃ s)) &&
    decide (decodeNat (frameAt (fld₁ s) (afterFrame c)) = decodeNat (fld₀ s))

private def doubleStepRaw (_c a b : List Bool) : Bool :=
  if b.isEmpty then true else decide (decodeNat a + decodeNat a = decodeNat b)

private def mulOkRaw (ww Sw Pw Tw : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] Tw (frameEachBit (Cslib.Complexity.FramedCNF.normalizeNat ww)) &&
    allF posRaw [] Tw &&
    (Tw.isEmpty || (decide (decodeNat (firstFrame Tw) = decodeNat Sw) &&
      all2 doubleStepRaw [] Tw (afterFrame Tw ++ delimit []))) &&
    ssCheck (delimit (Cslib.Complexity.FramedCNF.normalizeNat Pw) ++ normFrames Tw)
      (Cslib.Complexity.FramedCNF.normalizeNat ww)

private def edgeEntryRaw (c e ec : List Bool) : Bool :=
  let Lw := firstFrame c
  let posW := firstFrame (afterFrame c)
  let schedW := afterFrame (afterFrame c)
  let t₁ := firstFrame e
  let t₂ := firstFrame (afterFrame e)
  let ww := afterFrame (afterFrame e)
  let p₁ := frameAt t₁ posW
  let p₂ := frameAt t₂ posW
  frameLt t₁ Lw && frameLt t₂ Lw && frameLt t₁ posW && frameLt t₂ posW &&
    frameLt p₁ schedW && frameLt p₂ schedW &&
    decide (decodeNat p₁ < decodeNat p₂) &&
    decide (decodeNat (fld₂ (frameAt p₁ schedW)) + decodeNat (fld₀ ec) =
      decodeNat (fld₃ (frameAt p₂ schedW))) &&
    mulOkRaw ww (fld₀ ec) (fld₁ ec) (fld₃ ec)

private def edgeChainStepRaw (Kw p q : List Bool) : Bool :=
  if p.isEmpty then q.isEmpty || decide (decodeNat (fld₂ q) = decodeNat (fld₁ q))
  else if q.isEmpty then !decide (decodeNat Kw < decodeNat (fld₂ p))
  else decide (decodeNat (fld₂ p) + decodeNat (fld₁ q) = decodeNat (fld₂ q))

private def checkRaw (x w : List Bool) : Bool :=
  let Lw := firstFrame x
  let Ew := firstFrame (afterFrame x)
  let Kw := afterFrame (afterFrame x)
  let schedW := firstFrame w
  let posW := firstFrame (afterFrame w)
  let edgesW := afterFrame (afterFrame w)
  allF posRaw [] Lw && !Kw.isEmpty && FrameCount.countCheck false (arcCodes Ew) [true, true] &&
    all2 (fun _ _ _ => true) [] schedW Lw &&
    all2 schedChainStepRaw [] (delimit [] ++ schedW) (schedW ++ delimit []) &&
    allF schedEntryRaw (delimit Lw ++ posW) schedW &&
    all2 edgeEntryRaw (delimit Lw ++ (delimit posW ++ schedW)) Ew edgesW &&
    all2 edgeChainStepRaw Kw (delimit [] ++ edgesW) (edgesW ++ delimit [])

-- The verifier: the instance and certificate decode, and the raw check passes.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := StorageTimeSequencingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem notEmpty_eq (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
  have h := decodeNat_eq_zero_iff p
  cases p with
  | nil => simp [h.2 rfl]
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h0 => by simpa using h.1 h0
    simp only [List.isEmpty_cons, Bool.not_false]
    exact (decide_eq_true (Nat.pos_of_ne_zero this)).symm

private theorem isEmpty_eq (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  have h := decodeNat_eq_zero_iff p
  cases p with
  | nil => simp [h.2 rfl]
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h0 => by simpa using h.1 h0
    simp [this]

private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, blocks_decode_sound hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem ne_nil_of_decode_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p : List Bool} {x : α × β} (h : bitDecode p = some x) : p ≠ [] := by
  rintro rfl
  obtain ⟨q, r, hnil, -, -⟩ := decoded_pair_parts h
  cases q <;> simp [delimit] at hnil

private theorem fields4_of_decode {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] [BitstringEncoding δ] {q : List Bool} {a : α} {b : β} {c : γ} {d : δ}
    (h : bitDecode q = some (a, b, c, d)) :
    bitDecode (fld₀ q) = some a ∧ bitDecode (fld₁ q) = some b ∧
      bitDecode (fld₂ q) = some c ∧ bitDecode (fld₃ q) = some d := by
  obtain ⟨h₀, k₁⟩ := decode_pair_fields h
  obtain ⟨h₁, k₂⟩ := decode_pair_fields k₁
  obtain ⟨h₂, h₃⟩ := decode_pair_fields k₂
  exact ⟨h₀, h₁, h₂, h₃⟩

private theorem schedEntryRaw_eq {Lw posW sw : List Bool} {L pos : List ℕ} {s : SchedEntry}
    (hL : bitDecode Lw = some L) (hpos : bitDecode posW = some pos) (hs : bitDecode sw = some s) :
    schedEntryRaw (delimit Lw ++ posW) sw = schedEntryOk L pos s := by
  obtain ⟨k, t, pre, post⟩ := s
  obtain ⟨hk, ht, hpre, hpost⟩ := fields4_of_decode hs
  have et : decodeNat (fld₁ sw) = t := Option.some.inj ht
  simp only [schedEntryRaw, schedEntryOk, firstFrame_delimit, afterFrame_delimit,
    frameLt_decode hL, frameLt_decode hpos, et, Option.some.inj hk, Option.some.inj hpre,
    Option.some.inj hpost]
  by_cases h₁ : t < L.length
  · by_cases h₂ : t < pos.length
    · have hLt := frameAt_decode hL (j := fld₁ sw) (by rw [et]; exact h₁)
      have hPt := frameAt_decode hpos (j := fld₁ sw) (by rw [et]; exact h₂)
      simp only [et] at hLt hPt
      rw [Option.some.inj hLt, Option.some.inj hPt, List.getD_eq_getElem _ _ h₁,
        List.getD_eq_getElem _ _ h₂]
    · simp [h₁, h₂]
  · simp [h₁]

private theorem schedTailRaw_eq : ∀ {b : List Bool} {s : SchedEntry} {bs : List (List Bool)}
    {rest : List SchedEntry}, bitDecode b = some s →
    List.Forall₂ (fun b a => bitDecode (α := SchedEntry) b = some a) bs rest →
    ((b :: bs).zip (bs ++ [[]])).all (fun p => schedChainStepRaw [] p.1 p.2) =
      schedTailOk (s :: rest)
  | b, s, [], [], _, .nil => by
    simp [schedChainStepRaw, schedTailOk]
  | b, s, b' :: bs, s' :: rest, hb, .cons hb' hbs => by
    have hne : b.isEmpty = false := List.isEmpty_eq_false_iff.mpr (ne_nil_of_decode_prod hb)
    have hne' : b'.isEmpty = false := List.isEmpty_eq_false_iff.mpr (ne_nil_of_decode_prod hb')
    obtain ⟨h₀, -, -, h₃⟩ := fields4_of_decode hb
    obtain ⟨g₀, -, g₂, -⟩ := fields4_of_decode hb'
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, schedTailRaw_eq hb' hbs]
    have h1 : decodeNat [true] = 1 := rfl
    simp [schedChainStepRaw, hne, hne', Option.some.inj h₀, Option.some.inj h₃,
      Option.some.inj g₀, Option.some.inj g₂, h1, schedTailOk, schedStepOk]

private theorem schedChainRaw_eq {schedW : List Bool} {sched : List SchedEntry}
    (h : bitDecode schedW = some sched) :
    all2 schedChainStepRaw [] (delimit [] ++ schedW) (schedW ++ delimit []) =
      schedChainOk sched := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode h
  have h₁ : delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten := by simp
  have h₂ : (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten := by simp
  rw [h₁, h₂, all2_frames]
  have hlen : ([] :: bs).length = (bs ++ [[]]).length := by simp
  rw [decide_eq_true hlen, Bool.true_and]
  cases hf with
  | nil => simp [schedChainStepRaw, schedChainOk]
  | @cons b s bs rest hb hbs =>
    have hne : b.isEmpty = false := List.isEmpty_eq_false_iff.mpr (ne_nil_of_decode_prod hb)
    obtain ⟨h₀, -, h₂, -⟩ := fields4_of_decode hb
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, schedTailRaw_eq hb hbs]
    simp [schedChainStepRaw, hne, isEmpty_eq, Option.some.inj h₀, Option.some.inj h₂, schedChainOk]

private theorem edgeTailRaw_eq (Kw : List Bool) : ∀ {b : List Bool} {e : EdgeEntry}
    {bs : List (List Bool)} {rest : List EdgeEntry}, bitDecode b = some e →
    List.Forall₂ (fun b a => bitDecode (α := EdgeEntry) b = some a) bs rest →
    ((b :: bs).zip (bs ++ [[]])).all (fun p => edgeChainStepRaw Kw p.1 p.2) =
      edgeSumTailOk (decodeNat Kw) (e :: rest)
  | b, e, [], [], hb, .nil => by
    have hne : b ≠ [] := ne_nil_of_decode_prod hb
    obtain ⟨-, -, h₂, -⟩ := fields4_of_decode hb
    simp [edgeChainStepRaw, hne, Option.some.inj h₂, edgeSumTailOk, ← decide_not, not_lt]
  | b, e, b' :: bs, e' :: rest, hb, .cons hb' hbs => by
    have hne : b.isEmpty = false := List.isEmpty_eq_false_iff.mpr (ne_nil_of_decode_prod hb)
    have hne' : b'.isEmpty = false := List.isEmpty_eq_false_iff.mpr (ne_nil_of_decode_prod hb')
    obtain ⟨-, -, h₂, -⟩ := fields4_of_decode hb
    obtain ⟨-, g₁, g₂, -⟩ := fields4_of_decode hb'
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, edgeTailRaw_eq Kw hb' hbs]
    simp [edgeChainStepRaw, hne, hne', Option.some.inj h₂, Option.some.inj g₁, Option.some.inj g₂,
      edgeSumTailOk]

private theorem edgeChainRaw_eq (Kw : List Bool) {edgesW : List Bool} {edges : List EdgeEntry}
    (h : bitDecode edgesW = some edges) :
    all2 edgeChainStepRaw Kw (delimit [] ++ edgesW) (edgesW ++ delimit []) =
      edgesChainOk (decodeNat Kw) edges := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode h
  have h₁ : delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten := by simp
  have h₂ : (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten := by simp
  rw [h₁, h₂, all2_frames]
  have hlen : ([] :: bs).length = (bs ++ [[]]).length := by simp
  rw [decide_eq_true hlen, Bool.true_and]
  cases hf with
  | nil => simp [edgeChainStepRaw, edgesChainOk]
  | @cons b e bs rest hb hbs =>
    have hne : b.isEmpty = false := List.isEmpty_eq_false_iff.mpr (ne_nil_of_decode_prod hb)
    obtain ⟨-, h₁, h₂, -⟩ := fields4_of_decode hb
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, edgeTailRaw_eq Kw hb hbs]
    simp [edgeChainStepRaw, hne, Option.some.inj h₁, Option.some.inj h₂, edgesChainOk]

private theorem doubleTailRaw_eq : ∀ {b : List Bool} {a : ℕ} {bs : List (List Bool)}
    {rest : List ℕ}, bitDecode b = some a →
    List.Forall₂ (fun b x => bitDecode (α := ℕ) b = some x) bs rest →
    (∀ x ∈ rest, 0 < x) →
    ((b :: bs).zip (bs ++ [[]])).all (fun p => doubleStepRaw [] p.1 p.2) =
      doubleTailOk (a :: rest)
  | b, a, [], [], _, .nil, _ => by simp [doubleStepRaw, doubleTailOk]
  | b, a, b' :: bs, a' :: rest, hb, .cons hb' hbs, hpos => by
    have ha' : 0 < a' := hpos a' (by simp)
    have hne' : b'.isEmpty = false := by
      have : decodeNat b' = a' := Option.some.inj hb'
      cases b' with
      | nil => simp [show decodeNat [] = 0 from rfl] at this; omega
      | cons _ _ => rfl
    rw [List.cons_append, List.zip_cons_cons, List.all_cons,
      doubleTailRaw_eq hb' hbs fun x hx => hpos x (by simp [hx])]
    simp [doubleStepRaw, hne', Option.some.inj hb, Option.some.inj hb', doubleTailOk]

private theorem mulOkRaw_eq (ww Sw Pw : List Bool) {Tw : List Bool} {T : List ℕ}
    (hT : bitDecode Tw = some T) :
    mulOkRaw ww Sw Pw Tw = mulOk (decodeNat ww) (decodeNat Sw) (decodeNat Pw) T := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode hT
  have hlen : all2 (fun _ _ _ => true) [] (bs.map delimit).flatten
      (frameEachBit (Cslib.Complexity.FramedCNF.normalizeNat ww)) =
      decide (T.length = (encodeNat (decodeNat ww)).length) := by
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, frameEachBit_eq, all2_frames,
      hf.length_eq, List.length_map]
    simp
  have hpos : allF posRaw [] (bs.map delimit).flatten = T.all (fun x => decide (0 < x)) :=
    allF_decode hT fun b a hb => by rw [posRaw, notEmpty_eq, Option.some.inj hb]
  have hss : ssCheck (delimit (Cslib.Complexity.FramedCNF.normalizeNat Pw) ++
      normFrames (bs.map delimit).flatten) (Cslib.Complexity.FramedCNF.normalizeNat ww) =
      ((pick T (encodeNat (decodeNat ww))).sum == decodeNat Pw) := by
    have hTmap : bs.map decodeNat = T := by
      clear hT hlen hpos
      induction hf with
      | nil => rfl
      | cons h _ ih => simp [Option.some.inj h, ih]
    have hnf : normFrames (bs.map delimit).flatten = T.flatMap fun a => delimit (encodeNat a) := by
      rw [normFrames_frames, ← hTmap, ← encode_decoded_nat_blocks]
      clear hT hlen hpos hf hTmap
      induction bs.map decodeNat with
      | nil => rfl
      | cons a as ih =>
        change delimit (encodeNat a) ++ bitEncode as = _
        rw [List.flatMap_cons, ih]
    rw [hnf, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    change ssCheck (encodeSS T (decodeNat Pw)) (encodeNat (decodeNat ww)) = _
    rw [Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
    simp
  simp only [mulOkRaw, mulOk, hlen, hpos, hss]
  by_cases hp : T.all (fun x => decide (0 < x)) = true
  · simp only [hp, Bool.and_true]
    cases hf with
    | nil => simp
    | @cons b a bs rest hb hbs =>
      have hfirst : firstFrame ((b :: bs).map delimit).flatten = b := by simp
      have hafter : afterFrame ((b :: bs).map delimit).flatten = (bs.map delimit).flatten := by simp
      have hne : ((b :: bs).map delimit).flatten.isEmpty = false := by
        cases b <;> simp [delimit]
      have htail : all2 doubleStepRaw [] ((b :: bs).map delimit).flatten
          (afterFrame ((b :: bs).map delimit).flatten ++ delimit []) =
          doubleTailOk (a :: rest) := by
        rw [hafter, show (bs.map delimit).flatten ++ delimit [] =
          ((bs ++ [[]]).map delimit).flatten by simp, all2_frames]
        have hl : (b :: bs).length = (bs ++ [[]]).length := by simp
        rw [decide_eq_true hl, Bool.true_and]
        refine doubleTailRaw_eq hb hbs fun x hx => ?_
        have := List.all_eq_true.mp hp x (by simp [hx])
        exact of_decide_eq_true this
      rw [hne, hfirst, htail, Option.some.inj hb]
      simp
  · have hpf : T.all (fun x => decide (0 < x)) = false := Bool.eq_false_iff.mpr hp
    simp [hpf]

private theorem edgeEntryRaw_eq {Lw posW schedW ew ecw : List Bool} {L pos : List ℕ}
    {sched : List SchedEntry} {e : ℕ × ℕ × ℕ} {ec : EdgeEntry}
    (hL : bitDecode Lw = some L) (hpos : bitDecode posW = some pos)
    (hsched : bitDecode schedW = some sched) (he : bitDecode ew = some e)
    (hec : bitDecode ecw = some ec) :
    edgeEntryRaw (delimit Lw ++ (delimit posW ++ schedW)) ew ecw =
      edgeEntryOk L pos sched e ec := by
  obtain ⟨t₁, t₂, w⟩ := e
  obtain ⟨S, P, acc, T⟩ := ec
  obtain ⟨ht₁, he₁⟩ := decode_pair_fields he
  obtain ⟨ht₂, hw⟩ := decode_pair_fields he₁
  obtain ⟨hS, hP, -, hT⟩ := fields4_of_decode hec
  have et₁ : decodeNat (firstFrame ew) = t₁ := Option.some.inj ht₁
  have et₂ : decodeNat (firstFrame (afterFrame ew)) = t₂ := Option.some.inj ht₂
  simp only [edgeEntryRaw, edgeEntryOk, firstFrame_delimit, afterFrame_delimit,
    frameLt_decode hL, frameLt_decode hpos, et₁, et₂, mulOkRaw_eq _ _ _ hT,
    Option.some.inj hw, Option.some.inj hS, Option.some.inj hP]
  by_cases h₁ : t₁ < L.length
  · by_cases h₂ : t₂ < L.length
    · by_cases h₃ : t₁ < pos.length
      · by_cases h₄ : t₂ < pos.length
        · have hp₁ := frameAt_decode hpos (j := firstFrame ew) (by rw [et₁]; exact h₃)
          have hp₂ := frameAt_decode hpos (j := firstFrame (afterFrame ew)) (by rw [et₂]; exact h₄)
          simp only [et₁] at hp₁
          simp only [et₂] at hp₂
          have ep₁ : decodeNat (frameAt (firstFrame ew) posW) = pos.getD t₁ 0 := by
            rw [Option.some.inj hp₁, List.getD_eq_getElem _ _ h₃]
          have ep₂ : decodeNat (frameAt (firstFrame (afterFrame ew)) posW) = pos.getD t₂ 0 := by
            rw [Option.some.inj hp₂, List.getD_eq_getElem _ _ h₄]
          rw [frameLt_decode hsched, frameLt_decode hsched, ep₁, ep₂]
          by_cases h₅ : pos.getD t₁ 0 < sched.length
          · by_cases h₆ : pos.getD t₂ 0 < sched.length
            · have hs₁ := frameAt_decode hsched (j := frameAt (firstFrame ew) posW)
                (by rw [ep₁]; exact h₅)
              have hs₂ := frameAt_decode hsched (j := frameAt (firstFrame (afterFrame ew)) posW)
                (by rw [ep₂]; exact h₆)
              simp only [ep₁] at hs₁
              simp only [ep₂] at hs₂
              obtain ⟨-, -, hpre₁, -⟩ := fields4_of_decode hs₁
              obtain ⟨-, -, -, hpost₂⟩ := fields4_of_decode hs₂
              rw [Option.some.inj hpre₁, Option.some.inj hpost₂,
                List.getD_eq_getElem _ _ h₅, List.getD_eq_getElem _ _ h₆]
              rfl
            · rw [decide_eq_false h₆]
              simp
          · rw [decide_eq_false h₅]
            simp
        · simp [h₁, h₂, h₃, h₄]
      · simp [h₁, h₂, h₃]
    · simp [h₁, h₂]
  · simp [h₁]

private theorem checkRaw_eq {x w : List Bool} {i : StorageTimeSequencingInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨L, E, K⟩ := i
  obtain ⟨sched, pos, edges⟩ := c
  obtain ⟨hL, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hsched, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hpos, hedges⟩ := decode_pair_fields hw₁
  simp only [checkRaw, check]
  rw [allF_decode hL (fun b a hb => by rw [posRaw, notEmpty_eq, Option.some.inj hb]),
    notEmpty_eq, Option.some.inj hK, countCheck_arcCodes hE,
    all2_decode (Q := fun _ _ => true) hsched hL (fun _ _ _ _ _ _ => rfl),
    schedChainRaw_eq hsched,
    allF_decode hsched (fun sw s hs => schedEntryRaw_eq hL hpos hs),
    all2_decode hE hedges (fun ew ecw e ec he hec => edgeEntryRaw_eq hL hpos hsched he hec),
    edgeChainRaw_eq _ hedges, Option.some.inj hK]
  have htriv : ((sched.zip L).all fun _ => true) = true := List.all_eq_true.mpr fun _ _ => rfl
  rw [htriv, Bool.and_true]

private theorem verify_of_decode {x w : List Bool} {i : StorageTimeSequencingInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

/-! ### The verifier is polynomial-time -/

private theorem polyFld₀ : IsPolyTime fld₀ := polyFirstFrame

private theorem polyFld₁ : IsPolyTime fld₁ := polyAfterFrame.comp polyFirstFrame

private theorem polyFld₂ : IsPolyTime fld₂ :=
  (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame

private theorem polyFld₃ : IsPolyTime fld₃ :=
  (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hE := polyIsEmpty
  have hnil := polyConst []
  have htrue : IsPolyTime fun _ : List Bool => true := hnil.comp hE
  have hPos : IsPolyTime fun s => posRaw (firstFrame s) (afterFrame s) := polyNotB (hA.comp hE)
  -- Schedule chain step.
  have hp := hA.comp hF
  have hq := hA.comp hA
  have hSchedChainStep : IsPolyTime fun s =>
      schedChainStepRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyIteB (hp.comp hE)
      (combine Bool.or (hq.comp hE)
        (combine Bool.and ((hq.comp polyFld₀).comp hE) ((hq.comp polyFld₂).comp hE)))
      (combine Bool.or (hq.comp hE)
        (combine Bool.and
          (polyAddEq (hp.comp polyFld₀) (polyConst [true]) (hq.comp polyFld₀))
          (polyNatEq (hp.comp polyFld₃) (hq.comp polyFld₂))))
  -- Schedule entry.
  have hSchedEntry : IsPolyTime fun s => schedEntryRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameLt (hA.comp polyFld₁) (hF.comp hF))
      (polyFrameLt (hA.comp polyFld₁) (hF.comp hA)))
      (polyAddEq (hA.comp polyFld₂) (polyFrameAt (hA.comp polyFld₁) (hF.comp hF))
        (hA.comp polyFld₃)))
      (polyNatEq (polyFrameAt (hA.comp polyFld₁) (hF.comp hA)) (hA.comp polyFld₀))
  -- Doubling and multiplication check.
  have hDblStep : IsPolyTime fun s =>
      doubleStepRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyIteB (hq.comp hE) htrue (polyAddEq hp hp hq)
  have hNorm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hNF : IsPolyTime normFrames := polyBlocks _ _ _
  have hFEB : IsPolyTime frameEachBit := polyScan _ _ _
  -- Edge entry: input `s` is `delimit c ++ (delimit e ++ ec)`.
  have hLw := hF.comp hF
  have hPosW := (hF.comp hA).comp hF
  have hSchedW := (hF.comp hA).comp hA
  have ht₁ := hp.comp hF
  have ht₂ := (hp.comp hA).comp hF
  have hww := (hp.comp hA).comp hA
  have hp₁ := polyFrameAt ht₁ hPosW
  have hp₂ := polyFrameAt ht₂ hPosW
  have hS := hq.comp polyFld₀
  have hP := hq.comp polyFld₁
  have hT := hq.comp polyFld₃
  have hMul : IsPolyTime fun s => mulOkRaw (afterFrame (afterFrame (firstFrame (afterFrame s))))
      (fld₀ (afterFrame (afterFrame s))) (fld₁ (afterFrame (afterFrame s)))
      (fld₃ (afterFrame (afterFrame s))) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyAll2 (P := fun _ _ _ => true) htrue hnil hT ((hww.comp hNorm).comp hFEB))
      (polyAllF hPos hnil hT))
      (combine Bool.or (hT.comp hE)
        (combine Bool.and (polyNatEq (hT.comp hF) hS)
          (polyAll2 hDblStep hnil hT (polyAppend (hT.comp hA) (polyConst (delimit [])))))))
      ((polyPair (polyPack (hP.comp hNorm) (hT.comp hNF)) (hww.comp hNorm)).comp
        Cslib.Complexity.Karp.isPolyTime_ssCheck)
  have hEdgeEntry : IsPolyTime fun s =>
      edgeEntryRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (combine Bool.and
        (polyFrameLt ht₁ hLw) (polyFrameLt ht₂ hLw))
        (polyFrameLt ht₁ hPosW)) (polyFrameLt ht₂ hPosW))
        (polyFrameLt hp₁ hSchedW)) (polyFrameLt hp₂ hSchedW))
        (polyNatLt hp₁ hp₂))
        (polyAddEq ((polyFrameAt hp₁ hSchedW).comp polyFld₂) hS
          ((polyFrameAt hp₂ hSchedW).comp polyFld₃)))
        hMul
  -- Edge running-sum chain step.
  have hEdgeChainStep : IsPolyTime fun s =>
      edgeChainStepRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyIteB (hp.comp hE)
      (combine Bool.or (hq.comp hE) (polyNatEq (hq.comp polyFld₂) (hq.comp polyFld₁)))
      (polyIteB (hq.comp hE)
        (polyNotB (polyNatLt hF (hp.comp polyFld₂)))
        (polyAddEq (hp.comp polyFld₂) (hq.comp polyFld₁) (hq.comp polyFld₂)))
  -- Top-level fields of `X s` and `W s`.
  have hXL := hX.comp hF
  have hXE := (hX.comp hA).comp hF
  have hXK := (hX.comp hA).comp hA
  have hWS := hW.comp hF
  have hWP := (hW.comp hA).comp hF
  have hWE := (hW.comp hA).comp hA
  have hArcCount : IsPolyTime fun s =>
      FrameCount.countCheck false (arcCodes (firstFrame (afterFrame (X s)))) [true, true] :=
    (polyPair (hXE.comp (polyFrameMap arcStep (fun _ => []) (0, false, none)))
      (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and
      (polyAllF hPos hnil hXL)
      (polyNotB (hXK.comp hE)))
      hArcCount)
      (polyAll2 (P := fun _ _ _ => true) htrue hnil hWS hXL))
      (polyAll2 hSchedChainStep hnil (polyPack hnil hWS)
        (polyAppend hWS (polyConst (delimit [])))))
      (polyAllF hSchedEntry (polyPack hXL hWP) hWS))
      (polyAll2 hEdgeEntry (polyPack hXL (polyPack hWP hWS)) hXE hWE))
      (polyAll2 hEdgeChainStep hXK (polyPack hnil hWE)
        (polyAppend hWE (polyConst (delimit []))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable StorageTimeSequencingInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) polyDecodable_nat)
  have hsched : PolyDecodable SchedEntry :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hedge : PolyDecodable EdgeEntry :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list hsched)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_list hedge))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (B : ℕ) :
    ∀ as : List α, (∀ a ∈ as, (bitEncode a).length ≤ B) →
      (bitEncode as).length ≤ as.length * (2 * B + 1)
  | [], _ => by simp only [List.length_nil, Nat.zero_mul]; rfl
  | a :: as, h => by
    have ha := h a (by simp)
    have ht := length_encode_list_le B as fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem size_mem_nat_list_le {Lw : List Bool} {L : List ℕ} (hL : bitDecode Lw = some L)
    {a : ℕ} (ha : a ∈ L) : a.size ≤ Lw.length + 1 := by
  have hsum := sum_le_of_decode (fun x : ℕ => x.size - 1) (fun p x hp => by
    have := size_decodeNat_le p
    rw [Option.some.inj hp] at this
    omega) hL
  have hle : a.size - 1 ≤ (L.map fun x : ℕ => x.size - 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem ha)
  omega

private theorem size_weight_le {Ew : List Bool} {E : List (ℕ × ℕ × ℕ)} (hE : bitDecode Ew = some E)
    {e : ℕ × ℕ × ℕ} (he : e ∈ E) : e.2.2.size ≤ Ew.length + 1 := by
  have hpart : ∀ q (a : ℕ × ℕ × ℕ), bitDecode q = some a → a.2.2.size - 1 ≤ q.length := by
    intro q ⟨a₁, a₂, a₃⟩ hq
    obtain ⟨p₁, r₁, rfl, -, hr₁⟩ := decoded_pair_parts hq
    obtain ⟨p₂, p₃, rfl, -, hp₃⟩ := decoded_pair_parts hr₁
    have := size_decodeNat_le p₃
    rw [Option.some.inj hp₃] at this
    simp only [List.length_append, length_delimit]
    omega
  have hsum := sum_le_of_decode (fun a : ℕ × ℕ × ℕ => a.2.2.size - 1) hpart hE
  have hle : e.2.2.size - 1 ≤ (E.map fun a : ℕ × ℕ × ℕ => a.2.2.size - 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem he)
  omega

private theorem edgesOfAux_mem {L perm : List ℕ} :
    ∀ {acc : ℕ} {es : List (ℕ × ℕ × ℕ)} {ec : EdgeEntry},
    ec ∈ edgesOfAux L perm acc es →
      ∃ e ∈ es, ec.1 = edgeTerm L perm e ∧ ec.2.1 = e.2.2 * edgeTerm L perm e ∧
        ec.2.2.1 ≤ acc + (es.map fun e => e.2.2 * edgeTerm L perm e).sum ∧
        ec.2.2.2 = doublingList (edgeTerm L perm e) (encodeNat e.2.2).length
  | _, [], _, h => by simp [edgesOfAux] at h
  | acc, e :: es, ec, h => by
    simp only [edgesOfAux, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨e, List.mem_cons_self, rfl, rfl, ?_, rfl⟩
      simp only [List.map_cons, List.sum_cons]
      omega
    · obtain ⟨e', he', h1, h2, h3, h4⟩ := edgesOfAux_mem h
      refine ⟨e', List.mem_cons_of_mem _ he', h1, h2, ?_, h4⟩
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem length_certificateOf_le {x : List Bool} {i : StorageTimeSequencingInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {perm : List ℕ}
    (hperm : perm.Perm (List.range i.1.length))
    (hprec : ∀ e ∈ i.2.1, perm.idxOf e.1 < perm.idxOf e.2.1)
    (hK : storageTime i perm ≤ i.2.2) :
    (bitEncode (certificateOf i perm)).length ≤ 100 * (x.length + 1) ^ 3 := by
  obtain ⟨L, E, K⟩ := i
  obtain ⟨-, hEbounds, -, -, -⟩ := hw
  obtain ⟨Lw, r₁, rfl, hL, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Ew, Kw, rfl, hE, hKdec⟩ := decoded_pair_parts hr₁
  dsimp only at hperm hprec hK
  set X := (delimit Lw ++ (delimit Ew ++ Kw)).length
  have hXeq : X = 2 * Lw.length + 1 + (2 * Ew.length + 1 + Kw.length) := by
    simp [X, List.length_append, length_delimit]
  have hLwX : Lw.length ≤ X := by omega
  have hEwX : Ew.length ≤ X := by omega
  have hKwX : Kw.length ≤ X := by omega
  have hnX : L.length ≤ X := (decoded_list_length_le hL).trans hLwX
  have hmX : E.length ≤ X := (decoded_list_length_le hE).trans hEwX
  have hKs : K.size ≤ X + 1 := by
    have := size_decodeNat_le Kw
    rw [Option.some.inj hKdec] at this
    omega
  have hplen : perm.length = L.length := by simpa using hperm.length_eq
  -- Every sum of task lengths over a subset of positions is below `2 ^ (2 * X + 1)`.
  have hLsum : ∀ S : Finset ℕ, S ⊆ Finset.range L.length →
      (∑ m ∈ S, L.getD (perm.getD m 0) 0).size ≤ 2 * X + 1 := by
    intro S hS
    have hlt : ∀ m ∈ S, L.getD (perm.getD m 0) 0 ≤ 2 ^ (X + 1) := by
      intro m hm
      have hmL : m < L.length := Finset.mem_range.mp (hS hm)
      have ht : perm.getD m 0 < L.length := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem (by omega)))
      rw [List.getD_eq_getElem _ _ ht]
      have hsz := (size_mem_nat_list_le hL (List.getElem_mem ht)).trans
        (by omega : Lw.length + 1 ≤ X + 1)
      exact (Nat.size_le.mp hsz).le
    have hcard : S.card ≤ X := (Finset.card_le_card hS).trans (by rw [Finset.card_range]; exact hnX)
    have hbound : ∑ m ∈ S, L.getD (perm.getD m 0) 0 < 2 ^ (2 * X + 1) := by
      calc ∑ m ∈ S, L.getD (perm.getD m 0) 0
          ≤ ∑ _m ∈ S, 2 ^ (X + 1) := Finset.sum_le_sum hlt
        _ = S.card * 2 ^ (X + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ X * 2 ^ (X + 1) := Nat.mul_le_mul_right _ hcard
        _ < 2 ^ X * 2 ^ (X + 1) :=
          Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
        _ = 2 ^ (2 * X + 1) := by rw [← pow_add]; congr 1; omega
    exact Nat.size_le.mpr hbound
  -- Bound `(bitEncode (schedOf L perm)).length`.
  have hsched_entry : ∀ s ∈ schedOf L perm, (bitEncode s).length ≤ 10 * X + 6 := by
    intro s hs
    simp only [schedOf, List.mem_map, List.mem_range] at hs
    obtain ⟨k, hk, rfl⟩ := hs
    have hks : k.size ≤ X := Nat.size_le.mpr ((lt_of_lt_of_le hk hnX).trans Nat.lt_two_pow_self)
    have hts : (perm.getD k 0).size ≤ X := by
      have ht : perm.getD k 0 < L.length := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem (by omega)))
      exact Nat.size_le.mpr ((lt_of_lt_of_le ht hnX).trans Nat.lt_two_pow_self)
    have hpre := hLsum (Finset.range k) (Finset.range_mono hk.le)
    have hpost := hLsum (Finset.range (k + 1)) (Finset.range_mono (by omega))
    change (delimit (bitEncode k) ++ (delimit (bitEncode (perm.getD k 0)) ++
      (delimit (bitEncode (∑ m ∈ Finset.range k, L.getD (perm.getD m 0) 0)) ++
        bitEncode (∑ m ∈ Finset.range (k + 1), L.getD (perm.getD m 0) 0)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hsched_len : (bitEncode (schedOf L perm)).length ≤ 20 * (X + 1) ^ 2 := by
    have h := length_encode_list_le (10 * X + 6) (schedOf L perm) hsched_entry
    have hl : (schedOf L perm).length ≤ X := by simp [schedOf, hnX]
    have hmul := Nat.mul_le_mul hl (le_refl (2 * (10 * X + 6) + 1))
    nlinarith
  -- Bound `(bitEncode ((List.range L.length).map perm.idxOf)).length`.
  have hpos_len : (bitEncode ((List.range L.length).map perm.idxOf)).length ≤ 3 * (X + 1) ^ 2 := by
    have h := bounded_nat_list_encode_length_le ((List.range L.length).map perm.idxOf) X
      (by simp [hnX]) (fun p hp => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
        have hmem : t ∈ perm := hperm.mem_iff.mpr ht
        have := List.idxOf_lt_length_of_mem hmem
        omega)
    nlinarith
  -- Bound `(bitEncode (edgesOfAux L perm 0 E)).length`.
  have hst_eq : (E.map fun e => e.2.2 * edgeTerm L perm e).sum = storageTime (L, E, K) perm := by
    unfold storageTime edgeTerm
    congr 1
    refine List.map_congr_left fun e he => ?_
    have hlt := hprec e he
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
  have hedge_entry : ∀ ec ∈ edgesOfAux L perm 0 E, (bitEncode ec).length ≤ 19 * (X + 1) ^ 2 := by
    intro ec hec
    obtain ⟨e, he, hS, hP, hacc, hT⟩ := edgesOfAux_mem hec
    have hlt := hprec e he
    have hp₂ : perm.idxOf e.2.1 < L.length := by
      have ht₂ : e.2.1 < L.length := (hEbounds e he).2
      have hmem : e.2.1 ∈ perm := hperm.mem_iff.mpr (List.mem_range.mpr ht₂)
      have := List.idxOf_lt_length_of_mem hmem
      omega
    have hSsub : Finset.Icc (perm.idxOf e.1) (perm.idxOf e.2.1) ⊆ Finset.range L.length := by
      intro k hk
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    have hSsz : (edgeTerm L perm e).size ≤ 2 * X + 1 := hLsum _ hSsub
    have hwsz : e.2.2.size ≤ X + 1 := (size_weight_le hE he).trans (by omega)
    have haccK : ec.2.2.1 ≤ K := by rw [Nat.zero_add, hst_eq] at hacc; exact hacc.trans hK
    have hPK : ec.2.1 ≤ K := by
      have hle : e.2.2 * edgeTerm L perm e ≤ (E.map fun e => e.2.2 * edgeTerm L perm e).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem he)
      rw [hP]
      exact hle.trans (hst_eq.symm ▸ hK)
    have hPsz : ec.2.1.size ≤ X + 1 := (Nat.size_le_size hPK).trans hKs
    have haccsz : ec.2.2.1.size ≤ X + 1 := (Nat.size_le_size haccK).trans hKs
    have hTlen : (bitEncode ec.2.2.2).length ≤ (X + 1) * (6 * X + 5) := by
      rw [hT]
      have hsz : ∀ a ∈ doublingList (edgeTerm L perm e) (encodeNat e.2.2).length,
          a.size ≤ 3 * X + 2 := by
        intro a ha
        have ha1 := le_doublingList _ _ a ha
        rw [BinaryNatEncoding.length_encodeNat] at ha1
        have h1 : 2 ^ e.2.2.size ≤ 2 ^ (X + 1) := Nat.pow_le_pow_right (by decide) hwsz
        have h2 : edgeTerm L perm e < 2 ^ (2 * X + 1) := Nat.size_le.mp hSsz
        have hlt2 : a < 2 ^ (3 * X + 2) := calc
          a ≤ 2 ^ e.2.2.size * edgeTerm L perm e := ha1
          _ ≤ 2 ^ (X + 1) * edgeTerm L perm e := Nat.mul_le_mul_right _ h1
          _ < 2 ^ (X + 1) * 2 ^ (2 * X + 1) :=
            Nat.mul_lt_mul_of_pos_left h2 (Nat.two_pow_pos _)
          _ = 2 ^ (3 * X + 2) := by rw [← pow_add]; congr 1; omega
        exact Nat.size_le.mpr hlt2
      have hlist := list_nat_encode_length_le _ (3 * X + 2) hsz
      rw [length_doublingList] at hlist
      rw [BinaryNatEncoding.length_encodeNat] at hlist ⊢
      have hcoef : 2 * (3 * X + 2) + 1 = 6 * X + 5 := by omega
      rw [hcoef] at hlist
      exact hlist.trans (Nat.mul_le_mul_right _ hwsz)
    obtain ⟨S, P, acc, T⟩ := ec
    change (delimit (bitEncode S) ++ (delimit (bitEncode P) ++
      (delimit (bitEncode acc) ++ bitEncode T))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    dsimp only at hS hSsz hPsz haccsz hTlen
    rw [hS]
    nlinarith
  have hedges_len : (bitEncode (edgesOfAux L perm 0 E)).length ≤ 39 * (X + 1) ^ 3 := by
    have h := length_encode_list_le (19 * (X + 1) ^ 2) (edgesOfAux L perm 0 E) hedge_entry
    rw [length_edgesOfAux] at h
    have hmul := Nat.mul_le_mul hmX (le_refl (2 * (19 * (X + 1) ^ 2) + 1))
    nlinarith
  change (delimit (bitEncode (schedOf L perm)) ++
    (delimit (bitEncode ((List.range L.length).map perm.idxOf)) ++
      bitEncode (edgesOfAux L perm 0 E))).length ≤ 100 * (X + 1) ^ 3
  simp only [List.length_append, length_delimit]
  nlinarith

/-! ### Membership -/

/-- **STORAGE-TIME SEQUENCING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem storageTimeSequencing_mem_NP :
    storageTimeSequencingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := StorageTimeSequencingInstance) x with
  | none =>
    simp [storageTimeSequencingDec, hx, verify]
  | some i =>
    simp only [storageTimeSequencingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, perm, hperm, hprec, hK⟩
      refine ⟨bitEncode (certificateOf i perm), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw hperm hprec hK
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hperm hprec hK
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing
