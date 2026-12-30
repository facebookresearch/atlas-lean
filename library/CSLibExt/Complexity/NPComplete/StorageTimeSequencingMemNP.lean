/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StorageTimeSequencingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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
* `checkPoly`: the decoded tests compare each schedule, doubling and cost entry with its
  successor, and compare the arc list with its duplicate-free version. On a valid doubling
  chain the masked sum is the binary product, so the last multiplication test can use that
  product directly.
* `storageTimeSequencing_mem_NP`: STORAGE-TIME SEQUENCING belongs to NP.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing

open MetaMathlibExt BitstringEncoding Computability DecodedInputTests
open Cslib.Complexity.Karp.SSVerify (pick)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat_eq_encode_decode)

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

/-! ### Polynomial time on decoded instances -/

-- A raw polynomial-time Boolean test can be run on a decoded field by first
-- canonicalizing its encoding. Other fields need not be canonical.
private theorem checkField {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    [Decodable β] {f : α → β} {p : β → Bool} (hf : Reads f) (hp : PolyRaw p) :
    Checks (fun x => p (f x) = true) := by
  obtain ⟨_, hF, h⟩ := hf
  exact ⟨_, hF.comp (polyDecodeThen hp.isPolyTime false), fun hx => by simp [h hx]⟩

private theorem polyArcs : PolyRaw (fun E : List (ℕ × ℕ × ℕ) =>
    decide (E.map fun e => (e.1, e.2.1)).Nodup) := by
  have h : PolyRaw (fun E : List (ℕ × ℕ × ℕ) => E.map fun e => (e.1, e.2.1)) := by fun_prop
  exact (h.dedup_comp.decide_eq h).congr fun E => by simp [List.dedup_eq_self]

private theorem schedTail_eq : ∀ l : List SchedEntry,
    schedTailOk l = ((l.zip (l.drop 1)).all fun p => schedStepOk p.1 p.2)
  | [] | [_] => rfl
  | a :: b :: l => by rw [schedTailOk, schedTail_eq (b :: l)]; rfl

private theorem polySched : PolyRaw schedChainOk := by
  have hz : PolyRaw (fun l : List SchedEntry => l.zip (l.drop 1)) :=
    (PolyRaw.id.pair (PolyRaw.id.drop_comp (.const 1))).comp PolyRaw.zip
  have he (l : List SchedEntry) : schedChainOk l =
      (decide ((l.headD (0, 0, 0, 0)).1 = 0) && decide ((l.headD (0, 0, 0, 0)).2.2.1 = 0) &&
        schedTailOk l) := by cases l <;> rfl
  change PolyRaw (fun l => schedChainOk l)
  simp only [he, schedTail_eq, schedStepOk]
  fun_prop

private theorem doubleTail_eq : ∀ l : List ℕ,
    doubleTailOk l = ((l.zip (l.drop 1)).all fun p => decide (p.1 + p.1 = p.2))
  | [] | [_] => rfl
  | a :: b :: l => by rw [doubleTailOk, doubleTail_eq (b :: l)]; rfl

-- The final equality only matters once the length, initial value and doublings agree.
private theorem mulOk_eq (w S P : ℕ) (T : List ℕ) : mulOk w S P T =
    (decide (T.length = (encodeNat w).length) && T.all (fun x => decide (0 < x)) &&
      (T.isEmpty || (decide (T.headD 0 = S) && doubleTailOk T)) && decide (P = w * S)) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨(Bool.and_eq_true _ _ |>.mp h).1, mulOk_sound h⟩
  · rintro ⟨h, rfl⟩
    refine (Bool.and_eq_true _ _).mpr ⟨h, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨⟨hlen, -⟩, hh⟩ := h
    have hd : doubleTailOk T = true := hh.elim (fun he => by rw [he]; rfl) And.right
    have hs := sum_pick_doubling (encodeNat w) T S hlen (hh.imp_right And.left) hd
    simpa [MetaMathlibExt.TM2Recursive.bitsVal_encodeNat] using hs

private theorem polyMulOk {α : Type} [BitstringEncoding α] {w S P : α → ℕ} {T : α → List ℕ}
    (hw : PolyRaw w) (hS : PolyRaw S) (hP : PolyRaw P) (ht : PolyRaw T) :
    PolyRaw (fun x => mulOk (w x) (S x) (P x) (T x)) := by
  have hb := hw.comp BinaryNatGcd.polyRaw_bits
  have hz := (ht.pair (ht.drop_comp (.const 1))).comp PolyRaw.zip
  simp only [mulOk_eq, doubleTail_eq]
  fun_prop

attribute [local fun_prop] polyMulOk BinaryNatGcd.le2

private theorem polyEdgeEntries : PolyRaw (fun z : StorageTimeSequencingInstance × Certificate =>
    (z.1.2.1.zip z.2.2.2).all fun p => edgeEntryOk z.1.1 z.2.2.1 z.2.1 p.1 p.2) := by
  have hz : PolyRaw (fun z : StorageTimeSequencingInstance × Certificate =>
      z.1.2.1.zip z.2.2.2) :=
    (PolyRaw.fst.snd_comp.fst_comp.pair PolyRaw.snd.snd_comp.snd_comp).comp PolyRaw.zip
  unfold edgeEntryOk
  fun_prop

private theorem edgeSumTail_eq (K : ℕ) : ∀ l : List EdgeEntry, edgeSumTailOk K l =
    (((l.zip (l.drop 1)).all fun p => decide (p.1.2.2.1 + p.2.2.1 = p.2.2.2.1)) &&
      decide ((l.getD (l.length - 1) (0, 0, 0, [])).2.2.1 ≤ K))
  | [] => by simp [edgeSumTailOk]
  | [_] => by simp [edgeSumTailOk]
  | a :: b :: l => by
    rw [edgeSumTailOk, edgeSumTail_eq K (b :: l)]
    simp [Bool.and_assoc]

private theorem polyEdgeChain : PolyRaw (fun p : ℕ × List EdgeEntry =>
    edgesChainOk p.1 p.2) := by
  have hz : PolyRaw (fun p : ℕ × List EdgeEntry => p.2.zip (p.2.drop 1)) :=
    (PolyRaw.snd.pair (PolyRaw.snd.drop_comp (.const 1))).comp PolyRaw.zip
  have he (K : ℕ) (l : List EdgeEntry) : edgesChainOk K l =
      (decide ((l.headD (0, 0, 0, [])).2.2.1 = (l.headD (0, 0, 0, [])).2.1) &&
        edgeSumTailOk K l) := by cases l <;> rfl
  simp only [he, edgeSumTail_eq]
  fun_prop

private theorem checkPoly : Checks (fun z : StorageTimeSequencingInstance × Certificate =>
    check z.1 z.2 = true) := by
  have h : Reads (fun z : StorageTimeSequencingInstance × Certificate => z) := Reads.self
  have hi := h.fst
  have hc := h.snd
  simp only [check, Bool.and_eq_true, and_assoc]
  apply Checks.and
  · simp only [List.all_eq_true, decide_eq_true_eq]
    exact Checks.all hi.fst (Checks.lt (Reads.const 0) Reads.self.snd)
  apply Checks.and
  · simp only [decide_eq_true_eq]
    exact Checks.lt (Reads.const 0) hi.snd.snd
  apply Checks.and (checkField hi.snd.fst polyArcs)
  apply Checks.and
  · simp only [decide_eq_true_eq]
    exact Checks.lengthEq hc.fst (Decoded.Readable.len hi.fst)
  apply Checks.and (checkField hc.fst polySched)
  apply Checks.and
  · simp only [List.all_eq_true, schedEntryOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    apply Checks.all hc.fst
    have hs : Reads (fun z : (StorageTimeSequencingInstance × Certificate) × SchedEntry => z.2) :=
      Reads.self.snd
    have hl := hi.fst.lift (γ := SchedEntry)
    have hp := hc.snd.fst.lift (γ := SchedEntry)
    apply Checks.and (Checks.lt hs.snd.fst (Decoded.Readable.len hl))
    apply Checks.and (Checks.lt hs.snd.fst (Decoded.Readable.len hp))
    exact (Checks.eq (Decoded.Readable.add hs.snd.snd.fst (Decoded.Readable.get hl hs.snd.fst 0))
      hs.snd.snd.snd).and (Checks.eq (Decoded.Readable.get hp hs.snd.fst 0) hs.fst)
  apply Checks.and
  · simp only [decide_eq_true_eq]
    exact Checks.lengthEq hi.snd.fst (Decoded.Readable.len hc.snd.snd)
  exact (checkField h polyEdgeEntries).and (checkField (hi.snd.snd.pair hc.snd.snd) polyEdgeChain)

/-! ### The certificate is short -/

private theorem size_mem_nat_list_le {Lw : List Bool} {L : List ℕ} (hL : bitDecode Lw = some L)
    {a : ℕ} (ha : a ∈ L) : a.size ≤ Lw.length + 1 := by
  have hsum := sum_le_of_decode (fun x : ℕ => x.size - 1) (fun p x hp => by
    have := length_normalizeNat_le p
    rw [normalizeNat_eq_encode_decode, Option.some.inj hp,
      BinaryNatEncoding.length_encodeNat] at this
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
    have := length_normalizeNat_le p₃
    rw [normalizeNat_eq_encode_decode, Option.some.inj hp₃,
      BinaryNatEncoding.length_encodeNat] at this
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
    have := length_normalizeNat_le Kw
    rw [normalizeNat_eq_encode_decode, Option.some.inj hKdec,
      BinaryNatEncoding.length_encodeNat] at this
    exact this.trans (Nat.add_le_add_right hKwX 1)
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
    have h := length_bitEncode_list_le hsched_entry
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
    have h := length_bitEncode_list_le hedge_entry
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
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have ht := polyDecodable_prod hn (polyDecodable_prod hn hn)
  have hi : PolyDecodable StorageTimeSequencingInstance :=
    polyDecodable_prod hl (polyDecodable_prod (polyDecodable_list ht) hn)
  have hs : PolyDecodable SchedEntry := polyDecodable_prod hn ht
  have he : PolyDecodable EdgeEntry :=
    polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hl))
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list hs) (polyDecodable_prod hl (polyDecodable_list he))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ StorageTimeSequencingFeasible i)
    (check := fun i c => check i c = true) hi hc (Polynomial.C 100 * (Polynomial.X + 1) ^ 3)
    (fun x => ?_) checkPoly (fun _ _ h => check_sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := StorageTimeSequencingInstance) x <;>
      simp [storageTimeSequencingDec, hx]
  · obtain ⟨hw, perm, hperm, hprec, hK⟩ := h
    exact ⟨certificateOf i perm, check_complete hw hperm hprec hK,
      by simpa using length_certificateOf_le hx hw hperm hprec hK⟩

end MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing
