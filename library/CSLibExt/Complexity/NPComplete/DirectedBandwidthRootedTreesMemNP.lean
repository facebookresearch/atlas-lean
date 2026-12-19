/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedBandwidthRootedTreesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith

/-!
# DIRECTED BANDWIDTH for rooted directed trees with out-degree at most 2 belongs to NP

For a well-formed rooted tree instance `(n, A, K)`, the underlying simple graph is a tree on
`Fin n` whose edges correspond bijectively to the arcs of `A`, so `n = |A| + 1` is bounded by the
input length plus one. A certificate is a pair `(nums, pos)` of lists of `n` natural numbers:
`nums` enumerates `0, ..., n - 1` in order, verified by checking `nums.length = n` and the
lockstep successor relation `nums[j] + 1 = (nums.tail ++ [n])[j]`; and `pos` lists the position
`pos[v] ∈ {0, ..., n - 1}` of each vertex `v` in a numbering of bandwidth at most `K`.

The verifier checks:

* `0 < K ≤ n` and `|A| + 1 = n`;
* `nums = [0, ..., n - 1]` and `pos` is a permutation of `nums`;
* every arc `(u, v) ∈ A` has endpoints below `n` with `pos[u] < pos[v]` and `pos[v] ≤ pos[u] + K`,
  which gives acyclicity, no self-loops, no opposite arcs, and feasibility via the inverse
  permutation;
* every vertex `v < n` either has `pos[v] = 0` (the unique root) or appears as the target of some
  arc of `A`, which together with `|A| = n - 1` forces `A.map Prod.snd` to be duplicate-free
  (hence `A.Nodup`, in-degree at most 1, and connectedness from the root by strong induction on
  `pos[v]`);
* no three arcs with the same source have pairwise distinct targets (out-degree at most 2).

The check operates on raw bit strings (canonical or noncanonical) using the polynomial-time frame
loops and binary addition of `Cslib.Complexity.PolynomialEncoding`.

Source:
* Problem and NP-completeness: M. R. Garey and D. S. Johnson, *Computers and Intractability: A
  Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT41] DIRECTED
  BANDWIDTH, p. 200 (not read; unverified); M. R. Garey, R. L. Graham, D. S. Johnson, and
  D. E. Knuth, "Complexity results for bandwidth minimization", SIAM Journal on Applied
  Mathematics 34 (1978), 477-495, doi:10.1137/0134037, Section 9 (not read; unverified).
* NP-membership verifier and proof: derived here (`edges_card` adapts the `Set.ncard_congr`
  edge-set bijection pattern of `IsomorphicSpanningTreeFullBinaryMemNP.lean` to
  `Digraph.toSimpleGraphInclusive`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedBandwidthRootedTrees

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.DirectedBandwidth (DirectedBandwidthInstance)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

private abbrev Certificate := List ℕ × List ℕ

/-! ### Decoded verifier check -/

private def arcOk (n K : ℕ) (pos : List ℕ) (a : ℕ × ℕ) : Bool :=
  decide (a.1 < n) && decide (a.2 < n) &&
    decide (pos.getD a.1 0 < pos.getD a.2 0) &&
    !decide (pos.getD a.1 0 + K < pos.getD a.2 0)

private def outDegLeTwo (A : List (ℕ × ℕ)) : Bool :=
  A.all fun a => A.all fun b => A.all fun c =>
    !decide (a.1 = b.1) || !decide (a.1 = c.1) ||
      decide (a.2 = b.2) || decide (a.2 = c.2) || decide (b.2 = c.2)

private def check (i : DirectedBandwidthInstance) (c : Certificate) : Bool :=
  let (n, A, K) := i
  let (nums, pos) := c
  decide (0 < K) && !decide (n < K) &&
    decide (nums.length = n) &&
    (decide (nums.length = (nums.tail ++ [n]).length) &&
      (nums.zip (nums.tail ++ [n])).all fun p => decide (p.1 + 1 = p.2)) &&
    decide (pos.length = n) &&
    nums.all (fun j => pos.any fun v => decide (v = j)) &&
    decide (A.length + 1 = n) &&
    A.all (arcOk n K pos) &&
    nums.all (fun v => decide (pos.getD v 0 = 0) || A.any fun a => decide (a.2 = v)) &&
    outDegLeTwo A

/-! ### Soundness and completeness -/

private theorem succ_chain_sum {k : ℕ} : ∀ {l : List ℕ}, l ≠ [] →
    (∀ p ∈ l.zip (l.tail ++ [k]), p.1 + 1 = p.2) →
    ∀ j (hj : j < l.length), l[j] + (l.length - j) = k
  | [], h, _, _, _ => absurd rfl h
  | [a], _, hall, j, hj => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simpa using hall (a, k) (by simp)
  | a :: b :: t, _, hall, j, hj => by
    have hab : a + 1 = b := hall (a, b) (by simp)
    have hrest : ∀ p ∈ (b :: t).zip ((b :: t).tail ++ [k]), p.1 + 1 = p.2 := fun p hp => by
      simp only [List.tail_cons] at hp
      exact hall p (by simp [hp])
    have ih := succ_chain_sum (l := b :: t) (by simp) hrest
    cases j with
    | zero =>
      have h0 := ih 0 (by simp)
      simp only [List.getElem_cons_zero, List.length_cons, Nat.sub_zero] at h0 ⊢
      omega
    | succ j =>
      have hj' : j < (b :: t).length := by simpa using hj
      have h' := ih j hj'
      simp only [List.getElem_cons_succ, List.length_cons, Nat.succ_sub_succ] at h' ⊢
      exact h'

private theorem eq_range_of_succ_chain {n : ℕ} {l : List ℕ} (hn : 0 < n) (hl : l.length = n)
    (hall : ∀ p ∈ l.zip (l.tail ++ [n]), p.1 + 1 = p.2) :
    l = List.range n := by
  have hne : l ≠ [] := fun h => by simp [h] at hl; omega
  refine List.ext_getElem (by simp [hl]) fun j hj _ => ?_
  have hs := succ_chain_sum hne hall j hj
  simp only [List.getElem_range]
  omega

private theorem edges_card {i : DirectedBandwidthInstance} (hnd : i.2.1.Nodup)
    (hb : ∀ a ∈ i.2.1, a.1 < i.1 ∧ a.2 < i.1 ∧ a.1 ≠ a.2)
    (hasym : ∀ a ∈ i.2.1, (a.2, a.1) ∉ i.2.1) :
    Nat.card (Graph i).toSimpleGraphInclusive.edgeSet = i.2.1.length := by
  classical
  obtain ⟨n, A, K⟩ := i
  dsimp only at hnd hb hasym ⊢
  have hbf (a : ℕ × ℕ) (ha : a ∈ A.toFinset) := hb a (List.mem_toFinset.mp ha)
  rw [Nat.card_coe_set_eq, ← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun a ha =>
    s((⟨a.1, (hbf a ha).1⟩ : Fin n), (⟨a.2, (hbf a ha).2.1⟩ : Fin n))) ?_ ?_ ?_
  · intro a ha
    rw [SimpleGraph.mem_edgeSet]
    exact ⟨fun h => (hbf a ha).2.2 (congrArg Fin.val h), Or.inl (List.mem_toFinset.mp ha)⟩
  · intro a b ha hb' h
    simp only [Sym2.eq_iff, Fin.mk.injEq] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · exact False.elim (hasym a (List.mem_toFinset.mp ha)
        (by rw [h₁, h₂]; exact List.mem_toFinset.mp hb'))
  · rintro ⟨u, v⟩ h
    rw [SimpleGraph.mem_edgeSet] at h
    rcases h.2 with h | h
    · exact ⟨(u.val, v.val), List.mem_toFinset.mpr h, rfl⟩
    · exact ⟨(v.val, u.val), List.mem_toFinset.mpr h, Sym2.eq_swap⟩

private theorem check_sound {i : DirectedBandwidthInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ DirectedBandwidth.DirectedBandwidthFeasible i := by
  classical
  obtain ⟨n, A, K⟩ := i
  obtain ⟨nums, pos⟩ := c
  simp only [check, outDegLeTwo, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hKpos, hKn⟩, hnumslen⟩, ⟨-, hchain⟩⟩, hposlen⟩, hsurj⟩, hAlen⟩,
    harcs⟩, hcover⟩, hout⟩ := h
  have hn : 0 < n := lt_of_lt_of_le hKpos hKn
  have hnums : nums = List.range n := eq_range_of_succ_chain hn hnumslen hchain
  subst hnums
  have hposPerm : pos.Perm (List.range n) := by
    refine ((List.subperm_of_subset List.nodup_range fun j hj => ?_).perm_of_length_le
      (by simp [hposlen])).symm
    obtain ⟨v, hv, rfl⟩ := hsurj j hj
    exact hv
  have hposNodup : pos.Nodup := hposPerm.nodup_iff.mpr List.nodup_range
  have hposLt : ∀ v (hv : v < n), pos[v]'(hposlen.symm ▸ hv) < n := fun v hv =>
    List.mem_range.mp (hposPerm.subset (List.getElem_mem (hposlen.symm ▸ hv)))
  have hposGetD : ∀ v (hv : v < n), pos.getD v 0 = pos[v]'(hposlen.symm ▸ hv) := fun v hv =>
    List.getD_eq_getElem pos 0 (hposlen.symm ▸ hv)
  have harcSpec : ∀ a ∈ A, a.1 < n ∧ a.2 < n ∧ pos.getD a.1 0 < pos.getD a.2 0 ∧
      pos.getD a.2 0 - pos.getD a.1 0 ≤ K := by
    intro a ha
    have ha' := harcs a ha
    simp only [arcOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt] at ha'
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := ha'
    exact ⟨h₁, h₂, h₃, by omega⟩
  have hrange : ∀ a ∈ A, a.1 < n ∧ a.2 < n ∧ a.1 ≠ a.2 := by
    intro a ha
    obtain ⟨h₁, h₂, h₃, -⟩ := harcSpec a ha
    exact ⟨h₁, h₂, fun heq => lt_irrefl _ (heq ▸ h₃)⟩
  have hasym : ∀ a ∈ A, (a.2, a.1) ∉ A := by
    intro a ha hrev
    have h₁ := (harcSpec a ha).2.2.1
    have h₂ := (harcSpec (a.2, a.1) hrev).2.2.1
    exact lt_irrefl _ (h₁.trans h₂)
  have htrans : ∀ u v, Relation.TransGen (fun x y => (x, y) ∈ A) u v →
      pos.getD u 0 < pos.getD v 0 := by
    intro u v ht
    induction ht with
    | single hab => exact (harcSpec _ hab).2.2.1
    | tail _ hbc ih => exact ih.trans (harcSpec _ hbc).2.2.1
  have hacyc : ∀ v, ¬ Relation.TransGen (fun u w => (u, w) ∈ A) v v :=
    fun v hv => lt_irrefl _ (htrans v v hv)
  let f : Fin n → Fin n := fun v => ⟨pos[v.val]'(hposlen.symm ▸ v.isLt), hposLt v.val v.isLt⟩
  have hfinj : Function.Injective f := by
    intro u v huv
    apply Fin.ext
    exact (hposNodup.getElem_inj_iff).mp (congrArg Fin.val huv)
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  let r : Fin n := e.symm ⟨0, hn⟩
  have hzero_eq : ∀ v : Fin n, pos.getD v.val 0 = 0 → v = r := by
    intro v hv
    apply e.injective
    apply Fin.ext
    rw [show (e v).val = pos.getD v.val 0 from (hposGetD v.val v.isLt).symm,
      show (e r).val = 0 from congrArg Fin.val (e.apply_symm_apply ⟨0, hn⟩)]
    exact hv
  have hSndNodup : (A.map Prod.snd).Nodup := by
    let T := (List.range n).erase r.val
    have hTnd : T.Nodup := List.nodup_range.erase r.val
    have hTlen : T.length = A.length := by
      rw [List.length_erase_of_mem (List.mem_range.mpr r.isLt), List.length_range]
      omega
    have hTsub : ∀ v ∈ T, v ∈ A.map Prod.snd := by
      intro v hv
      obtain ⟨hvr, hvmem⟩ := (List.Nodup.mem_erase_iff List.nodup_range).mp hv
      have hvn : v < n := List.mem_range.mp hvmem
      rcases Bool.or_eq_true_iff.mp (hcover v hvmem) with h0 | h1
      · exact absurd (congrArg Fin.val (hzero_eq ⟨v, hvn⟩ (of_decide_eq_true h0))) hvr
      · obtain ⟨a, ha, hav⟩ := List.any_eq_true.mp h1
        exact List.mem_map.mpr ⟨a, ha, of_decide_eq_true hav⟩
    have hTperm : T.Perm (A.map Prod.snd) :=
      (List.subperm_of_subset hTnd hTsub).perm_of_length_le (by simp [hTlen])
    exact hTperm.nodup_iff.mp hTnd
  have hANodup : A.Nodup := List.Nodup.of_map Prod.snd hSndNodup
  have htree : (Graph (n, A, K)).toSimpleGraphInclusive.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_fin]
    refine ⟨?_, ?_⟩
    · have : Nonempty (Fin n) := ⟨r⟩
      have hreach : ∀ k (v : Fin n), pos.getD v.val 0 = k →
          (Graph (n, A, K)).toSimpleGraphInclusive.Reachable r v := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro v hv
          by_cases hk : k = 0
          · rw [hzero_eq v (hv.trans hk)]
          · rcases Bool.or_eq_true_iff.mp (hcover v.val (List.mem_range.mpr v.isLt)) with h0 | h1
            · exact absurd (hv.symm.trans (of_decide_eq_true h0)) hk
            · obtain ⟨a, ha, hav⟩ := List.any_eq_true.mp h1
              have hav' : a.2 = v.val := of_decide_eq_true hav
              have ha1 : a.1 < n := (hrange a ha).1
              let u : Fin n := ⟨a.1, ha1⟩
              have hlt : pos.getD u.val 0 < k := by
                have := (harcSpec a ha).2.2.1
                rwa [hav', hv] at this
              have hru := ih (pos.getD u.val 0) hlt u rfl
              have hadj : (Graph (n, A, K)).toSimpleGraphInclusive.Adj u v := by
                refine ⟨fun huv => (hrange a ha).2.2 (by rw [hav']; exact congrArg Fin.val huv),
                  Or.inl ?_⟩
                change (u.val, v.val) ∈ A
                rwa [← hav']
              exact hru.trans hadj.reachable
      exact SimpleGraph.Connected.mk fun u v =>
        (hreach _ u rfl).symm.trans (hreach _ v rfl)
    · rw [edges_card hANodup hrange hasym, hAlen]
  have hdeg : ∀ v, ((Finset.range n).filter fun u => (u, v) ∈ A).card ≤ 1 ∧
      ((Finset.range n).filter fun w => (v, w) ∈ A).card ≤ 2 := by
    intro v
    constructor
    · refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
      have h₁ : (u₁, v) ∈ A := (Finset.mem_filter.mp hu₁).2
      have h₂ : (u₂, v) ∈ A := (Finset.mem_filter.mp hu₂).2
      obtain ⟨j₁, hj₁, he₁⟩ := List.mem_iff_getElem.mp h₁
      obtain ⟨j₂, hj₂, he₂⟩ := List.mem_iff_getElem.mp h₂
      have hsnd : (A.map Prod.snd)[j₁]'(by simpa using hj₁) =
          (A.map Prod.snd)[j₂]'(by simpa using hj₂) := by
        simp [he₁, he₂]
      have hj : j₁ = j₂ := (hSndNodup.getElem_inj_iff).mp hsnd
      subst hj
      exact congrArg Prod.fst (he₁.symm.trans he₂)
    · by_contra hgt
      rw [not_le] at hgt
      obtain ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
      have ha : (v, w₁) ∈ A := (Finset.mem_filter.mp hw₁).2
      have hb : (v, w₂) ∈ A := (Finset.mem_filter.mp hw₂).2
      have hc : (v, w₃) ∈ A := (Finset.mem_filter.mp hw₃).2
      have h3 := hout (v, w₁) ha (v, w₂) hb (v, w₃) hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at h3
      rcases h3 with (((h | h) | h) | h) | h <;> contradiction
  let perm : List ℕ := List.ofFn fun j : Fin n => (e.symm j).val
  have hpermNodup : perm.Nodup :=
    List.nodup_ofFn.mpr fun j₁ j₂ hj => e.symm.injective (Fin.ext hj)
  have hpermPerm : perm.Perm (List.range n) := by
    refine (List.subperm_of_subset hpermNodup fun v hv => ?_).perm_of_length_le (by simp [perm])
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact List.mem_range.mpr (e.symm j).isLt
  have hidx : ∀ v (hv : v < n), perm.idxOf v = pos.getD v 0 := by
    intro v hv
    have hpv : pos[v]'(hposlen.symm ▸ hv) < perm.length := by
      simpa [perm] using hposLt v hv
    have hget : perm[pos[v]'(hposlen.symm ▸ hv)]'hpv = v := by
      simp only [perm, List.getElem_ofFn]
      have : (⟨pos[v]'(hposlen.symm ▸ hv), hposLt v hv⟩ : Fin n) = e ⟨v, hv⟩ := rfl
      rw [this, e.symm_apply_apply]
    rw [hposGetD v hv]
    exact (congrArg (fun x => perm.idxOf x) hget.symm).trans (hpermNodup.idxOf_getElem _ hpv)
  refine ⟨⟨⟨⟨hANodup, hrange⟩, hacyc, hKpos, hKn⟩, htree, hdeg⟩, perm, hpermPerm, fun a ha => ?_⟩
  obtain ⟨ha1, ha2, hlt, hsub⟩ := harcSpec a ha
  rw [hidx a.1 ha1, hidx a.2 ha2]
  exact ⟨hlt, hsub⟩

private theorem check_complete {i : DirectedBandwidthInstance} (hw : WellFormed i)
    (hf : DirectedBandwidth.DirectedBandwidthFeasible i) :
    ∃ c : Certificate, check i c = true ∧
      c.1.length = i.1 ∧ c.2.length = i.1 ∧
      (∀ v ∈ c.1, v < i.1) ∧ (∀ v ∈ c.2, v < i.1) ∧ i.1 = i.2.1.length + 1 := by
  classical
  obtain ⟨n, A, K⟩ := i
  obtain ⟨⟨⟨hANodup, hrange⟩, hacyc, hKpos, hKn⟩, htree, hdeg⟩ := hw
  obtain ⟨perm, hperm, hbw⟩ := hf
  dsimp only at hANodup hrange hacyc hKpos hKn htree hdeg hperm hbw ⊢
  have hn : 0 < n := lt_of_lt_of_le hKpos hKn
  have hpermLen : perm.length = n := hperm.length_eq.trans List.length_range
  have hpermNodup : perm.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hasym : ∀ a ∈ A, (a.2, a.1) ∉ A := fun a ha hrev =>
    hacyc a.1 (Relation.TransGen.tail (Relation.TransGen.single ha) hrev)
  have hAlen : A.length + 1 = n := by
    have ht := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    rw [Nat.card_fin, edges_card hANodup hrange hasym] at ht
    exact ht
  let pos : List ℕ := List.ofFn fun v : Fin n => perm.idxOf v.val
  have hposLen : pos.length = n := List.length_ofFn
  have hposGetD : ∀ v (hv : v < n), pos.getD v 0 = perm.idxOf v := by
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simp [pos, hv])]
    simp [pos]
  have hposLt : ∀ v ∈ pos, v < n := by
    intro v hv
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hv
    have hlt := List.idxOf_lt_length_of_mem (hperm.mem_iff.mpr (List.mem_range.mpr u.isLt))
    omega
  have hsurj : ∀ j ∈ List.range n, ∃ v ∈ pos, v = j := by
    intro j hj
    have hjn : j < n := List.mem_range.mp hj
    have hjp : j < perm.length := hpermLen.symm ▸ hjn
    have hvn : perm[j]'hjp < n := List.mem_range.mp (hperm.subset (List.getElem_mem hjp))
    refine ⟨perm.idxOf (perm[j]'hjp), ?_, hpermNodup.idxOf_getElem j hjp⟩
    exact List.mem_ofFn.mpr ⟨⟨perm[j]'hjp, hvn⟩, rfl⟩
  let r : ℕ := perm[0]'(hpermLen.symm ▸ hn)
  have hrlt : r < n := List.mem_range.mp (hperm.subset (List.getElem_mem _))
  have hridx : perm.idxOf r = 0 := hpermNodup.idxOf_getElem 0 _
  have hSndNodup : (A.map Prod.snd).Nodup := by
    refine (List.nodup_map_iff_inj_on hANodup).mpr fun a ha b hb hab => ?_
    have hcard := (hdeg a.2).1
    have h1 : a.1 ∈ (Finset.range n).filter fun u => (u, a.2) ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrange a ha).1, ha⟩
    have h2 : b.1 ∈ (Finset.range n).filter fun u => (u, a.2) ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrange b hb).1, hab ▸ hb⟩
    exact Prod.ext (Finset.card_le_one.mp hcard _ h1 _ h2) hab
  have hSndSub : ∀ v ∈ A.map Prod.snd, v ∈ (List.range n).erase r := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    refine (List.Nodup.mem_erase_iff List.nodup_range).mpr ⟨?_,
      List.mem_range.mpr (hrange a ha).2.1⟩
    intro heq
    have hlt := (hbw a ha).1
    rw [heq, hridx] at hlt
    exact Nat.not_lt_zero _ hlt
  have hSndPerm : (A.map Prod.snd).Perm ((List.range n).erase r) := by
    refine (List.subperm_of_subset hSndNodup hSndSub).perm_of_length_le ?_
    rw [List.length_erase_of_mem (List.mem_range.mpr hrlt), List.length_range, List.length_map]
    omega
  refine ⟨(List.range n, pos), ?_, List.length_range, hposLen,
    fun _ h => List.mem_range.mp h, hposLt, hAlen.symm⟩
  simp only [check, outDegLeTwo, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true, List.length_range]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hKpos, hKn⟩, trivial⟩, ⟨?_, ?_⟩⟩, hposLen⟩, hsurj⟩, hAlen⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [Nat.sub_add_cancel hn]
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hjn : j < n := by
      rw [List.length_zip, List.length_range] at hj
      exact lt_of_lt_of_le hj (Nat.min_le_left _ _)
    simp only [List.getElem_zip, List.getElem_range]
    have htail : (List.range n).tail = (List.range (n - 1)).map (· + 1) := by
      cases n with
      | zero => omega
      | succ m => simp [List.range_succ_eq_map]
    by_cases hj' : j < n - 1
    · rw [List.getElem_append_left (by simp [htail, hj'])]
      simp [htail]
    · have hjeq : j = n - 1 := by omega
      rw [List.getElem_append_right (by simp [htail, hjeq])]
      simp only [htail, List.length_map, List.length_range, hjeq, Nat.sub_self,
        List.getElem_cons_zero]
      omega
  · intro a ha
    obtain ⟨ha1, ha2, -⟩ := hrange a ha
    obtain ⟨hlt, hsub⟩ := hbw a ha
    simp only [arcOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt, hposGetD a.1 ha1, hposGetD a.2 ha2]
    exact ⟨⟨⟨ha1, ha2⟩, hlt⟩, by omega⟩
  · intro v hv
    have hvn : v < n := List.mem_range.mp hv
    rw [Bool.or_eq_true_iff, decide_eq_true_eq, List.any_eq_true, hposGetD v hvn]
    by_cases hvr : v = r
    · exact Or.inl (hvr ▸ hridx)
    · have hmem : v ∈ A.map Prod.snd :=
        hSndPerm.mem_iff.mpr ((List.Nodup.mem_erase_iff List.nodup_range).mpr ⟨hvr, hv⟩)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
      exact Or.inr ⟨a, ha, decide_eq_true rfl⟩
  · intro a ha b hb c hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    by_contra h
    push Not at h
    obtain ⟨⟨⟨⟨hab1, hac1⟩, hab2⟩, hac2⟩, hbc2⟩ := h
    have hlt : 2 < ((Finset.range n).filter fun w => (a.1, w) ∈ A).card := by
      refine Finset.two_lt_card.mpr ⟨a.2, ?_, b.2, ?_, c.2, ?_, hab2, hac2, hbc2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrange a ha).2.1, ha⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrange b hb).2.1, hab1 ▸ hb⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrange c hc).2.1, hac1 ▸ hc⟩
    exact absurd hlt (not_lt.mpr (hdeg a.1).2)

/-! ### Raw bit-string verifier -/

private def arcRaw (c a : List Bool) : Bool :=
  let n := firstFrame c
  let K := firstFrame (afterFrame c)
  let w := afterFrame (afterFrame c)
  let u := firstFrame a
  let v := afterFrame a
  let pu := frameAt u w
  let pv := frameAt v w
  decide (decodeNat u < decodeNat n) && decide (decodeNat v < decodeNat n) &&
    decide (decodeNat pu < decodeNat pv) &&
    !decide (decodeNat (encodeNat (decodeNat pu + decodeNat K)) < decodeNat pv)

private def out3Raw (ab c : List Bool) : Bool :=
  let a := firstFrame ab
  let b := afterFrame ab
  !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
    !decide (decodeNat (firstFrame a) = decodeNat (firstFrame c)) ||
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b)) ||
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame c)) ||
    decide (decodeNat (afterFrame b) = decodeNat (afterFrame c))

private def out2Raw (c b : List Bool) : Bool :=
  allF out3Raw (delimit (afterFrame c) ++ b) (firstFrame c)

private def out1Raw (A a : List Bool) : Bool :=
  allF out2Raw (delimit A ++ a) A

private def coverRaw (c v : List Bool) : Bool :=
  (frameAt v (afterFrame c)).isEmpty ||
    anyF (fun u a => decide (decodeNat (afterFrame a) = decodeNat u)) v (firstFrame c)

private def verify (q : List Bool × List Bool) : Bool :=
  let x := q.1
  let w := q.2
  let n := firstFrame x
  let A := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  let nums := firstFrame w
  let pos := afterFrame w
  (bitDecode (α := DirectedBandwidthInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    (!K.isEmpty && !decide (decodeNat n < decodeNat K) &&
      frameCountEq n nums &&
      all2 (fun _ a b => decide (decodeNat (encodeNat (decodeNat a + decodeNat [true])) =
        decodeNat b)) [] nums (afterFrame nums ++ delimit n) &&
      frameCountEq n pos &&
      allF (fun p j => anyF (fun u v => decide (decodeNat v = decodeNat u)) j p) pos nums &&
      frameCountEq n (delimit (bitEncode ((0, 0) : ℕ × ℕ)) ++ A) &&
      allF arcRaw (delimit n ++ (delimit K ++ pos)) A &&
      allF coverRaw (delimit A ++ pos) nums &&
      allF out1Raw A A)

private theorem decodeNat_frameAt {w : List Bool} {pos : List ℕ}
    (hw : bitDecode w = some pos) (j : List Bool) :
    decodeNat (frameAt j w) = pos.getD (decodeNat j) 0 := by
  rw [decode_list_nat] at hw
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hw
  simp only [frameAt, hbs, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bs[decodeNat j]? <;> rfl

private theorem decode_tail_snoc {w n : List Bool} {l : List ℕ}
    (hw : bitDecode w = some l) :
    bitDecode (α := List ℕ) (afterFrame w ++ delimit n) = some (l.tail ++ [decodeNat n]) := by
  rw [decode_list_nat] at hw ⊢
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [blocks_decode_sound hbs]
  cases bs with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, afterFrame_nil, List.nil_append, List.tail_nil]
    rw [← List.append_nil (delimit n), blocks_delimit]
    rfl
  | cons p ps =>
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit, List.tail_cons]
    have h : (ps.map delimit).flatten ++ delimit n = ((ps ++ [n]).map delimit).flatten := by
      simp
    rw [h, undelimitBlocks_flatten_delimit]
    simp

private theorem verify_eq {x w : List Bool} {i : DirectedBandwidthInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  obtain ⟨n, A, K⟩ := i
  obtain ⟨nums, pos⟩ := c
  obtain ⟨hn, hAK⟩ := decode_pair_fields hx
  obtain ⟨hA, hK⟩ := decode_pair_fields hAK
  obtain ⟨hnums, hpos⟩ := decode_pair_fields hw
  have hne : decodeNat (firstFrame x) = n := Option.some.inj hn
  have hKe : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hposK : (!(afterFrame (afterFrame x)).isEmpty) = decide (0 < K) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.pos_iff_ne_zero, ne_eq, ← hKe,
      decodeNat_eq_zero_iff]
    cases afterFrame (afterFrame x) <;> simp
  have hchain : all2 (fun _ a b => decide (decodeNat (encodeNat (decodeNat a + decodeNat [true])) =
      decodeNat b)) [] (firstFrame w) (afterFrame (firstFrame w) ++ delimit (firstFrame x)) =
      (decide (nums.length = (nums.tail ++ [n]).length) &&
        (nums.zip (nums.tail ++ [n])).all fun p => decide (p.1 + 1 = p.2)) := by
    have hts : bitDecode (α := List ℕ) (afterFrame (firstFrame w) ++ delimit (firstFrame x)) =
        some (nums.tail ++ [n]) := by
      rw [← hne]
      exact decode_tail_snoc hnums
    refine all2_decode (Q := fun a b => decide (a + 1 = b)) hnums hts fun _ _ a b ha hb => ?_
    rw [decode_encodeNat, Option.some.inj ha, Option.some.inj hb]
    rfl
  have hsurj : allF (fun p j => anyF (fun u v => decide (decodeNat v = decodeNat u)) j p)
      (afterFrame w) (firstFrame w) = nums.all (fun j => pos.any fun v => decide (v = j)) := by
    refine allF_decode hnums fun j a hj => anyF_decode hpos fun v b hv => ?_
    rw [Option.some.inj hj, Option.some.inj hv]
  have hAlen : frameCountEq (firstFrame x)
      (delimit (bitEncode ((0, 0) : ℕ × ℕ)) ++ firstFrame (afterFrame x)) =
      decide (A.length + 1 = n) := by
    have hcons : bitDecode (delimit (bitEncode ((0, 0) : ℕ × ℕ)) ++ firstFrame (afterFrame x)) =
        some ((0, 0) :: A) := by
      simp [decode_list_delimit, bitDecode_bitEncode, hA]
    rw [frameCountEq_decode hcons, hne, List.length_cons]
  have harcs : allF arcRaw (delimit (firstFrame x) ++ (delimit (afterFrame (afterFrame x)) ++
      afterFrame w)) (firstFrame (afterFrame x)) = A.all (arcOk n K pos) := by
    refine allF_decode hA fun r a hr => ?_
    obtain ⟨hr1, hr2⟩ := decode_pair_fields hr
    simp only [arcRaw, arcOk, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
      decodeNat_frameAt hpos, Option.some.inj hr1, Option.some.inj hr2, hne, hKe]
  have hcov : allF coverRaw (delimit (firstFrame (afterFrame x)) ++ afterFrame w) (firstFrame w) =
      nums.all (fun v => decide (pos.getD v 0 = 0) || A.any fun a => decide (a.2 = v)) := by
    refine allF_decode hnums fun r v hr => ?_
    have he : (frameAt r (afterFrame w)).isEmpty = decide (pos.getD v 0 = 0) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ← Option.some.inj hr, ← decodeNat_frameAt hpos,
        decodeNat_eq_zero_iff]
      cases frameAt r (afterFrame w) <;> simp
    rw [coverRaw, firstFrame_delimit, afterFrame_delimit, he]
    congr 1
    refine anyF_decode hA fun e a he' => ?_
    rw [Option.some.inj (decode_pair_fields he').2, Option.some.inj hr]
  have hout : allF out1Raw (firstFrame (afterFrame x)) (firstFrame (afterFrame x)) =
      outDegLeTwo A := by
    refine allF_decode hA fun ra a ha => ?_
    rw [out1Raw]
    refine allF_decode hA fun rb b hb => ?_
    rw [out2Raw, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hA fun rc c hc => ?_
    obtain ⟨ha1, ha2⟩ := decode_pair_fields ha
    obtain ⟨hb1, hb2⟩ := decode_pair_fields hb
    obtain ⟨hc1, hc2⟩ := decode_pair_fields hc
    simp only [out3Raw, firstFrame_delimit, afterFrame_delimit,
      Option.some.inj ha1, Option.some.inj ha2, Option.some.inj hb1, Option.some.inj hb2,
      Option.some.inj hc1, Option.some.inj hc2]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, hposK, hne, hKe,
    frameCountEq_decode hnums, frameCountEq_decode hpos, hchain, hsurj, hAlen, harcs, hcov, hout,
    check]

/-! ### Polynomial running time and certificate length -/

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hArc : IsPolyTime fun s => arcRaw (firstFrame s) (afterFrame s) := by
    have hn := f.comp f
    have hK := (f.comp a).comp f
    have hw := (f.comp a).comp a
    have hu := a.comp f
    have hv := a.comp a
    have hpu := polyFrameAt hu hw
    have hpv := polyFrameAt hv hw
    exact combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt hu hn) (polyNatLt hv hn))
      (polyNatLt hpu hpv)) (polyNotB (polyNatLt (polyEncodeAdd hpu hK) hpv))
  have hOut3 : IsPolyTime fun s => out3Raw (firstFrame s) (afterFrame s) := by
    have ha1 := (f.comp f).comp f
    have ha2 := (f.comp f).comp a
    have hb1 := (f.comp a).comp f
    have hb2 := (f.comp a).comp a
    have hc1 := a.comp f
    have hc2 := a.comp a
    exact combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
      (polyNotB (polyNatEq ha1 hb1)) (polyNotB (polyNatEq ha1 hc1)))
      (polyNatEq ha2 hb2)) (polyNatEq ha2 hc2)) (polyNatEq hb2 hc2)
  have hOut2 : IsPolyTime fun s => out2Raw (firstFrame s) (afterFrame s) :=
    polyAllF hOut3 (polyPack (f.comp a) a) (f.comp f)
  have hOut1 : IsPolyTime fun s => out1Raw (firstFrame s) (afterFrame s) :=
    polyAllF hOut2 (polyPack f a) f
  have hCov : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or ((polyFrameAt a (f.comp a)).comp polyIsEmpty)
      (polyAnyF (P := fun u e => decide (decodeNat (afterFrame e) = decodeNat u))
        (polyNatEq (a.comp a) f) a (f.comp f))
  have hSucc : IsPolyTime fun s =>
      decide (decodeNat (encodeNat (decodeNat (firstFrame (afterFrame s)) + decodeNat [true])) =
        decodeNat (afterFrame (afterFrame s))) :=
    polyNatEq (polyEncodeAdd (a.comp f) (polyConst [true])) (a.comp a)
  have hSurj : IsPolyTime fun s =>
      anyF (fun u v => decide (decodeNat v = decodeNat u)) (afterFrame s) (firstFrame s) :=
    polyAnyF (P := fun u v => decide (decodeNat v = decodeNat u)) (polyNatEq a f) a f
  have un : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp un
  have w := a.comp un
  have n := x.comp f
  have A := (x.comp a).comp f
  have K := (x.comp a).comp a
  have nums := w.comp f
  have pos := w.comp a
  have listNat := polyDecodable_list polyDecodable_nat
  have instDec : PolyDecodable DirectedBandwidthInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat)
  have certDec : PolyDecodable Certificate := polyDecodable_prod listNat listNat
  have hValid := combine Bool.and (instDec _ x) (certDec _ w)
  have hBody :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
        (polyNotB (K.comp polyIsEmpty)) (polyNotB (polyNatLt n K)))
        (polyFrameCountEq n nums))
        (polyAll2 (P := fun _ u v => decide (decodeNat (encodeNat (decodeNat u +
          decodeNat [true])) = decodeNat v)) hSucc (polyConst []) nums
          (polyAppend (nums.comp a) (n.comp polyDelimit))))
        (polyFrameCountEq n pos))
        (polyAllF (P := fun p j => anyF (fun u v => decide (decodeNat v = decodeNat u)) j p)
          hSurj pos nums))
        (polyFrameCountEq n (polyPack (polyConst (bitEncode ((0, 0) : ℕ × ℕ))) A)))
        (polyAllF hArc (polyPack n (polyPack K pos)) A))
        (polyAllF hCov (polyPack A pos) nums))
        (polyAllF hOut1 A A)
  refine polyFromRaw (combine Bool.and hValid hBody) fun ⟨p, t⟩ => ?_
  have pair : bitEncode (p, t) = delimit (bitEncode p) ++ bitEncode t := rfl
  simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **DIRECTED BANDWIDTH belongs to NP for rooted directed trees with maximum in-degree 1 and
maximum out-degree at most 2.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem directedBandwidthRootedTrees_mem_NP :
    directedBandwidthRootedTreesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DirectedBandwidthInstance) x with
  | none => simp [directedBandwidthRootedTreesDec, hx, verify]
  | some i =>
    simp only [directedBandwidthRootedTreesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen1, hlen2, hlt1, hlt2, hn⟩ := check_complete hw hf
      refine ⟨bitEncode c, ?_, (verify_eq hx (bitDecode_bitEncode c)).trans hc⟩
      have hAx : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
      have hnx : i.1 ≤ x.length + 1 := by omega
      have hb1 := bounded_nat_list_encode_length_le c.1 (x.length + 1) (by omega)
        fun v hv => lt_of_lt_of_le (hlt1 v hv) hnx
      have hb2 := bounded_nat_list_encode_length_le c.2 (x.length + 1) (by omega)
        fun v hv => lt_of_lt_of_le (hlt2 v hv) hnx
      change (delimit (bitEncode c.1) ++ bitEncode c.2).length ≤ _
      simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      nlinarith
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c => exact check_sound ((verify_eq hx hw).symm.trans hv)

end MetaMathlibExt.Complexity.NPComplete.DirectedBandwidthRootedTrees
