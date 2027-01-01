/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BANDWIDTH for trees of maximum degree 3 is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT40] BANDWIDTH (comment: remains
NP-complete for trees with no vertex degree exceeding 3);
M. R. Garey, R. L. Graham, D. S. Johnson and D. E. Knuth, "Complexity results for bandwidth
minimization", SIAM Journal on Applied Mathematics 34 (1978), 477-495, doi:10.1137/0134037.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ThreePartitionDefs
import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Size
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# BANDWIDTH for trees of maximum degree 3 is NP-hard

This module proves `satDec_polyManyOneRed_bandwidthTreesMaxDegreeThree`: a polynomial-time
many-one reduction from SAT (`Cslib.CookLevin.satDec`) to BANDWIDTH restricted to trees in which
no vertex has degree exceeding `3` (`bandwidthTreesMaxDegreeThreeDec`, defined in
`CSLibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeDefs`).

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979) (problem GT40, BANDWIDTH)][garey1979computers]
  (not read; unverified).
* [M. R. Garey, R. L. Graham, D. S. Johnson and D. E. Knuth, *Complexity results for bandwidth
  minimization*, SIAM Journal on Applied Mathematics 34(3) (1978),
  477-495][garey1978complexity] (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThree

/-! ### The instance of a rooted tree given by its list of vertices -/


section Tree

-- A graph in which every vertex other than `r` is joined to its parent, of smaller rank, and in
-- which every edge is of this kind, is a tree.
private theorem isTree_of_parent {V : Type} [Finite V] (G : SimpleGraph V) (r : V) (p : V → V)
    (ρ : V → ℕ) (hρ : ∀ v, v ≠ r → ρ (p v) < ρ v)
    (hG : ∀ a b, G.Adj a b ↔ (b ≠ r ∧ a = p b) ∨ (a ≠ r ∧ b = p a)) : G.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have hreach : ∀ n v, ρ v = n → G.Reachable v r := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro v hv
        by_cases h : v = r
        · rw [h]
        · have h₁ : G.Adj v (p v) := (hG _ _).2 (.inr ⟨h, rfl⟩)
          exact h₁.reachable.trans (ih _ (hv ▸ hρ v h) _ rfl)
    have : Nonempty V := ⟨r⟩
    exact SimpleGraph.Connected.mk fun u v => (hreach _ u rfl).trans (hreach _ v rfl).symm
  · have hinj : Function.Injective fun v : {v : V // v ≠ r} => s(p v.1, v.1) := by
      rintro ⟨v, hv⟩ ⟨w, hw⟩ h
      rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h₁, h₂⟩
      · exact Subtype.ext h
      · exfalso
        have a := hρ v hv
        have b := hρ w hw
        simp only at h₁ h₂
        rw [h₁] at a
        rw [← h₂] at b
        omega
    have hrange : G.edgeSet = Set.range fun v : {v : V // v ≠ r} => s(p v.1, v.1) := by
      ext e
      induction e with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, hG]
        constructor
        · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
          · exact ⟨⟨b, h⟩, rfl⟩
          · exact ⟨⟨a, h⟩, Sym2.eq_swap⟩
        · rintro ⟨⟨v, hv⟩, h⟩
          rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact .inl ⟨h₂ ▸ hv, by rw [← h₁, ← h₂]⟩
          · exact .inr ⟨h₂ ▸ hv, by rw [← h₁, ← h₂]⟩
    rw [hrange, Nat.card_range_of_injective hinj]
    have := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨r⟩
    omega

variable {α : Type} [DecidableEq α]

-- The edges, as pairs of positions in `l`: one from the parent of each vertex other than `r` to
-- that vertex.
private def treeEdges (r : α) (par : α → α) (l : List α) : List (ℕ × ℕ) :=
  l.zipIdx.flatMap fun v => if v.1 = r then [] else
    l.zipIdx.flatMap fun w => if w.1 = par v.1 then [(w.2, v.2)] else []

private theorem mem_treeEdges {r : α} {par : α → α} {l : List α} {a b : ℕ} :
    (a, b) ∈ treeEdges r par l ↔ ∃ v, l[b]? = some v ∧ v ≠ r ∧ l[a]? = some (par v) := by
  simp only [treeEdges, List.mem_flatMap, Prod.exists]
  constructor
  · rintro ⟨v, j, hv, h⟩
    split at h
    · simp at h
    · rename_i hne
      obtain ⟨w, i, hw, h⟩ := by simpa only [List.mem_flatMap, Prod.exists] using h
      split at h
      · rename_i hp
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨v, List.mem_zipIdx_iff_getElem?.1 hv, hne,
          hp ▸ List.mem_zipIdx_iff_getElem?.1 hw⟩
      · simp at h
  · rintro ⟨v, hb, hv, ha⟩
    refine ⟨v, b, List.mem_zipIdx_iff_getElem?.2 hb, ?_⟩
    rw [ite_eq_right hv]
    simp only [List.mem_flatMap, Prod.exists]
    exact ⟨par v, a, List.mem_zipIdx_iff_getElem?.2 ha, by simp⟩

private theorem nodup_treeEdges (r : α) (par : α → α) (l : List α) :
    (treeEdges r par l).Nodup := by
  have hp : l.zipIdx.Pairwise fun v w => v.2 ≠ w.2 := by
    have h : (l.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range'
    exact List.pairwise_map.1 h
  refine List.nodup_flatMap.2 ⟨fun v _ => ?_, hp.imp fun {v w} h => ?_⟩
  · split
    · exact List.nodup_nil
    · refine List.nodup_flatMap.2 ⟨fun w _ => ?_, hp.imp fun {w w'} h => ?_⟩
      · split <;> simp
      · intro x hx hx'
        simp only at hx hx'
        split at hx <;> split at hx' <;> simp_all
  · intro x hx hx'
    have key : ∀ u : α × ℕ, x ∈ (if u.1 = r then [] else
        l.zipIdx.flatMap fun w => if w.1 = par u.1 then [(w.2, u.2)] else []) → x.2 = u.2 := by
      intro u hu
      split at hu
      · simp at hu
      · obtain ⟨w, -, hw⟩ := List.mem_flatMap.1 hu
        split at hw <;> simp_all
    exact h ((key v hx).symm.trans (key w hx'))

-- The instance of a rooted tree in which every vertex has at most three neighbors is well formed.
private theorem wellFormed_tree {r : α} {par : α → α} (ρ : α → ℕ) {l : List α} {K : ℕ}
    (hl : l.Nodup) (hr : r ∈ l) (hpar : ∀ v ∈ l, v ≠ r → par v ∈ l ∧ ρ (par v) < ρ v)
    (hdeg : ∀ v ∈ l, ∃ s : Finset α, s.card ≤ 3 ∧ (v ≠ r → par v ∈ s) ∧
      ∀ w ∈ l, w ≠ r → par w = v → w ∈ s)
    (hK : 0 < K) (hKn : K ≤ l.length) : WellFormed (l.length, treeEdges r par l, K) := by
  classical
  have hmem : ∀ a b : Fin l.length, (a.val, b.val) ∈ treeEdges r par l ↔
      l[b.val] ≠ r ∧ l[a.val] = par l[b.val] := by
    intro a b
    rw [mem_treeEdges]
    simp
  have hrank : ∀ a b : Fin l.length, l[b.val] ≠ r → l[a.val] = par l[b.val] →
      ρ l[a.val] < ρ l[b.val] := by
    intro a b hb hab
    rw [hab]
    exact (hpar _ (List.getElem_mem _) hb).2
  have hinj : ∀ a b : Fin l.length, l[a.val] = l[b.val] → a = b := fun a b h =>
    Fin.ext ((hl.getElem_inj_iff).1 h)
  have hadj : ∀ a b : Fin l.length, (Graph (l.length, treeEdges r par l, K)).Adj a b ↔
      (l[b.val] ≠ r ∧ l[a.val] = par l[b.val]) ∨ (l[a.val] ≠ r ∧ l[b.val] = par l[a.val]) := by
    intro a b
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, hmem]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rintro rfl
      have h' : l[a.val] ≠ r ∧ l[a.val] = par l[a.val] := by tauto
      exact lt_irrefl _ (hrank a a h'.1 h'.2)
  refine ⟨⟨nodup_treeEdges r par l, ?_⟩, ?_, ?_, hK, hKn⟩
  · rintro ⟨a, b⟩ he
    obtain ⟨v, hb, hv, ha⟩ := mem_treeEdges.1 he
    have ha' : a < l.length := (List.getElem?_eq_some_iff.1 ha).1
    have hb' : b < l.length := (List.getElem?_eq_some_iff.1 hb).1
    have h₁ := (hmem ⟨a, ha'⟩ ⟨b, hb'⟩).1 he
    have h₂ := hrank ⟨a, ha'⟩ ⟨b, hb'⟩ h₁.1 h₁.2
    refine ⟨ha', hb', ?_, fun he' => ?_⟩
    · rintro (rfl : a = b)
      exact lt_irrefl _ h₂
    · have h₃ := (hmem ⟨b, hb'⟩ ⟨a, ha'⟩).1 he'
      exact lt_asymm h₂ (hrank ⟨b, hb'⟩ ⟨a, ha'⟩ h₃.1 h₃.2)
  · -- the tree
    obtain ⟨r₀, hr₀, hr₁⟩ := List.getElem_of_mem hr
    have hq : ∀ b : Fin l.length, ∃ a : Fin l.length, l[b.val] ≠ r → l[a.val] = par l[b.val] := by
      intro b
      by_cases hb : l[b.val] = r
      · exact ⟨b, fun h => absurd hb h⟩
      · obtain ⟨a, ha, h⟩ := List.getElem_of_mem (hpar _ (List.getElem_mem b.isLt) hb).1
        exact ⟨⟨a, ha⟩, fun _ => h⟩
    choose q hq using hq
    have hne : ∀ v : Fin l.length, v ≠ ⟨r₀, hr₀⟩ ↔ l[v.val] ≠ r := by
      intro v
      rw [not_iff_not]
      constructor
      · rintro rfl
        exact hr₁
      · intro h
        exact hinj _ _ (h.trans hr₁.symm)
    refine isTree_of_parent _ (⟨r₀, hr₀⟩ : Fin l.length) q (fun v => ρ l[v.val]) (fun v hv => ?_)
      fun a b => ?_
    · exact hrank _ _ ((hne v).1 hv) (hq v ((hne v).1 hv))
    · rw [hadj, hne, hne]
      refine or_congr (and_congr_right fun h => ?_) (and_congr_right fun h => ?_)
      · exact ⟨fun h' => hinj _ _ (h'.trans (hq b h).symm), fun h' => h' ▸ hq b h⟩
      · exact ⟨fun h' => hinj _ _ (h'.trans (hq a h).symm), fun h' => h' ▸ hq a h⟩
  · -- the degrees
    intro v
    obtain ⟨s, hs, hs₁, hs₂⟩ := hdeg _ (List.getElem_mem v.isLt)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_le_card_of_injOn (fun w : Fin l.length => l[w.val]) (fun w hw => ?_)
      fun a _ b _ h => hinj a b h).trans hs
    have hw' := (hadj v w).1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)
    rcases hw' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hs₂ _ (List.getElem_mem _) h₁ h₂.symm
    · change l[w.val] ∈ s
      rw [h₂]
      exact hs₁ h₁

-- In a strictly increasing list, values grow at least as fast as positions.
private theorem add_le_of_pairwise {G : ℕ → ℕ} {s : List ℕ} (hs : s.Pairwise fun a b => G a < G b)
    {i j : ℕ} (hij : i ≤ j) (hj : j < s.length) :
    G (s[i]'(by omega)) + (j - i) ≤ G s[j] := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h₁ := ih (by omega)
    have h₂ := List.pairwise_iff_getElem.1 hs j (j + 1) (by omega) hj (by omega)
    omega

-- An injective placement of the vertices on the natural numbers in which every edge has length at
-- most `K` gives an ordering of bandwidth at most `K`.
private theorem feasible_of_layout {r : α} {par : α → α} {l : List α} {K : ℕ} (hl : l.Nodup)
    (g : α → ℕ) (hinj : ∀ v ∈ l, ∀ w ∈ l, g v = g w → v = w)
    (hg : ∀ v ∈ l, v ≠ r → g v ≤ g (par v) + K ∧ g (par v) ≤ g v + K) :
    Bandwidth.BandwidthFeasible (l.length, treeEdges r par l, K) := by
  classical
  let G : ℕ → ℕ := fun i => (l[i]?.map g).getD 0
  have hG : ∀ i (hi : i < l.length), G i = g l[i] := fun i hi => by
    simp [G, List.getElem?_eq_getElem hi]
  let s := (List.range l.length).insertionSort fun a b => G a ≤ G b
  have hperm : s.Perm (List.range l.length) := List.perm_insertionSort _ _
  have hlen : s.length = l.length := by rw [hperm.length_eq, List.length_range]
  have hlt : ∀ i ∈ s, i < l.length := fun i hi => List.mem_range.1 (hperm.mem_iff.1 hi)
  have hsorted : s.Pairwise fun a b => G a < G b := by
    have h₁ : s.Pairwise fun a b => G a ≤ G b := List.pairwise_insertionSort _ _
    have h₂ : s.Pairwise (· ≠ ·) := hperm.nodup_iff.2 List.nodup_range
    refine List.Pairwise.imp_of_mem ?_ (h₁.and h₂)
    intro a b ha hb hab
    refine lt_of_le_of_ne hab.1 fun h => hab.2 ?_
    rw [hG a (hlt a ha), hG b (hlt b hb)] at h
    exact hl.getElem_inj_iff.1 (hinj _ (List.getElem_mem _) _ (List.getElem_mem _) h)
  refine ⟨s, hperm, ?_⟩
  rintro ⟨a, b⟩ he
  obtain ⟨v, hb, hv, ha⟩ := mem_treeEdges.1 he
  obtain ⟨ha', ha⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hb', hb⟩ := List.getElem?_eq_some_iff.1 hb
  have hK := hg v (hb ▸ List.getElem_mem _) hv
  have hia : s.idxOf a < s.length :=
    List.idxOf_lt_length_of_mem (hperm.mem_iff.2 (List.mem_range.2 ha'))
  have hib : s.idxOf b < s.length :=
    List.idxOf_lt_length_of_mem (hperm.mem_iff.2 (List.mem_range.2 hb'))
  have ea : G (s[s.idxOf a]) = g (par v) := by rw [List.getElem_idxOf hia, hG a ha', ha]
  have eb : G (s[s.idxOf b]) = g v := by rw [List.getElem_idxOf hib, hG b hb', hb]
  change Nat.dist (s.idxOf a) (s.idxOf b) ≤ K
  unfold Nat.dist
  rcases le_total (s.idxOf a) (s.idxOf b) with h | h
  · have h₁ := add_le_of_pairwise hsorted h hib
    rw [ea, eb] at h₁
    omega
  · have h₁ := add_le_of_pairwise hsorted h hia
    rw [ea, eb] at h₁
    omega

-- An ordering of bandwidth at most `K`, read as positions of the vertices.
private theorem exists_pos_of_feasible {r : α} {par : α → α} {l : List α} {K : ℕ} (hl : l.Nodup)
    (hpar : ∀ v ∈ l, v ≠ r → par v ∈ l)
    (h : Bandwidth.BandwidthFeasible (l.length, treeEdges r par l, K)) :
    ∃ f : α → ℕ, (∀ v ∈ l, f v < l.length) ∧ (∀ v ∈ l, ∀ w ∈ l, f v = f w → v = w) ∧
      (∀ v ∈ l, v ≠ r → f v ≤ f (par v) + K ∧ f (par v) ≤ f v + K) ∧
      ∀ j < l.length, ∃ v ∈ l, f v = j := by
  classical
  obtain ⟨s, hperm, hs⟩ := h
  change s.Perm (List.range l.length) at hperm
  have hlen : s.length = l.length := by rw [hperm.length_eq, List.length_range]
  have hmem : ∀ v ∈ l, l.idxOf v ∈ s := fun v hv =>
    hperm.mem_iff.2 (List.mem_range.2 (List.idxOf_lt_length_of_mem hv))
  have hnd : s.Nodup := hperm.nodup_iff.2 List.nodup_range
  refine ⟨fun v => s.idxOf (l.idxOf v), fun v hv => ?_, fun v hv w hw h => ?_, fun v hv hvr => ?_,
    fun j hj => ?_⟩
  · exact hlen ▸ List.idxOf_lt_length_of_mem (hmem v hv)
  · exact (List.idxOf_inj hv).1 ((List.idxOf_inj (hmem v hv)).1 h)
  · have he : (l.idxOf (par v), l.idxOf v) ∈ treeEdges r par l := by
      refine mem_treeEdges.2 ⟨v, ?_, hvr, ?_⟩
      · exact List.getElem?_eq_some_iff.2 ⟨List.idxOf_lt_length_of_mem hv, List.getElem_idxOf _⟩
      · exact List.getElem?_eq_some_iff.2
          ⟨List.idxOf_lt_length_of_mem (hpar v hv hvr), List.getElem_idxOf _⟩
    have h₁ := hs _ he
    change Nat.dist (s.idxOf (l.idxOf (par v))) (s.idxOf (l.idxOf v)) ≤ K at h₁
    unfold Nat.dist at h₁
    simp only
    omega
  · have hj' : j < s.length := hlen ▸ hj
    have h₁ : s[j] < l.length := List.mem_range.1 (hperm.mem_iff.1 (List.getElem_mem hj'))
    refine ⟨l[s[j]], List.getElem_mem h₁, ?_⟩
    change s.idxOf (l.idxOf l[s[j]]) = j
    rw [hl.idxOf_getElem _ h₁, hnd.idxOf_getElem _ hj']

end Tree

/-! ### The construction -/

-- A vertex: the path it hangs from (`0` for the backbone, `i + 1` for item `i`), the position on
-- that path, and the position on the hair attached there (`0` on the path itself).
private abbrev Lbl := ℕ × ℕ × ℕ

-- The vertices of `P` paths of lengths `len i`, with a hair of length `hair i b` at position `b`.
private def labels (P : ℕ) (len : ℕ → ℕ) (hair : ℕ → ℕ → ℕ) : List Lbl :=
  (List.range P).flatMap fun i => (List.range (len i)).flatMap fun b =>
    (List.range (hair i b + 1)).map fun k => (i, b, k)

private theorem mem_labels {P : ℕ} {len : ℕ → ℕ} {hair : ℕ → ℕ → ℕ} {i b k : ℕ} :
    (i, b, k) ∈ labels P len hair ↔ i < P ∧ b < len i ∧ k ≤ hair i b := by
  simp only [labels, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi, b', hb, k', hk, rfl, rfl, rfl⟩
    exact ⟨hi, hb, by omega⟩
  · rintro ⟨hi, hb, hk⟩
    exact ⟨i, hi, b, hb, k, by omega, rfl, rfl, rfl⟩

private theorem nodup_labels (P : ℕ) (len : ℕ → ℕ) (hair : ℕ → ℕ → ℕ) :
    (labels P len hair).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i _ => List.nodup_flatMap.2 ⟨fun b _ => ?_, ?_⟩, ?_⟩
  · exact List.nodup_range.map fun k k' h => by simpa using h
  · refine List.nodup_range.imp fun {b b'} h => ?_
    intro x hx hx'
    simp only [List.mem_map, List.mem_range] at hx hx'
    obtain ⟨k, -, rfl⟩ := hx
    obtain ⟨k', -, h'⟩ := hx'
    simp only [Prod.mk.injEq] at h'
    exact h h'.2.1.symm
  · refine List.nodup_range.imp fun {i i'} h => ?_
    intro x hx hx'
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx hx'
    obtain ⟨b, -, k, -, rfl⟩ := hx
    obtain ⟨b', -, k', -, h'⟩ := hx'
    simp only [Prod.mk.injEq] at h'
    exact h h'.1.symm

-- A list has at least as many entries as a type that embeds into its entries.
private theorem card_le_length {ι α : Type} [Fintype ι] (F : ι → α) (hF : Function.Injective F)
    (l : List α) (h : ∀ x, F x ∈ l) : Fintype.card ι ≤ l.length := by
  classical
  calc Fintype.card ι = (Finset.univ.image F).card := by
        rw [Finset.card_image_of_injective _ hF, Finset.card_univ]
    _ ≤ l.toFinset.card := Finset.card_le_card fun x hx => by
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
        exact List.mem_toFinset.2 (h y)
    _ ≤ l.length := List.toFinset_card_le l

-- The sizes: `m` bins, item hairs and right walls of hair length `h`, `C` columns for the hairs
-- of a wall or of a bin, and `2 * A i` hairs for item `i`.
private structure Geo where
  m : ℕ
  h : ℕ
  C : ℕ
  A : ℕ → ℕ

namespace Geo

variable (G : Geo)

-- A bin and a wall of the right half take `2 * R` rows each.
private def R : ℕ := G.h + G.C
private def Q : ℕ := G.m * G.R
-- The backbone has `2 * D + 1` vertices, with its center at `D`.
private def D : ℕ := 4 * G.Q
-- The hair length of the left wall.
private def H₀ : ℕ := 2 * G.Q - G.C
-- The bandwidth.
private def K : ℕ := G.C + 6 * G.m + 1
-- The distance from the center of the backbone to the last string vertex of every item.
private def L : ℕ := G.D + 3 - 3 * G.h - 2 * G.C
-- The first backbone row of wall `τ`.
private def wall (τ : ℕ) : ℕ := G.D + 4 * (τ * G.R) + 2 * G.R + G.h

private def len : ℕ → ℕ
  | 0 => 2 * G.D + 1
  | i + 1 => G.L - i + 2 * G.A i

private def hair : ℕ → ℕ → ℕ
  | 0, b =>
    if G.H₀ ≤ b ∧ b < G.H₀ + 2 * G.C then G.H₀
    else if G.D ≤ b ∧ 2 * G.R + G.h ≤ (b - G.D) % (4 * G.R) ∧
        (b - G.D) % (4 * G.R) < 2 * G.R + G.h + 2 * G.C then G.h
    else 0
  | i + 1, b => if G.L - i ≤ b then G.h else 0

private def verts : List Lbl := labels (3 * G.m + 1) G.len G.hair

private def par : Lbl → Lbl
  | (i, b, k + 1) => (i, b, k)
  | (i, b + 1, 0) => (i, b, 0)
  | (i + 1, 0, 0) => (0, G.D + i, 0)
  | (0, 0, 0) => (0, 0, 0)

private def inst : Bandwidth.BandwidthInstance :=
  (G.verts.length, treeEdges (0, 0, 0) G.par G.verts, G.K)

private structure Ok : Prop where
  m_pos : 1 ≤ G.m
  h_ge : 3 * G.m + 3 ≤ G.h
  A_le : ∀ i, G.A i ≤ G.C

variable {G}

-- The linear relations between the sizes.
private theorem Ok.facts (hG : G.Ok) : 3 * G.m + 3 ≤ G.h ∧ G.R = G.h + G.C ∧ G.R ≤ G.Q ∧
    G.D = 4 * G.Q ∧ G.H₀ = 2 * G.Q - G.C ∧ G.L = G.D + 3 - 3 * G.h - 2 * G.C ∧
    G.K = G.C + 6 * G.m + 1 ∧ 1 ≤ G.m :=
  ⟨hG.h_ge, rfl, Nat.le_mul_of_pos_left _ hG.m_pos, rfl, rfl, rfl, rfl, hG.m_pos⟩

private theorem wall_eq (τ : ℕ) : G.wall τ = G.D + 4 * (τ * G.R) + 2 * G.R + G.h := rfl

private theorem mul_R_le {τ : ℕ} (hτ : τ < G.m) : τ * G.R + G.R ≤ G.Q := by
  have h := Nat.mul_le_mul_right G.R (show τ + 1 ≤ G.m by omega)
  rwa [Nat.add_mul, Nat.one_mul] at h

private theorem mul_R_lt {τ τ' : ℕ} (h : τ < τ') : τ * G.R + G.R ≤ τ' * G.R := by
  have h := Nat.mul_le_mul_right G.R (show τ + 1 ≤ τ' by omega)
  rwa [Nat.add_mul, Nat.one_mul] at h

private theorem hair_left (u : ℕ) (hu : u < 2 * G.C) : G.hair 0 (G.H₀ + u) = G.H₀ := by
  change (if _ then _ else _) = _
  rw [ite_eq_left (by omega)]

private theorem hair_wall (hG : G.Ok) (τ u : ℕ) (hu : u < 2 * G.C) :
    G.hair 0 (G.wall τ + u) = G.h := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts
  have hw := wall_eq (G := G) τ
  have e : G.wall τ + u - G.D = 2 * G.R + G.h + u + 4 * G.R * τ := by
    rw [show 4 * G.R * τ = 4 * (τ * G.R) by ring]
    omega
  have hmod : (G.wall τ + u - G.D) % (4 * G.R) = 2 * G.R + G.h + u := by
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  change (if _ then _ else if _ then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_left (by rw [hmod]; omega)]

-- The shapes of the vertices.
private inductive View (G : Geo) : Lbl → Prop
  | back (b : ℕ) (hb : b ≤ 2 * G.D) : View G (0, b, 0)
  | left (u k : ℕ) (hu : u < 2 * G.C) (hk : k < G.H₀) : View G (0, G.H₀ + u, k + 1)
  | wall (τ u k : ℕ) (hτ : τ < G.m) (hu : u < 2 * G.C) (hk : k < G.h) :
      View G (0, G.wall τ + u, k + 1)
  | str (i b : ℕ) (hi : i < 3 * G.m) (hb : b < G.L - i) : View G (i + 1, b, 0)
  | blob (i e : ℕ) (hi : i < 3 * G.m) (he : e < 2 * G.A i) : View G (i + 1, G.L - i + e, 0)
  | tuft (i e k : ℕ) (hi : i < 3 * G.m) (he : e < 2 * G.A i) (hk : k < G.h) :
      View G (i + 1, G.L - i + e, k + 1)

private theorem view_of_mem (hG : G.Ok) {v : Lbl} (hv : v ∈ G.verts) : View G v := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts
  obtain ⟨i, b, k⟩ := v
  obtain ⟨hi, hb, hk⟩ := mem_labels.1 hv
  cases i with
  | zero =>
    change b < 2 * G.D + 1 at hb
    cases k with
    | zero => exact .back b (by omega)
    | succ k =>
      change k + 1 ≤ (if _ then _ else if _ then _ else _) at hk
      split at hk
      · rename_i h
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h.1
        exact .left u k (by omega) (by omega)
      · split at hk
        · rename_i h
          have hdm := Nat.div_add_mod (b - G.D) (4 * G.R)
          set τ := (b - G.D) / (4 * G.R)
          set r := (b - G.D) % (4 * G.R)
          have e : 4 * G.R * τ = 4 * (τ * G.R) := by ring
          have hτ : τ < G.m := by
            by_contra hc
            have h₁ : G.Q ≤ τ * G.R := Nat.mul_le_mul_right _ (by omega)
            omega
          have hw := wall_eq (G := G) τ
          have hb' : b = G.wall τ + (r - (2 * G.R + G.h)) := by omega
          rw [hb']
          exact .wall τ _ k hτ (by omega) (by omega)
        · omega
  | succ i =>
    change b < G.L - i + 2 * G.A i at hb
    change k ≤ (if _ then _ else _) at hk
    cases k with
    | zero =>
      by_cases h : b < G.L - i
      · exact .str i b (by omega) h
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
        exact .blob i e (by omega) (by omega)
    | succ k =>
      split at hk
      · rename_i h
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
        exact .tuft i e k (by omega) (by omega) (by omega)
      · omega

private theorem mem_of_view (hG : G.Ok) {v : Lbl} (hv : View G v) : v ∈ G.verts := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts
  cases hv with
  | back b hb => exact mem_labels.2 ⟨by omega, by change b < 2 * G.D + 1; omega, by omega⟩
  | left u k hu hk =>
    refine mem_labels.2 ⟨by omega, ?_, ?_⟩
    · change G.H₀ + u < 2 * G.D + 1
      omega
    · rw [hair_left u hu]
      omega
  | wall τ u k hτ hu hk =>
    have hw := wall_eq (G := G) τ
    have h₁ := mul_R_le hτ
    refine mem_labels.2 ⟨by omega, ?_, ?_⟩
    · change G.wall τ + u < 2 * G.D + 1
      omega
    · rw [hair_wall hG τ u hu]
      omega
  | str i b hi hb =>
    refine mem_labels.2 ⟨by omega, ?_, by omega⟩
    change b < G.L - i + 2 * G.A i
    omega
  | blob i e hi he =>
    refine mem_labels.2 ⟨by omega, ?_, by omega⟩
    change G.L - i + e < G.L - i + 2 * G.A i
    omega
  | tuft i e k hi he hk =>
    refine mem_labels.2 ⟨by omega, ?_, ?_⟩
    · change G.L - i + e < G.L - i + 2 * G.A i
      omega
    · change k + 1 ≤ (if _ then _ else _)
      rw [ite_eq_left (by omega)]
      omega

private theorem mem_verts_iff (hG : G.Ok) {v : Lbl} : v ∈ G.verts ↔ View G v :=
  ⟨view_of_mem hG, mem_of_view hG⟩

-- The vertices whose parent is `(i, b, k)`.
private theorem eq_of_par_eq {w : Lbl} (hw : w ≠ (0, 0, 0)) {i b k : ℕ} (h : G.par w = (i, b, k)) :
    w = (i, b, k + 1) ∨ (k = 0 ∧ w = (i, b + 1, 0)) ∨
      (i = 0 ∧ k = 0 ∧ G.D ≤ b ∧ w = (b - G.D + 1, 0, 0)) := by
  obtain ⟨i', b', k'⟩ := w
  cases k' with
  | succ k' =>
    change (i', b', k') = _ at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .inl rfl
  | zero =>
    cases b' with
    | succ b' =>
      change (i', b', 0) = _ at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .inr (.inl ⟨rfl, rfl⟩)
    | zero =>
      cases i' with
      | zero => exact absurd rfl hw
      | succ i' =>
        change (0, G.D + i', 0) = _ at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .inr (.inr ⟨rfl, rfl, by omega, by simp⟩)

private theorem par_mem (hG : G.Ok) {v : Lbl} (hv : v ∈ G.verts) : G.par v ∈ G.verts := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts
  obtain ⟨i, b, k⟩ := v
  have hv' := mem_labels.1 hv
  cases k with
  | succ k => exact mem_labels.2 ⟨hv'.1, hv'.2.1, by omega⟩
  | zero =>
    cases b with
    | succ b => exact mem_labels.2 ⟨hv'.1, by omega, by omega⟩
    | zero =>
      cases i with
      | zero => exact hv
      | succ i => exact mem_of_view hG (.back _ (by omega))

-- A rank that decreases from every vertex to its parent.
private def rank (G : Geo) (v : Lbl) : ℕ :=
  (if v.1 = 0 then 0 else 2 * G.D + 3 * G.m) + v.2.1 + v.2.2

private theorem rank_par (hG : G.Ok) {v : Lbl} (hv : v ∈ G.verts) (h : v ≠ (0, 0, 0)) :
    G.rank (G.par v) < G.rank v := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts
  obtain ⟨i, b, k⟩ := v
  have hv' := mem_labels.1 hv
  cases k with
  | succ k =>
    change (if i = 0 then _ else _) + b + k < (if i = 0 then _ else _) + b + (k + 1)
    omega
  | zero =>
    cases b with
    | succ b =>
      change (if i = 0 then _ else _) + b + 0 < (if i = 0 then _ else _) + (b + 1) + 0
      omega
    | zero =>
      cases i with
      | zero => exact absurd rfl h
      | succ i =>
        change (if (0 : ℕ) = 0 then 0 else _) + (G.D + i) + 0 <
          (if i + 1 = 0 then 0 else 2 * G.D + 3 * G.m) + 0 + 0
        rw [ite_eq_left rfl, ite_eq_right (by omega)]
        omega

private theorem neighbors_le (hG : G.Ok) {v : Lbl} (hv : v ∈ G.verts) :
    ∃ s : Finset Lbl, s.card ≤ 3 ∧ (v ≠ (0, 0, 0) → G.par v ∈ s) ∧
      ∀ w ∈ G.verts, w ≠ (0, 0, 0) → G.par w = v → w ∈ s := by
  classical
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts
  obtain ⟨i, b, k⟩ := v
  have hv' := mem_labels.1 hv
  by_cases hk : k = 0
  · subst hk
    by_cases hi : i = 0
    · subst hi
      refine ⟨{G.par (0, b, 0), (0, b + 1, 0),
        if G.D ≤ b ∧ b < G.D + 3 * G.m then (b - G.D + 1, 0, 0) else (0, b, 1)},
        Finset.card_le_three, fun _ => by simp, fun w hw hw₀ hwv => ?_⟩
      rcases eq_of_par_eq hw₀ hwv with rfl | ⟨-, rfl⟩ | ⟨-, -, hb, rfl⟩
      · have h₁ : ¬(G.D ≤ b ∧ b < G.D + 3 * G.m) := by
          rintro ⟨h₁, h₂⟩
          have h₃ := (mem_labels.1 hw).2.2
          change 0 + 1 ≤ (if _ then _ else if _ then _ else _) at h₃
          rw [ite_eq_right (by omega), ite_eq_right (by
            rw [Nat.mod_eq_of_lt (by omega)]
            omega)] at h₃
          omega
        simp [h₁]
      · simp
      · have h₁ := (mem_labels.1 hw).1
        have h₂ : G.D ≤ b ∧ b < G.D + 3 * G.m := by omega
        simp [h₂]
    · refine ⟨{G.par (i, b, 0), (i, b + 1, 0), (i, b, 1)}, Finset.card_le_three,
        fun _ => by simp, fun w hw hw₀ hwv => ?_⟩
      rcases eq_of_par_eq hw₀ hwv with rfl | ⟨-, rfl⟩ | ⟨h, -⟩
      · simp
      · simp
      · exact absurd h hi
  · refine ⟨{G.par (i, b, k), (i, b, k + 1)}, Finset.card_le_two.trans (by omega),
      fun _ => by simp, fun w hw hw₀ hwv => ?_⟩
    rcases eq_of_par_eq hw₀ hwv with rfl | ⟨h, -⟩ | ⟨-, h, -⟩
    · simp
    · exact absurd h hk
    · exact absurd h hk

private theorem K_le_length (hG : G.Ok) : G.K ≤ G.verts.length := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts
  have h := card_le_length (fun b : Fin (2 * G.D + 1) => ((0, b.val, 0) : Lbl))
    (fun a b h => by simpa [Fin.ext_iff] using h) G.verts
    fun b => mem_of_view hG (.back b.val (by omega))
  rw [Fintype.card_fin] at h
  omega

private theorem wellFormed_inst (hG : G.Ok) : WellFormed G.inst := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts
  exact wellFormed_tree G.rank (nodup_labels _ _ _) (mem_of_view hG (.back 0 (by omega)))
    (fun v hv h => ⟨par_mem hG hv, rank_par hG hv h⟩) (fun v hv => neighbors_le hG hv)
    (by omega) (K_le_length hG)

end Geo

/-! ### From a packing to a layout -/

namespace Geo

-- The number of columns before the block of item `i` in its bin `t i`.
private def off (G : Geo) (t : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if t j = t i then G.A j + 1 else 0

-- The row and the column of every vertex when item `i` goes to bin `t i`.
private inductive At (G : Geo) (t : ℕ → ℕ) : Lbl → ℕ → ℕ → Prop
  | back (b : ℕ) : At G t (0, b, 0) b 0
  | leftE (a k r : ℕ) (ha : a < G.C) (hk : k < G.H₀) (hr : r + (k + 1) = G.H₀ + 2 * a) :
      At G t (0, G.H₀ + 2 * a, k + 1) r (6 * G.m + 1 + a)
  | leftO (a k : ℕ) (ha : a < G.C) (hk : k < G.H₀) :
      At G t (0, G.H₀ + (2 * a + 1), k + 1) (G.H₀ + (2 * a + 1) + k) (6 * G.m + 1 + a)
  | wallE (τ a k r : ℕ) (hw : G.wall τ = G.D + 4 * (τ * G.R) + 2 * G.R + G.h)
      (hτ : τ * G.R + G.R ≤ G.Q) (ha : a < G.C) (hk : k < G.h)
      (hr : r + (k + 1) = G.wall τ + 2 * a) :
      At G t (0, G.wall τ + 2 * a, k + 1) r (6 * G.m + 1 + a)
  | wallO (τ a k : ℕ) (hw : G.wall τ = G.D + 4 * (τ * G.R) + 2 * G.R + G.h)
      (hτ : τ * G.R + G.R ≤ G.Q) (ha : a < G.C) (hk : k < G.h) :
      At G t (0, G.wall τ + (2 * a + 1), k + 1) (G.wall τ + (2 * a + 1) + k) (6 * G.m + 1 + a)
  | out (i b : ℕ) (hi : i < 3 * G.m) (hτ : t i * G.R + G.R ≤ G.Q) (hb : i + b < G.L)
      (hT : i + b + G.h ≤ 2 * G.Q + 2 * (t i * G.R) + 1) :
      At G t (i + 1, b, 0) (G.D + i + b) (1 + 2 * i)
  | ret (i b r : ℕ) (hi : i < 3 * G.m) (hτ : t i * G.R + G.R ≤ G.Q) (hb : i + b < G.L)
      (hT : 2 * G.Q + 2 * (t i * G.R) + 1 < i + b + G.h)
      (hr : r + i + b + 2 * G.h = G.D + 2 * (2 * G.Q + 2 * (t i * G.R) + 1) + 1) :
      At G t (i + 1, b, 0) r (2 + 2 * i)
  | blob (i e b r : ℕ) (hi : i < 3 * G.m) (hτ : t i * G.R + G.R ≤ G.Q)
      (hoff : G.off t i + (G.A i + 1) ≤ G.C) (he : e < 2 * G.A i) (hb : b + i = G.L + e)
      (hr : r + e = G.D + 4 * (t i * G.R) + G.h + 2 * G.C) :
      At G t (i + 1, b, 0) r (6 * G.m + 1 + G.off t i)
  | tuftE (i a k b r : ℕ) (hi : i < 3 * G.m) (hτ : t i * G.R + G.R ≤ G.Q)
      (hoff : G.off t i + (G.A i + 1) ≤ G.C) (ha : a < G.A i) (hk : k < G.h)
      (hb : b + i = G.L + 2 * a) (hr : r + 2 * a = G.D + 4 * (t i * G.R) + G.h + 2 * G.C + k) :
      At G t (i + 1, b, k + 1) r (6 * G.m + 2 + G.off t i + a)
  | tuftO (i a k b r : ℕ) (hi : i < 3 * G.m) (hτ : t i * G.R + G.R ≤ G.Q)
      (hoff : G.off t i + (G.A i + 1) ≤ G.C) (ha : a < G.A i) (hk : k < G.h)
      (hb : b + i = G.L + (2 * a + 1))
      (hr : r + (2 * a + 1) + (k + 1) = G.D + 4 * (t i * G.R) + G.h + 2 * G.C) :
      At G t (i + 1, b, k + 1) r (6 * G.m + 2 + G.off t i + a)

variable {G : Geo} {t : ℕ → ℕ}

-- The linear relations between the sizes, without truncated subtraction.
private theorem Ok.facts' (hG : G.Ok) : 3 * G.m + 3 ≤ G.h ∧ G.R = G.h + G.C ∧ G.R ≤ G.Q ∧
    G.D = 4 * G.Q ∧ G.H₀ + G.C = 2 * G.Q ∧ G.L + 3 * G.h + 2 * G.C = G.D + 3 ∧
    G.K = G.C + 6 * G.m + 1 ∧ 1 ≤ G.m := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts
  exact ⟨hh, hR, hRQ, hD, by omega, by omega, hK, hm⟩

private theorem off_le (ht : ∀ i < 3 * G.m, t i < G.m)
    (hC : ∀ τ < G.m, (∑ j ∈ Finset.range (3 * G.m), if t j = τ then G.A j + 1 else 0) ≤ G.C)
    {i : ℕ} (hi : i < 3 * G.m) : G.off t i + (G.A i + 1) ≤ G.C := by
  refine le_trans ?_ (hC _ (ht i hi))
  have h : G.off t i + (G.A i + 1) =
      ∑ j ∈ Finset.range (i + 1), if t j = t i then G.A j + 1 else 0 := by
    rw [Finset.sum_range_succ, ite_eq_left rfl]
    rfl
  rw [h]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hi)

private theorem off_sep {i j : ℕ} (hij : i < j) (h : t i = t j) :
    G.off t i + (G.A i + 1) ≤ G.off t j := by
  have h' : G.off t i + (G.A i + 1) =
      ∑ l ∈ Finset.range (i + 1), if t l = t j then G.A l + 1 else 0 := by
    rw [Finset.sum_range_succ, ite_eq_left h, off, h]
  rw [h']
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hij)

-- Two items of one bin take disjoint blocks of columns.
private theorem off_disjoint {i j a b : ℕ} (hij : i ≠ j) (ht : t i = t j)
    (h : G.off t i + a = G.off t j + b) (ha : a ≤ G.A i) (hb : b ≤ G.A j) : False := by
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have := off_sep (G := G) hlt ht
    omega
  · have := off_sep (G := G) hlt ht.symm
    omega

-- Rows in the blocks of `4 * R` rows of the right half determine their block.
private theorem sep {τ τ' x x' : ℕ} (h : 4 * (τ * G.R) + x = 4 * (τ' * G.R) + x')
    (hx : x < 4 * G.R) (hx' : x' < 4 * G.R) : τ = τ' ∧ x = x' := by
  rcases lt_trichotomy τ τ' with hlt | rfl | hlt
  · have := mul_R_lt (G := G) hlt
    omega
  · omega
  · have := mul_R_lt (G := G) hlt
    omega

private theorem wall_sep {τ τ' u u' : ℕ} (h : G.wall τ + u = G.wall τ' + u')
    (hu : u < 2 * G.C) (hu' : u' < 2 * G.C) : τ = τ' := by
  have h₁ := wall_eq (G := G) τ
  have h₂ := wall_eq (G := G) τ'
  have hR : G.R = G.h + G.C := rfl
  exact (sep (G := G) (x := 2 * G.R + G.h + u) (x' := 2 * G.R + G.h + u') (by omega) (by omega)
    (by omega)).1

-- Rows of a wall and rows of a bin never meet.
private theorem wall_item {τ i x x' : ℕ} (hr : 4 * (τ * G.R) + x = 4 * (t i * G.R) + x')
    (hx : 2 * G.R ≤ x) (hx4 : x < 4 * G.R) (hx' : x' < 2 * G.R) : False := by
  have := sep (G := G) hr hx4 (by omega)
  omega

-- Two items meeting in a row and a column are the same item.
private theorem item_item {i i' x x' a a' : ℕ} (hr : 4 * (t i * G.R) + x = 4 * (t i' * G.R) + x')
    (hx : x < 2 * G.R) (hx' : x' < 2 * G.R) (hc : G.off t i + a = G.off t i' + a')
    (ha : a ≤ G.A i) (ha' : a' ≤ G.A i') : i = i' := by
  by_contra hii
  obtain ⟨h₁, -⟩ := sep (G := G) hr (by omega) (by omega)
  exact off_disjoint hii h₁ hc ha ha'

private theorem exists_at (hG : G.Ok) (ht : ∀ i < 3 * G.m, t i < G.m)
    (hC : ∀ τ < G.m, (∑ j ∈ Finset.range (3 * G.m), if t j = τ then G.A j + 1 else 0) ≤ G.C)
    {v : Lbl} (hv : v ∈ G.verts) : ∃ p : ℕ × ℕ, At G t v p.1 p.2 ∧ p.2 < G.K := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts'
  cases view_of_mem hG hv with
  | back b hb => exact ⟨(_, _), .back b, (by omega : 0 < G.K)⟩
  | left u k hu hk =>
    obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' u
    · exact ⟨(_, _), .leftE a k (G.H₀ + 2 * a - (k + 1)) (by omega) hk (by omega),
        (by omega : 6 * G.m + 1 + a < G.K)⟩
    · exact ⟨(_, _), .leftO a k (by omega) hk, (by omega : 6 * G.m + 1 + a < G.K)⟩
  | wall τ u k hτ hu hk =>
    have h₁ := mul_R_le (G := G) hτ
    have h₂ := wall_eq (G := G) τ
    obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' u
    · exact ⟨(_, _), .wallE τ a k (G.wall τ + 2 * a - (k + 1)) h₂ h₁ (by omega) hk (by omega),
        (by omega : 6 * G.m + 1 + a < G.K)⟩
    · exact ⟨(_, _), .wallO τ a k h₂ h₁ (by omega) hk, (by omega : 6 * G.m + 1 + a < G.K)⟩
  | str i b hi hb =>
    have h₁ := mul_R_le (G := G) (ht i hi)
    by_cases h : i + b + G.h ≤ 2 * G.Q + 2 * (t i * G.R) + 1
    · exact ⟨(_, _), .out i b hi h₁ (by omega) h, (by omega : 1 + 2 * i < G.K)⟩
    · exact ⟨(_, _), .ret i b (G.D + 2 * (2 * G.Q + 2 * (t i * G.R) + 1) + 1 - 2 * G.h - i - b)
        hi h₁ (by omega) (by omega) (by omega), (by omega : 2 + 2 * i < G.K)⟩
  | blob i e hi he =>
    have h₁ := mul_R_le (G := G) (ht i hi)
    have h₂ := off_le ht hC hi
    exact ⟨(_, _), .blob i e _ (G.D + 4 * (t i * G.R) + G.h + 2 * G.C - e) hi h₁ h₂ he
      (by omega) (by omega), (by omega : 6 * G.m + 1 + G.off t i < G.K)⟩
  | tuft i e k hi he hk =>
    have h₁ := mul_R_le (G := G) (ht i hi)
    have h₂ := off_le ht hC hi
    obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' e
    · exact ⟨(_, _), .tuftE i a k _ (G.D + 4 * (t i * G.R) + G.h + 2 * G.C + k - 2 * a) hi h₁ h₂
        (by omega) hk (by omega) (by omega), (by omega : 6 * G.m + 2 + G.off t i + a < G.K)⟩
    · exact ⟨(_, _), .tuftO i a k _ (G.D + 4 * (t i * G.R) + G.h + 2 * G.C - (2 * a + 1) - (k + 1))
        hi h₁ h₂ (by omega) hk (by omega) (by omega),
        (by omega : 6 * G.m + 2 + G.off t i + a < G.K)⟩

-- The parent of a vertex sits in the same row, or in a neighboring row and not further right
-- than its child when it lies below it.
private theorem at_par (hG : G.Ok) {v : Lbl} {r c : ℕ} (hv : At G t v r c)
    (h₀ : v ≠ (0, 0, 0)) : ∃ r' c', At G t (G.par v) r' c' ∧
      (r = r' ∨ (r = r' + 1 ∧ c ≤ c') ∨ (r' = r + 1 ∧ c' ≤ c)) := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts'
  cases hv with
  | back =>
    cases r with
    | zero => exact absurd rfl h₀
    | succ b => exact ⟨b, 0, .back b, by omega⟩
  | leftE a k r ha hk hr =>
    cases k with
    | zero => exact ⟨_, _, .back (G.H₀ + 2 * a), by omega⟩
    | succ k => exact ⟨_, _, .leftE a k (r + 1) ha (by omega) (by omega), by omega⟩
  | leftO a k ha hk =>
    cases k with
    | zero => exact ⟨_, _, .back (G.H₀ + (2 * a + 1)), by omega⟩
    | succ k => exact ⟨_, _, .leftO a k ha (by omega), by omega⟩
  | wallE τ a k r hw hτ ha hk hr =>
    cases k with
    | zero => exact ⟨_, _, .back (G.wall τ + 2 * a), by omega⟩
    | succ k => exact ⟨_, _, .wallE τ a k (r + 1) hw hτ ha (by omega) (by omega), by omega⟩
  | wallO τ a k hw hτ ha hk =>
    cases k with
    | zero => exact ⟨_, _, .back (G.wall τ + (2 * a + 1)), by omega⟩
    | succ k => exact ⟨_, _, .wallO τ a k hw hτ ha (by omega), by omega⟩
  | out i b hi hτ hb hT =>
    cases b with
    | zero => exact ⟨_, _, .back (G.D + i), by omega⟩
    | succ b => exact ⟨_, _, .out i b hi hτ (by omega) (by omega), by omega⟩
  | ret i b r hi hτ hb hT hr =>
    cases b with
    | zero => exfalso; omega
    | succ b =>
      by_cases hb' : i + b + G.h ≤ 2 * G.Q + 2 * (t i * G.R) + 1
      · exact ⟨_, _, .out i b hi hτ (by omega) hb', by omega⟩
      · exact ⟨_, _, .ret i b (r + 1) hi hτ (by omega) (by omega) (by omega), by omega⟩
  | blob i e b r hi hτ hoff he hb hr =>
    cases b with
    | zero => exfalso; omega
    | succ b =>
      cases e with
      | zero =>
        exact ⟨_, _, .ret i b (r + 1) hi hτ (by omega) (by omega) (by omega), by omega⟩
      | succ e => exact ⟨_, _, .blob i e b (r + 1) hi hτ hoff (by omega) (by omega) (by omega),
          by omega⟩
  | tuftE i a k b r hi hτ hoff ha hk hb hr =>
    cases k with
    | zero => exact ⟨_, _, .blob i (2 * a) b r hi hτ hoff (by omega) hb (by omega), by omega⟩
    | succ k => exact ⟨_, _, .tuftE i a k b (r - 1) hi hτ hoff ha (by omega) hb (by omega),
        by omega⟩
  | tuftO i a k b r hi hτ hoff ha hk hb hr =>
    cases k with
    | zero => exact ⟨_, _, .blob i (2 * a + 1) b (r + 1) hi hτ hoff (by omega) hb (by omega),
        by omega⟩
    | succ k => exact ⟨_, _, .tuftO i a k b (r + 1) hi hτ hoff ha (by omega) hb (by omega),
        by omega⟩

-- A vertex has only one place.
private theorem At.unique (hG : G.Ok) {v w : Lbl} {r c r' c' : ℕ} (hv : At G t v r c)
    (hw : At G t w r' c') (h : v = w) : r = r' ∧ c = c' := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts'
  cases hv <;> cases hw <;> simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h <;>
    obtain ⟨h₁, h₂, h₃⟩ := h <;> subst_vars <;>
    first
    | omega
    | (have e := wall_sep (G := G) h₂ (by omega) (by omega); subst e; omega)

private theorem inj_back (hG : G.Ok) (b : ℕ) {w : Lbl} {r' c' : ℕ} (hw : At G t w r' c')
    (hr : b = r') (hc : 0 = c') : (0, b, 0) = w := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts'
  cases hw <;> (rw [Prod.mk.injEq, Prod.mk.injEq]; omega)

private theorem inj_leftE (hG : G.Ok) {a k r : ℕ} (ha : a < G.C) (hk : k < G.H₀)
    (hr₀ : r + (k + 1) = G.H₀ + 2 * a) {w : Lbl} {r' c' : ℕ} (hw : At G t w r' c')
    (hr : r = r') (hc : 6 * G.m + 1 + a = c') : (0, G.H₀ + 2 * a, k + 1) = w := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts'
  cases hw <;> (rw [Prod.mk.injEq, Prod.mk.injEq]; omega)

private theorem inj_leftO (hG : G.Ok) {a k : ℕ} (ha : a < G.C) (hk : k < G.H₀) {w : Lbl}
    {r' c' : ℕ} (hw : At G t w r' c') (hr : G.H₀ + (2 * a + 1) + k = r')
    (hc : 6 * G.m + 1 + a = c') : (0, G.H₀ + (2 * a + 1), k + 1) = w := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts'
  cases hw <;> (rw [Prod.mk.injEq, Prod.mk.injEq]; omega)

private theorem inj_out (hG : G.Ok) {i b : ℕ} (hi : i < 3 * G.m) {w : Lbl} {r' c' : ℕ}
    (hw : At G t w r' c') (hr : G.D + i + b = r') (hc : 1 + 2 * i = c') : (i + 1, b, 0) = w := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts'
  cases hw <;> (rw [Prod.mk.injEq, Prod.mk.injEq]; omega)

private theorem inj_ret (hG : G.Ok) {i b r : ℕ} (hi : i < 3 * G.m)
    (hr₀ : r + i + b + 2 * G.h = G.D + 2 * (2 * G.Q + 2 * (t i * G.R) + 1) + 1) {w : Lbl}
    {r' c' : ℕ} (hw : At G t w r' c') (hr : r = r') (hc : 2 + 2 * i = c') :
    (i + 1, b, 0) = w := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts'
  cases hw
  case ret i' b' hi' hτ' hb' hT' hr' =>
    obtain rfl : i = i' := by omega
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  all_goals (rw [Prod.mk.injEq, Prod.mk.injEq]; omega)

private theorem inj_wallE (hG : G.Ok) {τ a k r : ℕ}
    (hw₀ : G.wall τ = G.D + 4 * (τ * G.R) + 2 * G.R + G.h) (ha : a < G.C) (hk : k < G.h)
    (hr₀ : r + (k + 1) = G.wall τ + 2 * a) {w : Lbl} {r' c' : ℕ} (hw : At G t w r' c')
    (hr : r = r') (hc : 6 * G.m + 1 + a = c') : (0, G.wall τ + 2 * a, k + 1) = w := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts'
  cases hw
  case wallE τ' a' k' hw' hτ' ha' hk' hr' =>
    obtain ⟨rfl, -⟩ := sep (G := G) (τ := τ) (τ' := τ') (x := 2 * G.R + G.h + 2 * a - (k + 1))
      (x' := 2 * G.R + G.h + 2 * a' - (k' + 1)) (by omega) (by omega) (by omega)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  case wallO τ' a' k' hw' hτ' ha' hk' =>
    obtain ⟨rfl, -⟩ := sep (G := G) (τ := τ) (τ' := τ') (x := 2 * G.R + G.h + 2 * a - (k + 1))
      (x' := 2 * G.R + G.h + (2 * a' + 1) + k') (by omega) (by omega) (by omega)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  case blob i' e' b' hi' hτ' hoff' he' hb' hr' =>
    exact (wall_item (G := G) (t := t) (τ := τ) (i := i') (x := 2 * G.R + G.h + 2 * a - (k + 1))
      (x' := G.h + 2 * G.C - e') (by omega) (by omega) (by omega) (by omega)).elim
  case tuftE i' a' k' b' hi' hτ' hoff' ha' hk' hb' hr' =>
    exact (wall_item (G := G) (t := t) (τ := τ) (i := i') (x := 2 * G.R + G.h + 2 * a - (k + 1))
      (x' := G.h + 2 * G.C + k' - 2 * a') (by omega) (by omega) (by omega) (by omega)).elim
  case tuftO i' a' k' b' hi' hτ' hoff' ha' hk' hb' hr' =>
    exact (wall_item (G := G) (t := t) (τ := τ) (i := i') (x := 2 * G.R + G.h + 2 * a - (k + 1))
      (x' := G.h + 2 * G.C - (2 * a' + 1) - (k' + 1)) (by omega) (by omega) (by omega)
      (by omega)).elim
  all_goals (rw [Prod.mk.injEq, Prod.mk.injEq]; omega)

private theorem inj_wallO (hG : G.Ok) {τ a k : ℕ}
    (hw₀ : G.wall τ = G.D + 4 * (τ * G.R) + 2 * G.R + G.h) (ha : a < G.C) (hk : k < G.h)
    {w : Lbl} {r' c' : ℕ} (hw : At G t w r' c') (hr : G.wall τ + (2 * a + 1) + k = r')
    (hc : 6 * G.m + 1 + a = c') : (0, G.wall τ + (2 * a + 1), k + 1) = w := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts'
  cases hw
  case wallE τ' a' k' hw' hτ' ha' hk' hr' =>
    obtain ⟨rfl, -⟩ := sep (G := G) (τ := τ) (τ' := τ') (x := 2 * G.R + G.h + (2 * a + 1) + k)
      (x' := 2 * G.R + G.h + 2 * a' - (k' + 1)) (by omega) (by omega) (by omega)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  case wallO τ' a' k' hw' hτ' ha' hk' =>
    obtain ⟨rfl, -⟩ := sep (G := G) (τ := τ) (τ' := τ') (x := 2 * G.R + G.h + (2 * a + 1) + k)
      (x' := 2 * G.R + G.h + (2 * a' + 1) + k') (by omega) (by omega) (by omega)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  case blob i' e' b' hi' hτ' hoff' he' hb' hr' =>
    exact (wall_item (G := G) (t := t) (τ := τ) (i := i') (x := 2 * G.R + G.h + (2 * a + 1) + k)
      (x' := G.h + 2 * G.C - e') (by omega) (by omega) (by omega) (by omega)).elim
  case tuftE i' a' k' b' hi' hτ' hoff' ha' hk' hb' hr' =>
    exact (wall_item (G := G) (t := t) (τ := τ) (i := i') (x := 2 * G.R + G.h + (2 * a + 1) + k)
      (x' := G.h + 2 * G.C + k' - 2 * a') (by omega) (by omega) (by omega) (by omega)).elim
  case tuftO i' a' k' b' hi' hτ' hoff' ha' hk' hb' hr' =>
    exact (wall_item (G := G) (t := t) (τ := τ) (i := i') (x := 2 * G.R + G.h + (2 * a + 1) + k)
      (x' := G.h + 2 * G.C - (2 * a' + 1) - (k' + 1)) (by omega) (by omega) (by omega)
      (by omega)).elim
  all_goals (rw [Prod.mk.injEq, Prod.mk.injEq]; omega)

private theorem inj_blob (hG : G.Ok) {i e b r : ℕ} (hi : i < 3 * G.m)
    (hoff : G.off t i + (G.A i + 1) ≤ G.C) (he : e < 2 * G.A i) (hb : b + i = G.L + e)
    (hr₀ : r + e = G.D + 4 * (t i * G.R) + G.h + 2 * G.C) {w : Lbl} {r' c' : ℕ}
    (hw : At G t w r' c') (hr : r = r') (hc : 6 * G.m + 1 + G.off t i = c') :
    (i + 1, b, 0) = w := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts'
  cases hw
  case wallE τ' a' k' hw' hτ' ha' hk' hr' =>
    exact (wall_item (G := G) (t := t) (τ := τ') (i := i) (x := 2 * G.R + G.h + 2 * a' - (k' + 1))
      (x' := G.h + 2 * G.C - e) (by omega) (by omega) (by omega) (by omega)).elim
  case wallO τ' a' k' hw' hτ' ha' hk' =>
    exact (wall_item (G := G) (t := t) (τ := τ') (i := i) (x := 2 * G.R + G.h + (2 * a' + 1) + k')
      (x' := G.h + 2 * G.C - e) (by omega) (by omega) (by omega) (by omega)).elim
  case blob i' e' b' hi' hτ' hoff' he' hb' hr' =>
    obtain rfl := item_item (G := G) (t := t) (i := i) (i' := i') (x := G.h + 2 * G.C - e)
      (x' := G.h + 2 * G.C - e') (a := 0) (a' := 0) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  case tuftE i' a' k' b' hi' hτ' hoff' ha' hk' hb' hr' =>
    obtain rfl := item_item (G := G) (t := t) (i := i) (i' := i') (x := G.h + 2 * G.C - e)
      (x' := G.h + 2 * G.C + k' - 2 * a') (a := 0) (a' := 1 + a') (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  case tuftO i' a' k' b' hi' hτ' hoff' ha' hk' hb' hr' =>
    obtain rfl := item_item (G := G) (t := t) (i := i) (i' := i') (x := G.h + 2 * G.C - e)
      (x' := G.h + 2 * G.C - (2 * a' + 1) - (k' + 1)) (a := 0) (a' := 1 + a') (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  all_goals (rw [Prod.mk.injEq, Prod.mk.injEq]; omega)

private theorem inj_tuftE (hG : G.Ok) {i a k b r : ℕ} (hi : i < 3 * G.m)
    (hoff : G.off t i + (G.A i + 1) ≤ G.C) (ha : a < G.A i) (hk : k < G.h)
    (hb : b + i = G.L + 2 * a) (hr₀ : r + 2 * a = G.D + 4 * (t i * G.R) + G.h + 2 * G.C + k)
    {w : Lbl} {r' c' : ℕ} (hw : At G t w r' c') (hr : r = r')
    (hc : 6 * G.m + 2 + G.off t i + a = c') : (i + 1, b, k + 1) = w := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts'
  cases hw
  case wallE τ' a' k' hw' hτ' ha' hk' hr' =>
    exact (wall_item (G := G) (t := t) (τ := τ') (i := i) (x := 2 * G.R + G.h + 2 * a' - (k' + 1))
      (x' := G.h + 2 * G.C + k - 2 * a) (by omega) (by omega) (by omega) (by omega)).elim
  case wallO τ' a' k' hw' hτ' ha' hk' =>
    exact (wall_item (G := G) (t := t) (τ := τ') (i := i) (x := 2 * G.R + G.h + (2 * a' + 1) + k')
      (x' := G.h + 2 * G.C + k - 2 * a) (by omega) (by omega) (by omega) (by omega)).elim
  case blob i' e' b' hi' hτ' hoff' he' hb' hr' =>
    obtain rfl := item_item (G := G) (t := t) (i := i) (i' := i') (x := G.h + 2 * G.C + k - 2 * a)
      (x' := G.h + 2 * G.C - e') (a := 1 + a) (a' := 0) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  case tuftE i' a' k' b' hi' hτ' hoff' ha' hk' hb' hr' =>
    obtain rfl := item_item (G := G) (t := t) (i := i) (i' := i') (x := G.h + 2 * G.C + k - 2 * a)
      (x' := G.h + 2 * G.C + k' - 2 * a') (a := 1 + a) (a' := 1 + a') (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  case tuftO i' a' k' b' hi' hτ' hoff' ha' hk' hb' hr' =>
    obtain rfl := item_item (G := G) (t := t) (i := i) (i' := i') (x := G.h + 2 * G.C + k - 2 * a)
      (x' := G.h + 2 * G.C - (2 * a' + 1) - (k' + 1)) (a := 1 + a) (a' := 1 + a') (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  all_goals (rw [Prod.mk.injEq, Prod.mk.injEq]; omega)

private theorem inj_tuftO (hG : G.Ok) {i a k b r : ℕ} (hi : i < 3 * G.m)
    (hoff : G.off t i + (G.A i + 1) ≤ G.C) (ha : a < G.A i) (hk : k < G.h)
    (hb : b + i = G.L + (2 * a + 1))
    (hr₀ : r + (2 * a + 1) + (k + 1) = G.D + 4 * (t i * G.R) + G.h + 2 * G.C) {w : Lbl}
    {r' c' : ℕ} (hw : At G t w r' c') (hr : r = r') (hc : 6 * G.m + 2 + G.off t i + a = c') :
    (i + 1, b, k + 1) = w := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts'
  cases hw
  case wallE τ' a' k' hw' hτ' ha' hk' hr' =>
    exact (wall_item (G := G) (t := t) (τ := τ') (i := i) (x := 2 * G.R + G.h + 2 * a' - (k' + 1))
      (x' := G.h + 2 * G.C - (2 * a + 1) - (k + 1)) (by omega) (by omega) (by omega)
      (by omega)).elim
  case wallO τ' a' k' hw' hτ' ha' hk' =>
    exact (wall_item (G := G) (t := t) (τ := τ') (i := i) (x := 2 * G.R + G.h + (2 * a' + 1) + k')
      (x' := G.h + 2 * G.C - (2 * a + 1) - (k + 1)) (by omega) (by omega) (by omega)
      (by omega)).elim
  case blob i' e' b' hi' hτ' hoff' he' hb' hr' =>
    obtain rfl := item_item (G := G) (t := t) (i := i) (i' := i')
      (x := G.h + 2 * G.C - (2 * a + 1) - (k + 1))
      (x' := G.h + 2 * G.C - e') (a := 1 + a) (a' := 0) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  case tuftE i' a' k' b' hi' hτ' hoff' ha' hk' hb' hr' =>
    obtain rfl := item_item (G := G) (t := t) (i := i) (i' := i')
      (x := G.h + 2 * G.C - (2 * a + 1) - (k + 1))
      (x' := G.h + 2 * G.C + k' - 2 * a') (a := 1 + a) (a' := 1 + a') (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  case tuftO i' a' k' b' hi' hτ' hoff' ha' hk' hb' hr' =>
    obtain rfl := item_item (G := G) (t := t) (i := i) (i' := i')
      (x := G.h + 2 * G.C - (2 * a + 1) - (k + 1))
      (x' := G.h + 2 * G.C - (2 * a' + 1) - (k' + 1)) (a := 1 + a) (a' := 1 + a') (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  all_goals (rw [Prod.mk.injEq, Prod.mk.injEq]; omega)

-- Two vertices never share a place.
private theorem at_inj (hG : G.Ok) {v w : Lbl} {r c r' c' : ℕ} (hv : At G t v r c)
    (hw : At G t w r' c') (hr : r = r') (hc : c = c') : v = w := by
  cases hv with
  | back => exact inj_back hG _ hw hr hc
  | leftE a k r ha hk hr₀ => exact inj_leftE hG ha hk hr₀ hw hr hc
  | leftO a k ha hk => exact inj_leftO hG ha hk hw hr hc
  | wallE τ a k r hw₀ hτ ha hk hr₀ => exact inj_wallE hG hw₀ ha hk hr₀ hw hr hc
  | wallO τ a k hw₀ hτ ha hk => exact inj_wallO hG hw₀ ha hk hw hr hc
  | out i b hi hτ hb hT => exact inj_out hG hi hw hr hc
  | ret i b r hi hτ hb hT hr₀ => exact inj_ret hG hi hr₀ hw hr hc
  | blob i e b r hi hτ hoff he hb hr₀ => exact inj_blob hG hi hoff he hb hr₀ hw hr hc
  | tuftE i a k b r hi hτ hoff ha hk hb hr₀ => exact inj_tuftE hG hi hoff ha hk hb hr₀ hw hr hc
  | tuftO i a k b r hi hτ hoff ha hk hb hr₀ => exact inj_tuftO hG hi hoff ha hk hb hr₀ hw hr hc

private theorem feasible_of_packing (hG : G.Ok) (t : ℕ → ℕ) (ht : ∀ i < 3 * G.m, t i < G.m)
    (hC : ∀ τ < G.m, (∑ j ∈ Finset.range (3 * G.m), if t j = τ then G.A j + 1 else 0) ≤ G.C) :
    Bandwidth.BandwidthFeasible G.inst := by
  have hex : ∀ v, ∃ p : ℕ × ℕ, v ∈ G.verts → At G t v p.1 p.2 ∧ p.2 < G.K := fun v => by
    by_cases hv : v ∈ G.verts
    · obtain ⟨p, hp⟩ := exists_at hG ht hC hv
      exact ⟨p, fun _ => hp⟩
    · exact ⟨(0, 0), fun h => absurd h hv⟩
  choose p hp using hex
  have hK : 0 < G.K := by
    change 0 < G.C + 6 * G.m + 1
    omega
  refine feasible_of_layout (nodup_labels _ _ _) (fun v => G.K * (p v).1 + (p v).2)
    (fun v hv w hw h => ?_) fun v hv h₀ => ?_
  · obtain ⟨h₁, h₂⟩ := hp v hv
    obtain ⟨h₃, h₄⟩ := hp w hw
    have hc : (p v).2 = (p w).2 := by
      have := congrArg (· % G.K) h
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt h₂, Nat.mod_eq_of_lt h₄] using this
    have hr : (p v).1 = (p w).1 := by
      rw [hc] at h
      exact Nat.eq_of_mul_eq_mul_left hK (Nat.add_right_cancel h)
    exact at_inj hG h₁ h₃ hr hc
  · obtain ⟨h₁, h₂⟩ := hp v hv
    obtain ⟨h₃, h₄⟩ := hp _ (par_mem hG hv)
    obtain ⟨r', c', h₅, h₆⟩ := at_par hG h₁ h₀
    obtain ⟨e₁, e₂⟩ := At.unique hG h₅ h₃ rfl
    subst e₁ e₂
    rcases h₆ with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h]
      omega
    · rw [h, Nat.mul_add, Nat.mul_one]
      omega
    · rw [h, Nat.mul_add, Nat.mul_one]
      omega

end Geo

/-! ### From a layout to a packing -/

namespace Geo

-- The positions `f` of the vertices in an ordering of bandwidth at most `K` whose last position
-- is `N`.
private structure Pos (G : Geo) (f : Lbl → ℕ) (N : ℕ) : Prop where
  le : ∀ v ∈ G.verts, f v ≤ N
  inj : ∀ v ∈ G.verts, ∀ w ∈ G.verts, f v = f w → v = w
  near : ∀ v ∈ G.verts, v ≠ (0, 0, 0) → f v ≤ f (G.par v) + G.K ∧ f (G.par v) ≤ f v + G.K
  first : ∃ v ∈ G.verts, f v = 0
  last : ∃ v ∈ G.verts, f v = N

-- Positions that differ by at most `c` times the bandwidth.
private def Within (G : Geo) (f : Lbl → ℕ) (c : ℕ) (v w : Lbl) : Prop :=
  f v ≤ f w + c * G.K ∧ f w ≤ f v + c * G.K

variable {G : Geo} {f : Lbl → ℕ} {N : ℕ}

private theorem Within.refl (v : Lbl) : Within G f 0 v v := ⟨by omega, by omega⟩

private theorem Within.symm {c : ℕ} {v w : Lbl} (h : Within G f c v w) : Within G f c w v :=
  ⟨h.2, h.1⟩

private theorem Within.trans {c c' : ℕ} {v w x : Lbl} (h : Within G f c v w)
    (h' : Within G f c' w x) : Within G f (c + c') v x := by
  have e := Nat.add_mul c c' G.K
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₃, h₄⟩ := h'
  exact ⟨by omega, by omega⟩

private theorem Within.mono {c c' : ℕ} {v w : Lbl} (h : Within G f c v w) (hc : c ≤ c') :
    Within G f c' v w := by
  have e := Nat.mul_le_mul_right G.K hc
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨by omega, by omega⟩

private theorem Pos.reflect (h : Pos G f N) : Pos G (fun v => N - f v) N where
  le v _ := Nat.sub_le _ _
  inj v hv w hw e := h.inj v hv w hw (by
    have h₁ := h.le v hv
    have h₂ := h.le w hw
    omega)
  near v hv h₀ := by
    have h₁ := h.near v hv h₀
    omega
  first := by
    obtain ⟨v, hv, e⟩ := h.last
    exact ⟨v, hv, by omega⟩
  last := by
    obtain ⟨v, hv, e⟩ := h.first
    exact ⟨v, hv, by omega⟩

private theorem Pos.within_par (h : Pos G f N) {v : Lbl} (hv : v ∈ G.verts)
    (h₀ : v ≠ (0, 0, 0)) : Within G f 1 v (G.par v) := by
  have h₁ := h.near v hv h₀
  exact ⟨by omega, by omega⟩

private theorem Pos.within_hair (hG : G.Ok) (h : Pos G f N) (i b : ℕ) :
    ∀ k, (i, b, k) ∈ G.verts → Within G f k (i, b, k) (i, b, 0)
  | 0, _ => .refl _
  | k + 1, hv => by
    have h₁ := h.within_par hv (by simp)
    have h₂ := h.within_hair hG i b k (par_mem hG hv)
    exact (h₁.trans h₂).mono (by omega)

private theorem Pos.within_path (hG : G.Ok) (h : Pos G f N) (i b : ℕ) :
    ∀ d, (i, b + d, 0) ∈ G.verts → Within G f d (i, b + d, 0) (i, b, 0)
  | 0, _ => .refl _
  | d + 1, hv => by
    have h₁ := h.within_par hv (by simp)
    have h₂ := h.within_path hG i b d (par_mem hG hv)
    exact (h₁.trans h₂).mono (by omega)

private theorem base_mem {i b k : ℕ} (hv : (i, b, k) ∈ G.verts) :
    (i, b, 0) ∈ G.verts := by
  have h := mem_labels.1 hv
  exact mem_labels.2 ⟨h.1, h.2.1, Nat.zero_le _⟩

private theorem Pos.within_two (hG : G.Ok) (h : Pos G f N) {i b k b' k' c : ℕ}
    (hv : (i, b, k) ∈ G.verts) (hw : (i, b', k') ∈ G.verts)
    (hc : k + k' + (b - b') + (b' - b) ≤ c) : Within G f c (i, b, k) (i, b', k') := by
  have h₁ := h.within_hair hG i b k hv
  have h₂ := h.within_hair hG i b' k' hw
  rcases le_total b b' with hb | hb
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
    have h₃ := h.within_path hG i b d (base_mem hw)
    exact ((h₁.trans h₃.symm).trans h₂.symm).mono (by omega)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
    have h₃ := h.within_path hG i b' d (base_mem hv)
    exact ((h₁.trans h₃).trans h₂.symm).mono (by omega)

private theorem back_mem (hG : G.Ok) {b : ℕ} (hb : b ≤ 2 * G.D) : (0, b, 0) ∈ G.verts :=
  mem_of_view hG (.back b hb)

-- The distance of the vertices of an item from the center.
private theorem Pos.within_item (hG : G.Ok) (h : Pos G f N) {i b k c : ℕ}
    (hv : (i + 1, b, k) ∈ G.verts) (hc : i + 1 + b + k ≤ c) :
    Within G f c (i + 1, b, k) (0, G.D, 0) := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts
  have hi := (mem_labels.1 hv).1
  have hv₀ : (i + 1, 0, 0) ∈ G.verts :=
    mem_labels.2 ⟨hi, Nat.lt_of_le_of_lt (Nat.zero_le _) (mem_labels.1 hv).2.1, Nat.zero_le _⟩
  have h₁ := h.within_two hG hv hv₀ (c := k + b) (by omega)
  have h₂ : Within G f 1 (i + 1, 0, 0) (0, G.D + i, 0) := h.within_par hv₀ (by simp)
  have h₃ := h.within_path hG 0 G.D i (back_mem hG (by omega))
  exact ((h₁.trans h₂).trans h₃).mono (by omega)

-- Every vertex is near the left end, near the right end, or closer to the center.
private theorem Pos.side (hG : G.Ok) (h : Pos G f N) {v : Lbl} (hv : v ∈ G.verts) :
    (∀ b, G.H₀ + 2 * G.C ≤ b → b ≤ 2 * G.D → Within G f b v (0, b, 0)) ∨
    (∀ b, b ≤ G.wall (G.m - 1) → Within G f (2 * G.D - b) v (0, b, 0)) ∨
    Within G f (G.D - G.h) v (0, G.D, 0) := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts
  have hw := wall_eq (G := G) (G.m - 1)
  have hQ : (G.m - 1) * G.R + G.R = G.Q := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    rfl
  have hv' := hv
  cases view_of_mem hG hv with
  | back b hb =>
    rcases lt_or_ge b (G.H₀ + 2 * G.C) with h₁ | h₁
    · exact .inl fun b₀ h₂ h₃ => h.within_two hG hv (back_mem hG h₃) (by omega)
    · rcases lt_or_ge b (G.wall (G.m - 1)) with h₂ | h₂
      · exact .inr (.inr (h.within_two hG hv (back_mem hG (by omega)) (by omega)))
      · exact .inr (.inl fun b₀ h₃ => h.within_two hG hv (back_mem hG (by omega)) (by omega))
  | left u k hu hk =>
    exact .inl fun b₀ h₂ h₃ => h.within_two hG hv (back_mem hG h₃) (by omega)
  | wall τ u k hτ hu hk =>
    have hw' := wall_eq (G := G) τ
    rcases Nat.lt_or_ge τ (G.m - 1) with h₁ | h₁
    · have h₂ := mul_R_lt (G := G) h₁
      exact .inr (.inr (h.within_two hG hv (back_mem hG (by omega)) (by omega)))
    · obtain rfl : τ = G.m - 1 := by omega
      exact .inr (.inl fun b₀ h₃ => h.within_two hG hv (back_mem hG (by omega)) (by omega))
  | str i b hi hb => exact .inr (.inr (h.within_item hG hv (by omega)))
  | blob i e hi he =>
    have := hG.A_le i
    exact .inr (.inr (h.within_item hG hv (by omega)))
  | tuft i e k hi he hk =>
    have := hG.A_le i
    exact .inr (.inr (h.within_item hG hv (by omega)))

-- The backbone between the two end walls lies stretched, from left to right.
private def Frame (G : Geo) (f : Lbl → ℕ) (N : ℕ) : Prop :=
  ∀ b, G.H₀ + 2 * G.C ≤ b → b ≤ G.wall (G.m - 1) →
    f (0, b, 0) ≤ b * G.K ∧ N ≤ f (0, b, 0) + (2 * G.D - b) * G.K

private theorem Pos.frame (hG : G.Ok) (h : Pos G f N) (hN : (2 * G.D - G.h) * G.K < N) :
    Frame G f N ∨ Frame G (fun v => N - f v) N := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts
  have hw := wall_eq (G := G) (G.m - 1)
  have hQ : (G.m - 1) * G.R + G.R = G.Q := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    rfl
  obtain ⟨x, hx, ex⟩ := h.first
  obtain ⟨y, hy, ey⟩ := h.last
  have hcenter : ∀ v ∈ G.verts, Within G f G.D v (0, G.D, 0) := by
    intro v hv
    rcases h.side hG hv with h₁ | h₁ | h₁
    · exact h₁ _ (by omega) (by omega)
    · exact (h₁ _ (by omega)).mono (by omega)
    · exact h₁.mono (by omega)
  have e₁ : (G.D - G.h) * G.K + G.D * G.K = (2 * G.D - G.h) * G.K := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hcx := hcenter x hx
  have hcy := hcenter y hy
  unfold Within at hcx hcy
  rcases h.side hG hx with hx' | hx' | hx'
  · rcases h.side hG hy with hy' | hy' | hy'
    · exfalso
      have h₁ := hx' (G.H₀ + 2 * G.C) le_rfl (by omega)
      have h₂ := hy' (G.H₀ + 2 * G.C) le_rfl (by omega)
      unfold Within at h₁ h₂
      have h₃ := Nat.mul_le_mul_right G.K (show 2 * (G.H₀ + 2 * G.C) ≤ 2 * G.D - G.h by omega)
      rw [Nat.mul_assoc] at h₃
      omega
    · refine .inl fun b hb hb' => ?_
      have h₁ := hx' b hb (by omega)
      have h₂ := hy' b hb'
      unfold Within at h₁ h₂
      exact ⟨by omega, by omega⟩
    · exfalso
      unfold Within at hy'
      omega
  · rcases h.side hG hy with hy' | hy' | hy'
    · refine .inr fun b hb hb' => ?_
      have h₁ := hx' b hb'
      have h₂ := hy' b hb (by omega)
      have h₃ := h.le _ (back_mem hG (show b ≤ 2 * G.D by omega))
      unfold Within at h₁ h₂
      simp only
      exact ⟨by omega, by omega⟩
    · exfalso
      have h₁ := hx' _ le_rfl
      have h₂ := hy' _ le_rfl
      unfold Within at h₁ h₂
      have h₃ := Nat.mul_le_mul_right G.K
        (show 2 * (2 * G.D - G.wall (G.m - 1)) ≤ 2 * G.D - G.h by omega)
      rw [Nat.mul_assoc] at h₃
      omega
    · exfalso
      unfold Within at hy'
      omega
  · exfalso
    unfold Within at hx'
    omega

-- The number of values of an injective map into a window.
private theorem card_add_le {ι : Type} [Fintype ι] (F : ι → ℕ) (hF : Function.Injective F)
    {a b s : ℕ} (ha : ∀ x, a ≤ F x + s) (hb : ∀ x, F x ≤ b) (hab : a ≤ b + 1 + s) :
    Fintype.card ι + a ≤ b + 1 + s := by
  classical
  have h : (Finset.univ.image F).card ≤ (Finset.Icc (a - s) b).card :=
    Finset.card_le_card fun x hx => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      have := ha y
      exact Finset.mem_Icc.2 ⟨by omega, hb y⟩
  rw [Finset.card_image_of_injective _ hF, Finset.card_univ, Nat.card_Icc] at h
  omega

-- Counting the hairs of two walls and of the items of bin `τ` in a window of positions.
private theorem Pos.count (h : Pos G f N) (t : ℕ → ℕ) {τ b₁ H₁ b₂ a b s : ℕ}
    (hb : b₁ + 2 * G.C ≤ b₂)
    (h₁ : ∀ u < 2 * G.C, ∀ k < H₁, (0, b₁ + u, k + 1) ∈ G.verts ∧
      a ≤ f (0, b₁ + u, k + 1) + s ∧ f (0, b₁ + u, k + 1) ≤ b)
    (h₂ : ∀ u < 2 * G.C, ∀ k < G.h, (0, b₂ + u, k + 1) ∈ G.verts ∧
      a ≤ f (0, b₂ + u, k + 1) + s ∧ f (0, b₂ + u, k + 1) ≤ b)
    (h₃ : ∀ i < 3 * G.m, t i = τ → ∀ e < 2 * G.A i, ∀ k < G.h,
      (i + 1, G.L - i + e, k + 1) ∈ G.verts ∧ a ≤ f (i + 1, G.L - i + e, k + 1) + s ∧
        f (i + 1, G.L - i + e, k + 1) ≤ b)
    (hab : a ≤ b + 1 + s) :
    2 * G.C * H₁ + 2 * G.C * G.h +
      (∑ i ∈ Finset.range (3 * G.m), if t i = τ then 2 * G.A i * G.h else 0) + a ≤
      b + 1 + s := by
  let ι := (Fin (2 * G.C) × Fin H₁) ⊕ (Fin (2 * G.C) × Fin G.h) ⊕
    (Σ i : Fin (3 * G.m), Fin (if t i.val = τ then 2 * G.A i.val else 0) × Fin G.h)
  let Φ : ι → Lbl
    | .inl (u, k) => (0, b₁ + u.val, k.val + 1)
    | .inr (.inl (u, k)) => (0, b₂ + u.val, k.val + 1)
    | .inr (.inr ⟨i, e, k⟩) => (i.val + 1, G.L - i.val + e.val, k.val + 1)
  have hin : ∀ (i : Fin (3 * G.m)) (e : Fin (if t i.val = τ then 2 * G.A i.val else 0)),
      t i.val = τ ∧ e.val < 2 * G.A i.val := by
    intro i e
    have he := e.isLt
    split at he
    · exact ⟨by assumption, he⟩
    · omega
  have hΦ : ∀ x, Φ x ∈ G.verts ∧ a ≤ f (Φ x) + s ∧ f (Φ x) ≤ b := by
    rintro (⟨u, k⟩ | ⟨u, k⟩ | ⟨i, e, k⟩)
    · exact h₁ _ u.isLt _ k.isLt
    · exact h₂ _ u.isLt _ k.isLt
    · exact h₃ _ i.isLt (hin i e).1 _ (hin i e).2 _ k.isLt
  have hinj : Function.Injective Φ := by
    rintro (⟨u, k⟩ | ⟨u, k⟩ | ⟨i, e, k⟩) (⟨u', k'⟩ | ⟨u', k'⟩ | ⟨i', e', k'⟩) hx <;>
      simp only [Φ, Prod.mk.injEq] at hx
    · obtain rfl : u = u' := Fin.ext (by omega)
      obtain rfl : k = k' := Fin.ext (by omega)
      rfl
    · have := u.isLt
      omega
    · omega
    · have := u'.isLt
      omega
    · obtain rfl : u = u' := Fin.ext (by omega)
      obtain rfl : k = k' := Fin.ext (by omega)
      rfl
    · omega
    · omega
    · omega
    · obtain rfl : i = i' := Fin.ext (by omega)
      obtain rfl : e = e' := Fin.ext (by omega)
      obtain rfl : k = k' := Fin.ext (by omega)
      rfl
  have key := card_add_le (fun x => f (Φ x))
    (fun x y hxy => hinj (h.inj _ (hΦ x).1 _ (hΦ y).1 hxy)) (fun x => (hΦ x).2.1)
    (fun x => (hΦ x).2.2) hab
  have hcard : Fintype.card ι = 2 * G.C * H₁ + (2 * G.C * G.h +
      ∑ i ∈ Finset.range (3 * G.m), if t i = τ then 2 * G.A i * G.h else 0) := by
    simp only [ι, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    rw [← Fin.sum_univ_eq_sum_range (fun i => if t i = τ then 2 * G.A i * G.h else 0)]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
  rw [hcard] at key
  omega

private theorem hairs_le_length (hG : G.Ok) :
    2 * G.C * G.H₀ + G.m * (2 * G.C * G.h) + (∑ i ∈ Finset.range (3 * G.m), 2 * G.A i * G.h) ≤
      G.verts.length := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts
  let ι := (Fin (2 * G.C) × Fin G.H₀) ⊕ (Fin G.m × Fin (2 * G.C) × Fin G.h) ⊕
    (Σ i : Fin (3 * G.m), Fin (2 * G.A i.val) × Fin G.h)
  let Φ : ι → Lbl
    | .inl (u, k) => (0, G.H₀ + u.val, k.val + 1)
    | .inr (.inl (τ, u, k)) => (0, G.wall τ.val + u.val, k.val + 1)
    | .inr (.inr ⟨i, e, k⟩) => (i.val + 1, G.L - i.val + e.val, k.val + 1)
  have hΦ : ∀ x, Φ x ∈ G.verts := by
    rintro (⟨u, k⟩ | ⟨τ, u, k⟩ | ⟨i, e, k⟩)
    · exact mem_of_view hG (.left _ _ u.isLt k.isLt)
    · exact mem_of_view hG (.wall _ _ _ τ.isLt u.isLt k.isLt)
    · exact mem_of_view hG (.tuft _ _ _ i.isLt e.isLt k.isLt)
  have hinj : Function.Injective Φ := by
    rintro (⟨u, k⟩ | ⟨τ, u, k⟩ | ⟨i, e, k⟩) (⟨u', k'⟩ | ⟨τ', u', k'⟩ | ⟨i', e', k'⟩) hx <;>
      simp only [Φ, Prod.mk.injEq] at hx
    · obtain rfl : u = u' := Fin.ext (by omega)
      obtain rfl : k = k' := Fin.ext (by omega)
      rfl
    · have := u.isLt
      have := wall_eq (G := G) τ'.val
      omega
    · omega
    · have := u'.isLt
      have := wall_eq (G := G) τ.val
      omega
    · have h₁ := u.isLt
      have h₂ := u'.isLt
      have h₃ := wall_eq (G := G) τ.val
      have h₄ := wall_eq (G := G) τ'.val
      obtain rfl : τ = τ' := by
        rcases lt_trichotomy τ.val τ'.val with hlt | heq | hlt
        · have := mul_R_lt (G := G) hlt
          omega
        · exact Fin.ext heq
        · have := mul_R_lt (G := G) hlt
          omega
      obtain rfl : u = u' := Fin.ext (by omega)
      obtain rfl : k = k' := Fin.ext (by omega)
      rfl
    · omega
    · omega
    · omega
    · obtain rfl : i = i' := Fin.ext (by omega)
      obtain rfl : e = e' := Fin.ext (by omega)
      obtain rfl : k = k' := Fin.ext (by omega)
      rfl
  have key := card_le_length Φ hinj G.verts hΦ
  have hcard : Fintype.card ι = 2 * G.C * G.H₀ + (G.m * (2 * G.C * G.h) +
      ∑ i ∈ Finset.range (3 * G.m), 2 * G.A i * G.h) := by
    simp only [ι, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    rw [← Fin.sum_univ_eq_sum_range (fun i => 2 * G.A i * G.h)]
  rw [hcard] at key
  omega

-- `σ` bounds the number of positions that are not used by hairs.
private theorem Pos.packing (hG : G.Ok) (h : Pos G f N) (hF : Frame G f N) {σ : ℕ}
    (hσ : 2 * G.D * G.K ≤ N + σ) :
    ∃ t : ℕ → ℕ, (∀ i < 3 * G.m, t i < G.m) ∧ ∀ τ < G.m,
      (2 * G.C * G.H₀ + 2 * G.C * G.h +
          (∑ i ∈ Finset.range (3 * G.m), if t i = τ then 2 * G.A i * G.h else 0) ≤
        (G.D + 4 * G.R) * G.K + 1 ∨
      4 * G.C * G.h + (∑ i ∈ Finset.range (3 * G.m), if t i = τ then 2 * G.A i * G.h else 0) ≤
        (6 * G.h + 8 * G.C) * G.K + 1 + σ) := by
  classical
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts
  have hQ : (G.m - 1) * G.R + G.R = G.Q := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    rfl
  have hwl := wall_eq (G := G) (G.m - 1)
  -- the upper end of the window of wall `τ`
  let hi : ℕ → ℕ := fun τ => (G.wall τ + (2 * G.C + G.h)) * G.K
  have hi_eq : ∀ τ, hi τ = G.wall τ * G.K + (2 * G.C + G.h) * G.K := fun τ => Nat.add_mul _ _ _
  have hwall : ∀ τ < G.m, ∀ u < 2 * G.C, ∀ k < G.h, (0, G.wall τ + u, k + 1) ∈ G.verts ∧
      G.wall τ * G.K ≤ f (0, G.wall τ + u, k + 1) + (σ + (2 * G.C + G.h) * G.K) ∧
        f (0, G.wall τ + u, k + 1) ≤ hi τ := by
    intro τ hτ u hu k hk
    have hv : (0, G.wall τ + u, k + 1) ∈ G.verts := mem_of_view hG (.wall τ u k hτ hu hk)
    have hw := wall_eq (G := G) τ
    have h₁ := Nat.mul_le_mul_right G.R (show τ ≤ G.m - 1 by omega)
    have h₂ := hF (G.wall τ) (by omega) (by omega)
    have h₃ := h.within_two hG hv (back_mem hG (show G.wall τ ≤ 2 * G.D by omega))
      (c := 2 * G.C + G.h) (by omega)
    have h₄ : (2 * G.D - G.wall τ) * G.K + G.wall τ * G.K = 2 * G.D * G.K := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have h₅ := hi_eq τ
    unfold Within at h₃
    exact ⟨hv, by omega, by omega⟩
  have hleft : ∀ u < 2 * G.C, ∀ k < G.H₀, (0, G.H₀ + u, k + 1) ∈ G.verts ∧
      0 ≤ f (0, G.H₀ + u, k + 1) + 0 ∧ f (0, G.H₀ + u, k + 1) ≤ hi 0 := by
    intro u hu k hk
    have hv : (0, G.H₀ + u, k + 1) ∈ G.verts := mem_of_view hG (.left u k hu hk)
    have hw := wall_eq (G := G) 0
    have h₂ := hF (G.H₀ + 2 * G.C) le_rfl (by omega)
    have h₃ := h.within_two hG hv (back_mem hG (show G.H₀ + 2 * G.C ≤ 2 * G.D by omega))
      (c := G.H₀ + 2 * G.C) (by omega)
    have h₄ : 2 * (G.H₀ + 2 * G.C) * G.K ≤ hi 0 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_assoc] at h₄
    unfold Within at h₃
    exact ⟨hv, by omega, by omega⟩
  have hlast : N ≤ hi (G.m - 1) := by
    have h₂ := hF (G.wall (G.m - 1)) (by omega) le_rfl
    have h₄ : (2 * G.D - G.wall (G.m - 1)) * G.K + G.wall (G.m - 1) * G.K = hi (G.m - 1) := by
      rw [← Nat.add_mul]
      change _ = (G.wall (G.m - 1) + (2 * G.C + G.h)) * G.K
      congr 1
      omega
    omega
  have hmem : ∀ i < 3 * G.m, ∀ e < 2 * G.A i, ∀ k < G.h, (i + 1, G.L - i + e, k + 1) ∈ G.verts :=
    fun i hi e he k hk => mem_of_view hG (.tuft i e k hi he hk)
  -- the bin of an item is the first one below whose right wall it lies
  let P : ℕ → ℕ → Prop := fun i τ =>
    ∀ e < 2 * G.A i, ∀ k < G.h, f (i + 1, G.L - i + e, k + 1) ≤ hi τ
  have hP : ∀ i < 3 * G.m, P i (G.m - 1) := fun i hi e he k hk =>
    (h.le _ (hmem i hi e he k hk)).trans hlast
  let t : ℕ → ℕ := fun i => if hi : ∃ τ, P i τ then Nat.find hi else 0
  have ht : ∀ i < 3 * G.m, P i (t i) ∧ t i ≤ G.m - 1 ∧ ∀ τ < t i, ¬P i τ := by
    intro i hi
    have hex : ∃ τ, P i τ := ⟨_, hP i hi⟩
    have e : t i = Nat.find hex := dite_eq_left hex
    rw [e]
    exact ⟨Nat.find_spec hex, Nat.find_min' hex (hP i hi), fun τ hτ => Nat.find_min hex hτ⟩
  refine ⟨t, fun i hi => by have := (ht i hi).2.1; omega, fun τ hτ => ?_⟩
  cases τ with
  | zero =>
    left
    have hw := wall_eq (G := G) 0
    have key := h.count t (τ := 0) (b₁ := G.H₀) (H₁ := G.H₀) (b₂ := G.wall 0) (a := 0) (b := hi 0)
      (s := 0) (by omega) hleft (fun u hu k hk => ⟨(hwall 0 hτ u hu k hk).1, by omega,
        (hwall 0 hτ u hu k hk).2.2⟩)
      (fun i hi hit e he k hk => ⟨hmem i hi e he k hk, by omega, hit ▸ (ht i hi).1 e he k hk⟩)
      (by omega)
    have e : hi 0 = (G.D + 4 * G.R) * G.K := by
      change (G.wall 0 + (2 * G.C + G.h)) * G.K = _
      congr 1
      omega
    omega
  | succ τ =>
    right
    have hw := wall_eq (G := G) τ
    have hw' := wall_eq (G := G) (τ + 1)
    rw [Nat.add_mul, Nat.one_mul] at hw'
    have e : hi (τ + 1) + (2 * G.C + G.h) * G.K =
        G.wall τ * G.K + (6 * G.h + 8 * G.C) * G.K := by
      change (G.wall (τ + 1) + (2 * G.C + G.h)) * G.K + _ = _
      rw [← Nat.add_mul, ← Nat.add_mul]
      congr 1
      omega
    have key := h.count t (τ := τ + 1) (b₁ := G.wall τ) (H₁ := G.h) (b₂ := G.wall (τ + 1))
      (a := G.wall τ * G.K) (b := hi (τ + 1)) (s := σ + (2 * G.C + G.h) * G.K) (by omega)
      (fun u hu k hk => ?_) (fun u hu k hk => ?_) (fun i hi' hit e he k hk => ?_) (by omega)
    · have e' : 4 * G.C * G.h = 2 * G.C * G.h + 2 * G.C * G.h := by ring
      omega
    · have h₁ := hwall τ (by omega) u hu k hk
      have h₂ : hi τ ≤ hi (τ + 1) := Nat.mul_le_mul_right _ (by omega)
      exact ⟨h₁.1, h₁.2.1, h₁.2.2.trans h₂⟩
    · have h₁ := hwall (τ + 1) hτ u hu k hk
      have h₂ : G.wall τ * G.K ≤ G.wall (τ + 1) * G.K := Nat.mul_le_mul_right _ (by omega)
      exact ⟨h₁.1, h₂.trans h₁.2.1, h₁.2.2⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ht i hi'
      refine ⟨hmem i hi' e he k hk, ?_, hit ▸ h₁ e he k hk⟩
      have h₄ := h₃ τ (by omega)
      simp only [P, not_forall, not_le] at h₄
      obtain ⟨e₀, he₀, k₀, hk₀, h₅⟩ := h₄
      have h₆ := h.within_two hG (hmem i hi' e₀ he₀ k₀ hk₀) (hmem i hi' e he k hk)
        (c := 2 * G.h + 2 * G.C) (by have := hG.A_le i; omega)
      have h₇ := hi_eq τ
      have h₈ : (2 * G.h + 2 * G.C) * G.K = (2 * G.C + G.h) * G.K + G.h * G.K := by
        rw [← Nat.add_mul]
        congr 1
        omega
      have h₉ : G.h * G.K ≤ (2 * G.C + G.h) * G.K := Nat.mul_le_mul_right _ (by omega)
      unfold Within at h₆
      omega

private theorem packing_of_feasible (hG : G.Ok) (hf : Bandwidth.BandwidthFeasible G.inst) (σ : ℕ)
    (hσ : 2 * G.D * G.K + 1 ≤ 2 * G.C * G.H₀ + G.m * (2 * G.C * G.h) +
      (∑ i ∈ Finset.range (3 * G.m), 2 * G.A i * G.h) + σ) (hσK : σ < G.h * G.K) :
    ∃ t : ℕ → ℕ, (∀ i < 3 * G.m, t i < G.m) ∧ ∀ τ < G.m,
      (2 * G.C * G.H₀ + 2 * G.C * G.h +
          (∑ i ∈ Finset.range (3 * G.m), if t i = τ then 2 * G.A i * G.h else 0) ≤
        (G.D + 4 * G.R) * G.K + 1 ∨
      4 * G.C * G.h + (∑ i ∈ Finset.range (3 * G.m), if t i = τ then 2 * G.A i * G.h else 0) ≤
        (6 * G.h + 8 * G.C) * G.K + 1 + σ) := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm⟩ := hG.facts
  obtain ⟨f, h₁, h₂, h₃, h₄⟩ := exists_pos_of_feasible (l := G.verts) (nodup_labels _ _ _)
    (fun v hv _ => par_mem hG hv) hf
  have hn := hairs_le_length hG
  have hlen := K_le_length hG
  have hpos : Pos G f (G.verts.length - 1) :=
    ⟨fun v hv => by have := h₁ v hv; omega, h₂, h₃, h₄ 0 (by omega), h₄ _ (by omega)⟩
  have e : (2 * G.D - G.h) * G.K + G.h * G.K = 2 * G.D * G.K := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rcases hpos.frame hG (by omega) with hF | hF
  · exact hpos.packing hG hF (by omega)
  · exact hpos.reflect.packing hG hF (by omega)

end Geo

-- Products used by the three size estimates.
private theorem num_facts {m c h : ℕ} (hc : 96 * (m + 1) ^ 2 + 3 ≤ c) (h2 : 2 * c ^ 2 ≤ h) :
    99 ≤ c ∧ m ^ 2 * (2 * c) ≤ m ^ 2 * c ^ 2 ∧ m * c ≤ m * c ^ 2 ∧
      m ^ 2 * (2 * c ^ 2) ≤ m ^ 2 * h ∧ m * (2 * c ^ 2) ≤ m * h ∧
        h * (96 * (m + 1) ^ 2 + 3) ≤ h * c := by
  have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h99 : 99 ≤ c := by omega
  have hcc : 2 * c ≤ c ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right c (by omega)
  exact ⟨h99, Nat.mul_le_mul_left _ hcc, Nat.mul_le_mul_left _ (by omega),
    Nat.mul_le_mul_left _ h2, Nat.mul_le_mul_left _ h2, Nat.mul_le_mul_left _ hc⟩

private theorem two_sq_le {c k h : ℕ} (hk : c ≤ k) (hh : h = 2 * k ^ 2) : 2 * c ^ 2 ≤ h := by
  rw [hh]
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk 2)

-- `σ < h K` for the slack `σ` of the reduction.
private theorem num_sigma {m c k h : ℕ} (hc : 96 * (m + 1) ^ 2 + 3 ≤ c) (hk : k = c + 6 * m + 1)
    (hh : h = 2 * k ^ 2) :
    48 * m ^ 2 * h + 14 * m * h + 4 * m * c ^ 2 + 48 * m ^ 2 * c + 8 * m * c + 2 * c ^ 2 + 1 <
      h * k := by
  have h2 := two_sq_le (show c ≤ k by omega) hh
  obtain ⟨h99, f1, f2, f3, f4, f5⟩ := num_facts hc h2
  subst hk
  nlinarith

-- A bin that is too full contradicts the bound for the bins after a wall.
private theorem num_B {m c k h M T : ℕ} (hM : M = 32 * (m + 1) ^ 2) (hc : c = M * T + 3)
    (hc' : 96 * (m + 1) ^ 2 + 3 ≤ c) (hk : k = c + 6 * m + 1) (hh : h = 2 * k ^ 2) :
    (6 * h + 8 * c) * k + 1 +
        (48 * m ^ 2 * h + 14 * m * h + 4 * m * c ^ 2 + 48 * m ^ 2 * c + 8 * m * c + 2 * c ^ 2 + 1)
      < 4 * c * h + 2 * h * M * (T + 1) := by
  have h2 := two_sq_le (show c ≤ k by omega) hh
  obtain ⟨h99, f1, f2, f3, f4, f5⟩ := num_facts hc' h2
  have g1 : h * (M * T + 3) = h * c := by rw [hc]
  have g2 : h * M = h * (32 * (m + 1) ^ 2) := by rw [hM]
  subst hk
  nlinarith

-- A bin that is too full contradicts the bound for the first bin.
private theorem num_A {m c k h M T H₀ : ℕ} (hM : M = 32 * (m + 1) ^ 2) (hc : c = M * T + 3)
    (hc' : 96 * (m + 1) ^ 2 + 3 ≤ c) (hk : k = c + 6 * m + 1) (hh : h = 2 * k ^ 2)
    (hH : H₀ + c = 2 * (m * (h + c))) :
    (4 * (m * (h + c)) + 4 * (h + c)) * k + 1 <
      2 * c * H₀ + 2 * c * h + 2 * h * M * (T + 1) := by
  have h2 := two_sq_le (show c ≤ k by omega) hh
  obtain ⟨h99, f1, f2, f3, f4, f5⟩ := num_facts hc' h2
  have g1 : h * (M * T + 3) = h * c := by rw [hc]
  have g2 : h * M = h * (32 * (m + 1) ^ 2) := by rw [hM]
  have g3 : c * (H₀ + c) = c * (2 * (m * (h + c))) := by rw [hH]
  subst hk
  nlinarith

open ThreePartition (ThreePartitionInstance ThreePartitionFeasible)

/-! ### The sizes for a 3-PARTITION instance -/

private def geoM (m : ℕ) : ℕ := 32 * (m + 1) ^ 2

private def geoC (m B : ℕ) : ℕ := geoM m * (4 * B + 3) + 3

-- The sizes for the instance `(a, B)` with `3 * m` items.
private def geo (m B : ℕ) (a : List ℕ) : Geo where
  m := m
  h := 2 * (geoC m B + 6 * m + 1) ^ 2
  C := geoC m B
  A := fun i => geoM m * (a.getD i 0 + B + 1)

private theorem getD_le {a : List ℕ} {B : ℕ} (ha : ∀ x ∈ a, x ≤ B) (i : ℕ) : a.getD i 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge i a.length with h | h
  · rw [List.getElem?_eq_getElem h]
    exact ha _ (List.getElem_mem _)
  · rw [List.getElem?_eq_none h]
    exact Nat.zero_le _

private theorem geoC_ge (m B : ℕ) : 96 * (m + 1) ^ 2 + 3 ≤ geoC m B := by
  unfold geoC geoM
  nlinarith [Nat.zero_le B]

private theorem geo_ok {m B : ℕ} {a : List ℕ} (hm : 1 ≤ m) (ha : ∀ x ∈ a, x ≤ B) :
    (geo m B a).Ok where
  m_pos := hm
  h_ge := by
    change 3 * m + 3 ≤ 2 * (geoC m B + 6 * m + 1) ^ 2
    have := Nat.le_self_pow (n := 2) (by norm_num) (geoC m B + 6 * m + 1)
    omega
  A_le i := by
    change geoM m * (a.getD i 0 + B + 1) ≤ geoM m * (4 * B + 3) + 3
    have := Nat.mul_le_mul_left (geoM m) (show a.getD i 0 + B + 1 ≤ 4 * B + 3 by
      have := getD_le ha i
      omega)
    omega

/-! ### Sums over the items -/

private theorem sum_getD (a : List ℕ) : (∑ i ∈ Finset.range a.length, a.getD i 0) = a.sum := by
  induction a with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]
    ring

private theorem length_filter_range (n τ : ℕ) (g : ℕ → ℕ) :
    ((List.range n).filter (fun j => g j == τ)).length =
      ∑ j ∈ Finset.range n, if g j = τ then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    by_cases h : g n = τ <;> simp [h]

private theorem sum_fiber {n m : ℕ} (t : ℕ → ℕ) (ht : ∀ i < n, t i < m) (f : ℕ → ℕ) :
    (∑ τ ∈ Finset.range m, ∑ i ∈ Finset.range n, if t i = τ then f i else 0) =
      ∑ i ∈ Finset.range n, f i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (ht i (Finset.mem_range.1 hi)))]

-- A bin holding items whose values `a i + B + 1` add up to `4 B + 3`, each `a i ≤ B`, holds
-- exactly three items with values adding up to `B`.
private theorem three_of_sum {n s B : ℕ} (hs : s ≤ n * B) (h : s + n * (B + 1) = 4 * B + 3) :
    n = 3 ∧ s = B := by
  have hn : n < 4 := by
    by_contra hc
    have := Nat.mul_le_mul_right (B + 1) (show 4 ≤ n by omega)
    omega
  interval_cases n <;> omega

/-! ### The equivalence -/

private theorem feasible_of_threePartition {m B : ℕ} {a : List ℕ} (hm : 1 ≤ m)
    (hl : a.length = 3 * m) (ha : ∀ x ∈ a, x ≤ B) (hf : ThreePartitionFeasible (a, B)) :
    Bandwidth.BandwidthFeasible (geo m B a).inst := by
  obtain ⟨assign, hlen, hlt, hbin⟩ := hf
  change assign.length = a.length at hlen
  have h3 : a.length / 3 = m := by omega
  change ∀ j < a.length, assign.getD j 0 < a.length / 3 at hlt
  change ∀ t < a.length / 3, _ ∧ _ at hbin
  rw [h3, hl] at hlt hbin
  rw [hl] at hlen
  refine Geo.feasible_of_packing (geo_ok hm ha) (fun j => assign.getD j 0) hlt fun τ hτ => ?_
  obtain ⟨hcnt, hsum⟩ := hbin τ hτ
  rw [length_filter_range] at hcnt
  change (∑ j ∈ Finset.range (3 * m), if assign.getD j 0 = τ then
    geoM m * (a.getD j 0 + B + 1) + 1 else 0) ≤ geoC m B
  have e : ∀ j, (if assign.getD j 0 = τ then geoM m * (a.getD j 0 + B + 1) + 1 else 0) =
      geoM m * (if assign.getD j 0 = τ then a.getD j 0 else 0) +
        (geoM m * (B + 1) + 1) * (if assign.getD j 0 = τ then 1 else 0) := by
    intro j
    split <;> ring
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hsum, hcnt]
  unfold geoC
  apply le_of_eq
  ring

-- A feasible 3-PARTITION instance has every number at most the target and sum `m B`.
private theorem le_of_threePartition {B : ℕ} {a : List ℕ} (hf : ThreePartitionFeasible (a, B)) :
    a.sum = a.length / 3 * B ∧ ∀ x ∈ a, x ≤ B := by
  obtain ⟨assign, hlen, hlt, hbin⟩ := hf
  dsimp only at hlen hlt hbin
  constructor
  · rw [← sum_getD, ← sum_fiber (fun j => assign.getD j 0) hlt]
    rw [Finset.sum_congr rfl (fun τ hτ => (hbin τ (Finset.mem_range.1 hτ)).2)]
    simp
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have h₁ := (hbin _ (hlt j hj)).2
    rw [← h₁]
    have := Finset.single_le_sum (f := fun j' => if assign.getD j' 0 = assign.getD j 0 then
      a.getD j' 0 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
    simp only [ite_true] at this
    rwa [List.getD_eq_getElem _ _ hj] at this

-- The slack of the reduction.
private def slack (m c h : ℕ) : ℕ :=
  48 * m ^ 2 * h + 14 * m * h + 4 * m * c ^ 2 + 48 * m ^ 2 * c + 8 * m * c + 2 * c ^ 2 + 1

-- From a layout of the instance, a placement of the items in bins, none of them overfull.
private theorem bins_le {G : Geo} {m B : ℕ} {a : List ℕ} (hG : G.Ok) (hGm : G.m = m)
    (hGC : G.C = geoM m * (4 * B + 3) + 3) (hGh : G.h = 2 * G.K ^ 2)
    (hGA : ∀ i, G.A i = geoM m * (a.getD i 0 + B + 1)) (hl : a.length = 3 * m)
    (hs : a.sum = m * B) (hf : Bandwidth.BandwidthFeasible G.inst) :
    ∃ t : ℕ → ℕ, (∀ i < 3 * m, t i < m) ∧ ∀ τ < m,
      (∑ i ∈ Finset.range (3 * m), if t i = τ then a.getD i 0 + B + 1 else 0) ≤ 4 * B + 3 := by
  obtain ⟨hh, hR, hRQ, hD, hH, hL, hK, hm'⟩ := Geo.Ok.facts' hG
  rw [hGm] at hK
  have hQ : G.Q = m * G.R := by rw [← hGm]; rfl
  have hc : 96 * (m + 1) ^ 2 + 3 ≤ G.C := hGC ▸ geoC_ge m B
  have hA : (∑ i ∈ Finset.range (3 * m), 2 * G.A i * G.h) =
      2 * G.h * geoM m * (m * (4 * B + 3)) := by
    have e : ∀ i, 2 * G.A i * G.h = 2 * G.h * geoM m * (a.getD i 0 + (B + 1)) := by
      intro i
      rw [hGA]
      ring
    rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.mul_sum, Finset.sum_add_distrib, ← hl,
      sum_getD, hs, Finset.sum_const, Finset.card_range, smul_eq_mul, hl]
    ring
  have hσ : 2 * G.D * G.K + 1 ≤ 2 * G.C * G.H₀ + G.m * (2 * G.C * G.h) +
      (∑ i ∈ Finset.range (3 * G.m), 2 * G.A i * G.h) + slack m G.C G.h := by
    rw [hGm, hA]
    unfold slack
    have g1 : G.C * (G.H₀ + G.C) = G.C * (2 * (m * (G.h + G.C))) := by rw [hH, hQ, hR]
    have g2 : G.h * m * (geoM m * (4 * B + 3) + 3) = G.h * m * G.C := by rw [hGC]
    rw [hD, hQ, hR, hK]
    linarith only [g1, g2]
  obtain ⟨t, ht, hbin⟩ := Geo.packing_of_feasible hG hf (slack m G.C G.h) hσ
    (num_sigma hc hK hGh)
  rw [hGm] at ht hbin
  refine ⟨t, ht, fun τ hτ => ?_⟩
  have hS : (∑ i ∈ Finset.range (3 * m), if t i = τ then 2 * G.A i * G.h else 0) =
      2 * G.h * geoM m * ∑ i ∈ Finset.range (3 * m),
        if t i = τ then a.getD i 0 + B + 1 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rw [hGA]
      ring
    · simp
  by_contra hc'
  have h₁ : 2 * G.h * geoM m * (4 * B + 3 + 1) ≤ 2 * G.h * geoM m *
      ∑ i ∈ Finset.range (3 * m), if t i = τ then a.getD i 0 + B + 1 else 0 :=
    Nat.mul_le_mul_left _ (by omega)
  rcases hbin τ hτ with h₂ | h₂
  · rw [hS, show G.D + 4 * G.R = 4 * (m * (G.h + G.C)) + 4 * (G.h + G.C) by
      rw [hD, hQ, hR]] at h₂
    have h₃ := num_A (m := m) (c := G.C) (k := G.K) (h := G.h) (M := geoM m) (T := 4 * B + 3)
      (H₀ := G.H₀) rfl hGC hc hK hGh (by rw [hH, hQ, hR])
    linarith only [h₁, h₂, h₃]
  · rw [hS] at h₂
    have h₃ := num_B (m := m) (c := G.C) (k := G.K) (h := G.h) (M := geoM m) (T := 4 * B + 3) rfl
      hGC hc hK hGh
    unfold slack at h₂
    linarith only [h₁, h₂, h₃]

private theorem threePartition_of_feasible {m B : ℕ} {a : List ℕ} (hm : 1 ≤ m)
    (hl : a.length = 3 * m) (ha : ∀ x ∈ a, x ≤ B) (hs : a.sum = m * B)
    (hf : Bandwidth.BandwidthFeasible (geo m B a).inst) : ThreePartitionFeasible (a, B) := by
  obtain ⟨t, ht, hY⟩ := bins_le (m := m) (B := B) (a := a) (geo_ok hm ha) rfl rfl rfl (fun _ => rfl)
    hl hs hf
  -- every bin is exactly full
  have htot : (∑ τ ∈ Finset.range m, ∑ i ∈ Finset.range (3 * m),
      if t i = τ then a.getD i 0 + B + 1 else 0) = ∑ τ ∈ Finset.range m, (4 * B + 3) := by
    rw [sum_fiber t ht, Finset.sum_add_distrib, Finset.sum_add_distrib, ← hl, sum_getD, hs]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, hl]
    ring
  have hfull := (Finset.sum_eq_sum_iff_of_le fun τ hτ => hY τ (Finset.mem_range.1 hτ)).1 htot
  -- each bin holds three items adding up to `B`
  have hbins : ∀ τ < m, (∑ i ∈ Finset.range (3 * m), if t i = τ then 1 else 0) = 3 ∧
      (∑ i ∈ Finset.range (3 * m), if t i = τ then a.getD i 0 else 0) = B := by
    intro τ hτ
    have h₁ := hfull τ (Finset.mem_range.2 hτ)
    have e : (∑ i ∈ Finset.range (3 * m), if t i = τ then a.getD i 0 + B + 1 else 0) =
        (∑ i ∈ Finset.range (3 * m), if t i = τ then a.getD i 0 else 0) +
          (∑ i ∈ Finset.range (3 * m), if t i = τ then 1 else 0) * (B + 1) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split <;> ring
    have h₂ : (∑ i ∈ Finset.range (3 * m), if t i = τ then a.getD i 0 else 0) ≤
        (∑ i ∈ Finset.range (3 * m), if t i = τ then 1 else 0) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · simpa using getD_le ha i
      · simp
    exact three_of_sum h₂ (by rw [← e]; exact h₁)
  -- the assignment
  refine ⟨(List.range (3 * m)).map t, ?_, fun j hj => ?_, fun τ hτ => ?_⟩
  · dsimp only
    simp [hl]
  · dsimp only at hj ⊢
    rw [hl] at hj ⊢
    rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simpa using ht j hj
  · dsimp only at hτ ⊢
    rw [hl, show 3 * m / 3 = m by omega] at hτ
    have hg : ∀ j ∈ Finset.range (3 * m), ((List.range (3 * m)).map t).getD j 0 = t j := by
      intro j hj
      rw [List.getD_eq_getElem _ _ (by simpa using hj)]
      simp
    obtain ⟨h₁, h₂⟩ := hbins τ hτ
    have e₁ : (∑ j ∈ Finset.range (3 * m),
        if ((List.range (3 * m)).map t).getD j 0 = τ then 1 else 0) =
        ∑ j ∈ Finset.range (3 * m), if t j = τ then 1 else 0 :=
      Finset.sum_congr rfl fun j hj => by rw [hg j hj]
    have e₂ : (∑ j ∈ Finset.range (3 * m),
        if ((List.range (3 * m)).map t).getD j 0 = τ then a.getD j 0 else 0) =
        ∑ j ∈ Finset.range (3 * m), if t j = τ then a.getD j 0 else 0 :=
      Finset.sum_congr rfl fun j hj => by rw [hg j hj]
    rw [hl, length_filter_range, e₁, e₂]
    exact ⟨h₁, h₂⟩

private theorem feasible_iff {m B : ℕ} {a : List ℕ} (hm : 1 ≤ m) (hl : a.length = 3 * m)
    (ha : ∀ x ∈ a, x ≤ B) (hs : a.sum = m * B) :
    ThreePartitionFeasible (a, B) ↔ Bandwidth.BandwidthFeasible (geo m B a).inst :=
  ⟨feasible_of_threePartition hm hl ha, threePartition_of_feasible hm hl ha hs⟩

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.TM2Composition (eval_mono)

/-! ### Small raw polynomial-time maps -/

section Small

variable {α : Type} [BitstringEncoding α]

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h₁ : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
  have h₂ : 1 ≤ 2 ^ b.size := Nat.one_le_two_pow
  rw [pow_succ, pow_add]
  nlinarith

private theorem size_foldl_le (c : ℕ) (l : List ℕ) :
    (l.foldl (fun c a => c + a) c).size ≤ 2 * c.size + 1 + 2 * (bitEncode l).length := by
  induction l generalizing c with
  | nil => simp only [List.foldl_nil]; omega
  | cons x l ih =>
    rw [List.foldl_cons, PolyRaw.encode_cons]
    have h₁ := ih (c + x)
    have h₂ := size_add_le c x
    simp only [List.length_append, length_delimit,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode] at h₁ ⊢
    omega

private theorem foldl_add (l : List ℕ) (c : ℕ) : l.foldl (fun c a => c + a) c = c + l.sum := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.sum_cons]; ring

private theorem polySum : PolyRaw (fun l : List ℕ => l.sum) := by
  have hf : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := PolyRaw.natAdd PolyRaw.fst PolyRaw.snd
  have h := PolyRaw.foldl hf (2 * Polynomial.X) fun c l => by
    change (bitEncode (l.foldl (fun c a => c + a) c)).length ≤ _
    have h₁ := size_foldl_le c l
    rw [PolyRaw.encode_pair]
    simp only [MetaMathlibExt.BinaryNatEncoding.length_bitEncode, List.length_append,
      length_delimit, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  refine (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) PolyRaw.id) h).congr fun l => ?_
  change l.foldl (fun c a => c + a) 0 = l.sum
  rw [foldl_add, Nat.zero_add]

private theorem foldl_and (l : List Bool) (c : Bool) :
    l.foldl (fun c b => c && b) c = (c && l.all id) := by
  induction l generalizing c with
  | nil => simp
  | cons b l ih => simp [ih, Bool.and_assoc]

private theorem polyAll {l : α → List Bool} (hl : PolyRaw l) : PolyRaw (fun a => (l a).all id) := by
  have hf : PolyRaw (fun p : Bool × Bool => p.1 && p.2) :=
    PolyRaw.boolOp (· && ·) PolyRaw.fst PolyRaw.snd
  have h := PolyRaw.foldl hf (Polynomial.C 1) fun c l => by simp [PolyRaw.encode_bool]
  refine (PolyRaw.comp (PolyRaw.pair (PolyRaw.const true) hl) h).congr fun a => ?_
  change (l a).foldl (fun c b => c && b) true = _
  rw [foldl_and, Bool.true_and]

private theorem getD_eq_sum (l : List ℕ) (i : ℕ) : l.getD i 0 = ((l.drop i).take 1).sum := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih i

private theorem polyGetD : PolyRaw (fun p : List ℕ × ℕ => p.1.getD p.2 0) :=
  (PolyRaw.comp PolyRaw.dropTakeOne polySum).congr fun _ => (getD_eq_sum _ _).symm

private theorem pLe {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a ≤ g a)) :=
  PolyRaw.comp (PolyRaw.pair hf hg) BinaryNatArith.natLe_raw

private theorem pLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) :=
  PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natLt

private theorem pEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) :=
  PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natEq

private theorem pMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a % g a) :=
  PolyRaw.comp (PolyRaw.pair hf hg) BinaryNatArith.natMod_raw

private theorem pMin {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => min (f a) (g a)) :=
  (PolyRaw.ite (pLe hf hg) hf hg).congr fun a => by
    rw [min_def]
    by_cases h : f a ≤ g a <;> simp [h]

private theorem pAnd {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw (fun a => p a && q a) :=
  PolyRaw.boolOp (· && ·) hp hq

private theorem pIte {β : Type} [BitstringEncoding β] {c : α → Prop} [DecidablePred c]
    {x y : α → β} (hc : PolyRaw (fun a => decide (c a))) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => if c a then x a else y a) :=
  (PolyRaw.ite hc hx hy).congr fun a => by simp only [decide_eq_true_eq]


private theorem pDand {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyRaw (fun a => decide (p a))) (hq : PolyRaw (fun a => decide (q a))) :
    PolyRaw (fun a => decide (p a ∧ q a)) :=
  (pAnd hp hq).congr fun _ => (Bool.decide_and _ _).symm

private theorem pNe {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a ≠ g a)) :=
  (PolyRaw.boolOp (fun b _ => !b) (pEq hf hg) (PolyRaw.const false)).congr fun _ => by simp

end Small

/-! ### The instance as a function of the padded 3-PARTITION instance -/

-- A padding string, and a 3-PARTITION instance.
private abbrev Ctx := List Bool × (List ℕ × ℕ)

private def cP (z : Ctx) : ℕ := z.1.length

private def cB (z : Ctx) : ℕ := min z.2.2 (cP z)

private def cA (z : Ctx) : List ℕ := z.2.1.map fun x => min x (cP z)

private def cm (z : Ctx) : ℕ := z.2.1.length / 3

private def cG (z : Ctx) : Geo := geo (cm z) (cB z) (cA z)

private theorem pP : PolyRaw cP :=
  (PolyRaw.comp (f := fun z : Ctx => z.1) PolyRaw.fst PolyRaw.length).congr fun _ => rfl

private theorem pB : PolyRaw cB := pMin (PolyRaw.comp PolyRaw.snd PolyRaw.snd) pP

private theorem pAc : PolyRaw cA :=
  PolyRaw.listMap (h := fun z : Ctx => z.2.1) (f := fun z x => min x (cP z))
    (PolyRaw.comp PolyRaw.snd PolyRaw.fst) (pMin PolyRaw.snd (PolyRaw.comp PolyRaw.fst pP))

private theorem pm : PolyRaw cm :=
  PolyRaw.natDiv (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.length)
    (PolyRaw.const 3)

private theorem pM : PolyRaw (fun z => geoM (cm z)) :=
  (PolyRaw.natMul (PolyRaw.const 32) (PolyRaw.natMul (PolyRaw.natAdd pm (PolyRaw.const 1))
    (PolyRaw.natAdd pm (PolyRaw.const 1)))).congr fun z => by unfold geoM; ring

private theorem pC : PolyRaw (fun z => (cG z).C) :=
  (PolyRaw.natAdd (PolyRaw.natMul pM (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) pB)
    (PolyRaw.const 3))) (PolyRaw.const 3)).congr fun _ => rfl

private theorem pK : PolyRaw (fun z => (cG z).K) :=
  (PolyRaw.natAdd (PolyRaw.natAdd pC (PolyRaw.natMul (PolyRaw.const 6) pm))
    (PolyRaw.const 1)).congr fun _ => rfl

private theorem ph : PolyRaw (fun z => (cG z).h) :=
  (PolyRaw.natMul (PolyRaw.const 2) (PolyRaw.natMul pK pK)).congr fun z => by
    change 2 * ((cG z).K * (cG z).K) = 2 * (geoC (cm z) (cB z) + 6 * cm z + 1) ^ 2
    rw [pow_two]
    rfl

private theorem pR : PolyRaw (fun z => (cG z).R) := (PolyRaw.natAdd ph pC).congr fun _ => rfl

private theorem pQ : PolyRaw (fun z => (cG z).Q) := (PolyRaw.natMul pm pR).congr fun _ => rfl

private theorem pD : PolyRaw (fun z => (cG z).D) :=
  (PolyRaw.natMul (PolyRaw.const 4) pQ).congr fun _ => rfl

private theorem pH : PolyRaw (fun z => (cG z).H₀) :=
  (PolyRaw.natSub (PolyRaw.natMul (PolyRaw.const 2) pQ) pC).congr fun _ => rfl

private theorem pL : PolyRaw (fun z => (cG z).L) :=
  (PolyRaw.natSub (PolyRaw.natSub (PolyRaw.natAdd pD (PolyRaw.const 3))
    (PolyRaw.natMul (PolyRaw.const 3) ph)) (PolyRaw.natMul (PolyRaw.const 2) pC)).congr
    fun _ => rfl

private theorem pA : PolyRaw (fun p : Ctx × ℕ => (cG p.1).A p.2) :=
  (PolyRaw.natMul (PolyRaw.comp PolyRaw.fst pM) (PolyRaw.natAdd (PolyRaw.natAdd
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst pAc) PolyRaw.snd) polyGetD)
    (PolyRaw.comp PolyRaw.fst pB)) (PolyRaw.const 1))).congr fun _ => rfl

-- The lengths of the paths, their hairs and the parents, written with tests.
private def lenF (p : Ctx × ℕ) : ℕ :=
  if p.2 = 0 then 2 * (cG p.1).D + 1 else (cG p.1).L - (p.2 - 1) + 2 * (cG p.1).A (p.2 - 1)

private def hairF (q : (Ctx × ℕ) × ℕ) : ℕ :=
  if q.1.2 = 0 then
    (if (cG q.1.1).H₀ ≤ q.2 ∧ q.2 < (cG q.1.1).H₀ + 2 * (cG q.1.1).C then (cG q.1.1).H₀
    else if (cG q.1.1).D ≤ q.2 ∧ (2 * (cG q.1.1).R + (cG q.1.1).h ≤
        (q.2 - (cG q.1.1).D) % (4 * (cG q.1.1).R) ∧
        (q.2 - (cG q.1.1).D) % (4 * (cG q.1.1).R) <
          2 * (cG q.1.1).R + (cG q.1.1).h + 2 * (cG q.1.1).C) then (cG q.1.1).h
    else 0)
  else if (cG q.1.1).L - (q.1.2 - 1) ≤ q.2 then (cG q.1.1).h else 0

private def parF (p : Ctx × Lbl) : Lbl :=
  if p.2.2.2 ≠ 0 then (p.2.1, p.2.2.1, p.2.2.2 - 1)
  else if p.2.2.1 ≠ 0 then (p.2.1, p.2.2.1 - 1, 0)
  else if p.2.1 ≠ 0 then (0, (cG p.1).D + p.2.1 - 1, 0)
  else (0, 0, 0)

private theorem lenF_eq (z : Ctx) (i : ℕ) : lenF (z, i) = (cG z).len i := by
  cases i with
  | zero => rfl
  | succ i => simp [lenF, Geo.len]

private theorem hairF_eq (z : Ctx) (i b : ℕ) : hairF ((z, i), b) = (cG z).hair i b := by
  cases i with
  | zero => simp only [hairF, Geo.hair, ite_true]
  | succ i => simp [hairF, Geo.hair]

private theorem parF_eq (z : Ctx) (v : Lbl) : parF (z, v) = (cG z).par v := by
  obtain ⟨i, b, k⟩ := v
  cases k with
  | succ k => simp [parF, Geo.par]
  | zero =>
    cases b with
    | succ b => simp [parF, Geo.par]
    | zero =>
      cases i with
      | succ i => simp [parF, Geo.par]
      | zero => simp [parF, Geo.par]

/-! #### Raw polynomial-time pieces -/

private theorem lift {β : Type} [BitstringEncoding β] {g : Ctx → ℕ} (hg : PolyRaw g) :
    PolyRaw (fun p : Ctx × β => g p.1) := PolyRaw.comp PolyRaw.fst hg

private theorem lift₂ {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ] {g : Ctx → ℕ}
    (hg : PolyRaw g) : PolyRaw (fun q : (Ctx × β) × γ => g q.1.1) :=
  PolyRaw.comp (f := fun q : (Ctx × β) × γ => q.1) PolyRaw.fst (lift hg)

private theorem pLen : PolyRaw lenF := by
  have hi : PolyRaw (fun p : Ctx × ℕ => p.2) := PolyRaw.snd
  have hA : PolyRaw (fun p : Ctx × ℕ => (cG p.1).A (p.2 - 1)) :=
    PolyRaw.comp (f := fun p : Ctx × ℕ => (p.1, p.2 - 1)) (PolyRaw.pair PolyRaw.fst
      (PolyRaw.natSub hi (PolyRaw.const 1))) pA
  have key := pIte (pEq hi (PolyRaw.const 0))
    (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) (lift pD)) (PolyRaw.const 1))
    (PolyRaw.natAdd (PolyRaw.natSub (lift pL) (PolyRaw.natSub hi (PolyRaw.const 1)))
      (PolyRaw.natMul (PolyRaw.const 2) hA))
  refine key.congr fun q => ?_
  simp only [lenF]

private theorem pHair : PolyRaw hairF := by
  have hb : PolyRaw (fun q : (Ctx × ℕ) × ℕ => q.2) := PolyRaw.snd
  have hi : PolyRaw (fun q : (Ctx × ℕ) × ℕ => q.1.2) :=
    PolyRaw.comp (f := fun q : (Ctx × ℕ) × ℕ => q.1) PolyRaw.fst PolyRaw.snd
  have hH := lift₂ (β := ℕ) (γ := ℕ) pH
  have hC := lift₂ (β := ℕ) (γ := ℕ) pC
  have hD := lift₂ (β := ℕ) (γ := ℕ) pD
  have hR := lift₂ (β := ℕ) (γ := ℕ) pR
  have hh := lift₂ (β := ℕ) (γ := ℕ) ph
  have hL := lift₂ (β := ℕ) (γ := ℕ) pL
  have hmod := pMod (PolyRaw.natSub hb hD) (PolyRaw.natMul (PolyRaw.const 4) hR)
  have hlo := PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) hR) hh
  have key := pIte (pEq hi (PolyRaw.const 0))
    (pIte (pDand (pLe hH hb) (pLt hb (PolyRaw.natAdd hH (PolyRaw.natMul (PolyRaw.const 2) hC)))) hH
      (pIte (pDand (pLe hD hb) (pDand (pLe hlo hmod)
        (pLt hmod (PolyRaw.natAdd hlo (PolyRaw.natMul (PolyRaw.const 2) hC))))) hh
        (PolyRaw.const 0)))
    (pIte (pLe (PolyRaw.natSub hL (PolyRaw.natSub hi (PolyRaw.const 1))) hb) hh (PolyRaw.const 0))
  refine key.congr fun q => ?_
  simp only [hairF]

private theorem pPar : PolyRaw parF := by
  have hi : PolyRaw (fun p : Ctx × Lbl => p.2.1) :=
    PolyRaw.comp (f := fun p : Ctx × Lbl => p.2) (g := fun v : Lbl => v.1) PolyRaw.snd PolyRaw.fst
  have hb : PolyRaw (fun p : Ctx × Lbl => p.2.2.1) :=
    PolyRaw.comp (f := fun p : Ctx × Lbl => p.2) (g := fun v : Lbl => v.2.1) PolyRaw.snd
      PolyRaw.snd_fst
  have hk : PolyRaw (fun p : Ctx × Lbl => p.2.2.2) :=
    PolyRaw.comp (f := fun p : Ctx × Lbl => p.2) (g := fun v : Lbl => v.2.2) PolyRaw.snd
      PolyRaw.snd_snd
  have h0 : PolyRaw (fun _ : Ctx × Lbl => (0 : ℕ)) := PolyRaw.const 0
  have key := pIte (pNe hk h0)
    (PolyRaw.pair hi (PolyRaw.pair hb (PolyRaw.natSub hk (PolyRaw.const 1))))
    (pIte (pNe hb h0) (PolyRaw.pair hi (PolyRaw.pair (PolyRaw.natSub hb (PolyRaw.const 1)) h0))
      (pIte (pNe hi h0) (PolyRaw.pair h0 (PolyRaw.pair
        (PolyRaw.natSub (PolyRaw.natAdd (lift pD) hi) (PolyRaw.const 1)) h0))
        (PolyRaw.const (0, 0, 0))))
  refine key.congr fun q => ?_
  simp only [parF]

-- Equality of vertices.
private theorem pLblEq : PolyRaw (fun p : Lbl × Lbl => decide (p.1 = p.2)) := by
  have x₁ : PolyRaw (fun p : Lbl × Lbl => p.1.1) :=
    PolyRaw.comp (f := fun p : Lbl × Lbl => p.1) (g := fun v : Lbl => v.1) PolyRaw.fst PolyRaw.fst
  have y₁ : PolyRaw (fun p : Lbl × Lbl => p.2.1) :=
    PolyRaw.comp (f := fun p : Lbl × Lbl => p.2) (g := fun v : Lbl => v.1) PolyRaw.snd PolyRaw.fst
  have x₂ : PolyRaw (fun p : Lbl × Lbl => p.1.2.1) :=
    PolyRaw.comp (f := fun p : Lbl × Lbl => p.1) (g := fun v : Lbl => v.2.1) PolyRaw.fst
      PolyRaw.snd_fst
  have y₂ : PolyRaw (fun p : Lbl × Lbl => p.2.2.1) :=
    PolyRaw.comp (f := fun p : Lbl × Lbl => p.2) (g := fun v : Lbl => v.2.1) PolyRaw.snd
      PolyRaw.snd_fst
  have x₃ : PolyRaw (fun p : Lbl × Lbl => p.1.2.2) :=
    PolyRaw.comp (f := fun p : Lbl × Lbl => p.1) (g := fun v : Lbl => v.2.2) PolyRaw.fst
      PolyRaw.snd_snd
  have y₃ : PolyRaw (fun p : Lbl × Lbl => p.2.2.2) :=
    PolyRaw.comp (f := fun p : Lbl × Lbl => p.2) (g := fun v : Lbl => v.2.2) PolyRaw.snd
      PolyRaw.snd_snd
  have h₁ := pEq x₁ y₁
  have h₂ := pEq x₂ y₂
  have h₃ := pEq x₃ y₃
  refine (pAnd h₁ (pAnd h₂ h₃)).congr fun p => ?_
  obtain ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ := p
  simp only [Prod.mk.injEq, Bool.decide_and]

/-! #### The vertices and the edges -/

private def vertsF (z : Ctx) : List Lbl :=
  (List.range (3 * cm z + 1)).flatMap fun i => (List.range (lenF (z, i))).flatMap fun b =>
    (List.range (hairF ((z, i), b) + 1)).map fun k => (i, b, k)

private theorem vertsF_eq (z : Ctx) : vertsF z = (cG z).verts := by
  unfold vertsF Geo.verts labels
  congr 1
  funext i
  rw [lenF_eq]
  congr 1
  funext b
  rw [hairF_eq]

private def edgesF (z : Ctx) : List (ℕ × ℕ) :=
  (vertsF z).zipIdx.flatMap fun v => if v.1 = (0, 0, 0) then [] else
    (vertsF z).zipIdx.flatMap fun w => if w.1 = parF (z, v.1) then [(w.2, v.2)] else []

private theorem edgesF_eq (z : Ctx) : edgesF z = treeEdges (0, 0, 0) (cG z).par (cG z).verts := by
  unfold edgesF treeEdges
  rw [vertsF_eq]
  congr 1
  funext v
  split
  · rfl
  · congr 1
    funext w
    rw [parF_eq]

-- One number bounding every path length and hair length.
private def W (m P : ℕ) : ℕ :=
  8 * ((m + 1) * (2 * (geoC m P + 6 * m + 1) ^ 2 + geoC m P)) + 2 * geoC m P + 4

private noncomputable def Wp : Polynomial ℕ :=
  8 * ((Polynomial.X + 1) * (2 * ((32 * (Polynomial.X + 1) ^ 2 * (4 * Polynomial.X + 3) + 3) +
    6 * Polynomial.X + 1) ^ 2 + (32 * (Polynomial.X + 1) ^ 2 * (4 * Polynomial.X + 3) + 3))) +
    2 * (32 * (Polynomial.X + 1) ^ 2 * (4 * Polynomial.X + 3) + 3) + 4

private theorem W_le {m P N : ℕ} (hm : m ≤ N) (hP : P ≤ N) : W m P ≤ Wp.eval N := by
  have e : Wp.eval N = W N N := by
    delta Wp W geoC geoM
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  rw [e]
  unfold W geoC geoM
  gcongr

private theorem le_W (z : Ctx) :
    (∀ i, lenF (z, i) ≤ W (cm z) (cP z)) ∧ ∀ i b, hairF ((z, i), b) ≤ W (cm z) (cP z) := by
  set m := cm z
  set P := cP z
  have hB : cB z ≤ P := min_le_right _ _
  have hC : (cG z).C ≤ geoC m P := by
    change geoM m * (4 * cB z + 3) + 3 ≤ geoM m * (4 * P + 3) + 3
    gcongr
  have hh : (cG z).h ≤ 2 * (geoC m P + 6 * m + 1) ^ 2 := by
    change 2 * (geoC m (cB z) + 6 * m + 1) ^ 2 ≤ _
    gcongr
    exact hC
  have hA : ∀ j, (cG z).A j ≤ geoC m P := by
    intro j
    change geoM m * ((cA z).getD j 0 + cB z + 1) ≤ geoM m * (4 * P + 3) + 3
    have h₁ : (cA z).getD j 0 ≤ P := by
      rw [List.getD_eq_getElem?_getD]
      rcases lt_or_ge j (cA z).length with h | h
      · rw [List.getElem?_eq_getElem h]
        simp only [cA, List.getElem_map, Option.getD_some]
        exact min_le_right _ _
      · rw [List.getElem?_eq_none h]
        simp
    have h₂ := Nat.mul_le_mul_left (geoM m) (show (cA z).getD j 0 + cB z + 1 ≤ 4 * P + 3 by
      omega)
    omega
  set R' := 2 * (geoC m P + 6 * m + 1) ^ 2 + geoC m P
  have hR : (cG z).R ≤ R' := by
    change (cG z).h + (cG z).C ≤ R'
    omega
  have hQ : (cG z).Q ≤ m * R' := Nat.mul_le_mul_left m hR
  have e₁ : (m + 1) * R' = m * R' + R' := by ring
  have hW : W m P = 8 * ((m + 1) * R') + 2 * geoC m P + 4 := rfl
  have hD : (cG z).D = 4 * (cG z).Q := rfl
  have hH : (cG z).H₀ ≤ 2 * (cG z).Q := Nat.sub_le _ _
  have hL : (cG z).L ≤ (cG z).D + 3 := by change _ - _ - _ ≤ _; omega
  have hhR : (cG z).h ≤ R' := by omega
  refine ⟨fun i => ?_, fun i b => ?_⟩
  · dsimp only [lenF]
    split
    · omega
    · have := hA (i - 1)
      omega
  · dsimp only [hairF]
    split
    · split
      · omega
      · split <;> omega
    · split <;> omega

private theorem m_le (z : Ctx) : cm z ≤ (bitEncode z).length := by
  have h₁ := PolyRaw.length_le_encode_list z.2.1
  have h₂ : (bitEncode z.2.1).length ≤ (bitEncode z).length := by
    rw [PolyRaw.encode_prod z, PolyRaw.encode_prod z.2]
    simp only [List.length_append, length_delimit]
    omega
  unfold cm
  omega

private theorem P_le (z : Ctx) : cP z ≤ (bitEncode z).length := by
  have h₁ := PolyRaw.length_le_encode_list z.1
  have h₂ : (bitEncode z.1).length ≤ (bitEncode z).length := by
    rw [PolyRaw.encode_prod z]
    simp only [List.length_append, length_delimit]
    omega
  unfold cP
  omega

private theorem fst_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (p : α × β) :
    (bitEncode p.1).length ≤ (bitEncode p).length := by
  rw [PolyRaw.encode_prod p]
  simp only [List.length_append, length_delimit]
  omega

private theorem pVerts : PolyRaw vertsF := by
  have p11 : PolyRaw (fun r : ((Ctx × ℕ) × ℕ) × ℕ => r.1.1) :=
    PolyRaw.comp (f := fun r : ((Ctx × ℕ) × ℕ) × ℕ => r.1) (g := fun q : (Ctx × ℕ) × ℕ => q.1)
      PolyRaw.fst PolyRaw.fst
  have p112 : PolyRaw (fun r : ((Ctx × ℕ) × ℕ) × ℕ => r.1.1.2) :=
    PolyRaw.comp (f := fun r : ((Ctx × ℕ) × ℕ) × ℕ => r.1.1) (g := fun q : Ctx × ℕ => q.2) p11
      PolyRaw.snd
  have p12 : PolyRaw (fun r : ((Ctx × ℕ) × ℕ) × ℕ => r.1.2) :=
    PolyRaw.comp (f := fun r : ((Ctx × ℕ) × ℕ) × ℕ => r.1) (g := fun q : (Ctx × ℕ) × ℕ => q.2)
      PolyRaw.fst PolyRaw.snd
  have hk : PolyRaw (fun r : ((Ctx × ℕ) × ℕ) × ℕ => (r.1.1.2, r.1.2, r.2)) :=
    PolyRaw.pair p112 (PolyRaw.pair p12 PolyRaw.snd)
  have h₃ := PolyRaw.listMap (h := fun q : (Ctx × ℕ) × ℕ => List.range (hairF q + 1))
    (f := fun q k => (q.1.2, q.2, k)) (PolyRaw.range (PolyRaw.natAdd pHair (PolyRaw.const 1))
      (Wp + 1) fun q => by
        obtain ⟨⟨z, i⟩, b⟩ := q
        have h₁ := (le_W z).2 i b
        have h₂ := W_le (m_le z) (P_le z)
        have h₄ : (bitEncode z).length ≤ (bitEncode ((z, i), b)).length :=
          (fst_le (z, i)).trans (fst_le ((z, i), b))
        have h₃ := eval_mono Wp h₄
        simp only [Polynomial.eval_add, Polynomial.eval_one]
        omega) hk
  have h₂ := PolyRaw.listFlatMap (h := fun p : Ctx × ℕ => List.range (lenF p))
    (f := fun p b => (List.range (hairF (p, b) + 1)).map fun k => (p.2, b, k))
    (PolyRaw.range pLen Wp fun p => by
      obtain ⟨z, i⟩ := p
      have h₁ := (le_W z).1 i
      have h₂ := W_le (m_le z) (P_le z)
      have h₄ : (bitEncode z).length ≤ (bitEncode (z, i)).length := fst_le (z, i)
      have h₃ := eval_mono Wp h₄
      omega) h₃
  refine (PolyRaw.listFlatMap (h := fun z : Ctx => List.range (3 * cm z + 1))
    (f := fun z i => (List.range (lenF (z, i))).flatMap fun b =>
      (List.range (hairF ((z, i), b) + 1)).map fun k => (i, b, k))
    (PolyRaw.range (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3) pm) (PolyRaw.const 1))
      (3 * Polynomial.X + 1) fun z => by
        have := m_le z
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_ofNat, Polynomial.eval_one]
        omega) h₂).congr fun _ => rfl

private abbrev E := (Ctx × (Lbl × ℕ)) × (Lbl × ℕ)

private theorem pEdges : PolyRaw edgesF := by
  have hz : PolyRaw (fun z : Ctx => (vertsF z).zipIdx) := PolyRaw.comp pVerts PolyRaw.zipIdx
  have e11 : PolyRaw (fun r : E => r.1.1) :=
    PolyRaw.comp (f := fun r : E => r.1) (g := fun p : Ctx × (Lbl × ℕ) => p.1) PolyRaw.fst
      PolyRaw.fst
  have e12 : PolyRaw (fun r : E => r.1.2) :=
    PolyRaw.comp (f := fun r : E => r.1) (g := fun p : Ctx × (Lbl × ℕ) => p.2) PolyRaw.fst
      PolyRaw.snd
  have e121 : PolyRaw (fun r : E => r.1.2.1) :=
    PolyRaw.comp (f := fun r : E => r.1.2) (g := fun v : Lbl × ℕ => v.1) e12 PolyRaw.fst
  have e122 : PolyRaw (fun r : E => r.1.2.2) :=
    PolyRaw.comp (f := fun r : E => r.1.2) (g := fun v : Lbl × ℕ => v.2) e12 PolyRaw.snd
  have e21 : PolyRaw (fun r : E => r.2.1) :=
    PolyRaw.comp (f := fun r : E => r.2) (g := fun v : Lbl × ℕ => v.1) PolyRaw.snd PolyRaw.fst
  have e22 : PolyRaw (fun r : E => r.2.2) :=
    PolyRaw.comp (f := fun r : E => r.2) (g := fun v : Lbl × ℕ => v.2) PolyRaw.snd PolyRaw.snd
  have hpar : PolyRaw (fun r : E => parF (r.1.1, r.1.2.1)) :=
    PolyRaw.comp (f := fun r : E => (r.1.1, r.1.2.1)) (PolyRaw.pair e11 e121) pPar
  have htest : PolyRaw (fun r : E => decide (r.2.1 = parF (r.1.1, r.1.2.1))) :=
    (PolyRaw.comp (f := fun r : E => (r.2.1, parF (r.1.1, r.1.2.1))) (PolyRaw.pair e21 hpar)
      pLblEq).congr fun _ => rfl
  have hw : PolyRaw (fun r : E =>
      if r.2.1 = parF (r.1.1, r.1.2.1) then [(r.2.2, r.1.2.2)] else []) :=
    pIte htest (PolyRaw.singleton (PolyRaw.pair e22 e122)) PolyRaw.nil
  have hin := PolyRaw.listFlatMap (h := fun p : Ctx × (Lbl × ℕ) => (vertsF p.1).zipIdx)
    (f := fun p w => if w.1 = parF (p.1, p.2.1) then [(w.2, p.2.2)] else [])
    (PolyRaw.comp (f := fun p : Ctx × (Lbl × ℕ) => p.1) PolyRaw.fst hz) hw
  have hv : PolyRaw (fun p : Ctx × (Lbl × ℕ) => p.2.1) :=
    PolyRaw.comp (f := fun p : Ctx × (Lbl × ℕ) => p.2) (g := fun v : Lbl × ℕ => v.1) PolyRaw.snd
      PolyRaw.fst
  have htest₀ : PolyRaw (fun p : Ctx × (Lbl × ℕ) => decide (p.2.1 = ((0, 0, 0) : Lbl))) :=
    (PolyRaw.comp (f := fun p : Ctx × (Lbl × ℕ) => (p.2.1, ((0, 0, 0) : Lbl)))
      (PolyRaw.pair hv (PolyRaw.const _)) pLblEq).congr fun _ => rfl
  have hf := pIte htest₀ (PolyRaw.nil (α := Ctx × (Lbl × ℕ)) (β := ℕ × ℕ)) hin
  exact (PolyRaw.listFlatMap (h := fun z : Ctx => (vertsF z).zipIdx)
    (f := fun z v => if v.1 = (0, 0, 0) then [] else
      (vertsF z).zipIdx.flatMap fun w => if w.1 = parF (z, v.1) then [(w.2, v.2)] else [])
    hz hf).congr fun _ => rfl

private theorem pInst : PolyRaw (fun z : Ctx => (cG z).inst) :=
  (PolyRaw.pair (PolyRaw.comp pVerts PolyRaw.length) (PolyRaw.pair pEdges pK)).congr fun z => by
    change ((vertsF z).length, edgesF z, (cG z).K) = ((cG z).verts.length,
      treeEdges (0, 0, 0) (cG z).par (cG z).verts, (cG z).K)
    rw [vertsF_eq, edgesF_eq]

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open ThreePartition (ThreePartitionInstance ThreePartitionFeasible threePartitionDec)

/-! ### The reduction on padded instances -/

-- A yes-instance and a no-instance.
private def yesI : Bandwidth.BandwidthInstance := (1, [], 1)

private def noI : Bandwidth.BandwidthInstance := (0, [], 0)

private theorem yes_ok : WellFormed yesI ∧ Bandwidth.BandwidthFeasible yesI := by
  change WellFormed (1, [], 1) ∧ Bandwidth.BandwidthFeasible (1, [], 1)
  have ht : (Graph (1, [], 1)).IsTree := SimpleGraph.IsTree.of_subsingleton
  refine ⟨⟨⟨List.nodup_nil, fun e he => absurd he List.not_mem_nil⟩, ht, fun v => ?_, Nat.one_pos,
    le_rfl⟩, ⟨[0], by decide, fun e he => absurd he List.not_mem_nil⟩⟩
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h₀ : (Graph (1, [], 1)).neighborFinset v = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
    exact ((SimpleGraph.mem_neighborFinset _ _ _).1 hw).ne (Subsingleton.elim _ _)
  rw [h₀, Finset.card_empty]
  omega

private theorem no_not : ¬ WellFormed noI := fun h => by
  have := h.2.2.2.1
  exact absurd this (by decide)

-- The check: a multiple of three numbers, each at most the target, the target at most the
-- padding, and the sum `m B`.
private def check (z : Ctx) : Bool :=
  decide (z.2.1.length % 3 = 0) && (z.2.1.all fun x => decide (x ≤ z.2.2)) &&
    decide (z.2.2 ≤ cP z) && decide ((cA z).sum = cm z * cB z)

private def redC (z : Ctx) : Bandwidth.BandwidthInstance :=
  if check z then (if z.2.1.length = 0 then yesI else (cG z).inst) else noI

private theorem pCheck : PolyRaw check := by
  have hl : PolyRaw (fun z : Ctx => z.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hB : PolyRaw (fun z : Ctx => z.2.2) := PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hlen : PolyRaw (fun z : Ctx => z.2.1.length) := PolyRaw.comp hl PolyRaw.length
  have h₁ := pEq (pMod hlen (PolyRaw.const 3)) (PolyRaw.const 0)
  have h₂ : PolyRaw (fun z : Ctx => z.2.1.all fun x => decide (x ≤ z.2.2)) := by
    have hm := PolyRaw.listMap (h := fun z : Ctx => z.2.1) (f := fun z x => decide (x ≤ z.2.2)) hl
      (pLe PolyRaw.snd (PolyRaw.comp (f := fun q : Ctx × ℕ => q.1) PolyRaw.fst hB))
    exact (polyAll hm).congr fun z => by simp [List.all_map]
  have h₃ := pLe hB pP
  have h₄ := pEq (PolyRaw.comp pAc polySum) (PolyRaw.natMul pm pB)
  exact (pAnd (pAnd (pAnd h₁ h₂) h₃) h₄).congr fun _ => rfl

private theorem pRedC : PolyRaw redC := by
  have hlen : PolyRaw (fun z : Ctx => z.2.1.length) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.length
  exact PolyRaw.ite pCheck (pIte (pEq hlen (PolyRaw.const 0)) (PolyRaw.const yesI) pInst)
    (PolyRaw.const noI)

-- The reduction is correct on padded instances whose target is at most the padding.
private theorem redC_iff (u : List Bool) (i : ThreePartitionInstance) (hB : i.2 ≤ u.length) :
    (ThreePartition.WellFormed i ∧ ThreePartitionFeasible i) ↔
      (WellFormed (redC (u, i)) ∧ Bandwidth.BandwidthFeasible (redC (u, i))) := by
  obtain ⟨a, B⟩ := i
  have hcB : cB (u, (a, B)) = B := min_eq_left hB
  have hcA : (∀ x ∈ a, x ≤ B) → cA (u, (a, B)) = a := fun ha => by
    change a.map (fun x => min x u.length) = a
    conv_rhs => rw [← List.map_id a]
    exact List.map_congr_left fun x hx => min_eq_left ((ha x hx).trans hB)
  have hcm : cm (u, (a, B)) = a.length / 3 := rfl
  by_cases hc : check (u, (a, B)) = true
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨h3, ha⟩, -⟩, hs⟩ := hc
    rw [hcA ha, hcm, hcB] at hs
    have hred : redC (u, (a, B)) = if a.length = 0 then yesI else (cG (u, (a, B))).inst := by
      simp only [redC, check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      rw [ite_eq_left ⟨⟨⟨h3, ha⟩, hB⟩, by rw [hcA ha, hcm, hcB]; exact hs⟩]
    rw [hred]
    by_cases h0 : a.length = 0
    · rw [ite_eq_left h0]
      refine iff_of_true ⟨by simp [ThreePartition.WellFormed, h0], ?_⟩ yes_ok
      refine ⟨[], by simp [h0], fun j hj => by simp [h0] at hj, fun t ht => by simp [h0] at ht⟩
    · rw [ite_eq_right h0]
      have hG : cG (u, (a, B)) = geo (a.length / 3) B a := by
        change geo (cm _) (cB _) (cA _) = _
        rw [hcm, hcB, hcA ha]
      rw [hG]
      have hm : 1 ≤ a.length / 3 := by omega
      have hl : a.length = 3 * (a.length / 3) := by omega
      rw [← feasible_iff hm hl ha hs]
      exact ⟨fun h => ⟨Geo.wellFormed_inst (geo_ok hm ha), h.2⟩, fun h => ⟨h3, h.2⟩⟩
  · have hred : redC (u, (a, B)) = noI := by
      simp only [redC]
      rw [ite_eq_right hc]
    rw [hred]
    refine iff_of_false (fun h => hc ?_) (fun h => no_not h.1)
    obtain ⟨hs, ha⟩ := le_of_threePartition h.2
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨h.1, ha⟩, hB⟩, ?_⟩
    rw [hcA ha, hcm, hcB]
    exact hs

-- Decoding the padding and the instance.
private theorem decode_pad (u y : List Bool) :
    bitDecode (α := Ctx) (delimit (bitEncode u) ++ y) =
      (bitDecode (α := ThreePartitionInstance) y).map fun i => (u, i) := by
  have hiff := decode_pair_isSome (α := List Bool) (β := ThreePartitionInstance)
    (delimit (bitEncode u) ++ y)
  simp only [undelimit_delimit, firstFrame_delimit, afterFrame_delimit, bitDecode_bitEncode,
    Option.isSome_some, Bool.true_and] at hiff
  cases h : bitDecode (α := ThreePartitionInstance) y with
  | none =>
    rw [h] at hiff
    simp only [Option.isSome_none] at hiff
    simpa using hiff
  | some i =>
    rw [h] at hiff
    simp only [Option.isSome_some] at hiff
    obtain ⟨⟨u', i'⟩, hz⟩ := Option.isSome_iff_exists.1 hiff
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hz
    rw [firstFrame_delimit, bitDecode_bitEncode] at h₁
    rw [afterFrame_delimit, h] at h₂
    cases h₁
    cases h₂
    simpa using hz

/-- **SAT reduces to BANDWIDTH for trees of maximum degree 3.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT40]; Garey, Graham, Johnson
and Knuth (1978). -/
public theorem satDec_polyManyOneRed_bandwidthTreesMaxDegreeThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bandwidthTreesMaxDegreeThreeDec := by
  obtain ⟨f, hf, hfe, p, hp⟩ := ThreePartition.satDec_polyManyOneRed_threePartition_bounded
  have hc : PolyCanonical Ctx := polyCanonical_prod (polyCanonical_list polyCanonical_bool)
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)
  have hd : PolyDecodable Ctx := polyDecodable_prod (polyDecodable_list polyDecodable_bool)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  have hs : IsPolyTime (fun x : List Bool =>
      delimit (bitEncode (List.replicate (p.eval x.length) true)) ++ f x) :=
    polyPack ((polyReplicate p).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode) hf
  have hr := PolyRaw.decodeElim hc hd pRedC noI
  refine ⟨fun x => bitEncode ((bitDecode (α := Ctx)
    (delimit (bitEncode (List.replicate (p.eval x.length) true)) ++ f x)).elim noI redC),
    (hs.comp hr).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  beta_reduce
  rw [hfe x, decode_pad]
  unfold threePartitionDec bandwidthTreesMaxDegreeThreeDec
  rw [bitDecode_bitEncode]
  cases h : bitDecode (α := ThreePartitionInstance) (f x) with
  | none =>
    dsimp only [Option.map_none, Option.elim_none]
    rw [eq_comm, decide_eq_false_iff_not]
    exact fun hh => no_not hh.1
  | some i =>
    dsimp only [Option.map_some, Option.elim_some]
    have hB : i.2 ≤ (List.replicate (p.eval x.length) true).length := by
      rw [List.length_replicate]
      exact (hp x i h).2
    rw [decide_eq_decide]
    exact redC_iff _ i hB

end MetaMathlibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThree
