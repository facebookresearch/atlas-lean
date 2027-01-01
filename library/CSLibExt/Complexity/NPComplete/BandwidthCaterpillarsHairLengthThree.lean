/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BANDWIDTH for caterpillars with hairs of length at most 3 is NP-complete

Source:
B. Monien, "The bandwidth minimization problem for caterpillars with hair length 3 is
NP-complete", SIAM Journal on Algebraic and Discrete Methods 7 (1986), 505-512,
doi:10.1137/0607057;
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT40] BANDWIDTH (the parent
problem).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import CSLibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSAT.Internal.PolyTools
import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition

/-!
# BANDWIDTH for caterpillars with hairs of length at most 3 is NP-hard

In the namespace `MetaMathlibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree`, this
module proves `satDec_polyManyOneRed_bandwidthCaterpillarsHairLengthThree`: a polynomial-time
many-one reduction from SAT (`Cslib.CookLevin.satDec`) to BANDWIDTH restricted to caterpillars with
hairs of length at most `3` (`bandwidthCaterpillarsHairLengthThreeDec`, defined in
`CSLibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThreeDefs`).

The reduction goes through 3-PARTITION with polynomially bounded numbers
(`ThreePartition.satDec_polyManyOneRed_threePartition_bounded` in the namespace
`MetaMathlibExt.Complexity.NPComplete`), so that a number can be written as that many vertices. If
the `3 m` numbers `a i` add up to `m B`, they become items of sizes `a i + B + 1` for `m` bins of
capacity `4 B + 3`. A bin has no room for four items, so bins that hold all the items hold three
each, with numbers adding up to `B`. With `λ = 5 m`, `q = 3 m λ + 2`, `w = 3 λ + 5 q`,
`W = 3 (λ + 1) + w (4 B + 3)` and bandwidth `K = W + q`, the body of the caterpillar consists of

* an end vertex with `2 K - 1` leaves;
* a floor of `D = 5 m + 4` vertices, in which those at positions `b` with `b % 5` equal to `2` or
  `4` have `2 W` leaves; those at `5 τ + 2` and `5 τ + 4` form wall `τ`, for `τ ≤ m`, and the floor
  between `5 τ + 4` and `5 τ + 7` is the gap of bin `τ`, for `τ < m`;
* the turning point of Monien's construction: seven vertices, of which the fourth has `K` hairs of
  length `3`, the third `2 K - 4` leaves and the sixth `K - 2` leaves;
* a returning path that, for item `i`, has `λ` plain vertices and then a vertex with
  `w (a i + B + 1)` leaves.

A packing of the items gives a placement of the vertices in rows of `K` columns, with the floor
stretched, every item in the gap of its bin, and the plain routing vertices of each returning-path
segment in dedicated columns (item centers share gap rows and may reuse column 1 in different rows).
It is injective and stretches every edge by at most `K`, so it compresses to an ordering of
bandwidth at most `K`. Conversely, in an ordering of bandwidth at most `K` the end vertex and its
neighbors fill an interval of `2 K + 1` positions, and the turning point with its hairs one of
`6 K + 1` positions.
Counting the vertices in further intervals shows that the floor and the returning path leave the
turning point on the same side, that the walls appear in order, that every item lies between two
consecutive walls, and that the items between two walls fit in one bin.

A 3-PARTITION instance is sent to a fixed no-instance if the length of its list is not a multiple of
`3`, if its target exceeds the polynomial bound, or if its numbers do not add up to `m B`. If it
passes these checks and its list is empty, it is sent to a fixed yes-instance.

## Main results

* `satDec_polyManyOneRed_bandwidthCaterpillarsHairLengthThree`, in the namespace
  `MetaMathlibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree`: SAT reduces to
  BANDWIDTH for caterpillars with hairs of length at most `3`.

## References

* B. Monien, "The bandwidth minimization problem for caterpillars with hair length 3 is
  NP-complete", SIAM Journal on Algebraic and Discrete Methods 7 (1986), 505-512,
  doi:10.1137/0607057 (not read; unverified; the turning point follows the description in
  Bodlaender's paper below).
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
  Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT40] BANDWIDTH (the parent
  problem).
* Hans L. Bodlaender, *Parameterized complexity of Bandwidth of Caterpillars and Weighted Path
  Emulation*, arXiv:2012.01226, Section 4.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree

/-! ### The instance of a rooted tree given by its list of vertices -/

section Tree

variable {α : Type} [DecidableEq α]

-- One edge for each vertex other than the root `r`, from the position of its parent to its own.
private def parentEdges (r : α) (par : α → α) (l : List α) : List (ℕ × ℕ) :=
  (l.filter fun v => v ≠ r).map fun v => (l.idxOf (par v), l.idxOf v)

private theorem mem_parentEdges {r : α} {par : α → α} {l : List α} {e : ℕ × ℕ} :
    e ∈ parentEdges r par l ↔ ∃ v ∈ l, v ≠ r ∧ (l.idxOf (par v), l.idxOf v) = e := by
  simp [parentEdges, and_assoc]

-- A rooted tree in which the vertices off the path `body` have at most two neighbors and reach
-- `body` in at most three steps towards the root is a caterpillar with hairs of length at most
-- three.
private theorem wellFormed_cat {r : α} {par : α → α} (ρ : α → ℕ) {l body : List α} {K : ℕ}
    (hl : l.Nodup) (hr : r ∈ l) (hpar : ∀ v ∈ l, v ≠ r → par v ∈ l ∧ ρ (par v) < ρ v)
    (hbl : ∀ v ∈ body, v ∈ l) (hbn : body.Nodup)
    (hch : body.IsChain fun v w => w ∈ l ∧ w ≠ r ∧ v = par w)
    (hdeg : ∀ v ∈ l, v ∉ body → ∃ s : Finset α, s.card ≤ 2 ∧ (v ≠ r → par v ∈ s) ∧
      ∀ w ∈ l, w ≠ r → par w = v → w ∈ s)
    (hdist : ∀ v ∈ l, v ∉ body → ∃ k ≤ 3, par^[k] v ∈ body ∧ ∀ i < k, par^[i] v ≠ r)
    (hK : 0 < K) (hKn : K ≤ l.length) : WellFormed (l.length, parentEdges r par l, K) := by
  classical
  have hpos : 0 < l.length := List.length_pos_of_mem hr
  -- The vertex of the graph at a member of the list.
  let φ : α → Fin l.length := fun v => ⟨l.idxOf v % l.length, Nat.mod_lt _ hpos⟩
  have hval : ∀ v ∈ l, (φ v).val = l.idxOf v := fun v hv =>
    Nat.mod_eq_of_lt (List.idxOf_lt_length_of_mem hv)
  have hφ : ∀ v ∈ l, l[(φ v).val] = v := fun v hv => by
    simp only [hval v hv, List.getElem_idxOf]
  have hφ' : ∀ a : Fin l.length, φ l[a.val] = a := fun a =>
    Fin.ext ((hval _ (List.getElem_mem _)).trans (hl.idxOf_getElem _ a.isLt))
  have hinj : ∀ v ∈ l, ∀ w ∈ l, φ v = φ w → v = w := fun v hv w hw h => by
    rw [← hφ v hv, ← hφ w hw, h]
  -- Two vertices are adjacent exactly when one is the parent of the other.
  have hadj : ∀ v ∈ l, ∀ w ∈ l, (Graph (l.length, parentEdges r par l, K)).Adj (φ v) (φ w) ↔
      (w ≠ r ∧ v = par w) ∨ (v ≠ r ∧ w = par v) := by
    have hm : ∀ v ∈ l, ∀ w ∈ l, ((φ v).val, (φ w).val) ∈ parentEdges r par l ↔
        w ≠ r ∧ v = par w := by
      intro v hv w hw
      rw [mem_parentEdges, hval v hv, hval w hw]
      constructor
      · rintro ⟨x, hx, hxr, h⟩
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
        obtain rfl := (List.idxOf_inj hx).1 h₂
        exact ⟨hxr, ((List.idxOf_inj (hpar x hx hxr).1).1 h₁).symm⟩
      · rintro ⟨hwr, rfl⟩
        exact ⟨w, hw, hwr, rfl⟩
    intro v hv w hw
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, hm v hv w hw,
      hm w hw v hv]
    refine ⟨fun h => h.2, fun h => ⟨fun he => ?_, h⟩⟩
    obtain rfl := hinj v hv w hw he
    have h' : v ≠ r ∧ v = par v := by tauto
    have := (hpar v hv h'.1).2
    rw [← h'.2] at this
    exact lt_irrefl _ this
  have hup : ∀ v ∈ l, v ≠ r → (Graph (l.length, parentEdges r par l, K)).Adj (φ v) (φ (par v)) :=
    fun v hv hvr => (hadj v hv _ (hpar v hv hvr).1).2 (.inr ⟨hvr, rfl⟩)
  -- The path of `k` steps towards the root.
  have hwalk : ∀ k, ∀ x ∈ l, (∀ i < k, par^[i] x ≠ r) →
      ∃ p : (Graph (l.length, parentEdges r par l, K)).Walk (φ x) (φ (par^[k] x)),
        p.length = k := by
    intro k
    induction k with
    | zero => exact fun x _ _ => ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ k ih =>
      intro x hx hk
      have hx₀ : x ≠ r := hk 0 (by omega)
      obtain ⟨p, hp⟩ := ih (par x) (hpar x hx hx₀).1 fun i hi => by
        rw [← Function.iterate_succ_apply]
        exact hk (i + 1) (by omega)
      rw [Function.iterate_succ_apply]
      exact ⟨SimpleGraph.Walk.cons (hup x hx hx₀) p, by rw [SimpleGraph.Walk.length_cons, hp]⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, body.map φ, ?_, ?_, fun v hv => ⟨?_, ?_⟩⟩, hK, hKn⟩
  · -- the edges are distinct
    refine (hl.filter _).map_on fun v hv w hw h => ?_
    exact (List.idxOf_inj (List.mem_filter.1 hv).1).1 (Prod.mk.inj h).2
  · -- the edges are proper and listed in one direction
    intro e he
    obtain ⟨v, hv, hvr, rfl⟩ := mem_parentEdges.1 he
    obtain ⟨hp, hlt⟩ := hpar v hv hvr
    refine ⟨List.idxOf_lt_length_of_mem hp, List.idxOf_lt_length_of_mem hv, fun h => ?_,
      fun h => ?_⟩
    · rw [(List.idxOf_inj hp).1 h] at hlt
      exact lt_irrefl _ hlt
    · obtain ⟨w, hw, hwr, h⟩ := mem_parentEdges.1 h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      obtain rfl := (List.idxOf_inj hw).1 h₂
      have := (hpar _ hw hwr).2
      rw [(List.idxOf_inj (hpar _ hw hwr).1).1 h₁] at this
      exact lt_asymm hlt this
  · -- the graph is connected and has fewer edges than vertices
    have hreach : ∀ n, ∀ v ∈ l, ρ v ≤ n →
        (Graph (l.length, parentEdges r par l, K)).Reachable (φ v) (φ r) := by
      intro n
      induction n with
      | zero =>
        intro v hv h
        by_cases hvr : v = r
        · rw [hvr]
        · have := (hpar v hv hvr).2
          omega
      | succ n ih =>
        intro v hv h
        by_cases hvr : v = r
        · rw [hvr]
        · have := (hpar v hv hvr).2
          exact (hup v hv hvr).reachable.trans (ih _ (hpar v hv hvr).1 (by omega))
    have hroot : ∀ a, (Graph (l.length, parentEdges r par l, K)).Reachable a (φ r) := fun a =>
      hφ' a ▸ hreach _ _ (List.getElem_mem a.isLt) le_rfl
    have hconn : (Graph (l.length, parentEdges r par l, K)).Connected :=
      @SimpleGraph.Connected.mk _ _ (fun a b => (hroot a).trans (hroot b).symm) ⟨φ r⟩
    refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨hconn, ?_⟩
    have hsub : (Graph (l.length, parentEdges r par l, K)).edgeSet ⊆
        ((l.filter fun v => v ≠ r).toFinset.image fun v => s(φ (par v), φ v) : Set _) := by
      intro e
      induction e with
      | _ a b =>
        intro h
        rw [SimpleGraph.mem_edgeSet, ← hφ' a, ← hφ' b,
          hadj _ (List.getElem_mem _) _ (List.getElem_mem _)] at h
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, List.mem_toFinset,
          List.mem_filter, decide_eq_true_eq]
        rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact ⟨_, ⟨List.getElem_mem b.isLt, h₁⟩, by rw [← h₂, hφ', hφ']⟩
        · exact ⟨_, ⟨List.getElem_mem a.isLt, h₁⟩, by rw [← h₂, hφ', hφ', Sym2.eq_swap]⟩
    have h₁ := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h₁
    have h₂ := h₁.trans (Finset.card_image_le.trans (List.toFinset_card_le _))
    have h₃ : (l.filter fun v => v ≠ r).length < l.length :=
      List.length_filter_lt_length_iff_exists.2 ⟨r, hr, by simp⟩
    have h₄ := hconn.card_vert_le_card_edgeSet_add_one
    rw [← Nat.card_coe_set_eq] at h₂
    have h₅ : Nat.card (Fin l.length) = l.length := Nat.card_fin _
    refine le_antisymm ?_ h₄
    exact (Nat.succ_le_of_lt (h₂.trans_lt h₃)).trans h₅.ge
  · -- the body has no repeated vertex
    exact hbn.map_on fun v hv w hw h => hinj v (hbl v hv) w (hbl w hw) h
  · -- consecutive body vertices are adjacent
    refine (List.isChain_map φ).2 (hch.imp fun {v w} h => ?_)
    obtain ⟨hw, hwr, rfl⟩ := h
    exact (hup w hw hwr).symm
  · -- the degrees off the body
    have hv' : l[v.val] ∉ body := fun h => hv (List.mem_map.2 ⟨_, h, hφ' v⟩)
    obtain ⟨s, hs, hs₁, hs₂⟩ := hdeg _ (List.getElem_mem v.isLt) hv'
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_le_card_of_injOn (fun w : Fin l.length => l[w.val]) (fun w hw => ?_)
      fun a _ b _ h => Fin.ext (hl.getElem_inj_iff.1 h)).trans hs
    have hw' := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
    rw [← hφ' v, ← hφ' w, hadj _ (List.getElem_mem _) _ (List.getElem_mem _)] at hw'
    rcases hw' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hs₂ _ (List.getElem_mem _) h₁ h₂.symm
    · change l[w.val] ∈ s
      rw [h₂]
      exact hs₁ h₁
  · -- the distances to the body
    have hv' : l[v.val] ∉ body := fun h => hv (List.mem_map.2 ⟨_, h, hφ' v⟩)
    obtain ⟨k, hk, hkb, hkr⟩ := hdist _ (List.getElem_mem v.isLt) hv'
    obtain ⟨p, hp⟩ := hwalk k _ (List.getElem_mem v.isLt) hkr
    refine ⟨φ (par^[k] l[v.val]), List.mem_map.2 ⟨_, hkb, rfl⟩, ?_⟩
    have h₁ := SimpleGraph.dist_le p
    rw [hp, hφ' v] at h₁
    omega

-- An injective placement of the vertices on the natural numbers in which every edge has length at
-- most `K` gives an ordering of bandwidth at most `K`: list the vertices in the order of their
-- places.
private theorem feasible_of_places {r : α} {par : α → α} {l : List α} {K : ℕ} (hl : l.Nodup)
    (hpar : ∀ v ∈ l, v ≠ r → par v ∈ l) (g : α → ℕ) (hinj : ∀ v ∈ l, ∀ w ∈ l, g v = g w → v = w)
    (hg : ∀ v ∈ l, v ≠ r → g v ≤ g (par v) + K ∧ g (par v) ≤ g v + K) :
    Bandwidth.BandwidthFeasible (l.length, parentEdges r par l, K) := by
  -- the position in `l` of the vertex at place `p`, if there is one
  let hit : ℕ → Option ℕ := fun p => l.findIdx? fun v => g v = p
  have hit_iff : ∀ p i, hit p = some i ↔ ∃ v ∈ l, g v = p ∧ l.idxOf v = i := by
    intro p i
    simp only [hit, List.findIdx?_eq_some_iff_getElem, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, h, -⟩
      exact ⟨l[i], List.getElem_mem hi, h, hl.idxOf_getElem i hi⟩
    · rintro ⟨v, hv, rfl, rfl⟩
      have hi := List.idxOf_lt_length_of_mem hv
      refine ⟨hi, by rw [List.getElem_idxOf], fun j hj h => ?_⟩
      have h₁ := hinj _ (List.getElem_mem (hj.trans hi)) _ hv h
      rw [← h₁, hl.idxOf_getElem] at hj
      exact lt_irrefl _ hj
  obtain ⟨N, hN⟩ : ∃ N, ∀ v ∈ l, g v < N :=
    ⟨(l.map g).sum + 1, fun v hv => Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem hv))⟩
  -- the place of a vertex in the list is the number of occupied places before it
  have hidx : ∀ v ∈ l, ((List.range N).filterMap hit).idxOf (l.idxOf v) =
      ((List.range (g v)).filterMap hit).length := by
    intro v hv
    have h₁ : hit (g v) = some (l.idxOf v) := (hit_iff _ _).2 ⟨v, hv, rfl, rfl⟩
    have h₂ : l.idxOf v ∉ (List.range (g v)).filterMap hit := by
      intro h
      obtain ⟨p, hp, hp'⟩ := List.mem_filterMap.1 h
      obtain ⟨w, hw, hwp, hwv⟩ := (hit_iff _ _).1 hp'
      obtain rfl := (List.idxOf_inj hw).1 hwv
      exact absurd (List.mem_range.1 hp) (by omega)
    have h₃ : N = g v + (1 + (N - g v - 1)) := by
      have := hN v hv
      omega
    rw [h₃, List.range_add, List.filterMap_append, List.idxOf_append_of_notMem h₂, Nat.add_comm 1,
      List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.filterMap_cons_some h₁,
      List.idxOf_cons_self, Nat.add_zero]
  have hle : ∀ a b, a ≤ b → ((List.range a).filterMap hit).length ≤
      ((List.range b).filterMap hit).length ∧ ((List.range b).filterMap hit).length ≤
        ((List.range a).filterMap hit).length + (b - a) := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [List.range_add, List.filterMap_append, List.length_append]
    have := List.length_filterMap_le hit ((List.range c).map fun x => a + x)
    rw [List.length_map, List.length_range] at this
    omega
  refine ⟨(List.range N).filterMap hit, ?_, fun e he => ?_⟩
  · refine (List.perm_ext_iff_of_nodup (List.nodup_range.filterMap fun p p' i h h' => ?_)
      List.nodup_range).2 fun i => ?_
    · obtain ⟨v, hv, rfl, h₁⟩ := (hit_iff _ _).1 h
      obtain ⟨w, hw, rfl, h₂⟩ := (hit_iff _ _).1 h'
      rw [(List.idxOf_inj hv).1 (h₁.trans h₂.symm)]
    · rw [List.mem_filterMap, List.mem_range]
      constructor
      · rintro ⟨p, -, h⟩
        obtain ⟨v, hv, -, rfl⟩ := (hit_iff _ _).1 h
        exact List.idxOf_lt_length_of_mem hv
      · intro (hi : i < l.length)
        exact ⟨g l[i], List.mem_range.2 (hN _ (List.getElem_mem hi)),
          (hit_iff _ _).2 ⟨l[i], List.getElem_mem hi, rfl, hl.idxOf_getElem i hi⟩⟩
  · obtain ⟨v, hv, hvr, rfl⟩ := mem_parentEdges.1 he
    have hK := hg v hv hvr
    change Nat.dist (List.idxOf (l.idxOf (par v)) _) (List.idxOf (l.idxOf v) _) ≤ K
    rw [hidx v hv, hidx _ (hpar v hv hvr)]
    unfold Nat.dist
    rcases le_total (g v) (g (par v)) with h | h
    · have := hle _ _ h
      omega
    · have := hle _ _ h
      omega

-- The positions of the vertices in an ordering of bandwidth at most `K`.
private theorem exists_positions {r : α} {par : α → α} {l : List α} {K : ℕ}
    (h : Bandwidth.BandwidthFeasible (l.length, parentEdges r par l, K)) :
    ∃ f : α → ℕ, (∀ v ∈ l, f v < l.length) ∧ (∀ v ∈ l, ∀ w ∈ l, f v = f w → v = w) ∧
      ∀ v ∈ l, v ≠ r → f v ≤ f (par v) + K ∧ f (par v) ≤ f v + K := by
  obtain ⟨s, hs, hK⟩ := h
  have hmem : ∀ v ∈ l, l.idxOf v ∈ s := fun v hv =>
    hs.mem_iff.2 (List.mem_range.2 (List.idxOf_lt_length_of_mem hv))
  refine ⟨fun v => s.idxOf (l.idxOf v), fun v hv => ?_, fun v hv w hw h => ?_, fun v hv hvr => ?_⟩
  · have := List.idxOf_lt_length_of_mem (hmem v hv)
    rwa [hs.length_eq, List.length_range] at this
  · exact (List.idxOf_inj hv).1 ((List.idxOf_inj (hmem v hv)).1 h)
  · have h₁ : Nat.dist (s.idxOf (l.idxOf (par v))) (s.idxOf (l.idxOf v)) ≤ K :=
      hK _ (mem_parentEdges.2 ⟨v, hv, hvr, rfl⟩)
    unfold Nat.dist at h₁
    dsimp only
    omega

end Tree

/-! ### The construction

A vertex is a triple `(b, j, k) : Lbl`: its position `b` on the body, the hair `j` at that position
and its position `k` on that hair (`j = k = 0` for the body vertex itself).
-/

private abbrev Lbl := ℕ × ℕ × ℕ

-- The vertices of a body of `N` vertices with `nh b` hairs of length `hl b` at position `b`.
private def labels (N : ℕ) (nh hl : ℕ → ℕ) : List Lbl :=
  (List.range N).flatMap fun b => (b, 0, 0) :: (List.range (nh b)).flatMap fun j =>
    (List.range (hl b)).map fun k => (b, j, k + 1)

private theorem mem_labels {N : ℕ} {nh hl : ℕ → ℕ} {b j k : ℕ} :
    (b, j, k) ∈ labels N nh hl ↔ b < N ∧ ((j = 0 ∧ k = 0) ∨ (j < nh b ∧ 0 < k ∧ k ≤ hl b)) := by
  simp only [labels, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨b', hb, ⟨rfl, rfl, rfl⟩ | ⟨j', hj, k', hk, rfl, rfl, rfl⟩⟩
    · exact ⟨hb, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨hb, .inr ⟨hj, by omega, by omega⟩⟩
  · rintro ⟨hb, ⟨rfl, rfl⟩ | ⟨hj, hk, hk'⟩⟩
    · exact ⟨b, hb, .inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨b, hb, .inr ⟨j, hj, k - 1, by omega, rfl, rfl, by omega⟩⟩

private theorem fst_of_mem_block {nh hl : ℕ → ℕ} {b : ℕ} {x : Lbl}
    (hx : x ∈ (b, 0, 0) :: (List.range (nh b)).flatMap fun j =>
      (List.range (hl b)).map fun k => (b, j, k + 1)) : x.1 = b := by
  simp only [List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range] at hx
  rcases hx with rfl | ⟨j, -, k, -, rfl⟩ <;> rfl

private theorem nodup_labels (N : ℕ) (nh hl : ℕ → ℕ) : (labels N nh hl).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun b _ => ?_, ?_⟩
  · refine List.nodup_cons.2 ⟨?_, List.nodup_flatMap.2 ⟨fun j _ => ?_, ?_⟩⟩
    · simp
    · exact List.nodup_range.map fun k k' h => by simpa using h
    · refine List.nodup_range.imp fun {j j'} h => ?_
      intro x hx hx'
      simp only [List.mem_map, List.mem_range] at hx hx'
      obtain ⟨k, -, rfl⟩ := hx
      obtain ⟨k', -, h'⟩ := hx'
      simp only [Prod.mk.injEq] at h'
      exact h h'.2.1.symm
  · refine List.nodup_range.imp fun {b b'} h => ?_
    intro x hx hx'
    exact h ((fst_of_mem_block hx).symm.trans (fst_of_mem_block hx'))

-- The sizes: `m` bins of capacity `T` and `3 m` items of sizes `A i`.
private structure Geo where
  m : ℕ
  T : ℕ
  A : ℕ → ℕ

namespace Geo

variable (G : Geo)

-- The number of plain vertices of the returning path before each item.
private def lam : ℕ := 5 * G.m
-- One more than the number of free columns at the end of a row of a wall.
private def q : ℕ := 3 * G.m * G.lam + 2
-- The number of leaves of an item per unit of its size.
private def wt : ℕ := 3 * G.lam + 5 * G.q
-- The number of columns of a row of a wall taken by hairs.
private def W : ℕ := 3 * (G.lam + 1) + G.wt * G.T
-- The target bandwidth bound.
private def K : ℕ := G.W + G.q
-- The last vertex of the floor.
private def D : ℕ := 4 + 5 * G.m
-- The first vertex of the returning path.
private def Y : ℕ := G.D + 8
-- The first vertex of the part of the returning path that leads to item `i`.
private def yb (i : ℕ) : ℕ := G.Y + i * (G.lam + 1)
-- The number of body vertices.
private def NB : ℕ := G.Y + 3 * G.m * (G.lam + 1)

-- The number of hairs at each body vertex.
private def nh (b : ℕ) : ℕ :=
  if b = 0 then 2 * G.K - 1
  else if b ≤ G.D then (if b % 5 = 2 ∨ b % 5 = 4 then 2 * G.W else 0)
  else if b = G.D + 3 then 2 * G.K - 4
  else if b = G.D + 4 then G.K
  else if b = G.D + 6 then G.K - 2
  else if G.Y ≤ b ∧ (b - G.Y) % (G.lam + 1) = G.lam then
    G.wt * G.A ((b - G.Y) / (G.lam + 1))
  else 0

-- The length of the hairs at each body vertex.
private def hl (b : ℕ) : ℕ := if b = G.D + 4 then 3 else 1

-- The parent of a vertex, towards the end `(0, 0, 0)` of the body.
private def cpar : Lbl → Lbl
  | (b, j, k + 2) => (b, j, k + 1)
  | (b, _, 1) => (b, 0, 0)
  | (b + 1, _, 0) => (b, 0, 0)
  | (0, _, 0) => (0, 0, 0)

private def verts : List Lbl := labels G.NB G.nh G.hl

private def inst : Bandwidth.BandwidthInstance :=
  (G.verts.length, parentEdges (0, 0, 0) cpar G.verts, G.K)

private structure Ok : Prop where
  m_pos : 1 ≤ G.m
  T_pos : 1 ≤ G.T
  A_big : ∀ i, G.T < 4 * G.A i

variable {G}

private theorem yb_sub (i r : ℕ) : G.yb i + r - G.Y = r + (G.lam + 1) * i := by
  unfold yb
  rw [Nat.mul_comm]
  omega

private theorem yb_div (i r : ℕ) (hr : r < G.lam + 1) :
    (G.yb i + r - G.Y) / (G.lam + 1) = i ∧ (G.yb i + r - G.Y) % (G.lam + 1) = r := by
  rw [yb_sub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hr]
  exact ⟨by omega, rfl⟩

private theorem yb_ge (i r : ℕ) : G.Y ≤ G.yb i + r := by
  unfold yb
  omega

private theorem yb_lt {i r : ℕ} (hi : i < 3 * G.m) (hr : r < G.lam + 1) : G.yb i + r < G.NB := by
  have h := Nat.mul_le_mul_right (G.lam + 1) (show i + 1 ≤ 3 * G.m by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  unfold yb NB
  omega

private theorem yb_mono {i i' r r' : ℕ} (h : i < i') (hr : r < G.lam + 1) :
    G.yb i + r < G.yb i' + r' := by
  have h := Nat.mul_le_mul_right (G.lam + 1) (show i + 1 ≤ i' by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  unfold yb
  omega

private theorem yb_inj {i i' r r' : ℕ} (hr : r < G.lam + 1) (hr' : r' < G.lam + 1)
    (h : G.yb i + r = G.yb i' + r') : i = i' ∧ r = r' := by
  rcases lt_trichotomy i i' with hi | rfl | hi
  · exact absurd h (yb_mono (r' := r') hi hr).ne
  · exact ⟨rfl, by omega⟩
  · exact absurd h (yb_mono (r' := r) hi hr').ne'

-- The shapes of the vertices.
private inductive View (G : Geo) : Lbl → Prop
  | leg (j : ℕ) (hj : j < 2 * G.K - 1) : View G (0, j, 1)
  | floor (b : ℕ) (hb : b ≤ G.D) : View G (b, 0, 0)
  | wall (b j : ℕ) (hb : b ≤ G.D) (hh : b % 5 = 2 ∨ b % 5 = 4) (hj : j < 2 * G.W) :
      View G (b, j, 1)
  | turn (e : ℕ) (he : e < 7) : View G (G.D + 1 + e, 0, 0)
  | cleaf (j : ℕ) (hj : j < 2 * G.K - 4) : View G (G.D + 3, j, 1)
  | dhair (j k : ℕ) (hj : j < G.K) (hk : k < 3) : View G (G.D + 4, j, k + 1)
  | fleaf (j : ℕ) (hj : j < G.K - 2) : View G (G.D + 6, j, 1)
  | light (i r : ℕ) (hi : i < 3 * G.m) (hr : r < G.lam) : View G (G.yb i + r, 0, 0)
  | item (i : ℕ) (hi : i < 3 * G.m) : View G (G.yb i + G.lam, 0, 0)
  | leaf (i j : ℕ) (hi : i < 3 * G.m) (hj : j < G.wt * G.A i) : View G (G.yb i + G.lam, j, 1)

private theorem nh_yb {i : ℕ} : G.nh (G.yb i + G.lam) = G.wt * G.A i := by
  obtain ⟨h₁, h₂⟩ := yb_div (G := G) i G.lam (by omega)
  have hY := yb_ge (G := G) i G.lam
  have hD : G.Y = G.D + 8 := rfl
  unfold nh
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hY, h₂⟩, h₁]

private theorem view_of_mem {v : Lbl} (hv : v ∈ G.verts) : View G v := by
  have hD : G.Y = G.D + 8 := rfl
  obtain ⟨b, j, k⟩ := v
  obtain ⟨hb, ⟨rfl, rfl⟩ | ⟨hj, hk, hk'⟩⟩ := mem_labels.1 hv
  · by_cases h₁ : b ≤ G.D
    · exact .floor b h₁
    by_cases h₂ : b ≤ G.D + 7
    · obtain ⟨e, rfl⟩ : ∃ e, b = G.D + 1 + e := ⟨b - (G.D + 1), by omega⟩
      exact .turn e (by omega)
    obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < G.lam + 1 ∧ b = G.yb i + r :=
      ⟨(b - G.Y) / (G.lam + 1), (b - G.Y) % (G.lam + 1), Nat.mod_lt _ (by omega), by
        have := Nat.div_add_mod (b - G.Y) (G.lam + 1)
        unfold yb
        rw [Nat.mul_comm] at this
        omega⟩
    have hi : i < 3 * G.m := by
      by_contra hc
      have h := Nat.mul_le_mul_right (G.lam + 1) (show 3 * G.m ≤ i by omega)
      unfold yb NB at hb
      omega
    rcases Nat.lt_or_ge r G.lam with h | h
    · exact .light i r hi h
    · obtain rfl : r = G.lam := by omega
      exact .item i hi
  · unfold hl at hk'
    unfold nh at hj
    by_cases h₀ : b = 0
    · subst h₀
      rw [ite_eq_left rfl] at hj
      rw [ite_eq_right (by omega)] at hk'
      obtain rfl : k = 1 := by omega
      exact .leg j hj
    rw [ite_eq_right h₀] at hj
    by_cases h₁ : b ≤ G.D
    · rw [ite_eq_left h₁] at hj
      rw [ite_eq_right (by omega)] at hk'
      obtain rfl : k = 1 := by omega
      by_cases hh : b % 5 = 2 ∨ b % 5 = 4
      · rw [ite_eq_left hh] at hj
        exact .wall b j h₁ hh hj
      · rw [ite_eq_right hh] at hj
        omega
    rw [ite_eq_right h₁] at hj
    by_cases h₃ : b = G.D + 3
    · subst h₃
      rw [ite_eq_left rfl] at hj
      rw [ite_eq_right (by omega)] at hk'
      obtain rfl : k = 1 := by omega
      exact .cleaf j hj
    rw [ite_eq_right h₃] at hj
    by_cases h₄ : b = G.D + 4
    · subst h₄
      rw [ite_eq_left rfl] at hj
      rw [ite_eq_left rfl] at hk'
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact .dhair j k hj (by omega)
    rw [ite_eq_right h₄] at hj
    rw [ite_eq_right h₄] at hk'
    obtain rfl : k = 1 := by omega
    by_cases h₆ : b = G.D + 6
    · subst h₆
      rw [ite_eq_left rfl] at hj
      exact .fleaf j hj
    rw [ite_eq_right h₆] at hj
    by_cases h₇ : G.Y ≤ b ∧ (b - G.Y) % (G.lam + 1) = G.lam
    · rw [ite_eq_left h₇] at hj
      obtain ⟨i, rfl⟩ : ∃ i, b = G.yb i + G.lam :=
        ⟨(b - G.Y) / (G.lam + 1), by
          have := Nat.div_add_mod (b - G.Y) (G.lam + 1)
          unfold yb
          rw [h₇.2, Nat.mul_comm] at this
          omega⟩
      obtain ⟨e₁, -⟩ := yb_div (G := G) i G.lam (by omega)
      rw [e₁] at hj
      have hi : i < 3 * G.m := by
        by_contra hc
        have h := Nat.mul_le_mul_right (G.lam + 1) (show 3 * G.m ≤ i by omega)
        unfold yb NB at hb
        omega
      exact .leaf i j hi hj
    · rw [ite_eq_right h₇] at hj
      omega

private theorem D_lt_NB : G.D + 7 < G.NB := by
  unfold NB Y
  omega

private theorem mem_of_view {v : Lbl} (hv : View G v) : v ∈ G.verts := by
  have hD : G.Y = G.D + 8 := rfl
  have hNB := D_lt_NB (G := G)
  have hDm : G.D = 4 + 5 * G.m := rfl
  cases hv with
  | leg j hj =>
    refine mem_labels.2 ⟨by omega, .inr ⟨?_, by omega, ?_⟩⟩
    · unfold nh
      rw [ite_eq_left rfl]
      exact hj
    · unfold hl
      rw [ite_eq_right (by omega)]
  | floor b hb => exact mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩
  | wall b j hb hh hj =>
    refine mem_labels.2 ⟨by omega, .inr ⟨?_, by omega, ?_⟩⟩
    · unfold nh
      rw [ite_eq_right (by omega), ite_eq_left hb, ite_eq_left hh]
      exact hj
    · unfold hl
      rw [ite_eq_right (by omega)]
  | turn e he => exact mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩
  | cleaf j hj =>
    refine mem_labels.2 ⟨by omega, .inr ⟨?_, by omega, ?_⟩⟩
    · unfold nh
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      exact hj
    · unfold hl
      rw [ite_eq_right (by omega)]
  | dhair j k hj hk =>
    refine mem_labels.2 ⟨by omega, .inr ⟨?_, by omega, ?_⟩⟩
    · unfold nh
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl]
      exact hj
    · unfold hl
      rw [ite_eq_left rfl]
      omega
  | fleaf j hj =>
    refine mem_labels.2 ⟨by omega, .inr ⟨?_, by omega, ?_⟩⟩
    · unfold nh
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl]
      exact hj
    · unfold hl
      rw [ite_eq_right (by omega)]
  | light i r hi hr => exact mem_labels.2 ⟨yb_lt hi (by omega), .inl ⟨rfl, rfl⟩⟩
  | item i hi => exact mem_labels.2 ⟨yb_lt hi (by omega), .inl ⟨rfl, rfl⟩⟩
  | leaf i j hi hj =>
    have hY := yb_ge (G := G) i G.lam
    refine mem_labels.2 ⟨yb_lt hi (by omega), .inr ⟨?_, by omega, ?_⟩⟩
    · rw [nh_yb]
      exact hj
    · unfold hl
      rw [ite_eq_right (by omega)]

private theorem mem_verts_iff {v : Lbl} : v ∈ G.verts ↔ View G v :=
  ⟨view_of_mem, mem_of_view⟩

private theorem par_body {b : ℕ} (hb : 0 < b) : cpar (b, 0, 0) = (b - 1, 0, 0) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hb.ne'
  rfl

private theorem K_ge : 2 ≤ G.K := by
  unfold K q
  omega

-- The parent of a vertex other than `(0, 0, 0)` is a vertex, closer to `(0, 0, 0)`.
private theorem par_mem (hG : G.Ok) {v : Lbl} (hv : v ∈ G.verts) (h : v ≠ (0, 0, 0)) :
    cpar v ∈ G.verts ∧ 4 * (cpar v).1 + (cpar v).2.2 < 4 * v.1 + v.2.2 := by
  have hD : G.Y = G.D + 8 := rfl
  have hDm : G.D = 4 + 5 * G.m := rfl
  have hlam : G.lam = 5 * G.m := rfl
  have hm := hG.m_pos
  rw [mem_verts_iff] at hv ⊢
  cases hv with
  | leg j hj => exact ⟨.floor 0 (by omega), by simp [cpar]⟩
  | floor b hb =>
    have hb0 : 0 < b := Nat.pos_of_ne_zero fun h' => h (by rw [h'])
    rw [par_body hb0]
    exact ⟨.floor _ (by omega), by simp only; omega⟩
  | wall b j hb hh hj => exact ⟨.floor b hb, by simp [cpar]⟩
  | turn e he =>
    rw [par_body (by omega)]
    refine ⟨?_, by simp only; omega⟩
    rcases Nat.eq_zero_or_pos e with rfl | he₀
    · exact .floor _ (by omega)
    · rw [show G.D + 1 + e - 1 = G.D + 1 + (e - 1) by omega]
      exact .turn _ (by omega)
  | cleaf j hj => exact ⟨.turn 2 (by omega), by simp [cpar]⟩
  | dhair j k hj hk =>
    rcases k with _ | k
    · exact ⟨.turn 3 (by omega), by simp [cpar]⟩
    · exact ⟨.dhair j k hj (by omega), by simp [cpar]⟩
  | fleaf j hj => exact ⟨.turn 5 (by omega), by simp [cpar]⟩
  | light i r hi hr =>
    have hY := yb_ge (G := G) i r
    rw [par_body (by omega)]
    refine ⟨?_, by simp only; omega⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr₀
    · rcases Nat.eq_zero_or_pos i with rfl | hi₀
      · have e : G.yb 0 + 0 - 1 = G.D + 1 + 6 := by unfold yb; omega
        rw [e]
        exact .turn 6 (by omega)
      · have e : G.yb i + 0 - 1 = G.yb (i - 1) + G.lam := by
          unfold yb
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi₀.ne'
          rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
          omega
        rw [e]
        exact .item _ (by omega)
    · rw [show G.yb i + r - 1 = G.yb i + (r - 1) by omega]
      exact .light _ _ hi (by omega)
  | item i hi =>
    have hY := yb_ge (G := G) i G.lam
    rw [par_body (by omega)]
    refine ⟨?_, by simp only; omega⟩
    rw [show G.yb i + G.lam - 1 = G.yb i + (G.lam - 1) by omega]
    exact .light _ _ hi (by omega)
  | leaf i j hi hj => exact ⟨.item i hi, by simp [cpar]⟩

-- The only possible child of a hair vertex is the next vertex on its hair.
private theorem eq_of_par_eq {w : Lbl} {b j k : ℕ} (hk : 0 < k) (h : cpar w = (b, j, k)) :
    w = (b, j, k + 1) := by
  obtain ⟨b', j', k'⟩ := w
  rcases k' with _ | _ | k'
  · rcases b' with _ | b' <;> simp [cpar] at h <;> omega
  · simp [cpar] at h
    omega
  · simp only [cpar, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

-- The body of the caterpillar.
private def body (G : Geo) : List Lbl := (List.range G.NB).map fun b => (b, 0, 0)

private theorem mem_body {b j k : ℕ} : (b, j, k) ∈ G.body ↔ b < G.NB ∧ j = 0 ∧ k = 0 := by
  simp only [body, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨b', hb, rfl, rfl, rfl⟩
    exact ⟨hb, rfl, rfl⟩
  · rintro ⟨hb, rfl, rfl⟩
    exact ⟨b, hb, rfl, rfl, rfl⟩

-- The vertices off the body are hair vertices.
private theorem hair_of_not_mem_body {v : Lbl} (hv : v ∈ G.verts) (hvb : v ∉ G.body) :
    ∃ b j k, v = (b, j, k) ∧ 0 < k ∧ k ≤ 3 := by
  obtain ⟨b, j, k⟩ := v
  obtain ⟨hb, ⟨rfl, rfl⟩ | ⟨-, hk, hk'⟩⟩ := mem_labels.1 hv
  · exact absurd (mem_body.2 ⟨hb, rfl, rfl⟩) hvb
  · refine ⟨b, j, k, rfl, hk, hk'.trans ?_⟩
    unfold hl
    split <;> omega

-- The first `K` leaves at the end vertex are distinct vertices.
private theorem K_le_length : G.K ≤ G.verts.length := by
  have hn : ((List.range G.K).map fun j => ((0, j, 1) : Lbl)).Nodup :=
    List.nodup_range.map fun j j' h => by simpa using h
  have hs : ((List.range G.K).map fun j => ((0, j, 1) : Lbl)) ⊆ G.verts := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
    have := List.mem_range.1 hj
    exact mem_verts_iff.2 (.leg _ (by omega))
  simpa using (hn.subperm hs).length_le

private theorem wellFormed_inst (hG : G.Ok) : WellFormed G.inst := by
  classical
  have hK := K_ge (G := G)
  refine wellFormed_cat (body := G.body) (fun v => 4 * v.1 + v.2.2) (nodup_labels _ _ _)
    (mem_verts_iff.2 (.floor 0 (Nat.zero_le _))) (fun v hv h => par_mem hG hv h) (fun v hv => ?_)
    (List.nodup_range.map fun b b' h => by simpa using h) ?_ (fun v hv hvb => ?_)
    (fun v hv hvb => ?_) (by omega) K_le_length
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
    exact mem_labels.2 ⟨List.mem_range.1 hb, .inl ⟨rfl, rfl⟩⟩
  · refine (List.isChain_map _).2 ((List.isChain_range _ _).2 fun b hb => ?_)
    exact ⟨mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩, by simp, rfl⟩
  · obtain ⟨b, j, k, rfl, hk, -⟩ := hair_of_not_mem_body hv hvb
    refine ⟨{cpar (b, j, k), (b, j, k + 1)}, Finset.card_le_two, fun _ => by simp,
      fun w _ _ hw => ?_⟩
    rw [eq_of_par_eq hk hw]
    simp
  · obtain ⟨b, j, k, rfl, hk, hk'⟩ := hair_of_not_mem_body hv hvb
    obtain ⟨hb, -⟩ := mem_labels.1 hv
    refine ⟨k, hk', ?_, fun i hi => ?_⟩
    · interval_cases k <;> exact mem_body.2 ⟨hb, rfl, rfl⟩
    · interval_cases k <;> interval_cases i <;> simp [cpar]

end Geo

/-! ### From a packing to a layout

The layout puts the vertex with row `r` and column `c`, where `c < K`, at position `r * K + c`.
-/

-- The row of the gap of bin `τ`.
private def gapRow (τ : ℕ) : ℕ := 6 + 5 * τ

-- The row `r` steps from row `s` towards row `d`.
private def toward (s d r : ℕ) : ℕ := if d ≤ s then s - r else s + r

-- Two places whose positions differ by at most the bandwidth.
private def Near (p p' : ℕ × ℕ) : Prop :=
  p.1 = p'.1 ∨ (p'.1 = p.1 + 1 ∧ p'.2 ≤ p.2) ∨ (p.1 = p'.1 + 1 ∧ p.2 ≤ p'.2)

private theorem near_iff (r c r' c' : ℕ) :
    Near (r, c) (r', c') ↔ r = r' ∨ (r' = r + 1 ∧ c' ≤ c) ∨ (r = r' + 1 ∧ c ≤ c') :=
  Iff.rfl

private theorem pos_near {K : ℕ} {p p' : ℕ × ℕ} (hc : p.2 < K) (hc' : p'.2 < K) (h : Near p p') :
    p.1 * K + p.2 ≤ p'.1 * K + p'.2 + K ∧ p'.1 * K + p'.2 ≤ p.1 * K + p.2 + K := by
  obtain ⟨r, c⟩ := p
  obtain ⟨r', c'⟩ := p'
  simp only [Near] at h hc hc' ⊢
  rcases h with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem pos_inj {K : ℕ} {p p' : ℕ × ℕ} (hc : p.2 < K) (hc' : p'.2 < K)
    (h : p.1 * K + p.2 = p'.1 * K + p'.2) : p = p' := by
  obtain ⟨r, c⟩ := p
  obtain ⟨r', c'⟩ := p'
  simp only at hc hc' h
  have h₁ : (r * K + c) / K = r := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc]
    omega
  have h₂ : (r' * K + c') / K = r' := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc']
    omega
  have hr : r = r' := by rw [← h₁, ← h₂, h]
  subst hr
  simp only [Prod.mk.injEq, true_and]
  omega

namespace Geo

variable (G : Geo)

-- The first column of the channel of the part of the returning path that leads to item `i`.
private def cb (i : ℕ) : ℕ := G.W + 1 + i * G.lam

-- The number of columns of the block of item `i` in its gap.
private def width (i : ℕ) : ℕ := 1 + G.wt * G.A i

-- The number of columns before the block of item `i` in its gap, when item `j` goes to bin `t j`.
private def off (t : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if t j = t i then G.width j else 0

-- The row at which the part of the returning path that leads to item `i` starts.
private def src (t : ℕ → ℕ) (i : ℕ) : ℕ := if i = 0 then G.D + 1 else gapRow (t (i - 1))

-- The place of the vertex `r` of the part of the returning path that leads to item `i`
-- (`r = lam` for the item, with leaves `j` when `k = 1`).
private def rcY (t : ℕ → ℕ) (i r j k : ℕ) : ℕ × ℕ :=
  if r < G.lam then
    (if r ≤ G.src t i - gapRow (t i) + (gapRow (t i) - G.src t i) then
      (toward (G.src t i) (gapRow (t i)) r, G.cb i)
    else (gapRow (t i), G.cb i + r))
  else if k = 0 then (gapRow (t i), 1 + G.off t i)
  else (gapRow (t i), 2 + G.off t i + j)

-- The places of the turning point.
private def rcTurn (e j k : ℕ) : ℕ × ℕ :=
  if e = 0 then (G.D + 2, 0)
  else if e = 1 then (G.D + 3, 0)
  else if e = 2 then
    (if k = 0 then (G.D + 4, 0) else if j < G.K - 2 then (G.D + 3, 2 + j)
    else (G.D + 4, 2 + j - (G.K - 2)))
  else if e = 3 then
    (if k = 0 then (G.D + 5, 0) else if j + 1 < G.K then (G.D + 4 + k, j + 1)
    else (G.D + 5 + k, 0))
  else if e = 4 then (G.D + 4, 1)
  else if e = 5 then (if k = 0 then (G.D + 3, 1) else (G.D + 2, 2 + j))
  else (G.D + 2, 1)

-- The row and the column of every vertex.
private def rc (t : ℕ → ℕ) : Lbl → ℕ × ℕ
  | (b, j, k) =>
    if b = 0 then (if k = 0 then (1, 0) else if j < G.K then (0, j) else (1, j + 1 - G.K))
    else if b ≤ G.D then
      (if k = 0 then (b + 1, 0) else if j < G.W then (b, 1 + j) else (b + 1, 1 + j - G.W))
    else if b ≤ G.D + 7 then G.rcTurn (b - (G.D + 1)) j k
    else G.rcY t ((b - G.Y) / (G.lam + 1)) ((b - G.Y) % (G.lam + 1)) j k

-- The vertex at a place of the middle rows, outside the blocks of the items.
private def decMid (t : ℕ → ℕ) (ρ c : ℕ) : Lbl :=
  if c = 0 then (ρ - 1, 0, 0)
  else if c ≤ G.W then
    (if ρ % 5 = 2 ∨ ρ % 5 = 4 then (ρ, c - 1, 1) else (ρ - 1, c - 1 + G.W, 1))
  else if (c - (G.W + 1)) % G.lam = 0 then
    (G.yb ((c - (G.W + 1)) / G.lam) + (ρ - G.src t ((c - (G.W + 1)) / G.lam) +
      (G.src t ((c - (G.W + 1)) / G.lam) - ρ)), 0, 0)
  else (G.yb ((c - (G.W + 1)) / G.lam) + (c - (G.W + 1)) % G.lam, 0, 0)

-- The vertex at a place of the turning point, by its row from the first one.
private def decTurn : ℕ → ℕ → Lbl
  | 0, c => if c = 0 then (G.D + 1, 0, 0) else if c = 1 then (G.D + 7, 0, 0)
    else (G.D + 6, c - 2, 1)
  | 1, c => if c = 0 then (G.D + 2, 0, 0) else if c = 1 then (G.D + 6, 0, 0)
    else (G.D + 3, c - 2, 1)
  | 2, c => if c = 0 then (G.D + 3, 0, 0) else if c = 1 then (G.D + 5, 0, 0)
    else (G.D + 3, c - 2 + (G.K - 2), 1)
  | 3, c => if c = 0 then (G.D + 4, 0, 0) else (G.D + 4, c - 1, 1)
  | e + 4, c => if c = 0 then (G.D + 4, G.K - 1, e + 1) else (G.D + 4, c - 1, e + 2)

-- The vertex at a place, outside the blocks of the items.
private def dec (t : ℕ → ℕ) (p : ℕ × ℕ) : Lbl :=
  if p.1 = 0 then (0, p.2, 1)
  else if p.1 = 1 then (if p.2 = 0 then (0, 0, 0) else (0, p.2 + G.K - 1, 1))
  else if p.1 ≤ G.D + 1 then G.decMid t p.1 p.2
  else G.decTurn (p.1 - (G.D + 2)) p.2

-- The grid region reserved for item blocks across all bin gap rows.
private def InBlocks (p : ℕ × ℕ) : Prop :=
  2 ≤ p.1 ∧ p.1 ≤ G.D + 1 ∧ p.1 % 5 = 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ G.W

variable {G} {t : ℕ → ℕ}

/-! #### The places of the vertices -/

private theorem rc_root : G.rc t (0, 0, 0) = (1, 0) := by
  simp [rc]

private theorem rc_leg (j : ℕ) :
    G.rc t (0, j, 1) = if j < G.K then (0, j) else (1, j + 1 - G.K) := by
  simp [rc]

private theorem rc_floor {b : ℕ} (hb : 0 < b) (hb' : b ≤ G.D) : G.rc t (b, 0, 0) = (b + 1, 0) := by
  simp only [rc]
  rw [ite_eq_right (by omega), ite_eq_left hb']
  simp

private theorem rc_wall {b j : ℕ} (hb : 0 < b) (hb' : b ≤ G.D) :
    G.rc t (b, j, 1) = if j < G.W then (b, 1 + j) else (b + 1, 1 + j - G.W) := by
  simp only [rc]
  rw [ite_eq_right (by omega), ite_eq_left hb', ite_eq_right (by omega)]

private theorem rc_turn {e j k : ℕ} (he : e < 7) :
    G.rc t (G.D + 1 + e, j, k) = G.rcTurn e j k := by
  simp only [rc]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

private theorem rc_y {i r j k : ℕ} (hr : r < G.lam + 1) :
    G.rc t (G.yb i + r, j, k) = G.rcY t i r j k := by
  have hY := yb_ge (G := G) i r
  have hD : G.Y = G.D + 8 := rfl
  obtain ⟨h₁, h₂⟩ := yb_div (G := G) i r hr
  simp only [rc]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), h₁, h₂]

private theorem rcTurn_a (j k : ℕ) : G.rcTurn 0 j k = (G.D + 2, 0) := rfl
private theorem rcTurn_b (j k : ℕ) : G.rcTurn 1 j k = (G.D + 3, 0) := rfl
private theorem rcTurn_c (j : ℕ) : G.rcTurn 2 j 0 = (G.D + 4, 0) := rfl
private theorem rcTurn_cleaf (j : ℕ) : G.rcTurn 2 j 1 =
    if j < G.K - 2 then (G.D + 3, 2 + j) else (G.D + 4, 2 + j - (G.K - 2)) := rfl
private theorem rcTurn_d (j : ℕ) : G.rcTurn 3 j 0 = (G.D + 5, 0) := rfl
private theorem rcTurn_dhair (j k : ℕ) : G.rcTurn 3 j (k + 1) =
    if j + 1 < G.K then (G.D + 4 + (k + 1), j + 1) else (G.D + 5 + (k + 1), 0) := rfl
private theorem rcTurn_e (j k : ℕ) : G.rcTurn 4 j k = (G.D + 4, 1) := rfl
private theorem rcTurn_f (j : ℕ) : G.rcTurn 5 j 0 = (G.D + 3, 1) := rfl
private theorem rcTurn_fleaf (j : ℕ) : G.rcTurn 5 j 1 = (G.D + 2, 2 + j) := rfl
private theorem rcTurn_g (j k : ℕ) : G.rcTurn 6 j k = (G.D + 2, 1) := rfl

private theorem decTurn_0 (c : ℕ) : G.decTurn 0 c = if c = 0 then (G.D + 1, 0, 0)
    else if c = 1 then (G.D + 7, 0, 0) else (G.D + 6, c - 2, 1) := rfl
private theorem decTurn_1 (c : ℕ) : G.decTurn 1 c = if c = 0 then (G.D + 2, 0, 0)
    else if c = 1 then (G.D + 6, 0, 0) else (G.D + 3, c - 2, 1) := rfl
private theorem decTurn_2 (c : ℕ) : G.decTurn 2 c = if c = 0 then (G.D + 3, 0, 0)
    else if c = 1 then (G.D + 5, 0, 0) else (G.D + 3, c - 2 + (G.K - 2), 1) := rfl
private theorem decTurn_3 (c : ℕ) : G.decTurn 3 c =
    if c = 0 then (G.D + 4, 0, 0) else (G.D + 4, c - 1, 1) := rfl
private theorem decTurn_4 (e c : ℕ) : G.decTurn (e + 4) c =
    if c = 0 then (G.D + 4, G.K - 1, e + 1) else (G.D + 4, c - 1, e + 2) := rfl

private theorem lbl_eq {a b c a' b' c' : ℕ} (h₁ : a = a') (h₂ : b = b') (h₃ : c = c') :
    ((a, b, c) : Lbl) = (a', b', c') := by
  rw [h₁, h₂, h₃]

private theorem inBlocks_iff (r c : ℕ) :
    G.InBlocks (r, c) ↔ 2 ≤ r ∧ r ≤ G.D + 1 ∧ r % 5 = 1 ∧ 1 ≤ c ∧ c ≤ G.W :=
  Iff.rfl

private theorem dec_row0 (c : ℕ) : G.dec t (0, c) = (0, c, 1) := by
  simp [dec]

private theorem dec_root : G.dec t (1, 0) = (0, 0, 0) := by
  simp [dec]

private theorem dec_row1 {c : ℕ} (hc : c ≠ 0) : G.dec t (1, c) = (0, c + G.K - 1, 1) := by
  simp [dec, hc]

private theorem dec_mid {ρ c : ℕ} (h₁ : 2 ≤ ρ) (h₂ : ρ ≤ G.D + 1) :
    G.dec t (ρ, c) = G.decMid t ρ c := by
  unfold dec
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h₂]

private theorem dec_turn {e c : ℕ} : G.dec t (G.D + 2 + e, c) = G.decTurn e c := by
  unfold dec
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

/-! #### Sizes of the blocks -/

private theorem lam_pos (hG : G.Ok) : 1 ≤ G.lam := by
  have := hG.m_pos
  unfold lam
  omega

private theorem cb_div (hG : G.Ok) (i : ℕ) {r : ℕ} (hr : r < G.lam) :
    (G.cb i + r - (G.W + 1)) / G.lam = i ∧ (G.cb i + r - (G.W + 1)) % G.lam = r := by
  have e : G.cb i + r - (G.W + 1) = r + G.lam * i := by
    unfold cb
    rw [Nat.mul_comm]
    omega
  have hl := lam_pos hG
  rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hr]
  exact ⟨by omega, rfl⟩

-- The channels of the parts of the returning path fit in the free columns.
private theorem cb_le {i : ℕ} (hi : i < 3 * G.m) : G.cb i + G.lam + 1 ≤ G.K := by
  have h := Nat.mul_le_mul_right G.lam (show i + 1 ≤ 3 * G.m by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  unfold cb K q
  omega

private theorem off_le (hG : G.Ok) (ht : ∀ i < 3 * G.m, t i < G.m)
    (hbin : ∀ τ < G.m, (∑ j ∈ Finset.range (3 * G.m), if t j = τ then G.A j else 0) ≤ G.T)
    {i : ℕ} (hi : i < 3 * G.m) : G.off t i + G.width i ≤ G.W := by
  set τ := t i
  have hS := hbin τ (ht i hi)
  -- the number of items in the bin
  set c := ∑ j ∈ Finset.range (3 * G.m), if t j = τ then 1 else 0
  have hc : c * (G.T + 1) ≤ 4 * G.T := by
    have h₁ : c * (G.T + 1) ≤ ∑ j ∈ Finset.range (3 * G.m), if t j = τ then 4 * G.A j else 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      split
      · have := hG.A_big j
        omega
      · simp
    have h₂ : (∑ j ∈ Finset.range (3 * G.m), if t j = τ then 4 * G.A j else 0) =
        4 * ∑ j ∈ Finset.range (3 * G.m), if t j = τ then G.A j else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split <;> simp
    omega
  have hc3 : c ≤ 3 := by
    by_contra h
    have := Nat.mul_le_mul_right (G.T + 1) (show 4 ≤ c by omega)
    omega
  have h₁ : G.off t i + G.width i =
      ∑ j ∈ Finset.range (i + 1), if t j = τ then G.width j else 0 := by
    rw [Finset.sum_range_succ, ite_eq_left rfl]
    rfl
  have h₂ : (∑ j ∈ Finset.range (3 * G.m), if t j = τ then G.width j else 0) =
      c + G.wt * ∑ j ∈ Finset.range (3 * G.m), if t j = τ then G.A j else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold width
    split <;> simp
  have h₃ := Finset.sum_le_sum_of_subset (f := fun j => if t j = τ then G.width j else 0)
    (Finset.range_subset_range.2 (show i + 1 ≤ 3 * G.m by omega))
  have h₄ := Nat.mul_le_mul_left G.wt hS
  unfold W
  omega

private theorem off_sep {i j : ℕ} (hij : i < j) (h : t i = t j) :
    G.off t i + G.width i ≤ G.off t j := by
  have h' : G.off t i + G.width i =
      ∑ l ∈ Finset.range (i + 1), if t l = t j then G.width l else 0 := by
    rw [Finset.sum_range_succ, ite_eq_left h, off, h]
  rw [h']
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hij)

-- The rows of the gaps and the lengths of the paths between them.
private theorem gapRow_le (ht : ∀ i < 3 * G.m, t i < G.m) {i : ℕ}
    (hi : i < 3 * G.m) : 6 ≤ gapRow (t i) ∧ gapRow (t i) + 3 ≤ G.D ∧ gapRow (t i) % 5 = 1 := by
  have h₁ := ht i hi
  have hD : G.D = 4 + 5 * G.m := rfl
  unfold gapRow
  omega

private theorem src_le (hG : G.Ok) (ht : ∀ i < 3 * G.m, t i < G.m) {i : ℕ} (hi : i < 3 * G.m) :
    6 ≤ G.src t i ∧ G.src t i ≤ G.D + 1 ∧
      G.src t i - gapRow (t i) + (gapRow (t i) - G.src t i) + 1 ≤ G.lam := by
  have h₁ := gapRow_le ht hi
  have hm := hG.m_pos
  have hD : G.D = 4 + 5 * G.m := rfl
  have hl : G.lam = 5 * G.m := rfl
  unfold src
  split
  · omega
  · have h₂ := gapRow_le ht (i := i - 1) (by omega)
    have h₃ := ht i hi
    have h₄ := ht (i - 1) (by omega)
    unfold gapRow at h₁ h₂ ⊢
    omega

end Geo

namespace Geo

variable {G : Geo} {t : ℕ → ℕ}

/-! #### The layout is injective and stretches every edge by at most `K` -/

private theorem toward_zero (s d : ℕ) : toward s d 0 = s := by
  unfold toward
  split <;> omega

-- The returning path, item `i` and its leaves, as places.
private theorem rcY_route {i r : ℕ} (hr : r < G.lam)
    (hd : r ≤ G.src t i - gapRow (t i) + (gapRow (t i) - G.src t i)) :
    G.rcY t i r 0 0 = (toward (G.src t i) (gapRow (t i)) r, G.cb i) := by
  unfold rcY
  rw [ite_eq_left hr, ite_eq_left hd]

private theorem rcY_idle {i r : ℕ} (hr : r < G.lam)
    (hd : ¬ r ≤ G.src t i - gapRow (t i) + (gapRow (t i) - G.src t i)) :
    G.rcY t i r 0 0 = (gapRow (t i), G.cb i + r) := by
  unfold rcY
  rw [ite_eq_left hr, ite_eq_right hd]

private theorem rcY_item (i : ℕ) : G.rcY t i G.lam 0 0 = (gapRow (t i), 1 + G.off t i) := by
  unfold rcY
  rw [ite_eq_right (by omega)]
  simp

private theorem rcY_leaf (i j : ℕ) :
    G.rcY t i G.lam j 1 = (gapRow (t i), 2 + G.off t i + j) := by
  unfold rcY
  rw [ite_eq_right (by omega)]
  simp

private theorem width_pos (i : ℕ) : 1 ≤ G.width i := by
  unfold width
  omega

private theorem W_lt_K : G.W + 2 ≤ G.K := by
  unfold K q
  omega

-- Every column is less than `K`.
private theorem col_lt (hG : G.Ok) (ht : ∀ i < 3 * G.m, t i < G.m)
    (hbin : ∀ τ < G.m, (∑ j ∈ Finset.range (3 * G.m), if t j = τ then G.A j else 0) ≤ G.T)
    {v : Lbl} (hv : v ∈ G.verts) : (G.rc t v).2 < G.K := by
  have hWK := W_lt_K (G := G)
  rw [mem_verts_iff] at hv
  cases hv with
  | leg j hj =>
    rw [rc_leg]
    split_ifs <;> dsimp only <;> omega
  | floor b hb =>
    rcases Nat.eq_zero_or_pos b with rfl | hb₀
    · rw [rc_root]
      dsimp only
      omega
    · rw [rc_floor hb₀ hb]
      dsimp only
      omega
  | wall b j hb hh hj =>
    rw [rc_wall (by omega) hb]
    split_ifs <;> dsimp only <;> omega
  | turn e he =>
    rw [rc_turn he]
    interval_cases e <;> simp only [rcTurn_a, rcTurn_b, rcTurn_c, rcTurn_d, rcTurn_e, rcTurn_f,
      rcTurn_g] <;> omega
  | cleaf j hj =>
    rw [show G.D + 3 = G.D + 1 + 2 by omega, rc_turn (by omega), rcTurn_cleaf]
    split_ifs <;> dsimp only <;> omega
  | dhair j k hj hk =>
    rw [show G.D + 4 = G.D + 1 + 3 by omega, rc_turn (by omega), rcTurn_dhair]
    split_ifs <;> dsimp only <;> omega
  | fleaf j hj =>
    rw [show G.D + 6 = G.D + 1 + 5 by omega, rc_turn (by omega), rcTurn_fleaf]
    dsimp only
    omega
  | light i r hi hr =>
    rw [rc_y (by omega)]
    have h₁ := cb_le (G := G) hi
    by_cases hd : r ≤ G.src t i - gapRow (t i) + (gapRow (t i) - G.src t i)
    · rw [rcY_route hr hd]
      dsimp only
      omega
    · rw [rcY_idle hr hd]
      dsimp only
      omega
  | item i hi =>
    rw [rc_y (by omega), rcY_item]
    have h₁ := off_le hG ht hbin hi
    have h₂ := width_pos (G := G) i
    dsimp only
    omega
  | leaf i j hi hj =>
    rw [rc_y (by omega), rcY_leaf]
    have h₁ := off_le hG ht hbin hi
    unfold width at h₁
    dsimp only
    omega

-- Every edge joins near places.
private theorem near_par (hG : G.Ok) (ht : ∀ i < 3 * G.m, t i < G.m) {v : Lbl}
    (hv : v ∈ G.verts) (hne : v ≠ (0, 0, 0)) : Near (G.rc t v) (G.rc t (cpar v)) := by
  have hD : G.Y = G.D + 8 := rfl
  have hDm : G.D = 4 + 5 * G.m := rfl
  have hm := hG.m_pos
  have hl := lam_pos hG
  rw [mem_verts_iff] at hv
  cases hv with
  | leg j hj =>
    rw [rc_leg, show cpar (0, j, 1) = (0, 0, 0) from rfl, rc_root]
    split_ifs <;> rw [near_iff] <;> omega
  | floor b hb =>
    have hb₀ : 0 < b := Nat.pos_of_ne_zero fun h' => hne (by rw [h'])
    rw [par_body hb₀, rc_floor hb₀ hb]
    rcases Nat.lt_or_ge b 2 with hb₁ | hb₁
    · obtain rfl : b = 1 := by omega
      rw [show 1 - 1 = 0 from rfl, rc_root]
      rw [near_iff]
      omega
    · rw [rc_floor (by omega) (by omega)]
      rw [near_iff]
      omega
  | wall b j hb hh hj =>
    rw [show cpar (b, j, 1) = (b, 0, 0) from rfl, rc_wall (by omega) hb,
      rc_floor (by omega) hb]
    split_ifs <;> rw [near_iff] <;> omega
  | turn e he =>
    rw [par_body (by omega), rc_turn he]
    interval_cases e
    · rw [show G.D + 1 + 0 - 1 = G.D by omega, rc_floor (by omega) le_rfl, rcTurn_a, near_iff]
      omega
    · rw [show G.D + 1 + 1 - 1 = G.D + 1 + 0 by omega, rc_turn (by omega), rcTurn_b, rcTurn_a,
        near_iff]
      omega
    · rw [show G.D + 1 + 2 - 1 = G.D + 1 + 1 by omega, rc_turn (by omega), rcTurn_c, rcTurn_b,
        near_iff]
      omega
    · rw [show G.D + 1 + 3 - 1 = G.D + 1 + 2 by omega, rc_turn (by omega), rcTurn_d, rcTurn_c,
        near_iff]
      omega
    · rw [show G.D + 1 + 4 - 1 = G.D + 1 + 3 by omega, rc_turn (by omega), rcTurn_e, rcTurn_d,
        near_iff]
      omega
    · rw [show G.D + 1 + 5 - 1 = G.D + 1 + 4 by omega, rc_turn (by omega), rcTurn_f, rcTurn_e,
        near_iff]
      omega
    · rw [show G.D + 1 + 6 - 1 = G.D + 1 + 5 by omega, rc_turn (by omega), rcTurn_g, rcTurn_f,
        near_iff]
      omega
  | cleaf j hj =>
    rw [show cpar (G.D + 3, j, 1) = (G.D + 1 + 2, 0, 0) from rfl,
      show G.D + 3 = G.D + 1 + 2 by omega, rc_turn (by omega), rc_turn (by omega),
      rcTurn_cleaf, rcTurn_c]
    split_ifs <;> rw [near_iff] <;> omega
  | dhair j k hj hk =>
    rcases k with _ | k
    · rw [show cpar (G.D + 4, j, 0 + 1) = (G.D + 1 + 3, 0, 0) from rfl,
        show G.D + 4 = G.D + 1 + 3 by omega, rc_turn (by omega), rc_turn (by omega),
        rcTurn_dhair, rcTurn_d]
      split_ifs <;> rw [near_iff] <;> omega
    · rw [show cpar (G.D + 4, j, k + 1 + 1) = (G.D + 1 + 3, j, k + 1) from rfl,
        show G.D + 4 = G.D + 1 + 3 by omega, rc_turn (by omega), rc_turn (by omega),
        rcTurn_dhair, rcTurn_dhair]
      split_ifs <;> rw [near_iff] <;> omega
  | fleaf j hj =>
    rw [show cpar (G.D + 6, j, 1) = (G.D + 1 + 5, 0, 0) from rfl,
      show G.D + 6 = G.D + 1 + 5 by omega, rc_turn (by omega), rc_turn (by omega),
      rcTurn_fleaf, rcTurn_f]
    rw [near_iff]
    omega
  | light i r hi hr =>
    have hY := yb_ge (G := G) i r
    rw [par_body (by omega), rc_y (by omega)]
    have h₂ := src_le hG ht hi
    rcases Nat.eq_zero_or_pos r with rfl | hr₀
    · rw [rcY_route hr (Nat.zero_le _), toward_zero]
      rcases Nat.eq_zero_or_pos i with rfl | hi₀
      · have e : G.yb 0 + 0 - 1 = G.D + 1 + 6 := by unfold yb; omega
        have hcb : 1 ≤ G.cb 0 := by unfold cb; omega
        rw [e, rc_turn (by omega), rcTurn_g]
        unfold src
        rw [ite_eq_left rfl]
        rw [near_iff]
        omega
      · have e : G.yb i + 0 - 1 = G.yb (i - 1) + G.lam := by
          unfold yb
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi₀.ne'
          rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
          omega
        rw [e, rc_y (by omega), rcY_item]
        unfold src
        rw [ite_eq_right (by omega)]
        rw [near_iff]
        omega
    · rw [show G.yb i + r - 1 = G.yb i + (r - 1) by omega, rc_y (by omega)]
      by_cases hd : r ≤ G.src t i - gapRow (t i) + (gapRow (t i) - G.src t i)
      · rw [rcY_route hr hd, rcY_route (by omega) (by omega)]
        unfold toward
        split_ifs <;> rw [near_iff] <;> omega
      · rw [rcY_idle hr hd]
        by_cases hd' : r - 1 ≤ G.src t i - gapRow (t i) + (gapRow (t i) - G.src t i)
        · rw [rcY_route (by omega) hd']
          unfold toward
          split_ifs <;> rw [near_iff] <;> omega
        · rw [rcY_idle (by omega) hd']
          rw [near_iff]
          omega
  | item i hi =>
    have hY := yb_ge (G := G) i G.lam
    have h₂ := src_le hG ht hi
    rw [par_body (by omega), rc_y (by omega), rcY_item,
      show G.yb i + G.lam - 1 = G.yb i + (G.lam - 1) by omega, rc_y (by omega)]
    by_cases hd : G.lam - 1 ≤ G.src t i - gapRow (t i) + (gapRow (t i) - G.src t i)
    · rw [rcY_route (by omega) hd]
      unfold toward
      split_ifs <;> rw [near_iff] <;> omega
    · rw [rcY_idle (by omega) hd]
      rw [near_iff]
      omega
  | leaf i j hi hj =>
    rw [show cpar (G.yb i + G.lam, j, 1) = (G.yb i + G.lam, 0, 0) from rfl, rc_y (by omega),
      rc_y (by omega), rcY_leaf, rcY_item]
    rw [near_iff]
    omega

-- Outside the blocks of the items, a place determines its vertex.
private theorem dec_rc (hG : G.Ok) (ht : ∀ i < 3 * G.m, t i < G.m) {v : Lbl}
    (hv : v ∈ G.verts) (hnot : ∀ i, v.1 ≠ G.yb i + G.lam) :
    G.dec t (G.rc t v) = v ∧ ¬ G.InBlocks (G.rc t v) := by
  have hD : G.Y = G.D + 8 := rfl
  have hDm : G.D = 4 + 5 * G.m := rfl
  have hm := hG.m_pos
  have hl := lam_pos hG
  have hWK := W_lt_K (G := G)
  rw [mem_verts_iff] at hv
  cases hv with
  | leg j hj =>
    rw [rc_leg]
    split_ifs with h
    · rw [dec_row0, inBlocks_iff]
      exact ⟨rfl, by omega⟩
    · rw [dec_row1 (by omega), inBlocks_iff]
      exact ⟨lbl_eq rfl (by omega) rfl, by omega⟩
  | floor b hb =>
    rcases Nat.eq_zero_or_pos b with rfl | hb₀
    · rw [rc_root, dec_root, inBlocks_iff]
      exact ⟨rfl, by omega⟩
    · rw [rc_floor hb₀ hb, dec_mid (by omega) (by omega), inBlocks_iff]
      unfold decMid
      rw [ite_eq_left rfl]
      exact ⟨lbl_eq (by omega) rfl rfl, by omega⟩
  | wall b j hb hh hj =>
    rw [rc_wall (by omega) hb]
    split_ifs with h
    · rw [dec_mid (by omega) (by omega), inBlocks_iff]
      unfold decMid
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hh]
      exact ⟨lbl_eq rfl (by omega) rfl, by omega⟩
    · rw [dec_mid (by omega) (by omega), inBlocks_iff]
      unfold decMid
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
      exact ⟨lbl_eq (by omega) (by omega) rfl, by omega⟩
  | turn e he =>
    rw [rc_turn he]
    interval_cases e
    · rw [rcTurn_a, show G.D + 2 = G.D + 2 + 0 from rfl, dec_turn, decTurn_0, inBlocks_iff,
        ite_eq_left rfl]
      exact ⟨rfl, by omega⟩
    · rw [rcTurn_b, show G.D + 3 = G.D + 2 + 1 from rfl, dec_turn, decTurn_1, inBlocks_iff,
        ite_eq_left rfl]
      exact ⟨rfl, by omega⟩
    · rw [rcTurn_c, show G.D + 4 = G.D + 2 + 2 from rfl, dec_turn, decTurn_2, inBlocks_iff,
        ite_eq_left rfl]
      exact ⟨rfl, by omega⟩
    · rw [rcTurn_d, show G.D + 5 = G.D + 2 + 3 from rfl, dec_turn, decTurn_3, inBlocks_iff,
        ite_eq_left rfl]
      exact ⟨rfl, by omega⟩
    · rw [rcTurn_e, show G.D + 4 = G.D + 2 + 2 from rfl, dec_turn, decTurn_2, inBlocks_iff,
        ite_eq_right (by omega), ite_eq_left rfl]
      exact ⟨rfl, by omega⟩
    · rw [rcTurn_f, show G.D + 3 = G.D + 2 + 1 from rfl, dec_turn, decTurn_1, inBlocks_iff,
        ite_eq_right (by omega), ite_eq_left rfl]
      exact ⟨rfl, by omega⟩
    · rw [rcTurn_g, show G.D + 2 = G.D + 2 + 0 from rfl, dec_turn, decTurn_0, inBlocks_iff,
        ite_eq_right (by omega), ite_eq_left rfl]
      exact ⟨rfl, by omega⟩
  | cleaf j hj =>
    rw [show G.D + 3 = G.D + 1 + 2 by omega, rc_turn (by omega), rcTurn_cleaf]
    split_ifs with h
    · rw [show G.D + 3 = G.D + 2 + 1 by omega, dec_turn, decTurn_1, inBlocks_iff,
        ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ⟨lbl_eq rfl (by omega) rfl, by omega⟩
    · rw [show G.D + 4 = G.D + 2 + 2 by omega, dec_turn, decTurn_2, inBlocks_iff,
        ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ⟨lbl_eq rfl (by omega) rfl, by omega⟩
  | dhair j k hj hk =>
    rw [show G.D + 4 = G.D + 1 + 3 by omega, rc_turn (by omega), rcTurn_dhair]
    split_ifs with h
    · rcases k with _ | k
      · rw [show G.D + 4 + (0 + 1) = G.D + 2 + 3 by omega, dec_turn, decTurn_3, inBlocks_iff,
          ite_eq_right (by omega)]
        exact ⟨lbl_eq (by omega) (by omega) rfl, by omega⟩
      · rw [show G.D + 4 + (k + 1 + 1) = G.D + 2 + (k + 4) by omega, dec_turn, decTurn_4,
          inBlocks_iff, ite_eq_right (by omega)]
        exact ⟨lbl_eq (by omega) (by omega) rfl, by omega⟩
    · rw [show G.D + 5 + (k + 1) = G.D + 2 + (k + 4) by omega, dec_turn, decTurn_4,
        inBlocks_iff, ite_eq_left rfl]
      exact ⟨lbl_eq (by omega) (by omega) rfl, by omega⟩
  | fleaf j hj =>
    rw [show G.D + 6 = G.D + 1 + 5 by omega, rc_turn (by omega), rcTurn_fleaf,
      show G.D + 2 = G.D + 2 + 0 from rfl, dec_turn, decTurn_0, inBlocks_iff,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨lbl_eq rfl (by omega) rfl, by omega⟩
  | light i r hi hr =>
    rw [rc_y (by omega)]
    have h₁ := gapRow_le ht hi
    have h₂ := src_le hG ht hi
    have hcb : G.W < G.cb i := by unfold cb; omega
    by_cases hd : r ≤ G.src t i - gapRow (t i) + (gapRow (t i) - G.src t i)
    · rw [rcY_route hr hd]
      obtain ⟨e₁, e₂⟩ := cb_div hG i (show 0 < G.lam by omega)
      rw [Nat.add_zero] at e₁ e₂
      have hρ : 6 ≤ toward (G.src t i) (gapRow (t i)) r ∧
          toward (G.src t i) (gapRow (t i)) r ≤ G.D + 1 ∧
          toward (G.src t i) (gapRow (t i)) r - G.src t i +
            (G.src t i - toward (G.src t i) (gapRow (t i)) r) = r := by
        unfold toward
        split_ifs <;> omega
      rw [dec_mid (by omega) hρ.2.1, inBlocks_iff]
      unfold decMid
      rw [ite_eq_right (by omega), ite_eq_right (by omega), e₂, ite_eq_left rfl, e₁, hρ.2.2]
      exact ⟨rfl, by omega⟩
    · rw [rcY_idle hr hd]
      obtain ⟨e₁, e₂⟩ := cb_div hG i hr
      rw [dec_mid (by omega) (by omega), inBlocks_iff]
      unfold decMid
      rw [ite_eq_right (by omega), ite_eq_right (by omega), e₂, ite_eq_right (by omega), e₁]
      exact ⟨rfl, by omega⟩
  | item i hi => exact absurd rfl (hnot i)
  | leaf i j hi hj => exact absurd rfl (hnot i)

-- The layout is injective.
private theorem rc_inj (hG : G.Ok) (ht : ∀ i < 3 * G.m, t i < G.m)
    (hbin : ∀ τ < G.m, (∑ j ∈ Finset.range (3 * G.m), if t j = τ then G.A j else 0) ≤ G.T)
    {v w : Lbl} (hv : v ∈ G.verts) (hw : w ∈ G.verts) (h : G.rc t v = G.rc t w) : v = w := by
  have hD : G.Y = G.D + 8 := rfl
  -- the vertices in the blocks of the items
  have key : ∀ x ∈ G.verts, (∀ i, x.1 ≠ G.yb i + G.lam) ∨ ∃ i < 3 * G.m, ∃ u < G.width i,
      G.rc t x = (gapRow (t i), 1 + G.off t i + u) ∧ G.InBlocks (G.rc t x) ∧
      (u = 0 → x = (G.yb i + G.lam, 0, 0)) ∧ ∀ j, u = j + 1 → x = (G.yb i + G.lam, j, 1) := by
    intro x hx
    by_cases hx' : ∀ i, x.1 ≠ G.yb i + G.lam
    · exact .inl hx'
    refine .inr ?_
    push Not at hx'
    obtain ⟨i₀, hi₀⟩ := hx'
    have hY₀ := yb_ge (G := G) i₀ G.lam
    have hx₂ := mem_verts_iff.1 hx
    cases hx₂ with
    | item i hi =>
      have h₁ := off_le hG ht hbin hi
      have h₂ := gapRow_le ht hi
      have h₃ := width_pos (G := G) i
      refine ⟨i, hi, 0, h₃, by rw [rc_y (by omega), rcY_item, Nat.add_zero], ?_, fun _ => rfl,
        fun j hj => absurd hj (by omega)⟩
      rw [rc_y (by omega), rcY_item]
      unfold InBlocks
      dsimp only
      omega
    | leaf i j hi hj =>
      have h₁ := off_le hG ht hbin hi
      have h₂ := gapRow_le ht hi
      refine ⟨i, hi, j + 1, by unfold width; omega, ?_, ?_, fun h => absurd h (by omega),
        fun j' hj' => by rw [show j' = j by omega]⟩
      · rw [rc_y (by omega), rcY_leaf, Prod.mk.injEq]
        exact ⟨rfl, by omega⟩
      · rw [rc_y (by omega), rcY_leaf]
        unfold InBlocks
        unfold width at h₁
        dsimp only
        omega
    | light i r hi hr =>
      obtain ⟨-, h₁⟩ := yb_inj (G := G) (show r < G.lam + 1 by omega)
        (show G.lam < G.lam + 1 by omega) hi₀
      omega
    | _ =>
      exfalso
      dsimp only at hi₀
      omega
  rcases key v hv with hv' | ⟨i, hi, u, hu, hrv, hbv, hv₀, hv₁⟩ <;>
    rcases key w hw with hw' | ⟨i', hi', u', hu', hrw, hbw, hw₀, hw₁⟩
  · rw [← (dec_rc hG ht hv hv').1, ← (dec_rc hG ht hw hw').1, h]
  · exact absurd (h ▸ hbw) (dec_rc hG ht hv hv').2
  · exact absurd (h.symm ▸ hbv) (dec_rc hG ht hw hw').2
  · rw [hrv, hrw, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    have htt : t i = t i' := by unfold gapRow at h₁; omega
    have hii : i = i' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := off_sep (G := G) hlt htt
        omega
      · have := off_sep (G := G) hlt htt.symm
        omega
    subst hii
    have huu : u = u' := by omega
    subst huu
    rcases Nat.eq_zero_or_pos u with rfl | hu₀
    · rw [hv₀ rfl, hw₀ rfl]
    · rw [hv₁ (u - 1) (by omega), hw₁ (u - 1) (by omega)]

-- From a packing of the items into the bins, an ordering of bandwidth at most `K`.
private theorem feasible_of_packing (hG : G.Ok) (t : ℕ → ℕ) (ht : ∀ i < 3 * G.m, t i < G.m)
    (hbin : ∀ τ < G.m, (∑ j ∈ Finset.range (3 * G.m), if t j = τ then G.A j else 0) ≤ G.T) :
    Bandwidth.BandwidthFeasible G.inst := by
  refine feasible_of_places (nodup_labels _ _ _) (fun v hv hne => (par_mem hG hv hne).1)
    (fun v => (G.rc t v).1 * G.K + (G.rc t v).2) (fun v hv w hw e => ?_) fun v hv hne => ?_
  · exact rc_inj hG ht hbin hv hw (pos_inj (col_lt hG ht hbin hv) (col_lt hG ht hbin hw) e)
  · have hp := (par_mem hG hv hne).1
    exact pos_near (col_lt hG ht hbin hv) (col_lt hG ht hbin hp) (near_par hG ht hv hne)

end Geo

/-! ### From a layout to a packing -/

namespace Geo

variable (G : Geo)

-- The vertices at body position `b`: the body vertex and its hairs.
private def blk (b : ℕ) : Finset Lbl :=
  insert (b, 0, 0)
    ((Finset.range (G.nh b) ×ˢ Finset.range (G.hl b)).image fun p => (b, p.1, p.2 + 1))

-- The vertices at body position `b` and its two neighbors on the body.
private def nbr (b : ℕ) : Finset Lbl := insert (b - 1, 0, 0) (insert (b + 1, 0, 0) (G.blk b))

-- An injective placement `f` of vertices in `ℕ` stretching every edge by at most `K`.
private structure Pos (G : Geo) (f : Lbl → ℕ) : Prop where
  inj : ∀ v ∈ G.verts, ∀ w ∈ G.verts, f v = f w → v = w
  near : ∀ v ∈ G.verts, v ≠ (0, 0, 0) → f v ≤ f (cpar v) + G.K ∧ f (cpar v) ≤ f v + G.K

variable {G} {f : Lbl → ℕ}

private theorem mem_blk {b : ℕ} {x : Lbl} : x ∈ G.blk b ↔
    x = (b, 0, 0) ∨ ∃ j k, j < G.nh b ∧ k < G.hl b ∧ x = (b, j, k + 1) := by
  simp only [blk, Finset.mem_insert, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  constructor
  · rintro (h | ⟨j, k, ⟨hj, hk⟩, rfl⟩)
    · exact .inl h
    · exact .inr ⟨j, k, hj, hk, rfl⟩
  · rintro (h | ⟨j, k, hj, hk, rfl⟩)
    · exact .inl h
    · exact .inr ⟨j, k, ⟨hj, hk⟩, rfl⟩

private theorem fst_of_mem_blk {b : ℕ} {x : Lbl} (hx : x ∈ G.blk b) : x.1 = b := by
  rcases mem_blk.1 hx with rfl | ⟨j, k, -, -, rfl⟩ <;> rfl

private theorem card_blk (b : ℕ) : (G.blk b).card = 1 + G.nh b * G.hl b := by
  unfold blk
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective, Finset.card_product,
    Finset.card_range, Finset.card_range]
  · ring
  · rintro ⟨j, k⟩ ⟨j', k'⟩ h
    simp only [Prod.mk.injEq] at h
    simp only [Prod.mk.injEq]
    omega
  · simp

private theorem blk_mem {b : ℕ} (hb : b < G.NB) {x : Lbl} (hx : x ∈ G.blk b) : x ∈ G.verts := by
  rcases mem_blk.1 hx with rfl | ⟨j, k, hj, hk, rfl⟩
  · exact mem_labels.2 ⟨hb, .inl ⟨rfl, rfl⟩⟩
  · exact mem_labels.2 ⟨hb, .inr ⟨hj, by omega, by omega⟩⟩

-- Blocks at different positions are disjoint.
private theorem disjoint_blk {b b' : ℕ} (h : b ≠ b') : Disjoint (G.blk b) (G.blk b') :=
  Finset.disjoint_left.2 fun _ hx hx' => h ((fst_of_mem_blk hx).symm.trans (fst_of_mem_blk hx'))

private theorem hl_ne {b : ℕ} (hb : b ≠ G.D + 4) : G.hl b = 1 := by
  unfold hl
  rw [ite_eq_right hb]

-- The number of vertices at a heavy position of the floor and its neighbors.
private theorem card_nbr {b : ℕ} (hb : b ≤ G.D) (hh : b % 5 = 2 ∨ b % 5 = 4) :
    (G.nbr b).card = 2 * G.W + 3 := by
  have hnh : G.nh b = 2 * G.W := by
    unfold nh
    rw [ite_eq_right (by omega), ite_eq_left hb, ite_eq_left hh]
  unfold nbr
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, card_blk, hnh, hl_ne (by omega)]
  · ring
  · intro h
    have := fst_of_mem_blk h
    simp only at this
    omega
  · rw [Finset.mem_insert]
    rintro (h | h)
    · simp only [Prod.mk.injEq] at h
      omega
    · have := fst_of_mem_blk h
      simp only at this
      omega

/-! #### Positions -/

-- The number of vertices whose positions lie in an interval.
private theorem Pos.card_le (h : Pos G f) {S : Finset Lbl} (hS : ∀ v ∈ S, v ∈ G.verts)
    {lo hi : ℕ} (hw : ∀ v ∈ S, lo ≤ f v ∧ f v ≤ hi) : S.card ≤ hi + 1 - lo := by
  have := Finset.card_le_card_of_injOn f (t := Finset.Icc lo hi)
    (fun v hv => Finset.mem_Icc.2 (hw v hv)) fun v hv w hw' e => h.inj v (hS v hv) w (hS w hw') e
  rwa [Nat.card_Icc] at this

-- A vertex outside a set of vertices filling an interval lies outside the interval.
private theorem Pos.not_mem (h : Pos G f) {S : Finset Lbl} (hS : ∀ v ∈ S, v ∈ G.verts)
    {lo hi : ℕ} (hw : ∀ v ∈ S, lo ≤ f v ∧ f v ≤ hi) (hc : hi + 1 - lo ≤ S.card) {v : Lbl}
    (hv : v ∈ G.verts) (hvS : v ∉ S) : f v < lo ∨ hi < f v := by
  by_contra hc'
  have h₁ := h.card_le (S := insert v S) (fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hv
    · exact hS x hx) (lo := lo) (hi := hi) (fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · omega
    · exact hw x hx)
  rw [Finset.card_insert_of_notMem hvS] at h₁
  omega

private theorem Pos.body (h : Pos G f) {b : ℕ} (hb : b + 1 < G.NB) :
    f (b + 1, 0, 0) ≤ f (b, 0, 0) + G.K ∧ f (b, 0, 0) ≤ f (b + 1, 0, 0) + G.K :=
  h.near _ (mem_labels.2 ⟨hb, .inl ⟨rfl, rfl⟩⟩) (by simp)

private theorem Pos.adj (h : Pos G f) {b b' : ℕ} (hb' : b' = b + 1) (hb : b' < G.NB) :
    f (b', 0, 0) ≤ f (b, 0, 0) + G.K ∧ f (b, 0, 0) ≤ f (b', 0, 0) + G.K := by
  subst hb'
  exact h.body hb

-- Body vertices `d` apart are at most `d K` apart.
private theorem Pos.body_dist (h : Pos G f) {b d : ℕ} (hb : b + d < G.NB) :
    f (b + d, 0, 0) ≤ f (b, 0, 0) + d * G.K ∧ f (b, 0, 0) ≤ f (b + d, 0, 0) + d * G.K := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₁ := ih (by omega)
    have h₂ := h.body (b := b + d) (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    rw [← Nat.add_assoc] at hb ⊢
    omega

-- A hair vertex at depth `k + 1` is at most `(k + 1) K` from its body vertex.
private theorem Pos.hair (h : Pos G f) {b j k : ℕ} (hv : (b, j, k + 1) ∈ G.verts) :
    f (b, j, k + 1) ≤ f (b, 0, 0) + (k + 1) * G.K ∧
      f (b, 0, 0) ≤ f (b, j, k + 1) + (k + 1) * G.K := by
  induction k with
  | zero =>
    have := h.near _ hv (by simp)
    simpa [cpar] using this
  | succ k ih =>
    obtain ⟨hb, ⟨-, h0⟩ | ⟨hj, hk, hk'⟩⟩ := mem_labels.1 hv
    · omega
    have hv' : (b, j, k + 1) ∈ G.verts := mem_labels.2 ⟨hb, .inr ⟨hj, by omega, by omega⟩⟩
    have h₁ := ih hv'
    have h₂ := h.near _ hv (by simp)
    change f (b, j, k + 1 + 1) ≤ f (b, j, k + 1) + G.K ∧
      f (b, j, k + 1) ≤ f (b, j, k + 1 + 1) + G.K at h₂
    rw [Nat.add_mul, Nat.one_mul]
    omega

-- Every vertex at a position with hairs of length one is at most `K` from its body vertex.
private theorem Pos.inBlk (h : Pos G f) {b : ℕ} (hb : b < G.NB) (hl : G.hl b = 1) {x : Lbl}
    (hx : x ∈ G.blk b) : f x ≤ f (b, 0, 0) + G.K ∧ f (b, 0, 0) ≤ f x + G.K := by
  rcases mem_blk.1 hx with rfl | ⟨j, k, -, hk, rfl⟩
  · omega
  · obtain rfl : k = 0 := by omega
    simpa using h.hair (blk_mem hb hx)

-- Every vertex in the neighborhood of a floor position is at most `K` from it.
private theorem Pos.inNbr (h : Pos G f) {b : ℕ} (hb₀ : 0 < b) (hb : b ≤ G.D) {x : Lbl}
    (hx : x ∈ G.nbr b) : f x ≤ f (b, 0, 0) + G.K ∧ f (b, 0, 0) ≤ f x + G.K := by
  have hNB := D_lt_NB (G := G)
  unfold nbr at hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hb₀.ne'
    have := h.body (b := b) (by omega)
    simp only [Nat.add_sub_cancel]
    omega
  rcases Finset.mem_insert.1 hx with rfl | hx
  · have := h.body (b := b) (by omega)
    omega
  · exact h.inBlk (by omega) (hl_ne (by omega)) hx

private theorem nbr_mem {b : ℕ} (hb : b ≤ G.D) {x : Lbl} (hx : x ∈ G.nbr b) : x ∈ G.verts := by
  have hNB := D_lt_NB (G := G)
  unfold nbr at hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩
  · exact blk_mem (by omega) hx

private theorem fst_of_mem_nbr {b : ℕ} {x : Lbl} (hx : x ∈ G.nbr b) :
    b - 1 ≤ x.1 ∧ x.1 ≤ b + 1 := by
  unfold nbr at hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · simp only
    omega
  rcases Finset.mem_insert.1 hx with rfl | hx
  · simp only
    omega
  · have := fst_of_mem_blk hx
    omega

-- The reflected positions are again those of an ordering of bandwidth at most `K`.
private theorem Pos.reflect (hG : G.Ok) (h : Pos G f) {N : ℕ} (hN : ∀ v ∈ G.verts, f v ≤ N) :
    Pos G (fun v => N - f v) where
  inj v hv w hw e := by
    have e' : N - f v = N - f w := e
    have := hN v hv
    have := hN w hw
    exact h.inj v hv w hw (by omega)
  near v hv hne := by
    have h₁ := h.near v hv hne
    have h₂ := hN v hv
    have h₃ := hN _ (par_mem hG hv hne).1
    change N - f v ≤ N - f (cpar v) + G.K ∧ N - f (cpar v) ≤ N - f v + G.K
    omega

end Geo

namespace Geo

variable (G : Geo)

-- The vertices of the turning point.
private def tp : Finset Lbl := (Finset.range 7).biUnion fun e => G.blk (G.D + 1 + e)

variable {G} {f : Lbl → ℕ}

private theorem nh_turn {e : ℕ} (he : e < 7) : G.nh (G.D + 1 + e) =
    if e = 2 then 2 * G.K - 4 else if e = 3 then G.K else if e = 5 then G.K - 2 else 0 := by
  have hY : G.Y = G.D + 8 := rfl
  unfold nh
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases h₂ : e = 2
  · rw [ite_eq_left (by omega), ite_eq_left h₂]
  rw [ite_eq_right (by omega), ite_eq_right h₂]
  by_cases h₃ : e = 3
  · rw [ite_eq_left (by omega), ite_eq_left h₃]
  rw [ite_eq_right (by omega), ite_eq_right h₃]
  by_cases h₅ : e = 5
  · rw [ite_eq_left (by omega), ite_eq_left h₅]
  rw [ite_eq_right (by omega), ite_eq_right h₅, ite_eq_right (by omega)]

private theorem hl_turn (e : ℕ) : G.hl (G.D + 1 + e) = if e = 3 then 3 else 1 := by
  unfold hl
  by_cases h : e = 3
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

private theorem K_ge_four (hG : G.Ok) : 4 ≤ G.K := by
  have := hG.m_pos
  have hl : G.lam = 5 * G.m := rfl
  have h : 3 * 1 * 5 ≤ 3 * G.m * G.lam := Nat.mul_le_mul (Nat.mul_le_mul_left 3 this) (by omega)
  unfold K q
  omega

private theorem card_tp (hG : G.Ok) : G.tp.card = 6 * G.K + 1 := by
  have hK := K_ge_four hG
  unfold tp
  rw [Finset.card_biUnion (fun e _ e' _ h => disjoint_blk (by omega))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, card_blk]
  rw [nh_turn (by omega), nh_turn (by omega), nh_turn (by omega), nh_turn (by omega),
    nh_turn (by omega), nh_turn (by omega), nh_turn (by omega), hl_turn, hl_turn, hl_turn,
    hl_turn, hl_turn, hl_turn, hl_turn]
  simp only [OfNat.zero_ne_ofNat, ↓reduceIte, Nat.reduceEqDiff]
  omega

private theorem tp_mem {x : Lbl} (hx : x ∈ G.tp) : x ∈ G.verts := by
  have hNB := D_lt_NB (G := G)
  unfold tp at hx
  obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.1 hx
  exact blk_mem (by rw [Finset.mem_range] at he; omega) hx

private theorem blk_body {b : ℕ} (hb : G.nh b = 0) {x : Lbl} (hx : x ∈ G.blk b) :
    x = (b, 0, 0) := by
  rcases mem_blk.1 hx with h | ⟨j, k, hj, -, -⟩
  · exact h
  · omega

-- The positions of the turning point, measured from its center `(D + 4, 0, 0)`.
private theorem Pos.turn_body (h : Pos G f) {e : ℕ} (he : e < 7) :
    f (G.D + 1 + e, 0, 0) ≤ f (G.D + 4, 0, 0) + (3 - e + (e - 3)) * G.K ∧
      f (G.D + 4, 0, 0) ≤ f (G.D + 1 + e, 0, 0) + (3 - e + (e - 3)) * G.K := by
  have hNB := D_lt_NB (G := G)
  rcases Nat.lt_or_ge e 3 with h₁ | h₁
  · have := h.body_dist (b := G.D + 1 + e) (d := 3 - e) (by omega)
    rw [show G.D + 1 + e + (3 - e) = G.D + 4 by omega] at this
    simp only [show e - 3 = 0 by omega, Nat.add_zero]
    omega
  · have := h.body_dist (b := G.D + 4) (d := e - 3) (by omega)
    rw [show G.D + 4 + (e - 3) = G.D + 1 + e by omega] at this
    simp only [show 3 - e = 0 by omega, Nat.zero_add]
    omega

private theorem Pos.tp_near (h : Pos G f) {x : Lbl} (hx : x ∈ G.tp) :
    f x ≤ f (G.D + 4, 0, 0) + 3 * G.K ∧ f (G.D + 4, 0, 0) ≤ f x + 3 * G.K := by
  have hNB := D_lt_NB (G := G)
  unfold tp at hx
  obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.1 hx
  rw [Finset.mem_range] at he
  have hb := h.turn_body he
  rcases mem_blk.1 hx with rfl | ⟨j, k, hj, hk, rfl⟩
  · constructor
    · calc _ ≤ _ := hb.1
        _ ≤ _ := by gcongr; omega
    · calc _ ≤ _ := hb.2
        _ ≤ _ := by gcongr; omega
  · have hv := blk_mem (by omega) hx
    have h₁ := h.hair hv
    rw [nh_turn he] at hj
    rw [hl_turn] at hk
    have hK : (k + 1) * G.K + (3 - e + (e - 3)) * G.K ≤ 3 * G.K := by
      rw [← Nat.add_mul]
      gcongr
      split_ifs at hj hk <;> omega
    omega

-- The turning point fills an interval of `6 K + 1` positions about its center.
private theorem Pos.tp_window (hG : G.Ok) (h : Pos G f) :
    3 * G.K ≤ f (G.D + 4, 0, 0) ∧ ∀ v ∈ G.verts, v ∉ G.tp →
      f v + 3 * G.K < f (G.D + 4, 0, 0) ∨ f (G.D + 4, 0, 0) + 3 * G.K < f v := by
  set c := f (G.D + 4, 0, 0)
  have hc := card_tp hG
  have hw : ∀ x ∈ G.tp, c - 3 * G.K ≤ f x ∧ f x ≤ c + 3 * G.K := fun x hx => by
    have := h.tp_near hx
    omega
  have h₁ := h.card_le (fun x hx => tp_mem hx) hw
  refine ⟨by omega, fun v hv hvt => ?_⟩
  have := h.not_mem (fun x hx => tp_mem hx) hw (by omega) hv hvt
  omega

end Geo

namespace Geo

variable {G : Geo} {f : Lbl → ℕ}

private theorem nh_zero {b : ℕ} (h₀ : b ≠ 0) (hD : G.D < b) (h₃ : b ≠ G.D + 3) (h₄ : b ≠ G.D + 4)
    (h₆ : b ≠ G.D + 6) (hY : b < G.Y) : G.nh b = 0 := by
  unfold nh
  rw [ite_eq_right h₀, ite_eq_right (by omega), ite_eq_right h₃, ite_eq_right h₄, ite_eq_right h₆,
    ite_eq_right (by omega)]

private theorem nh_vc : G.nh (G.D + 3) = 2 * G.K - 4 := by
  unfold nh
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private theorem nh_vd : G.nh (G.D + 4) = G.K := by
  unfold nh
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private theorem hl_vd : G.hl (G.D + 4) = 3 := by
  unfold hl
  rw [ite_eq_left rfl]

private theorem mem_tp {x : Lbl} : x ∈ G.tp ↔ x ∈ G.blk (G.D + 1) ∨ x ∈ G.blk (G.D + 2) ∨
    x ∈ G.blk (G.D + 3) ∨ x ∈ G.blk (G.D + 4) ∨ x ∈ G.blk (G.D + 5) ∨ x ∈ G.blk (G.D + 6) ∨
    x ∈ G.blk (G.D + 7) := by
  unfold tp
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨e, he, hx⟩
    rw [Finset.mem_range] at he
    interval_cases e
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr (.inl hx)))
    · exact .inr (.inr (.inr (.inr (.inl hx))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl hx)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr hx)))))
  · rintro (hx | hx | hx | hx | hx | hx | hx)
    · exact ⟨0, by simp, hx⟩
    · exact ⟨1, by simp, hx⟩
    · exact ⟨2, by simp, hx⟩
    · exact ⟨3, by simp, hx⟩
    · exact ⟨4, by simp, hx⟩
    · exact ⟨5, by simp, hx⟩
    · exact ⟨6, by simp, hx⟩

private theorem Y_lt_NB (hG : G.Ok) : G.Y < G.NB := by
  have h := Nat.mul_le_mul_right (G.lam + 1) (show 1 ≤ 3 * G.m by have := hG.m_pos; omega)
  unfold NB
  omega

private theorem card_image_lbl (s : Finset ℕ) (b k : ℕ) :
    (s.image fun j => ((b, j, k) : Lbl)).card = s.card :=
  Finset.card_image_of_injective _ fun j j' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2.1

-- The floor and the returning path leave the turning point on the same side.
private theorem Pos.not_split (hG : G.Ok) (h : Pos G f)
    (hx : f (G.D, 0, 0) + 3 * G.K < f (G.D + 4, 0, 0))
    (hy : f (G.D + 4, 0, 0) + 3 * G.K < f (G.Y, 0, 0)) : False := by
  set c := f (G.D + 4, 0, 0) with hc
  have hK := K_ge_four hG
  have hNB := D_lt_NB (G := G)
  have hY : G.Y = G.D + 8 := rfl
  have hc3 := (h.tp_window hG).1
  have h₁ : f (G.D + 1, 0, 0) ≤ f (G.D, 0, 0) + G.K := (h.body (b := G.D) (by omega)).1
  have h₂ : f (G.D + 2, 0, 0) ≤ f (G.D + 1, 0, 0) + G.K := (h.body (b := G.D + 1) (by omega)).1
  have h₃ : f (G.D + 3, 0, 0) ≤ f (G.D + 2, 0, 0) + G.K ∧
      f (G.D + 2, 0, 0) ≤ f (G.D + 3, 0, 0) + G.K := h.body (b := G.D + 2) (by omega)
  have h₄ : c ≤ f (G.D + 3, 0, 0) + G.K ∧ f (G.D + 3, 0, 0) ≤ c + G.K :=
    h.body (b := G.D + 3) (by omega)
  have h₅ : f (G.D + 5, 0, 0) ≤ c + G.K ∧ c ≤ f (G.D + 5, 0, 0) + G.K :=
    h.body (b := G.D + 4) (by omega)
  have h₆ : f (G.D + 6, 0, 0) ≤ f (G.D + 5, 0, 0) + G.K := (h.body (b := G.D + 5) (by omega)).1
  have h₇ : f (G.D + 7, 0, 0) ≤ f (G.D + 6, 0, 0) + G.K := (h.body (b := G.D + 6) (by omega)).1
  have h₈ : f (G.Y, 0, 0) ≤ f (G.D + 7, 0, 0) + G.K ∧ f (G.D + 7, 0, 0) ≤ f (G.Y, 0, 0) + G.K :=
    h.body (b := G.D + 7) (by have := Y_lt_NB hG; omega)
  -- the hairs of the center
  have hd : ∀ j < G.K, ∀ k < 3, (G.D + 4, j, k + 1) ∈ G.verts := fun j hj k hk =>
    mem_labels.2 ⟨by omega, .inr ⟨by rw [nh_vd]; exact hj, by omega, by rw [hl_vd]; omega⟩⟩
  have hd₁ : ∀ j < G.K, f (G.D + 4, j, 1) ≤ c + G.K ∧ c ≤ f (G.D + 4, j, 1) + G.K :=
    fun j hj => by simpa using h.hair (hd j hj 0 (by omega))
  have hd₂ : ∀ j < G.K, f (G.D + 4, j, 2) ≤ f (G.D + 4, j, 1) + G.K ∧
      f (G.D + 4, j, 1) ≤ f (G.D + 4, j, 2) + G.K := fun j hj => h.near _ (hd j hj 1 (by omega))
        (by simp)
  have hd₃ : ∀ j < G.K, f (G.D + 4, j, 3) ≤ f (G.D + 4, j, 2) + G.K ∧
      f (G.D + 4, j, 2) ≤ f (G.D + 4, j, 3) + G.K := fun j hj => h.near _ (hd j hj 2 (by omega))
        (by simp)
  -- the leaves of `(D + 3, 0, 0)` and of `(D + 6, 0, 0)`
  have hcl : ∀ j < 2 * G.K - 4, (G.D + 3, j, 1) ∈ G.verts := fun j hj =>
    mem_labels.2 ⟨by omega, .inr ⟨by rw [nh_vc]; exact hj, by omega, by rw [hl_ne (by omega)]⟩⟩
  have hcl' : ∀ j < 2 * G.K - 4, f (G.D + 3, j, 1) ≤ f (G.D + 3, 0, 0) + G.K ∧
      f (G.D + 3, 0, 0) ≤ f (G.D + 3, j, 1) + G.K := fun j hj => by
    simpa using h.hair (hcl j hj)
  -- the hairs of the center that end far to the left
  set tips := (Finset.range G.K).filter fun j => f (G.D + 4, j, 3) + 2 * G.K < c with htips
  have mem_tips : ∀ j, j ∈ tips ↔ j < G.K ∧ f (G.D + 4, j, 3) + 2 * G.K < c := fun j => by
    rw [htips, Finset.mem_filter, Finset.mem_range]
  -- (a) at least `K - 1` of them
  have hta : G.K ≤ tips.card + 1 := by
    set X := insert ((G.D + 1, 0, 0) : Lbl) (tips.image fun j => ((G.D + 4, j, 3) : Lbl))
    have hX : X ⊆ G.tp := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact mem_tp.2 (.inl (mem_blk.2 (.inl rfl)))
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        refine mem_tp.2 (.inr (.inr (.inr (.inl (mem_blk.2 (.inr ⟨j, 2, ?_, ?_, rfl⟩))))))
        · rw [nh_vd]
          exact ((mem_tips j).1 hj).1
        · rw [hl_vd]
          omega
    have hXc : X.card = tips.card + 1 := by
      rw [Finset.card_insert_of_notMem, card_image_lbl]
      simp
    have hS := Finset.card_sdiff_of_subset hX
    rw [card_tp hG, hXc] at hS
    have hw : ∀ x ∈ G.tp \ X, c - 2 * G.K ≤ f x ∧ f x ≤ c + 3 * G.K := by
      intro x hxS
      obtain ⟨hxt, hxX⟩ := Finset.mem_sdiff.1 hxS
      refine ⟨?_, (h.tp_near hxt).1⟩
      rcases mem_tp.1 hxt with hb | hb | hb | hb | hb | hb | hb
      · exact absurd (Finset.mem_insert.2 (.inl (blk_body (nh_zero (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)) hb))) hxX
      · rw [blk_body (nh_zero (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hb]
        omega
      · rcases mem_blk.1 hb with rfl | ⟨j, k, hj, hk, rfl⟩
        · omega
        · rw [hl_ne (by omega)] at hk
          obtain rfl : k = 0 := by omega
          rw [nh_vc] at hj
          have := hcl' j hj
          change c - 2 * G.K ≤ f (G.D + 3, j, 1)
          omega
      · rcases mem_blk.1 hb with rfl | ⟨j, k, hj, hk, rfl⟩
        · omega
        · rw [nh_vd] at hj
          rw [hl_vd] at hk
          have e₁ := hd₁ j hj
          have e₂ := hd₂ j hj
          have e₃ := hd₃ j hj
          interval_cases k
          · change c - 2 * G.K ≤ f (G.D + 4, j, 1)
            omega
          · change c - 2 * G.K ≤ f (G.D + 4, j, 2)
            omega
          · change c - 2 * G.K ≤ f (G.D + 4, j, 3)
            have : j ∉ tips := fun hj' =>
              hxX (Finset.mem_insert.2 (.inr (Finset.mem_image.2 ⟨j, hj', rfl⟩)))
            rw [mem_tips] at this
            omega
      · rw [blk_body (nh_zero (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hb]
        omega
      · rcases mem_blk.1 hb with rfl | ⟨j, k, hj, hk, rfl⟩
        · omega
        · rw [hl_ne (by omega)] at hk
          obtain rfl : k = 0 := by omega
          have := h.hair (blk_mem (by omega) hb)
          simp only [zero_add, one_mul] at this
          change c - 2 * G.K ≤ f (G.D + 6, j, 1)
          omega
      · rw [blk_body (nh_zero (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hb]
        omega
    have := h.card_le (fun x hx => tp_mem (Finset.mem_sdiff.1 hx).1) hw
    omega
  -- (b) and (c): the leaves of `(D + 3, 0, 0)` lie to the right of the center
  have hleft : ∀ j < 2 * G.K - 4, c < f (G.D + 3, j, 1) := by
    intro j hj
    have hℓ := hcl' j hj
    have hne : f (G.D + 3, j, 1) ≠ c := fun e =>
      absurd (h.inj _ (hcl j hj) _ (mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩) e) (by simp)
    by_contra hlt
    rcases Nat.lt_or_ge (f (G.D + 3, j, 1) + G.K) c with hlt' | hge
    · -- in `[c - 2 K, c - K - 1]`, with `(D + 2, 0, 0)` and the middles of the hairs
      set S := insert ((G.D + 3, j, 1) : Lbl) (insert ((G.D + 2, 0, 0) : Lbl)
        (tips.image fun j => ((G.D + 4, j, 2) : Lbl)))
      have hSc : S.card = tips.card + 2 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, card_image_lbl] <;>
          simp
      have hw : ∀ x ∈ S, c - 2 * G.K ≤ f x ∧ f x ≤ c - G.K - 1 := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · omega
        rcases Finset.mem_insert.1 hx with rfl | hx
        · omega
        · obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨hj'K, hj't⟩ := (mem_tips j').1 hj'
          have := hd₁ j' hj'K
          have := hd₂ j' hj'K
          have := hd₃ j' hj'K
          omega
      have hS : ∀ x ∈ S, x ∈ G.verts := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hcl j hj
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩
        · obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hx
          exact hd j' ((mem_tips j').1 hj').1 1 (by omega)
      have := h.card_le hS hw
      omega
    · -- in `[c - K, c - 1]`, with `(D + 3, 0, 0)` and the starts of the hairs
      set S := insert ((G.D + 3, j, 1) : Lbl) (insert ((G.D + 3, 0, 0) : Lbl)
        (tips.image fun j => ((G.D + 4, j, 1) : Lbl)))
      have hSc : S.card = tips.card + 2 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, card_image_lbl] <;>
          simp
      have hw : ∀ x ∈ S, c - G.K ≤ f x ∧ f x ≤ c - 1 := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · omega
        rcases Finset.mem_insert.1 hx with rfl | hx
        · omega
        · obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨hj'K, hj't⟩ := (mem_tips j').1 hj'
          have := hd₁ j' hj'K
          have := hd₂ j' hj'K
          have := hd₃ j' hj'K
          omega
      have hS : ∀ x ∈ S, x ∈ G.verts := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hcl j hj
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩
        · obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hx
          exact hd j' ((mem_tips j').1 hj').1 0 (by omega)
      have := h.card_le hS hw
      omega
  -- (d) too many vertices in `[c + 1, c + K]`
  set S := insert ((G.D + 5, 0, 0) : Lbl)
    ((Finset.range (2 * G.K - 4)).image fun j => ((G.D + 3, j, 1) : Lbl))
  have hSc : S.card = 2 * G.K - 3 := by
    rw [Finset.card_insert_of_notMem, card_image_lbl, Finset.card_range]
    · omega
    · simp
  have hw : ∀ x ∈ S, c + 1 ≤ f x ∧ f x ≤ c + G.K := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · omega
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range] at hj
      have := hleft j hj
      have := hcl' j hj
      omega
  have hS : ∀ x ∈ S, x ∈ G.verts := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact hcl j (Finset.mem_range.1 hj)
  have := h.card_le hS hw
  omega

end Geo

namespace Geo

variable {G : Geo} {f : Lbl → ℕ}

private theorem nh_wall {b : ℕ} (hb : b ≤ G.D) (hh : b % 5 = 2 ∨ b % 5 = 4) :
    G.nh b = 2 * G.W := by
  unfold nh
  rw [ite_eq_right (by omega), ite_eq_left hb, ite_eq_left hh]

private theorem card_wall {b : ℕ} (hb : b ≤ G.D) (hh : b % 5 = 2 ∨ b % 5 = 4) :
    (G.blk b).card = 2 * G.W + 1 := by
  rw [card_blk, nh_wall hb hh, hl_ne (by omega)]
  ring

private theorem card_star (i : ℕ) : (G.blk (G.yb i + G.lam)).card = G.wt * G.A i + 1 := by
  have hY := yb_ge (G := G) i G.lam
  have hD : G.Y = G.D + 8 := rfl
  rw [card_blk, nh_yb, hl_ne (by omega)]
  ring

private theorem W_ge (hG : G.Ok) : G.wt ≤ G.W := by
  have h := Nat.mul_le_mul_left G.wt hG.T_pos
  unfold W
  omega

private theorem wt_ge : 5 * G.q ≤ G.wt := by
  unfold wt
  omega

-- Disjoint unions of finite sets of vertices.
private theorem card_union {s t : Finset Lbl} (h : ∀ x ∈ s, x ∉ t) :
    (s ∪ t).card = s.card + t.card :=
  Finset.card_union_of_disjoint (Finset.disjoint_left.2 h)

/-! #### The ordering of the walls and of the items -/

-- Three heavy floor positions `b`, `b + d`, `b + 5` (with `d` equal to 2 or 3) appear in order.
private theorem Pos.three (hG : G.Ok) (h : Pos G f) {b d : ℕ} (hd : d = 2 ∨ d = 3)
    (hb : b + 5 ≤ G.D) (h₁ : b % 5 = 2 ∨ b % 5 = 4) (h₂ : (b + d) % 5 = 2 ∨ (b + d) % 5 = 4)
    (h₃ : (b + 5) % 5 = 2 ∨ (b + 5) % 5 = 4) (hlt : f (b, 0, 0) < f (b + d, 0, 0)) :
    f (b + d, 0, 0) < f (b + 5, 0, 0) := by
  have hNB := D_lt_NB (G := G)
  have hW := W_ge hG
  have hq := wt_ge (G := G)
  have hK : G.K = G.W + G.q := rfl
  by_contra hc
  have hne : f (b + d, 0, 0) ≠ f (b + 5, 0, 0) := fun e => by
    have := h.inj _ (mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩) _
      (mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩) e
    simp only [Prod.mk.injEq] at this
    omega
  have hgt : f (b + 5, 0, 0) < f (b + d, 0, 0) := by omega
  have e₁ := h.body_dist (b := b) (d := d) (by omega)
  have e₂ := h.body_dist (b := b + d) (d := 5 - d) (by omega)
  rw [show b + d + (5 - d) = b + 5 by omega] at e₂
  set S := G.nbr b ∪ G.nbr (b + 5) ∪ G.blk (b + d)
  have hS : ∀ x ∈ S, x ∈ G.verts := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact nbr_mem (by omega) hx
      · exact nbr_mem hb hx
    · exact blk_mem (by omega) hx
  have d₁ : ∀ x ∈ G.nbr b, x ∉ G.nbr (b + 5) := fun x hx hx' => by
    have := fst_of_mem_nbr hx
    have := fst_of_mem_nbr hx'
    omega
  have d₂ : ∀ x ∈ G.nbr b ∪ G.nbr (b + 5), x ∉ G.blk (b + d) := fun x hx hx' => by
    have := fst_of_mem_blk hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · have := fst_of_mem_nbr hx
      omega
    · have := fst_of_mem_nbr hx
      omega
  have hc : S.card = 6 * G.W + 7 := by
    rw [card_union d₂, card_union d₁, card_nbr (by omega) h₁, card_nbr hb h₃,
      card_wall (by omega) h₂]
    ring
  have hw : ∀ x ∈ S, f (b + d, 0, 0) - 4 * G.K ≤ f x ∧ f x ≤ f (b + d, 0, 0) + G.K := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · have := h.inNbr (by omega) (by omega) hx
        have : d * G.K ≤ 3 * G.K := Nat.mul_le_mul_right _ (by omega)
        omega
      · have := h.inNbr (by omega) hb hx
        have : (5 - d) * G.K ≤ 3 * G.K := Nat.mul_le_mul_right _ (by omega)
        omega
    · have := h.inBlk (by omega) (hl_ne (by omega)) hx
      omega
  have := h.card_le hS hw
  omega

-- The heavy floor positions of the walls appear in order.
private theorem Pos.walls (hG : G.Ok) (h : Pos G f) (hstart : f (2, 0, 0) < f (4, 0, 0)) :
    ∀ w ≤ G.m, f (2 + 5 * w, 0, 0) < f (4 + 5 * w, 0, 0) ∧
      (w < G.m → f (4 + 5 * w, 0, 0) < f (2 + 5 * (w + 1), 0, 0)) := by
  have hDm : G.D = 4 + 5 * G.m := rfl
  intro w
  induction w with
  | zero =>
    intro _
    refine ⟨hstart, fun hm => ?_⟩
    exact h.three hG (b := 2) (d := 2) (.inl rfl) (by omega) (by omega) (by omega) (by omega)
      hstart
  | succ w ih =>
    intro hw
    have h₁ := (ih (by omega)).2 (by omega)
    have h₂ : f (2 + 5 * (w + 1), 0, 0) < f (4 + 5 * (w + 1), 0, 0) := by
      have := h.three hG (b := 4 + 5 * w) (d := 3) (.inr rfl) (by omega) (by omega) (by omega)
        (by omega) (by rw [show 4 + 5 * w + 3 = 2 + 5 * (w + 1) by ring]; exact h₁)
      rw [show 4 + 5 * w + 3 = 2 + 5 * (w + 1) by ring,
        show 4 + 5 * w + 5 = 4 + 5 * (w + 1) by ring] at this
      exact this
    refine ⟨h₂, fun hm => ?_⟩
    have := h.three hG (b := 2 + 5 * (w + 1)) (d := 2) (.inl rfl) (by omega) (by omega) (by omega)
      (by omega) (by rw [show 2 + 5 * (w + 1) + 2 = 4 + 5 * (w + 1) by ring]; exact h₂)
    rw [show 2 + 5 * (w + 1) + 2 = 4 + 5 * (w + 1) by ring,
      show 2 + 5 * (w + 1) + 5 = 2 + 5 * (w + 1 + 1) by ring] at this
    exact this

end Geo

namespace Geo

variable {G : Geo} {f : Lbl → ℕ}

-- `L`: the end `(0, 0, 0)` of the body and its neighbors.
private theorem card_L (hG : G.Ok) : (insert ((1, 0, 0) : Lbl) (G.blk 0)).card = 2 * G.K + 1 := by
  have hK := K_ge_four hG
  have hnh : G.nh 0 = 2 * G.K - 1 := by
    unfold nh
    rw [ite_eq_left rfl]
  rw [Finset.card_insert_of_notMem, card_blk, hnh, hl_ne (by omega)]
  · omega
  · intro h
    have := fst_of_mem_blk h
    simp at this

private theorem mem_L {x : Lbl} (hx : x ∈ insert ((1, 0, 0) : Lbl) (G.blk 0)) : x.1 ≤ 1 := by
  rcases Finset.mem_insert.1 hx with rfl | hx
  · simp
  · have := fst_of_mem_blk hx
    omega

-- From the positions of an ordering in which the floor and the returning path leave the turning
-- point to the left, a packing of the items into the bins.
private theorem Pos.packing (hG : G.Ok) (h : Pos G f)
    (hx : f (G.D, 0, 0) + 3 * G.K < f (G.D + 4, 0, 0))
    (hy : f (G.Y, 0, 0) + 3 * G.K < f (G.D + 4, 0, 0)) :
    ∃ t : ℕ → ℕ, (∀ i < 3 * G.m, t i < G.m) ∧ ∀ τ < G.m,
      (∑ i ∈ Finset.range (3 * G.m), if t i = τ then G.A i else 0) ≤ G.T := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, c = f (G.D + 4, 0, 0) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = f (0, 0, 0) := ⟨_, rfl⟩
  rw [← hc] at hx hy
  have hK := K_ge_four hG
  have hNB := D_lt_NB (G := G)
  have hYN := Y_lt_NB hG
  have hY : G.Y = G.D + 8 := rfl
  have hDm : G.D = 4 + 5 * G.m := rfl
  have hm := hG.m_pos
  have hW := W_ge hG
  have hq := wt_ge (G := G)
  have hKW : G.K = G.W + G.q := rfl
  have hq2 : 2 ≤ G.q := by unfold q; omega
  obtain ⟨hc3, hout⟩ := h.tp_window hG
  -- the window of `L`
  have hNL : ∀ x ∈ insert ((1, 0, 0) : Lbl) (G.blk 0), x ∈ G.verts := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩
    · exact blk_mem (by omega) hx
  have hNLw : ∀ x ∈ insert ((1, 0, 0) : Lbl) (G.blk 0), a - G.K ≤ f x ∧ f x ≤ a + G.K := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have := h.adj (b := 0) (b' := 1) rfl (by omega)
      omega
    · have := h.inBlk (b := 0) (by omega) (hl_ne (by omega)) hx
      omega
  have hNLc := card_L hG
  have hKa : G.K ≤ a := by
    have := h.card_le hNL hNLw
    omega
  have houtL : ∀ b j k, (b, j, k) ∈ G.verts → 2 ≤ b → a < f (b, j, k) →
      a + G.K < f (b, j, k) := fun b j k hv hv₂ hav => by
    have := h.not_mem hNL hNLw (by omega) hv fun hvL => by
      have := mem_L hvL
      simp only at this
      omega
    omega
  -- the floor and the returning path lie to the left of the turning point
  have notTp : ∀ v : Lbl, (v.1 ≤ G.D ∨ G.Y ≤ v.1) → v ∉ G.tp := fun v hv hvt => by
    rcases mem_tp.1 hvt with hb | hb | hb | hb | hb | hb | hb <;>
      · have := fst_of_mem_blk hb
        omega
  have hfloorR : ∀ n ≤ G.D, f (G.D - n, 0, 0) + 3 * G.K < c := by
    intro n
    induction n with
    | zero => exact fun _ => hx
    | succ n ih =>
      intro hn
      have h₁ := ih (by omega)
      have h₂ := h.body (b := G.D - (n + 1)) (by omega)
      rw [show G.D - (n + 1) + 1 = G.D - n by omega] at h₂
      have := hout _ (mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩)
        (notTp _ (.inl (show G.D - (n + 1) ≤ G.D by omega)))
      omega
  have hfloor : ∀ b ≤ G.D, f (b, 0, 0) + 3 * G.K < c := fun b hb => by
    have := hfloorR (G.D - b) (by omega)
    rwa [show G.D - (G.D - b) = b by omega] at this
  have hpath : ∀ n, G.Y + n < G.NB → f (G.Y + n, 0, 0) + 3 * G.K < c := by
    intro n
    induction n with
    | zero => exact fun _ => hy
    | succ n ih =>
      intro hn
      have h₁ := ih (by omega)
      have h₂ := h.adj (b := G.Y + n) (b' := G.Y + (n + 1)) (by omega) hn
      have := hout _ (mem_labels.2 ⟨hn, .inl ⟨rfl, rfl⟩⟩)
        (notTp _ (.inr (show G.Y ≤ G.Y + (n + 1) by omega)))
      omega
  have haL : a + 3 * G.K < c := by
    have := hfloor 0 (by omega)
    omega
  -- the floor beyond `(1, 0, 0)` and the returning path lie to the right of `L`
  have hva : c ≤ f (G.D + 1, 0, 0) + 3 * G.K := by
    have := (h.tp_near (mem_tp.2 (.inl (mem_blk.2 (.inl rfl))))).2
    omega
  have hvg : c ≤ f (G.D + 7, 0, 0) + 3 * G.K := by
    have := (h.tp_near (mem_tp.2 (.inr (.inr (.inr (.inr (.inr (.inr
      (mem_blk.2 (.inl rfl)))))))))).2
    omega
  have hvaL : a + G.K < f (G.D + 1, 0, 0) :=
    houtL _ _ _ (mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩) (by omega) (by omega)
  have hvgL : a + G.K < f (G.D + 7, 0, 0) :=
    houtL _ _ _ (mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩) (by omega) (by omega)
  have hfloorLR : ∀ n ≤ G.D - 2, a + G.K < f (G.D - n, 0, 0) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      have h₂ := h.body (b := G.D) (by omega)
      exact houtL _ _ _ (mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩) (by omega) (by omega)
    | succ n ih =>
      intro hn
      have h₁ := ih (by omega)
      have h₂ := h.body (b := G.D - (n + 1)) (by omega)
      rw [show G.D - (n + 1) + 1 = G.D - n by omega] at h₂
      exact houtL _ _ _ (mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩) (by omega) (by omega)
  have hfloorL : ∀ b, 2 ≤ b → b ≤ G.D → a + G.K < f (b, 0, 0) := fun b hb hb' => by
    have := hfloorLR (G.D - b) (by omega)
    rwa [show G.D - (G.D - b) = b by omega] at this
  have hpathL : ∀ n, G.Y + n < G.NB → a + G.K < f (G.Y + n, 0, 0) := by
    intro n
    induction n with
    | zero =>
      intro hn
      rw [Nat.add_zero]
      have h₂ : f (G.Y, 0, 0) ≤ f (G.D + 7, 0, 0) + G.K ∧
          f (G.D + 7, 0, 0) ≤ f (G.Y, 0, 0) + G.K := h.body (b := G.D + 7) (by omega)
      exact houtL _ _ _ (mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩) (by omega) (by omega)
    | succ n ih =>
      intro hn
      have h₁ := ih (by omega)
      have h₂ := h.adj (b := G.Y + n) (b' := G.Y + (n + 1)) (by omega) hn
      exact houtL _ _ _ (mem_labels.2 ⟨hn, .inl ⟨rfl, rfl⟩⟩) (by omega) (by omega)
  -- the same for the vertices at these positions
  have hside : ∀ b, 2 ≤ b → b < G.NB → (b ≤ G.D ∨ G.Y ≤ b) → a + G.K < f (b, 0, 0) →
      f (b, 0, 0) + 3 * G.K < c → ∀ x ∈ G.blk b, a + G.K < f x ∧ f x + 3 * G.K < c := by
    intro b hb₂ hb hbr hbL hbR x hx
    have hl1 : G.hl b = 1 := hl_ne (by omega)
    have h₁ := h.inBlk hb hl1 hx
    have hx' := blk_mem hb hx
    have hx₁ := fst_of_mem_blk hx
    obtain ⟨b', j', k'⟩ := x
    simp only at hx₁
    subst hx₁
    have := houtL _ _ _ hx' hb₂ (by omega)
    have := hout _ hx' (notTp _ (by simp only; omega))
    omega
  -- the walls appear in order
  have hstart : f (2, 0, 0) < f (4, 0, 0) := by
    by_contra hc'
    have hne : f (2, 0, 0) ≠ f (4, 0, 0) := fun e => by
      have := h.inj _ (mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩) _
        (mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩) e
      simp at this
    have e₂ := h.body_dist (b := 0) (d := 2) (by omega)
    simp only [Nat.zero_add] at e₂
    set S := G.blk 2 ∪ G.nbr 4
    have hS : ∀ x ∈ S, x ∈ G.verts := fun x hx => by
      rcases Finset.mem_union.1 hx with hx | hx
      · exact blk_mem (by omega) hx
      · exact nbr_mem (by omega) hx
    have d₁ : ∀ x ∈ G.blk 2, x ∉ G.nbr 4 := fun x hx hx' => by
      have := fst_of_mem_blk hx
      have := fst_of_mem_nbr hx'
      omega
    have hSc : S.card = 4 * G.W + 4 := by
      rw [card_union d₁, card_wall (by omega) (by omega), card_nbr (by omega) (by omega)]
      ring
    have hw : ∀ x ∈ S, a + G.K + 1 ≤ f x ∧ f x ≤ a + 3 * G.K := fun x hx => by
      rcases Finset.mem_union.1 hx with hx | hx
      · have := hside 2 (by omega) (by omega) (.inl (by omega)) (hfloorL 2 (by omega) (by omega))
          (hfloor 2 (by omega)) x hx
        have := h.inBlk (b := 2) (by omega) (hl_ne (by omega)) hx
        omega
      · have := h.inNbr (b := 4) (by omega) (by omega) hx
        have := hfloorL 4 (by omega) (by omega)
        refine ⟨?_, by omega⟩
        unfold nbr at hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hfloorL 3 (by omega) (by omega)
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hfloorL 5 (by omega) (by omega)
        · have := hside 4 (by omega) (by omega) (.inl (by omega)) (hfloorL 4 (by omega) (by omega))
            (hfloor 4 (by omega)) x hx
          omega
    have := h.card_le hS hw
    omega
  have hwalls := h.walls hG hstart
  -- every item lies between two consecutive walls
  have hloc : ∀ i < 3 * G.m, ∃ w < G.m, f (4 + 5 * w, 0, 0) < f (G.yb i + G.lam, 0, 0) ∧
      f (G.yb i + G.lam, 0, 0) < f (2 + 5 * (w + 1), 0, 0) := by
    intro i hi
    set y : Lbl := (G.yb i + G.lam, 0, 0)
    have hyb := yb_ge (G := G) i G.lam
    have hyN := yb_lt (G := G) hi (show G.lam < G.lam + 1 by omega)
    have hyv : y ∈ G.verts := mem_labels.2 ⟨hyN, .inl ⟨rfl, rfl⟩⟩
    have hyL : a + G.K < f y := by
      have := hpathL (G.yb i + G.lam - G.Y) (by omega)
      rwa [show G.Y + (G.yb i + G.lam - G.Y) = G.yb i + G.lam by omega] at this
    have hyR : f y + 3 * G.K < c := by
      have := hpath (G.yb i + G.lam - G.Y) (by omega)
      rwa [show G.Y + (G.yb i + G.lam - G.Y) = G.yb i + G.lam by omega] at this
    have hstar := hside _ (by omega) hyN (.inr hyb) hyL hyR
    have hstarc := card_star (G := G) i
    have hstarv : ∀ x ∈ G.blk (G.yb i + G.lam), x ∈ G.verts := fun x hx => blk_mem hyN hx
    have hstarw : ∀ x ∈ G.blk (G.yb i + G.lam), f x ≤ f y + G.K ∧ f y ≤ f x + G.K := fun x hx =>
      h.inBlk hyN (hl_ne (by omega)) hx
    have hA := hG.A_big i
    have hwA : G.wt ≤ G.wt * G.A i := Nat.le_mul_of_pos_right _ (by omega)
    have hne : ∀ b ≤ G.D, f (b, 0, 0) ≠ f y := fun b hb e => by
      have := h.inj _ (mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩) _ hyv e
      simp only [y, Prod.mk.injEq] at this
      omega
    have hyfloor : ∀ x ∈ G.blk (G.yb i + G.lam), ∀ s : Finset Lbl, (∀ z ∈ s, z.1 < G.Y) →
        x ∉ s := fun x hx s hs hxs => by
      have := fst_of_mem_blk hx
      have := hs x hxs
      omega
    -- not before the first wall
    have h₀ : f (2, 0, 0) < f y := by
      by_contra hc'
      have hlt : f y < f (2, 0, 0) := lt_of_le_of_ne (by omega) (hne 2 (by omega)).symm
      have e₂ := h.body_dist (b := 0) (d := 2) (by omega)
      simp only [Nat.zero_add] at e₂
      set S := insert ((3, 0, 0) : Lbl) (G.blk 2) ∪ G.blk (G.yb i + G.lam)
      have hS : ∀ x ∈ S, x ∈ G.verts := fun x hx => by
        rcases Finset.mem_union.1 hx with hx | hx
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · exact mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩
          · exact blk_mem (by omega) hx
        · exact hstarv x hx
      have n₁ : ((3, 0, 0) : Lbl) ∉ G.blk 2 := fun hx => by
        have := fst_of_mem_blk hx
        simp at this
      have d₁ : ∀ x ∈ insert ((3, 0, 0) : Lbl) (G.blk 2), x ∉ G.blk (G.yb i + G.lam) := by
        intro x hx hx'
        refine hyfloor x hx' _ (fun z hz => ?_) hx
        rcases Finset.mem_insert.1 hz with rfl | hz
        · simp only
          omega
        · have := fst_of_mem_blk hz
          omega
      have hSc : S.card = 2 * G.W + G.wt * G.A i + 3 := by
        rw [card_union d₁, Finset.card_insert_of_notMem n₁, card_wall (by omega) (by omega), hstarc]
        ring
      have hw : ∀ x ∈ S, a + G.K + 1 ≤ f x ∧ f x ≤ a + 3 * G.K := fun x hx => by
        rcases Finset.mem_union.1 hx with hx | hx
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · have := hfloorL 3 (by omega) (by omega)
            have : f (3, 0, 0) ≤ f (2, 0, 0) + G.K ∧ f (2, 0, 0) ≤ f (3, 0, 0) + G.K :=
              h.body (b := 2) (by omega)
            omega
          · have := hside 2 (by omega) (by omega) (.inl (by omega))
              (hfloorL 2 (by omega) (by omega)) (hfloor 2 (by omega)) x hx
            have := h.inBlk (b := 2) (by omega) (hl_ne (by omega)) hx
            omega
        · have := hstar x hx
          have := hstarw x hx
          omega
      have := h.card_le hS hw
      omega
    -- not inside a wall
    have hwall : ∀ w ≤ G.m, f (2 + 5 * w, 0, 0) < f y → f (4 + 5 * w, 0, 0) < f y := by
      intro w hw' hlt
      by_contra hc'
      have hlt' : f y < f (4 + 5 * w, 0, 0) := lt_of_le_of_ne (by omega) (hne _ (by omega)).symm
      have e₂ := h.body_dist (b := 2 + 5 * w) (d := 2) (by omega)
      rw [show 2 + 5 * w + 2 = 4 + 5 * w by ring] at e₂
      set S := G.nbr (2 + 5 * w) ∪ insert ((5 + 5 * w, 0, 0) : Lbl) (G.blk (4 + 5 * w)) ∪
        G.blk (G.yb i + G.lam)
      have hS : ∀ x ∈ S, x ∈ G.verts := fun x hx => by
        rcases Finset.mem_union.1 hx with hx | hx
        · rcases Finset.mem_union.1 hx with hx | hx
          · exact nbr_mem (by omega) hx
          · rcases Finset.mem_insert.1 hx with rfl | hx
            · exact mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩
            · exact blk_mem (by omega) hx
        · exact hstarv x hx
      have d₁ : ∀ x ∈ G.nbr (2 + 5 * w), x ∉ insert ((5 + 5 * w, 0, 0) : Lbl)
          (G.blk (4 + 5 * w)) := fun x hx hx' => by
        have := fst_of_mem_nbr hx
        rcases Finset.mem_insert.1 hx' with rfl | hx'
        · simp only at this
          omega
        · have := fst_of_mem_blk hx'
          omega
      have d₂ : ∀ x ∈ G.nbr (2 + 5 * w) ∪ insert ((5 + 5 * w, 0, 0) : Lbl) (G.blk (4 + 5 * w)),
          x ∉ G.blk (G.yb i + G.lam) := fun x hx hx' => by
        refine hyfloor x hx' _ (fun z hz => ?_) hx
        rcases Finset.mem_union.1 hz with hz | hz
        · have := fst_of_mem_nbr hz
          omega
        · rcases Finset.mem_insert.1 hz with rfl | hz
          · simp only
            omega
          · have := fst_of_mem_blk hz
            omega
      have n₁ : ((5 + 5 * w, 0, 0) : Lbl) ∉ G.blk (4 + 5 * w) := fun hx => by
        have := fst_of_mem_blk hx
        simp only at this
        omega
      have hSc : S.card = 4 * G.W + G.wt * G.A i + 6 := by
        rw [card_union d₂, card_union d₁, card_nbr (by omega) (by omega),
          Finset.card_insert_of_notMem n₁, card_wall (by omega) (by omega), hstarc]
        ring
      have hw : ∀ x ∈ S, f (2 + 5 * w, 0, 0) - G.K ≤ f x ∧ f x ≤ f (4 + 5 * w, 0, 0) + G.K := by
        intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · rcases Finset.mem_union.1 hx with hx | hx
          · have := h.inNbr (by omega) (by omega) hx
            omega
          · rcases Finset.mem_insert.1 hx with rfl | hx
            · have := h.body (b := 4 + 5 * w) (by omega)
              rw [show 4 + 5 * w + 1 = 5 + 5 * w by ring] at this
              omega
            · have := h.inBlk (b := 4 + 5 * w) (by omega) (hl_ne (by omega)) hx
              omega
        · have := hstarw x hx
          omega
      have := h.card_le hS hw
      omega
    -- not after the last wall
    have hend : ¬ f (4 + 5 * G.m, 0, 0) < f y := by
      intro hlt
      rw [← hDm] at hlt
      have hvaD : f (G.D + 1, 0, 0) ≤ f (G.D, 0, 0) + G.K := (h.body (b := G.D) (by omega)).1
      set S := insert ((G.D - 1, 0, 0) : Lbl) (G.blk G.D) ∪ G.blk (G.yb i + G.lam)
      have hS : ∀ x ∈ S, x ∈ G.verts := fun x hx => by
        rcases Finset.mem_union.1 hx with hx | hx
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · exact mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩
          · exact blk_mem (by omega) hx
        · exact hstarv x hx
      have n₁ : ((G.D - 1, 0, 0) : Lbl) ∉ G.blk G.D := fun hx => by
        have := fst_of_mem_blk hx
        simp only at this
        omega
      have d₁ : ∀ x ∈ insert ((G.D - 1, 0, 0) : Lbl) (G.blk G.D), x ∉ G.blk (G.yb i + G.lam) := by
        intro x hx hx'
        refine hyfloor x hx' _ (fun z hz => ?_) hx
        rcases Finset.mem_insert.1 hz with rfl | hz
        · simp only
          omega
        · have := fst_of_mem_blk hz
          omega
      have hSc : S.card = 2 * G.W + G.wt * G.A i + 3 := by
        rw [card_union d₁, Finset.card_insert_of_notMem n₁, card_wall le_rfl (by omega), hstarc]
        ring
      have hw : ∀ x ∈ S, f (G.D, 0, 0) - G.K ≤ f x ∧ f x ≤ c - 3 * G.K - 1 := fun x hx => by
        rcases Finset.mem_union.1 hx with hx | hx
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · have := h.body (b := G.D - 1) (by omega)
            rw [show G.D - 1 + 1 = G.D by omega] at this
            have := hfloor (G.D - 1) (by omega)
            omega
          · have := hside G.D (by omega) (by omega) (.inl le_rfl) (hfloorL G.D (by omega) le_rfl)
              (hfloor G.D le_rfl) x hx
            have := h.inBlk (b := G.D) (by omega) (hl_ne (by omega)) hx
            omega
        · have := hstar x hx
          have := hstarw x hx
          omega
      have := h.card_le hS hw
      omega
    -- the walls between which the item lies
    have key : ∀ n w, w + n = G.m → f (2 + 5 * w, 0, 0) < f y → ∃ w' < G.m,
        f (4 + 5 * w', 0, 0) < f y ∧ f y < f (2 + 5 * (w' + 1), 0, 0) := by
      intro n
      induction n with
      | zero =>
        intro w hw hlt
        exact absurd (by rw [show G.m = w by omega]; exact hwall w (by omega) hlt) hend
      | succ n ih =>
        intro w hw hlt
        have h₁ := hwall w (by omega) hlt
        rcases lt_or_gt_of_ne (hne (2 + 5 * (w + 1)) (by omega)) with h₂ | h₂
        · exact ih (w + 1) (by omega) h₂
        · exact ⟨w, by omega, h₁, h₂⟩
    exact key G.m 0 (by omega) (by simpa using h₀)
  -- the packing
  choose! t ht hty using hloc
  refine ⟨t, ht, fun τ hτ => ?_⟩
  set I := (Finset.range (3 * G.m)).filter fun i => t i = τ
  have hsum : (∑ i ∈ Finset.range (3 * G.m), if t i = τ then G.A i else 0) = ∑ i ∈ I, G.A i := by
    rw [Finset.sum_filter]
  rw [hsum]
  have hI : ∀ i ∈ I, i < 3 * G.m ∧ t i = τ := fun i hi => by
    rw [Finset.mem_filter, Finset.mem_range] at hi
    exact hi
  -- the bin between the walls `4 + 5 τ` and `7 + 5 τ`
  have e₃ := h.body_dist (b := 4 + 5 * τ) (d := 3) (by omega)
  rw [show 4 + 5 * τ + 3 = 2 + 5 * (τ + 1) by ring] at e₃
  have hord := (hwalls τ (by omega)).2 hτ
  set S := G.nbr (4 + 5 * τ) ∪ G.nbr (2 + 5 * (τ + 1)) ∪
    I.biUnion fun i => G.blk (G.yb i + G.lam)
  have hS : ∀ x ∈ S, x ∈ G.verts := fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact nbr_mem (by omega) hx
      · exact nbr_mem (by omega) hx
    · obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.1 hx
      exact blk_mem (yb_lt (hI i hi).1 (by omega)) hx
  have d₁ : ∀ x ∈ G.nbr (4 + 5 * τ), x ∉ G.nbr (2 + 5 * (τ + 1)) := fun x hx hx' => by
    have := fst_of_mem_nbr hx
    have := fst_of_mem_nbr hx'
    omega
  have d₂ : ∀ x ∈ G.nbr (4 + 5 * τ) ∪ G.nbr (2 + 5 * (τ + 1)),
      x ∉ I.biUnion fun i => G.blk (G.yb i + G.lam) := fun x hx hx' => by
    obtain ⟨i, hi, hx'⟩ := Finset.mem_biUnion.1 hx'
    have := fst_of_mem_blk hx'
    have := yb_ge (G := G) i G.lam
    rcases Finset.mem_union.1 hx with hx | hx
    · have := fst_of_mem_nbr hx
      omega
    · have := fst_of_mem_nbr hx
      omega
  have hdisj : (I : Set ℕ).PairwiseDisjoint fun i => G.blk (G.yb i + G.lam) :=
    fun i _ i' _ hne => disjoint_blk fun e => hne (yb_inj (G := G)
      (show G.lam < G.lam + 1 by omega) (show G.lam < G.lam + 1 by omega) e).1
  have hSc : S.card = 4 * G.W + 6 + ∑ i ∈ I, (G.wt * G.A i + 1) := by
    rw [card_union d₂, card_union d₁, card_nbr (by omega) (by omega),
      card_nbr (by omega) (by omega), Finset.card_biUnion hdisj,
      Finset.sum_congr rfl fun i _ => card_star (G := G) i]
    ring
  have hw : ∀ x ∈ S, f (4 + 5 * τ, 0, 0) - G.K ≤ f x ∧
      f x ≤ f (2 + 5 * (τ + 1), 0, 0) + G.K := fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · have := h.inNbr (by omega) (by omega) hx
        omega
      · have := h.inNbr (by omega) (by omega) hx
        omega
    · obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨hi₁, hi₂⟩ := hI i hi
      obtain ⟨hy₁, hy₂⟩ := hty i hi₁
      rw [hi₂] at hy₁ hy₂
      have := h.inBlk (yb_lt hi₁ (show G.lam < G.lam + 1 by omega)) (hl_ne (by
        have := yb_ge (G := G) i G.lam
        omega)) hx
      omega
  have hcard := h.card_le hS hw
  have h₁ : G.wt * ∑ i ∈ I, G.A i ≤ ∑ i ∈ I, (G.wt * G.A i + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Nat.le_succ _
  have h₂ : G.wt * ∑ i ∈ I, G.A i < G.wt * (G.T + 1) := by
    have hWd : G.W = 3 * (G.lam + 1) + G.wt * G.T := rfl
    have hwd : G.wt = 3 * G.lam + 5 * G.q := rfl
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have := Nat.lt_of_mul_lt_mul_left h₂
  omega

end Geo

namespace Geo

variable {G : Geo}

-- From an ordering of bandwidth at most `K`, a packing of the items into the bins.
private theorem packing_of_feasible (hG : G.Ok) (hf : Bandwidth.BandwidthFeasible G.inst) :
    ∃ t : ℕ → ℕ, (∀ i < 3 * G.m, t i < G.m) ∧ ∀ τ < G.m,
      (∑ i ∈ Finset.range (3 * G.m), if t i = τ then G.A i else 0) ≤ G.T := by
  obtain ⟨f, hlt, hinj, hnear⟩ :=
    exists_positions hf
  have h : Pos G f := ⟨hinj, hnear⟩
  have hNB := D_lt_NB (G := G)
  have hYN := Y_lt_NB hG
  have hY : G.Y = G.D + 8 := rfl
  have hDv : ((G.D, 0, 0) : Lbl) ∈ G.verts := mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩
  have hYv : ((G.Y, 0, 0) : Lbl) ∈ G.verts := mem_labels.2 ⟨hYN, .inl ⟨rfl, rfl⟩⟩
  have hcv : ((G.D + 4, 0, 0) : Lbl) ∈ G.verts := mem_labels.2 ⟨by omega, .inl ⟨rfl, rfl⟩⟩
  have notTp : ∀ b : ℕ, (b ≤ G.D ∨ G.Y ≤ b) → ((b, 0, 0) : Lbl) ∉ G.tp := fun b hb hbt => by
    rcases mem_tp.1 hbt with hb' | hb' | hb' | hb' | hb' | hb' | hb' <;>
      · have := fst_of_mem_blk hb'
        simp only at this
        omega
  obtain ⟨-, hout⟩ := h.tp_window hG
  have hx := hout _ hDv (notTp _ (.inl le_rfl))
  have hy := hout _ hYv (notTp _ (.inr le_rfl))
  have hN : ∀ v ∈ G.verts, f v ≤ G.verts.length := fun v hv => (hlt v hv).le
  have h' := h.reflect hG hN
  have e₁ := hN _ hDv
  have e₂ := hN _ hYv
  have e₃ := hN _ hcv
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact h.packing hG hx hy
  · exact (h.not_split hG hx hy).elim
  · exact (h'.not_split hG (by omega) (by omega)).elim
  · exact h'.packing hG (by omega) (by omega)

-- An ordering of bandwidth at most `K` exists exactly when the items can be packed into the bins.
private theorem feasible_iff_packing (hG : G.Ok) :
    Bandwidth.BandwidthFeasible G.inst ↔ ∃ t : ℕ → ℕ, (∀ i < 3 * G.m, t i < G.m) ∧ ∀ τ < G.m,
      (∑ i ∈ Finset.range (3 * G.m), if t i = τ then G.A i else 0) ≤ G.T :=
  ⟨packing_of_feasible hG, fun ⟨t, ht, hbin⟩ => feasible_of_packing hG t ht hbin⟩

end Geo

/-! ### The equivalence with 3-PARTITION -/

open ThreePartition (ThreePartitionInstance ThreePartitionFeasible threePartitionDec)
open scoped Finset

-- Bins of capacity `4 B + 3` and items of sizes `a i + B + 1`.
private def geo (m B : ℕ) (a : List ℕ) : Geo where
  m := m
  T := 4 * B + 3
  A := fun i => a.getD i 0 + B + 1

private theorem geo_ok {m B : ℕ} {a : List ℕ} (hm : 1 ≤ m) : (geo m B a).Ok :=
  ⟨hm, by change 1 ≤ 4 * B + 3; omega, fun i => by
    change 4 * B + 3 < 4 * (a.getD i 0 + B + 1); omega⟩

-- The numbers add up to the sum over the bins of the numbers in each bin.
private theorem sum_bins {a : List ℕ} {m : ℕ} {t : ℕ → ℕ} (ht : ∀ i < a.length, t i < m) :
    a.sum = ∑ τ ∈ Finset.range m, ∑ i ∈ Finset.range a.length with t i = τ, a.getD i 0 := by
  rw [Finset.sum_fiberwise_of_maps_to fun i hi =>
    Finset.mem_range.2 (ht i (Finset.mem_range.1 hi)), Finset.sum_range]
  simp

-- The number of members of a bin, as 3-PARTITION counts them.
private theorem count_bin (n τ : ℕ) (t : ℕ → ℕ) :
    ((List.range n).filter fun j => t j == τ).length = #{i ∈ Finset.range n | t i = τ} := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext
  simp

-- In a feasible instance with `m` bins the numbers add up to `m B`.
private theorem sum_of_threePartition {B : ℕ} {a : List ℕ}
    (hf : ThreePartitionFeasible (a, B)) : a.sum = a.length / 3 * B := by
  obtain ⟨s, -, hlt, hbin⟩ := hf
  rw [sum_bins hlt, Finset.sum_congr rfl fun τ hτ =>
    (Finset.sum_filter _ _).trans (hbin τ (Finset.mem_range.1 hτ)).2]
  simp

-- Bins that hold all `3 m` items hold three items each, since four items are too large for a bin,
-- and then the numbers in each bin add up to at most `B`, hence to `B`.
private theorem threePartition_iff_feasible {m B : ℕ} {a : List ℕ} (hm : 1 ≤ m)
    (hl : a.length = 3 * m) (hs : a.sum = m * B) :
    ThreePartitionFeasible (a, B) ↔ Bandwidth.BandwidthFeasible (geo m B a).inst := by
  have hm' : a.length / 3 = m := by omega
  have load : ∀ (t : ℕ → ℕ) τ,
      (∑ i ∈ Finset.range a.length, if t i = τ then a.getD i 0 + B + 1 else 0) =
        (∑ i ∈ Finset.range a.length with t i = τ, a.getD i 0) +
          #{i ∈ Finset.range a.length | t i = τ} * (B + 1) := by
    intro t τ
    rw [← Finset.sum_filter]
    simp only [add_assoc, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_add]
  refine Iff.trans ?_ (Geo.feasible_iff_packing (geo_ok hm)).symm
  change _ ↔ ∃ t : ℕ → ℕ, (∀ i < 3 * m, t i < m) ∧ ∀ τ < m,
    (∑ i ∈ Finset.range (3 * m), if t i = τ then a.getD i 0 + B + 1 else 0) ≤ 4 * B + 3
  rw [← hl]
  constructor
  · rintro ⟨s, -, hlt, hbin⟩
    dsimp only at hlt hbin
    rw [hm'] at hlt hbin
    refine ⟨fun j => s.getD j 0, hlt, fun τ hτ => ?_⟩
    obtain ⟨h₁, h₂⟩ := hbin τ hτ
    rw [count_bin _ _ fun j => s.getD j 0] at h₁
    rw [← Finset.sum_filter] at h₂
    rw [load, h₁, h₂]
    omega
  · rintro ⟨t, ht, hbin⟩
    have hle : ∀ τ ∈ Finset.range m, #{i ∈ Finset.range a.length | t i = τ} ≤ 3 := by
      intro τ hτ
      have h₁ := hbin τ (Finset.mem_range.1 hτ)
      rw [load] at h₁
      by_contra h
      have := Nat.mul_le_mul_right (B + 1) (Nat.lt_of_not_le h)
      omega
    have hcard : ∀ τ ∈ Finset.range m, #{i ∈ Finset.range a.length | t i = τ} = 3 := by
      refine (Finset.sum_eq_sum_iff_of_le hle).1 ?_
      rw [← Finset.card_eq_sum_card_fiberwise fun i hi => Finset.mem_coe.2
        (Finset.mem_range.2 (ht i (Finset.mem_range.1 (Finset.mem_coe.1 hi))))]
      simp [hl, mul_comm]
    have hsum : ∀ τ ∈ Finset.range m,
        (∑ i ∈ Finset.range a.length with t i = τ, a.getD i 0) = B := by
      refine (Finset.sum_eq_sum_iff_of_le fun τ hτ => ?_).1 ?_
      · have h₁ := hbin τ (Finset.mem_range.1 hτ)
        rw [load, hcard τ hτ] at h₁
        omega
      · rw [← sum_bins ht, hs]
        simp
    have hget : ∀ j < a.length, ((List.range a.length).map t).getD j 0 = t j := by
      intro j hj
      simp [List.getD_eq_getElem?_getD, hj]
    refine ⟨(List.range a.length).map t, by simp, fun j hj => ?_, fun τ hτ => ?_⟩
    · dsimp only at hj ⊢
      rw [hget j hj, hm']
      exact ht j hj
    · dsimp only at hτ ⊢
      rw [hm'] at hτ
      have e : {i ∈ Finset.range a.length | ((List.range a.length).map t).getD i 0 = τ} =
          {i ∈ Finset.range a.length | t i = τ} :=
        Finset.filter_congr fun i hi => by rw [hget i (Finset.mem_range.1 hi)]
      rw [count_bin _ _ fun j => ((List.range a.length).map t).getD j 0, ← Finset.sum_filter, e]
      exact ⟨hcard τ (Finset.mem_range.2 hτ), hsum τ (Finset.mem_range.2 hτ)⟩

/-! ### The reduction in polynomial time

The reduction reads the SAT input `x` and the 3-PARTITION instance `(a, B)` computed from it. Its
numbers are at most `p.eval x.length` for a polynomial `p`; checking the target against this bound
keeps every constructed size polynomially bounded in the encoded length of the pair `(x, (a, B))`
for all pairs, and hence polynomially bounded in `x.length` once composed with the SAT reduction.
-/

section Time

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open KeyTheorems.SuccinctThreeSATNEXPComplete.Internal (PolyNat)

section Bounded

variable {α : Type} [BitstringEncoding α]

private theorem polyNat_mul {f g : α → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    PolyNat fun a => f a * g a := by
  obtain ⟨hf, r, hr⟩ := hf
  obtain ⟨hg, s, hs⟩ := hg
  exact ⟨PolyRaw.natMul hf hg, r * s, fun a =>
    Polynomial.eval_mul (R := ℕ) ▸ Nat.mul_le_mul (hr a) (hs a)⟩

private theorem polyNat_of_le {f g : α → ℕ} (hf : PolyNat f) (hg : PolyRaw g)
    (h : ∀ a, g a ≤ f a) : PolyNat g :=
  ⟨hg, hf.bound.imp fun _ hr a => (h a).trans (hr a)⟩

end Bounded

variable (p : Polynomial ℕ)

-- The conditions on `(x, (a, B))`: the number of numbers is `3 m`, the target is at most the bound,
-- and the numbers add up to `m B`.
private def valid (z : List Bool × ThreePartitionInstance) : Bool :=
  decide (z.2.1.length % 3 = 0) && decide (z.2.2 < p.eval z.1.length + 1) &&
    decide (z.2.1.sum = z.2.1.length / 3 * z.2.2)

-- The 3-PARTITION instance if the conditions hold, and the empty one otherwise.
private def src (z : List Bool × ThreePartitionInstance) : ThreePartitionInstance :=
  if valid p z then z.2 else ([], 0)

private def sizes (z : List Bool × ThreePartitionInstance) : Geo :=
  geo ((src p z).1.length / 3) (src p z).2 (src p z).1

-- The caterpillar if the conditions hold and there are items, a fixed yes-instance if there are
-- none, and a fixed no-instance if the conditions fail.
private def red (z : List Bool × ThreePartitionInstance) : Bandwidth.BandwidthInstance :=
  if valid p z then (if z.2.1.length = 0 then (1, [], 1) else (sizes p z).inst) else (0, [], 0)

private theorem raw_valid : PolyRaw (valid p) := by
  have hlen : PolyRaw fun z : List Bool × ThreePartitionInstance => z.2.1.length := by fun_prop
  have hB : PolyRaw fun z : List Bool × ThreePartitionInstance => z.2.2 := by fun_prop
  have h₁ : PolyRaw fun z : List Bool × ThreePartitionInstance => z.2.1.length % 3 :=
    (hlen.pair (.const 3)).comp BinaryNatArith.natMod_raw
  have h₂ : PolyRaw fun z : List Bool × ThreePartitionInstance => p.eval z.1.length :=
    PolyRaw.polyEval p (by fun_prop)
  have h₃ : PolyRaw fun z : List Bool × ThreePartitionInstance => z.2.1.sum :=
    (PolyRaw.comp PolyRaw.snd PolyRaw.fst).comp PolyRaw.listSumNat
  exact ((h₁.decide_eq (.const 0)).and_comp (hB.decide_lt (h₂.natAdd (.const 1)))).and_comp
    (h₃.decide_eq ((hlen.natDiv (.const 3)).natMul hB))

private theorem raw_src : PolyRaw (src p) :=
  PolyRaw.ite (raw_valid p) PolyRaw.snd (PolyRaw.const _)

-- The sizes as functions of `z`: they are computed in polynomial time and polynomially bounded.
private theorem polyNat_sizes : PolyNat (fun z => (sizes p z).lam) ∧
    PolyNat (fun z => (sizes p z).wt) ∧ PolyNat (fun z => (sizes p z).W) ∧
    PolyNat (fun z => (sizes p z).K) ∧ PolyNat (fun z => (sizes p z).D) ∧
    PolyNat (fun z => (sizes p z).Y) ∧ PolyNat (fun z => (sizes p z).NB) ∧
    PolyNat fun z => (sizes p z).m * (src p z).2 + (src p z).2 + 1 := by
  have ha : PolyRaw fun z => (src p z).1 := (raw_src p).comp PolyRaw.fst
  have hm : PolyNat fun z => (sizes p z).m :=
    polyNat_of_le (.length ha) ((ha.comp PolyRaw.length).natDiv (.const 3)) fun z =>
      Nat.div_le_self _ _
  have hB : PolyNat fun z => (src p z).2 := by
    refine polyNat_of_le (PolyNat.eval p).fst ((raw_src p).comp PolyRaw.snd) fun z => ?_
    unfold src
    split
    · rename_i h
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact Nat.le_of_lt_succ h.1.2
    · exact Nat.zero_le _
  have hlam : PolyNat fun z => (sizes p z).lam := polyNat_mul (.const 5) hm
  have hm3 : PolyNat fun z => 3 * (sizes p z).m := polyNat_mul (.const 3) hm
  have hq : PolyNat fun z => (sizes p z).q := (polyNat_mul hm3 hlam).add (.const 2)
  have hwt : PolyNat fun z => (sizes p z).wt :=
    (polyNat_mul (.const 3) hlam).add (polyNat_mul (.const 5) hq)
  have hW : PolyNat fun z => (sizes p z).W := (polyNat_mul (.const 3) (hlam.add (.const 1))).add
    (polyNat_mul hwt ((polyNat_mul (.const 4) hB).add (.const 3)))
  have hD : PolyNat fun z => (sizes p z).D := (PolyNat.const 4).add (polyNat_mul (.const 5) hm)
  have hY : PolyNat fun z => (sizes p z).Y := hD.add (.const 8)
  exact ⟨hlam, hwt, hW, hW.add hq, hD, hY, hY.add (polyNat_mul hm3 (hlam.add (.const 1))),
    ((polyNat_mul hm hB).add hB).add (.const 1)⟩

-- Every item is at most `m B + B + 1`, since the numbers add up to `m B`.
private theorem item_le (z : List Bool × ThreePartitionInstance) (i : ℕ) :
    (sizes p z).A i ≤ (sizes p z).m * (src p z).2 + (src p z).2 + 1 := by
  have hs : (src p z).1.sum = (sizes p z).m * (src p z).2 := by
    change _ = (src p z).1.length / 3 * _
    unfold src
    split
    · rename_i h
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2
    · rfl
  have hi : (src p z).1.getD i 0 ≤ (src p z).1.sum := by
    rcases lt_or_ge i (src p z).1.length with h | h
    · rw [List.getD_eq_getElem _ _ h]
      exact List.le_sum_of_mem (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]
      exact Nat.zero_le _
  change (src p z).1.getD i 0 + (src p z).2 + 1 ≤ _
  omega

-- The number of hairs at a body vertex.
private theorem polyNat_nh :
    PolyNat fun q : (List Bool × ThreePartitionInstance) × ℕ => (sizes p q.1).nh q.2 := by
  obtain ⟨hlam, hwt, hW, hK, hD, hY, -, hA⟩ := polyNat_sizes p
  refine polyNat_of_le (((polyNat_mul (.const 2) hK).add (polyNat_mul hwt hA)).fst) ?_ fun q => ?_
  · have hb : PolyRaw fun q : (List Bool × ThreePartitionInstance) × ℕ => q.2 := PolyRaw.snd
    have le {f g : (List Bool × ThreePartitionInstance) × ℕ → ℕ} (hf : PolyRaw f)
        (hg : PolyRaw g) : PolyRaw fun q => decide (f q ≤ g q) :=
      (hf.pair hg).comp BinaryNatArith.natLe_raw
    have mod {f g : (List Bool × ThreePartitionInstance) × ℕ → ℕ} (hf : PolyRaw f)
        (hg : PolyRaw g) : PolyRaw fun q => f q % g q :=
      (hf.pair hg).comp BinaryNatArith.natMod_raw
    have hl1 := hlam.fst.raw.natAdd (.const (α := (List Bool × ThreePartitionInstance) × ℕ) 1)
    have hr := hb.natSub hY.fst.raw
    have h5 := mod hb (.const 5)
    have hitem : PolyRaw fun q : (List Bool × ThreePartitionInstance) × ℕ =>
        (sizes p q.1).A ((q.2 - (sizes p q.1).Y) / ((sizes p q.1).lam + 1)) :=
      ((PolyRaw.getD_comp ((raw_src p).comp PolyRaw.fst |> PolyRaw.comp PolyRaw.fst)
        (hr.natDiv hl1) 0).natAdd (PolyRaw.comp PolyRaw.fst ((raw_src p).comp PolyRaw.snd))).natAdd
          (.const 1)
    have hwall : PolyRaw fun q : (List Bool × ThreePartitionInstance) × ℕ =>
        decide (q.2 % 5 = 2 ∨ q.2 % 5 = 4) :=
      ((h5.decide_eq (.const 2)).or_comp (h5.decide_eq (.const 4))).congr fun _ =>
        (Bool.decide_or _ _).symm
    have key := (hb.decide_eq (.const 0)).ite_comp
      (((PolyRaw.const 2).natMul hK.fst.raw).natSub (.const 1))
      ((le hb hD.fst.raw).ite_comp
        (hwall.ite_comp ((PolyRaw.const 2).natMul hW.fst.raw) (.const 0))
        ((hb.decide_eq (hD.fst.raw.natAdd (.const 3))).ite_comp
          (((PolyRaw.const 2).natMul hK.fst.raw).natSub (.const 4))
          ((hb.decide_eq (hD.fst.raw.natAdd (.const 4))).ite_comp hK.fst.raw
            ((hb.decide_eq (hD.fst.raw.natAdd (.const 6))).ite_comp
              (hK.fst.raw.natSub (.const 2))
              (((le hY.fst.raw hb).decide_and ((mod hr hl1).decide_eq hlam.fst.raw)).ite_comp
                (hwt.fst.raw.natMul hitem) (.const 0))))))
    exact key.congr fun _ => rfl
  · have hWK : (sizes p q.1).K = (sizes p q.1).W + (sizes p q.1).q := rfl
    have hi := Nat.mul_le_mul_left (sizes p q.1).wt
      (item_le p q.1 ((q.2 - (sizes p q.1).Y) / ((sizes p q.1).lam + 1)))
    unfold Geo.nh
    split_ifs <;> omega

-- The length of the hairs at a body vertex.
private theorem polyNat_hl :
    PolyNat fun q : (List Bool × ThreePartitionInstance) × ℕ => (sizes p q.1).hl q.2 := by
  obtain ⟨-, -, -, -, hD, -⟩ := polyNat_sizes p
  refine polyNat_of_le (.const 3) ?_ fun q => ?_
  · exact ((PolyRaw.snd.decide_eq (hD.fst.raw.natAdd (.const 4))).ite_comp (.const 3)
      (.const 1)).congr fun _ => rfl
  · unfold Geo.hl
    split <;> omega

private theorem raw_verts : PolyRaw fun z => (sizes p z).verts := by
  obtain ⟨-, -, -, -, -, -, hNB, -⟩ := polyNat_sizes p
  -- the vertices of one hair
  have h₁ := (polyNat_hl p).fst (β := ℕ) |>.rangeMap
    (g := fun (s : ((List Bool × ThreePartitionInstance) × ℕ) × ℕ) k => ((s.1.2, s.2, k + 1) : Lbl))
    (by fun_prop)
  -- the vertices at one body position
  have h₂ := PolyRaw.cons (f := fun q : (List Bool × ThreePartitionInstance) × ℕ =>
    ((q.2, 0, 0) : Lbl)) (by fun_prop) (PolyRaw.listFlatMap (f := fun q j =>
      (List.range ((sizes p q.1).hl q.2)).map fun k => (q.2, j, k + 1)) (polyNat_nh p).range h₁)
  exact (PolyRaw.listFlatMap (f := fun z b => (b, 0, 0) ::
    (List.range ((sizes p z).nh b)).flatMap fun j =>
      (List.range ((sizes p z).hl b)).map fun k => (b, j, k + 1)) hNB.range h₂).congr fun _ => rfl

private theorem raw_cpar : PolyRaw Geo.cpar := by
  have hk : PolyRaw fun v : Lbl => v.2.2 := PolyRaw.snd_snd
  have key : PolyRaw fun v : Lbl => if 1 < v.2.2 then (v.1, v.2.1, v.2.2 - 1)
      else if v.2.2 = 1 then (v.1, 0, 0) else (v.1 - 1, 0, 0) :=
    ((PolyRaw.const 1).decide_lt hk).ite_comp (by fun_prop)
      ((hk.decide_eq (.const 1)).ite_comp (by fun_prop) (by fun_prop))
  refine key.congr fun ⟨b, j, k⟩ => ?_
  rcases k with _ | _ | k
  · cases b <;> simp [Geo.cpar]
  · simp [Geo.cpar]
  · simp [Geo.cpar]

private theorem raw_parentEdges {V : List Bool × ThreePartitionInstance → List Lbl}
    (hV : PolyRaw V) {par : Lbl → Lbl} (hpar : PolyRaw par) (r : Lbl) :
    PolyRaw fun z => parentEdges r par (V z) := by
  have hV₁ : PolyRaw fun q : (List Bool × ThreePartitionInstance) × Lbl => V q.1 :=
    PolyRaw.fst.comp hV
  have hw : PolyRaw fun q : (List Bool × ThreePartitionInstance) × Lbl => q.2 := PolyRaw.snd
  exact PolyRaw.listMap (f := fun z v => ((V z).idxOf (par v), (V z).idxOf v))
    (PolyRaw.filter_comp (p := fun _ v => decide (v ≠ r)) hV
      ((hw.decide_eq (.const r)).not_comp.congr fun _ => (decide_not).symm))
    (((hw.comp hpar).idxOf_comp hV₁).pair (hw.idxOf_comp hV₁))

private theorem raw_red : PolyRaw (red p) := by
  obtain ⟨-, -, -, hK, -⟩ := polyNat_sizes p
  have hlen : PolyRaw fun z : List Bool × ThreePartitionInstance => z.2.1.length := by fun_prop
  have hinst : PolyRaw fun z => (sizes p z).inst :=
    ((raw_verts p).comp PolyRaw.length).pair
      ((raw_parentEdges (raw_verts p) raw_cpar (0, 0, 0)).pair hK.raw)
  exact PolyRaw.ite (raw_valid p) ((hlen.decide_eq (.const 0)).ite_comp (.const _) hinst)
    (.const _)

-- The reduction preserves the answer if the target is at most the bound.
private theorem red_iff (x : List Bool) (i : ThreePartitionInstance)
    (hB : i.2 ≤ p.eval x.length) :
    (ThreePartition.WellFormed i ∧ ThreePartitionFeasible i) ↔
      WellFormed (red p (x, i)) ∧ Bandwidth.BandwidthFeasible (red p (x, i)) := by
  obtain ⟨a, B⟩ := i
  have hv : valid p (x, (a, B)) = true ↔ a.length % 3 = 0 ∧ a.sum = a.length / 3 * B := by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Nat.lt_succ_of_le hB⟩, h.2⟩⟩
  unfold red
  by_cases h : valid p (x, (a, B)) = true
  · obtain ⟨h3, hs⟩ := hv.1 h
    rw [ite_eq_left h]
    dsimp only
    by_cases h0 : a.length = 0
    · rw [ite_eq_left h0]
      refine iff_of_true ⟨h3, [], h0.symm, fun j hj => ?_, fun t ht => ?_⟩ ⟨⟨⟨List.nodup_nil,
        fun e he => absurd he List.not_mem_nil⟩, ⟨SimpleGraph.IsTree.of_subsingleton, [0], by simp,
        by simp, fun v hv => absurd (List.mem_singleton.2 (Subsingleton.elim v 0)) hv⟩,
        Nat.one_pos, le_rfl⟩, [0], by decide, fun e he => absurd he List.not_mem_nil⟩
      · dsimp only at hj
        omega
      · dsimp only at ht
        omega
    · rw [ite_eq_right h0]
      have hm : 1 ≤ a.length / 3 := by omega
      have hG : sizes p (x, (a, B)) = geo (a.length / 3) B a := by
        unfold sizes src
        rw [ite_eq_left h]
      rw [hG, threePartition_iff_feasible hm (by omega) hs]
      exact and_congr_left fun _ => iff_of_true h3 (Geo.wellFormed_inst (geo_ok hm))
  · rw [ite_eq_right h]
    refine iff_of_false (fun hf => h (hv.2 ⟨hf.1, sum_of_threePartition hf.2⟩)) fun hf => ?_
    exact absurd hf.1.2.2.1 (by decide)

end Time

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- **SAT reduces to BANDWIDTH for caterpillars with hairs of length at most 3.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Monien (1986); Garey and Johnson (1979), [GT40] (parent
problem). -/
public theorem satDec_polyManyOneRed_bandwidthCaterpillarsHairLengthThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bandwidthCaterpillarsHairLengthThreeDec := by
  obtain ⟨f, hf, hfe, p, hp⟩ := ThreePartition.satDec_polyManyOneRed_threePartition_bounded
  -- the decoded 3-PARTITION instance, as a list with at most one entry
  have hc : PolyCanonical ThreePartitionInstance :=
    polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat
  have hd : PolyDecodable ThreePartitionInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat
  have hj : PolyRaw fun x => (bitDecode (α := ThreePartitionInstance) (f x)).elim [] fun i => [i] :=
    PolyRaw.of_bits (hf.comp (PolyRaw.decodeElim hc hd (PolyRaw.singleton PolyRaw.id) []))
  have hg := (PolyRaw.listMap (f := fun x i => red p (x, i)) hj (raw_red p)).headD_comp (0, [], 0)
  refine ⟨_, hg.isPolyTime.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [hfe x]
  unfold threePartitionDec bandwidthCaterpillarsHairLengthThreeDec
  simp only [Function.comp_apply, bitDecode_bitEncode]
  classical
  cases h : bitDecode (α := ThreePartitionInstance) (f x) with
  | none =>
    change false = decide (WellFormed (0, [], 0) ∧ _)
    exact (decide_eq_false fun hh => absurd hh.1.2.2.1 (by decide)).symm
  | some i =>
    change _ = decide (WellFormed (red p (x, i)) ∧ Bandwidth.BandwidthFeasible (red p (x, i)))
    exact decide_eq_decide.2 (red_iff p x i (hp x i h).2)

end MetaMathlibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree
