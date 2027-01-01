/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.Enum

/-!
# CONNECTED DOMINATING SET belongs to NP

For an instance `(n, E, K)` the verifier tests `WellFormed` directly on the edge list. It then
checks two lists:

* A nonempty list of at most `K` member entries `(m, d, p)` with `m < n`. At depth zero, `m` must
  be the first entry's vertex, the root. Otherwise `p` must index an entry of smaller depth whose
  vertex is adjacent to `m`.
* A list of `n` indices into the member entries. The index at position `v` must name `v` itself
  or a neighbor of `v`. The verifier uses `zipIdx` to visit all vertices without a separate list
  of vertex labels.

If both checks pass on a well-formed instance, the members dominate the graph and each member
reaches the root inside the set of members (`check_sound`). For a feasible instance,
`le_of_feasible` gives `n ≤ 2 |E| + 1`. The witness constructed by `check_complete` has at most
`n` entries in each list and all its numbers are below `n`, giving a quadratic bound in the
encoded instance length. With `polyVerify`, the shared theorem `mem_NP_of_polyRaw` then yields
`connectedDominatingSet_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### The check on decoded instances -/

/-- The list of dominator indices and the list of member entries `(vertex, depth, parent index)`. -/
private abbrev Witness := List ℕ × List (ℕ × ℕ × ℕ)

/-- Some edge of `E` joins `a` and `b`. -/
private def joins (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  decide ((a, b) ∈ E) || decide ((b, a) ∈ E)

/-- A member entry `(m, d, p)` of `ms` when the root is `r`: depth `0` only at `r`; otherwise `p`
indexes a member entry of smaller depth whose vertex an edge joins to `m`. -/
private def memberOk (E : List (ℕ × ℕ)) (ms : List (ℕ × ℕ × ℕ)) (r : ℕ) (e : ℕ × ℕ × ℕ) :
    Bool :=
  if e.2.1 = 0 then decide (e.1 = r) else
    decide (e.2.2 < ms.length) && decide ((ms.getD e.2.2 (0, 0, 0)).2.1 < e.2.1) &&
      joins E (ms.getD e.2.2 (0, 0, 0)).1 e.1

/-- The member entry at index `j` names `v` or a vertex that an edge joins to `v`. -/
private def dominated (E : List (ℕ × ℕ)) (ms : List (ℕ × ℕ × ℕ)) (v j : ℕ) : Bool :=
  decide (j < ms.length) &&
    (decide ((ms.getD j (0, 0, 0)).1 = v) || joins E (ms.getD j (0, 0, 0)).1 v)

/-- Check the member entries and the dominator index at each vertex of the decoded instance. -/
private def check (i : ConnectedDominatingSetInstance) (c : Witness) : Bool :=
  decide (0 < c.2.length) && !decide (i.2.2 < c.2.length) &&
    c.2.all (fun e => decide (e.1 < i.1)) &&
    c.2.all (memberOk i.2.1 c.2 (c.2.headD (0, 0, 0)).1) &&
    decide (c.1.length = i.1) && c.1.zipIdx.all (fun q => dominated i.2.1 c.2 q.2 q.1)

/-! ### The check on decoded instances is sound -/

private theorem joins_iff {E : List (ℕ × ℕ)} {a b : ℕ} :
    joins E a b = true ↔ (a, b) ∈ E ∨ (b, a) ∈ E := by
  simp [joins]

private theorem adj_of_joins {i : ConnectedDominatingSetInstance} (hw : WellFormed i)
    {u v : Fin i.1} (h : joins i.2.1 u v = true) : (Graph i).Adj u v := by
  refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun huv => ?_, joins_iff.mp h⟩
  rcases joins_iff.mp h with he | he
  · exact (hw.2 _ he).2.2.1 (congrArg Fin.val huv)
  · exact (hw.2 _ he).2.2.1 (congrArg Fin.val huv.symm)

private theorem joins_of_adj {i : ConnectedDominatingSetInstance} {u v : Fin i.1}
    (h : (Graph i).Adj u v) : joins i.2.1 u v = true :=
  joins_iff.mpr ((SimpleGraph.fromRel_adj _ _ _).mp h).2

/-- **Soundness.** For a well-formed instance, a passing certificate gives a dominating set of at
most `K` vertices whose induced subgraph is connected. -/
private theorem check_sound {i : ConnectedDominatingSetInstance} {c : Witness}
    (hw : WellFormed i) (h : check i c = true) : ConnectedDominatingSetFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨js, ms⟩ := c
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.forall_mem_zipIdx'] at h
  obtain ⟨⟨⟨⟨⟨hpos, hK⟩, hlt⟩, hmem⟩, hlen⟩, hdom⟩ := h
  -- The set of vertices of the member entries.
  let S : Finset (Fin n) := Finset.univ.filter fun v => ∃ e ∈ ms, e.1 = v.val
  have hS : ∀ e (he : e ∈ ms), (⟨e.1, by simpa using hlt e he⟩ : Fin n) ∈ S := fun e he => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨e, he, rfl⟩
  have hcard : S.card ≤ ms.length := by
    calc S.card ≤ (ms.map Prod.fst).toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun v => v.val) (fun v hv => ?_)
            (fun a _ b _ hab => Fin.ext hab)
          have hv' : ∃ e ∈ ms, e.1 = v.val := by simpa [S] using hv
          obtain ⟨e, he, hev⟩ := hv'
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
          exact ⟨e, he, hev⟩
      _ ≤ (ms.map Prod.fst).length := List.toFinset_card_le _
      _ = ms.length := List.length_map _
  have hpar : ∀ e ∈ ms, e.2.1 ≠ 0 → ∃ e' ∈ ms, e'.2.1 < e.2.1 ∧ joins E e'.1 e.1 = true := by
    intro e he h0
    have hm := hmem e he
    simp only [memberOk, h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨hp, hd⟩, hj⟩ := hm
    rw [List.getD_eq_getElem _ _ hp] at hd hj
    exact ⟨_, List.getElem_mem hp, hd, hj⟩
  have hroot : ∀ e ∈ ms, e.2.1 = 0 → e.1 = (ms.headD (0, 0, 0)).1 := by
    intro e he h0
    have hm := hmem e he
    simpa [memberOk, h0] using hm
  refine ⟨S, hcard.trans (Nat.le_of_not_lt hK), fun v => ?_, ?_⟩
  · -- Every vertex is dominated.
    have hd := hdom v.val (by rw [hlen]; exact v.isLt)
    simp only [dominated, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
    obtain ⟨hj, hd⟩ := hd
    rw [List.getD_eq_getElem _ _ hj] at hd
    have hu := hS _ (List.getElem_mem hj)
    rcases hd with hd | hd
    · left
      convert hu using 1
      exact Fin.ext hd.symm
    · right
      exact ⟨_, hu, adj_of_joins hw hd⟩
  · -- The subgraph induced by `S` is connected.
    obtain ⟨e₀, ms', hms⟩ : ∃ e₀ ms', ms = e₀ :: ms' := List.exists_cons_of_length_pos hpos
    have he₀ : e₀ ∈ ms := hms ▸ List.mem_cons_self
    have hhead : (ms.headD (0, 0, 0)).1 = e₀.1 := by rw [hms]; rfl
    let root : ↥(↑S : Set (Fin n)) := ⟨⟨e₀.1, by simpa using hlt e₀ he₀⟩, hS e₀ he₀⟩
    have reach : ∀ d, ∀ e (he : e ∈ ms), e.2.1 = d →
        ((Graph (n, E, K)).induce (↑S : Set (Fin n))).Reachable root
          ⟨⟨e.1, by simpa using hlt e he⟩, hS e he⟩ := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro e he hd
        by_cases h0 : e.2.1 = 0
        · have he1 : e.1 = e₀.1 := (hroot e he h0).trans hhead
          have : (⟨⟨e.1, by simpa using hlt e he⟩, hS e he⟩ : ↥(↑S : Set (Fin n))) = root :=
            Subtype.ext (Fin.ext he1)
          rw [this]
        · obtain ⟨e', he', hd', hj⟩ := hpar e he h0
          refine (ih _ (hd ▸ hd') e' he' rfl).trans (SimpleGraph.Adj.reachable ?_)
          exact adj_of_joins hw hj
    have hall : ∀ x : ↥(↑S : Set (Fin n)),
        ((Graph (n, E, K)).induce (↑S : Set (Fin n))).Reachable root x := by
      rintro ⟨x, hx⟩
      have hx' : ∃ e ∈ ms, e.1 = x.val := by
        simpa [S] using hx
      obtain ⟨e, he, hex⟩ := hx'
      have : (⟨x, hx⟩ : ↥(↑S : Set (Fin n))) = ⟨⟨e.1, by simpa using hlt e he⟩, hS e he⟩ :=
        Subtype.ext (Fin.ext hex.symm)
      rw [this]
      exact reach _ e he rfl
    have : Nonempty ↥(↑S : Set (Fin n)) := ⟨root⟩
    exact (SimpleGraph.connected_iff _).mpr
      ⟨fun x y => (hall x).symm.trans (hall y), inferInstance⟩

/-! ### The check on decoded instances is complete -/

/-- **Completeness.** For a feasible instance on `n` vertices, some witness passes `check` with
`n` dominator indices, at most `n` member entries and all numbers below `n`. -/
private theorem check_complete {i : ConnectedDominatingSetInstance}
    (hf : ConnectedDominatingSetFeasible i) :
    ∃ c : Witness, check i c = true ∧ c.1.length = i.1 ∧ c.2.length ≤ i.1 ∧
      (∀ j ∈ c.1, j < i.1) ∧ ∀ e ∈ c.2, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.2.2 < i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨S, hcard, hdom, hconn⟩ := hf
  -- The vertices of `S` in some order, starting with the root `r`.
  obtain ⟨x₀⟩ := hconn.nonempty
  have hSne : S.toList ≠ [] := by
    intro h
    rw [Finset.toList_eq_nil] at h
    have hx₀ := x₀.2
    simp [h] at hx₀
  obtain ⟨r, rest, hrl⟩ := List.exists_cons_of_ne_nil hSne
  have hrS : r ∈ S := Finset.mem_toList.mp (hrl ▸ List.mem_cons_self)
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have : Nonempty (Fin n) := ⟨r⟩
  have hSn : S.card ≤ n := by simpa using S.card_le_univ
  let root : ↥(↑S : Set (Fin n)) := ⟨r, hrS⟩
  -- Depths are distances from the root inside `S`; parents are closer to the root.
  let depth : Fin n → ℕ := fun v =>
    if hv : v ∈ S then ((Graph (n, E, K)).induce (↑S : Set (Fin n))).dist root ⟨v, hv⟩ else 0
  have hdepth : ∀ v (hv : v ∈ S),
      depth v = ((Graph (n, E, K)).induce (↑S : Set (Fin n))).dist root ⟨v, hv⟩ :=
    fun v hv => by simp only [depth, hv, dite_true]
  have hdepth0 : ∀ v (hv : v ∈ S), depth v = 0 → v = r := by
    intro v hv h0
    rw [hdepth v hv, hconn.dist_eq_zero_iff] at h0
    exact (congrArg Subtype.val h0).symm
  have hdepth_lt : ∀ v, depth v < n := by
    intro v
    by_cases hv : v ∈ S
    · rw [hdepth v hv]
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist root ⟨v, hv⟩
      have h₁ := (p.isPath_of_length_eq_dist hp).length_lt_natCard
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at h₁
      omega
    · simp only [depth, hv, dite_false]
      exact hn
  have hpar : ∀ v, ∃ t, t ∈ S ∧
      (v ∈ S → v ≠ r → (Graph (n, E, K)).Adj t v ∧ depth t < depth v) := by
    intro v
    by_cases hc : v ∈ S ∧ v ≠ r
    · obtain ⟨t, ht, hd⟩ := SimpleGraph.exists_parent hconn (s := root) (v := ⟨v, hc.1⟩)
        (fun h => hc.2 (congrArg Subtype.val h))
      refine ⟨t.1, t.2, fun _ _ => ⟨(SimpleGraph.induce_adj.mp ht).symm, ?_⟩⟩
      rw [hdepth _ t.2, hdepth _ hc.1]
      exact Nat.lt_of_succ_le hd.le
    · exact ⟨r, hrS, fun hv hvr => absurd ⟨hv, hvr⟩ hc⟩
  choose pa hpaS hpaOk using hpar
  have hdomEx : ∀ v : Fin n, ∃ u, u ∈ S ∧ (u = v ∨ (Graph (n, E, K)).Adj u v) := by
    intro v
    rcases hdom v with hv | ⟨u, hu, huv⟩
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr huv⟩
  choose dm hdmS hdmOk using hdomEx
  -- The certificate.
  set sl := S.toList with hsl
  have hmem : ∀ v, v ∈ sl ↔ v ∈ S := fun v => Finset.mem_toList
  have hlen : sl.length = S.card := Finset.length_toList S
  let ms : List (ℕ × ℕ × ℕ) := sl.map fun v => (v.val, depth v, sl.idxOf (pa v))
  let jf : ℕ → ℕ := fun v => if hv : v < n then sl.idxOf (dm ⟨v, hv⟩) else 0
  have hms : ms.length = S.card := by simp [ms, hlen]
  have hidx : ∀ v ∈ S, sl.idxOf v < ms.length := fun v hv => by
    rw [hms, ← hlen]
    exact List.idxOf_lt_length_of_mem ((hmem v).mpr hv)
  have hget : ∀ v ∈ S, ms.getD (sl.idxOf v) (0, 0, 0) = (v.val, depth v, sl.idxOf (pa v)) :=
    fun v hv => by
      rw [List.getD_eq_getElem _ _ (hidx v hv)]
      simp only [ms, List.getElem_map, List.getElem_idxOf]
  have hhead : (ms.headD (0, 0, 0)).1 = r.val := by simp [ms, hrl]
  refine ⟨((List.range n).map jf, ms), ?_, by simp, hms ▸ hSn, fun j hj => ?_, fun e he => ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, List.all_eq_true, List.forall_mem_zipIdx', not_lt]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, by simp⟩, ?_⟩
    · rw [hms]
      exact Finset.card_pos.mpr ⟨r, hrS⟩
    · rw [hms]
      exact hcard
    · intro e he
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp he
      exact v.isLt
    · intro e he
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
      have hvS := (hmem v).mp hv
      rw [hhead]
      simp only [memberOk]
      split_ifs with h0
      · exact decide_eq_true (congrArg Fin.val (hdepth0 v hvS h0))
      · have hvr : v ≠ r := fun h => h0 (by
          have hroot : (⟨v, hvS⟩ : ↥(↑S : Set (Fin n))) = root := Subtype.ext h
          rw [hdepth v hvS, hroot]
          exact SimpleGraph.dist_self)
        obtain ⟨hadj, hlt⟩ := hpaOk v hvS hvr
        rw [hget _ (hpaS v)]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hidx _ (hpaS v), hlt⟩, joins_of_adj hadj⟩
    · intro k hk
      have hk' : k < n := by simpa using hk
      simp only [List.getElem_map, List.getElem_range, jf, hk', dite_true]
      have hdS := hdmS ⟨k, hk'⟩
      simp only [dominated, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨hidx _ hdS, ?_⟩
      rw [hget _ hdS]
      rcases hdmOk ⟨k, hk'⟩ with h | h
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (joins_of_adj h)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
    simp only [jf, List.mem_range.mp hv, dite_true]
    have := hidx _ (hdmS ⟨v, List.mem_range.mp hv⟩)
    omega
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp he
    refine ⟨v.isLt, hdepth_lt v, ?_⟩
    change sl.idxOf (pa v) < n
    have := hidx _ (hpaS v)
    omega

/-- For a feasible instance `(n, E, K)`, the vertex count satisfies `n ≤ 2 |E| + 1`. -/
private theorem le_of_feasible {i : ConnectedDominatingSetInstance}
    (hf : ConnectedDominatingSetFeasible i) : i.1 ≤ 2 * i.2.1.length + 1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨S, -, hdom, hconn⟩ := hf
  by_cases hn : n ≤ 1
  · exact hn.trans (by omega)
  have hon : ∀ a b : ℕ, (a, b) ∈ E →
      a ∈ E.map Prod.fst ++ E.map Prod.snd ∧ b ∈ E.map Prod.fst ++ E.map Prod.snd := by
    intro a b hab
    exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_, hab, rfl⟩),
      List.mem_append_right _ (List.mem_map.mpr ⟨_, hab, rfl⟩)⟩
  have hcover : ∀ v : Fin n, v.val ∈ E.map Prod.fst ++ E.map Prod.snd := by
    intro v
    by_contra hv
    have hiso : ∀ u, ¬ (Graph (n, E, K)).Adj u v ∧ ¬ (Graph (n, E, K)).Adj v u := by
      intro u
      constructor
      · intro h
        rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with he | he
        · exact hv (hon _ _ he).2
        · exact hv (hon _ _ he).1
      · intro h
        rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with he | he
        · exact hv (hon _ _ he).1
        · exact hv (hon _ _ he).2
    have hvS : v ∈ S := by
      rcases hdom v with h | ⟨u, -, hu⟩
      · exact h
      · exact absurd hu (hiso u).1
    obtain ⟨w, hwv⟩ : ∃ w : Fin n, w ≠ v := by
      by_cases h0 : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
    obtain ⟨x, hxS, hxv⟩ : ∃ x ∈ S, x ≠ v := by
      rcases hdom w with h | ⟨u, hu, huw⟩
      · exact ⟨w, h, hwv⟩
      · exact ⟨u, hu, fun h => (hiso w).2 (h ▸ huw)⟩
    obtain ⟨t, ht, -⟩ := SimpleGraph.exists_parent hconn (s := ⟨x, hxS⟩) (v := ⟨v, hvS⟩)
      (fun h => hxv (congrArg Subtype.val h).symm)
    exact (hiso t.1).2 (SimpleGraph.induce_adj.mp ht)
  have hsub : Finset.range n ⊆ (E.map Prod.fst ++ E.map Prod.snd).toFinset := by
    intro v hv
    rw [List.mem_toFinset]
    exact hcover ⟨v, Finset.mem_range.mp hv⟩
  have h₁ := Finset.card_le_card hsub
  have h₂ := List.toFinset_card_le (E.map Prod.fst ++ E.map Prod.snd)
  simp only [Finset.card_range, List.length_append, List.length_map] at h₁ h₂
  change n ≤ 2 * E.length + 1
  omega

/-! ### Membership in NP -/

open Classical in
/-- Testing well-formedness and the certificate on a decoded instance and witness is raw
polynomial-time. -/
private theorem polyVerify : PolyRaw (fun q : ConnectedDominatingSetInstance × Witness =>
    decide (WellFormed q.1) && check q.1 q.2) := by
  apply PolyRaw.and_comp
  · simp only [WellFormed, ← List.dedup_eq_self, Bool.decide_and, List.decide_forall_mem,
      ne_eq, decide_not]
    fun_prop
  · unfold check memberOk dominated joins
    fun_prop

/-- **CONNECTED DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem connectedDominatingSet_mem_NP :
    connectedDominatingSetDec ∈ Cslib.Complexity.NP := by
  classical
  have pairC := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have pairD := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyCanonical ConnectedDominatingSetInstance := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list pairC) polyCanonical_nat)
  have di : PolyDecodable ConnectedDominatingSetInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list pairD) polyDecodable_nat)
  have hw : PolyCanonical Witness := polyCanonical_prod (polyCanonical_list polyCanonical_nat)
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat pairC))
  have dw : PolyDecodable Witness := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat pairD))
  refine mem_NP_of_polyRaw hi di hw dw
    (P := fun i => WellFormed i ∧ ConnectedDominatingSetFeasible i)
    (fun x => ?_) polyVerify (fun i c h => ?_) (Polynomial.C 14 * (Polynomial.X + 1) ^ 2) ?_
  · cases hx : bitDecode (α := ConnectedDominatingSetInstance) x <;>
      simp [connectedDominatingSetDec, hx]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, check_sound h.1 h.2⟩
  · rintro i ⟨hwf, hf⟩
    obtain ⟨c, hcheck, hjs, hms, hjb, hmsb⟩ := check_complete hf
    refine ⟨c, by simp [hwf, hcheck], ?_⟩
    have hn : i.1 ≤ (bitEncode i).length := by
      have hnE := le_of_feasible hf
      have hE := PolyRaw.length_le_encode_list i.2.1
      simp only [length_bitEncode_prod]
      omega
    have hj := bounded_nat_list_encode_length_le c.1 i.1 hjs.le hjb
    -- In each triple, the first two numbers are delimited and the third is not.
    have hm : (bitEncode c.2).length ≤ i.1 * (2 * (5 * i.1 + 2) + 1) := by
      refine (length_bitEncode_list_le (m := 5 * i.1 + 2) ?_).trans (Nat.mul_le_mul_right _ hms)
      intro e he
      obtain ⟨hv, hd, hp⟩ := hmsb e he
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      have sv := size_le_self e.1
      have sd := size_le_self e.2.1
      have sp := size_le_self e.2.2
      omega
    rw [length_bitEncode_prod c]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    nlinarith [Nat.pow_le_pow_left hn 2]

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet
