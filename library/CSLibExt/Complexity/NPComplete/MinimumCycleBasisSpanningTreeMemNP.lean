/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTreeDefs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# MINIMUM CYCLE BASIS SPANNING TREE belongs to NP

Check the edge list `E` by asking for an `n`-coloring and the proposed tree list `T` by asking
for a spanning tree of `T` with at least zero leaves. Since `T` must itself have exactly `n - 1`
edges, that spanning tree can only be `T`. Both subcertificates are checked against their own
polynomial bounds, even when the outer verifier is given an arbitrarily long certificate.

For each non-tree edge with endpoints `u < v`, the certificate lists records `(u,v,x,d)` on a
walk from `u` to `v`. A record at `x ≠ v` needs a record with the same tag `(u,v)` at a tree
neighbour of `x` and with smaller rank. Thus the tag needs at least `dist u v + 1` records.
Conversely a shortest path uses just this many, counting both endpoints. The verifier need only
compare the number of records to the binary bound, not compute distances or enumerate vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open ShortestTotalPathLengthSpanningTree (ShortestTotalPathLengthSpanningTreeInstance Graph
  WellFormed)
open MaximumLeafSpanningTree (VRec MaximumLeafSpanningTreeFeasible maximumLeafSpanningTreeDec)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Instance := ShortestTotalPathLengthSpanningTreeInstance

/-! ### Passing between edge lists and trees -/

private theorem tree_iff {n : ℕ} {T : Edges} (hw : GraphColoring.WellFormed (n, T, n)) :
    (edgeGraph n T).IsTree ↔ (edgeGraph n T).Connected ∧ T.length + 1 = n := by
  classical
  have ends (a : ℕ × ℕ) (ha : a ∈ T.toFinset) := hw.2 a (List.mem_toFinset.mp ha)
  have hcard : T.toFinset.card = (edgeGraph n T).edgeFinset.card := by
    refine Finset.card_bij (fun a ha => s(⟨a.1, (ends a ha).1⟩, ⟨a.2, (ends a ha).2.1⟩))
      (fun a ha => ?_) (fun a ha b hb h => ?_) ?_
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => (ends a ha).2.2.1 (congrArg Fin.val h), Or.inl (List.mem_toFinset.mp ha)⟩
    · simp only [Sym2.eq_iff, Fin.mk.injEq] at h
      rcases h with h | ⟨h₁, h₂⟩
      · exact Prod.ext h.1 h.2
      · exact ((ends a ha).2.2.2 (by rw [h₂, h₁]; exact List.mem_toFinset.mp hb)).elim
    · intro e
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj]
        rintro ⟨-, h | h⟩
        · exact ⟨_, List.mem_toFinset.mpr h, rfl⟩
        · exact ⟨_, List.mem_toFinset.mpr h, Sym2.eq_swap⟩
  rw [SimpleGraph.edgeFinset_card, List.toFinset_card_of_nodup hw.1] at hcard
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, hcard]

private theorem tree_list {n : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, n))
    {G : SimpleGraph (Fin n)} (hle : G ≤ edgeGraph n E) (ht : G.IsTree) :
    ∃ T : Edges, T.Sublist E ∧ edgeGraph n T = G ∧ MaximumLeafSpanningTree.WellFormed (n, T, 0) ∧
      MaximumLeafSpanningTreeFeasible (n, T, 0) ∧ T.length + 1 = n := by
  classical
  let T := E.filter fun e => decide (∃ a b : Fin n, a.val = e.1 ∧ b.val = e.2 ∧ G.Adj a b)
  have hsub : T.Sublist E := List.filter_sublist
  have heq : edgeGraph n T = G := by
    ext u v
    have hm (a b : Fin n) : (a.val, b.val) ∈ T ↔ (a.val, b.val) ∈ E ∧ G.Adj a b := by
      simp only [T, List.mem_filter, decide_eq_true_eq, ← Fin.ext_iff]
      simp
    rw [edgeGraph, SimpleGraph.fromRel_adj, hm, hm, SimpleGraph.adj_comm (u := v) (v := u)]
    constructor
    · rintro ⟨-, h | h⟩ <;> exact h.2
    · intro h
      obtain ⟨hne, h'⟩ := (SimpleGraph.fromRel_adj _ _ _).mp (hle h)
      exact ⟨hne, h'.imp (fun he => ⟨he, h⟩) (fun he => ⟨he, h⟩)⟩
  have hwT : GraphColoring.WellFormed (n, T, n) := by
    refine ⟨hw.1.sublist hsub, fun e h => ?_⟩
    obtain ⟨ha, hb, hne, hr⟩ := hw.2 e (hsub.subset h)
    exact ⟨ha, hb, hne, fun h' => hr (hsub.subset h')⟩
  obtain ⟨hc, hl⟩ := (tree_iff hwT).mp (by rwa [heq])
  exact ⟨T, hsub, heq, ⟨Fin.pos_iff_nonempty.mpr hc.nonempty, hwT⟩,
    ⟨T, List.Sublist.refl _, hwT.1, by change T.length = n - 1; omega, hc, ∅,
      Nat.zero_le _, by simp⟩, hl⟩

/-! ### Counting records by their tags -/

private def Linked (T : Edges) (x y : ℕ) : Prop := (x, y) ∈ T ∨ (y, x) ∈ T

private def Steps (T : Edges) (R : Finset VRec) : Prop :=
  ∀ r ∈ R, r.2.2.1 = r.2.1 ∨ ∃ s ∈ R, s.1 = r.1 ∧ s.2.1 = r.2.1 ∧ s.2.2.2 < r.2.2.2 ∧
    Linked T r.2.2.1 s.2.2.1

private def Covers (E T : Edges) (R : Finset VRec) : Prop :=
  ∀ e ∈ E, Linked T e.1 e.2 ∨ ∃ r ∈ R, r.1 < r.2.1 ∧ r.2.2.1 = r.1 ∧
    ((r.1, r.2.1) = e ∨ (r.2.1, r.1) = e)

private theorem tag_bound {n : ℕ} {T : Edges} (hw : GraphColoring.WellFormed (n, T, n))
    {R : Finset VRec} (hs : Steps T R) (u v : Fin n) {d : ℕ}
    (hr : (u.val, v.val, u.val, d) ∈ R) :
    (edgeGraph n T).dist u v + 1 ≤ ((R.filter fun r => r.1 = u.val).filter
      fun r => r.2.1 = v.val).card := by
  let F := (R.filter fun r => r.1 = u.val).filter fun r => r.2.1 = v.val
  let S (k : ℕ) := F.filter fun r => r.2.2.2 ≤ k
  have aux (k : ℕ) (x : Fin n) (hx : (u.val, v.val, x.val, k) ∈ R) :
      (edgeGraph n T).dist x v + 1 ≤ (S k).card := by
    induction k using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      have hmem : (u.val, v.val, x.val, k) ∈ S k := by simp [S, F, hx]
      rcases hs _ hx with h | ⟨⟨a, b, y, j⟩, hy, ha, hb, hj, he⟩
      · rw [show x = v from Fin.ext h, SimpleGraph.dist_self]
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      · change a = u.val at ha
        change b = v.val at hb
        change j < k at hj
        subst a b
        have hny : y < n ∧ x.val ≠ y := by
          rcases he with he | he
          · exact ⟨(hw.2 _ he).2.1, (hw.2 _ he).2.2.1⟩
          · exact ⟨(hw.2 _ he).1, Ne.symm (hw.2 _ he).2.2.1⟩
        let z : Fin n := ⟨y, hny.1⟩
        have hadj : (edgeGraph n T).Adj x z :=
          (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => hny.2 (congrArg Fin.val h), he⟩
        have hlt : (S j).card < (S k).card := by
          apply Finset.card_lt_card
          refine ⟨fun r hr => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1,
            le_trans (Finset.mem_filter.mp hr).2 hj.le⟩, fun h => ?_⟩
          exact hj.not_ge (Finset.mem_filter.mp (h hmem)).2
        have hdist := hadj.reachable.dist_triangle_left v
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hdist
        have := ih j hj z hy
        omega
  exact (aux d u hr).trans (Finset.card_filter_le _ _)

private theorem count_tags {n : ℕ} (S : Finset VRec) (t : Finset (Fin n)) (key : VRec → ℕ) :
    ∑ u ∈ t, (S.filter fun r => key r = u.val).card ≤ S.card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter S (t.image Fin.val) key
  rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h)] at h
  exact h.le.trans (Finset.card_filter_le _ _)

private theorem records_sound {n : ℕ} {E T : Edges} (hw : GraphColoring.WellFormed (n, T, n))
    {R : Finset VRec} (hc : Covers E T R) (hs : Steps T R) :
    fundamentalCycleLength (edgeGraph n E) (edgeGraph n T) ≤ R.card := by
  classical
  refine le_trans ?_ (count_tags R (Finset.univ : Finset (Fin n)) Prod.fst)
  refine Finset.sum_le_sum fun u _ => le_trans ?_ (count_tags _
    (Finset.univ.filter fun v => u < v ∧ (edgeGraph n E).Adj u v ∧ ¬ (edgeGraph n T).Adj u v)
    (fun r => r.2.1))
  refine Finset.sum_le_sum fun v hv => ?_
  obtain ⟨-, huv, he, ht⟩ := Finset.mem_filter.mp hv
  have hn : ¬ Linked T u.val v.val := fun h => ht ((SimpleGraph.fromRel_adj _ _ _).mpr
    ⟨huv.ne, h⟩)
  have h : ∃ r ∈ R, r.1 < r.2.1 ∧ r.2.2.1 = r.1 ∧
      ((r.1, r.2.1) = (u.val, v.val) ∨ (r.2.1, r.1) = (u.val, v.val)) := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp he).2 with h | h
    · exact (hc _ h).resolve_left hn
    · obtain ⟨r, hr, hl, hx, heq⟩ := (hc _ h).resolve_left (fun h => hn (Or.symm h))
      exact ⟨r, hr, hl, hx, by simp only [Prod.mk.injEq] at heq ⊢; tauto⟩
  obtain ⟨⟨a, b, x, d⟩, hr, hl, hx, heq⟩ := h
  simp only [Prod.mk.injEq] at hl hx heq
  change u.val < v.val at huv
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · subst x
    exact tag_bound hw hs u v hr
  · omega

private def Small (n : ℕ) (r : VRec) : Prop :=
  r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n

private theorem path_records {n : ℕ} {T : Edges} (ht : (edgeGraph n T).Connected)
    (u v x : Fin n) : ∃ S : Finset VRec, Steps T S ∧ (∀ r ∈ S, Small n r) ∧
      (u.val, v.val, x.val, (edgeGraph n T).dist v x) ∈ S ∧
      S.card ≤ (edgeGraph n T).dist v x + 1 := by
  let G := edgeGraph n T
  generalize hd : G.dist v x = d
  induction d using Nat.strong_induction_on generalizing x with
  | _ d ih =>
    have hdlt : d < n := by
      obtain ⟨p, hp, hl⟩ := ht.exists_path_of_dist v x
      simpa only [hl, ← hd, Fintype.card_fin] using hp.length_lt
    let r : VRec := (u.val, v.val, x.val, d)
    have hsm : Small n r := ⟨u.isLt, v.isLt, x.isLt, hdlt⟩
    by_cases hx : x = v
    · refine ⟨{r}, ?_, by simpa using hsm, Finset.mem_singleton_self _, by simp⟩
      intro a ha
      rw [Finset.mem_singleton.mp ha]
      exact Or.inl (congrArg Fin.val hx)
    obtain ⟨y, hadj, hy⟩ := SimpleGraph.exists_parent ht hx
    change G.dist v y + 1 = G.dist v x at hy
    rw [hd] at hy
    obtain ⟨S, hs, hsmall, hm, hl⟩ := ih (G.dist v y) (by omega) y rfl
    refine ⟨insert r S, ?_, ?_, Finset.mem_insert_self _ _,
      (Finset.card_insert_le _ _).trans (by omega)⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Or.inr ⟨_, Finset.mem_insert_of_mem hm, rfl, rfl, by change G.dist v y < d; omega,
          ((SimpleGraph.fromRel_adj _ _ _).mp hadj).2⟩
      · rcases hs _ ha with he | ⟨s, h, h'⟩
        · exact Or.inl he
        · exact Or.inr ⟨s, Finset.mem_insert_of_mem h, h'⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hsm
      · exact hsmall a ha

private theorem records_complete {n : ℕ} {E T : Edges} (hw : GraphColoring.WellFormed (n, E, n))
    (ht : (edgeGraph n T).Connected) :
    ∃ R : Finset VRec, Covers E T R ∧ Steps T R ∧ (∀ r ∈ R, Small n r) ∧
      R.card ≤ fundamentalCycleLength (edgeGraph n E) (edgeGraph n T) ∧ R.card ≤ n ^ 3 := by
  classical
  let G := edgeGraph n T
  let D (u : Fin n) := Finset.univ.filter fun v => u < v ∧ (edgeGraph n E).Adj u v ∧ ¬G.Adj u v
  choose S hs hsmall hm hl using fun u v => path_records ht u v u
  let R := Finset.univ.biUnion fun u => (D u).biUnion (S u)
  have sub (u v : Fin n) (hv : v ∈ D u) : S u v ⊆ R := fun _ hr =>
    Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨v, hv, hr⟩⟩
  have src (r : VRec) (hr : r ∈ R) : ∃ u v, v ∈ D u ∧ r ∈ S u v := by
    obtain ⟨u, -, h⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨v, hv, h⟩ := Finset.mem_biUnion.mp h
    exact ⟨u, v, hv, h⟩
  have hb : R.card ≤ ∑ u, ∑ v ∈ D u, (G.dist u v + 1) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ =>
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => ?_))
    rw [SimpleGraph.dist_comm]
    exact hl u v
  refine ⟨R, ?_, ?_, ?_, hb, hb.trans ?_⟩
  · rintro ⟨a, b⟩ he
    obtain ⟨ha, hb', hne, -⟩ := hw.2 _ he
    by_cases h : Linked T a b
    · exact Or.inl h
    right
    let x : Fin n := ⟨a, ha⟩
    let y : Fin n := ⟨b, hb'⟩
    have hadj : (edgeGraph n E).Adj x y := (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    have hnot : ¬G.Adj x y := fun h' => h ((SimpleGraph.fromRel_adj _ _ _).mp h').2
    rcases lt_or_gt_of_ne hadj.ne with hxy | hyx
    · exact ⟨_, sub x y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hadj, hnot⟩) (hm x y),
        hxy, rfl, Or.inl rfl⟩
    · exact ⟨_, sub y x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx, hadj.symm,
        fun h' => hnot h'.symm⟩) (hm y x), hyx, rfl, Or.inr rfl⟩
  · intro r hr
    obtain ⟨u, v, hv, h⟩ := src r hr
    rcases hs u v r h with he | ⟨s, hs', h'⟩
    · exact Or.inl he
    · exact Or.inr ⟨s, sub u v hv hs', h'⟩
  · intro r hr
    obtain ⟨u, v, -, h⟩ := src r hr
    exact hsmall u v r h
  · have row (u : Fin n) : ∑ v ∈ D u, (G.dist u v + 1) ≤ n * n := by
      have h := (D u).sum_le_card_nsmul (fun v => G.dist u v + 1) n (fun v _ => by
        obtain ⟨p, hp, hlen⟩ := ht.exists_path_of_dist u v
        change (edgeGraph n T).dist u v < n
        simpa only [hlen, Fintype.card_fin] using hp.length_lt)
      exact h.trans (Nat.mul_le_mul_right n (by simpa using (D u).card_le_univ))
    simpa [pow_succ, mul_assoc] using
      Finset.univ.sum_le_card_nsmul (fun u => ∑ v ∈ D u, (G.dist u v + 1)) (n * n)
        (fun u _ => row u)

/-! ### Checking the records on raw bit strings -/

private abbrev Bits := List Bool

private theorem all_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {c x : Bits} {l : List α} {Q : α → Prop} (hx : bitDecode x = some l)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ l, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hx (fun b a hb => Bool.eq_iff_iff.mpr
    (by simpa using h b a hb))]
  simp

private theorem any_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {c x : Bits} {l : List α} {Q : α → Prop} (hx : bitDecode x = some l)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    anyF P c x = true ↔ ∃ a ∈ l, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) hx (fun b a hb => Bool.eq_iff_iff.mpr
    (by simpa using h b a hb))]
  simp

private def src (r : Bits) := firstFrame r
private def dst (r : Bits) := firstFrame (afterFrame r)
private def pos (r : Bits) := firstFrame (afterFrame (afterFrame r))
private def rank (r : Bits) := afterFrame (afterFrame (afterFrame r))

private theorem fields {w : Bits} {r : VRec} (h : bitDecode w = some r) :
    decodeNat (src w) = r.1 ∧ decodeNat (dst w) = r.2.1 ∧
    decodeNat (pos w) = r.2.2.1 ∧ decodeNat (rank w) = r.2.2.2 := by
  obtain ⟨ha, h⟩ := decode_pair_fields h
  obtain ⟨hb, h⟩ := decode_pair_fields h
  obtain ⟨hc, hd⟩ := decode_pair_fields h
  exact ⟨Option.some.inj ha, Option.some.inj hb, Option.some.inj hc, Option.some.inj hd⟩

private def sameEnds (x y a b : Bits) : Bool :=
  decide (decodeNat x = decodeNat a) && decide (decodeNat y = decodeNat b) ||
  decide (decodeNat y = decodeNat a) && decide (decodeNat x = decodeNat b)

private def incident (e f : Bits) : Bool :=
  sameEnds (firstFrame e) (afterFrame e) (firstFrame f) (afterFrame f)

private def linkedRaw (T e : Bits) : Bool := anyF incident e T

private theorem linked_iff {Tw : Bits} {T : Edges} (ht : bitDecode Tw = some T) (e : Bits) :
    linkedRaw Tw e = true ↔ Linked T (decodeNat (firstFrame e)) (decodeNat (afterFrame e)) := by
  let a := decodeNat (firstFrame e)
  let b := decodeNat (afterFrame e)
  have h : linkedRaw Tw e = true ↔ ∃ f ∈ T, (a, b) = f ∨ (b, a) = f := by
    refine any_iff ht fun w f hw => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hw
    simp only [incident, sameEnds, a, b, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Option.some.inj h₁, Option.some.inj h₂, Prod.ext_iff]
  rw [h]
  simp [Linked, a, b, and_or_left, exists_or]

private def startsRaw (e r : Bits) : Bool :=
  decide (decodeNat (src r) < decodeNat (dst r)) &&
    decide (decodeNat (pos r) = decodeNat (src r)) &&
    sameEnds (src r) (dst r) (firstFrame e) (afterFrame e)

private def coverRaw (c e : Bits) : Bool :=
  linkedRaw (firstFrame c) e || anyF startsRaw e (afterFrame c)

private def nextRaw (c s : Bits) : Bool :=
  let r := afterFrame c
  decide (decodeNat (src s) = decodeNat (src r)) &&
    decide (decodeNat (dst s) = decodeNat (dst r)) &&
    decide (decodeNat (rank s) < decodeNat (rank r)) &&
    linkedRaw (firstFrame c) (delimit (pos r) ++ pos s)

private def stepRaw (c r : Bits) : Bool :=
  decide (decodeNat (pos r) = decodeNat (dst r)) ||
    anyF nextRaw (delimit (firstFrame c) ++ r) (afterFrame c)

private def checks (N E B T R : Bits) : Bool :=
  !B.isEmpty && frameCountEq N (delimit [] ++ T) && !frameLt B R && allF linkedRaw E T &&
    allF coverRaw (delimit T ++ R) E && allF stepRaw (delimit T ++ R) R

private theorem checks_iff {N Ew Bw Tw Rw : Bits} {n B : ℕ} {E T : Edges} {R : List VRec}
    (hn : bitDecode N = some n) (he : bitDecode Ew = some E) (hb : bitDecode Bw = some B)
    (ht : bitDecode Tw = some T) (hr : bitDecode Rw = some R) :
    checks N Ew Bw Tw Rw = true ↔ 0 < B ∧ T.length + 1 = n ∧ R.length ≤ B ∧
      (∀ e ∈ T, Linked E e.1 e.2) ∧ Covers E T R.toFinset ∧ Steps T R.toFinset := by
  have hcnt : frameCountEq N (delimit [] ++ Tw) = decide (T.length + 1 = n) := by
    obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp ht
    simp [frameCountEq, blocks_delimit, hbs, length_eq_of_mapM_eq_some _ hm, Option.some.inj hn]
  have hpos : (!Bw.isEmpty) = true ↔ 0 < B := by
    rw [← Option.some.inj hb, Nat.pos_iff_ne_zero, Ne, decodeNat_eq_zero_iff]
    simp
  simp only [checks, Bool.and_eq_true, hpos, frameLt_decode hr, Option.some.inj hb,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hcnt, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr ?_ (and_congr ?_ ?_)
  · refine all_iff ht fun w e hw => ?_
    obtain ⟨ha, hb⟩ := decode_pair_fields hw
    rw [linked_iff he, Option.some.inj ha, Option.some.inj hb]
  · simp only [Covers, List.mem_toFinset]
    refine all_iff he fun w e hw => ?_
    obtain ⟨ha, hb⟩ := decode_pair_fields hw
    rw [coverRaw, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, linked_iff ht,
      Option.some.inj ha, Option.some.inj hb]
    refine or_congr_right (any_iff hr fun z r hz => ?_)
    obtain ⟨h₁, h₂, h₃, -⟩ := fields hz
    simp only [startsRaw, sameEnds, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      h₁, h₂, h₃, Option.some.inj ha, Option.some.inj hb, Prod.ext_iff, and_assoc]
  · simp only [Steps, List.mem_toFinset]
    refine all_iff hr fun w r hw => ?_
    obtain ⟨h₁, h₂, h₃, h₄⟩ := fields hw
    rw [stepRaw, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, decide_eq_true_eq, h₂, h₃]
    refine or_congr_right (any_iff hr fun z s hz => ?_)
    obtain ⟨hs₁, hs₂, hs₃, hs₄⟩ := fields hz
    simp only [nextRaw, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      decide_eq_true_eq, linked_iff ht, h₁, h₂, h₃, h₄, hs₁, hs₂, hs₃, hs₄, and_assoc]

private theorem polyEnds {x y a b : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y)
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => sameEnds (x s) (y s) (a s) (b s) :=
  combine Bool.or (combine Bool.and (polyNatEq hx ha) (polyNatEq hy hb))
    (combine Bool.and (polyNatEq hy ha) (polyNatEq hx hb))

private theorem polyChecks {N E B T R : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hb : IsPolyTime B) (ht : IsPolyTime T) (hr : IsPolyTime R) :
    IsPolyTime fun s => checks (N s) (E s) (B s) (T s) (R s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have d : IsPolyTime dst := a.comp f
  have p : IsPolyTime pos := (a.comp a).comp f
  have k : IsPolyTime rank := (a.comp a).comp a
  have hi : IsPolyTime fun s => incident (firstFrame s) (afterFrame s) :=
    polyEnds (f.comp f) (f.comp a) (a.comp f) (a.comp a)
  have hl : IsPolyTime fun s => linkedRaw (firstFrame s) (afterFrame s) := polyAnyF hi a f
  have hstart : IsPolyTime fun s => startsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (a.comp f) (a.comp d))
      (polyNatEq (a.comp p) (a.comp f))) (polyEnds (a.comp f) (a.comp d) (f.comp f) (f.comp a))
  have hc : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyAnyF hi a (f.comp f)) (polyAnyF hstart a (f.comp a))
  have r := f.comp a
  have hnext : IsPolyTime fun s => nextRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatEq (a.comp f) (r.comp f))
      (polyNatEq (a.comp d) (r.comp d))) (polyNatLt (a.comp k) (r.comp k)))
      (polyAnyF hi (polyPack (r.comp p) (a.comp p)) (f.comp f))
  have hs : IsPolyTime fun s => stepRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (a.comp p) (a.comp d))
      (polyAnyF hnext (polyPack (f.comp f) a) r)
  have empty := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNotB (hb.comp polyIsEmpty)) (polyFrameCountEq hn (polyPack empty ht)))
    (polyNotB (polyFrameLt hb hr))) (polyAllF hl he ht)) (polyAllF hc (polyPack ht hr) he))
    (polyAllF hs (polyPack ht hr) hr)

/-! ### Combining the two bounded subcertificates with the record checks -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyLengthLe polyFromRaw polyConst)
open StreamScan (polyPair)

private abbrev Verifier := Bits × Bits → Bool

/-- Enforce the subproblem's certificate length in the verifier itself: an outer bound alone
would not justify applying the soundness direction of NP membership. -/
private theorem bounded_verifier {L : DecisionProblem} (h : L ∈ Cslib.Complexity.NP) :
    ∃ (p : Polynomial ℕ) (V : Verifier), IsPolyTime V ∧
      (∀ x w, V (x, w) = true → L x = true) ∧
      ∀ x, L x = true → ∃ w : Bits, w.length ≤ p.eval x.length ∧ V (x, w) = true := by
  obtain ⟨p, V, hv, hiff⟩ := h
  let F : Verifier := fun q =>
    decide (q.2.length ≤ (List.replicate (p.eval q.1.length) false).length) && V q
  refine ⟨p, F, ?_, ?_, ?_⟩
  · exact StreamScan.polyCombinePair ((polySize p).map_fst.comp polyLengthLe) hv
  · intro x w hw
    exact (hiff x).mpr ⟨w, by simpa [F] using hw⟩
  · intro x hx
    obtain ⟨w, hw, h'⟩ := (hiff x).mp hx
    exact ⟨w, hw, by simp [F, hw, h']⟩

private def query (N E K : Bits) := delimit N ++ (delimit E ++ K)

private theorem decode_query {N Ew K : Bits} {n k : ℕ} {E : Edges}
    (hn : bitDecode N = some n) (he : bitDecode Ew = some E) (hk : bitDecode K = some k) :
    bitDecode (α := Instance) (query N Ew K) = some (n, E, k) := by
  simp only [query, Instance, ShortestTotalPathLengthSpanningTreeInstance,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hn, he, hk, Option.map_some]

private def run (U V : Verifier) (x a b T R : Bits) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let B := afterFrame (afterFrame x)
  (bitDecode (α := Instance) x).isSome && (bitDecode (α := Edges) T).isSome &&
    (bitDecode (α := List VRec) R).isSome && U (query N E N, a) && V (query N T [], b) &&
    checks N E B T R

private def verify (U V : Verifier) (q : Bits × Bits) : Bool :=
  let w := q.2
  let y := afterFrame (afterFrame w)
  run U V q.1 (firstFrame w) (firstFrame (afterFrame w)) (firstFrame y) (afterFrame y)

private theorem polyVerify {U V : Verifier} (hu : IsPolyTime U) (hv : IsPolyTime V) :
    IsPolyTime (verify U V) := by
  have un : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have f := polyFirstFrame
  have a := polyAfterFrame
  have x := f.comp un
  have w := a.comp un
  have n := x.comp f
  have e := (x.comp a).comp f
  have t := ((w.comp a).comp a).comp f
  have r := ((w.comp a).comp a).comp a
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have es := polyDecodable_list pair
  have inst : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod es polyDecodable_nat)
  have rs : PolyDecodable (List VRec) := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat pair))
  have u := (polyPair (polyPack n (polyPack e n)) (w.comp f)).comp hu
  have v := (polyPair (polyPack n (polyPack t (polyConst []))) ((w.comp a).comp f)).comp hv
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (inst _ x) (es _ t)) (rs _ r)) u) v) (polyChecks n e ((x.comp a).comp a) t r)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, run, query]

private theorem run_sound {U V : Verifier}
    (hu : ∀ x w, U (x, w) = true → GraphColoring.graphColoringDec x = true)
    (hv : ∀ x w, V (x, w) = true → maximumLeafSpanningTreeDec x = true)
    {x a b t r : Bits} (h : run U V x a b t r = true) :
    minimumCycleBasisSpanningTreeDec x = true := by
  classical
  simp only [run, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨n, E, B⟩, hx⟩, ⟨T, ht⟩⟩, ⟨R, hr⟩⟩, ha⟩, hb⟩, hck⟩ := h
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, hB⟩ := decode_pair_fields hx'
  obtain ⟨hpos, hcnt, hlen, hsub, hc, hs⟩ := (checks_iff hn he hB ht hr).mp hck
  have hgc := hu _ _ ha
  have hml := hv _ _ hb
  have hz : bitDecode (α := ℕ) [] = some 0 := rfl
  simp only [GraphColoring.graphColoringDec, decode_query hn he hn, decide_eq_true_eq] at hgc
  simp only [maximumLeafSpanningTreeDec, decode_query hn ht hz, decide_eq_true_eq] at hml
  obtain ⟨⟨-, hw⟩, F, hF, -, hsize, hconn, -⟩ := hml
  change GraphColoring.WellFormed (n, T, n) at hw
  change F.Sublist T at hF
  change F.length = n - 1 at hsize
  have heq := hF.eq_of_length (by omega)
  subst F
  simp only [minimumCycleBasisSpanningTreeDec, hx, decide_eq_true_eq]
  refine ⟨⟨hgc.1, hpos⟩, edgeGraph n T, ?_, (tree_iff hw).mpr ⟨hconn, hcnt⟩,
    (records_sound hw hc hs).trans ((List.toFinset_card_le R).trans hlen)⟩
  change edgeGraph n T ≤ edgeGraph n E
  intro u v h
  rw [edgeGraph, SimpleGraph.fromRel_adj] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with he | he
  · exact hsub _ he
  · exact Or.symm (hsub _ he)

open Polynomial (C X)

private noncomputable def queryBound : Polynomial ℕ := C 30 * (X + 1) ^ 2

private noncomputable def bound (p q : Polynomial ℕ) : Polynomial ℕ :=
  C 2 * p.comp queryBound + C 2 * q.comp queryBound + C 50 * (X + 1) ^ 4

private def pack (a b t r : Bits) := delimit a ++ (delimit b ++ (delimit t ++ r))

private theorem pack_bound {x a b t r : Bits} {p q : Polynomial ℕ}
    (ht : t.length ≤ 9 * (x.length + 1) ^ 2) (hr : r.length ≤ 21 * (x.length + 1) ^ 4)
    (ha : a.length ≤ p.eval
      (query (firstFrame x) (firstFrame (afterFrame x)) (firstFrame x)).length)
    (hb : b.length ≤ q.eval (query (firstFrame x) t []).length) :
    (pack a b t r).length ≤ (bound p q).eval x.length := by
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have h₃ : x.length + 1 ≤ (x.length + 1) ^ 2 := by nlinarith
  have h₄ : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
    nlinarith
  have a' : a.length ≤ p.eval (queryBound.eval x.length) := by
    refine ha.trans (TM2Composition.eval_mono p ?_)
    simp [query, queryBound]
    omega
  have b' : b.length ≤ q.eval (queryBound.eval x.length) := by
    refine hb.trans (TM2Composition.eval_mono q ?_)
    simp [query, queryBound]
    omega
  simp only [pack, List.length_append, length_delimit, bound, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  omega

private theorem complete {U V : Verifier} {p q : Polynomial ℕ}
    (hu : ∀ x, GraphColoring.graphColoringDec x = true →
      ∃ w : Bits, w.length ≤ p.eval x.length ∧ U (x, w) = true)
    (hv : ∀ x, maximumLeafSpanningTreeDec x = true →
      ∃ w : Bits, w.length ≤ q.eval x.length ∧ V (x, w) = true)
    {x : Bits} (h : minimumCycleBasisSpanningTreeDec x = true) :
    ∃ w : Bits, w.length ≤ (bound p q).eval x.length ∧ verify U V (x, w) = true := by
  classical
  cases hx : bitDecode (α := Instance) x with
  | none => simp [minimumCycleBasisSpanningTreeDec, hx] at h
  | some i =>
    obtain ⟨n, E, B⟩ := i
    simp only [minimumCycleBasisSpanningTreeDec, hx, decide_eq_true_eq] at h
    obtain ⟨⟨hw, hpos⟩, G, hle, htree, htotal⟩ := h
    change GraphColoring.WellFormed (n, E, n) at hw
    obtain ⟨T, hsub, heq, hwT, hfT, hcnt⟩ := tree_list hw hle htree
    subst G
    obtain ⟨R, hc, hs, hsmall, hcost, hcard⟩ := records_complete (E := E) hw htree.connected
    obtain ⟨hn, hx'⟩ := decode_pair_fields hx
    obtain ⟨he, hB⟩ := decode_pair_fields hx'
    let N := firstFrame x
    let Ew := firstFrame (afterFrame x)
    let t := bitEncode T
    let r := bitEncode R.toList
    have ht : bitDecode t = some T := bitDecode_bitEncode _
    have hr : bitDecode r = some R.toList := bitDecode_bitEncode _
    have hz : bitDecode (α := ℕ) [] = some 0 := rfl
    have hgc : GraphColoring.graphColoringDec (query N Ew N) = true := by
      simp only [GraphColoring.graphColoringDec, N, Ew, decode_query hn he hn, decide_eq_true_eq]
      refine ⟨hw, ?_⟩
      simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
        (edgeGraph n E).colorable_of_fintype
    have hml : maximumLeafSpanningTreeDec (query N t []) = true := by
      simp only [maximumLeafSpanningTreeDec, N, decode_query hn ht hz, decide_eq_true_eq]
      exact ⟨hwT, hfT⟩
    obtain ⟨a, ha, hua⟩ := hu _ hgc
    obtain ⟨b, hb, hvb⟩ := hv _ hml
    refine ⟨pack a b t r, pack_bound ?_ ?_ ha hb, ?_⟩
    · have hT := GraphColoring.Verification.witness_length_le T n fun e he =>
        ⟨(hw.2 e (hsub.subset he)).1, (hw.2 e (hsub.subset he)).2.1⟩
      have hE : E.length ≤ x.length := decoded_middle_list_length_le hx
      have := hsub.length_le
      exact hT.trans (by nlinarith)
    · have hE : E.length ≤ x.length := decoded_middle_list_length_le hx
      have := hsub.length_le
      have hn' : n ≤ x.length + 1 := by omega
      have hl : r.length ≤ R.toList.length * (2 * (7 * n + 3) + 1) := by
        apply MaximumLeafSpanningTree.length_encode_list_le
        intro z hz
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hsmall z (Finset.mem_toList.mp hz)
        exact MaximumLeafSpanningTree.length_encode_vrec_le z h₁ h₂ h₃ h₄
      rw [Finset.length_toList] at hl
      refine hl.trans ((Nat.mul_le_mul (hcard.trans (Nat.pow_le_pow_left hn' 3))
        (show 2 * (7 * n + 3) + 1 ≤ 21 * (x.length + 1) by omega)).trans ?_)
      exact le_of_eq (by ring)
    · have hck := (checks_iff hn he hB ht hr).mpr ⟨hpos, hcnt,
        by rw [Finset.length_toList]; exact hcost.trans htotal,
        fun e he => Or.inl (hsub.subset he), by simpa using hc, by simpa using hs⟩
      simp only [verify, pack, firstFrame_delimit, afterFrame_delimit, run, hx, ht, hr,
        Option.isSome_some, Bool.true_and, hck, Bool.and_true]
      rw [Bool.and_eq_true]
      exact ⟨hua, hvb⟩

/-- **MINIMUM CYCLE BASIS SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumCycleBasisSpanningTree_mem_NP :
    minimumCycleBasisSpanningTreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, U, hu, hsu, hcu⟩ := bounded_verifier GraphColoring.Verification.graphColoringDec_mem_NP
  obtain ⟨q, V, hv, hsv, hcv⟩ :=
    bounded_verifier MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP
  exact ⟨bound p q, verify U V, polyVerify hu hv, fun _ =>
    ⟨complete hcu hcv, fun ⟨_, _, h⟩ => run_sound hsu hsv h⟩⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTree
