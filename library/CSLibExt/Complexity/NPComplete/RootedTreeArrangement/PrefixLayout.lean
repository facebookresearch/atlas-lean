/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RootedTreeArrangementDefs
public import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Card

/-!
# Prefix layouts of an edge list

A prefix layout of an edge list gives words to the endpoints of the edges: different endpoints have
different words, and of the words at the two ends of an edge one is a prefix of the other. Its cost
is the sum, over the edges, of the difference between the lengths of these two words.

A well-formed instance `(n, E, K)` of ROOTED TREE ARRANGEMENT is feasible if and only if `0 < n` and
`E` has a prefix layout of cost at most `K` (`feasible_of_prefixLayout`, `exists_prefixLayout`). The
words can be taken to have at most `2 * |E|` letters, all of them vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RootedTreeArrangement

/-! ### Words on a tree -/

-- Joining every vertex other than `r` to a vertex of smaller rank gives a tree.
private theorem exists_parent_tree {V : Type*} [Finite V] (r : V) (par : V → V) (rank : V → ℕ)
    (h : ∀ v, v ≠ r → rank (par v) < rank v) :
    ∃ T : SimpleGraph V, T.IsTree ∧ ∀ v, v ≠ r → T.Adj (par v) v := by
  have : Nonempty V := ⟨r⟩
  let T := SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b
  have hadj (v : V) (hv : v ≠ r) : T.Adj (par v) v :=
    (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun he => (h v hv).ne (congrArg rank he), Or.inr ⟨hv, rfl⟩⟩
  have hreach (v : V) : T.Reachable r v := by
    induction hk : rank v using Nat.strong_induction_on generalizing v with
    | _ k ih =>
      by_cases hv : v = r
      · rw [hv]
      · exact (ih _ (hk ▸ h v hv) _ rfl).trans (hadj v hv).reachable
  have hconn : T.Connected := ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
  refine ⟨T, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, le_antisymm ?_
    hconn.card_vert_le_card_edgeSet_add_one⟩, hadj⟩
  have hsub : T.edgeSet ⊆ (fun v => s(par v, v)) '' {r}ᶜ := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at he
      rcases he.2 with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · exact ⟨a, ha, Sym2.eq_swap⟩
      · exact ⟨b, hb, rfl⟩
  have h₁ := (Set.ncard_le_ncard hsub).trans Set.ncard_image_le
  have h₂ := Set.ncard_add_ncard_compl {r}
  rw [Set.ncard_singleton] at h₂
  rw [Nat.card_coe_set_eq]
  omega

-- Vertices with distinct words can be placed on a rooted tree so that vertices with comparable
-- words lie on one path from the root, no further apart than their words differ in length.
private theorem exists_tree_of_words {V α : Type*} [Finite V] [Nonempty V] (W : V → List α)
    (hW : Function.Injective W) :
    ∃ T : SimpleGraph V, T.IsTree ∧ ∃ r, ∀ u v, W u <+: W v ∨ W v <+: W u →
      (∃ x, ∃ p : T.Walk r x, p.IsPath ∧ u ∈ p.support ∧ v ∈ p.support) ∧
        T.dist u v ≤ Nat.dist (W u).length (W v).length := by
  classical
  obtain ⟨r, hr⟩ := Finite.exists_min fun v => (W v).length
  let rank (v : V) := if v = r then 0 else (W v).length + 1
  -- The parent of `v` has the longest of the other words that are prefixes of `W v`, if any.
  have hpar (v : V) : ∃ w, v ≠ r → rank w < rank v ∧ ∀ u, W u <+: W v → u ≠ v →
      W u <+: W w ∧ (W w).length < (W v).length := by
    by_cases hv : v = r
    · exact ⟨v, fun h => absurd hv h⟩
    by_cases hs : Nonempty {u // W u <+: W v ∧ u ≠ v}
    · obtain ⟨⟨w, hw, hne⟩, hmax⟩ := Finite.exists_max
        fun u : {u // W u <+: W v ∧ u ≠ v} => (W u.val).length
      have hlt : (W w).length < (W v).length :=
        hw.length_le.lt_of_ne fun h => hne (hW (hw.eq_of_length h))
      refine ⟨w, fun _ => ⟨?_, fun u hu hne' =>
        ⟨List.prefix_of_prefix_length_le hu hw (hmax ⟨u, hu, hne'⟩), hlt⟩⟩⟩
      simp only [rank, ite_eq_right hv]
      split <;> omega
    · exact ⟨r, fun _ => ⟨by simp [rank, hv], fun u hu hne => absurd ⟨u, hu, hne⟩ hs⟩⟩
  choose par hpar using hpar
  obtain ⟨T, hT, hadj⟩ := exists_parent_tree r par rank fun v hv => (hpar v hv).1
  have walk (v : V) : ∃ p : T.Walk r v, p.IsPath ∧ (∀ x ∈ p.support, rank x ≤ rank v) ∧
      ∀ u, W u <+: W v → u ∈ p.support ∧ T.dist u v + (W u).length ≤ (W v).length := by
    induction hk : rank v using Nat.strong_induction_on generalizing v with
    | _ k ih =>
      subst hk
      by_cases hv : v = r
      · subst hv
        refine ⟨.nil, .nil, by simp, fun u hu => ?_⟩
        rw [hW (hu.eq_of_length (hu.length_le.antisymm (hr u)))]
        simp
      obtain ⟨hlt, hpre⟩ := hpar v hv
      obtain ⟨p, hp, hle, hq⟩ := ih _ hlt (par v) rfl
      refine ⟨p.concat (hadj v hv), hp.concat (fun h => (hle v h).not_gt hlt) _, fun x hx => ?_,
        fun u hu => ?_⟩
      · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact (hle x hx).trans hlt.le
        · exact le_rfl
      · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
        by_cases hne : u = v
        · simp [hne]
        obtain ⟨h₁, h₂⟩ := hpre u hu hne
        obtain ⟨hm, hd⟩ := hq u h₁
        have ht := (hadj v hv).reachable.dist_triangle_right u
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hadj v hv)] at ht
        exact ⟨Or.inl hm, by omega⟩
  refine ⟨T, hT, r, fun u v h => ?_⟩
  unfold Nat.dist
  rcases h with h | h
  · obtain ⟨p, hp, -, hq⟩ := walk v
    exact ⟨⟨v, p, hp, (hq u h).1, p.end_mem_support⟩, by have := (hq u h).2; omega⟩
  · obtain ⟨p, hp, -, hq⟩ := walk u
    rw [SimpleGraph.dist_comm]
    exact ⟨⟨u, p, hp, p.end_mem_support, (hq v h).1⟩, by have := (hq v h).2; omega⟩

-- Conversely, the vertices on the path from the root to `v`, in order, are a word for `v`.
private theorem exists_words_of_tree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∃ W : V → List V, (∀ v, (W v).Nodup ∧ ∃ l, W v = l ++ [v]) ∧
      ∀ x (p : T.Walk r x), p.IsPath → ∀ u ∈ p.support, ∀ v ∈ p.support,
        (W u <+: W v ∨ W v <+: W u) ∧ Nat.dist (W u).length (W v).length ≤ T.dist u v := by
  classical
  choose P hP huniq using hT.existsUnique_path r
  have hpre {x : V} (p : T.Walk r x) (hp : p.IsPath) {u : V} (hu : u ∈ p.support) :
      (P u).support <+: p.support := by
    rw [← huniq u _ (hp.takeUntil hu)]
    exact p.support_takeUntil_prefix_support hu
  have hlen (v : V) : (P v).support.length = T.dist r v + 1 := by
    obtain ⟨q, hq, hl⟩ := hT.connected.exists_path_of_dist r v
    rw [← huniq v q hq, SimpleGraph.Walk.length_support, hl]
  refine ⟨fun v => (P v).support, fun v => ⟨(hP v).support_nodup, _,
    (P v).dropLast_support_concat.symm⟩, fun x p hp u hu v hv =>
      ⟨List.prefix_or_prefix_of_prefix (hpre p hp hu) (hpre p hp hv), ?_⟩⟩
  have h₁ := hT.connected.dist_triangle (u := r) (v := u) (w := v)
  have h₂ := hT.connected.dist_triangle (u := r) (v := v) (w := u)
  rw [SimpleGraph.dist_comm (u := v)] at h₂
  simp only [hlen]
  unfold Nat.dist
  omega

/-! ### Words for the endpoints of edges -/

-- The endpoints of the listed edges, with repetitions.
@[expose] public def endpoints (E : List (ℕ × ℕ)) : List ℕ := E.map Prod.fst ++ E.map Prod.snd

public theorem mem_endpoints {E : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ E) :
    e.1 ∈ endpoints E ∧ e.2 ∈ endpoints E :=
  ⟨List.mem_append_left _ (List.mem_map_of_mem he),
    List.mem_append_right _ (List.mem_map_of_mem he)⟩

public theorem exists_mem_of_mem_endpoints {E : List (ℕ × ℕ)} {v : ℕ} (hv : v ∈ endpoints E) :
    ∃ e ∈ E, v = e.1 ∨ v = e.2 := by
  rcases List.mem_append.mp hv with hv | hv <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  · exact ⟨e, he, Or.inl rfl⟩
  · exact ⟨e, he, Or.inr rfl⟩

public theorem endpoints_lt {n : ℕ} {E : List (ℕ × ℕ)} (h : ∀ e ∈ E, e.1 < n ∧ e.2 < n) {v : ℕ}
    (hv : v ∈ endpoints E) : v < n := by
  obtain ⟨e, he, rfl | rfl⟩ := exists_mem_of_mem_endpoints hv
  exacts [(h e he).1, (h e he).2]

-- The words `W` form a prefix layout of `E` of cost at most `K`.
public structure IsPrefixLayout {α : Type*} (E : List (ℕ × ℕ)) (K : ℕ) (W : ℕ → List α) :
    Prop where
  injOn : Set.InjOn W {v | v ∈ endpoints E}
  comparable : ∀ e ∈ E, W e.1 <+: W e.2 ∨ W e.2 <+: W e.1
  cost : (E.map fun e => Nat.dist (W e.1).length (W e.2).length).sum ≤ K

-- The tree distance between the images of the ends of a listed edge.
private noncomputable def span {n : ℕ} (T : SimpleGraph (Fin n)) (f : Fin n → Fin n)
    (e : ℕ × ℕ) : ℕ :=
  if h : e.1 < n ∧ e.2 < n then T.dist (f ⟨e.1, h.1⟩) (f ⟨e.2, h.2⟩) else 0

private theorem arrangementCost_eq {n K : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, K))
    (T : SimpleGraph (Fin n)) (f : Fin n → Fin n) :
    arrangementCost (Graph (n, E, K)) T f = (E.map (span T f)).sum := by
  classical
  obtain ⟨⟨hnd, hE⟩, -⟩ := hw
  dsimp only at hnd hE
  have hb (e : ℕ × ℕ) (he : e ∈ E.toFinset) : e.1 < n ∧ e.2 < n :=
    ⟨(hE e (List.mem_toFinset.mp he)).1, (hE e (List.mem_toFinset.mp he)).2.1⟩
  unfold arrangementCost
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), ← List.sum_toFinset _ hnd]
  symm
  refine Finset.sum_bij (fun e he => s(⟨e.1, (hb e he).1⟩, ⟨e.2, (hb e he).2⟩)) ?_ ?_ ?_ ?_
  · intro e he
    have he' := List.mem_toFinset.mp he
    rw [Set.Finite.mem_toFinset, SimpleGraph.mem_edgeSet]
    exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun h => (hE e he').2.2.1 (congrArg Fin.val h), Or.inl he'⟩
  · intro a ha b hb' h
    simp only [Sym2.eq_iff, Fin.mk.injEq] at h
    rcases h with h | h
    · exact Prod.ext h.1 h.2
    · have ha' := List.mem_toFinset.mp ha
      rw [show a = (b.2, b.1) from Prod.ext h.1 h.2] at ha'
      exact absurd ha' (hE b (List.mem_toFinset.mp hb')).2.2.2
  · intro e he
    rw [Set.Finite.mem_toFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp he).2 with h | h
      · exact ⟨_, List.mem_toFinset.mpr h, rfl⟩
      · exact ⟨_, List.mem_toFinset.mpr h, Sym2.eq_swap⟩
  · intro e he
    simp [span, hb e he]

public theorem feasible_of_prefixLayout {α : Type*} {n K : ℕ} {E : List (ℕ × ℕ)}
    {W : ℕ → List α} (hw : WellFormed (n, E, K)) (hn : 0 < n) (h : IsPrefixLayout E K W) :
    RootedTreeArrangementFeasible (n, E, K) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- A vertex on no edge gets a letter of its own.
  let X (v : Fin n) : List (α ⊕ Fin n) :=
    if v.val ∈ endpoints E then (W v).map .inl else [.inr v]
  have hinj : Function.Injective X := by
    intro u v huv
    by_cases hu : u.val ∈ endpoints E <;> by_cases hv : v.val ∈ endpoints E <;>
      simp only [X, hu, hv, ite_true, ite_false] at huv
    · exact Fin.ext (h.injOn hu hv (List.map_injective_iff.mpr Sum.inl_injective huv))
    · cases hW : W u <;> simp [hW] at huv
    · cases hW : W v <;> simp [hW] at huv
    · simpa using huv
  obtain ⟨T, hT, r, ht⟩ := exists_tree_of_words X hinj
  have key (e : ℕ × ℕ) (he : e ∈ E) (hu : e.1 < n) (hv : e.2 < n) :
      (∃ x, ∃ p : T.Walk r x, p.IsPath ∧ ⟨e.1, hu⟩ ∈ p.support ∧ ⟨e.2, hv⟩ ∈ p.support) ∧
        T.dist ⟨e.1, hu⟩ ⟨e.2, hv⟩ ≤ Nat.dist (W e.1).length (W e.2).length := by
    have hX₁ : X ⟨e.1, hu⟩ = (W e.1).map .inl := ite_eq_left (mem_endpoints he).1
    have hX₂ : X ⟨e.2, hv⟩ = (W e.2).map .inl := ite_eq_left (mem_endpoints he).2
    have := ht ⟨e.1, hu⟩ ⟨e.2, hv⟩ (by
      rw [hX₁, hX₂]
      exact (h.comparable e he).imp (·.map _) (·.map _))
    rwa [hX₁, hX₂, List.length_map, List.length_map] at this
  refine ⟨T, hT, r, id, Function.injective_id, fun u v huv => ?_, ?_⟩
  · rcases ((SimpleGraph.fromRel_adj _ _ _).mp huv).2 with he | he
    · exact (key _ he u.isLt v.isLt).1
    · obtain ⟨x, p, hp, h₁, h₂⟩ := (key _ he v.isLt u.isLt).1
      exact ⟨x, p, hp, h₂, h₁⟩
  · rw [arrangementCost_eq hw]
    refine (List.sum_le_sum fun e he => ?_).trans h.cost
    obtain ⟨hu, hv, -⟩ := hw.1.2 e he
    rw [span, dite_eq_left ⟨hu, hv⟩]
    exact (key e he hu hv).2

private theorem dist_filter_le {β : Type*} (p : β → Bool) {a b : List β}
    (h : a <+: b ∨ b <+: a) :
    Nat.dist (a.filter p).length (b.filter p).length ≤ Nat.dist a.length b.length := by
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> have := t.length_filter_le p <;>
    rw [List.filter_append, List.length_append, List.length_append] <;> unfold Nat.dist <;> omega

public theorem exists_prefixLayout {n K : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, K))
    (h : RootedTreeArrangementFeasible (n, E, K)) :
    0 < n ∧ ∃ W : ℕ → List ℕ, IsPrefixLayout E K W ∧
      ∀ v, (W v).length ≤ 2 * E.length ∧ ∀ a ∈ W v, a < n := by
  classical
  obtain ⟨T, hT, r, f, hf, hpath, hcost⟩ := h
  obtain ⟨P, hP, hcomp⟩ := exists_words_of_tree hT r
  have hb {v : ℕ} (hv : v ∈ endpoints E) : v < n :=
    endpoints_lt (fun e he => ⟨(hw.1.2 e he).1, (hw.1.2 e he).2.1⟩) hv
  -- On each path from the root, keep only the images of endpoints of edges.
  let S : Finset (Fin n) :=
    ((endpoints E).map fun v => if h : v < n then f ⟨v, h⟩ else r).toFinset
  have hS {v : ℕ} (hv : v ∈ endpoints E) : f ⟨v, hb hv⟩ ∈ S :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, dite_eq_left (hb hv)⟩)
  let Q (x : Fin n) : List ℕ := ((P x).filter (· ∈ S)).map Fin.val
  let W (v : ℕ) : List ℕ := if h : v < n then Q (f ⟨v, h⟩) else []
  have hW {v : ℕ} (hv : v < n) : W v = Q (f ⟨v, hv⟩) := dite_eq_left hv
  have key (e : ℕ × ℕ) (he : e ∈ E) : (W e.1 <+: W e.2 ∨ W e.2 <+: W e.1) ∧
      Nat.dist (W e.1).length (W e.2).length ≤ span T f e := by
    obtain ⟨hu, hv, hne, -⟩ := hw.1.2 e he
    obtain ⟨x, p, hp, h₁, h₂⟩ := hpath ⟨e.1, hu⟩ ⟨e.2, hv⟩
      ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩)
    obtain ⟨hc, hd⟩ := hcomp x p hp _ h₁ _ h₂
    rw [hW hu, hW hv, span, dite_eq_left ⟨hu, hv⟩]
    refine ⟨hc.imp (fun h => (h.filter _).map _) (fun h => (h.filter _).map _), ?_⟩
    simp only [Q, List.length_map]
    exact (dist_filter_le _ hc).trans hd
  refine ⟨r.pos, W, ⟨fun u hu v hv huv => ?_, fun e he => (key e he).1, ?_⟩, fun v => ?_⟩
  · -- The last letter of the word of an endpoint is the image of the endpoint.
    rw [hW (hb hu), hW (hb hv)] at huv
    have hl := congrArg List.getLast? (List.map_injective_iff.mpr Fin.val_injective huv)
    obtain ⟨a, ha⟩ := (hP (f ⟨u, hb hu⟩)).2
    obtain ⟨b, hb'⟩ := (hP (f ⟨v, hb hv⟩)).2
    rw [ha, hb', List.filter_append, List.filter_append, List.filter_singleton,
      List.filter_singleton, decide_eq_true (hS hu), decide_eq_true (hS hv)] at hl
    simp only [Bool.cond_true, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at hl
    exact congrArg Fin.val (hf hl)
  · exact (List.sum_le_sum fun e he => (key e he).2).trans
      ((arrangementCost_eq hw T f).ge.trans hcost)
  · by_cases hv : v < n
    · rw [hW hv]
      constructor
      · have hd : ((P (f ⟨v, hv⟩)).filter (· ∈ S)).Nodup := (hP _).1.filter _
        rw [List.length_map, ← List.toFinset_card_of_nodup hd]
        refine (Finset.card_le_card (t := S) fun y hy => ?_).trans
          ((List.toFinset_card_le _).trans (by simp [endpoints, two_mul]))
        simpa using (List.mem_filter.mp (List.mem_toFinset.mp hy)).2
      · intro a ha
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
        exact x.isLt
    · simp [W, hv]

end MetaMathlibExt.Complexity.NPComplete.RootedTreeArrangement
