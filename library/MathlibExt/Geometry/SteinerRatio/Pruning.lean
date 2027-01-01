/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SteinerRatio.Branches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Pruning a terminal branch

Replace a local cluster by a network connecting a proper subset of the terminals.
After using the induction hypothesis on this subset, add the deferred links.
The outside branch is subdivided at all full-price contacts before induction.
-/

@[expose] public section

namespace MathlibExt.Geometry.SteinerRatio

variable {V : Finset Plane} {L : ℝ} {four : Bool} {l : Arm → ℝ}
  {x : Site → Plane} {o : Plane} {a : Branch} {p : Plan} {hits : List Gate}
  {q : Gate → Plane} {j : Plane}

/-- The terminal set and length of a local branch with the given site positions
and outside branch. Site E is always the actual outside head. The four-tip case
has one extra stem from C to E. -/
private structure Cluster (V : Finset Plane) (L : ℝ) (four : Bool) (l : Arm → ℝ)
    (x : Site → Plane) (a : Branch) : Prop where
  parent : x .E = a.head
  terms : ∀ z, z ∈ V ↔ z ∈ a.leaves ∨ ∃ i ∈ tips four, x i = z
  count : V.card = a.leaves.card + (tips four).length
  lengths : ∀ i ∈ localArms four,
    ‖x (endpoints four i).1 - x (endpoints four i).2‖ = l i
  total : L = linkCost a.rest + ((localArms four).map l).sum +
    if four then ‖x .C - a.head‖ else 0

private def retain (p : Plan) (four : Bool) (x : Site → Plane) : Links :=
  (p.survive four).map fun e => (x e.1, x e.2)

private noncomputable def smallerSet (a : Branch) (x : Site → Plane) (k : List Site) :
    Finset Plane :=
  a.leaves ∪ (k.map x).toFinset

private theorem smaller_mem {z : Plane} {k : List Site} :
    z ∈ smallerSet a x k ↔ z ∈ a.leaves ∨ ∃ i ∈ k, x i = z := by
  simp only [smallerSet, Finset.mem_union, List.mem_toFinset, List.mem_map]

private theorem Cluster.strict (h : Cluster V L four l x a)
    (hk : (p.required four hits).length < (tips four).length) :
    smallerSet a x (p.required four hits) ⊂ V := by
  constructor
  · intro z hz
    rw [smaller_mem] at hz
    rw [h.terms]
    exact hz.imp_right fun ⟨i, hi, he⟩ => ⟨i, List.mem_of_mem_filter hi, he⟩
  · intro hsub
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [h.count] at hcard
    have hh := List.toFinset_card_le ((p.required four hits).map x)
    rw [List.length_map] at hh
    omega

private theorem refine_hits (a : Branch) (hits : List Gate) (q : Gate → Plane)
    (hh : ∀ g ∈ hits, q g = a.head ∨ OnLinks a.rest (q g)) :
    ∃ fs, linkCost fs = linkCost a.rest ∧ ∀ P, Stable fs P →
      (∀ z ∈ a.leaves, P z ↔ P a.head) ∧ ∀ g ∈ hits, P (q g) ↔ P a.head := by
  have onnet (z : Plane) (hz : z ∈ hits.map q) : OnLinks (a.links a.head) z := by
    rw [Branch.links_eq]
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz
    rcases hh g hg with he | ⟨e, h, hw⟩
    · exact ⟨_, List.mem_cons_self, he.symm ▸ wbtw_self_left ℝ a.head a.head⟩
    · exact ⟨e, List.mem_cons_of_mem _ h, hw⟩
  obtain ⟨s, hs, hc⟩ := refine_links _ onnet (fun _ => a.endpoints_connected _)
  refine ⟨s, by simpa [Branch.links_eq] using hs, ?_⟩
  intro P hP
  obtain ⟨hp, hq⟩ := hc P hP
  exact ⟨a.connected _ hp, fun g hg => hq _ (List.mem_map_of_mem hg)⟩

private theorem tie_sound {P : Plane → Prop} {is : List Site}
    (h : ∀ i ∈ is, P (x i) ↔ P j) : ∀ e ∈ tiePairs is, P (x e.1) ↔ P (x e.2) := by
  cases is with
  | nil => simp [tiePairs]
  | cons i is =>
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact (h i List.mem_cons_self).trans (h k (List.mem_cons_of_mem _ hk)).symm

private theorem Cluster.before (h : Cluster V L four l x a)
    {s : Links} (hc : ∀ P, Stable s P →
      (∀ z ∈ a.leaves, P z ↔ P a.head) ∧ ∀ g ∈ hits, P (q g) ↔ P a.head) :
    Spans (s ++ retain p four x ++ p.full x j hits q) (smallerSet a x (p.required four hits)) := by
  intro P hP
  simp only [Plan.full, stable_append] at hP
  obtain ⟨⟨hs, hr⟩, ht, hg⟩ := hP
  obtain ⟨ha, hh⟩ := hc P hs
  have ht' := tie_sound (x := x) (P := P) (j := j) (is := p.tie)
    (fun i hi => ht _ (List.mem_map_of_mem hi))
  have prop (i : Site) (hi : i ∈ p.required four hits) : P (x i) ↔ P a.head := by
    have hm := of_decide_eq_true (List.mem_filter.mp hi).2
    refine reached_sound (P := fun k => P (x k) ↔ P a.head) ?_ ?_ i hm
    · intro e he
      have heq : P (x e.1) ↔ P (x e.2) :=
        (List.mem_append.mp he).elim (fun h' => hr _ (List.mem_map_of_mem h')) (ht' e)
      exact iff_congr heq Iff.rfl
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · rw [h.parent]
      · obtain ⟨g, hm, rfl⟩ := List.mem_map.mp hk
        exact (hg _ (List.mem_map_of_mem hm)).trans (hh g hm)
  have eq (z : Plane) (hz : z ∈ smallerSet a x (p.required four hits)) : P z ↔ P a.head := by
    rcases smaller_mem.mp hz with h' | ⟨i, hi, rfl⟩
    · exact ha _ h'
    · exact prop i hi
  exact fun z hz y hy => (eq z hz).trans (eq y hy).symm

private theorem Cluster.after (h : Cluster V L four l x a)
    {es : Links} (he : Spans es (smallerSet a x (p.required four hits)))
    (hm : ∀ g ∈ p.gates, g ∉ hits → q g ∈ a.leaves)
    (hr : ∀ i ∈ tips four, i ∈ reached p.pay
      (p.required four hits ++ (p.gates.filter fun g => g ∉ hits).map Prod.fst)) :
    Spans (es ++ p.deferred x hits q) V := by
  intro P hP
  simp only [Plan.deferred, stable_append] at hP
  obtain ⟨hs, ht, hg⟩ := hP
  obtain ⟨z, hz⟩ := a.leaves_nonempty
  have conn := fun i hi => he P hs i hi z (smaller_mem.mpr (Or.inl hz))
  have prop (i : Site) (hi : i ∈ tips four) : P (x i) ↔ P z := by
    refine reached_sound (P := fun k => P (x k) ↔ P z) ?_ ?_ _ (hr i hi)
    · intro e he'
      exact iff_congr (ht _ (List.mem_map_of_mem he')) Iff.rfl
    · intro k hk
      rcases List.mem_append.mp hk with h' | h'
      · exact conn _ (smaller_mem.mpr (Or.inr ⟨k, h', rfl⟩))
      · obtain ⟨g, h₁, rfl⟩ := List.mem_map.mp h'
        obtain ⟨h₂, h₃⟩ := List.mem_filter.mp h₁
        exact (hg _ (List.mem_map_of_mem h₁)).trans
          (conn _ (smaller_mem.mpr (Or.inl (hm g h₂ (of_decide_eq_true h₃)))))
  have eq (y : Plane) (hy : y ∈ V) : P y ↔ P z := by
    rcases (h.terms _).mp hy with h' | ⟨i, hi, rfl⟩
    · exact conn _ (smaller_mem.mpr (Or.inl h'))
    · exact prop i hi
  exact fun y hy w hw => (eq y hy).trans (eq w hw).symm

private theorem Cluster.cost (h : Cluster V L four l x a)
    (hp : (p.kept four ++ p.bill).Perm (localArms four)) :
    linkCost a.rest + linkCost (retain p four x) + ((p.bill.map l).sum +
      if four && !p.gates.isEmpty then ‖x .C - a.head‖ else 0) = L := by
  have hr : linkCost (retain p four x) = ((p.kept four).map l).sum +
      if p.keepStem four then ‖x .C - a.head‖ else 0 := by
    unfold retain Plan.survive
    rw [List.map_append, linkCost_append]
    congr 1
    · unfold linkCost
      rw [List.map_map, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun i hi =>
        h.lengths i (List.mem_of_mem_filter hi))
    · split <;> simp [h.parent]
  have hb := (hp.map l).sum_eq
  rw [List.map_append, List.sum_append] at hb
  rw [hr, h.total, ← hb, Plan.keepStem]
  cases four <;> cases he : p.gates.isEmpty <;> simp <;> ring

private theorem Cluster.perform (h : Cluster V L four l x a) (ih : Smaller V)
    (hv : p.valid four = true) (hsub : hits.Sublist p.gates)
    (hh : ∀ g ∈ hits, q g = a.head ∨ OnLinks a.rest (q g))
    (hm : ∀ g ∈ p.gates, g ∉ hits → q g ∈ a.leaves)
    (hb : 250 * linkCost (p.full x j hits q) + 206 * linkCost (p.deferred x hits q) ≤
      250 * ((p.bill.map l).sum +
        if four && !p.gates.isEmpty then ‖x .C - a.head‖ else 0)) : Paid V L := by
  simp only [Plan.valid, Bool.and_eq_true, List.isPerm_iff, List.all_eq_true,
    decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨hperm, hpay⟩, hg⟩, _⟩, hall⟩ := hv
  obtain ⟨hk, hr⟩ := hall hits (List.mem_sublists.mpr hsub)
  obtain ⟨s, hcost, hc⟩ := refine_hits a hits q hh
  have hs := h.strict hk
  obtain ⟨es, he, hi, hu⟩ := ih _ hs _ (h.before (j := j) hc)
  refine ⟨es ++ p.deferred x hits q, h.after he hm hr, internal_append.mpr ⟨?_, ?_⟩, ?_⟩
  · exact fun e h' => ⟨hs.1 (hi e h').1, hs.1 (hi e h').2⟩
  · have tip (i : Site) (hi : i ∈ tips four) : x i ∈ V :=
      (h.terms _).mpr (Or.inr ⟨i, hi, rfl⟩)
    intro e he'
    rcases List.mem_append.mp he' with h₁ | h₁
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h₁
      exact ⟨tip _ (hpay e he).1, tip _ (hpay e he).2⟩
    · obtain ⟨g, h₂, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨hg', hn⟩ := List.mem_filter.mp h₂
      exact ⟨tip _ (hg g hg').1, (h.terms _).mpr (Or.inl (hm g hg' (of_decide_eq_true hn)))⟩
  · rw [linkCost_append, linkCost_append, hcost] at hu
    rw [linkCost_append]
    linarith only [h.cost hperm, hu, hb]

private theorem translated {f : Frame} (hx : ∀ i, (four = true → i ≠ .E) → f.pos l i + o = x i)
    (hv : p.valid four = true) (hs : hits.Sublist p.gates) :
    let q' := fun g => q g + o
    linkCost (p.full x (j + o) hits q') = linkCost (p.full (f.pos l) j hits q) ∧
    linkCost (p.deferred x hits q') = linkCost (p.deferred (f.pos l) hits q) := by
  simp only [Plan.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at hv
  obtain ⟨⟨⟨⟨_, he⟩, hg⟩, ht⟩, _⟩ := hv
  have tip (i : Site) (hi : i ∈ tips four) : x i = f.pos l i + o := by
    refine (hx i ?_).symm
    rintro rfl rfl
    simp [tips] at hi
  have gate (gs : List Gate) (hm : gs ⊆ p.gates) :
      linkCost (gs.map fun g => (x g.1, q g + o)) =
        linkCost (gs.map fun g => (f.pos l g.1, q g)) := by
    simp only [linkCost, List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro g h
    rw [tip _ (hg g (hm h)).1, add_sub_add_right_eq_sub]
  simp only [Plan.full, Plan.deferred, linkCost_append, gate hits hs.subset,
    gate _ (List.filter_sublist.subset)]
  constructor <;> apply congrArg (· + _) <;>
    simp only [linkCost, List.map_map, Function.comp_def] <;>
    apply congrArg List.sum <;> apply List.map_congr_left
  · intro i hi
    have hn : four = true → i ≠ .E := by
      rintro h rfl
      exact (ht.resolve_left (by simp [h])).2 hi
    rw [← hx i hn, add_sub_add_right_eq_sub]
  · intro e h
    rw [tip _ (he e h).1, tip _ (he e h).2, add_sub_add_right_eq_sub]

/-- A move in coordinates relative to o suffices to pay for the full terminal
set if induction holds on proper subsets. All sites agree with the frame,
except E in the four-tip case, where it is the actual outside head. -/
private theorem Cluster.prune (h : Cluster V L four l x a) (ih : Smaller V) {f : Frame}
    (hx : ∀ i, (four = true → i ≠ .E) → f.pos l i + o = x i)
    (hm : Move four f l (a.head - o) (a.outside o) p) : Paid V L := by
  obtain ⟨hv, j, hits, q, hs, hq, hb⟩ := hm
  obtain ⟨hf, hd⟩ := translated (q := q) (j := j) hx hv hs
  refine h.perform ih (j := j + o) (q := fun g => q g + o) hv hs ?_ ?_ ?_
  · intro g hg
    simpa [hg, Branch.outside] using hq g (hs.subset hg)
  · intro g hg hn
    simpa [hn, Branch.outside] using hq g hg
  · rw [hf, hd, ← hx .C (by simp), ← sub_sub_eq_add_sub]
    exact hb

variable {A B C D E G H O u v w : Plane}

private theorem paid_pair (A B : Plane) :
    Paid {A, B} (206 / 250 * ‖A - B‖) := by
  refine ⟨[(A, B)], ?_, by simp [Internal], by simp; linarith⟩
  intro P hp x hx y hy
  have hab : P A ↔ P B := hp _ List.mem_cons_self
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto

private theorem cherry_reduction (h : Hub V L O (.tip A) (.tip B) a) (ih : Smaller V)
    (hc : 206 * ‖A - B‖ + 250 * ‖A - a.head‖ ≤
      250 * (‖O - A‖ + ‖O - B‖ + ‖O - a.head‖)) : Paid V L := by
  let s := (A, a.head) :: a.rest
  have hs : Spans s (insert A a.leaves) := by
    intro P hp
    obtain ⟨ha, ht⟩ := stable_cons.mp hp
    have eq (x : Plane) (hx : x ∈ insert A a.leaves) : P x ↔ P a.head := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact a.rest_connected ht _ hx
    exact fun x hx y hy => (eq x hx).trans (eq y hy).symm
  have hv : V = insert A (insert B a.leaves) := by
    rw [h.parts]; ext; simp [Branch.leaves]; tauto
  have hne : B ∉ insert A a.leaves := by
    have hab := h.ab.symm
    have hb := h.bc
    simp only [Branch.leaves, Finset.disjoint_singleton_left, Finset.mem_singleton] at hab hb
    simp [hab, hb]
  have ht : insert A a.leaves ⊂ V := by
    rw [hv]
    exact (Finset.ssubset_iff_of_subset
      (Finset.insert_subset_insert A (Finset.subset_insert B a.leaves))).mpr ⟨B, by simp, hne⟩
  have pay := (ih _ ht s hs).glue (paid_pair A B) (Finset.mem_insert_self A _) (by simp)
  have he : insert A a.leaves ∪ {A, B} = V := by
    rw [hv]; ext; simp
  rw [he] at pay
  apply pay.mono
  rw [h.cost, Branch.cost_tip, Branch.cost_tip, a.cost_eq, linkCost_cons]
  linarith

private theorem shortcut_excluded (h : Hub V L O (.tip A) (.tip B) a) (hl : Lower V L)
    (ih : Smaller V) (bad : ¬ Paid V L) (hab : ‖O - A‖ ≤ ‖O - B‖) :
    ‖O - B‖ ≤ 3 * ‖O - A‖ ∧ ‖O - a.head‖ ≤ 5 * ‖O - A‖ := by
  by_contra! hbig
  have hb : 3 * ‖O - A‖ ≤ ‖O - B‖ ∨ 5 * ‖O - A‖ ≤ ‖O - a.head‖ := by
    rcases le_total (3 * ‖O - A‖) ‖O - B‖ with he | he
    · exact Or.inl he
    · exact Or.inr (hbig he).le
  have hc := (h.directions hl (h.nonterminal ih bad)).shortcut (norm_nonneg _) hab
    (norm_nonneg _) hb
  simp only [Branch.head, bearing_scale, sub_sub_sub_cancel_right] at hc
  exact bad (cherry_reduction h ih hc)

private theorem cherry_bounded (h : Hub V L O (.tip A) (.tip B) a) (hl : Lower V L)
    (ih : Smaller V) (bad : ¬ Paid V L) : BoundedCherry ‖O - A‖ ‖O - B‖ ‖O - a.head‖ := by
  rcases le_total ‖O - A‖ ‖O - B‖ with he | he
  · obtain ⟨h₁, h₂⟩ := shortcut_excluded h hl ih bad he
    rw [BoundedCherry, max_eq_right he, min_eq_left he]
    exact ⟨h₁, norm_nonneg _, h₂⟩
  · obtain ⟨h₁, h₂⟩ := shortcut_excluded h.swap hl ih bad he
    rw [BoundedCherry, max_eq_left he, min_eq_right he]
    exact ⟨h₁, norm_nonneg _, h₂⟩

private def sites (O A B C D E H G : Plane) : Site → Plane
  | .O => O
  | .A => A
  | .B => B
  | .C => C
  | .D => D
  | .E => E
  | .H => H
  | .G => G

private theorem frame_sites (g : Fork u v w) (a b c d e t : ℝ) :
    g.frame.pos (arms a b c d e t) =
      sites 0 (a • u) (b • v) (c • w) (c • w - d • v) (c • w - e • u)
        (c • w - d • v + e • w) (c • w - d • v + t • u) := by
  have he : v = -(u + w) := eq_neg_of_add_eq_zero_left
    (by rw [← add_assoc, add_comm v, g.balance])
  funext i
  cases i <;> simp [Frame.pos, Fork.frame, coords, arms, sites, he] <;> module

private theorem Hub.card {b c : Branch} (h : Hub V L O a b c) :
    V.card = a.leaves.card + (b.leaves.card + c.leaves.card) := by
  rw [h.parts, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨h.ab, h.ac⟩),
    Finset.card_union_of_disjoint h.bc]

private theorem two_tips (x y z : Plane) (h : (Branch.fork x (.tip y) (.tip z)).Clean) :
    (Branch.fork x (.tip y) (.tip z)).leaves.card = 2 := by
  rw [Branch.leaves, Finset.card_union_of_disjoint h.2.2]
  simp [Branch.leaves]

private theorem three_cluster (H G : Plane) (h : Hub V L C (.fork O (.tip A) (.tip B)) (.tip D) a) :
    Cluster V L false (arms ‖O - A‖ ‖O - B‖ ‖O - C‖ ‖C - D‖ ‖C - a.head‖ 0)
      (sites O A B C D a.head H G) a := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [h.parts]
    simp [tips, Branch.leaves, sites, eq_comm]
    tauto
  · rw [h.card, two_tips _ _ _ h.first]
    simp [tips, Branch.leaves]
    omega
  · intro i hi
    cases i <;> first | rfl | simp [localArms] at hi
  · rw [h.cost, Branch.cost_fork, a.cost_eq, norm_sub_rev C O]
    simp [localArms, arms]
    ring

private theorem four_cluster (h : Hub V L C (.fork O (.tip A) (.tip B))
    (.fork D (.tip H) (.tip G)) a) :
    Cluster V L true (arms ‖O - A‖ ‖O - B‖ ‖O - C‖ ‖C - D‖ ‖D - H‖ ‖D - G‖)
      (sites O A B C D a.head H G) a := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [h.parts]
    simp [tips, Branch.leaves, sites, eq_comm]
    tauto
  · rw [h.card, two_tips _ _ _ h.first, two_tips _ _ _ h.second]
    simp [tips]
    omega
  · intro i hi
    cases i <;> rfl
  · rw [h.cost, Branch.cost_fork, Branch.cost_fork, a.cost_eq, norm_sub_rev C O]
    simp [localArms, arms, sites]
    ring

private theorem place_three (h : Hub V L C (.fork O (.tip A) (.tip B)) (.tip D) a)
    (hl : Lower V L) (ih : Smaller V) (bad : ¬ Paid V L)
    (g : Fork u v w) (hu : -bearing C a.head = u) (hv : -bearing C D = v)
    (hw : bearing O C = w) (ha : bearing O A = u) (hb : bearing O B = v) : False := by
  have hA : ‖O - A‖ • u = A - O := ha ▸ bearing_scale O A
  have hB : ‖O - B‖ • v = B - O := hb ▸ bearing_scale O B
  have hC : ‖O - C‖ • w = C - O := hw ▸ bearing_scale O C
  have hD : ‖C - D‖ • v = -(D - C) := by rw [← hv, smul_neg, bearing_scale]
  have hE : ‖C - a.head‖ • u = -(a.head - C) := by rw [← hu, smul_neg, bearing_scale]
  have hbound := cherry_bounded h.reroot hl ih bad
  have haff := three_affordable g.frame hbound (norm_nonneg (C - D)) (norm_nonneg (C - a.head))
  have ho := h.offers hl ih bad g hu O
  have hp : g.frame.pos (arms ‖O - A‖ ‖O - B‖ ‖O - C‖ ‖C - D‖ ‖C - a.head‖ 0) .E =
      a.head - O := by
    rw [frame_sites, hC, hE]
    simp [sites]
  obtain ⟨p, _, hm⟩ := affordable_move three_valid (fun _ => hp) ho haff
  apply bad
  apply (three_cluster (D + ‖C - a.head‖ • w) D h).prune ih _ hm
  intro i _
  rw [frame_sites, hA, hB, hC, hD, hE]
  cases i <;> simp [sites]; module

private theorem place_four (h : Hub V L C (.fork O (.tip A) (.tip B))
    (.fork D (.tip H) (.tip G)) a) (hl : Lower V L) (ih : Smaller V) (bad : ¬ Paid V L)
    (g : Fork u v w) (hu : -bearing C a.head = u) (hv : -bearing C D = v)
    (hw : bearing O C = w) (ha : bearing O A = u) (hb : bearing O B = v)
    (hh : bearing D H = w) (hg : bearing D G = u) : False := by
  have hA : ‖O - A‖ • u = A - O := ha ▸ bearing_scale O A
  have hB : ‖O - B‖ • v = B - O := hb ▸ bearing_scale O B
  have hC : ‖O - C‖ • w = C - O := hw ▸ bearing_scale O C
  have hD : ‖C - D‖ • v = -(D - C) := by rw [← hv, smul_neg, bearing_scale]
  have hH : ‖D - H‖ • w = H - D := hh ▸ bearing_scale D H
  have hG : ‖D - G‖ • u = G - D := hg ▸ bearing_scale D G
  have h₁ := cherry_bounded h.reroot hl ih bad
  have h₂ := cherry_bounded h.rotate.reroot.swap hl ih bad
  simp only [Branch.head] at h₁ h₂
  rw [norm_sub_rev D C] at h₂
  have haff := four_affordable g.frame h₁ h₂
  have ho := h.offers hl ih bad g hu O
  obtain ⟨p, _, hm⟩ := affordable_move four_valid (by simp) ho haff
  apply bad
  apply (four_cluster h).prune ih _ hm
  intro i hn
  rw [frame_sites, hA, hB, hC, hD, hH, hG]
  cases i <;> first | exact (hn rfl rfl).elim | (simp only [sites]; module)

private theorem orient {b : Branch} (h : Hub V L C (.fork O (.tip A) (.tip B)) b a)
    (hl : Lower V L) (ih : Smaller V) (bad : ¬ Paid V L)
    (g : Fork u v (bearing O C)) :
    ∃ X Y, Hub V L C (.fork O (.tip X) (.tip Y)) b a ∧ bearing O X = u ∧ bearing O Y = v := by
  have hg : Fork (bearing O A) (bearing O B) (bearing O C) :=
    h.reroot.directions hl (h.reroot.nonterminal ih bad)
  have he : bearing O A + bearing O B = u + v :=
    add_right_cancel (hg.balance.trans g.balance.symm)
  rcases g.exits hg.left hg.rotate.rotate.angle with h₁ | h₁
  · exact ⟨A, B, h, h₁, add_left_cancel (by rwa [h₁] at he)⟩
  · have h' := h.reroot.swap.rotate.rotate.reroot.rotate.rotate
    rw [h₁, add_comm u v] at he
    exact ⟨B, A, h', add_left_cancel he, h₁⟩

/-- A minimum hub with a cherry and a tip on two sides satisfies the terminal
network bound under the induction hypothesis on proper subsets. -/
theorem Hub.prune_three (h : Hub V L C (.fork O (.tip A) (.tip B)) (.tip D) a)
    (hl : Lower V L) (ih : Smaller V) : Paid V L := by
  by_contra bad
  have g : Fork (-bearing C a.head) (-bearing C D) (-bearing C O) :=
    (h.directions hl (h.nonterminal ih bad)).neg.rotate.swap
  rw [← bearing_rev C O] at g
  obtain ⟨X, Y, hh, hx, hy⟩ := orient h hl ih bad g
  exact place_three hh hl ih bad g rfl rfl rfl hx hy

/-- A minimum hub with two cherries satisfies the terminal network bound under
the induction hypothesis on proper subsets. -/
theorem Hub.prune_four (h : Hub V L C (.fork O (.tip A) (.tip B))
    (.fork D (.tip H) (.tip G)) a) (hl : Lower V L) (ih : Smaller V) : Paid V L := by
  by_contra bad
  have g : Fork (-bearing C a.head) (-bearing C D) (-bearing C O) :=
    (h.directions hl (h.nonterminal ih bad)).neg.rotate.swap
  rw [← bearing_rev C O] at g
  obtain ⟨X, Y, hh, hx, hy⟩ := orient h hl ih bad g
  have t := g.rotate.rotate
  rw [← bearing_rev C D] at t
  obtain ⟨R, S, ht, hr, hs⟩ := orient hh.rotate hl ih bad t
  exact place_four ht.rotate.rotate hl ih bad g rfl rfl rfl hx hy hr hs

end MathlibExt.Geometry.SteinerRatio
