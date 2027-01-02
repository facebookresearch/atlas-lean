/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.BergeGraph
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Finite.Lemmas

/-! # Odd paths with complete ends in Berge graphs

Take an induced path with an odd number of edges in a Berge graph, and a finite set `X` of vertices
off the path that is connected in the complement and joined completely to both ends. The graph may
be infinite; only `X` has to be finite. The lemma of Roussel and Rubio says that `X` is then joined
completely to two consecutive vertices of the path, up to two exceptions: a path of three edges
whose middle vertices are linked by an odd antipath through `X`, and a leap in `X` for longer
paths. For five edges or more the proof counts the path edges complete to `X` modulo two, by
induction on the number of vertices of `X`.
-/

public section

namespace SimpleGraph

namespace OddPath

variable {V : Type*} {G : SimpleGraph V}

/-- Every member of a set is adjacent to the vertex. -/
private def FullTo (G : SimpleGraph V) (X : Set V) (v : V) : Prop := ∀ x ∈ X, G.Adj x v

/-- A sequence of vertices, adjacent exactly when consecutive, is an induced path. -/
private theorem path_of_seq {V : Type*} {K : SimpleGraph V} (w : ℕ → V) (L : ℕ)
    (hw : ∀ i j, i < j → j ≤ L → w i ≠ w j ∧ (K.Adj (w i) (w j) ↔ j = i + 1)) :
    ∃ g : pathGraph (L + 1) ↪g K, ∀ i, g i = w i.val := by
  refine ⟨⟨⟨fun i => w i.val, fun i j e => ?_⟩, fun {i j} => ?_⟩, fun _ => rfl⟩
  · rcases lt_trichotomy i.val j.val with l | l | l
    · exact ((hw _ _ l (by omega)).1 e).elim
    · exact Fin.ext l
    · exact ((hw _ _ l (by omega)).1 e.symm).elim
  · change K.Adj (w i.val) (w j.val) ↔ _
    rw [pathGraph_adj]
    rcases lt_trichotomy i.val j.val with l | l | l
    · rw [(hw _ _ l (by omega)).2]; omega
    · rw [l]; simp
    · rw [K.adj_comm, (hw _ _ l (by omega)).2]; omega

/-- A shortest path between two vertices, listed as a sequence, is induced. -/
private theorem shortest_seq {V : Type*} {H : SimpleGraph V} {a b : V} (h : H.Reachable a b) :
    ∃ (w : ℕ → V) (L : ℕ), w 0 = a ∧ w L = b ∧
      ∀ i j, i < j → j ≤ L → w i ≠ w j ∧ (H.Adj (w i) (w j) ↔ j = i + 1) := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  refine ⟨p.getVert, p.length, p.getVert_zero, p.getVert_length, fun i j hij hj => ?_⟩
  have key (q : H.Walk (p.getVert i) (p.getVert j)) : j - i ≤ q.length := by
    have := H.dist_le (((p.take i).append q).append (p.drop j))
    rw [← hp, Walk.length_append, Walk.length_append, Walk.take_length, Walk.drop_length] at this
    omega
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := key (Walk.nil.copy rfl e)
    simp only [Walk.length_copy, Walk.length_nil] at this
    omega
  · have := key (Walk.cons e Walk.nil)
    simp only [Walk.length_cons, Walk.length_nil] at this
    omega
  · subst e
    exact p.adj_getVert_succ (by omega)

/-- The first `L + 1` terms of a sequence form an induced path. -/
private def Line (G : SimpleGraph V) (w : ℕ → V) (L : ℕ) : Prop :=
  ∀ i j, i < j → j ≤ L → w i ≠ w j ∧ (G.Adj (w i) (w j) ↔ j = i + 1)

/-- A segment of an induced path is an induced path. -/
private theorem Line.segment {w : ℕ → V} {L s t : ℕ} (h : Line G w L) (le : s ≤ t) (tl : t ≤ L) :
    Line G (fun i => w (s + i)) (t - s) := by
  intro i j ij jt
  have := h (s + i) (s + j) (by omega) (by omega)
  refine ⟨this.1, this.2.trans ⟨fun e => by omega, fun e => by omega⟩⟩

/-- An induced path extends by a vertex seeing exactly its last vertex. -/
private theorem Line.snoc {w : ℕ → V} {L : ℕ} (h : Line G w L) {z : V} (off : ∀ i ≤ L, w i ≠ z)
    (see : ∀ i ≤ L, (G.Adj (w i) z ↔ i = L)) :
    Line G (fun i => if i ≤ L then w i else z) (L + 1) := by
  intro i j ij jt
  have il : i ≤ L := by omega
  by_cases jl : j ≤ L
  · simpa only [il, jl, ite_true] using h i j ij jl
  · simp only [il, jl, ite_true, ite_false]
    exact ⟨off i il, (see i il).trans ⟨fun e => by omega, fun e => by omega⟩⟩

/-- In a Berge graph, a vertex seeing exactly the two ends of an induced path with two or more
edges makes the number of edges even. -/
private theorem Line.even_of_close (hG : IsBerge G) {w : ℕ → V} {L : ℕ} (h : Line G w L)
    (two : 2 ≤ L) {z : V} (off : ∀ i ≤ L, w i ≠ z)
    (see : ∀ i ≤ L, (G.Adj (w i) z ↔ i = 0 ∨ i = L)) :
    Even L := by
  by_contra odd
  rw [Nat.not_even_iff_odd] at odd
  obtain ⟨g, hg⟩ := path_of_seq w L h
  have bad := nonempty_cycleGraph_embedding g (z := z)
    (fun i => by rw [hg]; exact off _ (by omega))
    (fun i => by rw [hg]; exact see _ (by omega))
  exact (hG (L + 2) (by have := odd.pos; obtain ⟨k, hk⟩ := odd; omega)
    (by obtain ⟨k, hk⟩ := odd; exact ⟨k + 1, by omega⟩)).1.false bad.some

/-- In a Berge graph, let two nonadjacent vertices see an induced path exactly at its first and at
its last vertex, and have a common neighbour missing the path. Then the length is even. -/
private theorem Line.even_of_close_two (hG : IsBerge G) {w : ℕ → V} {L : ℕ} (h : Line G w L)
    {x y c : V} (xy : Gᶜ.Adj x y) (cx : G.Adj c x) (cy : G.Adj y c) (ox : ∀ i ≤ L, w i ≠ x)
    (oy : ∀ i ≤ L, w i ≠ y) (oc : ∀ i ≤ L, w i ≠ c) (sx : ∀ i ≤ L, (G.Adj (w i) x ↔ i = 0))
    (sy : ∀ i ≤ L, (G.Adj (w i) y ↔ i = L)) (sc : ∀ i ≤ L, ¬G.Adj (w i) c) : Even L := by
  have h1 := h.snoc oy sy
  have h2 := h1.snoc (z := c)
    (fun i hi => by
      by_cases il : i ≤ L
      · simpa only [il, ite_true] using oc i il
      · simpa only [il, ite_false] using cy.ne)
    (fun i hi => by
      by_cases il : i ≤ L
      · simp only [il, ite_true]
        exact iff_of_false (sc i il) (by omega)
      · simp only [il, ite_false]
        exact iff_of_true cy (by omega))
  have e := h2.even_of_close hG (by omega) (z := x)
    (fun i hi => by
      by_cases i1 : i ≤ L + 1
      · by_cases il : i ≤ L
        · simpa only [i1, il, ite_true] using ox i il
        · simpa only [i1, il, ite_true, ite_false] using xy.1.symm
      · simpa only [i1, ite_false] using cx.ne)
    (fun i hi => by
      by_cases i1 : i ≤ L + 1
      · by_cases il : i ≤ L
        · simp only [i1, il, ite_true]
          exact (sx i il).trans ⟨fun e => .inl e, fun e => by omega⟩
        · simp only [i1, il, ite_true, ite_false]
          exact iff_of_false (fun e => xy.2 e.symm) (by omega)
      · simp only [i1, ite_false]
        exact iff_of_true cx (by omega))
  obtain ⟨k, hk⟩ := e
  exact ⟨k - 1, by omega⟩

open scoped Classical in
/-- Let the good steps join marked positions, and let consecutive marks form a good step or be at
an even distance. Then the number of good steps has the parity of the total length. -/
private theorem good_parity (P Q : ℕ → Prop) (step : ∀ i, Q i → P i ∧ P (i + 1)) (L : ℕ)
    (first : P 0) (last : P L)
    (gap : ∀ s t, s < t → t ≤ L → P s → P t → (∀ i, s < i → i < t → ¬P i) →
      (t = s + 1 ∧ Q s) ∨ Even (t - s)) : ((Finset.range L).filter Q).card % 2 = L % 2 := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | pos
    · simp
    obtain ⟨s, sl, ps, none⟩ : ∃ s, s < L ∧ P s ∧ ∀ i, s < i → i < L → ¬P i := by
      refine ⟨Nat.findGreatest P (L - 1), ?_, Nat.findGreatest_spec (P := P) (Nat.zero_le _) first,
        fun i si il => Nat.findGreatest_is_greatest si (by omega)⟩
      have := Nat.findGreatest_le (P := P) (L - 1)
      omega
    have prev := ih s sl ps fun a b ab bs => gap a b ab (by omega)
    rcases gap s L sl le_rfl ps last none with ⟨e, q⟩ | ⟨k, hk⟩
    · have split : (Finset.range L).filter Q = insert s ((Finset.range s).filter Q) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨il, a⟩
          by_cases h : i = s
          · exact .inl h
          · exact .inr ⟨by omega, a⟩
        · rintro (rfl | ⟨a, b⟩)
          · exact ⟨sl, q⟩
          · exact ⟨by omega, b⟩
      rw [split, Finset.card_insert_of_notMem (by simp)]
      omega
    · have split : (Finset.range L).filter Q = (Finset.range s).filter Q := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨il, a⟩
          refine ⟨?_, a⟩
          by_contra h
          rcases Nat.lt_or_ge s i with si | si
          · exact none i si il (step i a).1
          · exact none (i + 1) (by omega) (by omega) (step i a).2
        · rintro ⟨a, b⟩
          exact ⟨by omega, b⟩
      rw [split]
      omega

/-- **Paths of length three.** If no edge of the path is complete to the set,
its two inner vertices are joined by an antipath of odd length through the set. -/
private theorem length_three (hG : IsBerge G) {w : ℕ → V} (h : Line G w 3) {X : Set V}
    (conn : ((Gᶜ).induce X).Preconnected) (off : ∀ i ≤ 3, w i ∉ X) (c0 : FullTo G X (w 0))
    (c3 : FullTo G X (w 3)) (no : ∀ i < 3, ¬(FullTo G X (w i) ∧ FullTo G X (w (i + 1)))) :
    ∃ (u : ℕ → V) (m : ℕ), Line Gᶜ u m ∧ Odd m ∧ u 0 = w 1 ∧ u m = w 2 ∧
      ∀ k, 0 < k → k < m → u k ∈ X := by
  have n1 : ¬FullTo G X (w 1) := fun f => no 0 (by omega) ⟨c0, f⟩
  have n2 : ¬FullTo G X (w 2) := fun f => no 2 (by omega) ⟨f, c3⟩
  unfold FullTo at n1 n2
  push Not at n1 n2
  obtain ⟨x, hx, nx⟩ := n1
  obtain ⟨y, hy, ny⟩ := n2
  let S : Set V := insert (w 1) (insert (w 2) X)
  have sub : X ⊆ S := fun v hv => Or.inr (Or.inr hv)
  have e1 : ((Gᶜ).induce S).Adj ⟨w 1, Or.inl rfl⟩ ⟨x, sub hx⟩ :=
    show (Gᶜ).Adj (w 1) x from ⟨fun e => off 1 (by omega) (e ▸ hx), fun e => nx e.symm⟩
  have e2 : ((Gᶜ).induce S).Adj ⟨y, sub hy⟩ ⟨w 2, Or.inr (Or.inl rfl)⟩ :=
    show (Gᶜ).Adj y (w 2) from ⟨fun e => off 2 (by omega) (e ▸ hy), ny⟩
  have mid := (conn ⟨x, hx⟩ ⟨y, hy⟩).map (induceHomOfLE (G := Gᶜ) sub).toHom
  obtain ⟨u, m, u0, um, line⟩ := shortest_seq ((e1.reachable.trans mid).trans e2.reachable)
  have v0 : (u 0).val = w 1 := congrArg Subtype.val u0
  have vm : (u m).val = w 2 := congrArg Subtype.val um
  have anti : Line Gᶜ (fun i => (u i).val) m := fun i j ij jm =>
    ⟨fun e => (line i j ij jm).1 (Subtype.ext e), (line i j ij jm).2⟩
  have inner : ∀ k, 0 < k → k < m → (u k).val ∈ X := by
    intro k k0 km
    rcases (u k).property with e | e | e
    · exact ((anti 0 k k0 km.le).1 (v0.trans e.symm)).elim
    · exact ((anti k m km le_rfl).1 (e.trans vm.symm)).elim
    · exact e
  have e12 : G.Adj (w 1) (w 2) := (h 1 2 (by omega) (by omega)).2.mpr rfl
  have m0 : m ≠ 0 := by
    rintro rfl
    exact e12.ne (v0.symm.trans vm)
  have far (i j : ℕ) (ij : i + 1 < j) (j3 : j ≤ 3) : (Gᶜ).Adj (w i) (w j) :=
    ⟨(h i j (by omega) j3).1, fun e => by have := (h i j (by omega) j3).2.mp e; omega⟩
  have next (i : ℕ) (i3 : i + 1 ≤ 3) : G.Adj (w i) (w (i + 1)) := (h i _ (by omega) i3).2.mpr rfl
  have a1 := anti.snoc (z := w 0)
    (fun i hi e => by
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact (next 0 (by omega)).ne (e.symm.trans v0)
      rcases hi.eq_or_lt with rfl | im
      · exact (far 0 2 (by omega) (by omega)).1 (e.symm.trans vm)
      · exact off 0 (by omega) (e ▸ inner i i0 im))
    (fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact iff_of_false (fun a => a.2 (by rw [v0]; exact (next 0 (by omega)).symm))
          (fun e => m0 e.symm)
      rcases hi.eq_or_lt with rfl | im
      · exact iff_of_true (by rw [vm]; exact (far 0 2 (by omega) (by omega)).symm) rfl
      · exact iff_of_false (fun a => a.2 (c0 _ (inner i i0 im))) im.ne)
  have even := a1.even_of_close hG.compl (by omega) (z := w 3)
    (fun i hi e => by
      by_cases im : i ≤ m
      · simp only [im, ite_true] at e
        rcases Nat.eq_zero_or_pos i with rfl | i0
        · exact (far 1 3 (by omega) (by omega)).1 (v0.symm.trans e)
        rcases im.eq_or_lt with rfl | lt
        · exact (next 2 (by omega)).ne (vm.symm.trans e)
        · exact off 3 (by omega) (e ▸ inner i i0 lt)
      · simp only [im, ite_false] at e
        exact (far 0 3 (by omega) (by omega)).1 e)
    (fun i hi => by
      by_cases im : i ≤ m
      · simp only [im, ite_true]
        rcases Nat.eq_zero_or_pos i with rfl | i0
        · exact iff_of_true (by rw [v0]; exact far 1 3 (by omega) (by omega)) (.inl rfl)
        rcases im.eq_or_lt with rfl | lt
        · exact iff_of_false (fun a => a.2 (by rw [vm]; exact next 2 (by omega))) (by omega)
        · exact iff_of_false (fun a => a.2 (c3 _ (inner i i0 lt))) (by omega)
      · simp only [im, ite_false]
        exact iff_of_true (far 0 3 (by omega) (by omega)) (.inr (by omega)))
  refine ⟨_, m, anti, ?_, v0, vm, inner⟩
  obtain ⟨k, hk⟩ := even
  exact ⟨k - 1, by omega⟩

/-- Two nonadjacent vertices, one seeing the path exactly at its two ends and at the second vertex,
the other exactly at its two ends and at the second last vertex. -/
private def LeapOn (G : SimpleGraph V) (w : ℕ → V) (L : ℕ) (a b : V) : Prop :=
  Gᶜ.Adj a b ∧ (∀ i ≤ L, (G.Adj a (w i) ↔ i = 0 ∨ i = 1 ∨ i = L)) ∧
    ∀ i ≤ L, (G.Adj b (w i) ↔ i = 0 ∨ i + 1 = L ∨ i = L)

open scoped Classical in
/-- Let a stable set off an induced path of length at least five be complete to both ends and
contain no leap. The number of path edges complete to some member has the parity of the length. -/
private theorem some_parity (hG : IsBerge G) {w : ℕ → V} {L : ℕ} (h : Line G w L) {X : Set V}
    (stable : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) (five : 5 ≤ L) (off : ∀ i ≤ L, w i ∉ X)
    (c0 : FullTo G X (w 0)) (cL : FullTo G X (w L)) (some : X.Nonempty)
    (no : ∀ a ∈ X, ∀ b ∈ X, ¬LeapOn G w L a b) :
    ((Finset.range L).filter fun i => ∃ x ∈ X, G.Adj x (w i) ∧ G.Adj x (w (i + 1))).card % 2 =
      L % 2 := by
  obtain ⟨o, ho⟩ := some
  refine good_parity (fun i => ∃ x ∈ X, G.Adj x (w i)) _ (fun i ⟨x, hx, a, b⟩ =>
    ⟨⟨x, hx, a⟩, x, hx, b⟩) L ⟨o, ho, c0 o ho⟩ ⟨o, ho, cL o ho⟩ ?_
  intro s t st tl ps pt none
  have ne {x : V} (hx : x ∈ X) (i : ℕ) (hi : i ≤ L) : w i ≠ x := fun e => off i hi (e ▸ hx)
  by_cases share : ∃ x ∈ X, G.Adj x (w s) ∧ G.Adj x (w t)
  · obtain ⟨x, hx, a, b⟩ := share
    by_cases one : t = s + 1
    · subst one
      exact .inl ⟨rfl, x, hx, a, b⟩
    refine .inr ((h.segment st.le tl).even_of_close hG (by omega) (z := x)
      (fun i hi => ne hx _ (by omega)) fun i hi => ⟨fun c => ?_, ?_⟩)
    · by_contra! n
      exact none (s + i) (by omega) (by omega) ⟨x, hx, c.symm⟩
    · rintro (rfl | rfl)
      · exact a.symm
      · have : s + (t - s) = t := by omega
        simpa only [this] using b.symm
  · obtain ⟨x, hx, a⟩ := ps
    obtain ⟨y, hy, b⟩ := pt
    have xt : ¬G.Adj x (w t) := fun e => share ⟨x, hx, a, e⟩
    have ys : ¬G.Adj y (w s) := fun e => share ⟨y, hy, e, b⟩
    have xy : Gᶜ.Adj x y := ⟨fun e => xt (e ▸ b), stable x hx y hy⟩
    have s0 : 0 < s := Nat.pos_of_ne_zero fun e => ys (e ▸ c0 y hy)
    have tL : t < L := lt_of_le_of_ne tl fun e => xt (e ▸ cL x hx)
    have close (c : ℕ) (cl : c ≤ L) (cx : G.Adj x (w c)) (cy : G.Adj y (w c))
        (miss : ∀ i ≤ t - s, w (s + i) ≠ w c ∧ ¬G.Adj (w (s + i)) (w c)) : Even (t - s) := by
      refine (h.segment st.le tl).even_of_close_two hG xy cx.symm cy
        (fun i hi => ne hx _ (by omega)) (fun i hi => ne hy _ (by omega))
        (fun i hi => (miss i hi).1) (fun i hi => ?_) (fun i hi => ?_) fun i hi => (miss i hi).2
      · constructor
        · intro e
          by_contra i0
          rcases (show s + i ≤ t by omega).eq_or_lt with q | q
          · exact xt (q ▸ e.symm)
          · exact none (s + i) (by omega) q ⟨x, hx, e.symm⟩
        · rintro rfl
          exact a.symm
      · constructor
        · intro e
          by_contra i0
          rcases Nat.eq_zero_or_pos i with rfl | q
          · exact ys e.symm
          · exact none (s + i) (by omega) (by omega) ⟨y, hy, e.symm⟩
        · rintro rfl
          have : s + (t - s) = t := by omega
          simpa only [this] using b.symm
    by_cases s2 : 2 ≤ s
    · refine .inr (close 0 (by omega) (c0 x hx) (c0 y hy) fun i hi => ?_)
      have q := h 0 (s + i) (by omega) (by omega)
      exact ⟨q.1.symm, fun e => by have := q.2.mp e.symm; omega⟩
    by_cases t2 : t + 2 ≤ L
    · refine .inr (close L le_rfl (cL x hx) (cL y hy) fun i hi => ?_)
      have q := h (s + i) L (by omega) le_rfl
      exact ⟨q.1, fun e => by have := q.2.mp e; omega⟩
    have s1 : s = 1 := by omega
    have t1 : t + 1 = L := by omega
    refine (no x hx y hy ⟨xy, fun i hi => ⟨fun e => ?_, ?_⟩, fun i hi => ⟨fun e => ?_, ?_⟩⟩).elim
    · by_contra! n
      rcases (show i ≤ t by omega).eq_or_lt with q | q
      · exact xt (q ▸ e)
      · exact none i (by omega) q ⟨x, hx, e⟩
    · rintro (rfl | rfl | rfl)
      · exact c0 x hx
      · exact s1 ▸ a
      · exact cL x hx
    · by_contra! n
      by_cases q : i = s
      · exact ys (q ▸ e)
      · exact none i (by omega) (by omega) ⟨y, hy, e⟩
    · rintro (rfl | q | rfl)
      · exact c0 y hy
      · have : i = t := by omega
        exact this ▸ b
      · exact cL y hy

open scoped Classical in
/-- The number of indices below a bound satisfying a predicate. -/
private noncomputable def tally (Q : ℕ → Prop) (L : ℕ) : ℕ := ((Finset.range L).filter Q).card

private theorem tally_eq (Q : ℕ → Prop) (L : ℕ) [DecidablePred Q] :
    tally Q L = ((Finset.range L).filter Q).card := by
  unfold tally
  congr

/-- Counting over nonempty subsets: the numbers of indices good for every member of a subset add
up, modulo two, to the number of indices good for some member. -/
private theorem subset_count (E : V → ℕ → Prop) (L : ℕ) (X : Finset V) [DecidableEq V] :
    (∑ Z ∈ X.powerset.erase ∅, tally (fun i => ∀ x ∈ Z, E x i) L) % 2 =
      tally (fun i => ∃ x ∈ X, E x i) L % 2 := by
  classical
  have modsum (f g : ℕ → ℕ) (h : ∀ i, f i % 2 = g i % 2) :
      (∑ i ∈ Finset.range L, f i) % 2 = (∑ i ∈ Finset.range L, g i) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod (Finset.range L) 2 g]
    exact congrArg (· % 2) (Finset.sum_congr rfl fun i _ => h i)
  simp only [tally_eq, Finset.card_filter]
  rw [Finset.sum_comm]
  refine modsum _ _ fun i => ?_
  rw [← Finset.card_filter]
  let S := X.filter fun x => E x i
  have eq : ((X.powerset.erase ∅).filter fun Z => ∀ x ∈ Z, E x i) = S.powerset.erase ∅ := by
    ext Z
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      exact ⟨a, fun x hx => Finset.mem_filter.mpr ⟨b hx, c x hx⟩⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨a, fun x hx => (Finset.mem_filter.mp (b hx)).1⟩,
        fun x hx => (Finset.mem_filter.mp (b hx)).2⟩
  rw [eq, Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
  by_cases ex : ∃ x ∈ X, E x i
  · rw [ite_eq_left ex]
    obtain ⟨x, hx, e⟩ := ex
    have pos : S.card ≠ 0 := Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨hx, e⟩)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pos
    have := Nat.one_le_two_pow (n := k)
    rw [hk, Nat.succ_eq_add_one, pow_succ]
    omega
  · rw [ite_eq_right ex]
    have zero : S = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx e => ex ⟨x, hx, e⟩
    simp [zero]

/-- The edge from the given position of the path is complete to the set. -/
private def EdgeFull (G : SimpleGraph V) (w : ℕ → V) (X : Finset V) (i : ℕ) : Prop :=
  ∀ x ∈ X, G.Adj x (w i) ∧ G.Adj x (w (i + 1))

/-- **Stable sets.** A nonempty stable set off an induced path of odd length at least five, complete
to both ends and without a leap, is complete to an odd number of path edges. -/
private theorem stable_odd (hG : IsBerge G) {w : ℕ → V} {L : ℕ} (h : Line G w L) (odd : L % 2 = 1)
    (five : 5 ≤ L) (X : Finset V) (some : X.Nonempty) (stable : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (off : ∀ i ≤ L, w i ∉ X) (c0 : ∀ x ∈ X, G.Adj x (w 0)) (cL : ∀ x ∈ X, G.Adj x (w L))
    (no : ∀ a ∈ X, ∀ b ∈ X, ¬LeapOn G w L a b) : tally (EdgeFull G w X) L % 2 = 1 := by
  classical
  induction X using Finset.strongInduction with
  | H X ih =>
    have total := subset_count (fun x i => G.Adj x (w i) ∧ G.Adj x (w (i + 1))) L X
    have union : tally (fun i => ∃ x ∈ X, G.Adj x (w i) ∧ G.Adj x (w (i + 1))) L % 2 = 1 := by
      have := some_parity hG h (X := (X : Set V)) stable five off c0 cL some no
      rw [odd] at this
      rw [← this, tally_eq]
      congr!
    have sum : (∑ Z ∈ X.powerset.erase ∅, tally (EdgeFull G w Z) L) % 2 = 1 := total.trans union
    have mem : X ∈ X.powerset.erase ∅ :=
      Finset.mem_erase.mpr ⟨some.ne_empty, Finset.mem_powerset_self X⟩
    have part := Finset.sum_erase_add _ (fun Z => tally (EdgeFull G w Z) L) mem
    have each : ∀ Z ∈ (X.powerset.erase ∅).erase X, tally (EdgeFull G w Z) L % 2 = 1 := by
      intro Z hZ
      obtain ⟨ne, hZ⟩ := Finset.mem_erase.mp hZ
      obtain ⟨n0, sub⟩ := Finset.mem_erase.mp hZ
      have sub := Finset.mem_powerset.mp sub
      exact ih Z (sub.ssubset_of_ne ne) (Finset.nonempty_iff_ne_empty.mpr n0)
        (fun x hx y hy => stable x (sub hx) y (sub hy)) (fun i hi hz => off i hi (sub hz))
        (fun x hx => c0 x (sub hx)) (fun x hx => cL x (sub hx))
        fun a ha b hb => no a (sub ha) b (sub hb)
    have rest : (∑ Z ∈ (X.powerset.erase ∅).erase X, tally (EdgeFull G w Z) L) % 2 = 0 := by
      rw [Finset.sum_nat_mod, Finset.sum_congr rfl each, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem mem, Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
        Finset.card_powerset]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero some.card_pos.ne'
      have := Nat.one_le_two_pow (n := k)
      rw [hk, Nat.succ_eq_add_one, pow_succ]
      omega
    omega

/-- In a Berge graph, let two adjacent vertices see an induced path of positive length exactly at
its first and at its last vertex. Then the length is odd. -/
private theorem Line.odd_of_close_adj (hG : IsBerge G) {w : ℕ → V} {L : ℕ} (h : Line G w L)
    (one : 1 ≤ L) {x y : V} (yx : G.Adj y x) (ox : ∀ i ≤ L, w i ≠ x) (oy : ∀ i ≤ L, w i ≠ y)
    (sx : ∀ i ≤ L, (G.Adj (w i) x ↔ i = 0)) (sy : ∀ i ≤ L, (G.Adj (w i) y ↔ i = L)) : Odd L := by
  have e := (h.snoc oy sy).even_of_close hG (by omega) (z := x)
    (fun i hi => by
      by_cases il : i ≤ L
      · simpa only [il, ite_true] using ox i il
      · simpa only [il, ite_false] using yx.ne)
    (fun i hi => by
      by_cases il : i ≤ L
      · simp only [il, ite_true]
        exact (sx i il).trans ⟨fun e => .inl e, fun e => by omega⟩
      · simp only [il, ite_false]
        exact iff_of_true yx (by omega))
  obtain ⟨k, hk⟩ := e
  exact ⟨k - 1, by omega⟩

/-- Removing two members. Let every edge of the path complete to the rest `Y` be complete to the
rest and one of the two members, and let the counts for `Y`, for `Y` and the first, and for `Y` and
the second be odd. Then the count for the whole set is odd. -/
private theorem remove_two (w : ℕ → V) (L : ℕ) (A B Y X : Finset V) (ax : A ⊆ X) (bx : B ⊆ X)
    (ya : Y ⊆ A) (yb : Y ⊆ B) (cover : ∀ x ∈ X, x ∈ A ∨ x ∈ B)
    (some : ∀ i < L, EdgeFull G w Y i → EdgeFull G w A i ∨ EdgeFull G w B i)
    (oa : tally (EdgeFull G w A) L % 2 = 1) (ob : tally (EdgeFull G w B) L % 2 = 1)
    (oy : tally (EdgeFull G w Y) L % 2 = 1) : tally (EdgeFull G w X) L % 2 = 1 := by
  classical
  have union : (Finset.range L).filter (EdgeFull G w Y) =
      (Finset.range L).filter (EdgeFull G w A) ∪ (Finset.range L).filter (EdgeFull G w B) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨il, e⟩
      exact (some i il e).imp (fun f => ⟨il, f⟩) fun f => ⟨il, f⟩
    · rintro (⟨il, e⟩ | ⟨il, e⟩)
      · exact ⟨il, fun x hx => e x (ya hx)⟩
      · exact ⟨il, fun x hx => e x (yb hx)⟩
  have inter : (Finset.range L).filter (EdgeFull G w X) =
      (Finset.range L).filter (EdgeFull G w A) ∩ (Finset.range L).filter (EdgeFull G w B) := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨il, e⟩
      exact ⟨⟨il, fun x hx => e x (ax hx)⟩, il, fun x hx => e x (bx hx)⟩
    · rintro ⟨⟨il, a⟩, -, b⟩
      exact ⟨il, fun x hx => (cover x hx).elim (a x) (b x)⟩
  have sum := Finset.card_union_add_card_inter ((Finset.range L).filter (EdgeFull G w A))
    ((Finset.range L).filter (EdgeFull G w B))
  rw [tally_eq] at oa ob oy ⊢
  rw [← union, ← inter] at sum
  omega

/-- Every partition of the set into two nonempty parts is crossed by an edge. -/
private def Joined (H : SimpleGraph V) (S : Set V) : Prop :=
  ∀ A B : Set V, A.Nonempty → B.Nonempty → A ∪ B = S → Disjoint A B →
    ∃ x ∈ A, ∃ y ∈ B, H.Adj x y

private theorem Joined.preconnected {H : SimpleGraph V} {S : Set V} (h : Joined H S) :
    (H.induce S).Preconnected := by
  by_contra bad
  obtain ⟨x, y, no⟩ : ∃ x y : S, ¬(H.induce S).Reachable x y := by
    by_contra! all
    exact bad fun x y => all x y
  let A : Set V := {v | ∃ hv : v ∈ S, (H.induce S).Reachable x ⟨v, hv⟩}
  obtain ⟨u, ⟨hu, r⟩, v, ⟨hv, nv⟩, e⟩ := h A (S \ A) ⟨x.val, x.property, .refl _⟩
    ⟨y.val, y.property, fun ⟨_, r⟩ => no r⟩ (Set.union_sdiff_cancel fun v ⟨hv, _⟩ => hv)
    Set.disjoint_sdiff_right
  have step : (H.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := e
  exact nv ⟨hv, r.trans step.reachable⟩

/-- A set in which every vertex but one has a neighbour of smaller weight is joined. -/
private theorem joined_of_descent {H : SimpleGraph V} {S : Set V} {r : V} (rS : r ∈ S)
    (f : V → ℕ) (down : ∀ u ∈ S, u ≠ r → ∃ v ∈ S, H.Adj u v ∧ f v < f u) : Joined H S := by
  have go : ∀ A B : Set V, B.Nonempty → A ∪ B = S → Disjoint A B → r ∈ A →
      ∃ x ∈ A, ∃ y ∈ B, H.Adj x y := by
    intro A B hB un dis rA
    obtain ⟨n, ⟨u, uB, rfl⟩, least⟩ : ∃ n, (∃ u ∈ B, f u = n) ∧
        ∀ m < n, ¬∃ u ∈ B, f u = m := by
      classical
      have ex : ∃ n, ∃ u ∈ B, f u = n := ⟨_, hB.some, hB.some_mem, rfl⟩
      exact ⟨Nat.find ex, Nat.find_spec ex, fun m hm => Nat.find_min ex hm⟩
    obtain ⟨v, vS, uv, lt⟩ := down u (un ▸ Or.inr uB)
      (fun e => Set.disjoint_left.mp dis rA (e ▸ uB))
    rw [← un] at vS
    rcases vS with vA | vB
    · exact ⟨v, vA, u, uB, uv.symm⟩
    · exact (least _ lt ⟨v, vB, rfl⟩).elim
  intro A B hA hB un dis
  have rS' := rS
  rw [← un] at rS'
  rcases rS' with rA | rB
  · exact go A B hB un dis rA
  · obtain ⟨x, hx, y, hy, e⟩ := go B A hA (by rw [Set.union_comm]; exact un) dis.symm rB
    exact ⟨y, hy, x, hx, e.symm⟩

/-- A connected graph with a nonedge has two nonadjacent vertices, each removable without
disconnecting it, that are removable together or have a common neighbour. -/
private theorem two_removable {W : Type*} [Finite W] {H : SimpleGraph W} (conn : H.Preconnected)
    (miss : ∃ u v, u ≠ v ∧ ¬H.Adj u v) : ∃ x y, x ≠ y ∧ ¬H.Adj x y ∧ Joined H {v | v ≠ x} ∧
      Joined H {v | v ≠ y} ∧ (Joined H {v | v ≠ x ∧ v ≠ y} ∨ ∃ c, H.Adj x c ∧ H.Adj c y) := by
  classical
  obtain ⟨p, q, pq, npq⟩ := miss
  have closer (r u : W) (ne : u ≠ r) : ∃ v, H.Adj u v ∧ H.dist v r < H.dist u r := by
    obtain ⟨w, hw⟩ := (conn u r).exists_walk_length_eq_dist
    cases w with
    | nil => exact (ne rfl).elim
    | @cons _ v _ e t =>
      refine ⟨v, e, ?_⟩
      have := H.dist_le t
      rw [Walk.length_cons] at hw
      omega
  have : Nonempty (W × W) := ⟨p, q⟩
  obtain ⟨⟨r, a⟩, top⟩ := Finite.exists_max fun z : W × W => H.dist z.1 z.2
  have top (u v : W) : H.dist u v ≤ H.dist r a := top (u, v)
  have two : 2 ≤ H.dist r a := by
    obtain ⟨z, pz, lt⟩ := closer q p pq
    have zq : z ≠ q := fun e => npq (e ▸ pz)
    obtain ⟨z', _, lt'⟩ := closer q z zq
    have := top p q
    omega
  have ra : r ≠ a := by
    rintro rfl
    rw [SimpleGraph.dist_self] at two
    omega
  have nra : ¬H.Adj a r := fun e => by
    have := H.dist_le (Walk.cons e.symm Walk.nil)
    rw [Walk.length_cons, Walk.length_nil] at this
    omega
  have remA : Joined H {v | v ≠ a} := by
    refine joined_of_descent (r := r) ra (fun v => H.dist v r) fun u hu ur => ?_
    obtain ⟨v, uv, lt⟩ := closer r u ur
    refine ⟨v, ?_, uv, lt⟩
    rintro rfl
    have := top u r
    rw [H.dist_comm (u := v)] at lt
    omega
  have remR : Joined H {v | v ≠ r} := by
    refine joined_of_descent (r := a) ra.symm (fun v => H.dist v a) fun u hu ua => ?_
    obtain ⟨v, uv, lt⟩ := closer a u ua
    refine ⟨v, ?_, uv, lt⟩
    rintro rfl
    have := top u a
    omega
  by_cases both : Joined H {v | v ≠ a ∧ v ≠ r}
  · exact ⟨a, r, ra.symm, nra, remA, remR, .inl both⟩
  unfold Joined at both
  push Not at both
  obtain ⟨A, B, hA, hB, un, dis, apart⟩ := both
  have inA {v : W} (hv : v ∈ A) : v ≠ a ∧ v ≠ r := by
    have : v ∈ A ∪ B := Or.inl hv
    rwa [un] at this
  have inB {v : W} (hv : v ∈ B) : v ≠ a ∧ v ≠ r := by
    have : v ∈ A ∪ B := Or.inr hv
    rwa [un] at this
  have side {v : W} (va : v ≠ a) (vr : v ≠ r) : v ∈ A ∨ v ∈ B := by
    have : v ∈ A ∪ B := by rw [un]; exact ⟨va, vr⟩
    exact this
  -- the far vertex sees each part
  have sees (P Q : Set W) (hP : P.Nonempty) (inP : ∀ v ∈ P, v ≠ a ∧ v ≠ r)
      (inQ : ∀ v ∈ Q, v ≠ a ∧ v ≠ r) (cov : ∀ v, v ≠ a → v ≠ r → v ∈ P ∨ v ∈ Q)
      (d : Disjoint P Q) (no : ∀ x ∈ P, ∀ y ∈ Q, ¬H.Adj x y) : ∃ v ∈ P, H.Adj a v := by
    obtain ⟨x, hx, y, hy, e⟩ := remR P (insert a Q) hP ⟨a, Or.inl rfl⟩
      (by
        ext v
        constructor
        · rintro (h | rfl | h)
          · exact (inP v h).2
          · exact ra.symm
          · exact (inQ v h).2
        · intro vr
          by_cases va : v = a
          · exact Or.inr (Or.inl va)
          · exact (cov v va vr).imp id Or.inr)
      (Set.disjoint_left.mpr fun v hv h => h.elim (fun e => (inP v hv).1 e)
        fun h => Set.disjoint_left.mp d hv h)
    rcases hy with rfl | hy
    · exact ⟨x, hx, e.symm⟩
    · exact (no x hx y hy e).elim
  obtain ⟨s, sA, as⟩ := sees A B hA (fun _ => inA) (fun _ => inB) (fun _ => side) dis apart
  obtain ⟨t, tB, at'⟩ := sees B A hB (fun _ => inB) (fun _ => inA)
    (fun _ va vr => (side va vr).symm) dis.symm fun x hx y hy e => apart y hy x hx e.symm
  obtain ⟨x, xA, farA⟩ := Set.exists_max_image A (fun v => H.dist v r) A.toFinite hA
  obtain ⟨y, yB, farB⟩ := Set.exists_max_image B (fun v => H.dist v r) B.toFinite hB
  have xy : x ≠ y := fun e => Set.disjoint_left.mp dis xA (e ▸ yB)
  have base (u : W) (ur : u ≠ r) (ua : u ≠ a) : ∃ v, H.Adj u v ∧ H.dist v r < H.dist u r ∧
      v ≠ a ∧ v ≠ x ∧ v ≠ y := by
    obtain ⟨v, uv, lt⟩ := closer r u ur
    refine ⟨v, uv, lt, ?_, ?_, ?_⟩
    · rintro rfl
      have := top u r
      rw [H.dist_comm (u := v)] at lt
      omega
    · rintro rfl
      rcases side ua ur with h | h
      · have : H.dist u r ≤ H.dist v r := farA u h
        omega
      · exact apart v xA u h uv.symm
    · rintro rfl
      rcases side ua ur with h | h
      · exact apart u h v yB uv
      · have : H.dist u r ≤ H.dist v r := farB u h
        omega
  let f (v : W) : ℕ := if v = a then H.dist r a + 1 else H.dist v r
  have fa (v : W) (va : v ≠ a) : f v < f a := by
    simp only [f, va, ite_false, ite_true]
    have := top v r
    omega
  have rem (S : Set W) (rS : r ∈ S) (keep : ∀ v, v ≠ a → v ≠ x → v ≠ y → v ∈ S)
      (first : ∃ v ∈ S, v ≠ a ∧ H.Adj a v) : Joined H S := by
    refine joined_of_descent rS f fun u hu ur => ?_
    by_cases ua : u = a
    · obtain ⟨v, vS, va, e⟩ := first
      rw [ua]
      exact ⟨v, vS, e, fa v va⟩
    · obtain ⟨v, uv, lt, va, vx, vy⟩ := base u ur ua
      refine ⟨v, keep v va vx vy, uv, ?_⟩
      simpa only [f, va, ua, ite_false] using lt
  refine ⟨x, y, xy, apart x xA y yB, ?_, ?_, ?_⟩
  · exact rem _ (inA xA).2.symm (fun v _ vx _ => vx)
      ⟨t, fun e => Set.disjoint_left.mp dis xA (e ▸ tB), (inB tB).1, at'⟩
  · exact rem _ (inB yB).2.symm (fun v _ _ vy => vy)
      ⟨s, fun e => Set.disjoint_left.mp dis (e ▸ sA) yB, (inA sA).1, as⟩
  · by_cases other : ∃ v, v ≠ x ∧ v ≠ y ∧ H.Adj a v
    · obtain ⟨v, vx, vy, e⟩ := other
      exact .inl (rem _ ⟨(inA xA).2.symm, (inB yB).2.symm⟩ (fun v _ vx vy => ⟨vx, vy⟩)
        ⟨v, ⟨vx, vy⟩, e.ne.symm, e⟩)
    · push Not at other
      have sx : s = x := by
        by_contra n
        exact other s n (fun e => Set.disjoint_left.mp dis (e ▸ sA) yB) as
      have ty : t = y := by
        by_contra n
        exact other t (fun e => Set.disjoint_left.mp dis xA (e ▸ tB)) n at'
      have ax : H.Adj a x := by rw [← sx]; exact as
      have ay : H.Adj a y := by rw [← ty]; exact at'
      exact .inr ⟨a, ax.symm, ay⟩

/-- The same for a finite set of vertices. -/
private theorem two_removable_in {H : SimpleGraph V} {X : Set V} (fin : X.Finite)
    (conn : (H.induce X).Preconnected) (miss : ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ ¬H.Adj u v) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ¬H.Adj x y ∧ (H.induce {v | v ∈ X ∧ v ≠ x}).Preconnected ∧
      (H.induce {v | v ∈ X ∧ v ≠ y}).Preconnected ∧
      ((H.induce {v | v ∈ X ∧ v ≠ x ∧ v ≠ y}).Preconnected ∨ ∃ c ∈ X, H.Adj x c ∧ H.Adj c y) := by
  have : Finite X := fin.to_subtype
  have carry {P : V → Prop} (h : Joined (H.induce X) {v | P v.val}) :
      (H.induce {v | v ∈ X ∧ P v}).Preconnected := by
    refine Joined.preconnected fun A B ⟨a, ha⟩ ⟨b, hb⟩ un dis => ?_
    have inX {v : V} (hv : v ∈ A ∪ B) : v ∈ X ∧ P v := by rwa [un] at hv
    obtain ⟨x, hx, y, hy, e⟩ := h {v | v.val ∈ A} {v | v.val ∈ B}
      ⟨⟨a, (inX (Or.inl ha)).1⟩, ha⟩ ⟨⟨b, (inX (Or.inr hb)).1⟩, hb⟩
      (by
        ext v
        constructor
        · exact fun hv => (inX (v := v.val) hv).2
        · intro hv
          have : v.val ∈ A ∪ B := by rw [un]; exact ⟨v.property, hv⟩
          exact this)
      (Set.disjoint_left.mpr fun v hv hv' => Set.disjoint_left.mp dis hv hv')
    exact ⟨x, hx, y, hy, e⟩
  obtain ⟨u, hu, v, hv, uv, nuv⟩ := miss
  obtain ⟨x, y, xy, nxy, j1, j2, j3⟩ := two_removable conn
    ⟨⟨u, hu⟩, ⟨v, hv⟩, fun e => uv (congrArg Subtype.val e), nuv⟩
  have val {z w : X} : z ≠ w ↔ z.val ≠ w.val := by rw [Ne, Ne, Subtype.ext_iff]
  refine ⟨x, x.property, y, y.property, val.mp xy, nxy, carry (P := fun v => v ≠ x.val) ?_,
    carry (P := fun v => v ≠ y.val) ?_, ?_⟩
  · simpa only [val] using j1
  · simpa only [val] using j2
  · rcases j3 with j | ⟨c, a, b⟩
    · exact .inl (carry (P := fun v => v ≠ x.val ∧ v ≠ y.val) (by simpa only [val] using j))
    · exact .inr ⟨c, c.property, a, b⟩

/-- A vertex misses one member of a set and is adjacent to all others. -/
private def Miss (G : SimpleGraph V) (X : Finset V) (x v : V) : Prop :=
  ¬G.Adj x v ∧ ∀ z ∈ X, z ≠ x → G.Adj z v

/-- An induced antipath inside a set, with given ends. -/
private structure Anti (G : SimpleGraph V) (X : Finset V) (x y : V) (u : ℕ → V) (q : ℕ) :
    Prop where
  line : Line Gᶜ u q
  first : u 0 = x
  last : u q = y
  mem : ∀ k ≤ q, u k ∈ X

private theorem Anti.sees_first {X : Finset V} {x y v : V} {u : ℕ → V} {q : ℕ}
    (a : Anti G X x y u q) (m : Miss G X x v) (off : v ∉ X) (k : ℕ) (hk : k ≤ q) :
    Gᶜ.Adj (u k) v ↔ k = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · exact iff_of_true ⟨fun e => off (e ▸ a.mem 0 hk), by rw [a.first]; exact m.1⟩ rfl
  · refine iff_of_false (fun e => e.2 (m.2 _ (a.mem k hk) fun h => ?_)) (by omega)
    exact (a.line 0 k pos hk).1 (a.first.trans h.symm)

private theorem Anti.sees_last {X : Finset V} {x y v : V} {u : ℕ → V} {q : ℕ}
    (a : Anti G X x y u q) (m : Miss G X y v) (off : v ∉ X) (k : ℕ) (hk : k ≤ q) :
    Gᶜ.Adj (u k) v ↔ k = q := by
  rcases hk.eq_or_lt with rfl | lt
  · exact iff_of_true ⟨fun e => off (e ▸ a.mem _ le_rfl), by rw [a.last]; exact m.1⟩ rfl
  · refine iff_of_false (fun e => e.2 (m.2 _ (a.mem k hk) fun h => ?_)) (by omega)
    exact (a.line k q lt le_rfl).1 (h.trans a.last.symm)

/-- **Anticonnected sets.** A nonempty anticonnected set off an induced path of odd length at least
five, complete to both ends and without a leap, is complete to an odd number of path edges. -/
private theorem complete_odd (hG : IsBerge G) {w : ℕ → V} {L : ℕ} (h : Line G w L)
    (odd : L % 2 = 1) (five : 5 ≤ L) (X : Finset V) (some : X.Nonempty)
    (conn : ((Gᶜ).induce (X : Set V)).Preconnected) (off : ∀ i ≤ L, w i ∉ X)
    (c0 : ∀ x ∈ X, G.Adj x (w 0)) (cL : ∀ x ∈ X, G.Adj x (w L))
    (no : ∀ a ∈ X, ∀ b ∈ X, ¬LeapOn G w L a b) : tally (EdgeFull G w X) L % 2 = 1 := by
  classical
  induction X using Finset.strongInduction with
  | H X ih =>
    by_cases stable : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y
    · exact stable_odd hG h odd five X some stable off c0 cL no
    push Not at stable
    obtain ⟨u₀, hu₀, v₀, hv₀, uv⟩ := stable
    obtain ⟨x, hx, y, hy, xy, nxy, cx, cy, both⟩ := two_removable_in (H := Gᶜ) X.finite_toSet
      conn ⟨u₀, hu₀, v₀, hv₀, uv.ne, fun e => e.2 uv⟩
    have hx : x ∈ X := hx
    have hy : y ∈ X := hy
    have smaller (Z : Finset V) (ZX : Z ⊂ X) (ne : Z.Nonempty)
        (cz : ((Gᶜ).induce (Z : Set V)).Preconnected) : tally (EdgeFull G w Z) L % 2 = 1 :=
      ih Z ZX ne cz (fun i hi hz => off i hi (ZX.subset hz)) (fun v hv => c0 v (ZX.subset hv))
        (fun v hv => cL v (ZX.subset hv)) fun a ha b hb => no a (ZX.subset ha) b (ZX.subset hb)
    have ox : tally (EdgeFull G w (X.erase x)) L % 2 = 1 := by
      refine smaller _ (Finset.erase_ssubset hx) ⟨y, Finset.mem_erase.mpr ⟨xy.symm, hy⟩⟩ ?_
      have : ((X.erase x : Finset V) : Set V) = {v | v ∈ (X : Set V) ∧ v ≠ x} := by
        ext v
        simp only [Finset.mem_coe, Finset.mem_erase, Set.mem_ofPred_eq]
        tauto
      rw [this]
      exact cx
    have oy : tally (EdgeFull G w (X.erase y)) L % 2 = 1 := by
      refine smaller _ (Finset.erase_ssubset hy) ⟨x, Finset.mem_erase.mpr ⟨xy, hx⟩⟩ ?_
      have : ((X.erase y : Finset V) : Set V) = {v | v ∈ (X : Set V) ∧ v ≠ y} := by
        ext v
        simp only [Finset.mem_coe, Finset.mem_erase, Set.mem_ofPred_eq]
        tauto
      rw [this]
      exact cy
    by_contra even
    have far (m n : ℕ) (hm : m ≤ L) (hn : n ≤ L) (d : m + 1 < n ∨ n + 1 < m) :
        Gᶜ.Adj (w m) (w n) := by
      rcases d with d | d
      · have t := h m n (by omega) hn
        exact ⟨t.1, fun e => by have := t.2.mp e; omega⟩
      · have t := h n m (by omega) hm
        exact ⟨t.1.symm, fun e => by have := t.2.mp e.symm; omega⟩
    have near (m n : ℕ) (hm : m ≤ L) (hn : n ≤ L) (d : n = m + 1 ∨ m = n + 1) :
        G.Adj (w m) (w n) := by
      rcases d with d | d
      · exact (h m n (by omega) hn).2.mpr d
      · exact ((h n m (by omega) hm).2.mpr d).symm
    -- an edge complete to all members but one, with an end missing that member
    have find (z : V) (o : tally (EdgeFull G w (X.erase z)) L % 2 = 1) :
        ∃ i k, i ≤ L ∧ k ≤ L ∧ (k = i + 1 ∨ i = k + 1) ∧ Miss G X z (w i) ∧
          ∀ v ∈ X, v ≠ z → G.Adj v (w k) := by
      obtain ⟨i, il, e, ne⟩ : ∃ i, i < L ∧ EdgeFull G w (X.erase z) i ∧ ¬EdgeFull G w X i := by
        by_contra! all
        have same : tally (EdgeFull G w X) L = tally (EdgeFull G w (X.erase z)) L := by
          rw [tally_eq, tally_eq]
          exact congrArg Finset.card (Finset.filter_congr fun i hi =>
            ⟨fun f v hv => f v (Finset.mem_of_mem_erase hv), all i (Finset.mem_range.mp hi)⟩)
        exact even (by rw [same]; exact o)
      have rest (v : V) (hv : v ∈ X) (vz : v ≠ z) := e v (Finset.mem_erase.mpr ⟨vz, hv⟩)
      by_cases a : G.Adj z (w i)
      · refine ⟨i + 1, i, by omega, by omega, .inr rfl, ⟨fun b => ne fun v hv => ?_, ?_⟩, ?_⟩
        · by_cases vz : v = z
          · rw [vz]
            exact ⟨a, b⟩
          · exact rest v hv vz
        · exact fun v hv vz => (rest v hv vz).2
        · exact fun v hv vz => (rest v hv vz).1
      · exact ⟨i, i + 1, by omega, by omega, .inl rfl, ⟨a, fun v hv vz => (rest v hv vz).1⟩,
          fun v hv vz => (rest v hv vz).2⟩
    obtain ⟨i, i', hi, hi', ii, mi, fi⟩ := find x ox
    obtain ⟨j, j', hj, hj', jj, mj, fj⟩ := find y oy
    have full {v : V} (f : ∀ z ∈ X, G.Adj z v) {u : ℕ → V} {q : ℕ} (a : Anti G X x y u q)
        (k : ℕ) (hk : k ≤ q) : ¬Gᶜ.Adj (u k) v := fun e => e.2 (f _ (a.mem k hk))
    have away {u : ℕ → V} {q : ℕ} (a : Anti G X x y u q) (m : ℕ) (hm : m ≤ L) (k : ℕ)
        (hk : k ≤ q) : u k ≠ w m := fun e => off m hm (e ▸ a.mem k hk)
    have pos {u : ℕ → V} {q : ℕ} (a : Anti G X x y u q) : 1 ≤ q := by
      refine Nat.pos_of_ne_zero fun e => xy ?_
      subst e
      exact a.first.symm.trans a.last
    -- two far vertices, one missing each end
    have apart {u : ℕ → V} {q : ℕ} (a : Anti G X x y u q) (m n : ℕ) (hm : m ≤ L) (hn : n ≤ L)
        (mm : Miss G X x (w m)) (mn : Miss G X y (w n)) (d : m + 1 < n ∨ n + 1 < m) : Odd q :=
      a.line.odd_of_close_adj hG.compl (pos a) (far n m hn hm d.symm) (away a m hm) (away a n hn)
        (a.sees_first mm (off m hm)) (a.sees_last mn (off n hn))
    -- two consecutive vertices, one missing each end
    have close {u : ℕ → V} {q : ℕ} (a : Anti G X x y u q) (m n : ℕ) (hm : m ≤ L) (hn : n ≤ L)
        (mm : Miss G X x (w m)) (mn : Miss G X y (w n)) (d : n = m + 1 ∨ m = n + 1) :
        Even q := by
      have wrap (c : ℕ) (hc : c ≤ L) (f : ∀ z ∈ X, G.Adj z (w c)) (cm : Gᶜ.Adj (w c) (w m))
          (nc : Gᶜ.Adj (w n) (w c)) : Even q :=
        a.line.even_of_close_two hG.compl (by rw [compl_compl]; exact near m n hm hn d) cm nc
          (away a m hm) (away a n hn) (away a c hc) (a.sees_first mm (off m hm))
          (a.sees_last mn (off n hn)) (full f a)
      by_cases low : 2 ≤ m ∧ 2 ≤ n
      · exact wrap 0 (by omega) c0 (far 0 m (by omega) hm (by omega))
          (far n 0 hn (by omega) (by omega))
      · exact wrap L le_rfl cL (far L m le_rfl hm (by omega)) (far n L hn le_rfl (by omega))
    have para {u : ℕ → V} {q : ℕ} (a : Anti G X x y u q) : Odd q := by
      by_cases d : i + 1 < j ∨ j + 1 < i
      · exact apart a i j hi hj mi mj d
      have ij : i ≠ j := by
        rintro rfl
        exact mj.1 (mi.2 y hy xy.symm)
      have i'j : i' ≠ j := by
        rintro rfl
        exact mj.1 (fi y hy xy.symm)
      have j'i : j' ≠ i := by
        rintro rfl
        exact mi.1 (fj x hx xy)
      by_cases xi : G.Adj x (w i')
      · by_cases yj : G.Adj y (w j')
        · have fi' : ∀ z ∈ X, G.Adj z (w i') := fun z hz => by
            by_cases e : z = x
            · exact e ▸ xi
            · exact fi z hz e
          have fj' : ∀ z ∈ X, G.Adj z (w j') := fun z hz => by
            by_cases e : z = y
            · exact e ▸ yj
            · exact fj z hz e
          have long := a.line.snoc (away a j hj) (a.sees_last mj (off j hj))
          have e := long.even_of_close_two hG.compl (x := w i) (y := w i') (c := w j')
            (by rw [compl_compl]; exact near i i' hi hi' ii)
            (far j' i hj' hi (by omega)) (far i' j' hi' hj' (by omega))
            (fun k hk => by
              by_cases kq : k ≤ q
              · simpa only [kq, ite_true] using away a i hi k kq
              · simpa only [kq, ite_false] using (near j i hj hi (by omega)).ne)
            (fun k hk => by
              by_cases kq : k ≤ q
              · simpa only [kq, ite_true] using away a i' hi' k kq
              · simpa only [kq, ite_false] using (far j i' hj hi' (by omega)).1)
            (fun k hk => by
              by_cases kq : k ≤ q
              · simpa only [kq, ite_true] using away a j' hj' k kq
              · simpa only [kq, ite_false] using (near j j' hj hj' jj).ne)
            (fun k hk => by
              by_cases kq : k ≤ q
              · simpa only [kq, ite_true] using a.sees_first mi (off i hi) k kq
              · simp only [kq, ite_false]
                exact iff_of_false (fun e => e.2 (near j i hj hi (by omega))) (by omega))
            (fun k hk => by
              by_cases kq : k ≤ q
              · simp only [kq, ite_true]
                exact iff_of_false (full fi' a k kq) (by omega)
              · simp only [kq, ite_false]
                exact iff_of_true (far j i' hj hi' (by omega)) (by omega))
            (fun k hk => by
              by_cases kq : k ≤ q
              · simpa only [kq, ite_true] using full fj' a k kq
              · simp only [kq, ite_false]
                exact fun e => e.2 (near j j' hj hj' jj))
          obtain ⟨k, hk⟩ := e
          exact ⟨k - 1, by omega⟩
        · exact apart a i j' hi hj' mi ⟨yj, fj⟩ (by omega)
      · exact apart a i' j hi' hj ⟨xi, fi⟩ mj (by omega)
    obtain ⟨u, q, a⟩ : ∃ u q, Anti G X x y u q := by
      obtain ⟨u, q, u0, uq, line⟩ := shortest_seq (conn ⟨x, hx⟩ ⟨y, hy⟩)
      exact ⟨fun k => (u k).val, q, fun k l kl lq =>
        ⟨fun e => (line k l kl lq).1 (Subtype.ext e), (line k l kl lq).2⟩,
        congrArg Subtype.val u0, congrArg Subtype.val uq, fun k _ => (u k).property⟩
    have oq := para a
    rcases both with both | ⟨c, hc, xc, cy'⟩
    swap
    · have short : Anti G X x y (fun k => if k = 0 then x else if k = 1 then c else y) 2 := by
        refine ⟨fun k l kl l2 => ?_, by simp, by simp, fun k hk => ?_⟩
        · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
              (k = 0 ∧ l = 1) ∨ (k = 0 ∧ l = 2) ∨ (k = 1 ∧ l = 2) := by omega
          · exact ⟨xc.ne, iff_of_true xc rfl⟩
          · exact ⟨xy, iff_of_false nxy (by omega)⟩
          · exact ⟨cy'.ne, iff_of_true cy' rfl⟩
        · split_ifs
          · exact hx
          · exact hc
          · exact hy
      obtain ⟨k, hk⟩ := para short
      omega
    have q3 : 3 ≤ q := by
      obtain ⟨k, hk⟩ := oq
      by_contra lt
      have q1 : q = 1 := by omega
      subst q1
      have e := (a.line 0 1 (by omega) le_rfl).2.mpr rfl
      rw [a.first, a.last] at e
      exact nxy e
    have oY : tally (EdgeFull G w ((X.erase x).erase y)) L % 2 = 1 := by
      refine smaller _ ((Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hx))
        ⟨u 1, Finset.mem_erase.mpr ⟨fun e => ?_, Finset.mem_erase.mpr ⟨fun e => ?_,
          a.mem 1 (by omega)⟩⟩⟩ ?_
      · exact (a.line 1 q (by omega) le_rfl).1 (e.trans a.last.symm)
      · exact (a.line 0 1 (by omega) (by omega)).1 (a.first.trans e.symm)
      · have : (((X.erase x).erase y : Finset V) : Set V) =
            {v | v ∈ (X : Set V) ∧ v ≠ x ∧ v ≠ y} := by
          ext v
          simp only [Finset.mem_coe, Finset.mem_erase, Set.mem_ofPred_eq]
          tauto
        rw [this]
        exact both
    refine even (remove_two w L (X.erase x) (X.erase y) ((X.erase x).erase y) X
      (Finset.erase_subset _ _) (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      (fun v hv => ?_) (fun v hv => ?_) (fun m mL e => ?_) ox oy oY)
    · simp only [Finset.mem_erase] at hv ⊢
      exact ⟨hv.1, hv.2.2⟩
    · by_cases vx : v = x
      · exact .inr (Finset.mem_erase.mpr ⟨fun e => xy (vx.symm.trans e), hv⟩)
      · exact .inl (Finset.mem_erase.mpr ⟨vx, hv⟩)
    have rest (v : V) (hv : v ∈ X) (vx : v ≠ x) (vy : v ≠ y) :=
      e v (Finset.mem_erase.mpr ⟨vy, Finset.mem_erase.mpr ⟨vx, hv⟩⟩)
    have notBoth (n : ℕ) (hn : n = m ∨ n = m + 1) : G.Adj x (w n) ∨ G.Adj y (w n) := by
      by_contra! none
      have others (v : V) (hv : v ∈ X) (vx : v ≠ x) (vy : v ≠ y) : G.Adj v (w n) := by
        rcases hn with rfl | rfl
        · exact (rest v hv vx vy).1
        · exact (rest v hv vx vy).2
      have ev : Even q := a.line.even_of_close hG.compl (by omega) (away a n (by omega))
        fun k hk => by
          constructor
          · intro co
            by_contra! mid
            refine co.2 (others _ (a.mem k hk) (fun f => ?_) fun f => ?_)
            · exact (a.line 0 k (by omega) hk).1 (a.first.trans f.symm)
            · exact (a.line k q (by omega) le_rfl).1 (f.trans a.last.symm)
          · rintro (rfl | rfl)
            · exact ⟨away a n (by omega) 0 hk, by rw [a.first]; exact none.1⟩
            · exact ⟨away a n (by omega) _ hk, by rw [a.last]; exact none.2⟩
      exact (Nat.not_even_iff_odd.mpr oq) ev
    have miss (z z' : V) (zz : (z = x ∧ z' = y) ∨ (z = y ∧ z' = x))
        (bad : ¬EdgeFull G w (X.erase z') m) :
        ∃ n, (n = m ∨ n = m + 1) ∧ Miss G X z (w n) := by
      by_contra! none
      refine bad fun v hv => ?_
      obtain ⟨vz', hv⟩ := Finset.mem_erase.mp hv
      by_cases vz : v = z
      · subst vz
        have get (n : ℕ) (hn : n = m ∨ n = m + 1) : G.Adj v (w n) := by
          by_contra na
          refine none n hn ⟨na, fun t ht tv => ?_⟩
          by_cases tz : t = z'
          · rcases zz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [tz]
              exact (notBoth n hn).resolve_left na
            · rw [tz]
              exact (notBoth n hn).resolve_right na
          · have r : G.Adj t (w m) ∧ G.Adj t (w (m + 1)) := by
              rcases zz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact rest t ht tv tz
              · exact rest t ht tz tv
            rcases hn with rfl | rfl
            · exact r.1
            · exact r.2
        exact ⟨get m (.inl rfl), get (m + 1) (.inr rfl)⟩
      · rcases zz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact rest v hv vz vz'
        · exact rest v hv vz' vz
    by_contra! neither
    obtain ⟨n, hn, mn⟩ := miss x y (.inl ⟨rfl, rfl⟩) neither.2
    obtain ⟨n', hn', mn'⟩ := miss y x (.inr ⟨rfl, rfl⟩) neither.1
    have nn : n ≠ n' := by
      rintro rfl
      exact mn'.1 (mn.2 y hy xy.symm)
    exact (Nat.not_even_iff_odd.mpr oq)
      (close a n n' (by omega) (by omega) mn mn' (by omega))

end OddPath

/-- **Odd paths with complete ends** (Roussel and Rubio). Take a Berge graph $G$, a finite set $X$
of its vertices that is empty or connected in the complement of $G$, and an induced path
$p_0, \dots, p_L$ of $G$ with $L$ odd and no vertex in $X$, such that $p_0$ and $p_L$ are adjacent
to every vertex of $X$. Then at least one of the following holds:

* for some $i < L$, both $p_i$ and $p_{i+1}$ are adjacent to every vertex of $X$;
* $L = 3$, and for some odd $m$ the complement of $G$ has an induced path with $m$ edges from $p_1$
  to $p_2$ whose inner vertices all lie in $X$;
* $L \ge 5$, and $X$ contains two distinct vertices $a$ and $b$, not adjacent in $G$, such that the
  neighbours of $a$ on the path are exactly $p_0$, $p_1$ and $p_L$, and those of $b$ are exactly
  $p_0$, $p_{L-1}$ and $p_L$.

The source assumes that $G$ is finite; here $G$ may be infinite as long as $X$ is finite.

Source: M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*,
2.1 (p. 5 of arXiv:math/0212070v1; published in Annals of Mathematics 164 (2006), 51–229), which
credits the lemma to F. Roussel and P. Rubio, *About skew partitions in minimal imperfect graphs*,
J. Combin. Theory Ser. B 83 (2001), 171–190. -/
theorem IsBerge.odd_path_attachment {V : Type*} {G : SimpleGraph V} (hG : IsBerge G) {X : Set V}
    (fin : X.Finite) (conn : ((Gᶜ).induce X).Preconnected) {L : ℕ}
    (p : pathGraph (L + 1) ↪g G) (odd : Odd L) (off : ∀ i, p i ∉ X)
    (first : ∀ x ∈ X, G.Adj x (p 0)) (last : ∀ x ∈ X, G.Adj x (p (Fin.last L))) :
    (∃ i j : Fin (L + 1), j.val = i.val + 1 ∧ ∀ x ∈ X, G.Adj x (p i) ∧ G.Adj x (p j)) ∨
    (L = 3 ∧ ∃ (m : ℕ) (q : pathGraph (m + 1) ↪g Gᶜ), Odd m ∧
      (∃ i j : Fin (L + 1), i.val = 1 ∧ j.val = 2 ∧ q 0 = p i ∧ q (Fin.last m) = p j) ∧
      ∀ k : Fin (m + 1), 0 < k.val → k.val < m → q k ∈ X) ∨
    (5 ≤ L ∧ ∃ a ∈ X, ∃ b ∈ X, Gᶜ.Adj a b ∧
      (∀ i, G.Adj a (p i) ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = L) ∧
      ∀ i, G.Adj b (p i) ↔ i.val = 0 ∨ i.val + 1 = L ∨ i.val = L) := by
  rcases eq_or_ne L 1 with rfl | one
  · exact .inl ⟨0, Fin.last 1, rfl, fun x hx => ⟨first x hx, last x hx⟩⟩
  have three : 3 ≤ L := by
    obtain ⟨k, hk⟩ := odd
    omega
  let w (i : ℕ) : V := if h : i < L + 1 then p ⟨i, h⟩ else p 0
  have wv (i : ℕ) (h : i < L + 1) : w i = p ⟨i, h⟩ := dite_eq_left h
  have line : OddPath.Line G w L := fun i j ij jL => by
    rw [wv i (by omega), wv j (by omega)]
    refine ⟨fun e => ?_, ?_⟩
    · have := congrArg Fin.val (p.injective e)
      dsimp only at this
      omega
    · rw [p.map_adj_iff, pathGraph_adj]
      dsimp only
      omega
  have w0 : w 0 = p 0 := wv 0 (by omega)
  have wL : w L = p (Fin.last L) := wv L (by omega)
  have offw : ∀ i ≤ L, w i ∉ X := fun i hi => by rw [wv i (by omega)]; exact off _
  have c0 : ∀ x ∈ X, G.Adj x (w 0) := fun x hx => by rw [w0]; exact first x hx
  have cL : ∀ x ∈ X, G.Adj x (w L) := fun x hx => by rw [wL]; exact last x hx
  by_cases edge : ∃ i < L, ∀ x ∈ X, G.Adj x (w i) ∧ G.Adj x (w (i + 1))
  · obtain ⟨i, hi, e⟩ := edge
    refine .inl ⟨⟨i, by omega⟩, ⟨i + 1, by omega⟩, rfl, fun x hx => ?_⟩
    rw [← wv i, ← wv (i + 1)]
    exact e x hx
  push Not at edge
  refine .inr ?_
  rcases three.eq_or_lt with rfl | lt
  · obtain ⟨u, m, anti, om, u0, um, mid⟩ := OddPath.length_three hG line conn offw c0 cL
      fun i hi ab => by
        obtain ⟨x, hx, e⟩ := edge i hi
        exact e (ab.1 x hx) (ab.2 x hx)
    obtain ⟨q, hq⟩ := OddPath.path_of_seq u m anti
    refine .inl ⟨rfl, m, q, om, ⟨⟨1, by omega⟩, ⟨2, by omega⟩, rfl, rfl, ?_, ?_⟩, fun k a b => ?_⟩
    · rw [hq, ← wv 1]
      exact u0
    · rw [hq, ← wv 2]
      exact um
    · rw [hq]
      exact mid k a b
  have five : 5 ≤ L := by
    obtain ⟨k, hk⟩ := odd
    omega
  refine .inr ⟨five, ?_⟩
  by_contra noleap
  have some : X.Nonempty := by
    obtain ⟨x, hx, _⟩ := edge 0 (by omega)
    exact ⟨x, hx⟩
  have count := OddPath.complete_odd hG line (Nat.odd_iff.mp odd) five fin.toFinset
    (fin.toFinset_nonempty.mpr some) (by rw [fin.coe_toFinset]; exact conn)
    (fun i hi h => offw i hi (fin.mem_toFinset.mp h))
    (fun x hx => c0 x (fin.mem_toFinset.mp hx)) (fun x hx => cL x (fin.mem_toFinset.mp hx))
    fun a ha b hb leap => noleap ⟨a, fin.mem_toFinset.mp ha, b, fin.mem_toFinset.mp hb, leap.1,
      fun i => by
        have := leap.2.1 i.val (Nat.le_of_lt_succ i.isLt)
        rwa [wv i.val i.isLt] at this,
      fun i => by
        have := leap.2.2 i.val (Nat.le_of_lt_succ i.isLt)
        rwa [wv i.val i.isLt] at this⟩
  classical
  rw [OddPath.tally_eq] at count
  obtain ⟨i, hi⟩ : ((Finset.range L).filter (OddPath.EdgeFull G w fin.toFinset)).Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨il, e⟩ := Finset.mem_filter.mp hi
  obtain ⟨x, hx, f⟩ := edge i (Finset.mem_range.mp il)
  obtain ⟨a, b⟩ := e x (fin.mem_toFinset.mpr hx)
  exact f a b

end SimpleGraph
