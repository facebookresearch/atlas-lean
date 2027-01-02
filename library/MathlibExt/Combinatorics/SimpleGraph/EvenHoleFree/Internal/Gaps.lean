/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Ring

/-!
# Counting the neighbours of a vertex on a hole

A hole is given by two paths between two of its vertices `p` and `q`, apart from each other
(`IsArcPair`). In an even-hole-free graph, let `x` and `y` be nonadjacent neighbours, off the hole,
of a vertex apart from the hole, with `x` adjacent to `p` and `y` to `q`. Then `x` has at most one
other neighbour on the hole, next to `p`, or `y` has at most one other neighbour on the hole, next
to `q` (`IsArcPair.simple_or`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

open Classical in
/-- If any two consecutive elements of a list satisfying `P` have an even number of elements between
them, and the first and last elements satisfy `P`, then the length of the list and the number of its
elements satisfying `P` have the same parity. -/
private theorem List.even_length_add_countP {α : Type*} (P : α → Prop) (n : ℕ) :
    ∀ (c : α) (L : List α),
    L.length = n → P c → (∀ d, (c :: L).getLast? = some d → P d) →
    (∀ L₁ c' M d L₂, c :: L = L₁ ++ c' :: (M ++ d :: L₂) → P c' → P d → (∀ m ∈ M, ¬ P m) →
      Even M.length) → Even ((c :: L).length + (c :: L).countP P) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro c L rfl hc hl hg
    by_cases h : ∃ v ∈ L, P v
    · obtain ⟨M, d, L', rfl, hd, hM⟩ := List.exists_first h
      have h1 := hg [] c M d L' rfl hc hd hM
      have h2 :=
        ih L'.length (by simp only [List.length_append, List.length_cons]; omega) d L' rfl hd
        (fun e he ↦ hl e (by rw [← he]; simp [List.getLast?_cons, List.getLast?_append]))
        (fun L₁ c' M' d' L₂ h3 ↦ hg (c :: M ++ L₁) c' M' d' L₂ (by rw [h3]; simp))
      have h3 : M.countP P = 0 := by
        rw [List.countP_eq_zero]; intro m hm; simpa using hM m hm
      rw [Nat.even_iff] at h1 h2 ⊢
      rw [List.countP_cons_of_pos (by simpa using hc), List.countP_append, h3]
      simp only [List.length_append, List.length_cons] at h2 ⊢
      omega
    · push Not at h
      cases L with
      | nil => simp [hc]
      | cons d L =>
        obtain ⟨T, e, hT⟩ := List.exists_snoc (l := d :: L) (by simp)
        exact absurd (hl e (by rw [hT]; simp [List.getLast?_cons, List.getLast?_append]))
          (h e (by rw [hT]; simp))

open Classical in
private theorem List.countP_or_of_disjoint {α : Type*} (P Q R : α → Prop)
    (hR : ∀ v, R v ↔ P v ∨ Q v) (L : List α) (h : ∀ v ∈ L, P v → ¬ Q v) :
    L.countP R = L.countP P + L.countP Q := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1 := h a (by simp)
    have h2 := ih fun v hv ↦ h v (List.mem_cons_of_mem _ hv)
    by_cases hP : P a
    · rw [List.countP_cons_of_pos (by simp [hR, hP]), List.countP_cons_of_pos (by simp [hP]),
        List.countP_cons_of_neg (by simp [h1 hP]), h2]; omega
    · by_cases hQ : Q a
      · rw [List.countP_cons_of_pos (by simp [hR, hQ]), List.countP_cons_of_neg (by simp [hP]),
          List.countP_cons_of_pos (by simp [hQ]), h2]; omega
      · rw [List.countP_cons_of_neg (by simp [hR, hP, hQ]), List.countP_cons_of_neg (by simp [hP]),
          List.countP_cons_of_neg (by simp [hQ]), h2]

/- Two paths `p :: (A ++ [q])` and `p :: (B ++ [q])` between two vertices `p` and `q` which are
apart, with nonempty insides `A` and `B` apart from each other. Together they form a hole. -/
structure IsArcPair (G : SimpleGraph V) (p q : V) (A B : List V) : Prop where
  hpq : G.Apart [p] [q]
  iA : G.IndList (p :: (A ++ [q]))
  iB : G.IndList (p :: (B ++ [q]))
  AB : G.Apart A B
  hA : A ≠ []
  hB : B ≠ []

namespace IsArcPair

variable {p q : V} {A B : List V}

theorem symm (K : G.IsArcPair p q A B) : G.IsArcPair q p A.reverse B.reverse where
  hpq := K.hpq.symm
  iA := by simpa using K.iA.reverse
  iB := by simpa using K.iB.reverse
  AB := Apart.reverse_left.2 (Apart.reverse_right.2 K.AB)
  hA := by simpa using K.hA
  hB := by simpa using K.hB

theorem swap (K : G.IsArcPair p q A B) : G.IsArcPair p q B A :=
  ⟨K.hpq, K.iB, K.iA, K.AB.symm, K.hB, K.hA⟩

private theorem odd (hG : G.EvenHoleFree) (K : G.IsArcPair p q A B) : Odd (A.length + B.length) :=
  hG.two_arms K.iA.tail K.iB.tail (PathLink.of_append (A := [p]) K.iA (by simp) (by simp))
    (PathLink.of_append (A := [p]) K.iB (by simp) (by simp)) K.hB K.AB

/-- The hole without the vertex `p`. -/
private theorem without_p (K : G.IsArcPair p q A B) : G.IndList (A ++ q :: B.reverse) := by
  have h1 : G.IndList (A ++ [q]) := K.iA.tail
  have h2 : G.PathLink [q] B.reverse := by
    have := (PathLink.of_append (A := B) (B := [q]) K.iB.tail K.hB (by simp)).reverse
    simpa using this
  have := (h2.append_left (Apart.reverse_right.2 K.AB)).glue h1
    (IndList.left (l₂ := [q]) K.iB.tail).reverse
  simpa using this

/-- The hole without the neighbour of `p` on the second path. -/
private theorem without_b (K : G.IsArcPair p q A B) :
    G.IndList (p :: (A ++ q :: B.tail.reverse)) := by
  obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil K.hB
  have h1 := K.without_p
  have h2 : G.IndList (A ++ q :: B'.reverse) := by
    have : A ++ q :: (b :: B').reverse = (A ++ q :: B'.reverse) ++ [b] := by simp
    rw [this] at h1; exact h1.left
  obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil K.hA
  have h3 := IndList.cons_cons.1 (show G.IndList (p :: a :: (A' ++ [q])) from K.iA)
  have h4 := IndList.cons_cons.1 (show G.IndList (p :: b :: (B' ++ [q])) from K.iB)
  refine IndList.cons_cons.2 ⟨h3.1, ?_, h2⟩
  rw [List.tail_cons]
  have h5 := Apart.append_right.1 h3.2.1
  exact Apart.append_right.2 ⟨h5.1, Apart.cons_right.2 ⟨h5.2,
    Apart.reverse_right.2 (Apart.append_right.1 h4.2.1).1⟩⟩

private theorem without_a (K : G.IsArcPair p q A B) :
    G.IndList (A.tail ++ q :: B.reverse ++ [p]) := by
  have := K.swap.without_b.reverse
  simpa using this

open Classical in
/-- Let `P` hold for `p`, for a vertex of the hole other than `p` and its neighbour on the first
path, and for one other than `p` and its neighbour on the second path. If paths of the hole between
consecutive vertices satisfying `P` have an even number of inner vertices, then an odd number of
vertices of the hole satisfies `P`. -/
private theorem odd_count (hG : G.EvenHoleFree) (K : G.IsArcPair p q A B) (P : V → Prop) (hp : P p)
    (h₁ : ∃ v ∈ A ++ q :: B.tail, P v) (h₂ : ∃ v ∈ A.tail ++ q :: B, P v)
    (hg : ∀ c M d, G.IndList (c :: (M ++ [d])) → (∀ v ∈ c :: (M ++ [d]), v ∈ p :: q :: (A ++ B)) →
      P c → P d → (∀ m ∈ M, ¬ P m) → Even M.length) :
    Odd ((p :: (A ++ q :: B.reverse)).countP P) := by
  have key := List.even_length_add_countP P _ p ((A ++ q :: B.reverse) ++ [p]) rfl hp (by
    intro d hd
    rw [← List.cons_append, List.getLast?_append] at hd
    simp only [List.getLast?_singleton, Option.some_or, Option.some.injEq] at hd
    exact hd ▸ hp) (by
    intro L₁ c M d L₂ h hc hd hM
    have mem : ∀ v ∈ c :: (M ++ [d]), v ∈ p :: q :: (A ++ B) := by
      intro v hv
      have : v ∈ p :: ((A ++ q :: B.reverse) ++ [p]) := by
        rw [h]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
        tauto
      simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false]
        at this ⊢; tauto
    refine hg c M d ?_ mem hc hd hM
    rcases L₂.eq_nil_or_concat with rfl | ⟨L₂, e, rfl⟩
    · -- the last vertex is the second copy of `p`
      have h3 : p :: (A ++ q :: B.reverse) ++ [p] = (L₁ ++ c :: M) ++ [d] := by
        have : p :: (A ++ q :: B.reverse) ++ [p] = p :: ((A ++ q :: B.reverse) ++ [p]) := by simp
        rw [this, h]; simp
      obtain ⟨h4, h5⟩ := List.append_inj' h3 rfl
      have h5 : p = d := by simpa using h5
      subst h5
      cases L₁ with
      | nil =>
        rw [List.nil_append, List.cons_eq_cons] at h4
        obtain ⟨v, hv, hPv⟩ := h₁
        refine absurd hPv (hM v ?_)
        rw [← h4.2]
        have : v ∈ B.tail → v ∈ B := List.mem_of_mem_tail
        simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hv ⊢; tauto
      | cons f L₁ =>
        rw [List.cons_append, List.cons_eq_cons] at h4
        obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil K.hA
        cases L₁ with
        | nil =>
          rw [List.nil_append, List.cons_append, List.cons_eq_cons] at h4
          obtain ⟨v, hv, hPv⟩ := h₂
          refine absurd hPv (hM v ?_)
          rw [← h4.2.2]; simpa using hv
        | cons g L₁ =>
          rw [List.cons_append, List.cons_append, List.cons_eq_cons] at h4
          have i := K.without_a
          rw [List.tail_cons, h4.2.2] at i
          have i : G.IndList (L₁ ++ (c :: (M ++ [p]))) := by simpa using i
          exact i.right
    · have h3 : p :: (A ++ q :: B.reverse) ++ [p] = (L₁ ++ c :: (M ++ d :: L₂)) ++ [e] := by
        have : p :: (A ++ q :: B.reverse) ++ [p] = p :: ((A ++ q :: B.reverse) ++ [p]) := by simp
        rw [this, h]; simp
      obtain ⟨h4, -⟩ := List.append_inj' h3 rfl
      cases L₁ with
      | cons f L₁ =>
        rw [List.cons_append, List.cons_eq_cons] at h4
        have i := K.without_p
        rw [h4.2, show c :: (M ++ d :: L₂) = c :: (M ++ [d]) ++ L₂ by simp] at i
        exact i.right.left
      | nil =>
        rcases L₂.eq_nil_or_concat with rfl | ⟨L₂, g, rfl⟩
        · -- the vertex `d` is the neighbour of `p` on the second path
          obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil K.hB
          have h5 : (p :: (A ++ q :: B'.reverse)) ++ [b] = (c :: M) ++ [d] := by simpa using h4
          obtain ⟨h6, -⟩ := List.append_inj' h5 rfl
          rw [List.cons_eq_cons] at h6
          obtain ⟨v, hv, hPv⟩ := h₁
          refine absurd hPv (hM v ?_)
          rw [← h6.2]
          simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.tail_cons] at hv ⊢
          tauto
        · obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil K.hB
          have h5 : (p :: (A ++ q :: B'.reverse)) ++ [b] = (c :: (M ++ d :: L₂)) ++ [g] := by
            simpa using h4
          obtain ⟨h6, -⟩ := List.append_inj' h5 rfl
          have i := K.without_b
          rw [List.tail_cons, h6, show c :: (M ++ d :: L₂) = c :: (M ++ [d]) ++ L₂ by simp] at i
          exact i.left)
  have h1 := K.odd hG
  rw [Nat.odd_iff] at h1 ⊢
  rw [Nat.even_iff, ← List.cons_append, List.countP_append, List.countP_cons_of_pos (a := p)
    (l := []) (by simpa using hp)] at key
  simp only [List.length_append, List.length_cons, List.length_reverse, List.length_nil,
    List.countP_nil] at key
  omega

/- The vertex `x` is adjacent to no vertex of the hole formed by the paths `p :: (A ++ [q])` and
`p :: (B ++ [q])` other than `p` and the first vertex of `A`, or other than `p` and the first vertex
of `B`. -/
def _root_.SimpleGraph.SeesOneArc (G : SimpleGraph V) (x q : V) (A B : List V) : Prop :=
  (∀ v ∈ A.tail ++ q :: B, ¬ G.Adj x v) ∨ ∀ v ∈ A ++ q :: B.tail, ¬ G.Adj x v

open Classical in
private theorem odd_count_adj (hG : G.EvenHoleFree) (K : G.IsArcPair p q A B) {x : V}
    (hxp : G.Adj x p) (hx : ∀ v ∈ p :: q :: (A ++ B), v ≠ x) (hs : ¬ G.SeesOneArc x q A B) :
    Odd ((p :: (A ++ q :: B.reverse)).countP fun v ↦ G.Adj x v) := by
  rw [SeesOneArc, not_or] at hs
  push Not at hs
  refine K.odd_count hG _ hxp hs.2 hs.1 fun c M d i m hc hd hM ↦ ?_
  cases M with
  | nil => simp
  | cons e M =>
    refine hG.even_length i (by simp) hc hd fun a ha v hv ↦ ?_
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨(hx v (m v (List.mem_cons_of_mem _ (List.mem_append_left _ hv)))).symm, hM v hv⟩

/- Let `x` and `y` be two nonadjacent neighbours, not on a hole through `p` and `q`, of a vertex `z`
apart from this hole, with `x` adjacent to `p` and `y` adjacent to `q`. Then `x` has at most one
other neighbour on the hole, next to `p`, or `y` has at most one other neighbour on the hole, next
to `q`. -/
theorem simple_or (hG : G.EvenHoleFree) (K : G.IsArcPair p q A B) {x y z : V} (xp : G.Adj x p)
    (yq : G.Adj y q) (zx : G.Adj z x) (zy : G.Adj z y) (xy : G.Apart [x] [y])
    (hz : G.Apart [z] (p :: q :: (A ++ B))) (hx : ∀ v ∈ p :: q :: (A ++ B), v ≠ x)
    (hy : ∀ v ∈ p :: q :: (A ++ B), v ≠ y) :
    G.SeesOneArc x q A B ∨ G.SeesOneArc y p A.reverse B.reverse := by
  classical
  by_contra! hs
  have hne := K.hA
  obtain ⟨hs₁, hs₂⟩ := hs
  have dis : ∀ v ∈ p :: q :: (A ++ B), G.Adj x v → ¬ G.Adj y v := fun v hv h h' ↦
    hG.not_adj_two zx zy xy (hz.mono (fun _ h ↦ h) (by simpa using hv)) h.symm h'.symm
  have o1 := K.odd_count_adj hG xp hx hs₁
  have o2 := K.symm.odd_count_adj hG yq (fun v hv ↦ hy v (by
    simp only [List.mem_cons, List.mem_append, List.mem_reverse] at hv ⊢; tauto)) hs₂
  have perm : (q :: (A.reverse ++ p :: B.reverse.reverse)).Perm (p :: (A ++ q :: B.reverse)) := by
    rw [List.reverse_reverse, List.perm_iff_count]
    intro v
    simp only [List.count_cons, List.count_append, List.count_reverse]
    omega
  rw [perm.countP_eq] at o2
  have mixed : ∀ {x y : V}, G.Adj z x → G.Adj z y → G.Apart [x] [y] →
      (∀ v ∈ p :: q :: (A ++ B), v ≠ x) → (∀ v ∈ p :: q :: (A ++ B), v ≠ y) →
      (∀ v ∈ p :: q :: (A ++ B), G.Adj x v → ¬ G.Adj y v) → ∀ c M d, G.IndList (c :: (M ++ [d])) →
      (∀ v ∈ c :: (M ++ [d]), v ∈ p :: q :: (A ++ B)) → G.Adj x c → G.Adj y d →
      (∀ m ∈ M, ¬ (G.Adj x m ∨ G.Adj y m)) → Even M.length := by
    intro x y zx zy xy hx hy dis c M d i m hc hd hM
    have hxd : ¬ G.Adj x d := fun h ↦ dis d (m d (by simp)) h hd
    have hyc : ¬ G.Adj y c := dis c (m c (by simp)) hc
    have := hG.odd_cycle (A := [z]) trivial (B := [x]) trivial (C := (c :: (M ++ [d])) ++ [y])
      (PathLink.glue ⟨c :: M, d, y, [], by simp, rfl, hd.symm, fun v hv a ha ↦ by
        obtain rfl := List.mem_singleton.1 ha
        refine ⟨hy v (m v (by rcases List.mem_cons.1 hv with rfl | h <;> simp [*])), fun h ↦ ?_⟩
        rcases List.mem_cons.1 hv with rfl | hv
        exacts [hyc h.symm, hM v hv (.inr h.symm)], by simp⟩ i trivial)
      (PathLink.singleton_iff.2 ⟨zx, by simp⟩)
      (PathLink.append_right (PathLink.singleton_iff.2 ⟨hc, fun a ha v hv ↦ by
        obtain rfl := List.mem_singleton.1 ha
        refine ⟨(hx v (m v (List.mem_cons_of_mem _ hv))).symm, ?_⟩
        rcases List.mem_append.1 hv with h | h
        exacts [fun h' ↦ hM v h (.inl h'), List.mem_singleton.1 h ▸ hxd]⟩) xy)
      (PathLink.append_left (PathLink.singleton_iff.2 ⟨zy.symm, by simp⟩)
        (hz.mono (fun _ h ↦ h) m).symm)
    rw [Nat.odd_iff] at this
    rw [Nat.even_iff]
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have o3 := K.odd_count hG (fun v ↦ G.Adj x v ∨ G.Adj y v) (.inl xp) ⟨q, by simp, .inr yq⟩
    ⟨q, by simp, .inr yq⟩ (by
    intro c M d i m hc hd hM
    have same : ∀ x, (∀ v ∈ p :: q :: (A ++ B), v ≠ x) → G.Adj x c → G.Adj x d →
        (∀ m ∈ M, ¬ G.Adj x m) → Even M.length := by
      intro x hx hc hd hM
      cases M with
      | nil => simp
      | cons e M =>
        refine hG.even_length i (by simp) hc hd fun a ha v hv ↦ ?_
        obtain rfl := List.mem_singleton.1 ha
        exact ⟨(hx v (m v (List.mem_cons_of_mem _ (List.mem_append_left _ hv)))).symm, hM v hv⟩
    rcases hc with hc | hc <;> rcases hd with hd | hd
    · exact same x hx hc hd fun m hm h ↦ hM m hm (.inl h)
    · exact mixed zx zy xy hx hy dis c M d i m hc hd hM
    · exact mixed zy zx xy.symm hy hx (fun v hv h h' ↦ dis v hv h' h) c M d i m hc hd
        fun m hm h ↦ hM m hm h.symm
    · exact same y hy hc hd fun m hm h ↦ hM m hm (.inr h))
  rw [List.countP_or_of_disjoint _ _ _ (fun v ↦ Iff.rfl) _ (fun v hv ↦ dis v (by
    simp only [List.mem_cons, List.mem_append, List.mem_reverse] at hv ⊢; tauto))] at o3
  rw [Nat.odd_iff] at o1 o2 o3
  omega

end IsArcPair

end SimpleGraph
