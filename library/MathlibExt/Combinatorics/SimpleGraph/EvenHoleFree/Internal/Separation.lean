/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.ListPath

/-!
# The legs of a pyramid are separated

In an even-hole-free graph, a path apart from the apex of a pyramid, from the triangle vertex of the
third leg and from the inside of this leg does not join the insides of the first two legs
(`IsCrossing.false`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace PathLink

variable {A B C : List V}

theorem left_part (h : G.PathLink A (B ++ C)) (hB : B ≠ []) : G.PathLink A B ∧ G.Apart A C := by
  obtain ⟨l, a, b, l', rfl, h0, h1, h2, h3⟩ := h
  obtain ⟨b', B, rfl⟩ := List.exists_cons_of_ne_nil hB
  rw [List.cons_append, List.cons_eq_cons] at h0
  obtain ⟨rfl, rfl⟩ := h0
  rw [← List.cons_append, Apart.append_right] at h2
  rw [Apart.append_right] at h3
  exact ⟨⟨l, a, b', B, rfl, rfl, h1, h2.1, h3.1⟩, Apart.append_left.2 ⟨h2.2, h3.2⟩⟩

theorem right_part (h : G.PathLink (A ++ B) C) (hB : B ≠ []) : G.PathLink B C ∧ G.Apart A C := by
  have h' := h.reverse
  rw [List.reverse_append] at h'
  obtain ⟨h1, h2⟩ := h'.left_part (by simpa using hB)
  exact ⟨by simpa using h1.reverse, by simpa using h2.symm⟩

private theorem adj_getLast_head (h : G.PathLink A B) (hA : A ≠ []) (hB : B ≠ []) :
    G.Adj (A.getLast hA) (B.head hB) := by
  obtain ⟨l, a, b, l', rfl, rfl, h1, -⟩ := h
  simpa using h1

end PathLink

/- A pyramid with apex `z`, legs `x₁ … t₁`, `x₂ … t₂` and `x₃ … t₃` (the last one is `x₃ :: N`),
and a path `J`, apart from `z` and from `t₃`, whose first vertex has a neighbour strictly inside
the first leg and whose last vertex has a neighbour strictly inside the second leg, no other vertex
of `J` having such neighbours, and which is apart from the inside of the third leg. -/
structure IsCrossing (G : SimpleGraph V) (z x₁ t₁ x₂ t₂ x₃ : V) (M₁ M₂ N J : List V) : Prop where
  i₁ : G.IndList (x₁ :: (M₁ ++ [t₁]))
  i₂ : G.IndList (x₂ :: (M₂ ++ [t₂]))
  i₃ : G.IndList (x₃ :: N)
  iJ : G.IndList J
  z₁ : G.PathLink [z] (x₁ :: (M₁ ++ [t₁]))
  z₂ : G.PathLink [z] (x₂ :: (M₂ ++ [t₂]))
  z₃ : G.PathLink [z] (x₃ :: N)
  l₁₂ : G.PathLink (x₁ :: (M₁ ++ [t₁])) (x₂ :: (M₂ ++ [t₂])).reverse
  l₁₃ : G.PathLink (x₁ :: (M₁ ++ [t₁])) (x₃ :: N).reverse
  l₂₃ : G.PathLink (x₂ :: (M₂ ++ [t₂])) (x₃ :: N).reverse
  zJ : G.Apart [z] J
  JN : G.Apart J N
  J₃ : N = [] → G.Apart J [x₃]
  first : ∃ j J', J = j :: J' ∧ (∃ v ∈ M₁, G.Adj j v) ∧ G.Apart J' M₁
  last : ∃ j J', J = J' ++ [j] ∧ (∃ v ∈ M₂, G.Adj j v) ∧ G.Apart J' M₂
  d₁ : ∀ j ∈ J, j ∉ M₁
  d₂ : ∀ j ∈ J, j ∉ M₂

namespace IsCrossing

variable {z x₁ t₁ x₂ t₂ x₃ : V} {M₁ M₂ N J : List V}

private theorem swap (h : G.IsCrossing z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J) :
    G.IsCrossing z x₂ t₂ x₁ t₁ x₃ M₂ M₁ N J.reverse where
  i₁ := h.i₂
  i₂ := h.i₁
  i₃ := h.i₃
  iJ := h.iJ.reverse
  z₁ := h.z₂
  z₂ := h.z₁
  z₃ := h.z₃
  l₁₂ := by
    have := h.l₁₂.reverse
    rwa [List.reverse_reverse] at this
  l₁₃ := h.l₂₃
  l₂₃ := h.l₁₃
  zJ := by simpa using h.zJ
  JN := by simpa using h.JN
  J₃ := fun hN ↦ by simpa using h.J₃ hN
  first := by
    obtain ⟨j, J', rfl, h1, h2⟩ := h.last
    exact ⟨j, J'.reverse, by simp, h1, by simpa using h2⟩
  last := by
    obtain ⟨j, J', rfl, h1, h2⟩ := h.first
    exact ⟨j, J'.reverse, by simp, h1, by simpa using h2⟩
  d₁ := by simpa using h.d₂
  d₂ := by simpa using h.d₁

/-- The basic nonadjacencies between the vertices of the pyramid. -/
private theorem basic (h : G.IsCrossing z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J) :
    (G.Adj z x₁ ∧ G.Adj z x₂ ∧ G.Adj z x₃) ∧
    (G.Apart [z] (M₁ ++ [t₁]) ∧ G.Apart [z] (M₂ ++ [t₂]) ∧ G.Apart [z] N) ∧
    G.Adj t₁ t₂ ∧ (G.Apart (x₁ :: M₁) (x₂ :: (M₂ ++ [t₂])) ∧ G.Apart [t₁] (x₂ :: M₂)) ∧
    G.Apart (x₁ :: M₁) (x₃ :: N) ∧ G.Apart (x₂ :: M₂) (x₃ :: N) ∧
    G.PathLink [t₁] (x₃ :: N).reverse ∧ G.PathLink [t₂] (x₃ :: N).reverse := by
  have h1 := PathLink.singleton_iff.1 h.z₁
  have h2 := PathLink.singleton_iff.1 h.z₂
  have h3 := PathLink.singleton_iff.1 h.z₃
  have e₁ : x₁ :: (M₁ ++ [t₁]) = (x₁ :: M₁) ++ [t₁] := by simp
  have e₂ : x₂ :: (M₂ ++ [t₂]) = (x₂ :: M₂) ++ [t₂] := by simp
  obtain ⟨h4, h5⟩ := (e₁ ▸ h.l₁₂).right_part (by simp)
  obtain ⟨h6, h7⟩ := (e₁ ▸ h.l₁₃).right_part (by simp)
  obtain ⟨h8, h9⟩ := (e₂ ▸ h.l₂₃).right_part (by simp)
  have h10 : (x₂ :: (M₂ ++ [t₂])).reverse = t₂ :: (x₂ :: M₂).reverse := by simp
  rw [h10] at h4
  have h11 := PathLink.singleton_iff.1 h4
  exact ⟨⟨h1.1, h2.1, h3.1⟩, ⟨h1.2, h2.2, h3.2⟩, h11.1,
    ⟨Apart.reverse_right.1 h5, Apart.reverse_right.1 h11.2⟩,
    Apart.reverse_right.1 h7, Apart.reverse_right.1 h9, h6, h8⟩

/-- No vertex of the path equals `x₁`, `x₂`, `x₃`, `t₁` or `t₂`. -/
private theorem ne (h : G.IsCrossing z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J) {j : V} (hj : j ∈ J) :
    j ≠ x₁ ∧ j ≠ x₂ ∧ j ≠ x₃ ∧ j ≠ t₁ ∧ j ≠ t₂ := by
  obtain ⟨⟨h1, h2, h3⟩, -, -, -, -, -, h4, h5⟩ := h.basic
  have hz := (h.zJ z (by simp) j hj).2
  have key : ∀ t, G.PathLink [t] (x₃ :: N).reverse → j ≠ t := by
    rintro t ht rfl
    have h6 := ht.adj_getLast_head (by simp) (by simp)
    simp only [List.getLast_singleton, List.head_reverse] at h6
    by_cases hN : N = []
    · subst hN
      exact (h.J₃ rfl j hj x₃ (by simp)).2 (by simpa using h6)
    · rw [List.getLast_cons hN] at h6
      exact (h.JN j hj _ (List.getLast_mem hN)).2 h6
  exact ⟨fun h' ↦ hz (h' ▸ h1), fun h' ↦ hz (h' ▸ h2), fun h' ↦ hz (h' ▸ h3), key _ h4, key _ h5⟩

/-- The part of a leg from its first vertex to the neighbour of `j` nearest to the apex. -/
private theorem exists_upper {x j : V} {M : List V} (hj : ∃ v ∈ M, G.Adj j v) (hM : j ∉ M)
    (hx : j ≠ x) :
    ∃ U W : List V, x :: M = U ++ W ∧ G.PathLink U [j] ∧ U ≠ [] := by
  obtain ⟨A, p, B, h1, h2, h3⟩ := List.exists_first (l := x :: M) (p := fun v ↦ G.Adj j v) (by
    obtain ⟨v, hv, h⟩ := hj; exact ⟨v, by simp [hv], h⟩)
  refine ⟨A ++ [p], B, by simp [h1], ⟨A, p, j, [], rfl, rfl, h2.symm, ?_, by simp⟩, by simp⟩
  intro a ha b hb
  obtain rfl := List.mem_singleton.1 hb
  refine ⟨?_, fun h ↦ h3 a ha h.symm⟩
  rintro rfl
  have : a ∈ x :: M := by rw [h1]; simp [ha]
  rcases List.mem_cons.1 this with h | h
  · exact hx h
  · exact hM h

/-- The part of a leg from the neighbour of `j` nearest to the triangle to the triangle. -/
private theorem exists_lower {t j : V} {M : List V} (hj : ∃ v ∈ M, G.Adj j v) (hM : j ∉ M)
    (ht : j ≠ t) :
    ∃ D W : List V, M ++ [t] = W ++ D ∧ G.PathLink D.reverse [j] ∧ D ≠ [] := by
  obtain ⟨A, p, B, h1, h2, h3⟩ := List.exists_last (l := M ++ [t]) (p := fun v ↦ G.Adj j v) (by
    obtain ⟨v, hv, h⟩ := hj; exact ⟨v, by simp [hv], h⟩)
  refine ⟨p :: B, A, h1, ⟨B.reverse, p, j, [], by simp, rfl, h2.symm, ?_, by simp⟩, by simp⟩
  intro a ha b hb
  obtain rfl := List.mem_singleton.1 hb
  have ha := List.mem_reverse.1 ha
  refine ⟨?_, fun h ↦ h3 a ha h.symm⟩
  rintro rfl
  have : a ∈ M ++ [t] := by rw [h1]; simp [ha]
  rcases List.mem_append.1 this with h | h
  · exact hM h
  · exact ht (List.mem_singleton.1 h)

/- A vertex apart from `z` is adjacent to at most one of two nonadjacent neighbours of `z`. -/
theorem _root_.SimpleGraph.EvenHoleFree.not_adj_two (hG : G.EvenHoleFree) {x x' j : V}
    (hx : G.Adj z x) (hx' : G.Adj z x') (hxx : G.Apart [x] [x']) (hj : G.Apart [z] [j])
    (h : G.Adj j x) : ¬ G.Adj j x' := by
  intro h'
  have h1 := hxx x (by simp) x' (by simp)
  have h2 := hj z (by simp) j (by simp)
  rcases hG.not_square hx h.symm h' hx'.symm h2.1 h1.1 with h3 | h3
  · exact h2.2 h3
  · exact h1.2 h3

/- A path cannot join the first vertex of a leg of at least three vertices to the triangle vertex of
the same leg, when it is apart from the inside of that leg, from another leg and from the apex. -/
theorem _root_.SimpleGraph.EvenHoleFree.no_own_end (hG : G.EvenHoleFree) {x t : V}
    {M Q L : List V} (iP : G.IndList (x :: (M ++ [t]))) (iL : G.IndList L) (iQ : G.IndList Q)
    (zP : G.PathLink [z] (x :: (M ++ [t]))) (zL : G.PathLink [z] L)
    (PL : G.PathLink (x :: (M ++ [t])) L.reverse) (xQ : G.PathLink [x] Q) (Qt : G.PathLink Q [t])
    (QM : G.Apart Q M) (QL : G.Apart Q L) (zQ : G.Apart [z] Q) (hM : M ≠ []) : False := by
  have h0 := hG.even_legs iP iL zP zL PL
  have e : x :: (M ++ [t]) = (x :: M) ++ [t] := by simp
  obtain ⟨tL, xL⟩ := (e ▸ PL).right_part (by simp)
  have zt : G.Apart [z] [t] := by
    have := (PathLink.singleton_iff.1 zP).2
    rw [Apart.append_right] at this; exact this.2
  have xt : G.Apart [x] [t] := by
    obtain ⟨m, M, rfl⟩ := List.exists_cons_of_ne_nil hM
    have := (IndList.cons_cons.1 iP).2.1
    change G.Apart [x] (M ++ [t]) at this
    rw [Apart.append_right] at this; exact this.2
  have h1 := hG.odd_cycle (A := [x]) trivial iQ (C := (M ++ [t]).reverse) iP.tail.reverse xQ
    (by simpa using Qt.append_right (C := M.reverse) (by simpa using QM))
    (PathLink.of_append (A := [x]) (by simpa using iP) (by simp) (by simp)).reverse
  have h2 := hG.odd_cycle (A := [z] ++ [x]) ((PathLink.singleton_iff.2
      ⟨(PathLink.singleton_iff.1 zP).1, by simp⟩).glue trivial trivial) iQ
    (C := [t] ++ L.reverse) (tL.glue trivial iL.reverse) (xQ.append_left zQ)
    (Qt.append_right (by simpa using QL))
    ((((by simpa using zL.reverse : G.PathLink L.reverse [z])).append_right (by
      rw [Apart.cons_left] at xL; exact xL.1.symm)).append_left (by
      rw [Apart.append_right]; exact ⟨zt.symm, xt.symm⟩))
  rw [Nat.even_iff] at h0
  rw [Nat.odd_iff] at h1 h2
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    at h0 h1 h2
  omega

/- A path cannot join the first vertex of a leg of at least two vertices to the triangle vertex of
another leg, when it is apart from the rest of the two legs and from the apex. -/
theorem _root_.SimpleGraph.EvenHoleFree.no_other_end (hG : G.EvenHoleFree) {x t : V}
    {P Q N : List V} (iP : G.IndList (P ++ [t])) (iL : G.IndList (x :: N)) (iQ : G.IndList Q)
    (zP : G.PathLink [z] (P ++ [t])) (zL : G.PathLink [z] (x :: N))
    (PL : G.PathLink (P ++ [t]) (x :: N).reverse) (xQ : G.PathLink [x] Q) (Qt : G.PathLink Q [t])
    (QP : G.Apart Q P) (QN : G.Apart Q N) (zQ : G.Apart [z] Q)
    (Px : G.Apart (P ++ [t]) [x]) : False := by
  have h0 := hG.even_legs iP iL zP zL PL
  obtain ⟨tL, -⟩ := PL.right_part (by simp)
  have h1 := hG.odd_cycle iQ (B := [t]) trivial iL.reverse Qt tL
    (by simpa using xQ.append_left (A := N.reverse) (by simpa using QN.symm))
  have h2 := hG.odd_cycle (A := [z] ++ [x]) ((PathLink.singleton_iff.2
      ⟨(PathLink.singleton_iff.1 zL).1, by simp⟩).glue trivial trivial) iQ
    (C := (P ++ [t]).reverse) iP.reverse (xQ.append_left zQ)
    (by simpa using Qt.append_right (C := P.reverse) (by simpa using QP))
    ((by simpa using zP.reverse : G.PathLink (P ++ [t]).reverse [z]).append_right
      (Apart.reverse_left.2 Px))
  rw [Nat.even_iff] at h0
  rw [Nat.odd_iff] at h1 h2
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    at h0 h1 h2
  omega

/-- Before its last vertex the path has no neighbour of the triangle vertex of the second leg. -/
private theorem no_mark (hG : G.EvenHoleFree) (h : G.IsCrossing z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J)
    {J' : List V} {j₂ : V} (hJ : J = J' ++ [j₂]) (hJ' : G.Apart J' M₂) : G.Apart J' [t₂] := by
  obtain ⟨⟨zx₁, zx₂, zx₃⟩, ⟨zM₁, zM₂, zN⟩, t₁₂, ⟨a₁₂, a₂₁⟩, a₁₃, a₂₃, l₁, l₂⟩ := h.basic
  obtain ⟨j₁, K, hJ1, hv1, hK⟩ := h.first
  have hne := fun j hj ↦ h.ne (j := j) hj
  have hmem : ∀ j ∈ J', j ∈ J := fun j hj ↦ by rw [hJ]; simp [hj]
  intro s₀ hs₀ t ht
  obtain rfl := List.mem_singleton.1 ht
  refine ⟨(hne _ (hmem _ hs₀)).2.2.2.2, fun hadj ↦ ?_⟩
  obtain ⟨B, s, C, rfl, hs, hB⟩ := List.exists_first (p := fun j ↦ G.Adj j t) ⟨s₀, hs₀, hadj⟩
  -- the part `W` of the path up to the first neighbour of `t`
  obtain ⟨W', hW⟩ : ∃ W', B ++ [s] = j₁ :: W' ∧ ∀ c ∈ W', c ∈ K := by
    have h1 : j₁ :: K = (B ++ [s]) ++ (C ++ [j₂]) := by rw [← hJ1, hJ]; simp
    obtain ⟨b, W', hb⟩ := List.exists_cons_of_ne_nil (l := B ++ [s]) (by simp)
    rw [hb, List.cons_append, List.cons_eq_cons] at h1
    exact ⟨W', by rw [hb, h1.1], fun c hc ↦ by rw [h1.2]; simp [hc]⟩
  obtain ⟨hW, hWK⟩ := hW
  have hWJ' : ∀ c ∈ B ++ [s], c ∈ B ++ s :: C := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · simp [hc]
    · simp [List.mem_singleton.1 hc]
  have hWJ : ∀ c ∈ B ++ [s], c ∈ J := fun c hc ↦ hmem c (hWJ' c hc)
  have iW : G.IndList (B ++ [s]) := by
    have : G.IndList ((B ++ [s]) ++ (C ++ [j₂])) := by
      have := h.iJ; rw [hJ] at this; simpa using this
    exact this.left
  have zW : G.Apart [z] (B ++ [s]) := h.zJ.mono (by simp) hWJ
  have WN : G.Apart (B ++ [s]) N := h.JN.mono hWJ (by simp)
  have WM : G.Apart (B ++ [s]) M₂ := hJ'.mono hWJ' (by simp)
  have Wt : G.PathLink (B ++ [s]) [t] := by
    refine ⟨B, s, t, [], rfl, rfl, hs, ?_, by simp⟩
    intro b hb c hc
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨(hne b (hWJ b (by simp [hb]))).2.2.2.2, hB b hb⟩
  have zt : G.Apart [z] [t] := (Apart.append_right.1 zM₂).2
  have e₂ : x₂ :: (M₂ ++ [t]) = (x₂ :: M₂) ++ [t] := by simp
  have x₁₂ : G.Apart [x₁] [x₂] := a₁₂.mono (by simp) (by simp)
  have x₁₃ : G.Apart [x₁] [x₃] := a₁₃.mono (by simp) (by simp)
  have x₂₃ : G.Apart [x₂] [x₃] := a₂₃.mono (by simp) (by simp)
  by_cases hp : ∃ c ∈ B ++ [s], G.Adj c x₂ ∨ G.Adj c x₃ ∨ (c ∈ W' ∧ G.Adj c x₁)
  · obtain ⟨B₁, a, C₁, hWa, ha, hC₁⟩ := List.exists_last hp
    have haW : a ∈ B ++ [s] := by rw [hWa]; simp
    have hsub : ∀ c ∈ a :: C₁, c ∈ B ++ [s] :=
      fun c hc ↦ by rw [hWa]; exact List.mem_append_right _ hc
    have iQ : G.IndList (a :: C₁) := (hWa ▸ iW).right
    have Qt : G.PathLink (a :: C₁) [t] := ((hWa ▸ Wt).right_part (by simp)).1
    have hCW : ∀ c ∈ C₁, c ∈ W' := by
      intro c hc
      have h1 : j₁ :: W' = B₁ ++ a :: C₁ := by rw [← hW, hWa]
      cases B₁ with
      | nil => rw [List.nil_append, List.cons_eq_cons] at h1; rw [h1.2]; exact hc
      | cons b B₁ => rw [List.cons_append, List.cons_eq_cons] at h1; rw [h1.2]; simp [hc]
    have za : G.Apart [z] [a] := zW.mono (by simp) (by simpa using haW)
    have hap : ∀ x, (∀ c ∈ B ++ [s], c ≠ x) → (∀ c ∈ C₁, ¬ G.Adj c x) → G.Apart C₁ [x] := by
      intro x h1 h2 c hc y hy
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨h1 c (hsub c (by simp [hc])), h2 c hc⟩
    have C₂ := hap x₂ (fun c hc ↦ (hne c (hWJ c hc)).2.1) fun c hc h' ↦ hC₁ c hc (.inl h')
    have C₃ := hap x₃ (fun c hc ↦ (hne c (hWJ c hc)).2.2.1) fun c hc h' ↦ hC₁ c hc (.inr (.inl h'))
    have C₁' := hap x₁ (fun c hc ↦ (hne c (hWJ c hc)).1)
      fun c hc h' ↦ hC₁ c hc (.inr (.inr ⟨hCW c hc, h'⟩))
    have single : ∀ x, a ≠ x → ¬ G.Adj a x → G.Apart [a] [x] := by
      intro x h1 h2 c hc y hy
      obtain rfl := List.mem_singleton.1 hc
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨h1, h2⟩
    have hna := hne a (hWJ a haW)
    by_cases ha₂ : G.Adj a x₂
    · have ha₃ := hG.not_adj_two zx₂ zx₃ x₂₃ za ha₂
      refine hG.no_own_end h.i₂ h.i₃ iQ h.z₂ h.z₃ h.l₂₃
        (PathLink.singleton_iff.2 ⟨ha₂.symm, C₂.symm⟩) Qt (WM.mono hsub (by simp)) ?_
        (zW.mono (by simp) hsub) (by
          obtain ⟨_, _, _, ⟨v, hv, _⟩, _⟩ := h.last
          exact List.ne_nil_of_mem hv)
      rw [Apart.cons_right]
      refine ⟨?_, WN.mono hsub (by simp)⟩
      rw [Apart.cons_left]
      exact ⟨single _ hna.2.2.1 ha₃, C₃⟩
    · by_cases ha₃ : G.Adj a x₃
      · have hN : N ≠ [] := by
          rintro rfl
          exact (h.J₃ rfl a (hWJ a haW) x₃ (by simp)).2 ha₃
        refine hG.no_other_end (P := x₂ :: M₂) (by simpa using h.i₂) h.i₃ iQ (by simpa using h.z₂)
          h.z₃ (by simpa using h.l₂₃) (PathLink.singleton_iff.2 ⟨ha₃.symm, C₃.symm⟩) Qt ?_
          (WN.mono hsub (by simp)) (zW.mono (by simp) hsub) ?_
        · rw [Apart.cons_right]
          refine ⟨?_, WM.mono hsub (by simp)⟩
          rw [Apart.cons_left]
          exact ⟨single _ hna.2.1 ha₂, C₂⟩
        · have := h.l₂₃
          rw [List.reverse_cons] at this
          simpa using (this.left_part (by simpa using hN)).2
      · have ha₁ : G.Adj a x₁ := (ha.resolve_left ha₂).resolve_left ha₃ |>.2
        refine hG.no_end_at_triangle (P := x₂ :: M₂) (Q := x₁ :: a :: C₁) (by simpa using h.i₂) h.i₃
          (IndList.cons_cons.2 ⟨ha₁.symm, C₁'.symm, iQ⟩) (by simpa using h.z₂) h.z₃
          (by simpa using h.l₂₃) l₂ (PathLink.singleton_iff.2 ⟨zx₁, zW.mono (by simp) hsub⟩)
          (Qt.append_left (A := [x₁]) (a₁₂.mono (by simp) (by simp))) ?_ ?_ zt
        · rw [Apart.cons_left]
          refine ⟨a₁₂.mono (by simp) (by intro c hc; simp at hc ⊢; tauto), ?_⟩
          rw [Apart.cons_right]
          refine ⟨?_, WM.mono hsub (by simp)⟩
          rw [Apart.cons_left]
          exact ⟨single _ hna.2.1 ha₂, C₂⟩
        · rw [Apart.cons_left]
          refine ⟨a₁₃.mono (by simp) (by simp), ?_⟩
          rw [Apart.cons_right]
          refine ⟨?_, WN.mono hsub (by simp)⟩
          rw [Apart.cons_left]
          exact ⟨single _ hna.2.2.1 ha₃, C₃⟩
  · push Not at hp
    have hj₁ : j₁ ∈ J := by rw [hJ1]; simp
    obtain ⟨U, R, hU, Uj, hU0⟩ := exists_upper (x := x₁) hv1 (h.d₁ _ hj₁) (hne _ hj₁).1
    have hUsub : ∀ u ∈ U, u ∈ x₁ :: M₁ := fun u hu ↦ by rw [hU]; simp [hu]
    have UW' : G.Apart U W' := by
      intro u hu w hw
      have hw' : w ∈ B ++ [s] := by rw [hW]; simp [hw]
      rcases List.mem_cons.1 (hUsub u hu) with rfl | hu
      · exact ⟨(hne w (hWJ w hw')).1.symm, fun h' ↦ (hp w hw').2.2 hw h'.symm⟩
      · have := hK w (hWK w hw) u hu
        exact ⟨this.1.symm, fun h' ↦ this.2 h'.symm⟩
    have e₁ : x₁ :: (M₁ ++ [t₁]) = U ++ (R ++ [t₁]) := by
      rw [← List.append_assoc, ← hU]; simp
    have iU : G.IndList U := (e₁ ▸ h.i₁).left
    have zU : G.PathLink [z] U := ((e₁ ▸ h.z₁).left_part hU0).1
    have UW : G.PathLink U (B ++ [s]) := by rw [hW]; exact Uj.append_right UW'
    have a₁₂' := a₁₂
    rw [e₂, Apart.append_right] at a₁₂'
    refine hG.no_end_at_triangle (P := x₂ :: M₂) (Q := U ++ (B ++ [s])) (by simpa using h.i₂) h.i₃
      (UW.glue iU iW) (by simpa using h.z₂) h.z₃ (by simpa using h.l₂₃) l₂ (zU.append_right zW)
      (Wt.append_left (a₁₂'.2.mono hUsub (by simp))) ?_ ?_ zt
    · rw [Apart.append_left]
      refine ⟨a₁₂'.1.mono hUsub (by simp), ?_⟩
      intro c hc y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨(hne c (hWJ c hc)).2.1, (hp c hc).1⟩
      · exact WM c hc y hy
    · rw [Apart.append_left]
      refine ⟨a₁₃.mono hUsub (by simp), ?_⟩
      intro c hc y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨(hne c (hWJ c hc)).2.2.1, (hp c hc).2.1⟩
      · exact WN c hc y hy

/-- If a list has an entry with property `p` and one with property `q`, then some entry has both,
or two entries, one with each property, have no such entry between them. -/
private theorem _root_.SimpleGraph.List.exists_consecutive {α : Type*} {p q : α → Prop} {l : List α}
    (hp : ∃ x ∈ l, p x) (hq : ∃ x ∈ l, q x) : (∃ x ∈ l, p x ∧ q x) ∨
      ∃ A a C b D, l = A ++ a :: (C ++ b :: D) ∧ (p a ∧ q b ∨ q a ∧ p b) ∧
        ∀ c ∈ C, ¬ p c ∧ ¬ q c := by
  obtain ⟨B, b, D, rfl, hb, hB⟩ := List.exists_first hq
  by_cases h1 : ∃ x ∈ B, p x
  · obtain ⟨A, a, C, rfl, ha, hC⟩ := List.exists_last h1
    exact .inr ⟨A, a, C, b, D, by simp, .inl ⟨ha, hb⟩, fun c hc ↦ ⟨hC c hc, hB c (by simp [hc])⟩⟩
  · by_cases h2 : p b
    · exact .inl ⟨b, by simp, h2, hb⟩
    · have h3 : ∃ x ∈ D, p x := by
        obtain ⟨x, hx, hpx⟩ := hp
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact absurd ⟨x, hx, hpx⟩ h1
        · exact absurd hpx h2
        · exact ⟨x, hx, hpx⟩
      obtain ⟨E, a, F, rfl, ha, hE⟩ := List.exists_first h3
      obtain ⟨A, b', C, h4, hb', hC⟩ := List.exists_last (l := b :: E) (p := q) ⟨b, by simp, hb⟩
      refine .inr ⟨B ++ A, b', C, a, F, ?_, .inr ⟨hb', ha⟩, fun c hc ↦ ⟨?_, hC c hc⟩⟩
      · have : b :: (E ++ a :: F) = (b :: E) ++ a :: F := by simp
        rw [this, h4]; simp
      · have hc' : c ∈ b :: E := by rw [h4]; simp [hc]
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact h2
        · exact hE c hc'

/-- The parts `U` and `D` of the first leg cut off by the neighbours of the first vertex of the
path nearest to the apex and nearest to the triangle. -/
private structure _root_.SimpleGraph.IsCrossingArm (G : SimpleGraph V) (z x₁ t₁ : V)
    (M₁ P₂ L U D : List V) (j₁ : V) : Prop where
  subU : ∀ u ∈ U, u ∈ x₁ :: M₁
  subD : ∀ u ∈ D, u ∈ M₁ ++ [t₁]
  iU : G.IndList U
  iD : G.IndList D
  zU : G.PathLink [z] U
  Uj : G.PathLink U [j₁]
  Dj : G.PathLink D.reverse [j₁]
  DP : G.PathLink D P₂.reverse
  DL : G.PathLink D L.reverse
  headU : ∃ U', U = x₁ :: U' ∧ ∀ u ∈ U', u ∈ M₁
  sufD : ∃ R, x₁ :: (M₁ ++ [t₁]) = R ++ D

private theorem exists_arm (h : G.IsCrossing z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J) : ∃ j₁ K U D, J = j₁ :: K ∧
    G.Apart K M₁ ∧ G.IsCrossingArm z x₁ t₁ M₁ (x₂ :: (M₂ ++ [t₂])) (x₃ :: N) U D j₁ := by
  obtain ⟨j₁, K, hJ, hv, hK⟩ := h.first
  have hj₁ : j₁ ∈ J := by rw [hJ]; simp
  have hne := h.ne hj₁
  obtain ⟨U, R, hU, Uj, hU0⟩ := exists_upper (x := x₁) hv (h.d₁ _ hj₁) hne.1
  obtain ⟨D, R', hD, Dj, hD0⟩ := exists_lower (t := t₁) hv (h.d₁ _ hj₁) hne.2.2.2.1
  have e₁ : x₁ :: (M₁ ++ [t₁]) = U ++ (R ++ [t₁]) := by
    rw [← List.append_assoc, ← hU]; simp
  have e₂ : x₁ :: (M₁ ++ [t₁]) = (x₁ :: R') ++ D := by rw [hD]; simp
  refine ⟨j₁, K, U, D, hJ, hK, fun u hu ↦ by rw [hU]; simp [hu], fun u hu ↦ by rw [hD]; simp [hu],
    (e₁ ▸ h.i₁).left, (e₂ ▸ h.i₁).right, ((e₁ ▸ h.z₁).left_part hU0).1, Uj, Dj,
    ((e₂ ▸ h.l₁₂).right_part hD0).1, ((e₂ ▸ h.l₁₃).right_part hD0).1, ?_, _, e₂⟩
  obtain ⟨u, U', rfl⟩ := List.exists_cons_of_ne_nil hU0
  rw [List.cons_append, List.cons_eq_cons] at hU
  exact ⟨U', by rw [hU.1], fun v hv ↦ by rw [hU.2]; simp [hv]⟩

/-- After its first vertex the path has no neighbour of the triangle vertex of the first leg. -/
private theorem no_mark' (hG : G.EvenHoleFree) (h : G.IsCrossing z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J)
    {K : List V} {j₁ : V} (hJ : J = j₁ :: K) (hK : G.Apart K M₁) : G.Apart K [t₁] := by
  have := h.swap.no_mark hG (J' := K.reverse) (j₂ := j₁) (by rw [hJ]; simp) (by simpa using hK)
  simpa using this

variable {U D K : List V} {j₁ : V}

private theorem arm_lower (hG : G.EvenHoleFree) (h : G.IsCrossing z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J)
    (hJ : J = j₁ :: K) (hK : G.Apart K M₁)
    (A : G.IsCrossingArm z x₁ t₁ M₁ (x₂ :: (M₂ ++ [t₂])) (x₃ :: N) U D j₁) :
    G.PathLink D.reverse J := by
  rw [hJ]
  refine A.Dj.append_right (C := K) ?_
  rw [Apart.reverse_left]
  intro u hu k hk
  rcases List.mem_append.1 (A.subD u hu) with hu | hu
  · have := hK k hk u hu; exact ⟨this.1.symm, fun h' ↦ this.2 h'.symm⟩
  · have := h.no_mark' hG hJ hK k hk u hu; exact ⟨this.1.symm, fun h' ↦ this.2 h'.symm⟩

private theorem arm_upper (h : G.IsCrossing z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J)
    (hJ : J = j₁ :: K) (hK : G.Apart K M₁)
    (A : G.IsCrossingArm z x₁ t₁ M₁ (x₂ :: (M₂ ++ [t₂])) (x₃ :: N) U D j₁)
    (hx : ∀ k ∈ K, ¬ G.Adj k x₁) : G.PathLink U J := by
  rw [hJ]
  refine A.Uj.append_right (C := K) ?_
  intro u hu k hk
  rcases List.mem_cons.1 (A.subU u hu) with rfl | hu
  · exact ⟨(h.ne (by rw [hJ]; simp [hk])).1.symm, fun h' ↦ hx k hk h'.symm⟩
  · have := hK k hk u hu; exact ⟨this.1.symm, fun h' ↦ this.2 h'.symm⟩

/-- Let only the first vertex of the path be adjacent to `x₁`, if any. If the path touches the first
vertex `x` of another leg `x :: P`, but not the rest of this leg up to its first neighbour `a` of
`x`, then the parts `U` and `D` of the first leg and the leg `x :: P` have an even number of
vertices altogether. -/
private theorem first_contact (hG : G.EvenHoleFree) (h : G.IsCrossing z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J)
    (hJ : J = j₁ :: K) (hK : G.Apart K M₁)
    (A : G.IsCrossingArm z x₁ t₁ M₁ (x₂ :: (M₂ ++ [t₂])) (x₃ :: N) U D j₁)
    (hx : ∀ k ∈ K, ¬ G.Adj k x₁) {x : V} {P W C : List V} {a : V} (hW : J = W ++ [a] ++ C)
    (ha : G.Adj a x) (hWx : ∀ c ∈ W, ¬ G.Adj c x) (zx : G.Adj z x) (Ux : G.Apart U [x])
    (iP : G.IndList (x :: P)) (WP : G.Apart (W ++ [a]) P)
    (PD : G.PathLink (x :: P) D.reverse) : Even (U.length + D.length + (x :: P).length) := by
  have UJ := h.arm_upper hJ hK A hx
  have DJ := h.arm_lower hG hJ hK A
  have iW : G.IndList (W ++ [a]) := by have := h.iJ; rw [hW] at this; exact this.left
  have hz := (Apart.append_right.1 (hW ▸ h.zJ)).1
  have UW : G.PathLink U (W ++ [a]) := ((hW ▸ UJ).left_part (by simp)).1
  have DW : G.PathLink D.reverse (W ++ [a]) := ((hW ▸ DJ).left_part (by simp)).1
  have Wx : G.PathLink (W ++ [a]) [x] := by
    refine ⟨W, a, x, [], rfl, rfl, ha, ?_, by simp⟩
    intro c hc y hy
    obtain rfl := List.mem_singleton.1 hy
    refine ⟨?_, hWx c hc⟩
    rintro rfl
    exact (hz z (by simp) c (by simp [hc])).2 zx
  have h1 := hG.odd_cycle (A := [z] ++ U) (A.zU.glue trivial A.iU) iW (C := [x]) trivial
    (UW.append_left hz) Wx
    ((PathLink.singleton_iff.2 ⟨zx.symm, by simp⟩ : G.PathLink [x] [z]).append_right
      Ux.symm)
  have h2 := hG.odd_cycle A.iD.reverse iW iP DW (by simpa using Wx.append_right (C := P) WP) PD
  rw [Nat.odd_iff] at h1 h2
  rw [Nat.even_iff]
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    at h1 h2 ⊢
  omega

/-- If the first vertex of the path is adjacent to the first vertex `x` of another leg, the path
does not come back to `x₁` before meeting `x` again. -/
private theorem no_return (hG : G.EvenHoleFree) (h : G.IsCrossing z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J)
    (hJ : J = j₁ :: K) (hK : G.Apart K M₁)
    (A : G.IsCrossingArm z x₁ t₁ M₁ (x₂ :: (M₂ ++ [t₂])) (x₃ :: N) U D j₁) {x : V} (zx : G.Adj z x)
    (Ux : G.Apart U [x]) (x₁x : G.Apart [x₁] [x]) (ha : G.Adj j₁ x) {C E : List V} {b : V}
    (hCE : K = C ++ b :: E) (hb : G.Adj b x₁) (hbx : ¬ G.Adj b x) (hC₁ : ∀ c ∈ C, ¬ G.Adj c x₁)
    (hCx : ∀ c ∈ C, ¬ G.Adj c x) : False := by
  have hJ' : J = (j₁ :: (C ++ [b])) ++ E := by rw [hJ, hCE]; simp
  have iS : G.IndList (j₁ :: (C ++ [b])) := by have := h.iJ; rw [hJ'] at this; exact this.left
  have zS : G.Apart [z] (j₁ :: (C ++ [b])) := (Apart.append_right.1 (hJ' ▸ h.zJ)).1
  have hS : ∀ c ∈ j₁ :: (C ++ [b]), c ∈ J := fun c hc ↦ by rw [hJ']; exact List.mem_append_left _ hc
  have hneq : ∀ c ∈ j₁ :: (C ++ [b]), c ≠ x := by
    rintro c hc rfl; exact (zS z (by simp) c hc).2 zx
  have hCK : ∀ c ∈ C ++ [b], c ∈ K := by
    intro c hc; rw [hCE]
    rcases List.mem_append.1 hc with hc | hc
    · simp [hc]
    · simp [List.mem_singleton.1 hc]
  obtain ⟨U', rfl, hU'⟩ := A.headU
  have zj : G.Apart [z] [j₁] := zS.mono (by simp) (by simp)
  have h1 := hG.odd_cycle (A := [z] ++ (x₁ :: U')) (A.zU.glue trivial A.iU) (B := [j₁]) trivial
    (C := [x]) trivial (A.Uj.append_left zj) (PathLink.singleton_iff.2 ⟨ha, by simp⟩)
    ((PathLink.singleton_iff.2 ⟨zx.symm, by simp⟩ : G.PathLink [x] [z]).append_right Ux.symm)
  have KU : ∀ c ∈ C ++ [b], G.Apart [c] U' := by
    intro c hc y hy u hu
    obtain rfl := List.mem_singleton.1 hy
    exact hK y (hCK y hc) u (hU' u hu)
  have h2 := hG.odd_cycle A.iU (B := [j₁]) trivial (C := C ++ [b]) iS.tail A.Uj
    (PathLink.of_append (A := [j₁]) iS (by simp) (by simp))
    ⟨C, b, x₁, U', rfl, rfl, hb, by
      intro c hc u hu
      have hcJ : c ∈ J := hS c (by simp [hc])
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨(h.ne hcJ).1, hC₁ c hc⟩
      · exact KU c (by simp [hc]) c (by simp) u hu, KU b (by simp)⟩
  have hU0 : U' ≠ [] := by
    rintro rfl
    simp [Nat.odd_iff] at h1
  have xj : G.Apart [x₁] [j₁] := (PathLink.right_part (A := [x₁]) (B := U') A.Uj hU0).2
  have h3 := hG.odd_cycle (A := [z] ++ [x₁]) ((PathLink.singleton_iff.2
      ⟨h.basic.1.1, by simp⟩).glue trivial trivial) (B := (j₁ :: (C ++ [b])).reverse) iS.reverse
    (C := [x]) trivial (by
      refine PathLink.append_left ?_ (Apart.reverse_right.2 zS)
      have e : (j₁ :: (C ++ [b])).reverse = b :: (C.reverse ++ [j₁]) := by simp
      rw [e, PathLink.singleton_iff]
      refine ⟨hb.symm, ?_⟩
      rw [Apart.append_right, Apart.reverse_right]
      refine ⟨?_, xj⟩
      intro y hy c hc
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨(h.ne (hS c (by simp [hc]))).1.symm, fun h' ↦ hC₁ c hc h'.symm⟩)
    ⟨(C ++ [b]).reverse, j₁, x, [], by simp, rfl, ha, by
      intro c hc y hy
      obtain rfl := List.mem_singleton.1 hy
      have hc := List.mem_reverse.1 hc
      refine ⟨hneq c (by simp only [List.mem_cons]; exact .inr hc), ?_⟩
      rcases List.mem_append.1 hc with hc | hc
      · exact hCx c hc
      · rwa [List.mem_singleton.1 hc], by simp⟩
    ((PathLink.singleton_iff.2 ⟨zx.symm, by simp⟩ : G.PathLink [x] [z]).append_right x₁x.symm)
  rw [Nat.odd_iff] at h1 h2 h3
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    at h1 h2 h3
  omega

/-- No path apart from the apex and from the rest of two legs of at least two vertices joins the
first vertices of these legs. -/
private theorem _root_.SimpleGraph.EvenHoleFree.no_two_contacts (hG : G.EvenHoleFree) {x x' : V}
    {P P' S : List V} (iP : G.IndList (x :: P)) (iP' : G.IndList (x' :: P')) (iS : G.IndList S)
    (zP : G.PathLink [z] (x :: P)) (zP' : G.PathLink [z] (x' :: P'))
    (PP : G.PathLink (x :: P) (x' :: P').reverse) (hP : P ≠ []) (hP' : P' ≠ [])
    (xS : G.PathLink [x] S) (Sx : G.PathLink S [x']) (zS : G.Apart [z] S) (SP : G.Apart S P)
    (SP' : G.Apart S P') : False := by
  obtain ⟨h1, h2⟩ := PathLink.right_part (A := [x]) (B := P) PP hP
  rw [List.reverse_cons] at h1 h2
  obtain ⟨h3, h4⟩ := h1.left_part (by simpa using hP')
  rw [Apart.append_right] at h2
  have z1 := PathLink.singleton_iff.1 zP
  have z2 := PathLink.singleton_iff.1 zP'
  refine hG.no_hole_through_two (x := x) (x' := x') (P := S) (Q := P' ++ P.reverse) (z := z) ?_
    ((by simpa using h3.reverse : G.PathLink P' P.reverse).glue iP'.tail iP.tail.reverse) z1.1 z2.1
    xS.ne_nil_right zS (by simp [z1.2, z2.2]) ?_ ?_ (by simp [SP, SP'])
  · exact (xS.append_right h2.2).glue (A := [x]) trivial (Sx.glue iS trivial)
  · exact (PathLink.of_append (A := [x']) iP' (by simp) hP').append_right (by simpa using h4.symm)
  · exact (PathLink.of_append (A := [x]) iP (by simp) hP).reverse.append_left
      (by simpa using h2.1.symm)

/-- Two consecutive contacts of the path with the first vertices of two legs of at least two
vertices are impossible when the part of the path between them is apart from the rest of these
legs. -/
private theorem contacts (hG : G.EvenHoleFree) (h : G.IsCrossing z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J)
    {x x' : V} {P P' : List V} (iP : G.IndList (x :: P)) (iP' : G.IndList (x' :: P'))
    (zP : G.PathLink [z] (x :: P)) (zP' : G.PathLink [z] (x' :: P'))
    (PP : G.PathLink (x :: P) (x' :: P').reverse) (hP : P ≠ []) (hP' : P' ≠ []) {B C E : List V}
    {a b : V} (hdec : J = B ++ (a :: (C ++ [b]) ++ E)) (ha : G.Adj a x) (hb : G.Adj b x')
    (hbx : ¬ G.Adj b x) (hax : ¬ G.Adj a x') (hCx : ∀ c ∈ C, ¬ G.Adj c x)
    (hCx' : ∀ c ∈ C, ¬ G.Adj c x') (SP : G.Apart (a :: (C ++ [b])) P)
    (SP' : G.Apart (a :: (C ++ [b])) P') : False := by
  have iS : G.IndList (a :: (C ++ [b])) := by
    have := h.iJ; rw [hdec] at this; exact this.right.left
  have zS : G.Apart [z] (a :: (C ++ [b])) :=
    (Apart.append_right.1 (Apart.append_right.1 (hdec ▸ h.zJ)).2).1
  have zx := (PathLink.singleton_iff.1 zP).1
  have zx' := (PathLink.singleton_iff.1 zP').1
  have ne : ∀ c ∈ a :: (C ++ [b]), c ≠ x ∧ c ≠ x' := fun c hc ↦
    ⟨by rintro rfl; exact (zS z (by simp) c hc).2 zx,
      by rintro rfl; exact (zS z (by simp) c hc).2 zx'⟩
  refine hG.no_two_contacts iP iP' iS zP zP' PP hP hP' ?_ ?_ zS SP SP'
  · rw [PathLink.singleton_iff]
    refine ⟨ha.symm, ?_⟩
    intro y hy c hc
    obtain rfl := List.mem_singleton.1 hy
    refine ⟨(ne c (by simp only [List.mem_cons]; exact .inr hc)).1.symm, fun h' ↦ ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact hCx c hc h'.symm
    · rw [List.mem_singleton.1 hc] at h'; exact hbx h'.symm
  · refine ⟨a :: C, b, x', [], by simp, rfl, hb, ?_, by simp⟩
    intro c hc y hy
    obtain rfl := List.mem_singleton.1 hy
    refine ⟨(ne c ?_).2, ?_⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · simp
      · simp [hc]
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact hax
      · exact hCx' c hc

end IsCrossing

theorem IndList.head_notMem {x : V} {l : List V} (h : G.IndList (x :: l)) : x ∉ l := by
  intro hx
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
  have := IndList.ne_of_mem_left (l₁ := x :: a) (x := x) (l₂ := b) (by simpa using h) (w := x)
    (by simp)
  exact this rfl

private theorem List.mem_of_cons_eq {α : Type*} {j : α} {K B S E : List α}
    (h : j :: K = B ++ (S ++ E)) (hB : B ≠ []) : ∀ c ∈ S, c ∈ K := by
  obtain ⟨b, B, rfl⟩ := List.exists_cons_of_ne_nil hB
  rw [List.cons_append, List.cons_eq_cons] at h
  intro c hc
  rw [h.2]; simp [hc]

/-- A crossing together with the parts of its first two legs cut off by the ends of the path. -/
private structure IsCrossingFrame (G : SimpleGraph V) (z x₁ t₁ x₂ t₂ x₃ : V)
    (M₁ M₂ N J K U D K₂ U₂ D₂ : List V) (j₁ j₂ : V) : Prop where
  h : G.IsCrossing z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J
  hJ : J = j₁ :: K
  hK : G.Apart K M₁
  A : G.IsCrossingArm z x₁ t₁ M₁ (x₂ :: (M₂ ++ [t₂])) (x₃ :: N) U D j₁
  hJ₂ : J.reverse = j₂ :: K₂
  hK₂ : G.Apart K₂ M₂
  A₂ : G.IsCrossingArm z x₂ t₂ M₂ (x₁ :: (M₁ ++ [t₁])) (x₃ :: N) U₂ D₂ j₂

namespace IsCrossingFrame

variable {z x₁ t₁ x₂ t₂ x₃ j₁ j₂ : V} {M₁ M₂ N J K U D K₂ U₂ D₂ : List V}

private theorem swap (F : G.IsCrossingFrame z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J K U D K₂ U₂ D₂ j₁ j₂) :
    G.IsCrossingFrame z x₂ t₂ x₁ t₁ x₃ M₂ M₁ N J.reverse K₂ U₂ D₂ K U D j₂ j₁ where
  h := F.h.swap
  hJ := F.hJ₂
  hK := F.hK₂
  A := F.A₂
  hJ₂ := by rw [List.reverse_reverse]; exact F.hJ
  hK₂ := F.hK
  A₂ := F.A

private theorem mem (F : G.IsCrossingFrame z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J K U D K₂ U₂ D₂ j₁ j₂) :
    (∀ c ∈ K, c ∈ J) ∧ (∀ c ∈ K₂, c ∈ J) ∧ j₁ ∈ J ∧ j₂ ∈ J := by
  refine ⟨fun c hc ↦ by rw [F.hJ]; simp [hc], fun c hc ↦ ?_, by rw [F.hJ]; simp, ?_⟩
  · rw [← List.mem_reverse, F.hJ₂]; simp [hc]
  · rw [← List.mem_reverse, F.hJ₂]; simp

/-- If a vertex of the path other than the last one is adjacent to `x₂`, then no vertex other than
the first one is adjacent to `x₁`, and none is adjacent to `x₃`. -/
private theorem only_two (hG : G.EvenHoleFree)
    (F : G.IsCrossingFrame z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J K U D K₂ U₂ D₂ j₁ j₂)
    (h₂ : ∃ k ∈ K₂, G.Adj k x₂) : (∀ k ∈ K, ¬ G.Adj k x₁) ∧ ∀ j ∈ J, ¬ G.Adj j x₃ := by
  obtain ⟨⟨zx₁, zx₂, zx₃⟩, -, -, ⟨a₁₂, -⟩, a₁₃, a₂₃, -, -⟩ := F.h.basic
  obtain ⟨-, -, -, ⟨a₂₁, -⟩, -, -, -, -⟩ := F.h.swap.basic
  obtain ⟨hKJ, hK₂J, hj₁J, hj₂J⟩ := F.mem
  have t₁K := F.h.no_mark' hG F.hJ F.hK
  have t₂K := F.h.swap.no_mark' hG F.hJ₂ F.hK₂
  have x₁₂ : G.Apart [x₁] [x₂] := a₁₂.mono (by simp) (by simp)
  have x₁₃ : G.Apart [x₁] [x₃] := a₁₃.mono (by simp) (by simp)
  have x₂₃ : G.Apart [x₂] [x₃] := a₂₃.mono (by simp) (by simp)
  have zc : ∀ c ∈ J, G.Apart [z] [c] := fun c hc ↦ F.h.zJ.mono (by simp) (by simpa using hc)
  have hnK : j₁ ∉ K := IndList.head_notMem (by rw [← F.hJ]; exact F.h.iJ)
  have hnK₂ : j₂ ∉ K₂ := IndList.head_notMem (by rw [← F.hJ₂]; exact F.h.iJ.reverse)
  have KM : ∀ S : List V, (∀ c ∈ S, c ∈ K) → G.Apart S (M₁ ++ [t₁]) := fun S hS ↦ by
    rw [Apart.append_right]; exact ⟨F.hK.mono hS (by simp), t₁K.mono hS (by simp)⟩
  have KM₂ : ∀ S : List V, (∀ c ∈ S, c ∈ K₂) → G.Apart S (M₂ ++ [t₂]) := fun S hS ↦ by
    rw [Apart.append_right]; exact ⟨F.hK₂.mono hS (by simp), t₂K.mono hS (by simp)⟩
  have hN : (∃ j ∈ J, G.Adj j x₃) → N ≠ [] := by
    rintro ⟨j, hj, hjx⟩ rfl; exact (F.h.J₃ rfl j hj x₃ (by simp)).2 hjx
  suffices H : ¬ ∃ c ∈ J, (c ∈ K ∧ G.Adj c x₁) ∨ G.Adj c x₃ by
    push Not at H
    exact ⟨fun k hk ↦ (H k (hKJ k hk)).1 hk, fun j hj ↦ (H j hj).2⟩
  intro hq
  obtain ⟨k, hk, hkx⟩ := h₂
  rcases List.exists_consecutive (l := J) (p := fun c ↦ c ∈ K₂ ∧ G.Adj c x₂)
    ⟨k, hK₂J k hk, hk, hkx⟩ hq with ⟨a, haJ, ⟨-, ha₂⟩, ha | ha⟩ | ⟨B, a, C, b, E, hdec, hab, hC⟩
  · exact hG.not_adj_two zx₁ zx₂ x₁₂ (zc a haJ) ha.2 ha₂
  · exact hG.not_adj_two zx₂ zx₃ x₂₃ (zc a haJ) ha₂ ha
  have hd : J = B ++ (a :: (C ++ [b]) ++ E) := by rw [hdec]; simp
  have haJ : a ∈ J := by rw [hd]; simp
  have hbJ : b ∈ J := by rw [hd]; simp
  have hd' : J.reverse = E.reverse ++ ((a :: (C ++ [b])).reverse ++ B.reverse) := by rw [hd]; simp
  have hCK : ∀ c ∈ C, c ∈ K := List.mem_of_cons_eq (j := j₁) (B := B ++ [a]) (S := C)
    (E := b :: E) (by rw [← F.hJ, hdec]; simp) (by simp)
  have hCK₂ : ∀ c ∈ C, c ∈ K₂ := fun c hc ↦
    List.mem_of_cons_eq (j := j₂) (B := E.reverse ++ [b]) (S := C.reverse)
      (E := a :: B.reverse) (by rw [← F.hJ₂, hdec]; simp) (by simp) c (by simpa using hc)
  have hSJ : ∀ c ∈ a :: (C ++ [b]), c ∈ J := fun c hc ↦ by
    rw [hd]; exact List.mem_append_right _ (List.mem_append_left _ hc)
  have C₁ : ∀ c ∈ C, ¬ G.Adj c x₁ := fun c hc h' ↦ (hC c hc).2 (.inl ⟨hCK c hc, h'⟩)
  have C₂ : ∀ c ∈ C, ¬ G.Adj c x₂ := fun c hc h' ↦ (hC c hc).1 ⟨hCK₂ c hc, h'⟩
  have C₃ : ∀ c ∈ C, ¬ G.Adj c x₃ := fun c hc h' ↦ (hC c hc).2 (.inr h')
  -- the part of the path between the two contacts
  have SK : B ≠ [] → ∀ c ∈ a :: (C ++ [b]), c ∈ K := fun hB ↦
    List.mem_of_cons_eq (F.hJ ▸ hd) hB
  have SK₂ : E ≠ [] → ∀ c ∈ a :: (C ++ [b]), c ∈ K₂ := fun hE c hc ↦
    List.mem_of_cons_eq (F.hJ₂ ▸ hd') (by simpa using hE) c (List.mem_reverse.2 hc)
  have hB : a ∈ K → B ≠ [] := by
    rintro haK rfl
    rw [F.hJ, List.nil_append, List.cons_append, List.cons_eq_cons] at hd
    exact hnK (hd.1 ▸ haK)
  have hE : b ∈ K₂ → E ≠ [] := by
    rintro hbK rfl
    rw [F.hJ₂] at hd'
    simp only [List.reverse_nil, List.nil_append, List.reverse_cons, List.reverse_append,
      List.cons_append, List.cons_eq_cons] at hd'
    exact hnK₂ (hd'.1 ▸ hbK)
  have PM₁ : M₁ ++ [t₁] ≠ [] := by simp
  have PM₂ : M₂ ++ [t₂] ≠ [] := by simp
  have l₃₂ : G.PathLink (x₃ :: N) (x₂ :: (M₂ ++ [t₂])).reverse := by
    have := F.h.l₂₃.reverse; rwa [List.reverse_reverse] at this
  -- a contact of the last vertex with `x`, preceded by a contact with `x₂`
  have back : ∀ {x : V}, E = [] → G.Adj z x → G.Apart U₂ [x] → G.Apart [x₂] [x] → G.Adj b x →
      G.Adj a x₂ → ¬ G.Adj a x → (∀ c ∈ C, ¬ G.Adj c x) → False := by
    intro x hE' zx Ux xx hbx hax₂ hax hCx
    subst hE'
    rw [F.hJ₂] at hd'
    simp only [List.reverse_nil, List.nil_append, List.reverse_cons, List.reverse_append,
      List.cons_append, List.cons_eq_cons, List.append_assoc] at hd'
    refine F.h.swap.no_return hG F.hJ₂ F.hK₂ F.A₂ zx Ux xx (hd'.1 ▸ hbx) (C := C.reverse)
      (E := B.reverse) (b := a) (by rw [hd'.2]) hax₂ hax ?_ ?_
    · intro c hc; exact C₂ c (List.mem_reverse.1 hc)
    · intro c hc; exact hCx c (List.mem_reverse.1 hc)
  have U₂x₁ : G.Apart U₂ [x₁] := a₂₁.mono F.A₂.subU (by simp)
  have U₂x₃ : G.Apart U₂ [x₃] := a₂₃.mono F.A₂.subU (by simp)
  have Ux₂ : G.Apart U [x₂] := a₁₂.mono F.A.subU (by simp)
  rcases hab with ⟨⟨-, ha⟩, hb⟩ | ⟨ha, hbK, hb⟩
  · rcases hb with ⟨hbK, hb⟩ | hb
    · have hb₂ := hG.not_adj_two zx₁ zx₂ x₁₂ (zc b hbJ) hb
      have ha₁ := hG.not_adj_two zx₂ zx₁ x₁₂.symm (zc a haJ) ha
      by_cases hB' : B = []
      · subst hB'
        rw [F.hJ, List.nil_append, List.cons_append, List.cons_eq_cons] at hd
        exact F.h.no_return hG F.hJ F.hK F.A zx₂ Ux₂ x₁₂ (hd.1 ▸ ha) (C := C) (E := E) (b := b)
          (by rw [hd.2]; simp) hb hb₂ C₁ C₂
      · by_cases hE' : E = []
        · exact back hE' zx₁ U₂x₁ x₁₂.symm hb ha ha₁ C₁
        · exact F.h.contacts hG F.h.i₂ F.h.i₁ F.h.z₂ F.h.z₁ F.h.swap.l₁₂ PM₂ PM₁ hd ha hb hb₂ ha₁
            C₂ C₁ (KM₂ _ (SK₂ hE')) (KM _ (SK hB'))
    · have hb₂ := hG.not_adj_two zx₃ zx₂ x₂₃.symm (zc b hbJ) hb
      have ha₃ := hG.not_adj_two zx₂ zx₃ x₂₃ (zc a haJ) ha
      by_cases hE' : E = []
      · exact back hE' zx₃ U₂x₃ x₂₃ hb ha ha₃ C₃
      · exact F.h.contacts hG F.h.i₂ F.h.i₃ F.h.z₂ F.h.z₃ F.h.l₂₃ PM₂ (hN ⟨b, hbJ, hb⟩) hd ha hb
          hb₂ ha₃ C₂ C₃ (KM₂ _ (SK₂ hE')) (F.h.JN.mono hSJ (by simp))
  · rcases ha with ⟨haK, ha⟩ | ha
    · have hb₁ := hG.not_adj_two zx₂ zx₁ x₁₂.symm (zc b hbJ) hb
      have ha₂ := hG.not_adj_two zx₁ zx₂ x₁₂ (zc a haJ) ha
      exact F.h.contacts hG F.h.i₁ F.h.i₂ F.h.z₁ F.h.z₂ F.h.l₁₂ PM₁ PM₂ hd ha hb hb₁ ha₂ C₁ C₂
        (KM _ (SK (hB haK))) (KM₂ _ (SK₂ (hE hbK)))
    · have hb₃ := hG.not_adj_two zx₂ zx₃ x₂₃ (zc b hbJ) hb
      have ha₂ := hG.not_adj_two zx₃ zx₂ x₂₃.symm (zc a haJ) ha
      exact F.h.contacts hG F.h.i₃ F.h.i₂ F.h.z₃ F.h.z₂ l₃₂ (hN ⟨a, haJ, ha⟩) PM₂ hd ha hb hb₃ ha₂
        C₃ C₂ (F.h.JN.mono hSJ (by simp)) (KM₂ _ (SK₂ (hE hbK)))

private theorem link_lower (F : G.IsCrossingFrame z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J K U D K₂ U₂ D₂ j₁ j₂) :
    G.PathLink D D₂.reverse := by
  obtain ⟨R, hR⟩ := F.A₂.sufD
  have := F.A.DP
  rw [hR, List.reverse_append] at this
  exact (this.left_part (by simpa using F.A₂.DP.ne_nil_left)).1

private theorem link_J_lower (hG : G.EvenHoleFree)
    (F : G.IsCrossingFrame z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J K U D K₂ U₂ D₂ j₁ j₂) : G.PathLink J D₂ := by
  simpa using (F.h.swap.arm_lower hG F.hJ₂ F.hK₂ F.A₂).reverse

/-- The path and the parts `D` and `D₂` of the first two legs have an odd number of vertices
altogether. -/
private theorem odd_lower (hG : G.EvenHoleFree)
    (F : G.IsCrossingFrame z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J K U D K₂ U₂ D₂ j₁ j₂) :
    Odd (D.length + J.length + D₂.length) := by
  simpa using hG.odd_cycle F.A.iD.reverse F.h.iJ F.A₂.iD (F.h.arm_lower hG F.hJ F.hK F.A)
    (F.link_J_lower hG) (by simpa using F.link_lower.reverse)

private theorem false_of_two (hG : G.EvenHoleFree)
    (F : G.IsCrossingFrame z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J K U D K₂ U₂ D₂ j₁ j₂)
    (h₂ : ∃ k ∈ K₂, G.Adj k x₂) : False := by
  obtain ⟨⟨zx₁, zx₂, zx₃⟩, ⟨-, zM₂, -⟩, -, ⟨a₁₂, -⟩, a₁₃, a₂₃, -, -⟩ := F.h.basic
  obtain ⟨h₁, h₃⟩ := F.only_two hG h₂
  have t₂K := F.h.swap.no_mark' hG F.hJ₂ F.hK₂
  obtain ⟨W, a, C, hW, ha, hWx⟩ := List.exists_first (l := K₂.reverse) (p := fun c ↦ G.Adj c x₂)
    (by simpa using h₂)
  have hJ' : J = W ++ [a] ++ (C ++ [j₂]) := by
    have := congrArg List.reverse F.hJ₂
    rw [List.reverse_reverse, List.reverse_cons, hW] at this
    rw [this]; simp
  have hsub : ∀ c ∈ W ++ [a], c ∈ K₂ := by
    intro c hc
    rw [← List.mem_reverse, hW]
    rcases List.mem_append.1 hc with hc | hc
    · simp [hc]
    · simp [List.mem_singleton.1 hc]
  have e1 := F.h.first_contact hG F.hJ F.hK F.A h₁ (x := x₂) (P := M₂ ++ [t₂]) hJ' ha hWx zx₂
    (a₁₂.mono F.A.subU (by simp)) F.h.i₂
    (Apart.append_right.2 ⟨F.hK₂.mono hsub (by simp), t₂K.mono hsub (by simp)⟩)
    (by have := F.A.DP.reverse; rwa [List.reverse_reverse] at this)
  have e2 := F.odd_lower hG
  have hD₂ : ∀ u ∈ D₂, u ∈ x₂ :: (M₂ ++ [t₂]) := fun u hu ↦
    List.mem_cons_of_mem _ (F.A₂.subD u hu)
  have JL : G.Apart J (x₃ :: N) := by
    rw [Apart.cons_right]
    refine ⟨?_, F.h.JN⟩
    intro c hc y hy
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨(F.h.ne hc).2.2.1, h₃ c hc⟩
  have JD₂ := F.link_J_lower hG
  have e3 := hG.odd_cycle (A := [z] ++ U) (F.A.zU.glue trivial F.A.iU) (B := J ++ D₂)
    (JD₂.glue F.h.iJ F.A₂.iD) (C := (x₃ :: N).reverse) F.h.i₃.reverse
    (((F.h.arm_upper F.hJ F.hK F.A h₁).append_right (a₁₂.mono F.A.subU hD₂)).append_left
      (Apart.append_right.2 ⟨F.h.zJ, zM₂.mono (by simp) F.A₂.subD⟩))
    (F.A₂.DL.append_left (Apart.reverse_right.2 JL))
    ((by simpa using F.h.z₃.reverse : G.PathLink (x₃ :: N).reverse [z]).append_right
      (Apart.reverse_left.2 (a₁₃.mono F.A.subU (by simp)).symm))
  have e4 := hG.even_legs F.h.i₂ F.h.i₃ F.h.z₂ F.h.z₃ F.h.l₂₃
  rw [Nat.even_iff] at e1 e4
  rw [Nat.odd_iff] at e2 e3
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    at e1 e2 e3 e4
  omega

private theorem even_of_three (hG : G.EvenHoleFree)
    (F : G.IsCrossingFrame z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J K U D K₂ U₂ D₂ j₁ j₂)
    (h₁ : ∀ k ∈ K, ¬ G.Adj k x₁) (h₃ : ∃ j ∈ J, G.Adj j x₃) :
    Even (U.length + D.length + (x₃ :: N).length) := by
  obtain ⟨⟨zx₁, zx₂, zx₃⟩, -, -, -, a₁₃, a₂₃, -, -⟩ := F.h.basic
  obtain ⟨W, a, C, hW, ha, hWx⟩ := List.exists_first (p := fun c ↦ G.Adj c x₃) h₃
  refine F.h.first_contact hG F.hJ F.hK F.A h₁ (x := x₃) (P := N) (C := C) (by rw [hW]; simp) ha hWx
    zx₃ (a₁₃.mono F.A.subU (by simp)) F.h.i₃ ?_
    (by have := F.A.DL.reverse; rwa [List.reverse_reverse] at this)
  refine F.h.JN.mono ?_ (by simp)
  intro c hc
  rw [hW]
  rcases List.mem_append.1 hc with hc | hc
  · simp [hc]
  · simp [List.mem_singleton.1 hc]

private theorem false_of_three (hG : G.EvenHoleFree)
    (F : G.IsCrossingFrame z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J K U D K₂ U₂ D₂ j₁ j₂)
    (h₁ : ∀ k ∈ K, ¬ G.Adj k x₁) (h₂ : ∀ k ∈ K₂, ¬ G.Adj k x₂) (h₃ : ∃ j ∈ J, G.Adj j x₃) :
    False := by
  obtain ⟨-, -, -, ⟨a₁₂, -⟩, -, -, -, -⟩ := F.h.basic
  have e1 := F.even_of_three hG h₁ h₃
  have e2 := F.swap.even_of_three hG h₂ (by simpa using h₃)
  have e3 := F.odd_lower hG
  have UJ₂ := F.h.swap.arm_upper F.hJ₂ F.hK₂ F.A₂ h₂
  have e4 := hG.odd_cycle (A := [z] ++ U) (F.A.zU.glue trivial F.A.iU) F.h.iJ (C := U₂.reverse)
    F.A₂.iU.reverse ((F.h.arm_upper F.hJ F.hK F.A h₁).append_left F.h.zJ)
    (by simpa using UJ₂.reverse)
    ((by simpa using F.A₂.zU.reverse : G.PathLink U₂.reverse [z]).append_right
      (Apart.reverse_left.2 (a₁₂.mono F.A.subU fun u hu ↦ by
        have := F.A₂.subU u hu; simp only [List.mem_cons, List.mem_append] at this ⊢; tauto).symm))
  rw [Nat.even_iff] at e1 e2
  rw [Nat.odd_iff] at e3 e4
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    at e1 e2 e3 e4
  omega

private theorem false_of_none (hG : G.EvenHoleFree)
    (F : G.IsCrossingFrame z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J K U D K₂ U₂ D₂ j₁ j₂)
    (h₁ : ∀ k ∈ K, ¬ G.Adj k x₁) (h₂ : ∀ k ∈ K₂, ¬ G.Adj k x₂) (h₃ : ∀ j ∈ J, ¬ G.Adj j x₃) :
    False := by
  obtain ⟨⟨zx₁, zx₂, zx₃⟩, ⟨zM₁, zM₂, -⟩, -, ⟨a₁₂, -⟩, a₁₃, a₂₃, -, -⟩ := F.h.basic
  obtain ⟨-, -, -, ⟨a₂₁, -⟩, -, -, -, -⟩ := F.h.swap.basic
  have JL : G.Apart J (x₃ :: N) := by
    rw [Apart.cons_right]
    refine ⟨?_, F.h.JN⟩
    intro c hc y hy
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨(F.h.ne hc).2.2.1, h₃ c hc⟩
  have hU₂ : ∀ u ∈ U₂, u ∈ x₂ :: (M₂ ++ [t₂]) := fun u hu ↦ by
    have := F.A₂.subU u hu; simp only [List.mem_cons, List.mem_append] at this ⊢; tauto
  exact hG.no_bridge F.A.iU F.A₂.iU F.A.iD F.A₂.iD F.h.i₃ F.h.iJ F.A.zU F.A₂.zU F.h.z₃
    (F.h.arm_upper F.hJ F.hK F.A h₁) (F.h.swap.arm_upper F.hJ₂ F.hK₂ F.A₂ h₂)
    (F.h.arm_lower hG F.hJ F.hK F.A) (F.h.swap.arm_lower hG F.hJ₂ F.hK₂ F.A₂) F.link_lower
    F.A.DL F.A₂.DL F.h.zJ (zM₁.mono (by simp) F.A.subD) (zM₂.mono (by simp) F.A₂.subD)
    (a₁₂.mono F.A.subU hU₂)
    (a₁₂.mono F.A.subU fun u hu ↦ List.mem_cons_of_mem _ (F.A₂.subD u hu))
    (a₂₁.mono F.A₂.subU fun u hu ↦ List.mem_cons_of_mem _ (F.A.subD u hu))
    (a₁₃.mono F.A.subU (by simp)) (a₂₃.mono F.A₂.subU (by simp)) JL

end IsCrossingFrame

/- **The legs of a pyramid are separated.** In an even-hole-free graph, no path apart from the apex
of a pyramid, from the triangle vertex of the third leg and from the inside of this leg joins the
insides of the first two legs. -/
theorem IsCrossing.false (hG : G.EvenHoleFree) {z x₁ t₁ x₂ t₂ x₃ : V} {M₁ M₂ N J : List V}
    (h : G.IsCrossing z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J) : False := by
  obtain ⟨j₁, K, U, D, hJ, hK, A⟩ := h.exists_arm
  obtain ⟨j₂, K₂, U₂, D₂, hJ₂, hK₂, A₂⟩ := h.swap.exists_arm
  have F : G.IsCrossingFrame z x₁ t₁ x₂ t₂ x₃ M₁ M₂ N J K U D K₂ U₂ D₂ j₁ j₂ :=
    ⟨h, hJ, hK, A, hJ₂, hK₂, A₂⟩
  by_cases h₂ : ∃ k ∈ K₂, G.Adj k x₂
  · exact F.false_of_two hG h₂
  by_cases h₁ : ∃ k ∈ K, G.Adj k x₁
  · exact F.swap.false_of_two hG h₁
  push Not at h₁ h₂
  by_cases h₃ : ∃ j ∈ J, G.Adj j x₃
  · exact F.false_of_three hG h₁ h₂ h₃
  · push Not at h₃
    exact F.false_of_none hG h₁ h₂ h₃

end SimpleGraph
