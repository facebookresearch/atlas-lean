/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Attached
public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Separation

/-!
# Contacts of a path with a leg of a pyramid

A pyramid with apex `z` is given by its three legs, the lists of their vertices from the neighbours
of `z` to the triangle (`IsPyramid`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/- Three legs `P₁`, `P₂`, `P₃` of a pyramid with apex `z`, as lists from the neighbours of `z` to
the triangle. -/
structure IsPyramid (G : SimpleGraph V) (z : V) (P₁ P₂ P₃ : List V) : Prop where
  i₁ : G.IndList P₁
  i₂ : G.IndList P₂
  i₃ : G.IndList P₃
  z₁ : G.PathLink [z] P₁
  z₂ : G.PathLink [z] P₂
  z₃ : G.PathLink [z] P₃
  l₁₂ : G.PathLink P₁ P₂.reverse
  l₁₃ : G.PathLink P₁ P₃.reverse
  l₂₃ : G.PathLink P₂ P₃.reverse

namespace IsPyramid

variable {z : V} {P₁ P₂ P₃ : List V}

theorem swap (h : G.IsPyramid z P₁ P₂ P₃) : G.IsPyramid z P₂ P₁ P₃ :=
  ⟨h.i₂, h.i₁, h.i₃, h.z₂, h.z₁, h.z₃, by simpa using h.l₁₂.reverse, h.l₂₃, h.l₁₃⟩

theorem rotate (h : G.IsPyramid z P₁ P₂ P₃) : G.IsPyramid z P₂ P₃ P₁ :=
  ⟨h.i₂, h.i₃, h.i₁, h.z₂, h.z₃, h.z₁, h.l₂₃, by simpa using h.l₁₂.reverse,
    by simpa using h.l₁₃.reverse⟩

end IsPyramid

/- A shortest path between two lists of vertices through a connected set: only its first vertex has
neighbours in the first list, and only its last vertex has neighbours in the second. -/
theorem ConnOn.exists_bridge {U : Set V} (hU : G.ConnOn U) {S₁ S₂ : List V} (h₁ : ∃ u ∈ S₁, u ∈ U)
    (h₂ : ∃ v ∈ S₂, v ∈ U) (h₁₂ : G.Apart S₁ S₂) :
    ∃ J, G.IndList J ∧ (∀ w ∈ J, w ∈ U) ∧
      (∃ j J', J = j :: J' ∧ (∃ v ∈ S₁, G.Adj j v) ∧ G.Apart J' S₁) ∧
      (∃ j J', J = J' ++ [j] ∧ (∃ v ∈ S₂, G.Adj j v) ∧ G.Apart J' S₂) ∧
      (∀ j ∈ J, j ∉ S₁) ∧ ∀ j ∈ J, j ∉ S₂ := by
  obtain ⟨u, hu, huU⟩ := h₁
  obtain ⟨v, hv, hvU⟩ := h₂
  have huv := h₁₂ u hu v hv
  have nb : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Attached U x := by
    intro x hx y hy hxy
    rcases (hU x hx y hy).cases_head with h | ⟨w, h, -⟩
    · exact absurd h hxy
    · exact ⟨w, h.2, h.1⟩
  obtain ⟨l, hl, -, hlU⟩ := exists_indList hU huv.1 huv.2 (nb u huU v hvU huv.1)
    (nb v hvU u huU huv.1.symm)
  have hLU : ∀ w ∈ u :: (l ++ [v]), w ∈ U := by
    intro w hw
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | hw | rfl
    exacts [huU, hlU w hw, hvU]
  -- the last vertex in or next to the first list
  obtain ⟨X, j, Y, hXY, hj, hY⟩ := List.exists_last (l := u :: (l ++ [v]))
    (p := fun w ↦ w ∈ S₁ ∨ ∃ s ∈ S₁, G.Adj w s) ⟨u, by simp, .inl hu⟩
  have hI : G.IndList (j :: Y) := by rw [hXY] at hl; exact hl.right
  have hvY : v ∈ j :: Y := by
    obtain ⟨T, e, hT⟩ : ∃ T e, j :: Y = T ++ [e] :=
      ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil j Y)).symm⟩
    have : X ++ T ++ [e] = (u :: l) ++ [v] := by
      rw [List.append_assoc, ← hT, ← hXY]; simp
    have := (List.append_inj' this rfl).2
    rw [hT]; simp_all
  have hjS : j ∉ S₁ := by
    intro h
    cases Y with
    | nil =>
      obtain rfl := List.mem_singleton.1 hvY
      exact (h₁₂ v h v hv).1 rfl
    | cons y Y => exact hY y (by simp) (.inr ⟨j, h, hI.1.symm⟩)
  have hjS' := hj.resolve_left hjS
  -- the first vertex from there on in or next to the second list
  obtain ⟨A, k, B, hAB, hk, hA⟩ := List.exists_first (l := j :: Y)
    (p := fun w ↦ w ∈ S₂ ∨ ∃ s ∈ S₂, G.Adj w s) ⟨v, hvY, .inl hv⟩
  have hI' : G.IndList (A ++ [k]) := by
    refine IndList.left (l₂ := B) ?_
    rw [hAB] at hI; simpa using hI
  have hjY : ∀ w ∈ A ++ [k], w = j ∨ w ∈ Y := by
    intro w hw
    have : w ∈ j :: Y := by
      rw [hAB]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      tauto
    exact List.mem_cons.1 this
  have hkS : k ∉ S₂ := by
    intro h
    cases A using List.reverseRecOn with
    | nil =>
      rw [List.nil_append, List.cons_eq_cons] at hAB
      obtain ⟨s, hs, hjs⟩ := hjS'
      exact (h₁₂ s hs k h).2 (hAB.1 ▸ hjs.symm)
    | append_singleton A a =>
      have := hI'
      rw [List.append_assoc, List.singleton_append] at this
      exact hA a (by simp) (.inr ⟨k, h, this.apart_of_append.2.2⟩)
  refine ⟨A ++ [k], hI', ?_, ?_, ⟨k, A, rfl, hk.resolve_left hkS, ?_⟩, ?_, ?_⟩
  · intro w hw
    refine hLU w ?_
    rw [hXY]
    rcases hjY w hw with rfl | h
    · simp
    · simp [h]
  · have hcons : ∃ J', A ++ [k] = j :: J' ∧ ∀ w ∈ J', w ∈ Y := by
      cases A with
      | nil =>
        rw [List.nil_append, List.cons_eq_cons] at hAB
        exact ⟨[], by simp [hAB.1], by simp⟩
      | cons a A =>
        rw [List.cons_append, List.cons_eq_cons] at hAB
        refine ⟨A ++ [k], by simp [hAB.1], fun w hw ↦ ?_⟩
        rw [hAB.2]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto
    obtain ⟨J', h1, h2⟩ := hcons
    refine ⟨j, J', h1, hjS', fun w hw s hs ↦ ⟨?_, fun h ↦ hY w (h2 w hw) (.inr ⟨s, hs, h⟩)⟩⟩
    rintro rfl
    exact hY w (h2 w hw) (.inl hs)
  · intro w hw s hs
    refine ⟨?_, fun h ↦ hA w hw (.inr ⟨s, hs, h⟩)⟩
    rintro rfl
    exact hA w hw (.inl hs)
  · intro w hw h
    rcases hjY w hw with rfl | h'
    · exact hjS h
    · exact hY w h' (.inl h)
  · intro w hw h
    rcases List.mem_append.1 hw with hw | hw
    · exact hA w hw (.inl h)
    · obtain rfl := List.mem_singleton.1 hw
      exact hkS h

/- The insides of the first two legs of a pyramid whose third leg is a single vertex `x₃` do not
both meet a connected set apart from `z` and from `x₃`. -/
theorem IsPyramid.no_short_leg (hG : G.EvenHoleFree) {z x₁ t₁ x₂ t₂ x₃ : V} {M₁ M₂ : List V}
    (h : G.IsPyramid z (x₁ :: (M₁ ++ [t₁])) (x₂ :: (M₂ ++ [t₂])) [x₃]) {U : Set V} (hU : G.ConnOn U)
    (hzU : ∀ w ∈ U, w ≠ z ∧ ¬ G.Adj z w) (hxU : ∀ w ∈ U, ¬ G.Adj w x₃) (h₁ : ∃ u ∈ M₁, u ∈ U)
    (h₂ : ∃ u ∈ M₂, u ∈ U) : False := by
  have hM : G.Apart M₁ M₂ := by
    have :=
      (PathLink.left_part (B := [t₂]) (C := M₂.reverse ++ [x₂]) (by simpa using h.l₁₂) (by simp)).2
    rw [Apart.append_right, ← List.cons_append, Apart.append_left] at this
    exact Apart.reverse_right.1 (this.1.1.mono (fun x hx ↦ List.mem_cons_of_mem _ hx) fun _ h ↦ h)
  obtain ⟨J, iJ, hJU, hf, hl, d₁, d₂⟩ := hU.exists_bridge h₁ h₂ hM
  have hx₃ : G.Adj z x₃ := (PathLink.singleton_iff.1 h.z₃).1
  refine IsCrossing.false hG (N := []) (J := J)
    ⟨h.i₁, h.i₂, h.i₃, iJ, h.z₁, h.z₂, h.z₃, h.l₁₂, h.l₁₃, h.l₂₃,
      ?_, by simp, fun _ ↦ ?_, hf, hl, d₁, d₂⟩
  · intro c hc w hw
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨(hzU w (hJU w hw)).1.symm, (hzU w (hJU w hw)).2⟩
  · intro w hw c hc
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨by rintro rfl; exact (hzU _ (hJU _ hw)).2 hx₃, hxU w (hJU w hw)⟩

/- Let `P₂` and `T₃ ++ [t₃]` be two legs of a pyramid with apex `z`, and `R ++ [r]` a path of at
least two vertices starting at a neighbour of `z`, with `R` apart from `P₂` and `T₃`. If `r` lies on
neither `P₂` nor `T₃`, it does not have neighbours both on `P₂` and on `T₃`. -/
theorem EvenHoleFree.no_double_contact (hG : G.EvenHoleFree) {z r t₃ : V} {P₂ T₃ R : List V}
    (i₂ : G.IndList P₂) (i₃ : G.IndList (T₃ ++ [t₃])) (z₂ : G.PathLink [z] P₂)
    (z₃ : G.PathLink [z] (T₃ ++ [t₃])) (l₂₃ : G.PathLink P₂ (T₃ ++ [t₃]).reverse)
    (iR : G.IndList (R ++ [r])) (zR : G.PathLink [z] (R ++ [r])) (hR : R ≠ []) (a₂ : G.Apart R P₂)
    (a₃ : G.Apart R T₃) (c₂ : ∃ v ∈ P₂, G.Adj r v) (c₃ : ∃ v ∈ T₃, G.Adj r v) (n₂ : r ∉ P₂)
    (n₃ : r ∉ T₃) : False := by
  have key : ∀ P : List V, G.Apart R P → (∃ v ∈ P, G.Adj r v) → r ∉ P →
      ∃ A u A₂, P = (A ++ [u]) ++ A₂ ∧ G.PathLink (R ++ [r]) (A ++ [u]).reverse := by
    intro P ha hc hr
    obtain ⟨A, u, A₂, rfl, hu, hA⟩ := List.exists_first hc
    refine ⟨A, u, A₂, by simp, R, r, u, A.reverse, rfl, by simp, hu,
      ha.mono (fun _ h ↦ h) (fun c hc ↦ ?_), fun c hc d hd ↦ ?_⟩
    · simp only [List.mem_cons, List.mem_reverse, List.mem_append] at hc ⊢; tauto
    · obtain rfl := List.mem_singleton.1 hc
      rw [List.mem_reverse] at hd
      exact ⟨by rintro rfl; exact hr (by simp [hd]), hA d hd⟩
  obtain ⟨A, u, A₂, rfl, Ru⟩ := key P₂ a₂ c₂ n₂
  obtain ⟨B, w, B₂, rfl, Rw⟩ := key T₃ a₃ c₃ n₃
  have zr : G.Apart [z] [r] := (zR.left_part hR).2
  have La := (z₂.left_part (by simp)).1
  have Lb := (PathLink.left_part (B := B ++ [w]) (C := B₂ ++ [t₃]) (by simpa using z₃) (by simp)).1
  have iA := i₂.left
  have iB : G.IndList (B ++ [w]) := IndList.left (l₂ := B₂ ++ [t₃]) (by simpa using i₃)
  have AB : G.Apart (A ++ [u]) (B ++ [w]).reverse := by
    have := (PathLink.left_part (B := (B₂ ++ [t₃]).reverse) (C := (B ++ [w]).reverse)
      (by simpa using l₂₃) (by simp)).2
    refine this.mono (fun c hc ↦ ?_) fun _ h ↦ h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto
  have ru := (Ru.right_part (by simp)).1
  have rw' := (Rw.right_part (by simp)).1
  have h1 := hG.odd_cycle (A := [z]) trivial iA (rw'.glue trivial iB.reverse) La
    (PathLink.append_right (by simpa using ru.reverse) AB)
    (PathLink.append_left (by simpa using Lb.reverse) zr.symm)
  have h2 := hG.odd_cycle (A := [z]) trivial iR iA.reverse zR Ru (by simpa using La.reverse)
  have h3 := hG.odd_cycle (A := [z]) trivial iR iB.reverse zR Rw (by simpa using Lb.reverse)
  rw [Nat.odd_iff] at h1 h2 h3
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at h1 h2 h3
  omega

/- Let `P₂` and `P₃` be two paths starting at neighbours of `z` and forming a hole with `z`. A path
`R' ++ [j]` of at least two vertices starting at another neighbour of `z`, apart from `P₃` and
touching `P₂` only at its last vertex `j`, which is not on `P₂`, touches `P₂` exactly in the first
vertex of `P₂` or exactly in an edge `u w`; in the second case there is a pyramid with triangle `j`,
`u`, `w`. -/
theorem EvenHoleFree.ear (hG : G.EvenHoleFree) {z j : V} {P₂ P₃ R' : List V} (i₂ : G.IndList P₂)
    (i₃ : G.IndList P₃) (z₂ : G.PathLink [z] P₂) (z₃ : G.PathLink [z] P₃)
    (l₂₃ : G.PathLink P₂ P₃.reverse) (iR : G.IndList (R' ++ [j])) (zR : G.PathLink [z] (R' ++ [j]))
    (hR : R' ≠ []) (a₂ : G.Apart R' P₂) (a₃ : G.Apart (R' ++ [j]) P₃) (hj : ∃ v ∈ P₂, G.Adj j v)
    (hjP : j ∉ P₂) :
    (∃ x Q, P₂ = x :: Q ∧ G.Adj j x ∧ G.Apart [j] Q) ∨
      ∃ A u w B, P₂ = A ++ u :: w :: B ∧ G.Adj j u ∧ G.Adj j w ∧ G.Apart [j] A ∧ G.Apart [j] B ∧
        G.IsPyramid z (R' ++ [j]) (A ++ [u]) (P₃ ++ (w :: B).reverse) := by
  obtain ⟨A, u, A₂, hA, hu, hA'⟩ := List.exists_first hj
  obtain ⟨B₁, w, B, hB, hw, hB'⟩ := List.exists_last hj
  have zj : G.Apart [z] [j] := (zR.left_part hR).2
  have jA : G.Apart [j] A := by
    intro c hc d hd
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨by rintro rfl; exact hjP (by rw [hA]; simp [hd]), hA' d hd⟩
  have jB : G.Apart [j] B := by
    intro c hc d hd
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨by rintro rfl; exact hjP (by rw [hB]; simp [hd]), hB' d hd⟩
  have mA : ∀ c ∈ A ++ [u], c ∈ P₂ := fun c hc ↦ by
    rw [hA]; simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hc ⊢; tauto
  have mB : ∀ c ∈ w :: B, c ∈ P₂ := fun c hc ↦ by rw [hB]; exact List.mem_append_right _ hc
  have L₁ : G.PathLink (R' ++ [j]) (A ++ [u]).reverse :=
    ⟨R', j, u, A.reverse, rfl, by simp, hu, a₂.mono (fun _ h ↦ h) (fun c hc ↦ mA c (by
      simp only [List.mem_cons, List.mem_reverse, List.mem_append, List.not_mem_nil, or_false]
        at hc ⊢; tauto)), by simpa using jA⟩
  have L₂ : G.PathLink (R' ++ [j]) (w :: B) :=
    ⟨R', j, w, B, rfl, rfl, hw, a₂.mono (fun _ h ↦ h) mB, jB⟩
  have iA : G.IndList (A ++ [u]) := by
    refine IndList.left (l₂ := A₂) ?_
    rw [hA] at i₂; simpa using i₂
  have iB : G.IndList (w :: B) := by rw [hB] at i₂; exact i₂.right
  have zA : G.PathLink [z] (A ++ [u]) := by
    have := z₂
    rw [show P₂ = (A ++ [u]) ++ A₂ by rw [hA]; simp] at this
    exact (this.left_part (by simp)).1
  have B3 : G.PathLink (w :: B) P₃.reverse := by
    have := l₂₃
    rw [hB] at this
    exact (this.right_part (by simp)).1
  have Lz : G.PathLink P₃.reverse [z] := by simpa using z₃.reverse
  have hAB := hA.symm.trans hB
  have h23 := hG.even_legs i₂ i₃ z₂ z₃ l₂₃
  have h1 := hG.odd_cycle (A := [z]) trivial iR iA.reverse zR L₁ (by simpa using zA.reverse)
  -- the hole through the lower part of `P₂`
  have low : G.Apart [z] (w :: B) → Odd ((R'.length + 1) + (B.length + 1) + P₃.length + 1) := by
    intro zB
    have := hG.odd_cycle (A := [z]) trivial iR (C := (w :: B) ++ P₃.reverse)
      (B3.glue iB i₃.reverse) zR (L₂.append_right (by simpa using a₃)) (Lz.append_left zB.symm)
    rw [Nat.odd_iff] at this ⊢
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at this ⊢
    omega
  have h23' : Even ((A ++ u :: A₂).length + P₃.length) := hA ▸ h23
  rw [Nat.even_iff] at h23'
  rw [Nat.odd_iff] at h1
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    at h1 h23'
  rcases List.append_eq_append_iff.1 hAB with ⟨a', h6, h7⟩ | ⟨c', h6, h7⟩
  · cases a' with
    | nil =>
      rw [List.nil_append, List.cons_eq_cons] at h7
      obtain ⟨rfl, rfl⟩ := h7
      cases A with
      | nil => exact .inl ⟨u, A₂, by simpa using hA, hu, jB⟩
      | cons c A =>
        exfalso
        have := low (by
          have := z₂
          rw [hA] at this
          exact (this.left_part (by simp)).2)
        rw [Nat.odd_iff] at this
        simp only [List.length_cons] at h1 h23' this
        omega
    | cons d M =>
      rw [List.cons_append, List.cons_eq_cons] at h7
      obtain ⟨rfl, rfl⟩ := h7
      have hP : P₂ = (A ++ [u]) ++ (M ++ w :: B) := by rw [hA]; simp
      have zMB : G.Apart [z] (M ++ w :: B) := by
        have := z₂
        rw [hP] at this
        exact (this.left_part (by simp)).2
      have zB : G.Apart [z] (w :: B) := (Apart.append_right.1 zMB).2
      have h2 := low zB
      cases M with
      | nil =>
        refine .inr ⟨A, u, w, B, hA, hu, hw, jA, jB, iR, iA, ?_, zR, zA,
          z₃.append_right (Apart.reverse_right.2 zB), L₁, ?_, ?_⟩
        · have := (B3.glue iB i₃.reverse).reverse
          simpa using this
        · have := L₂.append_right (C := P₃.reverse) (by simpa using a₃)
          simpa using this
        · have uw : G.PathLink (A ++ [u]) (w :: B) :=
            PathLink.of_append
            (by rw [← show P₂ = (A ++ [u]) ++ (w :: B) by simpa using hP]; exact i₂)
              (by simp) (by simp)
          have A3 : G.Apart (A ++ [u]) P₃.reverse := by
            have := l₂₃
            rw [hP] at this
            exact (this.right_part (by simp)).2
          have := uw.append_right A3
          simpa using this
      | cons e M =>
        exfalso
        have h8 := IndList.apart_of_append (l₁ := A) (x := u) (y := e) (l₂ := M ++ w :: B)
          (by rw [hA] at i₂; simpa using i₂)
        have ap : G.Apart (A ++ [u]) (w :: B) := by
          rw [Apart.append_left]
          exact ⟨h8.1.mono (fun _ h ↦ h) (fun c hc ↦ List.mem_cons_of_mem _
            (List.mem_append_right _ hc)), h8.2.1.mono (fun _ h ↦ h)
            (fun c hc ↦ List.mem_append_right _ hc)⟩
        have l0 : G.PathLink [j] ((w :: B) ++ P₃.reverse) :=
          PathLink.append_right ⟨[], j, w, B, rfl, rfl, hw, by simp, jB⟩
            (by simpa using (Apart.append_left.1 a₃).2)
        have A3 : G.Apart (A ++ [u]) P₃.reverse := by
          have := l₂₃
          rw [hP] at this
          exact (this.right_part (by simp)).2
        have l1 : G.PathLink (A ++ [u]) [j] := ⟨A, u, j, [], rfl, rfl, hu.symm, jA.symm, by simp⟩
        have h3 := hG.odd_cycle (A := [z] ++ (A ++ [u])) (zA.glue trivial iA) (B := [j]) trivial
          (C := (w :: B) ++ P₃.reverse) (B3.glue iB i₃.reverse) (l1.append_left zj) l0
          ((Lz.append_left zB.symm).append_right (by
            rw [Apart.append_left]; exact ⟨ap.symm, A3.symm⟩))
        rw [Nat.odd_iff] at h2 h3
        simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
          at h2 h3
        omega
  · cases c' with
    | nil =>
      rw [List.nil_append, List.cons_eq_cons] at h7
      obtain ⟨rfl, rfl⟩ := h7
      have h6' : A = B₁ := by simpa using h6
      cases A with
      | nil => exact .inl ⟨w, B, by simpa using hA, hu, jB⟩
      | cons c A =>
        exfalso
        have := low (by
          have := z₂
          rw [hA] at this
          exact (this.left_part (by simp)).2)
        rw [Nat.odd_iff] at this
        simp only [List.length_cons] at h1 h23' this
        omega
    | cons d c' =>
      rw [List.cons_append, List.cons_eq_cons] at h7
      obtain ⟨rfl, -⟩ := h7
      exact absurd hw (hA' w (by rw [h6]; simp))

end SimpleGraph
