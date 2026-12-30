/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Corner

/-!
# Neighbours of a triangle vertex reached from the other legs

Let the first leg of a pyramid be clear (`IsClearLeg`). A neighbour of its triangle vertex `t₁`
joined to another leg avoiding the closed neighbourhood of `t₁` is apart from the rest of the first
leg (`IsPyramidIn.near_apart`), and two such neighbours, joined to the second and to the third leg,
are adjacent (`IsPyramidIn.near_adj`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace IsPyramidIn

variable {W : Set V} {z t₁ t₂ t₃ x₁ x₂ x₃ : V} {E₁ E₂ E₃ : List V}

/-- Let there be no arrow from the second to the first leg. The rest of a path starting at `x₂` does
not touch the first leg, except perhaps in its first vertex, if it lies in `W` and is apart from
`t₁` and from the third leg before the triangle. -/
private theorem list_untouched (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (h21 : ¬ G.LegArrow W (x₂ :: E₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁]) (x₃ :: E₃ ++ [t₃])) {l : List V}
    (il : G.IndList (x₂ :: l)) (lW : ∀ v ∈ l, v ∈ W) (lt : G.Apart l [t₁])
    (l₃ : G.Apart l (x₃ :: E₃)) : G.Apart l E₁ := by
  cases l with
  | nil => simp
  | cons c l =>
    have := S.untouched hG h21 (U := {v | v ∈ c :: l}) il.tail.connOn lW (fun v hv ↦ by
      have := lt v hv t₁ (by simp); exact ⟨this.1, fun h ↦ this.2 h.symm⟩)
      ⟨x₂, by simp, .inr ⟨c, List.mem_cons_self, il.1⟩⟩ (by
        rintro ⟨d, hd, h | ⟨v, hv, h⟩⟩
        exacts [(l₃ d h d hd).1 rfl, (l₃ v hv d hd).2 h.symm])
    exact fun v hv ↦ MeetsList.apart this v hv v (by simp)

/-- Let there be no arrow from the second to the first leg. A neighbour `a` of `t₁` apart from the
third leg is not the end of a path from `x₂` whose inside lies in `W` and is apart from `t₁`, from
the third leg and from `x₁`. -/
private theorem no_far (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (h21 : ¬ G.LegArrow W (x₂ :: E₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁]) (x₃ :: E₃ ++ [t₃])) {a : V}
    {l : List V} (haW : a ∈ W) (hat : G.Adj a t₁) (a₃ : G.Apart [a] (x₃ :: E₃ ++ [t₃]))
    (il : G.IndList (x₂ :: l ++ [a])) (lW : ∀ v ∈ l, v ∈ W) (lt : G.Apart l [t₁])
    (l₃ : G.Apart l (x₃ :: E₃ ++ [t₃])) (l₁ : G.Apart l [x₁]) : False := by
  obtain ⟨x, E, hxE, zx₁, -⟩ := S.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  obtain ⟨x, E, hxE, zx₂, -⟩ := S.swap.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  have h12 := S.apart₁₂
  have h13 := S.apart₁₃
  have h23 := S.rotate.apart₁₂
  have il' : G.IndList (x₂ :: l) := IndList.left (l₂ := [a]) il
  have lE := S.list_untouched hG h21 il' lW lt (Apart.append_right.1 l₃).1
  have lD : G.Apart (x₂ :: l) (x₁ :: E₁) := by
    rw [Apart.cons_left]
    exact ⟨(h12.1.mono (l₃ := [x₂]) (fun _ h ↦ h) (by simp)).symm, Apart.cons_right.2 ⟨l₁, lE⟩⟩
  have lt' : G.Apart (x₂ :: l) [t₁] :=
    Apart.cons_left.2 ⟨(h12.2.2.mono (fun _ h ↦ h) (by simp)).symm, lt⟩
  have lP₃ : G.Apart (x₂ :: l) (x₃ :: E₃ ++ [t₃]) :=
    Apart.cons_left.2 ⟨h23.1.mono (by simp) (fun _ h ↦ h), l₃⟩
  have zA : G.Apart [z] [a] := S.apart_z fun v hv ↦ List.mem_singleton.1 hv ▸ haW
  have zt₁ : G.Apart [z] [t₁] := by
    obtain ⟨x, E, h, -, zE, -⟩ := S.leg
    exact (Apart.append_right.1 zE).2
  have zl : G.PathLink [z] (x₂ :: l) := PathLink.singleton_iff.2 ⟨zx₂, S.apart_z lW⟩
  -- `a` is not in the first leg
  obtain ⟨T, e₀, hT⟩ := List.exists_snoc (l := x₂ :: l) (by simp)
  have he₀ : G.Adj e₀ a := by
    have i : G.IndList (T ++ e₀ :: a :: []) := by
      have : x₂ :: l ++ [a] = T ++ e₀ :: a :: [] := by rw [hT]; simp
      rwa [← this]
    exact i.apart_of_append.2.2
  have haD : a ∉ x₁ :: E₁ := fun h ↦ (lD e₀ (by rw [hT]; simp) a h).2 he₀
  have iP₃ : G.IndList ((x₃ :: E₃ ++ [t₃]) ++ [t₁]) :=
    PathLink.glue ⟨x₃ :: E₃, t₃, t₁, [], rfl, rfl, h13.2.1.symm, h13.2.2.symm,
    by simp⟩ S.pyr.i₃ trivial
  have zP₃ : G.PathLink [z] ((x₃ :: E₃ ++ [t₃]) ++ [t₁]) := S.pyr.z₃.append_right zt₁
  by_cases h : ∃ e ∈ x₁ :: E₁, G.Adj a e
  · obtain ⟨A, e, A₂, hA, hae, hA'⟩ := List.exists_first h
    cases A₂ with
    | cons f A₂ =>
      -- three paths from `z` to `a`
      have eq : x₁ :: E₁ ++ [t₁] = (A ++ [e]) ++ (f :: A₂ ++ [t₁]) := by rw [hA]; simp
      have i₁ := S.pyr.i₁
      have z₁ := S.pyr.z₁
      rw [eq] at i₁ z₁
      have mA : ∀ v ∈ A ++ [e], v ∈ x₁ :: E₁ := fun v hv ↦ by
        rw [hA]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
        tauto
      have iA : G.IndList ((A ++ [e]) ++ [a]) := by
        refine PathLink.glue ⟨A, e, a, [], rfl, rfl, hae.symm, fun v hv y hy ↦ ?_,
          by simp⟩ i₁.left trivial
        obtain rfl := List.mem_singleton.1 hy
        exact ⟨by rintro rfl; exact haD (mA v (by simp [hv])), fun h ↦ hA' v hv h.symm⟩
      have At : G.Apart (A ++ [e]) [t₁] := by
        have i2 : G.IndList (A ++ e :: f :: (A₂ ++ [t₁])) := by simpa using i₁
        have := i2.apart_of_append
        rw [Apart.append_left]
        exact ⟨this.1.mono (fun _ h ↦ h) (by simp), this.2.1.mono (fun _ h ↦ h) (by simp)⟩
      refine hG.no_three_arms (y := z) (a := a) (B₁ := x₂ :: l) (B₂ := A ++ [e])
        (B₃ := (x₃ :: E₃ ++ [t₃]) ++ [t₁]) il iA ?_ (zl.append_right zA)
        ((z₁.left_part (by simp)).1.append_right zA) (zP₃.append_right zA) (by simp) (by simp)
        (lD.mono (fun _ h ↦ h) mA) (Apart.append_right.2 ⟨lP₃, lt'⟩)
        (Apart.append_right.2 ⟨h13.1.mono mA (fun _ h ↦ h), At⟩)
      exact PathLink.glue ⟨_, t₁, a, [], rfl, rfl, hat.symm, a₃.symm, by simp⟩ iP₃ trivial
    | nil =>
      -- a bridge from the second to the first leg
      have hex : ∃ v ∈ l ++ [a], ∃ d ∈ x₂ :: E₂, G.Adj v d := by
        have i : G.IndList (x₂ :: (l ++ [a])) := il
        obtain ⟨c, L, hc⟩ := List.exists_cons_of_ne_nil (l := l ++ [a]) (by simp)
        rw [hc] at i ⊢
        exact ⟨c, by simp, x₂, by simp, i.1.symm⟩
      obtain ⟨L₁, v, R, hL, ⟨d, hd, hvd⟩, hR⟩ := List.exists_last hex
      have mR : ∀ w ∈ v :: R, w ∈ l ++ [a] :=
        fun w hw ↦ by rw [hL]; exact List.mem_append_right _ hw
      have mW : ∀ w ∈ l ++ [a], w ∈ W := fun w hw ↦ by
        rcases List.mem_append.1 hw with h | h
        exacts [lW w h, List.mem_singleton.1 h ▸ haW]
      have iR : G.IndList (v :: R) := by
        have i : G.IndList (l ++ [a]) := il.tail
        rw [hL] at i; exact i.right
      -- a vertex of the second leg other than `x₂` has a neighbour in this leg
      have nbr : ∀ w ∈ x₂ :: E₂, w ∈ W → ∃ d ∈ x₂ :: E₂, G.Adj w d := by
        intro w hw hwW
        rcases List.mem_cons.1 hw with rfl | hw
        · exact absurd zx₂ (S.hzW _ hwW).2
        · obtain ⟨B₁, B₂, hB⟩ := List.append_of_mem hw
          obtain ⟨T, g, hT⟩ := List.exists_snoc (l := x₂ :: B₁) (by simp)
          have i := S.pyr.i₂
          have hE : x₂ :: E₂ = T ++ g :: w :: B₂ := by
            rw [hB, ← List.cons_append, hT]; simp
          rw [hE, List.append_assoc] at i
          exact ⟨g, by rw [hE]; simp, (IndList.apart_of_append (l₁ := T) (x := g) (y := w)
            (l₂ := B₂ ++ [t₂]) (by simpa using i)).2.2.symm⟩
      have nR : ∀ w ∈ R, w ∉ x₂ :: E₂ := fun w hw h ↦ by
        obtain ⟨d, hd, h'⟩ := nbr w h (mW w (mR w (List.mem_cons_of_mem _ hw)))
        exact hR w hw ⟨d, hd, h'⟩
      have hvR : v ∉ x₂ :: E₂ := by
        intro h
        cases R with
        | nil =>
          obtain ⟨-, h'⟩ := List.append_inj' (hL : l ++ [a] = L₁ ++ [v]) rfl
          have : a = v := by simpa using h'
          exact (h12.2.2 t₁ (by simp) v h).2 (this ▸ hat).symm
        | cons c R => exact hR c (by simp) ⟨v, h, iR.1.symm⟩
      obtain ⟨J', j, hJ⟩ := List.exists_snoc (l := v :: R) (by simp)
      have hJ' : l = L₁ ++ J' ∧ a = j := by
        have : l ++ [a] = (L₁ ++ J') ++ [j] := by rw [hL, hJ]; simp
        have := List.append_inj' this rfl
        exact ⟨this.1, by simpa using this.2⟩
      have hea : G.Adj a e := hae
      have B : G.IsLegBridge W (x₂ :: E₂) (x₁ :: E₁) (x₃ :: E₃ ++ [t₃]) (v :: R) := by
        refine ⟨iR, fun w hw ↦ mW w (mR w hw), ⟨v, R, rfl, ⟨d, hd, hvd⟩, fun w hw d hd ↦
          ⟨by rintro rfl; exact nR _ hw hd, fun h ↦ hR w hw ⟨d, hd, h⟩⟩⟩,
          ⟨J', j, hJ, ⟨e, by rw [hA]; simp,
          hJ'.2 ▸ hae⟩, lD.mono (fun w hw ↦ List.mem_cons_of_mem _ (by rw [hJ'.1]; simp [hw]))
          (fun _ h ↦ h)⟩, fun w hw ↦ ?_, fun w hw h ↦ ?_, fun w hw ↦ ?_⟩
        · rcases List.mem_cons.1 hw with rfl | hw
          exacts [hvR, nR w hw]
        · rcases List.mem_append.1 (mR w hw) with h' | h'
          · exact (lD w (List.mem_cons_of_mem _ h') w h).1 rfl
          · exact haD (List.mem_singleton.1 h' ▸ h)
        · rcases List.mem_append.1 (mR w hw) with h' | h'
          · exact l₃ w h'
          · rw [List.mem_singleton.1 h']; exact a₃ a (by simp)
      rcases S.swap.arrow_of_bridge hG B with ⟨h, -⟩ | ⟨-, h, -⟩
      · exact h21 h
      · exact (h a (by rw [hJ, hJ'.2]; simp) t₁ (by simp)).2 hat
  · -- three paths from `z` to `t₁`
    push Not at h
    have aD : G.Apart [a] (x₁ :: E₁) := by
      intro c hc d hd
      obtain rfl := List.mem_singleton.1 hc
      exact ⟨by rintro rfl; exact haD hd, h d hd⟩
    refine hG.no_three_arms (y := z) (a := t₁) (B₁ := x₁ :: E₁) (B₂ := x₂ :: l ++ [a])
      (B₃ := x₃ :: E₃ ++ [t₃]) S.pyr.i₁ ?_ iP₃ S.pyr.z₁
      ((zl.append_right zA).append_right zt₁) zP₃ (by simp) (by simp)
      (Apart.append_right.2 ⟨lD.symm, aD.symm⟩) h13.1 (Apart.append_left.2 ⟨lP₃, a₃⟩)
    exact PathLink.glue ⟨_, a, t₁, [], rfl, rfl, hat, lt', by simp⟩ il trivial

/-- A path starting next to the second leg can be completed to a path from the first vertex of this
leg. -/
private theorem upper_glue (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) {v : V}
    {R : List V} (iR : G.IndList (v :: R)) (hv : ∃ d ∈ x₂ :: E₂, G.Adj v d) (nv : v ∉ x₂ :: E₂)
    (RD : G.Apart R (x₂ :: E₂)) : ∃ U, G.IndList (x₂ :: U ++ v :: R) ∧ ∀ w ∈ U, w ∈ E₂ := by
  obtain ⟨U, -, iU, -, hU, UR, hx⟩ := exists_upper_part S.pyr.i₂ S.pyr.z₂ hv nv RD
  obtain ⟨U', rfl⟩ := hx x₂ E₂ rfl
  refine ⟨U', UR.glue iU iR, fun w hw ↦ ?_⟩
  rcases List.mem_cons.1 (hU w (List.mem_cons_of_mem _ hw)) with rfl | h
  · exact absurd hw (IndList.head_notMem iU)
  · exact h

/-- A path from a neighbour `x` of a path to one of the vertices `s` of this path. -/
private theorem _root_.SimpleGraph.IndList.exists_to {x s : V} {L : List V} (iL : G.IndList L)
    (hx : x ∉ L) (h : ∃ v ∈ L, G.Adj v x) (hs : s ∈ L) :
    ∃ M, G.IndList (x :: M) ∧ (∀ v ∈ M, v ∈ L) ∧ s ∈ M := by
  obtain ⟨v, hv, hvx⟩ := h
  by_cases hsx : G.Adj x s
  · exact ⟨[s], ⟨hsx, by simp, trivial⟩, by simpa using hs, by simp⟩
  · have hsv : s ≠ v := by rintro rfl; exact hsx hvx.symm
    have : G.Attached {v | v ∈ L} s := by
      rcases (iL.connOn s hs v hv).cases_head with h | ⟨c, h, -⟩
      exacts [absurd h hsv, ⟨c, h.2, h.1⟩]
    obtain ⟨l, il, -, hl⟩ := exists_indList iL.connOn (x := x) (y := s)
      (by rintro rfl; exact hx hs) hsx ⟨v, hv, hvx.symm⟩ this
    refine ⟨l ++ [s], il, fun w hw ↦ ?_, by simp⟩
    rcases List.mem_append.1 hw with h | h
    exacts [hl w h, List.mem_singleton.1 h ▸ hs]

/-- Parity: let `a` be the last vertex of a path in `W` apart from the third leg, and the only
neighbour of `t₁` on it. If only the first vertex `v` of the path touches the second leg, it does
not touch it exactly in an edge. -/
private theorem no_edge_from_tip (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) {a v u w : V} {R A B : List V}
    (hat : G.Adj a t₁) (iQ : G.IndList (v :: R ++ [a])) (QW : ∀ q ∈ v :: R ++ [a], q ∈ W)
    (Qt : G.Apart (v :: R) [t₁]) (Q₃ : G.Apart (v :: R ++ [a]) (x₃ :: E₃ ++ [t₃]))
    (Q₂ : G.Apart (R ++ [a]) (x₂ :: E₂ ++ [t₂])) (eq : x₂ :: E₂ ++ [t₂] = A ++ u :: w :: B)
    (vu : G.Adj v u) (vw : G.Adj v w) (vA : G.Apart [v] A) (vB : G.Apart [v] B) : False := by
  have h12 := S.apart₁₂
  have h13 := S.apart₁₃
  have zt₁ : G.Apart [z] [t₁] := by
    obtain ⟨x, E, h, -, zE, -⟩ := S.leg
    exact (Apart.append_right.1 zE).2
  have e₂ : x₂ :: E₂ ++ [t₂] = (A ++ [u]) ++ (w :: B) := by rw [eq]; simp
  have i₂ := S.pyr.i₂
  have z₂ := S.pyr.z₂
  have l₂₃ := S.pyr.l₂₃
  rw [e₂] at i₂ z₂ l₂₃
  have mA : ∀ c ∈ A ++ [u], c ∈ x₂ :: E₂ ++ [t₂] := fun c hc ↦ by
    rw [e₂]; exact List.mem_append_left _ hc
  have mB : ∀ c ∈ w :: B, c ∈ x₂ :: E₂ ++ [t₂] := fun c hc ↦ by
    rw [e₂]; exact List.mem_append_right _ hc
  obtain ⟨T, e, hT⟩ := List.exists_snoc (l := w :: B) (by simp)
  have hTe : x₂ :: E₂ = A ++ [u] ++ T ∧ t₂ = e := by
    have : (x₂ :: E₂) ++ [t₂] = (A ++ [u] ++ T) ++ [e] := by rw [e₂, hT]; simp
    have := List.append_inj' this rfl
    exact ⟨this.1, by simpa using this.2⟩
  obtain ⟨hD, rfl⟩ := hTe
  have t₁A : G.Apart [t₁] (A ++ [u]) := h12.2.2.mono (fun _ h ↦ h) fun c hc ↦ by
    rw [hD]; exact List.mem_append_left _ hc
  have Bt : G.PathLink (w :: B) [t₁] := by
    rw [hT]
    refine ⟨T, t₂, t₁, [], rfl, rfl, h12.2.1.symm, fun c hc y hy ↦ ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hy
    have := h12.2.2 y (by simp) c (by rw [hD]; exact List.mem_append_right _ hc)
    exact ⟨this.1.symm, fun h ↦ this.2 h.symm⟩
  have aQ : G.PathLink (v :: R ++ [a]) [t₁] := ⟨v :: R, a, t₁, [], rfl, rfl, hat, Qt, by simp⟩
  have QB : G.PathLink (v :: R ++ [a]).reverse (w :: B) := by
    rw [List.cons_append, List.reverse_cons]
    exact ⟨_, v, w, B, rfl, rfl, vw, Apart.reverse_left.2 (Q₂.mono (fun _ h ↦ h) mB), vB⟩
  have o1 := hG.odd_cycle (A := [t₁]) trivial iQ.reverse i₂.right (by simpa using aQ.reverse) QB Bt
  have iC : G.IndList ((v :: R ++ [a]) ++ ([t₁] ++ (x₃ :: E₃ ++ [t₃]).reverse)) := by
    have l1 : G.PathLink [t₁] (x₃ :: E₃ ++ [t₃]).reverse := by
      rw [List.reverse_append]
      exact PathLink.singleton_iff.2 ⟨h13.2.1, Apart.reverse_right.2 h13.2.2⟩
    exact (aQ.append_right (Apart.reverse_right.2 Q₃)).glue iQ (l1.glue trivial S.pyr.i₃.reverse)
  have o2 := hG.odd_cycle (A := [z]) trivial (B := A ++ [u]) i₂.left iC (z₂.left_part (by simp)).1
    (PathLink.append_right (PathLink.append_right ⟨A, u, v, R ++ [a], rfl, rfl, vu.symm, by
        rw [Apart.cons_right]
        exact ⟨vA.symm, Q₂.symm.mono (fun c hc ↦ mA c (List.mem_append_left _ hc)) (fun _ h ↦ h)⟩,
      Q₂.symm.mono (fun c hc ↦ mA c (List.mem_append_right _ hc)) (fun _ h ↦ h)⟩ t₁A.symm |>
        fun h ↦ h) (l₂₃.right_part (by simp)).2 |> fun h ↦ by simpa [List.append_assoc] using h)
    (PathLink.append_left (PathLink.append_left (by simpa using S.pyr.z₃.reverse) zt₁.symm)
      (S.apart_z QW).symm)
  have ev := hG.even_legs S.pyr.i₂ S.pyr.i₃ S.pyr.z₂ S.pyr.z₃ S.pyr.l₂₃
  rw [eq] at ev
  rw [Nat.odd_iff] at o1 o2
  rw [Nat.even_iff] at ev
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at o1 o2 ev
  omega

/-- Let the first leg be clear, and `a` a neighbour of `t₁` joined to the second leg avoiding the
closed neighbourhood of `t₁`. There is a path from `x₂` to `a` whose inside lies in `W` and is apart
from the third leg and from the first leg except perhaps `x₁`, and `a` is apart from the third leg
before the triangle. -/
private theorem side_data (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (C : G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) {a : V} (haW : a ∈ W)
    (hat : G.Adj a t₁) (h : G.LegSide W t₁ x₂ E₂ a) : ∃ l, G.IndList (x₂ :: l ++ [a]) ∧
      (∀ v ∈ l, v ∈ W) ∧ G.Apart l (E₁ ++ [t₁]) ∧ G.Apart l (x₃ :: E₃ ++ [t₃]) ∧
        G.Apart [a] (x₃ :: E₃) := by
  obtain ⟨x, E, hxE, zx₃, -, hE₃W, -⟩ := S.rotate.rotate.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  have h13 := S.apart₁₃
  have aD₃ : G.Apart [a] (x₃ :: E₃) := by
    intro c hc d hd
    obtain rfl := List.mem_singleton.1 hc
    refine ⟨by rintro rfl; exact (h13.2.2 t₁ (by simp) c hd).2 hat.symm, fun had ↦ ?_⟩
    refine S.no_common hG C.h₂ C.h₃ C.hJ haW hat h ?_
    rcases List.mem_cons.1 hd with rfl | hd
    · exact .inl had
    · refine .inr ⟨{v | v ∈ E₃}, IndList.connOn (IndList.left (l₂ := [t₃]) S.pyr.i₃.tail),
        fun v hv ↦ hE₃W v (List.mem_append_left _ hv), fun v hv ↦ ?_,
        ⟨d, List.mem_cons_of_mem _ hd, .inl hd⟩, d, hd, had⟩
      have := h13.2.2 t₁ (by simp) v (List.mem_cons_of_mem _ hv)
      exact ⟨this.1.symm, this.2⟩
  obtain ⟨F, l, c, wF, f, n₃, uF, il, hl, -, -⟩ := S.exists_side_path hG C.h₂ C.hJ haW h
  have lW : ∀ v ∈ l, v ∈ W := fun v hv ↦ wF (hl v hv)
  have lt : G.Apart l [t₁] := by
    intro v hv y hy
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨(f v (hl v hv)).1, fun h ↦ (f v (hl v hv)).2 h.symm⟩
  have il' : G.IndList (x₂ :: l) := IndList.left (l₂ := [a]) il
  have lE : G.Apart l (E₁ ++ [t₁]) := Apart.append_right.2
    ⟨fun v hv ↦ MeetsList.apart uF v (hl v hv) v (List.mem_singleton.2 rfl), lt⟩
  have lD₃ : G.Apart l (x₃ :: E₃) := fun v hv ↦
    MeetsList.apart n₃ v (hl v hv) v (List.mem_singleton.2 rfl)
  exact ⟨l, il, lW, lE, Apart.append_right.2 ⟨lD₃, S.tip' hG il' lW lE lD₃⟩, aD₃⟩

/-- The path `v :: R ++ [a]` touches the second leg exactly in the edge `u w`, at its first vertex,
and it touches the first vertex `x₁` of the first leg. -/
private structure _root_.SimpleGraph.IsApproach (G : SimpleGraph V) (W : Set V) (x₁ : V)
    (E₁ : List V) (t₁ x₂ : V) (E₂ : List V) (t₂ : V) (P₃ : List V) (a v : V) (R A : List V)
    (u w : V) (B : List V) : Prop where
  iQ : G.IndList (v :: R ++ [a])
  QW : ∀ q ∈ v :: R, q ∈ W
  QE : G.Apart (v :: R) (E₁ ++ [t₁])
  Q₃ : G.Apart (v :: R) P₃
  RD : G.Apart R (x₂ :: E₂)
  nv : v ∉ x₂ :: E₂
  hx : ∃ r ∈ v :: R, G.Adj r x₁
  eq : x₂ :: E₂ ++ [t₂] = A ++ u :: w :: B
  vu : G.Adj v u
  vw : G.Adj v w
  vA : G.Apart [v] A
  vB : G.Apart [v] B
  hA : A ≠ []

/-- A path from the first vertex of the second leg to `a` can be chosen apart from `x₁`, or its last
part is an approach. -/
private theorem approach (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (h21 : ¬ G.LegArrow W (x₂ :: E₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁]) (x₃ :: E₃ ++ [t₃])) {a : V}
    {l : List V} (haW : a ∈ W) (aD₂ : G.Apart [a] (x₂ :: E₂)) (il : G.IndList (x₂ :: l ++ [a]))
    (lW : ∀ v ∈ l, v ∈ W) (lE : G.Apart l (E₁ ++ [t₁])) (l₃ : G.Apart l (x₃ :: E₃ ++ [t₃])) :
    (∃ l, G.IndList (x₂ :: l ++ [a]) ∧ (∀ v ∈ l, v ∈ W) ∧ G.Apart l [t₁] ∧
      G.Apart l (x₃ :: E₃ ++ [t₃]) ∧ G.Apart l [x₁]) ∨ ∃ v R A u w B,
        G.IsApproach W x₁ E₁ t₁ x₂ E₂ t₂ (x₃ :: E₃ ++ [t₃]) a v R A u w B := by
  obtain ⟨x, E, hxE, zx₁, -⟩ := S.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  obtain ⟨x, E, hxE, zx₂, -, hE₂W, -⟩ := S.swap.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  have h12 := S.apart₁₂
  have h23 := S.rotate.apart₁₂
  have lt := (Apart.append_right.1 lE).2
  have E₂W : ∀ v ∈ E₂, v ∈ W := fun v hv ↦ hE₂W v (List.mem_append_left _ hv)
  have E₂t : G.Apart E₂ [t₁] := (h12.2.2.mono (fun _ h ↦ h) fun _ h ↦ List.mem_cons_of_mem _ h).symm
  have E₂₃ : G.Apart E₂ (x₃ :: E₃ ++ [t₃]) :=
    h23.1.mono (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h
  have E₂₁ : G.Apart E₂ [x₁] := (h12.1.mono (l := [x₁]) (by simp) fun _ h ↦
    List.mem_cons_of_mem _ (List.mem_append_left _ h)).symm
  have l0 : l ≠ [] := by
    rintro rfl
    exact (aD₂ a (by simp) x₂ (by simp)).2 il.1.symm
  -- a vertex of the second leg in `W` has a neighbour in this leg
  have nbr : ∀ w ∈ x₂ :: E₂, w ∈ W → ∃ d ∈ x₂ :: E₂, G.Adj w d := by
    intro w hw hwW
    rcases List.mem_cons.1 hw with rfl | hw
    · exact absurd zx₂ (S.hzW _ hwW).2
    · obtain ⟨B₁, B₂, hB⟩ := List.append_of_mem hw
      obtain ⟨T, g, hT⟩ := List.exists_snoc (l := x₂ :: B₁) (by simp)
      have i := S.pyr.i₂
      have hE : x₂ :: E₂ = T ++ g :: w :: B₂ := by
        rw [hB, ← List.cons_append, hT]; simp
      rw [hE, List.append_assoc] at i
      exact ⟨g, by rw [hE]; simp, (IndList.apart_of_append (l₁ := T) (x := g) (y := w)
        (l₂ := B₂ ++ [t₂]) (by simpa using i)).2.2.symm⟩
  -- the last vertex next to the second leg
  obtain ⟨L₁, v, R, rfl, hv, hR⟩ :=
    List.exists_last (l := l) (p := fun v ↦ ∃ d ∈ x₂ :: E₂, G.Adj v d) (by
    obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil l0
    exact ⟨c, by simp, x₂, by simp, il.1.symm⟩)
  have mR : ∀ w ∈ v :: R, w ∈ L₁ ++ v :: R := fun w hw ↦ List.mem_append_right _ hw
  have RD : G.Apart R (x₂ :: E₂) := fun w hw d hd ↦ ⟨by
    rintro rfl
    obtain ⟨d, hd, h⟩ := nbr w hd (lW w (mR w (List.mem_cons_of_mem _ hw)))
    exact hR w hw ⟨d, hd, h⟩, fun h ↦ hR w hw ⟨d, hd, h⟩⟩
  have iQ : G.IndList (v :: R ++ [a]) := by
    have i : G.IndList (L₁ ++ (v :: R ++ [a])) := by
      have : G.IndList ((L₁ ++ v :: R) ++ [a]) := il.tail
      simpa using this
    exact i.right
  have RaD : G.Apart (R ++ [a]) (x₂ :: E₂) := Apart.append_left.2 ⟨RD, aD₂⟩
  have nv : v ∉ x₂ :: E₂ := by
    intro h
    obtain ⟨c, T, hc⟩ := List.exists_cons_of_ne_nil (l := R ++ [a]) (by simp)
    have i : G.IndList (v :: (R ++ [a])) := iQ
    rw [hc] at i RaD
    exact (RaD c (by simp) v h).2 i.1.symm
  have vW : v ∈ W := lW v (mR v (by simp))
  have QW : ∀ q ∈ v :: R ++ [a], q ∈ W := fun q hq ↦ by
    rcases List.mem_append.1 hq with h | h
    exacts [lW q (mR q h), List.mem_singleton.1 h ▸ haW]
  have Qt : G.Apart (v :: R) [t₁] := lt.mono mR fun _ h ↦ h
  obtain ⟨U, iU, hU⟩ := S.upper_glue (IndList.left (l₂ := [a]) iQ) hv nv RD
  have x₁n : ∀ q ∈ v :: R ++ [a], q ≠ x₁ := by
    rintro q hq rfl; exact (S.hzW _ (QW _ hq)).2 zx₁
  -- the first vertex of the first leg touches the path
  by_cases hx : ∃ r ∈ v :: R, G.Adj r x₁
  swap
  · push Not at hx
    have iU' : G.IndList (x₂ :: (U ++ v :: R) ++ [a]) := by
      obtain ⟨T, e₀, hT⟩ := List.exists_snoc (l := v :: R) (by simp)
      have i1 : G.IndList (T ++ e₀ :: a :: []) := by
        have : v :: R ++ [a] = T ++ e₀ :: a :: [] := by rw [hT]; simp
        rwa [← this]
      refine PathLink.glue ⟨x₂ :: U ++ T, e₀, a, [], ?_, rfl, i1.apart_of_append.2.2, ?_,
        by simp⟩ iU trivial
      · rw [← List.cons_append, hT]; simp
      · rw [Apart.append_left]
        exact ⟨(aD₂.mono (fun _ h ↦ h) fun w hw ↦ by
          rcases List.mem_cons.1 hw with rfl | hw
          exacts [by simp, List.mem_cons_of_mem _ (hU w hw)]).symm, i1.apart_of_append.1⟩
    refine .inl ⟨_, iU', fun q hq ↦ ?_, ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hq with h | h
      exacts [E₂W q (hU q h), lW q (mR q h)]
    · exact Apart.append_left.2 ⟨E₂t.mono hU fun _ h ↦ h, Qt⟩
    · exact Apart.append_left.2 ⟨E₂₃.mono hU fun _ h ↦ h, l₃.mono mR fun _ h ↦ h⟩
    · refine Apart.append_left.2 ⟨E₂₁.mono hU fun _ h ↦ h, fun q hq y hy ↦ ?_⟩
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨x₁n q (List.mem_append_left _ hq), hx q hq⟩
  -- the path touches the second leg exactly in an edge
  obtain ⟨J₀, r, R₂, hJ, hr, hJ₀⟩ := List.exists_first hx
  have mJ : ∀ q ∈ J₀ ++ [r], q ∈ v :: R := fun q hq ↦ by
    rw [hJ]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto
  have iJ : G.IndList (J₀ ++ [r]) := by
    have i := IndList.left (l₂ := [a]) iQ
    rw [hJ, show J₀ ++ r :: R₂ = (J₀ ++ [r]) ++ R₂ by simp] at i
    exact i.left
  obtain ⟨K, hK, mK⟩ : ∃ K, J₀ ++ [r] = v :: K ∧ ∀ q ∈ K, q ∈ R := by
    cases J₀ with
    | nil =>
      rw [List.nil_append, List.cons_eq_cons] at hJ
      exact ⟨[], by simp [hJ.1], by simp⟩
    | cons c J₀ =>
      rw [List.cons_append, List.cons_eq_cons] at hJ
      refine ⟨J₀ ++ [r], by simp [hJ.1], fun q hq ↦ ?_⟩
      rw [hJ.2]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      tauto
  have B : G.IsLegBridge W (x₂ :: E₂) (x₁ :: E₁) (x₃ :: E₃ ++ [t₃]) (J₀ ++ [r]) := by
    refine ⟨iJ, fun q hq ↦ lW q (mR q (mJ q hq)), ⟨v, K, hK, hv, RD.mono mK fun _ h ↦ h⟩,
      ⟨J₀, r, rfl, ⟨x₁, by simp, hr⟩, ?_⟩, fun q hq ↦ ?_, fun q hq h ↦ ?_,
      l₃.mono (fun q hq ↦ mR q (mJ q hq)) fun _ h ↦ h⟩
    · refine Apart.cons_right.2 ⟨fun q hq y hy ↦ ?_, fun q hq d hd ↦
        lE q (mR q (mJ q (by simp [hq]))) d
        (by simp [hd])⟩
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨x₁n q (List.mem_append_left _ (mJ q (by simp [hq]))), hJ₀ q hq⟩
    · rw [hK] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      exacts [nv, fun h ↦ (RD q (mK q hq) q h).1 rfl]
    · rcases List.mem_cons.1 h with rfl | h
      · exact x₁n q (List.mem_append_left _ (mJ q hq)) rfl
      · exact (lE q (mR q (mJ q hq)) q (by simp [h])).1 rfl
  obtain ⟨u', hu', v', hv', hvu'⟩ : ∃ u ∈ E₂, ∃ v ∈ J₀ ++ [r], G.Adj v u := by
    rcases S.swap.arrow_of_bridge hG B with ⟨h, -⟩ | ⟨-, -, h⟩
    exacts [absurd h h21, h]
  obtain ⟨K', j, hj, aK, hc⟩ := S.side hG B.reverse
  have hj' : v = j ∧ K = K'.reverse := by
    have := congrArg List.reverse hj
    rw [List.reverse_reverse, hK] at this
    simpa using this
  obtain ⟨rfl, rfl⟩ := hj'
  have hvu : G.Adj v u' := by
    rw [hK] at hv'
    rcases List.mem_cons.1 hv' with rfl | h
    · exact hvu'
    · exact absurd hvu' (aK v' (List.mem_reverse.1 h) u' (by simp [hu'])).2
  obtain ⟨A, u, w, B', eq, vu, vw, vA, vB, hA⟩ : ∃ A u w B, x₂ :: E₂ ++ [t₂] = A ++ u :: w :: B ∧
      G.Adj v u ∧ G.Adj v w ∧ G.Apart [v] A ∧ G.Apart [v] B ∧ A ≠ [] := by
    rcases hc with ⟨y, Q, h1, h2, h3⟩ | h
    · rw [List.cons_append, List.cons_eq_cons] at h1
      exact absurd hvu (h3 v (by simp) u' (by rw [← h1.2]; simp [hu'])).2
    · exact h
  exact .inr ⟨v, R, A, u, w, B', IndList.left (l₂ := []) (by simpa using iQ), fun q hq ↦
    QW q (List.mem_append_left _ hq), lE.mono mR fun _ h ↦ h, l₃.mono mR fun _ h ↦ h, RD, nv, hx,
    eq, vu, vw, vA, vB, hA⟩

/-- Parity: let `v` be a neighbour of `x₁` touching the second leg exactly in an edge `u w`. Then
the part of the leg before `w` has an even number of vertices, and if a path starting at `v`, apart
from `x₁`, from the second leg and from the third leg otherwise, touches `t₂`, then `v` touches
`t₂`. -/
private theorem edge_parity (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) {v u w : V} {R A B' : List V}
    (iQ : G.IndList (v :: R)) (QW : ∀ q ∈ v :: R, q ∈ W)
    (Q₃ : G.Apart (v :: R) (x₃ :: E₃ ++ [t₃])) (RaD : G.Apart R (x₂ :: E₂))
    (hvx : G.Adj v x₁) (xR : ∀ q ∈ R, ¬ G.Adj q x₁) (eq : x₂ :: E₂ ++ [t₂] = A ++ u :: w :: B')
    (vu : G.Adj v u) (vw : G.Adj v w) (vA : G.Apart [v] A) (vB : G.Apart [v] B') :
    Odd A.length ∧ ((∃ s ∈ R, G.Adj s t₂) → B' = [] ∧ w = t₂) := by
  obtain ⟨x, E, hxE, zx₁, -⟩ := S.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  have h12 := S.apart₁₂
  have h13 := S.apart₁₃
  have h23 := S.rotate.apart₁₂
  have vW : v ∈ W := QW v (by simp)
  have x₁n : ∀ q ∈ v :: R, q ≠ x₁ := by
    rintro q hq rfl; exact (S.hzW _ (QW _ hq)).2 zx₁
  have zv : G.Apart [z] [v] := S.apart_z fun q hq ↦ List.mem_singleton.1 hq ▸ vW
  have zt₂ : G.Apart [z] [t₂] := by
    obtain ⟨x, E, h, -, zE, -⟩ := S.swap.leg
    exact (Apart.append_right.1 zE).2
  have e₂ : x₂ :: E₂ ++ [t₂] = (A ++ [u]) ++ (w :: B') := by rw [eq]; simp
  have i₂ := S.pyr.i₂
  have z₂ := S.pyr.z₂
  have l₂₃ := S.pyr.l₂₃
  rw [e₂] at i₂ z₂ l₂₃
  have mA : ∀ c ∈ A ++ [u], c ∈ x₂ :: E₂ := by
    obtain ⟨T, e, hT⟩ := List.exists_snoc (l := w :: B') (by simp)
    have : (x₂ :: E₂) ++ [t₂] = (A ++ [u] ++ T) ++ [e] := by rw [e₂, hT]; simp
    have := (List.append_inj' this rfl).1
    intro c hc; rw [this]; exact List.mem_append_left _ hc
  have x₁A : G.Apart [x₁] (A ++ [u]) :=
    h12.1.mono (by simp) fun c hc ↦ List.mem_append_left _ (mA c hc)
  have zA := (z₂.left_part (by simp)).1
  have p0 :=
    hG.odd_cycle (A := [z]) trivial (B := [x₁, v]) ⟨hvx.symm, by simp, trivial⟩ i₂.left.reverse
    (PathLink.singleton_iff.2 ⟨zx₁, zv⟩)
    ⟨[x₁], v, u, A.reverse, rfl, by simp, vu, by
      rw [Apart.cons_right, Apart.reverse_right]
      exact ⟨(Apart.append_right.1 x₁A).2, (Apart.append_right.1 x₁A).1⟩, Apart.reverse_right.2 vA⟩
    (by simpa using zA.reverse)
  -- the vertex `t₂` is the last one of the second leg
  have hlast : B' = [] ∧ w = t₂ ∨ t₂ ∈ B' := by
    rcases B'.eq_nil_or_concat with rfl | ⟨T, e, rfl⟩
    · left
      have : (x₂ :: E₂) ++ [t₂] = (A ++ [u]) ++ [w] := e₂
      have := (List.append_inj' this rfl).2
      exact ⟨rfl, by simpa using this.symm⟩
    · right
      have : (x₂ :: E₂) ++ [t₂] = (A ++ u :: w :: T) ++ [e] := by rw [eq]; simp
      have := (List.append_inj' this rfl).2
      have : t₂ = e := by simpa using this
      rw [this]; simp
  have lt₂ : G.PathLink [t₂] (x₃ :: E₃ ++ [t₃]).reverse := by
    rw [List.reverse_append]
    exact PathLink.singleton_iff.2 ⟨h23.2.1, Apart.reverse_right.2 h23.2.2⟩
  have it₂ : G.IndList ([t₂] ++ (x₃ :: E₃ ++ [t₃]).reverse) := lt₂.glue trivial S.pyr.i₃.reverse
  refine ⟨?_, fun hs ↦ ?_⟩
  · rw [Nat.odd_iff] at p0 ⊢
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at p0
    omega
  by_contra hB
  have hvt : ¬ G.Adj v t₂ := fun hvt ↦ hB (hlast.resolve_right fun h ↦ (vB v (by simp) t₂ h).2 hvt)
  have ht₂B : t₂ ∈ B' := hlast.resolve_left hB
  obtain ⟨R₁, s, R₃, hRs, hst, hR₁⟩ := List.exists_first hs
  have eQ : v :: R = (v :: R₁ ++ [s]) ++ R₃ := by rw [hRs]; simp
  have mQ : ∀ q ∈ v :: R₁ ++ [s], q ∈ v :: R := fun q hq ↦ by
    rw [eQ]; exact List.mem_append_left _ hq
  have mQ' : ∀ q ∈ R₁ ++ [s], q ∈ R := fun q hq ↦ by
    rw [hRs]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto
  have iS : G.IndList (v :: R₁ ++ [s]) := by rw [eQ] at iQ; exact iQ.left
  have nt₂ : ∀ q ∈ v :: R, q ≠ t₂ := by
    rintro q hq rfl
    exact (Q₃ q hq t₃ (by simp)).2 h23.2.1
  have St : G.PathLink (v :: R₁ ++ [s]) [t₂] := by
    refine ⟨v :: R₁, s, t₂, [], rfl, rfl, hst, fun q hq y hy ↦ ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hy
    refine ⟨nt₂ q (mQ q (List.mem_append_left _ hq)), ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    exacts [hvt, hR₁ q hq]
  have S₃ : G.Apart (v :: R₁ ++ [s]) (x₃ :: E₃ ++ [t₃]).reverse :=
    Apart.reverse_right.2 (Q₃.mono mQ fun _ h ↦ h)
  have iC : G.IndList ((v :: R₁ ++ [s]) ++ ([t₂] ++ (x₃ :: E₃ ++ [t₃]).reverse)) :=
    (St.append_right S₃).glue iS it₂
  have At : G.Apart (A ++ [u]) [t₂] := by
    have := (IndList.apart_of_append (l₁ := A) (x := u) (y := w) (l₂ := B') (by simpa using i₂))
    rw [Apart.append_left]
    exact ⟨this.1.mono (fun _ h ↦ h) (by simp [ht₂B]), this.2.1.mono (fun _ h ↦ h) (by simp [ht₂B])⟩
  have zS : G.Apart [z] (v :: R₁ ++ [s]) := S.apart_z fun q hq ↦ QW q (mQ q hq)
  have zC : G.PathLink ([t₂] ++ (x₃ :: E₃ ++ [t₃]).reverse) [z] :=
    PathLink.append_left (by simpa using S.pyr.z₃.reverse) zt₂.symm
  have AS : G.PathLink (A ++ [u]) (v :: (R₁ ++ [s])) :=
    ⟨A, u, v, R₁ ++ [s], rfl, rfl, vu.symm, Apart.cons_right.2 ⟨vA.symm, (RaD.mono mQ' fun c hc ↦
      mA c (List.mem_append_left _ hc)).symm⟩, (RaD.mono mQ' fun c hc ↦
      mA c (List.mem_append_right _ hc)).symm⟩
  have k2 := hG.odd_cycle (A := [z]) trivial i₂.left iC zA
    (PathLink.append_right AS (Apart.append_right.2 ⟨At, (l₂₃.right_part (by simp)).2⟩))
    (PathLink.append_left zC zS.symm)
  have x₁S : G.PathLink [x₁] (v :: (R₁ ++ [s])) :=
    PathLink.singleton_iff.2 ⟨hvx.symm, fun c hc q hq ↦ by
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨(x₁n q (List.mem_cons_of_mem _ (mQ' q hq))).symm, fun h ↦ xR q (mQ' q hq) h.symm⟩⟩
  have x₁t : G.Apart [x₁] ([t₂] ++ (x₃ :: E₃ ++ [t₃]).reverse) := Apart.append_right.2
    ⟨h12.1.mono (by simp) (by simp), Apart.reverse_right.2 (h13.1.mono (by simp) fun _ h ↦ h)⟩
  have k3 := hG.odd_cycle (A := [z]) trivial (B := [x₁] ++ (v :: R₁ ++ [s])) (x₁S.glue trivial iS)
    it₂ ((PathLink.singleton_iff.2 ⟨zx₁, by simp⟩ : G.PathLink [z] [x₁]).append_right zS)
    (PathLink.append_left (St.append_right S₃) x₁t) zC
  rw [Nat.odd_iff] at p0 k2 k3
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at p0 k2 k3
  omega

/-- **Neighbours of `t₁`.** If the first leg of a pyramid is clear, then every neighbour of `t₁`
joined to the second leg avoiding the closed neighbourhood of `t₁` is adjacent to `t₃`. -/
private theorem near (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (C : G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) {a : V} (haW : a ∈ W)
    (hat : G.Adj a t₁) (h : G.LegSide W t₁ x₂ E₂ a) : G.Adj a t₃ := by
  by_contra at₃
  obtain ⟨x, E, hxE, zx₁, -⟩ := S.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  obtain ⟨x, E, hxE, zx₂, -, hE₂W, -⟩ := S.swap.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  obtain ⟨x, E, hxE, zx₃, -, hE₃W, -⟩ := S.rotate.rotate.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  have h12 := S.apart₁₂
  have h13 := S.apart₁₃
  have h23 := S.rotate.apart₁₂
  obtain ⟨l, il, lW, lE, l₃, aD₃⟩ := S.side_data hG C haW hat h
  have lt : G.Apart l [t₁] := (Apart.append_right.1 lE).2
  have a₃ : G.Apart [a] (x₃ :: E₃ ++ [t₃]) := by
    refine Apart.append_right.2 ⟨aD₃, apart_singleton.2 ⟨?_, at₃⟩⟩
    rintro rfl
    obtain ⟨T, e₀, hT⟩ := List.exists_snoc (l := x₂ :: l) (by simp)
    have i : G.IndList (T ++ e₀ :: a :: []) := by
      have : x₂ :: l ++ [a] = T ++ e₀ :: a :: [] := by rw [hT]; simp
      rwa [← this]
    have : e₀ ∈ x₂ :: l := by rw [hT]; simp
    refine (?_ : G.Apart (x₂ :: l) [a]) e₀ this a (by simp) |>.2 i.apart_of_append.2.2
    exact Apart.cons_left.2 ⟨h23.1.mono (by simp) (by simp), l₃.mono (fun _ h ↦ h) (by simp)⟩
  -- the parts of the second leg are apart from the others
  have E₂W : ∀ v ∈ E₂, v ∈ W := fun v hv ↦ hE₂W v (List.mem_append_left _ hv)
  have E₂t : G.Apart E₂ [t₁] := (h12.2.2.mono (fun _ h ↦ h) fun _ h ↦ List.mem_cons_of_mem _ h).symm
  have E₂₃ : G.Apart E₂ (x₃ :: E₃ ++ [t₃]) :=
    h23.1.mono (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h
  have E₂₁ : G.Apart E₂ [x₁] := (h12.1.mono (l := [x₁]) (by simp) fun _ h ↦
    List.mem_cons_of_mem _ (List.mem_append_left _ h)).symm
  have aD₂n : a ∉ x₂ :: E₂ := fun h ↦ (h12.2.2 t₁ (by simp) a h).2 hat.symm
  -- `a` is apart from the second leg
  have aD₂ : G.Apart [a] (x₂ :: E₂) := by
    by_contra hc
    have : ∃ d ∈ x₂ :: E₂, G.Adj a d := by
      by_contra! hc'
      refine hc fun c hc d hd ↦ ?_
      obtain rfl := List.mem_singleton.1 hc
      exact ⟨by rintro rfl; exact aD₂n hd, hc' d hd⟩
    obtain ⟨U, iU, hU⟩ := S.upper_glue (v := a) (R := []) trivial this aD₂n (by simp)
    exact S.no_far hG C.h₂ haW hat a₃ iU (fun v hv ↦ E₂W v (hU v hv)) (E₂t.mono hU fun _ h ↦ h)
      (E₂₃.mono hU fun _ h ↦ h) (E₂₁.mono hU fun _ h ↦ h)
  obtain ⟨l', il', lW', lt', l₃', l₁'⟩ | ⟨v, R, A, u, w, B', Q⟩ :=
    S.approach hG C.h₂ haW aD₂ il lW lE l₃
  · exact S.no_far hG C.h₂ haW hat a₃ il' lW' lt' l₃' l₁'
  obtain ⟨iQ, QW', QE, Q₃', RD, nv, hx, eq, vu, vw, vA, vB, hA⟩ := Q
  have RaD : G.Apart (R ++ [a]) (x₂ :: E₂) := Apart.append_left.2 ⟨RD, aD₂⟩
  have vW : v ∈ W := QW' v (by simp)
  have QW : ∀ q ∈ v :: R ++ [a], q ∈ W := fun q hq ↦ by
    rcases List.mem_append.1 hq with h | h
    exacts [QW' q h, List.mem_singleton.1 h ▸ haW]
  have Qt : G.Apart (v :: R) [t₁] := (Apart.append_right.1 QE).2
  have Q₃ : G.Apart (v :: R ++ [a]) (x₃ :: E₃ ++ [t₃]) := Apart.append_left.2 ⟨Q₃', a₃⟩
  have x₁n : ∀ q ∈ v :: R ++ [a], q ≠ x₁ := by
    rintro q hq rfl; exact (S.hzW _ (QW _ hq)).2 zx₁
  -- the case where the path is apart from `t₂`
  by_cases ht : G.Apart (R ++ [a]) [t₂]
  · exact S.no_edge_from_tip hG hat iQ QW Qt Q₃ (Apart.append_right.2 ⟨RaD, ht⟩) eq vu vw vA vB
  have hs : ∃ s ∈ R ++ [a], G.Adj s t₂ := by
    by_contra! hc'
    refine ht fun q hq y hy ↦ ?_
    obtain rfl := List.mem_singleton.1 hy
    refine ⟨?_, hc' q hq⟩
    rintro rfl
    exact (Q₃ q (List.mem_cons_of_mem _ hq) t₃ (by simp)).2 h23.2.1
  have iRa : G.IndList (R ++ [a]) := iQ.tail
  -- otherwise only `v` is next to `x₁`
  have xR : ∀ q ∈ R ++ [a], ¬ G.Adj q x₁ := by
    intro q hq hqx
    obtain ⟨s, hs, hst⟩ := hs
    obtain ⟨M, iM, mM, hsM⟩ := iRa.exists_to (x := x₁)
      (fun h ↦ x₁n x₁ (List.mem_cons_of_mem _ h) rfl) ⟨q, hq, hqx⟩ hs
    exact (S.rotate.rotate.tip hG iM (fun q hq ↦ QW q (List.mem_cons_of_mem _ (mM q hq)))
      (Q₃.mono (fun q hq ↦ List.mem_cons_of_mem _ (mM q hq)) fun _ h ↦ h)
      (RaD.mono mM fun _ h ↦ h) s hsM
      t₂ (by simp)).2 hst
  have hvx : G.Adj v x₁ := by
    obtain ⟨r, hr, hrx⟩ := hx
    rcases List.mem_cons.1 hr with rfl | h
    · exact hrx
    · exact absurd hrx (xR r (List.mem_append_left _ h))
  have zv : G.Apart [z] [v] := S.apart_z fun q hq ↦ List.mem_singleton.1 hq ▸ vW
  have zt₂ : G.Apart [z] [t₂] := by
    obtain ⟨x, E, h, -, zE, -⟩ := S.swap.leg
    exact (Apart.append_right.1 zE).2
  obtain ⟨hodd, h2⟩ := S.edge_parity hG (R := R ++ [a]) iQ QW Q₃ RaD hvx xR eq vu vw vA vB
  obtain ⟨rfl, hw⟩ := h2 hs
  have hw := hw.symm
  subst hw
  have hvt := vw
  have e₂ : x₂ :: E₂ ++ [t₂] = (A ++ [u]) ++ [t₂] := by rw [eq]; simp
  have i₂ := S.pyr.i₂
  have z₂ := S.pyr.z₂
  rw [e₂] at i₂ z₂
  have mA : ∀ c ∈ A ++ [u], c ∈ x₂ :: E₂ := fun c hc ↦ by
    rw [(List.append_inj' e₂ rfl).1]; exact hc
  have x₁A : G.Apart [x₁] (A ++ [u]) :=
    h12.1.mono (by simp) fun c hc ↦ List.mem_append_left _ (mA c hc)
  have zA := (z₂.left_part (by simp)).1
  have lt₂ : G.PathLink [t₂] (x₃ :: E₃ ++ [t₃]).reverse := by
    rw [List.reverse_append]
    exact PathLink.singleton_iff.2 ⟨h23.2.1, Apart.reverse_right.2 h23.2.2⟩
  have it₂ : G.IndList ([t₂] ++ (x₃ :: E₃ ++ [t₃]).reverse) := lt₂.glue trivial S.pyr.i₃.reverse
  cases E₁ with
  | nil =>
    have ev := hG.even_legs S.pyr.i₁ S.pyr.i₂ S.pyr.z₁ S.pyr.z₂ S.pyr.l₁₂
    rw [eq] at ev
    rw [Nat.odd_iff] at hodd
    rw [Nat.even_iff] at ev
    simp only [List.length_append, List.length_cons, List.length_nil] at ev
    omega
  | cons y E₁ =>
    -- the pyramid with first leg `x₁ v`
    obtain ⟨g, A', rfl⟩ := List.exists_cons_of_ne_nil hA
    have hg : x₂ = g := by
      rw [List.cons_append, List.cons_append, List.cons_eq_cons] at eq; exact eq.1
    subst hg
    have t₂A : G.PathLink [t₂] (x₂ :: A' ++ [u]).reverse := by
      have := (PathLink.of_append i₂ (by simp) (by simp)).reverse; simpa using this
    have S' : G.IsPyramidIn W z [x₁] v (x₃ :: (E₃ ++ [t₃])) t₂ (x₂ :: A') u := by
      refine ⟨⟨⟨hvx.symm, by simp, trivial⟩, ?_, i₂.left, PathLink.singleton_iff.2 ⟨zx₁, zv⟩,
        S.pyr.z₃.append_right zt₂, zA, ?_, ?_, ?_⟩, by simp, by simp, by simp, S.hzW, ?_, ?_⟩
      · have := it₂.reverse; simpa using this
      · refine ⟨[x₁], v, t₂, (x₃ :: E₃ ++ [t₃]).reverse, rfl, by simp, hvt, ?_,
          Apart.reverse_right.2 (Q₃.mono (by simp) fun _ h ↦ h)⟩
        rw [Apart.cons_right]
        exact ⟨h12.1.mono (by simp) (by simp),
          Apart.reverse_right.2 (h13.1.mono (by simp) fun _ h ↦ h)⟩
      · refine ⟨[x₁], v, u, (x₂ :: A').reverse, rfl, by simp, vu, ?_, Apart.reverse_right.2 vA⟩
        rw [Apart.cons_right, Apart.reverse_right]
        exact ⟨(Apart.append_right.1 x₁A).2, (Apart.append_right.1 x₁A).1⟩
      · have := t₂A.append_left (A := x₃ :: E₃ ++ [t₃]) (Apart.reverse_right.2
          (h23.1.symm.mono (fun _ h ↦ h) mA))
        simpa using this
      · rintro q (hq | hq | hq)
        · rcases List.mem_cons.1 hq with rfl | hq
          exacts [.inr zx₁, .inl (List.mem_singleton.1 hq ▸ vW)]
        · rcases List.mem_append.1 hq with hq | hq
          · exact S.mem q (.inr (.inr hq))
          · exact .inl (hE₂W q (List.mem_append_right _ hq))
        · exact S.mem q (.inr (.inl (List.mem_append_left _ (mA q hq))))
      · refine S.short.of_adj ?_
        rintro q (hq | hq | hq) hz
        · exact .inl (by rw [List.mem_singleton.1 hq]; simp)
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact .inr (.inr (by simp))
          · exact absurd hz (S.hzW q (hE₃W q hq)).2
        · exact .inr (.inl (mA q (List.mem_append_left _ hq)))
    obtain ⟨c, L, hcL⟩ := List.exists_cons_of_ne_nil (l := R ++ [a]) (by simp)
    have mL : ∀ q ∈ c :: L, q ∈ R ++ [a] := fun q hq ↦ hcL ▸ hq
    have t₁W : t₁ ∈ W := by
      obtain ⟨x, E, h, -, -, hW, -⟩ := S.leg
      exact hW t₁ (by simp)
    have x₁t₁ : G.Apart [x₁] [t₁] := by
      have := (IndList.cons_cons.1 (show G.IndList (x₁ :: y :: (E₁ ++ [t₁])) from S.pyr.i₁)).2.1
      exact this.mono (fun _ h ↦ h) (by simp)
    have iv : G.IndList (v :: c :: L) := by
      have : G.IndList (v :: (R ++ [a])) := iQ
      rwa [hcL] at this
    refine S'.no_far hG (a := c) (l := E₃ ++ [t₃] ++ [t₁] ++ L.reverse) ?_
      (QW c (List.mem_cons_of_mem _ (mL c (by simp)))) iv.1.symm
      (RaD.mono (fun q hq ↦ mL q (by simp_all)) mA) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, Q, J', j, A₀, u₀, w₀, B₀, -, ar⟩
      have h1 := congrArg List.length ar.eq
      have h2 := List.length_pos_iff.2 ar.hA
      simp only [List.length_append, List.length_cons, List.length_nil] at h1
      omega
    · have l1 : G.PathLink [t₁] (R ++ [a]).reverse := by
        rw [List.reverse_append]
        exact PathLink.singleton_iff.2 ⟨hat.symm, Apart.reverse_right.2
          (Qt.mono (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h).symm⟩
      have l2 : G.PathLink (x₃ :: E₃ ++ [t₃]) ([t₁] ++ (R ++ [a]).reverse) := PathLink.append_right
        ⟨x₃ :: E₃, t₃, t₁, [], rfl, rfl, h13.2.1.symm, h13.2.2.symm, by simp⟩
        (Apart.reverse_right.2 (Q₃.mono (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h).symm)
      have := l2.glue S.pyr.i₃ (l1.glue trivial iRa.reverse)
      rw [hcL] at this
      simpa using this
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · rcases List.mem_append.1 hq with hq | hq
        exacts [hE₃W q hq, List.mem_singleton.1 hq ▸ t₁W]
      · exact QW q (List.mem_cons_of_mem _ (mL q (List.mem_cons_of_mem _ (List.mem_reverse.1 hq))))
    · refine Apart.append_left.2 ⟨Apart.append_left.2 ⟨?_, ?_⟩, ?_⟩
      · exact (Q₃.mono (by simp) fun _ h ↦ List.mem_cons_of_mem _ h).symm
      · exact (Qt.mono (by simp) fun _ h ↦ h).symm
      · exact Apart.reverse_left.2 (IndList.cons_cons.1 iv).2.1.symm
    · refine Apart.append_left.2 ⟨Apart.append_left.2 ⟨?_, ?_⟩, ?_⟩
      · exact h23.1.symm.mono (fun _ h ↦ List.mem_cons_of_mem _ h) mA
      · exact h12.2.2.mono (fun _ h ↦ h) mA
      · exact Apart.reverse_left.2 (RaD.mono (fun q hq ↦ mL q (List.mem_cons_of_mem _ hq)) mA)
    · refine Apart.append_left.2 ⟨Apart.append_left.2 ⟨?_, x₁t₁.symm⟩, ?_⟩
      · exact (h13.1.mono (l := [x₁]) (by simp) fun _ h ↦ List.mem_cons_of_mem _ h).symm
      · intro q hq y hy
        obtain rfl := List.mem_singleton.1 hy
        have hq' := mL q (List.mem_cons_of_mem _ (List.mem_reverse.1 hq))
        exact ⟨x₁n q (List.mem_cons_of_mem _ hq'), xR q hq'⟩

/- If the first leg of a pyramid is clear, a neighbour of `t₁` joined to the second leg avoiding the
closed neighbourhood of `t₁` is apart from the rest of the first leg. -/
theorem near_apart (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (C : G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) {a : V} (haW : a ∈ W)
    (hat : G.Adj a t₁) (h : G.LegSide W t₁ x₂ E₂ a) : G.Apart [a] (x₁ :: E₁) := by
  have at₃ := S.near hG C haW hat h
  obtain ⟨x, E, hxE, zx₁, zE₁, -⟩ := S.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  obtain ⟨x, E, hxE, zx₂, -, hE₂W, -⟩ := S.swap.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  have h12 := S.apart₁₂
  have h13 := S.apart₁₃
  have h23 := S.rotate.apart₁₂
  obtain ⟨l, il, lW, lE, l₃, a₃⟩ := S.side_data hG C haW hat h
  have lt := (Apart.append_right.1 lE).2
  have hax₁ : a ≠ x₁ := by rintro rfl; exact (S.hzW _ haW).2 zx₁
  have aD₁ : a ∉ x₁ :: E₁ := by
    intro ha
    rcases List.mem_cons.1 ha with ha | ha
    · exact hax₁ ha
    obtain ⟨T, e₀, hT⟩ := List.exists_snoc (l := x₂ :: l) (by simp)
    have i : G.IndList (T ++ e₀ :: a :: []) := by
      have : x₂ :: l ++ [a] = T ++ e₀ :: a :: [] := by rw [hT]; simp
      rwa [← this]
    have : e₀ ∈ x₂ :: l := by rw [hT]; simp
    refine (?_ : G.Apart (x₂ :: l) E₁) e₀ this a ha |>.2 i.apart_of_append.2.2
    exact Apart.cons_left.2 ⟨S.swap.apart₁₂.1.mono (by simp) (by simp +contextual),
      (Apart.append_right.1 lE).1⟩
  by_contra hcon
  have : ∃ d ∈ x₁ :: E₁, G.Adj a d := by
    by_contra! hc'
    refine hcon fun c hc d hd ↦ ?_
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨by rintro rfl; exact aD₁ hd, hc' d hd⟩
  obtain ⟨A₁, e, A₂, hA, hae, hA₁⟩ := List.exists_first this
  have eA : x₁ :: E₁ ++ [t₁] = (A₁ ++ [e]) ++ (A₂ ++ [t₁]) := by rw [hA]; simp
  have mA₁ : ∀ v ∈ A₁ ++ [e], v ∈ x₁ :: E₁ := fun v hv ↦ by
    rw [hA]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto
  have i₁ := S.pyr.i₁
  have z₁ := S.pyr.z₁
  rw [eA] at i₁ z₁
  have zA : G.Apart [z] [a] := S.apart_z fun v hv ↦ List.mem_singleton.1 hv ▸ haW
  have iA : G.IndList ((A₁ ++ [e]) ++ [a]) := by
    refine PathLink.glue ⟨A₁, e, a, [], rfl, rfl, hae.symm, fun v hv y hy ↦ ?_,
      by simp⟩ i₁.left trivial
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨by rintro rfl; exact aD₁ (mA₁ v (by simp [hv])), fun h ↦ hA₁ v hv h.symm⟩
  have A₃ : G.Apart (A₁ ++ [e]) (x₃ :: E₃ ++ [t₃]) := h13.1.mono mA₁ fun _ h ↦ h
  have iP₃ : G.IndList ((x₃ :: E₃ ++ [t₃]) ++ [a]) :=
    PathLink.glue ⟨x₃ :: E₃, t₃, a, [], rfl, rfl, at₃.symm, a₃.symm, by simp⟩ S.pyr.i₃ trivial
  have zP₃ : G.PathLink [z] ((x₃ :: E₃ ++ [t₃]) ++ [a]) := S.pyr.z₃.append_right zA
  -- a path from `x₂` to `a` apart from the first leg gives three paths from `z` to `a`
  have arms : ∀ l, G.IndList (x₂ :: l ++ [a]) → (∀ v ∈ l, v ∈ W) → G.Apart l (x₃ :: E₃ ++ [t₃]) →
      G.Apart l (x₁ :: E₁) → False := by
    intro l il lW l₃ l₁
    refine hG.no_three_arms il iA iP₃ (PathLink.singleton_iff.2 ⟨zx₂, Apart.append_right.2
      ⟨S.apart_z lW, zA⟩⟩) ((z₁.left_part (by simp)).1.append_right zA) zP₃ (by simp) (by simp)
      (Apart.cons_left.2 ⟨S.swap.apart₁₂.1.mono (by simp) fun v hv ↦
      List.mem_append_left _ (mA₁ v hv),
        l₁.mono (fun _ h ↦ h) mA₁⟩)
      (Apart.cons_left.2 ⟨h23.1.mono (by simp) fun _ h ↦ h, l₃⟩) A₃
  have aD₂n : a ∉ x₂ :: E₂ := fun h ↦ (h12.2.2 t₁ (by simp) a h).2 hat.symm
  by_cases aD₂ : G.Apart [a] (x₂ :: E₂)
  swap
  · have : ∃ d ∈ x₂ :: E₂, G.Adj a d := by
      by_contra! hc'
      refine aD₂ fun c hc d hd ↦ ?_
      obtain rfl := List.mem_singleton.1 hc
      exact ⟨by rintro rfl; exact aD₂n hd, hc' d hd⟩
    obtain ⟨U, iU, hU⟩ := S.upper_glue (v := a) (R := []) trivial this aD₂n (by simp)
    exact arms U iU (fun v hv ↦ hE₂W v (List.mem_append_left _ (hU v hv)))
      (h23.1.mono (fun v hv ↦ List.mem_cons_of_mem _ (hU v hv)) fun _ h ↦ h)
      (h12.1.symm.mono (fun v hv ↦ List.mem_append_left _ (List.mem_cons_of_mem _ (hU v hv)))
        fun _ h ↦ h)
  obtain ⟨l', il', lW', lt', l₃', l₁'⟩ | ⟨v, R, A, u, w, B', Q⟩ :=
    S.approach hG C.h₂ haW aD₂ il lW lE l₃
  · exact arms l' il' lW' l₃' (Apart.cons_right.2 ⟨l₁', S.list_untouched hG C.h₂
      (IndList.left (l₂ := [a]) il') lW' lt' (Apart.append_right.1 l₃').1⟩)
  obtain ⟨iQ, QW, QE, Q₃, RD, nv, ⟨r, hr, hrx⟩, eq, vu, vw, vA, vB, hne⟩ := Q
  have x₁n : ∀ q ∈ v :: R, q ≠ x₁ := by
    rintro q hq rfl; exact (S.hzW _ (QW _ hq)).2 zx₁
  by_cases hax : G.Adj a x₁
  swap
  · -- three paths from `x₁` to `a`
    obtain ⟨X, N, hX, hN, iN, xN⟩ := (iQ.apart_or (x := x₁) (fun h ↦ by
      rcases List.mem_append.1 h with h | h
      exacts [x₁n _ h rfl, hax₁ (List.mem_singleton.1 h).symm]) hax).resolve_left
      fun h ↦ (h x₁ (by simp) r hr).2 hrx.symm
    have mN : ∀ q ∈ N, q ∈ v :: R := fun q hq ↦ by rw [hX]; exact List.mem_append_right _ hq
    obtain ⟨f, A₁, rfl⟩ : ∃ f A, A₁ = f :: A := List.exists_cons_of_ne_nil (by
      rintro rfl
      rw [List.nil_append, List.cons_eq_cons] at hA
      exact hax (hA.1 ▸ hae))
    have hf : x₁ = f := by rw [List.cons_append, List.cons_eq_cons] at hA; exact hA.1
    subst hf
    have hE₁ : E₁ = A₁ ++ e :: A₂ := by rw [List.cons_append, List.cons_eq_cons] at hA; exact hA.2
    have mE : ∀ q ∈ A₁ ++ [e], q ∈ E₁ := fun q hq ↦ by
      rw [hE₁]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      tauto
    refine hG.no_three_arms (y := x₁) (a := a) (B₁ := N) (B₂ := A₁ ++ [e])
      (B₃ := z :: (x₃ :: E₃ ++ [t₃])) iN iA.tail (zP₃.glue trivial iP₃) xN
      (PathLink.of_append (A := [x₁]) iA (by simp) (by simp)) ?_ (by simp) (by simp) ?_ ?_ ?_
    · exact PathLink.singleton_iff.2
        ⟨zx₁.symm, Apart.append_right.2 ⟨h13.1.mono (by simp) fun _ h ↦ h,
        apart_singleton.2 ⟨hax₁.symm, fun h ↦ hax h.symm⟩⟩⟩
    · exact (Apart.append_right.1 QE).1.mono mN mE
    · exact Apart.cons_right.2 ⟨(S.apart_z fun q hq ↦ QW q (mN q hq)).symm, Q₃.mono mN fun _ h ↦ h⟩
    · exact Apart.cons_right.2 ⟨(zE₁.mono (fun _ h ↦ h) fun q hq ↦
        List.mem_append_left _ (mE q hq)).symm, h13.1.mono
          (fun q hq ↦ List.mem_cons_of_mem _ (mE q hq)) fun _ h ↦ h⟩
  -- the vertex `a` is adjacent to `x₁`
  have aP₃ : a ∉ x₃ :: E₃ ++ [t₃] := by
    intro h
    rcases List.mem_append.1 h with h | h
    exacts [(a₃ a (by simp) a h).1 rfl, at₃.ne (List.mem_singleton.1 h)]
  have x₁₂ : G.Apart [x₁] (x₂ :: E₂ ++ [t₂]) := h12.1.mono (by simp) fun _ h ↦ h
  have x₁₃ : G.Apart [x₁] (x₃ :: E₃ ++ [t₃]) := h13.1.mono (by simp) fun _ h ↦ h
  have at₂ : G.Adj a t₂ := by
    by_contra at₂
    have aP₂ : G.Apart [a] (x₂ :: E₂ ++ [t₂]) := Apart.append_right.2 ⟨aD₂, apart_singleton.2
      ⟨by rintro rfl; exact (x₁₂ x₁ (by simp) a (by simp)).2 hax.symm, at₂⟩⟩
    rcases hG.ear (z := z) (P₂ := x₃ :: E₃ ++ [t₃]) (P₃ := x₂ :: E₂ ++ [t₂]) (R' := [x₁]) (j := a)
      S.pyr.i₃ S.pyr.i₂ S.pyr.z₃ S.pyr.z₂ (by simpa using S.pyr.l₂₃.reverse)
      ⟨hax.symm, by simp, trivial⟩
      (PathLink.singleton_iff.2 ⟨zx₁, zA⟩) (by simp) x₁₃ (Apart.append_left.2 ⟨x₁₂, aP₂⟩)
      ⟨t₃, by simp, at₃⟩ aP₃ with ⟨x, Q, h1, h2, -⟩ | ⟨A₀, u₀, w₀, B₀, h1, h2, -⟩
    · rw [List.cons_append, List.cons_eq_cons] at h1
      exact (a₃ a (by simp) x (by rw [h1.1]; simp)).2 h2
    · refine (a₃ a (by simp) u₀ ?_).2 h2
      obtain ⟨T, g, hT⟩ := List.exists_snoc (l := w₀ :: B₀) (by simp)
      have : (x₃ :: E₃) ++ [t₃] = (A₀ ++ [u₀] ++ T) ++ [g] := by
        rw [List.append_assoc (A₀ ++ [u₀]), ← hT]; simpa using h1
      rw [(List.append_inj' this rfl).1]; simp
  have ev := hG.even_legs S.pyr.i₂ S.pyr.i₃ S.pyr.z₂ S.pyr.z₃ S.pyr.l₂₃
  rw [eq] at ev
  by_cases ht : G.Apart R [t₂]
  · -- two holes through `a`
    have e₂ : x₂ :: E₂ ++ [t₂] = (A ++ [u]) ++ (w :: B') := by rw [eq]; simp
    have i₂ := S.pyr.i₂
    have z₂ := S.pyr.z₂
    have l₂₃ := S.pyr.l₂₃
    rw [e₂] at i₂ z₂ l₂₃
    obtain ⟨T, g, hT⟩ := List.exists_snoc (l := w :: B') (by simp)
    have hTg : x₂ :: E₂ = A ++ [u] ++ T ∧ t₂ = g := by
      have : (x₂ :: E₂) ++ [t₂] = (A ++ [u] ++ T) ++ [g] := by rw [e₂, hT]; simp
      have := List.append_inj' this rfl
      exact ⟨this.1, by simpa using this.2⟩
    obtain ⟨hD, rfl⟩ := hTg
    have mA : ∀ c ∈ A ++ [u], c ∈ x₂ :: E₂ := fun c hc ↦ by rw [hD]; exact List.mem_append_left _ hc
    have RP₂ : G.Apart R (x₂ :: E₂ ++ [t₂]) := Apart.append_right.2 ⟨RD, ht⟩
    have o1 := hG.odd_cycle (A := [a]) trivial (B := (v :: R).reverse) (C := w :: B')
      (IndList.left (l₂ := [a]) iQ).reverse i₂.right
      (by simpa using (PathLink.of_append iQ (by simp) (by simp)).reverse)
      (by
        rw [List.reverse_cons]
        exact ⟨_, v, w, B', rfl, rfl, vw, Apart.reverse_left.2 (RP₂.mono (fun _ h ↦ h) fun c hc ↦ by
          rw [e₂]; exact List.mem_append_right _ hc), vB⟩)
      (by
        rw [hT]
        exact ⟨T, t₂, a, [], rfl, rfl, at₂.symm, (aD₂.mono (fun _ h ↦ h) fun c hc ↦ by
          rw [hD]; exact List.mem_append_right _ hc).symm, by simp⟩)
    have aP : G.PathLink (v :: R ++ [a]) (x₃ :: E₃ ++ [t₃]).reverse := by
      refine ⟨v :: R, a, t₃, (x₃ :: E₃).reverse, rfl, by simp, at₃, ?_, Apart.reverse_right.2 a₃⟩
      have := Apart.reverse_right.2 Q₃
      simpa using this
    have o2 := hG.odd_cycle (A := [z]) trivial (B := A ++ [u])
      (C := (v :: R ++ [a]) ++ (x₃ :: E₃ ++ [t₃]).reverse) i₂.left (aP.glue iQ S.pyr.i₃.reverse)
      (z₂.left_part (by simp)).1
      (PathLink.append_right (B := v :: R ++ [a])
        ⟨A, u, v, R ++ [a], rfl, rfl, vu.symm, Apart.cons_right.2
        ⟨vA.symm, (Apart.append_left.2 ⟨RD, aD₂⟩ |>.mono (fun _ h ↦ h) fun c hc ↦
          mA c (List.mem_append_left _ hc)).symm⟩, (Apart.append_left.2 ⟨RD, aD₂⟩ |>.mono
            (fun _ h ↦ h) fun c hc ↦ mA c (List.mem_append_right _ hc)).symm⟩
        (l₂₃.right_part (by simp)).2)
      (PathLink.append_left (by simpa using S.pyr.z₃.reverse) (S.apart_z fun q hq ↦ by
        rcases List.mem_append.1 hq with h | h
        exacts [QW q h, List.mem_singleton.1 h ▸ haW]).symm)
    rw [Nat.odd_iff] at o1 o2
    rw [Nat.even_iff] at ev
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
      at o1 o2 ev
    omega
  · have hs : ∃ s ∈ R, G.Adj s t₂ := by
      by_contra! hc'
      refine ht fun q hq y hy ↦ ?_
      obtain rfl := List.mem_singleton.1 hy
      refine ⟨?_, hc' q hq⟩
      rintro rfl
      exact (Q₃ q (List.mem_cons_of_mem _ hq) t₃ (by simp)).2 h23.2.1
    have iR : G.IndList R := (IndList.left (l₂ := [a]) iQ).tail
    have xR : ∀ q ∈ R, ¬ G.Adj q x₁ := by
      intro q hq hqx
      obtain ⟨s, hs, hst⟩ := hs
      obtain ⟨M, iM, mM, hsM⟩ := iR.exists_to (x := x₁)
        (fun h ↦ x₁n x₁ (List.mem_cons_of_mem _ h) rfl) ⟨q, hq, hqx⟩ hs
      exact (S.rotate.rotate.tip hG iM (fun q hq ↦ QW q (List.mem_cons_of_mem _ (mM q hq)))
        (Q₃.mono (fun q hq ↦ List.mem_cons_of_mem _ (mM q hq)) fun _ h ↦ h)
        (RD.mono mM fun _ h ↦ h) s
        hsM t₂ (by simp)).2 hst
    have hvx : G.Adj v x₁ := by
      rcases List.mem_cons.1 hr with rfl | h
      exacts [hrx, absurd hrx (xR r h)]
    obtain ⟨hodd, h2⟩ :=
      S.edge_parity hG (IndList.left (l₂ := [a]) iQ) QW Q₃ RD hvx xR eq vu vw vA vB
    obtain ⟨rfl, -⟩ := h2 hs
    have o1 := hG.odd_cycle (A := [z]) trivial (B := [x₁, a]) ⟨hax.symm, by simp, trivial⟩
      S.pyr.i₃.reverse (PathLink.singleton_iff.2 ⟨zx₁, zA⟩)
      ⟨[x₁], a, t₃, (x₃ :: E₃).reverse, rfl, by simp, at₃, by
        have := Apart.reverse_right.2 x₁₃; simpa using this, Apart.reverse_right.2 a₃⟩
      (by simpa using S.pyr.z₃.reverse)
    rw [Nat.odd_iff] at o1 hodd
    rw [Nat.even_iff] at ev
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at o1 ev
    omega

/- **Two neighbours of `t₁`.** If the first leg of a pyramid is clear, a neighbour of `t₁` joined to
the second leg and one joined to the third leg, avoiding the closed neighbourhood of `t₁`, are
adjacent. -/
theorem near_adj (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (C : G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) {a b : V} (haW : a ∈ W)
    (hbW : b ∈ W) (hat : G.Adj a t₁) (hbt : G.Adj b t₁) (ha : G.LegSide W t₁ x₂ E₂ a)
    (hb : G.LegSide W t₁ x₃ E₃ b) :
    G.Adj a b := by
  by_contra hab
  have at₃ := S.near hG C haW hat ha
  have bt₂ := S.swap'.near hG C.swap hbW hbt hb
  have hne : a ≠ b := by rintro rfl; exact S.no_common hG C.h₂ C.h₃ C.hJ haW hat ha hb
  obtain ⟨l, il, lW, lE, l₃, a₃⟩ := S.side_data hG C haW hat ha
  obtain ⟨m, im, mW, mE, m₂, b₂⟩ := S.swap'.side_data hG C.swap hbW hbt hb
  obtain ⟨x, E, hxE, zx₂, -⟩ := S.swap.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  obtain ⟨x, E, hxE, zx₃, -⟩ := S.rotate.rotate.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  have h12 := S.apart₁₂
  have h13 := S.apart₁₃
  have h23 := S.rotate.apart₁₂
  have lt := (Apart.append_right.1 lE).2
  have mt := (Apart.append_right.1 mE).2
  have avoid : ∀ l : List V, G.Apart l [t₁] → ∀ w ∈ {v | v ∈ l}, w ≠ t₁ ∧ ¬ G.Adj t₁ w :=
    fun l h w hw ↦ ⟨(h w hw t₁ (by simp)).1, fun h' ↦ (h w hw t₁ (by simp)).2 h'.symm⟩
  have il' : G.IndList (x₂ :: l) := IndList.left (l₂ := [a]) il
  have im' : G.IndList (x₃ :: m) := IndList.left (l₂ := [b]) im
  have meet : ∀ (x : V) (E l : List V), G.IndList (x :: l) → l ≠ [] →
      G.MeetsList {v | v ∈ l} (x :: E) := by
    intro x E l i h
    obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil h
    exact ⟨x, by simp, .inr ⟨c, by simp, i.1⟩⟩
  have lm : G.Apart l m := by
    intro v hv q hq
    by_contra hc
    refine C.hJ ⟨{v | v ∈ l} ∪ {v | v ∈ m}, ?_, Set.union_subset lW mW, fun y hy ↦ hy.elim
      (avoid l lt y) (avoid m mt y), (meet _ _ _ il' (List.ne_nil_of_mem hv)).mono
        Set.subset_union_left, (meet _ _ _ im' (List.ne_nil_of_mem hq)).mono Set.subset_union_right⟩
    by_cases h : v = q
    · subst h; exact il'.tail.connOn.union_of_mem im'.tail.connOn hv hq
    · exact il'.tail.connOn.union im'.tail.connOn hv hq (by by_contra h'; exact hc ⟨h, h'⟩)
  have lb : G.Apart l [b] := by
    intro v hv y hy
    obtain rfl := List.mem_singleton.1 hy
    refine ⟨by rintro rfl; exact (lt v hv t₁ (by simp)).2 hbt, fun h ↦ ?_⟩
    exact S.no_common hG C.h₂ C.h₃ C.hJ hbW hbt (.inr ⟨{v | v ∈ l}, il'.tail.connOn, lW, avoid l lt,
      meet _ _ _ il' (List.ne_nil_of_mem hv), v, hv, h.symm⟩) hb
  have ma : G.Apart m [a] := by
    intro v hv y hy
    obtain rfl := List.mem_singleton.1 hy
    refine ⟨by rintro rfl; exact (mt v hv t₁ (by simp)).2 hat, fun h ↦ ?_⟩
    exact S.no_common hG C.h₂ C.h₃ C.hJ haW hat ha
      (.inr ⟨{v | v ∈ m}, im'.tail.connOn, mW, avoid m mt,
      meet _ _ _ im' (List.ne_nil_of_mem hv), v, hv, h.symm⟩)
  have x₂₃ : G.Apart [x₂] [x₃] := h23.1.mono (by simp) (by simp)
  have BB : G.Apart (x₂ :: l ++ [a]) (x₃ :: m ++ [b]) := by
    rw [Apart.append_left, Apart.append_right, Apart.append_right]
    refine ⟨⟨.cons_cons x₂₃ (m₂.symm.mono (by simp) fun _ h ↦ h)
      (l₃.mono (fun _ h ↦ h) (by simp)) lm,
      Apart.cons_left.2 ⟨(b₂.mono (l₃ := [x₂]) (fun _ h ↦ h) (by simp)).symm, lb⟩⟩,
      Apart.cons_right.2 ⟨a₃.mono (fun _ h ↦ h) (by simp), ma.symm⟩, apart_singleton.2 ⟨hne, hab⟩⟩
  have zP : ∀ (x : V) (l : List V) (a : V), G.Adj z x → (∀ v ∈ l, v ∈ W) → a ∈ W →
      G.PathLink [z] (x :: l ++ [a]) := by
    intro x l a hx hl ha
    refine PathLink.singleton_iff.2 ⟨hx, S.apart_z fun v hv ↦ ?_⟩
    rcases List.mem_append.1 hv with h | h
    exacts [hl v h, List.mem_singleton.1 h ▸ ha]
  have zt₁ : G.Apart [z] [t₁] := by
    obtain ⟨x, E, h, -, zE, -⟩ := S.leg
    exact (Apart.append_right.1 zE).2
  have o1 := hG.odd_cycle (A := [z]) trivial il S.pyr.i₃.reverse (zP x₂ l a zx₂ lW haW)
    ⟨x₂ :: l, a, t₃, (x₃ :: E₃).reverse, rfl, by simp, at₃, by
      rw [Apart.cons_left, ← List.reverse_concat, Apart.reverse_right, Apart.reverse_right]
      exact ⟨h23.1.mono (by simp) (by simp), l₃⟩, Apart.reverse_right.2 a₃⟩
    (by simpa using S.pyr.z₃.reverse)
  have o2 := hG.odd_cycle (A := [z]) trivial im S.pyr.i₂.reverse (zP x₃ m b zx₃ mW hbW)
    ⟨x₃ :: m, b, t₂, (x₂ :: E₂).reverse, rfl, by simp, bt₂, by
      rw [Apart.cons_left, ← List.reverse_concat, Apart.reverse_right, Apart.reverse_right]
      exact ⟨S.swap'.rotate.apart₁₂.1.mono (by simp) (by simp), m₂⟩, Apart.reverse_right.2 b₂⟩
    (by simpa using S.pyr.z₂.reverse)
  have o3 := hG.two_arms (y := z) (a := t₁) (B₁ := x₂ :: l ++ [a]) (B₂ := x₃ :: m ++ [b])
    (PathLink.glue ⟨x₂ :: l, a, t₁, [], rfl, rfl, hat, Apart.cons_left.2
      ⟨(h12.2.2.mono (fun _ h ↦ h) (by simp)).symm, lt⟩, by simp⟩ il trivial)
    (PathLink.glue ⟨x₃ :: m, b, t₁, [], rfl, rfl, hbt, Apart.cons_left.2
      ⟨(h13.2.2.mono (fun _ h ↦ h) (by simp)).symm, mt⟩, by simp⟩ im trivial)
    ((zP x₂ l a zx₂ lW haW).append_right zt₁) ((zP x₃ m b zx₃ mW hbW).append_right zt₁) (by simp) BB
  have ev := hG.even_legs S.pyr.i₂ S.pyr.i₃ S.pyr.z₂ S.pyr.z₃ S.pyr.l₂₃
  rw [Nat.odd_iff] at o1 o2 o3
  rw [Nat.even_iff] at ev
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    at o1 o2 o3 ev
  omega

end IsPyramidIn

end SimpleGraph
