/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Link

/-!
# A vertex next to a triangle vertex of a pyramid and to the other two legs

If the legs of every pyramid with apex `z` whose legs start in a given set reach a fixed edge
(`LegReaches`), then there is no such pyramid (`IsPyramidIn.false_of_reach`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem Apart.cons_cons {x y : V} {L M : List V} (h₁ : G.Apart [x] [y]) (h₂ : G.Apart [x] M)
    (h₃ : G.Apart L [y]) (h₄ : G.Apart L M) : G.Apart (x :: L) (y :: M) :=
  Apart.cons_left.2 ⟨Apart.cons_right.2 ⟨h₁, h₂⟩, Apart.cons_right.2 ⟨h₃, h₄⟩⟩

/- Two paths from `y` to `a` with inner vertices, apart from each other in between, have an odd
number of inner vertices altogether. -/
theorem EvenHoleFree.two_arms (hG : G.EvenHoleFree) {y a : V} {B₁ B₂ : List V}
    (i₁ : G.IndList (B₁ ++ [a])) (i₂ : G.IndList (B₂ ++ [a])) (l₁ : G.PathLink [y] (B₁ ++ [a]))
    (l₂ : G.PathLink [y] (B₂ ++ [a])) (h₂ : B₂ ≠ []) (h : G.Apart B₁ B₂) :
    Odd (B₁.length + B₂.length) := by
  have h1 : G.PathLink (B₁ ++ [a]) B₂.reverse := by
    have := (PathLink.of_append i₂ h₂ (by simp)).reverse
    exact PathLink.append_left (by simpa using this) (Apart.reverse_right.2 h)
  have := hG.odd_cycle (A := [y]) trivial i₁ i₂.left.reverse l₁ h1
    (by simpa using (l₂.left_part h₂).1.reverse)
  rw [Nat.odd_iff] at this ⊢
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at this
  omega

/- There are no three paths from `y` to `a` with inner vertices, apart from each other in
between. -/
theorem EvenHoleFree.no_three_arms (hG : G.EvenHoleFree) {y a : V} {B₁ B₂ B₃ : List V}
    (i₁ : G.IndList (B₁ ++ [a])) (i₂ : G.IndList (B₂ ++ [a])) (i₃ : G.IndList (B₃ ++ [a]))
    (l₁ : G.PathLink [y] (B₁ ++ [a])) (l₂ : G.PathLink [y] (B₂ ++ [a]))
    (l₃ : G.PathLink [y] (B₃ ++ [a])) (h₂ : B₂ ≠ []) (h₃ : B₃ ≠ []) (h₁₂ : G.Apart B₁ B₂)
    (h₁₃ : G.Apart B₁ B₃) (h₂₃ : G.Apart B₂ B₃) : False := by
  have o1 := hG.two_arms i₁ i₂ l₁ l₂ h₂ h₁₂
  have o2 := hG.two_arms i₁ i₃ l₁ l₃ h₃ h₁₃
  have o3 := hG.two_arms i₂ i₃ l₂ l₃ h₃ h₂₃
  rw [Nat.odd_iff] at o1 o2 o3
  omega

/- `U` contains or touches a vertex of `D`. -/
def MeetsList (G : SimpleGraph V) (U : Set V) (D : List V) : Prop := ∃ v ∈ D, v ∈ U ∨ G.Attached U v

theorem MeetsList.apart {U : Set V} {D : List V} (h : ¬ G.MeetsList U D) :
    ∀ v ∈ U, G.Apart [v] D := by
  intro v hv c hc d hd
  obtain rfl := List.mem_singleton.1 hc
  exact ⟨by rintro rfl; exact h ⟨c, hd, .inl hv⟩, fun h' ↦ h ⟨d, hd, .inr ⟨c, hv, h'.symm⟩⟩⟩

theorem MeetsList.mono {U U' : Set V} {D : List V} (h : G.MeetsList U D) (hU : U ⊆ U') :
    G.MeetsList U' D := by
  obtain ⟨v, hv, h | ⟨u, hu, h⟩⟩ := h
  exacts [⟨v, hv, .inl (hU h)⟩, ⟨v, hv, .inr ⟨u, hU hu, h⟩⟩]

/- A connected set stays connected when two vertices in it or next to it are added. -/
theorem ConnOn.insert_two {U : Set V} (hU : G.ConnOn U) {v w : V} (hv : v ∈ U ∨ G.Attached U v)
    (hw : w ∈ U ∨ G.Attached U w) : G.ConnOn (insert v (insert w U)) := by
  have h1 : G.ConnOn (insert w U) := by
    rcases hw with h | ⟨u, hu, h⟩
    · rwa [Set.insert_eq_of_mem h]
    · exact hU.insert_vertex hu h
  rcases hv with h | ⟨u, hu, h⟩
  · rwa [Set.insert_eq_of_mem (Set.mem_insert_of_mem _ h)]
  · exact h1.insert_vertex (Set.mem_insert_of_mem _ hu) h

namespace IsPyramidIn

variable {W : Set V} {z t₁ t₂ t₃ : V} {D₁ D₂ D₃ : List V}

/- Let there be no arrow from the second to the first leg. A connected set in `W` avoiding the
closed neighbourhood of `t₁`, which meets or touches `D₂` but not `D₃`, neither meets nor touches
the first leg except perhaps in its first vertex. -/
theorem untouched (hG : G.EvenHoleFree) {x₁ : V} {E₁ : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ D₂ t₂ D₃ t₃)
    (h21 : ¬ G.LegArrow W (D₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁]) (D₃ ++ [t₃])) {U : Set V}
    (hU : G.ConnOn U) (hUW : U ⊆ W) (hUt : ∀ w ∈ U, w ≠ t₁ ∧ ¬ G.Adj t₁ w) (h₂ : G.MeetsList U D₂)
    (h₃ : ¬ G.MeetsList U D₃) :
    ¬ G.MeetsList U E₁ := by
  rintro ⟨d, hd, hdU⟩
  obtain ⟨v₂, hv₂, h₂⟩ := h₂
  have h12 := S.apart₁₂
  obtain ⟨J, iJ, hJU, first, ⟨j, J', hJ', ⟨d', hd', hjd'⟩, aJ'⟩, n₂, nE⟩ :=
    (hU.insert_two h₂ hdU).exists_bridge (S₁ := D₂) (S₂ := E₁) ⟨v₂, hv₂, Set.mem_insert _ _⟩
      ⟨d, hd, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
      (h12.1.symm.mono (fun _ h ↦ List.mem_append_left _ h) fun _ h ↦ List.mem_cons_of_mem _ h)
  have JU : ∀ v ∈ J, v ∈ U := by
    intro v hv
    rcases hJU v hv with rfl | rfl | h
    exacts [absurd hv₂ (n₂ v hv), absurd hd (nE v hv), h]
  have J₃ : G.Apart J D₃ := fun v hv w hw ↦ MeetsList.apart h₃ v (JU v hv) v (by simp) w hw
  have B : G.IsLinkStart W D₂ D₃ t₁ J := by
    refine ⟨iJ, fun v hv ↦ hUW (JU v hv), first, fun J'' j' h ↦ ?_, n₂,
      fun v hv h ↦ (J₃ v hv v h).1 rfl, fun v hv y hy ↦ ?_⟩
    · rw [h] at J₃; exact (Apart.append_left.1 J₃).1
    · obtain rfl := List.mem_singleton.1 hy
      exact ⟨(hUt v (JU v hv)).1, fun h ↦ (hUt v (JU v hv)).2 h.symm⟩
  have hjJ : j ∈ J := by rw [hJ']; simp
  have hD : ¬ G.Apart J (x₁ :: E₁) := fun h ↦ (h j hjJ d' (List.mem_cons_of_mem _ hd')).2 hjd'
  rcases S.from_left hG B hD with h | ⟨J₀, e, J₁, x, E, hJ, hxE, hex, -, -, aE, aP, hu₂, c, K₀,
      hc₀, hK₀, hc⟩
  · exact h21 h
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  obtain ⟨x₂, E₂, rfl⟩ := List.exists_cons_of_ne_nil S.ne₂
  obtain ⟨x₃, E₃, rfl⟩ := List.exists_cons_of_ne_nil S.ne₃
  exact S.no_inner hG B hJ hex aE aP hu₂ ⟨j, hjJ, d', List.mem_append_left _ hd', hjd'⟩
    (fun v hv ⟨d, hd, h⟩ ↦ absurd h (J₃ v hv d hd).2) hc₀ hK₀ hc

/-- A connected set in `W` avoiding the closed neighbourhood of `t₁` which meets or touches
`x₂ :: E₂` can be enlarged to one which touches `x₂`. -/
private theorem exists_attached {x₂ : V} {E₂ : List V}
    (S : G.IsPyramidIn W z D₁ t₁ (x₂ :: E₂) t₂ D₃ t₃) {F : Set V} (hF : G.ConnOn F) (hFW : F ⊆ W)
    (hFt : ∀ w ∈ F, w ≠ t₁ ∧ ¬ G.Adj t₁ w) (h : G.MeetsList F (x₂ :: E₂)) :
    ∃ F', F ⊆ F' ∧ G.ConnOn F' ∧ F' ⊆ W ∧
      (∀ w ∈ F', w ≠ t₁ ∧ ¬ G.Adj t₁ w) ∧ G.Attached F' x₂ := by
  obtain ⟨x, E, hxE, zx₂, zE₂, hE₂W, xE₂⟩ := S.swap.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  obtain ⟨v, hv, hvF⟩ := h
  rcases List.mem_cons.1 hv with rfl | hv
  · refine ⟨F, subset_rfl, hF, hFW, hFt, hvF.resolve_left fun h ↦ (S.hzW v (hFW h)).2 zx₂⟩
  · have iE₂ : G.IndList E₂ := (S.pyr.i₂.tail : G.IndList (E₂ ++ [t₂])).left
    refine ⟨F ∪ {w | w ∈ E₂}, Set.subset_union_left, ?_, ?_, ?_, ?_⟩
    · rcases hvF with h | ⟨u, hu, h⟩
      · exact hF.union_of_mem iE₂.connOn h hv
      · exact hF.union iE₂.connOn hu hv h.symm
    · rintro w (h | h)
      exacts [hFW h, hE₂W w (List.mem_append_left _ h)]
    · rintro w (h | h)
      · exact hFt w h
      · have := S.apart₁₂.2.2 t₁ (List.mem_singleton.2 rfl) w (List.mem_cons_of_mem _ h)
        exact ⟨this.1.symm, this.2⟩
    · obtain ⟨c, E, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hv)
      rw [List.cons_append, PathLink.singleton_iff] at xE₂
      exact ⟨c, .inr List.mem_cons_self, xE₂.1⟩

/- Let `x` be a vertex off a path ending in `a` and not adjacent to `a`. The path is apart from `x`,
or its part after some vertex forms with `x` a path from `x` to `a`. -/
theorem _root_.SimpleGraph.IndList.apart_or {x a : V} {l : List V} (i : G.IndList (l ++ [a]))
    (hx : x ∉ l ++ [a]) (hax : ¬ G.Adj a x) : G.Apart [x] l ∨ ∃ X N, l = X ++ N ∧ N ≠ [] ∧
      G.IndList (N ++ [a]) ∧ G.PathLink [x] (N ++ [a]) := by
  by_cases h : ∃ v ∈ l ++ [a], G.Adj v x
  · obtain ⟨X, N, h1, h2, h3⟩ := i.exists_last_contact hx h
    refine .inr ⟨X, N, h1, ?_, h2, h3⟩
    rintro rfl
    exact hax (PathLink.singleton_iff.1 h3).1.symm
  · push Not at h
    refine .inl fun c hc v hv ↦ ?_
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨by rintro rfl; exact hx (List.mem_append_left _ hv),
      fun h' ↦ h v (List.mem_append_left _ hv) h'.symm⟩

/- A path starting at the first vertex of the second leg, avoiding the closed neighbourhood of `t₁`
and apart from the first and third legs before the triangle, is apart from `t₃`. -/
theorem tip (hG : G.EvenHoleFree) {x₂ : V} {E₂ l : List V}
    (S : G.IsPyramidIn W z D₁ t₁ (x₂ :: E₂) t₂ D₃ t₃) (il : G.IndList (x₂ :: l))
    (lW : ∀ v ∈ l, v ∈ W) (a₁ : G.Apart l (D₁ ++ [t₁])) (a₃ : G.Apart l D₃) : G.Apart l [t₃] := by
  obtain ⟨x, E, hxE, zx₂, -⟩ := S.swap.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  have h13 := S.apart₁₃
  have h23 := S.rotate.apart₁₂
  have tl : ∀ c ∈ l, c ≠ t₃ := by
    rintro c hc rfl
    exact (a₁ c hc t₁ (by simp)).2 h13.2.1.symm
  by_contra hcon
  have : ∃ c ∈ l, G.Adj c t₃ := by
    by_contra! hc'
    refine hcon fun c hc y hy ↦ ?_
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨tl c hc, hc' c hc⟩
  obtain ⟨L, c, M, rfl, hct, hL⟩ := List.exists_first this
  have mL : ∀ v ∈ L ++ [c], v ∈ L ++ c :: M := by
    intro v hv; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    tauto
  have cD : G.Apart [c] D₃ := a₃.mono (by simp) (fun _ h ↦ h)
  have iLc : G.IndList (x₂ :: L ++ [c]) := by
    rw [show x₂ :: (L ++ c :: M) = (x₂ :: L ++ [c]) ++ M by simp] at il; exact il.left
  have xP₃ : G.Apart [x₂] (D₃ ++ [t₃]) := h23.1.mono (by simp) (fun _ h ↦ h)
  have xP₁ : G.Apart [x₂] (D₁ ++ [t₁]) := S.swap.apart₁₂.1.mono (by simp) (fun _ h ↦ h)
  have := hG.ear (z := z) (P₂ := D₃ ++ [t₃]) (P₃ := D₁ ++ [t₁]) (R' := x₂ :: L)
    (j := c) S.pyr.i₃ S.pyr.i₁
    S.pyr.z₃ S.pyr.z₁ (by simpa using S.pyr.l₁₃.reverse) iLc
    (PathLink.singleton_iff.2 ⟨zx₂, S.apart_z fun v hv ↦ lW v (mL v hv)⟩) (by simp)
    (by
      rw [Apart.cons_left]
      refine ⟨xP₃, Apart.append_right.2 ⟨a₃.mono (by simp +contextual) (fun _ h ↦ h), ?_⟩⟩
      intro v hv y hy
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨tl v (by simp [hv]), hL v hv⟩)
    (by rw [List.cons_append, Apart.cons_left]; exact ⟨xP₁, a₁.mono mL (fun _ h ↦ h)⟩)
    ⟨t₃, by simp, hct⟩ (by
      intro h
      rcases List.mem_append.1 h with h | h
      exacts [(cD c (by simp) c h).1 rfl, tl c (by simp) (List.mem_singleton.1 h)])
  rcases this with ⟨x, Q, h1, h2, h3⟩ | ⟨A, u, w, B', h1, h2, h3, h4, h5, -⟩
  · obtain ⟨x₃, E₃, hE₃⟩ := List.exists_cons_of_ne_nil S.ne₃
    rw [hE₃, List.cons_append, List.cons_eq_cons] at h1
    exact (cD c (by simp) x (by rw [hE₃, h1.1]; simp)).2 h2
  · refine (cD c (by simp) u ?_).2 h2
    obtain ⟨T, e, hT⟩ := List.exists_snoc (l := w :: B') (by simp)
    have : D₃ ++ [t₃] = (A ++ [u] ++ T) ++ [e] := by
      rw [List.append_assoc (A ++ [u]), ← hT]; simpa using h1
    rw [(List.append_inj' this rfl).1]; simp

/- The vertex `a` is adjacent to the first vertex `x` of the leg `x :: E`, or attached to a
connected set next to this leg and avoiding the closed neighbourhood of `t`. -/
def _root_.SimpleGraph.LegSide (G : SimpleGraph V) (W : Set V) (t x : V) (E : List V) (a : V) :
    Prop :=
  G.Adj a x ∨ ∃ F : Set V, G.ConnOn F ∧ F ⊆ W ∧ (∀ w ∈ F, w ≠ t ∧ ¬ G.Adj t w) ∧
    G.MeetsList F (x :: E) ∧ G.Attached F a

/- Let there be no arrow from the second to the first leg, and let the second and the third leg not
be joined avoiding the closed neighbourhood of `t₁`. If `a` is as in `LegSide` for the second leg,
there is a path from `x₂` to `a` through a connected set in `W` which avoids this neighbourhood and
neither meets nor touches the third leg before the triangle or the inside of the first leg. -/
theorem exists_side_path (hG : G.EvenHoleFree) {x₁ x₂ a : V} {E₁ E₂ : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ D₃ t₃)
    (h21 : ¬ G.LegArrow W (x₂ :: E₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁]) (D₃ ++ [t₃]))
    (hJ : ¬ G.LegsJoined W t₁ (x₂ :: E₂) D₃) (haW : a ∈ W) (h : G.LegSide W t₁ x₂ E₂ a) :
    ∃ (F : Set V) (l : List V), G.ConnOn F ∧ F ⊆ W ∧ (∀ w ∈ F, w ≠ t₁ ∧ ¬ G.Adj t₁ w) ∧
      ¬ G.MeetsList F D₃ ∧ ¬ G.MeetsList F E₁ ∧ G.IndList (x₂ :: l ++ [a]) ∧ (∀ v ∈ l, v ∈ F) ∧
      (F = ∅ ∨ G.MeetsList F (x₂ :: E₂)) ∧ (G.Adj a x₂ ∧ l = [] ∨ a ∉ E₁ ∧ l ≠ []) := by
  obtain ⟨x, E, hxE, zx₂, -⟩ := S.swap.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  by_cases hax : G.Adj a x₂
  · refine ⟨∅, [], fun x hx ↦ hx.elim, by simp, by simp, ?_, ?_, ⟨hax.symm, by simp, trivial⟩,
      by simp,
      .inl rfl, .inl ⟨hax, rfl⟩⟩ <;>
    · rintro ⟨v, -, h | ⟨u, hu, -⟩⟩
      exacts [h.elim, hu.elim]
  · obtain ⟨F₀, c₀, w₀, f₀, m₀, b₀⟩ := h.resolve_left hax
    obtain ⟨F, s, c, w, f, at₂⟩ := S.exists_attached c₀ w₀ f₀ m₀
    have m := m₀.mono s
    have n : ¬ G.MeetsList F D₃ := fun h ↦ hJ ⟨F, c, w, f, m, h⟩
    have u := S.untouched hG h21 c w f m n
    have b : G.Attached F a := by obtain ⟨u, hu, h⟩ := b₀; exact ⟨u, s hu, h⟩
    obtain ⟨l, il, l0, hl⟩ := exists_indList c (by rintro rfl; exact (S.hzW _ haW).2 zx₂)
      (fun h ↦ hax h.symm) at₂ b
    exact ⟨F, l, c, w, f, n, u, il, hl, .inr m, .inr ⟨fun h ↦ u ⟨a, h, .inr b⟩, l0⟩⟩

/- As `tip`, when the path may touch the first vertex of the first leg. -/
theorem tip' (hG : G.EvenHoleFree) {x₁ x₂ : V} {E₁ E₂ l : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ D₃ t₃) (il : G.IndList (x₂ :: l))
    (lW : ∀ v ∈ l, v ∈ W) (a₁ : G.Apart l (E₁ ++ [t₁])) (a₃ : G.Apart l D₃) : G.Apart l [t₃] := by
  obtain ⟨x, E, hxE, zx₁, -⟩ := S.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  have h13 := S.apart₁₃
  have tl : ∀ c ∈ l, c ≠ t₃ := by
    rintro c hc rfl
    exact (a₁ c hc t₁ (by simp)).2 h13.2.1.symm
  have xl : ∀ c ∈ l, c ≠ x₁ := by rintro c hc rfl; exact (S.hzW c (lW c hc)).2 zx₁
  by_contra hcon
  have : ∃ c ∈ l, G.Adj c t₃ := by
    by_contra! hc'
    refine hcon fun c hc y hy ↦ ?_
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨tl c hc, hc' c hc⟩
  obtain ⟨L, c, M, rfl, hct, hL⟩ := List.exists_first this
  have mL : ∀ v ∈ L ++ [c], v ∈ L ++ c :: M := by
    intro v hv; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    tauto
  have iLc : G.IndList (x₂ :: (L ++ [c])) := by
    rw [show x₂ :: (L ++ c :: M) = (x₂ :: (L ++ [c])) ++ M by simp] at il; exact il.left
  by_cases h : ∃ v ∈ L ++ [c], G.Adj v x₁
  · obtain ⟨X, N, hX, iN, xN⟩ := (iLc.tail : G.IndList (L ++ [c])).exists_last_contact
      (fun h ↦ xl _ (mL _ h) rfl) h
    have mN : ∀ v ∈ N, v ∈ L := fun v hv ↦ by rw [hX]; exact List.mem_append_right _ hv
    have mN' : ∀ v ∈ N ++ [c], v ∈ L ++ c :: M := by
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      exacts [List.mem_append_left _ (mN v hv), mL v (List.mem_append_right _ hv)]
    have S' := S.rotate.rotate
    refine hG.no_other_end (z := z) (x := x₁) (t := t₃) (P := D₃) (Q := N ++ [c])
      (N := E₁ ++ [t₁]) S'.pyr.i₁ S'.pyr.i₂ iN S'.pyr.z₁ S'.pyr.z₂ S'.pyr.l₁₂ xN
      ⟨N, c, t₃, [], rfl, rfl, hct, fun v hv y hy ↦ ?_, by simp⟩ (a₃.mono mN' (fun _ h ↦ h))
      (a₁.mono mN' (fun _ h ↦ h)) (S.apart_z fun v hv ↦ lW v (mN' v hv))
      (h13.1.symm.mono (fun _ h ↦ h) (by simp))
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨tl v (List.mem_append_left _ (mN v hv)), hL v (mN v hv)⟩
  · push Not at h
    exact (S.tip hG iLc (fun v hv ↦ lW v (mL v hv)) (by
      rw [List.cons_append, Apart.cons_right]
      refine ⟨fun v hv y hy ↦ ?_, a₁.mono mL (fun _ h ↦ h)⟩
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨xl v (mL v hv), h v hv⟩) (a₃.mono mL (fun _ h ↦ h)) c (by simp) t₃ (by simp)).2 hct

/-- A vertex adjacent to both ends of the first leg and apart from the third leg does not touch the
second leg. -/
private theorem no_edge_of_ends (hG : G.EvenHoleFree) {x₁ a : V} {E₁ : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ D₂ t₂ D₃ t₃) (haW : a ∈ W) (hat : G.Adj a t₁)
    (hax : G.Adj a x₁) (a₃ : G.Apart [a] (D₃ ++ [t₃])) (h : ∃ v ∈ D₂ ++ [t₂], G.Adj a v) :
    False := by
  obtain ⟨x, E, hxE, zx₁, -⟩ := S.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  obtain ⟨x₂, E₂, rfl, zx₂, -⟩ := S.swap.leg
  have h12 := S.apart₁₂
  have h13 := S.apart₁₃
  have h23 := S.rotate.apart₁₂
  have za : G.Apart [z] [a] := S.apart_z fun v hv ↦ List.mem_singleton.1 hv ▸ haW
  have x₁₂ : G.Apart [x₁] [x₂] := h12.1.mono (by simp) (by simp)
  have haP : a ∉ x₂ :: E₂ ++ [t₂] := by
    intro h
    rcases List.mem_append.1 h with h | h
    · exact (S.swap.apart₁₂.1 a h x₁ (by simp)).2 hax
    · obtain rfl := List.mem_singleton.1 h
      exact (a₃ a (by simp) t₃ (by simp)).2 h23.2.1
  have x₁P₂ : G.Apart [x₁] (x₂ :: E₂ ++ [t₂]) := h12.1.mono (by simp) (fun _ h ↦ h)
  have x₁P₃ : G.Apart [x₁] (D₃ ++ [t₃]) := h13.1.mono (by simp) (fun _ h ↦ h)
  rcases hG.ear (z := z) (P₂ := x₂ :: E₂ ++ [t₂]) (P₃ := D₃ ++ [t₃]) (R' := [x₁]) (j := a) S.pyr.i₂
    S.pyr.i₃ S.pyr.z₂ S.pyr.z₃ S.pyr.l₂₃ ⟨hax.symm, by simp, trivial⟩
    (PathLink.singleton_iff.2 ⟨zx₁, za⟩) (by simp) x₁P₂ (Apart.append_left.2 ⟨x₁P₃, a₃⟩) h haP with
    ⟨x, Q, h1, h2, -⟩ | ⟨A, u, w, B, h1, h2, h3, h4, h5, h6⟩
  · rw [List.cons_append, List.cons_eq_cons] at h1
    exact hG.not_adj_two zx₁ zx₂ x₁₂ za hax (h1.1 ▸ h2)
  · have e₂ : x₂ :: E₂ ++ [t₂] = (A ++ [u]) ++ (w :: B) := by rw [h1]; simp
    have i₂ := S.pyr.i₂
    have z₂ := S.pyr.z₂
    have l₂₃ := S.pyr.l₂₃
    rw [e₂] at i₂ z₂ l₂₃
    have mA : ∀ v ∈ A ++ [u], v ∈ x₂ :: E₂ ++ [t₂] := fun v hv ↦ by
      rw [e₂]; exact List.mem_append_left _ hv
    obtain ⟨T, t, hT⟩ := List.exists_snoc (l := w :: B) (by simp)
    have hTt : x₂ :: E₂ = A ++ [u] ++ T ∧ t₂ = t := by
      have : (x₂ :: E₂) ++ [t₂] = (A ++ [u] ++ T) ++ [t] := by rw [e₂, hT]; simp
      have := List.append_inj' this rfl
      exact ⟨this.1, by simpa using this.2⟩
    obtain ⟨hT1, rfl⟩ := hTt
    have la : G.PathLink [a] (A ++ [u]).reverse :=
      ⟨[], a, u, A.reverse, rfl, by simp, h2, by simp, Apart.reverse_right.2 h4⟩
    have zA := (z₂.left_part (by simp)).1
    have zA' : G.PathLink (A ++ [u]).reverse [z] := by simpa using zA.reverse
    have o1 :=
      hG.odd_cycle (A := [z] ++ [x₁]) (PathLink.glue (PathLink.singleton_iff.2 ⟨zx₁, by simp⟩)
      trivial trivial) (B := [a]) trivial i₂.left.reverse
      (PathLink.append_left (PathLink.singleton_iff.2 ⟨hax.symm, by simp⟩) za) la
      (zA'.append_right (Apart.reverse_left.2 (x₁P₂.mono (fun _ h ↦ h) mA).symm))
    have t₁T : G.PathLink (w :: B) [t₁] := by
      rw [hT]
      exact ⟨T, t₂, t₁, [], rfl, rfl, h12.2.1.symm, fun v hv y hy ↦ by
        obtain rfl := List.mem_singleton.1 hy
        have := h12.2.2 y (by simp) v (by rw [hT1]; exact List.mem_append_right _ hv)
        exact ⟨this.1.symm, fun h ↦ this.2 h.symm⟩, by simp⟩
    have o2 := hG.odd_cycle (A := [a]) trivial (B := w :: B) i₂.right (C := [t₁]) trivial
      (PathLink.singleton_iff.2 ⟨h3, h5⟩) t₁T (PathLink.singleton_iff.2 ⟨hat.symm, by simp⟩)
    have P₃t₁ : G.PathLink (D₃ ++ [t₃]) [t₁] := ⟨D₃, t₃, t₁, [], rfl, rfl, h13.2.1.symm,
      h13.2.2.symm, by simp⟩
    have zt₁ : G.Apart [z] [t₁] := by
      obtain ⟨x, E, h, -, zE, -⟩ := S.leg
      exact (Apart.append_right.1 zE).2
    have t₁A : G.Apart [t₁] (A ++ [u]) := h12.2.2.mono (fun _ h ↦ h) fun v hv ↦ by
      rw [hT1]; exact List.mem_append_left _ hv
    have o3 := hG.odd_cycle (A := [z]) trivial (B := (D₃ ++ [t₃]) ++ ([t₁] ++ [a]))
      (PathLink.glue (P₃t₁.append_right a₃.symm) S.pyr.i₃ ⟨hat.symm, by simp, trivial⟩)
      i₂.left.reverse
      (S.pyr.z₃.append_right (Apart.append_right.2 ⟨zt₁, za⟩))
      (PathLink.append_left (la.append_left (Apart.reverse_right.2 t₁A))
        (Apart.reverse_right.2 (Apart.reverse_left.1 (l₂₃.right_part (by simp)).2.symm)))
      zA'
    have ev := hG.even_legs S.pyr.i₂ S.pyr.i₃ S.pyr.z₂ S.pyr.z₃ S.pyr.l₂₃
    rw [h1] at ev
    rw [Nat.odd_iff] at o1 o2 o3
    rw [Nat.even_iff] at ev
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
      at o1 o2 o3 ev
    omega

/-- `no_common` for a vertex `a` adjacent to the first vertex of the first leg. -/
private theorem no_common_of_adj (hG : G.EvenHoleFree) {x₁ x₂ x₃ a : V} {E₁ E₂ E₃ l m : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) (haW : a ∈ W)
    (hat : G.Adj a t₁) (hax : G.Adj a x₁) (il : G.IndList (x₂ :: l ++ [a]))
    (im : G.IndList (x₃ :: m ++ [a])) (lW : ∀ v ∈ l, v ∈ W) (mW : ∀ v ∈ m, v ∈ W)
    (l₁ : G.Apart l (E₁ ++ [t₁])) (m₁ : G.Apart m (E₁ ++ [t₁])) (l₃ : G.Apart l (x₃ :: E₃))
    (m₂ : G.Apart m (x₂ :: E₂)) (lm : G.Apart (x₂ :: l) (x₃ :: m)) : False := by
  obtain ⟨x, E, hxE, zx₁, -⟩ := S.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  obtain ⟨x, E, hxE, zx₂, -⟩ := S.swap.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  obtain ⟨x, E, hxE, zx₃, -⟩ := S.rotate.rotate.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  have h12 := S.apart₁₂
  have h13 := S.apart₁₃
  have h23 := S.rotate.apart₁₂
  have za : G.Apart [z] [a] := S.apart_z fun v hv ↦ List.mem_singleton.1 hv ▸ haW
  have x₁P₂ : G.Apart [x₁] (x₂ :: E₂ ++ [t₂]) := h12.1.mono (by simp) (fun _ h ↦ h)
  have x₁P₃ : G.Apart [x₁] (x₃ :: E₃ ++ [t₃]) := h13.1.mono (by simp) (fun _ h ↦ h)
  have lt₃ := S.tip' hG (IndList.left (l₂ := [a]) il) lW l₁ l₃
  have mt₂ := S.swap'.tip' hG (IndList.left (l₂ := [a]) im) mW m₁ m₂
  have lP₃ : G.Apart (x₂ :: l) (x₃ :: E₃ ++ [t₃]) := by
    rw [Apart.cons_left]
    exact ⟨h23.1.mono (by simp) (fun _ h ↦ h), Apart.append_right.2 ⟨l₃, lt₃⟩⟩
  have mP₂ : G.Apart (x₃ :: m) (x₂ :: E₂ ++ [t₂]) := by
    rw [Apart.cons_left]
    exact ⟨S.rotate.swap.apart₁₂.1.mono (by simp) (fun _ h ↦ h), Apart.append_right.2 ⟨m₂, mt₂⟩⟩
  have zl : G.PathLink [z] (x₂ :: l ++ [a]) := PathLink.singleton_iff.2
    ⟨zx₂, Apart.append_right.2 ⟨S.apart_z lW, za⟩⟩
  have zm : G.PathLink [z] (x₃ :: m ++ [a]) := PathLink.singleton_iff.2
    ⟨zx₃, Apart.append_right.2 ⟨S.apart_z mW, za⟩⟩
  have ev := hG.even_legs S.pyr.i₂ S.pyr.i₃ S.pyr.z₂ S.pyr.z₃ S.pyr.l₂₃
  have o₀ := hG.two_arms il im zl zm (by simp) lm
  have a₂₃ : a ≠ t₂ ∧ a ≠ t₃ := by
    constructor
    · rintro rfl; exact (x₁P₂ x₁ (by simp) a (by simp)).2 hax.symm
    · rintro rfl; exact (x₁P₃ x₁ (by simp) a (by simp)).2 hax.symm
  have nD₂ : a ∉ x₂ :: E₂ := fun h ↦ (S.swap.apart₁₂.1 a h x₁ (by simp)).2 hax
  have nD₃ : a ∉ x₃ :: E₃ := fun h ↦ (S.rotate.rotate.apart₁₂.1 a h x₁ (by simp)).2 hax
  have nP₂ : a ∉ x₂ :: E₂ ++ [t₂] := fun h ↦ (List.mem_append.1 h).elim nD₂ fun h ↦
    a₂₃.1 (List.mem_singleton.1 h)
  have nP₃ : a ∉ x₃ :: E₃ ++ [t₃] := fun h ↦ (List.mem_append.1 h).elim nD₃ fun h ↦
    a₂₃.2 (List.mem_singleton.1 h)
  have ap : ∀ P : List V, a ∉ P → (¬ ∃ v ∈ P, G.Adj a v) → G.Apart [a] P := by
    intro P h1 h2 c hc v hv
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨by rintro rfl; exact h1 hv, fun h ↦ h2 ⟨v, hv, h⟩⟩
  have iax : G.IndList ([x₁] ++ [a]) := ⟨hax.symm, by simp, trivial⟩
  have zxa : G.PathLink [z] ([x₁] ++ [a]) := PathLink.singleton_iff.2 ⟨zx₁, za⟩
  by_cases h₂ : ∃ v ∈ x₂ :: E₂ ++ [t₂], G.Adj a v <;>
    by_cases h₃ : ∃ v ∈ x₃ :: E₃ ++ [t₃], G.Adj a v
  · -- `a` is adjacent to `t₂` and `t₃` only
    have d₂ : ¬ ∃ v ∈ x₂ :: E₂, G.Adj a v := fun h ↦
      hG.no_double_contact (z := z) (P₂ := x₃ :: E₃ ++ [t₃]) (T₃ := x₂ :: E₂) (t₃ := t₂) (R := [x₁])
        (r := a) S.pyr.i₃ S.pyr.i₂ S.pyr.z₃ S.pyr.z₂ (by simpa using S.pyr.l₂₃.reverse) iax zxa
        (by simp) x₁P₃ (Apart.append_right.1 x₁P₂).1 h₃ h nP₃ nD₂
    have d₃ : ¬ ∃ v ∈ x₃ :: E₃, G.Adj a v := fun h ↦
      hG.no_double_contact (z := z) (P₂ := x₂ :: E₂ ++ [t₂]) (T₃ := x₃ :: E₃) (t₃ := t₃) (R := [x₁])
        (r := a) S.pyr.i₂ S.pyr.i₃ S.pyr.z₂ S.pyr.z₃ S.pyr.l₂₃ iax zxa
        (by simp) x₁P₂ (Apart.append_right.1 x₁P₃).1 h₂ h nP₂ nD₃
    have adj : ∀ (D : List V) (t : V), (∃ v ∈ D ++ [t], G.Adj a v) → (¬ ∃ v ∈ D, G.Adj a v) →
        G.Adj a t := by
      rintro D t ⟨v, hv, h⟩ h'
      rcases List.mem_append.1 hv with hv | hv
      exacts [absurd ⟨v, hv, h⟩ h', List.mem_singleton.1 hv ▸ h]
    have at₂ := adj _ _ h₂ d₂
    have at₃ := adj _ _ h₃ d₃
    have ext : ∀ (D : List V) (t : V), G.IndList (D ++ [t]) → G.Adj a t → a ∉ D →
        (¬ ∃ v ∈ D, G.Adj a v) → G.IndList ((D ++ [t]) ++ [a]) := by
      intro D t i h1 h2 h3
      exact PathLink.glue ⟨D, t, a, [], rfl, rfl, h1.symm, (ap D h2 h3).symm, by simp⟩ i trivial
    have o1 :=
      hG.two_arms il (ext _ _ S.pyr.i₃ at₃ nD₃ d₃) zl (S.pyr.z₃.append_right za) (by simp) lP₃
    have o2 :=
      hG.two_arms im (ext _ _ S.pyr.i₂ at₂ nD₂ d₂) zm (S.pyr.z₂.append_right za) (by simp) mP₂
    rw [Nat.odd_iff] at o₀ o1 o2
    rw [Nat.even_iff] at ev
    simp only [List.length_append, List.length_cons, List.length_nil] at o₀ o1 o2 ev
    omega
  · exact S.no_edge_of_ends hG haW hat hax (ap _ nP₃ h₃) h₂
  · exact S.swap'.no_edge_of_ends hG haW hat hax (ap _ nP₂ h₂) h₃
  · have zt₁ : G.Apart [z] [t₁] := by
      obtain ⟨x, E, h, -, zE, -⟩ := S.leg
      exact (Apart.append_right.1 zE).2
    have ext : ∀ (D : List V) (t : V), G.IndList (D ++ [t]) → G.Adj t₁ t → G.Apart [t₁] D →
        G.Apart [a] (D ++ [t]) → G.IndList ((D ++ [t]) ++ [t₁] ++ [a]) := by
      intro D t i h1 h2 h3
      rw [List.append_assoc]
      exact PathLink.glue
        (PathLink.append_right ⟨D, t, t₁, [], rfl, rfl, h1.symm, h2.symm, by simp⟩ h3.symm) i
        ⟨hat.symm, by simp, trivial⟩
    have ext' : ∀ P : List V, G.PathLink [z] P → G.PathLink [z] (P ++ [t₁] ++ [a]) := fun P h ↦
      (h.append_right zt₁).append_right za
    have o1 := hG.two_arms il (ext _ _ S.pyr.i₃ h13.2.1 h13.2.2 (ap _ nP₃ h₃)) zl (ext' _ S.pyr.z₃)
      (by simp) (Apart.append_right.2 ⟨lP₃, by
        rw [Apart.cons_left]
        exact ⟨(h12.2.2.mono (fun _ h ↦ h) (by simp)).symm, (Apart.append_right.1 l₁).2⟩⟩)
    have o2 := hG.two_arms im (ext _ _ S.pyr.i₂ h12.2.1 h12.2.2 (ap _ nP₂ h₂)) zm (ext' _ S.pyr.z₂)
      (by simp) (Apart.append_right.2 ⟨mP₂, by
        rw [Apart.cons_left]
        exact ⟨(h13.2.2.mono (fun _ h ↦ h) (by simp)).symm, (Apart.append_right.1 m₁).2⟩⟩)
    rw [Nat.odd_iff] at o₀ o1 o2
    rw [Nat.even_iff] at ev
    simp only [List.length_append, List.length_cons, List.length_nil] at o₀ o1 o2 ev
    omega

/- **A common neighbour.** Let there be no arrow from the second or the third leg of a pyramid to
the first one, and let the second and the third leg not be joined avoiding the closed neighbourhood
of `t₁`. Then a neighbour `a` of `t₁` is not joined to both of these legs avoiding this
neighbourhood. -/
theorem no_common (hG : G.EvenHoleFree) {x₁ x₂ x₃ a : V} {E₁ E₂ E₃ : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (h21 : ¬ G.LegArrow W (x₂ :: E₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁]) (x₃ :: E₃ ++ [t₃]))
    (h31 : ¬ G.LegArrow W (x₃ :: E₃ ++ [t₃]) (x₁ :: E₁ ++ [t₁]) (x₂ :: E₂ ++ [t₂]))
    (hJ : ¬ G.LegsJoined W t₁ (x₂ :: E₂) (x₃ :: E₃)) (haW : a ∈ W) (hat : G.Adj a t₁)
    (s₂ : G.LegSide W t₁ x₂ E₂ a) (s₃ : G.LegSide W t₁ x₃ E₃ a) : False := by
  obtain ⟨x, E, hxE, zx₁, zE₁, hE₁W, xE₁⟩ := S.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  obtain ⟨x, E, hxE, zx₂, -⟩ := S.swap.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  obtain ⟨x, E, hxE, zx₃, -⟩ := S.rotate.rotate.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  have h12 := S.apart₁₂
  have h13 := S.apart₁₃
  have hJ' : ¬ G.LegsJoined W t₁ (x₃ :: E₃) (x₂ :: E₂) := by
    rintro ⟨U, h1, h2, h3, h4, h5⟩; exact hJ ⟨U, h1, h2, h3, h5, h4⟩
  obtain ⟨F, l, c, w, f, n₂, u₂, il, hl, mF, hla⟩ := S.exists_side_path hG h21 hJ haW s₂
  obtain ⟨F', m, c', w', f', n₃, u₃, im, hm, mF', hma⟩ := S.swap'.exists_side_path hG h31 hJ' haW s₃
  have FF : ∀ v ∈ F, ∀ w ∈ F', v ≠ w ∧ ¬ G.Adj v w := by
    intro v hv y hy
    rcases mF with rfl | mF
    · exact hv.elim
    rcases mF' with rfl | mF'
    · exact hy.elim
    by_contra hc
    refine hJ ⟨F ∪ F', ?_, Set.union_subset w w', fun y hy ↦ hy.elim (f y) (f' y),
      mF.mono Set.subset_union_left, mF'.mono Set.subset_union_right⟩
    by_cases h : v = y
    · subst h; exact c.union_of_mem c' hv hy
    · exact c.union c' hv hy (by by_contra h'; exact hc ⟨h, h'⟩)
  have za := S.hzW a haW
  have zA : G.Apart [z] [a] := apart_singleton.2 ⟨za.1.symm, za.2⟩
  have x₁₂ : G.Apart [x₁] [x₂] := h12.1.mono (by simp) (by simp)
  have x₁₃ : G.Apart [x₁] [x₃] := h13.1.mono (by simp) (by simp)
  have x₂₃ : G.Apart [x₂] [x₃] := S.rotate.apart₁₂.1.mono (by simp) (by simp)
  have lW : ∀ v ∈ l, v ∈ W := fun v hv ↦ w (hl v hv)
  have mW : ∀ v ∈ m, v ∈ W := fun v hv ↦ w' (hm v hv)
  have lE : G.Apart l (E₁ ++ [t₁]) := by
    rw [Apart.append_right]
    refine ⟨fun v hv ↦ MeetsList.apart u₂ v (hl v hv) v (List.mem_singleton.2 rfl), fun v hv y hy ↦
      ?_⟩
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨(f v (hl v hv)).1, fun h ↦ (f v (hl v hv)).2 h.symm⟩
  have mE : G.Apart m (E₁ ++ [t₁]) := by
    rw [Apart.append_right]
    refine ⟨fun v hv ↦ MeetsList.apart u₃ v (hm v hv) v (List.mem_singleton.2 rfl), fun v hv y hy ↦
      ?_⟩
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨(f' v (hm v hv)).1, fun h ↦ (f' v (hm v hv)).2 h.symm⟩
  have l₃ : G.Apart l (x₃ :: E₃) :=
    fun v hv ↦ MeetsList.apart n₂ v (hl v hv) v (List.mem_singleton.2 rfl)
  have m₂ : G.Apart m (x₂ :: E₂) :=
    fun v hv ↦ MeetsList.apart n₃ v (hm v hv) v (List.mem_singleton.2 rfl)
  have lm : G.Apart l m := fun v hv w hw ↦ FF v (hl v hv) w (hm w hw)
  have lx₃ : G.Apart l [x₃] := l₃.mono (fun _ h ↦ h) (by simp)
  have mx₂ : G.Apart m [x₂] := m₂.mono (fun _ h ↦ h) (by simp)
  have hlm : G.Apart (x₂ :: l) (x₃ :: m) := .cons_cons x₂₃ mx₂.symm lx₃ lm
  by_cases ha₁ : G.Adj a x₁
  · exact S.no_common_of_adj hG haW hat ha₁ il im lW mW lE mE l₃ m₂ hlm
  have nx : ∀ x, G.Adj z x → x ≠ a := by rintro x hx rfl; exact za.2 hx
  -- the first neighbour of `a` on the rest of the first leg
  have haE : a ∉ E₁ := by
    rcases hla with ⟨h, -⟩ | ⟨h, -⟩
    · rcases hma with ⟨h', -⟩ | ⟨h', -⟩
      · exact absurd h' (hG.not_adj_two zx₂ zx₃ x₂₃ zA h)
      · exact h'
    · exact h
  have haP : a ∉ E₁ ++ [t₁] := by
    intro h
    rcases List.mem_append.1 h with h | h
    exacts [haE h, hat.ne (List.mem_singleton.1 h)]
  obtain ⟨A, u, A₂, hA, hau, hA'⟩ := List.exists_first (l := E₁ ++ [t₁]) (p := fun v ↦ G.Adj a v)
    ⟨t₁, List.mem_append_right _ (List.mem_singleton.2 rfl), hat⟩
  have hA2 : E₁ ++ [t₁] = (A ++ [u]) ++ A₂ := by rw [hA]; simp
  have mC : ∀ v ∈ A ++ [u], v ∈ E₁ ++ [t₁] :=
    fun v hv ↦ by rw [hA2]; exact List.mem_append_left _ hv
  have iC : G.IndList ((A ++ [u]) ++ [a]) := by
    have i₁ : G.IndList (E₁ ++ [t₁]) := S.pyr.i₁.tail
    rw [hA2] at i₁
    refine PathLink.glue ⟨A, u, a, [], rfl, rfl, hau.symm, fun v hv y hy ↦ ?_,
      by simp⟩ i₁.left trivial
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨by rintro rfl; exact haP (mC v (List.mem_append_left _ hv)), fun h ↦ hA' v hv h.symm⟩
  have xC : G.PathLink [x₁] ((A ++ [u]) ++ [a]) := by
    have := xE₁
    rw [hA2] at this
    exact (this.left_part (by simp)).1.append_right
      (apart_singleton.2 ⟨nx x₁ zx₁, fun h ↦ ha₁ h.symm⟩)
  have zC : G.PathLink [z] (x₁ :: (A ++ [u]) ++ [a]) := PathLink.singleton_iff.2
    ⟨zx₁, Apart.append_right.2 ⟨zE₁.mono (fun _ h ↦ h) mC, zA⟩⟩
  have ixC : G.IndList (x₁ :: (A ++ [u]) ++ [a]) := xC.glue trivial iC
  have zl : G.PathLink [z] (x₂ :: l ++ [a]) := PathLink.singleton_iff.2
    ⟨zx₂, Apart.append_right.2 ⟨S.apart_z lW, zA⟩⟩
  have zm : G.PathLink [z] (x₃ :: m ++ [a]) := PathLink.singleton_iff.2
    ⟨zx₃, Apart.append_right.2 ⟨S.apart_z mW, zA⟩⟩
  have lC : G.Apart l (A ++ [u]) := lE.mono (fun _ h ↦ h) mC
  have mC' : G.Apart m (A ++ [u]) := mE.mono (fun _ h ↦ h) mC
  have x₂C : G.Apart [x₂] (A ++ [u]) := by
    refine Apart.mono (l₂ := E₁ ++ [t₁]) ?_ (fun _ h ↦ h) mC
    exact S.swap.apart₁₂.1.mono (by simp) fun _ h ↦ List.mem_cons_of_mem _ h
  have x₃C : G.Apart [x₃] (A ++ [u]) := by
    refine Apart.mono (l₂ := E₁ ++ [t₁]) ?_ (fun _ h ↦ h) mC
    exact S.rotate.rotate.apart₁₂.1.mono (by simp) fun _ h ↦ List.mem_cons_of_mem _ h
  have x₁l : x₁ ∉ l ++ [a] := by
    intro h
    rcases List.mem_append.1 h with h | h
    exacts [(S.hzW x₁ (lW _ h)).2 zx₁, nx x₁ zx₁ (List.mem_singleton.1 h)]
  have x₁m : x₁ ∉ m ++ [a] := by
    intro h
    rcases List.mem_append.1 h with h | h
    exacts [(S.hzW x₁ (mW _ h)).2 zx₁, nx x₁ zx₁ (List.mem_singleton.1 h)]
  have hC0 : A ++ [u] ≠ [] := by simp
  rcases (il.tail : G.IndList (l ++ [a])).apart_or x₁l ha₁ with hl₁ | ⟨X, N, rfl, hN, iN, xN⟩ <;>
    rcases (im.tail : G.IndList (m ++ [a])).apart_or x₁m ha₁ with hm₁ | ⟨Y, M, rfl, hM, iM, xM⟩
  · exact hG.no_three_arms il im ixC zl zm zC (by simp) (by simp) hlm
      (.cons_cons x₁₂.symm x₂C hl₁.symm lC) (.cons_cons x₁₃.symm x₃C hm₁.symm mC')
  · have xM' : G.IndList (x₁ :: M ++ [a]) := xM.glue trivial iM
    have zM : G.PathLink [z] (x₁ :: M ++ [a]) := PathLink.singleton_iff.2 ⟨zx₁, Apart.append_right.2
      ⟨S.apart_z fun v hv ↦ mW v (List.mem_append_right _ hv), zA⟩⟩
    have o1 := hG.two_arms il ixC zl zC (by simp) (.cons_cons x₁₂.symm x₂C hl₁.symm lC)
    have o2 := hG.two_arms il xM' zl zM (by simp)
      (.cons_cons x₁₂.symm (Apart.append_left.1 mx₂).2.symm hl₁.symm (Apart.append_right.1 lm).2)
    have o3 := hG.two_arms iM iC xM xC hC0 (Apart.append_left.1 mC').2
    rw [Nat.odd_iff] at o1 o2 o3
    simp only [List.length_append, List.length_cons, List.length_nil] at o1 o2 o3
    omega
  · have xN' : G.IndList (x₁ :: N ++ [a]) := xN.glue trivial iN
    have zN : G.PathLink [z] (x₁ :: N ++ [a]) := PathLink.singleton_iff.2 ⟨zx₁, Apart.append_right.2
      ⟨S.apart_z fun v hv ↦ lW v (List.mem_append_right _ hv), zA⟩⟩
    have o1 := hG.two_arms im ixC zm zC (by simp) (.cons_cons x₁₃.symm x₃C hm₁.symm mC')
    have o2 := hG.two_arms im xN' zm zN (by simp)
      (.cons_cons x₁₃.symm (Apart.append_left.1 lx₃).2.symm hm₁.symm
        (Apart.append_left.1 lm).2.symm)
    have o3 := hG.two_arms iN iC xN xC hC0 (Apart.append_left.1 lC).2
    rw [Nat.odd_iff] at o1 o2 o3
    simp only [List.length_append, List.length_cons, List.length_nil] at o1 o2 o3
    omega
  · exact hG.no_three_arms iN iM iC xN xM xC hM hC0
      (Apart.append_left.1 (Apart.append_right.1 lm).2).2
      (Apart.append_left.1 lC).2 (Apart.append_left.1 mC').2

/- The leg `x :: E` is joined to `a` or `b` avoiding the closed neighbourhood of `t`, or `x` is
adjacent to `a` or `b`. -/
def _root_.SimpleGraph.LegReaches (G : SimpleGraph V) (W : Set V) (t x : V) (E : List V) (a b : V) :
    Prop :=
  (∃ F : Set V, G.ConnOn F ∧ F ⊆ W ∧ (∀ w ∈ F, w ≠ t ∧ ¬ G.Adj t w) ∧ G.MeetsList F (x :: E) ∧
    ∃ c, (c = a ∨ c = b) ∧ (c ∈ F ∨ G.Attached F c)) ∨ G.Adj a x ∨ G.Adj b x

/- The leg `x :: E` is next to a connected set containing `c` and avoiding the closed neighbourhood
of `t`. -/
def _root_.SimpleGraph.LegReached (G : SimpleGraph V) (W : Set V) (t x : V) (E : List V) (c : V) :
    Prop :=
  ∃ F : Set V, G.ConnOn F ∧ F ⊆ W ∧ (∀ w ∈ F, w ≠ t ∧ ¬ G.Adj t w) ∧ G.MeetsList F (x :: E) ∧ c ∈ F

theorem _root_.SimpleGraph.LegReached.step {t x c d : V} {E : List V} (h : G.LegReached W t x E c)
    (hcd : G.Adj c d) (hd : d ∈ W) (hdt : ¬ G.Adj d t) : G.LegReached W t x E d := by
  obtain ⟨F, h1, h2, h3, h4, h5⟩ := h
  refine ⟨insert d F, h1.insert_vertex h5 hcd.symm, Set.insert_subset hd h2, ?_,
    h4.mono (Set.subset_insert _ _), Set.mem_insert _ _⟩
  rintro w (rfl | hw)
  · exact ⟨by rintro rfl; exact (h3 c h5).2 hcd.symm, fun h ↦ hdt h.symm⟩
  · exact h3 w hw

theorem _root_.SimpleGraph.LegReached.side {t x c d : V} {E : List V} (h : G.LegReached W t x E c)
    (hcd : G.Adj c d) : G.LegSide W t x E d := by
  obtain ⟨F, h1, h2, h3, h4, h5⟩ := h
  exact .inr ⟨F, h1, h2, h3, h4, c, h5, hcd.symm⟩

/- If the leg `x :: E` reaches `a` or `b`, then one of these is adjacent to `t` and as in `LegSide`,
or is not adjacent to `t` and as in `LegReached`. -/
theorem _root_.SimpleGraph.LegReaches.cases {t x a b : V} {E : List V}
    (h : G.LegReaches W t x E a b) (ha : a ∈ W) (hb : b ∈ W) (htx : ¬ G.Adj t x) :
    ∃ c, (c = a ∨ c = b) ∧
    (G.Adj c t ∧ G.LegSide W t x E c ∨ ¬ G.Adj c t ∧ G.LegReached W t x E c) := by
  have direct : ∀ c, c ∈ W → G.Adj c x → G.Adj c t ∧ G.LegSide W t x E c ∨
      ¬ G.Adj c t ∧ G.LegReached W t x E c := by
    intro c hc hcx
    by_cases hct : G.Adj c t
    · exact .inl ⟨hct, .inl hcx⟩
    · refine .inr ⟨hct, {c}, ?_, by simpa using hc, ?_, ⟨x, by simp, .inr ⟨c, rfl, hcx.symm⟩⟩, rfl⟩
      · rintro u rfl v rfl; exact .refl
      · rintro w rfl; exact ⟨by rintro rfl; exact htx hcx, fun h ↦ hct h.symm⟩
  rcases h with ⟨F, h1, h2, h3, h4, c, hc, h5⟩ | h | h
  · refine ⟨c, hc, ?_⟩
    have hcW : c ∈ W := by rcases hc with rfl | rfl <;> assumption
    rcases h5 with h5 | h5
    · exact .inr ⟨fun h ↦ (h3 c h5).2 h.symm, F, h1, h2, h3, h4, h5⟩
    · by_cases hct : G.Adj c t
      · exact .inl ⟨hct, .inr ⟨F, h1, h2, h3, h4, h5⟩⟩
      · obtain ⟨u, hu, hcu⟩ := h5
        exact .inr ⟨hct, LegReached.step ⟨F, h1, h2, h3, h4, hu⟩ hcu.symm hcW hct⟩
  · exact ⟨a, .inl rfl, direct a ha h⟩
  · exact ⟨b, .inr rfl, direct b hb h⟩

private theorem no_full (hG : G.EvenHoleFree) {x₁ x₂ x₃ a b c : V} {E₁ E₂ E₃ : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (h21 : ¬ G.LegArrow W (x₂ :: E₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁]) (x₃ :: E₃ ++ [t₃]))
    (h31 : ¬ G.LegArrow W (x₃ :: E₃ ++ [t₃]) (x₁ :: E₁ ++ [t₁]) (x₂ :: E₂ ++ [t₂]))
    (hJ : ¬ G.LegsJoined W t₁ (x₂ :: E₂) (x₃ :: E₃)) (ha : a ∈ W) (hb : b ∈ W) (hab : G.Adj a b)
    (hc : c = a ∨ c = b) (hct : ¬ G.Adj c t₁) (h₂ : G.LegReached W t₁ x₂ E₂ c)
    (h₃ : G.LegReaches W t₁ x₃ E₃ a b) : False := by
  have hjoin : ∀ d, G.LegReached W t₁ x₂ E₂ d → G.LegReached W t₁ x₃ E₃ d → False := by
    rintro d ⟨F, h1, h2, h3, h4, h5⟩ ⟨F', h1', h2', h3', h4', h5'⟩
    exact hJ ⟨F ∪ F', h1.union_of_mem h1' h5 h5', Set.union_subset h2 h2',
      fun w hw ↦ hw.elim (h3 w) (h3' w), h4.mono Set.subset_union_left,
      h4'.mono Set.subset_union_right⟩
  obtain ⟨d, hd, h⟩ := h₃.cases ha hb (S.apart₁₃.2.2 t₁ (by simp) x₃ (by simp)).2
  have hdW : d ∈ W := by rcases hd with rfl | rfl <;> assumption
  by_cases hcd : d = c
  · subst hcd
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    exacts [hct h, hjoin d h₂ h]
  · have hadj : G.Adj c d := by
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      exacts [absurd rfl hcd, hab, hab.symm, absurd rfl hcd]
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact S.no_common hG h21 h31 hJ hdW h (h₂.side hadj) h'
    · exact hjoin d (h₂.step hadj hdW h) h'

/-- **The anchor lemma.** Let there be no arrow from the last two legs of a pyramid to the first
one, and let the last two legs not be joined avoiding the closed neighbourhood of `t₁`. If both
reach the edge `a b`, then `a` and `b` are adjacent to `t₁`, and one of the two legs is joined only
to `a`, the other one only to `b`. -/
private theorem anchor (hG : G.EvenHoleFree) {x₁ x₂ x₃ a b : V} {E₁ E₂ E₃ : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (h21 : ¬ G.LegArrow W (x₂ :: E₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁]) (x₃ :: E₃ ++ [t₃]))
    (h31 : ¬ G.LegArrow W (x₃ :: E₃ ++ [t₃]) (x₁ :: E₁ ++ [t₁]) (x₂ :: E₂ ++ [t₂]))
    (hJ : ¬ G.LegsJoined W t₁ (x₂ :: E₂) (x₃ :: E₃)) (ha : a ∈ W) (hb : b ∈ W) (hab : G.Adj a b)
    (h₂ : G.LegReaches W t₁ x₂ E₂ a b) (h₃ : G.LegReaches W t₁ x₃ E₃ a b) :
    (G.Adj a t₁ ∧ G.Adj b t₁) ∧ (G.LegSide W t₁ x₂ E₂ a ∧ G.LegSide W t₁ x₃ E₃ b ∨
      G.LegSide W t₁ x₂ E₂ b ∧ G.LegSide W t₁ x₃ E₃ a) ∧
      ¬ (G.LegSide W t₁ x₂ E₂ a ∧ G.LegSide W t₁ x₂ E₂ b) ∧
        ¬ (G.LegSide W t₁ x₃ E₃ a ∧ G.LegSide W t₁ x₃ E₃ b) := by
  have hJ' : ¬ G.LegsJoined W t₁ (x₃ :: E₃) (x₂ :: E₂) := by
    rintro ⟨U, h1, h2, h3, h4, h5⟩; exact hJ ⟨U, h1, h2, h3, h5, h4⟩
  have nc : ∀ c ∈ W, G.Adj c t₁ → G.LegSide W t₁ x₂ E₂ c → G.LegSide W t₁ x₃ E₃ c → False :=
    fun c hc h h1 h2 ↦ S.no_common hG h21 h31 hJ hc h h1 h2
  obtain ⟨c, hc, h⟩ := h₂.cases ha hb (S.apart₁₂.2.2 t₁ (by simp) x₂ (by simp)).2
  obtain ⟨d, hd, h'⟩ := h₃.cases ha hb (S.apart₁₃.2.2 t₁ (by simp) x₃ (by simp)).2
  rcases h with ⟨h, h1⟩ | ⟨h, h1⟩
  swap
  · exact (S.no_full hG h21 h31 hJ ha hb hab hc h h1 h₃).elim
  rcases h' with ⟨h', h2⟩ | ⟨h', h2⟩
  swap
  · exact (S.swap'.no_full hG h31 h21 hJ' ha hb hab hd h' h2 h₂).elim
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact (nc _ ha h h1 h2).elim
  · exact ⟨⟨h, h'⟩, .inl ⟨h1, h2⟩, fun h3 ↦ nc _ hb h' h3.2 h2, fun h3 ↦ nc _ ha h h1 h3.1⟩
  · exact ⟨⟨h', h⟩, .inr ⟨h1, h2⟩, fun h3 ↦ nc _ ha h' h3.1 h2, fun h3 ↦ nc _ hb h h1 h3.2⟩
  · exact (nc _ hb h h1 h2).elim

theorem not_joined (hG : G.EvenHoleFree) (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃)
    (h₂ : ¬ (G.LegArrow W (D₂ ++ [t₂]) (D₁ ++ [t₁]) (D₃ ++ [t₃]) ∨
      G.LegArrow W (D₂ ++ [t₂]) (D₃ ++ [t₃]) (D₁ ++ [t₁])))
    (h₃ : ¬ (G.LegArrow W (D₃ ++ [t₃]) (D₁ ++ [t₁]) (D₂ ++ [t₂]) ∨
      G.LegArrow W (D₃ ++ [t₃]) (D₂ ++ [t₂]) (D₁ ++ [t₁]))) : ¬ G.LegsJoined W t₁ D₂ D₃ :=
  fun h ↦ (S.link_source hG h).elim h₂ h₃

/- Let there be no arrow from the second to the first leg, and let the second and the third leg not
be joined avoiding the closed neighbourhood of `t₁`. If `a` is joined to the second leg avoiding
this neighbourhood, it is also joined to it avoiding the closed neighbourhood of `t₃`. -/
theorem side_transfer (hG : G.EvenHoleFree) {x₁ x₂ a : V} {E₁ E₂ : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ D₃ t₃)
    (h21 : ¬ G.LegArrow W (x₂ :: E₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁]) (D₃ ++ [t₃]))
    (hJ : ¬ G.LegsJoined W t₁ (x₂ :: E₂) D₃) (haW : a ∈ W) (h : G.LegSide W t₁ x₂ E₂ a) :
    G.LegSide W t₃ x₂ E₂ a := by
  obtain ⟨F, l, c, w, f, n₃, u, il, hl, -, hla⟩ := S.exists_side_path hG h21 hJ haW h
  rcases hla with ⟨h, -⟩ | ⟨-, l0⟩
  · exact .inl h
  have lW : ∀ v ∈ l, v ∈ W := fun v hv ↦ w (hl v hv)
  have lE : G.Apart l (E₁ ++ [t₁]) := by
    rw [Apart.append_right]
    refine ⟨fun v hv ↦ MeetsList.apart u v (hl v hv) v (List.mem_singleton.2 rfl), fun v hv y hy ↦
      ?_⟩
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨(f v (hl v hv)).1, fun h ↦ (f v (hl v hv)).2 h.symm⟩
  have il' : G.IndList (x₂ :: l) := IndList.left (l₂ := [a]) il
  have lt₃ := S.tip' hG il' lW lE fun v hv ↦
    MeetsList.apart n₃ v (hl v hv) v (List.mem_singleton.2 rfl)
  refine .inr ⟨{v | v ∈ l}, il'.tail.connOn, lW, fun v hv ↦ ?_, ?_, ?_⟩
  · have := lt₃ v hv t₃ (List.mem_singleton.2 rfl)
    exact ⟨this.1, fun h ↦ this.2 h.symm⟩
  · obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil l0
    exact ⟨x₂, List.mem_cons_self, .inr ⟨c, List.mem_cons_self, il'.1⟩⟩
  · obtain ⟨T, e, rfl⟩ := List.exists_snoc l0
    have il2 : G.IndList (x₂ :: T ++ e :: a :: []) := by simpa using il
    exact ⟨e, List.mem_append_right _ (List.mem_singleton.2 rfl), il2.apart_of_append.2.2.symm⟩

/-- A pyramid without arrows whose legs all reach the edge `a b` does not exist. -/
private theorem no_star (hG : G.EvenHoleFree) {x₁ x₂ x₃ a b : V} {E₁ E₂ E₃ : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) (ha : a ∈ W) (hb : b ∈ W)
    (hab : G.Adj a b)
    (h₁ : ¬ (G.LegArrow W (x₁ :: E₁ ++ [t₁]) (x₂ :: E₂ ++ [t₂]) (x₃ :: E₃ ++ [t₃]) ∨
      G.LegArrow W (x₁ :: E₁ ++ [t₁]) (x₃ :: E₃ ++ [t₃]) (x₂ :: E₂ ++ [t₂])))
    (h₂ : ¬ (G.LegArrow W (x₂ :: E₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁]) (x₃ :: E₃ ++ [t₃]) ∨
      G.LegArrow W (x₂ :: E₂ ++ [t₂]) (x₃ :: E₃ ++ [t₃]) (x₁ :: E₁ ++ [t₁])))
    (h₃ : ¬ (G.LegArrow W (x₃ :: E₃ ++ [t₃]) (x₁ :: E₁ ++ [t₁]) (x₂ :: E₂ ++ [t₂]) ∨
      G.LegArrow W (x₃ :: E₃ ++ [t₃]) (x₂ :: E₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁])))
    (r12 : G.LegReaches W t₁ x₂ E₂ a b) (r13 : G.LegReaches W t₁ x₃ E₃ a b)
    (r21 : G.LegReaches W t₂ x₁ E₁ a b) (r23 : G.LegReaches W t₂ x₃ E₃ a b)
    (r31 : G.LegReaches W t₃ x₁ E₁ a b) (r32 : G.LegReaches W t₃ x₂ E₂ a b) :
    False := by
  rw [not_or] at h₁ h₂ h₃
  have j₁ := S.not_joined hG (not_or.2 h₂) (not_or.2 h₃)
  have j₂ := S.swap.not_joined hG (not_or.2 h₁) (not_or.2 h₃.symm)
  have j₃ := S.rotate.rotate.not_joined hG (not_or.2 h₁.symm) (not_or.2 h₂.symm)
  have jsymm : ∀ {t D D'}, ¬ G.LegsJoined W t D D' → ¬ G.LegsJoined W t D' D := by
    rintro t D D' h ⟨U, h1, h2, h3, h4, h5⟩; exact h ⟨U, h1, h2, h3, h5, h4⟩
  obtain ⟨-, c1, e2, e3⟩ := S.anchor hG h₂.1 h₃.1 j₁ ha hb hab r12 r13
  obtain ⟨-, c2, -, -⟩ := S.swap.anchor hG h₁.1 h₃.2 j₂ ha hb hab r21 r23
  obtain ⟨⟨a3, b3⟩, -, -, -⟩ := S.rotate.rotate.anchor hG h₁.2 h₂.2 j₃ ha hb hab r31 r32
  -- moving between the triangle vertices
  have m3 : ∀ c ∈ W, G.LegSide W t₂ x₃ E₃ c → G.LegSide W t₁ x₃ E₃ c := fun c hc h ↦
    S.rotate.side_transfer hG h₃.2 (jsymm j₂) hc h
  have m1 : ∀ c ∈ W, G.LegSide W t₂ x₁ E₁ c → G.LegSide W t₃ x₁ E₁ c := fun c hc h ↦
    S.swap.side_transfer hG h₁.1 j₂ hc h
  have m2 : ∀ c ∈ W, G.LegSide W t₁ x₂ E₂ c → G.LegSide W t₃ x₂ E₂ c := fun c hc h ↦
    S.side_transfer hG h₂.1 j₁ hc h
  have fin : ∀ c ∈ W, G.Adj c t₃ → G.LegSide W t₂ x₁ E₁ c → G.LegSide W t₁ x₂ E₂ c → False :=
    fun c hc h h1 h2 ↦ S.rotate.rotate.no_common hG h₁.2 h₂.2 j₃ hc h (m1 c hc h1) (m2 c hc h2)
  rcases c1 with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases c2 with ⟨p', q'⟩ | ⟨p', q'⟩
  exacts [fin a ha a3 p' p, e3 ⟨m3 a ha q', q⟩, e3 ⟨q, m3 b hb q'⟩, fin b hb b3 p' p]

theorem _root_.SimpleGraph.NoShortLeg.of_adj {X X' : Set V} (h : G.NoShortLeg W z X)
    (hX : ∀ x ∈ X', G.Adj z x → x ∈ X) : G.NoShortLeg W z X' := by
  intro x hx y hy y' hy' t t' M M' hP
  have a1 := (PathLink.singleton_iff.1 hP.z₁).1
  have a2 := (PathLink.singleton_iff.1 hP.z₂).1
  have a3 := (PathLink.singleton_iff.1 hP.z₃).1
  exact h x (hX x hx a3) y (hX y hy a1) y' (hX y' hy' a2) t t' M M' hP

/- An arrow from the first to the second leg gives a new pyramid, whose first leg is this arrow,
whose second leg starts at `x₂`, and whose third leg starts with the old third leg. In it there is
an arrow from the first to the third leg. -/
theorem of_arrow (hG : G.EvenHoleFree) {x₁ x₂ j u w : V} {E₁ E₂ J' A B : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ D₃ t₃)
    (ar : G.IsLegArrow W x₁ (E₁ ++ [t₁]) (x₂ :: E₂ ++ [t₂]) (D₃ ++ [t₃]) J' j A u w B) :
    ∃ A₀ u₀ w₀ B₀, G.IsPyramidIn W z (x₁ :: J') j (x₂ :: A₀) u₀ (D₃ ++ [t₃] ++ B₀) w₀ ∧
      G.LegArrow W (x₁ :: J' ++ [j]) (D₃ ++ [t₃] ++ B₀ ++ [w₀]) (x₂ :: A₀ ++ [u₀]) := by
  obtain ⟨x, E, hxE, zx₁, zE₁, hE₁W, xE₁⟩ := S.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  obtain ⟨x, E, hxE, zx₂, zE₂, hE₂W, xE₂⟩ := S.swap.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  have h12 := S.apart₁₂
  have h13 := S.apart₁₃
  obtain ⟨A', rfl, -, -, -⟩ := ar.mem_u
  have hj : j ∉ x₂ :: E₂ ++ [t₂] := by
    rw [ar.eq]
    intro h
    rcases List.mem_append.1 h with h | h
    · exact (ar.jA j (by simp) j h).1 rfl
    · rcases List.mem_cons.1 h with rfl | h
      · exact ar.ju.ne rfl
      · rcases List.mem_cons.1 h with rfl | h
        · exact ar.jw.ne rfl
        · exact (ar.jB j (by simp) j h).1 rfl
  have hu : u ∈ x₂ :: E₂ ++ [t₂] := by rw [ar.eq]; simp
  have zJ := S.apart_z ar.sub
  rcases hG.ear (z := z) (P₂ := x₂ :: E₂ ++ [t₂]) (P₃ := D₃ ++ [t₃])
    (R' := x₁ :: J') (j := j) S.pyr.i₂
    S.pyr.i₃ S.pyr.z₂ S.pyr.z₃ S.pyr.l₂₃ ar.iJ (PathLink.singleton_iff.2 ⟨zx₁, zJ⟩) (by simp)
    (by rw [Apart.cons_left]; exact ⟨h12.1.mono (by simp) (fun _ h ↦ h), ar.a₂⟩)
    (by rw [List.cons_append, Apart.cons_left]; exact ⟨h13.1.mono (by simp) (fun _ h ↦ h), ar.a₃⟩)
    ⟨u, hu, ar.ju⟩ hj with ⟨x, Q, h1, h2, -⟩ | ⟨A₀, u₀, w₀, B₀, h1, h2, h3, h4, h5, h6⟩
  · rw [List.cons_append, List.cons_eq_cons] at h1
    exact ((ar.jA j (by simp) x₂ (by simp)).2 (h1.1 ▸ h2)).elim
  · cases A₀ with
    | nil =>
      rw [List.nil_append, List.cons_append, List.cons_eq_cons] at h1
      exact ((ar.jA j (by simp) x₂ (by simp)).2 (h1.1 ▸ h2)).elim
    | cons c A₀ =>
      have hc : x₂ = c := by
        rw [List.cons_append, List.cons_append, List.cons_eq_cons] at h1; exact h1.1
      subst hc
      obtain ⟨T, t, hT⟩ := List.exists_snoc (l := w₀ :: B₀) (by simp)
      have e₂ : x₂ :: E₂ ++ [t₂] = (x₂ :: A₀ ++ [u₀]) ++ (w₀ :: B₀) := by rw [h1]; simp
      have hTt : x₂ :: E₂ = x₂ :: A₀ ++ [u₀] ++ T ∧ t₂ = t := by
        have : (x₂ :: E₂) ++ [t₂] = (x₂ :: A₀ ++ [u₀] ++ T) ++ [t] := by rw [e₂, hT]; simp
        have := List.append_inj' this rfl
        exact ⟨this.1, by simpa using this.2⟩
      obtain ⟨hT1, rfl⟩ := hTt
      have mA : ∀ v ∈ x₂ :: A₀ ++ [u₀], v ∈ x₂ :: E₂ := fun v hv ↦ by
        rw [hT1]; exact List.mem_append_left _ hv
      have mB : ∀ v ∈ w₀ :: B₀, v ∈ x₂ :: E₂ ++ [t₂] := fun v hv ↦ by
        rw [e₂]; exact List.mem_append_right _ hv
      have mT : ∀ v ∈ T, v ∈ x₂ :: E₂ := fun v hv ↦ by rw [hT1]; exact List.mem_append_right _ hv
      have adj₂ : ∀ v ∈ x₂ :: E₂ ++ [t₂], G.Adj z v → v ∈ x₂ :: E₂ := by
        intro v hv hz
        rcases List.mem_cons.1 hv with rfl | hv
        exacts [List.mem_cons_self, ((zE₂ z (by simp) v hv).2 hz).elim]
      have hrev : (w₀ :: B₀).reverse = t₂ :: T.reverse := by rw [hT]; simp
      have e₃ : D₃ ++ [t₃] ++ B₀.reverse ++ [w₀] = D₃ ++ t₃ :: t₂ :: T.reverse := by
        have : B₀.reverse ++ [w₀] = t₂ :: T.reverse := by rw [← hrev]; simp
        rw [List.append_assoc (D₃ ++ [t₃]), this]; simp
      refine ⟨A₀, u₀, w₀, B₀.reverse, ⟨?_, by simp, by simp, by simp, S.hzW, ?_, ?_⟩, x₁, J' ++ [j],
        E₁, t₁, D₃, t₃, t₂, T.reverse, by simp, S.pyr.i₁, hE₁W, ar.aQ.symm, ?_, ?_, e₃, h13.2.1,
        h12.2.1, h13.2.2, ?_, S.ne₃⟩
      · simpa using h6
      · rintro v (hv | hv | hv)
        · rcases List.mem_cons.1 hv with rfl | hv
          exacts [.inr zx₁, .inl (ar.sub v hv)]
        · exact S.mem v (.inr (.inl (List.mem_append_left _ (mA v hv))))
        · rw [List.append_assoc] at hv
          rcases List.mem_append.1 hv with hv | hv
          · exact S.mem v (.inr (.inr hv))
          · refine S.mem v (.inr (.inl (mB v ?_)))
            simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hv ⊢
            tauto
      · refine S.short.of_adj ?_
        rintro v (hv | hv | hv) hz
        · rcases List.mem_cons.1 hv with rfl | hv
          · exact .inl List.mem_cons_self
          · exact ((S.hzW v (ar.sub v (List.mem_append_left _ hv))).2 hz).elim
        · exact .inr (.inl (mA v (List.mem_append_left _ hv)))
        · rcases List.mem_append.1 hv with hv | hv
          · rcases List.mem_append.1 hv with hv | hv
            · exact .inr (.inr hv)
            · obtain rfl := List.mem_singleton.1 hv
              obtain ⟨x₃, E₃, h, -, zE₃, -⟩ := S.rotate.rotate.leg
              exact ((zE₃ z (by simp) v (by simp)).2 hz).elim
          · exact .inr (.inl (adj₂ v (mB v (List.mem_cons_of_mem _ (List.mem_reverse.1 hv))) hz))
      · rw [Apart.append_left]
        exact ⟨h12.1.mono (fun _ h ↦ List.mem_cons_of_mem _ h) fun v hv ↦
          List.mem_append_left _ (mA v hv),
          h12.2.2.mono (fun _ h ↦ h) mA⟩
      · rw [List.append_assoc, Apart.append_right]
        refine ⟨h13.1.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (fun _ h ↦ h),
          h12.1.mono (fun _ h ↦ List.mem_cons_of_mem _ h) fun v hv ↦ mB v ?_⟩
        simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hv ⊢
        tauto
      · exact h12.2.2.mono (fun _ h ↦ h) fun v hv ↦ mT v (List.mem_reverse.1 hv)

/- No leg other than the first one has an arrow to the first leg, and the two other legs are not
joined avoiding the closed neighbourhood of `t₁`. -/
structure _root_.SimpleGraph.IsClearLeg (G : SimpleGraph V) (W : Set V) (D₁ : List V) (t₁ : V)
    (D₂ : List V) (t₂ : V) (D₃ : List V) (t₃ : V) : Prop where
  h₂ : ¬ G.LegArrow W (D₂ ++ [t₂]) (D₁ ++ [t₁]) (D₃ ++ [t₃])
  h₃ : ¬ G.LegArrow W (D₃ ++ [t₃]) (D₁ ++ [t₁]) (D₂ ++ [t₂])
  hJ : ¬ G.LegsJoined W t₁ D₂ D₃

theorem _root_.SimpleGraph.IsClearLeg.swap (C : G.IsClearLeg W D₁ t₁ D₂ t₂ D₃ t₃) :
    G.IsClearLeg W D₁ t₁ D₃ t₃ D₂ t₂ :=
  ⟨C.h₃, C.h₂, by rintro ⟨U, h1, h2, h3, h4, h5⟩; exact C.hJ ⟨U, h1, h2, h3, h5, h4⟩⟩

/- **No pyramid reaches an edge.** If the legs of every pyramid with apex `z` whose legs start in
`X` reach the edge `a b` avoiding the closed neighbourhood of the triangle vertex of a clear leg,
then there is no such pyramid. -/
theorem false_of_reach (hG : G.EvenHoleFree) {X : Set V} {a b : V} (ha : a ∈ W) (hb : b ∈ W)
    (hab : G.Adj a b) (hR : ∀ {x₁ x₂ x₃ t₁ t₂ t₃ : V} {E₁ E₂ E₃ : List V},
      G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃ → x₁ ∈ X → x₂ ∈ X → x₃ ∈ X →
        G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃ → G.LegReaches W t₁ x₂ E₂ a b)
    {x₁ x₂ x₃ : V} {E₁ E₂ E₃ : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) (h₁ : x₁ ∈ X) (h₂ : x₂ ∈ X)
    (h₃ : x₃ ∈ X) : False := by
  -- an arrow from the first to the second leg
  have source : ∀ {x₁ x₂ x₃ t₁ t₂ t₃ : V} {E₁ E₂ E₃ : List V},
      G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃ → x₁ ∈ X → x₂ ∈ X → x₃ ∈ X →
        G.LegArrow W (x₁ :: E₁ ++ [t₁]) (x₂ :: E₂ ++ [t₂]) (x₃ :: E₃ ++ [t₃]) → False := by
    intro x₁ x₂ x₃ t₁ t₂ t₃ E₁ E₂ E₃ S h₁ h₂ h₃ h
    have hq : ∀ {x₁ x₂ x₃ t₁ t₂ t₃ : V} {E₁ E₂ E₃ : List V},
        G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃ → x₁ ∈ X → x₂ ∈ X → x₃ ∈ X →
        (G.LegArrow W (x₁ :: E₁ ++ [t₁]) (x₂ :: E₂ ++ [t₂]) (x₃ :: E₃ ++ [t₃]) ∨
          G.LegArrow W (x₁ :: E₁ ++ [t₁]) (x₃ :: E₃ ++ [t₃]) (x₂ :: E₂ ++ [t₂])) →
        (G.Adj a t₁ ∧ G.Adj b t₁) ∧ ¬ (G.LegSide W t₁ x₂ E₂ a ∧ G.LegSide W t₁ x₂ E₂ b) := by
      intro x₁ x₂ x₃ t₁ t₂ t₃ E₁ E₂ E₃ S h₁ h₂ h₃ h
      have n₂ := fun h' ↦ S.no_two_sources hG h h'
      have n₃ := fun h' ↦ S.swap'.no_two_sources hG h.symm h'
      have C : G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃ :=
        ⟨fun h ↦ n₂ (.inl h), fun h ↦ n₃ (.inl h), S.not_joined hG n₂ n₃⟩
      have := S.anchor hG C.h₂ C.h₃ C.hJ ha hb hab (hR S h₁ h₂ h₃ C) (hR S.swap' h₁ h₃ h₂ C.swap)
      exact ⟨this.1, this.2.2.1⟩
    obtain ⟨-, ex⟩ := hq S h₁ h₂ h₃ (.inl h)
    obtain ⟨x, Q, J', j, A, u, w, B, he, ar⟩ := h
    rw [List.cons_append, List.cons_eq_cons] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨-, -, hu, -⟩ := ar.mem_u
    obtain ⟨A₀, u₀, w₀, B₀, S', h'⟩ := S.of_arrow hG ar
    obtain ⟨⟨haj, hbj⟩, -⟩ := hq (E₃ := E₃ ++ [t₃] ++ B₀) (by simpa using S') h₁ h₂ h₃
      (.inr (by simpa using h'))
    refine ex ?_
    have side : ∀ c, G.Adj c j → G.LegSide W t₁ x₂ E₂ c := fun c hc ↦ by
      refine .inr ⟨{v | v ∈ J' ++ [j]}, IndList.connOn ar.iJ.tail, ar.sub, fun v hv ↦ ?_,
        ⟨u, List.mem_cons_of_mem _ hu, .inr ⟨j, by simp, ar.ju.symm⟩⟩, j, by simp, hc⟩
      have := ar.aQ v hv t₁ (by simp)
      exact ⟨this.1, fun h ↦ this.2 h.symm⟩
    exact ⟨side a haj, side b hbj⟩
  have n₁ : ¬ (G.LegArrow W (x₁ :: E₁ ++ [t₁]) (x₂ :: E₂ ++ [t₂]) (x₃ :: E₃ ++ [t₃]) ∨
      G.LegArrow W (x₁ :: E₁ ++ [t₁]) (x₃ :: E₃ ++ [t₃]) (x₂ :: E₂ ++ [t₂])) := by
    rintro (h | h)
    exacts [source S h₁ h₂ h₃ h, source S.swap' h₁ h₃ h₂ h]
  have n₂ : ¬ (G.LegArrow W (x₂ :: E₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁]) (x₃ :: E₃ ++ [t₃]) ∨
      G.LegArrow W (x₂ :: E₂ ++ [t₂]) (x₃ :: E₃ ++ [t₃]) (x₁ :: E₁ ++ [t₁])) := by
    rintro (h | h)
    exacts [source S.swap h₂ h₁ h₃ h, source S.rotate h₂ h₃ h₁ h]
  have n₃ : ¬ (G.LegArrow W (x₃ :: E₃ ++ [t₃]) (x₁ :: E₁ ++ [t₁]) (x₂ :: E₂ ++ [t₂]) ∨
      G.LegArrow W (x₃ :: E₃ ++ [t₃]) (x₂ :: E₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁])) := by
    rintro (h | h)
    exacts [source S.rotate.rotate h₃ h₁ h₂ h, source S.rotate.swap h₃ h₂ h₁ h]
  have C₁ : G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃ :=
    ⟨fun h ↦ n₂ (.inl h), fun h ↦ n₃ (.inl h), S.not_joined hG n₂ n₃⟩
  have C₂ : G.IsClearLeg W (x₂ :: E₂) t₂ (x₁ :: E₁) t₁ (x₃ :: E₃) t₃ :=
    ⟨fun h ↦ n₁ (.inl h), fun h ↦ n₃ (.inr h), S.swap.not_joined hG n₁ fun h ↦ n₃ h.symm⟩
  have C₃ : G.IsClearLeg W (x₃ :: E₃) t₃ (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ :=
    ⟨fun h ↦ n₁ (.inr h), fun h ↦ n₂ (.inr h), S.rotate.rotate.not_joined hG (fun h ↦ n₁ h.symm)
      fun h ↦ n₂ h.symm⟩
  exact S.no_star hG ha hb hab n₁ n₂ n₃ (hR S h₁ h₂ h₃ C₁) (hR S.swap' h₁ h₃ h₂ C₁.swap)
    (hR S.swap h₂ h₁ h₃ C₂) (hR S.rotate h₂ h₃ h₁ C₂.swap) (hR S.rotate.rotate h₃ h₁ h₂ C₃)
    (hR S.rotate.swap h₃ h₂ h₁ C₃.swap)

end IsPyramidIn

end SimpleGraph
