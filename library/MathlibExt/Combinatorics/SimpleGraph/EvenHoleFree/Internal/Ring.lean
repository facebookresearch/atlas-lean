/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Near

/-!
# Pyramids whose legs reach two vertices of a hole

The main result is `IsPyramidIn.false_of_ring`, the analogue of `IsPyramidIn.false_of_reach` for two
vertices `p` and `q` of a hole (`IsHoleRing`) instead of the ends of an edge.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {W : Set V}

/-- A vertex reached from a leg is next to a connected set next to this leg. -/
private theorem LegSide.of_cases {z t₁ t₂ t₃ x₁ x₂ x₃ : V} {E₁ E₂ E₃ : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) {c : V} (hc : c ∈ W)
    (h : G.LegReached W t₁ x₂ E₂ c) : G.LegSide W t₁ x₂ E₂ c := by
  obtain ⟨x, E, hxE, zx₂, -, hE₂W, xE₂⟩ := S.swap.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  obtain ⟨F, h1, h2, h3, ⟨d, hd, hdF⟩, h5⟩ := h
  by_cases hF : ∃ e ∈ F, G.Adj c e
  · exact .inr ⟨F, h1, h2, h3, ⟨d, hd, hdF⟩, hF⟩
  have hone : ∀ e ∈ F, e = c := by
    intro e he
    by_contra hne
    rcases (h1 c h5 e he).cases_head with h | ⟨e', h, -⟩
    · exact hne h.symm
    · exact hF ⟨e', h.2, h.1⟩
  have hE : ∀ e ∈ E₂, G.Adj c e → G.LegSide W t₁ x₂ E₂ c := fun e he hce ↦
    .inr ⟨{v | v ∈ E₂}, IndList.connOn (IndList.left (l₂ := [t₂]) S.pyr.i₂.tail),
      fun v hv ↦ hE₂W v (List.mem_append_left _ hv), fun v hv ↦ by
        have := S.apart₁₂.2.2 t₁ (by simp) v (List.mem_cons_of_mem _ hv)
        exact ⟨this.1.symm, this.2⟩, ⟨e, List.mem_cons_of_mem _ he, .inl he⟩, e, he, hce⟩
  rcases hdF with hdF | ⟨e, he, hde⟩
  · obtain rfl := hone d hdF
    rcases List.mem_cons.1 hd with rfl | hd
    · exact absurd zx₂ (S.hzW _ hc).2
    · obtain ⟨B₁, B₂, hB⟩ := List.append_of_mem hd
      obtain ⟨T, g, hT⟩ := List.exists_snoc (l := x₂ :: B₁) (by simp)
      have i := S.pyr.i₂
      have hE' : x₂ :: E₂ = T ++ g :: d :: B₂ := by rw [hB, ← List.cons_append, hT]; simp
      rw [hE', List.append_assoc] at i
      have h' := (IndList.apart_of_append (l₁ := T) (x := g) (y := d) (l₂ := B₂ ++ [t₂])
        (by simpa using i)).2.2.symm
      have hg : g ∈ x₂ :: E₂ := by rw [hE']; simp
      rcases List.mem_cons.1 hg with rfl | hg
      exacts [.inl h', hE g hg h']
  · obtain rfl := hone e he
    rcases List.mem_cons.1 hd with rfl | hd
    exacts [.inl hde.symm, hE d hd hde.symm]

/-- A vertex next to a leg is adjacent to the triangle vertex or reached from the leg. -/
private theorem LegSide.full {t x c : V} {E : List V} (h : G.LegSide W t x E c) (hc : c ∈ W)
    (hct : ¬ G.Adj c t) (htx : ¬ G.Adj t x) : G.LegReached W t x E c := by
  rcases h with h | ⟨F, h1, h2, h3, h4, u, hu, h⟩
  · refine ⟨{c}, ?_, by simpa using hc, ?_, ⟨x, by simp, .inr ⟨c, rfl, h.symm⟩⟩, rfl⟩
    · rintro u rfl v rfl; exact .refl
    · rintro w rfl; exact ⟨by rintro rfl; exact htx h, fun h ↦ hct h.symm⟩
  · exact LegReached.step ⟨F, h1, h2, h3, h4, hu⟩ h.symm hc hct

private theorem LegReached.ne {t x c : V} {E : List V} (h : G.LegReached W t x E c) :
    c ≠ t ∧ ¬ G.Adj c t := by
  obtain ⟨F, -, -, h3, -, h5⟩ := h
  exact ⟨(h3 c h5).1, fun h ↦ (h3 c h5).2 h.symm⟩

/-- Let a path in `W` start at a vertex as in `LegSide`. All its vertices are as in `LegReached`, or
this holds for those before its first neighbour `a` of `t`, and `a` is as in `LegSide`. -/
private theorem LegSide.along {t x : V} {E : List V} (htx : ¬ G.Adj t x) (L : List V) :
    ∀ c, G.LegSide W t x E c →
    G.IndList (c :: L) → (∀ v ∈ c :: L, v ∈ W) → (∀ v ∈ c :: L, G.LegReached W t x E v) ∨
      ∃ L₁ a L₂, c :: L = L₁ ++ a :: L₂ ∧ G.Adj a t ∧ G.LegSide W t x E a ∧
        ∀ v ∈ L₁, G.LegReached W t x E v := by
  induction L with
  | nil =>
    intro c hc _ hW
    by_cases hct : G.Adj c t
    · exact .inr ⟨[], c, [], rfl, hct, hc, by simp⟩
    · exact .inl fun v hv ↦ List.mem_singleton.1 hv ▸ hc.full (hW c (by simp)) hct htx
  | cons d L ih =>
    intro c hc i hW
    by_cases hct : G.Adj c t
    · exact .inr ⟨[], c, d :: L, rfl, hct, hc, by simp⟩
    have hf := hc.full (hW c (by simp)) hct htx
    rcases ih d (hf.side i.1) i.tail fun v hv ↦ hW v (List.mem_cons_of_mem _ hv) with
      h | ⟨L₁, a, L₂, h1, h2, h3, h4⟩
    · left
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      exacts [hf, h v hv]
    · refine .inr ⟨c :: L₁, a, L₂, by rw [h1]; simp, h2, h3, fun v hv ↦ ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      exacts [hf, h4 v hv]

namespace IsPyramidIn

variable {z t₁ t₂ t₃ x₁ x₂ x₃ : V} {E₁ E₂ E₃ : List V}

private theorem side_disjoint (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (C : G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) {c : V} (hc : c ∈ W)
    (h₂ : G.LegSide W t₁ x₂ E₂ c) (h₃ : G.LegSide W t₁ x₃ E₃ c) : False := by
  by_cases hct : G.Adj c t₁
  · exact S.no_common hG C.h₂ C.h₃ C.hJ hc hct h₂ h₃
  · obtain ⟨F, h1, h2, h3, h4, h5⟩ := h₂.full hc hct (S.apart₁₂.2.2 t₁ (by simp) x₂ (by simp)).2
    obtain ⟨F', h1', h2', h3', h4', h5'⟩ :=
      h₃.full hc hct (S.apart₁₃.2.2 t₁ (by simp) x₃ (by simp)).2
    exact C.hJ ⟨F ∪ F', h1.union_of_mem h1' h5 h5', Set.union_subset h2 h2',
      fun w hw ↦ hw.elim (h3 w) (h3' w), h4.mono Set.subset_union_left,
      h4'.mono Set.subset_union_right⟩

/-- On a path from a vertex reached from the second leg to a vertex reached from the third leg, the
vertex `t₁` has exactly two neighbours, which are consecutive. -/
private theorem exact_arc (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (C : G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) {e e' : V} {X : List V}
    (iX : G.IndList (e :: (X ++ [e']))) (XW : ∀ v ∈ e :: (X ++ [e']), v ∈ W)
    (h₂ : G.LegSide W t₁ x₂ E₂ e) (h₃ : G.LegSide W t₁ x₃ E₃ e') :
    ∃ L a b M, e :: (X ++ [e']) = L ++ a :: b :: M ∧ G.Adj a t₁ ∧ G.Adj b t₁ ∧
      G.LegSide W t₁ x₂ E₂ a ∧ G.LegSide W t₁ x₃ E₃ b ∧ (∀ v ∈ L, G.LegReached W t₁ x₂ E₂ v) ∧
        ∀ v ∈ M, G.LegReached W t₁ x₃ E₃ v := by
  have n₂ := (S.apart₁₂.2.2 t₁ (by simp) x₂ (by simp)).2
  have n₃ := (S.apart₁₃.2.2 t₁ (by simp) x₃ (by simp)).2
  have heW := XW e (by simp)
  have heW' := XW e' (by simp)
  have hrev : (e :: (X ++ [e'])).reverse = e' :: (X.reverse ++ [e]) := by simp
  obtain ⟨L, a, L₂, hL, hat, ha, hLf⟩ := (LegSide.along n₂ _ e h₂ iX XW).resolve_left fun h ↦
    S.side_disjoint hG C heW' (LegSide.of_cases S heW' (h e' (by simp))) h₃
  obtain ⟨M₁, b, M₂, hM, hbt, hb, hMf⟩ := (LegSide.along n₃ _ e' h₃ (hrev ▸ iX.reverse) (fun v hv ↦
    XW v (by rw [← hrev] at hv; exact List.mem_reverse.1 hv))).resolve_left fun h ↦
    S.side_disjoint hG C heW h₂ (LegSide.of_cases S.swap' heW (h e (by simp)))
  have hM' : e :: (X ++ [e']) = M₂.reverse ++ b :: M₁.reverse := by
    have := congrArg List.reverse (hrev.trans hM)
    simpa using this
  have haW : a ∈ W := XW a (by rw [hL]; simp)
  have hbW : b ∈ W := XW b (by rw [hM']; simp)
  have hab : a ≠ b := by rintro rfl; exact S.side_disjoint hG C haW ha hb
  have adj := S.near_adj hG C haW hbW hat hbt ha hb
  have eq := hL.symm.trans hM'
  rcases List.append_eq_append_iff.1 eq with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · cases a' with
    | nil => rw [List.nil_append, List.cons_eq_cons] at h2; exact absurd h2.1 hab
    | cons d a' =>
      rw [List.cons_append, List.cons_eq_cons] at h2
      obtain ⟨rfl, h2⟩ := h2
      cases a' with
      | nil =>
        rw [List.nil_append] at h2
        refine ⟨L, a, b, M₁.reverse, by rw [hL, h2], hat, hbt, ha, hb, hLf, fun v hv ↦
          hMf v (List.mem_reverse.1 hv)⟩
      | cons f a' =>
        rw [hL, h2] at iX
        exact absurd adj ((IndList.apart_of_append (l₁ := L) (x := a) (y := f)
          (l₂ := a' ++ b :: M₁.reverse) (by simpa using iX)).2.1 a (by simp) b (by simp)).2
  · cases c' with
    | nil => rw [List.nil_append, List.cons_eq_cons] at h2; exact absurd h2.1.symm hab
    | cons d c' =>
      rw [List.cons_append, List.cons_eq_cons] at h2
      obtain ⟨rfl, -⟩ := h2
      exact absurd hbt (hLf b (by rw [h1]; simp)).ne.2

/-- There is no pyramid with three clear legs such that, avoiding the closed neighbourhood of `t₁`,
the second and the third leg are joined to `p` or `q`, and avoiding that of `t₂`, so are the first
and the third one. -/
private theorem no_star' (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) {p q : V} (hp : p ∈ W)
    (hq : q ∈ W) (C₁ : G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (C₂ : G.IsClearLeg W (x₂ :: E₂) t₂ (x₁ :: E₁) t₁ (x₃ :: E₃) t₃)
    (C₃ : G.IsClearLeg W (x₃ :: E₃) t₃ (x₁ :: E₁) t₁ (x₂ :: E₂) t₂)
    (r12 : ∃ c, (c = p ∨ c = q) ∧ G.LegSide W t₁ x₂ E₂ c)
    (r13 : ∃ c, (c = p ∨ c = q) ∧ G.LegSide W t₁ x₃ E₃ c)
    (r21 : ∃ c, (c = p ∨ c = q) ∧ G.LegSide W t₂ x₁ E₁ c)
    (r23 : ∃ c, (c = p ∨ c = q) ∧ G.LegSide W t₂ x₃ E₃ c) :
    False := by
  obtain ⟨a, ha, a2⟩ := r12
  obtain ⟨b, hb, b3⟩ := r13
  obtain ⟨c, hc, c1⟩ := r21
  obtain ⟨d, hd, d3⟩ := r23
  have mem : ∀ {c}, c = p ∨ c = q → c ∈ W := by rintro c (rfl | rfl) <;> assumption
  have hab : a ≠ b := by rintro rfl; exact S.side_disjoint hG C₁ (mem ha) a2 b3
  have hcd : c ≠ d := by rintro rfl; exact S.swap.side_disjoint hG C₂ (mem hc) c1 d3
  have d3' : G.LegSide W t₁ x₃ E₃ d := S.rotate.side_transfer hG C₂.h₃ C₂.swap.hJ (mem hd) d3
  have c1' : G.LegSide W t₃ x₁ E₁ c := S.swap.side_transfer hG C₂.h₂ C₂.hJ (mem hc) c1
  have a2' : G.LegSide W t₃ x₂ E₂ a := S.side_transfer hG C₁.h₂ C₁.hJ (mem ha) a2
  have had : a ≠ d := by rintro rfl; exact S.side_disjoint hG C₁ (mem ha) a2 d3'
  have hca : c ≠ a := by rintro rfl; exact S.rotate.rotate.side_disjoint hG C₃ (mem hc) c1' a2'
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    first | exact absurd rfl hca | exact absurd rfl had | exact absurd rfl hcd

end IsPyramidIn

/- Two paths from `p` to `q` forming a hole in `W`; the first inner vertex of the second one is `μ`.
The set `Y` is apart from this hole except perhaps for `μ`. Every vertex of `W` lies in `Y`, on the
hole, or is adjacent to `p` or `q`, and every neighbour of `z` lies in `Y` or is adjacent to `p` or
`q`. -/
structure IsHoleRing (G : SimpleGraph V) (W Y : Set V) (z p q : V) (A : List V) (μ : V)
    (B : List V) :
    Prop where
  hpq : G.Apart [p] [q]
  iA : G.IndList (p :: (A ++ [q]))
  iB : G.IndList (p :: ((μ :: B) ++ [q]))
  AB : G.Apart A (μ :: B)
  hA : A ≠ []
  ringW : ∀ v ∈ p :: q :: (A ++ μ :: B), v ∈ W
  cover : ∀ w ∈ W, w ∈ Y ∨ G.Adj w p ∨ G.Adj w q ∨ w ∈ p :: q :: (A ++ μ :: B)
  nbd : ∀ v, G.Adj z v → v ∈ Y ∨ G.Adj v p ∨ G.Adj v q
  far : ∀ y ∈ Y, G.Apart [y] (p :: q :: (A ++ B))

/-- The vertex `t` is adjacent to the end `e` of a path and to its next vertex, and to no other
vertex of this path. -/
private def NearEnd (G : SimpleGraph V) (t e e' : V) (X : List V) : Prop :=
  G.Adj t e ∧ ¬ G.Adj t e' ∧ ∃ c X', X = c :: X' ∧ G.Adj t c ∧ G.Apart [t] X'

private theorem NearEnd.of_exact {t e e' a b : V} {X L M : List V} (hX : X ≠ [])
    (eq : e :: (X ++ [e']) = L ++ a :: b :: M) (hbt : G.Adj b t) (hL : ∀ v ∈ L, ¬ G.Adj v t)
    (hM : ∀ v ∈ M, v ≠ t ∧ ¬ G.Adj v t) (he : G.Adj t e) : G.NearEnd t e e' X := by
  cases L with
  | cons c L =>
    rw [List.cons_append, List.cons_eq_cons] at eq
    exact absurd he.symm (hL e (by rw [eq.1]; simp))
  | nil =>
    obtain ⟨c, X', rfl⟩ := List.exists_cons_of_ne_nil hX
    rw [List.nil_append, List.cons_eq_cons, List.cons_append, List.cons_eq_cons] at eq
    obtain ⟨-, rfl, rfl⟩ := eq
    refine ⟨he, fun h ↦ (hM e' (by simp)).2 h.symm, c, X', rfl, hbt.symm, fun x hx v hv ↦ ?_⟩
    obtain rfl := List.mem_singleton.1 hx
    have := hM v (List.mem_append_left _ hv)
    exact ⟨this.1.symm, fun h ↦ this.2 h.symm⟩

/-- The inside of a path joining `t` near `p` to `t'` near `q` is not apart from the insides of both
paths of the hole. -/
private theorem IsHoleRing.no_path (hG : G.EvenHoleFree) {Y : Set V} {z p q μ t t' : V}
    {A B M : List V} (K : G.IsHoleRing W Y z p q A μ B) (h₁ : G.NearEnd t p q A)
    (h₂ : G.NearEnd t p q (μ :: B)) (h₁' : G.NearEnd t' q p A.reverse)
    (h₂' : G.NearEnd t' q p (μ :: B).reverse) (tt : G.Apart [t] [t']) (iM : G.IndList (M ++ [t']))
    (lM : G.PathLink [t] (M ++ [t'])) (hM : M ≠ []) (MA : G.Apart M A) (MB : G.Apart M (μ :: B)) :
    False := by
  have key : ∀ X : List V, G.IndList X → G.NearEnd t p q X → G.NearEnd t' q p X.reverse →
      G.IndList (X ++ [t']) ∧ G.PathLink [t] (X ++ [t']) := by
    rintro X iX ⟨-, -, c, X', hX, htc, hX'⟩ ⟨-, -, d, X'', hX₂, htd, hX₂'⟩
    have hX₃ : X = X''.reverse ++ [d] := by have := congrArg List.reverse hX₂; simpa using this
    refine ⟨PathLink.glue ⟨X''.reverse, d, t', [], hX₃, rfl, htd.symm,
      (Apart.reverse_right.2 hX₂').symm,
      by simp⟩ iX trivial, ?_⟩
    rw [hX, List.cons_append]
    exact PathLink.singleton_iff.2 ⟨htc, Apart.append_right.2 ⟨hX', tt⟩⟩
  obtain ⟨i1, l1⟩ := key A (IndList.left (l₂ := [q]) K.iA.tail) h₁ h₁'
  obtain ⟨i2, l2⟩ := key (μ :: B) (IndList.left (l₂ := [q]) K.iB.tail) h₂ h₂'
  exact hG.no_three_arms i1 i2 iM l1 l2 lM (by simp) hM K.AB MA.symm MB.symm

namespace IsPyramidIn

variable {z t₁ t₂ t₃ x₁ x₂ x₃ : V} {E₁ E₂ E₃ : List V}

/-- Let the first leg be clear, and let the two other legs be joined to `p` or `q` avoiding the
closed neighbourhood of `t₁`. The neighbours of `t₁` on the hole are `p` and the two neighbours of
`p` on it, or `q` and the two neighbours of `q` on it. A neighbour of `t₁` on the first path is
joined to the third leg. The hole is apart from the inside of the first leg, and no neighbour of
`t₁` on it is adjacent to `x₁`. -/
private theorem ring_contact (hG : G.EvenHoleFree) {Y : Set V} {p q μ : V} {A B : List V}
    (K : G.IsHoleRing W Y z p q A μ B)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (C : G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (r₂ : ∃ c, (c = p ∨ c = q) ∧ G.LegSide W t₁ x₂ E₂ c)
    (r₃ : ∃ c, (c = p ∨ c = q) ∧ G.LegSide W t₁ x₃ E₃ c) :
    ((G.NearEnd t₁ p q A ∧ G.NearEnd t₁ p q (μ :: B)) ∨
      (G.NearEnd t₁ q p A.reverse ∧ G.NearEnd t₁ q p (μ :: B).reverse)) ∧
    (∃ b ∈ p :: (A ++ [q]), G.Adj b t₁ ∧ G.LegSide W t₁ x₃ E₃ b) ∧
    ∀ c ∈ p :: q :: (A ++ μ :: B), G.Apart [c] E₁ ∧ (G.Adj c t₁ → ¬ G.Adj c x₁) := by
  -- the part played by a path between `p` and `q`
  have arc : ∀ e e' X, G.IndList (e :: (X ++ [e'])) → (∀ v ∈ e :: (X ++ [e']), v ∈ W) → X ≠ [] →
      G.LegSide W t₁ x₂ E₂ e → G.LegSide W t₁ x₃ E₃ e' →
      (∀ v ∈ e :: (X ++ [e']), v ≠ t₁ ∧ G.Apart [v] E₁ ∧ (G.Adj v t₁ → ¬ G.Adj v x₁)) ∧
      (∃ b ∈ e :: (X ++ [e']), G.Adj b t₁ ∧ G.LegSide W t₁ x₃ E₃ b) ∧
      (G.Adj t₁ e → G.NearEnd t₁ e e' X) ∧ (G.Adj t₁ e' → G.NearEnd t₁ e' e X.reverse) := by
    intro e e' X iX hW hX h₂ h₃
    obtain ⟨L, a, b, M, eq, hat, hbt, ha, hb, hL, hM⟩ := S.exact_arc hG C iX hW h₂ h₃
    have haW : a ∈ W := hW a (by rw [eq]; simp)
    have hbW : b ∈ W := hW b (by rw [eq]; simp)
    have f₂ : ∀ v, G.LegReached W t₁ x₂ E₂ v → G.Apart [v] E₁ := by
      rintro v ⟨F, h1, h2, h3, h4, h5⟩
      exact MeetsList.apart (S.untouched hG C.h₂ h1 h2 h3 h4 fun h ↦ C.hJ ⟨F, h1, h2, h3, h4, h⟩) v
        h5
    have f₃ : ∀ v, G.LegReached W t₁ x₃ E₃ v → G.Apart [v] E₁ := by
      rintro v ⟨F, h1, h2, h3, h4, h5⟩
      exact MeetsList.apart (S.swap'.untouched hG C.h₃ h1 h2 h3 h4 fun h ↦
        C.hJ ⟨F, h1, h2, h3, h, h4⟩) v h5
    have na := S.near_apart hG C haW hat ha
    have nb := S.swap'.near_apart hG C.swap hbW hbt hb
    refine ⟨fun v hv ↦ ?_, ⟨b, by rw [eq]; simp, hbt, hb⟩, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [eq] at hv
      simp only [List.mem_append, List.mem_cons] at hv
      rcases hv with hv | rfl | rfl | hv
      · exact ⟨(hL v hv).ne.1, f₂ v (hL v hv), fun h ↦ absurd h (hL v hv).ne.2⟩
      · exact ⟨hat.ne, na.mono (fun _ h ↦ h) (fun _ h ↦ List.mem_cons_of_mem _ h),
          fun _ ↦ (na v (by simp) x₁ (by simp)).2⟩
      · exact ⟨hbt.ne, nb.mono (fun _ h ↦ h) (fun _ h ↦ List.mem_cons_of_mem _ h),
          fun _ ↦ (nb v (by simp) x₁ (by simp)).2⟩
      · exact ⟨(hM v hv).ne.1, f₃ v (hM v hv), fun h ↦ absurd h (hM v hv).ne.2⟩
    · exact .of_exact hX eq hbt (fun v hv ↦ (hL v hv).ne.2) (fun v hv ↦ (hM v hv).ne) h
    · refine NearEnd.of_exact (L := M.reverse) (a := b) (b := a) (M := L.reverse) (by simpa) ?_ hat
        (fun v hv ↦ (hM v (List.mem_reverse.1 hv)).ne.2)
        (fun v hv ↦ (hL v (List.mem_reverse.1 hv)).ne) h
      have := congrArg List.reverse eq
      simpa using this
  have nring : ∀ v ∈ p :: q :: (A ++ μ :: B), v ∈ p :: (A ++ [q]) ∨ v ∈ p :: ((μ :: B) ++ [q]) := by
    intro v hv
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv ⊢; tauto
  have mA : ∀ v ∈ p :: (A ++ [q]), v ∈ p :: q :: (A ++ μ :: B) := by
    intro v hv
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv ⊢; tauto
  have mB : ∀ v ∈ p :: ((μ :: B) ++ [q]), v ∈ p :: q :: (A ++ μ :: B) := by
    intro v hv
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv ⊢; tauto
  have t₁W : t₁ ∈ W := by
    obtain ⟨x, E, h, -, -, hW, -⟩ := S.leg
    exact hW t₁ (by simp)
  -- the vertex `t₁` is next to `p` or `q`
  have fin : (∀ v ∈ p :: (A ++ [q]), v ≠ t₁) → (∀ v ∈ p :: ((μ :: B) ++ [q]), v ≠ t₁) →
      (∃ b ∈ p :: (A ++ [q]), G.Adj b t₁) → G.Adj t₁ p ∨ G.Adj t₁ q := by
    rintro h1 h2 ⟨b, hb, hbt⟩
    rcases K.cover t₁ t₁W with h | h | h | h
    · exact absurd hbt.symm (K.far t₁ h t₁ (by simp) b (by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb ⊢; tauto)).2
    · exact .inl h
    · exact .inr h
    · rcases nring t₁ h with h | h
      exacts [absurd rfl (h1 t₁ h), absurd rfl (h2 t₁ h)]
  obtain ⟨c, hc, h₂⟩ := r₂
  obtain ⟨d, hd, h₃⟩ := r₃
  have hcd : c ≠ d := by
    rintro rfl
    exact S.side_disjoint hG C (K.ringW c (by rcases hc with rfl | rfl <;> simp)) h₂ h₃
  have hrA : (p :: (A ++ [q])).reverse = q :: (A.reverse ++ [p]) := by simp
  have hrB : (p :: ((μ :: B) ++ [q])).reverse = q :: ((μ :: B).reverse ++ [p]) := by simp
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact absurd rfl hcd
  · obtain ⟨a1, a2, a3, a4⟩ := arc c d A K.iA (fun v hv ↦ K.ringW v (mA v hv)) K.hA h₂ h₃
    obtain ⟨b1, -, b3, b4⟩ := arc c d (μ :: B) K.iB (fun v hv ↦ K.ringW v (mB v hv)) (by simp) h₂ h₃
    refine ⟨?_, a2, fun v hv ↦ ?_⟩
    · rcases fin (fun v hv ↦ (a1 v hv).1) (fun v hv ↦ (b1 v hv).1)
        (by obtain ⟨b, hb, h, -⟩ := a2; exact ⟨b, hb, h⟩) with h | h
      exacts [.inl ⟨a3 h, b3 h⟩, .inr ⟨a4 h, b4 h⟩]
    · rcases nring v hv with h | h
      exacts [(a1 v h).2, (b1 v h).2]
  · obtain ⟨a1, a2, a3, a4⟩ := arc c d A.reverse (by rw [← hrA]; exact K.iA.reverse) (fun v hv ↦
      K.ringW v (mA v (by rw [← hrA] at hv; exact List.mem_reverse.1 hv)))
        (by simpa using K.hA) h₂ h₃
    obtain ⟨b1, -, b3, b4⟩ :=
      arc c d (μ :: B).reverse (by rw [← hrB]; exact K.iB.reverse) (fun v hv ↦
      K.ringW v (mB v (by rw [← hrB] at hv; exact List.mem_reverse.1 hv))) (by simp) h₂ h₃
    rw [← hrA] at a1 a2
    rw [← hrB] at b1
    refine ⟨?_, ?_, fun v hv ↦ ?_⟩
    · rcases fin (fun v hv ↦ (a1 v (List.mem_reverse.2 hv)).1)
        (fun v hv ↦ (b1 v (List.mem_reverse.2 hv)).1)
        (by obtain ⟨b, hb, h, -⟩ := a2; exact ⟨b, List.mem_reverse.1 hb, h⟩) with h | h
      · refine .inl ⟨?_, ?_⟩
        · simpa using a4 h
        · simpa using b4 h
      · exact .inr ⟨a3 h, b3 h⟩
    · obtain ⟨b, hb, h, h'⟩ := a2; exact ⟨b, List.mem_reverse.1 hb, h, h'⟩
    · rcases nring v hv with h | h
      exacts [(a1 v (List.mem_reverse.2 h)).2, (b1 v (List.mem_reverse.2 h)).2]
  · exact absurd rfl hcd

private theorem _root_.SimpleGraph.NearEnd.adj_of {t j e e' b : V} {X : List V}
    (h : G.NearEnd t e e' X) (h' : G.NearEnd j e e' X) (hb : b ∈ e :: (X ++ [e']))
    (hbt : G.Adj b t) : G.Adj b j := by
  obtain ⟨-, h2, c, X', rfl, -, h5⟩ := h
  obtain ⟨h1', -, c', X'', hX, h4', -⟩ := h'
  rw [List.cons_eq_cons] at hX
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | (rfl | hb) | rfl
  · exact h1'.symm
  · exact hX.1 ▸ h4'.symm
  · exact absurd hbt.symm (h5 t (by simp) b hb).2
  · exact absurd hbt.symm h2

private theorem _root_.SimpleGraph.LegReaches.side
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) {p q : V} (hp : p ∈ W)
    (hq : q ∈ W) (h : G.LegReaches W t₁ x₂ E₂ p q) :
    ∃ c, (c = p ∨ c = q) ∧ G.LegSide W t₁ x₂ E₂ c := by
  obtain ⟨c, hc, ⟨-, h⟩ | ⟨-, h⟩⟩ := h.cases hp hq (S.apart₁₂.2.2 t₁ (by simp) x₂ (by simp)).2
  · exact ⟨c, hc, h⟩
  · exact ⟨c, hc, LegSide.of_cases S (by rcases hc with rfl | rfl <;> assumption) h⟩

private theorem clear_of_source (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (h : G.LegArrow W (x₁ :: E₁ ++ [t₁]) (x₂ :: E₂ ++ [t₂]) (x₃ :: E₃ ++ [t₃]) ∨
      G.LegArrow W (x₁ :: E₁ ++ [t₁]) (x₃ :: E₃ ++ [t₃]) (x₂ :: E₂ ++ [t₂])) :
    G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃ := by
  have n₂ := fun h' ↦ S.no_two_sources hG h h'
  have n₃ := fun h' ↦ S.swap'.no_two_sources hG h.symm h'
  exact ⟨fun h ↦ n₂ (.inl h), fun h ↦ n₃ (.inl h), S.not_joined hG n₂ n₃⟩

/-- A path through a neighbour `x₁` of `z` whose two parts are apart from the hole is apart from the
insides of the two paths of the hole, if `p`, `q` and `μ` are not adjacent to `x₁`. -/
private theorem _root_.SimpleGraph.IsHoleRing.path_apart {Y : Set V} {p q μ : V} {A B : List V}
    (K : G.IsHoleRing W Y z p q A μ B) (hzW : ∀ w ∈ W, w ≠ z ∧ ¬ G.Adj z w) (zx₁ : G.Adj z x₁)
    (hp : ¬ G.Adj p x₁) (hq : ¬ G.Adj q x₁) (hμ : ¬ G.Adj μ x₁) {M N : List V}
    (hM : ∀ c ∈ p :: q :: (A ++ μ :: B), G.Apart [c] M)
    (hN : ∀ c ∈ p :: q :: (A ++ μ :: B), G.Apart [c] N) {X : List V}
    (hX : ∀ v ∈ X, v ∈ A ++ μ :: B) :
    G.Apart (M.reverse ++ [x₁] ++ N) X := by
  have hY : x₁ ∈ Y := by
    rcases K.nbd x₁ zx₁ with h | h | h
    exacts [h, absurd h.symm hp, absurd h.symm hq]
  have m : ∀ v ∈ X, v ∈ p :: q :: (A ++ μ :: B) := fun v hv ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hX v hv))
  refine Apart.append_left.2 ⟨Apart.append_left.2 ⟨Apart.reverse_left.2 ?_, fun c hc v hv ↦ ?_⟩, ?_⟩
  · exact Apart.symm fun v hv ↦ hM v (m v hv) v (by simp)
  · obtain rfl := List.mem_singleton.1 hc
    by_cases h : v = μ
    · subst h
      refine ⟨?_, fun h ↦ hμ h.symm⟩
      rintro rfl
      exact (hzW _ (K.ringW c (by simp))).2 zx₁
    · have hv' := hX v hv
      refine K.far c hY c (by simp) v ?_
      rcases List.mem_append.1 hv' with h' | h'
      · simp [h']
      · rcases List.mem_cons.1 h' with h' | h'
        exacts [absurd h' h, by simp [h']]
  · exact Apart.symm fun v hv ↦ hN v (m v hv) v (by simp)

private theorem _root_.SimpleGraph.NearEnd.first_adj {t p q μ : V} {B : List V}
    (h : G.NearEnd t p q (μ :: B)) : G.Adj μ t := by
  obtain ⟨-, -, c, X', h, h', -⟩ := h
  rw [List.cons_eq_cons] at h
  exact h.1 ▸ h'.symm

/-- The two triangle vertices given by an arrow are not at different ends of the hole. -/
private theorem no_ends (hG : G.EvenHoleFree) {Y : Set V} {p q μ j : V} {A B J' : List V}
    (K : G.IsHoleRing W Y z p q A μ B) (hzW : ∀ w ∈ W, w ≠ z ∧ ¬ G.Adj z w) (zx₁ : G.Adj z x₁)
    (iE : G.IndList (x₁ :: (E₁ ++ [t₁]))) (iJ : G.IndList (x₁ :: (J' ++ [j])))
    (aQ : G.Apart (J' ++ [j]) (E₁ ++ [t₁]))
    (hr : ∀ c ∈ p :: q :: (A ++ μ :: B), G.Apart [c] E₁ ∧ (G.Adj c t₁ → ¬ G.Adj c x₁))
    (hr' : ∀ c ∈ p :: q :: (A ++ μ :: B), G.Apart [c] J' ∧ (G.Adj c j → ¬ G.Adj c x₁))
    (nA : G.NearEnd t₁ p q A) (nB : G.NearEnd t₁ p q (μ :: B)) (nA' : G.NearEnd j q p A.reverse)
    (nB' : G.NearEnd j q p (μ :: B).reverse) : False := by
  have tj : G.Apart [t₁] [j] := (aQ.mono (l := [j]) (by simp) (l₃ := [t₁]) (by simp)).symm
  have iP : G.IndList (t₁ :: ((E₁.reverse ++ [x₁] ++ J') ++ [j])) := by
    have l1 : G.PathLink (E₁ ++ [t₁]).reverse [x₁] := by
      simpa using (PathLink.of_append (A := [x₁]) iE (by simp) (by simp)).reverse
    have := (l1.append_right (Apart.reverse_left.2 aQ.symm)).glue
      (IndList.reverse iE.tail) (show G.IndList ([x₁] ++ (J' ++ [j])) from iJ)
    simpa using this
  have key : ∀ X : List V, (∀ v ∈ X, v ∈ A ++ μ :: B) → G.Apart (E₁.reverse ++ [x₁] ++ J') X :=
    fun X hX ↦ K.path_apart hzW zx₁ ((hr p (by simp)).2 nA.1.symm) ((hr' q (by simp)).2 nA'.1.symm)
      ((hr μ (by simp)).2 nB.first_adj) (fun c hc ↦ (hr c hc).1) (fun c hc ↦ (hr' c hc).1) hX
  exact K.no_path hG nA nB nA' nB' tj iP.tail
    (PathLink.of_append (A := [t₁]) iP (by simp) (by simp))
    (by simp) (key A fun v hv ↦ List.mem_append_left _ hv)
    (key _ fun v hv ↦ List.mem_append_right _ hv)

/-- **No pyramid reaches a hole.** If `p` and `q` lie on a hole as in `IsHoleRing` and the legs of
every pyramid with apex `z` whose legs start in `X` reach `p` or `q` avoiding the closed
neighbourhood of the triangle vertex of a clear leg, then no such pyramid has an arrow from the
first to the second leg. -/
private theorem no_source_ring (hG : G.EvenHoleFree) {X Y : Set V} {p q μ : V} {A B : List V}
    (K : G.IsHoleRing W Y z p q A μ B) (hR : ∀ {x₁ x₂ x₃ t₁ t₂ t₃ : V} {E₁ E₂ E₃ : List V},
      G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃ → x₁ ∈ X → x₂ ∈ X → x₃ ∈ X →
        G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃ → G.LegReaches W t₁ x₂ E₂ p q)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) (h₁ : x₁ ∈ X) (h₂ : x₂ ∈ X)
    (h₃ : x₃ ∈ X) (h : G.LegArrow W (x₁ :: E₁ ++ [t₁]) (x₂ :: E₂ ++ [t₂]) (x₃ :: E₃ ++ [t₃])) :
    False := by
  have hp : p ∈ W := K.ringW p (by simp)
  have hq : q ∈ W := K.ringW q (by simp)
  have C := S.clear_of_source hG (.inl h)
  obtain ⟨n, ⟨b, hb, hbt, hb₃⟩, hr⟩ := S.ring_contact hG K C ((hR S h₁ h₂ h₃ C).side S hp hq)
    ((hR S.swap' h₁ h₃ h₂ C.swap).side S.swap' hp hq)
  obtain ⟨x, Q, J', j, A₁, u, w, B₁, he, ar⟩ := h
  rw [List.cons_append, List.cons_eq_cons] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨-, -, hu, -⟩ := ar.mem_u
  obtain ⟨A₀, u₀, w₀, B₀, S', h'⟩ := S.of_arrow hG ar
  have S' : G.IsPyramidIn W z (x₁ :: J') j (x₂ :: A₀) u₀ (x₃ :: (E₃ ++ [t₃] ++ B₀)) w₀ := by
    simpa using S'
  have C' := S'.clear_of_source hG (.inr (by simpa using h'))
  obtain ⟨n', -, hr'⟩ := S'.ring_contact hG K C' ((hR S' h₁ h₂ h₃ C').side S' hp hq)
    ((hR S'.swap' h₁ h₃ h₂ C'.swap).side S'.swap' hp hq)
  obtain ⟨x, E, hxE, zx₁, -⟩ := S.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  have hbW : b ∈ W := K.ringW b (by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb ⊢; tauto)
  -- the vertices `t₁` and `j` are not at the same end
  have same : G.Adj b j → False := by
    intro hbj
    refine S.side_disjoint hG C hbW (.inr ⟨{v | v ∈ J' ++ [j]}, IndList.connOn ar.iJ.tail, ar.sub,
      fun v hv ↦ ?_, ⟨u, List.mem_cons_of_mem _ hu, .inr ⟨j, by simp, ar.ju.symm⟩⟩, j, by simp,
      hbj⟩) hb₃
    have := ar.aQ v hv t₁ (by simp)
    exact ⟨this.1, fun h ↦ this.2 h.symm⟩
  rcases n with ⟨nA, nB⟩ | ⟨nA, nB⟩ <;> rcases n' with ⟨nA', nB'⟩ | ⟨nA', nB'⟩
  · exact same (nA.adj_of nA' hb hbt)
  · exact no_ends hG K S.hzW zx₁ S.pyr.i₁ ar.iJ ar.aQ hr hr' nA nB nA' nB'
  · exact no_ends hG K S.hzW zx₁ ar.iJ S.pyr.i₁ ar.aQ.symm hr' hr nA' nB' nA nB
  · refine same (nA.adj_of nA' ?_ hbt)
    simp only [List.mem_cons, List.mem_append, List.mem_reverse, List.not_mem_nil, or_false] at hb ⊢
    tauto

/- **No pyramid reaches a hole.** If `p` and `q` lie on a hole as in `IsHoleRing` and the legs of
every pyramid with apex `z` whose legs start in `X` reach `p` or `q` avoiding the closed
neighbourhood of the triangle vertex of a clear leg, then there is no such pyramid. -/
theorem false_of_ring (hG : G.EvenHoleFree) {X Y : Set V} {p q μ : V} {A B : List V}
    (K : G.IsHoleRing W Y z p q A μ B) (hR : ∀ {x₁ x₂ x₃ t₁ t₂ t₃ : V} {E₁ E₂ E₃ : List V},
      G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃ → x₁ ∈ X → x₂ ∈ X → x₃ ∈ X →
        G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃ → G.LegReaches W t₁ x₂ E₂ p q)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) (h₁ : x₁ ∈ X) (h₂ : x₂ ∈ X)
    (h₃ : x₃ ∈ X) : False := by
  have hp : p ∈ W := K.ringW p (by simp)
  have hq : q ∈ W := K.ringW q (by simp)
  have n₁ : ¬ (G.LegArrow W (x₁ :: E₁ ++ [t₁]) (x₂ :: E₂ ++ [t₂]) (x₃ :: E₃ ++ [t₃]) ∨
      G.LegArrow W (x₁ :: E₁ ++ [t₁]) (x₃ :: E₃ ++ [t₃]) (x₂ :: E₂ ++ [t₂])) := by
    rintro (h | h)
    exacts [S.no_source_ring hG K hR h₁ h₂ h₃ h, S.swap'.no_source_ring hG K hR h₁ h₃ h₂ h]
  have n₂ : ¬ (G.LegArrow W (x₂ :: E₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁]) (x₃ :: E₃ ++ [t₃]) ∨
      G.LegArrow W (x₂ :: E₂ ++ [t₂]) (x₃ :: E₃ ++ [t₃]) (x₁ :: E₁ ++ [t₁])) := by
    rintro (h | h)
    exacts [S.swap.no_source_ring hG K hR h₂ h₁ h₃ h, S.rotate.no_source_ring hG K hR h₂ h₃ h₁ h]
  have n₃ : ¬ (G.LegArrow W (x₃ :: E₃ ++ [t₃]) (x₁ :: E₁ ++ [t₁]) (x₂ :: E₂ ++ [t₂]) ∨
      G.LegArrow W (x₃ :: E₃ ++ [t₃]) (x₂ :: E₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁])) := by
    rintro (h | h)
    exacts [S.rotate.rotate.no_source_ring hG K hR h₃ h₁ h₂ h,
      S.rotate.swap.no_source_ring hG K hR h₃ h₂ h₁ h]
  have C₁ : G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃ :=
    ⟨fun h ↦ n₂ (.inl h), fun h ↦ n₃ (.inl h), S.not_joined hG n₂ n₃⟩
  have C₂ : G.IsClearLeg W (x₂ :: E₂) t₂ (x₁ :: E₁) t₁ (x₃ :: E₃) t₃ :=
    ⟨fun h ↦ n₁ (.inl h), fun h ↦ n₃ (.inr h), S.swap.not_joined hG n₁ fun h ↦ n₃ h.symm⟩
  have C₃ : G.IsClearLeg W (x₃ :: E₃) t₃ (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ :=
    ⟨fun h ↦ n₁ (.inr h), fun h ↦ n₂ (.inr h), S.rotate.rotate.not_joined hG (fun h ↦ n₁ h.symm)
      fun h ↦ n₂ h.symm⟩
  exact S.no_star' hG hp hq C₁ C₂ C₃ ((hR S h₁ h₂ h₃ C₁).side S hp hq)
    ((hR S.swap' h₁ h₃ h₂ C₁.swap).side S.swap' hp hq) ((hR S.swap h₂ h₁ h₃ C₂).side S.swap hp hq)
    ((hR S.rotate h₂ h₃ h₁ C₂.swap).side S.rotate hp hq)

end IsPyramidIn

end SimpleGraph
