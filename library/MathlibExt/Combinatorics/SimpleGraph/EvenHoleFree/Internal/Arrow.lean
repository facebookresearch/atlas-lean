/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Contact

/-!
# Leaves of a pyramid joined to other legs

Let the vertices of a pyramid with apex `z`, except `z` and the first vertices of its legs, lie in a
set `W` apart from `z` (`IsPyramidIn`). An *arrow* is a path in `W` from the first vertex of a leg
to an edge of another leg (`IsLegArrow`). In an even-hole-free graph, there are no arrows from two
legs to the third one (`no_two_into`), in both directions between two legs (`no_cycle`), or from the
first leg to the second one and from the second one to the third one (`no_chain`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/- The path `J' ++ [j]` in `W` leaves the first vertex `x` of a leg `x :: Q`, apart from the rest of
that leg and from the leg `P₃`, and touches the leg `P₂` only at its last vertex, exactly in an edge
`u w` with `u` different from the first vertex of `P₂`. -/
structure IsLegArrow (G : SimpleGraph V) (W : Set V) (x : V) (Q P₂ P₃ J' : List V) (j : V)
    (A : List V) (u w : V) (B : List V) : Prop where
  iJ : G.IndList (x :: (J' ++ [j]))
  sub : ∀ v ∈ J' ++ [j], v ∈ W
  aQ : G.Apart (J' ++ [j]) Q
  a₃ : G.Apart (J' ++ [j]) P₃
  a₂ : G.Apart J' P₂
  eq : P₂ = A ++ u :: w :: B
  ju : G.Adj j u
  jw : G.Adj j w
  jA : G.Apart [j] A
  jB : G.Apart [j] B
  hA : A ≠ []

/- There is an arrow, apart from the leg `P₃`, from the first vertex of the leg `P₁` to an edge of
the leg `P₂`. -/
def LegArrow (G : SimpleGraph V) (W : Set V) (P₁ P₂ P₃ : List V) : Prop :=
  ∃ x Q J' j A u w B, P₁ = x :: Q ∧ G.IsLegArrow W x Q P₂ P₃ J' j A u w B

/- The part `U` of a leg `D ++ E` from its first vertex to the first neighbour of the first vertex
`j` of a path `j :: K` which touches `D` only in `j`. -/
theorem exists_upper_part {z : V} {D E K : List V} {j : V} (iP : G.IndList (D ++ E))
    (zP : G.PathLink [z] (D ++ E)) (hj : ∃ v ∈ D, G.Adj j v) (hjD : j ∉ D) (hK : G.Apart K D) :
    ∃ U, U ≠ [] ∧ G.IndList U ∧ G.PathLink [z] U ∧ (∀ v ∈ U, v ∈ D) ∧ G.PathLink U (j :: K) ∧
      (∀ x D', D = x :: D' → ∃ U', U = x :: U') := by
  obtain ⟨A, c, A₂, hA, hc, hA'⟩ := List.exists_first hj
  have hE : D ++ E = (A ++ [c]) ++ (A₂ ++ E) := by rw [hA]; simp
  have sub : ∀ v ∈ A ++ [c], v ∈ D := by
    intro v hv
    rw [hA]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto
  refine ⟨A ++ [c], by simp, (hE ▸ iP).left, ((hE ▸ zP).left_part (by simp)).1, sub,
    ⟨A, c, j, K, rfl, rfl, hc.symm, ?_, ?_⟩, ?_⟩
  · rw [Apart.cons_right]
    refine ⟨fun a ha b hb ↦ ?_, (hK.mono (fun _ h ↦ h) fun a ha ↦ sub a (by simp [ha])).symm⟩
    obtain rfl := List.mem_singleton.1 hb
    exact ⟨by rintro rfl; exact hjD (sub a (by simp [ha])), fun h ↦ hA' a ha h.symm⟩
  · exact (hK.mono (fun _ h ↦ h) (fun a ha ↦ sub a (by simp_all))).symm
  · rintro x D' rfl
    cases A with
    | nil => rw [List.nil_append, List.cons_eq_cons] at hA; exact ⟨[], by simp [hA.1]⟩
    | cons a A => rw [List.cons_append, List.cons_eq_cons] at hA; exact ⟨A ++ [c], by simp [hA.1]⟩

/- No pyramid with apex `z` whose legs start in `X`, and whose other vertices lie in `W`, has a leg
with a single vertex, the two other legs having at least three vertices. -/
def NoShortLeg (G : SimpleGraph V) (W : Set V) (z : V) (X : Set V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ y' ∈ X, ∀ (t t' : V) (M M' : List V),
    G.IsPyramid z (y :: (M ++ [t])) (y' :: (M' ++ [t'])) [x] → M ≠ [] → M' ≠ [] →
      (∀ v ∈ M ++ [t], v ∈ W) → (∀ v ∈ M' ++ [t'], v ∈ W) → False

private theorem NoShortLeg.mono {W : Set V} {z : V} {X X' : Set V} (h : G.NoShortLeg W z X)
    (hX : X' ⊆ X) :
    G.NoShortLeg W z X' := fun x hx y hy y' hy' ↦ h x (hX hx) y (hX hy) y' (hX hy')

/- A pyramid with apex `z` and legs `D₁ ++ [t₁]`, `D₂ ++ [t₂]`, `D₃ ++ [t₃]` of at least two
vertices. Its vertices not adjacent to `z` lie in a set `W` apart from `z`, and `NoShortLeg` holds
for the vertices of `D₁`, `D₂` and `D₃`. -/
structure IsPyramidIn (G : SimpleGraph V) (W : Set V) (z : V) (D₁ : List V) (t₁ : V) (D₂ : List V)
    (t₂ : V) (D₃ : List V) (t₃ : V) : Prop where
  pyr : G.IsPyramid z (D₁ ++ [t₁]) (D₂ ++ [t₂]) (D₃ ++ [t₃])
  ne₁ : D₁ ≠ []
  ne₂ : D₂ ≠ []
  ne₃ : D₃ ≠ []
  hzW : ∀ w ∈ W, w ≠ z ∧ ¬ G.Adj z w
  mem : ∀ v, v ∈ D₁ ++ [t₁] ∨ v ∈ D₂ ++ [t₂] ∨ v ∈ D₃ ++ [t₃] → v ∈ W ∨ G.Adj z v
  short : G.NoShortLeg W z {x | x ∈ D₁ ∨ x ∈ D₂ ∨ x ∈ D₃}

namespace IsPyramidIn

variable {W : Set V} {z t₁ t₂ t₃ : V} {D₁ D₂ D₃ : List V}

theorem swap (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃) : G.IsPyramidIn W z D₂ t₂ D₁ t₁ D₃ t₃ :=
  ⟨S.pyr.swap, S.ne₂, S.ne₁, S.ne₃, S.hzW, fun v h ↦ S.mem v (by tauto),
    S.short.mono fun x hx ↦ by simp only [Set.mem_ofPred_eq] at hx ⊢; tauto⟩

theorem rotate (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃) : G.IsPyramidIn W z D₂ t₂ D₃ t₃ D₁ t₁ :=
  ⟨S.pyr.rotate, S.ne₂, S.ne₃, S.ne₁, S.hzW, fun v h ↦ S.mem v (by tauto),
    S.short.mono fun x hx ↦ by simp only [Set.mem_ofPred_eq] at hx ⊢; tauto⟩

/- The first leg starts with a neighbour of the apex; its other vertices lie in `W`. -/
theorem leg (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃) : ∃ x E, D₁ = x :: E ∧ G.Adj z x ∧
    G.Apart [z] (E ++ [t₁]) ∧ (∀ v ∈ E ++ [t₁], v ∈ W) ∧ G.PathLink [x] (E ++ [t₁]) := by
  obtain ⟨x, E, hE⟩ := List.exists_cons_of_ne_nil S.ne₁
  have h1 := S.pyr.z₁
  have h2 := S.pyr.i₁
  rw [hE, List.cons_append] at h1 h2
  obtain ⟨h3, h4⟩ := PathLink.singleton_iff.1 h1
  refine ⟨x, E, hE, h3, h4, fun v hv ↦ ?_, PathLink.of_append (A := [x]) h2 (by simp) (by simp)⟩
  exact (S.mem v (.inl (by rw [hE]; exact List.mem_cons_of_mem _ hv))).resolve_right
    (h4 z (by simp) v hv).2

/- Two legs are apart except for the edge between their triangle vertices. -/
theorem apart₁₂ (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃) : G.Apart D₁ (D₂ ++ [t₂]) ∧
    G.Adj t₁ t₂ ∧ G.Apart [t₁] D₂ := by
  obtain ⟨h1, h2⟩ := S.pyr.l₁₂.right_part (by simp)
  rw [List.reverse_append] at h1
  have := PathLink.singleton_iff.1 h1
  exact ⟨Apart.reverse_right.1 h2, this.1, Apart.reverse_right.1 this.2⟩

theorem apart₁₃ (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃) : G.Apart D₁ (D₃ ++ [t₃]) ∧
    G.Adj t₁ t₃ ∧ G.Apart [t₁] D₃ := by
  obtain ⟨h1, h2, h3⟩ := S.rotate.rotate.apart₁₂
  refine ⟨?_, h2.symm, (Apart.append_right.1 h1).2.symm⟩
  rw [Apart.append_right]
  exact ⟨(Apart.append_right.1 h1).1.symm, h3.symm⟩

/- A path `J` in `W` from `D₁` to `D₂`, touching `D₁` only at its first vertex and `D₂` only at its
last vertex, and apart from the third leg `P₃`. -/
structure _root_.SimpleGraph.IsLegBridge (G : SimpleGraph V) (W : Set V) (D₁ D₂ P₃ J : List V) :
    Prop where
  iJ : G.IndList J
  sub : ∀ v ∈ J, v ∈ W
  first : ∃ j K, J = j :: K ∧ (∃ v ∈ D₁, G.Adj j v) ∧ G.Apart K D₁
  last : ∃ J' j, J = J' ++ [j] ∧ (∃ v ∈ D₂, G.Adj j v) ∧ G.Apart J' D₂
  n₁ : ∀ v ∈ J, v ∉ D₁
  n₂ : ∀ v ∈ J, v ∉ D₂
  a₃ : G.Apart J P₃

theorem _root_.SimpleGraph.IsLegBridge.reverse {P₃ J : List V} (B : G.IsLegBridge W D₁ D₂ P₃ J) :
    G.IsLegBridge W D₂ D₁ P₃ J.reverse where
  iJ := B.iJ.reverse
  sub := by simpa using B.sub
  first := by
    obtain ⟨J', j, rfl, h1, h2⟩ := B.last
    exact ⟨j, J'.reverse, by simp, h1, by simpa using h2⟩
  last := by
    obtain ⟨j, K, rfl, h1, h2⟩ := B.first
    exact ⟨K.reverse, j, by simp, h1, by simpa using h2⟩
  n₁ := by simpa using B.n₂
  n₂ := by simpa using B.n₁
  a₃ := by simpa using B.a₃

/- Only the last vertex of a bridge touches the second leg, and it does so exactly in the first
vertex of this leg or exactly in an edge not containing it. -/
theorem side (hG : G.EvenHoleFree) (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃) {J : List V}
    (B : G.IsLegBridge W D₁ D₂ (D₃ ++ [t₃]) J) : ∃ J' j, J = J' ++ [j] ∧ G.Apart J' (D₂ ++ [t₂]) ∧
      ((∃ x Q, D₂ ++ [t₂] = x :: Q ∧ G.Adj j x ∧ G.Apart [j] Q) ∨
        ∃ A u w B, D₂ ++ [t₂] = A ++ u :: w :: B ∧ G.Adj j u ∧ G.Adj j w ∧ G.Apart [j] A ∧
          G.Apart [j] B ∧ A ≠ []) := by
  obtain ⟨j₁, K, hJ₁, h₁, hK⟩ := B.first
  obtain ⟨U, hU0, iU, zU, hUD, UJ, hUx⟩ := exists_upper_part S.pyr.i₁ S.pyr.z₁ h₁
    (B.n₁ j₁ (by rw [hJ₁]; simp)) hK
  rw [← hJ₁] at UJ
  have zJ : G.Apart [z] J := by
    intro c hc w hw
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨(S.hzW w (B.sub w hw)).1.symm, (S.hzW w (B.sub w hw)).2⟩
  have UP₂ : G.Apart U (D₂ ++ [t₂]) := S.apart₁₂.1.mono hUD (fun _ h ↦ h)
  have UP₃ : G.Apart U (D₃ ++ [t₃]) := S.apart₁₃.1.mono hUD (fun _ h ↦ h)
  have l₂₃ : G.PathLink (D₂ ++ [t₂]) (D₃ ++ [t₃]).reverse := S.pyr.l₂₃
  obtain ⟨x₁, E₁, hE₁, zx₁, -⟩ := S.leg
  obtain ⟨U', rfl⟩ := hUx x₁ E₁ hE₁
  obtain ⟨x₂, E₂, hE₂, zx₂, -, hE₂W, -⟩ := S.swap.leg
  obtain ⟨J', j, rfl, ⟨v, hv, hjv⟩, hJ'⟩ := B.last
  -- the general ear
  have ear : ∀ L c M, J' ++ [j] = L ++ c :: M → G.Apart L (D₂ ++ [t₂]) →
      (∃ v ∈ D₂ ++ [t₂], G.Adj c v) → c ∉ D₂ ++ [t₂] →
      (∃ x Q, D₂ ++ [t₂] = x :: Q ∧ G.Adj c x ∧ G.Apart [c] Q) ∨
      ∃ A u w B, D₂ ++ [t₂] = A ++ u :: w :: B ∧ G.Adj c u ∧ G.Adj c w ∧ G.Apart [c] A ∧
        G.Apart [c] B ∧ G.IsPyramid z ((x₁ :: U') ++ L ++ [c]) (A ++ [u])
          (D₃ ++ [t₃] ++ (w :: B).reverse) := by
    intro L c M hL aL hc hcP
    have e : J' ++ [j] = (L ++ [c]) ++ M := by rw [hL]; simp
    have mL : ∀ v ∈ L ++ [c], v ∈ J' ++ [j] := fun v hv ↦ by rw [e]; exact List.mem_append_left _ hv
    have UL : G.PathLink (x₁ :: U') (L ++ [c]) := ((e ▸ UJ).left_part (by simp)).1
    have := hG.ear (P₂ := D₂ ++ [t₂]) (P₃ := D₃ ++ [t₃]) (R' := (x₁ :: U') ++ L)
      (j := c) S.pyr.i₂ S.pyr.i₃
      S.pyr.z₂ S.pyr.z₃ l₂₃ (by
        rw [List.append_assoc]; exact UL.glue iU (e ▸ B.iJ).left)
      (by rw [List.append_assoc]; exact zU.append_right (zJ.mono (fun _ h ↦ h) mL)) (by simp)
      (by rw [Apart.append_left]; exact ⟨UP₂, aL⟩)
      (by
        rw [List.append_assoc, Apart.append_left]
        exact ⟨UP₃, B.a₃.mono mL (fun _ h ↦ h)⟩) hc hcP
    exact this
  have tJ : ∀ c ∈ J' ++ [j], c ≠ t₂ := by
    rintro c hc rfl
    have h1 := (S.rotate.apart₁₂).2.1
    exact (B.a₃ c hc t₃ (by simp)).2 h1
  have cP : ∀ c ∈ J' ++ [j], c ∉ D₂ ++ [t₂] := by
    intro c hc h
    rcases List.mem_append.1 h with h | h
    · exact B.n₂ c hc h
    · exact tJ c hc (List.mem_singleton.1 h)
  have aJ' : G.Apart J' (D₂ ++ [t₂]) := by
    rw [Apart.append_right]
    refine ⟨hJ', ?_⟩
    by_contra hc
    have : ∃ c ∈ J', G.Adj c t₂ := by
      by_contra! hc'
      refine hc fun c hcm y hy ↦ ?_
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨tJ c (by simp [hcm]), hc' c hcm⟩
    obtain ⟨L, c, M, rfl, hct, hL⟩ := List.exists_first this
    have hL' : G.Apart L (D₂ ++ [t₂]) := by
      rw [Apart.append_right]
      refine ⟨hJ'.mono (by simp +contextual) (fun _ h ↦ h), fun d hd y hy ↦ ?_⟩
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨tJ d (by simp [hd]), hL d hd⟩
    have hcD : G.Apart [c] D₂ := hJ'.mono (by simp) (fun _ h ↦ h)
    rcases ear L c (M ++ [j]) (by simp) hL' ⟨t₂, by simp, hct⟩ (cP c (by simp)) with
      ⟨x, Q, h1, h2, h3⟩ | ⟨A, u, w, B', h1, h2, h3, h4, h5, -⟩
    · rw [hE₂, List.cons_append, List.cons_eq_cons] at h1
      exact (hcD c (by simp) x (by rw [hE₂, h1.1]; simp)).2 h2
    · refine (hcD c (by simp) u ?_).2 h2
      obtain ⟨T, e, hT⟩ := List.exists_snoc (l := w :: B') (by simp)
      have : D₂ ++ [t₂] = (A ++ [u] ++ T) ++ [e] := by
        rw [List.append_assoc (A ++ [u]), ← hT]; simpa using h1
      rw [(List.append_inj' this rfl).1]; simp
  refine ⟨J', j, rfl, aJ', ?_⟩
  rcases ear J' j [] (by simp) aJ' ⟨v, by simp [hv], hjv⟩ (cP j (by simp)) with
    h | ⟨A, u, w, B', h1, h2, h3, h4, h5, h6⟩
  · exact .inl h
  · refine .inr ⟨A, u, w, B', h1, h2, h3, h4, h5, ?_⟩
    rintro rfl
    rw [hE₂, List.nil_append, List.cons_append, List.cons_eq_cons] at h1
    obtain ⟨rfl, h1⟩ := h1
    have hx₁x₂ : G.Apart [x₁] [x₂] := S.apart₁₂.1.mono (by simp [hE₁]) (by simp [hE₂])
    have zj : G.Apart [z] [j] := zJ.mono (fun _ h ↦ h) (by simp)
    have hx₂D : G.Apart (D₃ ++ [t₃]) [x₂] :=
      S.rotate.apart₁₂.1.symm.mono (fun _ h ↦ h) (by simp [hE₂])
    -- the inside of the first leg
    have hne : U' ++ J' ≠ [] := by
      intro h0
      rw [List.append_eq_nil_iff] at h0
      obtain ⟨rfl, rfl⟩ := h0
      exact hG.not_adj_two zx₁ zx₂ hx₁x₂ zj (PathLink.singleton_iff.1 UJ).1.symm h2
    obtain ⟨x₃, E₃, hE₃, -, -, hE₃W, -⟩ := S.rotate.rotate.leg
    refine S.short x₂ (.inr (.inl (by simp [hE₂]))) x₁ (.inl (by simp [hE₁])) x₃
      (.inr (.inr (by simp [hE₃]))) j w (U' ++ J') ((E₃ ++ [t₃]) ++ B'.reverse) (by
        simpa [hE₃] using h6.swap.rotate) hne (by simp) ?_ ?_
    · intro v hv
      rw [List.append_assoc] at hv
      rcases List.mem_append.1 hv with hc | hc
      · refine (S.mem v (.inl (by simp [hUD v (by simp [hc])]))).resolve_right fun h' ↦ ?_
        exact ((PathLink.singleton_iff.1 zU).2 z (by simp) v hc).2 h'
      · exact B.sub v hc
    · intro v hv
      rw [List.append_assoc] at hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hE₃W v hv
      · have : v ∈ E₂ ++ [t₂] := by
          rw [h1]; simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hv ⊢; tauto
        exact hE₂W v this

/- The vertex `u` of the contact edge of an arrow is an inner vertex of the leg. -/
theorem _root_.SimpleGraph.IsLegArrow.mem_u {x x₂ j u w t : V} {Q E P₃ J' A B : List V}
    (a : G.IsLegArrow W x Q (x₂ :: E ++ [t]) P₃ J' j A u w B) :
    ∃ A', A = x₂ :: A' ∧ u ∈ E ∧ E ++ [t] = A' ++ u :: w :: B ∧ ∀ v ∈ A', v ∈ E := by
  have h := a.eq
  obtain ⟨c, A', hA⟩ := List.exists_cons_of_ne_nil a.hA
  rw [hA, List.cons_append, List.cons_append, List.cons_eq_cons] at h
  obtain ⟨rfl, h⟩ := h
  obtain ⟨T, e, hT⟩ := List.exists_snoc (l := w :: B) (by simp)
  have h' : E ++ [t] = (A' ++ [u] ++ T) ++ [e] := by
    rw [List.append_assoc (A' ++ [u]), ← hT]; simpa using h
  have hE := (List.append_inj' h' rfl).1
  exact ⟨A', hA, by rw [hE]; simp, by simpa using h, fun v hv ↦ by rw [hE]; simp [hv]⟩

/- A bridge between two legs, apart from the third leg, gives an arrow: it touches one of the two
legs only in its first vertex, and the other one in an edge. -/
theorem arrow_of_bridge (hG : G.EvenHoleFree) (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃) {J : List V}
    (B : G.IsLegBridge W D₁ D₂ (D₃ ++ [t₃]) J) :
    (G.LegArrow W (D₁ ++ [t₁]) (D₂ ++ [t₂]) (D₃ ++ [t₃]) ∧ G.Apart J (D₁.tail ++ [t₁]) ∧
        ∃ u ∈ D₂.tail, ∃ v ∈ J, G.Adj v u) ∨
      (G.LegArrow W (D₂ ++ [t₂]) (D₁ ++ [t₁]) (D₃ ++ [t₃]) ∧ G.Apart J (D₂.tail ++ [t₂]) ∧
        ∃ u ∈ D₁.tail, ∃ v ∈ J, G.Adj v u) := by
  obtain ⟨J', j, hJ, aJ', hc⟩ := S.side hG B
  obtain ⟨K', i, hK, aK', hc'⟩ := S.swap.side hG B.reverse
  have hJi : J = i :: K'.reverse := by
    have := congrArg List.reverse hK; simpa using this
  obtain ⟨x₁, E₁, rfl, zx₁, zE₁, hE₁W, xE₁⟩ := S.leg
  obtain ⟨x₂, E₂, rfl, zx₂, zE₂, hE₂W, xE₂⟩ := S.swap.leg
  have zJ : G.Apart [z] J := by
    intro c hc w hw
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨(S.hzW w (B.sub w hw)).1.symm, (S.hzW w (B.sub w hw)).2⟩
  have aK := Apart.cons_right.1 aK'
  have aJ := Apart.cons_right.1 aJ'
  have h12 := S.apart₁₂
  have h21 := S.swap.apart₁₂
  rcases hc with ⟨x, Q, h1, h2, h3⟩ | ⟨A, u, w, B', h1, h2, h3, h4, h5, h6⟩ <;>
    rcases hc' with ⟨x', Q', g1, g2, g3⟩ | ⟨A', u', w', B'', g1, g2, g3, g4, g5, g6⟩
  · -- both contacts are first vertices
    exfalso
    rw [List.cons_append, List.cons_eq_cons] at h1 g1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := g1
    have L1 : G.PathLink [x₁] J := by
      rw [hJi, PathLink.singleton_iff]; exact ⟨g2.symm, by simpa using aK.1.symm⟩
    have L2 : G.PathLink J [x₂] := by rw [hJ]; exact ⟨J', j, x₂, [], rfl, rfl, h2, aJ.1, by simp⟩
    have x₁₂ : G.Apart [x₁] [x₂] := h12.1.mono (by simp) (by simp)
    have x₁E₂ : G.Apart [x₁] (E₂ ++ [t₂]) := h12.1.mono (by simp)
      fun _ h ↦ List.mem_cons_of_mem _ h
    have x₂E₁ : G.Apart [x₂] (E₁ ++ [t₁]) := h21.1.mono (by simp) fun _ h ↦ List.mem_cons_of_mem _ h
    have LQ : G.PathLink (E₂ ++ [t₂]) (E₁ ++ [t₁]).reverse :=
      ⟨E₂, t₂, t₁, E₁.reverse, rfl, by simp, h12.2.1.symm,
      h21.1.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by
        intro v hv; simp only [List.mem_cons, List.mem_reverse, List.mem_append] at hv ⊢; tauto),
        by simpa using h21.2.2.mono (fun _ h ↦ h) fun _ h ↦ List.mem_cons_of_mem _ h⟩
    refine hG.no_hole_through_two (x := x₁) (x' := x₂) (P := J)
      (Q := (E₂ ++ [t₂]) ++ (E₁ ++ [t₁]).reverse)
      (z := z) ?_ ?_ zx₁ zx₂ (by rw [hJ]; simp) zJ ?_ ?_ ?_ ?_
    · exact (L1.append_right x₁₂).glue trivial (L2.glue B.iJ trivial)
    · exact LQ.glue S.pyr.i₂.tail (IndList.tail (x := x₁) (by simpa using S.pyr.i₁)).reverse
    · rw [Apart.append_right, Apart.reverse_right]; exact ⟨zE₂, zE₁⟩
    · exact xE₂.append_right (Apart.reverse_right.2 x₂E₁)
    · exact PathLink.append_left (by simpa using xE₁.reverse) x₁E₂.symm
    · rw [Apart.append_right, Apart.reverse_right]
      constructor
      · rw [hJ, Apart.append_left]; exact ⟨aJ.2, h3⟩
      · rw [hJi, Apart.cons_left]; exact ⟨g3, by simpa using aK.2⟩
  · -- an arrow from the second leg
    rw [List.cons_append, List.cons_eq_cons] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have JE : G.Apart J (E₂ ++ [t₂]) := by rw [hJ, Apart.append_left]; exact ⟨aJ.2, h3⟩
    have ar : G.IsLegArrow W x₂ (E₂ ++ [t₂]) (x₁ :: E₁ ++ [t₁]) (D₃ ++ [t₃]) K' i A' u' w' B'' := by
      refine ⟨?_, ?_, ?_, ?_, aK', g1, g2, g3, g4, g5, g6⟩
      · rw [← hK, hJ, List.reverse_append, List.reverse_singleton]
        refine PathLink.glue (A := [x₂])
          (PathLink.singleton_iff.2 ⟨h2.symm, by simpa using aJ.1.symm⟩)
          trivial ?_
        have := B.iJ.reverse; rw [hJ] at this; simpa using this
      · intro v hv; rw [← hK] at hv; exact B.sub v (by simpa using hv)
      · rw [← hK, Apart.reverse_left]; exact JE
      · rw [← hK, Apart.reverse_left]; exact B.a₃
    refine .inr ⟨⟨x₂, E₂ ++ [t₂], K', i, A', u', w', B'', by simp, ar⟩, JE, u', ?_, i, by
      rw [hJi]; simp, g2⟩
    obtain ⟨_, -, hu, -⟩ := ar.mem_u
    exact hu
  · -- an arrow from the first leg
    rw [List.cons_append, List.cons_eq_cons] at g1
    obtain ⟨rfl, rfl⟩ := g1
    have JE : G.Apart J (E₁ ++ [t₁]) := by
      rw [hJi, Apart.cons_left]; exact ⟨g3, by simpa using aK.2⟩
    have ar : G.IsLegArrow W x₁ (E₁ ++ [t₁]) (x₂ :: E₂ ++ [t₂]) (D₃ ++ [t₃]) J' j A u w B' := by
      refine ⟨?_, ?_, ?_, ?_, aJ', h1, h2, h3, h4, h5, h6⟩
      · rw [← hJ, hJi]
        refine PathLink.glue (A := [x₁])
          (PathLink.singleton_iff.2 ⟨g2.symm, by simpa using aK.1.symm⟩)
          trivial ?_
        have := B.iJ; rw [hJi] at this; exact this
      · intro v hv; rw [← hJ] at hv; exact B.sub v hv
      · rw [← hJ]; exact JE
      · rw [← hJ]; exact B.a₃
    refine .inl ⟨⟨x₁, E₁ ++ [t₁], J', j, A, u, w, B', by simp, ar⟩, JE, u, ?_, j, by
      rw [hJ]; simp, h2⟩
    obtain ⟨_, -, hu, -⟩ := ar.mem_u
    exact hu
  · -- two edges: a prism
    exfalso
    have e₁ : x₁ :: E₁ ++ [t₁] = (A' ++ [u']) ++ (w' :: B'') := by rw [g1]; simp
    have e₂ : x₂ :: E₂ ++ [t₂] = (A ++ [u]) ++ (w :: B') := by rw [h1]; simp
    have i₁ := S.pyr.i₁
    have i₂ := S.pyr.i₂
    have z₁ := S.pyr.z₁
    have z₂ := S.pyr.z₂
    have l := S.pyr.l₁₂
    have ev := hG.even_legs i₁ i₂ z₁ z₂ l
    rw [e₁] at i₁ z₁ l ev
    rw [e₂] at i₂ z₂ l ev
    have mA : ∀ v ∈ A ++ [u], v ∈ x₂ :: E₂ ++ [t₂] := fun v hv ↦ by
      rw [e₂]; exact List.mem_append_left _ hv
    have mB : ∀ v ∈ w :: B', v ∈ x₂ :: E₂ ++ [t₂] := fun v hv ↦ by
      rw [e₂]; exact List.mem_append_right _ hv
    have mA' : ∀ v ∈ A' ++ [u'], v ∈ x₁ :: E₁ ++ [t₁] := fun v hv ↦ by
      rw [e₁]; exact List.mem_append_left _ hv
    have mB' : ∀ v ∈ w' :: B'', v ∈ x₁ :: E₁ ++ [t₁] := fun v hv ↦ by
      rw [e₁]; exact List.mem_append_right _ hv
    have L1 : G.PathLink (A' ++ [u']) J := by
      rw [hJi]
      refine ⟨A', u', i, K'.reverse, rfl, rfl, g2.symm, ?_, ?_⟩
      · rw [Apart.cons_right, Apart.reverse_right]
        exact ⟨g4.symm, (aK'.mono (fun _ h ↦ h) fun v hv ↦ mA' v (by simp [hv])).symm⟩
      · rw [Apart.reverse_right]
        exact (aK'.mono (fun _ h ↦ h) fun v hv ↦ mA' v (by simp_all)).symm
    have L2 : G.PathLink J (A ++ [u]).reverse := by
      rw [hJ]
      refine ⟨J', j, u, A.reverse, rfl, by simp, h2, aJ'.mono (fun _ h ↦ h) (fun v hv ↦ mA v ?_),
        by simpa using h4⟩
      simp only [List.mem_cons, List.mem_reverse, List.mem_append, List.not_mem_nil, or_false]
        at hv ⊢; tauto
    have L3 : G.PathLink (w' :: B'').reverse J := by
      rw [hJi, List.reverse_cons]
      refine ⟨B''.reverse, w', i, K'.reverse, rfl, rfl, g3.symm, ?_, ?_⟩
      · rw [Apart.cons_right, Apart.reverse_right, Apart.reverse_left, Apart.reverse_left]
        exact ⟨g5.symm, (aK'.mono (fun _ h ↦ h) fun v hv ↦ mB' v (by simp [hv])).symm⟩
      · rw [Apart.reverse_right]
        exact (aK'.mono (fun _ h ↦ h) fun v hv ↦ mB' v (by simp_all)).symm
    have L4 : G.PathLink J (w :: B') := by
      rw [hJ]
      exact ⟨J', j, w, B', rfl, rfl, h3, aJ'.mono (fun _ h ↦ h) mB, h5⟩
    have aa : G.Apart (A' ++ [u']) (A ++ [u]) := by
      have := (l.right_part (by simp)).2
      rw [Apart.reverse_right] at this
      exact this.mono (fun _ h ↦ h) (fun v hv ↦ List.mem_append_left _ hv)
    have bb : G.PathLink (w' :: B'') (w :: B').reverse := by
      have := (l.right_part (by simp)).1
      rw [List.reverse_append] at this
      exact (this.left_part (by simp)).1
    have zA := (z₁.left_part (by simp)).1
    have zA' := (z₂.left_part (by simp)).1
    have o1 :=
      hG.odd_cycle (A := [z] ++ (A' ++ [u'])) (zA.glue trivial i₁.left) B.iJ i₂.left.reverse
      (L1.append_left zJ) L2
      (PathLink.append_right (by simpa using zA'.reverse) (Apart.reverse_left.2 aa.symm))
    have o2 := hG.odd_cycle i₁.right.reverse B.iJ i₂.right L3 L4 (by simpa using bb.reverse)
    rw [Nat.odd_iff] at o1 o2
    rw [Nat.even_iff] at ev
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
      at o1 o2 ev
    omega

/- Two nonadjacent neighbours of `z` are not both attached to two connected sets apart from each
other and from `z`. -/
theorem _root_.SimpleGraph.EvenHoleFree.no_two_conn (hG : G.EvenHoleFree) {z x x' : V}
    {F F' : Set V} (hzF : ∀ w ∈ F, w ≠ z ∧ ¬ G.Adj z w) (hzF' : ∀ w ∈ F', w ≠ z ∧ ¬ G.Adj z w)
    (hF : G.ConnOn F) (hF' : G.ConnOn F') (hx : G.Adj z x) (hx' : G.Adj z x')
    (hxx : G.Apart [x] [x']) (h₁ : G.Attached F x) (h₂ : G.Attached F x') (h₃ : G.Attached F' x)
    (h₄ : G.Attached F' x') (hFF : ∀ w ∈ F, ∀ v ∈ F', w ≠ v ∧ ¬ G.Adj w v) : False := by
  obtain ⟨hne, hn⟩ := apart_singleton.1 hxx
  obtain ⟨l, hl, hl0, hlF⟩ := exists_indList hF hne hn h₁ h₂
  obtain ⟨m, hm, hm0, hmF⟩ := exists_indList hF' hne.symm (fun h ↦ hn h.symm) h₄ h₃
  have e : x' :: (m ++ [x]) = ([x'] ++ m) ++ [x] := by simp
  have ap : ∀ (F : Set V) (l : List V), (∀ w ∈ F, w ≠ z ∧ ¬ G.Adj z w) → (∀ w ∈ l, w ∈ F) →
      G.Apart [z] l := by
    intro F l h1 h2 c hc w hw
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨(h1 w (h2 w hw)).1.symm, (h1 w (h2 w hw)).2⟩
  refine hG.no_hole_through_two hl (hm.tail.left) hx hx' hl0 (ap F l hzF hlF) (ap F' m hzF' hmF)
    ((PathLink.of_append (A := [x']) hm (by simp) (by simp)).left_part hm0).1
    ((PathLink.of_append (e ▸ hm) (by simp) (by simp)).right_part hm0).1 fun w hw v hv ↦
      hFF w (hlF w hw) v (hmF v hv)

theorem _root_.SimpleGraph.ConnOn.union_of_mem {A B : Set V} (hA : G.ConnOn A) (hB : G.ConnOn B)
    {a : V} (ha : a ∈ A) (hb : a ∈ B) : G.ConnOn (A ∪ B) := by
  have key : ∀ x ∈ A ∪ B, G.ReachIn (A ∪ B) x a := by
    rintro x (hx | hx)
    · exact (hA x hx a ha).mono Set.subset_union_left
    · exact (hB x hx a hb).mono Set.subset_union_right
  intro x hx y hy
  exact (key x hx).trans (ReachIn.symm (key y hy) hy)

/-- A connected set in `W`, attached to the first vertices of two legs, touches the rest of one of
these legs. -/
private theorem no_parallel (hG : G.EvenHoleFree) {x₁ x₂ : V} {E₁ E₂ : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ D₃ t₃) {F : Set V} (hF : G.ConnOn F)
    (hFW : F ⊆ W) (h₁ : G.Attached F x₁) (h₂ : G.Attached F x₂)
    (a₁ : ∀ w ∈ F, G.Apart [w] (E₁ ++ [t₁])) (a₂ : ∀ w ∈ F, G.Apart [w] (E₂ ++ [t₂])) : False := by
  obtain ⟨x, E, h, zx₁, zE₁, hE₁W, xE₁⟩ := S.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
  obtain ⟨x, E, h, zx₂, zE₂, hE₂W, xE₂⟩ := S.swap.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
  have att : ∀ (y : V) (L : List V) (T : Set V), G.PathLink [y] L → (∀ v ∈ L, v ∈ T) →
      G.Attached T y := by
    intro y L T hL hT
    obtain ⟨a, L, rfl⟩ := List.exists_cons_of_ne_nil hL.ne_nil_right
    exact ⟨a, hT a (by simp), (PathLink.singleton_iff.1 hL).1⟩
  refine hG.no_two_conn (F := F) (F' := {v | v ∈ E₁ ++ [t₁]} ∪ {v | v ∈ E₂ ++ [t₂]})
    (fun w hw ↦ S.hzW w (hFW hw)) ?_ hF ?_ zx₁ zx₂ (S.apart₁₂.1.mono (by simp) (by simp)) h₁ h₂
    (att _ _ _ xE₁ fun v hv ↦ .inl hv) (att _ _ _ xE₂ fun v hv ↦ .inr hv) ?_
  · rintro w (hw | hw)
    exacts [S.hzW w (hE₁W w hw), S.hzW w (hE₂W w hw)]
  · exact (IndList.connOn (S.pyr.i₁.tail)).union (IndList.connOn S.pyr.i₂.tail) (a := t₁) (b := t₂)
      (by simp) (by simp) S.apart₁₂.2.1
  · rintro w hw v (hv | hv)
    exacts [a₁ w hw w (by simp) v hv, a₂ w hw w (by simp) v hv]

private theorem _root_.SimpleGraph.IsLegArrow.attached {x j u w : V} {Q P₂ P₃ J' A B : List V}
    (a : G.IsLegArrow W x Q P₂ P₃ J' j A u w B) {T : Set V} (hT : ∀ v ∈ J' ++ [j], v ∈ T) :
    G.Attached T x := by
  obtain ⟨c, L, hc⟩ := List.exists_cons_of_ne_nil (l := J' ++ [j]) (by simp)
  have := a.iJ
  rw [hc] at this
  exact ⟨c, hT c (by rw [hc]; simp), this.1⟩

/- There are no arrows from two legs to the third one. -/
theorem no_two_into (hG : G.EvenHoleFree) (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃)
    (h₁ : G.LegArrow W (D₁ ++ [t₁]) (D₃ ++ [t₃]) (D₂ ++ [t₂]))
    (h₂ : G.LegArrow W (D₂ ++ [t₂]) (D₃ ++ [t₃]) (D₁ ++ [t₁])) : False := by
  obtain ⟨x₁, E₁, rfl, -⟩ := S.leg
  obtain ⟨x₂, E₂, rfl, -⟩ := S.swap.leg
  obtain ⟨x₃, E₃, rfl, -, -, hE₃W, -⟩ := S.rotate.rotate.leg
  obtain ⟨x, Q, J', j, A, u, w, B, h, a⟩ := h₁
  rw [List.cons_append, List.cons_eq_cons] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨x, Q, K', k, A', u', w', B', h, b⟩ := h₂
  rw [List.cons_append, List.cons_eq_cons] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨-, -, hu, -⟩ := a.mem_u
  obtain ⟨-, -, hu', -⟩ := b.mem_u
  have iE₃ : G.IndList E₃ := (S.pyr.i₃.tail : G.IndList (E₃ ++ [t₃])).left
  have h13 := S.rotate.rotate.apart₁₂.1
  have h23 := S.rotate.rotate.apart₁₃.1
  have sg : ∀ (L M : List V), G.Apart L M → ∀ v ∈ L, G.Apart [v] M := fun L M h v hv ↦
    h.mono (by simpa using hv) (fun _ h ↦ h)
  refine S.no_parallel hG (F := {v | v ∈ J' ++ [j]} ∪ {v | v ∈ E₃} ∪ {v | v ∈ K' ++ [k]}) ?_ ?_ ?_
    ?_ ?_ ?_
  · exact ((IndList.connOn a.iJ.tail).union iE₃.connOn (a := j) (by simp) hu a.ju).union
      (IndList.connOn b.iJ.tail) (.inr hu') (b := k) (by simp) b.ju.symm
  · rintro v ((hv | hv) | hv)
    exacts [a.sub v hv, hE₃W v (by simp [show v ∈ E₃ from hv]), b.sub v hv]
  · exact a.attached fun v hv ↦ .inl (.inl hv)
  · exact b.attached fun v hv ↦ .inr hv
  · rintro v ((hv | hv) | hv)
    · exact sg _ _ a.aQ v hv
    · exact h13.mono (by simp [show v ∈ E₃ from hv]) fun _ h ↦ List.mem_cons_of_mem _ h
    · exact (sg _ _ b.a₃ v hv).mono (fun _ h ↦ h) fun _ h ↦ List.mem_cons_of_mem _ h
  · rintro v ((hv | hv) | hv)
    · exact (sg _ _ a.a₃ v hv).mono (fun _ h ↦ h) fun _ h ↦ List.mem_cons_of_mem _ h
    · exact h23.mono (by simp [show v ∈ E₃ from hv]) fun _ h ↦ List.mem_cons_of_mem _ h
    · exact sg _ _ b.aQ v hv

/-- The last vertex of an arrow from the first to the second leg does not touch the rest `K` of a
path starting at the first vertex `x₂` of the second leg, if `K` lies in `W` and is apart from the
rest of the arrow and of that leg. -/
private theorem no_touch (hG : G.EvenHoleFree) {x₁ x₂ j u w : V} {Q₁ E₂ P₃ J' A B K : List V}
    (S : G.IsPyramidIn W z D₁ t₁ (x₂ :: E₂) t₂ D₃ t₃) (hx₁ : x₁ ∈ D₁) (zx₁ : G.Adj z x₁)
    (a : G.IsLegArrow W x₁ Q₁ (x₂ :: E₂ ++ [t₂]) P₃ J' j A u w B)
    (iK : G.IndList (x₂ :: K)) (KW : ∀ v ∈ K, v ∈ W) (KE : G.Apart K (E₂ ++ [t₂]))
    (JK : G.Apart (x₁ :: J') K) (hj : ∃ g ∈ K, G.Adj j g) : False := by
  obtain ⟨x, E, h, zx₂, zE₂, hE₂W, xE₂⟩ := S.swap.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
  obtain ⟨A', rfl, hu, hE, hA'⟩ := a.mem_u
  obtain ⟨K₀, g, K₁, rfl, hg, hK₀⟩ := List.exists_first hj
  have zJ : G.Apart [z] (J' ++ [j]) := by
    intro c hc v hv
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨(S.hzW v (a.sub v hv)).1.symm, (S.hzW v (a.sub v hv)).2⟩
  have zK : G.Apart [z] (K₀ ++ g :: K₁) := by
    intro c hc v hv
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨(S.hzW v (KW v hv)).1.symm, (S.hzW v (KW v hv)).2⟩
  have mg : ∀ v ∈ K₀ ++ [g], v ∈ K₀ ++ g :: K₁ := by
    intro v hv; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    tauto
  have mu : ∀ v ∈ A' ++ [u], v ∈ E₂ ++ [t₂] := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · simp [hA' v hv]
    · simp [List.mem_singleton.1 hv, hu]
  have hx₁₂ : G.Apart [x₁] (x₂ :: E₂ ++ [t₂]) := S.apart₁₂.1.mono (by simpa using hx₁) fun _ h ↦ h
  have TP : G.Apart (x₁ :: J') (x₂ :: E₂ ++ [t₂]) := by
    rw [Apart.cons_left]; exact ⟨hx₁₂, a.a₂⟩
  have jK : j ∉ K₀ ++ g :: K₁ := fun h ↦ (KE j h u (by simp [hu])).2 a.ju
  have jA := Apart.cons_right.1 a.jA
  have iA : G.IndList (A' ++ [u]) := by
    have : G.IndList (E₂ ++ [t₂]) := S.swap.pyr.i₁.tail
    rw [hE, show A' ++ u :: w :: B = (A' ++ [u]) ++ (w :: B) by simp] at this
    exact this.left
  have xA : G.PathLink [x₂] (A' ++ [u]) := by
    have := xE₂
    rw [hE, show A' ++ u :: w :: B = (A' ++ [u]) ++ (w :: B) by simp] at this
    exact (this.left_part (by simp)).1
  have LA : G.PathLink (A' ++ [u]) [j] := ⟨A', u, j, [], rfl, rfl, a.ju.symm, jA.2.symm, by simp⟩
  have iT : G.IndList (x₁ :: J' ++ [j]) := by simpa using a.iJ
  -- the path from `x₂` through `z` and `x₁`
  obtain ⟨T', l, hT⟩ := List.exists_snoc (l := x₁ :: J') (by simp)
  have hl : l ∈ x₁ :: J' := by rw [hT]; simp
  have T'j : G.Apart T' [j] ∧ G.Adj l j := by
    rw [hT, List.append_assoc, List.singleton_append] at iT
    have := iT.apart_of_append
    exact ⟨this.1, this.2.2⟩
  have hlP : ∀ v ∈ E₂ ++ [t₂], l ≠ v ∧ ¬ G.Adj l v := fun v hv ↦
    TP l hl v (List.mem_cons_of_mem _ hv)
  have e1 : z :: x₁ :: J' = (z :: T') ++ [l] := by rw [hT]; simp
  have zT : G.PathLink [z] (x₁ :: J') :=
    PathLink.singleton_iff.2 ⟨zx₁, (Apart.append_right.1 zJ).1⟩
  have := hG.ear (z := x₂) (P₂ := (A' ++ [u]) ++ [j]) (P₃ := K₀ ++ [g]) (R' := z :: T') (j := l)
    (LA.glue iA trivial) (by
      have := iK.tail
      rw [show K₀ ++ g :: K₁ = (K₀ ++ [g]) ++ K₁ by simp] at this
      exact this.left)
    (xA.append_right jA.1.symm)
    ((PathLink.left_part (B := K₀ ++ [g]) (C := K₁) (by
      have := PathLink.of_append (A := [x₂]) (B := K₀ ++ g :: K₁) iK (by simp) (by simp)
      simpa using this) (by simp)).1)
    ⟨A' ++ [u], j, g, K₀.reverse, rfl, by simp, hg, ((KE.mono (fun _ h ↦ h) mu).symm).mono
      (fun _ h ↦ h) (fun v hv ↦ mg v (by
        simp only [List.mem_cons, List.mem_reverse, List.mem_append, List.not_mem_nil, or_false]
          at hv ⊢; tauto)), fun c hc v hv ↦ by
        obtain rfl := List.mem_singleton.1 hc
        have hv := List.mem_reverse.1 hv
        exact ⟨by rintro rfl; exact jK (by simp [hv]), hK₀ v hv⟩⟩
    (by rw [← e1]; exact zT.glue trivial (IndList.left (l₁ := x₁ :: J') iT))
    (by
      rw [← e1, PathLink.singleton_iff]
      exact ⟨zx₂.symm, (TP.mono (fun _ h ↦ h) (by simp)).symm⟩)
    (by simp)
    (by
      rw [Apart.cons_left]
      refine ⟨Apart.append_right.2 ⟨zE₂.mono (fun _ h ↦ h) mu, (Apart.append_right.1 zJ).2⟩,
        Apart.append_right.2 ⟨?_, T'j.1⟩⟩
      exact TP.mono (fun v hv ↦ by rw [hT]; simp [hv]) fun v hv ↦ List.mem_cons_of_mem _ (mu v hv))
    (by
      rw [← e1, Apart.cons_left]
      exact ⟨zK.mono (fun _ h ↦ h) mg, JK.mono (fun _ h ↦ h) mg⟩)
    ⟨j, by simp, T'j.2⟩ (by
      intro h
      rcases List.mem_append.1 h with h | h
      · exact (hlP l (mu l h)).1 rfl
      · exact T'j.2.ne (List.mem_singleton.1 h))
  rcases this with ⟨x, Q, h1, h2, h3⟩ | ⟨A₀, u₀, w₀, B₀, h1, h2, -⟩
  · refine (h3 l (by simp) j ?_).2 T'j.2
    cases A' with
    | nil =>
      rw [List.nil_append, List.singleton_append, List.cons_eq_cons] at h1
      rw [← h1.2]; simp
    | cons c A' =>
      rw [List.cons_append, List.cons_append, List.cons_eq_cons] at h1
      rw [← h1.2]; simp
  · obtain ⟨T, e, hT'⟩ := List.exists_snoc (l := w₀ :: B₀) (by simp)
    have : (A' ++ [u]) ++ [j] = (A₀ ++ [u₀] ++ T) ++ [e] := by
      rw [List.append_assoc (A₀ ++ [u₀]), ← hT']; simpa using h1
    exact (hlP u₀ (mu u₀ (by rw [(List.append_inj' this rfl).1]; simp))).2 h2

/-- The paths of two arrows leaving the first two legs are apart before their last vertices. -/
private theorem apart_starts (hG : G.EvenHoleFree) {x₁ x₂ : V} {E₁ E₂ J' K' : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ D₃ t₃) (iJ : G.IndList (x₁ :: J'))
    (iK : G.IndList (x₂ :: K')) (JW : ∀ v ∈ J', v ∈ W) (KW : ∀ v ∈ K', v ∈ W)
    (J₁ : G.Apart J' (E₁ ++ [t₁])) (J₂ : G.Apart J' (E₂ ++ [t₂])) (K₁ : G.Apart K' (E₁ ++ [t₁]))
    (K₂ : G.Apart K' (E₂ ++ [t₂])) : G.Apart J' K' := by
  intro v hv w hw
  by_contra hc
  have hF : G.ConnOn ({v | v ∈ J'} ∪ {v | v ∈ K'}) := by
    by_cases h : v = w
    · subst h
      exact (IndList.connOn iJ.tail).union_of_mem (IndList.connOn iK.tail) (a := v) hv hw
    · have h' : G.Adj v w := by by_contra h'; exact hc ⟨h, h'⟩
      exact (IndList.connOn iJ.tail).union (IndList.connOn iK.tail) (a := v) hv (b := w) hw h'
  have att : ∀ (x : V) (L : List V) (T : Set V), G.IndList (x :: L) → L ≠ [] → (∀ v ∈ L, v ∈ T) →
      G.Attached T x := by
    intro x L T hL h0 hT
    obtain ⟨c, L, rfl⟩ := List.exists_cons_of_ne_nil h0
    exact ⟨c, hT c (by simp), hL.1⟩
  have sg : ∀ (L M : List V), G.Apart L M → ∀ v ∈ L, G.Apart [v] M := fun L M h v hv ↦
    h.mono (by simpa using hv) (fun _ h ↦ h)
  refine S.no_parallel hG hF ?_ (att x₁ J' _ iJ (List.ne_nil_of_mem hv) fun v hv ↦ .inl hv)
    (att x₂ K' _ iK (List.ne_nil_of_mem hw) fun v hv ↦ .inr hv) ?_ ?_
  · rintro v (hv | hv)
    exacts [JW v hv, KW v hv]
  · rintro v (hv | hv)
    exacts [sg _ _ J₁ v hv, sg _ _ K₁ v hv]
  · rintro v (hv | hv)
    exacts [sg _ _ J₂ v hv, sg _ _ K₂ v hv]

/- There are no arrows in both directions between two legs. -/
theorem no_cycle (hG : G.EvenHoleFree) (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃)
    (h₁ : G.LegArrow W (D₁ ++ [t₁]) (D₂ ++ [t₂]) (D₃ ++ [t₃]))
    (h₂ : G.LegArrow W (D₂ ++ [t₂]) (D₁ ++ [t₁]) (D₃ ++ [t₃])) : False := by
  obtain ⟨x₁, E₁, rfl, zx₁, zE₁, hE₁W, xE₁⟩ := S.leg
  obtain ⟨x₂, E₂, rfl, zx₂, zE₂, hE₂W, xE₂⟩ := S.swap.leg
  obtain ⟨x, Q, J', j, A, u, w, B, h, a⟩ := h₁
  rw [List.cons_append, List.cons_eq_cons] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨x, Q, K', k, A', u', w', B', h, b⟩ := h₂
  rw [List.cons_append, List.cons_eq_cons] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨A₂, rfl, hu, hE₂, hA₂⟩ := a.mem_u
  obtain ⟨A₁, rfl, hu', hE₁, hA₁⟩ := b.mem_u
  have aJ := Apart.append_left.1 a.aQ
  have bK := Apart.append_left.1 b.aQ
  have x₁₂ : G.Apart [x₁] [x₂] := S.apart₁₂.1.mono (by simp) (by simp)
  have sub : ∀ (x : V) (E : List V), ∀ v ∈ E, v ∈ x :: E := fun x E v hv ↦ List.mem_cons_of_mem _ hv
  have JK : G.Apart J' K' := S.apart_starts hG (IndList.left (l₂ := [j]) (by simpa using a.iJ))
    (IndList.left (l₂ := [k]) (by simpa using b.iJ)) (fun v hv ↦ a.sub v (by simp [hv]))
    (fun v hv ↦ b.sub v (by simp [hv])) aJ.1 (a.a₂.mono (fun _ h ↦ h) (sub _ _))
    (b.a₂.mono (fun _ h ↦ h) (sub _ _)) bK.1
  have ne : ∀ (E : List V) (t u j : V) (L : List V), u ∈ E → G.Adj j u → G.Apart L (E ++ [t]) →
      j ∉ L :=
    fun E t u j L hu hj hL h ↦ (hL j h u (by simp [hu])).2 hj
  -- the last vertex of the second path does not touch the first path
  have kJ : G.Apart J' [k] := by
    by_contra hc
    refine S.swap.no_touch hG (by simp) zx₂ b (IndList.left (l₂ := [j]) (by simpa using a.iJ))
      (fun v hv ↦ a.sub v (by simp [hv])) aJ.1 ?_ ?_
    · rw [Apart.cons_left]
      exact ⟨(a.a₂.mono (fun _ h ↦ h) (by simp)).symm, JK.symm⟩
    · by_contra! hc'
      refine hc fun v hv y hy ↦ ?_
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨by rintro rfl; exact ne _ _ _ _ _ hu' b.ju aJ.1 hv, fun h ↦ hc' v hv h.symm⟩
  have jK : G.Apart [j] (K' ++ [k]) := by
    by_contra hc
    refine S.no_touch hG (by simp) zx₁ a b.iJ b.sub b.aQ ?_ ?_
    · rw [Apart.cons_left, Apart.append_right, Apart.append_right]
      exact ⟨⟨(b.a₂.mono (fun _ h ↦ h) (by simp)).symm, (b.jA.mono (fun _ h ↦ h) (by simp)).symm⟩,
        JK, kJ⟩
    · by_contra! hc'
      refine hc fun v hv y hy ↦ ?_
      obtain rfl := List.mem_singleton.1 hv
      exact ⟨by rintro rfl; exact ne _ _ _ _ _ hu a.ju b.aQ hy, hc' y hy⟩
  have JKa : G.Apart (J' ++ [j]) (K' ++ [k]) :=
    Apart.append_left.2 ⟨Apart.append_right.2 ⟨JK, kJ⟩, jK⟩
  have iE₁ : G.IndList (E₁ ++ [t₁]) := S.pyr.i₁.tail
  have iE₂ : G.IndList (E₂ ++ [t₂]) := S.pyr.i₂.tail
  have mu : ∀ v ∈ A₂ ++ [u], v ∈ E₂ := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    exacts [hA₂ v hv, by simpa [List.mem_singleton.1 hv] using hu]
  have mu' : ∀ v ∈ A₁ ++ [u'], v ∈ E₁ := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    exacts [hA₁ v hv, by simpa [List.mem_singleton.1 hv] using hu']
  have iA₂ : G.IndList (A₂ ++ [u]) := by
    rw [hE₂, show A₂ ++ u :: w :: B = (A₂ ++ [u]) ++ (w :: B) by simp] at iE₂; exact iE₂.left
  have iA₁ : G.IndList (A₁ ++ [u']) := by
    rw [hE₁, show A₁ ++ u' :: w' :: B' = (A₁ ++ [u']) ++ (w' :: B') by simp] at iE₁; exact iE₁.left
  have att : ∀ (x : V) (E L R : List V) (T : Set V), G.PathLink [x] E → E = L ++ R → L ≠ [] →
      (∀ v ∈ L, v ∈ T) → G.Attached T x := by
    intro x E L R T h h' h0 hT
    obtain ⟨c, L, rfl⟩ := List.exists_cons_of_ne_nil h0
    rw [h', List.cons_append, PathLink.singleton_iff] at h
    exact ⟨c, hT c (by simp), h.1⟩
  refine hG.no_two_conn (z := z) (x := x₁) (x' := x₂)
    (F := {v | v ∈ J' ++ [j]} ∪ {v | v ∈ A₂ ++ [u]})
    (F' := {v | v ∈ K' ++ [k]} ∪ {v | v ∈ A₁ ++ [u']})
    ?_ ?_ ?_ ?_ zx₁ zx₂ x₁₂ (a.attached fun v hv ↦ .inl hv)
    (att x₂ _ _ (w :: B) _ xE₂ (by simpa using hE₂)
      (by simp) fun v hv ↦ .inr hv) (att x₁ _ _ (w' :: B') _ xE₁ (by simpa using hE₁)
      (by simp) fun v hv ↦ .inr hv) (b.attached fun v hv ↦ .inl hv) ?_
  · rintro v (hv | hv)
    exacts [S.hzW v (a.sub v hv), S.hzW v (hE₂W v (by simp [mu v hv]))]
  · rintro v (hv | hv)
    exacts [S.hzW v (b.sub v hv), S.hzW v (hE₁W v (by simp [mu' v hv]))]
  · exact (IndList.connOn a.iJ.tail).union iA₂.connOn (a := j) (by simp) (b := u) (by simp) a.ju
  · exact (IndList.connOn b.iJ.tail).union iA₁.connOn (a := k) (by simp) (b := u') (by simp) b.ju
  · rintro v (hv | hv) y (hy | hy)
    · exact JKa v hv y hy
    · exact a.aQ v hv y (by simp [mu' y hy])
    · exact (b.aQ.symm) v (by simp [mu v hv]) y hy
    · exact S.apart₁₂.1.symm v (by simp [mu v hv]) y (by simp [mu' y hy])

/- If there is an arrow from the first to the second leg, then there is none from the second to the
third leg. -/
theorem no_chain (hG : G.EvenHoleFree) (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃)
    (h₁ : G.LegArrow W (D₁ ++ [t₁]) (D₂ ++ [t₂]) (D₃ ++ [t₃]))
    (h₂ : G.LegArrow W (D₂ ++ [t₂]) (D₃ ++ [t₃]) (D₁ ++ [t₁])) : False := by
  obtain ⟨x₁, E₁, rfl, zx₁, zE₁, hE₁W, xE₁⟩ := S.leg
  obtain ⟨x₂, E₂, rfl, zx₂, zE₂, hE₂W, xE₂⟩ := S.swap.leg
  obtain ⟨x₃, E₃, rfl, zx₃, zE₃, hE₃W, xE₃⟩ := S.rotate.rotate.leg
  obtain ⟨x, Q, J', j, A, u, w, B, h, a⟩ := h₁
  rw [List.cons_append, List.cons_eq_cons] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨x, Q, K', k, A', u', w', B', h, b⟩ := h₂
  rw [List.cons_append, List.cons_eq_cons] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨A₂, rfl, hu, hE₂, hA₂⟩ := a.mem_u
  have hP₃ := b.eq
  have hb₃ := b.a₂
  have aJ := Apart.append_left.1 a.aQ
  have a₃ := Apart.append_left.1 a.a₃
  have bK := Apart.append_left.1 b.aQ
  have b₁ := Apart.append_left.1 b.a₃
  have x₁₂ : G.Apart [x₁] [x₂] := S.apart₁₂.1.mono (by simp) (by simp)
  have sub : ∀ (x : V) (E : List V), ∀ v ∈ E, v ∈ x :: E := fun x E v hv ↦ List.mem_cons_of_mem _ hv
  have JK : G.Apart J' K' := S.apart_starts hG (IndList.left (l₂ := [j]) (by simpa using a.iJ))
    (IndList.left (l₂ := [k]) (by simpa using b.iJ)) (fun v hv ↦ a.sub v (by simp [hv]))
    (fun v hv ↦ b.sub v (by simp [hv])) aJ.1 (a.a₂.mono (fun _ h ↦ h) (sub _ _))
    (b₁.1.mono (fun _ h ↦ h) (sub _ _)) bK.1
  have mA' : ∀ v ∈ A' ++ [u'], v ∈ x₃ :: E₃ ++ [t₃] := by
    intro v hv; rw [hP₃]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto
  have mB' : ∀ v ∈ w' :: B', v ∈ x₃ :: E₃ ++ [t₃] := by
    intro v hv; rw [hP₃]
    simp only [List.mem_append, List.mem_cons] at hv ⊢; tauto
  have e₃ : x₃ :: E₃ ++ [t₃] = (A' ++ [u']) ++ (w' :: B') := by rw [hP₃]; simp
  have h13 := S.apart₁₃
  have h23 := S.rotate.apart₁₂
  have zK : ∀ v ∈ K' ++ [k], v ≠ z ∧ ¬ G.Adj z v := fun v hv ↦ S.hzW v (b.sub v hv)
  have zJ : ∀ v ∈ J' ++ [j], v ≠ z ∧ ¬ G.Adj z v := fun v hv ↦ S.hzW v (a.sub v hv)
  -- the last vertex of the second path does not touch the first path
  have kJ : G.Apart J' [k] := by
    by_contra hc
    have : ∃ h ∈ J', G.Adj h k := by
      by_contra! hc'
      refine hc fun v hv y hy ↦ ?_
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨by rintro rfl; exact (hb₃.symm.symm |> fun _ ↦ a₃.1 v hv u' (mA' u' (by simp))).2 b.ju,
        hc' v hv⟩
    obtain ⟨J₀, h, J₁, rfl, hk, hJ₀⟩ := List.exists_first this
    have iJ : G.IndList ((x₁ :: J₀) ++ [h]) := by
      have := a.iJ
      rw [show x₁ :: (J₀ ++ h :: J₁ ++ [j]) = ((x₁ :: J₀) ++ [h]) ++ (J₁ ++ [j]) by simp] at this
      exact this.left
    have m₀ : ∀ v ∈ J₀ ++ [h], v ∈ J₀ ++ h :: J₁ := by
      intro v hv; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
      tauto
    have hkm : ∀ v ∈ J₀ ++ h :: J₁, v ≠ k := by
      rintro v hv rfl; exact (a₃.1 v hv u' (mA' u' (by simp))).2 b.ju
    have iK : G.IndList ((x₂ :: K') ++ [k]) := by simpa using b.iJ
    have hx₂h : G.Apart (J₀ ++ [h]) (x₂ :: K') := by
      rw [Apart.cons_right]
      exact ⟨a.a₂.mono m₀ (by simp), JK.mono m₀ (fun _ h ↦ h)⟩
    have :=
      hG.ear (z := z) (P₂ := (x₂ :: K') ++ [k]) (P₃ := A' ++ [u']) (R' := x₁ :: J₀) (j := h) iK
      (by have := S.pyr.i₃; rw [e₃] at this; exact this.left)
      (PathLink.singleton_iff.2 ⟨zx₂, fun c hc v hv ↦ by
        obtain rfl := List.mem_singleton.1 hc
        exact ⟨(zK v hv).1.symm, (zK v hv).2⟩⟩)
      (by have := S.pyr.z₃; rw [e₃] at this; exact (this.left_part (by simp)).1)
      ⟨x₂ :: K', k, u', A'.reverse, rfl, by simp, b.ju, by
        rw [Apart.cons_left]
        constructor
        · exact h23.1.mono (by simp) fun v hv ↦ mA' v (by
            simp only [List.mem_cons, List.mem_reverse, List.mem_append, List.not_mem_nil, or_false]
              at hv ⊢; tauto)
        · exact hb₃.mono (fun _ h ↦ h) fun v hv ↦ mA' v (by
            simp only [List.mem_cons, List.mem_reverse, List.mem_append, List.not_mem_nil, or_false]
              at hv ⊢; tauto), by simpa using b.jA⟩
      iJ (PathLink.singleton_iff.2 ⟨zx₁, fun c hc v hv ↦ by
        obtain rfl := List.mem_singleton.1 hc
        have := zJ v (List.mem_append_left _ (m₀ v hv))
        exact ⟨this.1.symm, this.2⟩⟩) (by simp)
      (by
        rw [Apart.cons_left, Apart.append_right]
        refine ⟨⟨?_, (b₁.2.mono (fun _ h ↦ h) (by simp)).symm⟩,
          Apart.append_right.2 ⟨hx₂h.mono (by simp +contextual)
          (fun _ h ↦ h), fun v hv y hy ↦ ?_⟩⟩
        · rw [Apart.cons_right]
          exact ⟨x₁₂, (b₁.1.mono (fun _ h ↦ h) (by simp)).symm⟩
        · obtain rfl := List.mem_singleton.1 hy
          exact ⟨hkm v (by simp [hv]), hJ₀ v hv⟩)
      (by
        rw [List.cons_append, Apart.cons_left]
        exact ⟨h13.1.mono (by simp) mA', a₃.1.mono m₀ mA'⟩)
      ⟨k, by simp, hk⟩ (by
        intro hm
        rcases List.mem_append.1 hm with hm | hm
        · exact (hx₂h h (by simp) h hm).1 rfl
        · exact hkm h (by simp) (List.mem_singleton.1 hm))
    rcases this with ⟨x, Q, h1, h2, -⟩ | ⟨A₀, u₀, w₀, B₀, h1, h2, -⟩
    · rw [List.cons_append, List.cons_eq_cons] at h1
      exact (hx₂h h (by simp) x (by simp [h1.1])).2 h2
    · obtain ⟨T, e, hT'⟩ := List.exists_snoc (l := w₀ :: B₀) (by simp)
      have : (x₂ :: K') ++ [k] = (A₀ ++ [u₀] ++ T) ++ [e] := by
        rw [List.append_assoc (A₀ ++ [u₀]), ← hT']; simpa using h1
      exact (hx₂h h (by simp) u₀ (by rw [(List.append_inj' this rfl).1]; simp)).2 h2
  have jK : G.Apart [j] (K' ++ [k]) := by
    by_contra hc
    refine S.no_touch hG (by simp) zx₁ a b.iJ b.sub b.aQ ?_ ?_
    · rw [Apart.cons_left, Apart.append_right, Apart.append_right]
      exact ⟨⟨(b₁.1.mono (fun _ h ↦ h) (by simp)).symm, (b₁.2.mono (fun _ h ↦ h) (by simp)).symm⟩,
        JK, kJ⟩
    · by_contra! hc'
      refine hc fun v hv y hy ↦ ?_
      obtain rfl := List.mem_singleton.1 hv
      exact ⟨by rintro rfl; exact (b.aQ v hy u (by simp [hu])).2 a.ju, hc' y hy⟩
  have JKa : G.Apart (J' ++ [j]) (K' ++ [k]) :=
    Apart.append_left.2 ⟨Apart.append_right.2 ⟨JK, kJ⟩, jK⟩
  have iE₂ : G.IndList (E₂ ++ [t₂]) := S.pyr.i₂.tail
  have mu : ∀ v ∈ A₂ ++ [u], v ∈ E₂ := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    exacts [hA₂ v hv, by simpa [List.mem_singleton.1 hv] using hu]
  have iA₂ : G.IndList (A₂ ++ [u]) := by
    rw [hE₂, show A₂ ++ u :: w :: B = (A₂ ++ [u]) ++ (w :: B) by simp] at iE₂; exact iE₂.left
  have att : ∀ (x : V) (E L R : List V) (T : Set V), G.PathLink [x] E → E = L ++ R → L ≠ [] →
      (∀ v ∈ L, v ∈ T) → G.Attached T x := by
    intro x E L R T h h' h0 hT
    obtain ⟨c, L, rfl⟩ := List.exists_cons_of_ne_nil h0
    rw [h', List.cons_append, PathLink.singleton_iff] at h
    exact ⟨c, hT c (by simp), h.1⟩
  have iB' : G.IndList (w' :: B') := by have := S.pyr.i₃; rw [e₃] at this; exact this.right
  have t₃B : t₃ ∈ w' :: B' := by
    obtain ⟨T, e, hT⟩ := List.exists_snoc (l := w' :: B') (by simp)
    have : (x₃ :: E₃) ++ [t₃] = (A' ++ [u'] ++ T) ++ [e] := by
      rw [List.append_assoc (A' ++ [u']), ← hT]; simpa using hP₃
    have := (List.append_inj' this rfl).2
    rw [hT]; simp_all
  have hBW : ∀ v ∈ w' :: B', v ∈ W := by
    intro v hv
    refine (S.mem v (.inr (.inr (mB' v hv)))).resolve_right fun hzv ↦ ?_
    have := S.pyr.z₃
    rw [e₃] at this
    exact ((this.left_part (by simp)).2 z (by simp) v hv).2 hzv
  refine hG.no_two_conn (z := z) (x := x₁) (x' := x₂)
    (F := {v | v ∈ J' ++ [j]} ∪ {v | v ∈ A₂ ++ [u]})
    (F' := {v | v ∈ K' ++ [k]} ∪ {v | v ∈ w' :: B'} ∪ {v | v ∈ E₁ ++ [t₁]})
    ?_ ?_ ?_ ?_ zx₁ zx₂ x₁₂ (a.attached fun v hv ↦ .inl hv)
    (att x₂ _ _ (w :: B) _ xE₂ (by simpa using hE₂)
      (by simp) fun v hv ↦ .inr hv) (att x₁ _ _ [] _ xE₁ (by simp) (by simp) fun v hv ↦ .inr hv)
      (b.attached fun v hv ↦ .inl (.inl hv)) ?_
  · rintro v (hv | hv)
    exacts [S.hzW v (a.sub v hv), S.hzW v (hE₂W v (by simp [mu v hv]))]
  · rintro v ((hv | hv) | hv)
    exacts [S.hzW v (b.sub v hv), S.hzW v (hBW v hv), S.hzW v (hE₁W v hv)]
  · exact (IndList.connOn a.iJ.tail).union iA₂.connOn (a := j) (by simp) (b := u) (by simp) a.ju
  · exact ((IndList.connOn b.iJ.tail).union iB'.connOn (a := k) (by simp)
      (b := w') (by simp) b.jw).union
      (IndList.connOn S.pyr.i₁.tail) (a := t₃) (.inr t₃B) (b := t₁) (by simp) h13.2.1.symm
  · rintro v (hv | hv) y ((hy | hy) | hy)
    · exact JKa v hv y hy
    · exact a.a₃ v hv y (mB' y hy)
    · exact a.aQ v hv y hy
    · exact (b.aQ.symm) v (by simp [mu v hv]) y hy
    · exact h23.1 v (by simp [mu v hv]) y (mB' y hy)
    · exact S.swap.apart₁₂.1 v (by simp [mu v hv]) y (List.mem_cons_of_mem _ hy)

end IsPyramidIn

end SimpleGraph
