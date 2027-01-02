/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Arrow

/-!
# Legs of a pyramid joined outside the neighbourhood of a triangle vertex

If the second and the third leg of a pyramid are joined by a connected set avoiding the closed
neighbourhood of the triangle vertex of the first leg (`LegsJoined`), then an arrow leaves one of
them (`IsPyramidIn.link_source`). Arrows do not leave two different legs
(`IsPyramidIn.no_two_sources`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace IsPyramidIn

variable {W : Set V} {z t₁ t₂ t₃ : V} {D₁ D₂ D₃ : List V}

/- The same pyramid with the last two legs exchanged. -/
theorem swap' (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃) : G.IsPyramidIn W z D₁ t₁ D₃ t₃ D₂ t₂ :=
  S.rotate.rotate.swap

theorem apart_z (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃) {J : List V} (h : ∀ v ∈ J, v ∈ W) :
    G.Apart [z] J := by
  intro c hc w hw
  obtain rfl := List.mem_singleton.1 hc
  exact ⟨(S.hzW w (h w hw)).1.symm, (S.hzW w (h w hw)).2⟩

/-- A path from the leg `D₁ ++ [t₁]` to the leg `D₃ ++ [t₃]`, apart from `t₃` and, before its last
vertex, from `D₂` and `D₃`, is apart from the whole second leg. -/
private theorem bridge_tip (hG : G.EvenHoleFree) (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃)
    {J' : List V} {e : V} (iJ : G.IndList (J' ++ [e])) (JW : ∀ v ∈ J' ++ [e], v ∈ W)
    (first : ∃ j K, J' ++ [e] = j :: K ∧ (∃ v ∈ D₁, G.Adj j v) ∧ G.Apart K D₁)
    (n₁ : ∀ v ∈ J' ++ [e], v ∉ D₁) (n₂ : e ∉ D₂) (n₃ : e ∉ D₃) (aD₂ : G.Apart J' D₂)
    (aD₃ : G.Apart J' D₃) (he : ∃ v ∈ D₃, G.Adj e v) (ht : G.Apart (J' ++ [e]) [t₃]) :
    G.Apart (J' ++ [e]) (D₂ ++ [t₂]) := by
  obtain ⟨j₁, K, hJ₁, h₁, hK⟩ := first
  obtain ⟨U, hU0, iU, zU, hUD, UJ, -⟩ := exists_upper_part S.pyr.i₁ S.pyr.z₁ h₁
    (n₁ j₁ (by rw [hJ₁]; simp)) hK
  rw [← hJ₁] at UJ
  have zJ := S.apart_z JW
  have UP₂ : G.Apart U (D₂ ++ [t₂]) := S.apart₁₂.1.mono hUD (fun _ h ↦ h)
  have UP₃ : G.Apart U (D₃ ++ [t₃]) := S.apart₁₃.1.mono hUD (fun _ h ↦ h)
  have h23 := S.rotate.apart₁₂
  have tJ : ∀ c ∈ J' ++ [e], c ≠ t₂ := by
    rintro c hc rfl
    exact (ht c hc t₃ (by simp)).2 h23.2.1
  have cP : ∀ c ∈ J' ++ [e], c ∉ D₂ → c ∉ D₂ ++ [t₂] := by
    intro c hc hc2 h
    rcases List.mem_append.1 h with h | h
    exacts [hc2 h, tJ c hc (List.mem_singleton.1 h)]
  have ht' := Apart.append_left.1 ht
  have aJ' : G.Apart J' (D₂ ++ [t₂]) := by
    rw [Apart.append_right]
    refine ⟨aD₂, ?_⟩
    by_contra hc
    have : ∃ c ∈ J', G.Adj c t₂ := by
      by_contra! hc'
      refine hc fun c hcm y hy ↦ ?_
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨tJ c (by simp [hcm]), hc' c hcm⟩
    obtain ⟨L, c, M, rfl, hct, hL⟩ := List.exists_first this
    have hL' : G.Apart L (D₂ ++ [t₂]) := by
      rw [Apart.append_right]
      refine ⟨aD₂.mono (by simp +contextual) (fun _ h ↦ h), fun d hd y hy ↦ ?_⟩
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨tJ d (by simp [hd]), hL d hd⟩
    have hcD : G.Apart [c] D₂ := aD₂.mono (by simp) (fun _ h ↦ h)
    have e1 : L ++ c :: M ++ [e] = (L ++ [c]) ++ (M ++ [e]) := by simp
    have mL : ∀ v ∈ L ++ [c], v ∈ L ++ c :: M := by
      intro v hv; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
      tauto
    have UL : G.PathLink U (L ++ [c]) := ((e1 ▸ UJ).left_part (by simp)).1
    have := hG.ear (P₂ := D₂ ++ [t₂]) (P₃ := D₃ ++ [t₃]) (R' := U ++ L) (j := c) S.pyr.i₂ S.pyr.i₃
      S.pyr.z₂ S.pyr.z₃ S.pyr.l₂₃ (by rw [List.append_assoc]; exact UL.glue iU (e1 ▸ iJ).left)
      (by rw [List.append_assoc]; exact zU.append_right (zJ.mono (fun _ h ↦ h) fun v hv ↦
        List.mem_append_left _ (mL v hv))) (by simp [hU0])
      (by rw [Apart.append_left]; exact ⟨UP₂, hL'⟩)
      (by
        rw [List.append_assoc, Apart.append_left]
        refine ⟨UP₃, Apart.append_right.2 ⟨aD₃.mono mL (fun _ h ↦ h), ht'.1.mono mL (fun _ h ↦ h)⟩⟩)
      ⟨t₂, by simp, hct⟩ (cP c (by simp) fun h ↦ (hcD c (by simp) c h).1 rfl)
    rcases this with ⟨x, Q, h1, h2, h3⟩ | ⟨A, u, w, B', h1, h2, h3, h4, h5, -⟩
    · obtain ⟨x₂, E₂, hE₂⟩ := List.exists_cons_of_ne_nil S.ne₂
      rw [hE₂, List.cons_append, List.cons_eq_cons] at h1
      exact (hcD c (by simp) x (by rw [hE₂, h1.1]; simp)).2 h2
    · refine (hcD c (by simp) u ?_).2 h2
      obtain ⟨T, e, hT⟩ := List.exists_snoc (l := w :: B') (by simp)
      have : D₂ ++ [t₂] = (A ++ [u] ++ T) ++ [e] := by
        rw [List.append_assoc (A ++ [u]), ← hT]; simpa using h1
      rw [(List.append_inj' this rfl).1]; simp
  rw [Apart.append_left]
  refine ⟨aJ', ?_⟩
  by_contra hc
  have h2 : ∃ v ∈ D₂ ++ [t₂], G.Adj e v := by
    by_contra! hc'
    refine hc fun c hcm y hy ↦ ?_
    obtain rfl := List.mem_singleton.1 hcm
    exact ⟨by rintro rfl; exact cP c (by simp) n₂ hy, hc' y hy⟩
  exact hG.no_double_contact (P₂ := D₂ ++ [t₂]) (T₃ := D₃) (t₃ := t₃)
    (R := U ++ J') (r := e) S.pyr.i₂
    S.pyr.i₃ S.pyr.z₂ S.pyr.z₃ S.pyr.l₂₃ (by rw [List.append_assoc]; exact UJ.glue iU iJ)
    (by rw [List.append_assoc]; exact zU.append_right zJ) (by simp [hU0])
    (by rw [Apart.append_left]; exact ⟨UP₂, aJ'⟩)
    (by rw [Apart.append_left]; exact ⟨(Apart.append_right.1 UP₃).1, aD₃⟩) h2 he
    (cP e (by simp) n₂) n₃

/-- A path in `W` apart from `t₁` from `D₂` to `D₃`: only its first vertex touches `D₂` and only its
last vertex touches `D₃`. -/
private structure _root_.SimpleGraph.IsLinkPath (G : SimpleGraph V) (W : Set V) (D₂ D₃ : List V)
    (t₁ : V) (J : List V) : Prop where
  iJ : G.IndList J
  sub : ∀ v ∈ J, v ∈ W
  first : ∃ j K, J = j :: K ∧ (∃ v ∈ D₂, G.Adj j v) ∧ G.Apart K D₂
  last : ∃ J' j, J = J' ++ [j] ∧ (∃ v ∈ D₃, G.Adj j v) ∧ G.Apart J' D₃
  n₂ : ∀ v ∈ J, v ∉ D₂
  n₃ : ∀ v ∈ J, v ∉ D₃
  ht : G.Apart J [t₁]

private theorem _root_.SimpleGraph.IsLinkPath.reverse {J : List V} (B : G.IsLinkPath W D₂ D₃ t₁ J) :
    G.IsLinkPath W D₃ D₂ t₁ J.reverse where
  iJ := B.iJ.reverse
  sub := by simpa using B.sub
  first := by
    obtain ⟨J', j, rfl, h1, h2⟩ := B.last
    exact ⟨j, J'.reverse, by simp, h1, by simpa using h2⟩
  last := by
    obtain ⟨j, K, rfl, h1, h2⟩ := B.first
    exact ⟨K.reverse, j, by simp, h1, by simpa using h2⟩
  n₂ := by simpa using B.n₃
  n₃ := by simpa using B.n₂
  ht := by simpa using B.ht

/- A path in `W` apart from `t₁` which touches `D₂` exactly at its first vertex, and does not touch
`D₃` before its last vertex. -/
structure _root_.SimpleGraph.IsLinkStart (G : SimpleGraph V) (W : Set V) (D₂ D₃ : List V) (t₁ : V)
    (J : List V) : Prop where
  iJ : G.IndList J
  sub : ∀ v ∈ J, v ∈ W
  first : ∃ j K, J = j :: K ∧ (∃ v ∈ D₂, G.Adj j v) ∧ G.Apart K D₂
  init₃ : ∀ J' j, J = J' ++ [j] → G.Apart J' D₃
  n₂ : ∀ v ∈ J, v ∉ D₂
  n₃ : ∀ v ∈ J, v ∉ D₃
  ht : G.Apart J [t₁]

private theorem _root_.SimpleGraph.IsLinkPath.start {J : List V} (B : G.IsLinkPath W D₂ D₃ t₁ J) :
    G.IsLinkStart W D₂ D₃ t₁ J where
  iJ := B.iJ
  sub := B.sub
  first := B.first
  init₃ := by
    intro J' j h
    obtain ⟨J'', j', h', -, h3⟩ := B.last
    rwa [(List.append_inj' (h.symm.trans h') rfl).1]
  n₂ := B.n₂
  n₃ := B.n₃
  ht := B.ht

/-- Up to the first vertex touching `D`, an induced path starting outside `D` avoids `D`. -/
private theorem _root_.SimpleGraph.IndList.notMem_of_first {j g : V} {K L M D : List V}
    (iJ : G.IndList (j :: K)) (h : j :: K = L ++ g :: M) (hL : ∀ v ∈ L, ∀ d ∈ D, ¬ G.Adj v d)
    (hj : j ∉ D) : ∀ v ∈ L ++ [g], v ∉ D := by
  intro v hv hvD
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hv
  have h' : j :: K = X ++ v :: (Y ++ M) := by
    rw [h, show L ++ g :: M = (L ++ [g]) ++ M by simp, hXY]; simp
  rcases List.eq_nil_or_concat X with rfl | ⟨X', y, rfl⟩
  · rw [List.nil_append, List.cons_eq_cons] at h'
    exact hj (h'.1 ▸ hvD)
  · rw [List.concat_eq_append] at h' hXY
    have hyv : G.Adj y v := by
      rw [h', List.append_assoc, List.singleton_append] at iJ
      exact iJ.apart_of_append.2.2
    have hy : y ∈ L := by
      obtain ⟨T, e, hT⟩ := List.exists_snoc (l := v :: Y) (by simp)
      have : L ++ [g] = (X' ++ [y] ++ T) ++ [e] := by rw [hXY, hT]; simp
      rw [(List.append_inj' this rfl).1]; simp
    exact hL y hy v hvD hyv

/- The part of a path after its last neighbour of `x`. -/
theorem _root_.SimpleGraph.IndList.exists_last_contact {x s : V} {X : List V}
    (iX : G.IndList (X ++ [s])) (hx : x ∉ X ++ [s]) (h : ∃ v ∈ X ++ [s], G.Adj v x) :
    ∃ X₁ M, X = X₁ ++ M ∧ G.IndList (M ++ [s]) ∧ G.PathLink [x] (M ++ [s]) := by
  obtain ⟨X₁, v, X₂, h1, h2, h3⟩ := List.exists_last h
  obtain ⟨M, e, hM⟩ := List.exists_snoc (l := v :: X₂) (by simp)
  have h4 : X ++ [s] = (X₁ ++ M) ++ [e] := by rw [h1, hM]; simp
  obtain ⟨h5, h6⟩ := List.append_inj' h4 rfl
  obtain rfl : s = e := by simpa using h6
  refine ⟨X₁, M, h5, ?_, ?_⟩
  · rw [h4, List.append_assoc] at iX; exact iX.right
  · rw [← hM, PathLink.singleton_iff]
    refine ⟨h2.symm, fun c hc w hw ↦ ?_⟩
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨by rintro rfl; exact hx (by rw [h1]; simp [hw]), fun h' ↦ h3 w hw h'.symm⟩

/-- The insides of two legs are not joined by a path apart from the third leg, except perhaps from
its first vertex. -/
private theorem crossing (hG : G.EvenHoleFree) {x₁ x₂ x₃ : V} {E₁ E₂ E₃ : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃) {J : List V}
    (iJ : G.IndList J) (JW : ∀ v ∈ J, v ∈ W) (a₃ : G.Apart J (E₃ ++ [t₃]))
    (first : ∃ j K, J = j :: K ∧ (∃ v ∈ E₁, G.Adj j v) ∧ G.Apart K E₁)
    (last : ∃ J' j, J = J' ++ [j] ∧ (∃ v ∈ E₂, G.Adj j v) ∧ G.Apart J' E₂) (n₁ : ∀ v ∈ J, v ∉ E₁)
    (n₂ : ∀ v ∈ J, v ∉ E₂) : False :=
  IsCrossing.false hG (z := z) (x₁ := x₁) (t₁ := t₁) (x₂ := x₂) (t₂ := t₂) (x₃ := x₃) (M₁ := E₁)
    (M₂ := E₂) (N := E₃ ++ [t₃]) (J := J) ⟨S.pyr.i₁, S.pyr.i₂, S.pyr.i₃, iJ, S.pyr.z₁, S.pyr.z₂,
      S.pyr.z₃, S.pyr.l₁₂, S.pyr.l₁₃, S.pyr.l₂₃, S.apart_z JW, a₃, fun h ↦ by simp at h, first,
      by obtain ⟨J', j, h⟩ := last; exact ⟨j, J', h⟩, n₁, n₂⟩

/- Let a path as in `IsLinkStart` touch `D₁`. Then there is an arrow from the second leg to the
first one, or the first vertex `e` of the path touching `D₁` touches the first leg only in its first
vertex. In the second case the part of the path up to `e` is apart from the rest of the first leg
and from the third leg, and touches the second leg only at its first vertex, exactly in an edge. -/
theorem from_left (hG : G.EvenHoleFree) (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃) {J : List V}
    (B : G.IsLinkStart W D₂ D₃ t₁ J) (h : ¬ G.Apart J D₁) :
    G.LegArrow W (D₂ ++ [t₂]) (D₁ ++ [t₁]) (D₃ ++ [t₃]) ∨ ∃ J₀ e J₁ x E, J = J₀ ++ e :: J₁ ∧
      D₁ = x :: E ∧ G.Adj e x ∧ (∀ v ∈ J₀ ++ [e], v ∉ D₁) ∧ G.Apart J₀ D₁ ∧
      G.Apart (J₀ ++ [e]) (E ++ [t₁]) ∧ G.Apart (J₀ ++ [e]) (D₃ ++ [t₃]) ∧
      (∃ u ∈ D₂.tail, ∃ v ∈ J₀ ++ [e], G.Adj v u) ∧ ∃ c K₀, J₀ ++ [e] = c :: K₀ ∧
        G.Apart K₀ (D₂ ++ [t₂]) ∧ ∃ A u w B, D₂ ++ [t₂] = A ++ u :: w :: B ∧ G.Adj c u ∧ G.Adj c w ∧
          G.Apart [c] A ∧ G.Apart [c] B := by
  obtain ⟨j₁, K, hJ₁, h₁, hK⟩ := B.first
  obtain ⟨J', j, hJ'⟩ := List.exists_snoc (l := J) (by rw [hJ₁]; simp)
  have aJ' := B.init₃ J' j hJ'
  have h12 := S.apart₁₂
  have hj₁D : j₁ ∉ D₁ := by
    intro hj
    obtain ⟨v, hv, h⟩ := h₁
    exact (h12.1 j₁ hj v (by simp [hv])).2 h
  have touch : ∃ v ∈ J, ∃ d ∈ D₁, G.Adj v d := by
    by_contra! hc
    refine h fun v hv d hd ↦ ⟨?_, hc v hv d hd⟩
    rintro rfl
    have := B.iJ
    obtain ⟨X, g, hX⟩ := List.exists_snoc (l := J) (by rw [hJ₁]; simp)
    refine IndList.notMem_of_first (L := X) (g := g) (M := []) (hJ₁ ▸ B.iJ) (by rw [← hJ₁, hX])
      (fun w hw ↦ hc w (by rw [hX]; simp [hw])) hj₁D v (by rw [← hX]; exact hv) hd
  obtain ⟨J₀, e, J₁, hJ, he, hJ₀⟩ := List.exists_first touch
  have nD : ∀ v ∈ J₀ ++ [e], v ∉ D₁ := IndList.notMem_of_first (hJ₁ ▸ B.iJ) (by rw [← hJ₁, hJ])
    (fun v hv d hd h ↦ hJ₀ v hv ⟨d, hd, h⟩) hj₁D
  have aJ₀ : G.Apart J₀ D₁ := fun v hv d hd ↦
    ⟨by rintro rfl; exact nD v (by simp [hv]) hd, fun h ↦ hJ₀ v hv ⟨d, hd, h⟩⟩
  have m₀ : ∀ v ∈ J₀ ++ [e], v ∈ J := by
    intro v hv; rw [hJ]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto
  have i₀ : G.IndList (J₀ ++ [e]) := by
    have := B.iJ
    rw [hJ, show J₀ ++ e :: J₁ = (J₀ ++ [e]) ++ J₁ by simp] at this
    exact this.left
  have J₀3 : G.Apart J₀ D₃ := by
    refine aJ'.mono (fun v hv ↦ ?_) (fun _ h ↦ h)
    obtain ⟨T, f, hT⟩ := List.exists_snoc (l := e :: J₁) (by simp)
    have : J' ++ [j] = (J₀ ++ T) ++ [f] := by rw [← hJ', hJ, hT]; simp
    rw [(List.append_inj' this rfl).1]; simp [hv]
  have first : ∃ j K, J₀ ++ [e] = j :: K ∧ (∃ v ∈ D₂, G.Adj j v) ∧ G.Apart K D₂ := by
    cases J₀ with
    | nil =>
      rw [hJ, List.nil_append, List.cons_eq_cons] at hJ₁
      exact ⟨e, [], rfl, hJ₁.1 ▸ h₁, by simp⟩
    | cons c J₀ =>
      rw [hJ, List.cons_append, List.cons_eq_cons] at hJ₁
      refine ⟨c, J₀ ++ [e], rfl, hJ₁.1 ▸ h₁, hK.mono (fun v hv ↦ ?_) (fun _ h ↦ h)⟩
      rw [← hJ₁.2]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto
  have a₃ : G.Apart (J₀ ++ [e]) (D₃ ++ [t₃]) :=
    S.rotate.bridge_tip hG i₀ (fun v hv ↦ B.sub v (m₀ v hv))
    first (fun v hv ↦ B.n₂ v (m₀ v hv)) (B.n₃ e (m₀ e (by simp))) (nD e (by simp)) J₀3 aJ₀ he
    (B.ht.mono m₀ (fun _ h ↦ h))
  have LB : G.IsLegBridge W D₂ D₁ (D₃ ++ [t₃]) (J₀ ++ [e]) :=
    ⟨i₀, fun v hv ↦ B.sub v (m₀ v hv), first, ⟨J₀, e, rfl, he, aJ₀⟩, fun v hv ↦ B.n₂ v (m₀ v hv),
    nD, a₃⟩
  rcases S.swap.arrow_of_bridge hG LB with ⟨h1, -, -⟩ | ⟨h1, h2, h3⟩
  · exact .inl h1
  · obtain ⟨x, E, hE⟩ := List.exists_cons_of_ne_nil S.ne₁
    refine .inr ⟨J₀, e, J₁, x, E, hJ, hE, ?_, nD, aJ₀, by simpa [hE] using h2, a₃, h3, ?_⟩
    · obtain ⟨d, hd, hed⟩ := he
      rw [hE] at hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hed
      · exact absurd hed (h2 e (by simp) d (by simp [hE, hd])).2
    · obtain ⟨K', c, h4, h5, h6⟩ := S.side hG LB.reverse
      have h7 : J₀ ++ [e] = c :: K'.reverse := by
        have := congrArg List.reverse h4; simpa using this
      refine ⟨c, K'.reverse, h7, Apart.reverse_left.2 h5, ?_⟩
      rcases h6 with ⟨y, Q, h8, h9, h10⟩ | ⟨A, u, w, B', h8, h9, h10, h11, h12, -⟩
      · obtain ⟨u, hu, v, hv, hvu⟩ := h3
        obtain ⟨y', E', hE'⟩ := List.exists_cons_of_ne_nil S.ne₂
        rw [hE', List.tail_cons] at hu
        rw [hE', List.cons_append, List.cons_eq_cons] at h8
        have huQ : u ∈ Q := by rw [← h8.2]; exact List.mem_append_left _ hu
        rw [h7] at hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact absurd hvu (h10 v (by simp) u huQ).2
        · exact absurd hvu (h5 v (List.mem_reverse.1 hv) u (by
            rw [hE']; exact List.mem_append_left _ (List.mem_cons_of_mem _ hu))).2
      · exact ⟨A, u, w, B', h8, h9, h10, h11, h12⟩

/-- The part `c :: L ++ [g]` of a path avoiding the closed neighbourhood of `t₁`: it starts at the
second leg, passes a neighbour `e` of `x₁`, and `g` is its first vertex touching the rest of the
first leg or the third leg. -/
private structure _root_.SimpleGraph.IsInnerPart (G : SimpleGraph V) (W : Set V)
    (x₁ t₁ x₂ t₂ x₃ t₃ : V) (E₁ E₂ E₃ : List V) (c : V) (L : List V) (g : V) : Prop where
  iLg : G.IndList (c :: L ++ [g])
  sub : ∀ v ∈ c :: L ++ [g], v ∈ W
  aE₁ : G.Apart (c :: L) E₁
  aP₃ : G.Apart (c :: L) (x₃ :: E₃ ++ [t₃])
  ht : G.Apart (c :: L ++ [g]) [t₁]
  tail₂ : G.Apart (L ++ [g]) (x₂ :: E₂)
  hc : ∃ u ∈ E₂, G.Adj c u
  n₁ : ∀ v ∈ c :: L ++ [g], v ∉ x₁ :: E₁
  n₂ : ∀ v ∈ c :: L ++ [g], v ∉ x₂ :: E₂ ++ [t₂]
  n₃ : ∀ v ∈ c :: L ++ [g], v ∉ x₃ :: E₃ ++ [t₃]
  he : ∃ e ∈ c :: L, G.Adj e x₁
  hg : ∃ d ∈ E₁ ++ (x₃ :: E₃ ++ [t₃]), G.Adj g d
  in₃ : (∃ d ∈ x₃ :: E₃, G.Adj g d) → ∃ u ∈ E₃, G.Adj g u

section Inner

variable {x₁ x₂ x₃ c g : V} {E₁ E₂ E₃ L : List V}

private theorem inner_first (I : G.IsInnerPart W x₁ t₁ x₂ t₂ x₃ t₃ E₁ E₂ E₃ c L g) :
    ∃ j K, c :: L ++ [g] = j :: K ∧ (∃ v ∈ E₂, G.Adj j v) ∧ G.Apart K E₂ :=
  ⟨c, L ++ [g], rfl, I.hc, I.tail₂.mono (fun _ h ↦ h) fun _ h ↦ List.mem_cons_of_mem _ h⟩

/-- The vertex `g` touches the rest of the first leg. -/
private theorem inner_touch (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (I : G.IsInnerPart W x₁ t₁ x₂ t₂ x₃ t₃ E₁ E₂ E₃ c L g) : ∃ d ∈ E₁, G.Adj g d := by
  by_contra! hE
  have gg : g ∈ c :: L ++ [g] := by simp
  have gE₁ : G.Apart [g] (E₁ ++ [t₁]) := by
    rw [Apart.append_right]
    refine ⟨fun a ha d hd ↦ ?_, I.ht.mono (fun v hv ↦ List.mem_singleton.1 hv ▸ gg) (fun _ h ↦ h)⟩
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨by rintro rfl; exact I.n₁ a gg (List.mem_cons_of_mem _ hd), hE d hd⟩
  have LE₁ : G.Apart (c :: L ++ [g]) (E₁ ++ [t₁]) := by
    rw [Apart.append_left]
    exact ⟨Apart.append_right.2 ⟨I.aE₁, (Apart.append_left.1 I.ht).1⟩, gE₁⟩
  by_cases hD : ∃ d ∈ x₃ :: E₃, G.Adj g d
  · exact S.rotate.crossing hG I.iLg I.sub LE₁ (inner_first I) ⟨c :: L, g, rfl, I.in₃ hD,
      I.aP₃.mono (fun _ h ↦ h) fun _ h ↦ List.mem_append_left _ (List.mem_cons_of_mem _ h)⟩
      (fun v hv h ↦ I.n₂ v hv (List.mem_append_left _ (List.mem_cons_of_mem _ h)))
      (fun v hv h ↦ I.n₃ v hv (List.mem_append_left _ (List.mem_cons_of_mem _ h)))
  · push Not at hD
    have gt₃ : G.Adj g t₃ := by
      obtain ⟨d, hd, h⟩ := I.hg
      rcases List.mem_append.1 hd with hd | hd
      · exact absurd h (hE d hd)
      · rcases List.mem_append.1 hd with hd | hd
        · exact absurd h (hD d hd)
        · exact List.mem_singleton.1 hd ▸ h
    obtain ⟨e, he, hex⟩ := I.he
    obtain ⟨X₁, N, hX, iN, xN⟩ := I.iLg.exists_last_contact
      (fun h ↦ I.n₁ x₁ h List.mem_cons_self) ⟨e, List.mem_append_left _ he, hex⟩
    have mN : ∀ v ∈ N, v ∈ c :: L := fun v hv ↦ by rw [hX]; exact List.mem_append_right _ hv
    have mN' : ∀ v ∈ N ++ [g], v ∈ c :: L ++ [g] := by
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      exacts [List.mem_append_left _ (mN v hv), List.mem_append_right _ hv]
    have S' := S.rotate.rotate
    have a₃ := Apart.append_right.1 I.aP₃
    refine hG.no_other_end (z := z) (x := x₁) (t := t₃) (P := x₃ :: E₃) (Q := N ++ [g])
      (N := E₁ ++ [t₁]) S'.pyr.i₁ S'.pyr.i₂ iN S'.pyr.z₁ S'.pyr.z₂ S'.pyr.l₁₂ xN
      ⟨N, g, t₃, [], rfl, rfl, gt₃, a₃.2.mono mN (fun _ h ↦ h), by simp⟩ ?_
      (LE₁.mono mN' (fun _ h ↦ h))
      (S.apart_z fun v hv ↦ I.sub v (mN' v hv)) (S.apart₁₃.1.symm.mono (fun _ h ↦ h)
        (fun v hv ↦ List.mem_singleton.1 hv ▸ List.mem_cons_self))
    rw [Apart.append_left]
    refine ⟨a₃.1.mono mN (fun _ h ↦ h), fun a ha d hd ↦ ?_⟩
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨by rintro rfl; exact I.n₃ a gg (List.mem_append_left _ hd), hD d hd⟩

/-- The vertex `g` does not touch the third leg before the triangle. -/
private theorem inner_apart (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (I : G.IsInnerPart W x₁ t₁ x₂ t₂ x₃ t₃ E₁ E₂ E₃ c L g) : ∀ d ∈ x₃ :: E₃, ¬ G.Adj g d := by
  intro d hd hgd
  have gg : g ∈ c :: L ++ [g] := by simp
  have hE := inner_touch hG S I
  obtain ⟨d', hd', hgd'⟩ := hE
  obtain ⟨U, hU0, iU, zU, hUD, Ug, -⟩ := exists_upper_part (K := []) S.pyr.i₁ S.pyr.z₁
    ⟨d', List.mem_cons_of_mem _ hd', hgd'⟩ (I.n₁ g gg) (by simp)
  have gW : ∀ v ∈ [g], v ∈ W := fun v hv ↦ I.sub v (List.mem_singleton.1 hv ▸ gg)
  have gP₂ : G.Apart [g] (E₂ ++ [t₂]) := by
    rintro a ha v hv
    obtain rfl := List.mem_singleton.1 ha
    refine ⟨by rintro rfl; exact I.n₂ a gg (List.mem_cons_of_mem _ hv), fun h ↦ ?_⟩
    exact hG.no_double_contact (z := z) (P₂ := x₂ :: E₂ ++ [t₂])
      (T₃ := x₃ :: E₃) (t₃ := t₃) (R := U)
      (r := a) S.pyr.i₂ S.pyr.i₃ S.pyr.z₂ S.pyr.z₃ S.pyr.l₂₃ (Ug.glue iU trivial)
      (zU.append_right (S.apart_z gW)) hU0 (S.apart₁₂.1.mono hUD (fun _ h ↦ h))
      (S.apart₁₃.1.mono hUD fun _ h ↦ List.mem_append_left _ h) ⟨v, List.mem_cons_of_mem _ hv, h⟩
      ⟨d, hd, hgd⟩ (I.n₂ a gg) fun h ↦ I.n₃ a gg (List.mem_append_left _ h)
  exact S.swap'.crossing hG (J := [g]) trivial gW gP₂ ⟨g, [], rfl, ⟨d', hd', hgd'⟩, by simp⟩
    ⟨[], g, rfl, I.in₃ ⟨d, hd, hgd⟩, by simp⟩
    (fun v hv h ↦ I.n₁ g gg (List.mem_cons_of_mem _ (List.mem_singleton.1 hv ▸ h)))
    (fun v hv h ↦ I.n₃ g gg (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_singleton.1 hv ▸ h))))

/-- If only the last vertex `h` of `K ++ [h]` touches `E ++ [t]`, and only in `t`, then `h t` is the
only edge between the two lists. -/
private theorem inner_link {t : V} {E : List V} {K : List V} {h : V} (hK : G.Apart K (E ++ [t]))
    (hh : G.Adj h t) (hE : G.Apart [h] E) : G.PathLink (K ++ [h]) (E ++ [t]).reverse :=
  ⟨K, h, t, E.reverse, rfl, by simp, hh, hK.mono (fun _ h ↦ h) (fun v hv ↦ by
    rcases List.mem_cons.1 hv with rfl | hv
    exacts [List.mem_append_right _ (List.mem_singleton.2 rfl), List.mem_append_left _
      (List.mem_reverse.1 hv)]), Apart.reverse_right.2 hE⟩

/-- Let `c` touch the second leg exactly in an edge, and let no vertex after `c`, up to some
neighbour `e` of `x₁`, touch `t₂`. If the second leg has an even number of vertices, then no vertex
between `c` and `g` touches `t₂`. -/
private theorem inner_tip (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (I : G.IsInnerPart W x₁ t₁ x₂ t₂ x₃ t₃ E₁ E₂ E₃ c L g)
    (hX : ∃ X e Y, c :: L = X ++ e :: Y ∧ G.Adj e x₁ ∧ G.Apart (X ++ [e]).tail [t₂])
    (hc : ∃ A u w B, x₂ :: E₂ ++ [t₂] = A ++ u :: w :: B ∧ G.Adj c u ∧ G.Adj c w ∧ G.Apart [c] A ∧
      G.Apart [c] B) (h2 : Even (x₂ :: E₂ ++ [t₂]).length) : G.Apart L [t₂] := by
  by_contra hcon
  have tn : ∀ v ∈ L, v ≠ t₂ := by
    rintro v hv rfl
    exact I.n₂ v (List.mem_append_left _ (List.mem_cons_of_mem _ hv))
      (List.mem_append_right _ (List.mem_singleton.2 rfl))
  have : ∃ s ∈ L, G.Adj s t₂ := by
    by_contra! hc'
    refine hcon fun v hv y hy ↦ ?_
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨tn v hv, hc' v hv⟩
  obtain ⟨Y₀, s, Y₁, rfl, hst, hY₀⟩ := List.exists_first this
  have aY₀ : G.Apart Y₀ [t₂] := by
    intro v hv y hy
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨tn v (List.mem_append_left _ hv), hY₀ v hv⟩
  obtain ⟨X, e, Y, h1, hex, haX⟩ := hX
  -- the contact with `x₁` comes before `s`
  have he : e ∈ c :: Y₀ := by
    have h1' : (c :: Y₀) ++ (s :: Y₁) = X ++ (e :: Y) := by simpa using h1
    have bad : ∀ a', X = (c :: Y₀) ++ a' → s ∈ a' ++ [e] → False := by
      rintro a' rfl hs
      exact (haX s (by
        rw [List.append_assoc, List.cons_append, List.tail_cons]
        exact List.mem_append_right _ hs) t₂ (List.mem_singleton.2 rfl)).2 hst
    rcases List.append_eq_append_iff.1 h1' with ⟨a', h6, h7⟩ | ⟨c', h6, h7⟩
    · refine (bad a' h6 ?_).elim
      cases a' with
      | nil => rw [List.nil_append, List.cons_eq_cons] at h7; simp [h7.1]
      | cons d a' => rw [List.cons_append, List.cons_eq_cons] at h7; simp [h7.1]
    · cases c' with
      | nil =>
        rw [List.nil_append, List.cons_eq_cons] at h7
        exact (bad [] (by simpa using h6.symm) (by simp [h7.1])).elim
      | cons d c' =>
        rw [List.cons_append, List.cons_eq_cons] at h7
        rw [h6, h7.1]; exact List.mem_append_right _ List.mem_cons_self
  have e2 : c :: (Y₀ ++ s :: Y₁) ++ [g] = ((c :: Y₀) ++ [s]) ++ (Y₁ ++ [g]) := by simp
  have iYs : G.IndList ((c :: Y₀) ++ [s]) := (e2 ▸ I.iLg).left
  have m : ∀ v ∈ (c :: Y₀) ++ [s], v ∈ c :: (Y₀ ++ s :: Y₁) := by
    intro v hv
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv ⊢
    tauto
  have m' : ∀ v ∈ (c :: Y₀) ++ [s], v ∈ c :: (Y₀ ++ s :: Y₁) ++ [g] := fun v hv ↦
    List.mem_append_left _ (m v hv)
  have t2 : G.Apart (Y₀ ++ [s]) (x₂ :: E₂) := I.tail₂.mono (fun v hv ↦ by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv ⊢
    tauto) fun _ h ↦ h
  obtain ⟨X₁, N, hN, iN, xN⟩ :=
    iYs.exists_last_contact (fun h ↦ I.n₁ x₁ (m' _ h) List.mem_cons_self)
    ⟨e, List.mem_append_left _ he, hex⟩
  cases X₁ with
  | cons a X₁ =>
    rw [List.cons_append, List.cons_eq_cons] at hN
    obtain ⟨rfl, hN⟩ := hN
    have mN : ∀ v ∈ N, v ∈ Y₀ := fun v hv ↦ by rw [hN]; exact List.mem_append_right _ hv
    have mN' : ∀ v ∈ N ++ [s], v ∈ Y₀ ++ [s] := by
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      exacts [List.mem_append_left _ (mN v hv), List.mem_append_right _ hv]
    have mN2 : ∀ v ∈ N ++ [s], v ∈ (c :: Y₀) ++ [s] := fun v hv ↦ List.mem_cons_of_mem _ (mN' v hv)
    refine hG.no_other_end (z := z) (x := x₁) (t := t₂) (P := x₂ :: E₂) (Q := N ++ [s])
      (N := E₁ ++ [t₁]) S.swap.pyr.i₁ S.swap.pyr.i₂ iN S.swap.pyr.z₁ S.swap.pyr.z₂ S.swap.pyr.l₁₂ xN
      ⟨N, s, t₂, [], rfl, rfl, hst, aY₀.mono mN (fun _ h ↦ h), by simp⟩ (t2.mono mN' (fun _ h ↦ h))
      (Apart.append_right.2 ⟨I.aE₁.mono (fun v hv ↦ m v (mN2 v hv)) (fun _ h ↦ h),
        I.ht.mono (fun v hv ↦ m' v (mN2 v hv)) (fun _ h ↦ h)⟩)
      (S.apart_z fun v hv ↦ I.sub v (m' v (mN2 v hv))) (S.apart₁₂.1.symm.mono (fun _ h ↦ h)
        (fun v hv ↦ List.mem_singleton.1 hv ▸ List.mem_cons_self))
  | nil =>
    rw [List.nil_append] at hN
    subst hN
    obtain ⟨A, u, w, B, hP, hcu, hcw, hcA, hcB⟩ := hc
    have e₂ : x₂ :: E₂ ++ [t₂] = (A ++ [u]) ++ (w :: B) := by rw [hP]; simp
    obtain ⟨-, -, -, zx₁, -⟩ := S.leg
    have i₂ := S.pyr.i₂
    have z₂ := S.pyr.z₂
    rw [e₂] at i₂ z₂
    have mA : ∀ v ∈ A ++ [u], v ∈ x₂ :: E₂ ++ [t₂] := fun v hv ↦ by
      rw [e₂]; exact List.mem_append_left _ hv
    have x₁P₂ : G.Apart [x₁] (x₂ :: E₂ ++ [t₂]) := S.apart₁₂.1.mono
      (fun v hv ↦ List.mem_singleton.1 hv ▸ List.mem_cons_self) (fun _ h ↦ h)
    have x₁P₃ : G.Apart [x₁] (x₃ :: E₃ ++ [t₃]) := S.apart₁₃.1.mono
      (fun v hv ↦ List.mem_singleton.1 hv ▸ List.mem_cons_self) (fun _ h ↦ h)
    have zx : G.PathLink [z] [x₁] := by
      have := S.pyr.z₁
      exact (PathLink.left_part (B := [x₁]) (C := E₁ ++ [t₁]) (by simpa using this) (by simp)).1
    have izx : G.IndList ([z] ++ [x₁]) := zx.glue trivial trivial
    have zY : G.Apart [z] ((c :: Y₀) ++ [s]) := S.apart_z fun v hv ↦ I.sub v (m' v hv)
    have o1 := hG.odd_cycle (A := [z] ++ [x₁]) izx (B := [c]) trivial (C := (A ++ [u]).reverse)
      i₂.left.reverse
      (PathLink.append_left (PathLink.singleton_iff.2 ⟨(PathLink.singleton_iff.1 xN).1, by simp⟩)
        (zY.mono (fun _ h ↦ h) (by simp)))
      ⟨[], c, u, A.reverse, rfl, by simp, hcu, by simp, Apart.reverse_right.2 hcA⟩
      (PathLink.append_right (by simpa using (z₂.left_part (by simp)).1.reverse)
        (Apart.reverse_left.2 (x₁P₂.mono (fun _ h ↦ h) mA).symm))
    have e23 := hG.even_legs S.pyr.i₂ S.pyr.i₃ S.pyr.z₂ S.pyr.z₃ S.pyr.l₂₃
    obtain ⟨T, t, hT⟩ := List.exists_snoc (l := w :: B) (by simp)
    have hTt : x₂ :: E₂ = A ++ [u] ++ T ∧ t₂ = t := by
      have : (x₂ :: E₂) ++ [t₂] = (A ++ [u] ++ T) ++ [t] := by rw [e₂, hT]; simp
      have := List.append_inj' this rfl
      exact ⟨this.1, by simpa using this.2⟩
    obtain ⟨hT1, rfl⟩ := hTt
    cases B with
    | nil =>
      rw [hP] at h2
      rw [Nat.odd_iff] at o1
      rw [Nat.even_iff] at h2
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
        at o1 h2
      omega
    | cons b B =>
      have hct : G.Apart [c] [t₂] := by
        refine hcB.mono (fun _ h ↦ h) fun v hv ↦ ?_
        obtain rfl := List.mem_singleton.1 hv
        cases T with
        | nil => simp at hT
        | cons a T => rw [List.cons_append, List.cons_eq_cons] at hT; rw [hT.2]; simp
      have hYs : G.PathLink (Y₀ ++ [s]) (w :: b :: B).reverse := by
        rw [hT]
        refine inner_link ?_ hst ((t2.mono (fun v hv ↦ List.mem_append_right _ hv) fun v hv ↦ ?_))
        · rw [Apart.append_right]
          exact ⟨t2.mono (fun _ h ↦ List.mem_append_left _ h) fun v hv ↦ by
            rw [hT1]; exact List.mem_append_right _ hv, aY₀⟩
        · rw [hT1]; exact List.mem_append_right _ hv
      have o2 :=
        hG.odd_cycle (A := [c]) trivial (B := Y₀ ++ [s]) iYs.tail (C := (w :: b :: B).reverse)
        i₂.right.reverse (PathLink.of_append (A := [c]) iYs (by simp) (by simp)) hYs
        ⟨(b :: B).reverse, w, c, [], by simp, rfl, hcw.symm, Apart.reverse_left.2 hcB.symm, by simp⟩
      have P₃z : G.PathLink (x₃ :: E₃ ++ [t₃]).reverse [z] := by simpa using S.pyr.z₃.reverse
      have h23 := S.rotate.apart₁₂
      have t₂P₃ : G.PathLink [t₂] (x₃ :: E₃ ++ [t₃]).reverse := by
        exact inner_link (K := []) (by simp) h23.2.1 h23.2.2
      obtain ⟨-, -, -, -, zE₂, -⟩ := S.swap.leg
      have zt₂ : G.Apart [z] [t₂] := by
        obtain ⟨x, E, h, -, zE, -⟩ := S.swap.leg
        exact (Apart.append_right.1 zE).2
      have o3 := hG.odd_cycle (A := [z] ++ [x₁]) izx (B := (c :: Y₀) ++ [s]) iYs
        (C := [t₂] ++ (x₃ :: E₃ ++ [t₃]).reverse) (t₂P₃.glue trivial S.pyr.i₃.reverse)
        (xN.append_left zY) (PathLink.append_right ⟨c :: Y₀, s, t₂, [], rfl, rfl, hst, by
          rw [Apart.cons_left]; exact ⟨hct, aY₀⟩, by simp⟩
          (Apart.reverse_right.2 (I.aP₃.mono m (fun _ h ↦ h))))
        ((P₃z.append_right (Apart.reverse_left.2 x₁P₃.symm)).append_left (by
          rw [Apart.append_right]
          exact ⟨zt₂.symm, (x₁P₂.mono (fun _ h ↦ h) fun v hv ↦ List.mem_append_right _ hv).symm⟩))
      rw [hP] at h2 e23
      rw [Nat.odd_iff] at o1 o2 o3
      rw [Nat.even_iff] at h2 e23
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
        at o1 o2 o3 h2 e23
      omega

/-- The configuration `IsInnerPart` does not occur, if `c` touches the second leg exactly in an edge
and no vertex after `c`, up to some neighbour `e` of `x₁`, touches `t₂`. -/
private theorem inner_false (hG : G.EvenHoleFree)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (I : G.IsInnerPart W x₁ t₁ x₂ t₂ x₃ t₃ E₁ E₂ E₃ c L g)
    (hX : ∃ X e Y, c :: L = X ++ e :: Y ∧ G.Adj e x₁ ∧ G.Apart (X ++ [e]).tail [t₂])
    (hc : ∃ A u w B, x₂ :: E₂ ++ [t₂] = A ++ u :: w :: B ∧ G.Adj c u ∧ G.Adj c w ∧ G.Apart [c] A ∧
      G.Apart [c] B) : False := by
  have hE := inner_touch hG S I
  have hD := inner_apart hG S I
  have gg : g ∈ c :: L ++ [g] := by simp
  have gW : ∀ v ∈ [g], v ∈ W := fun v hv ↦ I.sub v (List.mem_singleton.1 hv ▸ gg)
  have zg := S.apart_z gW
  have gD₃ : G.Apart [g] (x₃ :: E₃) := by
    intro a ha d hd
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨by rintro rfl; exact I.n₃ a gg (List.mem_append_left _ hd), hD d hd⟩
  have gD₂ : G.Apart [g] (x₂ :: E₂) := (Apart.append_left.1 I.tail₂).2
  have h12 := S.apart₁₂
  have h13 := S.apart₁₃
  have h23 := S.rotate.apart₁₂
  have P₃z : G.PathLink (x₃ :: E₃ ++ [t₃]).reverse [z] := by simpa using S.pyr.z₃.reverse
  have e23 := hG.even_legs S.pyr.i₂ S.pyr.i₃ S.pyr.z₂ S.pyr.z₃ S.pyr.l₂₃
  by_cases gt₃ : G.Adj g t₃
  swap
  · refine S.swap.crossing hG I.iLg I.sub ?_ (inner_first I) ⟨c :: L, g, rfl, hE, I.aE₁⟩
      (fun v hv h ↦ I.n₂ v hv (List.mem_append_left _ (List.mem_cons_of_mem _ h)))
      (fun v hv h ↦ I.n₁ v hv (List.mem_cons_of_mem _ h))
    rw [Apart.append_left]
    refine ⟨I.aP₃.mono (fun _ h ↦ h) fun _ h ↦ List.mem_cons_of_mem _ h, Apart.append_right.2
      ⟨gD₃.mono (fun _ h ↦ h) fun _ h ↦ List.mem_cons_of_mem _ h, apart_singleton.2 ⟨?_, gt₃⟩⟩⟩
    rintro rfl
    exact I.n₃ g gg (List.mem_append_right _ (List.mem_singleton.2 rfl))
  obtain ⟨d, hd, hgd⟩ := hE
  obtain ⟨U, hU0, iU, zU, hUD, Ug, hUx⟩ := exists_upper_part (K := []) S.pyr.i₁ S.pyr.z₁
    ⟨d, List.mem_cons_of_mem _ hd, hgd⟩ (I.n₁ g gg) (by simp)
  have UP₂ : G.Apart U (x₂ :: E₂ ++ [t₂]) := h12.1.mono hUD (fun _ h ↦ h)
  have UP₃ : G.Apart U (x₃ :: E₃ ++ [t₃]) := h13.1.mono hUD (fun _ h ↦ h)
  have UgP₃ : G.PathLink (U ++ [g]) (x₃ :: E₃ ++ [t₃]).reverse := inner_link UP₃ gt₃ gD₃
  by_cases gt₂ : G.Adj g t₂
  swap
  · -- two holes through the third leg and through the second leg
    have gP₂ : G.Apart (x₂ :: E₂ ++ [t₂]) [g] := by
      rw [Apart.append_left]
      refine ⟨gD₂.symm, apart_singleton.2 ⟨?_, fun h ↦ gt₂ h.symm⟩⟩
      rintro rfl
      exact I.n₂ t₂ gg (List.mem_append_right _ (List.mem_singleton.2 rfl))
    have o1 := hG.odd_cycle (A := [z]) trivial (Ug.glue iU trivial) S.pyr.i₃.reverse
      (zU.append_right zg) UgP₃ P₃z
    have t₃g : G.PathLink [t₃] ([g] ++ U.reverse) :=
      PathLink.append_right (PathLink.singleton_iff.2 ⟨gt₃.symm, by simp⟩)
        (Apart.reverse_right.2 (UP₃.mono (fun _ h ↦ h) fun v hv ↦ List.mem_append_right _ hv).symm)
    have gU : G.PathLink [g] U.reverse := by simpa using Ug.reverse
    have zt₃ : G.Apart [z] [t₃] := by
      obtain ⟨x, E, h, -, zE, -⟩ := S.rotate.rotate.leg
      exact (Apart.append_right.1 zE).2
    have o2 := hG.odd_cycle (A := [z]) trivial S.pyr.i₂ (C := [t₃] ++ ([g] ++ U.reverse))
      (t₃g.glue trivial (gU.glue trivial iU.reverse)) S.pyr.z₂
      (PathLink.append_right ⟨x₂ :: E₂, t₂, t₃, [], rfl, rfl, h23.2.1, h23.1.mono (fun _ h ↦ h)
        fun v hv ↦ List.mem_append_right _ hv, by simp⟩
        (Apart.append_right.2 ⟨gP₂, Apart.reverse_right.2 UP₂.symm⟩))
      (PathLink.append_left (PathLink.append_left (by simpa using zU.reverse) zg.symm) zt₃.symm)
    rw [Nat.odd_iff] at o1 o2
    rw [Nat.even_iff] at e23
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
      at o1 o2 e23
    omega
  obtain ⟨e, he, hex⟩ := I.he
  have aP₃' := I.aP₃
  by_cases gx₁ : G.Adj g x₁
  swap
  · -- a path from `x₁` to the end `g` of the leg `U ++ [g]`
    obtain ⟨M', rfl⟩ := hUx x₁ E₁ rfl
    have hM : M' ≠ [] := by
      rintro rfl
      exact gx₁ (PathLink.singleton_iff.1 Ug).1.symm
    obtain ⟨L₀, l, hL⟩ := List.exists_snoc (l := c :: L) (by simp)
    have iL := I.iLg
    rw [hL] at iL
    obtain ⟨X₁, N, hN, iN, xN⟩ := iL.left.exists_last_contact
      (fun h ↦ I.n₁ x₁ (by rw [hL]; exact List.mem_append_left _ h) List.mem_cons_self)
      ⟨e, hL ▸ he, hex⟩
    have mN : ∀ v ∈ N ++ [l], v ∈ c :: L := fun v hv ↦ by
      rw [hL, hN]
      rcases List.mem_append.1 hv with hv | hv
      exacts [List.mem_append_left _ (List.mem_append_right _ hv), List.mem_append_right _ hv]
    refine hG.no_own_end (z := z) (x := x₁) (t := g) (M := M') (Q := N ++ [l])
      (L := x₃ :: E₃ ++ [t₃]) (Ug.glue iU trivial) S.pyr.i₃ iN (zU.append_right zg) S.pyr.z₃ UgP₃ xN
      ?_ ?_ (aP₃'.mono mN (fun _ h ↦ h))
      (S.apart_z fun v hv ↦ I.sub v (List.mem_append_left _ (mN v hv))) hM
    · have : G.PathLink (L₀ ++ [l]) [g] := PathLink.of_append iL (by simp) (by simp)
      rw [hN, List.append_assoc] at this
      exact (this.right_part (by simp)).1
    · refine I.aE₁.mono mN fun v hv ↦ ?_
      have hx : x₁ ∉ M' := by
        have := iU; exact this.head_notMem
      rcases List.mem_cons.1 (hUD v (List.mem_cons_of_mem _ hv)) with rfl | h
      exacts [absurd hv hx, h]
  · -- parity of the holes through the contact edge of `c`
    obtain ⟨-, -, -, zx₁, -⟩ := S.leg
    have zx : G.PathLink [z] [x₁] := by
      have := S.pyr.z₁
      exact (PathLink.left_part (B := [x₁]) (C := E₁ ++ [t₁]) (by simpa using this) (by simp)).1
    have x₁P₂ : G.Apart [x₁] (x₂ :: E₂ ++ [t₂]) := h12.1.mono
      (fun v hv ↦ List.mem_singleton.1 hv ▸ List.mem_cons_self) (fun _ h ↦ h)
    have gP₂ : G.PathLink [g] (x₂ :: E₂ ++ [t₂]).reverse := inner_link (K := []) (by simp) gt₂ gD₂
    have o0 := hG.odd_cycle (A := [z] ++ [x₁]) (zx.glue trivial trivial) (B := [g]) trivial
      S.pyr.i₂.reverse (PathLink.append_left (PathLink.singleton_iff.2 ⟨gx₁.symm, by simp⟩) zg) gP₂
      (PathLink.append_right (by simpa using S.pyr.z₂.reverse) (Apart.reverse_left.2 x₁P₂.symm))
    have h2 : Even (x₂ :: E₂ ++ [t₂]).length := by
      rw [Nat.odd_iff] at o0; rw [Nat.even_iff]
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at o0 ⊢
      omega
    have tip := inner_tip hG S I hX hc h2
    obtain ⟨A, u, w, B, hP, hcu, hcw, hcA, hcB⟩ := hc
    have e₂ : x₂ :: E₂ ++ [t₂] = (A ++ [u]) ++ (w :: B) := by rw [hP]; simp
    have i₂ := S.pyr.i₂
    have z₂ := S.pyr.z₂
    have l₂₃ := S.pyr.l₂₃
    rw [e₂] at i₂ z₂ l₂₃
    obtain ⟨T, t, hT⟩ := List.exists_snoc (l := w :: B) (by simp)
    have hTt : x₂ :: E₂ = A ++ [u] ++ T ∧ t₂ = t := by
      have : (x₂ :: E₂) ++ [t₂] = (A ++ [u] ++ T) ++ [t] := by rw [e₂, hT]; simp
      have := List.append_inj' this rfl
      exact ⟨this.1, by simpa using this.2⟩
    obtain ⟨hT1, rfl⟩ := hTt
    have mA : ∀ v ∈ A ++ [u], v ∈ x₂ :: E₂ := fun v hv ↦ by
      rw [hT1]; exact List.mem_append_left _ hv
    have mT : ∀ v ∈ T, v ∈ x₂ :: E₂ := fun v hv ↦ by rw [hT1]; exact List.mem_append_right _ hv
    have LP₂ : G.Apart L (x₂ :: E₂) := (Apart.append_left.1 I.tail₂).1
    have o1 :=
      hG.odd_cycle (A := [z] ++ (A ++ [u])) ((z₂.left_part (by simp)).1.glue trivial i₂.left)
      I.iLg S.pyr.i₃.reverse (PathLink.append_left ⟨A, u, c, L ++ [g], rfl, rfl, hcu.symm, by
        rw [Apart.cons_right]
        exact ⟨hcA.symm,
          (I.tail₂.mono (fun _ h ↦ h) fun v hv ↦ mA v (List.mem_append_left _ hv)).symm⟩,
        (I.tail₂.mono (fun _ h ↦ h) fun v hv ↦ mA v (List.mem_append_right _ hv)).symm⟩
        (S.apart_z I.sub)) (inner_link aP₃' gt₃ gD₃)
      (P₃z.append_right (l₂₃.right_part (by simp)).2.symm)
    have o2 := hG.odd_cycle (A := [c]) trivial (B := L ++ [g]) I.iLg.tail (C := (w :: B).reverse)
      i₂.right.reverse (PathLink.of_append (A := [c]) I.iLg (by simp) (by simp))
      (by
        rw [hT]
        exact inner_link (Apart.append_right.2 ⟨LP₂.mono (fun _ h ↦ h) mT, tip⟩) gt₂
          (gD₂.mono (fun _ h ↦ h) mT))
      ⟨B.reverse, w, c, [], by simp, rfl, hcw.symm, Apart.reverse_left.2 hcB.symm, by simp⟩
    rw [hP] at h2 e23
    rw [Nat.odd_iff] at o1 o2
    rw [Nat.even_iff] at h2 e23
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
      at o1 o2 h2 e23
    omega

end Inner

/- Let `J` be a path as in `IsLinkStart` whose vertices next to `x₃ :: E₃` are also next to `E₃`.
Suppose that up to a neighbour `e` of `x₁` it is apart from the rest of the first leg and from the
third leg, touches `E₂`, and touches the second leg only at its first vertex `c`, exactly in an
edge. Then no vertex of `J` touches the rest of the first leg or the third leg. -/
theorem no_inner (hG : G.EvenHoleFree) {x₁ x₂ x₃ e c : V} {E₁ E₂ E₃ J J₀ J₁ K₀ : List V}
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (B : G.IsLinkStart W (x₂ :: E₂) (x₃ :: E₃) t₁ J) (hJ : J = J₀ ++ e :: J₁) (hex : G.Adj e x₁)
    (aE : G.Apart (J₀ ++ [e]) (E₁ ++ [t₁])) (aP : G.Apart (J₀ ++ [e]) (x₃ :: E₃ ++ [t₃]))
    (hu₂ : ∃ u ∈ E₂, ∃ v ∈ J₀ ++ [e], G.Adj v u)
    (hu₃ : ∃ v ∈ J, ∃ d ∈ E₁ ++ (x₃ :: E₃ ++ [t₃]), G.Adj v d)
    (hin : ∀ v ∈ J, (∃ d ∈ x₃ :: E₃, G.Adj v d) → ∃ u ∈ E₃, G.Adj v u)
    (hc₀ : J₀ ++ [e] = c :: K₀) (hK₀ : G.Apart K₀ (x₂ :: E₂ ++ [t₂]))
    (hc : ∃ A u w B, x₂ :: E₂ ++ [t₂] = A ++ u :: w :: B ∧ G.Adj c u ∧ G.Adj c w ∧ G.Apart [c] A ∧
      G.Apart [c] B) : False := by
  obtain ⟨x, E, hxE, zx₁, -⟩ := S.leg
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
  have h12 := S.apart₁₂
  have h13 := S.apart₁₃
  obtain ⟨j₁, K, hJ₁, h₁, hK⟩ := B.first
  have m₀ : ∀ v ∈ J₀ ++ [e], v ∈ J := by
    intro v hv; rw [hJ]
    rcases List.mem_append.1 hv with hv | hv
    exacts [List.mem_append_left _ hv, List.mem_append_right _ (by
      rw [List.mem_singleton.1 hv]; exact List.mem_cons_self)]
  have hcj : c = j₁ := by
    have : c :: (K₀ ++ J₁) = j₁ :: K := by
      rw [← hJ₁, hJ, ← List.cons_append, ← hc₀]; simp
    exact (List.cons_eq_cons.1 this).1
  subst hcj
  have hj₁ : ∀ v ∈ J, (∃ d ∈ x₂ :: E₂, G.Adj v d) → v = c := by
    rintro v hv ⟨d, hd, hvd⟩
    rw [hJ₁] at hv
    rcases List.mem_cons.1 hv with h | h
    exacts [h, absurd hvd (hK v h d hd).2]
  have t₃J : t₃ ∉ J := fun h ↦ (B.ht t₃ h t₁ (List.mem_singleton.2 rfl)).2 h13.2.1.symm
  have t₂J : t₂ ∉ J := fun h ↦ (B.ht t₂ h t₁ (List.mem_singleton.2 rfl)).2 h12.2.1.symm
  have x₁J : x₁ ∉ J := fun h ↦ (S.hzW x₁ (B.sub _ h)).2 zx₁
  have hj₁E : c ∉ E₁ := by
    intro hj
    obtain ⟨v, hv, h⟩ := h₁
    exact (h12.1 c (List.mem_cons_of_mem _ hj) v (List.mem_append_left _ hv)).2 h
  obtain ⟨u₂, hu₂, v₂, hv₂, h₂u⟩ := hu₂
  obtain rfl := hj₁ v₂ (m₀ v₂ hv₂) ⟨u₂, List.mem_cons_of_mem _ hu₂, h₂u⟩
  -- the first vertex touching `E₁` or the third leg
  obtain ⟨L, g, M, hL, hg, hLn⟩ := List.exists_first (l := J)
    (p := fun v ↦ ∃ d ∈ E₁ ++ (x₃ :: E₃ ++ [t₃]), G.Adj v d) hu₃
  have hL2 : J = (L ++ [g]) ++ M := by rw [hL]; simp
  have mL : ∀ v ∈ L ++ [g], v ∈ J := fun v hv ↦ by rw [hL2]; exact List.mem_append_left _ hv
  have gJ : g ∈ J := mL g (List.mem_append_right _ (List.mem_singleton.2 rfl))
  have nE : ∀ v ∈ L ++ [g], v ∉ E₁ := IndList.notMem_of_first (hJ₁ ▸ B.iJ) (by rw [← hJ₁, hL])
    (fun v hv d hd h ↦ hLn v hv ⟨d, List.mem_append_left _ hd, h⟩) hj₁E
  have n₃ : ∀ v ∈ J, v ∉ x₃ :: E₃ ++ [t₃] := by
    intro v hv h
    rcases List.mem_append.1 h with h | h
    exacts [B.n₃ v hv h, t₃J (List.mem_singleton.1 h ▸ hv)]
  have aL : G.Apart L (E₁ ++ (x₃ :: E₃ ++ [t₃])) := by
    intro v hv d hd
    refine ⟨?_, fun h ↦ hLn v hv ⟨d, hd, h⟩⟩
    rintro rfl
    have hv' : v ∈ L ++ [g] := List.mem_append_left _ hv
    rcases List.mem_append.1 hd with h | h
    exacts [nE v hv' h, n₃ v (mL v hv') h]
  have hg' : g ∉ J₀ ++ [e] := by
    intro h
    obtain ⟨d, hd, h'⟩ := hg
    rcases List.mem_append.1 hd with hd | hd
    · exact (aE g h d (List.mem_append_left _ hd)).2 h'
    · exact (aP g h d hd).2 h'
  obtain ⟨Y, hY⟩ : ∃ Y, L = J₀ ++ e :: Y := by
    rcases List.append_eq_append_iff.1 (hJ.symm.trans hL) with ⟨a', h6, h7⟩ | ⟨c', h6, h7⟩
    · cases a' with
      | nil =>
        rw [List.nil_append, List.cons_eq_cons] at h7
        exact absurd (List.mem_append_right _ (List.mem_singleton.2 h7.1.symm)) hg'
      | cons d a' => rw [List.cons_append, List.cons_eq_cons] at h7; exact ⟨a', by rw [h6, h7.1]⟩
    · cases c' with
      | nil =>
        rw [List.nil_append, List.cons_eq_cons] at h7
        exact absurd (List.mem_append_right _ (List.mem_singleton.2 h7.1)) hg'
      | cons d c' =>
        rw [List.cons_append, List.cons_eq_cons] at h7
        exact absurd (List.mem_append_left _ (by
          rw [h6, h7.1]; exact List.mem_append_right _ List.mem_cons_self)) hg'
  have eL : e ∈ L := by rw [hY]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨c, L', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem eL)
  have hc' : c = v₂ ∧ K = L' ++ g :: M := by
    have := hJ₁.symm.trans hL
    rw [List.cons_append, List.cons_eq_cons] at this
    exact ⟨this.1.symm, this.2⟩
  obtain ⟨rfl, hKL⟩ := hc'
  have aL' := Apart.append_right.1 aL
  have I : G.IsInnerPart W x₁ t₁ x₂ t₂ x₃ t₃ E₁ E₂ E₃ c L' g := by
    refine ⟨?_, fun v hv ↦ B.sub v (mL v hv), aL'.1, aL'.2, B.ht.mono mL (fun _ h ↦ h), ?_,
      ⟨u₂, hu₂, h₂u⟩, ?_, ?_, fun v hv ↦ n₃ v (mL v hv), ⟨e, eL, hex⟩, hg, ?_⟩
    · have := B.iJ; rw [hL2] at this; exact this.left
    · refine hK.mono (fun v hv ↦ ?_) (fun _ h ↦ h)
      rw [hKL, show L' ++ g :: M = (L' ++ [g]) ++ M by simp]
      exact List.mem_append_left _ hv
    · intro v hv h
      rcases List.mem_cons.1 h with rfl | h
      exacts [x₁J (mL v hv), nE v hv h]
    · intro v hv h
      rcases List.mem_append.1 h with h | h
      exacts [B.n₂ v (mL v hv) h, t₂J (List.mem_singleton.1 h ▸ mL v hv)]
    · exact hin g gJ
  refine S.inner_false hG I ⟨J₀, e, Y, hY, hex, ?_⟩ hc
  rw [hc₀, List.tail_cons]
  exact hK₀.mono (fun _ h ↦ h) fun v hv ↦ List.mem_append_right _ hv

/- The lists `D` and `D'` are joined by a connected set in `W` avoiding the closed neighbourhood
of `t`. -/
def _root_.SimpleGraph.LegsJoined (G : SimpleGraph V) (W : Set V) (t : V) (D D' : List V) : Prop :=
  ∃ U : Set V, G.ConnOn U ∧ U ⊆ W ∧ (∀ w ∈ U, w ≠ t ∧ ¬ G.Adj t w) ∧
    (∃ v ∈ D, v ∈ U ∨ G.Attached U v) ∧ ∃ v ∈ D', v ∈ U ∨ G.Attached U v

/- If the second and the third legs are joined avoiding the closed neighbourhood of `t₁`, then there
is an arrow from one of them to another leg. -/
theorem link_source (hG : G.EvenHoleFree) (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃)
    (h : G.LegsJoined W t₁ D₂ D₃) :
    (G.LegArrow W (D₂ ++ [t₂]) (D₁ ++ [t₁]) (D₃ ++ [t₃]) ∨
        G.LegArrow W (D₂ ++ [t₂]) (D₃ ++ [t₃]) (D₁ ++ [t₁])) ∨
      G.LegArrow W (D₃ ++ [t₃]) (D₁ ++ [t₁]) (D₂ ++ [t₂]) ∨
        G.LegArrow W (D₃ ++ [t₃]) (D₂ ++ [t₂]) (D₁ ++ [t₁]) := by
  obtain ⟨U, hU, hUW, hUt, ⟨v₂, hv₂, h₂⟩, v₃, hv₃, h₃⟩ := h
  have h23 := S.rotate.apart₁₂
  have hU' : G.ConnOn (insert v₂ (insert v₃ U)) := by
    have h1 : G.ConnOn (insert v₃ U) := by
      rcases h₃ with h | ⟨u, hu, h⟩
      · rwa [Set.insert_eq_of_mem h]
      · exact hU.insert_vertex hu h
    rcases h₂ with h | ⟨u, hu, h⟩
    · rwa [Set.insert_eq_of_mem (Set.mem_insert_of_mem _ h)]
    · exact h1.insert_vertex (Set.mem_insert_of_mem _ hu) h
  obtain ⟨J, iJ, hJU, first, ⟨j, J', last⟩, n₂, n₃⟩ := hU'.exists_bridge (S₁ := D₂) (S₂ := D₃)
    ⟨v₂, hv₂, Set.mem_insert _ _⟩ ⟨v₃, hv₃, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
    (h23.1.mono (fun _ h ↦ h) fun _ h ↦ List.mem_append_left _ h)
  have JU : ∀ v ∈ J, v ∈ U := by
    intro v hv
    rcases hJU v hv with rfl | rfl | h
    exacts [absurd hv₂ (n₂ v hv), absurd hv₃ (n₃ v hv), h]
  have B : G.IsLinkPath W D₂ D₃ t₁ J := by
    refine ⟨iJ, fun v hv ↦ hUW (JU v hv), first, ⟨J', j, last⟩, n₂, n₃, fun v hv y hy ↦ ?_⟩
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨(hUt v (JU v hv)).1, fun h ↦ (hUt v (JU v hv)).2 h.symm⟩
  by_cases hD : G.Apart J D₁
  · have LB : G.IsLegBridge W D₂ D₃ (D₁ ++ [t₁]) J :=
      ⟨iJ, B.sub, B.first, B.last, n₂, n₃, Apart.append_right.2 ⟨hD, B.ht⟩⟩
    rcases S.rotate.arrow_of_bridge hG LB with ⟨h, -⟩ | ⟨h, -⟩
    exacts [.inl (.inr h), .inr (.inr h)]
  · rcases S.from_left hG B.start hD
      with h | ⟨J₀, e, J₁, x₁, E₁, hJ, rfl, hex, nD, aJ₀, aE, aP, hu₂, c, K₀,
      hc₀, hK₀, hc⟩
    · exact .inl (.inl h)
    rcases S.swap'.from_left hG B.reverse.start (by rwa [Apart.reverse_left])
      with h | ⟨J₂, e', J₃, x, E, hJ₂,
      -, -, -, -, -, -, ⟨u, hu, v, hv, hvu⟩, -⟩
    · exact .inr (.inl h)
    exfalso
    obtain ⟨x₂, E₂, rfl⟩ := List.exists_cons_of_ne_nil S.ne₂
    obtain ⟨x₃, E₃, rfl⟩ := List.exists_cons_of_ne_nil S.ne₃
    have hvJ : v ∈ J := by
      rw [← List.mem_reverse, hJ₂]
      rcases List.mem_append.1 hv with hv | hv
      exacts [List.mem_append_left _ hv, List.mem_append_right _ (by
        rw [List.mem_singleton.1 hv]; exact List.mem_cons_self)]
    have hvj : ∀ w ∈ J, (∃ d ∈ x₃ :: E₃, G.Adj w d) → w = j := by
      rintro w hw ⟨d, hd, hwd⟩
      rw [last.1] at hw
      rcases List.mem_append.1 hw with h | h
      exacts [absurd hwd (last.2.2 w h d hd).2, List.mem_singleton.1 h]
    have hu' : u ∈ x₃ :: E₃ := List.mem_cons_of_mem _ hu
    refine S.no_inner hG B.start hJ hex aE aP hu₂ ⟨v, hvJ, u, List.mem_append_right _
      (List.mem_append_left _ hu'), hvu⟩ (fun w hw h ↦ ⟨u, hu, ?_⟩) hc₀ hK₀ hc
    rw [hvj w hw h, ← hvj v hvJ ⟨u, hu', hvu⟩]; exact hvu

/- Arrows do not leave two different legs. -/
theorem no_two_sources (hG : G.EvenHoleFree) (S : G.IsPyramidIn W z D₁ t₁ D₂ t₂ D₃ t₃)
    (h₁ : G.LegArrow W (D₁ ++ [t₁]) (D₂ ++ [t₂]) (D₃ ++ [t₃]) ∨
      G.LegArrow W (D₁ ++ [t₁]) (D₃ ++ [t₃]) (D₂ ++ [t₂]))
    (h₂ : G.LegArrow W (D₂ ++ [t₂]) (D₁ ++ [t₁]) (D₃ ++ [t₃]) ∨
      G.LegArrow W (D₂ ++ [t₂]) (D₃ ++ [t₃]) (D₁ ++ [t₁])) : False := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  exacts [S.no_cycle hG h₁ h₂, S.no_chain hG h₁ h₂, S.swap.no_chain hG h₂ h₁,
    S.no_two_into hG h₁ h₂]

end IsPyramidIn

end SimpleGraph
