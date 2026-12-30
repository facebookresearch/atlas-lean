/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Corner

/-!
# Existence of a pyramid through three neighbours of the apex

Let three pairwise nonadjacent neighbours of `z` be joined two by two, apart from the third one, in
a connected set apart from `z`. If no pyramid with apex `z` whose legs start at them has a leg with
a single vertex (`NoShortLeg`), then they are the first vertices of the legs of a pyramid with apex
`z` (`NoPyramidIn.false`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {W X : Set V} {z : V}

/-- Let `R` be the inside of a path between two nonadjacent neighbours `x` and `y` of `z`. No vertex
`q` off `R` and next to `R` is joined to `x` and to `y` by paths with nonempty insides `M` and `J`,
if `q`, `M`, `J` and `R` are apart from `z`, `M`, `J` and `R` from each other, `M` from `y` and `J`
from `x`. -/
private theorem EvenHoleFree.no_hub (hG : G.EvenHoleFree) {z x y q : V} {M J R : List V}
    (zx : G.Adj z x) (zy : G.Adj z y) (xy : G.Apart [x] [y]) (zq : G.Apart [z] [q])
    (iM : G.IndList (x :: (M ++ [q]))) (iJ : G.IndList (y :: (J ++ [q])))
    (iR : G.IndList (x :: (R ++ [y]))) (hM : M ≠ []) (hJ : J ≠ []) (zM : G.Apart [z] M)
    (zJ : G.Apart [z] J) (zR : G.Apart [z] R) (MJ : G.Apart M J) (MR : G.Apart M R)
    (JR : G.Apart J R) (My : G.Apart M [y]) (Jx : G.Apart J [x]) (hqR : q ∉ R)
    (hq : ∃ v ∈ R, G.Adj q v) : False := by
  have hR : R ≠ [] := by rintro rfl; simp at hq
  have xM := PathLink.of_append (A := [x]) (B := M ++ [q]) iM (by simp) (by simp)
  have yJ := PathLink.of_append (A := [y]) (B := J ++ [q]) iJ (by simp) (by simp)
  obtain ⟨xM', xq⟩ := xM.left_part hM
  obtain ⟨yJ', yq⟩ := yJ.left_part hJ
  have xR' : G.PathLink [x] R ∧ G.Apart [x] [y] :=
    (PathLink.of_append (A := [x]) (B := R ++ [y]) iR (by simp) (by simp)).left_part hR
  have iM' : G.IndList (M ++ [q]) := iM.tail
  have iJ' : G.IndList (J ++ [q]) := iJ.tail
  have iR' : G.IndList (R ++ [y]) := iR.tail
  have Mq := PathLink.of_append iM' hM (by simp)
  have Jq := PathLink.of_append iJ' hJ (by simp)
  have Ry := PathLink.of_append iR' hR (by simp)
  have lzx : G.PathLink [z] [x] := PathLink.singleton_iff.2 ⟨zx, by simp⟩
  have lzy : G.PathLink [z] [y] := PathLink.singleton_iff.2 ⟨zy, by simp⟩
  have hzM : G.PathLink [z] (x :: M ++ [q]) := (lzx.append_right zM).append_right zq
  have hzJ : G.PathLink [z] (y :: J ++ [q]) := (lzy.append_right zJ).append_right zq
  have hzR : G.PathLink [z] (x :: R) := lzx.append_right zR
  -- the hole through both long paths and the one through `R`
  have o₀ := hG.two_arms (y := z) (B₁ := x :: M) (B₂ := y :: J) iM iJ hzM hzJ (by simp)
    (.cons_cons xy Jx.symm My MJ)
  have o₁ := hG.odd_cycle (A := [z]) (B := x :: R) (C := [y]) trivial
    (IndList.left (l₂ := [y]) (by simpa using iR)) trivial hzR (Ry.append_left xR'.2) (by
      simpa using lzy.reverse)
  obtain ⟨A, u, A₂, hA, hu, hA'⟩ := List.exists_first hq
  obtain ⟨B₁, w, B, hB, hw, hB'⟩ := List.exists_last hq
  have mA : ∀ c ∈ A ++ [u], c ∈ R := fun c hc ↦ by
    rw [hA]; simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hc ⊢; tauto
  have mB : ∀ c ∈ w :: B, c ∈ R := fun c hc ↦ by rw [hB]; exact List.mem_append_right _ hc
  have qA : G.Apart [q] A := by
    intro c hc d hd
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨by rintro rfl; exact hqR (by rw [hA]; simp [hd]), hA' d hd⟩
  have qB : G.Apart [q] B := by
    intro c hc d hd
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨by rintro rfl; exact hqR (by rw [hB]; simp [hd]), hB' d hd⟩
  have eA : R = (A ++ [u]) ++ A₂ := by rw [hA]; simp
  have iR₀ : G.IndList R := iR'.left
  have iA : G.IndList (A ++ [u]) := by rw [eA] at iR₀; exact iR₀.left
  have iB : G.IndList (w :: B) := by have := iR₀; rw [hB] at this; exact this.right
  have xA : G.PathLink [x] (A ++ [u]) := by
    have := xR'.1; rw [eA] at this; exact (this.left_part (by simp)).1
  have By : G.PathLink (w :: B) [y] := by
    have := Ry; rw [hB] at this; exact (this.right_part (by simp)).1
  have Aq : G.PathLink (A ++ [u]) [q] := ⟨A, u, q, [], rfl, rfl, hu.symm, qA.symm, by simp⟩
  have qw : G.PathLink [q] (w :: B) := PathLink.singleton_iff.2 ⟨hw, qB⟩
  have iAq : G.IndList ((A ++ [u]) ++ [q]) := Aq.glue iA trivial
  have iBq : G.IndList ((w :: B).reverse ++ [q]) := by
    have := (qw.glue trivial iB).reverse; simpa using this
  have yB : G.PathLink [y] (w :: B).reverse := by simpa using By.reverse
  -- the holes through `q` and one end of `R`
  have o₂ := hG.two_arms (y := x) iM' iAq xM (xA.append_right xq) (by simp)
    (MR.mono (fun _ h ↦ h) mA)
  have o₃ := hG.two_arms (y := y) iJ' iBq yJ (yB.append_right yq) (by simp)
    (JR.mono (fun _ h ↦ h) fun c hc ↦ mB c (List.mem_reverse.1 hc))
  rw [Nat.odd_iff] at o₀ o₁ o₂ o₃
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    at o₀ o₁ o₂ o₃
  cases B₁ with
  | nil =>
    -- the only contact is the first vertex of `R`
    rw [List.nil_append] at hB
    have hA0 : A = [] := by
      cases A with
      | nil => rfl
      | cons c A =>
        rw [hB, List.cons_append, List.cons_eq_cons] at hA
        exact absurd (hA.1 ▸ hw) (hA' c (by simp))
    subst hA0
    have huw : u = w := by rw [hB, List.nil_append, List.cons_eq_cons] at hA; exact hA.1.symm
    subst huw
    have hB0 : B ≠ [] := by
      rintro rfl
      rw [hB] at o₁; simp only [List.length_cons, List.length_nil] at o₁; omega
    have uy : G.Apart [u] [y] := by
      obtain ⟨c, B, rfl⟩ := List.exists_cons_of_ne_nil hB0
      have := (PathLink.right_part (A := [u]) (B := c :: B) By (by simp)).2
      exact this
    have o₄ := hG.two_arms (y := z) (B₁ := y :: J) (B₂ := x :: [u]) iJ
      (xA.append_right xq |>.glue trivial iAq)
      hzJ (PathLink.append_right (lzx.append_right (zR.mono (fun _ h ↦ h) (by rw [hB]; simp))) zq)
      (by simp) (.cons_cons (Apart.symm xy) uy.symm Jx (JR.mono (fun _ h ↦ h) (by rw [hB]; simp)))
    rw [Nat.odd_iff] at o₄
    rw [hB] at o₁
    simp only [List.length_cons, List.length_nil] at o₁ o₄
    omega
  | cons c B₁ =>
    have xB : G.Apart [x] (w :: B) := by
      have := xR'.1; rw [hB] at this; exact (this.left_part (by simp)).2
    have o₄ := hG.two_arms (y := z) (B₁ := x :: M) (B₂ := y :: (w :: B).reverse) iM
      ((yB.append_right yq).glue trivial iBq) hzM
      (PathLink.append_right (lzy.append_right (Apart.reverse_right.2 (zR.mono (fun _ h ↦ h) mB)))
        zq)
      (by simp) (.cons_cons xy (Apart.reverse_right.2 xB) My
        (Apart.reverse_right.2 (MR.mono (fun _ h ↦ h) mB)))
    rw [Nat.odd_iff] at o₄
    simp only [List.length_reverse, List.length_cons] at o₄
    omega

/- There is no pyramid as in `IsPyramidIn` with legs starting in `X`. -/
def NoPyramidIn (G : SimpleGraph V) (W : Set V) (z : V) (X : Set V) : Prop :=
  ∀ {x₁ x₂ x₃ t₁ t₂ t₃ : V} {E₁ E₂ E₃ : List V}, x₁ ∈ X → x₂ ∈ X → x₃ ∈ X →
    ¬ G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃

theorem apart_of_subset {l : List V} (hzW : ∀ w ∈ W, w ≠ z ∧ ¬ G.Adj z w) (h : ∀ v ∈ l, v ∈ W) :
    G.Apart [z] l := by
  intro c hc v hv
  obtain rfl := List.mem_singleton.1 hc
  exact ⟨(hzW v (h v hv)).1.symm, (hzW v (h v hv)).2⟩

private theorem NoPyramidIn.ear (hG : G.EvenHoleFree) (hX : G.NoShortLeg W z X)
    (hno : G.NoPyramidIn W z X) (hzW : ∀ w ∈ W, w ≠ z ∧ ¬ G.Adj z w) {x y s j : V} {P J : List V}
    (hx : x ∈ X) (hy : y ∈ X) (hs : s ∈ X) (zx : G.Adj z x) (zy : G.Adj z y) (zs : G.Adj z s)
    (xy : G.Apart [x] [y]) (xs : G.Apart [s] [x]) (ys : G.Apart [s] [y])
    (iP : G.IndList (x :: (P ++ [y]))) (PW : ∀ v ∈ P, v ∈ W) (Ps : G.Apart [s] P)
    (iJ : G.IndList (s :: (J ++ [j]))) (JW : ∀ v ∈ J ++ [j], v ∈ W)
    (aJ : G.Apart J (x :: (P ++ [y]))) (hjP : j ∉ x :: (P ++ [y])) (jy : ¬ G.Adj j y)
    (hj : ∃ v ∈ x :: P, G.Adj j v) : G.Adj j x ∧ G.Apart [j] P := by
  have zP := apart_of_subset hzW PW
  have zJ := apart_of_subset hzW JW
  have aJ' := Apart.cons_right.1 aJ
  have aJ'' := Apart.append_right.1 aJ'.2
  have iP' : G.IndList ((x :: P) ++ [y]) := iP
  have jy' : G.Apart [j] [y] := apart_singleton.2 ⟨by rintro rfl; exact hjP (by simp), jy⟩
  rcases hG.ear (z := z) (P₂ := x :: P) (P₃ := [y]) (R' := s :: J) (j := j) iP'.left trivial
    (PathLink.singleton_iff.2 ⟨zx, zP⟩) (PathLink.singleton_iff.2 ⟨zy, by simp⟩)
    (PathLink.of_append iP' (by simp) (by simp)) iJ (PathLink.singleton_iff.2 ⟨zs, zJ⟩) (by simp)
    (.cons_cons xs Ps aJ'.1 aJ''.1)
    (by rw [List.cons_append, Apart.cons_left, Apart.append_left]; exact ⟨ys, aJ''.2, jy'⟩) hj
    (fun h ↦ hjP (by rcases List.mem_cons.1 h with h | h <;> simp [h])) with
    ⟨x', Q, h1, h2, h3⟩ | ⟨A, u, w, B, h1, h2, h3, h4, h5, h6⟩
  · rw [List.cons_eq_cons] at h1
    rw [h1.1, h1.2]; exact ⟨h2, h3⟩
  exfalso
  have PQ := h1
  cases A with
  | nil =>
    rw [List.nil_append, List.cons_eq_cons] at h1
    obtain ⟨rfl, h1⟩ := h1
    have hJ : J ≠ [] := by
      rintro rfl
      exact hG.not_adj_two zx zs xs.symm (zJ.mono (fun _ h ↦ h) (by simp)) h2 (by
        exact (iJ.1).symm)
    have hB : B ≠ [] := by
      rintro rfl
      rw [h1] at iP
      have i2 : G.Adj x w ∧ _ := iP
      have i3 : G.IndList [w, y] := iP.tail
      exact hG.not_adj_two zx zy xy
        (zP.mono (fun _ h ↦ h) (by rw [h1]; exact fun _ h ↦ h)) i2.1.symm i3.1
    refine hX x hx s hs y hy j w J B.reverse (by simpa using h6.swap.rotate) hJ (by simpa) JW
      fun v hv ↦ PW v ?_
    rw [h1]
    simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hv ⊢; tauto
  | cons c A =>
    rw [List.cons_append, List.cons_eq_cons] at h1
    obtain ⟨rfl, h1⟩ := h1
    refine hno hs hx hy (E₁ := J) (t₁ := j) (E₂ := A) (t₂ := u) (E₃ := B.reverse) (t₃ := w)
      ⟨by simpa using h6, by simp, by simp, by simp, hzW, ?_, ?_⟩
    · rintro v (hv | hv | hv)
      · rcases List.mem_cons.1 hv with rfl | hv
        exacts [.inr zs, .inl (JW v hv)]
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact .inr zx
        · have hv : v ∈ A ++ [u] := hv
          refine .inl (PW v ?_)
          rw [h1]; simp only [List.mem_append, List.mem_cons] at hv ⊢; tauto
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact .inr zy
        · have hv : v ∈ B.reverse ++ [w] := hv
          refine .inl (PW v ?_)
          rw [h1]
          simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hv ⊢
          tauto
    · refine hX.of_adj ?_
      have hW : ∀ v ∈ W, G.Adj z v → v ∈ X := fun v hv h ↦ absurd h (hzW v hv).2
      rintro v (hv | hv | hv) hz
      · rcases List.mem_cons.1 hv with rfl | hv
        exacts [hs, hW v (JW v (List.mem_append_left _ hv)) hz]
      · rcases List.mem_cons.1 hv with rfl | hv
        exacts [hx, hW v (PW v (by rw [h1]; simp [hv])) hz]
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact hy
        · exact hW v (PW v (by
            rw [h1]; simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hv ⊢
            tauto)) hz

/-- Without a pyramid, a neighbour `s` of `z` is joined through `U` to an end of the path from `x`
to `y`, apart from the rest of this path. -/
private theorem NoPyramidIn.exists_path (hG : G.EvenHoleFree) (hX : G.NoShortLeg W z X)
    (hno : G.NoPyramidIn W z X) (hzW : ∀ w ∈ W, w ≠ z ∧ ¬ G.Adj z w) {x y s : V} {P : List V}
    (hx : x ∈ X) (hy : y ∈ X) (hs : s ∈ X) (zx : G.Adj z x) (zy : G.Adj z y) (zs : G.Adj z s)
    (xy : G.Apart [x] [y]) (xs : G.Apart [s] [x]) (ys : G.Apart [s] [y])
    (iP : G.IndList (x :: (P ++ [y]))) (PW : ∀ v ∈ P, v ∈ W) (Ps : G.Apart [s] P) {U : Set V}
    (hU : G.ConnOn U) (hUW : U ⊆ W) (hUs : G.Attached U s)
    (hP : ∃ v ∈ x :: (P ++ [y]), v ∈ U ∨ G.Attached U v) :
    ∃ J, (∀ v ∈ J, v ∈ U) ∧ G.Apart J P ∧ (G.IndList (s :: (J ++ [x])) ∧ G.Apart J [y] ∨
      G.IndList (s :: (J ++ [y])) ∧ G.Apart J [x]) := by
  obtain ⟨v, hv, hvU⟩ := hP
  obtain ⟨J, iJ, hJU', ⟨j₁, K, hJ₁, ⟨c, hc, hj₁⟩, hK⟩, ⟨j, J', rfl, hj, hJ'⟩, d₁, d₂⟩ :=
    (hU.insert_two (.inr hUs) hvU).exists_bridge (S₁ := [s]) (S₂ := x :: (P ++ [y]))
      ⟨s, by simp, by simp⟩ ⟨v, hv, by simp⟩ (by
        rw [Apart.cons_right, Apart.append_right]; exact ⟨xs, Ps, ys⟩)
  obtain rfl := List.mem_singleton.1 hc
  have hJU : ∀ w ∈ J' ++ [j], w ∈ U := by
    intro w hw
    rcases hJU' w hw with rfl | rfl | h'
    · exact absurd (by simp) (d₁ _ hw)
    · exact absurd hv (d₂ _ hw)
    · exact h'
  have JW : ∀ w ∈ J' ++ [j], w ∈ W := fun w hw ↦ hUW (hJU w hw)
  have cJ : G.PathLink [c] (J' ++ [j]) := by
    rw [hJ₁, PathLink.singleton_iff]; exact ⟨hj₁.symm, hK.symm⟩
  have iR : G.IndList (c :: (J' ++ [j])) := cJ.glue trivial iJ
  have hjP := d₂ j (by simp)
  have zj := (apart_of_subset hzW JW).mono (l₃ := [j]) (fun _ h ↦ h) (by simp)
  have aJ' := Apart.cons_right.1 hJ'
  have aJ'' := Apart.append_right.1 aJ'.2
  refine ⟨J' ++ [j], hJU, ?_⟩
  -- the path up to the end `e`
  have fin : ∀ e : V, G.Adj j e → G.Apart J' [e] → G.Apart [c] [e] →
      G.IndList (c :: (J' ++ [j] ++ [e])) := by
    intro e h1 h2 h3
    have : G.PathLink (c :: (J' ++ [j])) [e] :=
      ⟨c :: J', j, e, [], by simp, rfl, h1, Apart.cons_left.2 ⟨h3, h2⟩, by simp⟩
    simpa using this.glue iR trivial
  by_cases jy : G.Adj j y
  · have jx : ¬ G.Adj j x := fun h ↦ hG.not_adj_two zx zy xy zj h jy
    have iP' : G.IndList (y :: (P.reverse ++ [x])) := by simpa using iP.reverse
    have hj' : ∀ v, v ∈ y :: (P.reverse ++ [x]) → v ∈ x :: (P ++ [y]) := by
      intro v hv
      simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hv ⊢; tauto
    obtain ⟨-, h2⟩ := hno.ear hG hX hzW hy hx hs zy zx zs xy.symm ys xs iP'
      (fun v hv ↦ PW v (List.mem_reverse.1 hv)) (Apart.reverse_right.2 Ps) iR JW
      (hJ'.mono (fun _ h ↦ h) hj') (fun h ↦ hjP (hj' j h)) jx ⟨y, by simp, jy⟩
    exact ⟨Apart.append_left.2 ⟨aJ''.1, Apart.reverse_right.1 h2⟩, .inr ⟨fin y jy aJ''.2 ys,
      Apart.append_left.2 ⟨aJ'.1, apart_singleton.2 ⟨by rintro rfl; exact hjP (by simp), jx⟩⟩⟩⟩
  · obtain ⟨v, hv, hjv⟩ := hj
    have hv' : v ∈ x :: P := by
      rcases List.mem_cons.1 hv with rfl | hv
      · simp
      · rcases List.mem_append.1 hv with hv | hv
        · simp [hv]
        · exact absurd (List.mem_singleton.1 hv ▸ hjv) jy
    obtain ⟨h1, h2⟩ := hno.ear hG hX hzW hx hy hs zx zy zs xy xs ys iP PW Ps iR JW hJ' hjP jy
      ⟨v, hv', hjv⟩
    exact ⟨Apart.append_left.2 ⟨aJ''.1, h2⟩, .inl ⟨fin x h1 aJ'.1 xs,
      Apart.append_left.2 ⟨aJ''.2, apart_singleton.2 ⟨by rintro rfl; exact hjP (by simp), jy⟩⟩⟩⟩

/-- Three pairwise nonadjacent neighbours of `z` joined two by two by three paths with insides in
`W`, apart from each other and from the third neighbour. -/
private structure IsPathTriangle (G : SimpleGraph V) (W : Set V) (z x₁ x₂ x₃ : V)
    (m₁ m₂ m₃ : List V) : Prop where
  hzW : ∀ w ∈ W, w ≠ z ∧ ¬ G.Adj z w
  z₁ : G.Adj z x₁
  z₂ : G.Adj z x₂
  z₃ : G.Adj z x₃
  x₁₂ : G.Apart [x₁] [x₂]
  x₂₃ : G.Apart [x₂] [x₃]
  x₃₁ : G.Apart [x₃] [x₁]
  i₁ : G.IndList (x₁ :: (m₁ ++ [x₂]))
  i₂ : G.IndList (x₂ :: (m₂ ++ [x₃]))
  i₃ : G.IndList (x₃ :: (m₃ ++ [x₁]))
  s₁ : ∀ v ∈ m₁, v ∈ W
  s₂ : ∀ v ∈ m₂, v ∈ W
  s₃ : ∀ v ∈ m₃, v ∈ W
  a₁ : G.Apart m₁ [x₃]
  a₂ : G.Apart m₂ [x₁]
  a₃ : G.Apart m₃ [x₂]
  b₁ : G.Apart m₁ m₂
  b₂ : G.Apart m₂ m₃
  b₃ : G.Apart m₃ m₁

namespace IsPathTriangle

variable {x₁ x₂ x₃ : V} {m₁ m₂ m₃ : List V}

private theorem rotate (T : G.IsPathTriangle W z x₁ x₂ x₃ m₁ m₂ m₃) :
    G.IsPathTriangle W z x₂ x₃ x₁ m₂ m₃ m₁ :=
  ⟨T.hzW, T.z₂, T.z₃, T.z₁, T.x₂₃, T.x₃₁, T.x₁₂, T.i₂, T.i₃, T.i₁, T.s₂, T.s₃, T.s₁, T.a₂, T.a₃,
    T.a₁, T.b₂, T.b₃, T.b₁⟩

private theorem ends (T : G.IsPathTriangle W z x₁ x₂ x₃ m₁ m₂ m₃) :
    G.IndList m₁ ∧ G.Attached {v | v ∈ m₁} x₁ ∧
    G.Attached {v | v ∈ m₁} x₂ := by
  have h0 : m₁ ≠ [] := by
    rintro rfl
    exact (T.x₁₂ x₁ (by simp) x₂ (by simp)).2 T.i₁.1
  have i : G.IndList (m₁ ++ [x₂]) := T.i₁.tail
  refine ⟨i.left, ?_, ?_⟩
  · obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil h0
    exact ⟨c, by simp, T.i₁.1⟩
  · obtain ⟨l, c, rfl⟩ := List.exists_snoc h0
    have i' : G.IndList (l ++ c :: x₂ :: []) := by simpa using i
    exact ⟨c, by simp, i'.apart_of_append.2.2.symm⟩

/-- No connected set in `W` touches exactly two of the insides of the three paths. -/
private theorem no_join (hG : G.EvenHoleFree) (T : G.IsPathTriangle W z x₁ x₂ x₃ m₁ m₂ m₃)
    {U : Set V} (hU : G.ConnOn U) (hUW : U ⊆ W) (h₁ : ∃ u ∈ U, ∃ v ∈ m₁, G.Adj u v)
    (h₂ : ∃ u ∈ U, ∃ v ∈ m₂, G.Adj u v) (h₃ : ∀ u ∈ U, G.Apart [u] m₃) : False := by
  obtain ⟨u, hu, v, hv, huv⟩ := h₁
  obtain ⟨u', hu', v', hv', huv'⟩ := h₂
  obtain ⟨j₁, e₁, -⟩ := T.ends
  obtain ⟨j₂, -, e₂⟩ := T.rotate.ends
  obtain ⟨j₃, e₃, e₃'⟩ := T.rotate.rotate.ends
  refine hG.no_two_conn (z := z) (x := x₁) (x' := x₃) (F := {v | v ∈ m₁} ∪ U ∪ {v | v ∈ m₂})
    (F' := {v | v ∈ m₃}) ?_ (fun w hw ↦ T.hzW w (T.s₃ w hw))
    ((j₁.connOn.union hU hv hu huv.symm).union j₂.connOn (.inr hu') hv' huv') j₃.connOn T.z₁ T.z₃
    T.x₃₁.symm ?_ ?_ e₃' e₃ ?_
  · rintro w ((hw | hw) | hw)
    exacts [T.hzW w (T.s₁ w hw), T.hzW w (hUW hw), T.hzW w (T.s₂ w hw)]
  · obtain ⟨c, hc, h⟩ := e₁; exact ⟨c, .inl (.inl hc), h⟩
  · obtain ⟨c, hc, h⟩ := e₂; exact ⟨c, .inr hc, h⟩
  · rintro w ((hw | hw) | hw) v hv
    exacts [T.b₃.symm w hw v hv, h₃ w hw w (by simp) v hv, T.b₂ w hw v hv]

/-- No vertex of `W` touching the insides of the three paths is nonadjacent to `x₂` and `x₃`. -/
private theorem no_center (hG : G.EvenHoleFree) (T : G.IsPathTriangle W z x₁ x₂ x₃ m₁ m₂ m₃) {q : V}
    (hq : q ∈ W) (h₁ : ∃ v ∈ m₁, G.Adj q v) (h₂ : ∃ v ∈ m₂, G.Adj q v) (h₃ : ∃ v ∈ m₃, G.Adj q v)
    (n₂ : q ∉ m₂) (q₂ : ¬ G.Adj q x₂) (q₃ : ¬ G.Adj q x₃) : False := by
  have hz := T.hzW q hq
  obtain ⟨j₁, -, e₁⟩ := T.ends
  obtain ⟨j₃, e₃, -⟩ := T.rotate.rotate.ends
  obtain ⟨M, iM, hM, sM⟩ := exists_indList j₁.connOn (x := x₂) (y := q)
    (by rintro rfl; exact hz.2 T.z₂) (fun h ↦ q₂ h.symm) e₁ h₁
  obtain ⟨J, iJ, hJ, sJ⟩ := exists_indList j₃.connOn (x := x₃) (y := q)
    (by rintro rfl; exact hz.2 T.z₃) (fun h ↦ q₃ h.symm) e₃ h₃
  exact hG.no_hub T.z₂ T.z₃ T.x₂₃ (apart_singleton.2 ⟨hz.1.symm, hz.2⟩) iM iJ T.i₂ hM hJ
    (apart_of_subset T.hzW fun v hv ↦ T.s₁ v (sM v hv))
    (apart_of_subset T.hzW fun v hv ↦ T.s₃ v (sJ v hv)) (apart_of_subset T.hzW T.s₂)
    (T.b₃.symm.mono sM sJ) (T.b₁.mono sM fun _ h ↦ h) (T.b₂.symm.mono sJ fun _ h ↦ h)
    (T.a₁.mono sM fun _ h ↦ h) (T.a₃.mono sJ fun _ h ↦ h) n₂ h₂

private theorem false (hG : G.EvenHoleFree) (hW : G.ConnOn W)
    (T : G.IsPathTriangle W z x₁ x₂ x₃ m₁ m₂ m₃) : False := by
  obtain ⟨j₁, ⟨c₁, hc₁, -⟩, -⟩ := T.ends
  obtain ⟨j₂, ⟨c₂, hc₂, -⟩, -⟩ := T.rotate.ends
  obtain ⟨S, iS, hS, ⟨p, S₁, hp, hp₁, -⟩, ⟨q, S₂, hq, ⟨d, hd, hqd⟩, hS₂⟩, n₁, n₂⟩ :=
    hW.exists_bridge (S₁ := m₁) (S₂ := m₂ ++ m₃) ⟨c₁, hc₁, T.s₁ _ hc₁⟩
      ⟨c₂, List.mem_append_left _ hc₂, T.s₂ _ hc₂⟩ (Apart.append_right.2 ⟨T.b₁, T.b₃.symm⟩)
  have qS : q ∈ S := by rw [hq]; simp
  have pS : p ∈ S := by rw [hp]; simp
  have hqW := hS q qS
  have S₂' := Apart.append_right.1 hS₂
  have single : G.ConnOn {q} := by rintro u rfl v rfl; exact .refl
  have ap : ∀ (m : List V), q ∉ m → (¬ ∃ v ∈ m, G.Adj q v) → G.Apart [q] m := by
    intro m h1 h2 c hc v hv
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨by rintro rfl; exact h1 hv, fun h ↦ h2 ⟨v, hv, h⟩⟩
  have nq₂ : q ∉ m₂ := fun h ↦ n₂ q qS (List.mem_append_left _ h)
  have nq₃ : q ∉ m₃ := fun h ↦ n₂ q qS (List.mem_append_right _ h)
  have nq₁ := n₁ q qS
  have apS : ∀ m : List V, G.Apart S₂ m → G.Apart [q] m → ∀ u ∈ {v | v ∈ S}, G.Apart [u] m := by
    intro m h1 h2 u hu
    rw [Set.mem_ofPred_eq, hq] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact h1.mono (by simpa using hu) fun _ h ↦ h
    · rw [List.mem_singleton.1 hu]; exact h2
  by_cases t₂ : ∃ v ∈ m₂, G.Adj q v
  · by_cases t₃ : ∃ v ∈ m₃, G.Adj q v
    · by_cases t₁ : ∃ v ∈ m₁, G.Adj q v
      · by_cases q₂ : G.Adj q x₂
        · have zq : G.Apart [z] [q] := apart_singleton.2 ⟨(T.hzW q hqW).1.symm, (T.hzW q hqW).2⟩
          exact T.rotate.no_center hG hqW t₂ t₃ t₁ nq₃
            (fun h ↦ hG.not_adj_two T.z₂ T.z₃ T.x₂₃ zq q₂ h)
            (fun h ↦ hG.not_adj_two T.z₁ T.z₂ T.x₁₂ zq h q₂)
        · by_cases q₃ : G.Adj q x₃
          · have zq : G.Apart [z] [q] := apart_singleton.2 ⟨(T.hzW q hqW).1.symm, (T.hzW q hqW).2⟩
            exact T.rotate.rotate.no_center hG hqW t₃ t₁ t₂ nq₁
              (fun h ↦ hG.not_adj_two T.z₃ T.z₁ T.x₃₁ zq q₃ h) q₂
          · exact T.no_center hG hqW t₁ t₂ t₃ nq₂ q₂ q₃
      · obtain ⟨v, hv, h⟩ := t₂
        obtain ⟨v', hv', h'⟩ := t₃
        exact T.rotate.no_join hG single (by simpa using hqW)
          ⟨q, rfl, v, hv, h⟩ ⟨q, rfl, v', hv', h'⟩
          (by rintro u rfl; exact ap _ nq₁ t₁)
    · obtain ⟨v, hv, h⟩ := t₂
      obtain ⟨v', hv', h'⟩ := hp₁
      exact T.no_join hG iS.connOn hS ⟨p, pS, v', hv', h'⟩ ⟨q, qS, v, hv, h⟩
        (apS _ S₂'.2 (ap _ nq₃ t₃))
  · have t₃ : ∃ v ∈ m₃, G.Adj q v := by
      rcases List.mem_append.1 hd with h | h
      exacts [absurd ⟨d, h, hqd⟩ t₂, ⟨d, h, hqd⟩]
    obtain ⟨v, hv, h⟩ := t₃
    obtain ⟨v', hv', h'⟩ := hp₁
    exact T.rotate.rotate.no_join hG iS.connOn hS ⟨q, qS, v, hv, h⟩ ⟨p, pS, v', hv', h'⟩
      (apS _ S₂'.1 (ap _ nq₂ t₂))

end IsPathTriangle

/-- If `x₃` is joined to `x₁` apart from a path from `x₁` to `x₂`, and `x₂`, `x₃` are joined apart
from `x₁`, there is a pyramid. -/
private theorem NoPyramidIn.false_of_path (hG : G.EvenHoleFree) (hX : G.NoShortLeg W z X)
    (hno : G.NoPyramidIn W z X) (hW : G.ConnOn W) (hzW : ∀ w ∈ W, w ≠ z ∧ ¬ G.Adj z w)
    {x₁ x₂ x₃ : V} {P J : List V} (h₁ : x₁ ∈ X) (h₂ : x₂ ∈ X) (h₃ : x₃ ∈ X) (z₁ : G.Adj z x₁)
    (z₂ : G.Adj z x₂) (z₃ : G.Adj z x₃) (x₁₂ : G.Apart [x₁] [x₂]) (x₂₃ : G.Apart [x₂] [x₃])
    (x₃₁ : G.Apart [x₃] [x₁]) (iP : G.IndList (x₁ :: (P ++ [x₂]))) (PW : ∀ v ∈ P, v ∈ W)
    (Ps : G.Apart [x₃] P) (iJ : G.IndList (x₃ :: (J ++ [x₁]))) (JW : ∀ v ∈ J, v ∈ W)
    (JP : G.Apart J P) (J₂ : G.Apart J [x₂]) {U : Set V} (hU : G.ConnOn U) (hUW : U ⊆ W)
    (hU₁ : ∀ w ∈ U, ¬ G.Adj w x₁) (hU₂ : G.Attached U x₂) (hU₃ : G.Attached U x₃) : False := by
  have x₁U : ∀ l : List V, (∀ v ∈ l, v ∈ U) → G.Apart l [x₁] := by
    intro l hl v hv y hy
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨by rintro rfl; exact (hzW _ (hUW (hl _ hv))).2 z₁, hU₁ v (hl v hv)⟩
  have noend : ∀ (s : V) (R : List V), G.Apart [s] [x₁] → G.IndList (s :: (R ++ [x₁])) →
      (∀ v ∈ R, v ∈ U) → False := by
    intro s R h1 h2 h3
    rcases R.eq_nil_or_concat with rfl | ⟨l, c, rfl⟩
    · exact (h1 s (by simp) x₁ (by simp)).2 h2.1
    · have i' : G.IndList ((s :: l) ++ c :: x₁ :: []) := by simpa using h2
      exact hU₁ c (h3 c (by simp)) i'.apart_of_append.2.2
  obtain ⟨R, hR, RP, ⟨iR, -⟩ | ⟨iR, -⟩⟩ := hno.exists_path hG hX hzW h₁ h₂ h₃ z₁ z₂ z₃ x₁₂ x₃₁
    x₂₃.symm iP PW Ps hU hUW hU₃ ⟨x₂, by simp, .inr hU₂⟩
  · exact noend x₃ R x₃₁ iR hR
  have R0 : R ≠ [] := by
    rintro rfl; exact (x₂₃ x₂ (by simp) x₃ (by simp)).2 iR.1.symm
  have iR' : G.IndList R := (iR.tail : G.IndList (R ++ [x₂])).left
  obtain ⟨R', hR', RJ, ⟨iR₂, -⟩ | ⟨iR₂, -⟩⟩ := hno.exists_path hG hX hzW h₃ h₁ h₂ z₃ z₁ z₂ x₃₁ x₂₃
    x₁₂.symm iJ JW J₂.symm (U := {v | v ∈ R}) iR'.connOn (fun v hv ↦ hUW (hR v hv)) (by
      obtain ⟨l, c, rfl⟩ := List.exists_snoc R0
      have i' : G.IndList ((x₃ :: l) ++ c :: x₂ :: []) := by simpa using iR
      exact ⟨c, by simp, i'.apart_of_append.2.2.symm⟩) ⟨x₃, by simp, .inr (by
      obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil R0
      exact ⟨c, by simp, iR.1⟩)⟩
  · exact IsPathTriangle.false (x₁ := x₁) (x₂ := x₂) (x₃ := x₃) (m₁ := P) (m₂ := R') (m₃ := J) hG hW
      ⟨hzW, z₁, z₂, z₃, x₁₂, x₂₃, x₃₁, iP, iR₂, iJ, PW, fun v hv ↦ hUW (hR v (hR' v hv)), JW,
        Ps.symm, x₁U R' fun v hv ↦ hR v (hR' v hv), J₂, (RP.mono hR' fun _ h ↦ h).symm, RJ, JP⟩
  · exact noend x₂ R' x₁₂.symm iR₂ fun v hv ↦ hR v (hR' v hv)

/- Let `W` be connected and `NoShortLeg` hold. If three pairwise nonadjacent neighbours of `z` in
`X` are joined two by two in `W` apart from the third one, then there is a pyramid with legs
starting in `X`. -/
theorem NoPyramidIn.false (hG : G.EvenHoleFree) (hX : G.NoShortLeg W z X)
    (hno : G.NoPyramidIn W z X) (hW : G.ConnOn W) (hzW : ∀ w ∈ W, w ≠ z ∧ ¬ G.Adj z w)
    {x₁ x₂ x₃ : V} (h₁ : x₁ ∈ X) (h₂ : x₂ ∈ X) (h₃ : x₃ ∈ X) (z₁ : G.Adj z x₁) (z₂ : G.Adj z x₂)
    (z₃ : G.Adj z x₃) (x₁₂ : G.Apart [x₁] [x₂]) (x₂₃ : G.Apart [x₂] [x₃]) (x₃₁ : G.Apart [x₃] [x₁])
    {U₁ U₂ U₃ : Set V} (c₁ : G.ConnOn U₁) (w₁ : U₁ ⊆ W) (n₁ : ∀ w ∈ U₁, ¬ G.Adj w x₁)
    (a₁₂ : G.Attached U₁ x₂) (a₁₃ : G.Attached U₁ x₃) (c₂ : G.ConnOn U₂) (w₂ : U₂ ⊆ W)
    (n₂ : ∀ w ∈ U₂, ¬ G.Adj w x₂) (a₂₁ : G.Attached U₂ x₁) (a₂₃ : G.Attached U₂ x₃)
    (c₃ : G.ConnOn U₃) (w₃ : U₃ ⊆ W) (n₃ : ∀ w ∈ U₃, ¬ G.Adj w x₃) (a₃₁ : G.Attached U₃ x₁)
    (a₃₂ : G.Attached U₃ x₂) : False := by
  obtain ⟨hne, hn⟩ := apart_singleton.1 x₁₂
  obtain ⟨P, iP, P0, hP⟩ := exists_indList c₃ hne hn a₃₁ a₃₂
  have PW : ∀ v ∈ P, v ∈ W := fun v hv ↦ w₃ (hP v hv)
  have Ps : G.Apart [x₃] P := by
    intro c hc v hv
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨by rintro rfl; exact (hzW _ (PW _ hv)).2 z₃, fun h ↦ n₃ v (hP v hv) h.symm⟩
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil P P0
  obtain ⟨J, hJ, JP, ⟨iJ, J₂⟩ | ⟨iJ, J₁⟩⟩ := hno.exists_path hG hX hzW h₁ h₂ h₃ z₁ z₂ z₃ x₁₂ x₃₁
    x₂₃.symm iP PW Ps hW subset_rfl (by obtain ⟨u, hu, h⟩ := a₁₃; exact ⟨u, w₁ hu, h⟩)
    ⟨c, by simp [hc], .inl (PW c hc)⟩
  · exact hno.false_of_path hG hX hW hzW h₁ h₂ h₃ z₁ z₂ z₃ x₁₂ x₂₃ x₃₁ iP PW Ps iJ hJ JP J₂ c₁ w₁ n₁
      a₁₂ a₁₃
  · exact hno.false_of_path hG hX hW hzW (x₁ := x₂) (x₂ := x₁) (P := P.reverse) h₂ h₁ h₃ z₂ z₁ z₃
      x₁₂.symm x₃₁.symm x₂₃.symm (by simpa using iP.reverse)
      (fun v hv ↦ PW v (List.mem_reverse.1 hv))
      (Apart.reverse_right.2 Ps) iJ hJ (Apart.reverse_right.2 JP) J₁ c₂ w₂ n₂ a₂₁ a₂₃

end SimpleGraph
