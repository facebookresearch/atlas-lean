/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Attached

/-!
# Five neighbours of a vertex on an induced path

In an even-hole-free graph, let `f 0, …, f 4` be an induced path in the neighbourhood of `z`, and
`U` a connected set apart from `z` containing neighbours of `f 1` and `f 2`. If the neighbours of
`f 2` in `U` form a clique and the rest of `U` is connected, then this rest does not contain
neighbours of both `f 0` and `f 4` (`IsFivePath.false_of_attached`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem OnlyFirst.of_append {A B : List V} {c : V} (h : G.OnlyFirst (A ++ B) c)
    (hA : A ≠ []) :
    G.OnlyFirst A c := by
  obtain ⟨a, A, rfl⟩ := List.exists_cons_of_ne_nil hA
  obtain ⟨x, t, h1, h2, h3⟩ := h
  rw [List.cons_append, List.cons_eq_cons] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact ⟨a, A, rfl, h2, fun w hw ↦ h3 w (List.mem_append_left _ hw)⟩

private theorem OnlyLast.of_append {A B : List V} {c : V} (h : G.OnlyLast (A ++ B) c)
    (hB : B ≠ []) :
    G.OnlyLast B c := by
  have := (OnlyFirst.of_append (A := B.reverse) (B := A.reverse) (by simpa using h.reverse)
    (by simpa using hB)).reverse
  simpa using this

private theorem OnlyLast.append {A B : List V} {c : V} (h : G.OnlyLast B c)
    (hA : ∀ w ∈ A, ¬ G.Adj w c) :
    G.OnlyLast (A ++ B) c := by
  obtain ⟨t, e, rfl, h1, h2⟩ := h
  refine ⟨A ++ t, e, by simp, h1, fun w hw ↦ ?_⟩
  rcases List.mem_append.1 hw with hw | hw
  exacts [hA w hw, h2 w hw]

private theorem OnlyFirst.append {A B : List V} {c : V} (h : G.OnlyFirst A c)
    (hB : ∀ w ∈ B, ¬ G.Adj w c) :
    G.OnlyFirst (A ++ B) c := by
  obtain ⟨a, t, rfl, h1, h2⟩ := h
  refine ⟨a, t ++ B, by simp, h1, fun w hw ↦ ?_⟩
  rcases List.mem_append.1 hw with hw | hw
  exacts [h2 w hw, hB w hw]

/-- A path between two nonadjacent vertices through a connected set, with its contacts. -/
private theorem ConnOn.exists_path {U : Set V} (hU : G.ConnOn U) {x y : V} (hxy : x ≠ y)
    (hn : ¬ G.Adj x y) (hx : ∃ u ∈ U, G.Adj u x) (hy : ∃ u ∈ U, G.Adj u y) :
    ∃ l, G.IndList l ∧ (∀ w ∈ l, w ∈ U) ∧ G.OnlyFirst l x ∧ G.OnlyLast l y := by
  obtain ⟨u, hu, hux⟩ := hx
  obtain ⟨v, hv, hvy⟩ := hy
  obtain ⟨l, hl, hl0, hlU⟩ := exists_indList hU hxy hn ⟨u, hu, hux.symm⟩ ⟨v, hv, hvy.symm⟩
  exact ⟨l, hl.tail.left, hlU, IndList.onlyFirst (l := l)
    (IndList.left (l₁ := x :: l) (l₂ := [y]) (by simpa using hl)) hl0, hl.tail.onlyLast hl0⟩

namespace IsFivePath

variable {z : V} {f : ℕ → V}

private theorem cross (F : G.IsFivePath z f) (hG : G.EvenHoleFree) {l : List V} (hl : G.IndList l)
    (hz : ∀ w ∈ l, w ≠ z ∧ ¬ G.Adj z w) (h2 : ∀ w ∈ l, ¬ G.Adj w (f 2)) (h4 : G.OnlyLast l (f 4))
    (h1 : ∃ w ∈ l, G.Adj w (f 1)) : ∃ w ∈ l, G.Adj w (f 3) := by
  obtain ⟨A, x, B, rfl, hx, hB⟩ := List.exists_last h1
  obtain ⟨w, hw, h⟩ :=
    F.exists_three_list hG hl.right (fun w hw ↦ hz w (List.mem_append_right _ hw))
    ⟨x, B, rfl, hx, hB⟩ (fun w hw ↦ h2 w (List.mem_append_right _ hw)) (h4.of_append (by simp))
  exact ⟨w, List.mem_append_right _ hw, h⟩

private theorem no_component (F : G.IsFivePath z f) (hG : G.EvenHoleFree) {C : Set V}
    (hC : G.ConnOn C) (hzC : ∀ w ∈ C, w ≠ z ∧ ¬ G.Adj z w) (h2 : ∀ w ∈ C, ¬ G.Adj w (f 2))
    (h3 : ∀ w ∈ C, ¬ G.Adj w (f 3)) {w c : V} (hw : w ≠ z ∧ ¬ G.Adj z w) (hw1 : G.Adj w (f 1))
    (hw2 : ¬ G.Adj w (f 2)) (hc : c ∈ C) (hwc : G.Adj w c) (h4 : ∃ u ∈ C, G.Adj u (f 4)) :
    False := by
  have hf := F.far (x := 1) (y := 4) (by omega) (by omega) (by omega)
  obtain ⟨u, hu, hu4⟩ := h4
  obtain ⟨l, hl, hlC, l1, l4⟩ := (hC.insert_vertex hc hwc).exists_path hf.1 hf.2
    ⟨w, .inl rfl, hw1⟩ ⟨u, .inr hu, hu4⟩
  obtain ⟨v, hv, hv3⟩ := F.exists_three_list hG hl (fun v hv ↦ by
    rcases hlC v hv with rfl | h
    exacts [hw, hzC v h]) l1 (fun v hv ↦ by
    rcases hlC v hv with rfl | h
    exacts [hw2, h2 v h]) l4
  rcases hlC v hv with rfl | h
  · exact F.not_two hG hw (by omega) (by omega) (by omega) hw1 hv3
  · exact h3 v h hv3

/-- Let `U` be a connected set apart from `z` which avoids the neighbours of `f 2` and contains a
neighbour of `f 1` or `f 3`. A path in `U` from its only neighbour of `f 0` to its only neighbour of
`f 4` contains neighbours of `f 1` and of `f 3`. -/
private theorem sees_both (F : G.IsFivePath z f) (hG : G.EvenHoleFree) {U : Set V} (hU : G.ConnOn U)
    (hzU : ∀ w ∈ U, w ≠ z ∧ ¬ G.Adj z w) (h2 : ∀ w ∈ U, ¬ G.Adj w (f 2))
    (hs : ∃ w ∈ U, G.Adj w (f 1) ∨ G.Adj w (f 3)) {l : List V} (hl : G.IndList l)
    (hlU : ∀ w ∈ l, w ∈ U) (h0 : G.OnlyFirst l (f 0)) (h4 : G.OnlyLast l (f 4)) :
    (∃ w ∈ l, G.Adj w (f 1)) ∧ ∃ w ∈ l, G.Adj w (f 3) := by
  have hz : ∀ w ∈ l, w ≠ z ∧ ¬ G.Adj z w := fun w hw ↦ hzU w (hlU w hw)
  have c13 := F.cross hG hl hz (fun w hw ↦ h2 w (hlU w hw)) h4
  have c31 : (∃ w ∈ l, G.Adj w (f 3)) → ∃ w ∈ l, G.Adj w (f 1) := fun h ↦ by
    have := F.symm.cross hG hl.reverse (by simpa using hz)
      (by simpa using fun w hw ↦ h2 w (hlU w hw)) h0.reverse (by simpa using h)
    simpa using this
  by_cases h1 : ∃ w ∈ l, G.Adj w (f 1)
  · exact ⟨h1, c13 h1⟩
  by_cases h3 : ∃ w ∈ l, G.Adj w (f 3)
  · exact ⟨c31 h3, h3⟩
  exfalso
  push Not at h1 h3
  obtain ⟨a, l', rfl, h5, -⟩ := id h0
  obtain ⟨C, hC, hCU, hlC, w, hw, hpw, c, hc, hwc⟩ := hU.exists_component
    (p := fun w ↦ G.Adj w (f 1) ∨ G.Adj w (f 3)) hl
    (fun w hw ↦ ⟨hlU w hw, by simpa using ⟨h1 w hw, h3 w hw⟩⟩) hs
  have h4C : ∃ u ∈ C, G.Adj u (f 4) := by
    obtain ⟨t, e, h6, h7, -⟩ := h4
    exact ⟨e, hlC e (by rw [h6]; simp), h7⟩
  rcases hpw with hpw | hpw
  · exact F.no_component hG hC (fun v hv ↦ hzU v (hCU v hv).1) (fun v hv ↦ h2 v (hCU v hv).1)
      (fun v hv h ↦ (hCU v hv).2 (.inr h)) (hzU w hw) hpw (h2 w hw) hc hwc h4C
  · exact F.symm.no_component hG hC (fun v hv ↦ hzU v (hCU v hv).1)
      (fun v hv ↦ h2 v (hCU v hv).1) (fun v hv h ↦ (hCU v hv).2 (.inl h)) (hzU w hw) hpw (h2 w hw)
      hc hwc ⟨a, hlC a (by simp), h5⟩

/-- For `U` as in `sees_both`, an induced path from a neighbour `r` of `f 2` through `U` to its only
neighbour of `f 4` contains no neighbour of `f 0`. -/
private theorem no_zero (F : G.IsFivePath z f) (hG : G.EvenHoleFree) {U : Set V} (hU : G.ConnOn U)
    (hzU : ∀ w ∈ U, w ≠ z ∧ ¬ G.Adj z w) (h2 : ∀ w ∈ U, ¬ G.Adj w (f 2))
    (hs : ∃ w ∈ U, G.Adj w (f 1) ∨ G.Adj w (f 3)) {r : V} (hr : r ≠ z ∧ ¬ G.Adj z r)
    (hr2 : G.Adj r (f 2)) {l : List V} (hl : G.IndList (r :: l)) (hlU : ∀ w ∈ l, w ∈ U)
    (h4 : G.OnlyLast (r :: l) (f 4)) : ∀ w ∈ r :: l, ¬ G.Adj w (f 0) := by
  intro w hw h0
  have hz : ∀ w ∈ r :: l, w ≠ z ∧ ¬ G.Adj z w := by
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    exacts [hr, hzU w (hlU w hw)]
  rcases List.mem_cons.1 hw with rfl | hw
  · exact F.not_two hG hr (by omega) (by omega) (by omega) hr2 h0
  · obtain ⟨A, x, B, rfl, hx, hB⟩ := List.exists_last (p := fun v ↦ G.Adj v (f 0)) ⟨w, hw, h0⟩
    have hin : ∀ v ∈ x :: B, v ∈ A ++ x :: B := fun v hv ↦ List.mem_append_right _ hv
    obtain ⟨⟨v, hv, h1⟩, -⟩ := F.sees_both hG hU hzU h2 hs hl.tail.right
      (fun v hv ↦ hlU v (hin v hv)) ⟨x, B, rfl, hx, hB⟩
      (OnlyLast.of_append (A := r :: A) (by simpa using h4) (by simp))
    exact (F.marks_list hG hl hz ⟨r, _, rfl, hr2, fun w hw ↦ h2 w (hlU w hw)⟩ h4).1 v (hin v hv) h1

/-- For `U` as in `sees_both`, let an induced path start at a neighbour of `f 2` and continue in `U`
to a neighbour of `f 4`. No neighbour of `f 0` comes before its first neighbour of `f 4`. -/
private theorem no_early (F : G.IsFivePath z f) (hG : G.EvenHoleFree) {U : Set V} (hU : G.ConnOn U)
    (hzU : ∀ w ∈ U, w ≠ z ∧ ¬ G.Adj z w) (h2 : ∀ w ∈ U, ¬ G.Adj w (f 2))
    (hs : ∃ w ∈ U, G.Adj w (f 1) ∨ G.Adj w (f 3)) {r : V} (hr : r ≠ z ∧ ¬ G.Adj z r)
    (hr2 : G.Adj r (f 2)) {l X S : List V} {w : V} (hl : G.IndList (r :: l))
    (hlU : ∀ w ∈ l, w ∈ U) (he : r :: l = X ++ [w] ++ S) (hX : ∀ v ∈ X, ¬ G.Adj v (f 4))
    (hw : G.Adj w (f 0)) (hw4 : ¬ G.Adj w (f 4)) (hS : ∃ v ∈ S, G.Adj v (f 4)) : False := by
  obtain ⟨S₁, v, S₂, rfl, hv, hS₁⟩ := List.exists_first hS
  have hr' : ∃ l', X ++ [w] ++ S₁ ++ [v] = r :: l' ∧ ∀ u ∈ l', u ∈ l := by
    cases X with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons_eq_cons] at he ⊢
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨_, ⟨rfl, rfl⟩, fun u hu ↦ by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; tauto⟩
    | cons a X =>
      simp only [List.cons_append, List.cons_eq_cons] at he ⊢
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨_, ⟨rfl, rfl⟩, fun u hu ↦ by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; tauto⟩
  obtain ⟨l', h1, h3⟩ := hr'
  have hl' : G.IndList (X ++ [w] ++ S₁ ++ [v]) := by
    refine IndList.left (l₂ := S₂) ?_
    rw [he] at hl
    simpa using hl
  refine F.no_zero hG hU hzU h2 hs hr hr2 (h1 ▸ hl') (fun u hu ↦ hlU u (h3 u hu))
    (h1 ▸ ⟨X ++ [w] ++ S₁, v, rfl, hv, fun u hu ↦ ?_⟩) w (by rw [← h1]; simp) hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with (hu | rfl) | hu
  exacts [hX u hu, hw4, hS₁ u hu]

/-- The main case of `false_of_attached`: a set `U` as in `sees_both` next to a neighbour of `f 2`
apart from `z` does not contain neighbours of both `f 0` and `f 4`. -/
private theorem false_of_sees (F : G.IsFivePath z f) (hG : G.EvenHoleFree) {U : Set V}
    (hU : G.ConnOn U) (hzU : ∀ w ∈ U, w ≠ z ∧ ¬ G.Adj z w) (h2 : ∀ w ∈ U, ¬ G.Adj w (f 2))
    (hs : ∃ w ∈ U, G.Adj w (f 1) ∨ G.Adj w (f 3)) {r : V} (hr : r ≠ z ∧ ¬ G.Adj z r)
    (hr2 : G.Adj r (f 2)) (hrU : ∃ c ∈ U, G.Adj r c) (h0 : ∃ w ∈ U, G.Adj w (f 0))
    (h4 : ∃ w ∈ U, G.Adj w (f 4)) : False := by
  have hf := F.far (x := 0) (y := 4) (by omega) (by omega) (by omega)
  obtain ⟨J, hJ, hJU, J0, J4⟩ := hU.exists_path hf.1 hf.2 h0 h4
  obtain ⟨s1, s3⟩ := F.sees_both hG hU hzU h2 hs hJ hJU J0 J4
  have hrU' : r ∉ U := fun h ↦ h2 r h hr2
  -- a path from `r` to the first contact with `J`
  obtain ⟨A, v, hR, hRr, hv, hA⟩ : ∃ A v, G.IndList (A ++ [v]) ∧
      (∃ R', A ++ [v] = r :: R' ∧ ∀ w ∈ R', w ∈ U ∧ w ∉ J) ∧ (∃ j ∈ J, G.Adj v j) ∧
      ∀ w ∈ A, ∀ j ∈ J, ¬ G.Adj w j := by
    by_cases hrJ : ∃ j ∈ J, G.Adj r j
    · exact ⟨[], r, trivial, ⟨[], rfl, by simp⟩, hrJ, by simp⟩
    push Not at hrJ
    obtain ⟨c, hc, hrc⟩ := hrU
    obtain ⟨j₁, t, rfl, -, -⟩ := id J0
    have hj₁ : j₁ ∈ U := hJU j₁ (by simp)
    have hcj : c ≠ j₁ := by rintro rfl; exact hrJ c (by simp) hrc
    have hj₁U : G.Attached U j₁ := by
      rcases (hU j₁ hj₁ c hc).cases_head with h | ⟨u, h, -⟩
      · exact absurd h.symm hcj
      · exact ⟨u, h.2, h.1⟩
    obtain ⟨l, hl, -, hlU⟩ := exists_indList hU (x := r) (y := j₁)
      (by rintro rfl; exact hrU' hj₁) (hrJ j₁ (by simp)) ⟨c, hc, hrc⟩ hj₁U
    have hex : ∃ w ∈ r :: l, ∃ j ∈ j₁ :: t, G.Adj w j := by
      by_cases h : l = []
      · subst h; exact ⟨r, by simp, j₁, by simp, hl.1⟩
      · obtain ⟨t', e, h1, h2, -⟩ := (hl.tail).onlyLast h
        exact ⟨e, by rw [h1]; simp, j₁, by simp, h2⟩
    obtain ⟨A, v, B, h1, hv, hA⟩ := List.exists_first hex
    have hR : G.IndList (A ++ [v]) := by
      refine IndList.left (l₂ := B ++ [j₁]) ?_
      have : r :: (l ++ [j₁]) = A ++ [v] ++ (B ++ [j₁]) := by
        rw [← List.cons_append, h1]; simp
      rw [← this]; exact hl
    refine ⟨A, v, hR, ?_, hv, fun w hw j hj h ↦ hA w hw ⟨j, hj, h⟩⟩
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons_eq_cons] at h1
      exact ⟨[], by simp [h1.1], by simp⟩
    | cons a A =>
      simp only [List.cons_append, List.cons_eq_cons] at h1
      obtain ⟨rfl, rfl⟩ := h1
      refine ⟨A ++ [v], by simp, fun w hw ↦ ⟨hlU w ?_, fun hwJ ↦ ?_⟩⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto
      · -- the predecessor of `w` on the path is attached to `J`
        obtain ⟨X, Y, hXY⟩ := List.append_of_mem hw
        have h5 : G.IndList (r :: X ++ w :: Y) := by
          rw [List.cons_append, ← hXY]; simpa using hR
        obtain ⟨X', p, hp⟩ : ∃ X' p, r :: X = X' ++ [p] :=
          ⟨(r :: X).dropLast, (r :: X).getLast (by simp),
            (List.dropLast_append_getLast (by simp)).symm⟩
        rw [hp, List.append_assoc, List.singleton_append] at h5
        have hpw := h5.apart_of_append.2.2
        have hpA : p ∈ r :: A := by
          have : (X' ++ [p]) ++ (w :: Y) = (r :: A) ++ [v] := by
            rw [← hp, List.cons_append, ← hXY]; simp
          rcases List.append_eq_append_iff.1 this with ⟨a', h6, -⟩ | ⟨c', h6, h7⟩
          · rw [h6]; simp
          · cases c' with
            | nil => rw [List.append_nil] at h6; rw [← h6]; simp
            | cons d c' => simp at h7
        exact hA p hpA ⟨w, hwJ, hpw⟩
  obtain ⟨R', hR', hR'U⟩ := hRr
  have hzR : ∀ w ∈ A ++ [v], w ≠ z ∧ ¬ G.Adj z w := by
    rw [hR']; intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    exacts [hr, hzU w (hR'U w hw).1]
  have hRJ : ∀ w ∈ A ++ [v], w ∉ J := by
    rw [hR']; intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    exacts [fun h ↦ hrU' (hJU _ h), (hR'U w hw).2]
  have hAJ : ∀ {K : List V}, (∀ j ∈ K, j ∈ J) → G.Apart A K := fun hK w hw j hj ↦
    ⟨by rintro rfl; exact hRJ w (by simp [hw]) (hK w hj), hA w hw j (hK j hj)⟩
  -- the first and the last contact of `v` with `J`
  obtain ⟨J₁, a, J₂, hJa, hva, hJ₁⟩ := List.exists_first hv
  obtain ⟨K₁, b, K₂, hJb, hvb, hK₂⟩ := List.exists_last hv
  have hvJ : ∀ j ∈ J, v ≠ j := by rintro j hj rfl; exact hRJ v (by simp) hj
  have hvm : ∀ {K : List V}, (∀ j ∈ K, j ∈ J) → (∀ j ∈ K, ¬ G.Adj v j) → G.Apart [v] K := by
    intro K h1 h2 w hw j hj
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨hvJ j (h1 j hj), h2 j hj⟩
  have mJ₁ : ∀ j ∈ J₁ ++ [a], j ∈ J := by
    intro j hj
    rw [hJa]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; tauto
  have mK₂ : ∀ j ∈ b :: K₂, j ∈ J := by
    intro j hj; rw [hJb]; exact List.mem_append_right _ hj
  have iJ₁ : G.IndList (J₁ ++ [a]) := by
    refine IndList.left (l₂ := J₂) ?_; rw [hJa] at hJ; simpa using hJ
  have iK₂ : G.IndList (b :: K₂) := by rw [hJb] at hJ; exact hJ.right
  have L₀ : G.PathLink (A ++ [v]) (J₁ ++ [a]).reverse := by
    refine ⟨A, v, a, J₁.reverse, rfl, by simp, hva,
      hAJ (fun j hj ↦ mJ₁ j (by simpa [or_comm] using hj)),
      hvm (fun j hj ↦ mJ₁ j (by simp at hj; simp [hj])) (fun j hj ↦ hJ₁ j (by simpa using hj))⟩
  have L₄ : G.PathLink (A ++ [v]) (b :: K₂) :=
    ⟨A, v, b, K₂, rfl, rfl, hvb, hAJ mK₂, hvm (fun j hj ↦ mK₂ j (by simp [hj])) hK₂⟩
  have D₀ := L₀.glue hR iJ₁.reverse
  have D₄ := L₄.glue hR iK₂
  have U₀ : ∀ w ∈ R' ++ (J₁ ++ [a]).reverse, w ∈ U := by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    exacts [(hR'U w hw).1, hJU w (mJ₁ w (List.mem_reverse.1 hw))]
  have U₄ : ∀ w ∈ R' ++ b :: K₂, w ∈ U := by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    exacts [(hR'U w hw).1, hJU w (mK₂ w hw)]
  have J₁0 : G.OnlyFirst (J₁ ++ [a]) (f 0) :=
    OnlyFirst.of_append (B := J₂) (by rw [hJa] at J0; simpa using J0) (by simp)
  have K₂4 : G.OnlyLast (b :: K₂) (f 4) := by rw [hJb] at J4; exact J4.of_append (by simp)
  -- `f 0` and `f 4` are not seen before the path reaches `J`
  have hR04 : ∀ w ∈ A ++ [v], ¬ (G.Adj w (f 0) ∨ G.Adj w (f 4)) := by
    by_contra! hc
    obtain ⟨X, w, Y, h1, h3, h5⟩ := List.exists_first hc
    push Not at h5
    have h04 : ∀ u, u ≠ z ∧ ¬ G.Adj z u → G.Adj u (f 0) → ¬ G.Adj u (f 4) := fun u hu a b ↦
      F.not_two hG hu (by omega) (by omega) (by omega) a b
    have hwz := hzR w (by rw [h1]; simp)
    rcases h3 with h3 | h3
    · refine F.no_early hG hU hzU h2 hs hr hr2 (l := R' ++ b :: K₂) (X := X) (w := w)
        (S := Y ++ b :: K₂) (by rw [← List.cons_append, ← hR']; exact D₄) U₄
        (by rw [← List.cons_append, ← hR', h1]; simp) (fun u hu ↦ (h5 u hu).2) h3 (h04 w hwz h3) ?_
      obtain ⟨t, e, h6, h7, -⟩ := K₂4
      exact ⟨e, by rw [h6]; simp, h7⟩
    · refine F.symm.no_early hG hU hzU h2 (by simpa [or_comm] using hs) hr hr2
        (l := R' ++ (J₁ ++ [a]).reverse) (X := X) (w := w)
        (S := Y ++ (J₁ ++ [a]).reverse) (by rw [← List.cons_append, ← hR']; exact D₀) U₀
        (by rw [← List.cons_append, ← hR', h1]; simp) (fun u hu ↦ (h5 u hu).1) h3
        (fun h ↦ h04 w hwz h h3) ?_
      obtain ⟨t, e, h6, h7, -⟩ := J₁0.reverse
      exact ⟨e, by rw [h6]; simp, h7⟩
  have D₀0 : G.OnlyLast (A ++ [v] ++ (J₁ ++ [a]).reverse) (f 0) :=
    J₁0.reverse.append fun w hw h ↦ hR04 w hw (.inl h)
  have D₄4 : G.OnlyLast (A ++ [v] ++ b :: K₂) (f 4) :=
    K₂4.append fun w hw h ↦ hR04 w hw (.inr h)
  have R2 : G.OnlyFirst (A ++ [v]) (f 2) := by
    rw [hR']; exact ⟨r, R', rfl, hr2, fun w hw ↦ h2 w (hR'U w hw).1⟩
  have D₀2 : G.OnlyFirst (A ++ [v] ++ (J₁ ++ [a]).reverse) (f 2) :=
    R2.append fun w hw ↦ h2 w (hJU w (mJ₁ w (List.mem_reverse.1 hw)))
  have D₄2 : G.OnlyFirst (A ++ [v] ++ b :: K₂) (f 2) := R2.append fun w hw ↦ h2 w (hJU w (mK₂ w hw))
  have z₀ : ∀ w ∈ A ++ [v] ++ (J₁ ++ [a]).reverse, w ≠ z ∧ ¬ G.Adj z w := by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    exacts [hzR w hw, hzU w (hJU w (mJ₁ w (List.mem_reverse.1 hw)))]
  have z₄ : ∀ w ∈ A ++ [v] ++ b :: K₂, w ≠ z ∧ ¬ G.Adj z w := by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    exacts [hzR w hw, hzU w (hJU w (mK₂ w hw))]
  have zJ : ∀ w ∈ J, w ≠ z ∧ ¬ G.Adj z w := fun w hw ↦ hzU w (hJU w hw)
  -- parities
  have e₀ := F.even_length_far hG D₀ z₀ (x := 2) (y := 0) (by omega) (by omega) (by omega) D₀2 D₀0
  have e₄ := F.even_length_far hG D₄ z₄ (x := 2) (y := 4) (by omega) (by omega) (by omega) D₄2 D₄4
  have eJ := F.even_length_far hG hJ zJ (x := 0) (y := 4) (by omega) (by omega) (by omega) J0 J4
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    at e₀ e₄
  -- the two contacts are consecutive
  have hJJ := hJa.symm.trans hJb
  obtain rfl : J₂ = b :: K₂ := by
    rcases List.append_eq_append_iff.1 hJJ with ⟨a', h6, h7⟩ | ⟨c', h6, h7⟩
    · cases a' with
      | nil =>
        rw [List.nil_append, List.cons_eq_cons] at h7
        obtain ⟨rfl, rfl⟩ := h7
        rw [hJa] at eJ
        simp only [List.length_append, List.length_cons] at eJ
        omega
      | cons d M =>
        rw [List.cons_append, List.cons_eq_cons] at h7
        obtain ⟨rfl, rfl⟩ := h7
        cases M with
        | nil => rfl
        | cons e M =>
          exfalso
          have hI : G.IndList (J₁ ++ [a] ++ ([v] ++ b :: K₂)) := by
            have ap : G.Apart (J₁ ++ [a]) (b :: K₂) := by
              have := hJ; rw [hJa] at this
              have h8 := IndList.apart_of_append (l₁ := J₁) (x := a) (y := e) (l₂ := M ++ b :: K₂)
                (by simpa using this)
              rw [Apart.append_left]
              refine ⟨h8.1.mono (fun _ h ↦ h) (fun x hx ↦ ?_),
                h8.2.1.mono (fun _ h ↦ h) (fun x hx ↦ ?_)⟩
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
              · exact List.mem_append_right _ hx
            have l1 : G.PathLink (J₁ ++ [a]) ([v] ++ b :: K₂) := by
              refine PathLink.append_right ⟨J₁, a, v, [], rfl, rfl, hva.symm, ?_, by simp⟩ ap
              exact (hvm (fun j hj ↦ mJ₁ j (by simp [hj])) hJ₁).symm
            refine l1.glue iJ₁ (PathLink.glue ⟨[], v, b, K₂, rfl, rfl, hvb, by simp,
              hvm (fun j hj ↦ mK₂ j (by simp [hj])) hK₂⟩ trivial iK₂)
          have := F.even_length_far hG hI (by
              intro w hw
              simp only [List.mem_append] at hw
              rcases hw with hw | hw | hw
              · exact zJ w (mJ₁ w (List.mem_append.2 hw))
              · exact hzR w (List.mem_append_right _ hw)
              · exact zJ w (mK₂ w hw)) (x := 0) (y := 4) (by omega) (by omega) (by omega)
            (J₁0.append (by
              intro w hw h
              rcases List.mem_append.1 hw with hw | hw
              · exact hR04 w (List.mem_append_right _ hw) (.inl h)
              · obtain ⟨h9, t9, h10, -, h11⟩ := J0
                have hJe : h9 :: t9 = (J₁ ++ [a]) ++ (e :: M ++ b :: K₂) := by
                  rw [← h10, hJa]; simp
                cases J₁ with
                | nil =>
                  simp only [List.nil_append, List.cons_append, List.cons_eq_cons] at hJe
                  exact h11 w
                    (by rw [hJe.2]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hw)) h
                | cons c J₁ =>
                  simp only [List.cons_append, List.cons_eq_cons] at hJe
                  refine h11 w (by
                    rw [hJe.2]
                    exact List.mem_append_right _ (List.mem_cons_of_mem _
                      (List.mem_append_right _ hw))) h))
            (OnlyLast.append (OnlyLast.append K₂4 (fun w hw h ↦
              hR04 w (List.mem_append_right _ hw) (.inr h))) (by
              intro w hw h
              obtain ⟨t9, e9, h10, -, h11⟩ := J4
              have hJe : (J₁ ++ [a]) ++ (e :: M ++ b :: K₂) = t9 ++ [e9] := by
                rw [← h10, hJa]; simp
              rcases List.append_eq_append_iff.1 hJe with ⟨a', h12, -⟩ | ⟨c', h12, h13⟩
              · exact h11 w (by rw [h12]; exact List.mem_append_left _ hw) h
              · cases c' with
                | nil => rw [List.append_nil] at h12; exact h11 w (h12 ▸ hw) h
                | cons d c' => simp at h13))
          simp only [List.length_append, List.length_cons, List.length_nil] at this
          omega
    · cases c' with
      | nil =>
        rw [List.nil_append, List.cons_eq_cons] at h7
        obtain ⟨rfl, rfl⟩ := h7
        rw [hJa] at eJ
        simp only [List.length_append, List.length_cons] at eJ
        omega
      | cons d c' =>
        rw [List.cons_append, List.cons_eq_cons] at h7
        obtain ⟨rfl, -⟩ := h7
        exact absurd hvb (hJ₁ b (by rw [h6]; simp))
  -- which vertices are seen on which part
  have c₄ : A ++ [v] ++ b :: K₂ = r :: (R' ++ b :: K₂) := by rw [hR', List.cons_append]
  have c₀ : A ++ [v] ++ (J₁ ++ [a]).reverse = r :: (R' ++ (J₁ ++ [a]).reverse) := by
    rw [hR', List.cons_append]
  have m₄ := F.marks_list hG (c₄ ▸ D₄) (c₄ ▸ z₄) (c₄ ▸ D₄2) (c₄ ▸ D₄4)
  have m₀ := F.symm.marks_list hG (c₀ ▸ D₀) (c₀ ▸ z₀) (c₀ ▸ D₀2) (c₀ ▸ D₀0)
  have split : ∀ w ∈ J, w ∈ J₁ ++ [a] ∨ w ∈ b :: K₂ := by
    intro w hw
    rw [hJa] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto
  obtain ⟨x₁, hx₁, h₁⟩ := s1
  obtain ⟨x₃, hx₃, h₃⟩ := s3
  have hx₁' : x₁ ∈ J₁ ++ [a] := (split x₁ hx₁).resolve_right fun h ↦
    m₄.1 x₁ (List.mem_append_right _ h) h₁
  have hx₃' : x₃ ∈ b :: K₂ := (split x₃ hx₃).resolve_left fun h ↦
    m₀.1 x₃ (List.mem_append_right _ (List.mem_reverse.2 h)) h₃
  have hr1 : ¬ G.Adj r (f 1) := fun h ↦
    m₄.2 h x₃ (List.mem_cons_of_mem _ (List.mem_append_right _ hx₃')) h₃
  obtain ⟨X₁, x, X₂, hX, hx, hX₂⟩ := List.exists_last (p := fun w ↦ G.Adj w (f 1)) ⟨x₁, hx₁', h₁⟩
  have hJX : J = X₁ ++ (x :: X₂ ++ b :: K₂) := by
    have : J = J₁ ++ [a] ++ b :: K₂ := by rw [hJa]; simp
    rw [this, hX]; simp
  have hx1 : G.OnlyFirst (x :: X₂) (f 1) := ⟨x, X₂, rfl, hx, hX₂⟩
  have o1 := F.even_length_far hG (l := x :: X₂ ++ b :: K₂) (by rw [hJX] at hJ; exact hJ.right)
    (fun w hw ↦ zJ w (by rw [hJX]; exact List.mem_append_right _ hw)) (x := 1) (y := 4) (by omega)
    (by omega) (by omega) (hx1.append fun w hw ↦ m₄.1 w (List.mem_append_right _ hw))
    (by rw [hJX] at J4; exact J4.of_append (by simp))
  have cX : A ++ [v] ++ (J₁ ++ [a]).reverse = A ++ [v] ++ (x :: X₂).reverse ++ X₁.reverse := by
    rw [hX]; simp
  have o2 := F.odd_length_near hG (l := A ++ [v] ++ (x :: X₂).reverse)
    (by rw [cX] at D₀; exact D₀.left)
    (fun w hw ↦ z₀ w (by rw [cX]; exact List.mem_append_left _ hw))
    (x := 2) (y := 1) (by omega) (by omega) (by omega)
    (by rw [cX] at D₀2; exact D₀2.of_append (by simp))
    (hx1.reverse.append (by
      rw [hR']; intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      exacts [hr1, m₄.1 w (List.mem_append_left _ hw)]))
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    at o1 o2
  omega

/- **Five neighbours on an induced path.** Let `f 0, …, f 4` be an induced path in the neighbourhood
of `z`, and `U` a connected set apart from `z` containing neighbours of `f 1` and `f 2`. If the
neighbours of `f 2` in `U` form a clique and the rest of `U` is connected, then this rest does not
contain neighbours of both `f 0` and `f 4`. -/
theorem false_of_attached (F : G.IsFivePath z f) (hG : G.EvenHoleFree) {U : Set V} (hU : G.ConnOn U)
    (hzU : ∀ w ∈ U, w ≠ z ∧ ¬ G.Adj z w) (hQ : G.IsClique {w | w ∈ U ∧ G.Adj w (f 2)})
    (hU' : G.ConnOn {w | w ∈ U ∧ ¬ G.Adj w (f 2)}) (h1 : ∃ w ∈ U, G.Adj w (f 1))
    (h2 : ∃ w ∈ U, G.Adj w (f 2)) (h0 : ∃ w ∈ U, ¬ G.Adj w (f 2) ∧ G.Adj w (f 0))
    (h4 : ∃ w ∈ U, ¬ G.Adj w (f 2) ∧ G.Adj w (f 4)) : False := by
  obtain ⟨u₀, hu₀, hu₀2, hu₀0⟩ := h0
  obtain ⟨u₄, hu₄, hu₄2, hu₄4⟩ := h4
  -- a neighbour of `f 2` attached to the rest
  obtain ⟨C, -, hCU, -, r, hr, hr2, c, hc, hrc⟩ := hU.exists_component (p := fun w ↦ G.Adj w (f 2))
    (a := u₀) (l := []) trivial (by simpa using ⟨hu₀, hu₀2⟩) h2
  have hcU := hCU c hc
  by_cases hs : ∃ w ∈ {w | w ∈ U ∧ ¬ G.Adj w (f 2)}, G.Adj w (f 1) ∨ G.Adj w (f 3)
  · exact F.false_of_sees hG hU' (fun w hw ↦ hzU w hw.1) (fun w hw ↦ hw.2) hs (hzU r hr) hr2
      ⟨c, hcU, hrc⟩ ⟨u₀, ⟨hu₀, hu₀2⟩, hu₀0⟩ ⟨u₄, ⟨hu₄, hu₄2⟩, hu₄4⟩
  push Not at hs
  -- a path from an attached neighbour of `f 2` to a neighbour of `f 0` or `f 4`
  have path : ∀ s ∈ U, G.Adj s (f 2) → (∃ c ∈ U, ¬ G.Adj c (f 2) ∧ G.Adj s c) → ∀ y ≤ 4, y = 0 ∨
    y = 4 →
      ∃ l, G.IndList (s :: l) ∧ (∀ w ∈ l, w ∈ U ∧ ¬ G.Adj w (f 2)) ∧ G.OnlyLast (s :: l) (f y) := by
    rintro s hs hs2 ⟨c, hc, hc2, hsc⟩ y hy hy'
    have hf := F.far (x := 2) (y := y) (by omega) hy (by omega)
    obtain ⟨l, hl, hlU, l1, l2⟩ := (hU'.insert_vertex (w := s) (c := c) ⟨hc, hc2⟩ hsc).exists_path
      hf.1 hf.2 ⟨s, .inl rfl, hs2⟩ (by
        rcases hy' with rfl | rfl
        exacts [⟨u₀, .inr ⟨hu₀, hu₀2⟩, hu₀0⟩, ⟨u₄, .inr ⟨hu₄, hu₄2⟩, hu₄4⟩])
    obtain ⟨a, t, rfl, h5, h6⟩ := l1
    have ha : a = s := by
      rcases hlU a (by simp) with h | h
      exacts [h, absurd h5 h.2]
    subst ha
    refine ⟨t, hl, fun w hw ↦ ?_, l2⟩
    rcases hlU w (by simp [hw]) with h | h
    · exact absurd (h ▸ h5) (h6 w hw)
    · exact h
  -- such a neighbour of `f 2` sees neither `f 1` nor `f 3`
  have key : ∀ (y : ℕ), y = 0 ∨ y = 4 → ∀ x, x ≤ 4 → (x = y + 1 ∨ y = x + 1) → ∀ s ∈ U,
      G.Adj s (f 2) → (∃ c ∈ U, ¬ G.Adj c (f 2) ∧ G.Adj s c) → ¬ G.Adj s (f x) := by
    intro y hy x hx hxy s hsU hs2 hsc h
    obtain ⟨l, hl, hlU, l2⟩ := path s hsU hs2 hsc y (by omega) hy
    have hz : ∀ w ∈ s :: l, w ≠ z ∧ ¬ G.Adj z w := by
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      exacts [hzU _ hsU, hzU w (hlU w hw).1]
    have e1 := F.even_length_far hG hl hz (x := 2) (y := y) (by omega) (by omega) (by omega)
      ⟨s, l, rfl, hs2, fun w hw ↦ (hlU w hw).2⟩ l2
    have e2 := F.odd_length_near hG hl hz (x := x) (y := y) hx (by omega) (by omega)
      ⟨s, l, rfl, h, fun w hw ↦ by
        have := hs w (hlU w hw)
        rcases (show x = 1 ∨ x = 3 by omega) with rfl | rfl
        exacts [this.1, this.2]⟩ l2
    omega
  obtain ⟨r₁, hr₁, hr₁1⟩ := h1
  have hr₁2 : G.Adj r₁ (f 2) := by
    by_contra h
    exact (hs r₁ ⟨hr₁, h⟩).1 hr₁1
  have hr₁c : ∀ c ∈ U, ¬ G.Adj c (f 2) → ¬ G.Adj r₁ c := fun c hc h h' ↦
    key 0 (.inl rfl) 1 (by omega) (by omega) r₁ hr₁ hr₁2 ⟨c, hc, h, h'⟩ hr₁1
  have hrr : r₁ ≠ r := by rintro rfl; exact hr₁c c hcU.1 hcU.2 hrc
  have hadj : G.Adj r₁ r := hQ ⟨hr₁, hr₁2⟩ ⟨hr, hr2⟩ hrr
  obtain ⟨l, hl, hlU, l2⟩ := path r hr hr2 ⟨c, hcU.1, hcU.2, hrc⟩ 4 le_rfl (.inr rfl)
  have hz : ∀ w ∈ r :: l, w ≠ z ∧ ¬ G.Adj z w := by
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    exacts [hzU _ hr, hzU w (hlU w hw).1]
  have e1 := F.even_length_far hG hl hz (x := 2) (y := 4) (by omega) (by omega) (by omega)
    ⟨r, l, rfl, hr2, fun w hw ↦ (hlU w hw).2⟩ l2
  have hr1 := key 0 (.inl rfl) 1 (by omega) (by omega) r hr hr2 ⟨c, hcU.1, hcU.2, hrc⟩
  have hl' : G.IndList (r₁ :: r :: l) := by
    refine IndList.cons_cons.2 ⟨hadj, fun a ha b hb ↦ ?_, hl⟩
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨by rintro rfl; exact (hlU _ hb).2 hr₁2, hr₁c b (hlU b hb).1 (hlU b hb).2⟩
  have e2 := F.even_length_far hG hl' (by
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      exacts [hzU _ hr₁, hz w hw]) (x := 1) (y := 4) (by omega) (by omega) (by omega)
    ⟨r₁, r :: l, rfl, hr₁1, fun w hw ↦ by
      rcases List.mem_cons.1 hw with rfl | hw
      exacts [hr1, (hs w (hlU w hw)).1]⟩
    (l2.append (A := [r₁]) (by
      intro w hw h
      obtain rfl := List.mem_singleton.1 hw
      exact F.not_two hG (hzU w hr₁) (by omega) (by omega) (by omega) hr₁1 h))
  simp only [List.length_cons] at e1 e2
  omega

end IsFivePath

end SimpleGraph
