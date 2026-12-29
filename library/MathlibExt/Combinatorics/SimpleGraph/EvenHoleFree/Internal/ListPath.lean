/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.InducedPath

/-!
# Induced paths as lists

`G.IndList l` says that `l` lists, in order, the vertices of an induced path, `G.Apart l₁ l₂` that
no vertex of `l₁` equals or is adjacent to a vertex of `l₂`, and `G.PathLink l₁ l₂` that the only
edge between `l₁` and `l₂` joins the last vertex of `l₁` to the first one of `l₂`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/- No vertex of `l₁` equals or is adjacent to a vertex of `l₂`. -/
def Apart (G : SimpleGraph V) (l₁ l₂ : List V) : Prop := ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y ∧ ¬ G.Adj x y

/- `l` lists, in order, the vertices of an induced path. -/
def IndList (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | x :: y :: l => G.Adj x y ∧ (∀ w ∈ l, x ≠ w ∧ ¬ G.Adj x w) ∧ IndList G (y :: l)

namespace Apart

variable {l l₁ l₂ l₃ : List V} {x y : V}

theorem symm (h : G.Apart l₁ l₂) : G.Apart l₂ l₁ :=
  fun x hx y hy ↦ ⟨(h y hy x hx).1.symm, fun h' ↦ (h y hy x hx).2 h'.symm⟩

@[simp] theorem nil_left : G.Apart [] l := by simp [Apart]

@[simp] theorem nil_right : G.Apart l [] := by simp [Apart]

@[simp] theorem append_left : G.Apart (l₁ ++ l₂) l ↔ G.Apart l₁ l ∧ G.Apart l₂ l := by
  simp only [Apart, List.mem_append]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (.inl hx), fun x hx ↦ h x (.inr hx)⟩,
    fun h x hx ↦ hx.elim (h.1 x) (h.2 x)⟩

@[simp] theorem append_right : G.Apart l (l₁ ++ l₂) ↔ G.Apart l l₁ ∧ G.Apart l l₂ := by
  simp only [Apart, List.mem_append]
  exact ⟨fun h ↦ ⟨fun x hx y hy ↦ h x hx y (.inl hy), fun x hx y hy ↦ h x hx y (.inr hy)⟩,
    fun h x hx y hy ↦ hy.elim (h.1 x hx y) (h.2 x hx y)⟩

theorem cons_left : G.Apart (x :: l₁) l ↔ G.Apart [x] l ∧ G.Apart l₁ l := by
  rw [← List.singleton_append, append_left]

theorem cons_right : G.Apart l (x :: l₁) ↔ G.Apart l [x] ∧ G.Apart l l₁ := by
  rw [← List.singleton_append, append_right]

@[simp] theorem reverse_left : G.Apart l₁.reverse l ↔ G.Apart l₁ l := by simp [Apart]

@[simp] theorem reverse_right : G.Apart l l₁.reverse ↔ G.Apart l l₁ := by simp [Apart]

theorem mono (h : G.Apart l₁ l₂) (h₁ : ∀ x ∈ l, x ∈ l₁) (h₂ : ∀ x ∈ l₃, x ∈ l₂) :
    G.Apart l l₃ := fun x hx y hy ↦ h x (h₁ x hx) y (h₂ y hy)

end Apart

theorem apart_singleton {x y : V} : G.Apart [x] [y] ↔ x ≠ y ∧ ¬ G.Adj x y := by
  simp [Apart]

namespace IndList

variable {l l₁ l₂ : List V} {x y : V}

@[simp] theorem singleton : G.IndList [x] := trivial

theorem cons_cons : G.IndList (x :: y :: l) ↔ G.Adj x y ∧ G.Apart [x] l ∧ G.IndList (y :: l) := by
  simp [IndList, Apart]

theorem tail (h : G.IndList (x :: l)) : G.IndList l := by
  cases l with
  | nil => trivial
  | cons y l => exact h.2.2

/-- Gluing at an edge. -/
private theorem glue (h₁ : G.IndList (l₁ ++ [x])) (h₂ : G.IndList (y :: l₂)) (hxy : G.Adj x y)
    (h₃ : G.Apart l₁ (y :: l₂)) (h₄ : G.Apart [x] l₂) : G.IndList (l₁ ++ x :: y :: l₂) := by
  induction l₁ with
  | nil => exact cons_cons.2 ⟨hxy, h₄, h₂⟩
  | cons a l ih =>
    cases l with
    | nil =>
      rw [List.cons_append, List.nil_append] at h₁ ⊢
      exact cons_cons.2 ⟨h₁.1, h₃, cons_cons.2 ⟨hxy, h₄, h₂⟩⟩
    | cons b l =>
      rw [List.cons_append, List.cons_append] at h₁ ⊢
      obtain ⟨h5, h6, h7⟩ := cons_cons.1 h₁
      rw [Apart.cons_left] at h₃
      refine cons_cons.2 ⟨h5, ?_, ih h7 h₃.2⟩
      rw [Apart.append_right] at h6 ⊢
      exact ⟨h6.1, by rw [Apart.cons_right]; exact ⟨h6.2, h₃.1⟩⟩

theorem left (h : G.IndList (l₁ ++ l₂)) : G.IndList l₁ := by
  induction l₁ with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l =>
      rw [List.cons_append, List.cons_append] at h
      obtain ⟨h1, h2, h3⟩ := cons_cons.1 h
      exact cons_cons.2 ⟨h1, (Apart.append_right.1 h2).1, ih h3⟩

theorem right (h : G.IndList (l₁ ++ l₂)) : G.IndList l₂ := by
  induction l₁ with
  | nil => exact h
  | cons a l ih => exact ih h.tail

theorem reverse (h : G.IndList l) : G.IndList l.reverse := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l =>
      obtain ⟨h1, h2, h3⟩ := cons_cons.1 h
      have := ih h3
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [List.reverse_cons] at this
      exact glue this singleton h1.symm (by simpa using h2.symm) (by simp)

/- The two sides of an edge of an induced path are apart, except for that edge. -/
theorem apart_of_append (h : G.IndList (l₁ ++ x :: y :: l₂)) :
    G.Apart l₁ (y :: l₂) ∧ G.Apart [x] l₂ ∧ G.Adj x y := by
  induction l₁ with
  | nil =>
    obtain ⟨h1, h2, -⟩ := cons_cons.1 h
    exact ⟨by simp, h2, h1⟩
  | cons a l ih =>
    have h' := ih h.tail
    refine ⟨?_, h'.2⟩
    rw [Apart.cons_left]
    refine ⟨?_, h'.1⟩
    cases l with
    | nil => exact (cons_cons.1 h).2.1
    | cons b l =>
      have := (cons_cons.1 h).2.1
      change G.Apart [a] (l ++ x :: y :: l₂) at this
      rw [Apart.append_right, Apart.cons_right] at this
      exact this.2.2

theorem ne_of_mem_left (h : G.IndList (l₁ ++ x :: l₂)) {w : V} (hw : w ∈ l₁) : w ≠ x := by
  rintro rfl
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hw
  rw [List.append_assoc, List.cons_append] at h
  cases b with
  | nil =>
    have := (h.right (l₁ := a)).1
    exact this.ne rfl
  | cons c b =>
    have := (cons_cons.1 (h.right (l₁ := a))).2.1 w (by simp) w (by simp)
    exact this.1 rfl

end IndList

/- The entries of a nonempty list `l` with `G.IndList l` form an induced path. -/
theorem IndList.isIndPath [Inhabited V] {l : List V} (h : G.IndList l) (hl : l ≠ []) :
    G.IsIndPath (fun i ↦ l.getD i default) (l.length - 1) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    cases l with
    | nil => intro i j hij hj; simp at hj; omega
    | cons b l =>
      obtain ⟨h1, h2, h3⟩ := IndList.cons_cons.1 h
      have ih := ih h3 (by simp)
      intro i j hij hj
      simp only [List.length_cons, Nat.add_sub_cancel] at hj ih
      obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      cases i with
      | zero =>
        cases j with
        | zero => simpa using ⟨h1.ne, h1⟩
        | succ j =>
          have hj' : j < l.length := by omega
          have hmem : l.getD j default ∈ l := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
            exact List.getElem_mem hj'
          have := h2 a (by simp) _ hmem
          simpa using ⟨this.1, this.2⟩
      | succ i =>
        have := ih i j (by omega) (by omega)
        simpa using this

/- An induced path of at least three vertices whose first and last vertices, and no others, are
adjacent to a vertex `z` off the path has an even number of vertices. -/
theorem EvenHoleFree.even_length (hG : G.EvenHoleFree) {a b z : V} {l : List V}
    (h : G.IndList (a :: (l ++ [b]))) (hl : l ≠ []) (ha : G.Adj z a) (hb : G.Adj z b)
    (hz : G.Apart [z] l) : Even l.length := by
  have : Inhabited V := ⟨z⟩
  have hp := h.isIndPath (by simp)
  have hlen : (a :: (l ++ [b])).length - 1 = l.length + 1 := by simp
  rw [hlen] at hp
  have hpos : 0 < l.length := List.length_pos_iff.2 hl
  have hval : ∀ i ≤ l.length + 1, (a :: (l ++ [b])).getD i default =
      if i = 0 then a else if h : i - 1 < l.length then l[i - 1] else b := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · obtain ⟨j, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      by_cases hj : j < l.length
      · simp [hj, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      · obtain rfl : j = l.length := by omega
        simp [List.getD_eq_getElem?_getD]
  have := hG.odd_of_apex hp (by omega) (z := z) ?_ ?_
  · rw [Nat.odd_iff] at this
    rw [Nat.even_iff]
    omega
  · intro i hi
    simp only [hval i hi]
    split_ifs with h0 h1
    · exact ha.ne.symm
    · exact (hz z (by simp) _ (List.getElem_mem h1)).1.symm
    · exact hb.ne.symm
  · intro i hi
    simp only [hval i hi]
    split_ifs with h0 h1
    · simp [h0, ha]
    · have := (hz z (by simp) _ (List.getElem_mem h1)).2
      simp only [this, false_iff]
      omega
    · simp only [hb, true_iff]
      omega

/- The only edge between `l₁` and `l₂` joins the last vertex of `l₁` to the first of `l₂`. -/
def PathLink (G : SimpleGraph V) (l₁ l₂ : List V) : Prop :=
  ∃ l a b l', l₁ = l ++ [a] ∧ l₂ = b :: l' ∧ G.Adj a b ∧ G.Apart l (b :: l') ∧ G.Apart [a] l'

namespace PathLink

variable {A B C l : List V} {x y z : V}

theorem ne_nil_left (h : G.PathLink A B) : A ≠ [] := by
  obtain ⟨l, a, b, l', rfl, -⟩ := h; simp

theorem ne_nil_right (h : G.PathLink A B) : B ≠ [] := by
  obtain ⟨l, a, b, l', -, rfl, -⟩ := h; simp

theorem reverse (h : G.PathLink A B) : G.PathLink B.reverse A.reverse := by
  obtain ⟨l, a, b, l', rfl, rfl, h1, h2, h3⟩ := h
  refine ⟨l'.reverse, b, a, l.reverse, by simp, by simp, h1.symm, ?_, ?_⟩
  · rw [Apart.cons_right] at h2 ⊢
    exact ⟨by simpa using h3.symm, by simpa using h2.2.symm⟩
  · rw [Apart.cons_right] at h2
    simpa using h2.1.symm

theorem append_left (h : G.PathLink B C) (h' : G.Apart A C) : G.PathLink (A ++ B) C := by
  obtain ⟨l, a, b, l', rfl, rfl, h1, h2, h3⟩ := h
  exact ⟨A ++ l, a, b, l', by simp, rfl, h1, by simp [h', h2], h3⟩

theorem append_right (h : G.PathLink A B) (h' : G.Apart A C) : G.PathLink A (B ++ C) := by
  obtain ⟨l, a, b, l', rfl, rfl, h1, h2, h3⟩ := h
  rw [Apart.append_left] at h'
  refine ⟨l, a, b, l' ++ C, rfl, by simp, h1, ?_, by simp [h3, h'.2]⟩
  rw [← List.cons_append, Apart.append_right]
  exact ⟨h2, h'.1⟩

theorem glue (h : G.PathLink A B) (hA : G.IndList A) (hB : G.IndList B) : G.IndList (A ++ B) := by
  obtain ⟨l, a, b, l', rfl, rfl, h1, h2, h3⟩ := h
  rw [List.append_assoc, List.singleton_append]
  exact hA.glue hB h1 h2 h3

/- Consecutive parts of an induced path are linked. -/
theorem of_append (h : G.IndList (A ++ B)) (hA : A ≠ []) (hB : B ≠ []) : G.PathLink A B := by
  obtain ⟨l, a, rfl⟩ : ∃ l a, A = l ++ [a] :=
    ⟨A.dropLast, A.getLast hA, (List.dropLast_append_getLast hA).symm⟩
  obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil hB
  rw [List.append_assoc, List.singleton_append] at h
  obtain ⟨h1, h2, h3⟩ := h.apart_of_append
  exact ⟨l, a, b, l', by simp, rfl, h3, h1, h2⟩

theorem singleton_iff : G.PathLink [x] (y :: l) ↔ G.Adj x y ∧ G.Apart [x] l := by
  constructor
  · rintro ⟨l₁, a, b, l', h1, h2, h3, -, h4⟩
    obtain ⟨rfl, rfl⟩ : l₁ = [] ∧ x = a := by
      cases l₁ with
      | nil => simpa using h1
      | cons c l₁ => simp at h1
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h2
    exact ⟨h3, h4⟩
  · rintro ⟨h1, h2⟩
    exact ⟨[], x, y, l, by simp, rfl, h1, by simp, h2⟩

end PathLink

/- Three induced paths linked cyclically form a triangle or an induced cycle, so in an
even-hole-free graph they have an odd number of vertices altogether. -/
theorem EvenHoleFree.odd_cycle (hG : G.EvenHoleFree) {A B C : List V} (hA : G.IndList A)
    (hB : G.IndList B) (hC : G.IndList C) (hAB : G.PathLink A B) (hBC : G.PathLink B C)
    (hCA : G.PathLink C A) : Odd (A.length + B.length + C.length) := by
  have hL := hAB.glue hA hB
  -- closing vertex `c`, the first vertex of `C`
  obtain ⟨B', b, c, C', rfl, rfl, h1, h2, h3⟩ := hBC
  rw [Apart.cons_right] at h2
  have key : ∀ X : List V, G.IndList (X ++ [b]) → G.Apart [c] X.tail → (∀ x ∈ X.head?, G.Adj c x) →
      X ≠ [] → Odd (X.length + 2) := by
    intro X hX hX1 hX2 hX3
    obtain ⟨x, X, rfl⟩ := List.exists_cons_of_ne_nil hX3
    by_cases hn : X = []
    · subst hn; exact ⟨1, by simp⟩
    · have := hG.even_length (z := c) (by simpa using hX) hn (hX2 x (by simp)) h1.symm hX1
      rw [Nat.even_iff] at this
      rw [Nat.odd_iff, List.length_cons]
      omega
  cases C' with
  | nil =>
    obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil hAB.ne_nil_left
    rw [PathLink.singleton_iff] at hCA
    have := key (a :: (A' ++ B')) (by simpa using hL) (by simpa [hCA.2] using h2.1.symm)
      (by simpa using hCA.1) (by simp)
    rw [Nat.odd_iff] at this ⊢
    simp only [List.length_cons, List.length_append, List.length_nil] at this ⊢
    omega
  | cons d C'' =>
    obtain ⟨h4, h5, h6⟩ := IndList.cons_cons.1 hC
    obtain ⟨l, e, a, A', h7, rfl, h8, h9, h10⟩ := hCA
    have hl : ∃ l', l = c :: l' ∧ d :: C'' = l' ++ [e] := by
      cases l with
      | nil => simp at h7
      | cons c' l' =>
        simp only [List.cons_append, List.cons.injEq] at h7
        exact ⟨l', by simp [h7.1], h7.2⟩
    obtain ⟨l', rfl, h11⟩ := hl
    rw [Apart.cons_left] at h9
    have hlink : G.PathLink (d :: C'') (a :: A' ++ (B' ++ [b])) := by
      refine PathLink.append_right ⟨l', e, a, A', h11, rfl, h8, h9.2, h10⟩ ?_
      rw [Apart.append_right]
      refine ⟨h2.2.symm, ?_⟩
      exact h3.symm
    have := key (d :: C'' ++ (a :: A' ++ B')) (by
        have := hlink.glue h6 hL
        simpa using this) (by
        simp only [List.cons_append, List.tail_cons, Apart.append_right]
        exact ⟨h5, by rw [← List.cons_append, Apart.append_right]; exact ⟨h9.1, h2.1.symm⟩⟩)
      (by simpa using h4) (by simp)
    rw [Nat.odd_iff] at this ⊢
    simp only [List.length_cons, List.length_append, List.length_nil] at this ⊢
    omega

/- **Separation of the legs of a pyramid.** There is no path `J`, apart from the apex `z` and from
the third leg `L`, such that only the first vertex of `J` has neighbours on the first leg and only
the last one on the second leg, if on each of these two legs the neighbour nearest to the triangle
is not the first vertex and the neighbour nearest to the apex is not the triangle vertex. Here `Uₖ`
is the part of leg `k` from its first vertex to the neighbour nearest to the apex, and `Dₖ` the part
from the neighbour nearest to the triangle to the triangle. -/
theorem EvenHoleFree.no_bridge (hG : G.EvenHoleFree) {z : V} {U₁ U₂ D₁ D₂ L J : List V}
    (iU₁ : G.IndList U₁) (iU₂ : G.IndList U₂) (iD₁ : G.IndList D₁) (iD₂ : G.IndList D₂)
    (iL : G.IndList L) (iJ : G.IndList J)
    (zU₁ : G.PathLink [z] U₁) (zU₂ : G.PathLink [z] U₂) (zL : G.PathLink [z] L)
    (UJ₁ : G.PathLink U₁ J) (UJ₂ : G.PathLink U₂ J.reverse)
    (DJ₁ : G.PathLink D₁.reverse J) (DJ₂ : G.PathLink D₂.reverse J.reverse)
    (DD : G.PathLink D₁ D₂.reverse) (DL₁ : G.PathLink D₁ L.reverse) (DL₂ : G.PathLink D₂ L.reverse)
    (zJ : G.Apart [z] J) (zD₁ : G.Apart [z] D₁) (zD₂ : G.Apart [z] D₂)
    (UU : G.Apart U₁ U₂) (UD₁ : G.Apart U₁ D₂) (UD₂ : G.Apart U₂ D₁)
    (UL₁ : G.Apart U₁ L) (UL₂ : G.Apart U₂ L) (JL : G.Apart J L) : False := by
  have JU₂ : G.PathLink J U₂.reverse := by simpa using UJ₂.reverse
  have JD₂ : G.PathLink J D₂ := by simpa using DJ₂.reverse
  have JD₁ : G.PathLink J.reverse D₁ := by simpa using DJ₁.reverse
  have Lz : G.PathLink L.reverse [z] := by simpa using zL.reverse
  have Uz₂ : G.PathLink U₂.reverse [z] := by simpa using zU₂.reverse
  have i0 : G.IndList [z] := trivial
  -- through the apex
  have h1 := hG.odd_cycle (zU₁.glue i0 iU₁) iJ iU₂.reverse (UJ₁.append_left zJ) JU₂
    (Uz₂.append_right (by simpa using UU.symm))
  -- through the triangle
  have h2 := hG.odd_cycle iD₁.reverse iJ iD₂ DJ₁ JD₂ (by simpa using DD.reverse)
  -- through the apex, the third leg and one triangle vertex
  have h3 := hG.odd_cycle (zU₁.glue i0 iU₁) (JD₂.glue iJ iD₂) iL.reverse
    ((UJ₁.append_right UD₁).append_left (by simp [zJ, zD₂])) (DL₂.append_left (by simpa using JL))
    (Lz.append_right (by simpa using UL₁.symm))
  have h4 := hG.odd_cycle (zU₂.glue i0 iU₂) (JD₁.glue iJ.reverse iD₁) iL.reverse
    ((UJ₂.append_right UD₂).append_left (by simp [zJ, zD₁])) (DL₁.append_left (by simpa using JL))
    (Lz.append_right (by simpa using UL₂.symm))
  rw [Nat.odd_iff] at h1 h2 h3 h4
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    at h1 h2 h3 h4
  omega

theorem List.exists_snoc {α : Type*} {l : List α} (h : l ≠ []) : ∃ T e, l = T ++ [e] :=
  ⟨_, _, (List.dropLast_append_getLast h).symm⟩

/- The first entry of a list with a given property. -/
theorem List.exists_first {α : Type*} {p : α → Prop} {l : List α} (h : ∃ x ∈ l, p x) :
    ∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ p x ∧ ∀ y ∈ l₁, ¬ p y := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : p a
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    · obtain ⟨l₁, x, l₂, rfl, hx, h'⟩ := ih (by
        obtain ⟨x, hx, hp⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hp ha
        · exact ⟨x, hx, hp⟩)
      exact ⟨a :: l₁, x, l₂, rfl, hx, by simpa using ⟨ha, h'⟩⟩

/- The last entry of a list with a given property. -/
theorem List.exists_last {α : Type*} {p : α → Prop} {l : List α} (h : ∃ x ∈ l, p x) :
    ∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ p x ∧ ∀ y ∈ l₂, ¬ p y := by
  obtain ⟨l₁, x, l₂, h1, h2, h3⟩ := List.exists_first (l := l.reverse) (p := p) (by simpa using h)
  refine ⟨l₂.reverse, x, l₁.reverse, ?_, h2, by simpa using h3⟩
  have := congrArg List.reverse h1
  simpa using this

namespace EvenHoleFree

variable {z x x' t t' : V} {M M' Q : List V}

/- Two legs of a pyramid with apex `z` have an even number of vertices altogether. -/
theorem even_legs (hG : G.EvenHoleFree) {P L : List V} (iP : G.IndList P) (iL : G.IndList L)
    (zP : G.PathLink [z] P) (zL : G.PathLink [z] L) (PL : G.PathLink P L.reverse) :
    Even (P.length + L.length) := by
  have := hG.odd_cycle (A := [z]) trivial iP iL.reverse zP PL (by simpa using zL.reverse)
  rw [Nat.odd_iff] at this
  rw [Nat.even_iff]
  simp only [List.length_reverse, List.length_cons, List.length_nil] at this
  omega

/- A path `Q` leaving the apex `z` cannot end at a neighbour of one triangle vertex `t` only, when
it is apart from the rest of the two legs `P ++ [t]` and `L`. -/
theorem no_end_at_triangle (hG : G.EvenHoleFree) {P L : List V} (iP : G.IndList (P ++ [t]))
    (iL : G.IndList L) (iQ : G.IndList Q) (zP : G.PathLink [z] (P ++ [t])) (zL : G.PathLink [z] L)
    (PL : G.PathLink (P ++ [t]) L.reverse) (tL : G.PathLink [t] L.reverse) (zQ : G.PathLink [z] Q)
    (Qt : G.PathLink Q [t]) (QP : G.Apart Q P) (QL : G.Apart Q L) (hzt : G.Apart [z] [t]) :
    False := by
  have h0 := hG.even_legs iP iL zP zL PL
  have Lz : G.PathLink L.reverse [z] := by simpa using zL.reverse
  have h1 := hG.odd_cycle (A := [z]) trivial iQ iP.reverse zQ
    (by simpa using Qt.append_right (C := P.reverse) (by simpa using QP))
    (by simpa using zP.reverse)
  have h2 := hG.odd_cycle (A := [z] ++ Q) (zQ.glue trivial iQ) (B := [t]) trivial iL.reverse
    (Qt.append_left hzt) tL (Lz.append_right (by simpa using QL.symm))
  rw [Nat.even_iff] at h0
  rw [Nat.odd_iff] at h1 h2
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    at h0 h1 h2
  omega

/- Two nonadjacent neighbours of `z` do not lie on a common hole avoiding the other neighbours
of `z`. -/
theorem no_hole_through_two (hG : G.EvenHoleFree) {P : List V} (iP : G.IndList (x :: (P ++ [x'])))
    (iQ : G.IndList Q) (hx : G.Adj z x) (hx' : G.Adj z x') (hP : P ≠ []) (zP : G.Apart [z] P)
    (zQ : G.Apart [z] Q) (xQ : G.PathLink [x'] Q) (Qx : G.PathLink Q [x]) (PQ : G.Apart P Q) :
    False := by
  have h1 := hG.even_length iP hP hx hx' zP
  have ne : ¬ G.Adj x x' ∧ x ≠ x' := by
    have : G.IndList ((x :: P) ++ [x']) := by simpa using iP
    obtain ⟨p, P, rfl⟩ := List.exists_cons_of_ne_nil hP
    have := (IndList.cons_cons.1 (by simpa using iP)).2.1 x (by simp) x' (by simp)
    exact ⟨this.2, this.1⟩
  have h2 := hG.odd_cycle (A := [z]) (B := [x']) (C := Q ++ [x]) trivial trivial
    (Qx.glue iQ trivial) (PathLink.singleton_iff.2 ⟨hx', by simp⟩)
    (xQ.append_right (by
      intro a ha b hb
      obtain rfl := List.mem_singleton.1 ha
      obtain rfl := List.mem_singleton.1 hb
      exact ⟨ne.2.symm, fun h ↦ ne.1 h.symm⟩))
    ((PathLink.singleton_iff.2 ⟨hx.symm, by simp⟩).append_left (by simpa using zQ.symm))
  have h3 := hG.odd_cycle (A := x :: P) (B := [x']) (C := Q) (by
      have : G.IndList ((x :: P) ++ [x']) := by simpa using iP
      exact this.left) trivial iQ (PathLink.of_append (by simpa using iP) (by simp) (by simp)) xQ
    (by simpa using Qx.append_right (C := P) PQ.symm)
  rw [Nat.even_iff] at h1
  rw [Nat.odd_iff] at h2 h3
  simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2 h3
  omega

end EvenHoleFree

end SimpleGraph
