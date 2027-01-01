/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.FivePath

/-!
# Induced paths through connected sets

`G.Attached U x` says that `x` has a neighbour in `U`, and `G.ConnOn U` that `U` is connected. The
results of `FivePath` are restated for induced paths given as lists.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/- `x` has a neighbour in `U`. -/
def Attached (G : SimpleGraph V) (U : Set V) (x : V) : Prop := ∃ u ∈ U, G.Adj x u

/- `U` is connected. -/
def ConnOn (G : SimpleGraph V) (U : Set V) : Prop := ∀ x ∈ U, ∀ y ∈ U, G.ReachIn U x y

/- An induced path between two vertices through a connected set, as a list. -/
theorem exists_indList {U : Set V} (hU : G.ConnOn U) {x y : V} (hxy : x ≠ y)
    (hn : ¬ G.Adj x y) (hx : G.Attached U x) (hy : G.Attached U y) :
    ∃ l : List V, G.IndList (x :: (l ++ [y])) ∧ l ≠ [] ∧ ∀ u ∈ l, u ∈ U := by
  obtain ⟨p, n, hp, h0, hn', h1, hpU⟩ := exists_isIndPath hU hxy hx hy
  have hn2 : 2 ≤ n := by
    by_contra h
    obtain rfl : n = 1 := by omega
    exact hn (h0 ▸ hn' ▸ hp.adj_succ (i := 0) (by omega))
  have key : ∀ m k, k + m ≤ n → G.IndList ((List.range (m + 1)).map fun i ↦ p (k + i)) := by
    intro m
    induction m with
    | zero => intro k _; simp
    | succ m ih =>
      intro k hk
      have h2 := ih (k + 1) (by omega)
      have e : (List.range (m + 1 + 1)).map (fun i ↦ p (k + i)) =
          p k :: (List.range (m + 1)).map (fun i ↦ p (k + 1 + i)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, List.cons.injEq, true_and]
        refine List.map_congr_left fun i _ ↦ ?_
        simp only [Function.comp_apply]
        congr 1; omega
      rw [e]
      have e' : (List.range (m + 1)).map (fun i ↦ p (k + 1 + i)) =
          p (k + 1) :: (List.range m).map (fun i ↦ p (k + 1 + 1 + i)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, List.cons.injEq, true_and]
        refine List.map_congr_left fun i _ ↦ ?_
        simp only [Function.comp_apply]
        congr 1; omega
      rw [e'] at h2 ⊢
      refine IndList.cons_cons.2 ⟨hp.adj_succ (by omega), ?_, h2⟩
      intro a ha b hb
      obtain rfl := List.mem_singleton.1 ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
      have hi := List.mem_range.1 hi
      have := hp k (k + 1 + 1 + i) (by omega) (by omega)
      exact ⟨this.1, fun h ↦ by have := this.2.1 h; omega⟩
  have h := key n 0 (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨(List.range m).map fun i ↦ p (i + 1), ?_, ?_, ?_⟩
  · have e : (List.range (m + 1 + 1)).map (fun i ↦ p (0 + i)) =
        x :: ((List.range m).map (fun i ↦ p (i + 1)) ++ [y]) := by
      rw [List.range_succ, List.map_append, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [h0, hn', Function.comp_def]
    rw [← e]; exact h
  · intro h'
    rw [List.map_eq_nil_iff, List.range_eq_nil] at h'
    omega
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
    have hi := List.mem_range.1 hi
    exact hpU _ (by omega) (by omega)

/- The entries of an induced path, by position. -/
theorem IndList.getD_eq [Inhabited V] {a b : V} {l : List V} {i : ℕ} (hi : i ≤ l.length + 1) :
    (a :: (l ++ [b])).getD i default =
      if i = 0 then a else if h : i - 1 < l.length then l[i - 1] else b := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · obtain ⟨j, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    by_cases hj : j < l.length
    · simp [hj, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    · obtain rfl : j = l.length := by omega
      simp [List.getD_eq_getElem?_getD]

/- The first entry of `l`, and no other entry, is adjacent to `c`. -/
def OnlyFirst (G : SimpleGraph V) (l : List V) (c : V) : Prop :=
  ∃ h t, l = h :: t ∧ G.Adj h c ∧ ∀ w ∈ t, ¬ G.Adj w c

/- The last entry of `l`, and no other entry, is adjacent to `c`. -/
def OnlyLast (G : SimpleGraph V) (l : List V) (c : V) : Prop :=
  ∃ t e, l = t ++ [e] ∧ G.Adj e c ∧ ∀ w ∈ t, ¬ G.Adj w c

theorem OnlyFirst.reverse {l : List V} {c : V} (h : G.OnlyFirst l c) : G.OnlyLast l.reverse c := by
  obtain ⟨a, t, rfl, h1, h2⟩ := h
  exact ⟨t.reverse, a, by simp, h1, by simpa using h2⟩

theorem OnlyLast.reverse {l : List V} {c : V} (h : G.OnlyLast l c) : G.OnlyFirst l.reverse c := by
  obtain ⟨t, a, rfl, h1, h2⟩ := h
  exact ⟨a, t.reverse, by simp, h1, by simpa using h2⟩

private theorem OnlyFirst.iff [Inhabited V] {l : List V} {c : V} (h : G.OnlyFirst l c) :
    ∀ i ≤ l.length - 1, G.Adj (l.getD i default) c ↔ i = 0 := by
  obtain ⟨a, t, rfl, h1, h2⟩ := h
  intro i hi
  cases i with
  | zero => simpa using h1
  | succ i =>
    simp only [List.length_cons, Nat.add_sub_cancel] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
    exact iff_of_false (h2 _ (List.getElem_mem _)) (by omega)

private theorem OnlyLast.iff [Inhabited V] {l : List V} {c : V} (h : G.OnlyLast l c) :
    ∀ i ≤ l.length - 1, G.Adj (l.getD i default) c ↔ i = l.length - 1 := by
  obtain ⟨t, a, rfl, h1, h2⟩ := h
  intro i hi
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.add_sub_cancel] at hi ⊢
  rw [List.getD_eq_getElem?_getD]
  rcases hi.lt_or_eq with h | rfl
  · rw [List.getElem?_append_left h, List.getElem?_eq_getElem h, Option.getD_some]
    exact iff_of_false (h2 _ (List.getElem_mem _)) (by omega)
  · simpa using h1

theorem getD_mem [Inhabited V] {l : List V} (hl : l ≠ []) {i : ℕ} (hi : i ≤ l.length - 1) :
    l.getD i default ∈ l := by
  have := List.length_pos_iff.2 hl
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact List.getElem_mem _

private theorem exists_getD [Inhabited V] {l : List V} {w : V} (h : w ∈ l) :
    ∃ i ≤ l.length - 1, l.getD i default = w := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, by omega,
    by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]⟩

theorem IndList.onlyFirst {x : V} {l : List V} (h : G.IndList (x :: l)) (hl : l ≠ []) :
    G.OnlyFirst l x := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨h1, h2, -⟩ := IndList.cons_cons.1 h
  exact ⟨a, t, rfl, h1.symm, fun w hw h' ↦ (h2 x (by simp) w hw).2 h'.symm⟩

theorem IndList.onlyLast {x : V} {l : List V} (h : G.IndList (l ++ [x])) (hl : l ≠ []) :
    G.OnlyLast l x := by
  have := (IndList.onlyFirst (by simpa using h.reverse) (by simpa using hl)).reverse
  simpa using this

private theorem OnlyFirst.ne_nil {l : List V} {c : V} (h : G.OnlyFirst l c) : l ≠ [] := by
  obtain ⟨a, t, rfl, -⟩ := h; simp

namespace IsFivePath

variable {z : V} {f : ℕ → V} (F : G.IsFivePath z f) {l : List V}

include F

theorem even_length_far (hG : G.EvenHoleFree) (hl : G.IndList l)
    (hz : ∀ w ∈ l, w ≠ z ∧ ¬ G.Adj z w) {x y : ℕ} (hx : x ≤ 4) (hy : y ≤ 4)
    (h : x + 2 ≤ y ∨ y + 2 ≤ x) (h1 : G.OnlyFirst l (f x)) (h2 : G.OnlyLast l (f y)) :
    l.length % 2 = 0 := by
  have : Inhabited V := ⟨z⟩
  have h0 := List.length_pos_iff.2 h1.ne_nil
  have := F.odd_far hG (hl.isIndPath h1.ne_nil) (fun i hi ↦ hz _ (getD_mem h1.ne_nil hi)) x y 0
    (l.length - 1) hx hy h (by omega) le_rfl (fun i _ hi ↦ h1.iff i hi) (fun i _ hi ↦ h2.iff i hi)
  omega

theorem odd_length_near (hG : G.EvenHoleFree) (hl : G.IndList l)
    (hz : ∀ w ∈ l, w ≠ z ∧ ¬ G.Adj z w) {x y : ℕ} (hx : x ≤ 4) (hy : y ≤ 4)
    (h : y = x + 1 ∨ x = y + 1) (h1 : G.OnlyFirst l (f x)) (h2 : G.OnlyLast l (f y)) :
    l.length % 2 = 1 := by
  have : Inhabited V := ⟨z⟩
  have h0 := List.length_pos_iff.2 h1.ne_nil
  have := F.even_near hG (hl.isIndPath h1.ne_nil) (fun i hi ↦ hz _ (getD_mem h1.ne_nil hi)) x y 0
    (l.length - 1) hx hy h (by omega) le_rfl (fun i _ hi ↦ h1.iff i hi) (fun i _ hi ↦ h2.iff i hi)
  omega

theorem marks_list (hG : G.EvenHoleFree) {r : V} (hl : G.IndList (r :: l))
    (hz : ∀ w ∈ r :: l, w ≠ z ∧ ¬ G.Adj z w) (h2 : G.OnlyFirst (r :: l) (f 2))
    (h4 : G.OnlyLast (r :: l) (f 4)) :
    (∀ w ∈ l, ¬ G.Adj w (f 1)) ∧ (G.Adj r (f 1) → ∀ w ∈ r :: l, ¬ G.Adj w (f 3)) := by
  have : Inhabited V := ⟨z⟩
  obtain ⟨a, b⟩ := F.marks hG (hl.isIndPath (by simp)) (fun i hi ↦ hz _ (getD_mem (by simp) hi))
    h2.iff h4.iff
  constructor
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := exists_getD hw
    have := List.length_pos_iff.2 (List.ne_nil_of_mem hw)
    have := a (i + 1) (by omega) (by simp only [List.length_cons]; omega)
    simpa using this
  · intro h w hw
    obtain ⟨i, hi, rfl⟩ := exists_getD hw
    exact b (by simpa using h) i hi

theorem exists_three_list (hG : G.EvenHoleFree) (hl : G.IndList l)
    (hz : ∀ w ∈ l, w ≠ z ∧ ¬ G.Adj z w) (h1 : G.OnlyFirst l (f 1)) (h2 : ∀ w ∈ l, ¬ G.Adj w (f 2))
    (h4 : G.OnlyLast l (f 4)) : ∃ w ∈ l, G.Adj w (f 3) := by
  have : Inhabited V := ⟨z⟩
  obtain ⟨i, -, hi, h⟩ := F.exists_three hG (hl.isIndPath h1.ne_nil)
    (fun i hi ↦ hz _ (getD_mem h1.ne_nil hi)) 0 (by omega) (fun i _ hi ↦ h1.iff i hi)
    (fun i _ hi ↦ h2 _ (getD_mem h1.ne_nil hi)) (fun i _ hi ↦ h4.iff i hi)
  exact ⟨_, getD_mem h1.ne_nil hi, h⟩

end IsFivePath

theorem ConnOn.insert_vertex {C : Set V} (hC : G.ConnOn C) {w c : V} (hc : c ∈ C) (h : G.Adj w c) :
    G.ConnOn (insert w C) := by
  have mono : ∀ x y, G.ReachIn C x y → G.ReachIn (insert w C) x y := fun x y h ↦ by
    induction h with
    | refl => exact .refl
    | tail _ hab ih => exact .tail ih ⟨hab.1, .inr hab.2⟩
  have hw : ∀ x ∈ insert w C, G.ReachIn (insert w C) x w := by
    rintro x (rfl | hx)
    · exact .refl
    · exact (mono _ _ (hC x hx c hc)).tail ⟨h.symm, .inl rfl⟩
  intro x hx y hy
  exact (hw x hx).trans (ReachIn.symm (hw y hy) hy)

/-- An induced path is connected. -/
private theorem IndList.reachIn {a : V} {l : List V} (h : G.IndList (a :: l)) {S : Set V}
    (hS : ∀ w ∈ a :: l, w ∈ S) : ∀ w ∈ a :: l, G.ReachIn S a w := by
  induction l generalizing a with
  | nil => intro w hw; obtain rfl := List.mem_singleton.1 hw; exact .refl
  | cons b l ih =>
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact .refl
    · exact .head ⟨h.1, hS b (by simp)⟩
        (ih h.tail (fun v hv ↦ hS v (List.mem_cons_of_mem _ hv)) w hw)

/- A connected set containing a path without `p`-vertices and also some `p`-vertex contains a
connected set of vertices without `p` containing the path, and a `p`-vertex next to it. -/
theorem ConnOn.exists_component {U : Set V} (hU : G.ConnOn U) {p : V → Prop} {a : V} {l : List V}
    (hl : G.IndList (a :: l)) (hlU : ∀ w ∈ a :: l, w ∈ U ∧ ¬ p w) (hp : ∃ w ∈ U, p w) :
    ∃ C, G.ConnOn C ∧ (∀ w ∈ C, w ∈ U ∧ ¬ p w) ∧ (∀ w ∈ a :: l, w ∈ C) ∧
      ∃ w ∈ U, p w ∧ ∃ c ∈ C, G.Adj w c := by
  set T := {v | v ∈ U ∧ ¬ p v} with hT
  have haT : a ∈ T := hlU a (by simp)
  refine ⟨{w | G.ReachIn T a w}, ?_, fun w hw ↦ ReachIn.mem hw haT, fun w hw ↦ hl.reachIn hlU w hw,
    ?_⟩
  · intro x hx y hy
    exact (ReachIn.symm (reachIn_component hx) (.refl : G.ReachIn _ a a)).trans
      (reachIn_component hy)
  · obtain ⟨w, hw, hpw⟩ := hp
    by_contra! hc
    have : ∀ v, G.ReachIn U a v → G.ReachIn T a v := by
      intro v hv
      induction hv with
      | refl => exact .refl
      | @tail x y _ hxy ih =>
        by_cases hy : p y
        · exact absurd hxy.1.symm (hc y hxy.2 hy x ih)
        · exact .tail ih ⟨hxy.1, hxy.2, hy⟩
    exact (ReachIn.mem (this w (hU a haT.1 w hw)) haT).2 hpw

theorem ConnOn.union {A B : Set V} (hA : G.ConnOn A) (hB : G.ConnOn B) {a b : V} (ha : a ∈ A)
    (hb : b ∈ B) (hab : G.Adj a b) : G.ConnOn (A ∪ B) := by
  have key : ∀ x ∈ A ∪ B, G.ReachIn (A ∪ B) x a := by
    rintro x (hx | hx)
    · exact (hA x hx a ha).mono Set.subset_union_left
    · exact ((hB x hx b hb).mono Set.subset_union_right).tail ⟨hab.symm, .inl ha⟩
  intro x hx y hy
  exact (key x hx).trans (ReachIn.symm (key y hy) hy)

theorem IndList.connOn {l : List V} (h : G.IndList l) : G.ConnOn {w | w ∈ l} := by
  cases l with
  | nil => intro x hx; simp at hx
  | cons a l =>
    intro x hx y hy
    exact (ReachIn.symm (h.reachIn (S := {w | w ∈ a :: l}) (fun _ h ↦ h) x hx) (by simp)).trans
      (h.reachIn (S := {w | w ∈ a :: l}) (fun _ h ↦ h) y hy)

end SimpleGraph
