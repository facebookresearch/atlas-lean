/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelForkCount

/-!
# The fork count with a second crossing

Besides the part containing the anchor, at most one part can meet two cells. If it
crosses between rows it forces at least three singleton leaves. If it crosses between
columns the anchor already forces two.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel.Fork

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {x : X} {f : X → Tag} {A B C : Finset X} {P : Finset (Finset X)} {i j : Tag}

theorem Frame.no_four (h : Frame T T' x f) (hx : x ∉ A) (ha : PairsAgree T T' A)
    {i j k l : Tag} (hi : sees f A i = true) (hj : sees f A j = true)
    (hk : sees f A k = true) (hl : sees f A l = true) (r : Fin 5) (c : Fin 7)
    (h₁ : row r i = true) (h₂ : row r j = true) (h₃ : row r k = false) (h₄ : row r l = false)
    (g₁ : col c i = true) (g₂ : col c j = false) (g₃ : col c k = true) (g₄ : col c l = false) :
    False := by
  obtain ⟨D, hd, hD⟩ := h.left r
  obtain ⟨E, he, hE⟩ := h.right c
  obtain ⟨u, hu, rfl⟩ := sees_iff.mp hi
  obtain ⟨v, hv, rfl⟩ := sees_iff.mp hj
  obtain ⟨w, hw, rfl⟩ := sees_iff.mp hk
  obtain ⟨z, hz, rfl⟩ := sees_iff.mp hl
  have off : ∀ y ∈ A, y ≠ x := fun _ hm eq => hx (eq ▸ hm)
  have hdu := (hD u (off u hu)).mpr h₁
  have heu := (hE u (off u hu)).mpr g₁
  have hdw : w ∉ D := by rw [hD w (off w hw), h₃]; decide
  have hev : v ∉ E := by rw [hE v (off v hv), g₂]; decide
  exact ha.not_four (hd.mem hdu hdw) (he.mem heu hev) hdu heu ((hD v (off v hv)).mpr h₂)
    hev hdw ((hE w (off w hw)).mpr g₃) (by rw [hD z (off z hz), h₄]; decide)
    (by rw [hE z (off z hz), g₄]; decide) hu hv hw hz

theorem Frame.core_at_most_one (h : Frame T T' x f) (hx : x ∉ A) (ha : PairsAgree T T' A)
    (hdb : doubled (sees f A)) (hi : inside i = true) (hj : inside j = true)
    (hlt : i.val < j.val) (h₁ : sees f A i = true) (h₂ : sees f A j = true) : False := by
  simp only [inside, decide_eq_true_eq] at hi hj
  let r : Fin 5 := ⟨i.val - 5, by omega⟩
  have hri : row r i = true := by simp [row, inside, r]; omega
  have hrj : row r j = false := by simp [row, inside, r]; omega
  have hcol : ∀ z : Tag, 6 ≤ z.val → col 0 z = false ∧ col 2 z = false ∧ col 5 z = false := by
    decide
  have ci := hcol i hi
  have cj := hcol j hj
  rcases hdb with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact h.no_four hx ha hu h₁ hv h₂ r 0 rfl hri rfl hrj rfl ci.1 rfl cj.1
  · exact h.no_four hx ha hu h₁ hv h₂ r 2 rfl hri rfl hrj rfl ci.2.1 rfl cj.2.1
  · exact h.no_four hx ha hu h₁ hv h₂ r 5 rfl hri rfl hrj rfl ci.2.2 rfl cj.2.2

theorem Frame.row_savings (h : Frame T T' x f) (hp : IsForestFamilyOff T T' x P) (ha : A ∈ P)
    (hr : rows (sees f A)) (hd : doubled (sees f A)) : 3 ≤ total (lone f x P) := by
  have forced : ∀ k : Fin 4, lone f x P ⟨k.val + 6, by omega⟩ = false →
      sees f A ⟨k.val + 6, by omega⟩ = true := by
    intro k he
    by_contra! hn
    have hinside : inside ⟨k.val + 6, by omega⟩ = true := by simp [inside]
    have he' := h.forced hp ha hinside (Bool.eq_false_iff.mpr hn) (Or.inl ⟨_, _, row_join k,
      (rows_all hr k.castSucc).1, (rows_all hr k.succ).2⟩)
    simp [he] at he'
  have two : ∀ i j : Fin 4, i.val < j.val → lone f x P ⟨i.val + 6, by omega⟩ = false →
      lone f x P ⟨j.val + 6, by omega⟩ = false → False := by
    intro i j hij hi hj
    exact h.core_at_most_one (hp.notMem A ha) (hp.agree A ha) hd (by simp [inside])
      (by simp [inside]) (by simp; omega) (forced i hi) (forced j hj)
  have key : ∀ a b c d : Bool, (a = false → b = false → False) → (a = false → c = false → False) →
      (a = false → d = false → False) → (b = false → c = false → False) →
      (b = false → d = false → False) → (c = false → d = false → False) →
      3 ≤ val a + val b + val c + val d := by
    intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> simp [val]
  exact key _ _ _ _ (two 0 1 (by decide)) (two 0 2 (by decide)) (two 0 3 (by decide))
    (two 1 2 (by decide)) (two 1 3 (by decide)) (two 2 3 (by decide))

theorem Frame.others (h : Frame T T' x f) (hp : IsForestFamilyOff T T' x P) (hb : B ∈ P)
    (ha : anchor (sees f B) = true) :
    (∀ A ∈ P, A ≠ B → 1 < count (sees f A) → rows (sees f A) ∧ count (sees f A) = 2 ∧
       doubled (sees f A)) ∨
    (count (sees f B) = 1 ∧ 2 ≤ savings (sees f B) ∧
      ∀ A ∈ P, A ≠ B → 1 < count (sees f A) → endCols (sees f A) ∧ count (sees f A) = 2) := by
  obtain ⟨h₀, hcase⟩ := anchor_cases ha
  have nroot : ∀ A ∈ P, A ≠ B → ¬ rootCols (sees f A) := fun A hA hne he =>
    (h.right 0).no_two (hp.notMem A hA) (hp.notMem B hb) (hp.sep A hA B hb hne).2
      (rootCols_cross he) h₀
  rcases hcase with hcase | ⟨hc, hcount, hs⟩
  · left
    intro A hA hne hcost
    have hnc : ¬ endCols (sees f A) := by
      intro hc
      have dis := fun c => (h.right c).no_two (hp.notMem A hA) (hp.notMem B hb)
        (hp.sep A hA B hb hne).2
      exact hcase.elim (dis 4 (endCols_all hc).1) (dis 6 (endCols_all hc).2)
    rcases classify (sees f A) hcost (nroot A hA hne) with ⟨-, he⟩ | he | ⟨he, -⟩
    · exact (hnc he).elim
    · exact he
    · exact (hnc he).elim
  · refine .inr ⟨hcount, hs, ?_⟩
    intro A hA hne hcost
    have hnr : ¬ rows (sees f A) := fun hr => (h.left 0).no_two (hp.notMem A hA) (hp.notMem B hb)
      (hp.sep A hA B hb hne).1 (rows_all hr 0) hc
    rcases classify (sees f A) hcost (nroot A hA hne) with ⟨he, -⟩ | ⟨he, -⟩ | he
    · exact (hnr he).elim
    · exact (hnr he).elim
    · exact he

theorem Frame.sum_bound (h : Frame T T' x f) (hp : IsForestFamilyOff T T' x P) (hb : B ∈ P)
    (ha : anchor (sees f B) = true) : (∑ A ∈ P, count (sees f A)) + 1 ≤ P.card := by
  classical
  let cost := fun A => count (sees f A)
  have h₀ : sees f B 0 = true := by simp only [anchor, Bool.and_eq_true] at ha; exact ha.1.1
  have pos : 1 ≤ cost B := by simp only [cost, count, h₀, val, ↓reduceIte]; omega
  have hbound : cost B ≤ savings (sees f B) :=
    table_bound ha (h.checked_of_agree (hp.notMem B hb) (hp.agree B hb) h₀)
  have hs := h.anchor_savings hp hb ha
  have ht : total (lone f x P) ≤ (P.filter (fun A => cost A = 0)).card := total_le x f P
  have hcase := h.others hp hb ha
  refine sum_add_one_le_card cost (· = B) (fun A => A ≠ B ∧ 1 < cost A) (fun A => cost A = 0)
    (fun _ _ h => h) (fun _ _ h₁ h₂ => le_of_not_gt fun h => h₂ ⟨h₁, h⟩) ?_
    (fun _ _ _ _ e e' => e.trans e'.symm) ?_ ?_ ?_ (Finset.card_pos.mp (by omega))
  · intro A hA he
    exact ⟨fun e => by subst A; omega, fun h => by omega⟩
  · rintro A hA D hD ⟨ha', hc⟩ ⟨hd', hc'⟩
    by_contra hne
    rcases hcase with hr | ⟨_, _, hcol⟩
    · exact (h.left 0).no_two (hp.notMem A hA) (hp.notMem D hD) (hp.sep A hA D hD hne).1
        (rows_all (hr A hA ha' hc).1 0) (rows_all (hr D hD hd' hc').1 0)
    · exact (h.right 4).no_two (hp.notMem A hA) (hp.notMem D hD) (hp.sep A hA D hD hne).2
        (endCols_all (hcol A hA ha' hc).1).1 (endCols_all (hcol D hD hd' hc').1).1
  · intro A hA _ hall
    rw [← hall B hb (.inl rfl)]
    exact hbound.trans (hs.trans ht)
  · rintro A hA D hD _ rfl ⟨hne, hcost⟩
    rcases hcase with hr | ⟨he, he', hcol⟩
    · obtain ⟨hrow, hc, hd⟩ := hr D hD hne hcost
      have hnr : ¬ Cross (sees f A) (row 0) := fun h₁ => (h.left 0).no_two (hp.notMem D hD)
        (hp.notMem A hA) (hp.sep D hD A hA hne).1 (rows_all hrow 0) h₁
      have := h.row_savings hp hD hrow hd
      rcases anchor_rows ha hnr with h | h <;> unfold cost at * <;> omega
    · have := (hcol D hD hne hcost).2
      unfold cost at *
      omega

end WantedExt.Biology.TBRKernelWanted.Kernel.Fork
