/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.LinkPath

/-!
# Two path words transporting one discrepancy to a specified fresh edge
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private abbrev Width (r : ℕ) := r + (r + 1) - 1

private def longWord {V : Type*} {r : ℕ} (u z : Fin r ↪ V) (a : V) (i : Fin (2 * r + 1)) :=
  if h : i.val < r then u ⟨i.val, h⟩ else if _h : i.val = r then a else
    z ⟨i.val - (r + 1), by have hi := i.isLt; omega⟩

private theorem inject_long {V : Type*} {r : ℕ} (u z : Fin r ↪ V) (a : V)
    (apart : ∀ i j, u i ≠ z j) (ua : ∀ i, u i ≠ a) (za : ∀ j, z j ≠ a) :
    Function.Injective (longWord u z a) := by
  intro i j eq
  dsimp only [longWord] at eq; split_ifs at eq <;> apply Fin.ext
  all_goals first
    | have hh := congrArg Fin.val (u.injective eq)
      exact hh
    | exact (apart _ _ eq).elim
    | exact (apart _ _ eq.symm).elim
    | exact (ua _ eq).elim
    | exact (ua _ eq.symm).elim
    | exact (za _ eq).elim
    | exact (za _ eq.symm).elim
    | omega
    | have h := congrArg Fin.val (z.injective eq)
      dsimp only at h; omega

/-- **Sliding a tight path between two disjoint roots.** Let $e,f$ be the images of disjoint
ordered $r$-sets, and let $a$ lie in neither. There are two simple words with $r+1$ windows whose
window families are $\{e\}\cup M$ and $\{f\}\cup M$. Every edge of $M$ contains $a$, and every
letter of either word belongs to $e\cup\{a\}\cup f$. No avoidance of any third root is asserted.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link paths; sliding-root
exchange)][glockJoosKuhnOsthus2020]. -/
public theorem slide_link_root {V : Type*} [DecidableEq V] {r : ℕ}
    (u z : Fin r ↪ V) (a : V) (apart : ∀ i j, u i ≠ z j) (ua : ∀ i, u i ≠ a)
    (za : ∀ j, z j ≠ a) :
    let e := Finset.univ.image u
    let f := Finset.univ.image z
    ∃ (p q : Fin (r + (r + 1) - 1) ↪ V) (M : Finset (Finset V)),
      pathCopy r (r + 1) p = insert e M ∧ pathCopy r (r + 1) q = insert f M ∧
      (∀ s ∈ M, a ∈ s) ∧ ∀ j, p j ∈ e ∪ insert a f ∧ q j ∈ e ∪ insert a f := by
  classical
  intro e f
  let w := longWord u z a
  have inj : Function.Injective w := inject_long u z a apart ua za
  let p : Fin (Width r) ↪ V := ⟨fun i ↦ w ⟨i.val, by have h := i.isLt; dsimp [Width] at h; omega⟩,
    fun i j h ↦ by have hh := congrArg Fin.val (inj h); exact Fin.ext hh⟩
  let q : Fin (Width r) ↪ V := ⟨fun i ↦ w ⟨i.val + 1, by
    have h := i.isLt; dsimp [Width] at h; omega⟩,
    fun i j h ↦ by have hh := congrArg Fin.val (inj h); exact Fin.ext (Nat.add_right_cancel hh)⟩
  let face (t : Fin (r + 2)) := Finset.univ.image fun j : Fin r ↦ w ⟨t.val + j.val, by
    have ht := t.isLt; have hj := j.isLt; omega⟩
  let M := Finset.univ.image fun i : Fin r ↦ face ⟨i.val + 1, by have h := i.isLt; omega⟩
  have first : face 0 = e := Finset.image_congr fun i _ ↦ by simp [w, longWord, i.isLt]
  have last : face (Fin.last (r + 1)) = f := Finset.image_congr fun i _ ↦ by
    dsimp only [w, longWord, Fin.val_last]; split_ifs with h h <;> first | omega | congr 2; omega
  have front : pathCopy r (r + 1) p = Finset.univ.image (fun i : Fin (r + 1) ↦ face i.castSucc) :=
    rfl
  have rear : pathCopy r (r + 1) q = Finset.univ.image (fun i : Fin (r + 1) ↦ face i.succ) := by
    apply Finset.image_congr; intro i _; apply Finset.image_congr; intro j _
    apply congrArg w; apply Fin.ext; dsimp only [Fin.val_succ]; omega
  have available (i : Fin (2 * r + 1)) : w i ∈ e ∪ insert a f := by
    dsimp only [w, longWord]; split_ifs <;> first
      | exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      | exact Finset.mem_union_right _ (Finset.mem_insert_self ..)
      | exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  refine ⟨p, q, M, ?_, ?_, ?_, fun i ↦ ⟨available _, available _⟩⟩
  · rw [front, ← first]; ext s; simp only [M, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · rintro ⟨i, eq⟩; cases i using Fin.cases with
      | zero => exact Or.inl eq.symm
      | succ i => exact Or.inr ⟨i, eq⟩
    · rintro (eq | ⟨i,eq⟩)
      · exact ⟨0, eq.symm⟩
      · exact ⟨i.succ, eq⟩
  · rw [rear, ← last]; ext s; simp only [M, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · rintro ⟨i, eq⟩; cases i using Fin.lastCases with
      | last => exact Or.inl eq.symm
      | cast i => exact Or.inr ⟨i, eq⟩
    · rintro (eq | ⟨i,eq⟩)
      · exact ⟨Fin.last r, eq.symm⟩
      · exact ⟨i.castSucc, eq⟩
  · intro s hs; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    let j : Fin r := ⟨r - (i.val + 1), by have hi := i.isLt; omega⟩
    apply Finset.mem_image.mpr; refine ⟨j, Finset.mem_univ _, ?_⟩
    have eq : i.val + 1 + j.val = r := by dsimp only [j]; have hi := i.isLt; omega
    simp [w, longWord, eq]

end MathlibExt.Combinatorics.UniversalCycles
