/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.Sentence
public import CSLibExt.Complexity.KeyTheorems.Fagin.Tableau

/-!
# Semantics of the tableau sentence: reading the relations

Basic evaluation lemmas for the building blocks of `Sentence.Data.tableau`, and the functions
`labF`, `cellF` that read a tableau off relations satisfying it, under the standard
interpretation `Std` of the order, addition, multiplication and binary counting.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin

namespace Sentence

open NFO Arith Data

/-! ### Blocks of names -/

theorem mem_blk {b m x : ℕ} : x ∈ blk b m ↔ b ≤ x ∧ x < b + m := by
  simp only [blk, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨x - b, by omega, by omega⟩

@[simp] theorem length_blk (b m : ℕ) : (blk b m).length = m := by simp [blk]

theorem blk_ne_nil {b m : ℕ} (h : 0 < m) : blk b m ≠ [] := by
  intro h'; have := length_blk b m; rw [h'] at this; simp at this; omega

theorem names_blk {b m f : ℕ} (h : b + m ≤ f) : Names (blk b m) f :=
  ⟨List.Nodup.map (add_right_injective b) List.nodup_range,
    fun x hx => by rw [mem_blk] at hx; omega⟩

theorem names_blk2 {b m b' m' f : ℕ} (h : b + m ≤ f) (h' : b' + m' ≤ f)
    (hd : b + m ≤ b' ∨ b' + m' ≤ b) : Names (blk b m ++ blk b' m') f := by
  refine ⟨List.nodup_append.2
    ⟨List.Nodup.map (add_right_injective b) List.nodup_range,
      List.Nodup.map (add_right_injective b') List.nodup_range, ?_⟩, ?_⟩
  · intro x hx y hy; rw [mem_blk] at hx hy; omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx <;> rw [mem_blk] at hx <;> omega

section Upds

variable {α : Type*}

theorem upds_blk_out (ρ : ℕ → α) {b m : ℕ} (v : List α) {y : ℕ} (h : y < b ∨ b + m ≤ y) :
    upds ρ (blk b m) v y = ρ y :=
  upds_of_not_mem ρ _ v (by rw [mem_blk]; omega)

theorem map_blk_upds_out (ρ : ℕ → α) {b m b' m' : ℕ} (v : List α)
    (h : b + m ≤ b' ∨ b' + m' ≤ b) :
    (blk b' m').map (upds ρ (blk b m) v) = (blk b' m').map ρ := by
  apply List.map_congr_left
  intro y hy
  rw [mem_blk] at hy
  exact upds_blk_out ρ v (by omega)

theorem map_blk_upds_self (ρ : ℕ → α) (b m : ℕ) {v : List α} (hv : v.length = m) :
    (blk b m).map (upds ρ (blk b m) v) = v :=
  map_upds ρ (List.Nodup.map (add_right_injective b) List.nodup_range) (by simp [hv])

theorem eval_alls_blk {S : ℕ → List α → Prop} (b m : ℕ) (φ : NFO) (ρ : ℕ → α) :
    Eval S (alls (blk b m) φ) ρ ↔ ∀ v : List α, v.length = m → Eval S φ (upds ρ (blk b m) v) := by
  rw [eval_alls, length_blk]

theorem eval_exs_blk {S : ℕ → List α → Prop} (b m : ℕ) (φ : NFO) (ρ : ℕ → α) :
    Eval S (exs (blk b m) φ) ρ ↔ ∃ v : List α, v.length = m ∧ Eval S φ (upds ρ (blk b m) v) := by
  rw [eval_exs, length_blk]

end Upds

/-! ### The building blocks -/

section Blocks

variable {α : Type*} {S : ℕ → List α → Prop}

theorem eval_exactlyOne (f : ℕ → ℕ) (A : ℕ) (xs : List ℕ) (ρ : ℕ → α) :
    Eval S (Data.exactlyOne f A xs) ρ ↔ (∃ u < A, S (f u) (xs.map ρ)) ∧
      ∀ u < A, ∀ u' < A, u < u' → ¬ (S (f u) (xs.map ρ) ∧ S (f u') (xs.map ρ)) := by
  simp only [Data.exactlyOne, Eval, eval_conj, eval_disj]
  constructor
  · rintro ⟨⟨φ, hφ, h⟩, h2⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hφ
    refine ⟨⟨u, List.mem_range.1 hu, h⟩, fun u hu u' hu' huu' => ?_⟩
    exact h2 _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, List.mem_map.2
      ⟨u', List.mem_filter.2 ⟨List.mem_range.2 hu', by simpa using huu'⟩, rfl⟩⟩)
  · rintro ⟨⟨u, hu, h⟩, h2⟩
    refine ⟨⟨_, List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩, h⟩, fun φ hφ => ?_⟩
    obtain ⟨u, hu, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hφ
    obtain ⟨hu'', huu'⟩ := List.mem_filter.1 hu'
    exact h2 u (List.mem_range.1 hu) u' (List.mem_range.1 hu'') (by simpa using huu')

theorem eval_cellAt (D : Data) (s c : ℕ) (t j : List ℕ) (ρ : ℕ → α) :
    Eval S (D.cellAt s c t j) ρ ↔ S (D.cellS s c) (t.map ρ ++ j.map ρ) := by
  simp only [Data.cellAt, Eval, List.map_append]

end Blocks

/-! ### The standard interpretation -/

variable {n : ℕ}

/-- **Standard interpretation.** For tableau data $D$ and an interpretation $S$ of the relation
symbols on the vertices $\{0, \dots, n - 1\}$: the order symbol is the standard order; the addition
and multiplication symbols hold of the concatenation of three lists of $k_2$ vertices exactly when
their base-$n$ values satisfy $a + b = c$ and $a b = c$; and the binary counting symbol holds of
$(v, i)$ exactly when bit $i$ of $v + 1$ is set. -/
structure Std (D : Data) (S : ℕ → List (Fin n) → Prop) : Prop where
  lt : ∀ a b : Fin n, S ltS [a, b] ↔ a < b
  add : ∀ a b c : List (Fin n), a.length = D.k2 → b.length = D.k2 → c.length = D.k2 →
    (S addS (a ++ b ++ c) ↔ tval n a + tval n b = tval n c)
  mul : ∀ a b c : List (Fin n), a.length = D.k2 → b.length = D.k2 → c.length = D.k2 →
    (S mulS (a ++ b ++ c) ↔ tval n a * tval n b = tval n c)
  cnt : ∀ v i : Fin n, S cntS [v, i] ↔ Nat.testBit (v.val + 1) i.val

variable {D : Data} {S : ℕ → List (Fin n) → Prop}

theorem eval_add3 (hS : Std D S) {xs ys zs : List ℕ} (hx : xs.length = D.k2)
    (hy : ys.length = D.k2) (hz : zs.length = D.k2) (ρ : ℕ → Fin n) :
    Eval S (Data.add3 xs ys zs) ρ ↔
      tval n (xs.map ρ) + tval n (ys.map ρ) = tval n (zs.map ρ) := by
  simp only [Data.add3, Eval, List.map_append]
  exact hS.add _ _ _ (by simp [hx]) (by simp [hy]) (by simp [hz])

theorem eval_mul3 (hS : Std D S) {xs ys zs : List ℕ} (hx : xs.length = D.k2)
    (hy : ys.length = D.k2) (hz : zs.length = D.k2) (ρ : ℕ → Fin n) :
    Eval S (Data.mul3 xs ys zs) ρ ↔
      tval n (xs.map ρ) * tval n (ys.map ρ) = tval n (zs.map ρ) := by
  simp only [Data.mul3, Eval, List.map_append]
  exact hS.mul _ _ _ (by simp [hx]) (by simp [hy]) (by simp [hz])

/-! ### Numbers as lists of vertices -/

/-- **The tuple of a number.** For natural numbers $n$, $m$ and $c$, a list of $m$ vertices of
$\{0, \dots, n - 1\}$ whose base-$n$ value is $c$ if $c < n^m$, and the empty list otherwise. -/
noncomputable def tup (n m c : ℕ) : List (Fin n) :=
  if h : c < n ^ m then Classical.choose (exists_tval h) else []

theorem length_tup {m c : ℕ} (h : c < n ^ m) : (tup n m c).length = m := by
  simp only [tup, h, ↓reduceDIte]; exact (Classical.choose_spec (exists_tval h)).1

theorem tval_tup {m c : ℕ} (h : c < n ^ m) : tval n (tup n m c) = c := by
  simp only [tup, h, ↓reduceDIte]; exact (Classical.choose_spec (exists_tval h)).2

theorem tup_tval {m : ℕ} {v : List (Fin n)} (hv : v.length = m) : tup n m (tval n v) = v :=
  tval_inj (length_tup (tval_lt hv)) hv (tval_tup (tval_lt hv))

end Sentence

end MetaMathlibExt.Complexity.KeyTheorems.Fagin
