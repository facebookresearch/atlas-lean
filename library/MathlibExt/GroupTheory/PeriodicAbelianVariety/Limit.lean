/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Entry
public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Prefixes
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The limit of groups in which infinite-order elements decrease in cost -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open scoped commutatorElement

local notation "F" => FreeGroup (Fin 2)

/-- A group with a distinguished noncommuting pair and a natural number cost on each element. -/
public structure Marked where
  /-- Underlying group. -/
  G : Type
  /-- The marked elements belong to this group. -/
  [group : Group G]
  /-- First marked element. -/
  a : G
  /-- Second marked element, not commuting with the first. -/
  b : G
  /-- The marked elements do not commute. -/
  nc : ¬ Commute a b
  /-- Cost of each group element. -/
  cost : G → ℕ

attribute [instance] Marked.group

/-- Evaluation at the two marked elements. -/
@[expose] public def Marked.eval (P : Marked) : F →* P.G := pairMap P.a P.b

/-- A homomorphism preserving the markings and decreasing costs unless the image is torsion. -/
public structure Advance (P Q : Marked) where
  /-- Homomorphism preserving both marked elements. -/
  map : P.G →* Q.G
  /-- The homomorphism preserves the first marking. -/
  first : map P.a = Q.a
  /-- The homomorphism preserves the second marking. -/
  second : map P.b = Q.b
  /-- Each element has finite-order image or strictly lower cost at the next stage. -/
  progress (g : P.G) : IsOfFinOrder (map g) ∨ Q.cost (map g) < P.cost g

private theorem Advance.apply_eval {P Q : Marked} (s : Advance P Q) (w : F) :
    s.map (P.eval w) = Q.eval w := by
  rw [Marked.eval, Marked.eval, ← MonoidHom.comp_apply, pairMap_after, s.first, s.second]

/-- A sequence of valid marked groups with label function `μ` and advancing homomorphisms. -/
public structure Tower (μ : ℕ → ℕ) where
  /-- Marked group at each stage. -/
  level : ℕ → Marked
  /-- Advance from each stage to its successor. -/
  next (i : ℕ) : Advance (level i) (level (i + 1))
  /-- Each level satisfies the marker conditions for `μ`. -/
  valid (i : ℕ) : Valid (level i).G μ

namespace Tower

variable {μ : ℕ → ℕ} (D : Tower μ)

private theorem later (w : F) {i j : ℕ} (h : i ≤ j) (he : (D.level i).eval w = 1) :
    (D.level j).eval w = 1 := by
  induction h with
  | refl => exact he
  | step h ih => rw [← (D.next _).apply_eval, ih, map_one]

private theorem eventual_torsion (w : F) : ∃ j, IsOfFinOrder ((D.level j).eval w) := by
  let P (r : ℕ) := ∃ i, (D.level i).cost ((D.level i).eval w) = r
  have ex : ∃ r, P r := ⟨_, 0, rfl⟩
  classical
  obtain ⟨i, hi⟩ := Nat.find_spec ex
  have H := (D.next i).progress ((D.level i).eval w)
  rw [(D.next i).apply_eval, hi] at H
  rcases H with h | h
  · exact ⟨i+1, h⟩
  · exact False.elim (Nat.find_min ex h ⟨i+1, rfl⟩)

/-- Words that vanish at a finite stage. -/
@[expose] public def killed : Subgroup F where
  carrier := {w | ∃ i, (D.level i).eval w = 1}
  one_mem' := ⟨0, map_one _⟩
  mul_mem' := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨max i j, by rw [map_mul, D.later x (le_max_left i j) hi,
      D.later y (le_max_right i j) hj, one_mul]⟩
  inv_mem' := by rintro x ⟨i, hi⟩; exact ⟨i, by rw [map_inv, hi, inv_one]⟩

/-- Normality of the union of the stage kernels. -/
public instance killedNormal : (D.killed).Normal where
  conj_mem := by rintro x ⟨i, hi⟩ g; exact ⟨i, by rw [map_mul, map_mul, map_inv, hi]; simp⟩

/-- The projection onto the group of the markings in the limit. -/
private def proj : F →* (F ⧸ D.killed) := QuotientGroup.mk' D.killed

private theorem eq_one (w : F) : D.proj w = 1 ↔ ∃ i, (D.level i).eval w = 1 :=
  QuotientGroup.eq_one_iff _

private theorem comm_iff (a b : F) : Commute (D.proj a) (D.proj b) ↔
    ∃ i, Commute ((D.level i).eval a) ((D.level i).eval b) := by
  have H := D.eq_one ⁅a, b⁆
  simp only [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at H
  exact H

/-- In a marked tower the quotient by the union of stage kernels is nonabelian. -/
public theorem nonabelian : ∃ a b : F ⧸ D.killed, a * b ≠ b * a := by
  refine ⟨D.proj (.of 0), D.proj (.of 1), fun he => ?_⟩
  obtain ⟨i, hi⟩ := (D.comm_iff _ _).mp he
  exact (D.level i).nc (by simpa only [Marked.eval, pairMap_first, pairMap_second] using hi)

/-- Every element of the limit of a marked tower has finite order. -/
private theorem periodic : IsMulTorsion (F ⧸ D.killed) := by
  intro x
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective D.killed x
  obtain ⟨i, hi⟩ := D.eventual_torsion w
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hi
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← map_pow]
  exact (D.eq_one _).mpr ⟨i, by rwa [map_pow]⟩

/-- In the limit of a marked tower, a marker on a noncommuting pair with label from two to
eight and tail `1` or `y` satisfies the labelled power relation and does not commute with the
input commutator. -/
public theorem marker_spec (x y z : F ⧸ D.killed) (k : ℕ) (hxy : ¬ Commute x y)
    (hk : 2 ≤ k) (hk' : k ≤ 8) (hz : z = 1 ∨ z = y) :
    marker x y k z ^ μ k = 1 ∧ ¬ Commute (marker x y k z) ⁅x, y⁆ := by
  have surj : Function.Surjective D.proj := QuotientGroup.mk'_surjective _
  obtain ⟨a, rfl⟩ := surj x
  obtain ⟨b, rfl⟩ := surj y
  obtain ⟨c, hc, rfl⟩ : ∃ c : F, (c = 1 ∨ c = b) ∧ D.proj c = z := by
    rcases hz with h | h
    · exact ⟨1, Or.inl rfl, by rw [map_one, h]⟩
    · exact ⟨b, Or.inr rfl, h.symm⟩
  have hn (i : ℕ) : ¬ Commute ((D.level i).eval a) ((D.level i).eval b) :=
    fun e => hxy ((D.comm_iff a b).mpr ⟨i, e⟩)
  have ht (i : ℕ) : (D.level i).eval c = 1 ∨ (D.level i).eval c = (D.level i).eval b := by
    rcases hc with h | h
    · left; rw [h, map_one]
    · right; rw [h]
  let e (i : ℕ) : Entry (D.level i).G :=
    ⟨(D.level i).eval a, (D.level i).eval b, (D.level i).eval c, k, hn i, hk, hk', ht i⟩
  rw [← map_marker, ← map_pow, ← map_commutatorElement, D.comm_iff, D.eq_one]
  constructor
  · obtain ⟨i, hi⟩ := D.eventual_torsion (marker a b k c)
    rw [map_marker] at hi
    exact ⟨i, by rw [map_pow, map_marker]; exact (D.valid i).power (e i) hi⟩
  · rintro ⟨i, hi⟩
    rw [map_marker, map_commutatorElement] at hi
    exact (D.valid i).noncommuting (e i) hi

end Tower

/-- The two-turn word simplifies on a commuting pair. -/
public theorem marker_of_commute {G : Type*} [Group G] {x y : G} (h : Commute x y)
    (k : ℕ) (t : G) : marker x y k t = t := by
  have hc : ⁅x ^ 100000, y ^ 100000⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr ((h.pow_left _).pow_right _).eq
  have hx : Commute (anchor x y) x := by
    rw [anchor, hc, one_pow, one_mul]
    exact ((Commute.refl x).mul_left h.symm).pow_left _
  have hy : Commute (anchor x y) y := by
    rw [anchor, hc, one_pow, one_mul]
    exact (h.mul_left (Commute.refl y)).pow_left _
  have hu : turn (anchor x y) x = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (hx.pow_left _).eq
  have hw : turn (anchor x y) y = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (hy.pow_left _).eq
  simp only [marker, block, hu, hw, one_pow, one_mul, mul_inv_cancel_left]

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
