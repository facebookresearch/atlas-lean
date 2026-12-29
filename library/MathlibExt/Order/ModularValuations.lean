/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.KrullDimension
public import Mathlib.Order.ModularLattice
public import MathlibExt.Combinatorics.JaccardLattice
import Mathlib.Order.Atoms
import Mathlib.Order.JordanHolder
import Mathlib.Tactic.Linarith

/-!
# Modular valuations and the modular law

In a modular lattice of finite length, Jordan–Hölder makes height increase by one at every
cover. Joining with $Y$ preserves covers in the interval $[X \wedge Y, X]$, giving the
valuation identity. In the other direction, a strictly increasing modular valuation forces
the modular law.
-/

public section

namespace JaccardLattice

open Order

variable {L : Type*} [Lattice L]

section Height

variable [IsModularLattice L]

-- Realise finite height by a chain of covers whose first element is minimal.
private lemma exists_height_series {x : L} {n : ℕ} (hx : height x = n) :
    ∃ s : CompositionSeries L, IsMin s.head ∧ s.last = x ∧ s.length = n := by
  induction n generalizing x with
  | zero =>
    refine ⟨.singleton _ x, ?_, by simp, rfl⟩
    rw [RelSeries.head_singleton, ← height_eq_zero]
    simpa using hx
  | succ n ih =>
    rw [Nat.cast_succ, height_eq_coe_add_one_iff] at hx
    obtain ⟨_, ⟨y, hyx, hy⟩, hmax⟩ := hx
    have hcov : y ⋖ x := by
      refine ⟨hyx, fun z hyz hzx ↦ ?_⟩
      exact (height_strictMono hyz (by simp [hy])).not_ge ((hmax z hzx).trans_eq hy.symm)
    obtain ⟨s, hs, rfl, hlen⟩ := ih hy
    exact ⟨s.snoc x hcov, by simpa using hs, by simp, by simp [hlen]⟩

variable [FiniteDimensionalOrder L]

-- Append one cover to a longest chain and compare it with a longest chain to the upper end.
private lemma height_toNat_of_covBy {x y : L} (h : x ⋖ y) :
    (height y).toNat = (height x).toNat + 1 := by
  have hfin (z : L) : height z = (height z).toNat := by
    apply (ENat.natCast_toNat_eq_self.mpr _).symm
    exact fun hz ↦ krullDim_ne_top_of_finiteDimensionalOrder
      (top_unique (by simpa [hz] using height_le_krullDim z))
  obtain ⟨s, hs, rfl, hlen⟩ := exists_height_series (hfin x)
  obtain ⟨t, ht, rfl, hlen'⟩ := exists_height_series (hfin y)
  have hhead : s.head = t.head := le_antisymm (hs.isBot _) (ht.isBot _)
  have heq := CompositionSeries.jordan_holder (s.snoc t.last h) t (by simpa using hhead) (by simp)
  simpa [hlen, hlen'] using heq.length_eq.symm

end Height

/-- **Height is a modular valuation.** Let $L$ be a nonempty modular lattice of finite length,
so the lengths of its chains have a common finite bound. For $X \in L$, let $h(X)$ be the
maximum number of strict steps in a chain from the least element to $X$, viewed as a real
number. For all $X,Y \in L$, with join $\vee$ and meet $\wedge$,

$$
h(X) + h(Y) = h(X \vee Y) + h(X \wedge Y).
$$

Source: G. Birkhoff, *Lattice Theory*, 3rd ed., AMS Colloquium Publications 25, 1967
(Chapter II). -/
theorem isModularValuation_height (L : Type*) [Lattice L] [IsModularLattice L]
    [FiniteDimensionalOrder L] : IsModularValuation (fun x : L ↦ ((height x).toNat : ℝ)) := by
  let r : SetRel L L := {(a, b) : L × L | a < b}
  have : WellFoundedGT L := SetRel.IsWellFounded.inv_of_finiteDimensional r
  have wf : WellFounded ((· < ·) : L → L → Prop) := SetRel.IsWellFounded.of_finiteDimensional r
  intro x y
  dsimp only
  induction x using wf.induction with
  | h x ih =>
    rcases (inf_le_left (a := x) (b := y)).eq_or_lt with he | hlt
    · rw [he, sup_eq_right.mpr (inf_eq_left.mp he), add_comm]
    obtain ⟨z, hz, hzx⟩ := exists_le_covBy_of_lt hlt
    have hmeet : z ⊓ y = x ⊓ y := le_antisymm (inf_le_inf_right _ hzx.le) (le_inf hz inf_le_right)
    have hjoin : z ⊔ y ⋖ x ⊔ y := by
      have hstep : (z ⊔ y) ⊓ x ⋖ x := by
        rw [sup_inf_assoc_of_le y hzx.le, inf_comm y, sup_eq_left.mpr hz]
        exact hzx
      have h := hstep.sup_of_inf_right
      rwa [sup_right_comm, sup_eq_right.mpr hzx.le] at h
    rw [← hmeet, height_toNat_of_covBy hzx, height_toNat_of_covBy hjoin,
      Nat.cast_add, Nat.cast_add, add_right_comm, ih z hzx.lt, add_right_comm]

/-- **A strictly monotone modular valuation implies modularity.** Let $L$ be a lattice with
join $\vee$ and meet $\wedge$. Suppose $v \colon L \to \mathbb{R}$ satisfies
$v(X) + v(Y) = v(X \vee Y) + v(X \wedge Y)$ for all $X,Y \in L$, and $X < Y$ implies
$v(X) < v(Y)$. Then $L$ is modular: for all $X,Y,Z \in L$ with $X \le Z$,

$$
(X \vee Y) \wedge Z = X \vee (Y \wedge Z).
$$

Source: G. Birkhoff, *Lattice Theory*, 3rd ed., AMS Colloquium Publications 25, 1967
(Chapter X). -/
theorem IsModularValuation.isModularLattice_of_strictMono {v : L → ℝ}
    (hv : IsModularValuation v) (hmono : StrictMono v) : IsModularLattice L := by
  refine ⟨fun {x} y {z} hxz ↦ ?_⟩
  have hle : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z :=
    le_inf (sup_le_sup_left inf_le_left _) (sup_le hxz inf_le_right)
  refine (hle.eq_of_not_lt fun h ↦ ?_).ge
  have h₁ := hv x (y ⊓ z)
  have h₂ := hv (x ⊔ y) z
  rw [← inf_assoc, inf_eq_left.mpr (inf_le_left.trans hxz)] at h₁
  rw [sup_assoc, sup_eq_right.mpr (hxz.trans le_sup_right)] at h₂
  linarith only [h₁, h₂, hv x y, hv y z, hmono h]

end JaccardLattice
