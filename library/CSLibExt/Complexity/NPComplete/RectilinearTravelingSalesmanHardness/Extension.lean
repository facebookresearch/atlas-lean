/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Sector
import MathlibExt.GroupTheory.Perm.Cycle.Join
import Mathlib.Tactic.FinCases

/-!
# Completing an exact-one assignment to a single cycle

A selected arm cuts the center and both incident sectors of its constraint.
A binary constraint thus joins its two sectors regardless of its winner.
Around a signal the possible gap exchanges alternate with these connections.
At most one missing connection still leaves a path through every sector.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open Equiv Equiv.Perm

variable {A : Type*} {g s : Perm A} {b : A → Prop}

-- The center has no side label. The Boolean distinguishes the second side of a
-- unary constraint, where the arm alone cannot distinguish the two sectors.
private theorem separate_cuts [DecidableEq A] (hb : Assignment g s b)
    (t : Perm (A × Fin 5)) (ht : ∀ x, t x ≠ x → b x.1 ∧ x.2 ≠ 0 ∧ x.2 ≠ 4)
    (x y : A × Fin 5) (hxy : (gate g).SameCycle x y) (hx : t x ≠ x) (hy : t y ≠ y) :
    x = y := by
  let side : A × Fin 5 → Option (A × Bool) := fun (i, k) =>
    if k = 2 then none else if k < 2 then some (i, false) else some (g i, decide (g i = i))
  have arm : SameCycle.setoid (gate g) ≤ (SameCycle.setoid g).comap Prod.fst := by
    apply sameCycle_setoid_le_iff.mpr
    rintro ⟨i, j⟩
    change g.SameCycle i (gate g (i, j)).1
    fin_cases j <;> by_cases h : g i = i <;> simp [gate, h, SameCycle.rfl]
  have label : SameCycle.setoid (gate g) ≤ Setoid.ker side := by
    apply sameCycle_setoid_le_iff.mpr
    rintro ⟨i, j⟩
    rw [Setoid.ker_def]
    fin_cases j <;> by_cases h : g i = i <;>
      simp [gate, side, h, g.symm_apply_eq, Ne.symm]
  obtain ⟨hi, h₁, h₂⟩ := ht x hx
  obtain ⟨hj, h₃, h₄⟩ := ht y hy
  have he := (hb.2 x.1).unique ⟨.rfl, hi⟩ ⟨arm hxy, hj⟩
  have hl := Setoid.ker_def.mp (label hxy)
  obtain ⟨i, k⟩ := x
  obtain ⟨j, l⟩ := y
  change i = j at he
  subst j
  fin_cases k <;> fin_cases l <;> simp [side] at h₁ h₂ h₃ h₄ hl ⊢; grind

-- Across a binary arm the two sides are connected. Across the possible single
-- exceptional arm, follow the signal the long way round.
private theorem around_signal [Finite A]
    (h : ∀ i j, s.SameCycle i j →
      ¬ (g (g i) = i ∧ g i ≠ i) → ¬ (g (g j) = j ∧ g j ≠ j) → i = j)
    (r : Setoid (A × Fin 5)) (hr : ∀ i, g (g i) = i → g i ≠ i → r (i, 0) (i, 4))
    (hq : ∀ i, r (i, 0) (s i, 4)) (i : A) : r (i, 0) (i, 4) := by
  by_cases hi : g (g i) = i ∧ g i ≠ i
  · exact hr i hi.1 hi.2
  have loop (n : ℕ) : r (i, 0) ((s ^ n) i, 0) := by
    induction n with
    | zero => exact r.refl' _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases he : g (g (s ((s ^ n) i))) = s ((s ^ n) i) ∧ g (s ((s ^ n) i)) ≠ s ((s ^ n) i)
      · exact r.trans' (r.trans' ih (hq _)) (r.symm' (hr _ he.1 he.2))
      · rw [← h i _ (sameCycle_apply_right.mpr (sameCycle_pow_right.mpr .rfl)) hi he]
  obtain ⟨n, hn⟩ := (sameCycle_symm_apply_right.mpr (SameCycle.refl s i)).exists_nat_pow_eq
  have he := r.trans' (loop n) (hq _)
  rwa [hn, s.apply_symm_apply] at he

private theorem connected_slots [Finite A] [DecidableEq A] (hb : Assignment g s b)
    (hc : ∀ r : Setoid A, (∀ i, r i (g i)) → (∀ i, r i (s i)) → ∀ i j, r i j)
    (h : ∀ i j, s.SameCycle i j →
      ¬ (g (g i) = i ∧ g i ≠ i) → ¬ (g (g j) = j ∧ g j ≠ j) → i = j)
    (r : Setoid (A × Fin 5)) (hr : ∀ x, r x (gate g x))
    (ht : ∀ i, b i → r (i, 2) (i, 1) ∧ r (i, 3) (i, 2))
    (hq : ∀ i, r (i, 0) (s i, 4)) (x y : A × Fin 5) : r x y := by
  have left (i : A) : r (i, 0) (i, 1) := hr (i, 0)
  have right (i : A) : r (i, 3) (i, 4) := hr (i, 3)
  have cross (i : A) (hi : g i ≠ i) : r (i, 4) (g i, 0) := by
    simpa [gate, hi] using hr (i, 4)
  have win (i : A) (hi : b i) : r (i, 0) (i, 4) :=
    r.trans' (r.trans' (left i) (r.symm' (ht i hi).1))
      (r.trans' (r.symm' (ht i hi).2) (right i))
  have binary (i : A) (hi : g (g i) = i) (hne : g i ≠ i) : r (i, 0) (i, 4) := by
    obtain ⟨j, ⟨hj, hw⟩, _⟩ := hb.2 i
    obtain ⟨n, he⟩ := hj.exists_nat_pow_eq
    have alt (k : ℕ) : (g ^ k) i = i ∨ (g ^ k) i = g i := by
      induction k with
      | zero => exact .inl rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with hk | hk <;> simp [hk, hi]
    have ha := alt n
    rw [he] at ha
    rcases ha with rfl | rfl
    · exact win _ hw
    · have back := cross (g i) (by rw [hi]; exact hne.symm)
      rw [hi] at back
      exact r.symm' (r.trans' (r.trans' (cross i hne) (win _ hw)) back)
  have sides := around_signal h r binary hq
  have all (i j : A) : r (i, 0) (j, 0) := by
    apply hc (r.comap fun k => (k, 0)) _ _ i j
    · intro k
      change r (k, 0) (g k, 0)
      by_cases hk : g k = k
      · rw [hk]
      · exact r.trans' (sides k) (cross k hk)
    · exact fun k => r.trans' (hq k) (r.symm' (sides _))
  have reach (i : A) (k : Fin 5) : r (i, 0) (i, k) := by
    fin_cases k
    · exact r.refl' _
    · exact left i
    · obtain ⟨j, ⟨hj, hw⟩, _⟩ := hb.2 i
      have centers : SameCycle.setoid g ≤ r.comap (fun z => (z, 2)) :=
        sameCycle_setoid_le_iff.mpr fun z => hr (z, 2)
      exact r.trans' (r.trans' (all i j) (left j))
        (r.symm' (r.trans' (centers hj) (ht j hw).1))
    · exact r.trans' (sides i) (r.symm' (right i))
    · exact sides i
  exact r.trans' (r.symm' (reach x.1 x.2)) (r.trans' (all x.1 y.1) (reach y.1 y.2))

/-- Let a finite set of arms be ordered cyclically at constraints by `g` and at
signals by `s`. Suppose the two permutations together connect the arms, meaning that
every equivalence relation containing their steps relates all arms. Suppose each
signal has at most one arm at a constraint of size other than two. Given an exact-one
assignment `b`, we can choose a matching on every wheel so that the resulting slot
permutation `a * gate g` has one orbit on all slots. The auxiliary choices come from
`MetaMathlibExt.exists_isCycleOn_iff_of_separated`. -/
public theorem matching_of_assignment [Finite A] [DecidableEq A] (hb : Assignment g s b)
    (hc : ∀ r : Setoid A, (∀ i, r i (g i)) → (∀ i, r i (s i)) → ∀ i j, r i j)
    (h : ∀ i j, s.SameCycle i j →
      ¬ (g (g i) = i ∧ g i ≠ i) → ¬ (g (g j) = j ∧ g j ≠ j) → i = j) :
    ∃ a : Perm (A × Fin 5), (∀ i, a i = i ∨ a i = wheels s i) ∧
      (a * gate g).IsCycleOn Set.univ := by
  classical
  let selected := fun x : A × Fin 5 => b x.1 ∧ x.2 ≠ 0 ∧ x.2 ≠ 4
  let gap := fun x : A × Fin 5 => x.2 = 0 ∨ x.2 = 4
  have sel (x) : selected (wheels s x) ↔ selected x := by
    obtain ⟨i, k⟩ := x
    fin_cases k <;> simp [wheels, selected, hb.1]
  have aux (x) : gap (wheels s x) ↔ gap x := by
    obtain ⟨i, k⟩ := x
    fin_cases k <;> simp [wheels, gap]
  let t := ofSubtype ((wheels s).subtypePerm sel)
  let q := ofSubtype ((wheels s).subtypePerm aux)
  have ht (x) (hx : t x ≠ x) : selected x := by
    by_contra hn
    exact hx (ofSubtype_subtypePerm_of_not_mem sel hn)
  have hq : Function.Involutive q := by
    intro x
    by_cases hx : gap x
    · dsimp only [q]
      rw [ofSubtype_subtypePerm_of_mem aux hx, ofSubtype_subtypePerm_of_mem aux ((aux x).mpr hx)]
      obtain ⟨i, k⟩ := x
      rcases hx with hk | hk <;> change k = _ at hk <;> subst k <;> simp [wheels]
    · have he : q x = x := ofSubtype_subtypePerm_of_not_mem aux hx
      rw [he, he]
  have conn (r : Setoid (A × Fin 5)) (hr : ∀ x, r x (gate g x))
      (hr' : ∀ x, r x (t x)) (hr'' : ∀ x, r x (q x)) : ∀ x y, r x y := by
    have main (i) (hi : b i) : r (i, 2) (i, 1) ∧ r (i, 3) (i, 2) := by
      have h₂ := hr' (i, 2)
      have h₃ := hr' (i, 3)
      dsimp only [t] at h₂ h₃
      rw [ofSubtype_subtypePerm_of_mem sel (by simp [selected, hi])] at h₂ h₃
      exact ⟨h₂, h₃⟩
    have link (i) : r (i, 0) (s i, 4) := by
      have he := hr'' (i, 0)
      dsimp only [q] at he
      rw [ofSubtype_subtypePerm_of_mem aux (by simp [gap])] at he
      exact he
    exact connected_slots hb hc h r hr main link
  obtain ⟨u, hu, hu'⟩ := (exists_isCycleOn_iff_of_separated (separate_cuts hb t ht) hq).mpr conn
  refine ⟨u * t, fun x => ?_, by rwa [mul_assoc]⟩
  rw [Perm.mul_apply]
  have choose (z) : u z = z ∨ u z = q z := (hu z).imp And.left And.left
  by_cases hx : selected x
  · have hn : ¬ gap (t x) := by
      rw [show t x = wheels s x from ofSubtype_subtypePerm_of_mem sel hx, aux]
      exact fun hz => hz.elim hx.2.1 hx.2.2
    have he : q (t x) = t x := ofSubtype_subtypePerm_of_not_mem aux hn
    have hu₁ : u (t x) = t x := by simpa [he] using choose (t x)
    exact .inr (hu₁.trans (ofSubtype_subtypePerm_of_mem sel hx))
  · rw [show t x = x from ofSubtype_subtypePerm_of_not_mem sel hx]
    by_cases hg : gap x
    · rw [← show q x = wheels s x from ofSubtype_subtypePerm_of_mem aux hg]
      exact choose x
    · have he : q x = x := ofSubtype_subtypePerm_of_not_mem aux hg
      exact .inl (by simpa [he] using choose x)

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
