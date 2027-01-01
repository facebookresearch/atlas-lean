/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Cut

/-!
Cut the middle vertex of a two-edge path. Each new side inherits a leaf
mark and gains a new mark. Only the side with unequal values qualifies.
-/

open Equiv Equiv.Perm MetaMathlibExt MathlibExt.GroupTheory.PeriodicStabilizer

private abbrev D := Bool × Bool
private def a : D := (false, false)
private def b : D := (true, false)
private def J : Perm D := (Equiv.refl Bool).prodCongr (swap false true)
private def F : Perm D := swap a b * J
private def value (d : D) := d.1 && d.2

private theorem jj : J * J = 1 := by
  ext ⟨i, j⟩ <;> cases i <;> cases j <;> rfl

private theorem vert : F * J = swap a b := by rw [F, mul_assoc, jj, mul_one]

private theorem counts (P : Perm D) : cycles Finset.univ P = cycleQuotientCount P :=
  Nat.card_congr (Quotient.congr (subtypeUnivEquiv (Finset.mem_univ : ∀ x : D, x ∈ Finset.univ))
    (fun _ _ => Iff.rfl))

private theorem on_face (x : D) : F.SameCycle a x := by
  rcases x with ⟨i, j⟩
  cases i <;> cases j
  · exact SameCycle.rfl
  · exact ⟨1, by rw [zpow_one]; rfl⟩
  · exact ⟨2, by rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, sq]; rfl⟩
  · exact ⟨3, by rw [show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, pow_succ, sq]; rfl⟩

private theorem path_sphere : BipartiteSphere Finset.univ F J Prod.snd := by
  have he : SameCycle.setoid J = Setoid.ker Prod.fst := by
    refine le_antisymm (sameCycle_setoid_le_iff.mpr (fun _ => rfl)) ?_
    rintro ⟨x, i⟩ ⟨y, j⟩ (h : x = y)
    subst y
    cases i <;> cases j
    · exact SameCycle.rfl
    · exact ⟨1, by rw [zpow_one]; rfl⟩
    · exact ⟨1, by rw [zpow_one]; rfl⟩
    · exact SameCycle.rfl
  have hj : cycleQuotientCount J = 2 := by
    rw [cycleQuotientCount, he, Nat.card_congr (Setoid.quotientKerEquivOfSurjective _
      (fun x => ⟨(x, false), rfl⟩)), Nat.card_eq_fintype_card]
    rfl
  have hn : ¬J.SameCycle a b := by
    change ¬ SameCycle.setoid J a b
    rw [he, Setoid.ker_def]
    decide
  have hf := cycleQuotientCount_swap_mul_of_not_sameCycle hn
  have hv := cycleQuotientCount_swap_mul_of_not_sameCycle
    (σ := (1 : Perm D)) (x := a) (y := b) (by rw [sameCycle_one]; decide)
  rw [mul_one, cycleQuotientCount_one] at hv
  refine ⟨⟨Finset.univ_nonempty, by simp, by simp,
    fun x _ y _ => (le_sup_left : SameCycle.setoid F ≤ components F J)
      ((on_face x).symm.trans (on_face y)), ?_⟩, fun d _ => DFunLike.congr_fun jj d, ?_, ?_⟩
  · rw [counts, counts, counts, vert, F, Finset.card_univ]
    omega
  · rintro ⟨i, j⟩ _
    cases i <;> cases j <;> decide
  · rintro ⟨i, j⟩ _
    cases i <;> cases j <;> decide

example : ∃ s, b ∈ s ∧ BipartiteSphere s J J Prod.snd ∧
    Offending s (SameCycle.setoid (1 : Perm D)) (fun _ => True) value := by
  let m := fun d : D => d.2 = true
  have h : Offending Finset.univ (SameCycle.setoid (F * J)) m value := by
    refine ⟨⟨(false, true), Finset.mem_univ _, rfl⟩, ?_, ?_⟩
    · rintro ⟨i, j⟩ _ (hj : j = true) ⟨k, l⟩ _ (hl : l = true) e
      subst j l
      simp [value] at e
      subst k
      exact SameCycle.rfl
    · rintro ⟨i, j⟩ _ (hj : j = true) ⟨k, l⟩ _ (hl : l = true) ⟨p, q⟩ _ (hq : q = true)
      subst j l q
      change (F * J).SameCycle _ _ ∨ (F * J).SameCycle _ _ ∨ (F * J).SameCycle _ _
      rw [vert]
      cases i <;> cases k <;> cases p <;> simp [sameCycle_swap_iff]
  have site : (F * J).SameCycle a b := by rw [vert, sameCycle_swap_iff]; simp
  have step : MarkCut (SameCycle.setoid (F * J)) (SameCycle.setoid (swap a b * F * J))
      a b m (fun _ => True) value := by
    refine ⟨rfl, ?_, ?_, fun _ => Iff.rfl, ?_, fun hn => (hn site).elim,
      fun _ hn => (hn trivial).elim, fun _ hn => (hn trivial).elim⟩
    · intro x y hx
      change (F * J).SameCycle x y at hx
      rw [vert, sameCycle_swap_iff] at hx
      rcases hx with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro x y hx
      change (F * J).SameCycle x y at hx
      rw [vert, sameCycle_swap_iff] at hx
      rcases hx with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · rintro ⟨i, j⟩ ha hb
      cases j
      · cases i
        · exact (ha SameCycle.rfl).elim
        · exact (hb SameCycle.rfl).elim
      exact iff_of_true trivial rfl
  obtain ⟨s, _, e, hs, hm⟩ := path_sphere.cut (Finset.mem_univ _) (Finset.mem_univ _)
    (by decide : a ≠ b) (on_face b) rfl h step
  have hc : swap a b * F = J := by rw [F, ← mul_assoc, swap_mul_self, one_mul]
  rw [hc] at hs hm
  rw [jj] at hm
  refine ⟨s, e.resolve_left (fun ha => ?_), hs, hm⟩
  have eq : (1 : Perm D).SameCycle a (J a) :=
    hm.apart a ha trivial (J a) ((hs.partner a).mpr ha) trivial rfl
  exact (by decide : a ≠ J a) (sameCycle_one.mp eq)
