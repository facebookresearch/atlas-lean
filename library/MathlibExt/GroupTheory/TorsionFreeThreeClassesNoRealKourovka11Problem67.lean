/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Option
import MathlibExt.GroupTheory.ThreeClassesNoReal.AffineSeed

/-!
# Torsion-free three-class groups without real elements (Kourovka Notebook Problem 11.67)

The proof here uses a chain of HNN extensions, not the ordered group of transseries.
It constructs a group with representatives `1`, `a`, `a⁻¹` and separates the last two at
every stage. Inversion therefore interchanges the two nonidentity classes.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 11.67 (B. Neumann). UnsolvedMath record
UM-00700759 (`KOU-11.67`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.TorsionFreeThreeClassesNoRealKourovka11Problem67Wanted

open MathlibExt.GroupTheory.ThreeClassesNoReal

/-- **Kourovka Problem 11.67 (statement).** The statement that there is a torsion-free group $G$ (no
element of $G$ other than the identity has finite order) with exactly three conjugacy classes in
which no element $g \neq 1$ is conjugate to its inverse $g^{-1}$, that is, no nontrivial conjugacy
class contains a pair of mutually inverse elements.

The problem was posed by B. Neumann. -/
@[expose] public def torsionFreeThreeClassesNoInverseConj : Prop :=
  ∃ (G : Type) (_ : Group G), (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) ∧
    Nat.card (ConjClasses G) = 3 ∧ ∀ g : G, g ≠ 1 → ¬ IsConj g g⁻¹

/--
**Bagayoko's theorem (Kourovka Problem 11.67).** There is a torsion-free group $G$ (no element of
$G$ other than the identity has finite order) with exactly three conjugacy classes in which no
element $g \neq 1$ is conjugate to its inverse $g^{-1}$.

Bagayoko's example is a linearly ordered group with exactly three conjugacy classes, the positive
transseries under composition; an ordered group is torsion-free, and conjugation preserves
positivity, so no $g \neq 1$ is conjugate to $g^{-1}$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 11.67 (B. Neumann); resolution: V.
Bagayoko, Ordered groups of formal series, and a conjugacy problem, arXiv:2509.09186 (2025), main
result: a linearly ordered group `(𝕋^{>ℝ}, ∘, <)` of transseries under composition with exactly
three conjugacy classes; the Kourovka Notebook (21st issue) marks 11.67 solved,
https://arxiv.org/abs/2509.09186.
-/
public theorem torsionFreeThreeClassesNoInverseConj_holds :
    torsionFreeThreeClassesNoInverseConj := by
  obtain ⟨G, _, a, hf, hn, hc⟩ := exists_inverse_classes
  have ha : a ≠ 1 := by rintro rfl; exact hn (by simp)
  refine ⟨G, inferInstance, fun x hx h ↦ hx (hf _ h), ?_, ?_⟩
  · let rep : Option Bool → G
      | none => 1
      | some true => a
      | some false => a⁻¹
    let f (i : Option Bool) := ConjClasses.mk (rep i)
    have h : Function.Bijective f := by
      constructor
      · intro i j e
        have hij := ConjClasses.mk_eq_mk_iff_isConj.mp e
        change IsConj (rep i) (rep j) at hij
        rcases i with _ | (_ | _) <;> rcases j with _ | (_ | _) <;>
          simp only [rep, isConj_one_left, isConj_one_right] at hij <;>
          first | rfl | exact (ha hij).elim | exact (inv_ne_one.mpr ha hij).elim
                | exact (hn hij).elim | exact (hn hij.symm).elim
      · intro c
        obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
        rcases hc x with rfl | h | h
        · exact ⟨none, rfl⟩
        · exact ⟨some true, ConjClasses.mk_eq_mk_iff_isConj.mpr h.symm⟩
        · exact ⟨some false, ConjClasses.mk_eq_mk_iff_isConj.mpr h.symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective f h), Nat.card_eq_fintype_card,
      Fintype.card_option, Fintype.card_bool]
  · intro x hx h
    rcases hc x with e | e | e
    · exact hx e
    · exact hn ((e.symm.trans h).trans (inverse_conj e))
    · have he := inverse_conj e
      rw [inv_inv] at he
      exact hn ((he.symm.trans h.symm).trans e)

end MathlibExt.GroupTheory.TorsionFreeThreeClassesNoRealKourovka11Problem67Wanted
