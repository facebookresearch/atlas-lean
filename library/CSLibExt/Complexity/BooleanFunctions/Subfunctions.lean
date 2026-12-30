/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.QueryComplexity.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi

/-!
# Number of subfunctions on a block of variables

A restriction `ρ : {1, …, n} → {0, 1, *}` fixes each variable it does not map to `*` and leaves
the others free. For a Boolean function `f` of `n` variables and a set `V` of variables, each
restriction whose free variables are exactly `V` turns `f` into a function of the variables in `V`,
a subfunction of `f`. Counting each distinct function so obtained once gives `c_V(f)`; for a
partition into blocks `V₁, …, V_m` one writes `c_i(f) = c_{V_i}(f)`.

Variables are indexed by `Fin n`. Boolean functions are CSLib's `Cslib.BooleanFunction n`, and a
restriction is CSLib's partial assignment `Cslib.QueryComplexity.PartialAssignment n`, a map
`Fin n → Option Bool` with `none` for `*`, whose fixed variables are its `support`. A subfunction
on `V` is a function of `V → Bool`.

## Main definitions

* `Cslib.Complexity.BooleanFunctions.Subfunctions.free`: the variables a restriction leaves free,
  `ρ⁻¹(*)`, the complement of its support.
* `Cslib.Complexity.BooleanFunctions.Subfunctions.subfunction`: the subfunction `f|_ρ`.
* `Cslib.Complexity.BooleanFunctions.Subfunctions.numSubfunctions`: the number `c_V(f)`.
* `Cslib.Complexity.BooleanFunctions.Subfunctions.blockNumSubfunctions`: the numbers `c_i(f)` of a
  family of blocks.

## Main statements

* `card_restrictions_free_eq`: there are `2 ^ (n - |V|)` restrictions whose free variables are `V`.
* `numSubfunctions_univ`: `c_V(f) = 1` when every variable is free.
* `subfunction_empty_eq`, `numSubfunctions_empty_le`: when no variable is free, every subfunction is
  constant and `c_V(f) ≤ 2`.

## References

* [M. Cheraghchi, S. Hirahara, D. Myrisiotis and Y. Yoshida, *One-tape Turing machine and branching
  program lower bounds for MCSP* (Section 4, before Theorem 25)][cheraghchi2021onetape]
* [P. Beame, N. Grosshans, P. McKenzie and L. Segoufin, *Nondeterminism and an abstract formulation
  of Nečiporuk's lower bound method* (Section 2.1)][beame2016neciporuk]
-/

public section

namespace Cslib.Complexity.BooleanFunctions.Subfunctions

open Finset

variable {n : ℕ}

/-- **Free variables of a restriction.** For a restriction `ρ : {1, …, n} → {0, 1, *}`, given as a
partial assignment (`some b` fixes the variable to the bit `b`, and `none` is the star `*`, which
leaves it free), the set `ρ⁻¹(*)` of the variables that `ρ` leaves free: the complement of the
support of `ρ`.

Source: [M. Cheraghchi, S. Hirahara, D. Myrisiotis and Y. Yoshida, *One-tape Turing machine and
branching program lower bounds for MCSP* (Section 4)][cheraghchi2021onetape]. -/
def free (ρ : QueryComplexity.PartialAssignment n) : Finset (Fin n) :=
  (QueryComplexity.support ρ)ᶜ

/-- **Membership in the free variables.** A variable is free for `ρ` exactly when `ρ` maps it to
the star. -/
@[simp]
theorem mem_free {ρ : QueryComplexity.PartialAssignment n} {j : Fin n} :
    j ∈ free ρ ↔ ρ j = none := by
  simp [free]

/-- **Subfunctions.** For a Boolean function `f` of `n` variables, a set `V` of variables and a
restriction `ρ`, the subfunction `f|_ρ` maps `y : V → Bool` to `f x`, where `x j = y j` for
`j ∈ V` and `x j = ρ j` for `j ∉ V`. It is used for restrictions with `ρ⁻¹(*) = V`, which fix every
variable outside `V`; a variable outside `V` that `ρ` leaves free would be read as `false`.

Source: [P. Beame, N. Grosshans, P. McKenzie and L. Segoufin, *Nondeterminism and an abstract
formulation of Nečiporuk's lower bound method* (Section 2.1)][beame2016neciporuk]. -/
def subfunction (f : BooleanFunction n) (V : Finset (Fin n))
    (ρ : QueryComplexity.PartialAssignment n) : (V → Bool) → Bool :=
  fun y => f fun j => if h : j ∈ V then y ⟨j, h⟩ else (ρ j).getD false

/-- **Number of subfunctions on a block.** The number `c_V(f)` of distinct subfunctions `f|_ρ` as
`ρ` ranges over the restrictions with `ρ⁻¹(*) = V`.

Source: [M. Cheraghchi, S. Hirahara, D. Myrisiotis and Y. Yoshida, *One-tape Turing machine and
branching program lower bounds for MCSP* (Section 4, before Theorem 25)][cheraghchi2021onetape]. -/
def numSubfunctions (f : BooleanFunction n) (V : Finset (Fin n)) : ℕ :=
  ((univ.filter fun ρ : QueryComplexity.PartialAssignment n => free ρ = V).image
    (subfunction f V)).card

/-- **Numbers of subfunctions on blocks.** For blocks `V₁, …, V_m` of variables, the number
`c_i(f) = c_{V_i}(f)` of subfunctions of `f` on the `i`-th block. The source takes the blocks to
partition the variables; the definition is the same for any family of sets.

Source: [M. Cheraghchi, S. Hirahara, D. Myrisiotis and Y. Yoshida, *One-tape Turing machine and
branching program lower bounds for MCSP* (Section 4, before Theorem 25)][cheraghchi2021onetape]. -/
def blockNumSubfunctions (f : BooleanFunction n) {m : ℕ} (V : Fin m → Finset (Fin n))
    (i : Fin m) : ℕ :=
  numSubfunctions f (V i)

/-- **Unfolding the numbers of subfunctions on blocks.** On the `i`-th block of a family,
`blockNumSubfunctions` is `numSubfunctions` of that block. -/
theorem blockNumSubfunctions_def (f : BooleanFunction n) {m : ℕ} (V : Fin m → Finset (Fin n))
    (i : Fin m) : blockNumSubfunctions f V i = numSubfunctions f (V i) := by
  simp only [blockNumSubfunctions]

/-- **Unfolding the number of subfunctions.** `c_V(f)` counts the distinct `f|_ρ` over the
restrictions `ρ` with free variables `V`. -/
theorem numSubfunctions_def (f : BooleanFunction n) (V : Finset (Fin n)) :
    numSubfunctions f V =
      ((univ.filter fun ρ : QueryComplexity.PartialAssignment n => free ρ = V).image
        (subfunction f V)).card := by
  simp only [numSubfunctions]

/-- **Unfolding subfunctions.** The subfunction reads its argument on `V` and the restriction off
`V`. -/
theorem subfunction_apply (f : BooleanFunction n) (V : Finset (Fin n))
    (ρ : QueryComplexity.PartialAssignment n) (y : V → Bool) :
    subfunction f V ρ y = f fun j => if h : j ∈ V then y ⟨j, h⟩ else (ρ j).getD false := by
  simp only [subfunction]

/-- The restrictions with free variables `V` correspond to the assignments of bits to the
variables outside `V`. -/
private def freeEquiv (V : Finset (Fin n)) :
    {ρ : QueryComplexity.PartialAssignment n // free ρ = V} ≃ ((Vᶜ : Finset (Fin n)) → Bool) where
  toFun ρ j := (ρ.1 j.1).getD false
  invFun b := ⟨fun j => if h : j ∈ V then none else some (b ⟨j, by simpa using h⟩), by
    ext j
    by_cases h : j ∈ V <;> simp [h]⟩
  left_inv ρ := by
    obtain ⟨ρ, hρ⟩ := ρ
    ext1
    funext j
    by_cases h : j ∈ V
    · have : ρ j = none := mem_free.1 (hρ ▸ h)
      simp [h, this]
    · have hj : ρ j ≠ none := fun h' => h (hρ ▸ mem_free.2 h')
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hj
      simp [h, hb]
  right_inv b := by
    funext j
    have : j.1 ∉ V := Finset.mem_compl.1 j.2
    simp [this]

/-- **Number of restrictions with given free variables.** Exactly `2 ^ (n - |V|)` restrictions
`ρ` have `ρ⁻¹(*) = V`.

Source: [P. Beame, N. Grosshans, P. McKenzie and L. Segoufin, *Nondeterminism and an abstract
formulation of Nečiporuk's lower bound method* (Section 2.1, proof of Lemma 2.1,
p. 4)][beame2016neciporuk]. -/
theorem card_restrictions_free_eq (V : Finset (Fin n)) :
    (univ.filter fun ρ : QueryComplexity.PartialAssignment n => free ρ = V).card =
      2 ^ (n - V.card) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (freeEquiv V)]
  simp

/-- **One subfunction on all the variables.** When every variable is free, `c_V(f) = 1`.

Source: [P. Beame, N. Grosshans, P. McKenzie and L. Segoufin, *Nondeterminism and an abstract
formulation of Nečiporuk's lower bound method* (Section 2.1, Lemma 2.1,
p. 4)][beame2016neciporuk], for the bound `c_V(f) ≤ 1`; the equality is derived here. -/
theorem numSubfunctions_univ (f : BooleanFunction n) : numSubfunctions f univ = 1 := by
  have hcard := card_restrictions_free_eq (n := n) univ
  rw [card_univ, Fintype.card_fin, Nat.sub_self, pow_zero] at hcard
  apply le_antisymm
  · exact (card_image_le).trans hcard.le
  · rw [Nat.one_le_iff_ne_zero, numSubfunctions_def, Ne, card_eq_zero, image_eq_empty,
      ← Ne, ← nonempty_iff_ne_empty]
    exact card_pos.1 (by omega)

/-- **Subfunctions on no variables are constant.** When no variable is free, every subfunction
takes the same value at all its arguments. -/
theorem subfunction_empty_eq (f : BooleanFunction n) (ρ : QueryComplexity.PartialAssignment n)
    (y y' : (∅ : Finset (Fin n)) → Bool) : subfunction f ∅ ρ y = subfunction f ∅ ρ y' := by
  rw [Subsingleton.elim y y']

/-- **At most two subfunctions on no variables.** When no variable is free, `c_V(f) ≤ 2`.

Source: [P. Beame, N. Grosshans, P. McKenzie and L. Segoufin, *Nondeterminism and an abstract
formulation of Nečiporuk's lower bound method* (Section 2.1, Lemma 2.1 with `V = ∅`,
p. 4)][beame2016neciporuk]. -/
theorem numSubfunctions_empty_le (f : BooleanFunction n) : numSubfunctions f ∅ ≤ 2 := by
  rw [numSubfunctions_def]
  refine (card_le_univ _).trans ?_
  simp

end Cslib.Complexity.BooleanFunctions.Subfunctions
