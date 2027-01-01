/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CSP.AllDifferent
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Hall and overloaded intervals of ALLDIFFERENT

For the domains $D_i$ of the variables of an ALLDIFFERENT constraint and an interval $J = [a, b]$
of values, $m(J)$ is the number of variables whose domain is contained in $J$
(`intervalCount`). The interval is a Hall interval when $m(J)$ equals the number $b - a + 1$ of its
values (`IsHallInterval`) and overloaded when $m(J)$ exceeds it (`IsOverloadedInterval`).

## Main results

- `isHallInterval_iff`, `isOverloadedInterval_iff`: the definitions unfolded.
- `intervalCount_eq_card_hull_subset`: $m(J)$ also counts the variables whose domain hull
  $[\min D_i, \max D_i]$ is contained in $J$.
- `image_eq_Icc_of_isHallInterval`: in an injective choice of one value from each domain hull,
  the variables counted by a Hall interval take exactly its values.
- `not_exists_of_isOverloadedInterval`: an overloaded interval admits no such choice.

## Implementation notes

The domains are lists of values in `Fin v`, as in the model of the ALLDIFFERENT constraint
(`valueGraph`); values are numbered from $0$, where the page numbers them $1, \dots, d$. The hull of
a domain is the set of values lying between two of its values, which is $[\min D_i, \max D_i]$ for
a nonempty domain. The page assumes nonempty domains; the definitions do not need this, and a
variable with an empty domain is counted in every interval.

## References

* C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, *Decompositions of All
  Different, Global Cardinality and Related Constraints*, IJCAI 2009, pp. 419–424 (not read;
  unverified); read in arXiv:0905.3755v1, whose numbering and pages are used: Section 3, the
  definition of Hall intervals and the remark on bound supports, p. 2, and the capacity
  constraints (2), p. 2.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AllDifferent

variable {p v : ℕ}

/-- **Number of domains inside an interval.** For the domains $D_i$, given as lists of values in
`Fin v`, of the variables $i$ of an ALLDIFFERENT constraint and values $a$ and $b$, the number
$m([a, b])$ of variables $i$ whose domain is contained in the interval $[a, b]$: every value of
$D_i$ lies between $a$ and $b$. Variables are counted separately even when their domains are equal.

Source: the ATLAS roadmap page *Hall and overloaded intervals*, after C. Bessiere,
G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, *Decompositions of All Different,
Global Cardinality and Related Constraints*, IJCAI 2009 (not read; unverified); read in
arXiv:0905.3755v1, whose numbering and pages are used: Section 3, p. 2. -/
def intervalCount (domains : Fin p → List (Fin v)) (a b : Fin v) : ℕ :=
  (Finset.univ.filter fun i => ∀ x ∈ domains i, a ≤ x ∧ x ≤ b).card

/-- **Hall interval of ALLDIFFERENT.** For the domains $D_i$ of the variables of an ALLDIFFERENT
constraint, given as lists of values in `Fin v`, an interval $[a, b]$ with $a \le b$ is a Hall
interval when the number of variables whose domain is contained in it (`intervalCount`) equals the
number $b - a + 1$ of its values.

Source: the ATLAS roadmap page *Hall and overloaded intervals*, after C. Bessiere,
G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, *Decompositions of All Different,
Global Cardinality and Related Constraints*, IJCAI 2009 (not read; unverified); read in
arXiv:0905.3755v1, whose numbering and pages are used: Section 3, p. 2. -/
def IsHallInterval (domains : Fin p → List (Fin v)) (a b : Fin v) : Prop :=
  a ≤ b ∧ intervalCount domains a b = (b : ℕ) - a + 1

/-- **Overloaded interval of ALLDIFFERENT.** For the domains $D_i$ of the variables of an
ALLDIFFERENT constraint, given as lists of values in `Fin v`, an interval $[a, b]$ with $a \le b$
is overloaded when the number of variables whose domain is contained in it (`intervalCount`)
exceeds the number $b - a + 1$ of its values.

Source: the ATLAS roadmap page *Hall and overloaded intervals*, after the capacity constraints (2)
of C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, *Decompositions of All
Different, Global Cardinality and Related Constraints*, IJCAI 2009 (not read; unverified); read in
arXiv:0905.3755v1, whose numbering and pages are used: Section 3, p. 2. -/
def IsOverloadedInterval (domains : Fin p → List (Fin v)) (a b : Fin v) : Prop :=
  a ≤ b ∧ (b : ℕ) - a + 1 < intervalCount domains a b

/-- **Unfolding Hall intervals.** An interval $[a, b]$ is a Hall interval exactly when $a \le b$
and the number of variables $i$ such that every value of $D_i$ lies between $a$ and $b$ equals
$b - a + 1$. -/
theorem isHallInterval_iff (domains : Fin p → List (Fin v)) (a b : Fin v) :
    IsHallInterval domains a b ↔ a ≤ b ∧
      (Finset.univ.filter fun i => ∀ x ∈ domains i, a ≤ x ∧ x ≤ b).card = (b : ℕ) - a + 1 :=
  Iff.rfl

/-- **Unfolding overloaded intervals.** An interval $[a, b]$ is overloaded exactly when $a \le b$
and the number of variables $i$ such that every value of $D_i$ lies between $a$ and $b$ exceeds
$b - a + 1$. -/
theorem isOverloadedInterval_iff (domains : Fin p → List (Fin v)) (a b : Fin v) :
    IsOverloadedInterval domains a b ↔ a ≤ b ∧
      (b : ℕ) - a + 1 < (Finset.univ.filter fun i => ∀ x ∈ domains i, a ≤ x ∧ x ≤ b).card :=
  Iff.rfl

/-- **Domains inside an interval are the hulls inside it.** For the domains $D_i$ of the variables
of an ALLDIFFERENT constraint and an interval $[a, b]$, the number of variables whose domain is
contained in $[a, b]$ equals the number of variables whose hull is contained in $[a, b]$, where the
hull of $D_i$ is the set of values lying between two values of $D_i$, the interval
$[\min D_i, \max D_i]$ for a nonempty domain.

Source: the ATLAS roadmap page *Hall and overloaded intervals*; derived here. -/
theorem intervalCount_eq_card_hull_subset (domains : Fin p → List (Fin v)) (a b : Fin v) :
    intervalCount domains a b =
      (Finset.univ.filter fun i =>
        ∀ x, (∃ y ∈ domains i, ∃ z ∈ domains i, y ≤ x ∧ x ≤ z) → a ≤ x ∧ x ≤ b).card := by
  unfold intervalCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro h x ⟨y, hy, z, hz, hyx, hxz⟩
    exact ⟨(h y hy).1.trans hyx, hxz.trans (h z hz).2⟩
  · intro h x hx
    exact h x ⟨x, hx, x, hx, le_rfl, le_rfl⟩

/-- **The variables of a Hall interval use all its values.** For the domains $D_i$ of the
variables of an ALLDIFFERENT constraint and a Hall interval $[a, b]$ (`IsHallInterval`), let $f$
choose for each variable $i$ a value $f(i)$ in the hull of $D_i$ (a value between two values of
$D_i$), distinct variables getting distinct values. Then the values $f(i)$ of the variables $i$
whose domain is contained in $[a, b]$ are exactly the values of $[a, b]$.

Source: the ATLAS roadmap page *Hall and overloaded intervals*, after the remark on bound supports
of C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, *Decompositions of All
Different, Global Cardinality and Related Constraints*, IJCAI 2009 (not read; unverified); read in
arXiv:0905.3755v1, whose numbering and pages are used: Section 3, p. 2; proof derived here. -/
theorem image_eq_Icc_of_isHallInterval {domains : Fin p → List (Fin v)} {a b : Fin v}
    (hJ : IsHallInterval domains a b) {f : Fin p → Fin v}
    (hf : ∀ i, ∃ y ∈ domains i, ∃ z ∈ domains i, y ≤ f i ∧ f i ≤ z)
    (hinj : Function.Injective f) :
    (Finset.univ.filter fun i => ∀ x ∈ domains i, a ≤ x ∧ x ≤ b).image f = Finset.Icc a b := by
  have hsub : (Finset.univ.filter fun i => ∀ x ∈ domains i, a ≤ x ∧ x ≤ b).image f ⊆
      Finset.Icc a b := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨y, hy, z, hz, hyx, hxz⟩ := hf i
    exact Finset.mem_Icc.2 ⟨(hi y hy).1.trans hyx, hxz.trans (hi z hz).2⟩
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injective _ hinj, Fin.card_Icc]
  have h := hJ.2
  unfold intervalCount at h
  rw [h]
  omega

/-- **An overloaded interval admits no injective choice from the hulls.** For the domains $D_i$
of the variables of an ALLDIFFERENT constraint, if some interval $[a, b]$ is overloaded
(`IsOverloadedInterval`), then there is no choice of a value $f(i)$ in the hull of each $D_i$ (a
value between two values of $D_i$) with distinct values for distinct variables.

Source: the ATLAS roadmap page *Hall and overloaded intervals*, after the capacity constraints (2)
of C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, *Decompositions of All
Different, Global Cardinality and Related Constraints*, IJCAI 2009 (not read; unverified); read in
arXiv:0905.3755v1, whose numbering and pages are used: Section 3, p. 2; proof derived here. -/
theorem not_exists_of_isOverloadedInterval {domains : Fin p → List (Fin v)} {a b : Fin v}
    (hJ : IsOverloadedInterval domains a b) :
    ¬ ∃ f : Fin p → Fin v, (∀ i, ∃ y ∈ domains i, ∃ z ∈ domains i, y ≤ f i ∧ f i ≤ z) ∧
      Function.Injective f := by
  rintro ⟨f, hf, hinj⟩
  have hsub : (Finset.univ.filter fun i => ∀ x ∈ domains i, a ≤ x ∧ x ≤ b).image f ⊆
      Finset.Icc a b := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨y, hy, z, hz, hyx, hxz⟩ := hf i
    exact Finset.mem_Icc.2 ⟨(hi y hy).1.trans hyx, hxz.trans (hi z hz).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Fin.card_Icc] at hcard
  have h := hJ.2
  unfold intervalCount at h
  omega

end Cslib.Algorithms.Lean.AllDifferent
