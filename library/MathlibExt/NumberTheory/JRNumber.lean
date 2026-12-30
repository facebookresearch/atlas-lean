/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# The JR-number of a set of totally real algebraic numbers

A complex number is a totally real algebraic number when it is algebraic over `ℚ` and every root
in `ℂ` of its minimal polynomial over `ℚ`, that is, every conjugate of it, is real. For a real
number `t`, `ConjugatesInIoo α t`, written `0 ≪ α ≪ t`, says that `α` is algebraic over `ℚ` and
that every conjugate of `α` is a real number in the open interval `(0, t)`. For a set `X` of
complex numbers, `jrSlice X t` is the set of the elements `α` of `X` with `0 ≪ α ≪ t`, and the
JR-number `jrNumber X` is the infimum, in the extended real numbers, of the real numbers `t` for
which `jrSlice X t` is infinite, and `⊤` when there is none. The JR-number is an attained minimum
when it is a real number `t` for which `jrSlice X t` is infinite.

## Main definitions

- `IsTotallyRealAlgebraic`, `ConjugatesInIoo`, `jrSlice`, `jrNumber`, `IsAttainedMinimum`.

## Main results

- `ConjugatesInIoo.isTotallyRealAlgebraic`: a complex number with `0 ≪ α ≪ t` is totally real.
- `isTotallyRealAlgebraic_iff`, `conjugatesInIoo_iff`, `mem_jrSlice`, `jrNumber_eq`,
  `isAttainedMinimum_iff`: the definitions unfolded, for use in other modules.

## References

* C. Springer, *Definability and decidability for rings of integers in totally imaginary
  fields*, Bull. Lond. Math. Soc. 56 (2024), 306–318 (not read; unverified); read in
  arXiv:2207.00140v3, whose numbering and pages are used: Section 1.1, Section 4.1
  (Definition 4.2) and Section 4.2 (Theorem 4.4).
-/

public section

set_option autoImplicit false

namespace MathlibExt.NumberTheory.JRNumber

open Polynomial

/-- **Totally real algebraic numbers.** A complex number $\alpha$ is a totally real algebraic
number when it is algebraic over $\mathbb Q$ and every root in $\mathbb C$ of its minimal
polynomial over $\mathbb Q$, that is, every conjugate of $\alpha$, is a real number.

Source: C. Springer, *Definability and decidability for rings of integers in totally imaginary
fields*, Bull. Lond. Math. Soc. 56 (2024), 306–318 (not read; unverified); read in
arXiv:2207.00140v3, whose numbering and pages are used: Section 1.1 (p. 1). -/
def IsTotallyRealAlgebraic (α : ℂ) : Prop :=
  IsAlgebraic ℚ α ∧ ∀ z ∈ (minpoly ℚ α).rootSet ℂ, z.im = 0

/-- **Conjugates in an open interval.** For a complex number $\alpha$ and a real number $t$, we
write $0 \ll \alpha \ll t$ when $\alpha$ is algebraic over $\mathbb Q$ and every conjugate of
$\alpha$, a root in $\mathbb C$ of its minimal polynomial over $\mathbb Q$, is a real number in the
open interval $(0, t)$. The source defines this for totally real $\alpha$; by
`ConjugatesInIoo.isTotallyRealAlgebraic`, a complex number with $0 \ll \alpha \ll t$ is totally
real.

Source: C. Springer, *Definability and decidability for rings of integers in totally imaginary
fields*, Bull. Lond. Math. Soc. 56 (2024), 306–318 (not read; unverified); read in
arXiv:2207.00140v3, whose numbering and pages are used: Section 4.1, Definition 4.2 (p. 8). -/
def ConjugatesInIoo (α : ℂ) (t : ℝ) : Prop :=
  IsAlgebraic ℚ α ∧ ∀ z ∈ (minpoly ℚ α).rootSet ℂ, ∃ r ∈ Set.Ioo (0 : ℝ) t, z = r

/-- **The slices of a set.** For a set $X$ of complex numbers and a real number $t$, the slice
$X_t$ is the set of the elements $\alpha$ of $X$ with $0 \ll \alpha \ll t$.

Source: C. Springer, *Definability and decidability for rings of integers in totally imaginary
fields*, Bull. Lond. Math. Soc. 56 (2024), 306–318 (not read; unverified); read in
arXiv:2207.00140v3, whose numbering and pages are used: Section 4.1, Definition 4.2 (p. 8). -/
def jrSlice (X : Set ℂ) (t : ℝ) : Set ℂ :=
  {α | α ∈ X ∧ ConjugatesInIoo α t}

/-- **The JR-number.** For a set $X$ of complex numbers, the JR-number $\mathrm{JR}(X)$ is the
infimum, in the extended real numbers, of the real numbers $t$ for which the slice $X_t$ is
infinite; it is $\top$, that is $\infty$, when no slice $X_t$ is infinite. The source defines it
for sets of totally real algebraic numbers; by `ConjugatesInIoo.isTotallyRealAlgebraic`, every
element of a slice is totally real.

Source: C. Springer, *Definability and decidability for rings of integers in totally imaginary
fields*, Bull. Lond. Math. Soc. 56 (2024), 306–318 (not read; unverified); read in
arXiv:2207.00140v3, whose numbering and pages are used: Section 4.1, Definition 4.2 (p. 8). -/
noncomputable def jrNumber (X : Set ℂ) : EReal :=
  ⨅ (t : ℝ) (_ : (jrSlice X t).Infinite), (t : EReal)

/-- **Attained minimum.** The JR-number of a set $X$ of complex numbers is an attained minimum
when it is a real number $t$ for which the slice $X_t$ is infinite.

Source: as defined on the ATLAS roadmap page *The JR-number of a set of totally real algebraic
numbers*, after C. Springer, *Definability and decidability for rings of integers in totally
imaginary fields*, Bull. Lond. Math. Soc. 56 (2024), 306–318 (not read; unverified); read in
arXiv:2207.00140v3, whose numbering and pages are used: Section 4.1, the paragraph after
Definition 4.2 ("a minimum", p. 8), and Section 4.2, Theorem 4.4 ("an attained minimum",
p. 9), where only these phrases appear. -/
def IsAttainedMinimum (X : Set ℂ) : Prop :=
  ∃ t : ℝ, jrNumber X = t ∧ (jrSlice X t).Infinite

/-- **Numbers with conjugates in an interval are totally real.** If $\alpha$ is a complex number
and $t$ a real number with $0 \ll \alpha \ll t$, then $\alpha$ is a totally real algebraic number.

Source: derived here. -/
theorem ConjugatesInIoo.isTotallyRealAlgebraic {α : ℂ} {t : ℝ} (h : ConjugatesInIoo α t) :
    IsTotallyRealAlgebraic α := by
  refine ⟨h.1, fun z hz => ?_⟩
  obtain ⟨r, -, rfl⟩ := h.2 z hz
  simp

/-- **Unfolding total reality.** A complex number $\alpha$ is a totally real algebraic number
exactly when it is algebraic over $\mathbb Q$ and every root in $\mathbb C$ of its minimal
polynomial over $\mathbb Q$ has imaginary part $0$.

Source: derived here. -/
theorem isTotallyRealAlgebraic_iff (α : ℂ) :
    IsTotallyRealAlgebraic α ↔ IsAlgebraic ℚ α ∧ ∀ z ∈ (minpoly ℚ α).rootSet ℂ, z.im = 0 :=
  Iff.rfl

/-- **Unfolding conjugates in an interval.** For a complex number $\alpha$ and a real number $t$,
$0 \ll \alpha \ll t$ holds exactly when $\alpha$ is algebraic over $\mathbb Q$ and every root in
$\mathbb C$ of its minimal polynomial over $\mathbb Q$ is a real number in $(0, t)$.

Source: derived here. -/
theorem conjugatesInIoo_iff (α : ℂ) (t : ℝ) :
    ConjugatesInIoo α t ↔
      IsAlgebraic ℚ α ∧ ∀ z ∈ (minpoly ℚ α).rootSet ℂ, ∃ r ∈ Set.Ioo (0 : ℝ) t, z = r :=
  Iff.rfl

/-- **Membership in a slice.** A complex number $\alpha$ lies in the slice $X_t$ of a set $X$
exactly when $\alpha \in X$ and $0 \ll \alpha \ll t$.

Source: derived here. -/
theorem mem_jrSlice {X : Set ℂ} {t : ℝ} {α : ℂ} :
    α ∈ jrSlice X t ↔ α ∈ X ∧ ConjugatesInIoo α t :=
  Iff.rfl

/-- **Unfolding the JR-number.** The JR-number of a set $X$ of complex numbers is the infimum, in
the extended real numbers, of the real numbers $t$ for which the slice $X_t$ is infinite.

Source: derived here. -/
theorem jrNumber_eq (X : Set ℂ) :
    jrNumber X = ⨅ (t : ℝ) (_ : (jrSlice X t).Infinite), (t : EReal) := by
  rw [jrNumber]

/-- **Unfolding attained minima.** The JR-number of a set $X$ of complex numbers is an attained
minimum exactly when it equals a real number $t$ for which the slice $X_t$ is infinite.

Source: derived here. -/
theorem isAttainedMinimum_iff (X : Set ℂ) :
    IsAttainedMinimum X ↔ ∃ t : ℝ, jrNumber X = t ∧ (jrSlice X t).Infinite :=
  Iff.rfl

end MathlibExt.NumberTheory.JRNumber
