/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.EndCoefficientPowers

/-!
# Actual eventually periodic coefficient deviations

A native end-ring relation e^(p+q)=e^p propagates to every exponent above p.
The actual coefficient difference p_(n+q)-p_n consequently vanishes there.
Its existing finite-projective coefficient support lies in the strict initial
interval n<p, even when the raw powers remain nonzero indefinitely.

The deviation uses the two original powers and native subtraction. No
piecewise family, expected finite support, or unearned exact boundary is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.FunctorFamily

universe uC vC uE vE uR vM

namespace MathlibExt.EndCoefficient

variable {C : Type uC} [Category.{vC} C]
  {E : Type uE} [Category.{vE} E] [Preadditive E] {F : C ⥤ E}

/-- **The original periodicity-deviation coefficient family.**
For a period \(q\), the actual coefficient is
\(d_n=(e^{n+q}).asHom-(e^n).asHom\).

**Context.** The family consists of actual native end-ring powers of
the same coefficient functor; no periodicity or finite-support hypothesis
is required to define it.

Source: derived here. -/
def deviationFamily (e : End F) (q n : ℕ) : F ⟶ F :=
  powerFamily e (n + q) - powerFamily e n

/-- **The actual deviation vanishes at every propagated periodic exponent.**
From \(e^{p+q}=e^p\) and \(p\le n\), one obtains \(d_n=0\).

**Context.** The proof uses the actual end-ring relation and native
coefficient subtraction, rather than a desired vanishing outcome.

Source: derived here. -/
theorem deviationFamily_zero_above (e : End F) (p q n : ℕ)
    (hpq : e ^ (p + q) = e ^ p) (hn : p ≤ n) : deviationFamily e q n = 0 := by
  change (e ^ (n + q)).asHom - (e ^ n).asHom = 0
  rw [MathlibExt.EndHom.power_periodic_above e p q n hpq hn, sub_self]

/-- **A zero period has zero original deviation in every degree.**
For \(q=0\), one has \(d_n=0\) for every \(n\).

**Context.** The actual two exponent terms are equal by native natural
number addition; this includes the degenerate-period case.

Source: derived here. -/
@[simp] theorem deviationFamily_period_zero (e : End F) (n : ℕ) :
    deviationFamily e 0 n = 0 := by
  change (e ^ (n + 0)).asHom - (e ^ n).asHom = 0
  rw [Nat.add_zero, sub_self]

section FiniteProjective

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {G : ModuleCat.{vM} R ⥤ E} [G.Additive]

local instance constantFamilyAdditive : ∀ n : ℕ, ((fun _ : ℕ => G) n).Additive :=
  fun _ => inferInstance

/-- **Actual periodic-deviation support is bounded by the first periodic exponent.**
If \(e^{p+q}=e^p\), the existing finite-projective support of \((d_n)\)
is contained in \(\{n\mid n<p\}\).

**Context.** The coefficient functor is additive over an arbitrary small
ring. Support retains actual nonzero finite-projective component witnesses;
no nonzero boundary or finite-support conclusion is an input premise.

Source: derived here. -/
theorem finiteProjective_deviation_support_subset (e : End G) (p q : ℕ)
    (hpq : e ^ (p + q) = e ^ p) :
    finiteProjectiveCoefficientNonzeroSupport (fun _ : ℕ => G) (fun _ : ℕ => G)
      (deviationFamily e q) ⊆ {n | n < p} := by
  intro n hn
  by_contra hnp
  have hz := deviationFamily_zero_above e p q n hpq (Nat.le_of_not_gt hnp)
  rcases hn with ⟨M, hfin, hproj, hne⟩
  exact hne (by rw [hz] <;> rfl)

end FiniteProjective

end MathlibExt.EndCoefficient
