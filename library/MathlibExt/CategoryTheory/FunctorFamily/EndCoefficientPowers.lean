/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomFunctorTransport
public import MathlibExt.CategoryTheory.FunctorFamily.FiniteProjectiveCoefficientZeroProfiles

/-!
# Native end-ring powers of actual coefficient transformations

An endomorphism of an additive coefficient functor has its native End-ring
powers. Component evaluation and target whiskering preserve those powers by
their canonical End-ring maps. A proved nilpotent coefficient gives actual
uniform zero components above its exponent. The existing finite-projective
coefficient support therefore lies in the strict initial interval.

The end-ring order, source modules, and coefficient maps are retained. No
manual piecewise family replaces the original powers and no scalar-linear
functor over an arbitrary noncommutative source ring is postulated.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.FunctorFamily

universe uC vC uE vE uD vD uR vM

namespace MathlibExt.EndCoefficient

variable {C : Type uC} [Category.{vC} C]
  {E : Type uE} [Category.{vE} E] [Preadditive E] {F : C ⥤ E}

/-- **The actual coefficient power family uses the native end-ring powers.**
For \(e\in\operatorname{End}(F)\), the family is \(p_n=(e^n).asHom:F\Rightarrow F\).

**Context.** The preadditive target supplies the native coefficient end ring;
the definition does not assume nilpotency or change any coefficient maps.

Source: derived here. -/
def powerFamily (e : End F) (n : ℕ) : F ⟶ F := (e ^ n).asHom

/-- **The actual zeroth coefficient power is the identity transformation.**
One has \(p_0=1_F\), with the native coefficient end-ring identity.

Source: derived here. -/
@[simp] theorem powerFamily_zero (e : End F) : powerFamily e 0 = 𝟙 F := rfl

/-- **A successor coefficient power retains native end-ring order.**
One has \(p_{n+1}=e.asHom\gg p_n\), because native end-ring
multiplication reverses categorical composition.

Source: derived here. -/
theorem powerFamily_succ (e : End F) (n : ℕ) :
    powerFamily e (n + 1) = e.asHom ≫ powerFamily e n := by
  change (e ^ (n + 1)).asHom = _
  rw [pow_succ] <;>
    rfl

/-- **Actual component evaluation preserves all coefficient end powers.**
At \(X\), the component \((p_n)_X\) equals the \(n\)-th power of
the actual evaluated native endomorphism of \(F(X)\).

**Context.** The native evaluation functor is additive; its actual End
monoid map preserves powers without a new comparison factory.

Source: derived here. -/
theorem powerFamily_app (e : End F) (n : ℕ) (X : C) :
    (powerFamily e n).app X =
      ((((evaluation C E).obj X).mapEnd e) ^ n).asHom := by
  exact MathlibExt.EndHom.mapEnd_pow_asHom ((evaluation C E).obj X) e n

/-- **A proved nilpotent coefficient kills all actual higher powers.**
If \(e^k=0\) and \(k\le n\), then \(p_n=0\) as a whole
original coefficient natural transformation.

**Context.** The actual algebraic nilpotency equation is given; ordinary
native end-ring power multiplication proves the higher zero result.

Source: derived here. -/
theorem powerFamily_zero_of_nilpotent_bound (e : End F) (k n : ℕ)
    (hk : e ^ k = 0) (hn : k ≤ n) : powerFamily e n = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  change (e ^ (k + j)).asHom = 0
  rw [pow_add, hk, zero_mul] <;>
    rfl

section FiniteProjective

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {G : ModuleCat.{vM} R ⥤ E} [G.Additive]

local instance constantFamilyAdditive : ∀ n : ℕ, ((fun _ : ℕ => G) n).Additive :=
  fun _ => inferInstance

/-- **Actual nilpotent coefficient support is bounded by its exponent.**
If \(e^k=0\), the existing finite-projective coefficient support of
\((p_n)\) is contained in \(\{n\mid n<k\}\).

**Context.** \(G\) is additive over an arbitrary small ring. The actual
support still contains finite-projective source witnesses and is not replaced
by a chosen support or bound outcome.

Source: derived here. -/
theorem finiteProjective_power_support_subset (e : End G) (k : ℕ) (hk : e ^ k = 0) :
    finiteProjectiveCoefficientNonzeroSupport (fun _ : ℕ => G) (fun _ : ℕ => G)
      (powerFamily e) ⊆ {n | n < k} := by
  intro n hn
  by_contra hnk
  have hz := powerFamily_zero_of_nilpotent_bound e k n hk (Nat.le_of_not_gt hnk)
  rcases hn with ⟨M, hfin, hproj, hne⟩
  exact hne (by rw [hz] <;> rfl)

end FiniteProjective

end MathlibExt.EndCoefficient
