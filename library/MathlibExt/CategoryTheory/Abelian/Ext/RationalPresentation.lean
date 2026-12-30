/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Divisible.RationalPresentation.Quotient
public import MathlibExt.CategoryTheory.Abelian.Ext.FiniteCyclic
public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Tactic

/-!
# Rational presentations and the coefficient argument of Ext
-/

public noncomputable section
open CategoryTheory CategoryTheory.Abelian
namespace AddCommGroup.RationalPresentation
universe u w

lemma divisible_iff_multiples (G : Type*) [AddCommGroup G] : Nonempty (DivisibleBy G ℤ) ↔
    ∀ n : ℕ, 1 < n → Function.Surjective (fun g : G => n • g) := by
  constructor
  · rintro ⟨_⟩ n hn
    let _ := AddGroup.divisibleByNatOfDivisibleByInt G
    exact DivisibleBy.surjective_smul G ℕ (by omega)
  · intro h
    let _ := divisibleByOfSMulRightSurj G ℕ fun {n} hn => by
      by_cases e : n = 1
      · subst n; intro x; exact ⟨x, one_smul _ _⟩
      · exact h n (by omega)
    exact ⟨AddGroup.divisibleByIntOfDivisibleByNat G⟩

/-- **A direct-sum presentation by rationals makes the coefficient Ext group vanish.**
Suppose the abelian group $G$ is a quotient of a direct sum of copies of $\mathbb Q$.
For every abelian group $A$, the first extension group $\operatorname{Ext}^1(A,G)$ is
zero. It is the second argument, not the first, that has the rational presentation.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 4, printed p. 320. -/
theorem ext_zero_of_presentation {G : Type u} [AddCommGroup G] [HasExt.{w} AddCommGrpCat.{u}]
    (h : ∃ (ι : Type u) (N : AddSubgroup (ι →₀ ℚ)), Nonempty (((ι →₀ ℚ) ⧸ N) ≃+ G))
    (A : AddCommGrpCat.{u}) : Subsingleton (Ext.{w} A (AddCommGrpCat.of G) 1) := by
  let _ := (divisible_iff_quotient.mpr h).some
  let _ := AddCommGrpCat.injective_of_divisible G
  exact Ext.subsingleton_of_injective _ _ 0

/-- **Finite cyclic first arguments detect divisibility of the coefficient group.**
An abelian group $G$ is divisible exactly when $\operatorname{Ext}^1(\mathbb Z/n,G)$
vanishes for every integer $n>1$. In particular these cyclic tests suffice for the
existence of an additive presentation of $G$ by a direct sum of rationals.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 4, printed p. 320, for the presentation and Ext vanishing. The converse test
uses the finite cyclic calculation in §3.1 following Theorem 3.2, printed pp. 195–196. -/
lemma cyclic_test (G : AddCommGrpCat.{0}) [HasExt.{w} AddCommGrpCat.{0}] :
    Nonempty (DivisibleBy G ℤ) ↔
      ∀ n : ℕ, 1 < n → Subsingleton (Ext.{w} (AddCommGrpCat.of (ZMod n)) G 1) := by
  rw [divisible_iff_multiples]; apply forall_congr'; intro n; apply forall_congr'; intro hn
  let e := AddCommGrpCat.extOneZModEquivQuotient.{w} n (by omega) G
  rw [e.toEquiv.subsingleton_congr]
  rw [QuotientAddGroup.subsingleton_iff, AddMonoidHom.range_eq_top]; rfl

end AddCommGroup.RationalPresentation
