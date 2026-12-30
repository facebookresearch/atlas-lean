/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.PruferBounded.Coordinates
import Mathlib.Tactic

/-!
# Comparing the marked classes for different exponent bounds
-/

public noncomputable section
open CategoryTheory CategoryTheory.Abelian AddCommGroup
universe w
namespace AddCommGrpCat.PruferBounded
variable (p r k : ℕ) [Fact p.Prime]

private abbrev reduceKernel : of (ZMod (p ^ (r + k))) ⟶ of (ZMod (p ^ r)) :=
  ofHom (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right r k)) (ZMod (p ^ r))).toAddMonoidHom

private def lowerRow : sequenceRow p (r + k) ⟶ sequenceRow p r where
  τ₁ := reduceKernel p r k
  τ₂ := p ^ k • 𝟙 _
  τ₃ := 𝟙 _
  comm₁₂ := by
    apply ConcreteCategory.hom_ext; intro z
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective z
    apply Subtype.ext
    change ((sequenceRow p r).f ((ZMod.castHom (pow_dvd_pow p (Nat.le_add_right r k))
      (ZMod (p ^ r))) (j : ZMod (p ^ (r + k))))).val =
      p ^ k • ((sequenceRow p (r + k)).f (j : ZMod (p ^ (r + k)))).val
    rw [map_intCast, left_value, left_value, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow]
    apply congrArg (fun a : ℚ => (a : AddCircle (1 : ℚ)))
    rw [pow_add]; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne p)]
  comm₂₃ := by
    apply ConcreteCategory.hom_ext; intro x
    change p ^ r • (p ^ k • x) = p ^ (r + k) • x
    rw [← mul_smul, pow_add]

variable [HasExt.{w} AddCommGrpCat.{0}]

/-- **Reduction of the cyclic kernel carries the larger multiplication class to the smaller.**
For the Prüfer $p$-group, push the multiplication-by-$p^{r+k}$ extension along ordinary
reduction $\mathbb Z/p^{r+k}\to\mathbb Z/p^r$. The result is the multiplication-by-$p^r$
extension, with no additional scalar. The map on the middle groups is multiplication by
$p^k$ and the map on the quotient groups is the identity.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 6, printed p. 320, for Ext with prime coefficients. Compatibility of the
marked classes under reduction is derived here. -/
lemma push_reduction : push.{w} p (r + k) _ (ofHom (ZMod.castHom
    (pow_dvd_pow p (Nat.le_add_right r k)) (ZMod (p ^ r))).toAddMonoidHom) =
    (shortExact p r).extClass := by
  have h := (shortExact p (r + k)).extClass_naturality (shortExact p r) (lowerRow p r k)
  rw [push_apply]; exact h.trans (Ext.mk₀_id_comp _)

/-- **Increasing the chosen exponent bound does not change a Prüfer extension coordinate.**
If $p^r$ kills the coefficient group $B$, use either $p^r$ or $p^{r+k}$ to read an
extension of the Prüfer $p$-group by $B$. The resulting elements of $B$ are equal.
This compares two constructions, not merely the orders of their images.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 6, printed p. 320, for the prime-coefficient calculation. Independence of
the larger exponent bound is derived here. -/
lemma bound_independent (B : AddCommGrpCat.{0}) (hr : ∀ b : B, p ^ r • b = 0)
    (hs : ∀ b : B, p ^ (r + k) • b = 0)
    (x : Ext.{w} (of (primaryComponent (AddCircle (1 : ℚ)) p)) B 1) :
    boundedEquiv p (r + k) B hs x = boundedEquiv p r B hr x := by
  obtain ⟨f, rfl⟩ := (bijective_push p r B hr).surjective x
  have e : push p (r + k) B (reduceKernel p r k ≫ f) = push.{w} p r B f := by
    rw [← push_natural, push_reduction, push_apply]
  rw [← e, read_push, e, read_push]
  exact congrArg f (map_one (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right r k)) (ZMod (p ^ r))))

end AddCommGrpCat.PruferBounded
