/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.PruferBounded.Sequence
public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectivePresentation
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Tactic

/-!
# The connecting map with bounded coefficients
-/

public noncomputable section
open CategoryTheory CategoryTheory.Abelian AddCommGroup
universe w
namespace AddCommGrpCat.PruferBounded
variable (p r : ℕ) [Fact p.Prime] (B : AddCommGrpCat.{0})

lemma hom_eq_zero (hB : ∀ b : B, p ^ r • b = 0)
    (f : of (primaryComponent (AddCircle (1 : ℚ)) p) ⟶ B) : f = 0 := by
  apply ConcreteCategory.hom_ext; intro x
  obtain ⟨y, hy⟩ := multiply_surjective p r x
  change p ^ r • y = x at hy
  rw [← hy]; exact (f.hom.map_nsmul _ _).trans (hB _)

variable [HasExt.{w} AddCommGrpCat.{0}]

private lemma source_mult {A : AddCommGrpCat.{0}} (x : Ext.{w} A B 1) (n : ℕ) :
    (Ext.mk₀ (n • 𝟙 A)).comp x (zero_add 1) = n • x := by
  change x.postcomp A (zero_add 1) (Ext.addEquiv₀.symm (n • 𝟙 A)) = _
  rw [map_nsmul, map_nsmul, Ext.addEquiv₀_symm_apply]; simp [Ext.postcomp]

private lemma target_mult {A : AddCommGrpCat.{0}} (x : Ext.{w} A B 1) (n : ℕ) :
    x.comp (Ext.mk₀ (n • 𝟙 B)) (add_zero 1) = n • x := by
  change x.precomp B (add_zero 1) (Ext.addEquiv₀.symm (n • 𝟙 B)) = _
  rw [map_nsmul, map_nsmul, Ext.addEquiv₀_symm_apply]; simp [Ext.precomp]

omit [Fact p.Prime] in
private lemma killed_ext {A : AddCommGrpCat.{0}} (hB : ∀ b : B, p ^ r • b = 0)
    (x : Ext.{w} A B 1) : p ^ r • x = 0 := by
  have hz : p ^ r • 𝟙 B = 0 := by apply ConcreteCategory.hom_ext; exact hB
  rw [← target_mult B x, hz, Ext.mk₀_zero, Ext.comp_zero]

/-- **Pushing out the Prüfer multiplication extension gives the connecting map.**
For an abelian coefficient group $B$, push the multiplication-by-$p^r$ extension of the
Prüfer group along a homomorphism $\mathbb Z/p^r\to B$. This is the degree-zero to degree-one
connecting homomorphism for Ext in its first argument, with $B$ fixed.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 6, printed p. 320, for the prime-coefficient Ext calculation. The pushout
normalization and the more general connecting map are derived here. -/
def push : (of (ZMod (p ^ r)) ⟶ B) →+
    Ext.{w} (of (primaryComponent (AddCircle (1 : ℚ)) p)) B 1 :=
  ((shortExact p r).extPresentationSequence B).g.hom.comp Ext.addEquiv₀.symm.toAddMonoidHom

lemma push_apply (f : of (ZMod (p ^ r)) ⟶ B) : push p r B f =
    (shortExact p r).extClass.comp (Ext.mk₀ f) (add_zero 1) := by rfl

/-- **For coefficients killed by the kernel order, every Prüfer extension is one unique pushout.**
Suppose $p^r B=0$. Then pushing out the multiplication-by-$p^r$ extension gives a bijection
from homomorphisms $\mathbb Z/p^r\to B$ to extension classes of the Prüfer group by $B$.
There is no finiteness assumption on $B$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 6, printed p. 320, for $B=\mathbb Z/p$. The bounded-coefficient statement and
pushout description are derived here. -/
lemma bijective_push (hB : ∀ b : B, p ^ r • b = 0) : Function.Bijective (push.{w} p r B) := by
  constructor
  · rw [injective_iff_map_eq_zero]; intro f hf
    rw [push_apply, (shortExact p r).extClass_comp_mk₀_eq_zero_iff] at hf
    obtain ⟨v, hv⟩ := hf
    rw [hom_eq_zero p r B hB v, CategoryTheory.Limits.comp_zero] at hv
    exact hv.symm
  · intro x
    have he : (Ext.mk₀ (sequenceRow p r).g).comp x (zero_add 1) = 0 :=
      (source_mult B x (p ^ r)).trans (killed_ext p r B hB x)
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ (shortExact p r) B x he (add_zero 1)
    exact ⟨Ext.addEquiv₀ y, (by rw [push_apply, Ext.mk₀_addEquiv₀_apply]; exact hy)⟩

lemma push_natural {B D : AddCommGrpCat.{0}} (f : of (ZMod (p ^ r)) ⟶ B) (g : B ⟶ D) :
    (push.{w} p r B f).comp (Ext.mk₀ g) (add_zero 1) = push p r D (f ≫ g) := by
  rw [push_apply, push_apply, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

end AddCommGrpCat.PruferBounded
