/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Coproducts with specified finite support

A family $X_j$ whose nonzero terms lie in the image of an injection
$e:\operatorname{Fin}(N)\to J$ has the same coproduct as the finite family
$X_{e(i)}$. The cofan below uses the original finite injections at supported
indices and the zero map at every other index. Its colimit proof requires
only the finite coproduct and the actual zero objects outside the support.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {J : Type w} (X : J → C) (N : ℕ) (e : Fin N → J) (he : Function.Injective e)
variable [HasCoproduct (fun i : Fin N => X (e i))]

/-- **The original finitely supported injection.** At $j=e(i)$ it is the
finite coproduct injection, transported by the actual equality of indices;
outside the support it is zero.

Source: derived here.
-/
def finiteSupportedCoproductInjection (j : J) :
    X j ⟶ ∐ (fun i : Fin N => X (e i)) := by
  classical
  exact if h : ∃ i : Fin N, e i = j then
    eqToHom (congrArg X h.choose_spec.symm) ≫ Sigma.ι (fun i : Fin N => X (e i)) h.choose
  else 0

include he in
/-- **The injection at an actual supported index.** It is the original
finite coproduct injection and contains no residual choice of index.

Source: derived here.
-/
@[simp]
lemma finiteSupportedCoproductInjection_image (i : Fin N) :
    finiteSupportedCoproductInjection X N e (e i) = Sigma.ι (fun k : Fin N => X (e k)) i := by
  classical
  let Y : Fin N → C := fun k => X (e k)
  have h : ∃ k : Fin N, e k = e i := ⟨i, rfl⟩
  have hc : h.choose = i := he h.choose_spec
  have hι (k : Fin N) (hk : k = i) :
      eqToHom (congrArg Y hk.symm) ≫ Sigma.ι Y k = Sigma.ι Y i := by
    subst k
    simp only [eqToHom_refl, Category.id_comp]
  simp only [finiteSupportedCoproductInjection, dite_eq_left h]
  exact hι h.choose hc

/-- **The zero injection outside support.** The formula is the literal
zero morphism from the original object at that index.

Source: derived here.
-/
lemma finiteSupportedCoproductInjection_not_image (j : J) (hj : ∀ i, e i ≠ j) :
    finiteSupportedCoproductInjection X N e j = 0 := by
  classical
  have h : ¬ ∃ i : Fin N, e i = j := fun ⟨i, hi⟩ => hj i hi
  simp only [finiteSupportedCoproductInjection, dite_eq_right h]

/-- **The actual finitely supported cofan.** Its point is the original
finite coproduct; its full family of legs is the injection just defined.

Source: derived here.
-/
def finiteSupportedCoproductCofan : Cofan X :=
  Cofan.mk (∐ (fun i : Fin N => X (e i))) (finiteSupportedCoproductInjection X N e)

include he in
/-- **The cofan is colimiting.** The universal map is induced from the
original supported legs. At unsupported indices, the actual zero-object
hypothesis makes the required equality unique.

Source: derived here.
-/
def finiteSupportedCoproductIsColimit
    (hX : ∀ j : J, (∀ i : Fin N, e i ≠ j) → IsZero (X j)) :
    IsColimit (finiteSupportedCoproductCofan X N e) := by
  classical
  let Y : Fin N → C := fun i => X (e i)
  refine Cofan.IsColimit.mk (finiteSupportedCoproductCofan X N e)
    (fun s => Sigma.desc (f := Y) (fun i : Fin N => s.inj (e i))) ?_ ?_
  · intro s j
    by_cases hj : ∃ i : Fin N, e i = j
    · obtain ⟨i, rfl⟩ := hj
      let d (k : Fin N) : Y k ⟶ s.pt := s.inj (e k)
      change finiteSupportedCoproductInjection X N e (e i) ≫ Sigma.desc d = d i
      exact (congrArg (fun f => f ≫ Sigma.desc d)
        (finiteSupportedCoproductInjection_image X N e he i)).trans (Sigma.ι_comp_desc d i)
    · exact (hX j (fun i hi => hj ⟨i, hi⟩)).eq_of_src _ _
  · intro s f hf
    let d (i : Fin N) : Y i ⟶ s.pt := s.inj (e i)
    let g : (∐ Y) ⟶ s.pt := f
    change g = Sigma.desc d
    refine Sigma.hom_ext (f := Y) g (Sigma.desc d) ?_
    intro i
    have h : finiteSupportedCoproductInjection X N e (e i) ≫ g = d i := by
      exact hf (e i)
    have hi : Sigma.ι Y i ≫ g = d i :=
      (congrArg (fun k => k ≫ g) (finiteSupportedCoproductInjection_image X N e he i)).symm.trans h
    exact hi.trans (Sigma.ι_comp_desc d i).symm

include he in
/-- **Existence of the full supported coproduct.** Only the actual finite
coproduct and zero terms outside its specified support are required.

Source: derived here.
-/
def hasCoproductOfFiniteSupport
    (hX : ∀ j : J, (∀ i : Fin N, e i ≠ j) → IsZero (X j)) : HasCoproduct X :=
  HasColimit.mk ⟨finiteSupportedCoproductCofan X N e,
    finiteSupportedCoproductIsColimit X N e he hX⟩

include he in
/-- **The canonical full coproduct chart.** Any existing chosen full
coproduct is compared with the same actual finite cofan by its colimit
universal property.

Source: derived here.
-/
def finiteSupportedCoproductIso [HasCoproduct X]
    (hX : ∀ j : J, (∀ i : Fin N, e i ≠ j) → IsZero (X j)) :
    (∐ X) ≅ ∐ (fun i : Fin N => X (e i)) :=
  colimit.isoColimitCocone ⟨finiteSupportedCoproductCofan X N e,
    finiteSupportedCoproductIsColimit X N e he hX⟩

/-- **The original full coproduct leg.** Through the chart it is the
original supported injection, including the actual equality transport.

Source: derived here.
-/
@[reassoc]
lemma finiteSupportedCoproductIso_injection [HasCoproduct X]
    (hX : ∀ j : J, (∀ i : Fin N, e i ≠ j) → IsZero (X j)) (j : J) :
    Sigma.ι X j ≫ (finiteSupportedCoproductIso X N e he hX).hom =
      finiteSupportedCoproductInjection X N e j :=
  colimit.isoColimitCocone_ι_hom _ _

end CategoryTheory.Limits
