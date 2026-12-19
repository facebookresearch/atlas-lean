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
open scoped Classical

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
    X j ⟶ ∐ (fun i : Fin N => X (e i)) :=
  if h : ∃ i : Fin N, e i = j then
    eqToHom (congrArg X h.choose_spec.symm) ≫ Sigma.ι _ h.choose
  else 0

/-- **The injection at an actual supported index.** It is the original
finite coproduct injection and contains no residual choice of index.

Source: derived here.
-/
@[simp]
include he in
lemma finiteSupportedCoproductInjection_image (i : Fin N) :
    finiteSupportedCoproductInjection X N e (e i) = Sigma.ι _ i := by
  have h : ∃ k : Fin N, e k = e i := ⟨i, rfl⟩
  have hc : h.choose = i := he h.choose_spec
  simp [finiteSupportedCoproductInjection, h, hc]

/-- **The zero injection outside support.** The formula is the literal
zero morphism from the original object at that index.

Source: derived here.
-/
lemma finiteSupportedCoproductInjection_not_image (j : J) (hj : ∀ i, e i ≠ j) :
    finiteSupportedCoproductInjection X N e j = 0 := by
  simp only [finiteSupportedCoproductInjection, dif_neg (by simpa using hj)]

/-- **The actual finitely supported cofan.** Its point is the original
finite coproduct; its full family of legs is the injection just defined.

Source: derived here.
-/
def finiteSupportedCoproductCofan : Cofan X :=
  Cofan.mk (∐ (fun i : Fin N => X (e i))) (finiteSupportedCoproductInjection X N e)

/-- **The cofan is colimiting.** The universal map is induced from the
original supported legs. At unsupported indices, the actual zero-object
hypothesis makes the required equality unique.

Source: derived here.
-/
include he in
def finiteSupportedCoproductIsColimit
    (hX : ∀ j : J, (∀ i : Fin N, e i ≠ j) → IsZero (X j)) :
    IsColimit (finiteSupportedCoproductCofan X N e) :=
  Cofan.IsColimit.mk _ (fun s => Sigma.desc (fun i : Fin N => s.inj (e i)))
    (fun s j => by
      by_cases hj : ∃ i : Fin N, e i = j
      · obtain ⟨i, rfl⟩ := hj
        simp [finiteSupportedCoproductCofan,
          finiteSupportedCoproductInjection_image X N e he]
      · exact (hX j (by simpa using hj)).eq_of_src _ _)
    (fun s f hf => by
      apply Sigma.hom_ext
      intro i
      simpa [finiteSupportedCoproductCofan,
        finiteSupportedCoproductInjection_image X N e he] using hf (e i))

/-- **Existence of the full supported coproduct.** Only the actual finite
coproduct and zero terms outside its specified support are required.

Source: derived here.
-/
include he in
def hasCoproductOfFiniteSupport
    (hX : ∀ j : J, (∀ i : Fin N, e i ≠ j) → IsZero (X j)) : HasCoproduct X :=
  HasColimit.mk ⟨finiteSupportedCoproductCofan X N e,
    finiteSupportedCoproductIsColimit X N e he hX⟩

/-- **The canonical full coproduct chart.** Any existing chosen full
coproduct is compared with the same actual finite cofan by its colimit
universal property.

Source: derived here.
-/
include he in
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
