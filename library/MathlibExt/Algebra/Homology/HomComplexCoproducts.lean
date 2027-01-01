/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Homogeneous cochains out of coproducts

Let D be preadditive and let K be a family of integer cochain complexes, indexed by an
arbitrary type J, whose coproduct exists in each degree. Homogeneous cochains of any integer
degree from the coproduct of K to T are determined by their restrictions along the coproduct
injections. The cochains need not be closed or commute with differentials. The case where D has
all J-indexed coproducts is a special case.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex.Cochain

universe w v u

variable {D : Type u} [Category.{v} D] [Preadditive D]
variable {J : Type w}

/-- Let D be preadditive, K : J → CochainComplex D ℤ a family whose coproduct exists in each
degree (for example, when D has J-indexed coproducts), T an integer cochain complex, and d ∈ ℤ.
If homogeneous cochains x,y : ⨁_{j∈J} K_j → T of degree d satisfy x ∘ ι_j = y ∘ ι_j for every
coproduct injection ι_j, then x = y. The restrictions use the degree-zero cochains associated to
the injections; neither x nor y is required to be a cocycle. -/
theorem ext_of_precomp_sigma_ι
    {K : J → CochainComplex D ℤ}
    [∀ p, HasColimit (Discrete.functor K ⋙ HomologicalComplex.eval D (ComplexShape.up ℤ) p)]
    {T : CochainComplex D ℤ} {d : ℤ}
    (x y : Cochain (∐ K) T d)
    (h : ∀ j, (ofHom (Sigma.ι K j)).comp x (zero_add d) =
      (ofHom (Sigma.ι K j)).comp y (zero_add d)) :
    x = y := by
  apply Cochain.ext
  intro p q hpq
  let E := HomologicalComplex.eval D (ComplexShape.up ℤ) p
  have : HasCoproduct fun j => E.obj (K j) :=
    hasColimit_of_iso (Discrete.natIso (fun _ => Iso.refl _) :
      Discrete.functor (fun j => E.obj (K j)) ≅ Discrete.functor K ⋙ E)
  apply (cancel_epi (PreservesCoproduct.iso E K).inv).mp
  apply Sigma.hom_ext
  intro j
  simpa only [E, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison_assoc,
    HomologicalComplex.eval_map, zero_cochain_comp_v, ofHom_v] using
    congr_v (h j) p q hpq

end CochainComplex.HomComplex.Cochain

end
