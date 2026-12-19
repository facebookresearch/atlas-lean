/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.BocksteinHomologyKernels
public import MathlibExt.Algebra.Homology.MixedComplex.ZeroDifferentialHomologyKernels

/-!
# Bockstein maps for zero chain differentials

For a short exact row whose chain differentials vanish, each homology map
is the corresponding coefficient map in the canonical homology coordinates.
The third homology map is therefore an epimorphism, and the ordinary
Bockstein and its restriction to B kernels vanish. The maps on B kernels
need not be epimorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In zero-differential coordinates, homology maps are coefficient maps. -/
lemma zeroDifferential_homologyMap_eq {M N : MixedComplex C}
    (hM : ∀ i j, M.underlying.d i j = 0)
    (hN : ∀ i j, N.underlying.d i j = 0) (f : M ⟶ N) (n : ℕ) :
    HomologicalComplex.homologyMap f.underlying n =
      (zeroDifferentialHomologyIso M hM n).inv ≫ f.underlying.f n ≫
        (zeroDifferentialHomologyIso N hN n).hom := by
  apply (cancel_epi (zeroDifferentialHomologyIso M hM n).hom).1
  rw [Iso.hom_inv_id_assoc, zeroDifferentialHomologyIso_naturality]

variable (S : ShortComplex (MixedComplex C))
  (hS : (S.map (underlyingFunctor C)).ShortExact)
  (h₂ : ∀ i j, S.X₂.underlying.d i j = 0)
  (h₃ : ∀ i j, S.X₃.underlying.d i j = 0)

/-- A short exact coefficient quotient remains epi on zero-differential homology. -/
lemma epi_zeroDifferential_homologyMap (n : ℕ) :
    Epi (HomologicalComplex.homologyMap S.g.underlying n) := by
  have hdegree :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact
      (S.map (underlyingFunctor C))).1 hS n
  letI : Epi (S.g.underlying.f n) := hdegree.epi_g
  rw [zeroDifferential_homologyMap_eq h₂ h₃]
  infer_instance

/-- The ordinary Bockstein vanishes when the middle and third differentials vanish. -/
lemma zeroDifferential_connecting (n : ℕ) :
    NonsplitConnecting.connecting S hS n = 0 := by
  letI : Epi (HomologicalComplex.homologyMap S.g.underlying (n + 1)) :=
    epi_zeroDifferential_homologyMap S hS h₂ h₃ (n + 1)
  apply (cancel_epi (HomologicalComplex.homologyMap S.g.underlying (n + 1))).1
  rw [NonsplitConnecting.comp_connecting, comp_zero]

/-- The Bockstein map between B kernels also vanishes. -/
lemma zeroDifferential_bocksteinHomologyKernel (n : ℕ) :
    bocksteinHomologyKernel S hS n = 0 := by
  apply (cancel_mono (kernel.ι (S.X₁.homologyB n))).1
  rw [bocksteinHomologyKernel_ι, zeroDifferential_connecting S hS h₂ h₃,
    comp_zero, zero_comp]

end MixedComplex
