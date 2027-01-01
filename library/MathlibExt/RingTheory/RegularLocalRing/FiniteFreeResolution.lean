/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.LocalRing.Module
import MathlibExt.Algebra.Category.FGProjectiveCat.FiniteResolution
import MathlibExt.Algebra.Homology.CochainComplex.BoundedResolution
import MathlibExt.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Finite free models of complexes over regular local rings

Let `R` be a regular local ring of Krull dimension at most `n`. A cochain complex of `R`-modules, in
any universe in which `R` is small, whose cohomology modules are finitely generated and vanish
outside the degrees `[a, b]` receives a quasi-isomorphism from a complex of finitely generated free
modules that vanishes outside the degrees `[a - n, b]`
(`IsRegularLocalRing.exists_quasiIso_finite_free`).

Source: [The Stacks Project, *More on Algebra*][stacks-project], for the classical fact that a
complex over a regular local ring with bounded and finitely generated cohomology is perfect;
formalized here.
-/

public section

open CategoryTheory

universe v u

/-- **Finite free models over a regular local ring.** Let $n$ be a natural number and $R$ a regular
local ring of Krull dimension at most $n$. Let $a$ and $b$ be integers and $K$ a cochain complex of
$R$-modules, in any universe in which $R$ is small, whose cohomology modules are finitely generated
and vanish outside the degrees $[a, b]$. Then there is a quasi-isomorphism $P \to K$ where $P$ is a
complex of finitely generated free modules that vanishes outside the degrees $[a - n, b]$.

Source: [The Stacks Project, *More on Algebra*][stacks-project], for the classical fact that such a
complex is perfect; formalized here. -/
theorem IsRegularLocalRing.exists_quasiIso_finite_free {R : Type u} [CommRing R]
    [IsRegularLocalRing R] [Small.{v} R] {n : ℕ} (hn : ringKrullDim R ≤ n)
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ) [K.IsGE a] [K.IsLE b]
    (hK : ∀ i, Module.Finite R (K.homology i)) :
    ∃ (P : CochainComplex (ModuleCat.{v} R) ℤ) (f : P ⟶ K), QuasiIso f ∧ P.IsStrictlyGE (a - n) ∧
      P.IsStrictlyLE b ∧ ∀ i, Module.Finite R (P.X i) ∧ Module.Free R (P.X i) := by
  have : (ModuleCat.isFGProjective.{v} R).IsClosedUnderFiniteProducts := .mk'
  obtain ⟨P, f, hf, ha, hb, hP⟩ := K.exists_quasiIso_of_hasFiniteResolutionOfLength
    (ModuleCat.isFGProjective.{v} R) (fun P ⟨_, _⟩ ↦ P.projective_of_categoryTheory_projective)
    a b n fun i _ _ ↦ (ModuleCat.hasFiniteResolutionOfLength_isFGProjective_iff _ n).2
      ((projectiveDimension_le_iff _ n).1 ((projectiveDimension_le_ringKrullDim _).trans hn))
  refine ⟨P, f, hf, ha, hb, fun i ↦ ⟨(hP i).1, ?_⟩⟩
  obtain ⟨_, _⟩ := hP i
  exact Module.free_of_flat_of_isLocalRing
