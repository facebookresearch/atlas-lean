/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Projective homology splits the actual cycle-boundary sequence

For an actual complex $K$ in an abelian category, its homology projection
$\pi_i:Z_i(K)\twoheadrightarrow H_i(K)$ has native kernel $B_i(K)$.
The actual short complex $B_i(K)\to Z_i(K)\to H_i(K)$ is short exact.
Projectivity of $H_i(K)$ earns its native splitting, rather than assuming one.

If its original boundary object is also projective, the splitting identifies
$Z_i(K)$ with the biproduct of two projectives, so the actual cycle object is
projective. This is independent of boundedness or coefficient functors.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} {c : ComplexShape I} (K : HomologicalComplex C c) (i : I)

/-- **Projective original homology earns a splitting of the native cycle sequence.**
Let $C$ be abelian, $K$ the given complex of shape $c$ on $I$, and $i\in I$.
Write $Z_i(K)=K.\mathrm{cycles}(i)$, $H_i(K)=K.\mathrm{homology}(i)$ and
$B_i(K)=\ker(\pi_i)$ for the actual homology projection
$\pi_i:Z_i(K)\to H_i(K)$. If $H_i(K)$ is projective, the original native
short exact sequence $0\to B_i(K)\to Z_i(K)\to H_i(K)\to0$ has an earned
native splitting.

Source: derived here. -/
def originalCycleHomologySplitting_of_projective_homology [Projective (K.homology i)] :
    (ShortComplex.kernelSequence (K.homologyπ i)).Splitting := by
  let S := ShortComplex.kernelSequence (K.homologyπ i)
  have hπ : Epi (K.homologyπ i) := inferInstance
  have hS : S.ShortExact :=
    { exact := ShortComplex.kernelSequence_exact (K.homologyπ i)
      mono_f := inferInstance
      epi_g := by
        change Epi (K.homologyπ i)
        exact hπ }
  letI : Projective S.X₃ := by
    change Projective (K.homology i)
    infer_instance
  exact hS.splittingOfProjective

/-- **Projective original boundaries and homology force the actual cycles to be projective.**

Let $C$ be abelian, $I$ an index type with complex shape $c$, and $K$ the given complex of shape
$c$. Fix $i\in I$ and set $Z_i=K.\mathrm{cycles}(i)$, $H_i=K.\mathrm{homology}(i)$, and
$B_i=\ker(K.\mathrm{homology}\pi_i)$. The actual homology projection is $Z_i\to H_i$. Assume the
displayed native objects $B_i$ and $H_i$ are projective.

With the same $C,K,i,Z_i(K),H_i(K)$ and $B_i(K)=\ker(\pi_i)$, assume both
$B_i(K)$ and $H_i(K)$ are projective. The earned actual cycle-sequence splitting
identifies $Z_i(K)\cong B_i(K)\oplus H_i(K)$, and the native cycle object is
therefore projective.

Source: derived here. -/
lemma originalCycles_projective_of_projective_boundaries_homology
    [Projective (kernel (K.homologyπ i))] [Projective (K.homology i)] :
    Projective (K.cycles i) := by
  let s := originalCycleHomologySplitting_of_projective_homology K i
  let e : K.cycles i ≅ kernel (K.homologyπ i) ⊞ K.homology i := s.isoBinaryBiproduct
  have hp : Projective (kernel (K.homologyπ i) ⊞ K.homology i) := inferInstance
  exact Projective.of_iso e.symm hp

end HomologicalComplex
