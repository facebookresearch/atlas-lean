/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.TriangularSum

/-!
# Direct sums with a diagonal differential

In an abelian category with enough injectives, check acyclicity for a family
of acyclic complexes mapping to a termwise coproduct by cochain maps.
-/

open CategoryTheory CategoryTheory.Limits

example {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    (K : CochainComplex C ℤ) (P : ℕ → CochainComplex C ℤ) (j : ∀ n, P n ⟶ K)
    (hs : ∀ i, IsColimit (Cofan.mk (K.X i) (fun n => (j n).f i) :
      Cofan (fun n => (P n).X i)))
    (hP : ∀ n, (P n).Acyclic) : K.Acyclic := by
  apply TriangularSum.acyclic K P (fun n i => (j n).f i) hs _ hP
  intro n i A f _
  exact (j n).comm_assoc i (i + 1) f
