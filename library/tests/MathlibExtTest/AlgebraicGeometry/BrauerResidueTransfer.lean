/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BrauerResidueTransfer

noncomputable section

open AlgebraicGeometry BrauerCoefficients BrauerCorestriction
open BrauerZeroCycles IntegerSchemeChow
open WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

variable {k : Type} [Field k] [PerfectField k] (X : FieldScheme k) (x : ZeroPoint X)

example (a : k) :
    (source_residue_field_data k X x).embedding (residueBaseMap X x a) =
      algebraMap k (SeparableClosure k) a := by
  let := (residueBaseMap X x).toAlgebra
  exact (source_residue_field_data k X x).embedding.commutes a

example (c : TwoCocycles (X.scheme.left.residueField x.val)) :
    letI := (residueBaseMap X x).toAlgebra
    let D := source_residue_field_data k X x
    let Q := Field.absoluteGaloisGroup k ⧸ fixingSubgroup k _ D.embedding
    ∀ (s : Q → Field.absoluteGaloisGroup k) (hs : ∀ u, (QuotientGroup.mk (s u) : Q) = u),
      ∃ d : TwoCocycles k,
        (∀ g h, inhomogeneousValue k d g h =
          transferValue k _ D.embedding D.finitePair s hs c g h) ∧
        D.corestriction.val (cocycleClass _ c) = cocycleClass k d := by
  intro D Q s hs
  exact D.corestriction.property s hs c
