/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.NoSignalling
import PhyslibExt.QuantumInfo.ChannelRepresentations

/-!
# Tests for no-signalling under local operations
-/

open MathlibExt.LinearAlgebra.Matrix.PartialTrace PhyslibExt.QuantumInfo.Channels

namespace PhyslibExtTest.QuantumInfo.NoSignalling

-- A measurement on half of an entangled pair adds an outcome register to the output.
lemma measureBellPair (P : POVM (Fin 2) (Fin 2)) :
    ((CPTPMap.id (dIn := Fin 2) ⊗ᶜᵖ P.measurementMap)
      (MState.pure (Ket.MES (Fin 2)))).traceRight =
      (MState.pure (Ket.MES (Fin 2))).traceRight :=
  traceRight_id_prod _ P.measurementMap

-- Transposition tests the matrix identity outside the class of channels.
lemma partialTranspose (M : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) :
    ¬ (transposeMap (Fin 2)).IsCompletelyPositive ∧
      partialTraceRight (((MatrixMap.id (Fin 3) ℂ).kron (transposeMap (Fin 2))) M) =
        partialTraceRight M :=
  ⟨transposeMap_not_isCompletelyPositive, partialTraceRight_id_kron _ (fun _ ↦ rfl) M⟩

#print axioms partialTraceRight_id_kron
#print axioms traceRight_id_prod
#print axioms measureBellPair
#print axioms partialTranspose

end PhyslibExtTest.QuantumInfo.NoSignalling
