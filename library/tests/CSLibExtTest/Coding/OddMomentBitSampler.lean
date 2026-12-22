/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.OddMomentBitSampler

/-! # Four- and five-position fibers over the eight-element field -/

namespace Cslib.CodingTheory.OddMomentSamplerTests

open OddMomentSampler Module Matrix

private abbrev B := ZMod 2
private abbrev E := GaloisField 2 3
private noncomputable local instance : Fintype E := Fintype.ofFinite _
private noncomputable local instance : DecidableEq E := Classical.decEq _
private lemma eight : Fintype.card E = 8 := Fintype.card_eq_nat_card.trans (GaloisField.card 2 3
  (by decide : 3 ≠ 0))
private noncomputable def φ : E ≃ₗ[B] (Fin 3 → B) :=
  (finBasisOfFinrankEq B E (GaloisField.finrank 2 (by decide : 3 ≠ 0))).equivFun
private noncomputable def nonzeroLabels : Fin 7 ≃ Eˣ := (Fintype.equivFinOfCardEq
  (show Fintype.card Eˣ = 7 by rw [Fintype.card_units, eight])).symm
private noncomputable def allLabels : Fin 8 ≃ E := (Fintype.equivFinOfCardEq eight).symm

-- Six seed bits produce seven four-wise uniform bits. Every pattern on any four positions has
-- four of the 64 seeds, not just a positive probability.
example (sel : Fin 4 ↪ Fin 7) (b : Fin 4 → B) :
    Nat.card {z : Fin 2 × Fin 3 → B // (fun i ↦ sample φ z 0 (nonzeroLabels (sel i))) = b} = 4 :=
  (even_fibers φ nonzeroLabels.toEmbedding sel (s := 2) (by decide) b).2

-- The shared shift expands to eight labels and five-wise uniformity with seven seed bits.
-- This includes selections containing the field-zero position. Again every pattern has four seeds.
example (sel : Fin 5 ↪ Fin 8) (b : Fin 5 → B) :
    Nat.card {z : Option (Fin 2 × Fin 3) → B //
      (fun i ↦ sample φ (z ∘ some) (z none) (allLabels (sel i))) = b} = 4 :=
  (odd_fibers φ allLabels.toEmbedding sel (s := 2) (by decide) b).2

-- At the zero label, a homogeneous sampler always outputs zero. The augmented sampler
-- outputs the common shift itself, so either bit can occur there.
example (seed : Fin 2 × Fin 3 → B) (b : B) : sample φ seed b 0 = b := by
  simp [sample, feature, dotProduct]

-- Directly evaluate a bit: the coefficient of x³ alone yields the cubic bit at x=1 in GF(2).
example : let ψ := (LinearEquiv.funUnique (Fin 1) B B).symm
    let z : Fin 2 × Fin 1 → B := fun p ↦ if p.1 = 1 then 1 else 0
    sample ψ z 0 1 = 1 ∧ sample ψ z 1 1 = 0 := by decide +kernel

end Cslib.CodingTheory.OddMomentSamplerTests
