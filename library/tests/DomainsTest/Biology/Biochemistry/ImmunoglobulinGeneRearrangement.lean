/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.ImmunoglobulinGeneRearrangement

open WantedExt.Biology.Biochemistry.ImmunoglobulinGeneRearrangement

-- A sample genome: 40 heavy-chain V genes, 23 D genes and 6 J genes; 31 kappa V genes and
-- 5 kappa J genes; 30 lambda V genes and 4 lambda J genes.

-- The heavy-chain count is `40 * 23 * 6 = 5520`.
example : Fintype.card (Fin 40 × Fin 23 × Fin 6) = 40 * 23 * 6 :=
  (card_combinations 40 23 6 31 5 30 4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).1

-- The light-chain count adds the kappa and lambda counts: `31 * 5 + 30 * 4 = 275`.
example : Fintype.card (Fin 31 × Fin 5 ⊕ Fin 30 × Fin 4) = 31 * 5 + 30 * 4 :=
  (card_combinations 40 23 6 31 5 30 4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2.1

-- For any positive gene counts, the pairing count is the product of the heavy-chain and
-- light-chain counts.
example (vH dH jH vK jK vL jL : ℕ) (hvH : 0 < vH) (hdH : 0 < dH) (hjH : 0 < jH) (hvK : 0 < vK)
    (hjK : 0 < jK) (hvL : 0 < vL) (hjL : 0 < jL) :
    Fintype.card ((Fin vH × Fin dH × Fin jH) × (Fin vK × Fin jK ⊕ Fin vL × Fin jL)) =
      Fintype.card (Fin vH × Fin dH × Fin jH) * Fintype.card (Fin vK × Fin jK ⊕ Fin vL × Fin jL) :=
  (card_combinations vH dH jH vK jK vL jL hvH hdH hjH hvK hjK hvL hjL).2.2.1

-- The heavy-chain count is strictly increasing in the number of V genes.
example : StrictMonoOn (fun v => Fintype.card (Fin v × Fin 23 × Fin 6)) (Set.Ioi 0) :=
  (card_combinations 40 23 6 31 5 30 4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2.2.2.1

-- One more heavy-chain V gene adds `23 * 6 = 138` heavy-chain choices.
example : Fintype.card (Fin 41 × Fin 23 × Fin 6) =
    Fintype.card (Fin 40 × Fin 23 × Fin 6) + 23 * 6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    card_combinations 40 23 6 31 5 30 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact h

-- The human ranges: with 40 heavy-chain V genes and 33 kappa V genes, the heavy-chain count,
-- the kappa count and the heavy–kappa pairing count lie in the stated bounds.
example : 5244 ≤ Fintype.card (Fin 40 × Fin 23 × Fin 6) ∧
    Fintype.card (Fin 40 × Fin 23 × Fin 6) ≤ 6348 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    card_combinations 40 23 6 33 5 30 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact h ⟨by decide, by decide, rfl, rfl⟩

example : 155 ≤ Fintype.card (Fin 33 × Fin 5) ∧ Fintype.card (Fin 33 × Fin 5) ≤ 175 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    card_combinations 40 23 6 33 5 30 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact h ⟨by decide, by decide, rfl⟩

example : 812820 ≤ Fintype.card ((Fin 40 × Fin 23 × Fin 6) × (Fin 33 × Fin 5)) ∧
    Fintype.card ((Fin 40 × Fin 23 × Fin 6) × (Fin 33 × Fin 5)) ≤ 1110900 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ :=
    card_combinations 40 23 6 33 5 30 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact h ⟨by decide, by decide, rfl, rfl⟩ ⟨by decide, by decide, rfl⟩
