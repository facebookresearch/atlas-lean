/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.AldoseStereoisomerCount

open WantedExt.Biology.AldoseStereoisomerCount

-- The aldohexoses (`k = 3`, six carbons): four chirality centres, sixteen stereoisomers and
-- eight D,L pairs.
example : Fintype.card {i : Fin 6 // 0 < i.val ∧ i.val < 5} = 4 :=
  (aldose_stereoisomer_counts 3).1

example : Fintype.card ({i : Fin 6 // 0 < i.val ∧ i.val < 5} → Bool) = 16 :=
  (aldose_stereoisomer_counts 3).2.1

example : Fintype.card {p : ({i : Fin 6 // 0 < i.val ∧ i.val < 5} → Bool) ×
      ({i : Fin 6 // 0 < i.val ∧ i.val < 5} → Bool) //
    p.1 ⟨4, by decide, by decide⟩ = true ∧ p.2 ⟨4, by decide, by decide⟩ = false ∧
      ∀ i, p.2 i = !(p.1 i)} = 8 :=
  (aldose_stereoisomer_counts 3).2.2.1

-- The aldotrioses (`k = 0`, glyceraldehyde): one centre and one D,L pair.
example : Fintype.card {i : Fin 3 // 0 < i.val ∧ i.val < 2} = 1 :=
  (aldose_stereoisomer_counts 0).1

example : Fintype.card {p : ({i : Fin 3 // 0 < i.val ∧ i.val < 2} → Bool) ×
      ({i : Fin 3 // 0 < i.val ∧ i.val < 2} → Bool) //
    p.1 ⟨1, by decide, by decide⟩ = true ∧ p.2 ⟨1, by decide, by decide⟩ = false ∧
      ∀ i, p.2 i = !(p.1 i)} = 1 :=
  (aldose_stereoisomer_counts 0).2.2.1

-- D-glyceraldehyde (hydroxyl on the right) has exactly one partner: the configuration with the
-- hydroxyl on the left.
example : ∃! l : {i : Fin 3 // 0 < i.val ∧ i.val < 2} → Bool,
    l ⟨1, by decide, by decide⟩ = false ∧ ∀ i, l i = !true := by
  obtain ⟨l, ⟨-, hl, hli⟩, huniq⟩ :=
    (aldose_stereoisomer_counts 0).2.2.2.1 (fun _ => true) rfl
  exact ⟨l, ⟨hl, hli⟩, fun l' h => huniq l' ⟨rfl, h.1, h.2⟩⟩
