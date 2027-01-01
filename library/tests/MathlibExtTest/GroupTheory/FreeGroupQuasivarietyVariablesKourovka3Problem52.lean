/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupQuasivarietyVariablesKourovka3Problem52

open MathlibExt.GroupTheory.FreeGroupQuasivarietyVariablesKourovka3Problem52Wanted
open MathlibExt.GroupTheory.QuasivarietyMaximalSubquasivarietiesKourovka14Problem25Wanted

-- In particular, no finite system, even with a different number of variables in each member,
-- can define this quasivariety.
example (S : Set QuasiIdentity) (hS : S.Finite) :
    ¬ ∀ (G : Type) [Group G], Models S G ↔ Models (quasiTheory (FreeGroup (Fin 2))) G := by
  intro h
  obtain ⟨n, hn⟩ := (hS.image QuasiIdentity.n).bddAbove
  exact freeGroupQuasivarietyFinitelyManyVariables_refuted
    ⟨n, S, fun q hq => hn (Set.mem_image_of_mem _ hq), h⟩
