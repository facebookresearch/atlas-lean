/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.FDHypergraphProfile

/-! # Small simultaneous functional dependency profiles -/

namespace Cslib.Databases.FDHypergraphProfileTests

open FDHypergraphProfile

private def families (i : Fin 2) : Finset (Finset (Fin 2)) :=
  if i = 0 then {{0}} else {{0}, {1}}

private def determinant : Finset (Attr (Fin 2) (Fin 2)) := {Sum.inl 0, Sum.inr 0}

-- Both indices share edge {0}; only index 1 also requires hitting {1}.
example : (⟨{Sum.inl 0}, {Sum.inr 0}⟩ : FD (Attr (Fin 2) (Fin 2))).HoldsIn
    (relationOf families : Set (Row (Fin 2) (Fin 2))) :=
  (holdsIn_profile_iff families {Sum.inl 0} (Sum.inr 0)).mpr (Or.inr (by
    unfold Profile Hits families
    decide))

-- Adding an index column to a determinant cannot compensate for missing a vertex.
example : ¬ (⟨determinant, {Sum.inr 1}⟩ : FD (Attr (Fin 2) (Fin 2))).HoldsIn
    (relationOf families : Set (Row (Fin 2) (Fin 2))) := by
  intro h
  have hnot : ¬ (Sum.inr 1 ∈ determinant ∨ Profile families determinant (Sum.inr 1)) := by
    unfold Profile Hits families
    decide
  exact hnot ((holdsIn_profile_iff families determinant (Sum.inr 1)).mp h)

-- A bump row eliminates every nontrivial dependency to its vertex.
example : ¬ (⟨determinant, {Sum.inl 1}⟩ : FD (Attr (Fin 2) (Fin 2))).HoldsIn
    (relationOf families : Set (Row (Fin 2) (Fin 2))) := by
  intro h
  exact (by decide : Sum.inl 1 ∉ determinant)
    (((holdsIn_profile_iff families _ _).mp h).resolve_right (fun h => h))

end Cslib.Databases.FDHypergraphProfileTests
