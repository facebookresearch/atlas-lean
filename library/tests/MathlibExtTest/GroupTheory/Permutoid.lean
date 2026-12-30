/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Permutoid
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

namespace Permutoid

/-- The trivial permutoid on `Unit`, whose only member is the identity. -/
def unitPermutoid : Permutoid Unit where
  carrier := {PEquiv.refl Unit}
  ne_bot p hp h := by
    rw [show p = PEquiv.refl Unit from hp] at h
    simpa [PEquiv.refl_apply, PEquiv.bot_apply] using DFunLike.congr_fun h ()
  refl_mem := rfl
  eq_of_trans_le _ _ _ _ _ r hr r' hr' _ _ := by
    rw [show r = PEquiv.refl Unit from hr, show r' = PEquiv.refl Unit from hr']

-- The permutoid `unitPermutoid` is trivial.
example : unitPermutoid.IsTrivial := (isTrivial_iff _).2 rfl

/-- The identity morphism of a permutoid. -/
private def idHom {X : Type*} (P : Permutoid X) : P.Hom P where
  permMap := id
  pointMap := id
  permMap_refl := rfl
  pointMap_mem _ _ _ h := h
  trans_le _ _ _ _ h := h

-- The identity morphism of every permutoid is an isomorphism and an extension.
example {X : Type*} (P : Permutoid X) : (idHom P).IsIso :=
  (Hom.isIso_iff _).2 ⟨Function.bijective_id, Function.bijective_id, fun _ _ _ => Iff.rfl⟩

example {X : Type*} (P : Permutoid X) : (idHom P).IsExtension :=
  (Hom.isExtension_iff _).2 Function.injective_id

-- The identity of `unitPermutoid` is a complete extension, so `unitPermutoid` is its own
-- development and is developable.
private theorem idHom_unitPermutoid_isCompleteExtension :
    (idHom unitPermutoid).IsCompleteExtension := by
  refine (Hom.isCompleteExtension_iff _).2
    ⟨(Hom.isExtension_iff _).2 Function.injective_id, fun p hp => ⟨Equiv.refl Unit, ?_⟩⟩
  rw [show p = PEquiv.refl Unit from hp, Equiv.toPEquiv_refl]

example : unitPermutoid.IsDevelopment unitPermutoid :=
  (isDevelopment_iff _ _).2 ⟨inferInstance, idHom unitPermutoid,
    idHom_unitPermutoid_isCompleteExtension⟩

example : unitPermutoid.IsDevelopable :=
  (isDevelopable_iff _).2 ⟨Unit, unitPermutoid, (isDevelopment_iff _ _).2
    ⟨inferInstance, idHom unitPermutoid, idHom_unitPermutoid_isCompleteExtension⟩⟩

-- Every permutoid has `unitPermutoid` as a quotient permutoid; its set of points is non-empty,
-- since its identity has a non-empty domain.
example {X : Type*} (P : Permutoid X) : unitPermutoid.IsQuotient P := by
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact P.ne_bot _ P.refl_mem (PEquiv.ext fun x => h.false x |>.elim)
  refine (isQuotient_iff _ _).2
    ⟨⟨fun _ => ⟨PEquiv.refl Unit, rfl⟩, fun _ => (), rfl, ?_, ?_⟩,
      (Hom.isQuotientMap_iff _).2 ⟨?_, ?_⟩⟩
  · intro _ _ _ _
    simp [PEquiv.refl_apply]
  · intro _ _ _ _ _
    simp
  · rintro ⟨q, hq⟩
    exact ⟨⟨PEquiv.refl X, P.refl_mem⟩, Subtype.ext (show q = PEquiv.refl Unit from hq).symm⟩
  · intro _
    exact ⟨Classical.arbitrary X, rfl⟩

-- A permutoid with a development is finite, so no permutoid on `ℕ` is developable.
example (P : Permutoid ℕ) : ¬ P.IsDevelopable := by
  intro h
  obtain ⟨_, _, hd⟩ := (isDevelopable_iff P).1 h
  have := hd.finite
  exact not_finite ℕ

-- There is no permutoid on the empty type: its identity has empty domain.
example (P : Permutoid Empty) : False :=
  P.ne_bot _ P.refl_mem (PEquiv.ext fun x => x.elim)

-- The identity of `Fin 2` and the partial permutation `0 ↦ 0` do not form a permutoid: both
-- extend the composition of the identity with `0 ↦ 0`.
example : ¬ ∃ P : Permutoid (Fin 2),
    P.carrier = {PEquiv.refl (Fin 2), (PEquiv.single 0 0 : Fin 2 ≃. Fin 2)} := by
  rintro ⟨P, hP⟩
  set s : Fin 2 ≃. Fin 2 := PEquiv.single 0 0 with hs_def
  have hs : s ∈ P.carrier := by
    rw [hP]
    exact Or.inr rfl
  have hle : s ≤ PEquiv.refl (Fin 2) := by
    rw [PEquiv.le_def]
    intro a b h
    by_cases ha : a = 0
    · subst ha
      simp only [hs_def, PEquiv.single_apply, Option.mem_def, Option.some.injEq] at h
      simp [PEquiv.refl_apply, h]
    · simp [hs_def, PEquiv.single_apply_of_ne (Ne.symm ha)] at h
  have hne : s ≠ ⊥ := fun h => by
    simpa [hs_def, PEquiv.bot_apply] using DFunLike.congr_fun h 0
  have heq : s = PEquiv.refl (Fin 2) :=
    P.eq_of_trans_le _ P.refl_mem _ hs (by rwa [PEquiv.trans_refl]) _ hs _ P.refl_mem
      (by rw [PEquiv.trans_refl]) (by rwa [PEquiv.trans_refl])
  have h1 := DFunLike.congr_fun heq 1
  simp [hs_def, PEquiv.single_apply_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    PEquiv.refl_apply] at h1

end Permutoid
