/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.GelfandRing
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.RingTheory.GelfandRing

-- A local ring is a Gelfand ring: every prime ideal lies in the maximal ideal, the only one.
private theorem isGelfandRing_of_isLocalRing (R : Type*) [CommRing R] [IsLocalRing R] :
    IsGelfandRing R :=
  ⟨fun _ hP => ⟨IsLocalRing.maximalIdeal R,
    ⟨IsLocalRing.maximalIdeal.isMaximal R, IsLocalRing.le_maximalIdeal hP.ne_top⟩,
    fun _ hM => IsLocalRing.eq_maximalIdeal hM.1⟩⟩

-- In particular, every field is a Gelfand ring.
example (K : Type*) [Field K] : IsGelfandRing K := isGelfandRing_of_isLocalRing K

-- A zero ring is a Gelfand ring, vacuously: its only ideal contains `1 = 0`, so it is not prime.
example (R : Type*) [CommRing R] [Subsingleton R] : IsGelfandRing R :=
  ⟨fun P hP => absurd ((Ideal.eq_top_iff_one P).mpr (Subsingleton.elim (0 : R) 1 ▸ P.zero_mem))
    hP.ne_top⟩

-- `ℤ` is not: its prime ideal `0` lies in the two maximal ideals `2ℤ` and `3ℤ`.
example : ¬ IsGelfandRing ℤ := by
  rintro ⟨h⟩
  obtain ⟨M, -, hM⟩ := h ⊥ Ideal.isPrime_bot
  have h2 : Ideal.span {(2 : ℤ)} = M :=
    hM _ ⟨PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible, bot_le⟩
  have h3 : Ideal.span {(3 : ℤ)} = M :=
    hM _ ⟨PrincipalIdealRing.isMaximal_of_irreducible Int.prime_three.irreducible, bot_le⟩
  have h32 : (3 : ℤ) ∈ Ideal.span {(2 : ℤ)} := by
    rw [h2, ← h3]
    exact Ideal.subset_span rfl
  rw [Ideal.mem_span_singleton] at h32
  norm_num at h32

end MathlibExtTest.RingTheory.GelfandRing
