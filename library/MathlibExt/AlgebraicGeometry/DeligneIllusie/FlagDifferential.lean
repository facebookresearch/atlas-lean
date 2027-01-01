/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.FlagCochains

/-!
# Total differential and augmentation

Removing the first entry of a flag gives restriction. The remaining
faces contribute the negative of the differential of the tail, with a
correction on flags of length one for the restriction of the head.
Consequently, inserting the ambient open at the front contracts the
augmentation whenever that open belongs to the basis.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie.Raw

open _root_.AlgebraicGeometry PrimeFieldDeRham FrobeniusGeometry
open KaehlerDifferential ExteriorAlgebra

attribute [local instance] sectionAlgebra

variable {p : ℕ} [Fact p.Prime] {X : PrimeFieldScheme p}
    {S : LiftedBasis p X} {U V T : X.left.Opens} {q n : ℕ}

def aug (S : LiftedBasis p X) (a : Omega X U) : Raw S U
  | _, _, .single _ i => rest X i a
  | _, _, .cons .. => 0

variable (hV : V ∈ S.opens) (i : V ≤ U)

@[simp] theorem head_aug (a : Omega X U) :
    head hV i (aug S a) = rest X i a := rfl

@[simp] theorem tail_aug (a : Omega X U) : tail hV i (aug S a) = 0 := rfl

@[simp] theorem restrict_aug (a : Omega X U) :
    restrict i (aug S a) = aug S (rest X i a) := by
  apply ext <;> intros <;> simp [rest_rest]

@[simp] theorem aug_add (a b : Omega X U) : aug S (a + b) = aug S a + aug S b := by
  apply ext <;> intros <;> simp

@[simp] theorem aug_zero : aug S (0 : Omega X U) = 0 := by
  apply ext <;> intros <;> simp

theorem aug_pow_smul (a : sections X U) (b : Omega X U) :
    aug S (a ^ p • b) = a • aug S b := by
  apply ext <;> intros <;> simp [rest, mapₛₗ_smul]

theorem aug_mem {a : Omega X U} (ha : a ∈ part X U n) : aug S a ∈ space S U n := by
  cases n with
  | zero =>
    exact mem_zero (fun _ i => mapₛₗ_mem_exteriorPower _ (pull X i) _ ha) (fun _ _ => rfl)
  | succ n =>
    exact mem_succ (fun _ i => mapₛₗ_mem_exteriorPower _ (pull X i) _ ha)
      (fun _ _ => Submodule.zero_mem _)

def component {U T : X.left.Opens} {q : ℕ} (z : Raw S U) (f : Flag S U T q) : Omega X T :=
  match f with
  | .single hV i => deRham (ZMod p) _ (head hV i z)
  | .cons hV i g =>
    (restrict i z - aug S (head hV i z)) _ _ g - component (tail hV i z) g

def delta (z : Raw S U) : Raw S U := fun _ _ f => component z f

@[simp] theorem head_delta (z : Raw S U) :
    head hV i (delta z) = deRham (ZMod p) _ (head hV i z) := by
  change component z (.single hV i) = _
  rw [component]

theorem tail_delta (z : Raw S U) :
    tail hV i (delta z) = restrict i z - aug S (head hV i z) - delta (tail hV i z) := by
  funext T q f
  change component z (.cons hV i f) = _
  rw [component]
  rfl

@[simp] theorem restrict_delta (z : Raw S U) : restrict i (delta z) = delta (restrict i z) := by
  apply ext
  · intros; simp
  · intros; simp [tail_delta]

theorem delta_add (z y : Raw S U) : delta (z + y) = delta z + delta y := by
  funext T q f
  induction f with
  | single h i =>
    change head h i (delta (z + y)) = head h i (delta z + delta y)
    simp
  | cons h i f ih =>
    change tail h i (delta (z + y)) _ _ f = (tail h i (delta z) + tail h i (delta y)) _ _ f
    simp only [tail_delta, map_add, aug_add, Pi.add_apply, Pi.sub_apply,
      ih (tail h i z) (tail h i y)]
    abel

@[simp] theorem delta_zero : delta (0 : Raw S U) = 0 := by
  simpa using (delta_add (0 : Raw S U) 0).symm

theorem delta_sub (z y : Raw S U) : delta (z - y) = delta z - delta y := by
  rw [eq_sub_iff_add_eq, ← delta_add, sub_add_cancel]

theorem delta_smul (a : sections X U) (z : Raw S U) :
    delta (a • z) = a • delta z := by
  funext T q f
  induction f with
  | single h i =>
    change head h i (delta (a • z)) = head h i (a • delta z)
    simp only [head_delta, head_smul]
    exact deRham_pow_smul p
      (cast_eq_zero_of_isInCharacteristic (isInCharacteristic_of_over X) _) _ _
  | cons h i f ih =>
    change tail h i (delta (a • z)) _ _ f = tail h i (a • delta z) _ _ f
    simp only [tail_delta, restrict_smul, head_smul, aug_pow_smul, tail_smul, smul_sub,
      Pi.sub_apply, ih (res X i a) (tail h i z)]

theorem delta_aug (a : Omega X U) :
    delta (aug S a) = aug S (deRham (ZMod p) _ a) := by
  apply ext <;> intros <;> simp [rest_d, tail_delta]

theorem square (z : Raw S U) : delta (delta z) = 0 := by
  funext T q f
  induction f with
  | single h i =>
    change head h i (delta (delta z)) = 0
    rw [head_delta, head_delta, deRham_deRham]
  | cons h i f ih =>
    change tail h i (delta (delta z)) _ _ f = 0
    rw [tail_delta, restrict_delta, head_delta, tail_delta, delta_sub, delta_sub, delta_aug]
    simp only [Pi.zero_apply, Pi.sub_apply, ih (tail h i z), sub_zero, sub_self]

theorem delta_mem {z : Raw S U} (hz : z ∈ space S U n) : delta z ∈ space S U (n + 1) := by
  induction n generalizing U with
  | zero =>
    apply mem_succ
    · intro V hV i
      rw [head_delta]
      exact deRham_mem_exteriorPower (head_mem hV i hz)
    · intro V hV i
      rw [tail_delta, tail_vanish hV i hz, delta_zero, sub_zero]
      exact Submodule.sub_mem _ (restrict_mem i hz) (aug_mem (head_mem hV i hz))
  | succ n ih =>
    apply mem_succ
    · intro V hV i
      rw [head_delta]
      exact deRham_mem_exteriorPower (head_mem hV i hz)
    · intro V hV i
      rw [tail_delta]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (restrict_mem i hz)
        (aug_mem (head_mem hV i hz))) (ih (tail_mem hV i hz))

theorem contract (hU : U ∈ S.opens) {z : Raw S U} (hz : delta z = 0) :
    delta (tail hU le_rfl z) = z - aug S (head hU le_rfl z) := by
  have h := tail_delta hU le_rfl z
  rw [hz, map_zero, restrict_self] at h
  exact (sub_eq_zero.mp h.symm).symm

end MathlibExt.AlgebraicGeometry.DeligneIllusie.Raw
