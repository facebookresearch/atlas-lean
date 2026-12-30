/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.UniformSpectral

/-!
# Checks for the spectral seminorm

In a nontrivial algebra the unit is power-bounded but not topologically nilpotent. In the
zero algebra its spectral value is zero. A power-multiplicative Banach norm is uniform.
-/

open UniformSpectral Filter WantedExt.AlgebraicGeometry.NonarchimedeanBanachAlgebraWanted
open scoped Topology

variable {K A : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [CommRing A] [Algebra K A]

example [Nontrivial A] (v : A → ℝ) (h : BanachNormConds K A v) :
    bounded v 1 ∧ smoothingFun (ring v h) 1 = 1 ∧
      ¬ Tendsto (fun n : ℕ => v (1 ^ n)) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, normOne, _, _, _, vanish, _⟩ := spectral v h
  have he := normOne inferInstance
  refine ⟨⟨v 1, fun n => by simp⟩, he, ?_⟩
  rw [vanish, he]
  exact lt_irrefl _

example [Subsingleton A] : ∃ h : BanachNormConds K A (fun _ => 0),
      smoothingFun (ring (fun _ => 0) h) 1 = 0 := by
  have h : BanachNormConds K A (fun _ => 0) := by
    refine ⟨fun _ => le_rfl, fun x => iff_of_true rfl (Subsingleton.elim _ _),
      fun _ _ => by simp, fun _ _ => by simp, ?_, fun _ _ => by simp, ?_⟩
    · intro ht
      exact (not_nontrivial_iff_subsingleton.mpr ‹Subsingleton A› ht).elim
    · exact fun _ _ => ⟨0, fun _ hε => ⟨0, fun _ _ => hε⟩⟩
  have bounds := (spectral (fun _ => 0) h).1 1
  exact ⟨h, le_antisymm bounds.2.2.2 bounds.2.2.1⟩

example (v : A → ℝ) (h : BanachNormConds K A v) (hp : IsPowMul v) : IsReduced A := by
  obtain ⟨bounds, _, _, _, _, _, _, greatest, _, _, reduced⟩ := spectral v h
  have le := greatest (ring v h) hp (fun _ => le_rfl)
  have he (x) : smoothingFun (ring v h) x = v x := le_antisymm (bounds x).2.2.2 (le x)
  apply reduced
  exact ⟨fun x => by rw [he]; exact h.2.1 x, 1, 1, zero_lt_one, zero_lt_one, fun x => by simp [he]⟩
