/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.Padics.ZpExtensionTrace

/-!
# Tests for the different of the layers in Tate's trace theorem

The limit of the integral applies to concrete jump data, `p = 2`, `e = 1` and `v i = i - 1`, with
`g n u = 2 ^ (n - ⌈u⌉₊)`; the bound on the different holds in a tower whose upper ramification
groups have the same orders from `h` on; and the different of the layers tends to `0` for a
family of towers with the upper ramification groups of (1.68).
-/

open IsLocalRing Filter Topology

/-- The limit of the integral for the jumps `v i = i - 1` and `p = 2`, `e = 1`, at `h = 3`. -/
example : Tendsto (fun n : ℕ => ∫ u in Set.Ioc (-1 : ℝ) 3, ((2 : ℝ) ^ (n - ⌈u⌉₊))⁻¹)
    atTop (𝓝 0) :=
  tendsto_integral_Ioc_inv_upperJumps_zero (v := fun i => (i : ℝ) - 1) (n₁ := 0)
    one_lt_two one_pos (by simp) (fun i _ => by push_cast; ring)
    (g := fun n u => (2 : ℝ) ^ (n - ⌈u⌉₊))
    (fun n i _ u hu => by
      have hceil : ⌈u⌉₊ = i := by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact Nat.ceil_eq_zero.mpr (by simpa using hu.2)
        · rw [Nat.ceil_eq_iff hi.ne', Nat.cast_pred hi]
          obtain ⟨h1, h2⟩ := hu
          push_cast at h1 h2
          constructor <;> linarith
      simp only [hceil])
    (fun n u hu => by
      have hn : n ≤ ⌈u⌉₊ := by
        rcases n with _ | n
        · exact Nat.zero_le _
        · exact Nat.lt_ceil.mpr (by push_cast at hu; linarith)
      simp only [Nat.sub_eq_zero_of_le hn, pow_zero])
    3

section Tower

attribute [local instance] FractionRing.liftAlgebra

variable {A C B : Type*} (K M L : Type*) [CommRing A] [CommRing C] [CommRing B] [Field K]
  [Field M] [Field L] [Algebra A K] [Algebra A C] [Algebra A B] [Algebra C B] [Algebra A M]
  [Algebra A L] [Algebra C M] [Algebra B L] [Algebra K M] [Algebra K L]
  [IsScalarTower A C B] [IsScalarTower A K M] [IsScalarTower A C M] [IsScalarTower A K L]
  [IsScalarTower A B L] [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K]
  [FiniteDimensional K M] [Algebra.IsSeparable K M] [IsIntegralClosure C A M]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
  [IsDomain C] [IsDiscreteValuationRing C] [Module.IsTorsionFree A C]
  [IsLocalHom (algebraMap A C)] [Module.Finite A C]
  [Algebra.HasSeparableResidueFieldsAt A C (maximalIdeal A)]
  [IsDomain B] [IsDiscreteValuationRing B] [Module.IsTorsionFree A B]
  [IsLocalHom (algebraMap A B)] [Module.Finite A B]
  [Algebra.HasSeparableResidueFieldsAt A B (maximalIdeal A)]
  [Module.IsTorsionFree C B] [IsLocalHom (algebraMap C B)] [Module.Finite C B]
  (G Q : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
  [Group Q] [Finite Q] [MulSemiringAction Q C] [IsGaloisGroup Q A C]

/-- The bound on the different when the upper ramification groups have the same orders from
`0` on. -/
example (heq : ∀ v, 0 ≤ v → Nat.card (Ideal.upperRamificationGroup G (maximalIdeal B) v) =
      Nat.card (Ideal.upperRamificationGroup Q (maximalIdeal C) v)) :
    ((emultiplicity (maximalIdeal B) (differentIdeal C B)).toNat : ℝ) /
        (maximalIdeal B).ramificationIdx A ≤
      ∫ v in Set.Ioc (-1 : ℝ) 0,
        (Nat.card (Ideal.upperRamificationGroup Q (maximalIdeal C) v) : ℝ)⁻¹ :=
  IsDiscreteValuationRing.toNat_emultiplicity_differentIdeal_tower_div_le_integral_Ioc K M L G Q
    heq

end Tower

section Layers

attribute [local instance] FractionRing.liftAlgebra

/-- The different of the layers tends to `0` for a family of towers with the upper ramification
groups of (1.68) below and equal orders from `h` on. -/
example {A : Type*} (K : Type*) (M L : ℕ → Type*) {C B G Q : ℕ → Type*}
    [CommRing A] [Field K] [Algebra A K] [IsDomain A] [IsDiscreteValuationRing A]
    [IsFractionRing A K]
    [∀ n, CommRing (C n)] [∀ n, CommRing (B n)] [∀ n, Field (M n)] [∀ n, Field (L n)]
    [∀ n, Algebra A (C n)] [∀ n, Algebra A (B n)] [∀ n, Algebra (C n) (B n)]
    [∀ n, Algebra A (M n)] [∀ n, Algebra A (L n)] [∀ n, Algebra (C n) (M n)]
    [∀ n, Algebra (B n) (L n)] [∀ n, Algebra K (M n)] [∀ n, Algebra K (L n)]
    [∀ n, IsScalarTower A (C n) (B n)] [∀ n, IsScalarTower A K (M n)]
    [∀ n, IsScalarTower A (C n) (M n)] [∀ n, IsScalarTower A K (L n)]
    [∀ n, IsScalarTower A (B n) (L n)]
    [∀ n, FiniteDimensional K (M n)] [∀ n, Algebra.IsSeparable K (M n)]
    [∀ n, IsIntegralClosure (C n) A (M n)]
    [∀ n, FiniteDimensional K (L n)] [∀ n, Algebra.IsSeparable K (L n)]
    [∀ n, IsIntegralClosure (B n) A (L n)]
    [∀ n, IsDomain (C n)] [∀ n, IsDiscreteValuationRing (C n)] [∀ n, Module.IsTorsionFree A (C n)]
    [∀ n, IsLocalHom (algebraMap A (C n))] [∀ n, Module.Finite A (C n)]
    [∀ n, Algebra.HasSeparableResidueFieldsAt A (C n) (maximalIdeal A)]
    [∀ n, IsDomain (B n)] [∀ n, IsDiscreteValuationRing (B n)] [∀ n, Module.IsTorsionFree A (B n)]
    [∀ n, IsLocalHom (algebraMap A (B n))] [∀ n, Module.Finite A (B n)]
    [∀ n, Algebra.HasSeparableResidueFieldsAt A (B n) (maximalIdeal A)]
    [∀ n, Module.IsTorsionFree (C n) (B n)] [∀ n, IsLocalHom (algebraMap (C n) (B n))]
    [∀ n, Module.Finite (C n) (B n)]
    [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, MulSemiringAction (G n) (B n)]
    [∀ n, IsGaloisGroup (G n) A (B n)]
    [∀ n, Group (Q n)] [∀ n, Finite (Q n)] [∀ n, MulSemiringAction (Q n) (C n)]
    [∀ n, IsGaloisGroup (Q n) A (C n)]
    {p : ℕ} (hp : 1 < p) {e : ℝ} (he : 0 < e) {v : ℕ → ℝ} (hv0 : v 0 = -1) {n₁ : ℕ}
    (hstep : ∀ i, n₁ ≤ i → v (i + 1) = v i + e)
    (hQ : ∀ n i, i < n → ∀ u ∈ Set.Ioc (v i) (v (i + 1)),
      Nat.card (Ideal.upperRamificationGroup (Q n) (maximalIdeal (C n)) u) = p ^ (n - i))
    (hQ_top : ∀ n u, v n < u →
      Nat.card (Ideal.upperRamificationGroup (Q n) (maximalIdeal (C n)) u) = 1)
    {h : ℝ} (heq : ∀ n u, h ≤ u →
      Nat.card (Ideal.upperRamificationGroup (G n) (maximalIdeal (B n)) u) =
        Nat.card (Ideal.upperRamificationGroup (Q n) (maximalIdeal (C n)) u)) :
    Tendsto (fun n =>
      ((emultiplicity (maximalIdeal (B n)) (differentIdeal (C n) (B n))).toNat : ℝ) /
        (maximalIdeal (B n)).ramificationIdx A) atTop (𝓝 0) :=
  IsDiscreteValuationRing.tendsto_toNat_emultiplicity_differentIdeal_layers_div_zero K M L hp he
    hv0 hstep hQ hQ_top heq

end Layers
