/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import MathlibExt.GroupTheory.SmallCancellation.Internal.HyperbolicGraph

import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Stages of the construction

Let `z` be a central element of a group `Γ`. The groups constructed here are limits of quotients
`Γ ⧸ N`, each with a hyperbolic space on which `Γ` acts. This file states what is required of one
quotient (`Stage`), of the passage to the next one (`Step`), and of the geometric part of this
passage (`GeoStep`), and proves that, for `n > 0`, the geometric part is enough (`step_of_geoStep`).

Conventions in this folder: `z` is a central element of `Γ`, `N⟨z⟩` is `N ⊔ zpowers z`, and an
element `g` is *loxodromic* if `gⁿ ∉ N⟨z⟩`.
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal

open SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

/-- A **stage** of the construction: a normal subgroup `N` of `Γ` with torsion-free quotient in
which `z` has infinite order, and a hyperbolic space `S` with a base point `x₀` on which `N⟨z⟩` acts
trivially and is the stabiliser of `x₀` (up to distance `0`), such that: every element `g` has
`gⁿ ∈ N⟨z⟩` or satisfies `k ≤ ρ d(x₀, gᵏ x₀)` for all `k` (`gap`); `g` and `h` commute modulo `N` if
`D + C s ≤ d(x, y)` for some points `x`, `y`, where `s` is the sum of the displacements of `x` and
`y` under `g` and `h` (`comm`); `d(x, y) ≤ D + C (d(x, g x) + d(y, g y))` for all points `x`, `y`
and every `g ∉ N⟨z⟩` with `gⁿ ∈ N⟨z⟩` (`rot`); for every `R`, the elements that move `x₀` by at most
`R` form finitely many classes modulo `N⟨z⟩` (`proper`); and every point is within `D` of the orbit
of `x₀` (`cocpt`). -/
structure Stage (z : Γ) (δ D ρ n C : ℕ) (N : Subgroup Γ) (S : GSpace Γ δ) (x₀ : S.V) : Prop where
  normal : N.Normal
  isolated : ∀ g : Γ, ∀ k : ℕ, 0 < k → g ^ k ∈ N → g ∈ N
  zinf : ∀ j : ℤ, z ^ j ∈ N → j = 0
  triv : ∀ g ∈ N ⊔ zpowers z, ∀ x, S.act g x = x
  zero_iff : ∀ g, S.d x₀ (S.act g x₀) = 0 ↔ g ∈ N ⊔ zpowers z
  gap : ∀ g, g ^ n ∈ N ⊔ zpowers z ∨ ∀ k : ℕ, k ≤ ρ * S.d x₀ (S.act (g ^ k) x₀)
  comm : ∀ (x y : S.V) (g h : Γ), D + C * (S.d x (S.act g x) + S.d y (S.act g y) +
    S.d x (S.act h x) + S.d y (S.act h y)) ≤ S.d x y → g * h * g⁻¹ * h⁻¹ ∈ N
  rot : ∀ (x y : S.V) (g : Γ), g ^ n ∈ N ⊔ zpowers z → g ∉ N ⊔ zpowers z →
    S.d x y ≤ D + C * (S.d x (S.act g x) + S.d y (S.act g y))
  proper : ∀ R : ℕ, Set.Finite ((fun g : Γ => (g : Γ ⧸ (N ⊔ zpowers z))) ''
    {g | S.d x₀ (S.act g x₀) ≤ R})
  cocpt : ∀ v : S.V, ∃ g : Γ, S.d v (S.act g x₀) ≤ D

/-- The uniform step: every stage has a next stage with the same constants, on a normal subgroup
`N' ≥ N`, such that the new displacement of the base point by each element is at most half of the
old one, rounded up, every element that moved the base point by at most `1` has its `n`-th power in
`N'⟨z⟩`, and every element of `N'` that moved it by at most `4` lies in `N`. -/
def Step (z : Γ) (δ D ρ n C : ℕ) : Prop :=
  ∀ (N : Subgroup Γ) (S : GSpace Γ δ) (x₀ : S.V), Stage z δ D ρ n C N S x₀ →
    ∃ (N' : Subgroup Γ) (S' : GSpace Γ δ) (x₀' : S'.V), Stage z δ D ρ n C N' S' x₀' ∧ N ≤ N' ∧
      (∀ g, S'.d x₀' (S'.act g x₀') ≤ (S.d x₀ (S.act g x₀) + 1) / 2) ∧
      (∀ g, S.d x₀ (S.act g x₀) ≤ 1 → g ^ n ∈ N' ⊔ zpowers z) ∧
      (∀ g, S.d x₀ (S.act g x₀) ≤ 4 → g ∈ N' → g ∈ N)

/-- Let `z` be central and `n > 0`, let `N ≤ N'` be normal, `Γ ⧸ N` torsion-free, and `rⁿ = z`
modulo `N'` for all `r ∈ Rel`. Suppose that the powers of `z` in `N'` lie in `N`, that `rᵃ zᵇ ∈ N'`
only for `a = -n b`, and that every element of finite order modulo `N'⟨z⟩` is, modulo `N'`,
conjugate to some `rʲ zⁱ` or to an element with `n`-th power in `N⟨z⟩`. Then `Γ ⧸ N'` is
torsion-free. -/
private theorem isolated_of_step {z : Γ} (hz : ∀ g, z * g = g * z) {n : ℕ} (hn : 0 < n)
    {N N' : Subgroup Γ} (hN : N.Normal) (hN' : N'.Normal) (hle : N ≤ N')
    (hiso : ∀ g : Γ, ∀ k : ℕ, 0 < k → g ^ k ∈ N → g ∈ N)
    (Rel : Set Γ) (hR : ∀ r ∈ Rel, r ^ n * z⁻¹ ∈ N')
    (hZ : ∀ j : ℤ, z ^ j ∈ N' → z ^ j ∈ N)
    (hS : ∀ r ∈ Rel, ∀ a b : ℤ, r ^ a * z ^ b ∈ N' → a = -(n * b))
    (hC : ∀ g : Γ, ∀ m : ℕ, 0 < m → g ^ m ∈ N' ⊔ zpowers z →
      (∃ c, ∃ r ∈ Rel, ∃ j i : ℤ, (c * (r ^ j * z ^ i) * c⁻¹)⁻¹ * g ∈ N') ∨
      (∃ c t, t ^ n ∈ N ⊔ zpowers z ∧ (c * t * c⁻¹)⁻¹ * g ∈ N')) :
    ∀ g : Γ, ∀ k : ℕ, 0 < k → g ^ k ∈ N' → g ∈ N' := by
  intro g m hm hgm
  -- work in the quotient by `N'`
  have q1 : ∀ x : Γ, x ∈ N' ↔ (x : Γ ⧸ N') = 1 := fun x => (QuotientGroup.eq_one_iff x).symm
  have hcong : ∀ x y : Γ, x⁻¹ * y ∈ N' → (x : Γ ⧸ N') = y := fun x y h =>
    (QuotientGroup.eq).2 h
  rcases hC g m hm (mem_sup_left hgm) with ⟨c, r, hr, j, i, hcg⟩ | ⟨c, t, ht, hcg⟩
  · -- new torsion: a conjugate of `r ^ j z ^ i`
    have e := hcong _ _ hcg
    have h1 : ((c * (r ^ j * z ^ i) * c⁻¹ : Γ) : Γ ⧸ N') ^ m = 1 := by
      rw [e, ← QuotientGroup.mk_pow]; exact (q1 _).1 hgm
    have h2 : ((r ^ (j * m) * z ^ (i * m) : Γ) : Γ ⧸ N') = 1 := by
      have : (c * (r ^ j * z ^ i) * c⁻¹) ^ m = c * (r ^ (j * m) * z ^ (i * m)) * c⁻¹ := by
        rw [conj_pow]
        congr 1; congr 1
        have hc : Commute (r ^ j) (z ^ i) := Commute.zpow_right (hz _).symm i
        rw [hc.mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
      rw [← QuotientGroup.mk_pow, this] at h1
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul] at h1
      have := congrArg (fun x => (c : Γ ⧸ N')⁻¹ * x * c) h1
      simp only [mul_assoc, inv_mul_cancel_left, mul_one] at this
      simpa [mul_assoc] using this
    have h3 := hS r hr (j * m) (i * m) ((q1 _).2 h2)
    have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have hj : j = -(n * i) := by
      have : (j + n * i) * m = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hm'
    have h4 : r ^ j * z ^ i ∈ N' := by
      have : r ^ j * z ^ i = (r ^ n * z⁻¹) ^ (-i) := by
        have hc : Commute (r ^ n) z⁻¹ := Commute.inv_right (hz (r ^ n)).symm
        rw [hc.mul_zpow, hj, ← zpow_natCast, ← zpow_mul, inv_zpow', neg_neg]
        congr 1; ring_nf
      rw [this]; exact N'.zpow_mem (hR r hr) _
    have h5 : c * (r ^ j * z ^ i) * c⁻¹ ∈ N' := hN'.conj_mem _ h4 c
    have := N'.mul_mem h5 hcg
    simpa [mul_assoc] using this
  · -- old torsion
    obtain ⟨u, hu, w, hw, huw⟩ := mem_sup_of_normal_left.1 ht
    obtain ⟨p, rfl⟩ := mem_zpowers_iff.1 hw
    have e := hcong _ _ hcg
    have h1 : ((c * t * c⁻¹ : Γ) : Γ ⧸ N') ^ m = 1 := by
      rw [e, ← QuotientGroup.mk_pow]; exact (q1 _).1 hgm
    have h2 : t ^ m ∈ N' := by
      rw [q1]
      rw [← QuotientGroup.mk_pow, conj_pow, QuotientGroup.mk_mul, QuotientGroup.mk_mul] at h1
      have := congrArg (fun x => (c : Γ ⧸ N')⁻¹ * x * c) h1
      simp only [mul_assoc, inv_mul_cancel_left, mul_one] at this
      simpa [mul_assoc, QuotientGroup.mk_pow] using this
    have h3 : t ^ (m * n) = u ^ m * z ^ (p * m) := by
      rw [mul_comm m n, pow_mul, ← huw]
      have hc : Commute u (z ^ p) := Commute.zpow_right (hz u).symm p
      rw [hc.mul_pow, ← zpow_natCast (z ^ p), ← zpow_mul]
    have h4 : z ^ (p * m) ∈ N' := by
      have : t ^ (m * n) ∈ N' := by rw [pow_mul]; exact N'.pow_mem h2 n
      rw [h3] at this
      have hu' : (u ^ m)⁻¹ ∈ N' := hle (N.inv_mem (N.pow_mem hu m))
      have := N'.mul_mem hu' this
      simpa using this
    have h5 : t ^ (m * n) ∈ N := by
      rw [h3]; exact N.mul_mem (N.pow_mem hu m) (hZ _ h4)
    have h6 : t ∈ N := hiso t (m * n) (Nat.mul_pos hm hn) h5
    have h7 : c * t * c⁻¹ ∈ N' := hN'.conj_mem _ (hle h6) c
    have := N'.mul_mem h7 hcg
    simpa [mul_assoc] using this

/-- Let `z` be central, let `zʲ ∈ N` imply `j = 0`, and let every power of `z` in `N'` lie in `N`.
If `rⁿ = z` modulo `N'` and `rᵃ ∈ N'⟨z⟩` only if `n` divides `a`, then `rᵃ zᵇ ∈ N'` only for
`a = -n b`. -/
private theorem cyc_of_apex {z : Γ} (hz : ∀ g, z * g = g * z) {n : ℕ} {N N' : Subgroup Γ}
    (zinf : ∀ j : ℤ, z ^ j ∈ N → j = 0) (zpow : ∀ j : ℤ, z ^ j ∈ N' → z ^ j ∈ N)
    (r : Γ) (hr : r ^ n * z⁻¹ ∈ N') (hapex : ∀ a : ℤ, r ^ a ∈ N' ⊔ zpowers z → (n : ℤ) ∣ a)
    (a b : ℤ) (h : r ^ a * z ^ b ∈ N') : a = -(n * b) := by
  have h1 : r ^ a ∈ N' ⊔ zpowers z := by
    have : r ^ a = (r ^ a * z ^ b) * (z ^ b)⁻¹ := by group
    rw [this]
    exact mul_mem (mem_sup_left h) (mem_sup_right (inv_mem (zpow_mem_zpowers z b)))
  obtain ⟨t, rfl⟩ := hapex a h1
  have h2 : r ^ ((n : ℤ) * t) * z ^ (-t) ∈ N' := by
    have : r ^ ((n : ℤ) * t) * z ^ (-t) = (r ^ n * z⁻¹) ^ t := by
      have hc : Commute (r ^ n) z⁻¹ := Commute.inv_right (hz (r ^ n)).symm
      rw [hc.mul_zpow, ← zpow_natCast, ← zpow_mul, inv_zpow', zpow_neg]
    rw [this]; exact zpow_mem hr t
  have h3 : z ^ (b + t) ∈ N' := by
    have : z ^ (b + t) = (r ^ ((n : ℤ) * t) * z ^ (-t))⁻¹ * (r ^ ((n : ℤ) * t) * z ^ b) := by
      group
    rw [this]; exact mul_mem (inv_mem h2) h
  have h4 := zinf _ (zpow _ h3)
  have ht : t = -b := by linarith
  rw [ht]; ring

/-- The outcome of one geometric small cancellation step: a normal subgroup `N' ≥ N` with no new
power of `z` (`zpow`), and a set `Rel` such that, for `r ∈ Rel`, `rⁿ = z` modulo `N'` (`rel`) and
`rᵃ ∈ N'⟨z⟩` only if `n ∣ a` (`apex`). Every element of finite order modulo `N'⟨z⟩` is conjugate
modulo `N'` to some `rʲ zⁱ` with `r ∈ Rel` or to an element with `n`-th power in `N⟨z⟩` (`tors`).
The new space has the action and displacement properties in `Stage` and `Step`. Infinite order of
`z` modulo `N'` follows from `zpow` and the old stage; torsion-freeness of `Γ ⧸ N'` is proved
separately for central `z` and `n > 0`. -/
structure GeoOut (z : Γ) (δ D ρ n C : ℕ) (N : Subgroup Γ) (S : GSpace Γ δ) (x₀ : S.V)
    (N' : Subgroup Γ) (S' : GSpace Γ δ) (x₀' : S'.V) (Rel : Set Γ) : Prop where
  normal : N'.Normal
  le : N ≤ N'
  rel : ∀ r ∈ Rel, r ^ n * z⁻¹ ∈ N'
  zpow : ∀ j : ℤ, z ^ j ∈ N' → z ^ j ∈ N
  apex : ∀ r ∈ Rel, ∀ a : ℤ, r ^ a ∈ N' ⊔ zpowers z → (n : ℤ) ∣ a
  tors : ∀ g : Γ, ∀ m : ℕ, 0 < m → g ^ m ∈ N' ⊔ zpowers z →
      (∃ c, ∃ r ∈ Rel, ∃ j i : ℤ, (c * (r ^ j * z ^ i) * c⁻¹)⁻¹ * g ∈ N') ∨
      (∃ c t, t ^ n ∈ N ⊔ zpowers z ∧ (c * t * c⁻¹)⁻¹ * g ∈ N')
  triv : ∀ g ∈ N' ⊔ zpowers z, ∀ x, S'.act g x = x
  zero_iff : ∀ g, S'.d x₀' (S'.act g x₀') = 0 ↔ g ∈ N' ⊔ zpowers z
  gap : ∀ g, g ^ n ∈ N' ⊔ zpowers z ∨ ∀ k : ℕ, k ≤ ρ * S'.d x₀' (S'.act (g ^ k) x₀')
  comm : ∀ (x y : S'.V) (g h : Γ), D + C * (S'.d x (S'.act g x) + S'.d y (S'.act g y) +
    S'.d x (S'.act h x) + S'.d y (S'.act h y)) ≤ S'.d x y → g * h * g⁻¹ * h⁻¹ ∈ N'
  rot : ∀ (x y : S'.V) (g : Γ), g ^ n ∈ N' ⊔ zpowers z → g ∉ N' ⊔ zpowers z →
    S'.d x y ≤ D + C * (S'.d x (S'.act g x) + S'.d y (S'.act g y))
  proper : ∀ R : ℕ, Set.Finite ((fun g : Γ => (g : Γ ⧸ (N' ⊔ zpowers z))) ''
    {g | S'.d x₀' (S'.act g x₀') ≤ R})
  cocpt : ∀ v : S'.V, ∃ g : Γ, S'.d v (S'.act g x₀') ≤ D
  shrink : ∀ g, S'.d x₀' (S'.act g x₀') ≤ (S.d x₀ (S.act g x₀) + 1) / 2
  kill : ∀ g, S.d x₀ (S.act g x₀) ≤ 1 → g ^ n ∈ N' ⊔ zpowers z
  inj : ∀ g, S.d x₀ (S.act g x₀) ≤ 4 → g ∈ N' → g ∈ N

/-- One geometric small cancellation step: every stage with these constants has an outcome `GeoOut`
with the same constants. -/
def GeoStep (z : Γ) (δ D ρ n C : ℕ) : Prop :=
  ∀ (N : Subgroup Γ) (S : GSpace Γ δ) (x₀ : S.V), Stage z δ D ρ n C N S x₀ →
    ∃ (N' : Subgroup Γ) (S' : GSpace Γ δ) (x₀' : S'.V) (Rel : Set Γ),
      GeoOut z δ D ρ n C N S x₀ N' S' x₀' Rel

/-- For `z` central and `n > 0`, the geometric step gives the uniform step: the quotient by the new
normal subgroup is torsion-free. -/
theorem step_of_geoStep {z : Γ} (hz : ∀ g, z * g = g * z) {δ D ρ n C : ℕ} (hn : 0 < n)
    (h : GeoStep z δ D ρ n C) : Step z δ D ρ n C := by
  intro N S x₀ hs
  obtain ⟨N', S', x₀', Rel, o⟩ := h N S x₀ hs
  have zinf' : ∀ j : ℤ, z ^ j ∈ N' → j = 0 := fun j h => hs.zinf j (o.zpow j h)
  have cyc : ∀ r ∈ Rel, ∀ a b : ℤ, r ^ a * z ^ b ∈ N' → a = -(n * b) := fun r hr a b h =>
    cyc_of_apex hz hs.zinf o.zpow r (o.rel r hr) (o.apex r hr) a b h
  refine ⟨N', S', x₀', ⟨o.normal, ?_, zinf', o.triv, o.zero_iff, o.gap, o.comm, o.rot,
    o.proper, o.cocpt⟩,
    o.le, o.shrink, o.kill, o.inj⟩
  exact isolated_of_step hz hn hs.normal o.normal o.le hs.isolated Rel o.rel o.zpow cyc o.tors

end MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal
