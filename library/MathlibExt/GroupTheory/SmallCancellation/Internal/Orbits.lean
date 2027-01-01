/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SmallCancellation.Internal.HyperbolicGraph

import Mathlib.Analysis.Subadditive
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Positivity

/-!
# Orbits of isometries of hyperbolic spaces

This file studies the orbit of a point `p` under the powers of an isometry `G` with
`d(p, G p) + 3 δ < d(p, G² p)`: the distances along the orbit grow linearly, and every point of a
geodesic between `p` and `Gᵏ p` is within `3 d(p, G p) + 6 δ` of some `Gʲ p` with `j ≤ k`
(`GSpace.orbit_qc`). It proves `GSpace.commens_core`: under the same inequality for `G` and `p`, if,
for some `ρ ≥ 1`, every `w` commuting with `G` as an isometry satisfies a given predicate `Triv` or
`k ≤ ρ d(p, wᵏ p)` for every `k`, then for every `h` that commutes with `G` as an isometry some
`h ^ q * G ^ (-j)`, with `q ≥ 1` and an integer `j` that may be `0`, satisfies `Triv`. It also
proves that the condition `k ≤ ρ d(p, Rᵏ p)` for every `k` does not depend on the base point `p`
(`GSpace.gap_everywhere`).
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

namespace GSpace
variable {δ : ℕ} (S : GSpace Γ δ)

/-- If `k ≤ ρ d(x₀, Rᵏ x₀)` for every natural number `k`, then `|k| ≤ ρ d(x₀, Rᵏ x₀)` for every
integer `k`. -/
theorem gap_int {x₀ : S.V} {R : Γ} {ρ : ℕ} (h : ∀ k : ℕ, k ≤ ρ * S.d x₀ (S.act (R ^ k) x₀))
    (k : ℤ) : k.natAbs ≤ ρ * S.d x₀ (S.act (R ^ k) x₀) := by
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, Int.natAbs_natCast]; exact h a
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    have e2 : S.d x₀ (S.act (R ^ (-(a : ℤ))) x₀) = S.d x₀ (S.act (R ^ a) x₀) := by
      rw [zpow_neg, zpow_natCast]
      have := S.act_iso (R ^ a) x₀ (S.act (R ^ a)⁻¹ x₀)
      rw [← S.act_mul, mul_inv_cancel, S.act_one] at this
      rw [← this, S.d_comm]
    rw [e2]; exact h a

/-- The distance between `Gⁱ p` and `Gⁱ⁺ʲ p` is `d(p, Gʲ p)`. -/
theorem orbit_dist (G : Γ) (p : S.V) (i j : ℕ) :
    S.d (S.act (G ^ i) p) (S.act (G ^ (i + j)) p) = S.d p (S.act (G ^ j) p) := by
  rw [pow_add, S.act_mul, S.act_iso]

-- The orbit of `p` under the integer powers of `G`, as a sequence for `BoundedBurnside.Hyp.grow`
-- and `BoundedBurnside.Hyp.grow_linear`: it is homogeneous (`orbit_homog`), and `orbit_gap` gives
-- their hypothesis on its first two distances.
private theorem orbit_homog (G : Γ) (p : S.V) :
    BoundedBurnside.Hyp.Homog (fun x y : S.V => (S.d x y : ℝ)) fun i : ℤ => S.act (G ^ i) p := by
  intro i j k
  simp only [add_comm i k, add_comm j k, zpow_add, S.act_mul, S.act_iso]

private theorem orbit_gap (G : Γ) (p : S.V) {c : ℕ}
    (h : S.d p (S.act (G ^ 1) p) + 2 * δ + c ≤ S.d p (S.act (G ^ 2) p)) :
    (S.d (S.act (G ^ (0 : ℤ)) p) (S.act (G ^ (1 : ℤ)) p) : ℝ) + 2 * (δ : ℝ) + c ≤
      S.d (S.act (G ^ (0 : ℤ)) p) (S.act (G ^ (2 : ℤ)) p) := by
  rw [pow_one] at h
  rw [zpow_zero, S.act_one, zpow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
  exact_mod_cast h

/-- Write `a k = d(p, Gᵏ p)`. If `a 1 + 2 δ < a 2`, then `a k + a 1 + a 2 ≤ a (k + 1) + 2 a 1 + 2 δ`
for every `k`. -/
theorem orbit_fwd (G : Γ) (p : S.V)
    (h2 : S.d p (S.act (G ^ 1) p) + 2 * δ < S.d p (S.act (G ^ 2) p)) (k : ℕ) :
    S.d p (S.act (G ^ k) p) + S.d p (S.act (G ^ 1) p) + S.d p (S.act (G ^ 2) p) ≤
      S.d p (S.act (G ^ (k + 1)) p) + 2 * S.d p (S.act (G ^ 1) p) + 2 * δ := by
  -- a case of `BoundedBurnside.Hyp.grow`
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt h2
  have h := S.toHyp.grow (S.orbit_homog G p) (κ := (c + 1 : ℕ)) (by positivity)
    (S.orbit_gap G p (by omega)) k
  simp only [zpow_natCast, zpow_zero, S.act_one] at h
  have h' : S.d p (S.act (G ^ k) p) + (c + 1) ≤ S.d p (S.act (G ^ (k + 1)) p) := by
    exact_mod_cast h
  omega

/-- Write `a k = d(p, Gᵏ p)`. If `a 1 + 2 δ < a 2`, then `k (a 2 - a 1 - 2 δ) ≤ a k` for every
`k`. -/
theorem orbit_lin (G : Γ) (p : S.V)
    (h2 : S.d p (S.act (G ^ 1) p) + 2 * δ < S.d p (S.act (G ^ 2) p)) (k : ℕ) :
    k * (S.d p (S.act (G ^ 2) p) - S.d p (S.act (G ^ 1) p) - 2 * δ) ≤
      S.d p (S.act (G ^ k) p) := by
  -- a case of `BoundedBurnside.Hyp.grow_linear`
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt h2
  have h := S.toHyp.grow_linear (S.orbit_homog G p) (κ := (c + 1 : ℕ)) (by positivity)
    (S.orbit_gap G p (by omega)) k
  simp only [zpow_natCast, zpow_zero, S.act_one] at h
  rw [show S.d p (S.act (G ^ 2) p) - S.d p (S.act (G ^ 1) p) - 2 * δ = c + 1 by omega,
    Nat.mul_comm]
  exact_mod_cast h

/-- Write `a k = d(p, Gᵏ p)`. If `a 1 + 3 δ < a 2`, then `2 a m + a 2 ≤ a (2 m) + 2 a 1 + 4 δ` for
every `m ≥ 1`. -/
theorem orbit_center (G : Γ) (p : S.V)
    (h3 : S.d p (S.act (G ^ 1) p) + 3 * δ < S.d p (S.act (G ^ 2) p)) (m : ℕ) (hm : 1 ≤ m) :
    2 * S.d p (S.act (G ^ m) p) + S.d p (S.act (G ^ 2) p) ≤
      S.d p (S.act (G ^ (2 * m)) p) + 2 * S.d p (S.act (G ^ 1) p) + 4 * δ := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have h2 : S.d p (S.act (G ^ 1) p) + 2 * δ < S.d p (S.act (G ^ 2) p) := by omega
  have fw := S.orbit_fwd G p h2 (j + 1)
  have fw' := S.orbit_fwd G p h2 j
  -- points x₀ = p, x_m, x_{m+1}, x_{2m}
  have f := S.hyp p (S.act (G ^ (j + 2)) p) (S.act (G ^ (2 * (j + 1))) p) (S.act (G ^ (j + 1)) p)
  have e1 := S.orbit_dist G p (j + 1) (j + 1)
  have e2 := S.orbit_dist G p (j + 1) 1
  have e3 := S.orbit_dist G p (j + 2) j
  have c1 := S.d_comm (S.act (G ^ (2 * (j + 1))) p) (S.act (G ^ (j + 1)) p)
  have c2 := S.d_comm (S.act (G ^ (j + 2)) p) (S.act (G ^ (2 * (j + 1))) p)
  have c3 := S.d_comm (S.act (G ^ (j + 2)) p) (S.act (G ^ (j + 1)) p)
  rw [show j + 1 + (j + 1) = 2 * (j + 1) by ring] at e1
  rw [show j + 1 + 1 = j + 2 by ring] at e2 fw
  rw [show j + 2 + j = 2 * (j + 1) by ring] at e3
  simp only [max_def] at f
  split_ifs at f <;> omega

/-- If `k ≤ ρ d(p, gᵏ p)` for every `k`, then some power `G = g ^ K` with `K ≥ 1` satisfies
`d(p, G p) + 3 δ < d(p, G² p)`. -/
theorem good_power (g : Γ) (p : S.V) (ρ : ℕ) (hgap : ∀ k : ℕ, k ≤ ρ * S.d p (S.act (g ^ k) p)) :
    ∃ K : ℕ, 0 < K ∧ S.d p (S.act ((g ^ K) ^ 1) p) + 3 * δ < S.d p (S.act ((g ^ K) ^ 2) p) := by
  by_contra hcon
  push Not at hcon
  have hb : ∀ j : ℕ, S.d p (S.act (g ^ 2 ^ j) p) ≤ S.d p (S.act (g ^ 1) p) + 3 * δ * j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hcon (2 ^ j) (by positivity)
      rw [← pow_mul, ← pow_mul, mul_one, mul_comm (2 ^ j) 2, ← pow_succ'] at this
      nlinarith
  set C := ρ * (S.d p (S.act (g ^ 1) p) + 3 * δ) + 1 with hC
  have h1 := hgap (2 ^ (4 * C + 4))
  have h2 := hb (4 * C + 4)
  have h3 : 2 ^ (4 * C + 4) ≤ ρ * (S.d p (S.act (g ^ 1) p) + 3 * δ * (4 * C + 4)) :=
    le_trans h1 (Nat.mul_le_mul_left _ h2)
  have h4 : ρ * (S.d p (S.act (g ^ 1) p) + 3 * δ * (4 * C + 4)) ≤ C * (4 * C + 5) := by
    set a₁ := S.d p (S.act (g ^ 1) p)
    have hu : ρ * a₁ ≤ ρ * a₁ * (4 * C + 5) := Nat.le_mul_of_pos_right _ (by omega)
    have hv : ρ * δ * (4 * C + 4) ≤ ρ * δ * (4 * C + 5) := Nat.mul_le_mul_left _ (by omega)
    have e1 : ρ * (a₁ + 3 * δ * (4 * C + 4)) = ρ * a₁ + 3 * (ρ * δ * (4 * C + 4)) := by ring
    have e2 : C * (4 * C + 5) = (ρ * (a₁ + 3 * δ) + 1) * (4 * C + 5) :=
      congrArg (· * (4 * C + 5)) hC
    have e3 : (ρ * (a₁ + 3 * δ) + 1) * (4 * C + 5) =
        ρ * a₁ * (4 * C + 5) + 3 * (ρ * δ * (4 * C + 5)) + (4 * C + 5) := by ring
    omega
  have h5 : 2 * C + 2 < 2 ^ (2 * C + 2) := Nat.lt_two_pow_self
  have h6 : 2 ^ (4 * C + 4) = 2 ^ (2 * C + 2) * 2 ^ (2 * C + 2) := by
    rw [← pow_add]; ring_nf
  have h7 : (2 * C + 2) * (2 * C + 2) < 2 ^ (2 * C + 2) * 2 ^ (2 * C + 2) :=
    Nat.mul_lt_mul'' h5 h5
  nlinarith

/-- Write `a k = d(p, Gᵏ p)`. If `a 1 + 3 δ < a 2`, then
`a (k + 1) + a (r + 1) + a 2 ≤ a (k + r + 2) + 2 a 1 + 4 δ`. -/
private theorem orbit_excess (G : Γ) (p : S.V)
    (h3 : S.d p (S.act (G ^ 1) p) + 3 * δ < S.d p (S.act (G ^ 2) p)) (k r : ℕ) :
    S.d p (S.act (G ^ (k + 1)) p) + S.d p (S.act (G ^ (r + 1)) p) + S.d p (S.act (G ^ 2) p) ≤
      S.d p (S.act (G ^ (k + r + 2)) p) + 2 * S.d p (S.act (G ^ 1) p) + 4 * δ := by
  have h2 : S.d p (S.act (G ^ 1) p) + 2 * δ < S.d p (S.act (G ^ 2) p) := by omega
  have fk := S.orbit_fwd G p h2 (k + 1)
  have fr := S.orbit_fwd G p h2 r
  have f := S.hyp p (S.act (G ^ (k + 2)) p) (S.act (G ^ (k + r + 2)) p) (S.act (G ^ (k + 1)) p)
  have e1 := S.orbit_dist G p (k + 1) (r + 1)
  have e2 := S.orbit_dist G p (k + 1) 1
  have e3 := S.orbit_dist G p (k + 2) r
  have c1 := S.d_comm (S.act (G ^ (k + r + 2)) p) (S.act (G ^ (k + 1)) p)
  have c2 := S.d_comm (S.act (G ^ (k + 2)) p) (S.act (G ^ (k + r + 2)) p)
  have c3 := S.d_comm (S.act (G ^ (k + 2)) p) (S.act (G ^ (k + 1)) p)
  rw [show k + 1 + (r + 1) = k + r + 2 by ring] at e1
  rw [show k + 1 + 1 = k + 2 by ring] at e2 fk
  rw [show k + 2 + r = k + r + 2 by ring] at e3
  simp only [max_def] at f
  split_ifs at f <;> omega

/-- **Displacement lemma**: let `d(p, G p) + 3 δ < d(p, G² p)`, and let the `G`-orbit of `z` have
the same distances as that of `p` (for instance `z = v p` with `v` commuting with `G`). Then `z`
lies within `7 d(p, G p) + 22 δ` of the orbit of `p` under the integer powers of `G`. -/
private theorem near_orbit (G : Γ) (p z : S.V)
    (h3 : S.d p (S.act (G ^ 1) p) + 3 * δ < S.d p (S.act (G ^ 2) p))
    (hprof : ∀ j : ℕ, S.d z (S.act (G ^ j) z) = S.d p (S.act (G ^ j) p)) :
    ∃ i : ℕ, S.d (S.act (G ^ i) p) z ≤ 7 * S.d p (S.act (G ^ 1) p) + 22 * δ ∨
      S.d p (S.act (G ^ i) z) ≤ 7 * S.d p (S.act (G ^ 1) p) + 22 * δ := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ, ∀ k, S.d p (S.act (G ^ k) p) = A k := ⟨_, fun _ => rfl⟩
  have h2 : A 1 + 2 * δ < A 2 := by rw [← hA, ← hA]; omega
  have h3' : A 1 + 3 * δ < A 2 := by rw [← hA, ← hA]; omega
  have tri2 : A 2 ≤ 2 * A 1 := by
    have t := S.d_tri p (S.act (G ^ 1) p) (S.act (G ^ 2) p)
    have e := S.orbit_dist G p 1 1
    rw [show 1 + 1 = 2 by rfl] at e
    rw [← hA, ← hA]; omega
  have step : ∀ k, A (k + 1) ≤ A k + A 1 := by
    intro k
    have t := S.d_tri p (S.act (G ^ k) p) (S.act (G ^ (k + 1)) p)
    have e := S.orbit_dist G p k 1
    rw [← hA, ← hA, ← hA]; omega
  have hA0 : A 0 = 0 := by rw [← hA]; simp [S.act_one, S.d_self]
  obtain ⟨c, hc⟩ : ∃ c, S.d p z = c := ⟨_, rfl⟩
  set m := c + 2 * A 1 + 8 * δ + 1 with hm
  have hlin := S.orbit_lin G p (by omega) m
  rw [hA 1, hA 2, hA m] at hlin
  have hlam : 1 ≤ A 2 - A 1 - 2 * δ := by omega
  have ham : m ≤ A m := le_trans (by simpa using Nat.mul_le_mul_left m hlam) hlin
  have hcen := S.orbit_center G p h3 m (by omega)
  rw [hA 1, hA 2, hA m, hA (2 * m)] at hcen
  -- distances among x = p, q = Gᵐ p, y = G²ᵐ p, u = z, w = G²ᵐ z
  have dxq : S.d p (S.act (G ^ m) p) = A m := hA m
  have dqy : S.d (S.act (G ^ m) p) (S.act (G ^ (2 * m)) p) = A m := by
    rw [show 2 * m = m + m by ring, S.orbit_dist G p m m, hA]
  have dxy : S.d p (S.act (G ^ (2 * m)) p) = A (2 * m) := hA _
  have duw : S.d z (S.act (G ^ (2 * m)) z) = A (2 * m) := by rw [hprof, hA]
  have dyw : S.d (S.act (G ^ (2 * m)) p) (S.act (G ^ (2 * m)) z) = c := by
    rw [S.act_iso, hc]
  -- Claim A
  have hA' : S.d z (S.act (G ^ m) p) + S.d (S.act (G ^ m) p) (S.act (G ^ (2 * m)) z) + A 2 ≤
      A (2 * m) + 2 * A 1 + 8 * δ := by
    have f1 := S.hyp p (S.act (G ^ (2 * m)) p) z (S.act (G ^ m) p)
    have f2 := S.hyp z (S.act (G ^ (2 * m)) p) (S.act (G ^ (2 * m)) z) (S.act (G ^ m) p)
    have t1 := S.d_tri (S.act (G ^ m) p) z p
    have t2 := S.d_tri (S.act (G ^ m) p) (S.act (G ^ (2 * m)) z) (S.act (G ^ (2 * m)) p)
    have t3 := S.d_tri (S.act (G ^ (2 * m)) p) p z
    have t4 := S.d_tri z (S.act (G ^ (2 * m)) z) (S.act (G ^ (2 * m)) p)
    have c1 := S.d_comm p z
    have c2 := S.d_comm (S.act (G ^ (2 * m)) p) (S.act (G ^ m) p)
    have c3 := S.d_comm z (S.act (G ^ m) p)
    have c4 := S.d_comm (S.act (G ^ (2 * m)) z) (S.act (G ^ m) p)
    have c5 := S.d_comm (S.act (G ^ (2 * m)) p) z
    have c6 := S.d_comm (S.act (G ^ (2 * m)) z) (S.act (G ^ (2 * m)) p)
    have c7 := S.d_comm (S.act (G ^ m) p) p
    have c8 := S.d_comm (S.act (G ^ (2 * m)) p) p
    simp only [max_def] at f1 f2
    split_ifs at f1 f2 <;> omega
  -- Claim B
  let P : ℕ → Prop := fun j => A j ≤ S.d z (S.act (G ^ m) p)
  have P0 : P 0 := by simp only [P, hA0]; omega
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.findGreatest P (2 * m) := ⟨_, rfl⟩
  have hPj : P j := hj ▸ Nat.findGreatest_spec (Nat.zero_le _) P0
  have hj2 : j ≤ 2 * m := hj ▸ Nat.findGreatest_le _
  have hpos : S.d z (S.act (G ^ m) p) ≤ A j + (3 * A 1 + 8 * δ) := by
    rcases Nat.lt_or_ge j (2 * m) with hlt | hge
    · have hn : ¬ P (j + 1) := by
        rw [hj]; exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (by omega)
      simp only [P, not_le] at hn
      have := step j
      omega
    · have : j = 2 * m := le_antisymm hj2 hge
      rw [this]; omega
  -- Claim C
  have duq' : S.d z (S.act (G ^ j) z) = A j := by rw [hprof, hA]
  have dq'w : S.d (S.act (G ^ j) z) (S.act (G ^ (2 * m)) z) = A (2 * m - j) := by
    have := S.orbit_dist G z j (2 * m - j)
    rw [show j + (2 * m - j) = 2 * m by omega] at this
    rw [this, hprof, hA]
  have hexc : A j + A (2 * m - j) + A 2 ≤ A (2 * m) + 2 * A 1 + 4 * δ := by
    rcases Nat.eq_zero_or_pos j with h0 | hjpos
    · subst h0; rw [hA0, Nat.sub_zero]; omega
    rcases Nat.lt_or_ge j (2 * m) with hlt | hge
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      obtain ⟨r, hr⟩ : ∃ r, 2 * m - (k + 1) = r + 1 := ⟨2 * m - (k + 1) - 1, by omega⟩
      have := S.orbit_excess G p h3 k r
      rw [hA, hA, hA, hA, hA, show k + r + 2 = 2 * m by omega] at this
      rw [hr]; exact this
    · have : j = 2 * m := le_antisymm hj2 hge
      rw [this, Nat.sub_self, hA0]; omega
  have hclose := S.close_of_between z (S.act (G ^ (2 * m)) z) (S.act (G ^ m) p)
    (S.act (G ^ j) z) (A 1 + 8 * δ + (2 * A 1 - A 2)) (4 * δ + (2 * A 1 - A 2))
    (3 * A 1 + 8 * δ) (by omega) (by omega) (by omega) (by omega)
  have hR : S.d (S.act (G ^ m) p) (S.act (G ^ j) z) ≤ 7 * A 1 + 22 * δ := by omega
  rw [hA 1]
  rcases Nat.le_total j m with hjm | hjm
  · refine ⟨m - j, Or.inl ?_⟩
    have e : S.d (S.act (G ^ j) (S.act (G ^ (m - j)) p)) (S.act (G ^ j) z) =
        S.d (S.act (G ^ (m - j)) p) z := S.act_iso _ _ _
    rw [← S.act_mul, ← pow_add, show j + (m - j) = m by omega] at e
    rw [← e]; exact hR
  · refine ⟨j - m, Or.inr ?_⟩
    have e : S.d (S.act (G ^ m) p) (S.act (G ^ m) (S.act (G ^ (j - m)) z)) =
        S.d p (S.act (G ^ (j - m)) z) := S.act_iso _ _ _
    rw [← S.act_mul, ← pow_add, show m + (j - m) = j by omega] at e
    rw [← e]; exact hR

/-- **Quasi-convexity of orbits**: if `d(p, G p) + 3 δ < d(p, G² p)`, every point of a geodesic
between `p` and `Gᵏ p` is within `3 d(p, G p) + 6 δ` of some `Gʲ p` with `j ≤ k`. -/
theorem orbit_qc (G : Γ) (p q : S.V)
    (h3 : S.d p (S.act (G ^ 1) p) + 3 * δ < S.d p (S.act (G ^ 2) p)) (k : ℕ)
    (hq : S.d p q + S.d q (S.act (G ^ k) p) = S.d p (S.act (G ^ k) p)) :
    ∃ j ≤ k, S.d q (S.act (G ^ j) p) ≤ 3 * S.d p (S.act (G ^ 1) p) + 6 * δ := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ, ∀ i, S.d p (S.act (G ^ i) p) = A i := ⟨_, fun _ => rfl⟩
  have hA0 : A 0 = 0 := by rw [← hA]; simp [S.act_one, S.d_self]
  have step : ∀ i, A (i + 1) ≤ A i + A 1 := by
    intro i
    have t := S.d_tri p (S.act (G ^ i) p) (S.act (G ^ (i + 1)) p)
    have e := S.orbit_dist G p i 1
    rw [← hA, ← hA, ← hA]; omega
  have tri2 : A 2 ≤ 2 * A 1 := by
    have := step 1; rw [show 1 + 1 = 2 by rfl] at this; omega
  let P : ℕ → Prop := fun j => A j ≤ S.d p q
  have P0 : P 0 := by simp only [P, hA0]; omega
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.findGreatest P k := ⟨_, rfl⟩
  have hPj : P j := hj ▸ Nat.findGreatest_spec (Nat.zero_le _) P0
  have hjk : j ≤ k := hj ▸ Nat.findGreatest_le _
  refine ⟨j, hjk, ?_⟩
  have hk : S.d p q ≤ A k := by rw [← hA]; omega
  have hpos : S.d p q ≤ A j + A 1 := by
    rcases Nat.lt_or_ge j k with hlt | hge
    · have hn : ¬ P (j + 1) := by
        rw [hj]; exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (by omega)
      simp only [P, not_le] at hn
      have := step j; omega
    · have : j = k := le_antisymm hjk hge
      subst this; omega
  -- excess of the orbit point
  have hexc : A j + S.d (S.act (G ^ j) p) (S.act (G ^ k) p) + A 2 ≤ A k + 2 * A 1 + 4 * δ := by
    have e := S.orbit_dist G p j (k - j)
    rw [show j + (k - j) = k by omega, hA] at e
    rw [e]
    rcases Nat.eq_zero_or_pos j with h0 | hjpos
    · subst h0; rw [hA0, Nat.sub_zero]; omega
    rcases Nat.lt_or_ge j k with hlt | hge
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      obtain ⟨r, hr⟩ : ∃ r, k - (i + 1) = r + 1 := ⟨k - (i + 1) - 1, by omega⟩
      have := S.orbit_excess G p h3 i r
      rw [hA, hA, hA, hA, hA, show i + r + 2 = k by omega] at this
      rw [hr]; exact this
    · have : j = k := le_antisymm hjk hge
      subst this; rw [Nat.sub_self, hA0]; omega
  have dpj : S.d p (S.act (G ^ j) p) = A j := hA j
  have dpk : S.d p (S.act (G ^ k) p) = A k := hA k
  have := S.close_of_between p (S.act (G ^ k) p) q (S.act (G ^ j) p) 0 (2 * A 1 + 4 * δ - A 2)
    (A 1) (by omega) (by omega) (by omega) (by omega)
  have e1 := hA 1
  omega

/-- `v` and `G` commute as isometries. -/
abbrev CommG (G v : Γ) : Prop := Function.Commute (S.act v) (S.act G)

/-- If `v` and `G` commute as isometries, so do `v` and the powers of `G`. -/
theorem commG_pow {G v : Γ} (hv : S.CommG G v) (j : ℕ) (x : S.V) :
    S.act v (S.act (G ^ j) x) = S.act (G ^ j) (S.act v x) := by
  let := S.mulAction
  exact (smul_iterate (α := S.V) G j ▸ hv.iterate_right j) x

private theorem commG_zpow {G v : Γ} (hv : S.CommG G v) (n : ℤ) (x : S.V) :
    S.act v (S.act (G ^ n) x) = S.act (G ^ n) (S.act v x) := by
  rcases n with j | j
  · simpa using S.commG_pow hv j x
  · rw [zpow_negSucc]
    have h := S.commG_pow hv (j + 1) (S.act (G ^ (j + 1))⁻¹ x)
    rw [S.act_cancel_inv] at h
    rw [h, S.act_inv_cancel]

private theorem commG_profile {G v : Γ} (hv : S.CommG G v) (p : S.V) (j : ℕ) :
    S.d (S.act v p) (S.act (G ^ j) (S.act v p)) = S.d p (S.act (G ^ j) p) := by
  rw [← S.commG_pow hv, S.act_iso]

private theorem orbit_dist_z (G : Γ) (p : S.V) (m n : ℤ) :
    S.d (S.act (G ^ m) p) (S.act (G ^ n) p) = S.d p (S.act (G ^ (n - m)) p) := by
  have := S.act_iso (G ^ m) p (S.act (G ^ (n - m)) p)
  rw [← S.act_mul, ← zpow_add, add_sub_cancel] at this
  exact this

/-- `G⁻ᵏ` and `Gᵏ` move a point by the same distance. -/
theorem orbit_symm (G : Γ) (p : S.V) (k : ℕ) :
    S.d p (S.act (G ^ (-(k : ℤ))) p) = S.d p (S.act (G ^ k) p) := by
  have := S.orbit_dist_z G p (k : ℤ) 0
  rw [zpow_zero, S.act_one, zero_sub, zpow_natCast] at this
  rw [← this, S.d_comm]

/-- If `d(p, G p) + 3 δ < d(p, G² p)`, then `|n| ≤ d(p, Gⁿ p) ≤ |n| d(p, G p)` for every integer
`n`. -/
private theorem orbit_abs (G : Γ) (p : S.V)
    (h3 : S.d p (S.act (G ^ 1) p) + 3 * δ < S.d p (S.act (G ^ 2) p)) (n : ℤ) :
    n.natAbs ≤ S.d p (S.act (G ^ n) p) ∧
      S.d p (S.act (G ^ n) p) ≤ n.natAbs * S.d p (S.act (G ^ 1) p) := by
  have nat : ∀ k : ℕ, k ≤ S.d p (S.act (G ^ k) p) ∧
      S.d p (S.act (G ^ k) p) ≤ k * S.d p (S.act (G ^ 1) p) := by
    intro k
    constructor
    · have hl := S.orbit_lin G p (by omega) k
      have : k * 1 ≤ k * (S.d p (S.act (G ^ 2) p) - S.d p (S.act (G ^ 1) p) - 2 * δ) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · induction k with
      | zero => simp [S.act_one, S.d_self]
      | succ k ih =>
        have t := S.d_tri p (S.act (G ^ k) p) (S.act (G ^ (k + 1)) p)
        have e := S.orbit_dist G p k 1
        rw [Nat.succ_mul]; omega
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, Int.natAbs_natCast]; exact nat k
  · rw [S.orbit_symm, Int.natAbs_neg, Int.natAbs_natCast]; exact nat k

/-- If `d(p, G p) + 3 δ < d(p, G² p)` and `v` commutes with `G` as an isometry, then `v p` is within
`7 d(p, G p) + 22 δ` of some `Gᵇ p`. -/
private theorem exists_index {G v : Γ} (p : S.V)
    (h3 : S.d p (S.act (G ^ 1) p) + 3 * δ < S.d p (S.act (G ^ 2) p)) (hv : S.CommG G v) :
    ∃ b : ℤ, S.d (S.act (G ^ b) p) (S.act v p) ≤ 7 * S.d p (S.act (G ^ 1) p) + 22 * δ := by
  obtain ⟨i, hi | hi⟩ := S.near_orbit G p (S.act v p) h3 (S.commG_profile hv p)
  · exact ⟨i, by simpa using hi⟩
  · refine ⟨-(i : ℤ), ?_⟩
    have e := S.act_iso (G ^ (-(i : ℤ))) p (S.act (G ^ i) (S.act v p))
    rw [← S.act_mul, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero, S.act_one] at e
    rw [e, zpow_natCast]; exact hi

/-- An integer `b` with `d(Gᵇ p, v p) ≤ 7 d(p, G p) + 22 δ`, or `0` if none exists. Such an index
exists if `d(p, G p) + 3 δ < d(p, G² p)` and `v` commutes with `G` as an isometry. -/
private noncomputable def idx (G : Γ) (p : S.V) (v : Γ) : ℤ := by
  classical
  exact if h : ∃ b : ℤ, S.d (S.act (G ^ b) p) (S.act v p) ≤
      7 * S.d p (S.act (G ^ 1) p) + 22 * δ then Classical.choose h else 0

private theorem idx_spec {G v : Γ} {p : S.V}
    (h3 : S.d p (S.act (G ^ 1) p) + 3 * δ < S.d p (S.act (G ^ 2) p)) (hv : S.CommG G v) :
    S.d (S.act (G ^ S.idx G p v) p) (S.act v p) ≤ 7 * S.d p (S.act (G ^ 1) p) + 22 * δ := by
  classical
  have h := S.exists_index p h3 hv
  unfold idx
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private theorem index_close {G : Γ} {p : S.V}
    (h3 : S.d p (S.act (G ^ 1) p) + 3 * δ < S.d p (S.act (G ^ 2) p)) {m n : ℤ} {K : ℕ}
    (h : S.d (S.act (G ^ m) p) (S.act (G ^ n) p) ≤ K) : (n - m).natAbs ≤ K := by
  rw [S.orbit_dist_z] at h
  exact le_trans (S.orbit_abs G p h3 (n - m)).1 h

private theorem commG_mul {G v w : Γ} (hv : S.CommG G v) (hw : S.CommG G w) :
    S.CommG G (v * w) := by
  intro x; rw [S.act_mul, S.act_mul, hw, hv]

private theorem commG_self (G : Γ) : S.CommG G G := fun _ => rfl

private theorem commG_pow' {G v : Γ} (hv : S.CommG G v) (k : ℕ) : S.CommG G (v ^ k) :=
  fun x => (S.commG_pow hv.symm k x).symm

private theorem commG_zpow' {G v : Γ} (hv : S.CommG G v) (n : ℤ) : S.CommG G (v ^ n) :=
  fun x => (S.commG_zpow hv.symm n x).symm

/-- If `d(p, G p) + 3 δ < d(p, G² p)`, the orbit index is a quasi-morphism on the elements that
commute with `G` as isometries: `|idx (v w) - idx v - idx w| ≤ 3 (7 d(p, G p) + 22 δ)`. -/
private theorem idx_mul {G v w : Γ} {p : S.V}
    (h3 : S.d p (S.act (G ^ 1) p) + 3 * δ < S.d p (S.act (G ^ 2) p)) (hv : S.CommG G v)
    (hw : S.CommG G w) :
    (S.idx G p (v * w) - (S.idx G p v + S.idx G p w)).natAbs ≤
      3 * (7 * S.d p (S.act (G ^ 1) p) + 22 * δ) := by
  have sv := S.idx_spec h3 hv
  have sw := S.idx_spec h3 hw
  have svw := S.idx_spec h3 (S.commG_mul hv hw)
  set b := S.idx G p v
  set b' := S.idx G p w
  have e1 : S.d (S.act v (S.act (G ^ b') p)) (S.act v (S.act w p)) =
      S.d (S.act (G ^ b') p) (S.act w p) := S.act_iso _ _ _
  rw [S.commG_zpow hv, ← S.act_mul v w] at e1
  have e2 : S.d (S.act (G ^ b') (S.act (G ^ b) p)) (S.act (G ^ b') (S.act v p)) =
      S.d (S.act (G ^ b) p) (S.act v p) := S.act_iso _ _ _
  rw [← S.act_mul, ← zpow_add] at e2
  have t := S.d_tri (S.act (G ^ (b' + b)) p) (S.act (G ^ b') (S.act v p)) (S.act v (S.act w p))
  rw [← S.act_mul v w] at t
  have t2 := S.d_tri (S.act (G ^ (b' + b)) p) (S.act (v * w) p) (S.act (G ^ S.idx G p (v * w)) p)
  have c := S.d_comm (S.act (G ^ S.idx G p (v * w)) p) (S.act (v * w) p)
  have hc := S.index_close h3 (m := b' + b) (n := S.idx G p (v * w))
    (K := 3 * (7 * S.d p (S.act (G ^ 1) p) + 22 * δ)) (by omega)
  rw [show S.idx G p (v * w) - (b + b') = S.idx G p (v * w) - (b' + b) by ring]
  exact hc

/-- If `d(p, G p) + 3 δ < d(p, G² p)`, two elements that commute with `G` as isometries and act in
the same way have orbit indices that differ by at most `2 (7 d(p, G p) + 22 δ)`. -/
private theorem idx_congr {G v w : Γ} {p : S.V}
    (h3 : S.d p (S.act (G ^ 1) p) + 3 * δ < S.d p (S.act (G ^ 2) p)) (hv : S.CommG G v)
    (hw : S.CommG G w) (hvw : ∀ x, S.act v x = S.act w x) :
    (S.idx G p v - S.idx G p w).natAbs ≤ 2 * (7 * S.d p (S.act (G ^ 1) p) + 22 * δ) := by
  have sv := S.idx_spec h3 hv
  have sw := S.idx_spec h3 hw
  rw [hvw] at sv
  have t := S.d_tri (S.act (G ^ S.idx G p w) p) (S.act w p) (S.act (G ^ S.idx G p v) p)
  have c := S.d_comm (S.act (G ^ S.idx G p v) p) (S.act w p)
  exact S.index_close h3 (by omega)

private theorem idx_G {G : Γ} {p : S.V}
    (h3 : S.d p (S.act (G ^ 1) p) + 3 * δ < S.d p (S.act (G ^ 2) p)) (m : ℤ) :
    (S.idx G p (G ^ m) - m).natAbs ≤ 7 * S.d p (S.act (G ^ 1) p) + 22 * δ := by
  have s := S.idx_spec h3 (S.commG_zpow' (S.commG_self G) m)
  have := S.index_close h3 s
  rw [← Int.natAbs_neg]; rw [show -(S.idx G p (G ^ m) - m) = m - S.idx G p (G ^ m) by ring]
  exact this

private theorem pow_disp (v : Γ) (p : S.V) (k : ℕ) :
    S.d p (S.act (v ^ k) p) ≤ k * S.d p (S.act v p) := by
  induction k with
  | zero => simp [S.act_one, S.d_self]
  | succ k ih =>
    have t := S.d_tri p (S.act (v ^ k) p) (S.act (v ^ (k + 1)) p)
    have e := S.orbit_dist v p k 1
    rw [pow_one] at e
    rw [Nat.succ_mul]; omega

private theorem act_mul_pow {a b : Γ} (hab : ∀ x, S.act a (S.act b x) = S.act b (S.act a x)) (k : ℕ)
    (x : S.V) : S.act ((a * b) ^ k) x = S.act (a ^ k * b ^ k) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    calc S.act ((a * b) ^ (k + 1)) x = S.act ((a * b) ^ k) (S.act (a * b) x) := by
          rw [pow_succ, S.act_mul]
      _ = S.act (a ^ k) (S.act (b ^ k) (S.act a (S.act b x))) := by
          rw [ih, S.act_mul, S.act_mul]
      _ = S.act (a ^ k) (S.act a (S.act (b ^ k) (S.act b x))) := by
          rw [S.commG_pow (G := b) (v := a) hab k (S.act b x)]
      _ = S.act (a ^ (k + 1) * b ^ (k + 1)) x := by
          rw [S.act_mul, pow_succ, pow_succ, S.act_mul, S.act_mul]

/-- **Powers up to a predicate `Triv`**: let `d(p, G p) + 3 δ < d(p, G² p)`, and let `h` commute
with `G` as an isometry. Suppose that, for some `ρ ≥ 1`, every `w` that commutes with `G` as an
isometry satisfies `Triv` or `k ≤ ρ d(p, wᵏ p)` for every `k`. Then some `h ^ q * G ^ (-j)`, with
`q ≥ 1` and an integer `j` that may be `0`, satisfies `Triv`. -/
theorem commens_core {G h : Γ} {p : S.V}
    (h3 : S.d p (S.act (G ^ 1) p) + 3 * δ < S.d p (S.act (G ^ 2) p)) (hh : S.CommG G h)
    (ρ : ℕ) (hρ : 1 ≤ ρ) (Triv : Γ → Prop)
    (gapw : ∀ w : Γ, S.CommG G w → Triv w ∨ ∀ k : ℕ, k ≤ ρ * S.d p (S.act (w ^ k) p)) :
    ∃ q : ℕ, 0 < q ∧ ∃ j : ℤ, Triv (h ^ q * G ^ (-j)) := by
  classical
  set a1 := S.d p (S.act (G ^ 1) p) with ha1
  set R := 7 * a1 + 22 * δ with hR
  have tri2 : S.d p (S.act (G ^ 2) p) ≤ 2 * a1 := by
    have t := S.d_tri p (S.act (G ^ 1) p) (S.act (G ^ 2) p)
    have e := S.orbit_dist G p 1 1
    rw [show 1 + 1 = 2 by rfl] at e; omega
  have ha1pos : 1 ≤ a1 := by omega
  -- the subadditive sequence
  let f : ℕ → ℝ := fun k => (S.idx G p (h ^ k) : ℝ) + 3 * R
  have hsub : Subadditive f := by
    intro m n
    have := S.idx_mul h3 (S.commG_pow' hh m) (S.commG_pow' hh n)
    rw [← pow_add] at this
    have h2 : (S.idx G p (h ^ (m + n)) : ℝ) ≤ S.idx G p (h ^ m) + S.idx G p (h ^ n) + 3 * R := by
      have : S.idx G p (h ^ (m + n)) ≤ S.idx G p (h ^ m) + S.idx G p (h ^ n) + 3 * (R : ℤ) := by
        omega
      exact_mod_cast this
    simp only [f]; linarith
  set c := S.d p (S.act h p) with hc
  have hidx_bd : ∀ k : ℕ, (S.idx G p (h ^ k)).natAbs ≤ k * c + R := by
    intro k
    have s := S.idx_spec h3 (S.commG_pow' hh k)
    have t := S.d_tri p (S.act (h ^ k) p) (S.act (G ^ S.idx G p (h ^ k)) p)
    have c1 := S.d_comm (S.act (G ^ S.idx G p (h ^ k)) p) (S.act (h ^ k) p)
    have pd := S.pow_disp h p k
    rw [← hc] at pd
    have := (S.orbit_abs G p h3 (S.idx G p (h ^ k))).1
    omega
  have hbdd : BddBelow (Set.range fun k => f k / k) := by
    refine ⟨-(c : ℝ), ?_⟩
    rintro _ ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · subst h0; simp
    · have hb := hidx_bd k
      have : (-(k * c + R : ℕ) : ℝ) ≤ S.idx G p (h ^ k) := by
        have : -((k * c + R : ℕ) : ℤ) ≤ S.idx G p (h ^ k) := by omega
        exact_mod_cast this
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      rw [le_div_iff₀ hkpos]
      simp only [f]
      push_cast at this ⊢
      nlinarith
  have hlim := hsub.tendsto_lim hbdd
  set τ := hsub.lim
  -- idx (h^k) / k → τ
  have hlim' : Filter.Tendsto (fun k : ℕ => (S.idx G p (h ^ k) : ℝ) / k) Filter.atTop (nhds τ) := by
    have h0 : Filter.Tendsto (fun k : ℕ => (3 * R : ℝ) / k) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have := hlim.sub h0
    simp only [sub_zero] at this
    refine this.congr' ?_
    filter_upwards with k
    simp only [f]; ring
  -- Dirichlet
  set n := ρ * a1 with hn
  have hnpos : 0 < n := Nat.mul_pos (by omega) (by omega)
  obtain ⟨j, q, hq, hqn, hdir⟩ := Real.exists_int_int_abs_mul_sub_le τ hnpos
  obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = q' := ⟨q.toNat, (Int.toNat_of_nonneg hq.le).symm⟩
  have hq' : 0 < q' := by exact_mod_cast hq
  refine ⟨q', hq', j, ?_⟩
  set w := h ^ q' * G ^ (-j) with hw
  have hwc : S.CommG G w := S.commG_mul (S.commG_pow' hh q') (S.commG_zpow' (S.commG_self G) _)
  rcases gapw w hwc with ht | hgap
  · exact ht
  exfalso
  -- idx (w^k) / k → q τ - j
  have hcomm : ∀ x, S.act (h ^ q') (S.act (G ^ (-j)) x) = S.act (G ^ (-j)) (S.act (h ^ q') x) :=
    fun x => S.commG_zpow (S.commG_pow' hh q') (-j) x
  have herr : ∀ k : ℕ, |(S.idx G p (w ^ k) : ℝ) - (S.idx G p (h ^ (q' * k)) - j * k)| ≤ 6 * R := by
    intro k
    have e1 := S.idx_congr h3 (S.commG_pow' hwc k)
      (S.commG_mul (S.commG_pow' (S.commG_pow' hh q') k)
        (S.commG_pow' (S.commG_zpow' (S.commG_self G) (-j)) k))
      (S.act_mul_pow hcomm k)
    have e2 := S.idx_mul h3 (S.commG_pow' (S.commG_pow' hh q') k)
      (S.commG_pow' (S.commG_zpow' (S.commG_self G) (-j)) k)
    have e3 := S.idx_G h3 (-(j * k))
    rw [← pow_mul] at e1 e2
    rw [← zpow_natCast (G ^ (-j)), ← zpow_mul, neg_mul] at e1 e2
    have : |(S.idx G p (w ^ k) - (S.idx G p (h ^ (q' * k)) - j * k) : ℤ)| ≤ 6 * (R : ℤ) := by
      rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have hsubseq : Filter.Tendsto (fun k : ℕ => (S.idx G p (h ^ (q' * k)) : ℝ) / k) Filter.atTop
      (nhds (q' * τ)) := by
    have hk : Filter.Tendsto (fun k : ℕ => q' * k) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop' hq'
    have := (hlim'.comp hk).const_mul (q' : ℝ)
    refine this.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk1
    simp only [Function.comp, Nat.cast_mul]
    have : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have : (q' : ℝ) ≠ 0 := by exact_mod_cast hq'.ne'
    field_simp
  have hwlim : Filter.Tendsto (fun k : ℕ => (S.idx G p (w ^ k) : ℝ) / k) Filter.atTop
      (nhds (q' * τ - j)) := by
    have hmain : Filter.Tendsto (fun k : ℕ => ((S.idx G p (h ^ (q' * k)) : ℝ) - j * k) / k)
        Filter.atTop (nhds (q' * τ - j)) := by
      refine (hsubseq.sub (tendsto_const_nhds (x := (j : ℝ)))).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk1
      have : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      field_simp
    have hsmall : Filter.Tendsto (fun k : ℕ => ((S.idx G p (w ^ k) : ℝ) -
        (S.idx G p (h ^ (q' * k)) - j * k)) / k) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (fun k => ?_) (tendsto_const_div_atTop_nhds_zero_nat (6 * R : ℝ))
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (herr k) (Nat.cast_nonneg _)
    have := hmain.add hsmall
    simp only [add_zero] at this
    refine this.congr' ?_
    filter_upwards with k
    ring
  -- lower bound from the gap
  have hlow : ∀ k : ℕ, 1 ≤ k → (1 : ℝ) / n - R / (a1 * k) ≤ |(S.idx G p (w ^ k) : ℝ) / k| := by
    intro k hk1
    have g := hgap k
    have s := S.idx_spec h3 (S.commG_pow' hwc k)
    have t := S.d_tri p (S.act (G ^ S.idx G p (w ^ k)) p) (S.act (w ^ k) p)
    have ub := (S.orbit_abs G p h3 (S.idx G p (w ^ k))).2
    rw [← ha1] at ub s
    rw [← hR] at s
    have hk' : k ≤ ρ * ((S.idx G p (w ^ k)).natAbs * a1 + R) :=
      le_trans g (Nat.mul_le_mul_left _ (by omega))
    have hkR : (k : ℝ) ≤ ρ * (|(S.idx G p (w ^ k) : ℝ)| * a1 + R) := by
      have : ((S.idx G p (w ^ k)).natAbs : ℝ) = |(S.idx G p (w ^ k) : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [← this]; exact_mod_cast hk'
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have ha1p : (0 : ℝ) < a1 := by exact_mod_cast ha1pos
    have hρp : (0 : ℝ) < ρ := by exact_mod_cast hρ
    rw [abs_div, Nat.abs_cast, hn]
    push_cast
    set I := |(S.idx G p (w ^ k) : ℝ)|
    have e1 : (1 : ℝ) / (ρ * a1) - R / (a1 * k) = (k - ρ * R) / (ρ * a1 * k) := by
      field_simp
    have e2 : I / k = (ρ * a1 * I) / (ρ * a1 * k) := by
      field_simp
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hlowlim : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / n - R / (a1 * k)) Filter.atTop
      (nhds (1 / n)) := by
    have : Filter.Tendsto (fun k : ℕ => (R : ℝ) / (a1 * k)) Filter.atTop (nhds 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat ((R : ℝ) / a1))
      refine this.congr' ?_
      filter_upwards with k
      rw [div_div]
    simpa using (tendsto_const_nhds (x := (1 : ℝ) / n)).sub this
  have hge := le_of_tendsto_of_tendsto hlowlim (hwlim.abs)
    (Filter.eventually_atTop.2 ⟨1, fun k hk => hlow k hk⟩)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  have : (1 : ℝ) / (n + 1) < 1 / n := by
    apply one_div_lt_one_div_of_lt hnr; linarith
  have hdir' : |(q' : ℝ) * τ - j| ≤ 1 / (n + 1) := by exact_mod_cast hdir
  linarith

/-- **The gap does not depend on the base point**: if `k ≤ ρ d(x₀, Rᵏ x₀)` for every natural number
`k`, for one vertex `x₀`, then `|k| ≤ ρ d(p, Rᵏ p)` for every integer `k` and every vertex `p`. -/
theorem gap_everywhere {x₀ : S.V} {R : Γ} {ρ : ℕ}
    (h : ∀ k : ℕ, k ≤ ρ * S.d x₀ (S.act (R ^ k) x₀)) (p : S.V) (k : ℤ) :
    k.natAbs ≤ ρ * S.d p (S.act (R ^ k) p) := by
  set c := S.d x₀ p
  set m := 2 * ρ * c + 1
  -- subadditivity along the powers of `R ^ k`
  have hsub : S.d p (S.act ((R ^ k) ^ m) p) ≤ m * S.d p (S.act (R ^ k) p) := S.pow_disp _ p m
  -- comparison with the base point
  have hcmp : S.d x₀ (S.act ((R ^ k) ^ m) x₀) ≤ S.d p (S.act ((R ^ k) ^ m) p) + 2 * c := by
    have t1 := S.d_tri x₀ p (S.act ((R ^ k) ^ m) x₀)
    have t2 := S.d_tri p (S.act ((R ^ k) ^ m) p) (S.act ((R ^ k) ^ m) x₀)
    have e := S.act_iso ((R ^ k) ^ m) p x₀
    have c1 := S.d_comm p x₀
    omega
  have hg := S.gap_int h (k * m)
  rw [zpow_mul, zpow_natCast] at hg
  have habs : (k * (m : ℤ)).natAbs = k.natAbs * m := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [habs] at hg
  -- `|k| m ≤ ρ (m d + 2 c)`, so `|k| ≤ ρ d` because `m > 2 ρ c`
  have h1 : k.natAbs * m ≤ ρ * (m * S.d p (S.act (R ^ k) p)) + ρ * (2 * c) := by
    have := Nat.mul_le_mul_left ρ (le_trans hcmp (Nat.add_le_add_right hsub _))
    rw [Nat.mul_add] at this
    exact le_trans hg this
  by_contra hcon
  push Not at hcon
  have h2 : (ρ * S.d p (S.act (R ^ k) p) + 1) * m ≤ k.natAbs * m := Nat.mul_le_mul_right _ hcon
  have h3 : ρ * (m * S.d p (S.act (R ^ k) p)) = ρ * S.d p (S.act (R ^ k) p) * m := by ring
  have h4 : ρ * (2 * c) < m := by simp only [m]; nlinarith
  nlinarith

end GSpace

end MathlibExt.GroupTheory.SmallCancellation.Internal
