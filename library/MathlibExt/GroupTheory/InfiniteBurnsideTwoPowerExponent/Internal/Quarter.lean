/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.Algebra
import Mathlib.Tactic

/-!
# Quarter-turns in groups separated by dihedral homomorphisms

Suppose `IsTame n G`, `n = 128 * m` and `θ : G →* DihedralGroup n` hits `r 1`. Given any four
elements of `ker θ`, some `q` maps to `r (32 * m)` and commutes with all four; each
`q⁻¹ * s * q * s⁻¹` is central of order dividing two.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open DihedralGroup

variable {G H : Type*} [Group G] [Group H] {n : ℕ}

private def doubleOrKill (x u : G) : G := x * (u * x * u⁻¹)

private def quarter (m : ℕ) (t a b c d : G) : G :=
  doubleOrKill (doubleOrKill (doubleOrKill (doubleOrKill (t ^ (2 * m)) a) b) c) d

private theorem map_quarter (f : G →* H) (m : ℕ) (t a b c d : G) :
    f (quarter m t a b c d) = quarter m (f t) (f a) (f b) (f c) (f d) := by
  simp only [quarter, doubleOrKill, map_mul, map_inv, map_pow]

private theorem double_r (i : ZMod n) (u : DihedralGroup n) :
    doubleOrKill (r i) u = 1 ∨
      doubleOrKill (r i) u = r (i + i) ∧ ∀ j, Commute (r j) u := by
  rcases u with u | u
  · right
    constructor
    · simp only [doubleOrKill, inv_r, r_mul_r]; congr 1; ring
    · intro j; rw [Commute, SemiconjBy, r_mul_r, r_mul_r, add_comm]
  · left
    simp only [doubleOrKill, inv_sr, sr_mul_r, sr_mul_sr, r_mul_r]
    rw [← r_zero]; congr 1; ring

private theorem quarter_dihedral {m : ℕ} (hn : n = 128 * m) (t a b c d : DihedralGroup n) :
    ∃ i : ZMod n, quarter m t a b c d = r i ∧ 4 * i = 0 ∧
      Commute (r i) a ∧ Commute (r i) b ∧ Commute (r i) c ∧ Commute (r i) d := by
  have id : ∀ u : DihedralGroup n, doubleOrKill 1 u = 1 := fun u => by simp [doubleOrKill]
  have zero : ∀ q : DihedralGroup n, q = 1 → ∃ i : ZMod n, q = r i ∧ 4 * i = 0 ∧
      Commute (r i) a ∧ Commute (r i) b ∧ Commute (r i) c ∧ Commute (r i) d := by
    rintro _ rfl
    exact ⟨0, r_zero.symm, mul_zero _, Commute.one_left _, Commute.one_left _,
      Commute.one_left _, Commute.one_left _⟩
  unfold quarter
  rcases t with i | i
  case sr =>
    apply zero
    rw [pow_mul, pow_two, sr_mul_self, one_pow, id, id, id, id]
  rw [r_pow]
  rcases double_r (i * ((2 * m : ℕ) : ZMod n)) a with h | ⟨h, ha⟩
  · apply zero; rw [h, id, id, id]
  rw [h]
  let j := i * ((2 * m : ℕ) : ZMod n)
  rcases double_r (j + j) b with h | ⟨h, hb⟩
  · apply zero; rw [h, id, id]
  rw [h]
  let k := j + j + (j + j)
  rcases double_r k c with h | ⟨h, hc⟩
  · apply zero; rw [h, id]
  rw [h]
  rcases double_r (k + k) d with h | ⟨h, hd⟩
  · exact zero _ h
  refine ⟨_, h, ?_, ha _, hb _, hc _, hd _⟩
  have e : (128 : ZMod n) * m = 0 := by
    have h : ((128 * m : ℕ) : ZMod n) = 0 := by rw [← hn]; exact ZMod.natCast_self _
    push_cast at h
    exact h
  dsimp [k, j]; push_cast; linear_combination i * e

private theorem quarter_central {i : ZMod n} (hi : 4 * i = 0) (s : DihedralGroup n) :
    let z := (r i)⁻¹ * s * r i * s⁻¹
    z * z = 1 ∧ ∀ x, Commute z x := by
  have rot : ∀ j : ZMod n, j + j = 0 → r j * r j = 1 ∧ ∀ x, Commute (r j) x := by
    intro j h
    refine ⟨by rw [r_mul_r, h, r_zero], ?_⟩
    rintro (k | k)
    · rw [Commute, SemiconjBy, r_mul_r, r_mul_r, add_comm]
    · rw [Commute, SemiconjBy, r_mul_sr, sr_mul_r]; congr 1; linear_combination -h
  rcases s with j | j
  · have e : (r i)⁻¹ * r j * r i * (r j)⁻¹ = 1 := by
      simp only [inv_r, r_mul_r]; rw [← r_zero]; congr 1; ring
    dsimp only; rw [e]; exact ⟨one_mul _, fun _ => Commute.one_left _⟩
  · simp only [inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr]
    apply rot; linear_combination -hi

/-- Suppose `IsTame n G`, `n = 128 * m` and `θ : G →* DihedralGroup n` hits `r 1`. Given any four
elements of `ker θ`, some `q` maps to `r (32 * m)` and commutes with all four; each
`q⁻¹ * s * q * s⁻¹` is central of order dividing two. -/
theorem IsTame.quarter_turn (hG : IsTame n G) {m : ℕ} (hn : n = 128 * m)
    (θ : G →* DihedralGroup n) {t a b c d : G} (ht : θ t = r 1) (ha : θ a = 1)
    (hb : θ b = 1) (hc : θ c = 1) (hd : θ d = 1) :
    ∃ q : G, θ q = r (32 * (m : ZMod n)) ∧ Commute q a ∧ Commute q b ∧ Commute q c ∧
      Commute q d ∧ ∀ s, let z := q⁻¹ * s * q * s⁻¹; z * z = 1 ∧ ∀ x, Commute z x := by
  let q := quarter m t a b c d
  have spec : ∀ f : G →* DihedralGroup n, ∃ i : ZMod n, f q = r i ∧ 4 * i = 0 ∧
      Commute (r i) (f a) ∧ Commute (r i) (f b) ∧ Commute (r i) (f c) ∧ Commute (r i) (f d) := by
    intro f
    dsimp [q]; rw [map_quarter]; exact quarter_dihedral hn _ _ _ _ _
  have comm : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d → Commute q x := by
    intro x hx
    apply hG.separates
    intro f
    obtain ⟨i, hi, -, ca, cb, cc, cd⟩ := spec f
    rw [map_mul, map_mul, hi]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ca.eq
    · exact cb.eq
    · exact cc.eq
    · exact cd.eq
  refine ⟨q, ?_, comm a (by simp), comm b (by simp), comm c (by simp), comm d (by simp), ?_⟩
  · dsimp [q]
    rw [map_quarter, ht, ha, hb, hc, hd]
    simp only [quarter, doubleOrKill, inv_one, one_mul, mul_one, r_one_pow, r_mul_r]
    congr 1; push_cast; ring
  · intro s
    let z := q⁻¹ * s * q * s⁻¹
    have prop : ∀ f : G →* DihedralGroup n, f z * f z = 1 ∧ ∀ x, Commute (f z) x := by
      intro f
      obtain ⟨i, hi, h4, -⟩ := spec f
      simp only [z, map_mul, map_inv, hi]
      exact quarter_central h4 (f s)
    refine ⟨hG.separates _ _ (fun f => ?_), fun x => hG.separates _ _ (fun f => ?_)⟩
    · rw [map_mul, map_one]; exact (prop f).1
    · change f (z * x) = f (x * z)
      rw [map_mul f z x, map_mul f x z]; exact ((prop f).2 (f x)).eq

/-- For `n = 128 * m > 0`, a nonzero `i : ZMod n` with `i + i = 0` equals `64 * m`. -/
theorem half_eq_of_sq {m : ℕ} (hn : n = 128 * m) (hn0 : 0 < n)
    {i : ZMod n} (hi : i ≠ 0) (h : i + i = 0) : i = 64 * (m : ZMod n) := by
  have : NeZero n := ⟨hn0.ne'⟩
  have he := (i.neg_eq_self_iff.mp (neg_eq_iff_add_eq_zero.mpr h)).resolve_left hi
  calc i = (i.val : ZMod n) := (ZMod.natCast_zmod_val _).symm
    _ = 64 * (m : ZMod n) := by rw [show i.val = 64 * m by omega]; push_cast; rfl

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
