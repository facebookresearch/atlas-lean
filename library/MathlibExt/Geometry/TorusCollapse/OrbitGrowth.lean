/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.Residues
import Mathlib.Tactic.Linarith

/-!
# Growth of the number of nearby lattice translates

Tripling each shift and adding a short representative of any residue
class gives distinct new shifts. Iteration increases the orbit count
by a factor of at least `m ^ n` at scale `2 * m` when `m` is a power
of three and all classes have representatives at the original scale.
-/

namespace MathlibExt.Geometry.TorusCollapse.Axis

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "D(" n ")" => Fin n → ℤ

variable {n : ℕ} {l ε : ℝ} (A : Axis n l ε)

local notation "F(" n ")" => Fin n → ZMod 3

/-- The finite set of shifts with displacement at height `t` at most `R`. -/
@[expose] public noncomputable def ball (t R : ℝ) : Finset (D(n)) :=
  (A.bounds.finite_translates (A.σ t) (A.σ t) R).toFinset

/-- Membership in a displacement ball is the closed distance condition. -/
public theorem mem_ball {t R : ℝ} {k : D(n)} :
    k ∈ A.ball t R ↔ A.displacement t k ≤ R := Set.Finite.mem_toFinset _

/-- A displacement ball of nonnegative radius contains the zero shift. -/
public theorem zero_mem (t : ℝ) {R : ℝ} (h : 0 ≤ R) : 0 ∈ A.ball t R := by
  rw [A.mem_ball]
  simpa [displacement, A.G.distance_self] using h

private theorem triple_injective (u : F(n) → D(n)) (hu : ∀ a, reduce (u a) = a) :
    Function.Injective (fun p : (D(n)) × (F(n)) => (3 : ℕ) • p.1 + u p.2) := by
  have aux (k : D(n)) (a : F(n)) : reduce ((3 : ℕ) • k + u a) = a := by
    rw [map_add, hu, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self,
      zero_smul, zero_add]
  rintro ⟨k, a⟩ ⟨j, b⟩ h
  change (3 : ℕ) • k + u a = (3 : ℕ) • j + u b at h
  have hab := congrArg reduce h
  rw [aux, aux] at hab
  subst b
  have hkj := add_right_cancel h
  have he : k = j := by
    ext i
    have hi := congrFun hkj i
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at hi
    omega
  rw [he]

variable {t r : ℝ}

private theorem ball_mono (t : ℝ) {R S : ℝ} (h : R ≤ S) :
    (A.ball t R).card ≤ (A.ball t S).card :=
  Finset.card_le_card fun _ hk => A.mem_ball.mpr ((A.mem_ball.mp hk).trans h)

private theorem triple_count (hu : ∀ a : F(n), ∃ k, reduce k = a ∧ A.displacement t k ≤ r)
    (R : ℝ) :
    (A.ball t R).card * 3 ^ n ≤ (A.ball t (3 * R + r)).card := by
  classical
  choose u hv hw using hu
  have h := Finset.card_le_card_of_injOn
    (s := (A.ball t R).product (Finset.univ : Finset (F(n))))
    (t := A.ball t (3 * R + r)) _ (by
      rintro ⟨k, a⟩ h
      have hk := A.mem_ball.mp (Finset.mem_product.mp h).1
      apply A.mem_ball.mpr
      exact (A.add_le t ((3 : ℕ) • k) (u a)).trans
        (add_le_add ((A.nsmul_le t k 3).trans (by norm_num; linarith)) (hw a)))
    (triple_injective u hv).injOn
  simpa [Finset.card_product, Fintype.card_fun, ZMod.card] using h

/-- If every residue class has displacement at most `r ≥ 0` for some
representative at height `t`, the ball of radius `2 * m * r` has at
least `m ^ n` times as many shifts as the ball of radius `r` for
`m = 3 ^ a`. -/
public theorem growth (hr : 0 ≤ r)
    (hu : ∀ v : F(n), ∃ k, reduce k = v ∧ A.displacement t k ≤ r)
    {m a : ℕ} (hm : m = 3 ^ a) :
    (A.ball t r).card * m ^ n ≤ (A.ball t (2 * m * r)).card := by
  suffices (A.ball t r).card * m ^ n ≤ (A.ball t (2 * m * r - r)).card by
    exact this.trans (A.ball_mono _ (sub_le_self _ hr))
  subst m
  induction a with
  | zero => simp [show 2 * r - r = r by ring]
  | succ a ih =>
    rw [pow_succ, mul_pow, ← mul_assoc]
    apply (Nat.mul_le_mul_right _ ih).trans
    apply (A.triple_count hu _).trans
    apply A.ball_mono
    push_cast
    linarith

end MathlibExt.Geometry.TorusCollapse.Axis
