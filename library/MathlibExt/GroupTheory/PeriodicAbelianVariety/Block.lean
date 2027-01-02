/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Anchor
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-! # Two noncommuting elements controlled by joint displacement -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric
open scoped commutatorElement

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ E A : ℝ} {x y g f : G} {o : X}

/-- Transitivity of commutation through a nonidentity element. -/
@[expose] public def RigidCentre (G : Type*) [Group G] : Prop :=
  ∀ a b c : G, b ≠ 1 → Commute a b → Commute b c → Commute a c

/-- The commutator term used to turn an anchor into a word vanishing on abelian groups. -/
@[expose] public def turn (a x : G) : G := ⁅a ^ 100000, x⁆

/-- A long block based on the two commutators with the anchor. -/
@[expose] public def block (x y : G) : G :=
  turn (anchor x y) x ^ (10 ^ 65 : ℕ) * turn (anchor x y) y ^ 100000

/-- The element separating successive powers of the block. -/
@[expose] public def spacer (x y : G) : G := anchor x y ^ (10 ^ 130 : ℕ)

/-- A lower bound for the shift of a positive power, with error `6 * n * δ`, for shift greater
than `8 * δ` on a nonempty δ-hyperbolic vertex space with `1 ≤ δ`. -/
public theorem shift_power_lower [Nonempty X] (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (hd : 1 ≤ δ) (hg : 8 * δ < shift X g) {n : ℕ} (hn : 1 ≤ n) :
    n * shift X g - 6 * n * δ ≤ shift X (g ^ n) := by
  obtain ⟨z, hz⟩ := min_vertex v (g ^ n)
  linarith [lower_power v h hd hn g hg z, shift_le g z]

private theorem commute_of_near_power (ac : Movers G X A) {a b c : G} {n : ℕ}
    (hc : Commute b c) (hl : A + 100 * (mv a o + 2 * dist (b • o) (a ^ n • o) + mv c o) <
      mv b o) : Commute a c := by
  have h₁ : mv a (a ^ n • o) = mv a o := by
    unfold mv
    rw [← mul_smul, ← pow_succ', pow_succ, mul_smul, dist_smul]
  have h₂ : mv c (b • o) = mv c o := by
    unfold mv
    rw [← mul_smul, ← hc.eq, mul_smul, dist_smul]
  have h₃ := mv_other a (b • o) (a ^ n • o)
  have hd : 0 ≤ dist (b • o) (a ^ n • o) := dist_nonneg
  apply ac a c o (b • o) _ hl <;> linarith [mv_nonneg a o, mv_nonneg c o]

/-- For isometric actions, the bounds `10 ^ 30 * E` and `E` on the input moves give a bound of
`10 ^ 36 * E` for the turn. -/
public theorem turn_upper (ha : mv g o ≤ 10 ^ 30 * E) (hx : mv x o ≤ E) :
    mv (turn g x) o ≤ 10 ^ 36 * E := by
  have hp : mv (g ^ 100000) o ≤ 100000 * mv g o := by
    simpa only [Nat.cast_ofNat] using mv_pow g o 100000
  unfold turn
  rw [commutatorElement_def]
  have h₁ := mv_mul (g ^ 100000 * x) (g ^ 100000)⁻¹ o
  have h₂ := mv_mul (g ^ 100000 * x * (g ^ 100000)⁻¹) x⁻¹ o
  rw [mv_inv] at h₁ h₂
  linarith [mv_mul (g ^ 100000) x o, mv_nonneg x o]

private theorem turn_long [Nonempty X] (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (ac : Movers G X A) (rig : ConjRigid G) (hd : 1 ≤ δ) (ha : 0 ≤ A)
    (he : 10 ^ 150 * (δ + A + 1) ≤ E) (r : Reflects G 100000)
    (hg : E / 10 ^ 8 ≤ shift X g) (hn : ¬ Commute g x) :
    E / 10 ^ 10 ≤ shift X (turn g x) ∧ ¬ Commute g (turn g x) := by
  have hne : ¬ Commute g (x * g⁻¹ * x⁻¹) := by
    intro hc
    exact hn (rig _ _ (by simpa [mul_assoc] using hc.inv_right))
  have H := product_lower v h ac rig hd ha (le_refl 100000) (le_refl 100000) r r hne
  rw [conj_pow, inv_pow, ← mul_assoc, ← mul_assoc, ← commutatorElement_def] at H
  have ht := le_of_max_le_left H
  norm_num only [Nat.cast_ofNat] at ht
  constructor
  · unfold turn; linarith
  · intro hc
    have H₁ := hc.inv_right.mul_right ((Commute.refl g).pow_right 100000)
    rw [show (turn g x)⁻¹ * g ^ 100000 = x * g ^ 100000 * x⁻¹ by
      rw [turn, commutatorElement_def]; group, ← conj_pow] at H₁
    exact hn (rig _ _ (r _ _ H₁))

private theorem dominant [Nonempty X] (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (ac : Movers G X A) (rig : ConjRigid G) (hd : 1 ≤ δ) (ha : 0 ≤ A)
    (he : 10 ^ 150 * (δ + A + 1) ≤ E) (r : Reflects G 100000)
    (rn : Reflects G (10 ^ 65)) (hg : E / 10 ^ 10 ≤ shift X g)
    (hf : shift X f ≤ 10 ^ 36 * E) :
    10 ^ 47 * E ≤ shift X (g ^ (10 ^ 65 : ℕ) * f ^ 100000) := by
  by_cases hc : Commute g f
  · have H := commute_shift v h hd hc (10 ^ 65) 100000
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at H
    linarith
  · have H := le_of_max_le_left (product_lower v h ac rig hd ha (by decide)
      (le_refl 100000) rn r hc)
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at H
    linarith

/-- Bounds on block shift and on block and spacer movement, with noncommutation of the block
with the spacer and with its inverse times `y`. -/
public structure Controlled (x y : G) (o : X) (E : ℝ) : Prop where
  /-- The block has shift at least `E / 10 ^ 6`. -/
  lower : E / 10 ^ 6 ≤ shift X (block x y)
  /-- The block moves the chosen vertex by at most `10 ^ 102 * E`. -/
  upper : mv (block x y) o ≤ 10 ^ 102 * E
  /-- The spacer moves the chosen vertex by at most `10 ^ 160 * E`. -/
  spacer_bound : mv (spacer x y) o ≤ 10 ^ 160 * E
  /-- The block does not commute with the spacer. -/
  first : ¬ Commute (block x y) (spacer x y)
  /-- The block does not commute with the inverse spacer multiplied by `y`. -/
  second : ¬ Commute (block x y) ((spacer x y)⁻¹ * y)

private theorem make_block (p : Balanced x y o E) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (ac : Movers G X A) (rig : ConjRigid G)
    (ct : RigidCentre G) (hd : 1 ≤ δ) (ha : 0 ≤ A) (he : 10 ^ 150 * (δ + A + 1) ≤ E)
    (r : Reflects G 100000) (rn : Reflects G (10 ^ 65)) (hne : ¬ Commute x y)
    (hg : E / 10 ^ 8 ≤ shift X g) (hu : mv g o ≤ 10 ^ 30 * E) :
    let t := turn g x ^ (10 ^ 65 : ℕ) * turn g y ^ 100000
    E / 10 ^ 6 ≤ shift X t ∧ mv t o ≤ 10 ^ 102 * E ∧ ¬ Commute g t := by
  have : Nonempty X := ⟨o⟩
  let t := turn g x ^ (10 ^ 65 : ℕ) * turn g y ^ 100000
  have hu₁ := turn_upper hu p.left
  have hu₂ := turn_upper hu p.right
  have ht₁ := mv_pow (turn g x) o (10 ^ 65)
  have ht₂ := mv_pow (turn g y) o 100000
  rw [Nat.cast_pow, Nat.cast_ofNat] at ht₁
  rw [Nat.cast_ofNat] at ht₂
  have ht : mv t o ≤ 10 ^ 102 * E := by
    unfold t
    linarith [mv_mul (turn g x ^ (10 ^ 65 : ℕ)) (turn g y ^ 100000) o]
  refine ⟨?_, ht, ?_⟩
  · by_cases hc : Commute g x
    · have hne' : g ≠ 1 := by
        intro ho
        have hm := shift_le g o
        rw [ho, mv, one_smul, dist_self] at hm
        subst g
        linarith
      have hy : ¬ Commute g y := fun e => hne (ct x g y hne' hc.symm e)
      obtain ⟨hl, _⟩ := turn_long v h ac rig hd ha he r hg hy
      have h₁ := shift_power_lower v h hd (g := turn g y) (by linarith)
        (by decide : 1 ≤ 100000)
      rw [Nat.cast_ofNat] at h₁
      have hx : turn g x = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (hc.pow_left _).eq
      rw [hx, one_pow, one_mul]
      linarith
    · have H := dominant v h ac rig hd ha he r rn (turn_long v h ac rig hd ha he r hg hc).1
        ((shift_le _ o).trans hu₂)
      exact le_trans (show E / 10 ^ 6 ≤ 10 ^ 47 * E by linarith) H
  · by_cases hc : Commute g x
    · have hne' : g ≠ 1 := by
        intro ho
        have hm := shift_le g o
        rw [ho, mv, one_smul, dist_self] at hm
        subst g
        linarith
      have hy : ¬ Commute g y := fun e => hne (ct x g y hne' hc.symm e)
      have hx : turn g x = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (hc.pow_left _).eq
      rw [hx, one_pow, one_mul]
      exact fun H => (turn_long v h ac rig hd ha he r hg hy).2 (r _ _ H)
    · obtain ⟨hl, hn⟩ := turn_long v h ac rig hd ha he r hg hc
      have H := dominant v h ac rig hd ha he r rn hl ((shift_le _ o).trans hu₂)
      have hdist : dist (t • o) (turn g x ^ (10 ^ 65 : ℕ) • o) = mv (turn g y ^ 100000) o := by
        rw [dist_comm, show t = _ from rfl, mul_smul, dist_smul]; rfl
      intro hct
      apply hn
      symm
      apply commute_of_near_power (o := o) (n := 10 ^ 65) ac (show Commute t g from hct.symm)
      rw [hdist]
      change 10 ^ 47 * E ≤ shift X t at H
      linarith [shift_le t o]

/-- For isometric actions, moves bounded by `E` give an anchor move at most `10 ^ 30 * E`. -/
public theorem anchor_upper (px : mv x o ≤ E) (py : mv y o ≤ E) :
    mv (anchor x y) o ≤ 10 ^ 30 * E := by
  have hp := mv_pow x o 100000
  have hq := mv_pow y o 100000
  have hx := mv_mul (x ^ 100000 * y ^ 100000) (x ^ 100000)⁻¹ o
  have hy := mv_mul (x ^ 100000 * y ^ 100000 * (x ^ 100000)⁻¹) (y ^ 100000)⁻¹ o
  rw [mv_inv] at hx hy
  have hu : mv ⁅x ^ 100000, y ^ 100000⁆ o ≤ 400000 * E := by
    rw [commutatorElement_def]
    rw [Nat.cast_ofNat] at hp hq
    linarith [mv_mul (x ^ 100000) (y ^ 100000) o, px, py]
  have ht := mv_pow ⁅x ^ 100000, y ^ 100000⁆ o 1000000000000000000000000
  have hw := mv_pow (x * y) o 100000
  rw [Nat.cast_ofNat] at ht hw
  unfold anchor
  apply (mv_mul _ _ _).trans
  linarith [mv_mul x y o, px, py, mv_nonneg x o]

/-- Block control at a large joint minimum of a noncommuting pair under the action, rigidity
and power-reflection hypotheses below. -/
public theorem controlled_of_balanced (p : Balanced x y o E) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (ac : Movers G X A) (rig : ConjRigid G)
    (ct : RigidCentre G) (hd : 1 ≤ δ) (ha : 0 ≤ A) (he : 10 ^ 150 * (δ + A + 1) ≤ E)
    (r : Reflects G 100000) (r' : Reflects G 1000000000000000000000000)
    (rn : Reflects G (10 ^ 65)) (rs : Reflects G (10 ^ 130)) (hne : ¬ Commute x y) :
    Controlled x y o E := by
  have : Nonempty X := ⟨o⟩
  have he' : 10 ^ 40 * (δ + A + 1) ≤ E := by linarith
  have hg := anchor_large p v h ac rig hd ha he' r r' hne
  have hu := anchor_upper p.left p.right
  obtain ⟨hl, ht, hn⟩ := make_block p v h ac rig ct hd ha he r rn hne hg hu
  change E / 10 ^ 6 ≤ shift X (block x y) at hl
  change mv (block x y) o ≤ 10 ^ 102 * E at ht
  change ¬ Commute (anchor x y) (block x y) at hn
  refine ⟨hl, ht, ?_, fun hc => hn (rs _ _ hc).symm, ?_⟩
  · have H := mv_pow (anchor x y) o (10 ^ 130)
    rw [Nat.cast_pow, Nat.cast_ofNat] at H
    exact H.trans (by linarith)
  · intro hc
    have hs := shift_power_lower v h hd (g := (anchor x y)⁻¹)
      (by rw [shift_inv]; linarith) (by decide : 1 ≤ (10 ^ 130 : ℕ))
    rw [Nat.cast_pow, Nat.cast_ofNat, shift_inv, inv_pow] at hs
    have hh : dist (((spacer x y)⁻¹ * y) • o) (((anchor x y)⁻¹ ^ (10 ^ 130 : ℕ)) • o) =
        mv y o := by
      rw [inv_pow, mul_smul, dist_comm, spacer, dist_smul]; rfl
    apply hn
    have hj : Commute (anchor x y)⁻¹ (block x y) := by
      apply commute_of_near_power (o := o) (n := 10 ^ 130) ac hc.symm
      rw [hh, mv_inv]
      have hi := mv_mul ((spacer x y)⁻¹ * y) y⁻¹ o
      rw [mul_inv_cancel_right, mv_inv, mv_inv] at hi
      rw [shift_inv] at hs
      have hs' := hs.trans (shift_le (spacer x y) o)
      linarith [p.right]
    simpa using hj.inv_left

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
