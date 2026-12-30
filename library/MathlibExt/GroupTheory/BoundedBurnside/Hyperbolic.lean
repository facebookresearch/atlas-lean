/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

/-!
# Four-point hyperbolic distance functions
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnside

-- The four-point constant here is the allowed additive error in a sum of two distances.
structure Hyp {α : Type*} (d : α → α → ℝ) (δ : ℝ) : Prop where
  self : ∀ a, d a a = 0
  symm : ∀ a b, d a b = d b a
  tri : ∀ a b c, d a c ≤ d a b + d b c
  four : ∀ a b c e, d a c + d b e ≤ d a b + d c e + δ ∨ d a c + d b e ≤ d b c + d a e + δ

-- Position coordinate along `(p,q)`.
noncomputable def pos {α : Type*} (d : α → α → ℝ) (p q u : α) : ℝ := (d p u - d q u + d p q) / 2

namespace Hyp

variable {α : Type*} {d : α → α → ℝ} {δ : ℝ}

theorem nonneg (H : Hyp d δ) (a b : α) : 0 ≤ d a b := by
  have := H.tri a b a
  rw [H.self, H.symm b a] at this
  linarith

theorem convex (H : Hyp d δ) {p q m p' q' m' : α} {M e : ℝ} (hp : d p p' ≤ M) (hq : d q q' ≤ M)
    (h1 : d p' m' = d p m) (h2 : d q' m' = d q m) (he : d p m + d m q ≤ d p q + e) :
    d m m' ≤ M + e + δ := by
  have e1 := H.symm m p
  have e2 := H.symm m' q
  have e3 := H.symm m' p
  have t1 := H.tri p p' m'
  have t2 := H.tri q q' m'
  have e4 := H.symm q m
  rcases H.four m p m' q with a | a <;> linarith

theorem delta_nonneg (H : Hyp d δ) (a : α) : 0 ≤ δ := by
  have h := H.self a
  rcases H.four a a a a with c | c <;> linarith

theorem middle (H : Hyp d δ) {x y x' y' v : α} {M e : ℝ} (hx : d x x' ≤ M) (hy : d y y' ≤ M)
    (he : d x' v + d v y' ≤ d x' y' + e) (h1 : M + δ + e < d x' v) (h2 : M + 2 * δ + e < d v y') :
    d x v + d v y ≤ d x y + e + 2 * δ := by
  have e1 := H.symm x' x
  have e2 := H.symm y' v
  have e3 := H.symm y v
  have n1 := H.nonneg x v
  have n2 := H.nonneg y v
  rcases H.four x' x y' v with a | a
  · linarith
  · rcases H.four x y y' v with b | b <;> linarith

-- Three estimates for the position of the image of an interior point.
theorem shift (H : Hyp d δ) {x y x' y' v v' : α} {M e : ℝ} (hx : d x x' ≤ M) (hy : d y y' ≤ M)
    (hD : d x' y' = d x y) (hv1 : d x' v' = d x v) (hv2 : d v' y' = d v y)
    (he : d x v + d v y ≤ d x y + e) (h1 : M + δ + e < d x v) (h2 : M + 2 * δ + e < d v y) :
    d x v' + d v' y ≤ d x y + e + 2 * δ ∧ d x v' - d x v ≤ d x y' - d x y + δ ∧
      d x y' - d x y - e - δ ≤ d x v' - d x v := by
  refine ⟨H.middle hx hy (by linarith) (by linarith) (by linarith), ?_⟩
  have e1 := H.symm x' x
  have e2 := H.symm y' v'
  have e3 := H.symm y v'
  have n1 := H.nonneg x v'
  have n2 := H.nonneg y v'
  have t1 := H.tri x v' y
  rcases H.four x' x y' v' with a | a
  · linarith
  · rcases H.four x y y' v' with b | b
    · constructor <;> linarith
    · linarith

theorem close (H : Hyp d δ) {x y a b : α} {e : ℝ} (ha : d x a + d a y ≤ d x y + e)
    (hb : d x b + d b y ≤ d x y + e) : d a b ≤ |d x a - d x b| + e + δ := by
  have e1 := H.symm y b
  have e2 := H.symm a y
  have h3 := le_abs_self (d x a - d x b)
  have h4 := neg_le_abs (d x a - d x b)
  rcases H.four x a y b with c | c <;> linarith

-- Excess bound for a point between two projections.
theorem between (H : Hyp d δ) {p q m u u' : α} {e : ℝ} (hm : d p m + d m q ≤ d p q + e)
    (h1 : pos d p q u ≤ pos d p q m) (h2 : pos d p q m ≤ pos d p q u')
    (h3 : pos d p q u + δ / 2 < pos d p q u') : d u m + d m u' ≤ d u u' + 3 * δ + 2 * e := by
  unfold pos at h1 h2 h3
  have e1 := H.symm m q
  have e2 := H.symm u q
  have e3 := H.symm u' q
  have e4 := H.symm u m
  have e5 := H.symm q p
  have e6 := H.symm m p
  have e7 := H.symm u' m
  have e8 := H.symm u p
  have e9 := H.symm u' p
  have e10 := H.symm u u'
  have t1 := H.tri p m q
  rcases H.four p u u' q with c | c
  · linarith
  · rcases H.four p m q u' with a | a <;> rcases H.four p m q u with b | b <;> linarith

section Orbit

-- Invariance of pairwise distances under simultaneous shifts of integer indices.
def Homog (d : α → α → ℝ) (x : ℤ → α) : Prop := ∀ i j k, d (x (i + k)) (x (j + k)) = d (x i) (x j)

variable {x : ℤ → α}

theorem homog_dist (hx : Homog d x) (i : ℤ) (m : ℕ) : d (x i) (x (i + m)) = d (x 0) (x m) := by
  have := hx 0 m i
  rwa [zero_add, add_comm (m : ℤ)] at this

-- Growth from a gap between the first two displacements.
theorem grow (H : Hyp d δ) (hx : Homog d x) {κ : ℝ} (hκ : 0 < κ)
    (h : d (x 0) (x 1) + δ + κ ≤ d (x 0) (x 2)) (m : ℕ) :
    d (x 0) (x m) + κ ≤ d (x 0) (x (m + 1 : ℕ)) := by
  have hδ := H.delta_nonneg (x 0)
  have e1 := homog_dist hx 1 1
  have e2 := homog_dist hx 0 1
  norm_num at e1 e2
  induction m with
  | zero =>
    have t := H.tri (x 0) (x 1) (x 2)
    have := H.self (x 0)
    simp only [Nat.cast_zero, zero_add, Nat.cast_one]
    linarith
  | succ m ih =>
    have e3 := homog_dist hx 1 (m + 1)
    have e4 := homog_dist hx 2 m
    rw [show (1 : ℤ) + (m + 1 : ℕ) = (m + 1 + 1 : ℕ) by push_cast; ring] at e3
    rw [show (2 : ℤ) + (m : ℕ) = (m + 1 + 1 : ℕ) by push_cast; ring] at e4
    rcases H.four (x 0) (x 1) (x 2) (x (m + 1 + 1 : ℕ)) with a | a <;> linarith

theorem grow_linear (H : Hyp d δ) (hx : Homog d x) {κ : ℝ} (hκ : 0 < κ)
    (h : d (x 0) (x 1) + δ + κ ≤ d (x 0) (x 2)) (m : ℕ) : κ * m ≤ d (x 0) (x m) := by
  induction m with
  | zero => simp [H.self]
  | succ m ih =>
    have := H.grow hx hκ h m
    push_cast at *
    linarith

theorem line (H : Hyp d δ) (hx : Homog d x) {s : ℝ} (h1 : s + 2 * δ < d (x 0) (x 1))
    (h2 : 2 * d (x 0) (x 1) - s ≤ d (x 0) (x 2)) (a b : ℕ) :
    d (x 0) (x a) + d (x 0) (x b) ≤ d (x 0) (x (a + b : ℕ)) + s + 2 * δ := by
  have hδ := H.delta_nonneg (x 0)
  have hs : 0 ≤ s := by
    have t := H.tri (x 0) (x 1) (x 2)
    have e1 := homog_dist hx 1 1
    norm_num at e1
    linarith
  have g := H.grow hx (κ := d (x 0) (x 1) - s - δ) (by linarith) (by linarith)
  rcases a with _ | a
  · simp only [Nat.cast_zero, H.self, zero_add]
    linarith
  · have ga := g a
    have gb := g b
    have e1 := homog_dist hx a 1
    have e2 := homog_dist hx a (b + 1)
    have e3 := homog_dist hx (a + 1) b
    rw [show (a : ℤ) + (b + 1 : ℕ) = (a + 1 + b : ℕ) by push_cast; ring] at e2
    rw [show (a : ℤ) + 1 + (b : ℕ) = (a + 1 + b : ℕ) by push_cast; ring] at e3
    push_cast at *
    rcases H.four (x 0) (x a) (x (a + 1)) (x (a + 1 + b)) with c | c <;> linarith

-- Bound on the second displacement for periodic orbits.
theorem torsion (H : Hyp d δ) (hx : Homog d x) {n : ℕ} (hn : 0 < n) (h : d (x 0) (x n) = 0) :
    d (x 0) (x 2) ≤ d (x 0) (x 1) + δ := by
  by_contra hc
  push Not at hc
  have := H.grow_linear hx (κ := d (x 0) (x 2) - d (x 0) (x 1) - δ) (by linarith) (by linarith) n
  rw [h] at this
  have h2 : 0 < (d (x 0) (x 2) - d (x 0) (x 1) - δ) * n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    apply mul_pos <;> linarith
  linarith

end Orbit

end Hyp

end MathlibExt.GroupTheory.BoundedBurnside
