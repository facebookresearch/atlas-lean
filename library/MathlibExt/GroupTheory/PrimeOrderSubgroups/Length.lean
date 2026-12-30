/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# Word lengths and coarse geometry in natural numbers

`Len G` is a length function on a group `G` with values in `ℕ` whose left-invariant metric `Len.D`
is discretely geodesic and has finite balls; the word length of a finite generating family is an
example. `Len.Hyp δ` is the four-point condition for this metric, which makes `G` a hyperbolic
group. Distances are natural numbers throughout, so that estimates are linear arithmetic.

## Main definitions

* `Len.Near B u p`: `p` is a nearest point to `u` in `B`.
* `Len.QC B κ`: `B` is quasiconvex with constant `κ`.
* `Len.PR B C`: two points either have nearest points in `B` at distance at most `C`, or the path
  through their nearest points is a geodesic up to `C`.
* `Len.Line p K`: the sequence `p` is a coarse line.

## Main results

* `Len.QC.pr`: a quasiconvex subset of a hyperbolic group has the property `Len.PR`.
* `Len.broken_line`: a broken line whose segments are long compared with the backtracking at its
  vertices does not backtrack globally.
* `Len.Line.qc`: a coarse line is quasiconvex.
-/

@[expose] public section

namespace PrimeOrderSubgroups

/-- A length function on a group whose left-invariant metric is discretely geodesic and proper. -/
structure Len (G : Type*) [Group G] where
  /-- The length of an element. -/
  l : G → ℕ
  /-- The identity has length zero. -/
  one : l 1 = 0
  /-- Only the identity has length zero. -/
  eq_one : ∀ g, l g = 0 → g = 1
  /-- An element and its inverse have the same length. -/
  inv : ∀ g, l g⁻¹ = l g
  /-- The length is subadditive. -/
  mul : ∀ g h, l (g * h) ≤ l g + l h
  /-- Each `k ≤ l g` is the length of some `h` on a geodesic from `1` to `g`. -/
  geod : ∀ g k, k ≤ l g → ∃ h, l h = k ∧ k + l (h⁻¹ * g) = l g
  /-- Balls are finite. -/
  fin : ∀ n, {g | l g ≤ n}.Finite

namespace Len

variable {G : Type*} [Group G] (ℓ : Len G)

/-- The left-invariant metric of a length function: `D u v` is the length of `u⁻¹ * v`. -/
def D (u v : G) : ℕ := ℓ.l (u⁻¹ * v)

/-- The distance from a point to itself is zero. -/
@[simp] theorem D_self (u : G) : ℓ.D u u = 0 := by simp [D, ℓ.one]

/-- The metric `Len.D` is symmetric. -/
theorem D_comm (u v : G) : ℓ.D u v = ℓ.D v u := by
  unfold D
  rw [← ℓ.inv]
  simp

/-- The metric `Len.D` satisfies the triangle inequality. -/
theorem D_tri (u v w : G) : ℓ.D u w ≤ ℓ.D u v + ℓ.D v w := by
  unfold D
  have := ℓ.mul (u⁻¹ * v) (v⁻¹ * w)
  simpa [mul_assoc] using this

/-- The metric `Len.D` is invariant under left multiplication. -/
@[simp] theorem D_mul (g u v : G) : ℓ.D (g * u) (g * v) = ℓ.D u v := by
  simp [D, mul_assoc]

/-- The distance from `1` to `g` is the length of `g`. -/
theorem D_one (g : G) : ℓ.D 1 g = ℓ.l g := by simp [D]

/-- Two points at distance zero are equal. -/
theorem eq_of_D (u v : G) (h : ℓ.D u v = 0) : u = v := by
  have := ℓ.eq_one _ h
  exact (inv_mul_eq_one.1 this)

/-- For each `k ≤ D u v`, some point on a geodesic from `u` to `v` has distance `k` from `u`. -/
theorem exists_between (u v : G) (k : ℕ) (h : k ≤ ℓ.D u v) :
    ∃ m, ℓ.D u m = k ∧ k + ℓ.D m v = ℓ.D u v := by
  obtain ⟨a, ha, hb⟩ := ℓ.geod (u⁻¹ * v) k h
  refine ⟨u * a, by simp [D, ha], ?_⟩
  unfold D
  rw [← hb]
  simp [mul_assoc]

/-- The four-point condition with constant `δ`, which says that the metric is hyperbolic. -/
def Hyp (δ : ℕ) : Prop := ∀ x y z w,
  ℓ.D x z + ℓ.D y w ≤ ℓ.D x y + ℓ.D z w + δ ∨ ℓ.D x z + ℓ.D y w ≤ ℓ.D x w + ℓ.D y z + δ

/-- `p` is a nearest point to `u` in `B`. -/
def Near (B : Set G) (u p : G) : Prop := p ∈ B ∧ ∀ q ∈ B, ℓ.D u p ≤ ℓ.D u q

/-- Every point has a nearest point in a nonempty set. -/
theorem exists_near {B : Set G} (hB : B.Nonempty) (u : G) : ∃ p, ℓ.Near B u p := by
  classical
  have h : ∃ n, ∃ p ∈ B, ℓ.D u p = n := by
    obtain ⟨p, hp⟩ := hB
    exact ⟨_, p, hp, rfl⟩
  obtain ⟨p, hp, hn⟩ := Nat.find_spec h
  refine ⟨p, hp, fun q hq => ?_⟩
  rw [hn]
  exact Nat.find_min' h ⟨q, hq, rfl⟩

private theorem near_mul {B : Set G} {u p : G} (h : ℓ.Near B u p) (g : G) :
    ℓ.Near ((fun x => g * x) '' B) (g * u) (g * p) := by
  refine ⟨⟨p, h.1, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  simpa using h.2 q hq

/-- `B` is quasiconvex: geodesics between points of `B` stay within distance `κ` of `B`. -/
def QC (B : Set G) (κ : ℕ) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, ∀ m, ℓ.D p m + ℓ.D m q = ℓ.D p q → ∃ b ∈ B, ℓ.D m b ≤ κ

/-- Projection property: nearest points of `u`, `v` in `B` are `C`-close or nearly on a geodesic. -/
def PR (B : Set G) (C : ℕ) : Prop :=
  ∀ u v p q, ℓ.Near B u p → ℓ.Near B v q →
    ℓ.D u p + ℓ.D p q + ℓ.D q v ≤ ℓ.D u v + C ∨ ℓ.D p q ≤ C

variable {ℓ}

private theorem near_corner {δ κ : ℕ} (H : ℓ.Hyp δ) {B : Set G} (hB : ℓ.QC B κ) {u p q : G}
    (hp : ℓ.Near B u p) (hq : q ∈ B) :
    ℓ.D u p + ℓ.D p q ≤ ℓ.D u q + 2 * κ + 2 * δ + 1 := by
  -- the point of `[p, q]` at distance the Gromov product
  have t1 := ℓ.D_tri u q p
  have t2 := ℓ.D_tri p u q
  have c1 := ℓ.D_comm p u
  have c2 := ℓ.D_comm q p
  obtain ⟨m, hm1, hm2⟩ := ℓ.exists_between p q ((ℓ.D u p + ℓ.D p q - ℓ.D u q) / 2) (by omega)
  obtain ⟨b, hb, hmb⟩ := hB p hp.1 q hq m (by omega)
  have h1 := hp.2 b hb
  have h2 := ℓ.D_tri u m b
  have h3 := H u p m q
  have c3 := ℓ.D_comm m p
  omega

/-- In a hyperbolic group, a quasiconvex set has the projection property `Len.PR`. -/
theorem QC.pr {δ κ : ℕ} (H : ℓ.Hyp δ) {B : Set G} (hB : ℓ.QC B κ) :
    ℓ.PR B (4 * κ + 5 * δ + 2) := by
  intro u v p q hp hq
  have h1 := near_corner H hB hp hq.1
  have h2 := near_corner H hB hq hp.1
  have h3 := H u p q v
  have c1 := ℓ.D_comm q p
  have c2 := ℓ.D_comm v q
  have c3 := ℓ.D_comm v p
  omega

/-- In a set with the property `Len.PR`, nearest points of one point are at distance at most `C`. -/
theorem PR.diam {B : Set G} {C : ℕ} (h : ℓ.PR B C) {u p q : G} (hp : ℓ.Near B u p)
    (hq : ℓ.Near B u q) : ℓ.D p q ≤ C := by
  have h1 := h u u p q hp hq
  have := ℓ.D_self u
  omega

/-- A point of `B` is its own nearest point in `B`. -/
theorem near_self {B : Set G} {u : G} (hu : u ∈ B) : ℓ.Near B u u :=
  ⟨hu, fun q _ => by simp⟩

/-! ### Broken lines -/

/-- A broken line with long segments is nearly geodesic at `p j`, from `p 0` to `p (j + 1)`. -/
theorem broken_step {δ k : ℕ} (H : ℓ.Hyp δ) {p : ℕ → G}
    (h1 : ∀ i, ℓ.D (p i) (p (i + 1)) + ℓ.D (p (i + 1)) (p (i + 2)) ≤ ℓ.D (p i) (p (i + 2)) + 2 * k)
    (h2 : ∀ i, 2 * k + 2 * δ + 1 ≤ ℓ.D (p i) (p (i + 1))) (j : ℕ) :
    ℓ.D (p 0) (p j) + ℓ.D (p j) (p (j + 1)) ≤ ℓ.D (p 0) (p (j + 1)) + 2 * k + δ := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
    have a1 := h1 j
    have a2 := h2 j
    have a3 := H (p 0) (p j) (p (j + 1)) (p (j + 2))
    change ℓ.D (p 0) (p (j + 1)) + ℓ.D (p (j + 1)) (p (j + 2)) ≤ _
    have : p (j + 1 + 1) = p (j + 2) := rfl
    rw [this]
    omega

/-- A broken line with long segments is nearly geodesic at `p j`, from `p i` to `p m`. -/
theorem broken_line {δ k : ℕ} (H : ℓ.Hyp δ) {p : ℤ → G}
    (h1 : ∀ i, ℓ.D (p i) (p (i + 1)) + ℓ.D (p (i + 1)) (p (i + 2)) ≤ ℓ.D (p i) (p (i + 2)) + 2 * k)
    (h2 : ∀ i, 2 * k + 2 * δ + 1 ≤ ℓ.D (p i) (p (i + 1))) {i j m : ℤ} (hij : i ≤ j) (hjm : j ≤ m) :
    ℓ.D (p i) (p j) + ℓ.D (p j) (p m) ≤ ℓ.D (p i) (p m) + 2 * k + 2 * δ := by
  rcases hjm.eq_or_lt with rfl | hjm
  · simp; omega
  -- forwards from `p i` to `p (j+1)`
  have f1 : ℓ.D (p i) (p j) + ℓ.D (p j) (p (j + 1)) ≤ ℓ.D (p i) (p (j + 1)) + 2 * k + δ := by
    obtain ⟨n, rfl⟩ := Int.le.dest hij
    have := broken_step H (p := fun a : ℕ => p (i + a)) (k := k) (fun a => by
      have := h1 (i + a)
      push_cast
      simpa [add_assoc] using this) (fun a => by
      have := h2 (i + a)
      push_cast
      simpa [add_assoc] using this) n
    push_cast at this
    simpa [add_assoc] using this
  -- backwards from `p m` to `p j`
  have f2 : ℓ.D (p m) (p (j + 1)) + ℓ.D (p (j + 1)) (p j) ≤ ℓ.D (p m) (p j) + 2 * k + δ := by
    obtain ⟨n, hn⟩ := Int.le.dest (show j + 1 ≤ m by omega)
    have := broken_step H (p := fun a : ℕ => p (m - a)) (k := k) (fun a => by
      have := h1 (m - a - 2)
      have e1 : m - (a : ℤ) - 2 + 1 = m - (a + 1 : ℕ) := by push_cast; ring
      have e2 : m - (a : ℤ) - 2 + 2 = m - a := by ring
      have e3 : m - (a : ℤ) - 2 = m - (a + 2 : ℕ) := by push_cast; ring
      rw [e1, e2, e3] at this
      rw [ℓ.D_comm (p (m - a)) _, ℓ.D_comm (p (m - (a + 1 : ℕ))) (p (m - (a + 2 : ℕ))),
        ℓ.D_comm (p (m - a)) _]
      omega) (fun a => by
      have := h2 (m - a - 1)
      have e1 : m - (a : ℤ) - 1 + 1 = m - a := by ring
      have e3 : m - (a : ℤ) - 1 = m - (a + 1 : ℕ) := by push_cast; ring
      rw [e1, e3] at this
      rw [ℓ.D_comm]
      omega) n
    have e1 : m - (n : ℤ) = j + 1 := by omega
    have e2 : m - ((n + 1 : ℕ) : ℤ) = j := by push_cast; omega
    rw [e1, e2] at this
    simpa using this
  have a1 := h2 j
  have a3 := H (p i) (p (j + 1)) (p j) (p m)
  have a3' := H (p i) (p j) (p (j + 1)) (p m)
  have c1 := ℓ.D_comm (p m) (p (j + 1))
  have c2 := ℓ.D_comm (p m) (p j)
  have c3 := ℓ.D_comm (p (j + 1)) (p j)
  omega

/-- A coarse line: a sequence with steps at most `K` which backtracks by at most `K`. -/
structure Line (ℓ : Len G) (p : ℤ → G) (K : ℕ) : Prop where
  /-- Consecutive points are at distance at most `K`. -/
  step : ∀ i, ℓ.D (p i) (p (i + 1)) ≤ K
  /-- The sequence does not backtrack by more than `K`. -/
  mid : ∀ i j m, i ≤ j → j ≤ m → ℓ.D (p i) (p j) + ℓ.D (p j) (p m) ≤ ℓ.D (p i) (p m) + K

/-- Some point between `p i` and `p m` on a coarse line is at distance `k` to `k + K` from `p i`. -/
theorem Line.exists_mid {p : ℤ → G} {K : ℕ} (hp : ℓ.Line p K) {i m : ℤ} (him : i ≤ m) (k : ℕ)
    (hk : k ≤ ℓ.D (p i) (p m)) :
    ∃ j, i ≤ j ∧ j ≤ m ∧ k ≤ ℓ.D (p i) (p j) ∧ ℓ.D (p i) (p j) ≤ k + K := by
  obtain ⟨n, rfl⟩ := Int.le.dest him
  induction n with
  | zero =>
    simp only [Int.natCast_zero, add_zero] at hk
    exact ⟨i, le_rfl, by simp, hk, by simp⟩
  | succ n ih =>
    by_cases h : k ≤ ℓ.D (p i) (p (i + n))
    · obtain ⟨j, h1, h2, h3, h4⟩ := ih (by omega) h
      exact ⟨j, h1, by push_cast; omega, h3, h4⟩
    · refine ⟨i + (n + 1 : ℕ), by push_cast; omega, le_rfl, hk, ?_⟩
      have h1 := ℓ.D_tri (p i) (p (i + n)) (p (i + (n + 1 : ℕ)))
      have h2 := hp.step (i + n)
      have e : i + ((n + 1 : ℕ) : ℤ) = i + n + 1 := by push_cast; ring
      rw [e] at h1 ⊢
      omega

private theorem Line.qc_aux {δ K : ℕ} (H : ℓ.Hyp δ) {p : ℤ → G} (hp : ℓ.Line p K) {i m : ℤ}
    (him : i ≤ m) {x : G} (hx : ℓ.D (p i) x + ℓ.D x (p m) = ℓ.D (p i) (p m)) :
    ∃ j, i ≤ j ∧ j ≤ m ∧ ℓ.D x (p j) ≤ 2 * K + δ := by
  obtain ⟨j, h1, h2, h3, h4⟩ := hp.exists_mid him (ℓ.D (p i) x) (by omega)
  refine ⟨j, h1, h2, ?_⟩
  have h5 := hp.mid i j m h1 h2
  have h6 := H (p i) x (p m) (p j)
  have c1 := ℓ.D_comm (p m) (p j)
  omega

/-- In a hyperbolic group, the points of a coarse line form a quasiconvex set. -/
theorem Line.qc {δ K : ℕ} (H : ℓ.Hyp δ) {p : ℤ → G} (hp : ℓ.Line p K) :
    ℓ.QC (Set.range p) (2 * K + δ) := by
  rintro _ ⟨i, rfl⟩ _ ⟨m, rfl⟩ x hx
  rcases le_total i m with him | him
  · obtain ⟨j, -, -, h⟩ := hp.qc_aux H him hx
    exact ⟨_, ⟨j, rfl⟩, h⟩
  · obtain ⟨j, -, -, h⟩ := hp.qc_aux H him (x := x) (by
      rw [ℓ.D_comm (p m) x, ℓ.D_comm x (p i), ℓ.D_comm (p m) (p i)]
      omega)
    exact ⟨_, ⟨j, rfl⟩, h⟩

end Len

end PrimeOrderSubgroups
