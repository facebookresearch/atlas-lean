/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.PeriodicBounds
import Mathlib.Tactic.Linarith

/-!
# Distance to a lattice orbit

Translation preserves the action of each chain for a periodic metric.
The reverse metric comparison bounds the integer vectors contributing
to a distance sublevel, so the minimum over any nonempty family of
translates is attained.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {G : SmoothMetric E(n)} {B : ℝ}

private theorem translate_le (hp : G.Periodic) (x y : E(n)) (k : Fin n → ℤ) :
    G.distance (x + shift k) (y + shift k) ≤ G.distance x y := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  obtain ⟨h, he⟩ := admits_of_lt hr
  suffices G.Admits (x + shift k) (y + shift k) r from this.le
  refine ⟨h, he.mono ?_⟩
  rintro m ⟨X, hx, hy, ha⟩
  refine ⟨fun j => X j + shift k, by simp [hx], by simp [hy], ?_⟩
  unfold Periodic at hp
  simpa only [action, sq, add_sub_add_right_eq_sub, hp] using ha

/-- Simultaneously translating the endpoints by a lattice vector preserves
the distance for a periodic metric. -/
public theorem Periodic.translate (hp : G.Periodic) (x y : E(n)) (k : Fin n → ℤ) :
    G.distance (x + shift k) (y + shift k) = G.distance x y := by
  apply le_antisymm (translate_le hp x y k)
  simpa using translate_le hp (x + shift k) (y + shift k) (-k)

/-- Under uniform bounds, at most finitely many integer translates
of `y` lie at distance at most `R` from `x`. -/
public theorem Bounds.finite_translates (h : G.Bounds B) (x y : E(n)) (R : ℝ) :
    {k : Fin n → ℤ | G.distance x (y + shift k) ≤ R}.Finite := by
  apply (shift_finite n (dist y x + B * R)).subset
  intro k hk
  have he := (dist_triangle y x (y + shift k)).trans (add_le_add le_rfl
    ((h.ambient _ _).trans (mul_le_mul_of_nonneg_left hk (le_trans zero_le_one h.one))))
  simpa using he

/-- Under uniform metric bounds the distance from a point to a
nonempty family of integer translates of another point is attained. -/
public theorem Bounds.nearest (h : G.Bounds B) (x y : E(n)) {S : Set (Fin n → ℤ)}
    (hne : S.Nonempty) :
    ∃ k ∈ S, ∀ l ∈ S, G.distance x (y + shift k) ≤ G.distance x (y + shift l) := by
  obtain ⟨k, hk⟩ := hne
  let f := fun l => G.distance x (y + shift l)
  let T := S ∩ {l | f l ≤ f k}
  have ht : T.Finite := (h.finite_translates x y (f k)).inter_of_right S
  have hkt : k ∈ T := ⟨hk, le_refl (f k)⟩
  obtain ⟨a, ha, he⟩ := ht.isCompact.exists_isMinOn ⟨k, hkt⟩ (ht.continuousOn f)
  refine ⟨a, ha.1, fun l hl => ?_⟩
  rcases le_total (f l) (f k) with hle | hle
  · exact he (show l ∈ T from ⟨hl, hle⟩)
  · exact (he hkt).trans hle

/-- Under uniform bounds, a real function whose increases are dominated
by distance is continuous. -/
public theorem Bounds.continuous_of_dominated (h : G.Bounds B) {f : E(n) → ℝ}
    (hf : ∀ x y, f y - f x ≤ G.distance x y) : Continuous f := by
  have hb := le_trans zero_le_one h.one
  refine (LipschitzWith.of_dist_le_mul (K := ⟨B, hb⟩) ?_).continuous
  intro x y
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨(hf y x).trans ((h.symm _ _).le.trans (h.distance_le _ _)),
    (hf x y).trans (h.distance_le _ _)⟩

/-- For a periodic metric with uniform bounds and a surjection whose
fibers are exactly lattice orbits, there is a real function on the target
giving the minimum distance from `x` to each fiber. Its pullback has
increase bounded by distance and vanishes at `x`. -/
public theorem fiber_distance {M : Type*} {p : E(n) → M} (h : G.Bounds B) (hp : G.Periodic)
    (hs : Function.Surjective p) (he : ∀ x y, p x = p y ↔ ∃ k, x = y + shift k) (x : E(n)) :
    ∃ f : M → ℝ, f (p x) = 0 ∧
      (∀ y z, f (p z) - f (p y) ≤ G.distance y z) ∧
      (∀ m, ∃ y, p y = m ∧ G.distance x y = f m) := by
  have hex (m : M) : ∃ y, p y = m ∧ ∀ z, p z = m → G.distance x y ≤ G.distance x z := by
    obtain ⟨y, rfl⟩ := hs m
    obtain ⟨k, _, hk⟩ := h.nearest x y (Set.univ_nonempty)
    refine ⟨y + shift k, (he _ _).mpr ⟨k, rfl⟩, fun z hz => ?_⟩
    obtain ⟨l, rfl⟩ := (he _ _).mp hz
    exact hk l trivial
  choose u hu hv using hex
  refine ⟨fun m => G.distance x (u m), le_antisymm ?_ (G.distance_nonneg _ _),
    fun y z => ?_, fun m => ⟨u m, hu m, rfl⟩⟩
  · simpa [G.distance_self] using hv (p x) x rfl
  · obtain ⟨k, hk⟩ := (he _ _).mp (hu (p y))
    have hl := hv (p z) (z + shift k) ((he _ _).mpr ⟨k, rfl⟩)
    have ht := G.distance_triangle x (u (p y)) (z + shift k)
    rw [hk, hp.translate] at ht
    dsimp only
    rw [hk]
    linarith

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
