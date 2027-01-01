/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Power

/-!
# Normalized generator pairs and their commutator chain
-/

@[expose] public section

namespace HeinekenWitness

/-- The multiplicative difference between the products `y * x` and `x * y` in a group. -/
def diffWord {G : Type*} [Group G] (x y : G) : G := (y * x)⁻¹ * (x * y)

/-- Group homomorphisms preserve the difference word. -/
theorem hom_diffWord {G L φ : Type*} [Group G] [Group L] [FunLike φ G L] [MonoidHomClass φ G L]
    (f : φ) (x y : G) : f (diffWord x y) = diffWord (f x) (f y) := by
  simp only [diffWord, map_mul, map_inv]

/-- The coordinate formula for the conjugation difference when the reduced long coordinates are
zero and one. -/
def diff (u : P) : P := ⟨0, u.b, 2 * u.d + u.b, central (3 * u.e + 3 * u.d + u.b)⟩

/-- Under the long-coordinate normalization, `diffWord u v` depends only on `u` and equals `diff u`.
-/
theorem delta_formula (u v : P) (hu : red u.t = 0) (hv : red v.t = 1) :
    diffWord u v = diff u := by
  unfold diffWord
  apply (inv_mul_eq_iff_eq_mul).2
  change product u v = product (product v u) (diff u)
  ext <;> simp [product, diff, hu, hv, bump, add_comm, add_left_comm, add_assoc]

/-- Under that normalization, taking three successive differences gives the central parameter `6 *
u.b`. -/
theorem third_delta (u v : P) (hu : red u.t = 0) (hv : red v.t = 1) :
    diffWord (diffWord (diffWord u v) v) v = zP (6 * u.b) := by
  have hr (y : P) : red (diff y).t = 0 := red_central _
  rw [delta_formula u v hu hv, delta_formula (diff u) v (hr u) hv,
    delta_formula (diff (diff u)) v (hr (diff u)) hv]
  apply P.ext
  · rfl
  · rfl
  · change 2 * 0 + 0 = (0 : F); ring
  · apply congrArg central
    change 3 * (2 * u.b + 0) + 3 * 0 + 0 = 6 * u.b
    ring

/-- A central tuple determines its field parameter uniquely. -/
theorem zP_injective : Function.Injective zP := fun _ _ h => central_inj (congrArg P.t h)

/-- An element has eleventh power `zP 1` exactly when its long coordinate reduces to one. -/
theorem long_iff {v : P} : v ^ 11 = zP 1 ↔ red v.t = 1 := by
  rw [eleventh_power, zP_injective.eq_iff]

/-- For a normalized long element `v`, the two word conditions on `u` are equivalent to reduced
long coordinate zero and first coordinate two. -/
theorem short_iff {u : P} (v : P) (hv : red v.t = 1) :
    (u ^ 11 = 1 ∧ diffWord (diffWord (diffWord u v) v) v = zP 1) ↔ red u.t = 0 ∧ u.b = 2 := by
  have hred : u ^ 11 = 1 ↔ red u.t = 0 := by
    rw [eleventh_power]; exact zP_injective.eq_iff (a := red u.t) (b := 0)
  rw [hred, and_congr_right_iff]
  intro hu
  rw [third_delta _ _ hu hv, zP_injective.eq_iff]
  exact (by decide : ∀ t : F, 6 * t = 1 ↔ t = 2) _

end HeinekenWitness
