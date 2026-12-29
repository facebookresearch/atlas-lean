/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Height
public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Heredity
import Mathlib.Tactic.Linarith

/-! # Lifting a base action to a family of cones -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh

open Node

variable {X I G : Type} [MetricSpace X] {M : Mesh X I} [Group G] [MulAction G X] [MulAction G I]

/-- Translation preserves the indexed collection of subsets. -/
public class Preserves (G : Type) [Group G] [MulAction G X] [MulAction G I]
    (M : Mesh X I) : Prop where
  /-- Each group element maps a point in a subset into the subset at the translated index. -/
  transport (g : G) {x : X} {i : I} : x ∈ M.Y i → g • x ∈ M.Y (g • i)

variable [Preserves G M]

/-- Extend the action to all the vertices of the cone graph. -/
private def translate (g : G) : M.Node → M.Node
  | ground x => ground (g • x)
  | col i x hx j hj => col (g • i) (g • x) (Preserves.transport g hx) j hj
  | peak i => peak (g • i)

/-- Group action by translations of columns. -/
@[no_expose] public instance action : MulAction G M.Node where
  smul := translate
  one_smul a := by
    change translate (1 : G) a = a
    cases a <;> simp [translate]
  mul_smul u v a := by
    change translate (u*v) a = translate u (translate v a)
    cases a <;> simp [translate, mul_smul]

/-- Action on the base. -/
@[simp] public theorem smul_ground (g : G) (x : X) :
    g • ground (M := M) x = ground (g • x) := by rfl

/-- Action on peaks. -/
@[simp] public theorem smul_peak (g : G) (i : I) :
    g • peak (M := M) i = peak (g • i) := by rfl

/-- The action preserves height. -/
@[simp] public theorem smul_level (g : G) (a : M.Node) : level (g • a) = level a := by
  cases a <;> rfl

private theorem smul_tag (g : G) {a : M.Node} {i : I} (ha : tag a = some i) :
    tag (g • a) = some (g • i) := by
  cases a <;> cases ha <;> rfl

/-- Below the peak the shadow map is equivariant. -/
public theorem smul_shadow (g : G) {a : M.Node} (ha : level a ≤ M.depth) :
    shadow (g • a) = g • shadow a := by
  cases a with
  | ground => rfl
  | col => rfl
  | peak i => rw [peak_level] at ha; linarith

private theorem smul_post (g : G) {i : I} {x : X} (hx : x ∈ M.Y i) (j : ℕ) :
    g • post i x hx j = post (g • i) (g • x) (Preserves.transport g hx) j := by
  cases j with
  | zero => rfl
  | succ j =>
    by_cases h : j < M.depth
    · rw [post_pos hx h, post_pos _ h]; rfl
    · simp [post, h]

variable [IsIsometricSMul G X]

/-- Translations preserve each generating step. -/
private theorem Step.smul {a b : M.Node} (h : Step a b) (g : G) : Step (g • a) (g • b) := by
  cases h with
  | base h => rw [smul_ground, smul_ground]; exact .base (by rwa [dist_smul])
  | up hx j hj => rw [smul_post, smul_post]; exact .up _ _ hj
  | across hx hy j hj e =>
    rw [smul_post, smul_post]; exact .across _ _ _ hj (by rwa [dist_smul])

/-- An isometric base action preserving the family induces an isometric action on the cone
graph. -/
public instance iso : IsIsometricSMul G M.Node := by
  have H (g : G) (x y : M.Node) : dist (g • x) (g • y) ≤ dist x y := by
    have h (a b : M.Node) (he : dist a b = 1) : dist (g • a) (g • b) ≤ 1 := by
      rcases edge he with e | e
      · exact (e.smul g).short
      · rw [dist_comm]; exact (e.smul g).short
    simpa only [mul_one] using M.cuts.bound (f := (g • ·)) h x y
  refine ⟨fun g => isometry_iff_dist_eq.mpr fun x y => le_antisymm (H _ _ _) ?_⟩
  simpa using H g⁻¹ (g • x) (g • y)

omit [IsIsometricSMul G X] in
/-- A mover with displacement strictly below the level of a tagged vertex fixes its tag. -/
public theorem index_fixed {a : M.Node} {i : I} {g : G} (ha : tag a = some i)
    (h : mv g a < level a) : g • i = i := by
  exact Option.some.inj ((smul_tag g ha).symm.trans ((same_tag h).symm.trans ha))

omit [IsIsometricSMul G X] in
/-- The shadow satisfies the drop estimates when projected height is level and the stated
bounds on depth, scale and radius hold. -/
public theorem drop {Y : Type} {π : M.Node → Y} {ht : Y → ℝ} {δ R : ℝ} {k : ℕ}
    (hp : ∀ a, ht (π a) = level a) (hk : 204 * δ ≤ k) (hd : k ≤ M.depth)
    (hr : 102 * δ * 2 ^ k ≤ R) : Drop π ht shadow G δ R := by
  have ht' : (k : ℝ) ≤ M.depth := by exact_mod_cast hd
  constructor
  · intro x y hx hy
    rw [hp] at hx hy
    have h₁ : dist (ground (shadow x)) x ≤ level x := down x
    have h₂ : dist (ground (shadow y)) y ≤ level y := down y
    linarith [dist_triangle x (ground (shadow x)) y, dist_comm (ground (shadow x)) x,
      dist_triangle (ground (shadow x)) (ground (shadow y)) y,
      M.ground_dist (shadow x) (shadow y)]
  · intro x g hx h
    rw [hp] at hx
    unfold mv at h ⊢
    have he := shadow_radius (a := x) (b := g • x) hd (by linarith)
    rw [smul_shadow g (by linarith [dist_nonneg (x := x) (y := g • x)])] at he
    exact he.trans ((mul_le_mul_of_nonneg_right h (by positivity)).trans hr)

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh
