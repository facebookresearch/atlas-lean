/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dines's theorem on the joint range of two quadratic forms

To realize a sum of two value pairs, work in the span of the original two vectors. Two
linear combinations have value pairs on the target line and their sum is a positive multiple
of the target. Rescaling a vector realizes the target itself. The domain needs no norm or
finite-dimensionality hypothesis.
-/

public section

namespace QuadraticForm
namespace JointRange

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private abbrev pair (P Q : QuadraticForm ℝ E) (x : E) : ℝ × ℝ := (P x, Q x)

private lemma scale (P Q : QuadraticForm ℝ E) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    pair P Q (Real.sqrt c • x) = c • pair P Q x := by
  ext <;> simp [pair, QuadraticMap.map_smul, Real.mul_self_sqrt hc]

private lemma expand (P : QuadraticForm ℝ E) (x y : E) (a b : ℝ) :
    P (a • x + b • y) = a ^ 2 * P x + b ^ 2 * P y + a * b * QuadraticMap.polar P x y := by
  rw [QuadraticMap.map_add P (a • x) (b • y), QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, P.map_smul, P.map_smul]; simp only [smul_eq_mul]; ring

private def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

private lemma parallel {u p : ℝ × ℝ} (hp : p ≠ 0) (h : cross u p = 0) : ∃ c : ℝ, u = c • p := by
  by_cases a : p.1 = 0
  · have b : p.2 ≠ 0 := fun z ↦ hp (Prod.ext a z)
    refine ⟨u.2 / p.2, Prod.ext ?_ ?_⟩
    · change u.1 = _ * p.1; dsimp [cross] at h; rw [a, mul_zero, sub_zero] at h
      rw [a, mul_zero]; exact (mul_eq_zero.mp h).resolve_right b
    · exact (div_mul_cancel₀ _ b).symm
  · refine ⟨u.1 / p.1, Prod.ext (div_mul_cancel₀ _ a).symm ?_⟩
    change u.2 = u.1 / p.1 * p.2; dsimp [cross] at h; field_simp; linarith

-- The determinant with the target along t*x + y is a(t²-1) + bt. This always has a
-- real zero, including a = 0 when the starting value pairs already lie on a line.
private lemma cross_root (a b : ℝ) : ∃ t : ℝ, a * (t ^ 2 - 1) + b * t = 0 := by
  by_cases h : a = 0
  · exact ⟨0, by simp [h]⟩
  · let d := b ^ 2 + 4 * a ^ 2
    have sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by dsimp [d]; positivity)
    refine ⟨(-b + Real.sqrt d) / (2 * a), ?_⟩
    field_simp; dsimp [d] at sq ⊢; linear_combination sq

private lemma add_pair (P Q : QuadraticForm ℝ E) (x y : E) :
    pair P Q x + pair P Q y ∈ Set.range (pair P Q) := by
  let p := pair P Q x + pair P Q y
  change p ∈ Set.range (pair P Q)
  by_cases zero : p = 0
  · exact ⟨0, by simp [zero, pair]⟩
  let v := (QuadraticMap.polar P x y, QuadraticMap.polar Q x y)
  obtain ⟨t, ht⟩ := cross_root (cross (pair P Q x) p) (cross v p)
  let z := t • x + (1 : ℝ) • y
  let w := (1 : ℝ) • x + (-t) • y
  have onLine : cross (pair P Q z) p = 0 := by
    dsimp [cross, v, z, p, pair] at ht ⊢
    rw [expand, expand]; linear_combination ht
  have sum : pair P Q z + pair P Q w = (1 + t ^ 2) • p := by
    apply Prod.ext <;> change _ + _ = (1 + t ^ 2) * (_ + _) <;>
      simp only [z, w, expand, one_pow, one_mul, mul_one] <;> ring
  obtain ⟨c, hc⟩ := parallel zero onLine
  have realize (u : E) (s : ℝ) (hs : 0 < s) (eq : pair P Q u = s • p) :
      p ∈ Set.range (pair P Q) := by
    refine ⟨Real.sqrt s⁻¹ • u, ?_⟩; rw [scale P Q (inv_pos.mpr hs).le, eq, inv_smul_smul₀ hs.ne']
  by_cases pos : 0 < c
  · exact realize z c pos hc
  · apply realize w (1 + t ^ 2 - c) (by nlinarith [sq_nonneg t])
    rw [sub_smul, ← sum, ← hc]; abel

end JointRange

/-- **Dines's joint range cone.** For two real homogeneous quadratic forms $P,Q$, the joint
image $\{(P(x),Q(x)):x\in E\}$ contains the origin and is closed under addition and
multiplication by every nonnegative scalar. This does not assert topological closedness.

Source: H.-Q. Nguyen, Y.-C. Chu and R.-L. Sheu, *On the convexity for the range set of two
quadratic functions*, J. Ind. Manag. Optim. 18 (2022), 575–592,
[DOI](https://doi.org/10.3934/jimo.2020169), read in
[arXiv:2503.01225v1](https://arxiv.org/pdf/2503.01225v1), §1 p. 1, paragraph following (P),
attribute convexity for homogeneous forms on $\mathbb R^n$ to Dines [2] (not read).
The cone formulation and extension to arbitrary real vector spaces are derived here. -/
@[expose] def jointRangeCone {E : Type*} [AddCommGroup E] [Module ℝ E] (P Q : QuadraticForm ℝ E) :
    PointedCone ℝ (ℝ × ℝ) where
  carrier := Set.range fun x ↦ (P x, Q x)
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact JointRange.add_pair P Q x y
  smul_mem' := by
    rintro ⟨c, hc⟩ _ ⟨x, rfl⟩; exact ⟨_, JointRange.scale P Q hc x⟩

/-- **Dines's convexity theorem.** For any pair of homogeneous real quadratic forms, their
joint image $\{(P(x),Q(x)):x\in E\}$ is convex in $\mathbb R^2$, without definiteness
assumptions.

Source: H.-Q. Nguyen, Y.-C. Chu and R.-L. Sheu, *On the convexity for the range set of two
quadratic functions*, J. Ind. Manag. Optim. 18 (2022), 575–592,
[DOI](https://doi.org/10.3934/jimo.2020169), read in
[arXiv:2503.01225v1](https://arxiv.org/pdf/2503.01225v1), §1 p. 1, paragraph following (P),
attribute the finite-dimensional statement to Dines [2] (not read). The unrestricted real
vector-space case is derived here. -/
theorem convex_jointRange {E : Type*} [AddCommGroup E] [Module ℝ E] (P Q : QuadraticForm ℝ E) :
    Convex ℝ (Set.range fun x ↦ (P x, Q x)) := (P.jointRangeCone Q).toConvexCone.convex

end QuadraticForm
