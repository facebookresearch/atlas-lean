/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.StarCollapse.Quotient
public import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic

/-!
# Uniform approximation by ambient homeomorphisms
-/

public noncomputable section
open Set Metric NormedSpace Function Filter Topology
open scoped unitInterval
namespace Topology.StarCollapse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a : E} {A : Set E}

lemma error_eq (ha : a ∈ A) (x : E) (t : I) :
    dist (radial a A t x) (radial a A 1 x) = (1 - t.val) * (dist x a - infDist x A) := by
  by_cases e : x = a
  · subst x; simp [radial_center, infDist_zero_of_mem ha]
  have d : 0 ≤ radius a A t x - infDist x A := sub_nonneg.mpr (distance_le_radius ha t x)
  simp only [radial, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
    norm_normalize (sub_ne_zero.mpr e), mul_one]
  have h1 : radius a A 1 x = infDist x A := by simp [radius]
  rw [h1, abs_of_nonneg d]; unfold radius; rw [dist_eq_norm]; ring

lemma error_le (hc : IsCompact A) (ha : a ∈ A) {R : ℝ} (hR : A ⊆ closedBall a R) (x : E) (t : I) :
    dist (radial a A t x) (radial a A 1 x) ≤ (1 - t.val) * R := by
  rw [error_eq ha]; exact mul_le_mul_of_nonneg_left (radial_loss hc ha hR x) (sub_nonneg.mpr t.2.2)

/-- **The largest uniform error of the radial deformation is attained in the collapsed set.**
Let $A$ be compact and contain the center $a$. There is a point $p\in A$ farthest from $a$ such
that at every time $t$, the largest distance between the time-$t$ and final maps on the *whole*
space equals $(1-t)\|p-a\|$, attained at $p$.

Source: Derived here for the planar collapses posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.5(1–5), printed p. 120. -/
theorem sharp_error (hc : IsCompact A) (ha : a ∈ A) : ∃ p ∈ A, (∀ z ∈ A, dist z a ≤ dist p a) ∧
    ∀ t : I, dist (radial a A t p) (radial a A 1 p) = (1 - t.val) * dist p a ∧
      ∀ x, dist (radial a A t x) (radial a A 1 x) ≤ (1 - t.val) * dist p a := by
  obtain ⟨p, hp, hm⟩ := hc.exists_isMaxOn ⟨a, ha⟩ (continuous_id.dist continuous_const).continuousOn
  refine ⟨p, hp, fun z hz => hm hz, fun t => ⟨?_, fun x => error_le hc ha (fun z hz => hm hz) x t⟩⟩
  rw [error_eq ha, infDist_zero_of_mem hp, sub_zero]

lemma uniform (hc : IsCompact A) (ha : a ∈ A) :
    TendstoUniformly (radial a A) (radial a A 1) (𝓝 1) := by
  obtain ⟨p, _, _, h⟩ := sharp_error hc ha
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  have H : Continuous (fun t : I => (1 - t.val) * dist p a) :=
    (continuous_const.sub continuous_subtype_val).mul continuous_const
  have small := H.continuousAt.eventually_lt (continuousAt_const (y := ε)) (x₀ := (1 : I))
  filter_upwards [small (by simpa using hε)] with t ht x
  rw [dist_comm]; exact ((h t).2 x).trans_lt ht

lemma before_homeo [ProperSpace E] (hs : StarConvex ℝ a A) (ha : a ∈ A) (hc : IsCompact A)
    {t : I} (ht : t < 1) : IsHomeomorph (radial a A t) :=
  isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨(proper_quotient hc ha t).2, before_injective hs ha ht⟩

/-- **The collapse is a uniform limit of homeomorphisms of the entire ambient space.**
For a compact set $A$ star-shaped about $a\in A$ in a proper real normed space $E$, there is a
sequence of homeomorphisms $E\to E$ converging uniformly on all of $E$ to the final radial map.

Source: Derived here for the planar collapses posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.5(1–5), printed p. 120. -/
theorem near_homeomorphism [ProperSpace E] (hs : StarConvex ℝ a A) (ha : a ∈ A) (hc : IsCompact A) :
    ∃ e : ℕ → E ≃ₜ E, TendstoUniformly (fun n => ⇑(e n)) (radial a A 1) atTop := by
  obtain ⟨u, _, hu, lim⟩ := exists_seq_strictMono_tendsto' (show (0 : I) < 1 from zero_lt_one)
  exact ⟨fun n => (before_homeo hs ha hc (hu n).2).homeomorph _,
    fun v hv => lim.eventually ((uniform hc ha) v hv)⟩

end Topology.StarCollapse
