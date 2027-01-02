/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Convex.Covering
import Mathlib.Analysis.LocallyConvex.Bounded

/-! # Geometric distance up to translation and dilation -/

@[expose] public section

noncomputable section

open Set ConvexCovering
open scoped Pointwise Topology

namespace GeometricDilation

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Feasible dilation products.** For sets $K,T\subseteq\mathbb R^n$, take the products
$ab$ with $a,b>0$ for which there are translations $x,y\in\mathbb R^n$ satisfying
$a^{-1}(K+x)\subseteq T+y\subseteq b(K+x)$. The same pair of translations is used in
both inclusions.

Source: [B. Klartag, *On convex perturbations with a bounded isotropic constant* (§1, p. 2,
definition immediately before Theorem 1.1 (author's pagination))][klartag2006perturbations]
(not read; unverified). -/
def feasible (K T : Set E) : Set ℝ :=
  {r | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ r = a * b ∧ ∃ x y : E,
    a⁻¹ • ((fun u ↦ u + x) '' K) ⊆ (fun v ↦ v + y) '' T ∧
    (fun v ↦ v + y) '' T ⊆ b • ((fun u ↦ u + x) '' K)}

/-- **Geometric distance up to translation and dilation.** For convex bodies $K,T$ in
$\mathbb R^n$ with $n\ge 1$, take the infimum of $ab$ over $a,b>0$ and independent
translations $x,y$ such that $a^{-1}(K+x)\subseteq T+y\subseteq b(K+x)$. No general linear
changes of coordinates are allowed. The proof arguments restrict the domain to positive
dimensions and compact convex sets with nonempty interior, as in
`ConvexCovering.IsConvexBody`; the real infimum itself is defined for every set of products.

Source: [B. Klartag, *On convex perturbations with a bounded isotropic constant* (§1, p. 2,
definition immediately before Theorem 1.1 (author's pagination))][klartag2006perturbations]
(not read; unverified). -/
def distance (_hn : 1 ≤ n) (K T : Set E) (_hK : IsConvexBody K) (_hT : IsConvexBody T) : ℝ :=
  sInf (feasible K T)

/-- For convex bodies in positive dimension, feasibility is equivalent to the pointwise
inclusions with one fixed translation for each body. The products form a nonempty set
whose greatest lower bound is the geometric distance. -/
lemma rules (hn : 1 ≤ n) (K T : Set E) (hK : IsConvexBody K) (hT : IsConvexBody T) :
    (∀ r, r ∈ feasible K T ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ r = a * b ∧ ∃ x y : E,
      (∀ u ∈ K, ∃ v ∈ T, v + y = a⁻¹ • (u + x)) ∧
      (∀ v ∈ T, ∃ u ∈ K, b • (u + x) = v + y)) ∧
    (feasible K T).Nonempty ∧ IsGLB (feasible K T) (distance hn K T hK hT) := by
  have center (A : Set E) (hA : IsConvexBody A) :
      ∃ x : E, IsCompact ((fun u ↦ u + x) '' A) ∧ (fun u ↦ u + x) '' A ∈ 𝓝 (0 : E) := by
    obtain ⟨z, hz⟩ := hA.2.2
    let e := Homeomorph.addRight (-z)
    refine ⟨-z, hA.1.image e.continuous, mem_interior_iff_mem_nhds.mp ?_⟩
    change (0 : E) ∈ interior (e '' A)
    rw [← e.image_interior]
    exact ⟨z, hz, add_neg_cancel z⟩
  obtain ⟨x, hKc, hK₀⟩ := center K hK
  obtain ⟨y, hTc, hT₀⟩ := center T hT
  obtain ⟨a, ha, hKT⟩ := (hKc.isVonNBounded ℝ hT₀).exists_pos
  obtain ⟨b, hb, hTK⟩ := (hTc.isVonNBounded ℝ hK₀).exists_pos
  have ne : (feasible K T).Nonempty := by
    refine ⟨a * b, a, b, ha, hb, rfl, x, y, (subset_smul_set_iff₀ ha.ne').mp ?_, ?_⟩
    · exact hKT a (Real.norm_of_nonneg ha.le).symm.le
    · exact hTK b (Real.norm_of_nonneg hb.le).symm.le
  have below : BddBelow (feasible K T) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨c, d, hc, hd, rfl, _⟩
    exact (mul_pos hc hd).le
  refine ⟨?_, ne, isGLB_csInf ne below⟩
  intro r
  simp only [feasible, mem_ofPred_eq, ← image_smul, image_image, image_subset_iff]
  simp only [subset_def, mem_preimage, mem_image]

end GeometricDilation
