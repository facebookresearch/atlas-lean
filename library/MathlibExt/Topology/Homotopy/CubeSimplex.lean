/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Homotopy.HomotopyGroup
import MathlibExt.Topology.Homotopy.RelativeCubeDisk
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The cube and the simplex as pairs

The cube `I^n` and the `n`-simplex are homeomorphic by a map which identifies the boundary of the
cube with the points of the simplex having a vanishing barycentric coordinate.
-/

public section

open Topology Topology.Homotopy Convexity
open scoped unitInterval

namespace Cube

variable {n : ℕ}

/-- The full-dimensional model of the `n`-simplex in `ℝⁿ`. -/
private def body (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

private def openBody (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

private theorem isClosed_body : IsClosed (body n) := by
  have : body n = (⋂ i, {x | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ 1} := by
    ext x; simp [body]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

private theorem isOpen_openBody : IsOpen (openBody n) := by
  have : openBody n = (⋂ i, {x | 0 < x i}) ∩ {x | ∑ i, x i < 1} := by
    ext x; simp [openBody]
  rw [this]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (by fun_prop) continuous_const)

private theorem convex_body : Convex ℝ (body n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

private theorem interior_body : interior (body n) = openBody n := by
  refine Set.Subset.antisymm (fun x hx => ?_)
    (interior_maximal (fun x hx => ⟨fun i => (hx.1 i).le, hx.2.le⟩) isOpen_openBody)
  -- A point of the interior can be moved a little in every direction.
  have move (v : Fin n → ℝ) : ∃ t : ℝ, 0 < t ∧ x + t • v ∈ body n := by
    have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
    have := hc.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.1 hx)
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 this
    exact ⟨ε / 2, half_pos hε, h (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)⟩
  constructor
  · intro i
    obtain ⟨t, ht, h⟩ := move (-Pi.single i 1)
    have := h.1 i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_eq_same, smul_eq_mul] at this
    linarith
  · cases n with
    | zero => simp
    | succ n =>
      obtain ⟨t, ht, h⟩ := move (Pi.single 0 1)
      have := h.2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, ite_true, mul_one] at this
      linarith

private theorem isBounded_body : Bornology.IsBounded (body n) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
  exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

private theorem nonempty_openBody : (openBody n).Nonempty := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨fun _ => 1 / (n + 1), fun _ => by positivity, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
    div_lt_one hn]
  linarith

/-- The point of the simplex with the given last coordinates. -/
private noncomputable def ofBody (x : Fin n → ℝ) (hx : x ∈ body n) :
    StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (Fin.cons (1 - ∑ i, x i) x)
  nonneg i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hx.2
    · simpa using hx.1 i
  total := by simp [Finsupp.sum_fintype, Fin.sum_univ_succ]

private theorem ofBody_zero (x : Fin n → ℝ) (hx : x ∈ body n) :
    (ofBody x hx).weights 0 = 1 - ∑ i, x i := rfl

private theorem ofBody_succ (x : Fin n → ℝ) (hx : x ∈ body n) (i : Fin n) :
    (ofBody x hx).weights i.succ = x i := rfl

/-- **The cube and the simplex are homeomorphic as pairs.** The homeomorphism identifies the
boundary of the cube with the points which have a vanishing barycentric coordinate. -/
theorem exists_homeomorph_stdSimplex (n : ℕ) :
    ∃ e : (I^ Fin n) ≃ₜ StdSimplex ℝ (Fin (n + 1)),
      ∀ u, u ∈ boundary (Fin n) ↔ ∃ i, (e u).weights i = 0 := by
  obtain ⟨h, hi, hc, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_body (n := n)) (interior_body ▸ nonempty_openBody) isBounded_body
  rw [isClosed_body.closure_eq] at hc
  rw [interior_body] at hi
  have hb (u : I^ Fin n) : h.symm (RelativeDisk.center u) ∈ body n := by
    have : RelativeDisk.center u ∈ h '' body n := by
      rw [hc]; exact mem_closedBall_zero_iff.2 (RelativeDisk.center_le u)
    obtain ⟨y, hy, he⟩ := this
    rwa [← he, h.symm_apply_apply]
  let F (u : I^ Fin n) : StdSimplex ℝ (Fin (n + 1)) := ofBody _ (hb u)
  have hF : Function.Bijective F := by
    constructor
    · intro u v huv
      apply RelativeDisk.center_inj
      apply h.symm.injective
      ext i
      rw [← ofBody_succ _ (hb u), ← ofBody_succ _ (hb v)]
      exact congrArg (fun p : StdSimplex ℝ (Fin (n + 1)) => p.weights i.succ) huv
    · intro p
      let x : Fin n → ℝ := fun i => p.weights i.succ
      have hs : p.weights 0 + ∑ i, x i = 1 := by
        rw [← StdSimplex.total_of_fintype p, Fin.sum_univ_succ]
      have hx : x ∈ body n :=
        ⟨fun i => p.weights_nonneg _, by linarith [p.weights_nonneg (0 : Fin (n + 1))]⟩
      obtain ⟨u, hu⟩ := RelativeDisk.center_onto (h x)
        (mem_closedBall_zero_iff.1 (hc ▸ Set.mem_image_of_mem h hx))
      have hy : h.symm (RelativeDisk.center u) = x := by rw [hu, h.symm_apply_apply]
      refine ⟨u, StdSimplex.ext (Finsupp.ext fun i => ?_)⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [ofBody_zero, hy]; linarith
      · rw [ofBody_succ, hy]
  have hF' : Continuous F := by
    have hc : Continuous fun u : I^ Fin n => h.symm (RelativeDisk.center u) := by
      refine h.symm.continuous.comp (continuous_pi fun i => ?_)
      unfold RelativeDisk.center
      fun_prop
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff,
      continuous_pi_iff]
    refine Fin.cases ?_ fun i => ?_
    · change Continuous fun u => 1 - ∑ i, h.symm (RelativeDisk.center u) i
      fun_prop
    · change Continuous fun u => h.symm (RelativeDisk.center u) i
      fun_prop
  have : T2Space (StdSimplex ℝ (Fin (n + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  refine ⟨hF'.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF), fun u => ?_⟩
  change _ ↔ ∃ i, (F u).weights i = 0
  have h₁ : ‖RelativeDisk.center u‖ < 1 ↔ h.symm (RelativeDisk.center u) ∈ openBody n := by
    rw [← mem_ball_zero_iff, ← hi, h.image_eq_preimage_symm, Set.mem_preimage]
  have h₂ : h.symm (RelativeDisk.center u) ∈ openBody n ↔ ∀ i, 0 < (F u).weights i := by
    rw [Fin.forall_fin_succ, and_comm]
    exact and_congr Iff.rfl (by rw [ofBody_zero, sub_pos])
  have h₃ : ‖RelativeDisk.center u‖ = 1 ↔ ¬ ‖RelativeDisk.center u‖ < 1 :=
    ⟨fun e => not_lt.2 (ge_of_eq e), fun e => le_antisymm (RelativeDisk.center_le u) (not_lt.1 e)⟩
  rw [← RelativeDisk.center_eq_one, h₃, h₁, h₂]
  push Not
  exact exists_congr fun i => ⟨fun hle => le_antisymm hle ((F u).weights_nonneg i), le_of_eq⟩

end Cube
