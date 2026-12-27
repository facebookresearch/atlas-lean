/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CompactLiftFamilies
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

open Metric Set Filter Function Topology MathlibExt.CompactLifts
open scoped Topology

namespace CompactLiftFamiliesTest

private noncomputable def evalMap (P : Polynomial ℂ) : C(ℂ, ℂ) := ⟨P.eval, P.continuous⟩

private lemma poly_light {P : Polynomial ℂ} (hp : 0 < P.degree) (z : ℂ) :
    IsTotallyDisconnected (evalMap P ⁻¹' {z}) := by
  have ne : P - Polynomial.C z ≠ 0 := by
    intro h; have eq := sub_eq_zero.mp h; rw [eq] at hp; exact hp.not_ge Polynomial.degree_C_le
  have fin : (evalMap P ⁻¹' {z}).Finite := (Polynomial.finite_setOfPred_isRoot ne).subset (by
    intro x hx; change (P - Polynomial.C z).eval x = 0
    rw [Polynomial.eval_sub, Polynomial.eval_C]; exact sub_eq_zero.mpr hx)
  let _ := fin.isDiscrete.to_subtype
  exact totallyDisconnectedSpace_subtype_iff.mp inferInstance

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [LocallyConnectedSpace X]

private lemma poly_proper (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] {P : Polynomial ℂ} (hP : 0 < P.degree) :
    IsProperMap (fun u : C(X, ℂ) ↦ (evalMap P).comp u) :=
  proper_postcomp X (evalMap P) (P.isProperMap_eval hP) (poly_light hP)

-- On a compact disk, connected sets with almost constant squares are uniformly small.
-- Without connectedness the antipodes already have the same square at distance two.
example : (∀ ε > 0, ∃ δ > 0, ∀ S ⊆ closedBall (0 : ℂ) 1, IsPreconnected S →
      (∀ a ∈ S, ∀ b ∈ S, dist (a^2) (b^2) < δ) → ∀ a ∈ S, ∀ b ∈ S, dist a b < ε) ∧
    (1 : ℂ)^2 = (-1 : ℂ)^2 ∧ dist (1 : ℂ) (-1) = 2 := by
  let P := (Polynomial.X : Polynomial ℂ)^2
  have hp : 0 < P.degree := by simp [P]
  have H := (small_connected_iff (evalMap P) (isCompact_closedBall (0 : ℂ) 1)).mp
    (fun z s hs ↦ poly_light hp z s (hs.trans inter_subset_right))
  refine ⟨by simpa [evalMap, P] using H, by norm_num, ?_⟩; norm_num [dist_eq_norm]

-- The real line is not compact. A common bound and equicontinuous squares suffice here.
example {ι : Type*} (F : ι → C(ℝ, ℂ)) {M : ℝ} (hb : ∀ i x, ‖F i x‖ ≤ M)
    (he : Equicontinuous fun i x ↦ (F i x)^2) : Equicontinuous fun i x ↦ F i x := by
  let P := (Polynomial.X : Polynomial ℂ)^2
  have hp : 0 < P.degree := by simp [P]
  apply equicontinuous_lifts (evalMap P) (isCompact_closedBall (0 : ℂ) M)
    (fun z s hs ↦ poly_light hp z s (hs.trans inter_subset_right)) F
    (fun i x ↦ mem_closedBall_zero_iff.mpr (hb i x))
  simpa [evalMap, P] using he

-- Uniform limits of functions with continuous polynomial lifts still admit continuous lifts.
example (P : Polynomial ℂ) (hp : 0 < P.degree) :
    IsClosed (range fun u : C(X, ℂ) ↦ (evalMap P).comp u) := (poly_proper X hp).isClosed_range

private lemma select_lifts {P : Polynomial ℂ} (hp : 0 < P.degree) (u : ℕ → C(X, ℂ))
    {g : C(X, ℂ)} (hg : Tendsto (fun n ↦ (evalMap P).comp (u n)) atTop (𝓝 g)) :
    ∃ w : C(X, ℂ), ∃ φ : ℕ → ℕ, StrictMono φ ∧ (evalMap P).comp w = g ∧
      TendstoUniformly (fun n x ↦ u (φ n) x) w atTop := by
  have H := poly_proper X hp
  obtain ⟨w, _, φ, hm, hw⟩ := (H.isCompact_preimage hg.isCompact_insert_range).tendsto_subseq
    (x := u) (fun n ↦ Or.inr ⟨n, rfl⟩)
  exact ⟨w, φ, hm, tendsto_nhds_unique ((H.continuous.tendsto w).comp hw)
    (hg.comp hm.tendsto_atTop), ContinuousMap.tendsto_iff_tendstoUniformly.mp hw⟩

-- Both the projected limit and the uniform convergence of a subsequence of chosen lifts
-- are retained. The branches may collide, and no simple-root hypothesis is used.
example (P : Polynomial ℂ) (hp : 0 < P.degree) (u : ℕ → C(X, ℂ)) {g : C(X, ℂ)}
    (h : TendstoUniformly (fun n x ↦ P.eval (u n x)) g atTop) :
    ∃ w : C(X, ℂ), ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ x, P.eval (w x) = g x) ∧
      TendstoUniformly (fun n x ↦ u (φ n) x) w atTop := by
  obtain ⟨w, φ, hm, hw, hu⟩ := select_lifts hp u (ContinuousMap.tendsto_iff_tendstoUniformly.mpr h)
  exact ⟨w, φ, hm, fun x ↦ DFunLike.congr_fun hw x, hu⟩

-- Lebl, Basic Analysis II, v6.3, §11.1, Exercise 11.1.7, p. 143: a bounded complex sequence
-- has a convergent subsequence. Along a further subsequence any continuous square-root choices
-- for its constant data on X converge uniformly to a square root of the limiting constant.
example (a : ℕ → ℂ) {M : ℝ} (hb : ∀ n, ‖a n‖ ≤ M) :
    ∃ z : ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 z) ∧
      ∀ u : ℕ → C(X, ℂ), (∀ n x, (u n x)^2 = a n) → ∃ w : C(X, ℂ), ∃ ψ : ℕ → ℕ,
        StrictMono ψ ∧ (∀ x, (w x)^2 = z) ∧ TendstoUniformly (fun n x ↦ u (φ (ψ n)) x) w atTop := by
  obtain ⟨z, _, φ, hm, hz⟩ := (isCompact_closedBall (0 : ℂ) M).tendsto_subseq
    (fun n ↦ mem_closedBall_zero_iff.mpr (hb n))
  refine ⟨z, φ, hm, hz, fun u hu ↦ ?_⟩
  let P := (Polynomial.X : Polynomial ℂ)^2
  have hp : 0 < P.degree := by simp [P]
  have he n : (evalMap P).comp (u (φ n)) = ContinuousMap.const X (a (φ n)) := by
    ext x; simpa [evalMap, P] using hu (φ n) x
  have lim := (ContinuousMap.continuous_const' (X := X)).continuousAt.tendsto.comp hz
  obtain ⟨w, ψ, hψ, wg, conv⟩ := select_lifts hp (u ∘ φ) (g := ContinuousMap.const X z) (by
    simpa only [Function.comp_def, he] using lim)
  exact ⟨w, ψ, hψ, fun x ↦ by simpa [evalMap, P] using DFunLike.congr_fun wg x, conv⟩

-- The fibers can be infinite: projection discards an arbitrary compact totally disconnected
-- metric factor, rather than only forgetting a finite label.
example (D : Type*) [MetricSpace D] [CompactSpace D] [TotallyDisconnectedSpace D] :
    IsProperMap (fun f : C(X, D × ℝ) ↦ (⟨Prod.snd, continuous_snd⟩ : C(D × ℝ, ℝ)).comp f) := by
  apply proper_postcomp X _ isProperMap_snd_of_compactSpace
  intro z S hs conn a ha b hb
  apply Prod.ext
  · exact isTotallyDisconnected_of_totallyDisconnectedSpace (univ : Set D) _ (subset_univ _)
      (conn.image Prod.fst continuous_fst.continuousOn) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  · exact (show a.2 = z from hs ha).trans (show b.2 = z from hs hb).symm

-- The constant projection on [0,1] has a nontrivial connected fiber. Even an arbitrarily
-- small projected oscillation then fails to bound the oscillation of the identity on the interval.
example : ¬ (∀ ε > 0, ∃ δ > 0, ∀ S ⊆ Icc (0 : ℝ) 1, IsPreconnected S →
    (∀ a ∈ S, ∀ b ∈ S, dist ((fun _ : ℝ ↦ (0 : ℝ)) a) ((fun _ ↦ (0 : ℝ)) b) < δ) →
      ∀ a ∈ S, ∀ b ∈ S, dist a b < ε) := by
  intro H
  have light := ((small_connected_iff (ContinuousMap.const ℝ (0 : ℝ)) isCompact_Icc).mpr H) 0
  have h := light (Icc (0 : ℝ) 1) (by intro x hx; exact ⟨hx, rfl⟩) isPreconnected_Icc
  exact zero_ne_one (h (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one))

private abbrev Bits := ℕ → Bool
private noncomputable def signMap (n : ℕ) : C(Bits, ℂ) :=
  ⟨fun x ↦ if x n then 1 else -1, (continuous_of_discreteTopology
    (f := fun b : Bool ↦ if b then (1 : ℂ) else -1)).comp (continuous_apply n)⟩

-- On the compact binary sequence space the coordinate signs are uniformly separated, but
-- all their squares are the constant one. Compactness alone cannot replace local connectedness.
example : ¬ IsProperMap (fun f : C(Bits, ℂ) ↦
    (⟨fun z : ℂ ↦ z^2, by fun_prop⟩ : C(ℂ, ℂ)).comp f) := by
  intro H
  have hc := H.isCompact_preimage (isCompact_singleton (x := ContinuousMap.const Bits (1 : ℂ)))
  have inside n : signMap n ∈ (fun f : C(Bits, ℂ) ↦
      (⟨fun z : ℂ ↦ z^2, by fun_prop⟩ : C(ℂ, ℂ)).comp f) ⁻¹' {ContinuousMap.const Bits 1} := by
    apply mem_singleton_iff.mpr; ext x; cases hx : x n <;> simp [signMap, hx]
  obtain ⟨w, _, φ, hm, lim⟩ := hc.tendsto_subseq inside
  obtain ⟨N, small⟩ := Metric.cauchySeq_iff.mp lim.cauchySeq 1 zero_lt_one
  let x : Bits := fun k ↦ decide (k = φ N)
  have neq : φ (N + 1) ≠ φ N := (hm (Nat.lt_succ_self N)).ne'
  have sep := ContinuousMap.dist_apply_le_dist (f := signMap (φ N)) (g := signMap (φ (N+1))) x
  have h2 : (2 : ℝ) ≤ dist (signMap (φ N)) (signMap (φ (N+1))) := by
    have two : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
    simpa [signMap, x, neq, dist_eq_norm, two] using sep
  have h1 := small N le_rfl (N+1) (Nat.le_succ N)
  exact (not_lt_of_ge (by linarith : 1 ≤ dist (signMap (φ N)) (signMap (φ (N+1))))) h1

end CompactLiftFamiliesTest
