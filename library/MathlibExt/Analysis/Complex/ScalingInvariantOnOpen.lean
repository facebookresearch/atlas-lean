/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp

/-! # Scaling-invariant holomorphic functions on open sets meeting every complex line -/

@[expose] public section

open Filter Set
open scoped Topology

namespace MathlibExt.Analysis.ComplexLines

/-- **A scaling-invariant holomorphic function on an open set meeting every complex line.**
Let $n\ge0$ and let $U\subseteq\mathbb C^n$ be open. For every nonzero $z\in\mathbb C^n$, assume
some $a\in\mathbb C$ has $az\in U$. If $f$ is holomorphic on $U$ and $f(az)=f(z)$ whenever both
$z$ and $az$ lie in $U$, then $f$ is constant on $U$. No connectedness or scaling invariance of
$U$ is required, and neither is $n\ge1$: for $n=0$ the space $\mathbb C^0$ is a single point. Lebl's
exercise, stated for $n\ge1$, is the special case. The proof below is derived here.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables*
(v4.5, §2.1, Exercise 2.1.12(a), p. 51; posed as an exercise)][lebl2026scv]. -/
theorem exists_const_on_of_holomorphic_scaling_invariant {n : ℕ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f U) (hmeet : ∀ z ≠ 0, ∃ a : ℂ, a • z ∈ U)
    (hscale : ∀ z (a : ℂ), z ∈ U → a • z ∈ U → f (a • z) = f z) :
    ∃ c : ℂ, ∀ z ∈ U, f z = c := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨f 0, fun z _ => by rw [Subsingleton.elim z 0]⟩
  by_cases h0 : (0 : Fin n → ℂ) ∈ U
  · refine ⟨f 0, fun z hz ↦ ?_⟩
    exact (show f 0 = f z by simpa using hscale z 0 hz (by simpa using h0)).symm
  let E := Fin n → ℂ
  let P : Set E := ({0} : Set E)ᶜ
  have hP : IsOpen P := isClosed_singleton.isOpen_compl
  let rep (x : E) : ℂ := if hx : x = 0 then 1 else Classical.choose (hmeet x hx)
  have hmem (x : E) (hx : x ≠ 0) : rep x • x ∈ U := by
    simpa [rep, hx] using Classical.choose_spec (hmeet x hx)
  let F (x : E) : ℂ := f (rep x • x)
  have hF (x : E) (hx : x ≠ 0) (a : ℂ) (ha : a • x ∈ U) : F x = f (a • x) := by
    have hr : rep x ≠ 0 := by
      intro h
      exact h0 (by simpa [h] using hmem x hx)
    have hq : (a / rep x) • (rep x • x) = a • x := by
      rw [smul_smul, div_mul_cancel₀ _ hr]
    exact (hscale _ _ (hmem x hx) (hq.symm ▸ ha)).symm.trans (congrArg f hq)
  have hFinv (x : E) (hx : x ≠ 0) (a : ℂ) (ha : a • x ≠ 0) : F (a • x) = F x := by
    have hb : (rep (a • x) * a) • x ∈ U := by
      rw [← smul_smul]
      exact hmem _ ha
    simpa only [F, ← smul_smul] using (hF x hx _ hb).symm
  -- A fixed representative works on a neighborhood, so the extension is holomorphic there.
  have hFdiff : DifferentiableOn ℂ F P := by
    intro x hx
    let a := rep x
    have hxU : a • x ∈ U := hmem x hx
    have hcomp : DifferentiableAt ℂ (fun y : E ↦ f (a • y)) x := by
      have ha : DifferentiableAt ℂ (fun y : E ↦ a • y) x := by fun_prop
      exact ((hf _ hxU).differentiableAt (hU.mem_nhds hxU)).comp x ha
    have heq : F =ᶠ[𝓝 x] (fun y : E ↦ f (a • y)) := by
      filter_upwards [hP.mem_nhds hx, (hU.preimage (continuous_const_smul a)).mem_nhds hxU]
        with y hy hyU
      exact hF y hy a hyU
    exact (hcomp.congr_of_eventuallyEq heq).differentiableWithinAt
  have hSphere : Metric.sphere (0 : E) 1 ⊆ P := by
    intro x hx hx0
    have hx' : x = 0 := Set.mem_singleton_iff.mp hx0
    simp [hx'] at hx
  have hcompact : IsCompact (F '' Metric.sphere (0 : E) 1) :=
    (isCompact_sphere (0 : E) 1).image_of_continuousOn (hFdiff.continuousOn.mono hSphere)
  have hFimage (x : E) (hx : x ≠ 0) : F x ∈ F '' Metric.sphere (0 : E) 1 := by
    let a : ℂ := (‖x‖⁻¹ : ℝ)
    have hnz : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have ha : a ≠ 0 := by simpa [a] using inv_ne_zero hnz
    have hs : a • x ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul]
      change ‖((‖x‖⁻¹ : ℝ) : ℂ)‖ * ‖x‖ = 1
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hnz]
    exact ⟨a • x, hs, hFinv x hx a (smul_ne_zero ha hx)⟩
  have hFconst (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) : F x = F y := by
    let A (t : ℂ) : E := x + t • (y - x)
    by_cases hz : ∃ t, A t = 0
    · obtain ⟨t, ht⟩ := hz
      have ht0 : t ≠ 0 := by
        intro h; exact hx (by simpa [A, h] using ht)
      have hd : t • (y - x) = -x :=
        eq_neg_of_add_eq_zero_left (by simpa [A, add_comm] using ht)
      have he : y = (1 - t⁻¹) • x := by
        calc
          y = (y - x) + x := sub_add_cancel _ _ |>.symm
          _ = t⁻¹ • (-x) + x := by rw [← hd, smul_smul, inv_mul_cancel₀ ht0, one_smul]
          _ = _ := by rw [smul_neg, sub_smul, one_smul, sub_eq_add_neg, add_comm]
      exact (hFinv x hx _ (he ▸ hy)).symm.trans (congrArg F he.symm)
    · let g (t : ℂ) : ℂ := F (A t)
      have hdA : Differentiable ℂ A := by dsimp [A]; fun_prop
      have hdg : Differentiable ℂ g := by
        intro t
        have hAt : A t ∈ P := fun h ↦ hz ⟨t, Set.mem_singleton_iff.mp h⟩
        exact ((hFdiff _ hAt).differentiableAt (hP.mem_nhds hAt)).comp t (hdA t)
      have hbg : Bornology.IsBounded (Set.range g) :=
        hcompact.isBounded.subset (by
          rintro _ ⟨t, rfl⟩
          exact hFimage _ (fun h ↦ hz ⟨t, h⟩))
      simpa [g, A, add_sub_cancel] using hdg.apply_eq_apply_of_bounded hbg 0 1
  have hne (x : E) (hx : x ∈ U) : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
  have hagree (x : E) (hx : x ∈ U) : F x = f x := by
    simpa using hF x (hne x hx) 1 (by simpa using hx)
  let i : Fin n := ⟨0, hn⟩
  have hone : (1 : E) ≠ 0 := by
    intro h
    have hi := congrFun h i
    exact one_ne_zero hi
  obtain ⟨a, ha⟩ := hmeet 1 hone
  refine ⟨f (a • (1 : E)), fun x hx ↦ ?_⟩
  exact (hagree x hx).symm.trans ((hFconst x _ (hne x hx) (hne _ ha)).trans (hagree _ ha))

end MathlibExt.Analysis.ComplexLines
