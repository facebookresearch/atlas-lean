/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassFunction
public import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Regularity of the functions in the Landau contour

At the possible pole we use only a punctured equality. Finiteness on compact sets then controls
the low zeros even when the closure of the rectangle meets the pole.
-/

open Complex Filter Topology

namespace MetaMathlibExt.SelbergClassFunction

/-- Every derivative of a Selberg class function is analytic away from one. -/
public lemma analyticAt_iteratedDeriv (F : SelbergClassFunction) (k : ℕ) {z : ℂ} (hz : z ≠ 1) :
    AnalyticAt ℂ (iteratedDeriv k F.toFun) z := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero]
    obtain ⟨m, g, hg, -, h⟩ := F.analyticContinuation
    have hd : AnalyticAt ℂ (fun w : ℂ ↦ (w - 1) ^ m) z :=
      (analyticAt_id.fun_sub analyticAt_const).fun_pow m
    apply ((hg.analyticAt z).fun_div hd (pow_ne_zero _ (sub_ne_zero.mpr hz))).congr
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [h w hw, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hw))]
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- Subtracting a constant from a derivative of a Selberg class function gives a meromorphic
function on the whole plane, regardless of the original function's value at one. -/
public lemma meromorphic_iteratedDeriv_sub (F : SelbergClassFunction) (k : ℕ) (a : ℂ) :
    Meromorphic (fun z ↦ iteratedDeriv k F.toFun z - a) := by
  intro z
  refine MeromorphicAt.fun_sub ?_ analyticAt_const.meromorphicAt
  by_cases hz : z = 1
  · subst z
    induction k with
    | zero =>
      rw [iteratedDeriv_zero]
      obtain ⟨m, g, hg, -, h⟩ := F.analyticContinuation
      have hd : AnalyticAt ℂ (fun w : ℂ ↦ (w - 1) ^ m) 1 :=
        (analyticAt_id.fun_sub analyticAt_const).fun_pow m
      apply ((hg.analyticAt 1).meromorphicAt.fun_div hd.meromorphicAt).congr
      filter_upwards [self_mem_nhdsWithin] with w hw
      change w ≠ 1 at hw
      rw [h w hw, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hw))]
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  · exact (F.analyticAt_iteratedDeriv k hz).meromorphicAt

/-- If a derivative omits `a` on a right half-plane, each compact set contains only finitely
many of its `a`-points. -/
public lemma finite_aPoints_of_isCompact (F : SelbergClassFunction) (k : ℕ) (a : ℂ)
    {E : ℝ} (hr : ∀ s : ℂ, E ≤ s.re → iteratedDeriv k F.toFun s ≠ a)
    {S : Set ℂ} (hS : IsCompact S) :
    {z ∈ S | iteratedDeriv k F.toFun z = a}.Finite := by
  have hf := F.meromorphic_iteratedDeriv_sub k a
  have hn := hf.exists_meromorphicOrderAt_ne_top_iff_forall.mp (by
    refine ⟨↑(E + 1), (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf _)).mpr ?_⟩
    have h : E < (↑(E + 1) : ℂ).re := by simp
    have h' := (isOpen_lt continuous_const continuous_re).mem_nhds h
    filter_upwards [mem_nhdsWithin_of_mem_nhds h'] with z hz
    exact sub_ne_zero.mpr (hr z (le_of_lt hz)))
  have h := hf.meromorphicOn (s := S) |>.eventually_codiscreteWithin_apply_ne_zero (fun z _ ↦ hn z)
  exact (hS.finite_sdiff_of_mem_codiscreteWithin h).subset fun z hz ↦
    ⟨hz.1, fun hne ↦ hne (sub_eq_zero.mpr hz.2)⟩

end MetaMathlibExt.SelbergClassFunction
