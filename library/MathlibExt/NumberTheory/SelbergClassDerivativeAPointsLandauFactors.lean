/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic

/-!
# Removing a finite set of zeros

The quotient below has its removable singularities filled in. It is needed both on disks,
where only some zeros are removed, and on rectangles, where all of them are removed.
-/

open Filter Topology

namespace MetaMathlibExt

/-- For `f` analytic near `U`, factor out the zeros in a finite subset `S` of `U` where `f`
has finite order. The remaining analytic factor `g` is nonzero on `S`. Off the zeros of `f`
its logarithmic derivative differs from that of `f` by the sum of the simple pole terms. -/
public theorem exists_analytic_factor_of_finset {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (S : Finset ℂ)
    (hS : ∀ a ∈ S, a ∈ U ∧ f a = 0 ∧ analyticOrderAt f a ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ a ∈ S, g a ≠ 0) ∧
      (∀ z ∈ U, f z = (∏ a ∈ S, (z - a) ^ analyticOrderNatAt f a) * g z) ∧
      ∀ z ∈ U, f z ≠ 0 → logDeriv f z =
        (∑ a ∈ S, (analyticOrderNatAt f a : ℂ) / (z - a)) + logDeriv g z := by
  classical
  let m := analyticOrderNatAt f
  let p (a z : ℂ) := (z - a) ^ m a
  let P (T : Finset ℂ) := ∏ a ∈ T, p a
  have ha (a z : ℂ) : AnalyticAt ℂ (p a) z :=
    (analyticAt_id.fun_sub analyticAt_const).fun_pow _
  have hp (T : Finset ℂ) (z : ℂ) : AnalyticAt ℂ (P T) z := T.analyticAt_prod fun a _ ↦ ha a z
  have hn (T : Finset ℂ) {z : ℂ} (hz : z ∉ T) : P T z ≠ 0 := by
    unfold P
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun a h ↦ pow_ne_zero _
      (sub_ne_zero.mpr (show z ≠ a from fun e ↦ hz (e ▸ h)))
  have hfac (a : ℂ) (ha : a ∈ S) := (hf a (hS a ha).1).analyticOrderAt_ne_top.mp (hS a ha).2.2
  choose! q hq hqn hqe using hfac
  let g (z : ℂ) := if z ∈ S then q z z / P (S.erase z) z else f z / P S z
  have haway (a : ℂ) (h : a ∉ S) : g =ᶠ[𝓝 a] f / P S := by
    filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds h] with w hw
    exact ite_eq_right hw
  have hid (a : ℂ) (h : a ∈ S) : P S = p a * P (S.erase a) :=
    (Finset.mul_prod_erase S p h).symm
  have hnear (a : ℂ) (h : a ∈ S) : g =ᶠ[𝓝 a] q a / P (S.erase a) := by
    filter_upwards [(S.erase a).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (show a ∉ S.erase a by simp), hqe a h] with z hz he
    by_cases hza : z = a
    · subst z; simp [g, h]
    have hzs : z ∉ S := fun hs ↦ hz (Finset.mem_erase.mpr ⟨hza, hs⟩)
    have hpa : p a z ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hza)
    change f z = p a z * q a z at he
    rw [(haway z hzs).eq_of_nhds, Pi.div_apply, Pi.div_apply, he, hid a h, Pi.mul_apply,
      mul_div_mul_left _ _ hpa]
  have hg : AnalyticOnNhd ℂ g U := by
    intro z hz
    by_cases h : z ∈ S
    · exact ((hq z h).div (hp _ _) (hn _ (Finset.notMem_erase _ _))).congr (hnear z h).symm
    · exact ((hf z hz).div (hp _ _) (hn _ h)).congr (haway z h).symm
  have heq (z : ℂ) (hz : z ∉ S) : f =ᶠ[𝓝 z] P S * g := by
    filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz, haway z hz] with w hw e
    rw [Pi.mul_apply, e, Pi.div_apply, mul_div_cancel₀ _ (hn S hw)]
  refine ⟨g, hg, fun a h ↦ ?_, fun z hz ↦ ?_, fun z hz h ↦ ?_⟩
  · rw [(hnear a h).eq_of_nhds, Pi.div_apply]
    exact div_ne_zero (hqn a h) (hn _ (Finset.notMem_erase _ _))
  · change f z = (∏ a ∈ S, p a z) * g z
    rw [← Finset.prod_apply]
    change f z = P S z * g z
    by_cases h : z ∈ S
    · have e : f z = p z z * q z z := (hqe z h).eq_of_nhds
      rw [hid z h, Pi.mul_apply, (hnear z h).eq_of_nhds, Pi.div_apply, mul_assoc,
        mul_div_cancel₀ _ (hn _ (Finset.notMem_erase _ _)), e]
    · exact (heq z h).eq_of_nhds
  · have hzs : z ∉ S := fun hs ↦ h (hS z hs).2.1
    have hnz : g z ≠ 0 := by
      rw [(haway z hzs).eq_of_nhds, Pi.div_apply]
      exact div_ne_zero h (hn _ hzs)
    rw [(logDeriv_congr_nhds (heq z hzs)).eq_of_nhds,
      logDeriv_mul z (hn _ hzs) hnz (hp _ _).differentiableAt (hg z hz).differentiableAt]
    have hpn : ∀ a ∈ S, p a z ≠ 0 := by
      simpa only [P, Finset.prod_apply, Finset.prod_ne_zero_iff] using hn S hzs
    unfold P
    rw [logDeriv_prod hpn (fun a _ ↦ (ha a z).differentiableAt)]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ w - a) z := differentiableAt_id.sub_const a
    change logDeriv (fun w : ℂ ↦ (w - a) ^ m a) z = _
    rw [logDeriv_fun_pow hd, logDeriv_apply, deriv_sub_const]
    simp [m, div_eq_mul_inv]

end MetaMathlibExt
