/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Local normal form of a holomorphic function

Let `w : ℂ → ℂ` be analytic at `z₀`, and let `m` be the order of vanishing of `w - w z₀` at `z₀`.
Near `z₀`, `w = w z₀ + u ^ m` for an analytic function `u` with `u z₀ = 0` and `deriv u z₀ ≠ 0`,
which is injective near `z₀`. So in the coordinate `u` the function `w` becomes `ζ ↦ w z₀ + ζ ^ m`.

## Main results

* `AnalyticAt.exists_eq_add_pow_of_analyticOrderAt_eq`: if `analyticOrderAt (w · - w z₀) z₀ = m`,
  there are an open set `s ∋ z₀` and a function `u`, analytic at every point of `s`, injective on
  `s`, with `u z₀ = 0`, `deriv u z₀ ≠ 0` and `w z = w z₀ + u z ^ m` for `z ∈ s`. Necessarily
  `m ≥ 1`.
* `AnalyticAt.exists_eq_add_pow`: the same with some `m ≥ 1`, when `w` is not identically equal to
  `w z₀` on any neighbourhood of `z₀`.
* `AnalyticAt.exists_eq_pow_of_meromorphicOrderAt_eq`: the case `w z₀ = 0`, with the order given
  by `meromorphicOrderAt`.

The `m`-th root is built from the factorisation `w z - w z₀ = (z - z₀) ^ m * S z` with
`S z₀ ≠ 0` (`AnalyticAt.analyticOrderAt_eq_natCast`) and a branch of the logarithm of
`S / S z₀` near `z₀`; injectivity comes from Mathlib's inverse function theorem.

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, AMS, 1995, Chapter II, Proposition 4.1 (in
  the plane).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Topology

namespace AnalyticAt

variable {w : ℂ → ℂ} {z₀ : ℂ}

/-- The order of vanishing of `w - w z₀` at `z₀` is never `0`. -/
private lemma one_le_of_analyticOrderAt_sub_eq (hw : AnalyticAt ℂ w z₀) {m : ℕ}
    (hm : analyticOrderAt (fun z ↦ w z - w z₀) z₀ = m) : 1 ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · have h0 := ((hw.sub analyticAt_const).analyticOrderAt_eq_zero).mp (by exact_mod_cast hm)
    simp at h0
  · exact h

/-- **Local normal form.** Let `w : ℂ → ℂ` be analytic at `z₀`, and let `m : ℕ` be the order of
vanishing of `z ↦ w z - w z₀` at `z₀`. Then there are an open set `s` containing `z₀` and a function
`u : ℂ → ℂ`, analytic at every point of `s` and injective on `s`, with `u z₀ = 0`,
`deriv u z₀ ≠ 0` and `w z = w z₀ + u z ^ m` for every `z ∈ s`. -/
theorem exists_eq_add_pow_of_analyticOrderAt_eq (hw : AnalyticAt ℂ w z₀) {m : ℕ}
    (hm : analyticOrderAt (fun z ↦ w z - w z₀) z₀ = m) :
    ∃ u : ℂ → ℂ, ∃ s : Set ℂ, IsOpen s ∧ z₀ ∈ s ∧ u z₀ = 0 ∧ deriv u z₀ ≠ 0 ∧
      (∀ z ∈ s, AnalyticAt ℂ u z) ∧ InjOn u s ∧ ∀ z ∈ s, w z = w z₀ + u z ^ m := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp (hw.one_le_of_analyticOrderAt_sub_eq hm)
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
  -- the factorisation `w z - w z₀ = (z - z₀) ^ m * S z`, `S z₀ ≠ 0`
  obtain ⟨S, hS, hS0, hfactor⟩ := ((hw.sub analyticAt_const).analyticOrderAt_eq_natCast).mp hm
  -- an `m`-th root `c` of `S z₀`, and an `m`-th root `T` of `S / S z₀` near `z₀`
  set c : ℂ := Complex.exp (Complex.log (S z₀) / m)
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  have hcm : c ^ m = S z₀ := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hmC, Complex.exp_log hS0]
  set V : ℂ → ℂ := fun z ↦ S z / S z₀
  have hV : AnalyticAt ℂ V z₀ := hS.div_const
  have hV0 : V z₀ = 1 := div_self hS0
  set T : ℂ → ℂ := fun z ↦ Complex.exp (Complex.log (V z) / m)
  have hT : AnalyticAt ℂ T z₀ :=
    analyticAt_cexp.comp ((hV.clog (by rw [hV0]; exact Complex.one_mem_slitPlane)).div_const)
  have hre : ∀ᶠ z in 𝓝 z₀, 0 < (V z).re :=
    (Complex.continuous_re.continuousAt.comp hV.continuousAt).eventually
      (lt_mem_nhds (by simp [hV0]))
  -- the coordinate `u z = (z - z₀) * c * T z`
  set u : ℂ → ℂ := fun z ↦ (z - z₀) * (c * T z)
  have hu : AnalyticAt ℂ u z₀ := (analyticAt_id.sub analyticAt_const).mul (analyticAt_const.mul hT)
  have hu0 : u z₀ = 0 := by simp [u]
  have hT0 : T z₀ = 1 := by simp [T, hV0]
  have hderiv : deriv u z₀ = c := by
    have hcT : AnalyticAt ℂ (fun z ↦ c * T z) z₀ := analyticAt_const.mul hT
    have hd := ((hasDerivAt_id z₀).sub_const z₀).mul hcT.differentiableAt.hasDerivAt
    have hfun : u = (fun x ↦ id x - z₀) * fun z ↦ c * T z := rfl
    rw [hfun, hd.deriv]
    simp [hT0]
  have hroot : ∀ z, 0 < (V z).re → w z - w z₀ = (z - z₀) ^ m * S z → w z = w z₀ + u z ^ m := by
    intro z hz hwz
    have hVz : V z ≠ 0 := fun h ↦ by simp [h] at hz
    have hTz : T z ^ m = V z := by
      simp only [T]
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hmC, Complex.exp_log hVz]
    have : u z ^ m = (z - z₀) ^ m * S z := by
      simp only [u]
      rw [mul_pow, mul_pow, hcm, hTz]
      simp only [V]
      field_simp
    rw [this, ← hwz]
    ring
  -- an open set where `u` is analytic, injective, and gives the normal form
  have hstrict := hu.hasStrictDerivAt
  rw [hderiv] at hstrict
  have hfd := hstrict.hasStrictFDerivAt_equiv hc
  set R := hfd.toOpenPartialHomeomorph u
  have hev : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ u z ∧ w z = w z₀ + u z ^ m := by
    filter_upwards [hu.eventually_analyticAt, hre, hfactor] with z h1 h2 h3
    exact ⟨h1, hroot z h2 (by simpa [smul_eq_mul] using h3)⟩
  obtain ⟨t, ht, hto, hz₀t⟩ := mem_nhds_iff.mp hev
  refine ⟨u, R.source ∩ t, R.open_source.inter hto,
    ⟨hfd.mem_toOpenPartialHomeomorph_source, hz₀t⟩, hu0, hderiv ▸ hc,
    fun z hz ↦ (ht hz.2).1, ?_, fun z hz ↦ (ht hz.2).2⟩
  exact (hfd.toOpenPartialHomeomorph_coe ▸ R.injOn).mono inter_subset_left

/-- **Local normal form, nonconstant case.** Let `w : ℂ → ℂ` be analytic at `z₀` and not
identically equal to `w z₀` on any neighbourhood of `z₀`. Then there are `m ≥ 1`, an open set `s`
containing `z₀` and a function `u : ℂ → ℂ`, analytic at every point of `s` and injective on `s`,
with `u z₀ = 0`, `deriv u z₀ ≠ 0` and `w z = w z₀ + u z ^ m` for every `z ∈ s`. -/
theorem exists_eq_add_pow (hw : AnalyticAt ℂ w z₀) (hconst : ¬ ∀ᶠ z in 𝓝 z₀, w z = w z₀) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ u : ℂ → ℂ, ∃ s : Set ℂ, IsOpen s ∧ z₀ ∈ s ∧ u z₀ = 0 ∧
      deriv u z₀ ≠ 0 ∧ (∀ z ∈ s, AnalyticAt ℂ u z) ∧ InjOn u s ∧
        ∀ z ∈ s, w z = w z₀ + u z ^ m := by
  have htop : analyticOrderAt (fun z ↦ w z - w z₀) z₀ ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    refine fun h ↦ hconst ?_
    filter_upwards [h] with z hz
    simpa [sub_eq_zero] using hz
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
  exact ⟨m, hw.one_le_of_analyticOrderAt_sub_eq hm.symm,
    hw.exists_eq_add_pow_of_analyticOrderAt_eq hm.symm⟩

/-- **Local normal form at a zero, meromorphic order.** Let `w : ℂ → ℂ` be analytic at `z₀` with
`w z₀ = 0` and `meromorphicOrderAt w z₀ = m` for some `m : ℕ`. Then there are an open set `s`
containing `z₀` and a function `u : ℂ → ℂ`, analytic at every point of `s` and injective on `s`,
with `u z₀ = 0`, `deriv u z₀ ≠ 0` and `w z = u z ^ m` for every `z ∈ s`. -/
theorem exists_eq_pow_of_meromorphicOrderAt_eq (hw : AnalyticAt ℂ w z₀) (hw0 : w z₀ = 0) {m : ℕ}
    (hm : meromorphicOrderAt w z₀ = (m : WithTop ℤ)) :
    ∃ u : ℂ → ℂ, ∃ s : Set ℂ, IsOpen s ∧ z₀ ∈ s ∧ u z₀ = 0 ∧ deriv u z₀ ≠ 0 ∧
      (∀ z ∈ s, AnalyticAt ℂ u z) ∧ InjOn u s ∧ ∀ z ∈ s, w z = u z ^ m := by
  have hord : analyticOrderAt (fun z ↦ w z - w z₀) z₀ = m := by
    simp only [hw0, sub_zero]
    rw [hw.meromorphicOrderAt_eq] at hm
    by_cases htop : analyticOrderAt w z₀ = ⊤
    · simp [htop] at hm
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hk] at hm ⊢
      simp only [ENat.map_natCast] at hm
      have hkm : k = m := by exact_mod_cast WithTop.coe_eq_coe.mp hm
      rw [hkm]
  obtain ⟨u, s, hs, hz₀, hu0, hd, ha, hinj, hnf⟩ := hw.exists_eq_add_pow_of_analyticOrderAt_eq hord
  exact ⟨u, s, hs, hz₀, hu0, hd, ha, hinj, fun z hz ↦ by simpa [hw0] using hnf z hz⟩

end AnalyticAt
