/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import MathlibExt.Probability.StationaryDistributionContinuity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Group.MinMax

/-!
# Poisson equation and derivative of a unique stationary distribution

Let `P` be a row-stochastic matrix over a finite type `S` with exactly one stationary
distribution `κ`. Every real vector `v` with `v ᵥ* P = v` is then `(∑_s v s) • κ`, and for every
`f : S → ℝ` with `κ ⬝ᵥ f = 0` the Poisson equation `h - P *ᵥ h = f` has a solution. No
irreducibility or aperiodicity is assumed beyond the uniqueness of `κ`.

For a family `P w` of matrices differentiable at `w₀`, with stationary distributions `κ w` near
`w₀` and a unique stationary distribution at `w₀`, the expectation `κ w ⬝ᵥ f` is differentiable at
`w₀` with derivative `κ w₀ ⬝ᵥ (P' *ᵥ h)`, where `P'` is the derivative of `P` at `w₀` and
`h - P w₀ *ᵥ h = f - κ w₀ ⬝ᵥ f`. The proof uses the identity
`κ w ⬝ᵥ f - κ w₀ ⬝ᵥ f = κ w ⬝ᵥ ((P w - P w₀) *ᵥ h)` and the continuity of `κ` at `w₀`
(`MathlibExt.Probability.tendsto_stationary_of_unique`).

## Main results

* `MathlibExt.Probability.eq_smul_of_vecMul_eq_self`: an invariant vector of a stochastic matrix
  with a unique stationary distribution `κ` is a multiple of `κ`.
* `MathlibExt.Probability.exists_sub_mulVec_eq`: the Poisson equation `h - P *ᵥ h = f` has a
  solution for every `f` with `κ ⬝ᵥ f = 0`.
* `MathlibExt.Probability.hasDerivAt_dotProduct_stationary`: the derivative of the stationary
  expectation of `f` at a point where the stationary distribution is unique.
-/

@[expose] public section

open Filter Topology Matrix Module

namespace MathlibExt.Probability

variable {S : Type*} [Fintype S]

/-- **Invariant vectors of a stochastic matrix with a unique stationary distribution.** Let `P`
be a row-stochastic matrix over a finite type `S`, and `κ` a vector such that every vector `u`
with `u ≥ 0`, `∑_s u s = 1` and `u ᵥ* P = u` equals `κ`. Then every real vector `v` with
`v ᵥ* P = v` equals `(∑_s v s) • κ`.

Source: derived here. Compare `MathlibExt.Probability.CesaroLimit.tendsto_inv_smul_sum_range_pow`,
from which it also follows. -/
theorem eq_smul_of_vecMul_eq_self [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {κ : S → ℝ}
    (huniq : ∀ v : S → ℝ, (∀ s, 0 ≤ v s) → ∑ s, v s = 1 → v ᵥ* P = v → v = κ)
    {v : S → ℝ} (hv : v ᵥ* P = v) : v = (∑ s, v s) • κ := by
  obtain ⟨hP0, hP1⟩ := mem_rowStochastic_iff_sum.mp hP
  -- The positive part of an invariant vector is invariant.
  have hpos : ∀ u : S → ℝ, u ᵥ* P = u →
      (fun s => max (u s) 0) ᵥ* P = fun s => max (u s) 0 := by
    intro u hu
    set up : S → ℝ := fun s => max (u s) 0 with hup
    have hge : ∀ t, up t ≤ (up ᵥ* P) t := by
      intro t
      have h1 : u t ≤ (up ᵥ* P) t := by
        calc u t = (u ᵥ* P) t := by rw [hu]
          _ = ∑ s, u s * P s t := rfl
          _ ≤ ∑ s, up s * P s t := Finset.sum_le_sum fun s _ =>
              mul_le_mul_of_nonneg_right (le_max_left _ _) (hP0 s t)
          _ = (up ᵥ* P) t := rfl
      have h2 : 0 ≤ (up ᵥ* P) t :=
        Finset.sum_nonneg fun s _ => mul_nonneg (le_max_right _ _) (hP0 s t)
      exact max_le h1 h2
    have hsum : ∑ t, (up ᵥ* P) t = ∑ t, up t := by
      simp only [vecMul, dotProduct]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, hP1]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sub_nonneg.mpr (hge t)).mp
      (by rw [Finset.sum_sub_distrib, hsum, sub_self])
    funext t
    have := hzero t (Finset.mem_univ t)
    linarith
  -- A nonnegative invariant vector is a multiple of `κ`.
  have hmul : ∀ u : S → ℝ, (∀ s, 0 ≤ u s) → u ᵥ* P = u → u = (∑ s, u s) • κ := by
    intro u hu0 hu
    by_cases hm : ∑ s, u s = 0
    · have hz : ∀ s, u s = 0 := fun s =>
        (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hu0 s).mp hm s (Finset.mem_univ s)
      funext s
      simp [hz]
    · have hm' : 0 < ∑ s, u s := lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hu0 s) (Ne.symm hm)
      have hk := huniq ((∑ s, u s)⁻¹ • u) (fun s => by
          simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr hm'.le) (hu0 s))
        (by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; field_simp)
        (by rw [smul_vecMul, hu])
      rw [← hk, smul_smul, mul_inv_cancel₀ hm, one_smul]
  have hv1 := hmul _ (fun s => le_max_right _ _) (hpos v hv)
  have hv2 := hmul _ (fun s => le_max_right _ _) (hpos (-v) (by rw [neg_vecMul, hv]))
  have hdec : v = (fun s => max (v s) 0) - fun s => max ((-v) s) 0 := by
    funext s
    simp only [Pi.sub_apply, Pi.neg_apply]
    exact (max_zero_sub_eq_self (v s)).symm
  have hsum : ∑ s, v s = ∑ s, max (v s) 0 - ∑ s, max ((-v) s) 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by
      simp only [Pi.neg_apply]
      exact (max_zero_sub_eq_self (v s)).symm
  conv_lhs => rw [hdec, hv1, hv2]
  rw [hsum, sub_smul]

/-- **Poisson equation for a stochastic matrix with a unique stationary distribution.** Let `P`
be a row-stochastic matrix over a finite type `S`, and `κ` a vector with `∑_s κ s = 1` and
`κ ᵥ* P = κ` such that every vector `v` with `v ≥ 0`, `∑_s v s = 1` and `v ᵥ* P = v` equals `κ`.
Then for every `f : S → ℝ` with `κ ⬝ᵥ f = 0` there is `h : S → ℝ` with `h - P *ᵥ h = f`.

Source: derived here. -/
theorem exists_sub_mulVec_eq [DecidableEq S] {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {κ : S → ℝ} (hκ : ∑ s, κ s = 1 ∧ κ ᵥ* P = κ)
    (huniq : ∀ v : S → ℝ, (∀ s, 0 ≤ v s) → ∑ s, v s = 1 → v ᵥ* P = v → v = κ)
    {f : S → ℝ} (hf : κ ⬝ᵥ f = 0) : ∃ h : S → ℝ, h - P *ᵥ h = f := by
  set A : Matrix S S ℝ := 1 - P with hA
  let φ : (S → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => κ ⬝ᵥ g
      map_add' := dotProduct_add κ
      map_smul' := fun c g => by simp [dotProduct_smul] }
  -- The range of `A` lies in the kernel of `g ↦ κ ⬝ᵥ g`.
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker φ := by
    rintro _ ⟨h, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, φ, mulVecLin_apply, hA,
      sub_mulVec, one_mulVec, dotProduct_sub, dotProduct_mulVec, hκ.2, sub_self]
  -- The kernel of `Aᵀ` is spanned by `κ`.
  have hker : LinearMap.ker Aᵀ.mulVecLin = Submodule.span ℝ {κ} := by
    ext v
    simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]
    constructor
    · intro hv
      have hv' : v ᵥ* P = v := by
        rw [hA, vecMul_sub, vecMul_one, sub_eq_zero] at hv
        exact hv.symm
      rw [eq_smul_of_vecMul_eq_self hP huniq hv']
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self κ)
    · intro hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [hA, vecMul_sub, vecMul_one, smul_vecMul, hκ.2, sub_self]
  have hκ0 : κ ≠ 0 := by
    intro h
    have := hκ.1
    simp [h] at this
  have hrank : finrank ℝ (LinearMap.range A.mulVecLin) = Fintype.card S - 1 := by
    have h1 : Aᵀ.rank = A.rank := rank_transpose A
    have h2 := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [hker, finrank_span_singleton hκ0, Module.finrank_fintype_fun_eq_card] at h2
    unfold Matrix.rank at h1
    omega
  have hrankφ : finrank ℝ (LinearMap.ker φ) = Fintype.card S - 1 := by
    have h2 := φ.finrank_range_add_finrank_ker
    have hsurj : LinearMap.range φ = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro c
      refine ⟨fun _ => c, ?_⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, φ, dotProduct, ← Finset.sum_mul, hκ.1,
        one_mul]
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h2
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank, hrankφ])
  have hfmem : f ∈ LinearMap.range A.mulVecLin := by
    rw [heq]
    exact hf
  obtain ⟨h, hh⟩ := hfmem
  refine ⟨h, ?_⟩
  simpa [hA, sub_mulVec] using hh

/-- **Stationary distributions near a matrix with a single stationary distribution.** Let $S$ be a
finite set, $X$ a topological space, $w_0 \in X$ and $P(w)$, for $w \in X$, real $S \times S$
matrices whose entries are continuous at $w_0$. For every $w$ in a neighbourhood of $w_0$ let
$\kappa(w)$ be a stationary distribution of $P(w)$: $\kappa(w)(s) \ge 0$, $\sum_s \kappa(w)(s) = 1$
and $\kappa(w) P(w) = \kappa(w)$. If $\kappa(w_0)$ is the only vector with these three properties
for $P(w_0)$, then $\kappa(w) \to \kappa(w_0)$ as $w \to w_0$.

Source: derived here. -/
theorem tendsto_stationary_of_eventually {X : Type*} [TopologicalSpace X] {P : X → Matrix S S ℝ}
    {w₀ : X} (hP : ∀ s t, ContinuousAt (fun w => P w s t) w₀) {κ : X → S → ℝ}
    (hκ : ∀ᶠ w in 𝓝 w₀, (∀ s, 0 ≤ κ w s) ∧ ∑ s, κ w s = 1 ∧ κ w ᵥ* P w = κ w)
    (huniq : ∀ v : S → ℝ, (∀ s, 0 ≤ v s) → ∑ s, v s = 1 → v ᵥ* P w₀ = v → v = κ w₀) :
    Tendsto κ (𝓝 w₀) (𝓝 (κ w₀)) := by
  classical
  set U : Set X := {w | (∀ s, 0 ≤ κ w s) ∧ ∑ s, κ w s = 1 ∧ κ w ᵥ* P w = κ w} with hU
  have hUn : U ∈ 𝓝 w₀ := hκ
  have hw₀ : w₀ ∈ U := mem_of_mem_nhds hUn
  set P₁ : X → Matrix S S ℝ := fun w => if w ∈ U then P w else P w₀ with hP₁
  set κ₁ : X → S → ℝ := fun w => if w ∈ U then κ w else κ w₀ with hκ₁
  have hPeq : ∀ᶠ w in 𝓝 w₀, P₁ w = P w := by
    filter_upwards [hUn] with w hw
    simp [hP₁, hw]
  have hκeq : ∀ᶠ w in 𝓝 w₀, κ₁ w = κ w := by
    filter_upwards [hUn] with w hw
    simp [hκ₁, hw]
  have h0 : κ₁ w₀ = κ w₀ := by simp [hκ₁]
  have hP₀ : P₁ w₀ = P w₀ := by simp [hP₁]
  have hlim := tendsto_stationary_of_unique (P := P₁) (x₀ := w₀) (κ := κ₁)
    (fun s t => (hP s t).congr (by
      filter_upwards [hPeq] with w hw
      rw [hw]))
    (fun w s => by
      by_cases hw : w ∈ U
      · simp only [hκ₁, hw, ↓reduceIte]
        exact hw.1 s
      · simp only [hκ₁, hw, ↓reduceIte]
        exact hw₀.1 s)
    (fun w => by
      by_cases hw : w ∈ U
      · simp only [hκ₁, hw, ↓reduceIte]
        exact hw.2.1
      · simp only [hκ₁, hw, ↓reduceIte]
        exact hw₀.2.1)
    (fun w => by
      by_cases hw : w ∈ U
      · simp only [hκ₁, hP₁, hw, ↓reduceIte]
        exact hw.2.2
      · simp only [hκ₁, hP₁, hw, ↓reduceIte]
        exact hw₀.2.2)
    (fun v hv0 hv1 hvP => by
      rw [h0]
      exact huniq v hv0 hv1 (by rwa [hP₀] at hvP))
  rw [h0] at hlim
  exact hlim.congr' hκeq

/-- **Derivative of a unique stationary distribution.** Let `S` be a finite type, `P w` a square
matrix indexed by `S` for each real `w`, and `P'` a matrix with
`d/dw P w s t = P' s t` at `w₀` for all `s, t`. Let `κ w` be a vector with `κ w ≥ 0`,
`∑_s κ w s = 1` and `κ w ᵥ* P w = κ w` for every `w` near `w₀`, such that every vector `v` with
`v ≥ 0`, `∑_s v s = 1` and `v ᵥ* P w₀ = v` equals `κ w₀`. Let `f, h : S → ℝ` with
`h - P w₀ *ᵥ h = f - κ w₀ ⬝ᵥ f`. Then `w ↦ κ w ⬝ᵥ f` has derivative `κ w₀ ⬝ᵥ (P' *ᵥ h)` at `w₀`.

Source: derived here. -/
theorem hasDerivAt_dotProduct_stationary {P : ℝ → Matrix S S ℝ} {P' : Matrix S S ℝ} {w₀ : ℝ}
    (hP : ∀ s t, HasDerivAt (fun w => P w s t) (P' s t) w₀) {κ : ℝ → S → ℝ}
    (hκ : ∀ᶠ w in 𝓝 w₀, (∀ s, 0 ≤ κ w s) ∧ ∑ s, κ w s = 1 ∧ κ w ᵥ* P w = κ w)
    (huniq : ∀ v : S → ℝ, (∀ s, 0 ≤ v s) → ∑ s, v s = 1 → v ᵥ* P w₀ = v → v = κ w₀)
    {f h : S → ℝ} (hh : h - P w₀ *ᵥ h = f - fun _ => κ w₀ ⬝ᵥ f) :
    HasDerivAt (fun w => κ w ⬝ᵥ f) (κ w₀ ⬝ᵥ (P' *ᵥ h)) w₀ := by
  have hlim : Tendsto κ (𝓝 w₀) (𝓝 (κ w₀)) :=
    tendsto_stationary_of_eventually (fun s t => (hP s t).continuousAt) hκ huniq
  rw [hasDerivAt_iff_tendsto_slope]
  -- The exact identity `κ w ⬝ᵥ f - κ w₀ ⬝ᵥ f = κ w ⬝ᵥ ((P w - P w₀) *ᵥ h)` near `w₀`.
  have hid : ∀ᶠ w in 𝓝[≠] w₀, ∑ s, κ w s * ∑ t, slope (fun w => P w s t) w₀ w * h t =
      slope (fun w => κ w ⬝ᵥ f) w₀ w := by
    filter_upwards [nhdsWithin_le_nhds hκ] with w hw
    have hdiff : κ w ⬝ᵥ f - κ w₀ ⬝ᵥ f = κ w ⬝ᵥ ((P w - P w₀) *ᵥ h) := by
      have h1 : κ w ⬝ᵥ (f - fun _ => κ w₀ ⬝ᵥ f) = κ w ⬝ᵥ f - κ w₀ ⬝ᵥ f := by
        rw [dotProduct_sub]
        congr 1
        simp only [dotProduct, ← Finset.sum_mul, hw.2.1, one_mul]
      rw [← h1, ← hh, sub_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_mulVec (κ w) (P w),
        hw.2.2]
    simp only [slope_def_field]
    rw [hdiff]
    simp only [dotProduct, mulVec, Matrix.sub_apply, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  refine Tendsto.congr' hid ?_
  simp only [dotProduct, mulVec]
  refine tendsto_finsetSum _ fun s _ => ?_
  refine (((continuous_apply s).tendsto _).comp (hlim.mono_left nhdsWithin_le_nhds)).mul ?_
  refine tendsto_finsetSum _ fun t _ => ?_
  exact (hasDerivAt_iff_tendsto_slope.mp (hP s t)).mul_const _

end MathlibExt.Probability
