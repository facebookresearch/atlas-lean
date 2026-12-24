/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First zero under a sublinear differential inequality

The change of variable `u = x^(1-r)` is made only on strictly positive intervals. No
uniqueness at zero, derivative there, or sign convention for negative values is needed.
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.ODE

/-- **Power estimate before the first zero.**
Let `c` be real.
Assume `r < 1`.
Assume `t > 0`.
Suppose `x` is continuous on `[0,t]`.
Suppose `x` is strictly positive on `[0,t]`.
At each interior time suppose `x` has a derivative `v ≤ -c x^r`.
Then `x(t)^(1-r) ≤ x(0)^(1-r) - (1-r)c t`.

Sources: K. Antwi-Fordjour and E. M. Takyi, *Aggregation as a Double-Edged Sword: Fear,
Allee Effects, and Finite-Time Collapse*, arXiv:2606.17586v1, proof of Theorem 6.2;
the scalar inequality for all real `c` and `r < 1` is derived here. -/
theorem rpow_le_of_deriv_le_neg_mul_rpow {x : ℝ → ℝ} {r c t : ℝ} (hr : r < 1) (ht : 0 < t)
    (hx : ContinuousOn x (Icc 0 t)) (hp : ∀ s ∈ Icc 0 t, 0 < x s)
    (hd : ∀ s ∈ Ioo 0 t, ∃ v, HasDerivAt x v s ∧ v ≤ -c * x s ^ r) :
    x t ^ (1 - r) ≤ x 0 ^ (1 - r) - (1 - r) * c * t := by
  let u := fun s => x s ^ (1 - r)
  have hu : ContinuousOn u (Icc 0 t) := fun s hs =>
    (Real.hasDerivAt_rpow_const (p := 1 - r) (Or.inl (hp s hs).ne')).continuousAt
      |>.comp_continuousWithinAt (hx s hs)
  have du (s) (hs : s ∈ Ioo 0 t) :
      HasDerivAt u (deriv x s * (1 - r) * x s ^ (-r)) s := by
    obtain ⟨v, hv, -⟩ := hd s hs
    simpa only [hv.deriv, show 1 - r - 1 = -r by ring] using
      hv.rpow_const (p := 1 - r) (Or.inl (hp s (Ioo_subset_Icc_self hs)).ne')
  obtain ⟨s, hs, hm⟩ := exists_hasDerivAt_eq_slope u _ ht hu du
  obtain ⟨v, hv, hle⟩ := hd s hs
  have hxs := hp s (Ioo_subset_Icc_self hs)
  have hpow := Real.rpow_pos_of_pos hxs r
  have hv' : v / x s ^ r ≤ -c := (div_le_iff₀ hpow).2 hle
  have hslope : (u t - u 0) / t ≤ -(1 - r) * c := by
    rw [sub_zero, hv.deriv, Real.rpow_neg hxs.le] at hm
    rw [← hm]
    calc v * (1 - r) * (x s ^ r)⁻¹ = (v / x s ^ r) * (1 - r) := by ring
         _ ≤ -c * (1 - r) := mul_le_mul_of_nonneg_right hv' (sub_nonneg.2 hr.le)
         _ = _ := by ring
  have := (div_le_iff₀ ht).1 hslope
  dsimp [u] at this
  linarith

/-- **Existence and explicit deadline for the first zero.**
Assume `r < 1`.
Assume `c > 0`.
Assume `x(0) > 0`.
Suppose `x` is continuous on the nonnegative half-line.
At each `t > 0` for which `x` is strictly positive throughout `[0,t]`, suppose it has a
derivative `v ≤ -c x(t)^r`. Then there is a first zero `0 < T ≤ x(0)^(1-r)/((1-r)c)`:
`x(T)=0` and `x(s)>0` for `0 ≤ s < T`.

Sources: K. Antwi-Fordjour and E. M. Takyi, *Aggregation as a Double-Edged Sword: Fear,
Allee Effects, and Finite-Time Collapse*, arXiv:2606.17586v1, Theorem 6.2;
the comparison argument is stated here independently of its ecological application. -/
theorem exists_first_zero_of_deriv_le_neg_mul_rpow {x : ℝ → ℝ} {r c : ℝ} (hr : r < 1)
    (hc : 0 < c) (h0 : 0 < x 0) (hx : ContinuousOn x (Ici 0))
    (hd : ∀ t, 0 < t → (∀ s ∈ Icc 0 t, 0 < x s) →
      ∃ v, HasDerivAt x v t ∧ v ≤ -c * x t ^ r) :
    ∃ T ∈ Ioc 0 (x 0 ^ (1 - r) / ((1 - r) * c)), x T = 0 ∧ ∀ s ∈ Ico 0 T, 0 < x s := by
  set U := x 0 ^ (1 - r) / ((1 - r) * c) with hU
  have hden := mul_pos (sub_pos.mpr hr) hc
  have hUpos := div_pos (Real.rpow_pos_of_pos h0 (1 - r)) hden
  have hit {t : ℝ} (ht : 0 ≤ t) (h : x t ≤ 0) : ∃ s ∈ Icc 0 t, x s = 0 :=
    intermediate_value_Icc' ht (hx.mono (fun _ hs => hs.1)) ⟨h, h0.le⟩
  let Z := {s ∈ Icc 0 U | x s = 0}
  have hne : Z.Nonempty := by
    by_contra he
    have hp (s) (hs : s ∈ Icc 0 U) : 0 < x s := by
      by_contra! h
      obtain ⟨z, hz, hxz⟩ := hit hs.1 h
      exact he ⟨z, ⟨hz.1, hz.2.trans hs.2⟩, hxz⟩
    have h := rpow_le_of_deriv_le_neg_mul_rpow hr hUpos (hx.mono (fun _ hs => hs.1)) hp
      (fun t ht => hd t ht.1 (fun s hs => hp s ⟨hs.1, hs.2.trans ht.2.le⟩))
    have hcancel : (1 - r) * c * U = x 0 ^ (1 - r) := by
      rw [hU, mul_div_cancel₀ _ hden.ne']
    rw [hcancel, sub_self] at h
    exact (Real.rpow_pos_of_pos (hp U ⟨hUpos.le, le_rfl⟩) _).not_ge h
  have hclosed : IsClosed Z :=
    (hx.mono (show Icc 0 U ⊆ Ici 0 from fun _ hs => hs.1)).preimage_isClosed_of_isClosed
      isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
  have hlow : BddBelow Z := ⟨0, fun _ hs => hs.1.1⟩
  have hz := hclosed.csInf_mem hne hlow
  change sInf Z ∈ Icc 0 U ∧ x (sInf Z) = 0 at hz
  refine ⟨sInf Z, ⟨lt_of_le_of_ne hz.1.1 (fun e => h0.ne' (by simpa only [← e] using hz.2)),
    hz.1.2⟩, hz.2, ?_⟩
  intro t ht
  by_contra! h
  obtain ⟨z, hm, he⟩ := hit ht.1 h
  have hz' : z ∈ Z := ⟨⟨hm.1, hm.2.trans (ht.2.le.trans hz.1.2)⟩, he⟩
  exact (hm.2.trans_lt ht.2).not_ge (csInf_le hlow hz')

/-- **Strict decrease of the extinction deadline with the loss coefficient.**
Let `u > 0` be the initial value.
Assume `r < 1`.
Assume `c₁ > 0`.
Suppose `c₁ < c₂`.
Then `u^(1-r)/((1-r)c₂)` is strictly smaller than the deadline with coefficient `c₁`.

Sources: derived from the bound of K. Antwi-Fordjour and E. M. Takyi,
arXiv:2606.17586v1, Theorem 6.2. -/
theorem sublinear_deadline_lt_of_lt_coefficient {u r c₁ c₂ : ℝ} (hu : 0 < u) (hr : r < 1)
    (hc : 0 < c₁) (h : c₁ < c₂) :
    u ^ (1 - r) / ((1 - r) * c₂) < u ^ (1 - r) / ((1 - r) * c₁) :=
  div_lt_div_of_pos_left (Real.rpow_pos_of_pos hu _) (mul_pos (sub_pos.mpr hr) hc)
    (mul_lt_mul_of_pos_left h (sub_pos.mpr hr))

/-- **Strict increase of the extinction deadline with the exponent at low density.**
Let `0 < u` be the initial value.
Assume `u ≤ 1`.
Assume `c > 0`.
Suppose `r₁ < r₂`.
Suppose `r₂ < 1`.
Then `u^(1-r₁)/((1-r₁)c)` is strictly smaller than the deadline for `r₂`.

Sources: derived from the bound of K. Antwi-Fordjour and E. M. Takyi,
arXiv:2606.17586v1, Theorem 6.2. -/
theorem sublinear_deadline_lt_of_lt_exponent {u r₁ r₂ c : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hc : 0 < c) (hr : r₁ < r₂) (hr' : r₂ < 1) :
    u ^ (1 - r₁) / ((1 - r₁) * c) < u ^ (1 - r₂) / ((1 - r₂) * c) := by
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hu hu' (sub_le_sub_left hr.le 1))
    (mul_nonneg (sub_nonneg.mpr (hr.trans hr').le) hc.le))
  exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos hu _) (mul_pos (sub_pos.mpr hr') hc)
    (mul_lt_mul_of_pos_right (sub_lt_sub_left hr 1) hc)

end MathlibExt.Analysis.ODE
