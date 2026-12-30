/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Blow-up time bounds for Riccati-type inequalities

If `f` is continuous on `[0, T]`, `f 0 < 0` and `f' ≤ -f²` on `(0, T)`, then `T < -1 / f 0`:
comparing with the solution `t ↦ f 0 / (1 + f 0 t)` of `g' = -g²`, which blows up at
`t = -1 / f 0`, shows that `f` cannot survive that long. No sign of `T` and no separate
differentiability hypothesis is needed: the bound is trivial for `T ≤ 0`, and `f' ≤ -f² < 0`
wherever `f < 0` forces `deriv f ≠ 0`, hence differentiability, there.
-/

@[expose] public section

namespace Real

/-- If `f 0 < 0` and `f' ≤ -f²` on `(0, T)` with `f` continuous on `[0, T]`, then
`T < -1 / f 0`. The usual statement for `T > 0` with `f` differentiable on `(0, T)` is a special
case: for `T ≤ 0` the bound is trivial, and the derivative hypothesis already forces
differentiability where it is used. -/
theorem lt_neg_one_div_of_deriv_le_neg_sq (T : ℝ) (f : ℝ → ℝ)
    (hcont : ContinuousOn f (Set.Icc 0 T))
    (hf0 : f 0 < 0)
    (hineq : ∀ t ∈ Set.Ioo 0 T, deriv f t ≤ -(f t) ^ 2) :
    T < -(1 / f 0) := by
  rcases le_or_gt T 0 with hT | hT
  · have : 0 < -(1 / f 0) := by rw [neg_pos, one_div, inv_lt_zero]; exact hf0
    linarith
  -- `f` stays negative on `[0, T]`: at the first zero `s` of `f`, `f` would be antitone on
  -- `[0, s]` (its derivative is `≤ -f² < 0` there), so `0 ≤ f s ≤ f 0 < 0`.
  have hfneg : ∀ t ∈ Set.Icc 0 T, f t < 0 := by
    by_contra h
    push Not at h
    obtain ⟨t0, ht0, hft0⟩ := h
    let S := Set.Icc 0 T ∩ f ⁻¹' Set.Ici 0
    have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hne : S.Nonempty := ⟨t0, ht0, hft0⟩
    have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    have hsS : sInf S ∈ S := hSc.csInf_mem hne hbdd
    set s := sInf S
    have hfs : 0 ≤ f s := hsS.2
    have hs0 : 0 < s := by
      rcases hsS.1.1.lt_or_eq with h | h
      · exact h
      · rw [← h] at hfs; linarith
    have hsT : s ≤ T := hsS.1.2
    have hlt : ∀ t ∈ Set.Ico 0 s, f t < 0 := by
      intro t ht
      by_contra h'; push Not at h'
      have : s ≤ t := csInf_le hbdd ⟨⟨ht.1, ht.2.le.trans hsT⟩, h'⟩
      linarith [ht.2]
    have hdiff' : ∀ t ∈ Set.Ioo 0 s, DifferentiableAt ℝ f t := by
      intro t ht
      apply differentiableAt_of_deriv_ne_zero
      have h1 := hineq t ⟨ht.1, ht.2.trans_le hsT⟩
      have h2 := hlt t ⟨ht.1.le, ht.2⟩
      have : 0 < (f t) ^ 2 := pow_pos (neg_pos.mpr h2) 2 |>.trans_eq (by ring)
      linarith
    have hanti : AntitoneOn f (Set.Icc 0 s) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s) (hcont.mono (Set.Icc_subset_Icc_right hsT))
      · rw [interior_Icc]; exact fun t ht => (hdiff' t ht).differentiableWithinAt
      · rw [interior_Icc]; intro t ht
        nlinarith [hineq t ⟨ht.1, ht.2.trans_le hsT⟩, sq_nonneg (f t)]
    have := hanti (Set.left_mem_Icc.mpr hs0.le) (Set.right_mem_Icc.mpr hs0.le) hs0.le
    linarith
  have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 T) := by
    intro t ht
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_of_deriv_ne_zero
    have h1 := hineq t ht
    have h2 := hfneg t (Set.Ioo_subset_Icc_self ht)
    have : 0 < (f t) ^ 2 := pow_pos (neg_pos.mpr h2) 2 |>.trans_eq (by ring)
    linarith
  have hIoo_eq : interior (Set.Icc 0 T) = Set.Ioo 0 T := interior_Icc
  have hfne : ∀ t ∈ Set.Icc 0 T, f t ≠ 0 := fun t ht => ne_of_lt (hfneg t ht)
  set g := fun t => -(f t)⁻¹ with hg_def
  have hgcont : ContinuousOn g (Set.Icc 0 T) :=
    ContinuousOn.neg (ContinuousOn.inv₀ hcont hfne)
  have hgdiff : DifferentiableOn ℝ g (Set.Ioo 0 T) :=
    DifferentiableOn.neg (DifferentiableOn.inv hdiff
      (fun t ht => hfne t (Set.Ioo_subset_Icc_self ht)))
  have hgderiv : ∀ t ∈ Set.Ioo 0 T, deriv g t ≤ -1 := by
    intro t ht
    have hft_ne : f t ≠ 0 := hfne t (Set.Ioo_subset_Icc_self ht)
    have hdifft : DifferentiableAt ℝ f t :=
      (hdiff t ht).differentiableAt (IsOpen.mem_nhds isOpen_Ioo ht)
    have hderiv_g : deriv g t = deriv f t / (f t) ^ 2 := by
      have hinv : HasDerivAt (fun t => (f t)⁻¹) (-deriv f t / (f t) ^ 2) t :=
        hdifft.hasDerivAt.inv hft_ne
      have hg_hasderiv : HasDerivAt (fun t => -(f t)⁻¹) (deriv f t / (f t) ^ 2) t := by
        have := hinv.neg
        convert this using 1
        ring
      exact hg_hasderiv.deriv
    rw [hderiv_g]
    have hfsq_pos : (0 : ℝ) < (f t) ^ 2 := by positivity
    have h := hineq t ht
    have hdiv : -(f t) ^ 2 / (f t) ^ 2 = -1 := by
      field_simp
    have : deriv f t / (f t) ^ 2 ≤ -(f t) ^ 2 / (f t) ^ 2 := by
      apply div_le_div_of_nonneg_right h (by positivity)
    linarith
  have hmvt : g T - g 0 ≤ (-1) * (T - 0) := by
    have hTmem : T ∈ Set.Icc 0 T := Set.right_mem_Icc.mpr (le_of_lt hT)
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr (le_of_lt hT)
    exact (convex_Icc 0 T).image_sub_le_mul_sub_of_deriv_le hgcont
      (by rw [hIoo_eq]; exact hgdiff)
      (fun x hx => by rw [hIoo_eq] at hx; exact hgderiv x hx)
      0 h0mem T hTmem (le_of_lt hT)
  have hgT_pos : g T > 0 := by
    simp only [hg_def]
    have hfT := hfneg T (Set.right_mem_Icc.mpr (le_of_lt hT))
    exact neg_pos.mpr (inv_lt_zero.mpr hfT)
  have hTlt : T < g 0 := by linarith
  simp only [hg_def] at hTlt
  rw [show -(1 / f 0) = -(f 0)⁻¹ from by ring]
  exact hTlt

end Real
