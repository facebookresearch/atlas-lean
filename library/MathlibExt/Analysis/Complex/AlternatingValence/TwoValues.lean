/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.AlternatingValence.LocalProduct
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.MeasureTheory.Topology
import Mathlib.Tactic

/-!
# Two target values

The order of the product at a ring site is the order of that ring's factor. Rotation
turns positive orders into multiplicities at `-1` and negative orders into multiplicities
at `1`. The calculation takes place on punctured neighborhoods, independently of the
assigned point values at poles.
-/

noncomputable section
namespace AlternatingValence

open Filter Topology MeasureTheory Set

/-- Target `-1` for even `i` and `1` for odd `i`. -/
@[expose] public def target (i : ℕ) : ℂ := if i % 2 = 0 then -1 else 1

variable {j i : ℕ} {z : ℂ}

private lemma spiral_order (h : near j z) :
    meromorphicOrderAt spiral z = meromorphicOrderAt (piece j) z := by
  obtain ⟨g, hg, hc, _, he⟩ := split_spiral (j := j) (z := z)
    (fun _ hk hn => hk (near_unique hn h))
  have hn : g z ≠ 0 := by
    intro he'
    rw [he'] at hc
    norm_num at hc
  rw [meromorphicOrderAt_congr (he.filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_mul_of_ne_zero hg hn]

private lemma piece_order (j : ℕ) (z : ℂ) :
    meromorphicOrderAt (piece j) z =
      let p := power j (degree j)
      if j % 2 = 0 then meromorphicOrderAt p z - meromorphicOrderAt (fun w => p w - 1) z
      else meromorphicOrderAt (fun w => p w - 1) z - meromorphicOrderAt p z := by
  have h := (power_analytic j (degree j) z).meromorphicAt
  have h' := h.sub (MeromorphicAt.const (1 : ℂ) z)
  unfold piece
  by_cases hj : j % 2 = 0 <;> simp only [hj, ↓reduceIte]
  · exact meromorphicOrderAt_div h h'
  exact meromorphicOrderAt_div h' h

private lemma power_center (j : ℕ) : power j (degree j) (center j) = 0 := by
  simp [power, coord, (degree_pos j).ne']

private lemma center_order (j : ℕ) : meromorphicOrderAt spiral (center j) =
    if j % 2 = 0 then (degree j : WithTop ℤ) else -(degree j : WithTop ℤ) := by
  have hc : AnalyticAt ℂ (coord j) (center j) := by unfold coord; fun_prop
  have ho : meromorphicOrderAt (coord j) (center j) = 1 := by
    rw [hc.meromorphicOrderAt_eq, hc.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (by simp [coord]) (by rw [(coord_deriv j _).deriv]; exact inv_ne_zero (arm_ne j))]
    simp
  have hp : meromorphicOrderAt (power j (degree j)) (center j) = (degree j : WithTop ℤ) := by
    change meromorphicOrderAt (coord j ^ degree j) (center j) = _
    rw [meromorphicOrderAt_pow hc.meromorphicAt, ho, mul_one]
  have ha : AnalyticAt ℂ (fun w => power j (degree j) w - 1) (center j) :=
    (power_analytic _ _ _).sub analyticAt_const
  have hq : meromorphicOrderAt (fun w => power j (degree j) w - 1) (center j) = 0 := by
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr (by simp [power_center])]
    simp
  have hn : near j (center j) := by norm_num [near, coord]
  rw [spiral_order hn, piece_order]
  simp only [hp, hq, sub_zero, zero_sub]

private lemma site_order (j k : ℕ) : meromorphicOrderAt spiral (site j (degree j) k) =
    if j % 2 = 0 then -1 else 1 := by
  let z := site j (degree j) k
  have he : power j (degree j) z = 1 := power_site j k (degree_pos j)
  have ha := power_analytic j (degree j) z
  have hp : meromorphicOrderAt (power j (degree j)) z = 0 := by
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr (by rw [he]; norm_num)]
    simp
  have hd : deriv (power j (degree j)) z ≠ 0 := by
    rw [(power_deriv _ _ _).deriv]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (degree_pos j).ne')
      (pow_ne_zero _ (by unfold z; rw [coord_site]; exact Complex.exp_ne_zero _)))
        (inv_ne_zero (arm_ne _))
  have hq : meromorphicOrderAt (fun w => power j (degree j) w - 1) z = 1 := by
    have ha' : AnalyticAt ℂ (fun w => power j (degree j) w - 1) z := ha.sub analyticAt_const
    have ho := ha.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
    rw [he] at ho
    rw [ha'.meromorphicOrderAt_eq, ho]
    simp
  rw [spiral_order (near_site j _ k), piece_order]
  change (if j % 2 = 0 then meromorphicOrderAt (power j (degree j)) z -
    meromorphicOrderAt (fun w => power j (degree j) w - 1) z else
    meromorphicOrderAt (fun w => power j (degree j) w - 1) z -
    meromorphicOrderAt (power j (degree j)) z) = _
  rw [hp, hq, zero_sub, sub_zero]

private lemma rotate_order {n : ℕ} (hn : 0 < n)
    (h : meromorphicOrderAt spiral z = if i % 2 = 0 then (n : WithTop ℤ) else -(n : WithTop ℤ)) :
    meromorphicOrderAt (fun w => witness w - target i) z = (n : WithTop ℤ) := by
  let c : ℂ → ℂ := fun _ => 1
  have hc : MeromorphicAt c z := MeromorphicAt.const _ _
  have ho : meromorphicOrderAt c z = 0 := by simp [c, meromorphicOrderAt_const]
  have hs := spiral_meromorphic z
  have hd := hs.add hc
  have hp : (0 : WithTop ℤ) < n := by exact_mod_cast hn
  have hn' : -(n : WithTop ℤ) < 0 := by
    exact WithTop.coe_lt_coe.mpr (show -(n : ℤ) < 0 by omega)
  have hq : meromorphicOrderAt (spiral + c) z = if i % 2 = 0 then 0 else -(n : WithTop ℤ) := by
    have hne : meromorphicOrderAt spiral z ≠ meromorphicOrderAt c z := by
      rw [h, ho]
      split
      · exact hp.ne'
      exact hn'.ne
    rw [meromorphicOrderAt_add_of_ne hs hc hne, h, ho]
    split
    · exact min_eq_right hp.le
    exact min_eq_left hn'.le
  have hne : ∀ᶠ w in 𝓝[≠] z, spiral w + 1 ≠ 0 := by
    apply hd.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    rw [← meromorphicOrderAt_eq_top_iff, hq]
    split <;> simp
  by_cases hi : i % 2 = 0
  · have he : (fun w => witness w - target i) =ᶠ[𝓝[≠] z]
        ((fun _ => (2 : ℂ)) * spiral) / (spiral + c) := by
      filter_upwards [hne] with w hw
      simp only [witness, target, hi, ↓reduceIte, Pi.div_apply, Pi.mul_apply, Pi.add_apply, c]
      field_simp
      ring
    rw [meromorphicOrderAt_congr he, meromorphicOrderAt_div
      ((MeromorphicAt.const (2 : ℂ) z).mul hs) hd,
      meromorphicOrderAt_mul_of_ne_zero analyticAt_const (by norm_num : (2 : ℂ) ≠ 0), h, hq]
    simp [hi]
  have he : (fun w => witness w - target i) =ᶠ[𝓝[≠] z]
      (fun _ => (-2 : ℂ)) / (spiral + c) := by
    filter_upwards [hne] with w hw
    simp only [witness, target, hi, ↓reduceIte, Pi.div_apply, Pi.add_apply, c]
    field_simp
    ring
  rw [meromorphicOrderAt_congr he, meromorphicOrderAt_div (MeromorphicAt.const _ _) hd, hq]
  simp [hi, meromorphicOrderAt_const]

/-- For matching parity, the order of the rotated product minus the target at center
`j` is its full degree. -/
public lemma order_center (h : j % 2 = i % 2) :
    meromorphicOrderAt (fun z => witness z - target i) (center j) = (degree j : WithTop ℤ) := by
  apply rotate_order (degree_pos _)
  rw [center_order, h]

/-- For opposite parity, the meromorphic order of the rotated product minus the target
at each grid site is one, independently of its assigned point value. -/
public lemma order_site (h : j % 2 ≠ i % 2) (k : ℕ) :
    meromorphicOrderAt (fun z => witness z - target i) (site j (degree j) k) = 1 := by
  rw [← Nat.cast_one (R := WithTop ℤ)]
  apply rotate_order Nat.one_pos
  rw [site_order, Nat.cast_one]
  split_ifs <;> first | rfl | omega

/-- Two differentiability points of the rotated product have distinct values. -/
public lemma distinct_values : ∃ u v : ℂ, DifferentiableAt ℂ witness u ∧
    DifferentiableAt ℂ witness v ∧ witness u ≠ witness v := by
  have ha := (witness_meromorphic (center 0) trivial).eventually_analyticAt
  obtain ⟨u, hu⟩ := ha.exists
  by_contra! h
  have he : (fun z => witness z - target 0) =ᶠ[𝓝[≠] center 0] fun _ => witness u - target 0 := by
    filter_upwards [ha] with z hz
    rw [h u z hu.differentiableAt hz.differentiableAt]
  have ho := order_center (j := 0) rfl
  rw [meromorphicOrderAt_congr he, meromorphicOrderAt_const] at ho
  split at ho
  · exact WithTop.natCast_ne_top _ ho.symm
  exact (show (0 : WithTop ℤ) < degree 0 by exact_mod_cast degree_pos 0).ne ho

/-- Almost everywhere, the rotation has nonzero denominator and every normalized power
avoids both zero and one. -/
public lemma regular_ae : ∀ᵐ z : ℂ, spiral z + 1 ≠ 0 ∧
    ∀ j, power j (degree j) z ≠ 0 ∧ power j (degree j) z - 1 ≠ 0 := by
  have hc : ae (volume : Measure ℂ) ≤ codiscreteWithin (univ : Set ℂ) := by
    simpa using (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ))
      (MeasurableSet.univ (α := ℂ)))
  have hm : MeromorphicOn (fun w => spiral w + 1) univ := fun w _ =>
    (spiral_meromorphic w).add (MeromorphicAt.const _ _)
  have ho : meromorphicOrderAt (fun w => spiral w + 1) (center 0) ≠ ⊤ := by
    have h := meromorphicOrderAt_add_eq_right_of_lt (f₂ := fun _ => (1 : ℂ))
      (spiral_meromorphic (center 0)) (by
        rw [center_order]
        simpa [meromorphicOrderAt_const] using degree_pos 0)
    change meromorphicOrderAt (spiral + fun _ => (1 : ℂ)) (center 0) ≠ ⊤
    rw [h]
    simp [meromorphicOrderAt_const]
  refine Eventually.and (hc (hm.codiscreteWithin_setOfPred_ne_zero (fun _ hz =>
    hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ trivial hz ho))) ?_
  rw [ae_all_iff]
  intro j
  have h : AnalyticOnNhd ℂ (power j (degree j)) univ := fun z _ => power_analytic _ _ _
  have h' : AnalyticOnNhd ℂ (fun w => power j (degree j) w - 1) univ := fun z _ =>
    (power_analytic _ _ _).sub analyticAt_const
  exact Eventually.and (hc (h.preimage_zero_mem_codiscreteWithin
    (x := site j (degree j) 0) (by rw [power_site _ _ (degree_pos j)]; norm_num)
    trivial isConnected_univ)) (hc (h'.preimage_zero_mem_codiscreteWithin
    (x := center j) (by simp [power_center]) trivial isConnected_univ))

end AlternatingValence
