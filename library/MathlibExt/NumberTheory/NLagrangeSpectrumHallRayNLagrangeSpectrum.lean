/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NLagrangeSpectrumDivisibility
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.NumberTheory.ContinuedFractions.CommonPrefix

import MathlibExt.NumberTheory.LagrangeUnimodularInvariance
import MathlibExt.NumberTheory.NLagrangeSpectrumNLagrangeSpectrumEqClosureQuadratic
import MathlibExt.NumberTheory.NLagrangeSpectrumNLagrangeSpectrumSubsetNMarkoffSpectrumAttained
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Hall's ray in the $n$-Lagrange spectrum

For every positive $n$, `MetaMathlibExt.hall_ray_nLagrangeSpectrum` gives the inclusions
$[nF, \infty) \subseteq L_n \subseteq M_n$, where $F$ is the infimum of the starting points of
rays contained in the classical Lagrange spectrum.

Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus,
*Raney Transducers and the Lowest Point of the n-Lagrange Spectrum*,
INTEGERS 25 (2025), Article A47, Proposition 14.
-/

namespace MetaMathlibExt

open Filter Topology

private lemma nLagrangeSpectrum_one_closed :
    IsClosed (nLagrangeSpectrum 1) := by
  rw [nLagrangeSpectrum_eq_closure_quadratic 1 le_rfl]
  exact isClosed_closure

private abbrev ratFilter (x : ℝ) := comap ((↑) : ℚ → ℝ) (𝓝[≠] x)

private noncomputable def approximationScore (n : ℕ) (x : ℝ) (r : ℚ) : ℝ :=
  (r.den.gcd n : ℝ) / ((r.den : ℝ) ^ 2 * |(r : ℝ) - x|)

private lemma ratFilter_neBot {x : ℝ} (hx : Irrational x) : (ratFilter x).NeBot := by
  have h : ∃ᶠ _ in ratFilter x, True := by
    rw [frequently_comap, frequently_iff]
    intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp ht
    obtain ⟨r, hxr, hr⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
    refine ⟨(r : ℝ), hball ⟨?_, (hx.ne_rat r).symm⟩, r, rfl, trivial⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxr)]
    linarith
  exact ⟨fun hbot => by simp [hbot] at h⟩

private lemma approximability_le_scaled {n : ℕ} (hn : 0 < n) {x α : ℝ}
    (hα : nLagrangeApproximability 1 x = α) :
    nLagrangeApproximability n x ≤ ((n : ℝ) * α : ℝ) := by
  change limsup (fun q => (approximationScore 1 x q : EReal)) (ratFilter x) = α at hα
  apply (limsup_le_iff).mpr
  intro t ht
  obtain ⟨u, hu, hut⟩ := EReal.exists_between_coe_real ht
  have hlt : α < u / n := (lt_div_iff₀ (by positivity)).mpr (by
    simpa only [mul_comm] using EReal.coe_lt_coe_iff.mp hu)
  have he := eventually_lt_of_limsup_lt (hα ▸ EReal.coe_lt_coe_iff.mpr hlt)
  filter_upwards [he] with r hr
  have hden : 0 ≤ (r.den : ℝ) ^ 2 * |(r : ℝ) - x| := by positivity
  have hg : (r.den.gcd n : ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_dvd hn (Nat.gcd_dvd_right r.den n)
  have hbound : approximationScore n x r ≤ n * approximationScore 1 x r := by
    simpa only [approximationScore, Nat.gcd_one_right, Nat.cast_one, ← mul_div_assoc, mul_one] using
      div_le_div_of_nonneg_right hg hden
  refine (EReal.coe_lt_coe_iff.mpr (hbound.trans_lt ?_)).trans hut
  rw [mul_comm]
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp (EReal.coe_lt_coe_iff.mp hr)

private noncomputable def fractionalLinear (a b c d : ℤ) (x : ℝ) :=
  ((a : ℝ) * x + b) / ((c : ℝ) * x + d)

private lemma fractionalLinear_irrational {a b c d : ℤ} {x : ℝ} (hx : Irrational x)
    (hd : (c : ℝ) * x + d ≠ 0) (hdet : a * d - b * c = 1) :
    Irrational (fractionalLinear a b c d x) := by
  rintro ⟨q, hq⟩
  have hdet' : (a : ℝ) * d - b * c = 1 := by exact_mod_cast hdet
  have he := (eq_div_iff hd).mp hq
  have hcoef : (a : ℝ) - c * q ≠ 0 := by
    intro hz
    have hzero : (d : ℝ) * q - b = 0 := by linear_combination he + x * hz
    have : (1 : ℝ) = 0 := by linear_combination -hdet' + d * hz + c * hzero
    norm_num at this
  apply hx
  refine ⟨((d : ℚ) * q - b) / (a - c * q), ?_⟩
  push_cast
  exact (div_eq_iff hcoef).mpr (by linear_combination he)

private lemma transformed_score {n : ℕ} {a b c d : ℤ} (hdet : a * d - b * c = 1)
    {x : ℝ} (hx : Irrational x) (r : ℚ) (hxden : (c : ℝ) * x + d ≠ 0)
    (hrden : (c : ℝ) * r + d ≠ 0) (hm : (n : ℤ) ∣ c * r.num + d * r.den) :
    let q := Rat.divInt (a * r.num + b * r.den) (c * r.num + d * r.den)
    (q : ℝ) = fractionalLinear a b c d r ∧
    approximationScore n (fractionalLinear a b c d x) q =
      ((n : ℝ) * |(c : ℝ) * x + d| / |(c : ℝ) * r + d|) *
        approximationScore 1 x r := by
  dsimp only
  let u := a * r.num + b * r.den
  let v := c * r.num + d * r.den
  let q := Rat.divInt u v
  have hnume : (r.num : ℝ) = (r : ℝ) * r.den := by exact_mod_cast r.mul_den_eq_num.symm
  have hu : (u : ℝ) = ((a : ℝ) * r + b) * r.den := by
    dsimp [u]
    push_cast
    rw [hnume]
    ring
  have hv : (v : ℝ) = ((c : ℝ) * r + d) * r.den := by
    dsimp [v]
    push_cast
    rw [hnume]
    ring
  have hden : (r.den : ℝ) ≠ 0 := by positivity
  have hv₀ : v ≠ 0 := by exact_mod_cast hv.trans_ne (mul_ne_zero hrden hden)
  have hcop : Int.gcd u v = 1 := by
    have hn : d * u - b * v = r.num := by dsimp [u, v]; linear_combination r.num * hdet
    have hd : a * v - c * u = r.den := by dsimp [u, v]; linear_combination (r.den : ℤ) * hdet
    have h₁ := Int.gcd_dvd_left u v
    have h₂ := Int.gcd_dvd_right u v
    have hc := Int.dvd_coe_gcd
      (hn ▸ dvd_sub (dvd_mul_of_dvd_right h₁ d) (dvd_mul_of_dvd_right h₂ b))
      (hd ▸ dvd_sub (dvd_mul_of_dvd_right h₂ a) (dvd_mul_of_dvd_right h₁ c))
    have hrgcd : r.num.gcd (r.den : ℤ) = 1 := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, r.reduced.gcd_eq_one]
    change (Int.gcd u v : ℤ) ∣ (r.num.gcd (r.den : ℤ) : ℤ) at hc
    rw [hrgcd] at hc
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hc)
  have hq : (q : ℝ) = fractionalLinear a b c d r := by
    change ((Rat.divInt u v : ℚ) : ℝ) = _
    rw [Rat.cast_divInt, hu, hv, mul_div_mul_right _ _ hden]
    rfl
  refine ⟨hq, ?_⟩
  have hd : q.den = v.natAbs := by simp [q, Rat.den_divInt, hv₀, Int.gcd_comm v u, hcop]
  have hg : q.den.gcd n = n := Nat.gcd_eq_right (hd ▸ Int.natCast_dvd.mp hm)
  have hd' : (q.den : ℝ) = |(c : ℝ) * r + d| * r.den := by
    rw [hd, Nat.cast_natAbs, Int.cast_abs, hv, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg r.den : (0 : ℝ) ≤ r.den)]
  have hdet' : (a : ℝ) * d - b * c = 1 := by exact_mod_cast hdet
  have he : (q : ℝ) - fractionalLinear a b c d x =
      ((r : ℝ) - x) / (((c : ℝ) * r + d) * ((c : ℝ) * x + d)) := by
    rw [hq, fractionalLinear, fractionalLinear, div_sub_div _ _ hrden hxden]
    congr 1
    linear_combination ((r : ℝ) - x) * hdet'
  rw [approximationScore, approximationScore, hg, hd', he, abs_div, abs_mul, Nat.gcd_one_right]
  push_cast
  have hdiff : |(r : ℝ) - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (hx.ne_rat r).symm)
  field_simp [hden, hdiff, abs_ne_zero.mpr hrden, abs_ne_zero.mpr hxden]

private lemma scaled_classical_value {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ∈ nLagrangeSpectrum 1) : (n : ℝ) * α ∈ nLagrangeSpectrum n := by
  classical
  obtain ⟨x, hx, hvalue⟩ := (mem_nLagrangeSpectrum 1 α).mp hα
  let instRatFilterNeBot : NeBot (ratFilter x) := ratFilter_neBot hx
  let instNeZeroN : NeZero n := ⟨Nat.ne_of_gt hn⟩
  change limsup (fun q => (approximationScore 1 x q : EReal)) (ratFilter x) = α at hvalue
  obtain ⟨r, hr, hnear⟩ := exists_seq_tendsto_limsup (u := fun q =>
    (approximationScore 1 x q : EReal)) (f := ratFilter x)
  rw [hvalue] at hr
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let L := (U : Filter ℕ)
  have hUL : L ≤ atTop := Ultrafilter.of_le _
  let residues (k : ℕ) : ZMod n × ZMod n := ((r k).num, (r k).den)
  have hm : Set.univ ∈ U.map residues := Filter.univ_mem
  obtain ⟨z, -, hz⟩ := Ultrafilter.eq_pure_of_finite_mem Set.finite_univ hm
  have hres : ∀ᶠ k in L, residues k = z := by
    change {z} ∈ U.map residues
    rw [hz]
    simp
  obtain ⟨j, hj⟩ := hres.exists
  let r₀ := r j
  let a := -Int.gcdA r₀.num r₀.den
  let b := -Int.gcdB r₀.num r₀.den
  let c : ℤ := r₀.den
  let d := -r₀.num
  have hdet : a * d - b * c = 1 := by
    have hbez := Int.gcd_eq_gcd_ab r₀.num r₀.den
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, r₀.reduced.gcd_eq_one, Nat.cast_one] at hbez
    dsimp [a, b, c, d]
    linear_combination -hbez
  have hxden : (c : ℝ) * x + d ≠ 0 := by
    dsimp [c, d]
    push_cast
    have hr₀ : (r₀.num : ℝ) = (r₀ : ℝ) * r₀.den := by
      exact_mod_cast r₀.mul_den_eq_num.symm
    rw [hr₀, ← sub_eq_add_neg, mul_comm (r₀ : ℝ), ← mul_sub]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr (hx.ne_rat r₀))
  let y := fractionalLinear a b c d x
  have hy : Irrational y := fractionalLinear_irrational hx hxden hdet
  refine ⟨y, hy, le_antisymm ?_ ?_⟩
  · exact approximability_le_scaled hn
      ((lagrange_value_unimodular hx a b c d (by simp [hdet])).trans hvalue)
  have hrx : Tendsto (fun k => (r k : ℝ)) L (𝓝 x) :=
    (tendsto_comap.comp (hnear.mono_left hUL)).mono_right nhdsWithin_le_nhds
  have hden : Tendsto (fun k => (c : ℝ) * (r k : ℝ) + d) L (𝓝 ((c : ℝ) * x + d)) :=
    (tendsto_const_nhds.mul hrx).add tendsto_const_nhds
  have hmul : Tendsto (fun k => (n : ℝ) * |(c : ℝ) * x + d| / |(c : ℝ) * (r k : ℝ) + d|)
      L (𝓝 (n : ℝ)) := by
    have hconst : Tendsto (fun _ : ℕ => (n : ℝ) * |(c : ℝ) * x + d|) L
        (𝓝 ((n : ℝ) * |(c : ℝ) * x + d|)) := tendsto_const_nhds
    have h := hconst.div hden.abs (abs_ne_zero.mpr hxden)
    rwa [mul_div_cancel_right₀ _ (abs_ne_zero.mpr hxden)] at h
  let q (k : ℕ) := Rat.divInt (a * (r k).num + b * (r k).den) (c * (r k).num + d * (r k).den)
  have he : ∀ᶠ k in L, (q k : ℝ) = fractionalLinear a b c d (r k) ∧
      approximationScore n y (q k) =
        ((n : ℝ) * |(c : ℝ) * x + d| / |(c : ℝ) * (r k : ℝ) + d|) *
          approximationScore 1 x (r k) := by
    filter_upwards [hres, hden.eventually_ne hxden] with k hk hkden
    apply transformed_score hdet hx (r k) hxden hkden
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hsame := hk.trans hj.symm
    have hnum := congrArg Prod.fst hsame
    have hden' := congrArg Prod.snd hsame
    change ((r k).num : ZMod n) = (r₀.num : ZMod n) at hnum
    change ((r k).den : ZMod n) = (r₀.den : ZMod n) at hden'
    push_cast
    rw [hnum, hden']
    simp only [c, d, Int.cast_neg, Int.cast_natCast]
    ring
  have hqnear : Tendsto q L (ratFilter y) := by
    apply tendsto_comap_iff.mpr
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (((tendsto_const_nhds.mul hrx).add tendsto_const_nhds).div hden hxden).congr'
        (he.mono fun k hk => hk.1.symm)
    · exact .of_forall fun k => (hy.ne_rat (q k)).symm
  have hlim : Tendsto (fun k => (approximationScore n y (q k) : EReal))
      L (𝓝 ((n : ℝ) * α : ℝ)) := by
    apply EReal.tendsto_coe.mpr
    exact (hmul.mul (EReal.tendsto_coe.mp (hr.mono_left hUL))).congr'
      (he.mono fun k hk => hk.2.symm)
  apply le_of_not_gt
  intro hbad
  obtain ⟨t, ht, ht'⟩ := EReal.exists_between_coe_real hbad
  have hnear' := hqnear.eventually (eventually_lt_of_limsup_lt ht)
  exact ht'.not_ge (le_of_tendsto hlim (hnear'.mono fun k hk => hk.le))

/- The bounded continued fractions are obtained by repeatedly removing three gaps.
At each stage, each remaining interval is at least as wide as the removed gap. -/

private noncomputable def cfStep (a : ℕ) (x : ℝ) : ℝ := ((a : ℝ) + x)⁻¹
private noncomputable def lowerEnd : ℝ := (Real.sqrt 2 - 1) / 2
private noncomputable def upperEnd : ℝ := 4 * lowerEnd

private lemma endpoint_bounds :
    207 / 1000 ≤ lowerEnd ∧ lowerEnd ≤ 208 / 1000 ∧
    828 / 1000 ≤ upperEnd ∧ upperEnd ≤ 829 / 1000 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h₁ : (1414 / 1000 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have h₂ : Real.sqrt 2 ≤ (2829 / 2000 : ℝ) := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  unfold upperEnd lowerEnd
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

private lemma endpoint_relations : cfStep 1 lowerEnd = upperEnd ∧ cfStep 4 upperEnd = lowerEnd := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor <;> unfold cfStep upperEnd lowerEnd <;> push_cast
  · apply inv_eq_of_mul_eq_one_left
    nlinarith
  · apply inv_eq_of_mul_eq_one_left
    nlinarith

private lemma cfStep_bracket (a : ℕ) {x l r L R : ℝ} (hl : l ≤ x) (hr : x ≤ r)
    (hp : 0 < (a : ℝ) + l) (hL : L * (a + r) ≤ 1) (hR : 1 ≤ R * (a + l)) :
    L ≤ cfStep a x ∧ cfStep a x ≤ R := by
  have hx : 0 < (a : ℝ) + x := by linarith
  have hy : 0 < (a : ℝ) + r := by linarith
  unfold cfStep
  have h₁ : L ≤ ((a : ℝ) + r)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hy).mpr hL
  have h₂ : ((a : ℝ) + l)⁻¹ ≤ R := by
    rw [← one_div]
    exact (div_le_iff₀ hp).mpr hR
  exact ⟨h₁.trans (inv_anti₀ hx (by linarith)), (inv_anti₀ hp (by linarith)).trans h₂⟩

private noncomputable def innerLeft (i : ℕ) : ℝ := cfStep (i + 1) lowerEnd
private noncomputable def innerRight (i : ℕ) : ℝ := cfStep i upperEnd

private lemma split_bounds :
    452 / 1000 ≤ innerLeft 1 ∧ innerLeft 1 ≤ 454 / 1000 ∧
    311 / 1000 ≤ innerLeft 2 ∧ innerLeft 2 ≤ 313 / 1000 ∧
    237 / 1000 ≤ innerLeft 3 ∧ innerLeft 3 ≤ 239 / 1000 ∧
    546 / 1000 ≤ innerRight 1 ∧ innerRight 1 ≤ 548 / 1000 ∧
    353 / 1000 ≤ innerRight 2 ∧ innerRight 2 ≤ 354 / 1000 ∧
    261 / 1000 ≤ innerRight 3 ∧ innerRight 3 ≤ 262 / 1000 := by
  obtain ⟨hl, hl', hu, hu'⟩ := endpoint_bounds
  have ha₁ := cfStep_bracket 2 hl hl' (L := 452 / 1000) (R := 454 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have ha₂ := cfStep_bracket 3 hl hl' (L := 311 / 1000) (R := 313 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have ha₃ := cfStep_bracket 4 hl hl' (L := 237 / 1000) (R := 239 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have hb₁ := cfStep_bracket 1 hu hu' (L := 546 / 1000) (R := 548 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have hb₂ := cfStep_bracket 2 hu hu' (L := 353 / 1000) (R := 354 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have hb₃ := cfStep_bracket 3 hu hu' (L := 261 / 1000) (R := 262 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨ha₁.1, ha₁.2, ha₂.1, ha₂.2, ha₃.1, ha₃.2, hb₁.1, hb₁.2,
    hb₂.1, hb₂.2, hb₃.1, hb₃.2⟩

private noncomputable def nextLeftLo (i : ℕ) : ℝ :=
  if i = 3 then cfStep 4 (innerRight 1) else innerLeft (i + 1)

private noncomputable def nextLeftHi (i : ℕ) : ℝ :=
  if i = 3 then cfStep 4 (innerLeft 1) else innerRight (i + 1)

private lemma split_order {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) :
    0 < lowerEnd ∧ lowerEnd < innerLeft i ∧ innerLeft i < innerRight i ∧
      innerRight i < cfStep i lowerEnd ∧ cfStep i lowerEnd ≤ upperEnd ∧ upperEnd < 1 := by
  obtain ⟨hl, hl', hu, hu'⟩ := endpoint_bounds
  obtain ⟨ha₁, ha₁', ha₂, ha₂', ha₃, ha₃', hb₁, hb₁', hb₂, hb₂', hb₃, hb₃'⟩ := split_bounds
  interval_cases i
  · rw [endpoint_relations.1]
    exact ⟨by linarith, by linarith, by linarith, by linarith, le_rfl, by linarith⟩
  · change _ ∧ _ ∧ _ ∧ innerRight 2 < innerLeft 1 ∧ innerLeft 1 ≤ _ ∧ _
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · change _ ∧ _ ∧ _ ∧ innerRight 3 < innerLeft 2 ∧ innerLeft 2 ≤ _ ∧ _
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private noncomputable def normalizedWidth (t a b : ℝ) : ℝ :=
  (b - a) / ((1 + t * a) * (1 + t * b))

private lemma normalizedWidth_le {t C x y a b : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hC : 1 ≤ C) (hx : 0 ≤ x) (hy : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : a ≤ x + (C - 1)) (h₂ : b ≤ y + (C - 1)) (hw : (y - x) * C ^ 2 ≤ b - a) :
    normalizedWidth t x y ≤ normalizedWidth t a b := by
  have hfactor {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ u + (C - 1)) :
      1 + t * v ≤ C * (1 + t * u) := by
    nlinarith [mul_le_mul_of_nonneg_left hv ht, mul_nonneg (sub_nonneg.mpr ht₁)
      (sub_nonneg.mpr hC), mul_nonneg (mul_nonneg ht hu) (sub_nonneg.mpr hC)]
  have hy' := hx.trans hy
  unfold normalizedWidth
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    (y - x) * ((1 + t * a) * (1 + t * b)) ≤
        (y - x) * ((C * (1 + t * x)) * (C * (1 + t * y))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hfactor hx h₁) (hfactor hy' h₂) (by positivity) (by positivity))
        (sub_nonneg.mpr hy)
    _ = ((y - x) * C ^ 2) * ((1 + t * x) * (1 + t * y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)

private lemma gap_le_children {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) :
    normalizedWidth t (innerLeft i) (innerRight i) ≤
      normalizedWidth t lowerEnd (innerLeft i) ∧
    normalizedWidth t (innerLeft i) (innerRight i) ≤
      normalizedWidth t (innerRight i) (cfStep i lowerEnd) := by
  obtain ⟨hl, ha, hab, hb, hr, hu⟩ := split_order hi hi'
  obtain ⟨hl₁, hl₂, hu₁, hu₂⟩ := endpoint_bounds
  obtain ⟨ha₁, ha₁', ha₂, ha₂', ha₃, ha₃', hb₁, hb₁', hb₂, hb₂', hb₃, hb₃'⟩ := split_bounds
  have hmid := hl.trans ha
  refine ⟨normalizedWidth_le ht ht₁ (C := 1) le_rfl hmid.le hab.le hl.le hmid.le
    (by linarith) (by linarith) ?_,
    normalizedWidth_le ht ht₁ (C := 4 / 3) (by norm_num) hmid.le hab.le
      (hmid.trans hab).le (hmid.trans (hab.trans hb)).le ?_ ?_ ?_⟩
  all_goals
    interval_cases i <;>
      try rw [endpoint_relations.1]
    all_goals
      try change innerLeft 1 ≤ innerRight 2 + (4 / 3 - 1)
      try change innerLeft 2 ≤ innerRight 3 + (4 / 3 - 1)
      try change (innerRight 2 - innerLeft 2) * (4 / 3) ^ 2 ≤ innerLeft 1 - innerRight 2
      try change (innerRight 3 - innerLeft 3) * (4 / 3) ^ 2 ≤ innerLeft 2 - innerRight 3
      norm_num
      linarith only [hl₁, hl₂, hu₁, hu₂, ha₁, ha₁', ha₂, ha₂', ha₃, ha₃',
        hb₁, hb₁', hb₂, hb₂', hb₃, hb₃']

private lemma child_gaps_le {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) :
    normalizedWidth t (nextLeftLo i) (nextLeftHi i) ≤
      normalizedWidth t (innerLeft i) (innerRight i) ∧
    normalizedWidth t (cfStep i (innerRight 1)) (cfStep i (innerLeft 1)) ≤
      normalizedWidth t (innerLeft i) (innerRight i) := by
  obtain ⟨hl, ha, hab, hb, hr, hu⟩ := split_order hi hi'
  obtain ⟨ha₁, ha₁', ha₂, ha₂', ha₃, ha₃', hb₁, hb₁', hb₂, hb₂', hb₃, hb₃'⟩ := split_bounds
  have hmid := hl.trans ha
  have hs (j : ℕ) (hj : 0 < j) : cfStep j (innerRight 1) ≤ cfStep j (innerLeft 1) := by
    unfold cfStep
    apply inv_anti₀
    · have hj' : (0 : ℝ) < j := by exact_mod_cast hj
      linarith
    · linarith
  have h₁ := cfStep_bracket 1 hb₁ hb₁' (L := 645 / 1000) (R := 650 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have h₁' := cfStep_bracket 1 ha₁ ha₁' (L := 685 / 1000) (R := 690 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := cfStep_bracket 2 hb₁ hb₁' (L := 391 / 1000) (R := 394 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂' := cfStep_bracket 2 ha₁ ha₁' (L := 406 / 1000) (R := 409 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have h₃ := cfStep_bracket 3 hb₁ hb₁' (L := 281 / 1000) (R := 283 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have h₃' := cfStep_bracket 3 ha₁ ha₁' (L := 289 / 1000) (R := 291 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have h₄ := cfStep_bracket 4 hb₁ hb₁' (L := 219 / 1000) (R := 221 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have h₄' := cfStep_bracket 4 ha₁ ha₁' (L := 224 / 1000) (R := 226 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have hL : nextLeftLo i ≤ nextLeftHi i := by
    interval_cases i <;> norm_num [nextLeftLo, nextLeftHi]
    · linarith
    · linarith
    · exact hs 4 (by decide)
  refine ⟨normalizedWidth_le ht ht₁ (C := 6 / 5) (by norm_num) ?_ hL hmid.le
      (hmid.trans hab).le ?_ ?_ ?_,
    normalizedWidth_le ht ht₁ (C := 1) le_rfl ?_ (hs i hi) hmid.le
      (hmid.trans hab).le ?_ ?_ ?_⟩
  all_goals
    interval_cases i <;> norm_num [nextLeftLo, nextLeftHi] <;>
      linarith only [ha₁, ha₁', ha₂, ha₂', ha₃, ha₃', hb₁, hb₁', hb₂, hb₂', hb₃,
        hb₃', h₁.1, h₁'.1, h₁'.2, h₂.1, h₂'.1, h₂'.2, h₃.1, h₃'.1, h₃'.2, h₄.1, h₄'.1, h₄'.2]

private lemma cfStep_anti {a : ℕ} (ha : 0 < a) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    cfStep a y ≤ cfStep a x := by
  unfold cfStep
  exact inv_anti₀ (by positivity) (add_le_add le_rfl hxy)

private lemma cfStep_interval {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 4) {x : ℝ}
    (hx : x ∈ Set.Icc lowerEnd upperEnd) : cfStep a x ∈ Set.Icc lowerEnd upperEnd := by
  have hl : 0 < lowerEnd := (split_order (i := 1) le_rfl (by decide)).1
  have h₄ : (a : ℝ) ≤ 4 := by exact_mod_cast ha'
  have h₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha
  constructor
  · rw [← endpoint_relations.2]
    apply inv_anti₀ _ (add_le_add h₄ hx.2)
    have hx₀ := hl.le.trans hx.1
    positivity
  · rw [← endpoint_relations.1]
    simp only [cfStep, Nat.cast_one]
    exact inv_anti₀ (by positivity) (add_le_add h₁ hx.1)

private noncomputable def boundedLevel : ℕ → Set ℝ
  | 0 => Set.Icc lowerEnd upperEnd
  | m + 1 => ⋃ j : Fin 4, cfStep (j.val + 1) '' boundedLevel m

private lemma boundedLevel_zero (m : ℕ) : boundedLevel m ⊆ Set.Icc lowerEnd upperEnd := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    intro x hx
    obtain ⟨j, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    exact cfStep_interval (by omega) (by omega) (ih hy)

private lemma boundedLevel_nested : Antitone boundedLevel := by
  apply antitone_nat_of_succ_le
  intro m
  induction m with
  | zero => exact boundedLevel_zero 1
  | succ m ih => exact Set.iUnion_mono fun j => Set.image_mono ih

private lemma boundedLevel_compact (m : ℕ) : IsCompact (boundedLevel m) := by
  induction m with
  | zero => exact isCompact_Icc
  | succ m ih =>
    apply isCompact_iUnion
    intro j
    apply ih.image_of_continuousOn
    apply (continuousOn_const.add continuousOn_id).inv₀
    intro x hx
    have hlo := (boundedLevel_zero m hx).1
    have hl := (split_order (i := 1) le_rfl (by decide)).1
    have hx₀ := hl.le.trans hlo
    exact (show 0 < (↑(j.val + 1) : ℝ) + x by positivity).ne'

private structure IntervalChart where
  offset : ℝ
  scale : ℝ
  parameter : ℝ
  scale_ne : scale ≠ 0
  parameter_nonneg : 0 ≤ parameter
  parameter_le_one : parameter ≤ 1

private noncomputable def IntervalChart.value (p : IntervalChart) (x : ℝ) :=
  p.offset + p.scale * (x / (1 + p.parameter * x))

private noncomputable def IntervalChart.after (p : IntervalChart) (a : ℕ) (ha : 1 ≤ a) :
    IntervalChart where
  offset := p.offset + p.scale / (a + p.parameter)
  scale := -p.scale / (a + p.parameter) ^ 2
  parameter := (a + p.parameter)⁻¹
  scale_ne := div_ne_zero (neg_ne_zero.mpr p.scale_ne)
    (pow_ne_zero 2 (add_pos_of_pos_of_nonneg (by exact_mod_cast ha) p.parameter_nonneg).ne')
  parameter_nonneg := inv_nonneg.mpr (add_nonneg (Nat.cast_nonneg _) p.parameter_nonneg)
  parameter_le_one := inv_le_one_of_one_le₀ (by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith [p.parameter_nonneg])

private lemma IntervalChart.after_value (p : IntervalChart) (a : ℕ) (ha : 1 ≤ a) {x : ℝ}
    (hx : 0 ≤ x) : (p.after a ha).value x = p.value (cfStep a x) := by
  have hpar := p.parameter_nonneg
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  simp only [IntervalChart.after, IntervalChart.value, cfStep]
  field_simp; ring

private lemma IntervalChart.subtract (p : IntervalChart) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p.value y - p.value x = p.scale * normalizedWidth p.parameter x y := by
  have ht := p.parameter_nonneg
  unfold IntervalChart.value normalizedWidth
  field_simp; ring

private lemma IntervalChart.width (p : IntervalChart) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    |p.value y - p.value x| = |p.scale| * normalizedWidth p.parameter x y := by
  have ht := p.parameter_nonneg
  have hy' := hx.trans hy
  have hnorm : 0 ≤ normalizedWidth p.parameter x y :=
    div_nonneg (sub_nonneg.mpr hy) (by positivity)
  rw [p.subtract hx hy', abs_mul, abs_of_nonneg hnorm]

private lemma IntervalChart.order (p : IntervalChart) :
    MonotoneOn p.value (Set.Ici 0) ∨ AntitoneOn p.value (Set.Ici 0) := by
  have ht := p.parameter_nonneg
  have hw {x y : ℝ} (hx : x ∈ Set.Ici 0) (hxy : x ≤ y) :
      0 ≤ normalizedWidth p.parameter x y := by
    have hx' : 0 ≤ x := hx
    have hy' := hx'.trans hxy
    exact div_nonneg (sub_nonneg.mpr hxy) (by positivity)
  rcases le_total 0 p.scale with h | h
  · left
    intro x hx y hy hxy
    apply sub_nonneg.mp
    rw [p.subtract hx hy]
    exact mul_nonneg h (hw hx hxy)
  · right
    intro x hx y hy hxy
    apply sub_nonpos.mp
    rw [p.subtract hx hy]
    exact mul_nonpos_of_nonpos_of_nonneg h (hw hx hxy)

private structure HallPiece where
  chart : IntervalChart
  depth : ℕ
  digit : ℕ
  digit_pos : 1 ≤ digit
  digit_le : digit ≤ 3

private noncomputable def HallPiece.ends (p : HallPiece) : ℝ × ℝ :=
  (p.chart.value lowerEnd, p.chart.value (cfStep p.digit lowerEnd))

private noncomputable def HallPiece.width (p : HallPiece) : ℝ :=
  |p.ends.2 - p.ends.1|

private noncomputable def HallPiece.gap (p : HallPiece) : ℝ :=
  if p.depth = 0 then 0 else
    |p.chart.value (innerRight p.digit) - p.chart.value (innerLeft p.digit)|

private noncomputable def HallPiece.left (p : HallPiece) : HallPiece :=
  if h : p.digit = 3 then ⟨p.chart.after 4 (by decide), p.depth - 1, 1, le_rfl, by decide⟩
  else ⟨p.chart, p.depth, p.digit + 1, by omega, by have := p.digit_le; omega⟩

private noncomputable def HallPiece.right (p : HallPiece) : HallPiece :=
  ⟨p.chart.after p.digit p.digit_pos, p.depth - 1, 1, le_rfl, by decide⟩

private noncomputable def HallPiece.points (p : HallPiece) : Set ℝ :=
  p.chart.value '' (if p.depth = 0 then Set.Icc lowerEnd (cfStep p.digit lowerEnd) else
    ⋃ j : Fin 4, ⋃ (_ : p.digit ≤ j.val + 1), cfStep (j.val + 1) '' boundedLevel (p.depth - 1))

private def HallPiece.cost (p : HallPiece) : ℕ :=
  if p.depth = 0 then 0 else 3 * p.depth + (3 - p.digit)

private lemma HallPiece.cost_decreases (p : HallPiece) (hp : p.depth ≠ 0) :
    p.left.cost < p.cost ∧ p.right.cost < p.cost := by
  have h₁ := p.digit_pos
  have h₃ := p.digit_le
  unfold HallPiece.cost HallPiece.left HallPiece.right
  split <;> split <;> simp_all <;> omega

private lemma HallPiece.right_subset (p : HallPiece) (hp : p.depth ≠ 0) :
    p.right.points ⊆ p.points := by
  rintro x ⟨y, hy, rfl⟩
  have he : p.right.digit = 1 := rfl
  have hy' : y ∈ boundedLevel (p.depth - 1) := by
    change y ∈ (if p.depth - 1 = 0 then Set.Icc lowerEnd (cfStep 1 lowerEnd) else
      ⋃ j : Fin 4, ⋃ (_ : 1 ≤ j.val + 1), cfStep (j.val + 1) ''
        boundedLevel (p.depth - 1 - 1)) at hy
    split at hy
    · rename_i h
      simpa [h, boundedLevel, endpoint_relations.1] using hy
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
      obtain ⟨_, hj⟩ := Set.mem_iUnion.mp hj
      rw [show p.depth - 1 = (p.depth - 1 - 1) + 1 by omega, boundedLevel]
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
  have hy₀ : 0 ≤ y := le_trans (split_order (i := 1) le_rfl (by decide)).1.le
    (boundedLevel_zero _ hy').1
  refine ⟨cfStep p.digit y, ?_, (p.chart.after_value p.digit p.digit_pos hy₀).symm⟩
  simp only [ite_eq_right hp]
  let j : Fin 4 := ⟨p.digit - 1, by have := p.digit_le; omega⟩
  have hj : j.val + 1 = p.digit := Nat.sub_add_cancel p.digit_pos
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨by omega, ⟨y, hy', by rw [hj]⟩⟩⟩

private lemma HallPiece.left_subset (p : HallPiece) (hp : p.depth ≠ 0) :
    p.left.points ⊆ p.points := by
  by_cases hi : p.digit = 3
  · rintro x ⟨y, hy, rfl⟩
    have hy' : y ∈ boundedLevel (p.depth - 1) := by
      simp only [HallPiece.left, dite_eq_left hi] at hy
      change y ∈ (if p.depth - 1 = 0 then Set.Icc lowerEnd (cfStep 1 lowerEnd) else
        ⋃ j : Fin 4, ⋃ (_ : 1 ≤ j.val + 1), cfStep (j.val + 1) ''
          boundedLevel (p.depth - 1 - 1)) at hy
      split at hy
      · rename_i h
        simpa [h, boundedLevel, endpoint_relations.1] using hy
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
        obtain ⟨_, hj⟩ := Set.mem_iUnion.mp hj
        rw [show p.depth - 1 = (p.depth - 1 - 1) + 1 by omega, boundedLevel]
        exact Set.mem_iUnion.mpr ⟨j, hj⟩
    have hy₀ : 0 ≤ y := le_trans (split_order (i := 1) le_rfl (by decide)).1.le
      (boundedLevel_zero _ hy').1
    refine ⟨cfStep 4 y, ?_, ?_⟩
    · simp only [ite_eq_right hp]
      exact Set.mem_iUnion.mpr ⟨(3 : Fin 4), Set.mem_iUnion.mpr ⟨by simp [hi], y, hy', rfl⟩⟩
    · simpa only [HallPiece.left, dite_eq_left hi] using
        (p.chart.after_value 4 (by decide) hy₀).symm
  · simp only [HallPiece.left, dite_eq_right hi, HallPiece.points, ite_eq_right hp]
    apply Set.image_mono
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨h, hj⟩ := Set.mem_iUnion.mp hj
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨by omega, hj⟩⟩

private noncomputable def HallPiece.lo (p : HallPiece) := min p.ends.1 p.ends.2
private noncomputable def HallPiece.hi (p : HallPiece) := max p.ends.1 p.ends.2

private lemma HallPiece.width_eq (p : HallPiece) : p.width = p.hi - p.lo := by
  unfold HallPiece.width HallPiece.hi HallPiece.lo
  rcases le_total p.ends.1 p.ends.2 with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]

private lemma HallPiece.split (p : HallPiece) :
    let u := p.chart.value (innerLeft p.digit)
    let v := p.chart.value (innerRight p.digit)
    p.left.lo = min p.ends.1 u ∧ p.left.hi = max p.ends.1 u ∧
      p.right.lo = min v p.ends.2 ∧ p.right.hi = max v p.ends.2 := by
  dsimp only
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := split_order p.digit_pos p.digit_le
  have hu : 0 ≤ upperEnd := h₀.le.trans ((h₁.trans (h₂.trans h₃)).le.trans h₄)
  have hl : p.left.ends = (p.chart.value lowerEnd, p.chart.value (innerLeft p.digit)) ∨
      p.left.ends = (p.chart.value (innerLeft p.digit), p.chart.value lowerEnd) := by
    by_cases h : p.digit = 3
    · right
      rw [HallPiece.left, dite_eq_left h]
      simp [HallPiece.ends, p.chart.after_value _ _ h₀.le, endpoint_relations.1,
        p.chart.after_value _ _ hu, endpoint_relations.2, h, innerLeft]
    · left
      simp [HallPiece.left, h, HallPiece.ends, innerLeft]
  have hr : p.right.ends = (p.ends.2, p.chart.value (innerRight p.digit)) := by
    simp [HallPiece.right, HallPiece.ends, p.chart.after_value _ _ h₀.le,
      endpoint_relations.1, p.chart.after_value _ _ hu, innerRight]
  unfold HallPiece.lo HallPiece.hi
  rcases hl with hl | hl <;> rw [hl, hr] <;>
    simp [HallPiece.ends, min_comm, max_comm]

private lemma HallPiece.gap_nonneg (p : HallPiece) : 0 ≤ p.gap := by
  unfold HallPiece.gap
  split <;> positivity

private lemma HallPiece.gap_pos (p : HallPiece) (hp : p.depth ≠ 0) : 0 < p.gap := by
  obtain ⟨hl, ha, hab, _, _, _⟩ := split_order p.digit_pos p.digit_le
  have ht := p.chart.parameter_nonneg
  have hsc := abs_pos.mpr p.chart.scale_ne
  have ha₀ := (hl.trans ha).le
  have hb₀ := ha₀.trans hab.le
  rw [HallPiece.gap, ite_eq_right hp, p.chart.width ha₀ hab.le]
  exact mul_pos hsc (div_pos (sub_pos.mpr hab) (by positivity))

private lemma HallPiece.bridge (p : HallPiece) (hp : p.depth ≠ 0) :
    p.gap ≤ p.left.width ∧ p.gap ≤ p.right.width := by
  obtain ⟨hl, ha, hab, hb, _, _⟩ := split_order p.digit_pos p.digit_le
  have ht := p.chart.parameter_nonneg
  obtain ⟨hL, hR⟩ := gap_le_children ht p.chart.parameter_le_one p.digit_pos p.digit_le
  obtain ⟨hll, hlr, hrl, hrr⟩ := p.split
  have hwidth (x y : ℝ) : max x y - min x y = |y - x| := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  rw [HallPiece.gap, ite_eq_right hp, p.left.width_eq, p.right.width_eq, hll, hlr, hrl, hrr,
    hwidth, hwidth]
  simp only [HallPiece.ends]
  rw [p.chart.width (hl.trans ha).le hab.le, p.chart.width hl.le ha.le,
    p.chart.width (hl.trans (ha.trans hab)).le hb.le]
  exact ⟨mul_le_mul_of_nonneg_left hL (abs_nonneg _), mul_le_mul_of_nonneg_left hR (abs_nonneg _)⟩

private lemma HallPiece.gaps (p : HallPiece) (hp : p.depth ≠ 0) :
    p.left.gap ≤ p.gap ∧ p.right.gap ≤ p.gap := by
  obtain ⟨hl, ha, hab, _, _, _⟩ := split_order p.digit_pos p.digit_le
  obtain ⟨hl₁, ha₁, hab₁, _, _, _⟩ := split_order (i := 1) le_rfl (by decide)
  have ha₀ := (hl₁.trans ha₁).le
  have hb₀ := (hl₁.trans (ha₁.trans hab₁)).le
  have hpos (j : ℕ) (hj : 1 ≤ j) : 0 ≤ cfStep j (innerRight 1) :=
    inv_nonneg.mpr (add_nonneg (Nat.cast_nonneg _) hb₀)
  have hant (j : ℕ) (hj : 1 ≤ j) :
      cfStep j (innerRight 1) ≤ cfStep j (innerLeft 1) :=
    cfStep_anti hj ha₀ hab₁.le
  obtain ⟨hL, hR⟩ := child_gaps_le p.chart.parameter_nonneg p.chart.parameter_le_one
    p.digit_pos p.digit_le
  have hmain := p.chart.width (hl.trans ha).le hab.le
  constructor
  · by_cases hd : p.left.depth = 0
    · simp only [HallPiece.gap, ite_eq_left hd]
      exact p.gap_nonneg
    rw [HallPiece.gap, ite_eq_right hd, HallPiece.gap, ite_eq_right hp, hmain]
    by_cases hi : p.digit = 3
    · simp only [HallPiece.left, dite_eq_left hi, p.chart.after_value _ _ ha₀,
        p.chart.after_value _ _ hb₀]
      rw [abs_sub_comm, p.chart.width (hpos 4 (by decide)) (hant 4 (by decide))]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa [nextLeftLo, nextLeftHi, hi] using hL
    · have h₃ : p.digit + 1 ≤ 3 := by have := p.digit_le; omega
      obtain ⟨h₀', h₁', h₂', _, _, _⟩ := split_order (i := p.digit + 1) (by omega) h₃
      simp only [HallPiece.left, dite_eq_right hi, p.chart.width (h₀'.trans h₁').le h₂'.le]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa [nextLeftLo, nextLeftHi, hi] using hL
  · by_cases hd : p.right.depth = 0
    · simp only [HallPiece.gap, ite_eq_left hd]
      exact p.gap_nonneg
    rw [HallPiece.gap, ite_eq_right hd, HallPiece.gap, ite_eq_right hp, hmain]
    simp only [HallPiece.right, p.chart.after_value _ _ ha₀, p.chart.after_value _ _ hb₀]
    rw [abs_sub_comm, p.chart.width (hpos p.digit p.digit_pos) (hant p.digit p.digit_pos)]
    exact mul_le_mul_of_nonneg_left hR (abs_nonneg _)

private def HallPiece.sumBounds (p q : HallPiece) (x : ℝ) : Prop :=
  p.lo + q.lo ≤ x ∧ x ≤ p.hi + q.hi

private lemma HallPiece.sumBounds_comm (p q : HallPiece) (x : ℝ) :
    p.sumBounds q x ↔ q.sumBounds p x := by
  simp [HallPiece.sumBounds, add_comm]

private lemma HallPiece.split_sum (p q : HallPiece) {x : ℝ}
    (hp : p.depth ≠ 0) (hg : p.gap ≤ q.width) (hx : p.sumBounds q x) :
    p.left.sumBounds q x ∨ p.right.sumBounds q x := by
  obtain ⟨h₀, h₁, h₂, h₃, _, _⟩ := split_order p.digit_pos p.digit_le
  obtain ⟨hll, hlr, hrl, hrr⟩ := p.split
  rw [HallPiece.gap, ite_eq_right hp, q.width_eq] at hg
  have hsplit {A B C D : ℝ} (hAB : A ≤ B) (hBC : B ≤ C) (hCD : C ≤ D)
      (hgap : C - B ≤ q.hi - q.lo) (hlo : A + q.lo ≤ x) (hhi : x ≤ D + q.hi) :
      (A + q.lo ≤ x ∧ x ≤ B + q.hi) ∨ (C + q.lo ≤ x ∧ x ≤ D + q.hi) := by
    by_cases h : x ≤ B + q.hi
    · exact Or.inl ⟨hlo, h⟩
    · exact Or.inr ⟨by linarith, hhi⟩
  have hL : lowerEnd ∈ Set.Ici (0 : ℝ) := h₀.le
  have hA : innerLeft p.digit ∈ Set.Ici (0 : ℝ) := h₀.le.trans h₁.le
  have hB : innerRight p.digit ∈ Set.Ici (0 : ℝ) := h₀.le.trans (h₁.le.trans h₂.le)
  have hR : cfStep p.digit lowerEnd ∈ Set.Ici (0 : ℝ) :=
    h₀.le.trans (h₁.le.trans (h₂.le.trans h₃.le))
  rcases p.chart.order with h | h
  · have he₁ := h hL hA h₁.le
    have he₂ := h hA hB h₂.le
    have he₃ := h hB hR h₃.le
    rw [abs_of_nonneg (sub_nonneg.mpr he₂)] at hg
    simpa [HallPiece.sumBounds, hll, hlr, hrl, hrr, HallPiece.ends,
      min_eq_left he₁, max_eq_right he₁, min_eq_left he₃, max_eq_right he₃] using
      hsplit he₁ he₂ he₃ hg
        (by simpa [HallPiece.lo, HallPiece.ends, min_eq_left (he₁.trans (he₂.trans he₃))]
          using hx.1)
        (by simpa [HallPiece.hi, HallPiece.ends, max_eq_right (he₁.trans (he₂.trans he₃))]
          using hx.2)
  · have he₁ := h hL hA h₁.le
    have he₂ := h hA hB h₂.le
    have he₃ := h hB hR h₃.le
    rw [abs_of_nonpos (sub_nonpos.mpr he₂), neg_sub] at hg
    rw [or_comm]
    simpa [HallPiece.sumBounds, hll, hlr, hrl, hrr, HallPiece.ends,
      min_eq_right he₁, max_eq_left he₁, min_eq_right he₃, max_eq_left he₃] using
      hsplit he₃ he₂ he₁ hg
        (by simpa [HallPiece.lo, HallPiece.ends, min_eq_right (he₃.trans (he₂.trans he₁))]
          using hx.1)
        (by simpa [HallPiece.hi, HallPiece.ends, max_eq_left (he₃.trans (he₂.trans he₁))]
          using hx.2)

private lemma HallPiece.depth_zero (p : HallPiece) (hp : p.depth = 0) {x : ℝ}
    (hlo : p.lo ≤ x) (hhi : x ≤ p.hi) : x ∈ p.points := by
  obtain ⟨hl, ha, hab, hb, _, _⟩ := split_order p.digit_pos p.digit_le
  have hr := ha.le.trans (hab.le.trans hb.le)
  have hcont : ContinuousOn p.chart.value (Set.Icc lowerEnd (cfStep p.digit lowerEnd)) := by
    apply ContinuousOn.const_add
    apply ContinuousOn.const_mul
    apply continuousOn_id.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    intro y hy
    have hnonneg := hl.le.trans hy.1
    have ht := p.chart.parameter_nonneg
    change 1 + p.chart.parameter * y ≠ 0
    positivity
  have hconn : Set.OrdConnected (p.chart.value '' Set.Icc lowerEnd (cfStep p.digit lowerEnd)) :=
    (isPreconnected_Icc.image _ hcont).ordConnected
  have h₁ : p.ends.1 ∈ p.chart.value '' Set.Icc lowerEnd (cfStep p.digit lowerEnd) :=
    ⟨lowerEnd, ⟨le_rfl, hr⟩, rfl⟩
  have h₂ : p.ends.2 ∈ p.chart.value '' Set.Icc lowerEnd (cfStep p.digit lowerEnd) :=
    ⟨_, ⟨hr, le_rfl⟩, rfl⟩
  have hbounds := hconn.uIcc_subset h₁ h₂
  exact (by simpa [HallPiece.points, hp] using hbounds ⟨hlo, hhi⟩)

private lemma HallPiece.select (p q : HallPiece) {x : ℝ} (hx : p.sumBounds q x)
    (hp : p.gap ≤ q.width) (hq : q.gap ≤ p.width) :
    ∃ a ∈ p.points, ∃ b ∈ q.points, a + b = x := by
  by_cases hp₀ : p.depth = 0
  · by_cases hq₀ : q.depth = 0
    · let a := max p.lo (x - q.hi)
      have hqa : q.lo ≤ q.hi := min_le_max
      have ha : a ≤ p.hi := max_le min_le_max (by linarith [hx.2])
      have hb : a ≤ x - q.lo := max_le (by linarith [hx.1]) (by linarith)
      exact ⟨a, p.depth_zero hp₀ (le_max_left _ _) ha, x - a,
        q.depth_zero hq₀ (by linarith) (by linarith [le_max_right p.lo (x - q.hi)]),
        by ring⟩
    · have hs : p.gap ≤ q.gap := by simpa [HallPiece.gap, hp₀] using q.gap_nonneg
      rcases q.split_sum p hq₀ hq ((p.sumBounds_comm q x).mp hx) with h | h
      · have h₁ := (q.gaps hq₀).1.trans hq
        have h₂ := hs.trans (q.bridge hq₀).1
        obtain ⟨a, ha, b, hb, he⟩ := p.select q.left ((q.left.sumBounds_comm p x).mp h) h₂ h₁
        exact ⟨a, ha, b, q.left_subset hq₀ hb, he⟩
      · have h₁ := (q.gaps hq₀).2.trans hq
        have h₂ := hs.trans (q.bridge hq₀).2
        obtain ⟨a, ha, b, hb, he⟩ := p.select q.right ((q.right.sumBounds_comm p x).mp h) h₂ h₁
        exact ⟨a, ha, b, q.right_subset hq₀ hb, he⟩
  · rcases le_total q.gap p.gap with hs | hs
    · rcases p.split_sum q hp₀ hp hx with h | h
      · obtain ⟨a, ha, b, hb, he⟩ := p.left.select q h ((p.gaps hp₀).1.trans hp)
          (hs.trans (p.bridge hp₀).1)
        exact ⟨a, p.left_subset hp₀ ha, b, hb, he⟩
      · obtain ⟨a, ha, b, hb, he⟩ := p.right.select q h ((p.gaps hp₀).2.trans hp)
          (hs.trans (p.bridge hp₀).2)
        exact ⟨a, p.right_subset hp₀ ha, b, hb, he⟩
    · have hq₀ : q.depth ≠ 0 := by
        intro h
        have hz : q.gap = 0 := by simp [HallPiece.gap, h]
        exact (p.gap_pos hp₀).not_ge (hs.trans_eq hz)
      rcases q.split_sum p hq₀ hq ((p.sumBounds_comm q x).mp hx) with h | h
      · obtain ⟨b, hb, a, ha, he⟩ := q.left.select p h ((q.gaps hq₀).1.trans hq)
          (hs.trans (q.bridge hq₀).1)
        exact ⟨a, ha, b, q.left_subset hq₀ hb, by linarith⟩
      · obtain ⟨b, hb, a, ha, he⟩ := q.right.select p h ((q.gaps hq₀).2.trans hq)
          (hs.trans (q.bridge hq₀).2)
        exact ⟨a, ha, b, q.right_subset hq₀ hb, by linarith⟩
termination_by p.cost + q.cost
decreasing_by
  all_goals first
    | have := (HallPiece.cost_decreases p hp₀).1; omega
    | have := (HallPiece.cost_decreases p hp₀).2; omega
    | have := (HallPiece.cost_decreases q hq₀).1; omega
    | have := (HallPiece.cost_decreases q hq₀).2; omega

private noncomputable def initialPiece (m : ℕ) : HallPiece :=
  ⟨⟨0, 1, 0, one_ne_zero, le_rfl, zero_le_one⟩, m, 1, le_rfl, by decide⟩

private lemma initialPiece_points (m : ℕ) : (initialPiece m).points = boundedLevel m := by
  have hchart : (initialPiece m).chart.value = id := by
    funext y
    simp [initialPiece, IntervalChart.value]
  rw [HallPiece.points, hchart, Set.image_id]
  simp only [initialPiece]
  cases m
  · simp [boundedLevel, endpoint_relations.1]
  · simp [boundedLevel]

private lemma boundedLevel_pair (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (2 * lowerEnd) (2 * upperEnd)) :
    ∃ a ∈ boundedLevel m, ∃ b ∈ boundedLevel m, a + b = x := by
  have hlo : lowerEnd ≤ upperEnd := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := endpoint_bounds
    linarith
  have hpoints : (initialPiece m).ends = (lowerEnd, upperEnd) := by
    simp [initialPiece, HallPiece.ends, IntervalChart.value, endpoint_relations.1]
  have hb : (initialPiece m).sumBounds (initialPiece m) x := by
    simpa [HallPiece.sumBounds, HallPiece.lo, HallPiece.hi, hpoints, min_eq_left hlo,
      max_eq_right hlo, two_mul] using hx
  have hg : (initialPiece m).gap ≤ (initialPiece m).width := by
    by_cases hm : m = 0
    · simp [HallPiece.gap, initialPiece, hm, HallPiece.width]
    · obtain ⟨h₀, h₁, h₂, h₃, _, _⟩ := split_order (i := 1) le_rfl (by decide)
      rw [HallPiece.width, hpoints]
      simp [HallPiece.gap, initialPiece, hm, IntervalChart.value,
        abs_of_nonneg (sub_nonneg.mpr h₂.le), abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith [endpoint_relations.1]
  simpa only [initialPiece_points] using (initialPiece m).select (initialPiece m) hb hg hg

private lemma bounded_fraction_pair {x : ℝ} (hx : x ∈ Set.Icc (2 * lowerEnd) (2 * upperEnd)) :
    ∃ a b : ℝ, (∀ m, a ∈ boundedLevel m) ∧ (∀ m, b ∈ boundedLevel m) ∧ a + b = x := by
  let J (m : ℕ) := (boundedLevel m ×ˢ boundedLevel m) ∩ {z : ℝ × ℝ | z.1 + z.2 = x}
  have hclosed : IsClosed {z : ℝ × ℝ | z.1 + z.2 = x} :=
    isClosed_eq (continuous_fst.add continuous_snd) continuous_const
  have hc (m : ℕ) : IsCompact (J m) :=
    ((boundedLevel_compact m).prod (boundedLevel_compact m)).inter_right hclosed
  have hn (m : ℕ) : (J m).Nonempty := by
    obtain ⟨a, ha, b, hb, he⟩ := boundedLevel_pair m hx
    exact ⟨(a, b), ⟨ha, hb⟩, he⟩
  obtain ⟨⟨a, b⟩, h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed J
    (fun i => Set.inter_subset_inter
      (Set.prod_mono (boundedLevel_nested (Nat.le_succ i))
        (boundedLevel_nested (Nat.le_succ i))) le_rfl)
    hn (hc 0) (fun m => (hc m).isClosed)
  have hm := Set.mem_iInter.mp h
  exact ⟨a, b, fun m => (hm m).1.1, fun m => (hm m).1.2, (hm 0).2⟩

private noncomputable def cfValue (w : List ℕ) (t : ℝ) : ℝ := w.foldr cfStep t

private lemma cfValue_append (w v : List ℕ) (t : ℝ) :
    cfValue (w ++ v) t = cfValue w (cfValue v t) := by
  simp [cfValue, List.foldr_append]

private lemma cfStep_unit {a : ℕ} (ha : 0 < a) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    cfStep a t ∈ Set.Icc 0 1 := by
  have h : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ht' := ht.1
  exact ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith)⟩

private lemma cfValue_unit {w : List ℕ} (hw : ∀ d ∈ w, 0 < d) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) : cfValue w t ∈ Set.Icc 0 1 := by
  induction w with
  | nil => exact ht
  | cons d w ih =>
    exact cfStep_unit (hw d List.mem_cons_self)
      (ih fun j hj => hw j (List.mem_cons_of_mem _ hj))

private lemma cfValue_continuous {w : List ℕ} (hw : ∀ d ∈ w, 0 < d) :
    ContinuousOn (cfValue w) (Set.Icc 0 1) := by
  induction w with
  | nil => exact continuousOn_id
  | cons d w ih =>
    have hw' : ∀ j ∈ w, 0 < j := fun j hj => hw j (List.mem_cons_of_mem _ hj)
    have hd : (0 : ℝ) < d := by exact_mod_cast hw d List.mem_cons_self
    change ContinuousOn (fun t => ((d : ℝ) + cfValue w t)⁻¹) (Set.Icc 0 1)
    apply (continuousOn_const.add (ih hw')).inv₀
    intro t ht
    exact (add_pos_of_pos_of_nonneg hd (cfValue_unit hw' ht).1).ne'

private lemma cfValue_interval {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d ∧ d ≤ 4) {t : ℝ}
    (ht : t ∈ Set.Icc lowerEnd upperEnd) : cfValue w t ∈ Set.Icc lowerEnd upperEnd := by
  induction w with
  | nil => exact ht
  | cons d w ih =>
    exact cfStep_interval (hw d List.mem_cons_self).1 (hw d List.mem_cons_self).2
      (ih fun j hj => hw j (List.mem_cons_of_mem _ hj))

private lemma cfValue_error {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d ∧ d ≤ 4) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc lowerEnd upperEnd) :
    |cfValue w s - cfValue w t| ≤ (5 / 6 : ℝ) ^ w.length := by
  induction w with
  | nil =>
    obtain ⟨hl, hl', hu, hu'⟩ := endpoint_bounds
    simp only [cfValue, List.foldr_nil, List.length_nil, pow_zero]
    exact abs_le.mpr ⟨by linarith [ht.2, hs.1], by linarith [ht.1, hs.2]⟩
  | cons d w ih =>
    have hw' : ∀ j ∈ w, 1 ≤ j ∧ j ≤ 4 := fun j hj => hw j (List.mem_cons_of_mem _ hj)
    let x := cfValue w s
    let y := cfValue w t
    have hx := (cfValue_unit (fun j hj => (hw' j hj).1) hs).1
    have hy := (cfValue_interval hw' ht).1
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast (hw d List.mem_cons_self).1
    have h₁ : (0 : ℝ) < d + x := by linarith
    have h₂ : (0 : ℝ) < d + y := by linarith [endpoint_bounds.1]
    have hden : (6 / 5 : ℝ) ≤ (d + x) * (d + y) :=
      (by norm_num : (6 / 5 : ℝ) = 1 * (6 / 5)) ▸
        mul_le_mul (by linarith) (by linarith [endpoint_bounds.1]) (by norm_num) h₁.le
    change |cfStep d x - cfStep d y| ≤ (5 / 6 : ℝ) ^ (w.length + 1)
    unfold cfStep
    rw [← one_div, ← one_div, div_sub_div _ _ h₁.ne' h₂.ne', abs_div,
      abs_of_pos (mul_pos h₁ h₂), pow_succ]
    simp only [one_mul, mul_one, add_sub_add_left_eq_sub, abs_sub_comm y x]
    calc
      _ ≤ |x - y| / (6 / 5 : ℝ) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden
      _ ≤ _ := by
        have hb := ih hw'
        change |x - y| ≤ _ at hb
        linarith

private lemma boundedLevel_word (m : ℕ) {x : ℝ} (hx : x ∈ boundedLevel m) :
    ∃ w : List ℕ, w.length = m ∧ (∀ d ∈ w, 1 ≤ d ∧ d ≤ 4) ∧
      ∃ t ∈ Set.Icc lowerEnd upperEnd, x = cfValue w t := by
  induction m generalizing x with
  | zero => exact ⟨[], rfl, by simp, x, hx, rfl⟩
  | succ m ih =>
    obtain ⟨j, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨w, hlen, hw, t, ht, rfl⟩ := ih hy
    refine ⟨(j.val + 1) :: w, by simp [hlen], ?_, t, ht, rfl⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · omega
    · exact hw d hd

private noncomputable def gaussStep (x : ℝ) : ℝ := Int.fract x⁻¹

private lemma cfStep_open {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    cfStep d t ∈ Set.Ioo 0 1 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨inv_pos.mpr (by linarith [ht.1]), inv_lt_one_of_one_lt₀ (by linarith [ht.1])⟩

private lemma cfValue_open {w : List ℕ} (hw : ∀ d ∈ w, 0 < d) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) : cfValue w t ∈ Set.Ioo 0 1 := by
  induction w with
  | nil => exact ht
  | cons d w ih =>
    exact cfStep_open (hw d List.mem_cons_self)
      (ih fun j hj => hw j (List.mem_cons_of_mem _ hj))

private lemma cfStep_floor {d : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ⌊(cfStep d t)⁻¹⌋ = (d : ℤ) := by
  rw [cfStep, inv_inv, Int.floor_eq_iff]
  push_cast
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma gaussStep_cfStep (d : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    gaussStep (cfStep d t) = t := by
  rw [gaussStep, Int.fract, cfStep_floor ht, cfStep, inv_inv, Int.cast_natCast, add_sub_cancel_left]

private lemma cfValue_fixed {w : List ℕ} (hw : ∀ d ∈ w, 0 < d) (hne : w ≠ []) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, cfValue w x = x := by
  have hcont := (cfValue_continuous hw).sub continuousOn_id
  have hmem : (0 : ℝ) ∈ Set.Icc (cfValue w 1 - 1) (cfValue w 0 - 0) := by
    constructor
    · change cfValue w 1 - 1 ≤ 0
      linarith [(cfValue_unit hw (t := 1) (by simp)).2]
    · change 0 ≤ cfValue w 0 - 0
      linarith [(cfValue_unit hw (t := 0) (by simp)).1]
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont hmem
  have he' : cfValue w x = x := sub_eq_zero.mp he
  have hpos {v : List ℕ} (hv : ∀ d ∈ v, 0 < d) (hvn : v ≠ []) : 0 < cfValue v x := by
    cases v with
    | nil => contradiction
    | cons d v =>
      have hd : (0 : ℝ) < d := by exact_mod_cast hv d List.mem_cons_self
      exact inv_pos.mpr (add_pos_of_pos_of_nonneg hd
        (cfValue_unit (fun j hj => hv j (List.mem_cons_of_mem _ hj)) hx).1)
  have hx₀ := he' ▸ hpos hw hne
  refine ⟨x, ⟨hx₀, ?_⟩, he'⟩
  cases w with
  | nil => contradiction
  | cons d v =>
    have hv : ∀ j ∈ v, 0 < j := fun j hj => hw j (List.mem_cons_of_mem _ hj)
    have hval : 0 < cfValue v x := by
      by_cases h : v = []
      · simpa [h, cfValue] using hx₀
      · exact hpos hv h
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast hw d List.mem_cons_self
    rw [← he']
    change ((d : ℝ) + cfValue v x)⁻¹ < 1
    exact inv_lt_one_of_one_lt₀ (by linarith)

private lemma cfValue_iterate {w : List ℕ} (hw : ∀ d ∈ w, 0 < d) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) (k : ℕ) (hk : k ≤ w.length) :
    gaussStep^[k] (cfValue w t) = cfValue (w.drop k) t := by
  induction w generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    rfl
  | cons d w ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hw' : ∀ j ∈ w, 0 < j := fun j hj => hw j (List.mem_cons_of_mem _ hj)
      rw [Function.iterate_succ_apply]
      change gaussStep^[k] (gaussStep (cfStep d (cfValue w t))) = cfValue (w.drop k) t
      rw [gaussStep_cfStep d (cfValue_open hw' ht)]
      exact ih hw' k (by simpa using hk)

private lemma cfValue_digit {w : List ℕ} (hw : ∀ d ∈ w, 0 < d) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) (k : ℕ) (hk : k < w.length) :
    ⌊(gaussStep^[k] (cfValue w t))⁻¹⌋ = (w[k] : ℤ) := by
  rw [cfValue_iterate hw ht k hk.le, ← List.getElem_cons_drop hk]
  exact cfStep_floor (cfValue_open (fun j hj => hw j (List.mem_of_mem_drop hj)) ht)

private lemma iterate_period_reduce {α : Type*} (f : α → α) (x : α) {p : ℕ}
    (hp : f^[p] x = x) (k : ℕ) : f^[k] x = f^[k % p] x := by
  have hmul (j : ℕ) : f^[p * j] x = x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, Function.iterate_add_apply, hp, ih]
  conv_lhs => rw [← Nat.mod_add_div k p, Function.iterate_add_apply, hmul]

private noncomputable def backwards (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => cfStep (a k) (backwards a k)

private lemma backwards_unit {a : ℕ → ℕ} (ha : ∀ k, 0 < a k) (k : ℕ) :
    backwards a k ∈ Set.Icc 0 1 := by
  induction k with
  | zero => simp [backwards]
  | succ k ih => exact cfStep_unit (ha k) ih

private lemma backwards_prefix {a : ℕ → ℕ} (ha : ∀ k, 0 < a k) (w : List ℕ) (k : ℕ)
    (hk : w.length ≤ k) (h : ∀ j (hj : j < w.length), a (k - 1 - j) = w[j]) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, backwards a k = cfValue w t := by
  induction w generalizing k with
  | nil => exact ⟨_, backwards_unit ha k, rfl⟩
  | cons d w ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have he : a k = d := by
        have hd := h 0 (by simp)
        change a (k + 1 - 1 - 0) = d at hd
        simpa using hd
      obtain ⟨t, ht, hv⟩ := ih k (by simpa using hk) fun j hj => by
        have hj' := h (j + 1) (by simpa using hj)
        change a (k + 1 - 1 - (j + 1)) = w[j] at hj'
        rwa [show k + 1 - 1 - (j + 1) = k - 1 - j by omega] at hj'
      exact ⟨t, ht, by rw [backwards, he, hv]; rfl⟩

private lemma backwards_range (a : ℕ → ℕ) (k : ℕ) :
    backwards a k = cfValue (((List.range k).reverse).map a) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, backwards]
    change cfStep (a k) (backwards a k) = cfStep (a k) (cfValue _ 0)
    rw [ih]

private lemma perron_with_gauss {x : ℝ} (hx : x ∈ Set.Ioo 0 1) {a : ℕ → ℕ}
    (ht : ∀ k, gaussStep^[k] x ∈ Set.Ioo 0 1)
    (ha : ∀ k, ⌊(gaussStep^[k] x)⁻¹⌋ = (a k : ℤ)) :
    Irrational x ∧ nLagrangeApproximability 1 x =
      limsup (fun k => (((a k : ℝ) + backwards a k + gaussStep^[k + 1] x : ℝ) : EReal))
        atTop := by
  let q (k : ℕ) := (fun t : ℝ => (Int.fract t)⁻¹)^[k] x
  have hq (k : ℕ) : q (k + 1) = (Int.fract (q k))⁻¹ :=
    Function.iterate_succ_apply' _ _ _
  have hf (k : ℕ) : Int.fract (q k) = gaussStep^[k] x := by
    induction k with
    | zero => exact Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩
    | succ k ih => rw [hq, ih, Function.iterate_succ_apply']; rfl
  have hstream (k : ℕ) : GenContFract.IntFractPair.stream x k =
      some (GenContFract.IntFractPair.of (q k)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [GenContFract.IntFractPair.stream_succ_of_some ih]
      · rw [hq]
        rfl
      · change Int.fract (q k) ≠ 0
        rw [hf]
        exact (ht k).1.ne'
  have hirr : Irrational x := by
    rintro ⟨r, hr⟩
    obtain ⟨k, hk⟩ := (GenContFract.terminates_iff_rat x).mpr ⟨r, hr.symm⟩
    have he := GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mp hk
    rw [hstream] at he
    contradiction
  refine ⟨hirr, ?_⟩
  have h := (convergent_quality_and_lagrange_limsup x hirr).2
  dsimp only at h
  rw [h, ← limsup_nat_add _ 1]
  apply limsup_congr
  refine .of_forall fun k => congrArg Real.toEReal ?_
  change (⌊q (k + 1)⌋ : ℝ) +
    ((List.range (k + 1 - 1)).reverse.map (fun j => ⌊q (j + 1)⌋)).foldr
      (fun (d t : ℝ) => 1 / (d + t)) 0 + Int.fract (q (k + 1)) = _
  have hd (j : ℕ) : ⌊q (j + 1)⌋ = (a j : ℤ) := by rw [hq, hf, ha]
  simp only [Nat.add_sub_cancel, hd, Int.cast_natCast, hf, backwards_range, cfValue, one_div,
    List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap, List.foldr_map, cfStep]

private lemma list_index_eq {α : Type*} (w : List α) {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) (h : i = j) : w[i] = w[j] := by
  subst j
  rfl

private lemma periodic_approximation (A : ℕ) (hA : 6 ≤ A) {u v : ℝ} (m : ℕ)
    (hu : u ∈ boundedLevel m) (hv : v ∈ boundedLevel m) :
    ∃ β ∈ nLagrangeSpectrum 1, |β - ((A : ℝ) + u + v)| ≤ 2 * (5 / 6 : ℝ) ^ m := by
  obtain ⟨l, hl, hl₀, u', hu', hue⟩ := boundedLevel_word m hu
  obtain ⟨r, hr, hr₀, v', hv', hve⟩ := boundedLevel_word m hv
  let w := A :: (r ++ l.reverse)
  let p := w.length
  have hp : 0 < p := by simp [p, w]
  have hpl : p = r.length + l.length + 1 := by simp [p, w, Nat.add_comm]
  have hw : ∀ d ∈ w, 0 < d := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · omega
    rcases List.mem_append.mp hd with hd | hd
    · exact (hr₀ d hd).1
    · exact (hl₀ d (List.mem_reverse.mp hd)).1
  obtain ⟨x, hx, hfix⟩ := cfValue_fixed hw (by simp [w])
  have hperiod : gaussStep^[p] x = x := by
    have he := cfValue_iterate hw hx p le_rfl
    rw [hfix] at he
    simpa [p, cfValue] using he
  have hred := iterate_period_reduce gaussStep x hperiod
  let a (k : ℕ) := w[k % p]'(Nat.mod_lt k hp)
  have ha (k : ℕ) : 0 < a k := hw _ (List.getElem_mem _)
  have htail (k : ℕ) : gaussStep^[k] x ∈ Set.Ioo 0 1 := by
    rw [hred k, ← hfix, cfValue_iterate hw hx _ (Nat.mod_lt k hp).le]
    exact cfValue_open (fun d hd => hw d (List.mem_of_mem_drop hd)) hx
  have hd (k : ℕ) : ⌊(gaussStep^[k] x)⁻¹⌋ = (a k : ℤ) := by
    rw [hred k, ← hfix]
    exact cfValue_digit hw hx _ (Nat.mod_lt k hp)
  obtain ⟨hirr, hperron⟩ := perron_with_gauss hx htail hd
  let c (k : ℕ) : ℝ := a k + backwards a k + gaussStep^[k + 1] x
  let E : ℝ := 2 * (5 / 6 : ℝ) ^ m
  let b : ℝ := A + u + v
  have hcenter (k : ℕ) (hk : l.length ≤ k) (hk₀ : 0 < k) (hmod : k % p = 0) :
      |c k - b| ≤ E := by
    have hdigit : a k = A := by simp [a, w, hmod]
    have hmany : ∃ j, k = p * (j + 1) := by
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hmod
      cases t with
      | zero => simp_all
      | succ t => exact ⟨t, ht⟩
    have hleft (i : ℕ) (hi : i < l.length) : a (k - 1 - i) = l[i] := by
      obtain ⟨j, hj⟩ := hmany
      have him : p - 1 - i < p := by omega
      have hindex : k - 1 - i = p * j + (p - 1 - i) := by rw [hj, Nat.mul_succ]; omega
      have hrem : (k - 1 - i) % p = p - 1 - i := by
        rw [hindex, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt him]
      unfold a
      rw [list_index_eq w (Nat.mod_lt _ hp) him hrem]
      have he : p - 1 - i = (p - 2 - i) + 1 := by omega
      rw [list_index_eq w him (he ▸ him) he]
      have hidx : p - 2 - i < (r ++ l.reverse).length := by
        simp only [List.length_append, List.length_reverse]
        omega
      change (r ++ l.reverse)[p - 2 - i] = l[i]
      rw [List.getElem_append_right (by omega), List.getElem_reverse]
      congr 1
      omega
    obtain ⟨t, ht, hback⟩ := backwards_prefix ha l k hk hleft
    have hleft' : |backwards a k - u| ≤ (5 / 6 : ℝ) ^ m := by
      rw [hback, hue, ← hl]
      exact cfValue_error hl₀ ht hu'
    have hrfun : gaussStep^[k + 1] x = cfValue r (cfValue l.reverse x) := by
      have hr₀' : ∀ j ∈ r ++ l.reverse, 0 < j := fun j hj => hw j (List.mem_cons_of_mem _ hj)
      have h₁ : (k + 1) % p = 1 % p := by simp [Nat.add_mod, hmod]
      rw [hred (k + 1), h₁, ← hred 1]
      conv_lhs => rw [← hfix]
      change gaussStep (cfStep A (cfValue (r ++ l.reverse) x)) = _
      rw [gaussStep_cfStep _ (cfValue_open hr₀' hx), cfValue_append]
    have hright : |gaussStep^[k + 1] x - v| ≤ (5 / 6 : ℝ) ^ m := by
      rw [hrfun, hve, ← hr]
      exact cfValue_error hr₀ (cfValue_unit (fun d hd => (hl₀ d (List.mem_reverse.mp hd)).1)
        ⟨hx.1.le, hx.2.le⟩) hv'
    dsimp only [c, b, E]
    rw [hdigit]
    rw [show (A : ℝ) + backwards a k + gaussStep^[k + 1] x - (A + u + v) =
      (backwards a k - u) + (gaussStep^[k + 1] x - v) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hb : 6 ≤ b := by
    have hu₀ := (boundedLevel_zero m hu).1
    have hv₀ := (boundedLevel_zero m hv).1
    have hA' : (6 : ℝ) ≤ A := by exact_mod_cast hA
    dsimp [b]
    linarith [endpoint_bounds.1]
  have hUpper : ∀ᶠ k in atTop, c k ≤ b + E := by
    refine eventually_atTop.mpr ⟨l.length + 1, fun k hk => ?_⟩
    by_cases hm : k % p = 0
    · have := (abs_le.mp (hcenter k (by omega) (by omega) hm)).2
      linarith
    · have hmem : a k ∈ r ++ l.reverse := by
        obtain ⟨j, hj⟩ : ∃ j, k % p = j + 1 := ⟨k % p - 1, by omega⟩
        unfold a
        rw [list_index_eq w (Nat.mod_lt k hp) (hj ▸ Nat.mod_lt k hp) hj]
        exact List.getElem_mem _
      have ham : a k ≤ 4 := by
        rcases List.mem_append.mp hmem with h | h
        · exact (hr₀ _ h).2
        · exact (hl₀ _ (List.mem_reverse.mp h)).2
      have h₄ : (a k : ℝ) ≤ 4 := by exact_mod_cast ham
      have hE : 0 ≤ E := by dsimp [E]; positivity
      have hback : backwards a k ≤ 1 := (backwards_unit ha k).2
      have hforward : gaussStep^[k + 1] x ≤ 1 := (htail (k + 1)).2.le
      change (a k : ℝ) + backwards a k + gaussStep^[k + 1] x ≤ b + E
      linarith only [h₄, hback, hforward, hb, hE]
  have hLower : ∃ᶠ k in atTop, b - E ≤ c k := by
    refine frequently_atTop.mpr fun N => ?_
    let j := N + l.length + 1
    have hj := Nat.le_mul_of_pos_left j hp
    have hN : N ≤ j := by dsimp [j]; omega
    have hl' : l.length ≤ j := by dsimp [j]; omega
    refine ⟨p * j, hN.trans hj, ?_⟩
    have h := (abs_le.mp (hcenter (p * j) (hl'.trans hj)
      (Nat.mul_pos hp (Nat.succ_pos _)) (by simp))).1
    linarith
  have hle : nLagrangeApproximability 1 x ≤ ((b + E : ℝ) : EReal) := by
    rw [hperron]
    apply (limsup_le_iff).mpr
    intro z hz
    exact hUpper.mono fun k hk => (EReal.coe_le_coe_iff.mpr hk).trans_lt hz
  have hge : ((b - E : ℝ) : EReal) ≤ nLagrangeApproximability 1 x := by
    rw [hperron]
    exact le_limsup_of_frequently_le (hLower.mono fun k hk => EReal.coe_le_coe_iff.mpr hk)
      isBounded_le_of_top
  let β := (nLagrangeApproximability 1 x).toReal
  have hβ : (β : EReal) = nLagrangeApproximability 1 x :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hle)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge)
  rw [← hβ, EReal.coe_le_coe_iff] at hle hge
  exact ⟨β, ⟨x, hirr, hβ.symm⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma classical_ray_nonempty : {c : ℝ | Set.Ici c ⊆ nLagrangeSpectrum 1}.Nonempty := by
  refine ⟨8, fun α hα => ?_⟩
  change 8 ≤ α at hα
  obtain ⟨hl, hl', hu, hu'⟩ := endpoint_bounds
  let A := ⌊α - 2 * lowerEnd⌋.toNat
  have hA : 6 ≤ A := by
    have hf : (6 : ℤ) ≤ ⌊α - 2 * lowerEnd⌋ := Int.le_floor.mpr (by push_cast; linarith)
    omega
  have hcast : ((A : ℕ) : ℝ) = (⌊α - 2 * lowerEnd⌋ : ℤ) := by
    have hf : (0 : ℤ) ≤ ⌊α - 2 * lowerEnd⌋ := Int.floor_nonneg.mpr (by linarith)
    exact_mod_cast Int.toNat_of_nonneg hf
  have hs : α - (A : ℝ) ∈ Set.Icc (2 * lowerEnd) (2 * upperEnd) := by
    rw [hcast]
    exact ⟨by linarith [Int.floor_le (α - 2 * lowerEnd)],
      by linarith [Int.lt_floor_add_one (α - 2 * lowerEnd)]⟩
  obtain ⟨a, b, ha, hb, he⟩ := bounded_fraction_pair hs
  have hsum : (A : ℝ) + a + b = α := by linarith
  apply (nLagrangeSpectrum_one_closed).closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hlim : Tendsto (fun m : ℕ => 2 * (5 / 6 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 6)
      (by norm_num)).const_mul 2
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hε).exists
  obtain ⟨β, hβ, hdist⟩ := periodic_approximation A hA m (ha m) (hb m)
  exact ⟨β, hβ, by rw [Real.dist_eq, abs_sub_comm, ← hsum]; exact hdist.trans_lt hm⟩

private lemma classical_ray_at_infimum
    (h : {c : ℝ | Set.Ici c ⊆ nLagrangeSpectrum 1}.Nonempty) :
    Set.Ici (sInf {c : ℝ | Set.Ici c ⊆ nLagrangeSpectrum 1}) ⊆ nLagrangeSpectrum 1 := by
  have hnneg : ∀ x ∈ nLagrangeSpectrum 1, 0 ≤ x := by
    intro x hx
    obtain ⟨y, hy, he⟩ := (mem_nLagrangeSpectrum 1 x).mp hx
    rw [← EReal.coe_le_coe_iff, ← he, nLagrangeApproximability_one]
    let instRatFilterNeBot : NeBot (ratFilter y) := ratFilter_neBot hy
    apply le_limsup_of_frequently_le _ isBounded_le_of_top
    exact (Eventually.of_forall fun q : ℚ => EReal.coe_le_coe_iff.mpr
      (by positivity : (0 : ℝ) ≤ 1 / ((q.den : ℝ) ^ 2 * |(q : ℝ) - y|))).frequently
  have hb : BddBelow {c : ℝ | Set.Ici c ⊆ nLagrangeSpectrum 1} :=
    ⟨0, fun c hc => hnneg c (hc le_rfl)⟩
  have hi : Set.Ioi (sInf {c : ℝ | Set.Ici c ⊆ nLagrangeSpectrum 1}) ⊆
      nLagrangeSpectrum 1 := by
    intro x hx
    obtain ⟨b, hb', hbx⟩ := (csInf_lt_iff hb h).mp hx
    exact hb' hbx.le
  rw [← closure_Ioi]
  exact closure_minimal hi (nLagrangeSpectrum_one_closed)

/-- **Hall's ray in the $n$-Lagrange spectrum.** Let $L_1$ be the classical Lagrange spectrum and
let $F$ (Freĭman's constant) be the infimum of the real numbers $c$ with
$[c, \infty) \subseteq L_1$. Then for every integer $n \ge 1$,
$[nF, \infty) \subseteq L_n \subseteq M_n$, where $L_n$ is the $n$-Lagrange spectrum and
$M_n$ is the $n$-Markoff spectrum.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Proposition 14 (`integers-2025-A47-prop-14`). -/
public theorem hall_ray_nLagrangeSpectrum (n : ℕ) (hn : 1 ≤ n) :
    Set.Ici ((n : ℝ) * sInf {F : ℝ | Set.Ici F ⊆ nLagrangeSpectrum 1}) ⊆ nLagrangeSpectrum n ∧
      nLagrangeSpectrum n ⊆ nMarkoffSpectrum n := by
  refine ⟨?_, (nLagrangeSpectrum_subset_nMarkoffSpectrum_attained n hn).1⟩
  intro x hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmem : x / n ∈ nLagrangeSpectrum 1 :=
    classical_ray_at_infimum classical_ray_nonempty ((le_div_iff₀ hn').mpr (by
      simpa only [mul_comm] using Set.mem_Ici.mp hx))
  have hs := scaled_classical_value hn hmem
  rwa [mul_comm, div_mul_cancel₀ _ hn'.ne'] at hs

end MetaMathlibExt
