/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NLagrangeSpectrum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unimodular invariance of the classical Lagrange value

## References

* E. B. Burger et al., [*On a quantitative refinement of the Lagrange spectrum*](https://afolsom.people.amherst.edu/AFolsomLagrange02.pdf),
  §§1–2, pp. 55–56 and 59.
* C. Matheus, [*The Lagrange and Markov spectra from the dynamical point of view*](https://arxiv.org/abs/1703.01748v1),
  §1.1, Definition 4, p. 3.
-/

namespace MetaMathlibExt

open Filter Topology

private abbrev F (x : ℝ) := comap ((↑) : ℚ → ℝ) (𝓝[≠] x)
private noncomputable abbrev S (x : ℝ) (q : ℚ) := 1 / ((q.den : ℝ) ^ 2 * |(q : ℝ) - x|)
private noncomputable abbrev M (a b c d : ℤ) (x : ℝ) := (a * x + b) / (c * x + d)
private def T (a b c d : ℤ) (q : ℚ) := Rat.divInt (a * q.num + b * q.den) (c * q.num + d * q.den)

private lemma bot_ne {x : ℝ} (hx : Irrational x) {a b c d : ℤ} (h : a * d - b * c ≠ 0) :
    (c : ℝ) * x + d ≠ 0 := by
  intro hz
  by_cases hc : c = 0
  · subst c; simp only [Int.cast_zero,zero_mul,zero_add,Int.cast_eq_zero] at hz; simp [hz] at h
  · apply hx ⟨(-d : ℚ) / c,?_⟩
    push_cast; apply (div_eq_iff (by exact_mod_cast hc : (c : ℝ) ≠ 0)).mpr; linarith

private lemma inv_bot {a b c d : ℤ} {x : ℝ} (h : a * d - b * c ≠ 0) (hx : (c : ℝ) * x + d ≠ 0) :
    -(c : ℝ) * M a b c d x + a ≠ 0 := by
  have hh : (-(c : ℝ) * M a b c d x + a) * (c * x + d) = (a : ℝ) * d - b * c := by
    dsimp [M]; field_simp [hx]; ring
  intro he; rw [he,zero_mul] at hh; apply h; exact_mod_cast hh.symm

private lemma inv_M {a b c d : ℤ} {x : ℝ} (h : a * d - b * c ≠ 0) (hx : (c : ℝ) * x + d ≠ 0) :
    M d (-b) (-c) a (M a b c d x) = x := by
  have hi := inv_bot h hx
  change (d * M a b c d x + ((-b : ℤ) : ℝ)) / (((-c : ℤ) : ℝ) * M a b c d x + a) = x
  push_cast; apply (div_eq_iff hi).mpr
  have he : M a b c d x * (c*x+d) = a*x+b := div_mul_cancel₀ _ hx
  linear_combination he

private lemma irr_M {a b c d : ℤ} {x : ℝ} (h : a * d - b * c ≠ 0) (hx : Irrational x) :
    Irrational (M a b c d x) := by
  rintro ⟨r,hr⟩; apply hx
  refine ⟨((d : ℚ) * r - b) / (-(c : ℚ) * r + a),?_⟩
  push_cast; rw [hr]; simpa only [M,Int.cast_neg,sub_eq_add_neg] using inv_M h (bot_ne hx h)

private lemma cast_T (a b c d : ℤ) (q : ℚ) : (T a b c d q : ℝ) = M a b c d (q : ℝ) := by
  have hd : (q.den : ℝ) ≠ 0 := by positivity
  have hq : (q.num : ℝ) = q * q.den := by exact_mod_cast q.mul_den_eq_num.symm
  simp only [T,Rat.cast_divInt,Int.cast_add,Int.cast_mul,Int.cast_natCast,hq]
  rw [show (a : ℝ) * (q * q.den) + b * q.den = (a * q + b) * q.den by ring,
    show (c : ℝ) * (q * q.den) + d * q.den = (c * q + d) * q.den by ring,mul_div_mul_right _ _ hd]

private lemma score_bound {a b c d : ℤ} {x : ℝ} (hx : Irrational x)
    (det : |a * d - b * c| = 1) (r : ℚ) (hr : (c : ℝ) * r + d ≠ 0) :
    S x r ≤ (|(c : ℝ) * r + d| / |(c : ℝ) * x + d|) * S (M a b c d x) (T a b c d r) := by
  have hdet : a * d - b * c ≠ 0 := by rintro h; simp [h] at det
  have hX := bot_ne hx hdet
  have hy := irr_M hdet hx
  have hd : 0 < (r.den : ℝ) := by positivity
  have hq : (r.num : ℝ) = r * r.den := by exact_mod_cast r.mul_den_eq_num.symm
  let v := c * r.num + d * r.den
  have hv : (v : ℝ) = (c * r + d) * r.den := by dsimp [v]; push_cast; rw [hq]; ring
  have hv₀ : v ≠ 0 := by exact_mod_cast (hv.trans_ne (mul_ne_zero hr hd.ne'))
  have hDiv := Int.natCast_dvd.mp (Rat.den_dvd (a * r.num + b * r.den) v)
  have H := Nat.le_of_dvd (Int.natAbs_pos.mpr hv₀) hDiv
  have hD : ((T a b c d r).den : ℝ) ≤ |(c : ℝ) * r + d| * r.den := by
    have H' : ((T a b c d r).den : ℝ) ≤ |(v : ℝ)| := by
      rw [← Int.cast_abs,← Nat.cast_natAbs]
      exact_mod_cast H
    rwa [hv,abs_mul,abs_of_pos hd] at H'
  have he : (T a b c d r : ℝ) - M a b c d x =
      ((a : ℝ) * d - b * c) * (r - x) / (((c:ℝ) * r + d) * (c * x + d)) := by
    rw [cast_T]; dsimp only [M]; rw [div_sub_div _ _ hr hX]; congr 1; ring
  have hdet' : |(a : ℝ) * d - b * c| = 1 := by exact_mod_cast det
  have hdist : |(T a b c d r : ℝ) - M a b c d x| =
      |(r : ℝ) - x| / (|(c : ℝ) * r + d| * |c * x + d|) := by
    rw [he,abs_div,abs_mul,abs_mul,hdet',one_mul]
  have hδ : 0 < |(T a b c d r : ℝ) - M a b c d x| :=
    abs_pos.mpr (sub_ne_zero.mpr (hy.ne_rat _).symm)
  have hb : 0 < |(c : ℝ) * r + d| := abs_pos.mpr hr
  have hb' : 0 < |(c : ℝ) * x + d| := abs_pos.mpr hX
  calc
    S x r = (|(c : ℝ) * r + d| / |(c : ℝ) * x + d|) *
        (1 / ((|(c : ℝ) * r + d| * r.den) ^ 2 * |(T a b c d r : ℝ) - M a b c d x|)) := by
      rw [hdist]; dsimp only [S]
      generalize |(c : ℝ) * r + d| = B at hb ⊢
      generalize |(c : ℝ) * x + d| = C at hb' ⊢
      have h₀ : |(r : ℝ) - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (hx.ne_rat _).symm)
      field_simp [hb.ne',hb'.ne',h₀]
    _ ≤ _ := by dsimp [S]; gcongr

private lemma lagrange_le {a b c d : ℤ} {x : ℝ} (hx : Irrational x) (det : |a * d - b * c| = 1) :
    nLagrangeApproximability 1 x ≤ nLagrangeApproximability 1 (M a b c d x) := by
  have hdet : a * d - b * c ≠ 0 := by rintro h; simp [h] at det
  have hX := bot_ne hx hdet
  have hy := irr_M hdet hx
  let y := M a b c d x
  have hR : Tendsto (fun r : ℚ ↦ (r : ℝ)) (F x) (𝓝 x) := tendsto_comap.mono_right nhdsWithin_le_nhds
  have hB : Tendsto (fun r : ℚ ↦ (c : ℝ) * r + d) (F x) (𝓝 ((c : ℝ) * x + d)) :=
    (tendsto_const_nhds.mul hR).add tendsto_const_nhds
  have hT : Tendsto (T a b c d) (F x) (F y) := by
    apply tendsto_comap_iff.mpr
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simp only [Function.comp_def,cast_T]
      exact ((tendsto_const_nhds.mul hR).add tendsto_const_nhds).div hB hX
    · exact Eventually.of_forall fun r ↦ (hy.ne_rat (T a b c d r)).symm
  have hrat : Tendsto (fun r : ℚ ↦ |(c : ℝ) * r + d| / |(c : ℝ) * x + d|) (F x) (𝓝 1) := by
    simpa only [div_self (abs_ne_zero.mpr hX)] using hB.abs.div_const (|(c : ℝ) * x + d|)
  rw [nLagrangeApproximability_one,nLagrangeApproximability_one]
  change limsup (fun r ↦ (S x r : EReal)) (F x) ≤ limsup (fun r ↦ (S y r : EReal)) (F y)
  apply (limsup_le_iff).mpr; intro t ht
  obtain ⟨u,hu,hut⟩ := EReal.exists_between_coe_real ht
  obtain ⟨v,huv,hvt⟩ := EReal.exists_between_coe_real hut
  have hu' := hT.eventually (eventually_lt_of_limsup_lt hu)
  have hv'' : ∀ᶠ r : ℚ in F x, (|(c : ℝ) * r + d| / |(c : ℝ) * x + d|) * u < v :=
    (by simpa using hrat.mul_const u : Tendsto _ _ (𝓝 u)).eventually_lt_const
      (EReal.coe_lt_coe_iff.mp huv)
  filter_upwards [hu',hv'',hB.eventually_ne hX] with r h₁ h₂ h₃
  have hle := (score_bound hx det r h₃).trans
    (mul_le_mul_of_nonneg_left (EReal.coe_lt_coe_iff.mp h₁).le
      (div_nonneg (abs_nonneg _) (abs_nonneg _)))
  exact (EReal.coe_lt_coe_iff.mpr (hle.trans_lt h₂)).trans hvt

/-- **Unimodular invariance of the classical Lagrange value.** Let $x$ be irrational and let
$a,b,c,d$ be integers with $|ad-bc|=1$. Then $x$ and $(ax+b)/(cx+d)$ have the same Lagrange
value, including the case that it is infinite.

Source: E. B. Burger et al., [*On a quantitative refinement of the Lagrange spectrum*](https://afolsom.people.amherst.edu/AFolsomLagrange02.pdf),
§1 pp. 55–56 and §2 p. 59, equivalence by unimodular transformations and invariance of the
best approximation constant. -/
public theorem lagrange_value_unimodular {x : ℝ} (hx : Irrational x) (a b c d : ℤ)
    (det : |a * d - b * c| = 1) : nLagrangeApproximability 1 ((a * x + b) / (c * x + d)) =
      nLagrangeApproximability 1 x := by
  have hdet : a * d - b * c ≠ 0 := by rintro h; simp [h] at det
  have H := lagrange_le (irr_M hdet hx) (a := d) (b := -b) (c := -c) (d := a)
    (by rw [show d * a - (-b) * (-c) = a * d - b * c by ring]; exact det)
  rw [inv_M hdet (bot_ne hx hdet)] at H
  exact le_antisymm H (lagrange_le hx det)

end MetaMathlibExt
