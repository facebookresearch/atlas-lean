/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Basic.Real.Basic
import MathlibExt.NumberTheory.NagellLjunggrenApproximants
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The binary cubic of discriminant 81

If `u³ − 3uv² + v³ = 1` for integers `u, v`, then `u² − uv + v² ≤ 9`.
-/

namespace MetaMathlibExt.NagellLjunggren

private def form (p q : ℤ) : ℤ := 111 * p * q ^ 2 - 111 * p ^ 3 - q ^ 3 + 9 * p ^ 2 * q

private def GoodRoot (z : ℝ) : Prop :=
  0 < z ∧ z < 1 / 100 ∧ 111 * z - 111 * z ^ 3 - 1 + 9 * z ^ 2 = 0

private theorem form_gap {z : ℝ} (hz : GoodRoot z) {p q : ℤ} (hq : 0 < q)
    (hp : 3 * |p| ≤ q) :
    |(p : ℝ) - q * z| * (70 * (q : ℝ) ^ 2) ≤ |(form p q : ℝ)| := by
  obtain ⟨hz0, hz1, he⟩ := hz
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hpr : 3 * |(p : ℝ)| ≤ q := by exact_mod_cast hp
  let t := (q : ℝ) * z
  have ht : 0 < t := mul_pos hqr hz0
  have ht1 : 100 * t ≤ q := by unfold t; nlinarith
  let B := 111 * (q : ℝ) ^ 2 - 111 * ((p : ℝ) ^ 2 + p * t + t ^ 2) + 9 * (p + t) * q
  have hid : (form p q : ℝ) = (p - t) * B := by
    unfold form B t; push_cast; linear_combination (q : ℝ) ^ 3 * he
  have hp1 : 3 * (p : ℝ) ≤ q := by linarith [le_abs_self (p : ℝ)]
  have hp2 : -3 * (p : ℝ) ≤ q := by linarith [neg_le_abs (p : ℝ)]
  have hB : 70 * (q : ℝ) ^ 2 ≤ B := by
    unfold B
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hp2),
      mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ (q : ℝ) + 100 * t by linarith),
      sq_nonneg ((p : ℝ) - t)]
  rw [hid, abs_mul]
  exact mul_le_mul_of_nonneg_left (hB.trans (le_abs_self _)) (abs_nonneg _)

private theorem small_form {p q : ℤ} (hq : 15 ≤ q) (hp : 3 * |p| ≤ q)
    (hf : |form p q| = 2744) : 95 ≤ q := by
  have h1 : 3 * p ≤ q := by linarith [le_abs_self p]
  have h2 : -3 * p ≤ q := by linarith [neg_le_abs p]
  let t := 111 * q ^ 2 - 111 * p ^ 2 + 9 * p * q
  have ht : 95 * q ^ 2 ≤ t := by
    unfold t; nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have he : form p q = p * t - q ^ 3 := by unfold form t; ring
  have hh : 2744 < q ^ 3 := by
    exact lt_of_lt_of_le (by norm_num : (2744 : ℤ) < 15 ^ 3) (pow_le_pow_left₀ (by decide) hq _)
  have hle : -2744 ≤ p * t - q ^ 3 ∧ p * t - q ^ 3 ≤ 2744 := abs_le.mp (he ▸ hf.le)
  have hp0 : 1 ≤ p := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (by omega : p ≤ 0) (by nlinarith : 0 ≤ t)
    linarith
  have hpt := le_mul_of_one_le_left (show 0 ≤ t by nlinarith) hp0
  by_contra! hq1
  rcases le_or_gt q 80 with h | h
  · nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ 80 - q by omega)]
  · nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ 94 - q by omega)]

private theorem determinant {z : ℝ} {p q A B : ℤ} (hq : 0 < q) (ha : 0 < A)
    (hp : |(p : ℝ) - q * z| * (q : ℝ) ^ 2 ≤ 40)
    (hb : |(B : ℝ) - A * z| * (70 * (A : ℝ) ^ 2) ≤ |(form B A : ℝ)|)
    (h1 : 80 * A < q ^ 2) (h2 : q * |form B A| < 35 * A ^ 2) : A * p = B * q := by
  have ha' : (0 : ℝ) < A := by exact_mod_cast ha
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1' : 80 * (A : ℝ) < (q : ℝ) ^ 2 := by exact_mod_cast h1
  have h2' : (q : ℝ) * |(form B A : ℝ)| < 35 * (A : ℝ) ^ 2 := by exact_mod_cast h2
  have h3 : |(A : ℝ) * (p - q * z)| < 1 / 2 := by
    rw [abs_mul, abs_of_pos ha']
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (q : ℝ))
    linarith only [h1', mul_le_mul_of_nonneg_left hp ha'.le]
  have h4 : |(q : ℝ) * (B - A * z)| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hq']
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (A : ℝ))
    linarith only [h2', mul_le_mul_of_nonneg_left hb hq'.le]
  have h5 : |(A : ℝ) * p - B * q| < 1 := by
    rw [abs_lt] at h3 h4 ⊢; constructor <;> linarith
  have h6 : |A * p - B * q| < 1 := by exact_mod_cast h5
  rw [abs_lt] at h6
  omega

private theorem improve {z : ℝ} (hz : GoodRoot z) {p q : ℤ}
    (hf : |form p q| = 2744) (hp : |(p : ℝ) - q * z| * (q : ℝ) ^ 2 ≤ 40)
    (L U B A : ℤ) (hq : L < q)
    (hc : 0 ≤ L ∧ 0 < A ∧ 3 * |B| ≤ A ∧ 80 * A < (L + 1) ^ 2 ∧
      U * |form B A| < 35 * A ^ 2 ∧ ((B = 1 ∧ A = 111) ∨ ¬ |form B A| ∣ 2744 * A ^ 3)) :
    U < q := by
  obtain ⟨hl, ha, hb, h1, h2, h3⟩ := hc
  by_contra! hle
  have he := determinant (show 0 < q by omega) ha hp (form_gap hz ha hb)
    (h1.trans_le (pow_le_pow_left₀ (by omega) (by omega) 2))
    ((mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_lt h2)
  rcases h3 with ⟨rfl, rfl⟩ | hbad
  · rw [one_mul] at he
    have hdiv : (3 : ℤ) ∣ form p q := by
      rw [← he]; exact ⟨296 * p ^ 3, by unfold form; ring⟩
    have : (3 : ℤ) ∣ 2744 := by
      rw [← hf]
      rcases le_or_gt 0 (form p q) with hg | hg
      · rwa [abs_of_nonneg hg]
      · rwa [abs_of_neg hg, dvd_neg]
    omega
  · apply hbad
    have heq : form B A * q ^ 3 = form p q * A ^ 3 := by
      unfold form
      linear_combination (111 * ((A * p) ^ 2 + A * p * B * q + (B * q) ^ 2) -
        111 * A ^ 2 * q ^ 2 - 9 * (A * p + B * q) * A * q) * he
    have := congrArg abs heq
    rw [abs_mul, abs_mul, hf, abs_pow, abs_pow, abs_of_pos ha] at this
    exact ⟨|q| ^ 3, this.symm⟩

-- Each certificate (upper endpoint, numerator, denominator) is checked by `improve`.
private theorem finite_range {z : ℝ} (hz : GoodRoot z) {p q : ℤ} (hq : 95 ≤ q)
    (hf : |form p q| = 2744) (hp : |(p : ℝ) - q * z| * (q : ℝ) ^ 2 ≤ 40) :
    (10 : ℤ) ^ 410 < q := by
  have h0 : (94 : ℤ) < q := by omega
  have h1 := improve hz hf hp _
    485
    1
    111
    h0 (by decide +kernel)
  have h2 := improve hz hf hp _
    4146
    14
    1555
    h1 (by decide +kernel)
  have h3 := improve hz hf hp _
    998337
    1541
    171162
    h2 (by decide +kernel)
  have h4 := improve hz hf hp _
    5507048436
    39699285
    4409480221
    h3 (by decide +kernel)
  have h5 := improve hz hf hp _
    11015925920964026881
    2969498576977414
    329828238505291795
    h4 (by decide +kernel)
  have h6 := improve hz hf hp _
    4640390992006725189193224074582324114
    6461194197688207932573551580748849
    717657963329720340368286299896548012
    h5 (by decide +kernel)
  have h7 := improve hz hf hp _
    (55 * 10 ^ 70 +
      5718081634773877949580178098725838838444837958794787047899821005593217)
    2097162171404214775434263873330345468434474099578434821377299765652269
    (23 * 10 ^ 70 +
      2936062073568751552890849031337230446955160890150856014599206015394400)
    h6 (by decide +kernel)
  have h8 := improve hz hf hp _
    ((26 * 10 ^ 70 +
      3740033063612538036752689233788194698694780532309936167264914033576477) * 10 ^ 70 +
      7716509329376076048809084781341331641993134433265580218602887900960156)
    (1082396186150165548125207274797276555809231280461633566676077873080961 * 10 ^ 70 +
      3934405096317201895930426853697733630917426880310322655897748134231525)
    ((12 * 10 ^ 70 +
      223942927813161205761438642206742340820699467674457407437434212218907) * 10 ^ 70 +
      8016451107918851771483156608889928272527373212457734890006004901063818)
    h7 (by decide +kernel)
  have h9 := improve hz hf hp _
    ((((8 * 10 ^ 70 +
      2145078573514066977128493369770261553339178818811905214365176018193783) * 10 ^ 70 +
      9841064691509002323675953925412348324913063270867963155828075805729787) * 10 ^ 70 +
      4349873659049958644477082685391043321883588246509626692670749844491103) * 10 ^ 70 +
      4975160654366675963967283959436925983673834999141004520223492267351219)
    (((530268940343143572071264693855516000836649399455549829151834312769365 * 10 ^ 70 +
      8649093820964425365761883090319817529857304897473973552382469362259768) * 10 ^ 70 +
      5103747242384811105057757105550065491769215982249403999880256864232001) * 10 ^ 70 +
      7539677700047650568408766250441528173095762125581652948422833727458934)
    ((((5 * 10 ^ 70 +
      8898048270988269200397975785504363479630549253387682878124069203714475) * 10 ^ 70 +
      7096175043259829375419135538320903358137928886840540265139965486248962) * 10 ^ 70 +
      7583336345703518149603568437670980037225728651673115173511669236690017) * 10 ^ 70 +
      4386108573091550475283065082183297990327944062391585500722241334528173)
    h8 (by decide +kernel)
  have h10 := improve hz hf hp _
    (10 ^ 410)
    ((((((90736499539308638296876749442305411717 * 10 ^ 70 +
      3613500093941199951632395988713476710740207451245579293748793176294803) * 10 ^ 70 +
      5126414505518039906463829319750096996065255734452501678899101951104333) * 10 ^ 70 +
      5331185083199320372101439783525558971772072403153078261495890493332567) * 10 ^ 70 +
      2550556998567088694458484169813717142214370351964975468198974378286038) * 10 ^ 70 +
      3394632464043143586684954909213161509088297037134059859998655230440872) * 10 ^ 70 +
      5352008746403088386161856684332394345136788470541025710468191040455907)
    ((((((10078287305208571187319196639101290226847 * 10 ^ 70 +
      1039954131235786363168756908197620016523998729482975286473975871955123) * 10 ^ 70 +
      8876404416113636817756702304246099477694271224211309170289201564771376) * 10 ^ 70 +
      9441611646385082378278612361648811587510910092090864320086161137147542) * 10 ^ 70 +
      4207678930773349782344094123480351653299365049126027403496130169098330) * 10 ^ 70 +
      9486694848146814231124657611085655859974228050066569828448393723040537) * 10 ^ 70 +
      4109195045756289526619329058237537621717153342048359350867716585897993)
    h9 (by decide +kernel)
  exact h10

private theorem form_bound {p q : ℤ} (hp : 3 * |p| ≤ q) (hf : |form p q| = 2744) : q ≤ 14 := by
  by_contra! h
  have hq := small_form (by omega) hp hf
  obtain ⟨z, hz, hlarge⟩ := cubic_approximation
  have hgap := form_gap hz (by omega) hp
  have he : |(form p q : ℝ)| = 2744 := by exact_mod_cast hf
  have h40 : |(p : ℝ) - q * z| * (q : ℝ) ^ 2 ≤ 40 := by linarith
  exact (not_lt_of_ge h40) (hlarge _ _ (finite_range hz hq hf h40))

private theorem cubic_sector {u v : ℤ} (h : u ^ 3 - 3 * u * v ^ 2 + v ^ 3 = 1)
    (hs : 3 * |2 * u - 3 * v| ≤ |4 * u + v|) : u ^ 2 - u * v + v ^ 2 ≤ 9 := by
  let p := 2 * u - 3 * v
  let q := 4 * u + v
  have he : form p q = 2744 := by unfold form p q; linear_combination 2744 * h
  have hq : |q| ≤ 14 := by
    rcases le_or_gt 0 q with hq | hq
    · rw [abs_of_nonneg hq]
      exact form_bound (p := p)
        (by simpa only [abs_of_nonneg hq] using (show 3 * |p| ≤ |q| from hs))
        (by rw [he]; decide)
    · rw [abs_of_neg hq]
      have hh : form (-p) (-q) = -2744 := by unfold form at *; linear_combination -he
      exact form_bound (p := -p) (by rw [abs_neg, ← abs_of_neg hq]; exact hs)
        (by rw [hh]; decide)
  change 3 * |p| ≤ |q| at hs
  have hi : 28 * (u ^ 2 - u * v + v ^ 2) = q ^ 2 + 3 * p ^ 2 := by unfold p q; ring
  nlinarith [sq_abs q, sq_abs p, show |p| ≤ 4 by omega, abs_nonneg p, abs_nonneg q]

public theorem cubic_norm_bound {u v : ℤ} (h : u ^ 3 - 3 * u * v ^ 2 + v ^ 3 = 1) :
    u ^ 2 - u * v + v ^ 2 ≤ 9 := by
  by_cases h1 : 3 * |2 * u - 3 * v| ≤ |4 * u + v|
  · exact cubic_sector h h1
  by_cases h2 : 3 * |2 * (-v) - 3 * (u - v)| ≤ |4 * (-v) + (u - v)|
  · have he := cubic_sector (u := -v) (v := u - v) (by linear_combination h) h2
    nlinarith
  have he := cubic_sector (u := v - u) (v := -u) (by linear_combination h) (by
    simp only [abs_eq_max_neg] at h1 h2 ⊢
    omega)
  nlinarith

end MetaMathlibExt.NagellLjunggren
