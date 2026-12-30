/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.AllPairs
public import MathlibExt.Combinatorics.Erdos625.Concentration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Filter Real Topology ProbabilityTheory MeasureTheory

private abbrev Ω (n : ℕ) := SimpleGraph (Fin n)
private noncomputable abbrev prob (n : ℕ) (p : Ω n → Prop) :=
  (Nat.card {G // p G} : ℝ)/Nat.card (Ω n)
private noncomputable abbrev Q (n : ℕ) := (n : ℝ)^(24/25 : ℝ)
private noncomputable abbrev K (n : ℕ) := threshold n (phaseCap n)
private noncomputable abbrev X (n : ℕ) := log n
private noncomputable abbrev gap (n : ℕ) := n/(X n)^3
private noncomputable abbrev scale (n : ℕ) := (n : ℝ)^(49/50 : ℝ)
private noncomputable abbrev budget (n : ℕ) := ⌈(n : ℝ)^(3/4 : ℝ)⌉₊
private theorem X_top : Tendsto X atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem coarse_price : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n →
    ((k : ℝ)^2 / setMean n (phaseCap n - 1)) + 1030 * (X n)^2 + log 4 ≤ Q n := by
  let na := tendsto_natCast_atTop_atTop (R := ℝ)
  have hx := na.eventually (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 19/20)).eventuallyLE
  filter_upwards [phase_top_set_mean, hx, ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).comp
    na).eventually_ge_atTop 1040, eventually_ge_atTop 1] with n hμ hx hbig hn
  intro k hk
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hratio : (k : ℝ)^2 / setMean n (phaseCap n-1) ≤ (n : ℝ)^(19/20 : ℝ) := by
    apply (div_le_div₀ (by positivity : 0 ≤ (n : ℝ)^2)
      (pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk) 2)
      (rpow_pos_of_pos hn0 _) hμ).trans_eq
    rw [← rpow_natCast _ 2, ← rpow_sub hn0]; norm_num
  change ‖(X n)^(2 : ℝ)‖ ≤ ‖(n : ℝ)^(19/20 : ℝ)‖ at hx
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), norm_eq_abs, abs_of_nonneg (rpow_nonneg hn0.le _)] at hx
  change 1040 ≤ (n : ℝ)^(1/100 : ℝ) at hbig
  have hmul := mul_le_mul_of_nonneg_right hbig (rpow_nonneg hn0.le (19/20 : ℝ))
  rw [← rpow_add hn0, show (1/100 : ℝ)+19/20=24/25 by norm_num] at hmul
  change _ ≤ (n : ℝ)^(24/25 : ℝ)
  linarith only [hratio,hx,hmul,one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 19/20),
    log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))]

/-- **Lower probability for a cochromatic witness below the chromatic crossing.** There is
$\beta>0$ such that for every sufficiently large $n$, some $k\le K-\beta n/(\log n)^3$
satisfies $\Pr[\zeta(G)\le k]\ge\exp(-n^{24/25})$. The uniform labeled graph is sampled once
in both moments of the same good-profile count. Here $K$ is the ordinary first-moment crossing
at the active cutoff; the probability concerns all graphs admitting a cocoloring with at most
$k$ classes, whether or not that cocoloring passes the profile tests.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, (4.1) and Proposition 4.4)][heckelPanagiotou2024] for the passage from two moments to an
ordinary-coloring witness. The cochromatic witness and exponent $24/25$ are derived here
from the four-range homogeneous-block estimate in $G(n,1/2)$. -/
public theorem below_crossing_witness_probability : ∃ β : ℝ, 0 < β ∧ ∀ᶠ n : ℕ in atTop,
    ∃ k : ℕ, β * n / (log n)^3 ≤ (threshold n (phaseCap n) : ℝ) - k ∧
      exp (-(n : ℝ)^(24/25 : ℝ)) ≤ (Nat.card {G : SimpleGraph (Fin n) //
        G.cochromaticNumber.toNat ≤ k} : ℝ) / Nat.card (SimpleGraph (Fin n)) := by
  obtain ⟨β,hβ,h⟩ := full_profile_second_moment
  refine ⟨β,hβ,?_⟩
  filter_upwards [h,coarse_price] with n h hq
  obtain ⟨k,m,_,hkn,hcard,hm,_,hgap,hp,hsec⟩ := h
  refine ⟨k,hgap,?_⟩
  let a := ⌊alphaReal n⌋₊
  let b := a-retainedWidth n
  let t := phaseCap n-1
  let Z := goodProfileMean n b a m
  let M := goodProfileSecond n b a m
  have hcs := cochromatic_second_moment_witness b a m hm
  rw [hcard] at hcs
  let p := prob n (fun G => G.cochromaticNumber.toNat ≤ k)
  change Z^2 ≤ p*M at hcs
  have hbound := hsec.trans (exp_le_exp.mpr (hq (m.count t) ((Multiset.count_le_card ..).trans
    (hcard ▸ hkn))))
  change M / Z^2 ≤ exp (Q n) at hbound
  have hM := (div_le_iff₀ (sq_pos_of_pos hp)).mp hbound
  have h : 1 ≤ p * exp (Q n) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp : 0 < Z^2)
    rw [one_mul, mul_assoc]
    exact hcs.trans (mul_le_mul_of_nonneg_left hM (by dsimp [p,prob]; positivity))
  rw [exp_neg]; exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (by simpa only [mul_comm] using h)

private theorem exposure_scales : ∀ᶠ n : ℕ in atTop,
    sqrt (2 * n * (Q n + log 4)) + sqrt (4 * n * X n) ≤ 4 * scale n := by
  let na := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := na.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 24/25)).eventuallyLE)
  have hqT := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 24/25)).comp na
  filter_upwards [hp,hqT.eventually_ge_atTop 3,eventually_ge_atTop 1] with n hp h3 hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change 3 ≤ Q n at h3
  change ‖X n‖ ≤ ‖Q n‖ at hp
  have hQ : 0 ≤ Q n := rpow_nonneg hn'.le _
  rw [norm_eq_abs, abs_of_nonneg (log_natCast_nonneg n), norm_eq_abs, abs_of_nonneg hQ] at hp
  have hsq : (scale n)^2 = n*Q n := by
    dsimp only [scale,Q]; rw [← rpow_mul_natCast hn'.le, mul_comm (n : ℝ), ← rpow_add_one hn'.ne']
    congr 1; norm_num
  have hS : 0 ≤ 2*scale n := by dsimp [scale]; positivity
  have hlog : log 4 ≤ Q n := by linarith only [h3, log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))]
  have ha : sqrt (2*n*(Q n+log 4)) ≤ 2*scale n := sqrt_le_iff.mpr ⟨hS,by
    nlinarith only [hsq, mul_le_mul_of_nonneg_left hlog hn'.le]⟩
  have hb : sqrt (4*n*X n) ≤ 2*scale n := sqrt_le_iff.mpr ⟨hS,by
    nlinarith only [hsq, mul_le_mul_of_nonneg_left hp hn'.le]⟩
  linarith only [ha,hb]

private theorem negligible_scale {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    4 * scale n + 2 * (budget n : ℝ) ≤ ε * gap n := by
  let na := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := na.eventually ((isLittleO_log_rpow_rpow_atTop (3 : ℝ)
    (by norm_num : (0 : ℝ) < 1/50)).bound (show 0 < ε/8 by positivity))
  filter_upwards [hp,lower_error_negligible.eventually_lt_const (show 0 < ε/2 by positivity),
    eventually_ge_atTop 2] with n hp hb hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 < X n := log_pos (by exact_mod_cast hn)
  change ‖(X n)^(3 : ℝ)‖ ≤ ε/8*‖(n : ℝ)^(1/50 : ℝ)‖ at hp
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast, norm_eq_abs,
    abs_of_nonneg (pow_nonneg hx.le _), norm_eq_abs, abs_of_nonneg (rpow_nonneg hn'.le _)] at hp
  change 2*(budget n : ℝ)*(X n)^3 / n < ε/2 at hb
  have hh := (div_lt_iff₀ hn').mp hb
  have hpow : (n : ℝ)^(1/50 : ℝ)*scale n = n := by
    dsimp only [scale]; rw [← rpow_add hn']; norm_num
  change _ ≤ ε*((n : ℝ)/(X n)^3)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hx _)]
  nlinarith only [hh, mul_le_mul_of_nonneg_right hp (rpow_nonneg hn'.le (49/50 : ℝ)),
    congrArg (fun s => s*ε) hpow]

private theorem prob_cover {n : ℕ} (P D B : Ω n → Prop) (h : ∀ G, P G → D G ∨ B G) :
    prob n P ≤ prob n D + prob n B := by
  classical
  let f (x : {G // P G}) : {G // D G} ⊕ {G // B G} :=
    if hd : D x.val then Sum.inl ⟨x.val, hd⟩
    else Sum.inr ⟨x.val, (h x.val x.property).resolve_left hd⟩
  have hf (x : {G // P G}) : Sum.elim Subtype.val Subtype.val (f x) = x.val := by
    dsimp only [f]; split_ifs <;> rfl
  have hi : Function.Injective f := fun x y he => Subtype.ext
    ((hf x).symm.trans ((congrArg (Sum.elim Subtype.val Subtype.val) he).trans (hf y)))
  have hcount := Nat.card_le_card_of_injective f hi
  rw [Nat.card_sum] at hcount
  dsimp only [prob]; rw [← add_div]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hcount

private theorem at_most_one (n : ℕ) (p : Ω n → Prop) : prob n p ≤ 1 := by
  rw [prob, div_le_one (Nat.cast_pos.mpr Nat.card_pos)]
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- **A chromatic minus cochromatic gap on the full sequence of orders.** There is an absolute
constant $c>0$ such that the proportion of labeled graphs $G$ on $n$ vertices satisfying
$\chi(G)-\zeta(G)\ge c n/(\log n)^3$ tends to one over all natural $n$. Both statistics are
computed in the same graph. The logarithm is natural.

Source: [S. Petkov, *A Full-Sequence Quantitative Gap Between the Chromatic and Cochromatic Numbers
of a Random Graph* (Main theorem)][petkov2026fullSequence]. Petkov obtains the rate with
coefficient $0.063$ for the independent-edge graph. The different rounded-profile and four-range
argument here gives an unspecified positive constant, not that coefficient or a summable
failure probability. -/
public theorem chromatic_cochromatic_gap_rate : ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
    (Nat.card {G : SimpleGraph (Fin n) // c * n / (log n)^3 ≤
      (G.chromaticNumber.toNat : ℝ) - G.cochromaticNumber.toNat} : ℝ) /
      Nat.card (SimpleGraph (Fin n))) atTop (𝓝 1) := by
  classical
  obtain ⟨β,hβ,hw⟩ := below_crossing_witness_probability
  let D (n : ℕ) (G : Ω n) := (β/2)*n/(log n)^3 ≤
    (G.chromaticNumber.toNat : ℝ) - G.cochromaticNumber.toNat
  let P (n : ℕ) (G : Ω n) := K n < G.chromaticNumber.toNat + 2*budget n
  have hP : Tendsto (fun n => prob n (P n)) atTop (𝓝 1) := chromatic_lower_two_phases
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ)^2)⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ⟨β/2,half_pos hβ,?_⟩
  change Tendsto (fun n => prob n (D n)) atTop (𝓝 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hP.sub hlim) tendsto_const_nhds _
    (Eventually.of_forall fun n => at_most_one n (D n))
  filter_upwards [hw,exposure_scales,negligible_scale (half_pos hβ),eventually_ge_atTop 2]
    with n hw hs herr hn
  obtain ⟨k,hgap,hprob⟩ := hw
  let μ := uniformOn (Set.univ : Set (Ω n))
  let f (G : Ω n) : ℝ := G.cochromaticNumber.toNat
  let m := ∫ G, f G ∂μ
  have hp : exp (-Q n) ≤ μ.real {G | f G ≤ k} := by
    rw [uniformGraph_real]
    simpa only [f,Nat.cast_le] using hprob
  obtain ⟨hmean,htail⟩ := cochromaticNumber_from_lower_probability (by omega : 0 < n) k (Q n)
    (rpow_nonneg (Nat.cast_nonneg _) _) hp
  let B (G : Ω n) := m + sqrt (4*n*X n) < f G
  have hb : prob n B ≤ ((n : ℝ)^2)⁻¹ := by
    dsimp only [prob]; rw [← uniformGraph_real n B]; exact htail
  have hcover := prob_cover (P n) (D n) B (fun G h => by
    by_cases hB : B G
    · exact Or.inr hB
    · apply Or.inl
      have hco : f G ≤ k + 4*scale n := by
        change m ≤ k + sqrt (2*n*(Q n+log 4)) at hmean
        have hco' := le_of_not_gt hB
        change f G ≤ m + sqrt (4*n*X n) at hco'
        linarith only [hco',hmean,hs]
      have hχ : (K n : ℝ) < (G.chromaticNumber.toNat : ℝ)+2*(budget n : ℝ) := by exact_mod_cast h
      change β*n/(X n)^3 ≤ (K n : ℝ)-k at hgap
      change 4*scale n + 2*(budget n : ℝ) ≤ β/2*(n/(X n)^3) at herr
      change (β/2)*n/(X n)^3 ≤ (G.chromaticNumber.toNat : ℝ)-f G
      rw [mul_div_assoc] at hgap
      rw [mul_div_assoc]
      linarith only [hco,hχ,hgap,herr])
  change prob n (P n) - ((n : ℝ)^2)⁻¹ ≤ prob n (D n)
  linarith only [hcover,hb]

/-- **Every fixed chromatic–cochromatic gap is exceeded with high probability.** For every
natural $C$, the fraction of labeled graphs on $n$ vertices whose chromatic number minus their
cochromatic number exceeds $C$ tends to one. Subtraction of the finite cardinal invariants
here is natural-number subtraction.

Source: [S. Petkov, *A Full-Sequence Quantitative Gap Between the Chromatic and Cochromatic Numbers
of a Random Graph* (Main theorem)][petkov2026fullSequence], for the
full-sequence quantitative bound; [ATLAS contributors, *Erdős Problem 625*
(fixed-threshold statement)][atlasErdos625]. The implication is proved here by comparing
the growing gap with the fixed threshold. -/
public theorem chromatic_cochromatic_gap_gt (C : ℕ) : Tendsto (fun n : ℕ =>
    (Nat.card {G : SimpleGraph (Fin n) // G.chromaticNumber.toNat - G.cochromaticNumber.toNat > C} :
      ℝ) / Nat.card (SimpleGraph (Fin n))) atTop (𝓝 1) := by
  classical
  obtain ⟨c,hc,hl⟩ := chromatic_cochromatic_gap_rate
  let na := tendsto_natCast_atTop_atTop (R := ℝ)
  have hsmall := na.eventually ((isLittleO_log_rpow_rpow_atTop (3 : ℝ)
    (by norm_num : (0 : ℝ) < 1)).bound (show 0 < c/((C : ℝ)+1) by positivity))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds _
    (Eventually.of_forall fun n => at_most_one n _)
  filter_upwards [hsmall,eventually_ge_atTop 2] with n hs hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx := log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)
  change ‖(log n)^(3 : ℝ)‖ ≤ c/((C : ℝ)+1)*‖(n : ℝ)^(1 : ℝ)‖ at hs
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,rpow_natCast,rpow_one,norm_eq_abs,
    abs_of_nonneg (pow_nonneg hx.le _),norm_eq_abs,abs_of_pos hn'] at hs
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hs
  have hC : (C : ℝ) < c*n/(log n)^3 := (lt_div_iff₀ (pow_pos hx 3)).mpr
    (by linarith only [hs,pow_pos hx 3])
  let f (x : {G : Ω n // c*n/(log n)^3 ≤ (G.chromaticNumber.toNat : ℝ)-G.cochromaticNumber.toNat}) :
      {G : Ω n // G.chromaticNumber.toNat - G.cochromaticNumber.toNat > C} := by
    refine ⟨x.val,?_⟩
    have h := (lt_sub_iff_add_lt).mp (hC.trans_le x.property)
    have hh : C + x.val.cochromaticNumber.toNat < x.val.chromaticNumber.toNat := by exact_mod_cast h
    omega
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : {G : Ω n //
      G.chromaticNumber.toNat - G.cochromaticNumber.toNat > C} => z.val) he)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf))
    (Nat.cast_nonneg _)

end SimpleGraph.BoundedColoring
