/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal.Cusp

@[expose] public section

namespace MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal

namespace Descent
open Filter
variable {B : ℝ} {p : Frame} {t : Triple}
variable {s : Spine}
variable {a j k x y : ℤ} {v w z : Pair}
open Finset
open MeasureTheory
namespace Smooth

open Average

noncomputable def rate (B t : ℝ) := Real.exp (t*Real.log B)/2
noncomputable def alpha (x : Space) := 2*x 0 + x 1 + x 2 + x 3
noncomputable def growth (B : ℝ) (x : Space) := Real.exp (alpha x * Real.log B / 4)
noncomputable def free (B : ℝ) (x : Space) := 3*B /
  baseWeight (rate B (x 0)) (rate B (x 1)) (rate B (x 2)) (rate B (x 3))
    (rate B (x 4)) (rate B (x 5))
open Classical in
noncomputable def cluster (B : ℝ) (x : Space) := (bases B).filter (fun s => x ∈ cell B s)

def inside (x : Space) := ∀ i, 0 < x i ∧ x i < 3

lemma rate_pos (B t : ℝ) : 0 < rate B t := by unfold rate; positivity

private lemma rate_lb {t : ℝ} (hB : 1 < B) (ht : 0 ≤ t) : 1/2 ≤ rate B t := by
  have h := Real.one_le_exp_iff.mpr (mul_nonneg ht (Real.log_pos hB).le)
  unfold rate; gcongr

private lemma growth_eq (B : ℝ) (x : Space) : growth B x ^ 4 =
    (2*rate B (x 0))^2*((2*rate B (x 1))*(2*rate B (x 2))*(2*rate B (x 3))) := by
  unfold growth alpha rate
  simp only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← Real.exp_nat_mul,← Real.exp_add]
  congr 1; push_cast; ring

open Classical in
private lemma coord_bounds (hs : s ∈ bases B) (i : Fin 6) : 1 ≤ (coords s i:ℝ) ∧ (coords s
    i:ℝ) ≤ 3*B := by
  obtain ⟨h,_⟩ := mem_filter.mp hs
  obtain ⟨⟨r,i',j,k,l,m,n⟩,ht,rfl⟩ := mem_image.mp h
  simp only [mem_product,mem_Icc,Int.le_floor] at ht
  have hr {z : ℤ} (h : 1 ≤ z ∧ (z:ℝ) ≤ 3*B) : 1 ≤ (z:ℝ) ∧ (z:ℝ) ≤ 3*B :=
    ⟨by exact_mod_cast h.1,h.2⟩
  apply hr
  fin_cases i <;> simp [coords] <;> tauto

variable {x : Space}

private lemma cell_seg (hB : 1 < B) (hs : s ∈ bases B) (i : Fin 6) :
    (Real.log (coords s i)/Real.log B ≤ x i ∧ x i ≤ (Real.log (coords s i)+Real.log 2)/Real.log B) ↔
    coords s i ∈ seg (rate B (x i)) := by
  have h := Real.log_pos hB
  have hc := zero_lt_one.trans_le (coord_bounds hs i).1
  rw [mem_seg,rate,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),div_le_iff₀ h,le_div_iff₀ h,
    div_le_iff₀ (by norm_num : (0:ℝ)<2),← Real.log_mul hc.ne' (by norm_num),
    Real.log_le_iff_le_exp hc, Real.le_log_iff_exp_le (by positivity), and_comm]

open Classical in
lemma in_cluster (hB : 1 < B) : s ∈ cluster B x ↔ s ∈ bases B ∧
    Local (rate B (x 0)) (rate B (x 1)) (rate B (x 2)) (rate B (x 3))
      (rate B (x 4)) (rate B (x 5)) s := by
  rw [cluster,mem_filter]
  apply and_congr_right; intro hs
  have he : x ∈ cell B s ↔ ∀ i, coords s i ∈ seg (rate B (x i)) := by
    simp only [cell,Set.mem_Icc,Pi.le_def,← forall_and]
    exact forall_congr' (cell_seg hB hs)
  rw [he]
  exact ⟨fun h => ⟨h 0,h 1,h 2,h 3,h 4,h 5⟩, by
    rintro ⟨h0,h1,h2,h3,h4,h5⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5⟩

open Classical in
lemma cluster_support (hB : 6 ≤ B) (hs : s ∈ cluster B x) (i : Fin 6) : 0 ≤ x i ∧ x i ≤ 2 := by
  obtain ⟨hb,hl,hu⟩ := mem_filter.mp hs
  have h := Real.log_pos (show 1 < B by linarith)
  obtain ⟨h1,h2⟩ := coord_bounds hb i
  refine ⟨le_trans (div_nonneg (Real.log_nonneg h1) h.le) (hl i), (hu i).trans ?_⟩
  change (Real.log (coords s i)+Real.log 2)/Real.log B ≤ 2
  rw [div_le_iff₀ h,← Real.log_mul (by linarith) (by norm_num)]
  have hh := Real.log_le_log (show 0 < (coords s i:ℝ)*2 by linarith)
    (show (coords s i:ℝ)*2 ≤ B^2 by nlinarith)
  rw [Real.log_pow] at hh; norm_num at hh; exact hh

lemma count_cluster (B : ℝ) (x : Space) : localCount B x =
    (∑ s ∈ cluster B x, mass B s)/B := by
  simp only [cluster,sum_filter,sum_div,localCount,Set.indicator, mass,ite_div,zero_div]

lemma block_exists (hB : 12288 ≤ B) (hlog : 1 ≤ Real.log B) (hs : s ∈ cluster B x) :
    Block B (rate B (x 0)) (rate B (x 1)) (rate B (x 2)) (rate B (x 3))
      (rate B (x 4)) (rate B (x 5)) (4 * Real.log B) (growth B x) (free B x) := by
  have h : 1 < B := by linarith
  have h0 := zero_lt_one.trans h
  have h1 := Real.log_pos h
  have he := cluster_support (by linarith) hs
  have hα : 0 ≤ alpha x := by unfold alpha; linarith [(he 0).1,(he 1).1,(he 2).1,(he 3).1]
  have lb (i : Fin 6) := rate_lb h (he i).1
  let W := baseWeight (rate B (x 0)) (rate B (x 1)) (rate B (x 2)) (rate B (x 3))
    (rate B (x 4)) (rate B (x 5))
  have hw : (1:ℝ)/2048 ≤ W := by
    unfold W baseWeight
    rw [show (1:ℝ)/2048 = (1/2:ℝ)^3*(1/2)^2*(1/2)^2*(1/2)^2*(1/2)*(1/2) by norm_num]
    have h0 := rate_pos B (x 0)
    have h1 := rate_pos B (x 1)
    have h2 := rate_pos B (x 2)
    have h3 := rate_pos B (x 3)
    have h4 := rate_pos B (x 4)
    have h5 := rate_pos B (x 5)
    gcongr <;> apply lb
  have hw' : 0 < W := by linarith
  have hu : 0 < free B x := div_pos (by positivity) hw'
  have gz {a : ℝ} (ha : 0 < a) (hb : 2*a ≤ B^2) : 1 + Real.log (2*a) ≤ 4*Real.log B := by
    have e := Real.log_le_log (by positivity) hb
    rw [Real.log_pow] at e; push_cast at e; linarith
  have aux (i : Fin 6) : 1+Real.log (2*rate B (x i)) ≤ 4*Real.log B := by
    apply gz (rate_pos _ _)
    unfold rate
    rw [mul_div_cancel₀ _
        (by norm_num : (2:ℝ)≠0),← Real.le_log_iff_exp_le (by positivity),Real.log_pow]
    push_cast; exact mul_le_mul_of_nonneg_right (he i).2 h1.le
  refine ⟨rate_pos _ _,rate_pos _ _,rate_pos _ _,rate_pos _ _,rate_pos _ _,rate_pos _ _,
    by linarith, Real.one_le_exp_iff.mpr (by positivity),hu,aux 4,aux 5,gz hu ?_,growth_eq B x,?_⟩
  · change 2*(3*B/W) ≤ B^2
    rw [← mul_div_assoc,div_le_iff₀ hw']
    nlinarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg B),mul_le_mul_of_nonneg_right hB h0.le]
  · exact mul_div_cancel₀ (3*B) hw'.ne'

private lemma tail_bound (hB : 12288 ≤ B) (hlog : 1 ≤ Real.log B) (w : ℕ) (x : Space)
    (S : Finset Spine) (hs : ∀ s ∈ S, s ∈ cluster B x ∧ (s.n : ℝ) ≤ free B x / 2 ^ w) :
    (∑ s ∈ S, mass B s) / B ≤ 110592000000 * ((rho^w)⁻¹ * (1/(rho-1)) +
      logConst * (4*Real.log B)^2/growth B x) := by
  rcases S.eq_empty_or_nonempty with he|⟨s,h⟩
  · rw [he,sum_empty,zero_div]
    have hr := rho_one
    have hr' := zero_lt_one.trans hr
    have hr'' := sub_pos.mpr hr
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold logConst growth; positivity
  · apply sum_shells (block_exists hB hlog (hs s h).1) (by linarith) w
    intro s hv
    obtain ⟨hb,f⟩ := (in_cluster (by linarith : 1 < B)).mp (hs s hv).1
    exact ⟨(mem_bases.mp hb).1,f,(hs s hv).2⟩

lemma cluster_free (hB : 1 < B) (hs : s ∈ cluster B x) : (s.n:ℝ) ≤ free B x := by
  obtain ⟨hb,f⟩ := (in_cluster hB).mp hs
  obtain ⟨g,hw⟩ := mem_bases.mp hb
  have h := weight_mono g (rate_pos _ _) (rate_pos _ _) (rate_pos _ _)
    (rate_pos _ _) (rate_pos _ _) (rate_pos _ _) f
  have hr := rate_pos B (x 0)
  have hi := rate_pos B (x 1)
  have hj := rate_pos B (x 2)
  have hk := rate_pos B (x 3)
  have hl := rate_pos B (x 4)
  have hm := rate_pos B (x 5)
  unfold free
  rw [le_div_iff₀ (by unfold baseWeight; positivity),mul_comm]
  exact h.1.trans hw

lemma simple_bound (hB : 12288 ≤ B) (hlog : 1 ≤ Real.log B) (x : Space) :
    localCount B x ≤ 110592000000 * (1/(rho-1) + logConst * (4*Real.log B)^2/growth B x) := by
  rw [count_cluster]
  simpa only [pow_zero,inv_one,one_mul] using
    tail_bound hB hlog 0 x (cluster B x) (fun s h
        => ⟨h,by simpa using cluster_free (by linarith) h⟩)

lemma guard_nonneg (x : Space) : 0 ≤ guard6 x := by
  apply prod_nonneg
  intro i _
  by_cases hi : x i ∈ Set.Ioo (0:ℝ) 3
  · rw [guard1,Set.indicator_of_mem hi]
    exact Real.rpow_nonneg hi.1.le _
  · rw [guard1,Set.indicator_of_notMem hi]

lemma guard_repr (hx : inside x) : guard6 x = (Real.sqrt (∏ i, x i))⁻¹ := by
  unfold guard6
  have he (i : Fin 6) : guard1 (x i) = (Real.sqrt (x i))⁻¹ := by
    rw [guard1,Set.indicator_of_mem (hx i : x i ∈ Set.Ioo (0:ℝ) 3),
      Real.rpow_neg (hx i).1.le, Real.sqrt_eq_rpow]
  simp_rw [he, prod_inv_distrib]
  congr 1
  symm
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (show 0 < ∏ i, Real.sqrt (x i) from
    prod_pos fun i _ => Real.sqrt_pos.mpr (hx i).1)).mpr
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => Real.mul_self_sqrt (hx i).1.le

lemma guard_est (hx : inside x) (hB : 1 ≤ Real.log B) :
    Real.sqrt (∏ i, x i) ≤ 27 ∧ Real.sqrt (∏ i, x i) * (4*Real.log B)^2 ≤ 3072 * growth B x := by
  have hα : 0 ≤ alpha x := by
    unfold alpha; linarith [(hx 0).1,(hx 1).1,(hx 2).1,(hx 3).1]
  have hm : Real.sqrt (∏ i, x i) ≤ 3 * alpha x ^ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    let e : Fin 6 → ℝ := ![alpha x,alpha x,alpha x,alpha x,3,3]
    apply le_trans (b := ∏ i, e i)
    · apply Finset.prod_le_prod₀ (fun i _ => (hx i).1.le)
      intro i _; fin_cases i <;> simp [e,alpha] <;>
        linarith [(hx 0).1,(hx 1).1,(hx 2).1,(hx 3).1,(hx 4).2,(hx 5).2]
    · simp [e,Fin.prod_univ_succ]; ring_nf; exact le_rfl
  constructor
  · rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, (Finset.prod_le_prod₀ (s := univ) (fun i _ => (hx i).1.le)
      (fun i _ => (hx i).2.le)).trans ?_⟩
    norm_num
  · have hlog := zero_lt_one.trans_le hB
    have ht : alpha x * Real.log B / 8 ≤ Real.exp (alpha x * Real.log B / 8) := by
      linarith [Real.add_one_le_exp (alpha x * Real.log B / 8)]
    calc
      _ ≤ 3 * alpha x ^ 2 * (4*Real.log B)^2 := by gcongr
      _ = 3072 * (alpha x * Real.log B / 8)^2 := by ring
      _ ≤ 3072 * Real.exp (alpha x * Real.log B / 8)^2 := by gcongr
      _ = _ := by rw [growth,← Real.exp_nat_mul]; congr 2; push_cast; ring

private lemma ae_avoid (f : Space → ℝ) (p : Space) (hne : f p ≠ 0)
    (ha : ∀ (r : ℝ) (x y z : Space), f (r • (x - y) + z) = r * (f x - f y) + f z) :
    ∀ᵐ x, f x ≠ 0 := by
  let A : AffineSubspace ℝ Space := {
    carrier := {x | f x = 0}
    smul_vsub_vadd_mem' := by
      intro r x y z hx hy hz
      change f (r • (x-y)+z) = 0
      change f x = 0 at hx
      change f y = 0 at hy
      change f z = 0 at hz
      rw [ha,hx,hy,hz]; ring }
  have hn : A ≠ ⊤ := fun he => hne (show p ∈ A by rw [he]; trivial)
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_affineSubspace volume A hn

def generic (x : Space) : Prop := (∀ i, x i ≠ 0) ∧ lastExp x ≠ 0 ∧
    x 1 + 2*x 4 ≠ qExp x ∧ x 2 + 2*x 5 ≠ qExp x ∧ x 3 + 2*lastExp x ≠ qExp x

lemma ae_generic : ∀ᵐ x : Space, generic x := by
  have h0 : ∀ᵐ x : Space, ∀ i, x i ≠ 0 := ae_all_iff.mpr fun i =>
    ae_avoid (fun x => x i) (fun _ => 1) one_ne_zero (by intros; simp)
  have hn := ae_avoid lastExp 0 (by norm_num [lastExp]) (by intros; simp [lastExp]; ring)
  have ha := ae_avoid (fun x => x 1 + 2*x 4 - qExp
      x) 0 (by norm_num [qExp]) (by intros; simp [qExp]; ring)
  have hb := ae_avoid (fun x => x 2 + 2*x 5 - qExp
      x) 0 (by norm_num [qExp]) (by intros; simp [qExp]; ring)
  have hc := ae_avoid (fun x => x 3 + 2*lastExp x - qExp x) 0 (by norm_num [qExp,lastExp])
    (by intros; simp [qExp,lastExp]; ring)
  filter_upwards [h0,hn,ha,hb,hc] with x h0 hn ha hb hc
  exact ⟨h0,hn,sub_ne_zero.mp ha,sub_ne_zero.mp hb,sub_ne_zero.mp hc⟩

noncomputable def bulkSet (w : ℕ) (B : ℝ) (x : Space) :=
  (cluster B x).filter fun s => free B x / 2^w < (s.n:ℝ)

noncomputable def bulk (w : ℕ) (B : ℝ) (x : Space) :=
  (∑ s ∈ bulkSet w B x, mass B s) / B

lemma log_free (hB : 1 < B) (x : Space) : Real.log (free B x) =
    Real.log 3 + 11*Real.log 2 + lastExp x * Real.log B := by
  have h0 := zero_lt_one.trans hB
  simp only [free,baseWeight,rate]
  rw [Real.log_div (by positivity) (by positivity)]
  simp only [Real.log_mul (by positivity : (3:ℝ) ≠ 0) h0.ne']
  repeat' first
    | rw [Real.log_mul (by positivity) (by positivity)]
    | rw [Real.log_pow]
    | rw [Real.log_div (by positivity) (by positivity)]
    | rw [Real.log_exp]
  unfold lastExp; push_cast; ring

private lemma coeff_log_le {d a t : ℤ} (hd : 0 < d) (ha : 0 < a) (ht : t ≠ 0)
    (h : |((d * (a * t) : ℤ) : ℝ)| ≤ B) : Real.log (d:ℝ) + Real.log (a:ℝ) ≤ Real.log B := by
  have ht' : (1:ℝ) ≤ |(t:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |t| from abs_pos.mpr ht)
  rw [Int.cast_mul,Int.cast_mul,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (d:ℝ)),
    abs_of_pos (by positivity : 0 < (a:ℝ)),← mul_assoc] at h
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) ((le_mul_of_one_le_right (by positivity) ht').trans h)

open Classical in
private lemma bulk_constraints {w : ℕ} (hb : 6 ≤ B) (hs : s ∈ bulkSet w B x)
    (hf : (patch B s.frame).Nonempty) :
    (∀ i, 0 ≤ x i) ∧
    (-lastExp x)*Real.log B ≤ Real.log 3 + 11*Real.log 2 ∧
    (x 1 + 2*x 4 - qExp x)*Real.log B ≤ 8*Real.log 2 ∧
    (x 2 + 2*x 5 - qExp x)*Real.log B ≤ 8*Real.log 2 ∧
    (x 3 + 2*lastExp x - qExp x)*Real.log B ≤
      6*Real.log 2 + 2*w*Real.log 2 - 2*(Real.log 3 + 11*Real.log 2) := by
  have hB : 1 < B := by linarith
  have h0 := zero_lt_one.trans hB
  obtain ⟨h,hw⟩ := mem_filter.mp hs
  have he := cluster_support hb h
  have hu := cluster_free hB h
  obtain ⟨hs,hx⟩ := mem_filter.mp h
  have g := (mem_bases.mp hs).1
  have hn : (1:ℝ) ≤ s.n := by exact_mod_cast (show 1 ≤ s.n from g.hn)
  have h1 := Real.log_nonneg (hn.trans hu)
  have h2 := Real.log_le_log (div_pos (zero_lt_one.trans_le (hn.trans hu))
    (by positivity : 0 < (2:ℝ)^w)) hw.le
  rw [Real.log_div (by linarith) (by positivity),Real.log_pow,log_free hB] at h2
  rw [log_free hB] at h1
  have hbnd (i) := (le_div_iff₀ (Real.log_pos hB)).mp (hx.2 i)
  have hr := hbnd 0
  have hi := hbnd 1
  have hj := hbnd 2
  have hk := hbnd 3
  have hl := hbnd 4
  have hm := hbnd 5
  simp [coords] at hr hi hj hk hl hm
  obtain ⟨v,hv⟩ := hf
  have f : Fiber B s.frame (liftPair s.frame v) := (mem_filter.mp hv).2
  obtain ⟨huv,hw'⟩ := mul_ne_zero_iff.mp f.nz
  obtain ⟨hu',hv'⟩ := mul_ne_zero_iff.mp huv
  have ha := coeff_log_le g.valid.hd g.valid.ha hu' (f.ht 1)
  have hb' := coeff_log_le g.valid.hd g.valid.hb hv' (f.ht 2)
  have hc := coeff_log_le g.valid.hd g.valid.hc hw' (f.ht 3)
  have ⟨hR,hI,hJ,hK,hL,hM,hN,_,_,_,_⟩ := g
  simp only [Spine.frame,Int.cast_mul,Int.cast_pow] at ha hb' hc
  have hD : Real.log ((s.r:ℝ)^2*(s.i*s.j*s.k:ℝ)) =
      2*Real.log s.r+Real.log s.i+Real.log s.j+Real.log s.k := by
    repeat' first | rw [Real.log_mul (by positivity) (by positivity)] | rw [Real.log_pow]
    push_cast; ring
  rw [hD, Real.log_mul (by positivity) (by positivity), Real.log_pow] at ha hb' hc
  push_cast at ha hb' hc
  refine ⟨fun i => (he i).1,by linarith,?_,?_,?_⟩
  · unfold qExp; linarith only [hr,hi,hj,hk,hl,ha]
  · unfold qExp; linarith only [hr,hi,hj,hk,hm,hb']
  · unfold qExp; linarith only [hr,hi,hj,hk,h2,hc]

lemma bulk_outside (hg : generic x) (hx : x ∉ chamber) (w : ℕ) :
    ∀ᶠ B in atTop, bulk w B x = 0 := by
  have aux (a c : ℝ) : ∀ᶠ B in atTop, a*Real.log B ≤ c → a ≤ 0 := by
    rcases le_or_gt a 0 with h|h
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (c/a))] with B hb
    rw [div_lt_iff₀ h,mul_comm] at hb
    exact fun h' => False.elim (hb.not_ge h')
  filter_upwards [eventually_ge_atTop (6:ℝ),aux (-lastExp x) (Real.log 3+11*Real.log 2),
    aux (x 1 + 2*x 4 - qExp x) (8*Real.log 2),aux (x 2 + 2*x 5 - qExp x) (8*Real.log 2),
    aux (x 3 + 2*lastExp x - qExp x) (6*Real.log 2+2*w*Real.log 2-2*(Real.log 3+11*Real.log 2))]
    with B hb hn ha h₂ hc
  unfold bulk
  rw [sum_eq_zero,zero_div]
  intro s hs
  rcases (patch B s.frame).eq_empty_or_nonempty with he|h
  · simp [mass,he]
  obtain ⟨hp,h1,h2,h3,h4⟩ := bulk_constraints hb hs h
  obtain ⟨e,f,g,j,k⟩ := hg
  exact False.elim (hx ⟨fun i => (hp i).lt_of_ne (e i).symm,
    lt_of_le_of_ne (by linarith [hn h1]) f.symm,
    (sub_nonpos.mp (ha h2)).lt_of_ne g,(sub_nonpos.mp (h₂ h3)).lt_of_ne j,
    (sub_nonpos.mp (hc h4)).lt_of_ne k⟩)

lemma positive_alpha (hx : ∀ i, 0 < x i) : 0 < alpha x := by
  unfold alpha; linarith [hx 0,hx 1,hx 2,hx 3]

noncomputable def loss (B : ℝ) (x : Space) := logConst * (4*Real.log B)^2/growth B x

lemma loss_small (hx : 0 < alpha x) : Tendsto (fun B => loss B x) atTop (nhds 0) := by
  have hu : Tendsto (fun B => alpha x * Real.log B / 4) atTop atTop :=
    (Real.tendsto_log_atTop.const_mul_atTop hx).atTop_div_const (by norm_num)
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hu).const_mul
    (logConst * (16/alpha x)^2)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with B
  dsimp [Function.comp_apply,loss,growth]
  rw [Real.exp_neg]; field_simp; ring

lemma bulk_sandwich (hb : 12288 ≤ B) (hlog : 1 ≤ Real.log B) (w : ℕ) (x : Space) :
    bulk w B x ≤ localCount B x ∧ localCount B x ≤ bulk w B x +
      110592000000 * ((rho^w)⁻¹ * (1/(rho-1)) + loss B x) := by
  rw [count_cluster]
  unfold bulk
  have hB : 0 < B := by linarith
  refine ⟨div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => Nat.cast_nonneg _)) hB.le,?_⟩
  let f := fun s : Spine => free B x / 2^w < (s.n:ℝ)
  have he := sum_filter_add_sum_filter_not (cluster B x) f (mass B)
  rw [← he,add_div]
  exact add_le_add le_rfl (tail_bound hb hlog w x _ (fun _ h =>
    ⟨(mem_filter.mp h).1, le_of_not_gt (mem_filter.mp h).2⟩))

open Classical in
lemma bulk_mono {u v : ℕ} (hu : u ≤ v) (hB : 1 < B) : bulk u B x ≤ bulk v B x := by
  have h := zero_lt_one.trans hB
  refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => Nat.cast_nonneg _)) h.le
  intro s hs
  obtain ⟨hv,hf⟩ := mem_filter.mp hs
  have hn := (mem_bases.mp (mem_filter.mp hv).1).1.hn
  have hfree := (show (0:ℝ) ≤ s.n by positivity).trans (cluster_free hB hv)
  exact mem_filter.mpr ⟨hv,lt_of_le_of_lt (div_le_div_of_nonneg_left hfree
    (by positivity) (pow_le_pow_right₀ (by norm_num) hu)) hf⟩

lemma from_bulk (hx : 0 < alpha x) (c : ℕ → ℝ) (C : ℝ) (hc : Tendsto c atTop (nhds C))
    (hb : ∀ n, Tendsto (fun B => bulk (n + 20) B x) atTop (nhds (c n))) :
    Tendsto (fun B => localCount B x) atTop (nhds C) := by
  have hrho := rho_one
  have he : Tendsto (fun n : ℕ => (rho^(n+20))⁻¹) atTop (nhds 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt hrho).inv_tendsto_atTop.comp (tendsto_add_atTop_nat 20)
  have hu := hc.add ((he.mul_const (1/(rho-1))).const_mul 110592000000)
  rw [zero_mul,mul_zero,add_zero] at hu
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨n,hn⟩ := (hc.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (12288:ℝ), Real.tendsto_log_atTop.eventually
        (eventually_ge_atTop 1),
      (hb n).eventually (lt_mem_nhds hn)] with B hb hl ht
    exact lt_of_lt_of_le ht (bulk_sandwich hb hl (n+20) x).1
  · intro a ha
    obtain ⟨n,hn⟩ := (hu.eventually (gt_mem_nhds ha)).exists
    have h := (hb n).add (((loss_small hx).const_add ((rho^(n+20))⁻¹ * (1/(rho-1)))).const_mul
        110592000000)
    rw [add_zero] at h
    filter_upwards [eventually_ge_atTop (12288:ℝ), Real.tendsto_log_atTop.eventually
        (eventually_ge_atTop 1),
      h.eventually (gt_mem_nhds hn)] with B hb hl ht
    exact lt_of_le_of_lt (bulk_sandwich hb hl (n+20) x).2 ht

namespace Sieve
open Grid
variable {b c q : ℤ} {X Y T : ℝ}

private lemma mesh.swap (hm : Grid.mesh a b c X Y) : Grid.mesh a c b Y X := by
  obtain ⟨v,w,hv,hw,hy,hz,hne⟩ := hm
  refine ⟨v.swap,w.swap,?_,?_,⟨hy.2,hy.1⟩,⟨hz.2,hz.1⟩,?_⟩
  · simpa [lin,add_comm] using hv
  · simpa [lin,add_comm] using hw
  · rw [show det v.swap w.swap = -det v w by dsimp [det]; ring]; exact neg_ne_zero.mpr hne

private lemma slice_swap {s t : ℝ} :
    (slice a b c q (rect s t X Y)).card ≤ (slice a c b q (rect t s Y X)).card := by
  apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
  intro v hv
  obtain ⟨h,hd⟩ := mem_filter.mp hv
  obtain ⟨hx,hy⟩ := mem_product.mp h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,by simpa [lin,add_comm] using hd⟩

private lemma full_count {s t : ℝ} (ha : 0 < a) (hb : IsRelPrime a b) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hm : Grid.mesh a b c X Y) (r : ℤ) :
    ((slice a b c r (rect s t X Y)).card:ℝ) ≤ 36*X*Y/a := by
  have hx := zero_lt_one.trans_le hX
  have hy := zero_lt_one.trans_le hY
  let R := rect s t X Y
  let W := rect (s-2*X) (t-2*Y) (X+2*(2*X)) (Y+2*(2*Y))
  have hh := (count_transport (S := R) (T := W) ha (Grid.mesh.cover hm hb)
    (fun _ hv _ hw => expand_rect hv hw) r).1
  apply (le_div_iff₀ (by positivity : (0:ℝ)<a)).mpr
  have hh' : ((slice a b c r R).card:ℝ)*a ≤ (W.card:ℝ) := by exact_mod_cast hh
  apply (hh'.trans (rect_bounds (by linarith) (by linarith)).2).trans
  calc
    _ ≤ 6*X * (6*Y) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

private lemma small_embed {e f g : ℤ} (hf : 0 < f) (hg : 0 < g) :
    (small (a*e) (b*f) (c*g) (X/f/T) (Y/g/T)).card ≤ (small a b c (X/T) (Y/T)).card := by
  apply card_le_card_of_injOn (fun v => (f*v.1,g*v.2))
  · intro v hv
    obtain ⟨⟨hx,hy⟩,hd⟩ := mem_small.mp hv
    apply mem_small.mpr
    refine ⟨⟨?_,?_⟩,?_⟩
    · change |((f*v.1:ℤ):ℝ)| ≤ _
      rw [Int.cast_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<f)]
      apply (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ)≤f)).trans
      apply le_of_eq; field_simp
    · change |((g*v.2:ℤ):ℝ)| ≤ _
      rw [Int.cast_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<g)]
      apply (mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ)≤g)).trans
      apply le_of_eq; field_simp
    · convert (dvd_mul_right a e).trans hd using 1
      dsimp [lin]; ring
  · intro v _ w _ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext (mul_left_cancel₀ hf.ne' h₁) (mul_left_cancel₀ hg.ne' h₂)

noncomputable def boxPairs (a b c q : ℤ) (X Y : ℝ) :=
  slice a b c q (rect (-X/2) (-Y/2) X Y)

private lemma boxPairs_card {e f g : ℤ} (ha : 0 < a) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hc : IsRelPrime (a * e) (b * f) ∨ IsRelPrime (a * e) (c * g))
    (hx : (f : ℝ) ≤ X) (hy : (g : ℝ) ≤ Y) (ht : 1 ≤ T) :
    ((boxPairs (a*e) (b*f) (c*g) q (X/f) (Y/g)).card:ℝ) ≤
      36*X*Y/(a:ℝ)/(e*f*g:ℝ) + 4*T*(small a b c (X/T) (Y/T)).card := by
  have hT := zero_lt_one.trans_le ht
  have hX := (one_le_div (by positivity : 0 < (f:ℝ))).mpr hx
  have hY := (one_le_div (by positivity : 0 < (g:ℝ))).mpr hy
  by_cases hm : Grid.mesh (a*e) (b*f) (c*g) (X/f) (Y/g)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    unfold boxPairs
    rcases hc with u|v
    · apply (full_count (mul_pos ha he) u hX hY hm q).trans
      apply le_of_eq; push_cast; field_simp
    · apply (Nat.cast_le.mpr slice_swap).trans
      apply (full_count (mul_pos ha he) v hY hX (mesh.swap hm) q).trans
      apply le_of_eq; push_cast; field_simp
  · have hx' := zero_lt_one.trans_le hX
    have hy' := zero_lt_one.trans_le hY
    have h : ¬Grid.mesh (a*e) (b*f) (c*g) (X/f/1) (Y/g/1) := by simpa using hm
    have h1 := (show (0:ℝ)<f by positivity).trans_le hx
    have h2 := (show (0:ℝ)<g by positivity).trans_le hy
    apply le_add_of_nonneg_of_le (by positivity)
    apply (thin_bound hx' hy' zero_lt_one ht h q).trans
    exact mul_le_mul (by linarith) (Nat.cast_le.mpr (small_embed hf hg)) (by positivity)
      (by positivity)

private lemma divisible_count {e f g : ℤ} (ha : 0 < a) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hc : IsRelPrime (a * e) (b * f) ∨ IsRelPrime (a * e) (c * g))
    (hx : 0 < X) (hy : 0 < Y) (ht : 1 ≤ T) (S : Finset Pair)
    (h : ∀ v ∈ S, v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ near (X / 2) (Y / 2) v ∧
      a * e ∣ lin b c v - q ∧ f ∣ v.1 ∧ g ∣ v.2) :
    (S.card:ℝ) ≤ 36*X*Y/(a:ℝ)/(e*f*g:ℝ) + 4*T*(small a b c (X/T) (Y/T)).card := by
  have ht' := zero_lt_one.trans_le ht
  rcases S.eq_empty_or_nonempty with he'|⟨z,hz⟩
  · rw [he',card_empty,Nat.cast_zero]; positivity
  have coord {p u : ℤ} {U : ℝ} (hp : 0 < p) (hu : u ≠ 0) (h : |(u:ℝ)| ≤ U/2) (hd : p ∣ u) :
      (p:ℝ) ≤ U ∧ u/p ∈ band (-(U/p)/2) (U/p) := by
    have hp' : (0:ℝ)<p := by exact_mod_cast hp
    have h1 : (p:ℝ) ≤ |(u:ℝ)| := by
      exact_mod_cast Int.le_of_dvd (abs_pos.mpr hu) ((dvd_abs _ _).mpr hd)
    have h2 : |((u/p:ℤ):ℝ)| ≤ U/p/2 := by
      rw [Int.cast_div_charZero hd,abs_div,abs_of_pos hp']
      apply (div_le_div_of_nonneg_right h hp'.le).trans
      exact le_of_eq (by ring)
    rw [abs_le] at h2
    exact ⟨by linarith,mem_band.mpr (by constructor <;> linarith)⟩
  obtain ⟨hz1,hz2,⟨hx',hy'⟩,_,hd1,hd2⟩ := h z hz
  apply le_trans _ (boxPairs_card (q := q) ha he hf hg hc (coord hf hz1 hx' hd1).1
    (coord hg hz2 hy' hd2).1 ht)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun v => (v.1/f,v.2/g))
  · intro v hv
    obtain ⟨hu,hv,⟨hm,hn⟩,hd,fx,gy⟩ := h v hv
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(coord hf hu hm fx).2,(coord hg hv hn gy).2⟩,?_⟩
    dsimp [lin]; rw [mul_assoc b,mul_assoc c,Int.mul_ediv_cancel_of_dvd
        fx,Int.mul_ediv_cancel_of_dvd gy]
    exact hd
  · intro v hv w hw h'
    obtain ⟨h1,h2⟩ := Prod.mk.inj h'
    obtain ⟨_,_,_,_,hv1,hv2⟩ := h v hv
    obtain ⟨_,_,_,_,hw1,hw2⟩ := h w hw
    have e1 := congrArg (f * ·) h1
    have e2 := congrArg (g * ·) h2
    rw [Int.mul_ediv_cancel_of_dvd hv1,Int.mul_ediv_cancel_of_dvd hw1] at e1
    rw [Int.mul_ediv_cancel_of_dvd hv2,Int.mul_ediv_cancel_of_dvd hw2] at e2
    exact Prod.ext e1 e2

private lemma prime_component_bound (hp : Valid p) {l : ℤ} (hl : 0 < l) (hlp : Prime l)
    (hx : 0 < X) (hy : 0 < Y) (ht : 1 ≤ T) (S : Finset Pair)
    (h : ∀ v ∈ S, v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ near (X / 2) (Y / 2) v ∧
      sol p.a p.b p.c p.q v ∧ (p.a * l ∣ lin p.b p.c v - p.q ∨ l ∣ v.1 ∨ l ∣ v.2)) :
    (S.card:ℝ) ≤ 3*(36*X*Y/p.a/l + 4*T*(small p.a p.b p.c (X/T) (Y/T)).card) := by
  classical
  have hco : IsRelPrime (p.a*l) (p.b*1) ∨ IsRelPrime (p.a*l) (p.c*1) := by
    rw [mul_one,mul_one]
    by_cases h : l ∣ p.b
    · exact Or.inr (hp.ac.mul_left (hp.bc.of_dvd_left h))
    · exact Or.inl (hp.ab.mul_left (hlp.irreducible.isRelPrime_iff_not_dvd.mpr h))
  let P := fun v : Pair => p.a*l ∣ lin p.b p.c v - p.q
  let Q := fun v : Pair => l ∣ v.1
  let R := fun v : Pair => l ∣ v.2
  have hs : S ⊆ (S.filter P) ∪ (S.filter Q) ∪ (S.filter R) := by
    intro v hv
    have hv' : P v ∨ Q v ∨ R v := (h v hv).2.2.2.2
    simp only [mem_union,mem_filter,hv,true_and,or_assoc]; exact hv'
  have hb := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have he := divisible_count (q := p.q) hp.ha hl zero_lt_one zero_lt_one hco hx hy ht
    (S.filter P) (by
      intro v hv
      obtain ⟨hv,hp⟩ := mem_filter.mp hv
      obtain ⟨h1,h2,h3,_⟩ := h v hv
      exact ⟨h1,h2,h3,hp,one_dvd _,one_dvd _⟩)
  have hf := divisible_count (q := p.q) (b := p.b) (c := p.c) hp.ha zero_lt_one hl zero_lt_one
    (Or.inr (by simpa using hp.ac)) hx hy ht (S.filter Q) (by
      intro v hv
      obtain ⟨hv,hp⟩ := mem_filter.mp hv
      obtain ⟨h1,h2,h3,h4,_⟩ := h v hv
      exact ⟨h1,h2,h3,by rw [mul_one]; exact h4,hp,one_dvd _⟩)
  have hg := divisible_count (q := p.q) (b := p.b) (c := p.c) hp.ha zero_lt_one zero_lt_one hl
    (Or.inl (by simpa using hp.ab)) hx hy ht (S.filter R) (by
      intro v hv
      obtain ⟨hv,hp⟩ := mem_filter.mp hv
      obtain ⟨h1,h2,h3,h4,_⟩ := h v hv
      exact ⟨h1,h2,h3,by rw [mul_one]; exact h4,one_dvd _,hp⟩)
  simp only [Int.cast_one,one_mul,mul_one] at he hf hg
  have hb' : (S.card:ℝ) ≤ ((S.filter P).card:ℝ)+(S.filter Q).card+(S.filter
      R).card := by exact_mod_cast hb
  linarith only [hb',he,hf,hg]

def rel (D : ℕ) (a b : ℤ) : Prop := ∀ l : ℕ, l.Prime → l ≤ D → (l:ℤ) ∣ a → ¬(l:ℤ) ∣ b

lemma rel_of (D : ℕ) (h : IsRelPrime a b) : rel D a b := by
  intro l hl _ ha hb
  exact (Int.prime_iff_natAbs_prime.mpr
      (by simpa using hl : (l:ℤ).natAbs.Prime)).not_isUnit (h ha hb)

lemma rel_bad {D : ℕ} (ha : 0 < a) (h : rel D a b) (hn : ¬IsRelPrime a b) :
    ∃ l : ℕ, l.Prime ∧ D < l ∧ (l:ℤ) ∣ a ∧ (l:ℤ) ∣ b := by
  have hne : (gcd a b).natAbs ≠ 1 := by
    intro he
    apply hn
    have eg : gcd a b = 1 := by have := gcd_pos (y := b) ha.ne'; omega
    intro e h1 h2
    exact isUnit_iff_dvd_one.mpr (eg ▸ dvd_gcd h1 h2 : e ∣ (1:ℤ))
  obtain ⟨l,hl,hg⟩ := Nat.exists_prime_and_dvd hne
  have h' := Int.natCast_dvd.mpr hg
  have h1 := h'.trans (gcd_dvd_left a b)
  have h2 := h'.trans (gcd_dvd_right a b)
  exact ⟨l,hl,lt_of_not_ge fun hv => h l hl hv h1 h2,h1,h2⟩

structure Screen (D : ℕ) (B : ℝ) (p : Frame) (t : Triple) : Prop where
  lin : p.a*t.u + p.b*t.v + p.c*t.w = p.q
  nz : t.u*t.v*t.w ≠ 0
  cop : rel D p.d (t.u*t.v*t.w)
  ca : rel D p.a (t.v*t.w)
  cb : rel D p.b (t.u*t.w)
  cc : rel D p.c (t.u*t.v)
  ht : ∀ i, (|(vect p t) i| : ℝ) ≤ B

def large (D : ℕ) (q : ℤ) := q.natAbs.primeFactors.filter (fun l => D < l)

variable {D : ℕ}

private lemma Screen.exception (hp : Valid p) (ht : Screen D B p t) (hf : ¬Fiber B p t) :
    ∃ l ∈ large D p.q, (l:ℤ) ∣ t.u*t.v*t.w := by
  have get {x y : ℤ} (hx : 0 < x) (hd : x ∣ p.q^2) (hy : y ∣ t.u*t.v*t.w)
      (h : rel D x y) (hn : ¬IsRelPrime x y) : ∃ l ∈ large D p.q, (l:ℤ) ∣ t.u*t.v*t.w := by
    obtain ⟨l,hl,hD,ha,hb⟩ := rel_bad hx h hn
    have hlp : Prime (l:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hq : (l:ℤ) ∣ p.q := hlp.dvd_of_dvd_pow (ha.trans hd)
    exact ⟨l,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hl,Int.natCast_dvd.mp hq,
      Int.natAbs_ne_zero.mpr hp.hq.ne'⟩,hD⟩,hb.trans hy⟩
  by_cases h : IsRelPrime p.d (t.u*t.v*t.w)
  · by_cases ha : IsRelPrime p.a (t.v*t.w)
    · by_cases hb : IsRelPrime p.b (t.u*t.w)
      · apply get hp.hc _ (dvd_mul_right _ _) ht.cc
          (fun hc => hf ⟨ht.lin,ht.nz,h,ha,hb,hc,ht.ht⟩)
        rw [hp.key]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      · refine get hp.hb ?_ ?_ ht.cb hb
        · rw [hp.key]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
        · rw [mul_right_comm]; exact dvd_mul_right _ _
    · refine get hp.ha ?_ ?_ ht.ca ha
      · rw [hp.key]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      · rw [mul_assoc]; exact dvd_mul_left _ _
  · exact get hp.hd (by rw [hp.key]; exact dvd_mul_right _ _) dvd_rfl ht.cop h

open Classical in
noncomputable def relaxed (D : ℕ) (B : ℝ) (p : Frame) :=
  (boxPairs p.a p.b p.c p.q (2*B) (2*B)).filter (fun v => Screen D B p (liftPair p v))

open Classical in
lemma patch_sub (D : ℕ) (B : ℝ) (p : Frame) : patch B p ⊆ relaxed D B p := by
  intro v hv
  obtain ⟨h,f⟩ := mem_filter.mp hv
  change Fiber B p (liftPair p v) at f
  refine mem_filter.mpr ⟨?_,⟨f.lin,f.nz,rel_of D f.cop,rel_of D f.ca,rel_of D f.cb,
    rel_of D f.cc,f.ht⟩⟩
  unfold boxPairs; rw [show -(2*B)/2 = -B by ring]; exact h

def caught (p : Frame) (l : ℕ) (v : Pair) :=
  p.a*l ∣ lin p.b p.c v - p.q ∨ (l:ℤ) ∣ v.1 ∨ (l:ℤ) ∣ v.2

open Classical in
private lemma caught_big (hp : Valid p) (hv : v ∈ relaxed D B p) (hf : v ∉ patch B p) :
    ∃ l ∈ large D p.q, caught p l v := by
  obtain ⟨h,f⟩ := mem_filter.mp hv
  change Screen D B p (liftPair p v) at f
  have hnf : ¬Fiber B p (liftPair p v) := fun g => hf (by
    apply mem_filter.mpr; refine ⟨?_,g⟩
    unfold boxPairs at h; rw [show -(2*B)/2 = -B by ring] at h; exact h)
  obtain ⟨l,hl,hd⟩ := f.exception hp hnf
  have hl' : Prime (l:ℤ) := Int.prime_iff_natAbs_prime.mpr (by
    simpa using (Nat.mem_primeFactors.mp (mem_filter.mp hl).1).1)
  refine ⟨l,hl,?_⟩
  rcases hl'.dvd_or_dvd hd with h|h
  · rcases hl'.dvd_or_dvd h with hu|hv
    · left
      have he : lin p.b p.c v - p.q = -(p.a*(liftPair p v).u) := by
        change p.b*(liftPair p v).v + p.c*(liftPair p v).w - p.q = _
        linarith [f.lin]
      rw [he,dvd_neg]; exact mul_dvd_mul_left _ hu
    · exact Or.inr (Or.inl hv)
  · exact Or.inr (Or.inr h)

noncomputable def recip (D : ℕ) (q : ℤ) := ∑ l ∈ large D q, ((l:ℝ)⁻¹)

open Classical in
theorem sieve_cost (hp : Valid p) (D : ℕ) (hx : 0 < X) (hy : 0 < Y) (ht : 1 ≤ T)
    (hw : ∀ v ∈ relaxed D B p, near (X / 2) (Y / 2) v) :
    ((relaxed D B p).card:ℝ) - (patch B p).card ≤ 108*X*Y/p.a*recip D p.q +
      (large D p.q).card * (12*T*(small p.a p.b p.c (X/T) (Y/T)).card) := by
  let S := relaxed D B p
  let F (l : ℕ) := S.filter (caught p l)
  have hs : S \ patch B p ⊆ (large D p.q).biUnion F := by
    intro v hv
    obtain ⟨h,h'⟩ := mem_sdiff.mp hv
    obtain ⟨l,hl,hc⟩ := caught_big hp h h'
    exact mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨h,hc⟩⟩
  have hh := (card_le_card hs).trans card_biUnion_le
  rw [card_sdiff_of_subset (patch_sub D B p)] at hh
  have hle : (S.card:ℝ) - (patch B p).card ≤ ∑ l ∈ large D p.q, ((F l).card:ℝ) := by
    rw [← Nat.cast_sub (card_le_card (patch_sub D B p))]
    exact_mod_cast hh
  apply hle.trans
  unfold recip
  rw [mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro l hl
  have hl' := (Nat.mem_primeFactors.mp (mem_filter.mp hl).1).1
  have hlp : Prime (l:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl')
  apply le_trans (prime_component_bound hp (by exact_mod_cast hl'.pos) hlp hx hy ht (F l) ?_)
  · apply le_of_eq; push_cast; simp only [div_eq_mul_inv]; ring
  · intro v hv
    obtain ⟨hv,hc⟩ := mem_filter.mp hv
    obtain ⟨hb,hf⟩ := mem_filter.mp hv
    have hn : (liftPair p v).u*v.1*v.2 ≠ 0 := hf.nz
    exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2, (mul_ne_zero_iff.mp hn).2,hw v hv,
      (mem_filter.mp hb).2,hc⟩

lemma large_card (D : ℕ) (hq : 0 < q) :
    ((large D q).card:ℝ) ≤ Real.log q / Real.log 2 := by
  have hq' : 0 < q.natAbs := Int.natAbs_pos.mpr hq.ne'
  have hp : (2:ℕ)^q.natAbs.primeFactors.card ≤ q.natAbs := by
    apply le_trans _ (Nat.le_of_dvd hq' (Nat.prod_primeFactors_dvd _))
    rw [← prod_const]
    exact Finset.prod_le_prod fun i hi => (Nat.mem_primeFactors.mp hi).1.two_le
  have h : (2:ℝ)^q.natAbs.primeFactors.card ≤ q := by
    have hh : (2:ℝ)^q.natAbs.primeFactors.card ≤ (q.natAbs:ℝ) := by exact_mod_cast hp
    rwa [Nat.cast_natAbs,abs_of_pos hq] at hh
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h'
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    ((le_div_iff₀ (Real.log_pos (by norm_num))).mpr h')

lemma recip_nn (D : ℕ) (x : ℤ) : 0 ≤ recip D x := by unfold recip; positivity

private lemma recip_mul {a b : ℤ} (D : ℕ) : recip D (a*b) ≤ recip D a + recip D b := by
  have hs : large D (a*b) ⊆ large D a ∪ large D b := by
    intro i hi
    obtain ⟨h,hD⟩ := mem_filter.mp hi
    obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp h
    rw [Int.natAbs_mul] at hd hn
    rcases hp.dvd_mul.mp hd with h1|h1
    · exact mem_union_left _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp,h1,left_ne_zero_of_mul hn⟩,hD⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp,h1,right_ne_zero_of_mul hn⟩,hD⟩)
  unfold recip
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
  rw [← sum_union_inter]; exact le_add_of_nonneg_right (by positivity)

lemma squares_tail (N D : ℕ) (hd : 0 < D) :
    ∑ j ∈ Ioc D N, ((j:ℝ)⁻¹)^2 ≤ (D:ℝ)⁻¹ := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n < D
    · rw [Ioc_eq_empty (by omega),sum_empty]; positivity
    · have hl (m : ℕ) (hm : D ≤ m) :
          ∑ j ∈ Ioc D m, ((j:ℝ)⁻¹)^2 ≤ (D:ℝ)⁻¹ - (m:ℝ)⁻¹ := by
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have em : (0:ℝ) < m := by exact_mod_cast lt_of_lt_of_le hd hm
          rw [sum_Ioc_succ_top hm]
          push_cast
          have ht : ((m:ℝ)+1)⁻¹^2 ≤ (m:ℝ)⁻¹ - ((m:ℝ)+1)⁻¹ := by
            field_simp; linarith
          linarith
      exact (hl _ (by omega)).trans (sub_le_self _ (by positivity))

private lemma recip_seg {X : ℝ} (hX : 0 < X) (D : ℕ) (hd : 0 < D) :
    ∑ x ∈ seg X, recip D x ≤ 4*X/D := by
  let N := ⌊2*X⌋₊
  let V := Ioc D N
  let c := fun (x : ℤ) (i : ℕ) => if (i:ℤ) ∣ x then (i:ℝ)⁻¹ else 0
  have he (x) (hx : x ∈ seg X) : recip D x ≤ ∑ i ∈ V, c x i := by
    obtain ⟨h,hu⟩ := mem_seg.mp hx
    have hx' : 0 < x := by exact_mod_cast hX.trans_le h
    have hs : large D x ⊆ V := by
      intro i hi
      obtain ⟨hi,hD⟩ := mem_filter.mp hi
      have hd := Int.natCast_dvd.mpr (Nat.mem_primeFactors.mp hi).2.1
      have hb : (i:ℝ) ≤ (x:ℝ) := by exact_mod_cast Int.le_of_dvd hx' hd
      exact mem_Ioc.mpr ⟨hD,Nat.le_floor (hb.trans hu)⟩
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (f := c x)
        (by intros; unfold c; split <;> positivity))
    apply le_of_eq; apply sum_congr rfl
    intro i hi
    exact (ite_eq_left (Int.natCast_dvd.mpr (Nat.mem_primeFactors.mp (mem_filter.mp
        hi).1).2.1)).symm
  apply (sum_le_sum he).trans
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ V, 4*X*((i:ℝ)⁻¹)^2 := by
      apply sum_le_sum
      intro i hi
      have h0 := hd.trans (mem_Ioc.mp hi).1
      let W := {x ∈ seg X | (i:ℤ) ∣ x}
      have hsub : W ⊆ {x ∈ window (2*X) | (i:ℤ) ∣ x} := by
        intro x hx
        obtain ⟨hx,h⟩ := mem_filter.mp hx
        obtain ⟨h1,h2⟩ := mem_seg.mp hx
        have h3 : 0 < x := by exact_mod_cast hX.trans_le h1
        exact mem_filter.mpr ⟨mem_window.mpr
            ⟨h3.ne',by rw [abs_of_pos (hX.trans_le h1)]; exact h2⟩,h⟩
      have hb := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
        (show (0:ℝ) ≤ (i:ℤ) by positivity)).trans (window_multiples (by positivity) (by positivity))
      rw [Int.cast_natCast] at hb
      unfold c; rw [← sum_filter,sum_const,nsmul_eq_mul]
      change (W.card:ℝ) * (i:ℝ)⁻¹ ≤ _
      field_simp; linarith
    _ ≤ _ := by
      rw [← mul_sum, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (squares_tail N D
          hd) (by positivity)

structure Marginal {α : Type} (D : ℕ) (S : Finset α) (f : α → ℤ) (X c : ℝ) : Prop where
  pos : 0 ≤ X
  card : (S.card:ℝ) ≤ X
  total : (∑ x ∈ S, recip D (f x)) * D ≤ c*X

private lemma single {X : ℝ} (h : 0 < X) (hd : 0 < D) : Marginal D (seg X) id (2*X) 2 := by
  refine ⟨by positivity,seg_card h,?_⟩
  rw [← le_div_iff₀ (by positivity : 0 < (D:ℝ))]
  exact (recip_seg h D hd).trans_eq (by ring)

private lemma Marginal.prod {α β : Type} {S : Finset α} {V : Finset β} {f : α → ℤ} {g : β → ℤ}
    {a b : ℝ} (h : Marginal D S f X a) (k : Marginal D V g Y b) :
    Marginal D (S ×ˢ V) (fun z => f z.1 * g z.2) (X*Y) (a+b) := by
  refine ⟨mul_nonneg h.pos k.pos,?_,?_⟩
  · rw [card_product,Nat.cast_mul]
    exact mul_le_mul h.card k.card (by positivity) h.pos
  have h1 : 0 ≤ ∑ v ∈ S, recip D (f v) := sum_nonneg fun _ _ => recip_nn _ _
  have h2 : 0 ≤ ∑ v ∈ V, recip D (g v) := sum_nonneg fun _ _ => recip_nn _ _
  apply le_trans (b := (∑ v ∈ S ×ˢ V, (recip D (f v.1)+recip D (g v.2)))*(D:ℝ))
  · exact mul_le_mul_of_nonneg_right (sum_le_sum fun _ _ => recip_mul _) (by positivity)
  simp only [sum_product,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  calc
    _ = (V.card:ℝ)*((∑ v ∈ S, recip D (f v))*D) + S.card*((∑ v ∈ V, recip D (g v))*D) := by ring
    _ ≤ Y*(a*X) + X*(b*Y) := by
      exact add_le_add (mul_le_mul k.card h.total (by positivity) k.pos)
        (mul_le_mul h.card k.total (by positivity) h.pos)
    _ = _ := by ring

lemma recip_block {R I J K L M N : ℝ} (hR : 0 < R) (hI : 0 < I) (hJ : 0 < J)
    (hK : 0 < K) (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hd : 0 < D)
    (S : Finset Spine) (hs : ∀ s ∈ S, Fits R I J K L M N s) :
    (∑ s ∈ S, recip D s.frame.q) * D ≤ 1792 * R * I * J * K * L * M * N := by
  let W := seg R ×ˢ ((seg I ×ˢ seg L) ×ˢ (seg J ×ˢ seg M)) ×ˢ (seg K ×ˢ seg N)
  let F := fun s : Spine => (s.r,(((s.i,s.l),(s.j,s.m)),(s.k,s.n)))
  have hsub : S.image F ⊆ W := by
    intro v hv
    obtain ⟨s,h,rfl⟩ := mem_image.mp hv
    obtain ⟨u,i,j,k,l,m,n⟩ := hs s h
    simp only [F,W,mem_product]; exact ⟨u,⟨⟨i,l⟩,⟨j,m⟩⟩,k,n⟩
  have hinj : Function.Injective F := by
    intro s t h
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨hr,⟨⟨hi,hl⟩,⟨hj,hm⟩⟩,hk,hn⟩ := h
    exact Spine.ext hr hi hj hk hl hm hn
  have he := (single hR hd).prod ((((single hI hd).prod (single hL hd)).prod
    ((single hJ hd).prod (single hM hd))).prod ((single hK hd).prod (single hN hd)))
  apply le_trans _ (he.total.trans_eq (by ring))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => recip_nn _ _))
  rw [sum_image hinj.injOn]
  exact le_rfl

open Cusp

lemma total_err {R I J K L M N A H Z : ℝ} (hR : 0 < R) (hI : 0 < I) (hJ : 0 < J)
    (hK : 0 < K) (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hA : 0 < A)
    (hH : 0 < H) (hZ : 1 ≤ Z) (hlog : 1 + Real.log (2 * L) ≤ Z) (S : Finset Spine)
    (hs : ∀ s ∈ S, First s ∧ Fits R I J K L M N s ∧ (s.frame.d : ℝ) ≤ A ^ 4) :
    ∑ s ∈ S, err s.frame H (A^3) ≤ 5242880 * R * I * J * K * L * M * N * H^2 * Z^2 := by
  let U := seg R ×ˢ seg I ×ˢ seg J ×ˢ seg K
  let F := fun s : Spine => ((s.r,s.i,s.j,s.k),s.l)
  let G := fun s : Spine => (s.m,s.n)
  have hf : ∀ s ∈ S, F s ∈ U ×ˢ seg L := by
    intro s h
    obtain ⟨h1,h2,h3,h4,h5,_⟩ := (hs s h).2.1
    exact mem_product.mpr ⟨mem_product.mpr ⟨h1,mem_product.mpr ⟨h2,mem_product.mpr ⟨h3,h4⟩⟩⟩,h5⟩
  have hu : (U.card:ℝ) ≤ 16*R*I*J*K := by
    simp only [U,card_product,Nat.cast_mul]
    apply le_trans (b := 2*R*(2*I*(2*J*(2*K))))
    · have h1 := seg_card hR
      have h2 := seg_card hI
      have h3 := seg_card hJ
      have h4 := seg_card hK
      gcongr
    exact le_of_eq (by ring)
  rw [← sum_fiberwise_of_maps_to hf]
  calc
    _ ≤ ∑ z ∈ U ×ˢ seg L, 163840*M*N*H^2*tau (z.2^2) := by
      apply sum_le_sum
      rintro ⟨⟨r,i,j,k⟩,l⟩ _
      let W := S.filter fun s => F s = ((r,i,j,k),l)
      have eq (s) (hw : s ∈ W) : put r i j k l (G s) = s := by
        have e := (mem_filter.mp hw).2
        simp only [F,Prod.mk.injEq] at e
        obtain ⟨⟨e1,e2,e3,e4⟩,e5⟩ := e
        subst r; subst i; subst j; subst k; subst l; rfl
      have hinj : Set.InjOn G W := fun v hv w hw e => (eq v hv).symm.trans
        ((congrArg (put r i j k l) e).trans (eq w hw))
      have hle := err_average (r := r) (i := i) (j := j) (k := k) (l := l)
        hM hN hH.le (show 0 < A^3 by positivity) (W.image G) (by
          intro v hv
          obtain ⟨s,hw,rfl⟩ := mem_image.mp hv
          obtain ⟨h1,h2,h3⟩ := hs s (mem_filter.mp hw).1
          have hm := mem_seg.mp h2.2.2.2.2.2.1
          have hn := mem_seg.mp h2.2.2.2.2.2.2
          rw [eq s hw]
          exact ⟨h1,⟨hm.1,hm.2,hn.1,hn.2⟩⟩)
      rw [sum_image hinj] at hle
      change ∑ s ∈ W, _ ≤ 163840*M*N*H^2*tau (l^2)
      rcases W.eq_empty_or_nonempty with he|⟨s,hw⟩
      · rw [he,sum_empty]; unfold tau; positivity
      have hD : 0 < (den r i j k:ℝ) ∧ (den r i j k:ℝ) ≤ A^4 := by
        change 0 < ((put r i j k l (G s)).frame.d:ℝ) ∧ ((put r i j k l (G s)).frame.d:ℝ) ≤ A^4
        rw [eq s hw]
        obtain ⟨g,_,hd⟩ := hs s (mem_filter.mp hw).1
        exact ⟨by exact_mod_cast g.1.valid.hd,hd⟩
      have hd := hD.1
      have hd' := hD.2
      have hsq : Real.sqrt (den r i j k:ℝ) ≤ A^2 := by
        rw [Real.sqrt_le_iff]; exact ⟨by positivity,by rw [← pow_mul]; exact hd'⟩
      refine le_trans ?_ (hle.trans ?_)
      · exact sum_le_sum fun s hw => le_of_eq (by rw [eq s hw])
      calc
        _ ≤ 163840 * H^2/(A^3)^2 * A^4 * A^2 * tau (l^2)*M*N := by unfold tau; gcongr
        _ = _ := by field_simp
    _ = (U.card:ℝ) * (163840*M*N*H^2*∑ l ∈ seg L, tau (l^2)) := by
      simp only [sum_product,← mul_sum,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hb := tau_seg hL hZ hlog
      have hz := zero_lt_one.trans_le hZ
      apply le_trans (b := 16*R*I*J*K * (163840*M*N*H^2*(2*L*Z^2)))
      · exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 163840*M*N*H^2))
          (Nat.cast_nonneg U.card)).trans (mul_le_mul_of_nonneg_right hu (by positivity))
      exact le_of_eq (by ring)

def modulus (D : ℕ) : ℤ := (D.factorial:ℤ)

lemma mod_pos (D : ℕ) : 0 < modulus D := by unfold modulus; exact_mod_cast Nat.factorial_pos _

lemma mod_dvd {l : ℕ} (h : l.Prime) (hd : l ≤ D) : (l:ℤ) ∣ modulus D :=
  Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial h.pos hd)

lemma rel_congr {a' b' : ℤ} (ha : a ≡ a' [ZMOD modulus D]) (hb : b ≡ b' [ZMOD modulus D]) :
    rel D a b ↔ rel D a' b' := by
  have aux {m n : ℤ} (h : m ≡ n [ZMOD modulus D]) (l : ℕ) (hl : l.Prime) (hd : l ≤ D) :
      (l:ℤ) ∣ m ↔ (l:ℤ) ∣ n := by
    have hh := (mod_dvd hl hd).trans h.dvd
    constructor
    · intro he; simpa using dvd_add hh he
    · intro he; simpa using dvd_sub he hh
  unfold rel
  exact forall_congr' fun l => forall_congr' fun hl => forall_congr' fun hd =>
    by rw [aux ha l hl hd,aux hb l hl hd]

abbrev Residue := ℤ × ℤ × ℤ

def allowed (D : ℕ) (p : Frame) (r : Residue) : Prop :=
  p.a*r.1 + p.b*r.2.1 + p.c*r.2.2 ≡ p.q [ZMOD modulus D] ∧
  rel D p.d (r.1*r.2.1*r.2.2) ∧ rel D p.a (r.2.1*r.2.2) ∧
  rel D p.b (r.1*r.2.2) ∧ rel D p.c (r.1*r.2.1)

open Classical in
noncomputable def packets (D : ℕ) (p : Frame) : Finset Residue :=
  (mods (modulus D) ×ˢ mods (modulus D) ×ˢ mods (modulus D)).filter (allowed D p)

noncomputable def ratio (D : ℕ) (p : Frame) :=
    min 1 (((packets D p).card:ℝ) / (modulus D:ℝ)^2)

lemma ratio_unit (D : ℕ) (p : Frame) : ratio D p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩

open Classical in
lemma packets_card (hp : Valid p) (D : ℕ) : ((packets D p).card : ℤ) ≤ (modulus D)^2 := by
  let u := p.a.gcdA p.b
  let v := p.a.gcdB p.b
  have hbez : 1 = p.a*u + p.b*v := by
    have he := Int.gcd_eq_gcd_ab p.a p.b
    rw [Int.coe_gcd,gcd_greatest (one_dvd p.a) (one_dvd p.b)
      (fun _ hx hy => (hp.ab hx hy).dvd),normalize_one] at he
    exact he
  let m := modulus D
  let f := fun r : Residue => ((v*r.1-u*r.2.1)%m,r.2.2)
  have hsub : (packets D p).card ≤ (mods m ×ˢ mods m).card := by
    apply card_le_card_of_injOn f
    · intro r hr
      exact mem_product.mpr ⟨mem_mods (mod_pos D) _,
        (mem_product.mp (mem_product.mp (mem_filter.mp hr).1).2).2⟩
    · intro r hr s hs e
      obtain ⟨mr,ar⟩ := mem_filter.mp hr
      obtain ⟨ms,as'⟩ := mem_filter.mp hs
      simp only [mem_product] at mr ms
      obtain ⟨he,hz⟩ := Prod.mk.inj e
      have he' : m ∣ (v*r.1-u*r.2.1)-(v*s.1-u*s.2.1) :=
        Int.modEq_iff_dvd.mp (show v*s.1-u*s.2.1 ≡ v*r.1-u*r.2.1 [ZMOD m] from he.symm)
      have hlin := dvd_sub as'.1.dvd ar.1.dvd
      rw [hz] at hlin
      refine Prod.ext (eq_mods mr.1 ms.1 ?_) (Prod.ext (eq_mods mr.2.1 ms.2.1 ?_) hz)
      · convert dvd_add (dvd_mul_of_dvd_right hlin u) (dvd_mul_of_dvd_right he' p.b) using 1
        linear_combination (r.1-s.1)*hbez
      · convert dvd_sub (dvd_mul_of_dvd_right hlin v) (dvd_mul_of_dvd_right he' p.a) using 1
        linear_combination (r.2.1-s.2.1)*hbez
  rw [card_product] at hsub
  apply (Int.ofNat_le.mpr hsub).trans
  rw [Int.natCast_mul,mods_card (mod_pos D),sq]

lemma ratio_eq (hp : Valid p) (D : ℕ) :
    ratio D p = ((packets D p).card:ℝ) / (modulus D:ℝ)^2 := by
  have hm : 0 < (modulus D:ℝ) := by exact_mod_cast mod_pos D
  apply min_eq_right
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast packets_card hp D

private lemma allowed_congr {r s : Residue} (hu : r.1 ≡ s.1 [ZMOD modulus D])
    (hv : r.2.1 ≡ s.2.1 [ZMOD modulus D]) (hw : r.2.2 ≡ s.2.2 [ZMOD modulus D]) :
    allowed D p r ↔ allowed D p s := by
  have h := ((hu.mul_left p.a).add (hv.mul_left p.b)).add (hw.mul_left p.c)
  unfold allowed
  rw [rel_congr (Int.ModEq.refl p.d) ((hu.mul hv).mul hw),
    rel_congr (Int.ModEq.refl p.a) (hv.mul hw),rel_congr (Int.ModEq.refl p.b) (hu.mul hw),
    rel_congr (Int.ModEq.refl p.c) (hu.mul hv)]
  exact and_congr_left fun _ => ⟨fun e => h.symm.trans e,fun e => h.trans e⟩

def residue (D : ℕ) (t : Triple) : Residue :=
  (t.u % modulus D,t.v % modulus D,t.w % modulus D)

open Classical in
private lemma residue_mem {D : ℕ} (ht : Screen D B p t) : residue D t ∈ packets D p := by
  have m := mod_pos D
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_mods m _,mem_product.mpr ⟨mem_mods m _,mem_mods m _⟩⟩,?_⟩
  have hm (i : ℤ) : i % modulus D ≡ i [ZMOD modulus D] := by simp [Int.ModEq]
  apply (allowed_congr (r := residue D t) (s := (t.u,t.v,t.w)) (hm _) (hm _) (hm _)).mpr
  refine ⟨?_,ht.cop,ht.ca,ht.cb,ht.cc⟩
  dsimp; rw [ht.lin]

abbrev Plane := ℝ × ℝ

def arch (L : ℝ) (v : Plane) :=
  let z := 1-v.1-v.2
  z*v.1*v.2 ≠ 0 ∧ |z| ≤ L ∧ |v.1| ≤ L ∧ |v.2| ≤ L ∧ |z*v.1*v.2| ≤ L

noncomputable def level (B : ℝ) (p : Frame) := B / ((p.d:ℝ)*p.q)
noncomputable def scaled (p : Frame) (v : Pair) : Plane :=
  ((p.b:ℝ)*v.1/p.q, (p.c:ℝ)*v.2/p.q)

lemma arch_iff (hp : Valid p) (e : p.a * t.u + p.b * t.v + p.c * t.w = p.q) :
    arch (level B p) (scaled p (t.v,t.w)) ↔
      t.u*t.v*t.w ≠ 0 ∧ ∀ i, (|(vect p t) i|:ℝ) ≤ B := by
  have hq : (0:ℝ) < p.q := by exact_mod_cast hp.hq
  have hd : (0:ℝ) < p.d := by exact_mod_cast hp.hd
  have he : (p.a:ℝ)*t.u + p.b*t.v + p.c*t.w = p.q := by exact_mod_cast e
  have hk : (p.q:ℝ)^2 = p.d*(p.a*p.b*p.c:ℝ) := by exact_mod_cast hp.key
  let F := fun i => ((vect p t i):ℝ) / ((p.d:ℝ)*p.q)
  have hf0 : F 0 = (p.a:ℝ)*t.u/p.q * ((p.b:ℝ)*t.v/p.q) * ((p.c:ℝ)*t.w/p.q) := by
    change ((t.u*t.v*t.w:ℤ):ℝ) / ((p.d:ℝ)*p.q) = _
    push_cast; field_simp; rw [hk]; ring
  have hf1 : F 1 = 1 - (p.b:ℝ)*t.v/p.q - (p.c:ℝ)*t.w/p.q := by
    change ((p.d*(p.a*t.u):ℤ):ℝ) / ((p.d:ℝ)*p.q) = _
    push_cast; field_simp; linarith
  have hf2 : F 2 = (p.b:ℝ)*t.v/p.q := by
    change ((p.d*(p.b*t.v):ℤ):ℝ) / ((p.d:ℝ)*p.q) = _
    push_cast; field_simp
  have hf3 : F 3 = (p.c:ℝ)*t.w/p.q := by
    change ((p.d*(p.c*t.w):ℤ):ℝ) / ((p.d:ℝ)*p.q) = _
    push_cast; field_simp
  have hf : F 1 * F 2 * F 3 = F 0 := by
    rw [hf0,hf1,hf2,hf3,show 1 - (p.b:ℝ)*t.v/p.q - (p.c:ℝ)*t.w/p.q = (p.a:ℝ)*t.u/p.q by
      field_simp; linarith]
  have hi (i) : |F i| ≤ level B p ↔ (|(vect p t) i|:ℝ) ≤ B := by
    unfold F level; rw [abs_div,abs_of_pos (mul_pos hd hq),div_le_div_iff_of_pos_right (mul_pos hd
        hq)]
  have hn : F 0 ≠ 0 ↔ t.u*t.v*t.w ≠ 0 := by
    change ((t.u*t.v*t.w:ℤ):ℝ)/((p.d:ℝ)*p.q) ≠ 0 ↔ _
    simp [(mul_pos hd hq).ne']
  dsimp only [arch,scaled]
  rw [← hf1,← hf2,← hf3,hf,hn,hi,hi,hi,hi]
  constructor
  · rintro ⟨hn,h1,h2,h3,h0⟩
    refine ⟨hn,?_⟩
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · rintro ⟨hn,h⟩
    exact ⟨hn,h 1,h 2,h 3,h 0⟩

def expand (D : ℕ) (r : Residue) (v : Pair) : Pair :=
  (r.2.1+modulus D*v.1,r.2.2+modulus D*v.2)

def residTarget (D : ℕ) (p : Frame) (r : Residue) :=
  (p.q-(p.a*r.1+p.b*r.2.1+p.c*r.2.2))/modulus D

open Classical in
private lemma packet_line {r : Residue} (hr : r ∈ packets D p) (v : Pair) :
    p.q-lin p.b p.c (expand D r v) = p.a*r.1 + modulus D * (residTarget D p r-lin p.b p.c v) := by
  have hd := (mem_filter.mp hr).2.1.dvd
  unfold residTarget
  rw [mul_sub,Int.mul_ediv_cancel_of_dvd hd]
  dsimp [lin,expand]; ring

open Classical in
private lemma packet_iff (hp : Valid p) {r : Residue} (hr : r ∈ packets D p) (v : Pair) :
    (Screen D B p (liftPair p (expand D r v)) ∧ residue D (liftPair p (expand D r v)) = r) ↔
    sol p.a p.b p.c (residTarget D p r) v ∧ arch (level B p) (scaled p (expand D r v)) := by
  let w := expand D r v
  let t := liftPair p w
  have hm := mod_pos D
  have eh : p.a ∣ residTarget D p r - lin p.b p.c v ↔ sol p.a p.b p.c (residTarget D p r) v :=
    dvd_sub_comm
  have he : p.q-lin p.b p.c w = _ := packet_line hr v
  obtain ⟨hs,hc⟩ := mem_filter.mp hr
  obtain ⟨hu,hv,hw⟩ := (show r.1 ∈ mods (modulus D) ∧ r.2.1 ∈ mods (modulus D) ∧
    r.2.2 ∈ mods (modulus D) by simpa only [mem_product] using hs)
  have vn : t.v ≡ r.2.1 [ZMOD modulus D] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-v.1,by change r.2.1-(r.2.1+modulus D*v.1) = _;ring⟩
  have wn : t.w ≡ r.2.2 [ZMOD modulus D] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-v.2,by change r.2.2-(r.2.2+modulus D*v.2) = _;ring⟩
  constructor
  · rintro ⟨h,e⟩
    change Screen D B p t at h
    have eu : t.u % modulus D = r.1 := congrArg Prod.fst e
    have hun : modulus D ∣ t.u - r.1 := Int.modEq_iff_dvd.mp
      (show r.1 ≡ t.u [ZMOD modulus D] by
        unfold Int.ModEq; rw [eu,Int.emod_eq_of_lt (mem_Ico.mp hu).1 (mem_Ico.mp hu).2])
    obtain ⟨k,hk⟩ := hun
    refine ⟨eh.mp ⟨k,?_⟩,(arch_iff hp h.lin).mpr ⟨h.nz,h.ht⟩⟩
    have ht := h.lin
    change p.a*t.u + p.b*w.1 + p.c*w.2 = p.q at ht
    apply mul_left_cancel₀ hm.ne'
    unfold lin at *
    linear_combination -he - ht + p.a*hk
  · rintro ⟨h,a⟩
    obtain ⟨k,hk⟩ := eh.mpr h
    have he' : p.q-lin p.b p.c w = p.a*(r.1+modulus D*k) := by rw [he,hk];ring
    have eu : t.u = r.1 + modulus D*k := by
      change (p.q-lin p.b p.c w)/p.a = _
      rw [he',Int.mul_ediv_cancel_left _ hp.ha.ne']
    have un : t.u ≡ r.1 [ZMOD modulus D] := by
      rw [eu]; exact Int.modEq_iff_dvd.mpr ⟨-k,by ring⟩
    have et : p.a*t.u + p.b*t.v + p.c*t.w = p.q := by
      change p.a*t.u + p.b*w.1 + p.c*w.2 = p.q
      rw [eu,← he']; unfold lin;ring
    obtain ⟨hn,ht⟩ := (arch_iff hp et).mp a
    have hf := (allowed_congr (r := (t.u,t.v,t.w)) (p := p) (s := r) un vn wn).mpr hc
    have rem {x y : ℤ} (h : x ≡ y [ZMOD modulus D]) (hy : y ∈ mods (modulus
        D)) : x % modulus D = y :=
      Eq.trans h (Int.emod_eq_of_lt (mem_Ico.mp hy).1 (mem_Ico.mp hy).2)
    exact ⟨⟨et,hn,hf.2.1,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2,ht⟩,
      Prod.ext (rem un hu) (Prod.ext (rem vn hv) (rem wn hw))⟩

def layer (D : ℕ) (B : ℝ) (p : Frame) (r : Residue) : Set Pair :=
  {v | sol p.a p.b p.c (residTarget D p r) v ∧ arch (level B p) (scaled p (expand D r v))}

open Classical in
private lemma screen_mem (hp : Valid p) (h : Screen D B p (liftPair p v)) : v ∈ relaxed D B p := by
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨?_,?_⟩,h⟩
  · have hv := small_coord (x := v.1) hp.hd hp.hb (h.ht 2)
    have hw := small_coord (x := v.2) hp.hd hp.hc (h.ht 3)
    rw [show -(2*B)/2 = -B by ring]
    simpa only [Grid.rect,mem_product,Grid.mem_band,show -B + 2*B = B
        by ring,← abs_le] using And.intro hv hw
  · refine ⟨-(liftPair p v).u,?_⟩
    change p.b*(liftPair p v).v + p.c*(liftPair p v).w - p.q = _
    linear_combination h.lin

open Classical in
lemma layer_bij (hp : Valid p) (B : ℝ) {r : Residue} (hr : r ∈ packets D p) :
    Set.BijOn (expand D r) (layer D B p r)
      (↑((relaxed D B p).filter fun v => residue D (liftPair p v) = r) : Set Pair) := by
  have hm := (mod_pos D).ne'
  refine ⟨?_,?_,?_⟩
  · intro v hv
    obtain ⟨hs,he⟩ := (packet_iff hp hr v).mpr hv
    exact mem_filter.mpr ⟨screen_mem hp hs,he⟩
  · intro v _ w _ h
    obtain ⟨e1,e2⟩ := Prod.mk.inj h
    exact Prod.ext (mul_left_cancel₀ hm (add_left_cancel e1)) (mul_left_cancel₀ hm (add_left_cancel
        e2))
  · intro v hv
    obtain ⟨h,he⟩ := mem_filter.mp hv
    have e : expand D r (v.1/modulus D,v.2/modulus D) = v := by
      rw [← he]
      exact Prod.ext (Int.emod_add_mul_ediv _ _) (Int.emod_add_mul_ediv _ _)
    refine ⟨_, (packet_iff hp hr _).mp ?_,e⟩
    rw [e]
    exact ⟨(mem_filter.mp h).2,he⟩

open Classical in
lemma packet_count (hp : Valid p) (B : ℝ) (D : ℕ) :
    (relaxed D B p).card = ∑ r ∈ packets D p, (layer D B p r).ncard := by
  have hf : ∀ v ∈ relaxed D B p, residue D (liftPair p v) ∈ packets D p :=
    fun _ h => residue_mem (mem_filter.mp h).2
  have ht := sum_fiberwise_of_maps_to hf (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at ht
  rw [← ht]
  apply sum_congr rfl
  intro r hr
  rw [(layer_bij hp B hr).ncard_eq,Set.ncard_coe_finset]

end Sieve
end Smooth
end Descent

end MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal
