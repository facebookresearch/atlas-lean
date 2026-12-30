/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.Shamir.ForwardVariance
public import MathlibExt.Combinatorics.Shamir.Matchings
public import MathlibExt.Combinatorics.Shamir.ResidualProfile
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Retention of matching weights under a random subsample -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## A common exponential center for unconditional and distinguished-edge samples -/

section
open Real Filter Topology

private lemma exp_center_lipschitz {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |exp (-u) - exp (-v)| ≤ |u - v| := by
  have step (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : exp (-a) - exp (-b) ≤ b - a := by
    have hx := add_one_le_exp (a - b)
    have he : exp (-a) * exp (a - b) = exp (-b) := by rw [← exp_add]; congr 1; ring
    have h₁ := mul_le_mul_of_nonneg_left hx (exp_pos (-a)).le
    have h₂ := mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (by linarith : -a ≤ 0))
      (sub_nonneg.mpr hab)
    linarith only [h₁, h₂, he]
  rcases le_total u v with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_monotone (neg_le_neg h))),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [step u v hu h]
  · rw [abs_of_nonpos (sub_nonpos.mpr (exp_monotone (neg_le_neg h))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [step v u hv h]

private lemma pow_center {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (t : ℕ) :
    |(1 - x) ^ t - exp (-(t * x))| ≤ t * x ^ 2 := by
  have h₁ : 1 - x ≤ exp (-x) := by linarith only [add_one_le_exp (-x)]
  have h₂ : exp (-x) ≤ 1 / (1 + x) := by
    rw [exp_neg, one_div]; exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp x])
  have he : |1 - x - exp (-x)| ≤ x ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
    have he' : 1 / (1 + x) ≤ 1 - x + x ^ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 + x)]; nlinarith only [pow_nonneg hx 3]
    linarith only [h₂, he']
  have hmax : max |1 - x| |exp (-x)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx'), abs_of_pos (exp_pos _)]
    exact max_le (by linarith) (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  rw [show -(t * x) = (t : ℝ) * -x by ring, exp_nat_mul]
  apply (abs_pow_sub_pow_le (1 - x) (exp (-x)) t).trans
  have hs := pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) hmax (n := t - 1)
  calc
    _ ≤ x ^ 2 * t * 1 := mul_le_mul (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)) hs
      (by positivity) (by positivity)
    _ = _ := by ring

/- **Common center after omitting at most one draw.** Let $n=k+1\le m$ and choose a pool of
size $0<j\le m\le j+1$. Suppose $s\le t\le s+1$. The difference between $(1-k/j)^s$ and
$\exp(-tn/m)$ in absolute value is at most $t(n/m)^2+t/m+n/m$. This includes both a uniform
sample from the entire pool and the sample conditional on containing one distinguished object.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (96)–(97),
(105))][kahn2023shamir];
the explicit comparison is derived here. -/
private lemma deletion_center_error {k j m s t : ℕ} (hm : k + 1 ≤ m) (hj : 0 < j) (hjm : j ≤ m)
    (hmj : m ≤ j + 1) (hst : s ≤ t) (hts : t ≤ s + 1) :
    |(1 - k / (j : ℝ)) ^ s - exp (-(t * ((k : ℝ) + 1) / m))| ≤
      t * ((((k : ℝ) + 1) / m) ^ 2) + t / (m : ℝ) + ((k : ℝ) + 1) / m := by
  let x := (k : ℝ) / j
  let y := ((k : ℝ) + 1) / m
  have hj₀ : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr (hj.trans_le hjm)
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hj₀.le
  have hx' : x ≤ 1 := (div_le_one hj₀).mpr (by exact_mod_cast (by omega : k ≤ j))
  have hxy : x ≤ y := by
    dsimp only [x, y]; rw [div_le_div_iff₀ hj₀ hm₀]
    have hjm' : (m : ℝ) ≤ j + 1 := by exact_mod_cast hmj
    nlinarith only [mul_le_mul_of_nonneg_left hjm' (Nat.cast_nonneg (α := ℝ) k),
      (by exact_mod_cast (by omega : k ≤ j) : (k : ℝ) ≤ j)]
  have hgap : y - x ≤ 1 / m := by
    have h := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k) hj₀ (Nat.cast_le.mpr hjm)
    dsimp only [y, x]; rw [add_div]; linarith only [h]
  have hst' : (s : ℝ) ≤ t := Nat.cast_le.mpr hst
  have hts' : (t : ℝ) ≤ s + 1 := by exact_mod_cast hts
  have h₁ := pow_center hx hx' s
  have h₂ := exp_center_lipschitz (mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hx)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (hx.trans hxy))
  have hle := mul_le_mul hst' hxy hx (Nat.cast_nonneg (α := ℝ) t)
  rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h₂
  have hsmall := mul_le_mul hst' (pow_le_pow_left₀ hx hxy 2) (sq_nonneg x) (Nat.cast_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α := ℝ) t)
  have h₄ := mul_le_mul_of_nonneg_right hts' hx
  change |(1 - x) ^ s - exp (-(t * ((k : ℝ) + 1) / m))| ≤ t * y ^ 2 + t / m + y
  rw [mul_div_assoc]
  apply (abs_sub_le _ (exp (-(s * x))) _).trans
  change |(1 - x) ^ s - exp (-(s * x))| + |exp (-(s * x)) - exp (-(t * y))| ≤ _
  rw [mul_one_div] at h₃
  linarith only [h₁, h₂, hsmall, h₃, h₄, hxy]

end

/-! ## Pointwise forward estimate with the exponential center -/

section
open Finset Real Filter Topology

/-- **Upper bound on normalized edge-weight deviation.** For a profile on $3k$ vertices with
entropy-loss parameter $a$ and relative codegree bound $r$, set
$B=\sqrt{2((\pi+3)(a+(\pi+2+2\log k)/k)+(\pi+2)(e^{\pi+3}-1)\sqrt{3r})}$.
This upper-bounds the total absolute deviation from uniform of the normalized edge weights for a
nonempty profiled triple system with $k>0$ and $r\ge0$. Real square roots of nonpositive values,
$\log 0$, and division by zero are zero.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Sections 8–9, (76), (89))][kahn2023shamir];
the explicit majorant is derived here. -/
@[expose] noncomputable def profileError (k : ℕ) (a r : ℝ) : ℝ :=
  √(2 * ((π + 3) * (a + (π + 2 + 2 * log k) / k) +
    (π + 2) * (exp (π + 3) - 1) * √(3 * r)))

/- **Full-pool forward bound at the exponential center.** Let a profiled triple system $H$ on
$3(k+1)$ vertices have $m$ edges, $k>0$, nonnegative degree and codegree bounds $C,r$,
$6C\le k+1$, and $d=(k+1)/m\le1$ with $m>0$. Remove a triple $Z$ having residual matching
count $L\ge e^{-b}\Phi(H)$. Draw $s$ edges from a pool of $j$ edges containing all edges disjoint
from $Z$, where $s\le j$, $2s^2\le j$, $0<j\le m\le j+1$ and $s\le t\le s+1$.
If $u>0$ and $td^2+t/m+d\le u$, the chance that the remaining weight of $Z$ differs from
$e^{-td}L$ by at least $2uL$ is at most $4td(2d+B)/u^2$, where $B$ is the deviation bound
for the inherited profile with parameters $((k+1)a+b+3)/k$ and $2r$. The two pool sizes allow
one distinguished edge to have been removed before the random sample.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (88)–(89),
(96)–(97))][kahn2023shamir]; the finite squared-load estimate is derived here. -/
private lemma profile_forward_tail {α : Type*} [DecidableEq α] (V : Finset α) {k s t : ℕ}
    (hk : 0 < k)
    (H U : Finset (Finset α)) {a r C : ℝ} (h : weightProfile V (k + 1) H a r C)
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hbig : 6 * C ≤ (k : ℝ) + 1) (hm : k + 1 ≤ H.card)
    {Z : Finset α} (hZ : Z ∈ V.powersetCard 3) (b : ℝ)
    (hw : (matchings V H).card * exp (-b) ≤ (matchWeight V H Z : ℝ))
    (hpool : survivingEdges H Z ⊆ U) (hU : U.Nonempty) (hj : U.card ≤ H.card)
    (hj' : H.card ≤ U.card + 1) (hst : s ≤ t) (hst' : t ≤ s + 1)
    (hsU : s ≤ U.card) (hs₂ : 2 * s ^ 2 ≤ U.card) {u : ℝ} (hu : 0 < u)
    (hctr : t * ((((k : ℝ) + 1) / H.card) ^ 2) + t / (H.card : ℝ) +
      ((k : ℝ) + 1) / H.card ≤ u) :
    let L := (matchWeight V H Z : ℝ)
    let d := ((k : ℝ) + 1) / H.card
    let ζ := exp (-(t * d))
    let B := profileError k ((((k : ℝ) + 1) * a + b + 3) / k) (2 * r)
    (((U.powersetCard s).filter (fun T => 2 * u * L ≤ |(matchWeight V (H \ T) Z : ℝ) -
      L * ζ|)).card : ℝ) / (U.powersetCard s).card ≤ 4 * (t * d) * (2 * d + B) / u ^ 2 := by
  let W := V \ Z
  let G := survivingEdges H Z
  let L := (matchWeight V H Z : ℝ)
  let d := ((k : ℝ) + 1) / H.card
  let ζ := exp (-(t * d))
  let q := (1 - k / (U.card : ℝ)) ^ s
  let a' := (((k : ℝ) + 1) * a + b + 3) / k
  let B := profileError k a' (2 * r)
  let g := ∑ e ∈ G, |(matchWeight W G e : ℝ) / (k * L) - (G.card : ℝ)⁻¹|
  have hn₀ : 0 < (k : ℝ) + 1 := by positivity
  have hm₀ : (0 : ℝ) < H.card := Nat.cast_pos.mpr (by omega)
  have hU₀ : (0 : ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr hU)
  have hD : 1 ≤ H.card / ((k : ℝ) + 1) := (one_le_div hn₀).mpr (by exact_mod_cast hm)
  obtain ⟨hhalf, hres⟩ := profile_after_triple V hk H h hr hC hbig hD hZ b hw
  have hG₀ : (0 : ℝ) < G.card := by change (H.card : ℝ) ≤ 2 * G.card at hhalf; linarith
  have hgn := card_pos.mp (Nat.cast_pos.mp hG₀)
  have hg : g ≤ B := by
    have hh := profile_gap_bound W hk G hgn (mul_nonneg (by norm_num) hr) hres
    exact (le_sqrt_of_sq_le hh)
  obtain ⟨hc, hG, hΦ, _, _, _⟩ := hres
  have hL : 0 < L := Nat.cast_pos.mpr (card_pos.mpr hΦ)
  have htail := forward_weight_tail V Z H U hk hc hG hpool hΦ hU hsU hs₂ hu
  have he := (deletion_center_error hm (card_pos.mpr hU) hj hj' hst hst').trans hctr
  rw [mul_div_assoc] at he
  change |q - ζ| ≤ u at he
  apply le_trans _ (htail.trans ?_)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro T hT
    obtain ⟨hT, hbad⟩ := mem_filter.mp hT
    refine mem_filter.mpr ⟨hT, ?_⟩
    let x := (matchWeight V (H \ T) Z : ℝ)
    change 2 * u * L ≤ |x - L * ζ| at hbad
    change u * L ≤ |x - L * q|
    have h₁ := abs_sub_le x (L * q) (L * ζ)
    rw [← mul_sub, abs_mul, abs_of_pos hL] at h₁
    linarith only [hbad, h₁, mul_le_mul_of_nonneg_left he hL.le]
  · have hfrac : (k : ℝ) / G.card ≤ 2 * d := by
      change _ ≤ 2 * (((k : ℝ) + 1) / H.card)
      rw [← mul_div_assoc, div_le_div_iff₀ hG₀ hm₀]
      nlinarith only [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) k), hG₀.le]
    have hsc : (s : ℝ) * k / U.card ≤ 2 * (t * d) := by
      have hU' : (H.card : ℝ) ≤ 2 * U.card := by
        exact_mod_cast (by have hpos := card_pos.mpr hU; omega : H.card ≤ 2 * U.card)
      have h₁ := mul_le_mul_of_nonneg_left hU' (Nat.cast_nonneg (α := ℝ) k)
      have h₂ : (k : ℝ) / U.card ≤ 2 * d := by
        dsimp only [d]; rw [← mul_div_assoc, div_le_div_iff₀ hU₀ hm₀]; linarith only [h₁, hU₀.le]
      rw [mul_div_assoc]
      have he' := mul_le_mul (Nat.cast_le.mpr hst : (s : ℝ) ≤ t) h₂
        (div_nonneg (Nat.cast_nonneg _) hU₀.le) (Nat.cast_nonneg (α := ℝ) t)
      linarith only [he']
    have h0 : 0 ≤ (k : ℝ) / G.card + g :=
      add_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
    have hpos : 0 ≤ 2 * (t * d) := by dsimp only [d]; positivity
    apply div_le_div_of_nonneg_right _ (sq_nonneg u)
    change 2 * _ * ((k : ℝ) / G.card + g) ≤ 4 * (t * d) * (2 * d + B)
    linarith only [mul_le_mul hsc (add_le_add hfrac hg) h0 hpos]

end

/-! ## Vanishing forward errors uniformly at logarithmic sample sizes -/

section
universe u

open Finset Real Filter Topology

private lemma log_over_nat : Tendsto (fun n : ℕ => log n / (n : ℝ)) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  simpa only [Function.comp_def, rpow_one] using
    (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero.comp hn

/-- **Vanishing profile error.** If the entropy-loss parameters satisfy $a_n\to 0$ and the
relative pair-codegree bounds satisfy $r_n\to 0$, the numerical upper bound on the total
deviation of normalized present-edge weights also tends to zero, independently of the labels.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Sections 8–9, (76), (89))][kahn2023shamir];
the limiting estimate uses the finite profile bound. -/
lemma profileError_tendsto {a r : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0)) : Tendsto (fun n => profileError n (a n) (r n)) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ : Tendsto (fun n : ℕ => (π + 2 + 2 * log n) / n) atTop (𝓝 0) := by
    have hconst : Tendsto (fun n : ℕ => (π + 2) / n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
      hconst.add (log_over_nat.const_mul 2)
  have h₂ := (continuous_sqrt.tendsto _).comp (hr.const_mul 3)
  have h₃ := (ha.add h₁).const_mul (π + 3)
  have h₄ := (continuous_sqrt.tendsto _).comp ((h₃.add (h₂.const_mul
    ((π + 2) * (exp (π + 3) - 1)))).const_mul 2)
  simpa only [profileError, Function.comp_def, mul_zero, add_zero, sqrt_zero] using h₄

/-- **Loss after dropping a polynomial-weight triple.** If $a_n\to0$, the loss per matching edge
$((k+1)a_{k+1}+4\log(k+1)+3)/k$ also tends to zero. This is the inherited loss for a triple of
weight at least $\Phi(H)(k+1)^{-4}$. The quotient at $k=0$ is defined to be zero.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (88)–(89))][kahn2023shamir]. -/
lemma residual_loss_tendsto {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => (((k : ℝ) + 1) * a (k + 1) + 4 * log ((k : ℝ) + 1) + 3) / k)
      atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hs := tendsto_add_atTop_nat 1
  have hi : Tendsto (fun k : ℕ => (1 : ℝ) / k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have hratio : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / k) atTop (𝓝 1) := by
    have he : ∀ᶠ k : ℕ in atTop, 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / k := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      field_simp
    have hs₁ : Tendsto (fun k : ℕ => 1 + 1 / (k : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hi
    exact hs₁.congr' he
  have hh := (log_over_nat.comp hs).mul hratio
  have hlog : Tendsto (fun k : ℕ => log ((k : ℝ) + 1) / k) atTop (𝓝 0) := by
    rw [zero_mul] at hh
    apply hh.congr'
    filter_upwards with k
    simp only [Function.comp_apply, Nat.cast_add_one]
    have hp : 0 < (k : ℝ) + 1 := by positivity
    field_simp
  have hlin := (hratio.mul (ha.comp hs)).add ((hlog.const_mul 4).add (hi.const_mul 3))
  convert hlin using 1
  · ext k
    dsimp only [Function.comp_apply]
    ring
  · norm_num

private lemma residual_error_tendsto {a r : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => profileError k ((((k : ℝ) + 1) * a (k + 1) +
      4 * log ((k : ℝ) + 1) + 3) / k) (2 * r (k + 1))) atTop (𝓝 0) := by
  apply profileError_tendsto (residual_loss_tendsto ha)
  simpa only [Function.comp_def, mul_zero] using (hr.comp (tendsto_add_atTop_nat 1)).const_mul 2

/- **Uniform forward retention for substantial triples.** Let the additive loss per matching
edge and the relative pair-codegree bound tend to zero, with the latter nonnegative. Fix a
nonnegative maximum-degree factor, a positive lower bound $\lambda$ on $m/(n\log n)$, and a
positive upper bound $A$ on $tn/m$. In any profiled system on $3n$ vertices satisfying these
bounds, take a triple with weight $w\geq\Phi(H)\exp(-4\log n)$. Sample $s$ edges from a pool
containing the residual edges and of size $j=m$ or $m-1$, with $s=t$ or $t-1$, $s\le j$ and
$2s^2\le j$. For any fixed relative accuracy $\eta>0$ and exception probability $p>0$, for all
sufficiently large $n$ the chance that the new weight differs from $e^{-tn/m}w$ by at least
$\eta e^{-tn/m}w$ is at most $p$. The cutoff is uniform over graphs, triples and feasible pools.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (88),
(96)–(97))][kahn2023shamir];
the full-pool second-moment proof uses a fixed upper bound on the scaled sample size. -/
private lemma uniform_forward_retention {a r : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0)) (hr₀ : ∀ n, 0 ≤ r n)
    {C density A η p : ℝ} (hC : 0 ≤ C) (hden : 0 < density) (hA : 0 < A)
    (hη : 0 < η) (hp : 0 < p) :
    ∀ᶠ k : ℕ in atTop, ∀ (α : Type u) [DecidableEq α] (V : Finset α)
      (H U : Finset (Finset α)) (Z : Finset α) (s t : ℕ),
      weightProfile V (k + 1) H (a (k + 1)) (r (k + 1)) C →
      density * ((k : ℝ) + 1) * log ((k : ℝ) + 1) ≤ H.card →
      t * (((k : ℝ) + 1) / H.card) ≤ A → Z ∈ V.powersetCard 3 →
      (matchings V H).card * exp (-(4 * log ((k : ℝ) + 1))) ≤ (matchWeight V H Z : ℝ) →
      survivingEdges H Z ⊆ U → U.Nonempty → U.card ≤ H.card → H.card ≤ U.card + 1 →
      s ≤ t → t ≤ s + 1 → s ≤ U.card → 2 * s ^ 2 ≤ U.card →
      let L := (matchWeight V H Z : ℝ)
      let ζ := exp (-(t * (((k : ℝ) + 1) / H.card)))
      (((U.powersetCard s).filter (fun T => η * ζ * L ≤ |(matchWeight V (H \ T) Z : ℝ) -
        L * ζ|)).card : ℝ) / (U.powersetCard s).card ≤ p := by
  let u := η * exp (-A) / 2
  have hu : 0 < u := by dsimp only [u]; positivity
  let z := min 1 (min (u / (2 * (A + 1))) (p * u ^ 2 / (12 * (A + 1))))
  have hz : 0 < z := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have z₁ : z ≤ 1 := min_le_left ..
  have z₂ : z * (2 * (A + 1)) ≤ u := (le_div_iff₀ (by positivity)).mp
    ((min_le_right ..).trans (min_le_left ..) : z ≤ _)
  have z₃ : z * (12 * (A + 1)) ≤ p * u ^ 2 := (le_div_iff₀ (by positivity)).mp
    ((min_le_right ..).trans (min_le_right ..) : z ≤ _)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hs : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := hn.atTop_add tendsto_const_nhds
  have hlog := tendsto_log_atTop.comp hs
  filter_upwards [eventually_ge_atTop 1, hs.eventually_ge_atTop (6 * C),
    hlog.eventually_ge_atTop (1 / (z * density)), hs.eventually_ge_atTop (2 * A / u),
    (residual_error_tendsto ha hr).eventually_le_const hz] with k hk hbig hl hku hres
  intro α inst V H U Z s t hprof hm ht hZ hw hpool hU hj hj' hst hst' hsu hs₂
  let n := (k : ℝ) + 1
  let d := n / H.card
  let B := profileError k ((n * a (k + 1) + 4 * log n + 3) / k) (2 * r (k + 1))
  have hn₀ : 0 < n := by dsimp only [n]; positivity
  have hj₀ := card_pos.mpr hU
  have hm₀ : (0 : ℝ) < H.card := Nat.cast_pos.mpr (hj₀.trans_le hj)
  have hd : 0 < d := div_pos hn₀ hm₀
  change 1 / (z * density) ≤ log n at hl
  change density * n * log n ≤ H.card at hm
  have hlog' := (div_le_iff₀ (mul_pos hz hden)).mp hl
  have hdz : d ≤ z := (div_le_iff₀ hm₀).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hm hz.le, mul_le_mul_of_nonneg_left hlog' hn₀.le])
  have hm' : k + 1 ≤ H.card := by
    have he := (div_le_one hm₀).mp (hdz.trans z₁)
    change (k : ℝ) + 1 ≤ H.card at he
    exact_mod_cast he
  change (t : ℝ) * d ≤ A at ht
  change 2 * A / u ≤ n at hku
  have htm : (t : ℝ) / H.card ≤ u / 2 := by
    have he : (t : ℝ) / H.card * n = t * d := by dsimp only [d]; ring
    apply (le_of_mul_le_mul_right (a := n) _ hn₀)
    linarith only [he, ht, (div_le_iff₀ hu).mp hku]
  have hctr : t * d ^ 2 + t / (H.card : ℝ) + d ≤ u := by
    nlinarith only [htm, mul_le_mul_of_nonneg_right ht hd.le,
      mul_le_mul_of_nonneg_left hdz (add_nonneg hA.le zero_le_one), z₂]
  have he := profile_forward_tail V hk H U hprof (hr₀ _) hC hbig hm' hZ
    (4 * log n) hw hpool hU hj hj' hst hst' hsu hs₂ hu hctr
  apply le_trans _ (he.trans ?_)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro T hT
    obtain ⟨hT, hbad⟩ := mem_filter.mp hT
    refine mem_filter.mpr ⟨hT, le_trans ?_ hbad⟩
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    change 2 * u ≤ η * exp (-(t * d))
    have he' := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ht)) hη.le
    dsimp only [u]; linarith only [he']
  · change 4 * (t * d) * (2 * d + B) / u ^ 2 ≤ p
    rw [div_le_iff₀ (sq_pos_of_pos hu)]
    change B ≤ z at hres
    have hsum : 2 * d + B ≤ 3 * z := by linarith
    have hplus : 0 ≤ 2 * d + B := add_nonneg (by positivity) (sqrt_nonneg _)
    nlinarith only [mul_le_mul ht hsum hplus hA.le, z₃, hz.le]

end

/-! ## Samples containing a distinguished triple -/

section
open Finset

/-- **Uniform samples containing a distinguished object.** For $e\in H$ and any property of the
sample, the number of $(s+1)$-subsets of $H$ containing $e$ and having the property equals the
number of $s$-subsets of $H\setminus\{e\}$ having the property after adjoining $e$. Both counts
are zero if the requested sample sizes are infeasible.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (97))][kahn2023shamir]
conditions on a specified edge being sampled. The finite deletion and insertion bijection is
derived here. -/
lemma distinguished_count {α : Type*} [DecidableEq α] (H : Finset α) {e : α} (he : e ∈ H)
    (s : ℕ) (P : Finset α → Prop) [DecidablePred P] :
    ((H.powersetCard (s + 1)).filter (fun T => e ∈ T ∧ P T)).card =
      (((H.erase e).powersetCard s).filter (fun S => P (insert e S))).card := by
  symm
  apply card_bij (fun S _ => insert e S)
  · intro S hS
    obtain ⟨hL, hp⟩ := mem_filter.mp hS
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hL
    have hne : e ∉ S := fun h => notMem_erase e H (hsub h)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset he (hsub.trans (erase_subset ..)),
      by rw [card_insert_of_notMem hne, hc]⟩, mem_insert_self .., hp⟩
  · intro S hS T hT hst
    have hs : e ∉ S := fun h => notMem_erase e H ((mem_powersetCard.mp (mem_filter.mp hS).1).1 h)
    have ht : e ∉ T := fun h => notMem_erase e H ((mem_powersetCard.mp (mem_filter.mp hT).1).1 h)
    simpa only [erase_insert hs, erase_insert ht] using congrArg (fun X => X.erase e) hst
  · intro T hT
    obtain ⟨hL, heT, hp⟩ := mem_filter.mp hT
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hL
    refine ⟨T.erase e, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase e hsub, ?_⟩,
      by simpa only [insert_erase heT] using hp⟩, insert_erase heT⟩
    rw [card_erase_of_mem heT, hc]; omega

/-- **Inclusion frequency in a uniform layer.** For $e\in H$ and every positive integer $t=s+1$,
removing $e$ identifies the $t$-subsets containing it with the $s$-subsets of $H\setminus\{e\}$.
Their count satisfies $|H|\binom{|H|-1}{s}=t\binom{|H|}{t}$. If $t>|H|$, both counts are zero.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, after (98))][kahn2023shamir]
uses inclusion probability for a feasible sample. The counting identity is derived here. -/
lemma distinguished_frequency {α : Type*} [DecidableEq α] (H : Finset α) {e : α} (he : e ∈ H)
    {s : ℕ} : (((H.erase e).powersetCard s).card : ℝ) * H.card =
      (s + 1 : ℝ) * (H.powersetCard (s + 1)).card := by
  have hpos := card_pos.mpr ⟨e, he⟩
  have hid := Nat.add_one_mul_choose_eq (H.card - 1) s
  rw [show H.card - 1 + 1 = H.card by omega] at hid
  rw [card_powersetCard, card_powersetCard, card_erase_of_mem he]
  exact_mod_cast (by simpa only [Nat.mul_comm] using hid :
    (H.card - 1).choose s * H.card = (s + 1) * H.card.choose (s + 1))

/- **Forcing the distinguished deletion preserves its residual count.** For every nonempty
vertex set $Z$, deleting $Z$ as an additional edge has no effect on the matching weight of $Z$:
all edges of every residual matching are disjoint from $Z$ already. No uniformity or matching
existence is required.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (97))][kahn2023shamir]. -/
private lemma insert_deletion_weight {α : Type*} [DecidableEq α] (V Z : Finset α) (hZ : Z.Nonempty)
    (H T : Finset (Finset α)) : matchWeight V (H \ insert Z T) Z = matchWeight V (H \ T) Z := by
  have he : survivingEdges (H \ insert Z T) Z = survivingEdges (H \ T) Z := by
    ext e
    simp only [survivingEdges, mem_filter, mem_sdiff, mem_insert, not_or]
    constructor
    · rintro ⟨⟨hH, _, hT⟩, hd⟩; exact ⟨⟨hH, hT⟩, hd⟩
    · rintro ⟨⟨hH, hT⟩, hd⟩
      exact ⟨⟨hH, fun h => hZ.ne_empty (disjoint_self.mp (h ▸ hd)), hT⟩, hd⟩
  simp only [matchWeight, he]

end

/-! ## Retention in the original and distinguished sampling laws -/

section
universe u

open Finset Real Filter Topology

/-- **Reference weight of a present triple.** For a family $H$ on $V$ and a natural number $n$,
this is $n\Phi(H)/|H|$, defined as zero if $H$ is empty. When the ground set has $3n$ vertices
and the edges are triples, it is the average matching weight of a present edge.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 6, (62))][kahn2023shamir]. -/
@[expose] noncomputable def referenceWeight {α : Type*} [DecidableEq α] (V : Finset α)
    (H : Finset (Finset α)) (n : ℕ) : ℝ := (matchings V H).card * (n : ℝ) / H.card

/-- **Failure of retention at the reference scale.** Let $w$ be the original matching weight of
$Z$, $w'$ its weight after deleting the edge set $T$, and $M=n\Phi(H)/|H|$ (zero for $H$ empty).
For arbitrary real $z,h$, the event is $|w'-zw|>hz\max(w,M)$. When $z>0$ and $h\ge 0$, the
allowed error is $hzw$ for $w\ge M$ and $hzM$ for $w<M$. With a negative right-hand side the
event holds even for an exact prediction $w'=zw$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (96)–(100))][kahn2023shamir];
the single error test combines the two ranges of weights. -/
@[expose] def retentionFailure {α : Type*} [DecidableEq α] (V : Finset α)
    (H T : Finset (Finset α)) (Z : Finset α) (n : ℕ) (z h : ℝ) : Prop :=
  h * z * max (matchWeight V H Z : ℝ) (referenceWeight V H n) <
    |(matchWeight V (H \ T) Z : ℝ) - (matchWeight V H Z : ℝ) * z|

private lemma weight_decreases {α : Type*} [DecidableEq α] (V Z : Finset α)
    (H T : Finset (Finset α)) : matchWeight V (H \ T) Z ≤ matchWeight V H Z := by
  unfold matchWeight
  rw [family_after_deletions]
  exact card_filter_le ..

/-- **The polynomial cutoff is below the reference scale.** Suppose $n>0$, $|V|=3n$, and $H$
is a nonempty family of triples in $V$. If $u>0$ and $27/u\le n$, then
$\Phi(H)e^{-4\log n}\le u n\Phi(H)/|H|$. No existence of a perfect matching is assumed.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (88), (100))][kahn2023shamir];
the explicit finite bound is derived here. -/
lemma cutoff_le_scale {α : Type*} [DecidableEq α] (V : Finset α)
    (H : Finset (Finset α)) {n : ℕ} (hn : 0 < n) (hV : V.card = 3 * n)
    (hH : H ⊆ V.powersetCard 3) (hm : H.Nonempty) {u : ℝ} (hu : 0 < u)
    (hbig : 27 / u ≤ (n : ℝ)) :
    (matchings V H).card * exp (-(4 * log (n : ℝ))) ≤ u * referenceWeight V H n := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm₀ : (0 : ℝ) < H.card := Nat.cast_pos.mpr (card_pos.mpr hm)
  have h₁ := card_le_card hH
  rw [card_powersetCard, hV] at h₁
  have h₂ : (H.card : ℝ) ≤ 27 * (n : ℝ) ^ 3 := by
    have hn₃ := h₁.trans (Nat.choose_le_pow (3 * n) 3)
    exact_mod_cast (by simpa only [mul_pow, show 3 ^ 3 = 27 by decide] using hn₃ :
      H.card ≤ 27 * n ^ 3)
  have he : exp (-(4 * log (n : ℝ))) = ((n : ℝ) ^ 4)⁻¹ := by
    rw [exp_neg, show 4 * log (n : ℝ) = (4 : ℕ) * log (n : ℝ) by norm_num,
      exp_nat_mul, exp_log hpos]
  have h₃ : (n : ℝ) ^ 3 ≤ n ^ 4 := by
    calc
      _ = (n : ℝ) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ 3 * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
      _ = _ := by ring
  have hcap : (H.card : ℝ) ≤ u * n * n ^ 4 := by
    nlinarith only [h₂, mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).mp hbig)
      (pow_nonneg hpos.le 4), mul_le_mul_of_nonneg_left h₃ (by norm_num : (0 : ℝ) ≤ 27)]
  rw [he, referenceWeight]
  have h := mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (α := ℝ) (matchings V H).card)
  field_simp
  linarith only [h]

private lemma retention_small {α : Type*} [DecidableEq α] (V Z : Finset α)
    (H T : Finset (Finset α)) (n : ℕ) {z η : ℝ} (hz : 0 < z) (hz' : z ≤ 1) (hη : 0 < η)
    (hw : (matchWeight V H Z : ℝ) ≤ η * z * referenceWeight V H n) :
    ¬retentionFailure V H T Z n z η := by
  let w := (matchWeight V H Z : ℝ)
  let w' := (matchWeight V (H \ T) Z : ℝ)
  have hle : w' ≤ w := Nat.cast_le.mpr (weight_decreases V Z H T)
  have h₁ : 0 ≤ w' := Nat.cast_nonneg _
  have h₂ : 0 ≤ w := Nat.cast_nonneg _
  have h₃ := mul_le_mul_of_nonneg_left hz' h₂
  have hbound : |w' - w * z| ≤ w := abs_le.mpr ⟨by linarith, by linarith [mul_nonneg h₂ hz.le]⟩
  exact not_lt_of_ge (hbound.trans (hw.trans (mul_le_mul_of_nonneg_left (le_max_right ..)
    (mul_pos hη hz).le)))

open Classical in
/-- **Forward retention under the two exact sampling laws.** Suppose profile loss per matching
edge and relative codegree tend to zero, with nonnegative codegree bound and fixed maximum-degree
factor $C\ge0$. Fix positive $d,A,h,p$. Uniformly for all sufficiently large $n$ and profiled
systems on $3n$ vertices with $m\ge dn\log n$, let $1\le t\le m$, $2t^2+1\le m$ and $tn/m\le A$.
Set $z=e^{-tn/m}$ and choose $T$ uniformly of size $t$. For every triple the probability of
retention failure at precision $h$ is at most $p$. For every present triple the same bound holds
conditional on its inclusion in $T$. The inequalities are expressed as counts in their respective
sample spaces. They cover zero weights as well as substantial weights.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (88),
(96)–(100))][kahn2023shamir];
the small-weight case uses the reference scale. -/
lemma forward_retention_laws {a r : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0)) (hr₀ : ∀ n, 0 ≤ r n) {C density A η p : ℝ}
    (hC : 0 ≤ C) (hden : 0 < density) (hA : 0 < A) (hη : 0 < η) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, ∀ (α : Type u) [DecidableEq α] (V : Finset α) (H : Finset (Finset α))
      (s : ℕ), weightProfile V n H (a n) (r n) C → density * n * log n ≤ H.card →
      (s + 1 : ℝ) * (n / (H.card : ℝ)) ≤ A → s + 1 ≤ H.card → 2 * (s + 1) ^ 2 + 1 ≤ H.card →
      let E := H.powersetCard (s + 1)
      let z := exp (-((s + 1 : ℝ) * (n / (H.card : ℝ))))
      let P := fun Z T => retentionFailure V H T Z n z η
      (∀ Z ∈ V.powersetCard 3, ((E.filter (P Z)).card : ℝ) ≤ p * E.card) ∧
      ∀ Z ∈ H, ((E.filter (fun T => Z ∈ T ∧ P Z T)).card : ℝ) ≤
        p * ((H.erase Z).powersetCard s).card := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (uniform_forward_retention.{u} ha hr hr₀ hC hden hA hη hp)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (N + 1), hn.eventually_ge_atTop (27 / (η * exp (-A)))]
    with n hn' hcap
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro α inst V H s hprof hm ht hsize hbirth
  let n := k + 1
  let z := exp (-((s + 1 : ℝ) * (n / (H.card : ℝ))))
  let P := fun Z T => retentionFailure V H T Z n z η
  have hm₀ : H.Nonempty := card_pos.mp (by omega)
  have hz : 0 < z := exp_pos _
  have hz' : z ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hlo : exp (-A) ≤ z := exp_le_exp.mpr (neg_le_neg ht)
  have href : 0 ≤ referenceWeight V H n := by dsimp only [referenceWeight]; positivity
  have hc := cutoff_le_scale V H (Nat.succ_pos k) hprof.1 hprof.2.1 hm₀
    (mul_pos hη (exp_pos _)) hcap
  have htr (Z : Finset α) (hZ : Z ∈ V.powersetCard 3) (U : Finset (Finset α)) (j : ℕ)
      (hG : survivingEdges H Z ⊆ U) (hU : U.Nonempty) (hj : U.card ≤ H.card)
      (hj' : H.card ≤ U.card + 1) (ht' : j ≤ s + 1) (ht'' : s + 1 ≤ j + 1)
      (hjU : j ≤ U.card) (h₂ : 2 * j ^ 2 ≤ U.card) :
      (((U.powersetCard j).filter (P Z)).card : ℝ) ≤ p * (U.powersetCard j).card := by
    by_cases hw : (matchings V H).card * exp (-(4 * log (n : ℝ))) ≤ (matchWeight V H Z : ℝ)
    · have he := hN k (by omega) α V H U Z j (s + 1) hprof (by simpa [n] using hm)
        (by simpa [n] using ht) hZ (by simpa [n] using hw) hG hU hj hj' ht' ht'' hjU h₂
      have hpos : (0 : ℝ) < (U.powersetCard j).card := by simp [Nat.choose_pos hjU]
      apply (div_le_iff₀ hpos).mp
      apply le_trans _ he
      apply div_le_div_of_nonneg_right _ hpos.le
      apply Nat.cast_le.mpr
      apply card_le_card
      intro T hT
      obtain ⟨hT, hh⟩ := mem_filter.mp hT
      refine mem_filter.mpr ⟨hT, ?_⟩
      have hcenter : exp (-(((s + 1 : ℕ) : ℝ) * (((k : ℝ) + 1) / H.card))) = z := by
        simp only [z, n, Nat.cast_add_one]
      rw [hcenter]
      exact (mul_le_mul_of_nonneg_left (le_max_left ..) (mul_pos hη hz).le).trans hh.le
    · have hlow := (lt_of_not_ge hw).le.trans (hc.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlo hη.le) href))
      have hem : (U.powersetCard j).filter (P Z) = ∅ := filter_eq_empty_iff.mpr fun T _ =>
        retention_small V Z H T n hz hz' hη hlow
      rw [hem, card_empty, Nat.cast_zero]; positivity
  constructor
  · intro Z hZ
    exact htr Z hZ H (s + 1) (filter_subset _ _) hm₀ le_rfl (by omega) le_rfl (by omega)
      hsize (by omega)
  · intro Z hZ
    have hZ' := hprof.2.1 hZ
    have hne : Z.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hZ').2]; decide)
    have hsub : survivingEdges H Z ⊆ H.erase Z := fun e he => mem_erase.mpr
      ⟨fun heq => hne.ne_empty (disjoint_self.mp (heq ▸ (mem_filter.mp he).2)),
        (mem_filter.mp he).1⟩
    have he := card_erase_of_mem hZ
    have hs₂ : s ^ 2 ≤ (s + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ s) 2
    have hspos : 0 < (s + 1) ^ 2 := pow_pos (Nat.zero_lt_succ s) 2
    have hb := htr Z hZ' (H.erase Z) s hsub (card_pos.mp (by omega)) (by omega) (by omega)
      (Nat.le_succ s) le_rfl (by omega) (by omega)
    rw [distinguished_count H hZ s (P Z)]
    have hsame (T : Finset (Finset α)) : P Z (insert Z T) ↔ P Z T := by
      simp only [P, retentionFailure, insert_deletion_weight V Z hne H T]
    exact (congrArg (fun S : Finset (Finset (Finset α)) => (S.card : ℝ))
      (filter_congr fun T _ => hsame T)).trans_le hb

end

end MathlibExt.Combinatorics.Shamir
