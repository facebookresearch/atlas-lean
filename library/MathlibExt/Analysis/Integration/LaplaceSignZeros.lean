/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-! # Real zeros of finite-interval Laplace transforms -/

public section

open Set Filter MeasureTheory Finset Real
open scoped Topology

namespace intervalIntegral

private noncomputable abbrev transform (a b c : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  ∫ x in a..b, f x * exp (s * (x - c))

private lemma center_shift (a b c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    transform a b c f s = exp (-(s*c)) * ∫ x in a..b, f x * exp (s*x) := by
  rw [← integral_const_mul]; apply integral_congr; intro x _
  dsimp only; rw [mul_sub, sub_eq_add_neg, exp_add]; ring

private lemma deriv_transform {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (c s : ℝ) : HasDerivAt (transform a b c f) (transform a b c (fun x => (x-c)*f x) s) s := by
  let F (u x : ℝ) := f x * exp (u * (x - c))
  let G (u x : ℝ) := (x-c) * f x * exp (u * (x - c))
  let M (x : ℝ) := |(x-c) * f x| * exp ((|s|+1) * |x-c|)
  have hcF (u : ℝ) : ContinuousOn (F u) (uIcc a b) := by rw [uIcc_of_le hab.le]; dsimp [F]; fun_prop
  have hcG (u : ℝ) : ContinuousOn (G u) (uIcc a b) := by rw [uIcc_of_le hab.le]; dsimp [G]; fun_prop
  have hcM : ContinuousOn M (uIcc a b) := by rw [uIcc_of_le hab.le]; dsimp [M]; fun_prop
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := G)
    (bound := M) (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun u => ((hcF u).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc) (hcF s).intervalIntegrable
    (((hcG s).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun x _ u hu => ?_) hcM.intervalIntegrable
    (Eventually.of_forall fun x _ u _ => ?_)).2
  · have hu' : |u - s| < 1 := by simpa [Real.dist_eq] using hu
    have h₁ : |u| ≤ |s| + 1 := by linarith [abs_sub_abs_le_abs_sub u s]
    change |(x - c) * f x * exp (u * (x - c))| ≤ _
    rw [abs_mul, abs_of_pos (exp_pos _)]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (abs_nonneg _)
    exact (le_abs_self _).trans ((abs_mul ..).le.trans
      (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)))
  · exact (((hasDerivAt_id' u).mul_const (x-c)).exp.const_mul (f x)).congr_deriv (by ring)

private lemma impossible_zeros {a b : ℝ} (hab : a < b) (C : List ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hs : ∀ x ∈ Icc a b, 0 ≤ (C.map (x - ·)).prod * f x)
    (hp : ∃ x ∈ Icc a b, 0 < (C.map (x - ·)).prod * f x)
    (r : Fin (C.length + 1) → ℝ) (hr : StrictMono r)
    (hz : ∀ i, ∫ x in a..b, f x * exp (r i * x) = 0) : False := by
  induction C generalizing f with
  | nil =>
    obtain ⟨y, hy, hpos⟩ := hp
    have h := integral_pos (f := fun x => f x * exp (r 0 * x)) hab (by fun_prop)
      (fun x hx => mul_nonneg (by simpa using hs x (Ioc_subset_Icc_self hx)) (exp_pos _).le)
      ⟨y, hy, mul_pos (by simpa using hpos) (exp_pos _)⟩
    exact h.ne' (hz 0)
  | cons c cs ih =>
    let g (x : ℝ) := (x - c) * f x
    have hg : ContinuousOn g (Icc a b) := by dsimp [g]; fun_prop
    have hh (s : ℝ) := deriv_transform hab hf c s
    have hc : Continuous (transform a b c f) := continuous_iff_continuousAt.mpr fun s =>
      (hh s).continuousAt
    have hzero (i) : transform a b c f (r i) = 0 := by rw [center_shift, hz i, mul_zero]
    have gaps (i : Fin (cs.length + 1)) : ∃ z ∈ Ioo (r i.castSucc) (r i.succ),
        transform a b c g z = 0 :=
      exists_hasDerivAt_eq_zero (hr Fin.castSucc_lt_succ) hc.continuousOn
        ((hzero _).trans (hzero _).symm) (fun z _ => hh z)
    choose z hgap hroot using gaps
    have hm : StrictMono z := by
      intro i j hij
      have hi : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hij
      exact ((hgap i).2.trans_le (hr.monotone hi)).trans (hgap j).1
    refine ih hg (fun x hx => ?_) ?_ z hm (fun i => ?_)
    · simpa [g, mul_left_comm, mul_assoc] using hs x hx
    · obtain ⟨x,hx,hpos⟩ := hp; exact ⟨x, hx, by simpa [g, mul_left_comm, mul_assoc] using hpos⟩
    · have h := hroot i; rw [center_shift] at h
      exact (mul_eq_zero.mp h).resolve_left (exp_ne_zero _)

/-- **Real zeros of a Laplace transform with a polynomial sign certificate.** Let $a<b$ and let
$f:[a,b]\to\mathbb R$ be continuous. Suppose $c_1,\ldots,c_n$ are real numbers such that
$f(x)\prod_{j=1}^n(x-c_j)$ is nonnegative throughout $[a,b]$ and positive somewhere there.
Then $s\mapsto\int_a^b f(x)e^{sx}\,dx$ has at most $n$ distinct real zeros.

Source: G. J. O. Jameson, *Counting zeros of generalised polynomials: Descartes' rule of signs and
Laguerre's extensions*, The Mathematical Gazette 90 (no. 518), July 2006, 223–234,
[DOI](https://doi.org/10.1017/S0025557200179628), Lemma 4.5: if $\varphi$ is bounded on $(a,b)$
with $m$ sign changes, then $\int_a^b\varphi(t)e^{tx}\,dt$ has at most $m$ real zeros. The proof
given here, by Rolle's theorem and induction on the sign factors, is our own. -/
theorem exists_finset_laplace_zeros_of_sign {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (C : List ℝ)
    (hs : ∀ x ∈ Icc a b, 0 ≤ (C.map (x - ·)).prod * f x)
    (hp : ∃ x ∈ Icc a b, 0 < (C.map (x - ·)).prod * f x) :
    ∃ Z : Finset ℝ, Z.card ≤ C.length ∧ ∀ s, s ∈ Z ↔ (∫ x in a..b, f x * exp (s*x)) = 0 := by
  classical
  let S := {s : ℝ | (∫ x in a..b, f x * exp (s*x)) = 0}
  have hc (Z : Finset ℝ) (h : (Z : Set ℝ) ⊆ S) : Z.card ≤ C.length := by
    by_contra! hgt
    obtain ⟨T,hT,hcard⟩ := Z.exists_subset_card_eq hgt
    exact impossible_zeros hab C hf hs hp (T.orderEmbOfFin hcard) (T.orderEmbOfFin hcard).strictMono
      (fun i => h (hT (T.orderEmbOfFin_mem hcard i)))
  have hfin : S.Finite := by
    by_contra! hinf; obtain ⟨T,hT,hcard⟩ := hinf.exists_subset_card_eq (C.length + 1)
    have := hc T hT; omega
  exact ⟨hfin.toFinset, hc _ (by simp), fun s => hfin.mem_toFinset⟩

/-- **A simple crossing for a balanced exponential integral.** Let $a<b$, let $f$ be continuous
on $[a,b]$, and put $L(s)=\int_a^b f(x)e^{sx}\,dx$. Suppose $(x-c)f(x)$ is nonnegative on
$[a,b]$ and positive somewhere there for a real $c$. If $L(s_0)=0$, then $L'(s_0)>0$;
for every real $s$, $L(s)<0$ exactly when $s<s_0$ and $L(s)>0$ exactly when $s>s_0$.

Source: proved here. -/
theorem laplace_simple_crossing {a b c s₀ : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hs : ∀ x ∈ Icc a b, 0 ≤ (x - c) * f x)
    (hp : ∃ x ∈ Icc a b, 0 < (x - c) * f x) (h₀ : (∫ x in a..b, f x * exp (s₀ * x)) = 0) :
    let L (s : ℝ) := ∫ x in a..b, f x * exp (s*x)
    0 < deriv L s₀ ∧ ∀ s, (L s < 0 ↔ s < s₀) ∧ (0 < L s ↔ s₀ < s) := by
  intro L
  let J := transform a b c f
  have hd (s : ℝ) := deriv_transform hab hf c s
  have hpos (s : ℝ) : 0 < deriv J s := by
    rw [(hd s).deriv]
    obtain ⟨y,hy,hy'⟩ := hp
    exact integral_pos hab (by fun_prop) (fun x hx => mul_nonneg (hs x (Ioc_subset_Icc_self hx))
      (exp_pos _).le) ⟨y, hy, mul_pos hy' (exp_pos _)⟩
  have hm : StrictMono J := strictMono_of_deriv_pos hpos
  have he (s : ℝ) : J s = exp (-(s*c)) * L s := center_shift ..
  have hz : J s₀ = 0 := by rw [he, show L s₀ = 0 from h₀, mul_zero]
  have hrep : L = fun s => exp (s*c) * J s := by
    funext s; rw [he, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  constructor
  · have d := ((((hasDerivAt_id' s₀).mul_const c).exp).fun_mul (hd s₀)).deriv
    change deriv (fun s => exp (s*c) * J s) s₀ = _ at d
    rw [hrep, d]; change 0 < _ * J s₀ + exp (s₀*c) * _
    rw [hz, mul_zero, zero_add, ← (hd s₀).deriv]
    exact mul_pos (exp_pos _) (hpos _)
  · intro s
    have h₁ := hm.lt_iff_lt (a := s) (b := s₀)
    have h₂ := hm.lt_iff_lt (a := s₀) (b := s)
    rw [hz, he] at h₁ h₂
    have hneg : exp (-(s*c)) * L s < 0 ↔ L s < 0 := by
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (exp_pos (-(s*c))) (b := L s) (c := 0))
    simpa only [hneg, mul_pos_iff_of_pos_left (exp_pos _)] using And.intro h₁ h₂

end intervalIntegral
