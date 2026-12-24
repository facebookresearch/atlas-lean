/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ScalarGaussianKL
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

namespace InformationTheory

open Real MeasureTheory ProbabilityTheory Set Filter
open MathlibExt.InformationTheory.ScalarGaussianKL
open scoped ENNReal

private lemma normal_log_density (c x : ℝ) : log (gaussianPDFReal c 1 x) =
    -log (√(2*π)) - (x-c)^2/2 := by
  have u : 0<√(2*π) := by positivity
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,log_mul (inv_ne_zero u.ne') (exp_ne_zero _),
    log_inv,log_exp];ring

private lemma normal_llr_split (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m : ℝ) (ac : μ ≪ volume) : llr μ (gaussianReal 0 1) =ᵐ[μ]
      fun x => llr μ (gaussianReal m 1) x + (m*x-m^2/2) := by
  have logform c : llr μ (gaussianReal c 1) =ᵐ[μ] fun x =>
      log (μ.rnDeriv volume x).toReal - log (gaussianPDFReal c 1 x) := by
    have ac' := ac.trans (gaussianReal_absolutelyContinuous' c one_ne_zero)
    filter_upwards [ac'.ae_le (Measure.rnDeriv_eq_div ac
        (gaussianReal_absolutelyContinuous c one_ne_zero)),
      ac.ae_le (rnDeriv_gaussianReal c 1),Measure.rnDeriv_pos ac,
      ac.ae_le (Measure.rnDeriv_lt_top μ volume)] with x h k pos fin
    rw [llr,h,k,ENNReal.toReal_div,show (gaussianPDF c 1 x).toReal=gaussianPDFReal c 1 x by
      rw [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)],
      log_div (ENNReal.toReal_pos pos.ne' fin.ne).ne' (gaussianPDFReal_pos _ _ _ one_ne_zero).ne']
  filter_upwards [logform 0,logform m] with x h k
  rw [h,k,normal_log_density,normal_log_density];ring

/-- **A mean constraint selects a unique translate of the standard normal in relative entropy.**
Take any probability law on the real line with finite first absolute moment and mean $m$.
Its KL divergence to the standard normal, in nats, is at least $m^2/2$, with equality exactly
for the normal law of mean $m$ and variance one. Moreover, for every $a>0$ with $a\le m$, the
divergence is at least $a^2/2$, it equals $a^2/2$ exactly when the law is $N(a,1)$, and the
divergence of $N(a,1)$ to the standard normal is $a^2/2$. The statement covers every such law,
including laws that are not absolutely continuous with respect to Lebesgue measure.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024: Part I, Exercise I.21(a,b), p. 178, which asks to show the lower bound
$(\mathbb E X)^2/2$ and asks for the constrained minimum, its minimizer and uniqueness;
Theorem 15.11, pp. 303-304 (not read; unverified), which states that the minimizer of the
divergence under a one-sided mean constraint is unique and is the tilting of the reference law
along $X$, with the Gaussian tilting example on p. 298 (not read; unverified), which identifies
the tilts of $N(0,1)$ as $N(\lambda,1)$, and Remark 15.5, p. 304 (not read; unverified), for the
other tail; and Exercise III.26(a), p. 336 (not read; unverified).
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_mean_halfspace_projection (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (fun x : ℝ => x) μ) :
    let m := ∫ x, x ∂μ
    let D := klDiv μ (gaussianReal 0 1)
    ENNReal.ofReal (m^2/2) ≤ D ∧ (D = ENNReal.ofReal (m^2/2) ↔ μ = gaussianReal m 1) ∧
      ∀ a : ℝ, 0 < a → a ≤ m → ENNReal.ofReal (a^2/2) ≤ D ∧
        (D = ENNReal.ofReal (a^2/2) ↔ μ = gaussianReal a 1) ∧
        klDiv (gaussianReal a 1) (gaussianReal 0 1) = ENNReal.ofReal (a^2/2) := by
  intro m D
  have val a : klDiv (gaussianReal a 1) (gaussianReal 0 1) = ENNReal.ofReal (a^2/2) := by
    simpa using klDiv_gaussianReal_same_variance a 0 1 zero_lt_one
  have core : ENNReal.ofReal (m^2/2) ≤ D ∧ (D = ENNReal.ofReal (m^2/2) ↔ μ = gaussianReal m 1) := by
    by_cases top : D = ∞
    · refine ⟨top ▸ le_top,⟨fun e => False.elim (ENNReal.ofReal_ne_top (e.symm.trans top)),?_⟩⟩
      intro e;exact (congrArg (fun ν => klDiv ν (gaussianReal 0 1)) e).trans (val m)
    have ⟨ac,int0⟩ := klDiv_ne_top_iff.mp top
    have acv := ac.trans (gaussianReal_absolutelyContinuous 0 one_ne_zero)
    have acm := acv.trans (gaussianReal_absolutelyContinuous' m one_ne_zero)
    have e := normal_llr_split μ m acv
    have iz : Integrable (fun x => m*x-m^2/2) μ := (hi.const_mul m).sub (integrable_const _)
    have im : Integrable (llr μ (gaussianReal m 1)) μ := (int0.sub iz).congr
      (e.mono fun x h => by change llr μ _ x - (m*x-m^2/2) = _;linarith)
    have topm := klDiv_ne_top acm im
    have avg : ∫ x,m*x-m^2/2 ∂μ=m^2/2 := by
      rw [integral_sub (hi.const_mul m) (integrable_const _),integral_const_mul,integral_const]
      change m*m-μ.real univ • (m^2/2)=_;rw [probReal_univ,one_smul];ring
    have v : D.toReal = (klDiv μ (gaussianReal m 1)).toReal + m^2/2 := by
      dsimp only [D];rw [toReal_klDiv ac int0,toReal_klDiv acm im,integral_congr_ae e,
        integral_add im iz,avg];simp
    have non := ENNReal.toReal_nonneg (a := klDiv μ (gaussianReal m 1))
    have o : (ENNReal.ofReal (m^2/2)).toReal=m^2/2 := ENNReal.toReal_ofReal (by positivity)
    refine ⟨(ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top top).mp (by linarith),⟨?_,?_⟩⟩
    · intro h;rw [h,o] at v
      apply klDiv_eq_zero_iff.mp
      exact ((ENNReal.toReal_eq_zero_iff _).mp (by linarith)).resolve_right topm
    · intro h;exact (congrArg (fun ν => klDiv ν (gaussianReal 0 1)) h).trans (val m)
  refine ⟨core.1,core.2,?_⟩
  intro a ha ham
  have le : a^2/2 ≤ m^2/2 := by gcongr
  refine ⟨(ENNReal.ofReal_le_ofReal le).trans core.1,⟨?_,?_⟩,val a⟩
  · intro h
    have z := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤a^2/2)).mp (core.1.trans_eq h)
    have eq : m=a := by nlinarith [mul_nonneg (sub_nonneg.mpr ham) (show 0<m+a by linarith).le]
    rw [← eq] at h ⊢;exact core.2.mp h
  · intro h;exact (congrArg (fun ν => klDiv ν (gaussianReal 0 1)) h).trans (val a)

end InformationTheory
