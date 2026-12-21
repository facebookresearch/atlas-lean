/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Real Set MeasureTheory ProbabilityTheory

/-- **A Gaussian threshold crossing has one optimal noise correlation.**
For a positive threshold $t$ and initial value $|x|<t$, maximize the probability that
$rx+\sqrt{1-r^2}\,Z$ exceeds $t$, where $Z$ is standard normal and $-1\le r\le1$.
The unique optimum is $r=x/t$, with probability $1-\Phi(\sqrt{t^2-x^2})$.
Both deterministic endpoints have crossing probability zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 11.12, p. 330, gives Gaussian noise as affine resampling of a
standard Gaussian. The sharp optimizing correlation and response for a positive threshold t and
a starting point |x|<t are proved here. -/
theorem gaussian_threshold_rate_maximum (t x : ℝ) (ht : 0 < t) (hx : |x| < t) :
    let μ := gaussianReal 0 1
    let P := fun r : ℝ => μ.real {z | t < r*x+sqrt (1-r^2)*z}
    let M := 1-cdf μ (sqrt (t^2-x^2))
    P (-1)=0 ∧ P 1=0 ∧ ∀ r ∈ Icc (-1:ℝ) 1, P r ≤ M ∧ (P r=M ↔ r=x/t) := by
  intro μ P M
  have inner : x/t ∈ Ioo (-1:ℝ) 1 := by
    constructor
    · apply (lt_div_iff₀ ht).mpr; linarith only [(abs_lt.mp hx).1]
    · exact (div_lt_one ht).mpr (abs_lt.mp hx).2
  have endpoint (r : ℝ) (h : r= -1 ∨ r=1) : P r=0 := by
    have e : {z : ℝ | t<r*x+sqrt (1-r^2)*z}=∅ := by
      ext z; rcases h with rfl|rfl <;> simp <;> linarith only [(abs_lt.mp hx).1,(abs_lt.mp hx).2]
    dsimp [P]; rw [e]; simp
  let k := sqrt (t^2-x^2)
  have sumpos : 0 < t+x := by linarith only [(abs_lt.mp hx).1]
  have kc := sq_sqrt (show 0 ≤ t^2-x^2 by
    nlinarith only [mul_pos (sub_pos.mpr (abs_lt.mp hx).2) sumpos])
  have cdfM : StrictMono (cdf μ) := strictMono_cdf_gaussianReal 0 one_ne_zero
  have Mp : 0 < M := by
    have h := cdfM (show k < k+1 by linarith)
    have hi := cdf_le_one (μ := μ) (x := k+1)
    change 0 < 1-cdf μ k; linarith
  refine ⟨endpoint _ (Or.inl rfl),endpoint _ (Or.inr rfl),?_⟩
  intro r hr; by_cases endpt : r= -1 ∨ r=1
  · rw [endpoint _ endpt]; refine ⟨Mp.le,?_⟩
    constructor
    · exact fun e => False.elim (Mp.ne' e.symm)
    · intro e; rcases endpt with h|h <;> rw [e] at h <;> linarith [inner.1,inner.2]
  have ri : r ∈ Ioo (-1:ℝ) 1 := ⟨lt_of_le_of_ne hr.1 (fun e => endpt (Or.inl e.symm)),
    lt_of_le_of_ne hr.2 (fun e => endpt (Or.inr e))⟩
  let s := sqrt (1-r^2)
  have rad : 0 < 1-r^2 := by
    nlinarith only [mul_pos (sub_pos.mpr ri.2) (show 0<1+r by linarith [ri.1])]
  have sp : 0 < s := sqrt_pos.mpr rad; have ss : s^2=1-r^2 := sq_sqrt rad.le
  let d := (t-r*x)/s
  have num : 0<t-r*x := by
    have rr : |r| ≤ 1 := (abs_le.mpr hr)
    have p := mul_le_mul_of_nonneg_right rr (abs_nonneg x)
    have h := le_abs_self (r*x); rw [abs_mul] at h; linarith
  have dp : 0 < d := div_pos num sp
  have pr : P r=1-cdf μ d := by
    have e : {z : ℝ | t<r*x+sqrt (1-r^2)*z}=(Iic d)ᶜ := by
      ext z; change t<r*x+s*z ↔ ¬z ≤ d; rw [not_le,div_lt_iff₀ sp]
      ring_nf; constructor <;> intro h <;> linarith
    dsimp only [P]; rw [e,measureReal_compl measurableSet_Iic,probReal_univ,cdf_eq_real]
  have scaled : (d^2-k^2)*s^2=(t*r-x)^2 := by
    dsimp only [d]; rw [div_pow]; field_simp [sp.ne']; dsimp only [k] at *; rw [kc,ss]; ring
  have dif := (mul_nonneg_iff_of_pos_right (sq_pos_of_pos sp)).mp (scaled ▸ sq_nonneg (t*r-x))
  have lo : k ≤ d := (sq_le_sq₀ (sqrt_nonneg _) dp.le).mp (by linarith only [dif])
  have eq : d=k ↔ r=x/t := by
    rw [eq_div_iff ht.ne']; constructor
    · intro e; rw [e,sub_self,zero_mul] at scaled; nlinarith only [scaled]
    · intro e
      have zero : t*r=x := by linarith
      rw [zero,sub_self,zero_pow two_ne_zero] at scaled
      have h := (mul_eq_zero.mp scaled).resolve_right (pow_ne_zero _ sp.ne')
      exact (sq_eq_sq₀ dp.le (sqrt_nonneg _)).mp (sub_eq_zero.mp h)
  rw [pr]; change 1-cdf μ d ≤ 1-cdf μ k ∧ _; refine ⟨by linarith only [cdfM.monotone lo],?_⟩
  change (1-cdf μ d=1-cdf μ k ↔ _); rw [sub_right_inj,cdfM.injective.eq_iff,eq]

end MathlibExt.Probability
