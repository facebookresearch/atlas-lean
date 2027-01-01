/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open MeasureTheory Real Set Finset

/-- **A sixth batch span detects hidden tail shapes after two smaller spans have been matched.**
Draw one of finitely many latent classes for the entire batch, then iid observations from its
asymmetric Laplace law. Scales may vary freely. For each class put $t=w(1-w)$, where $w$ is the
left-tail probability. A homogeneous shape matching the ratio of four-draw and two-draw spans
gives an upper bound on the six-draw mean span at the observed scale. Its exact deficit is a
weighted sum of squared shape departures. Equality holds only at a common shape up to
reflection among positive-probability classes, regardless of class scales or locations.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent samples. The sixth-span
test for mixtures of two-sided exponential shapes is proved here. -/
theorem six_batch_span_heterogeneity {I : Type*} [Fintype I] (p s w : I → ℝ)
    (nn : ∀ i, 0 ≤ p i) (unit : ∑ i, p i = 1) (sc : ∀ i, 0 < s i)
    (side : ∀ i, w i ∈ Ioo (0 : ℝ) 1) :
    let J := fun (w l : ℝ) (k : ℕ) => ∫ x : ℝ in Ioi 0,(w*exp (-x/l))^k
    let A := fun i k => J (w i) (s i*w i) k+J (1-w i) (s i*(1-w i)) k
    let T := fun i => w i*(1-w i)
    let B := fun i => s i*(1-T i)
    let r4 := ∑ i,p i*(4*A i 1-6*A i 2+4*A i 3-2*A i 4)
    let r6 := ∑ i,p i*(6*A i 1-15*A i 2+20*A i 3-15*A i 4+6*A i 5-2*A i 6)
    let r2 := ∑ i,p i*(2*A i 1-2*A i 2)
    let X := fun t : ℝ => t^2/(1-t)
    let F := fun t : ℝ => 137/60+43/60*X t-t*X t/15
    0<r2 ∧ (∃ t∈Ioc (0:ℝ) (1/4),r4=r2*(11/6+X t/6)) ∧
      ∀ t∈Ioc (0:ℝ) (1/4),r4=r2*(11/6+X t/6) →
        r2*F t-r6=(∑ i,p i*B i*(T i-t)^2*((2-t)*T i+t)/((2-t)*(1-T i)))/15 ∧
          r6≤r2*F t ∧ (r6=r2*F t ↔ ∀ i,0<p i → T i=t) := by
  intro J A T B r4 r6 r2 X F
  have moment w l k (pl : 0<l) (pk : 0<k) : J w l k=w^k*l/k := by
    have pos : 0<(k:ℝ) := by exact_mod_cast pk
    have neg : -(k:ℝ)/l<0 := div_neg_of_neg_of_pos (neg_neg_of_pos pos) pl
    have shape (x : ℝ) : (w*exp (-x/l))^k=w^k*exp ((-(k:ℝ)/l)*x) := by
      rw [mul_pow,←exp_nat_mul]; congr 2; ring
    dsimp only [J]; simp_rw [shape]
    rw [integral_const_mul,integral_exp_mul_Ioi neg,mul_zero,exp_zero]
    field_simp
  have box i : T i∈Ioc (0:ℝ) (1/4) := ⟨mul_pos (side i).1 (sub_pos.mpr (side i).2),
    by dsimp only [T]; nlinarith only [sq_nonneg (w i-1/2)]⟩
  have small i : 0<1-T i := by linarith only [(box i).2]
  have positive i : 0<B i := mul_pos (sc i) (small i)
  have e i k (pk : 0<k) : A i k=(w i)^k*(s i*w i)/k+(1-w i)^k*(s i*(1-w i))/k := by
    dsimp only [A]; rw [moment _ _ _ (mul_pos (sc _) (side i).1) pk,
      moment _ _ _ (mul_pos (sc _) (sub_pos.mpr (side i).2)) pk]
  have one i : 2*A i 1-2*A i 2=B i := by rw [e i 1 (by decide),e i 2 (by decide)]; dsimp [B,T]; ring
  have four i : 4*A i 1-6*A i 2+4*A i 3-2*A i 4=B i*(11/6+X (T i)/6) := by
    rw [e i 1 (by decide),e i 2 (by decide),e i 3 (by decide),e i 4 (by decide)]
    dsimp only [B,X]; field_simp [(small i).ne']; dsimp only [T]; ring
  have six i : 6*A i 1-15*A i 2+20*A i 3-15*A i 4+6*A i 5-2*A i 6=B i*F (T i) := by
    rw [e i 1 (by decide),e i 2 (by decide),e i 3 (by decide),e i 4 (by decide),
      e i 5 (by decide),e i 6 (by decide)]
    dsimp only [F,B,X]; field_simp [(small i).ne']; dsimp only [T]; ring
  have b2 : r2=∑ i,p i*B i := by dsimp only [r2]; simp_rw [one]
  have b4 : r4=∑ i,p i*(B i*(11/6+X (T i)/6)) := by dsimp only [r4]; simp_rw [four]
  have b6 : r6=∑ i,p i*(B i*F (T i)) := by dsimp only [r6]; simp_rw [six]
  have live : ∃ i,0<p i := by by_contra! h; have z i := le_antisymm (h i) (nn i); simp [z] at unit
  obtain ⟨j,pj⟩ := live
  have bpos : 0<r2 := b2 ▸ sum_pos' (fun i _ => mul_nonneg (nn i) (positive i).le)
    ⟨j,mem_univ _,mul_pos pj (positive _)⟩
  let m := (∑ i,p i*B i*X (T i))/r2
  have avg : ∑ i,p i*B i*X (T i)=r2*m := by dsimp only [m]; field_simp
  have collect : r4=r2*(11/6+m/6) := by
    rw [b4]; have id i : p i*(B i*(11/6+X (T i)/6))=p i*B i*(11/6)+(p i*B i*X (T i))/6 := by ring
    simp_rw [id]; rw [sum_add_distrib,←sum_mul,←sum_div,←b2,avg]; ring
  refine ⟨bpos,?_,?_⟩
  · have mx i : 0<X (T i) ∧ X (T i)≤X (1/4) := by
      have z := (box i).1; have l := (box i).2
      refine ⟨div_pos (sq_pos_of_pos z) (small i),?_⟩; dsimp only [X]; norm_num
      apply (div_le_iff₀ (small i)).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr l) (show 0≤T i+1/3 by linarith)]
    have pm : 0<m := div_pos (sum_pos' (fun i _ =>
      mul_nonneg (mul_nonneg (nn i) (positive i).le) (mx i).1.le)
      ⟨j,mem_univ _,mul_pos (mul_pos pj (positive j)) (mx j).1⟩) bpos
    have upper := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (mx i).2 (mul_nonneg (nn i) (positive i).le)
    rw [avg,←sum_mul,←b2] at upper
    have con : ContinuousOn X (Icc (0:ℝ) (1/4)) := by
      intro t ht; dsimp only [X]; fun_prop (disch := linarith only [ht.2])
    obtain ⟨t,ht,val⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1/4) con
      (show m∈Icc (X 0) (X (1/4)) from ⟨by simpa [X] using pm.le,
        (mul_le_mul_iff_right₀ bpos).mp upper⟩)
    exact ⟨t,⟨lt_of_le_of_ne ht.1 (by rintro rfl; simp [X] at val; linarith),ht.2⟩,val ▸ collect⟩
  · intro t ht fitted
    have pm : 0<2-t := by linarith only [ht.2]
    have tm : 0<1-t := by linarith only [ht.2]
    have mt : m=X t := mul_left_cancel₀ bpos.ne'
      (show r2*m=r2*X t by linarith only [collect,fitted])
    let c := t*(3-2*t)/(2-t); let d := fun i => (T i-t)^2*((2-t)*T i+t)/((2-t)*(1-T i))
    have tangent i : T i*X (T i)-t*X t-c*(X (T i)-X t)=d i := by
      dsimp only [X,c,d]; field_simp [pm.ne',tm.ne',(small i).ne']; ring
    have coef i : 0<((2-t)*T i+t)/((2-t)*(1-T i)) :=
      div_pos (add_pos (mul_pos pm (box i).1) ht.1) (mul_pos pm (small i))
    have eq : r2*F t-r6=(∑ i,p i*B i*d i)/15 := by
      have id i : p i*B i*d i=15*((p i*B i)*F t-p i*(B i*F (T i)))+
          (43/4-c)*(p i*B i*X (T i)-(p i*B i)*X t) := by
        dsimp only [F]; linear_combination -(p i*B i)*(tangent i)
      simp_rw [id]
      rw [sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,sum_sub_distrib,←sum_mul,←sum_mul,
        ←b2,←b6,avg,mt]; ring
    have alt i : p i*B i*d i=p i*B i*(T i-t)^2*((2-t)*T i+t)/((2-t)*(1-T i)) := by
      dsimp only [d]; ring
    have dn i : 0≤p i*B i*d i := by
      dsimp only [d]; rw [mul_div_assoc]
      exact mul_nonneg (mul_nonneg (nn i) (positive i).le) (mul_nonneg (sq_nonneg _) (coef i).le)
    have le := sum_nonneg (s := univ) fun i _ => dn i
    refine ⟨by simpa only [←alt] using eq,by linarith only [le,eq],⟨?_,?_⟩⟩
    · intro equal i pi; have z := single_le_sum (s := univ) (fun i _ => dn i) (mem_univ i)
      have zd : p i*B i*d i=0 := le_antisymm (by linarith only [eq,equal,z]) (dn i)
      have zero := (mul_eq_zero.mp zd).resolve_left (mul_pos pi (positive i)).ne'
      dsimp only [d] at zero; rw [mul_div_assoc] at zero
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_right (coef i).ne'))
    · intro equal; have z : ∑ i,p i*B i*d i=0 := by
        apply sum_eq_zero; intro i _; rcases (nn i).eq_or_lt with h|h
        · rw [←h]; ring
        · simp [d,equal i h]
      linarith only [eq,z]

end MathlibExt.Probability
