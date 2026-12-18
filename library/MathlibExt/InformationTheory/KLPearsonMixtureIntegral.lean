/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

universe u

open Real Finset MeasureTheory

private lemma klPath {I : Type*} [Fintype I] (p q : I → ℝ) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) (tot : ∑ i, p i = ∑ i, q i) :
    (∑ i, p i*log (p i/q i)) = ∫ t in (0:ℝ)..1, t*∑ i, (p i-q i)^2/((1-t)*p i+t*q i) := by
  let m := fun t i => (1-t)*p i+t*q i
  have pos t (ht : t ∈ Set.Icc (0:ℝ) 1) i : 0 < m t i := by
    rcases eq_or_lt_of_le ht.1 with h|h
    · simp [m,← h,hp]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hp i).le) (mul_pos h (hq i))
  let F := fun t => ∑ i, p i*(log (p i)-log (m t i))
  let G := fun t => t*∑ i, (p i-q i)^2/m t i
  have d t (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt F (G t) t := by
    have dm i : HasDerivAt (fun x => m x i) (q i-p i) t := by
      have a := (((hasDerivAt_id t).const_sub 1).mul_const (p i)).add
        ((hasDerivAt_id t).mul_const (q i))
      change HasDerivAt (fun x => m x i) _ t at a; convert a using 1; ring
    have sum := HasDerivAt.fun_sum (u := univ) (fun i _ =>
       (((dm i).log (pos t ht i).ne').const_sub (log (p i))).const_mul (p i))
    have row i : p i*(0-(q i-p i)/m t i) = (p i-q i)+t*((p i-q i)^2/m t i) := by
      field_simp [(pos t ht i).ne']; dsimp [m]; ring
    change HasDerivAt F (∑ i, p i*(-((q i-p i)/m t i))) t at sum
    have eq i : p i*(-((q i-p i)/m t i)) = (p i-q i)+t*((p i-q i)^2/m t i) := by simpa using row i
    simp_rw [eq,sum_add_distrib,← mul_sum,sum_sub_distrib,tot,sub_self,zero_add] at sum; exact sum
  have cont : ContinuousOn G (Set.Icc 0 1) := by
    dsimp only [G]; fun_prop (disch := exact fun x hx => (pos x hx _).ne')
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1) (f := F) (f' := G)
    (by simpa using d) (cont.intervalIntegrable_of_Icc zero_le_one)
  rw [e]; dsimp only [F,m]
  simp only [sub_zero,sub_self,one_mul,zero_mul,add_zero,zero_add,mul_zero,sum_const_zero]
  simp_rw [log_div (hp _).ne' (hq _).ne']

/-- **Integrating Pearson contraction along mixtures gives KL contraction.**
Consider strictly positive laws $P,Q$ on one finite alphabet and $P',Q'$ on another. Write
$R_t=(1-t)P+tQ$ and $R'_t=(1-t)P'+tQ'$. Relative entropy $D(P\Vert Q)$ in nats is the
integral over $0\le t\le1$ of $t\sum_i(P_i-Q_i)^2/R_t(i)$. Equivalently the integrand for
$t>0$ is $\chi^2(P\Vert R_t)/t$, where Pearson divergence is $\sum_i(P_i-R_i)^2/R_i$.
If every mixture on the second path has Pearson divergence at most $c$ times the corresponding
first-path divergence from its starting law, then $D(P'\Vert Q')\le cD(P\Vert Q)$. The same
formulas hold for positive weights of equal total within each pair, and for real $c$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.2, proof of Theorem 33.6(b), p. 632, uses integration along mixtures to
transfer Pearson contraction to KL contraction. This formalization derives the weighted
unit-interval identity by differentiation and proves the comparison for two paths of positive
weights, with equal totals within each pair.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem kl_pearson_mixture_integral {X Y : Type u} [Fintype X] [Fintype Y]
    (P Q : X → ℝ) (U V : Y → ℝ) (p0 : ∀ x, 0 < P x) (q0 : ∀ x, 0 < Q x)
    (u0 : ∀ y, 0 < U y) (v0 : ∀ y, 0 < V y) (pq : ∑ x, P x = ∑ x, Q x)
    (uv : ∑ y, U y = ∑ y, V y) (c : ℝ) :
    let mix := fun {I : Type u} (p q : I → ℝ) t i => (1-t)*p i+t*q i
    let K := fun {I : Type u} [Fintype I] (p q : I → ℝ) => ∑ i, p i*log (p i/q i)
    let chi := fun {I : Type u} [Fintype I] (p r : I → ℝ) => ∑ i, (p i-r i)^2/r i
    K P Q = (∫ t in (0:ℝ)..1, t*∑ i, (P i-Q i)^2/(mix P Q t i)) ∧
      ((∀ t ∈ Set.Ioc (0:ℝ) 1, chi U (mix U V t) ≤ c*chi P (mix P Q t)) → K U V ≤ c*K P Q) := by
  intro mix K chi; refine ⟨klPath P Q p0 q0 pq,?_⟩; intro hyp
  change (∑ i, U i*log (U i/V i)) ≤ c*∑ i, P i*log (P i/Q i)
  rw [klPath U V u0 v0 uv,klPath P Q p0 q0 pq,← intervalIntegral.integral_const_mul]
  have integ {I : Type u} [Fintype I] (p q : I → ℝ) (ap : ∀ i, 0 < p i) (aq : ∀ i, 0 < q i) :
      IntervalIntegrable (fun t => t*∑ i, (p i-q i)^2/((1-t)*p i+t*q i)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    refine continuousOn_id.mul (continuousOn_finsetSum _ (fun i _ =>
      continuousOn_const.div (by fun_prop) ?_))
    intro t ht; apply ne_of_gt; rcases eq_or_lt_of_le ht.1 with h|h
    · simp [← h,ap]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (ap i).le) (mul_pos h (aq i))
  apply intervalIntegral.integral_mono_on zero_le_one (integ U V u0 v0)
    ((integ P Q p0 q0).const_mul c)
  intro t ht; rcases eq_or_lt_of_le ht.1 with h|h
  · simp [← h]
  · have r := hyp t ⟨h,ht.2⟩
    have e {I : Type u} [Fintype I] (p q : I → ℝ) : chi p (mix p q t) =
        t^2*∑ i, (p i-q i)^2/(mix p q t i) := by
      dsimp only [chi]; rw [mul_sum]; apply sum_congr rfl; intro i _; dsimp only [mix]; ring
    rw [e,e] at r
    have res := le_of_mul_le_mul_left (by
      simpa [sq,mul_assoc,mul_left_comm,mul_comm] using r :
      t*(t*∑ i, (U i-V i)^2/mix U V t i) ≤ t*(c*(t*∑ i, (P i-Q i)^2/mix P Q t i))) h
    exact res

end InformationTheory
