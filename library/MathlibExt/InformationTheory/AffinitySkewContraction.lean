/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset Set

/-- **Affinity bounds the optimized binary skew Le Cam factor.**
For two positive probability rows $p,q$ on a finite alphabet, write $A=\sum_y\sqrt{p_yq_y}$.
At input bias $t\in(0,1)$ the skew factor is $F(t)=t(1-t)\sum_y(p_y-q_y)^2/[tp_y+(1-t)q_y]$;
it equals $1-\sum_y p_yq_y/[tp_y+(1-t)q_y]$ and is at most $1-A^2$. At the fair bias
$t=1/2$ it is at least $1-A$. Hence the supremum of $F$ over $(0,1)$ lies between $1-A$ and
$1-A^2$. Equivalently the bounds are $H^2/2$ and $H^2-H^4/4$ for squared Hellinger distance
$H^2=2-2A$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Theorem 33.6(d–e), (33.6), p. 631: for a binary-input channel the KL
contraction coefficient $\eta_{KL}$ equals the optimized skew Le Cam divergence $LC_{\max}$
(here the supremum of $F$), and $\tfrac12H^2\le\eta_{KL}\le H^2-H^4/4$, so
$\tfrac12H^2\le LC_{\max}\le H^2-H^4/4$; here $H^2=2-2A$ by (7.5). The fair-bias lower
bound $1-A\le F(1/2)$ is the left inequality of (7.35), p. 133 (not read; unverified), since
$F(1/2)$ is the Le Cam divergence (7.7) (not read; unverified). The identity for $F(t)$ and
the per-bias upper bound are the Cauchy–Schwarz step in the proof of Theorem 21 in Appendix B of
Y. Polyanskiy and Y. Wu, "Strong data-processing inequalities for channels and Bayesian
networks" (arXiv:1508.06025v4, pp. 27–28) (not read; unverified), to which the book's proof of
Theorem 33.6(e), p. 632, refers: for every $\beta\in(0,1)$,
$(\int\sqrt{dP\,dQ})^2\le\int dP\,dQ/(\beta dP+\bar\beta dQ)=1-LC_\beta(P\Vert Q)$, where
$LC_\beta(P\Vert Q)=\beta\bar\beta\int(P-Q)^2/(\beta P+\bar\beta Q)$ is $F(\beta)$ here. The
identification with the KL coefficient is not proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem affinity_skew_contraction {Y : Type*} [Fintype Y] (p q : Y → ℝ)
    (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (pn : ∑ y, p y = 1) (qn : ∑ y, q y = 1) :
    let A := ∑ y, √(p y * q y)
    let m := fun t y => t * p y + (1 - t) * q y
    let F := fun t => t * (1 - t) * ∑ y, (p y - q y) ^ 2 / m t y
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, F t = 1 - ∑ y, p y * q y / m t y ∧ F t ≤ 1 - A ^ 2) ∧
      1 - A ≤ F (1 / 2) ∧ 1 - A ≤ sSup (F '' Set.Ioo 0 1) ∧
        sSup (F '' Set.Ioo 0 1) ≤ 1 - A ^ 2 := by
  intro A m F
  have main t (ht : t ∈ Set.Ioo (0:ℝ) 1) : F t=1-(∑ y,p y*q y/m t y) ∧ F t ≤ 1-A^2 := by
    have mp y : 0<m t y := add_pos (mul_pos ht.1 (hp _)) (mul_pos (sub_pos.mpr ht.2) (hq _))
    have atom y : t*(1-t)*((p y-q y)^2/m t y) = (1-t)*p y+t*q y-p y*q y/m t y := by
      field_simp [(mp y).ne']; dsimp only [m]; ring
    have eq : F t=1-(∑ y,p y*q y/m t y) := by
      dsimp only [F]; rw [mul_sum]
      simp_rw [atom,sum_sub_distrib,sum_add_distrib,← mul_sum,pn,qn]; ring
    have mn : (∑ y,m t y)=1 := by dsimp [m]; rw [sum_add_distrib,← mul_sum,← mul_sum,pn,qn]; ring
    have lb := sq_sum_div_le_sum_sq_div univ (fun y => √(p y*q y)) (fun y _ => mp y)
    simp only [mn,div_one,sq_sqrt (mul_pos (hp _) (hq _)).le] at lb
    refine ⟨eq,?_⟩; rw [eq]; dsimp only [A]; linarith
  have half : (1/2:ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have lb : 1-A ≤ F (1/2) := by
    rw [(main _ half).1]; apply sub_le_sub_left; apply sum_le_sum; intro y _
    have pos := mul_pos (hp y) (hq y); let z := √(p y*q y)
    have zz : z^2=p y*q y := sq_sqrt pos.le
    have am : 2*z≤p y+q y := by
      dsimp only [z]; rw [sqrt_mul (hp y).le]; nlinarith [sq_nonneg (√(p y)-√(q y)),
        sq_sqrt (hp y).le,sq_sqrt (hq y).le]
    change _ ≤ z; apply (div_le_iff₀ (show 0<m (1/2) y by dsimp [m]; linarith [hp y,hq y])).mpr
    dsimp only [m]; nlinarith [mul_le_mul_of_nonneg_left am (sqrt_nonneg (p y*q y))]
  have bdd : BddAbove (F '' Set.Ioo 0 1) := ⟨1-A^2,fun _ ⟨t,ht,h⟩ => h ▸ (main t ht).2⟩
  exact ⟨main,lb,lb.trans (le_csSup bdd ⟨_,half,rfl⟩),csSup_le ⟨_,⟨_,half,rfl⟩⟩
    (fun _ ⟨t,ht,h⟩ => h ▸ (main t ht).2)⟩

end InformationTheory
