/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **A stability chord detects energy above the first and second Walsh levels.**
Let `f` be a real-valued function on the `n`-dimensional Boolean cube, with Fourier
coefficients $\hat f(S)$ under the uniform normalization ($\hat f(S)$ is the uniform average
of $f\chi_S$), and put $W_2=\sum_{|S|=2}\hat f(S)^2$. Write $\mathrm{Stab}_\rho[f]$ for its
noise stability (`boolNoiseStab`), which equals $\sum_S\rho^{|S|}\hat f(S)^2$; it is
evaluated here at arbitrary nonnegative reals $\rho$, not only on $[0,1]$, where it has its
probabilistic meaning. Let $0\le a<b$ and $0<u<1$ be reals and
$D=u\,\mathrm{Stab}_a[f]+(1-u)\,\mathrm{Stab}_b[f]-\mathrm{Stab}_{ua+(1-u)b}[f]$. Then
$D\ge u(1-u)(a-b)^2W_2$; equality holds exactly when $\hat f(S)=0$ for every $S$ with
$|S|>2$; and $D=0$ exactly when $\hat f(S)=0$ for every $S$ with $|S|>1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.41, p. 64, which asks for convexity of noise stability on
[0,1]. The strictness criterion for a nondegenerate chord (on the nonnegative axis for the
stability polynomial), the explicit level-two contribution, and equality in the resulting lower
bound are proved here. -/
theorem noise_stability_chord_rigidity {n : ℕ} (f : BoolCube n → ℝ) (a b u : ℝ)
    (ha : 0 ≤ a) (hb : a < b) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    let c := boolFourierCoeff n f
    let D := u*boolNoiseStab a f + (1-u)*boolNoiseStab b f - boolNoiseStab (u*a+(1-u)*b) f
    let L := u*(1-u)*(a-b)^2 * ∑ S : Finset (Fin n) with S.card = 2, c S^2
    L ≤ D ∧ (D = L ↔ ∀ S, 2 < S.card → c S = 0) ∧ (D = 0 ↔ ∀ S, 1 < S.card → c S = 0) := by
  classical
  intro c D L
  let q (k : ℕ) := u*a^k+(1-u)*b^k-(u*a+(1-u)*b)^k
  have q0 : q 0 = 0 := by simp [q]
  have q1 : q 1 = 0 := by simp [q]
  have q2 : q 2 = u*(1-u)*(a-b)^2 := by dsimp [q]; ring
  have pos k (hk : 1 < k) : 0 < q k := by
    have h := (strictConvexOn_pow hk).2 (show a ∈ Set.Ici 0 from ha)
      (show b ∈ Set.Ici 0 from ha.trans hb.le) hb.ne hu.1 (sub_pos.mpr hu.2)
      (show u+(1-u)=1 by ring)
    simpa [q,sub_pos,smul_eq_mul] using h
  have shell (k : ℕ) : 0 ≤ q k := by
    rcases k with _|k; · exact q0.ge
    rcases k with _|k; · exact q1.ge
    exact (pos _ (by omega)).le
  have form : D = ∑ S, q S.card*c S^2 := by
    dsimp only [D]; simp_rw [boolNoiseStab_eq_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro S _; dsimp [q,c]; ring
  have form2 : D-L = ∑ S : Finset (Fin n) with 2 < S.card, q S.card*c S^2 := by
    rw [form]; dsimp only [L]; rw [mul_sum,sum_filter,← sum_sub_distrib,sum_filter]
    apply sum_congr rfl; intro S _; by_cases two : S.card=2
    · simp [two,q2]
    · by_cases h : 2 < S.card
      · simp [h,two]
      · have low : S.card=0 ∨ S.card=1 := by omega
        rcases low with z|z <;> simp [z,q0,q1]
  have nn S : 0 ≤ q S.card*c S^2 := mul_nonneg (shell _) (sq_nonneg _)
  refine ⟨sub_nonneg.mp (form2 ▸ sum_nonneg fun S _ => nn S),?_,?_⟩
  · rw [←sub_eq_zero,form2,sum_eq_zero_iff_of_nonneg fun S _ => nn S]
    simp only [mem_filter,mem_univ,true_and]; apply forall_congr'; intro S
    apply forall_congr'; intro h; simp [(pos S.card (by omega)).ne']
  · rw [form,sum_eq_zero_iff_of_nonneg fun S _ => nn S]; simp only [mem_univ,true_implies]
    apply forall_congr'; intro S; by_cases h : 1 < S.card
    · simp [h,(pos _ h).ne']
    · have low : S.card=0 ∨ S.card=1 := by omega
      rcases low with e|e <;> simp [e,q0,q1]

end BooleanCube
