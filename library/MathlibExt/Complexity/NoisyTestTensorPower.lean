/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BonamiTensorize
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open StatMech.Probability Function Real Finset Filter
open scoped Topology BigOperators

private lemma blocks {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ)
    (f : (ι → Bool) → ℝ) (r q : ℝ) :
    let lift := fun (x : Fin d × ι → Bool) => ∏ j, f (fun i => x (j,i))
    bnt_qnorm q (bnt_noiseOp r lift) = (bnt_qnorm q (bnt_noiseOp r f))^d ∧
      bnt_qnorm q lift = (bnt_qnorm q f)^d := by
  intro lift; let e := Equiv.curry (Fin d) ι Bool
  have un (y : Fin d → ι → Bool) j i : e.symm y (j,i) = y j i := rfl
  have noise x : bnt_noiseOp r lift x = ∏ j, bnt_noiseOp r f (fun i => x (j,i)) := by
    dsimp only [bnt_noiseOp]; rw [← e.symm.sum_comp]; dsimp only [lift,bnt_noiseKernel]
    simp only [Fintype.prod_prod_type,un,← prod_mul_distrib]
    exact (Fintype.prod_sum (fun j y => bnt_noiseKernel r (fun i => x (j,i)) y * f y)).symm
  have norm (h : (ι → Bool) → ℝ) :
      bnt_qnorm q (fun x : Fin d × ι → Bool => ∏ j,h (fun i => x (j,i))) =
      bnt_qnorm q h ^ d := by
    dsimp only [bnt_qnorm,bnt_qnormPow,bnt_uexp]; rw [← e.symm.sum_comp]
    have powprod (x : Fin d → ι → Bool) (s : Finset (Fin d)) :
        (∏ j ∈ s,|h (x j)|)^q = ∏ j ∈ s,|h (x j)|^q :=
      (Real.finsetProd_rpow s _ (fun _ _ => abs_nonneg _) q).symm
    simp only [un,abs_prod,powprod,Fintype.card_fin,Fintype.card_prod]
    have sumid := (Fintype.prod_sum (fun (_ : Fin d) (y : ι → Bool) => |h y|^q)).symm
    simp only [prod_const,card_univ,Fintype.card_fin] at sumid
    rw [sumid]
    rw [Nat.mul_comm d,pow_mul, ← div_pow, ← rpow_natCast_mul (by positivity),
      ← rpow_mul_natCast (by positivity)]
    congr 1; ring
  exact ⟨by rw [funext noise,norm],norm f⟩

/-- **Tensor powers remove a dimension-independent factor in noisy norm comparisons.**
Let $\iota$ be a finite set of bit positions and $f$ a real score on $\iota \to$ `Bool`. Write
$\|g\|_q = (\mathbb{E}|g|^q)^{1/q}$ for the rooted absolute $q$th moment under the uniform
measure, and $T_\rho$ for the noise operator whose kernel is the product over positions of
$(1+\rho)/2$ (bit kept) or $(1-\rho)/2$ (bit flipped). The noise parameter $\rho$ is any real
number: for $\rho \in [-1,1]$ the kernel is a probability (correlation $\rho$). Outside that
range one bit factor is negative. For a nonempty set of positions some kernel entries are
negative, whereas the empty product is one. Let
$F_d$ be the product of $d$ copies of $f$ on disjoint blocks (so $F_0 = 1$), and let $p, q > 0$
be real. Then $\|T_\rho F_d\|_q = \|T_\rho f\|_q^d$ for every $d$ and every real $\rho$.
Moreover, if $s_m \to r$ are real numbers and for each $m$ some real $C$ (depending on $m$
but not on $d$) gives $\|T_{s_m} F_d\|_q \le C \|F_d\|_p$ for all $d$, then
$\|T_r f\|_q \le \|f\|_p$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.6(b–d), p. 271, which asks for multiplicativity of the noisy
norm on independent blocks and removal of the damped Bonami prefactor by tensor powers and a
limit. In the source's $(2,4)$ application, the hypothesis on $F_d$ is supplied by the damped
bound of Exercise 9.6(a); that bound is not proved here. -/
theorem noisy_test_tensor_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (p q : Set.Ioi (0 : ℝ)) :
    let F := fun d (x : Fin d × ι → Bool) => ∏ j, f (fun i => x (j,i))
    (∀ d r, bnt_qnorm q (bnt_noiseOp r (F d)) = bnt_qnorm q (bnt_noiseOp r f)^d) ∧
      ∀ (s : ℕ → ℝ) (r : ℝ), Tendsto s atTop (𝓝 r) →
        (∀ m, ∃ C : ℝ, ∀ d, bnt_qnorm q (bnt_noiseOp (s m) (F d)) ≤ C*bnt_qnorm p (F d)) →
        bnt_qnorm q (bnt_noiseOp r f) ≤ bnt_qnorm p f := by
  intro F; refine ⟨fun d r => (blocks d f r q).1,?_⟩
  intro s r lim H; let M := bnt_qnorm p f; let N t := bnt_qnorm q (bnt_noiseOp t f)
  have mp : 0≤M := bnt_qnorm_nonneg ..
  have le m : N (s m)≤M := by
    obtain ⟨C,h⟩ := H m
    have bound d : N (s m)^d ≤ C*M^d := by
      have out := h d; change bnt_qnorm q (bnt_noiseOp (s m) _) ≤ C*bnt_qnorm p _ at out
      simpa only [(blocks d f (s m) q).1,(blocks d f (s m) p).2,F] using out
    by_contra! bad; rcases mp.eq_or_lt with zero|pos
    · have z := bound 1; change N (s m)^1≤C*M^1 at z; rw [← zero] at z; linarith
    · have gt := (one_lt_div pos).mpr bad; obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt C gt
      rw [div_pow] at hd; exact (not_lt_of_ge (bound d)) ((lt_div_iff₀ (pow_pos pos _)).mp hd)
  have cont : Continuous N := by
    have hq : 0 ≤ (q:ℝ) := q.property.le
    have invq : 0 ≤ 1/(q:ℝ) := one_div_nonneg.mpr hq
    have atom (x y : ι → Bool) i :
        Continuous (fun t : ℝ => if x i = y i then (1+t)/2 else (1-t)/2) := by
      by_cases e : x i=y i <;> simp only [e,ite_true,ite_false] <;> fun_prop
    dsimp only [N,bnt_qnorm,bnt_qnormPow,bnt_uexp,bnt_noiseOp,bnt_noiseKernel]
    fun_prop (disch := first | exact hq | exact invq | positivity)
  exact le_of_tendsto (cont.continuousAt.tendsto.comp lim) (Eventually.of_forall le)

end BooleanCube
