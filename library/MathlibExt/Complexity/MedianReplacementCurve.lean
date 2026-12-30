/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Median replacement-crossing curves identify the panel size and its threshold law.**
At a cut with mass $p$ below it, resampling one of $2m+1$ iid observations moves the
median across the cut if the other observations split evenly and the old and new
observations straddle it. For strictly increasing threshold laws taking the value one
half, equality of the full crossing curves forces both panel sizes and laws to agree.
Neither the direction of the crossing nor a realized median is read.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.1, p. 43, defines majority for odd sign panels. The
reconstruction of a sample size and continuous distribution from median replacement crossings is
proved here. -/
theorem median_replacement_curve (m n : ℕ) (F G : ℝ → ℝ) (f : StrictMono F) (g : StrictMono G)
    (pf : ∀ x, F x ∈ Icc (0 : ℝ) 1) (pg : ∀ x, G x ∈ Icc (0 : ℝ) 1)
    (v w : ℝ) (fv : F v = 1 / 2) (gw : G w = 1 / 2) :
    let cross := fun (m : ℕ) (p : ℝ) => (m.centralBinom:ℝ)*(p*(1-p))^m*(2*p*(1-p))
    (∀ x,cross m (F x)=cross n (G x)) ↔ m=n ∧ F=G := by
  intro cross
  let peak := fun k : ℕ => cross k (1/2)
  have form k p : cross k p=2*(k.centralBinom:ℝ)*(p*(1-p))^(k+1) := by
    dsimp only [cross]; rw [pow_succ]; ring
  have scale (k : ℕ) : 0<2*(k.centralBinom:ℝ) := by have := k.centralBinom_pos; positivity
  have peakForm (k : ℕ) : peak k=(k.centralBinom:ℝ)/(2*4^k) := by
    dsimp only [peak,cross]; norm_num; ring_nf; norm_num [one_div]
  have down : StrictAnti peak := by
    apply strictAnti_nat_of_succ_lt; intro k; rw [peakForm,peakForm,pow_succ]
    have e := Nat.succ_mul_centralBinom_succ k; have E := congrArg (fun i : ℕ => (i:ℝ)) e
    push_cast at E; have pos : 0<(k.centralBinom:ℝ) := by exact_mod_cast k.centralBinom_pos
    have pos' : 0<(k:ℝ)+1 := by positivity
    have smaller : (k.succ.centralBinom:ℝ)<4*k.centralBinom := by
      apply (mul_lt_mul_iff_right₀ pos').mp; nlinarith only [pos,E]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_lt_mul_of_pos_right smaller (show (0:ℝ)<2*4^k by positivity)]
  have bound k p (hp : p∈Icc (0:ℝ) 1) : cross k p≤peak k := by
    dsimp only [peak]; rw [form,form]; apply mul_le_mul_of_nonneg_left _ (scale k).le
    apply pow_le_pow_left₀ (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
    nlinarith only [sq_nonneg (p-1/2)]
  constructor
  · intro h
    have a := bound n (G v) (pg _); have b := bound m (F w) (pf _)
    rw [←h,fv] at a; rw [h,gw] at b
    have size := down.injective (le_antisymm a b); subst n
    have same x : F x*(1-F x)=G x*(1-G x) := by
      have e := h x; rw [form,form] at e
      exact (pow_left_inj₀ (mul_nonneg (pf x).1 (sub_nonneg.mpr (pf x).2))
        (mul_nonneg (pg x).1 (sub_nonneg.mpr (pg x).2)) (by omega)).mp
        (mul_left_cancel₀ (scale m).ne' e)
    have mid : G v=1/2 := by have e := same v; rw [fv] at e; nlinarith only [e,sq_nonneg (G v-1/2)]
    refine ⟨rfl,funext fun x => ?_⟩
    have roots : (F x-G x)*(1-F x-G x)=0 := by linear_combination same x
    rcases mul_eq_zero.mp roots with e|e
    · exact sub_eq_zero.mp e
    · rcases lt_trichotomy x v with l|rfl|r
      · have a := f l; have b := g l; linarith only [a,b,e,fv,mid]
      · exact fv.trans mid.symm
      · have a := f r; have b := g r; linarith only [a,b,e,fv,mid]
  · rintro ⟨rfl,rfl⟩; exact fun _ => rfl

end MathlibExt.Probability
