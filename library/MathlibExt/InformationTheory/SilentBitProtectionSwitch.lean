/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **All silence protection belongs on one side, but the optimal side can switch.**
Cut a nondegenerate interval at an interior point. The target is uniform on the interval
and loss is squared error. Given the side, erasure has positive probability independent
of the exact target position. A delivered side is decoded at its conditional midpoint;
silence is decoded at its own conditional mean. Only the penalty from not knowing the side
depends on delivery. With $i,j$ units of extra protection on the two sides their erasure
probabilities are proportional to $b^{-2i},b^{-j}$, where $b>1$.
The reciprocal penalty, in fixed units, is $S(i,j)=b^{2i}+h b^j$ for a positive relative
weight $h$ incorporating the cut masses and baseline erasures. Indeed the posterior
between-side variance on silence times its probability is proportional to the harmonic
combination of the two erased masses. For any positive integer budget $n=i+j$, a split
never maximizes this score. Investing everything on the first side is optimal exactly
when $h\le1+b^n$ and everything on the second exactly when $h\ge1+b^n$. Thus a single
cut calibration can force any prescribed integer budget to be the only switching tie.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.37, p. 471, considers a binary erasure channel with feedback.
Proved here: the protection-allocation switch under asymmetric exponential erasure reduction.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem silent_bit_protection_switch (b h : ℝ) (base : 1 < b) (weight : 0 < h) :
    let S := fun (i j : ℕ) => (b^i)^2+h*b^j
    ∀ i j : ℕ,0 < (i + j) → ((∀ k l : ℕ,k + l = i + j → S k l≤S i j) ↔
      (j=0 ∧ h≤1+b^(i+j)) ∨ (i=0 ∧ 1+b^(i+j)≤h)) := by
  intro S; have bp := zero_lt_one.trans base
  have growth (n : ℕ) (hn : 0<n) : 1<b^n := one_lt_pow₀ base (by omega)
  have compare (i j : ℕ) : S 0 (i+j)-S i j=(b^i-1)*(h*b^j-(b^i+1)) := by
    dsimp only [S]; rw [pow_add,pow_zero]; ring
  have compare' (i j : ℕ) : S (i+j) 0-S i j=(b^j-1)*((b^i)^2*(b^j+1)-h) := by
    dsimp only [S]; rw [pow_add,pow_zero]; ring
  have bounds (i j : ℕ) (pos : 0 < (i + j)) :
      (h≤1+b^(i+j) → S i j≤S (i+j) 0 ∧ (0 < j → S i j<S (i+j) 0 ∨ i=0)) ∧
      (1+b^(i+j)≤h → S i j≤S 0 (i+j) ∧ (0 < i → S i j<S 0 (i+j) ∨ j=0)) := by
    let x:=b^i; let y:=b^j
    have xp : 1≤x := one_le_pow₀ base.le; have yp : 1≤y := one_le_pow₀ base.le
    have Xp : 0<x := zero_lt_one.trans_le xp; have Yp : 0<y := zero_lt_one.trans_le yp
    have eq : b^(i+j)=x*y := pow_add ..
    constructor
    · intro small; rw [eq] at small
      have price : h≤x^2*(y+1) := by
        nlinarith only [small,mul_nonneg (sub_nonneg.mpr xp) (mul_pos Xp Yp).le,
          mul_nonneg (sub_nonneg.mpr xp) (show 0≤x+1 by linarith)]
      have diff:=compare' i j; change _=(y-1)*(x^2*(y+1)-h) at diff
      refine ⟨by linarith only [diff,mul_nonneg (sub_nonneg.mpr yp) (sub_nonneg.mpr price)],?_⟩
      intro jp; by_cases ip : i=0; · exact Or.inr ip
      have xt : 1<x := growth i (by omega)
      have strict : h<x^2*(y+1) := by
        nlinarith only [small,mul_pos (sub_pos.mpr xt) (mul_pos Xp Yp),
          mul_pos (sub_pos.mpr xt) (show 0<x+1 by linarith)]
      left; linarith only [diff,mul_pos (sub_pos.mpr (growth j jp)) (sub_pos.mpr strict)]
    · intro large; rw [eq] at large
      have price : x+1≤h*y := by
        nlinarith only [large,mul_nonneg (sub_nonneg.mpr yp) weight.le,
          mul_nonneg Xp.le (sub_nonneg.mpr yp)]
      have diff:=compare i j; change _=(x-1)*(h*y-(x+1)) at diff
      refine ⟨by linarith only [diff,mul_nonneg (sub_nonneg.mpr xp) (sub_nonneg.mpr price)],?_⟩
      intro ip; by_cases jp : j=0; · exact Or.inr jp
      have yt : 1<y := growth j (by omega)
      have strict : x+1<h*y := by
        nlinarith only [large,mul_pos weight (sub_pos.mpr yt),
          mul_pos Xp (sub_pos.mpr yt)]
      left; linarith only [diff,mul_pos (sub_pos.mpr (growth i ip)) (sub_pos.mpr strict)]
  intro i j pos
  have cmp : S (i+j) 0-S 0 (i+j)=(b^(i+j)-1)*(1+b^(i+j)-h) := by dsimp only [S]; rw [pow_zero]; ring
  have diff := sub_pos.mpr (growth (i+j) pos)
  constructor
  · intro win; have L := win (i+j) 0 (by omega); have R := win 0 (i+j) (by omega)
    by_cases small : h≤1+b^(i+j)
    · rcases Nat.eq_zero_or_pos j with z|jp; · exact Or.inl ⟨z,small⟩
      rcases ((bounds i j pos).1 small).2 jp with strict|ip; · exact (strict.not_ge L).elim
      right; refine ⟨ip,?_⟩; subst i; simp only [zero_add] at L cmp diff ⊢
      by_contra! lt; linarith only [cmp,L,mul_pos diff (sub_pos.mpr lt)]
    · have large := le_of_not_ge small
      rcases Nat.eq_zero_or_pos i with z|ip; · exact Or.inr ⟨z,large⟩
      rcases ((bounds i j pos).2 large).2 ip with strict|jp; · exact (strict.not_ge R).elim
      subst j; simp only [add_zero] at R cmp small diff ⊢; exfalso
      linarith only [cmp,R,mul_neg_of_pos_of_neg diff (sub_neg.mpr (lt_of_not_ge small))]
  · rintro (⟨rfl,small⟩|⟨rfl,large⟩) k l sum
    · have h := ((bounds k l (by omega)).1 (sum ▸ small)).1; simpa only [sum,add_zero] using h
    · have h := ((bounds k l (by omega)).2 (sum ▸ large)).1; simpa only [sum,zero_add] using h

end InformationTheory
