/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# A gap in balanced middle-grade exposure from two ranks

Motivation (not formalized here): draw $2m+1$ independent grades, each low or high with
probability $s$, and report the grade at a rank drawn independently of the grades
(zero-based, lowest first).
Then $L_i$ below is the chance of a low report at rank $i$, $L_{2m-i}$ that of a high report,
and $C_i$ that of a middle report; a rank lottery mixes these chances linearly. The theorem
is stated for the formulas only.
-/

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

/-- **Two randomized ranks leave a hole below the best balanced middle-grade exposure.**
Let $m\ge1$, $n=2m+1$, $0<s<1/2$, $b_k=\binom{n}{k}s^k(1-s)^{n-k}$,
$L_i=1-\sum_{k\le i}b_k$, $C_i=1-L_i-L_{2m-i}$ and $\gamma=\binom{n}{m}(s(1-s))^m(1-2s)$.
Then $\gamma>0$. For ranks $i,j\le 2m$ and $t\in[0,1]$ with
$tL_i+(1-t)L_j=tL_{2m-i}+(1-t)L_{2m-j}$, the value $tC_i+(1-t)C_j$ equals $C_m$ or is at
most $C_m-\gamma$. For $v\in[0,1]$, the weights $1-v$, $v/2$, $v/2$ on the ranks $m$,
$m-1$, $m+1$ are nonnegative, give equal weighted averages of $L_i$ and $L_{2m-i}$, and give
weighted average $C_m-v\gamma$ of $C_i$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent grade draws. The balanced
two-rank gap and its three-rank interpolation are proved here. -/
theorem two_rank_middle_exposure_gap (m : ℕ) (hm : 0 < m) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    let n := 2*m+1; let b := fun k => (n.choose k:ℝ)*s^k*(1-s)^(n-k)
    let L := fun i => 1-∑ k∈range (i+1),b k
    let C := fun i => 1-L i-L (2*m-i)
    let gap := (n.choose m:ℝ)*(s*(1-s))^m*(1-2*s)
    0<gap ∧ (∀ i≤2*m,∀ j≤2*m,∀ t∈Icc (0:ℝ) 1,
      t*L i+(1-t)*L j=t*L (2*m-i)+(1-t)*L (2*m-j) →
      let score := t*C i+(1-t)*C j
      score=C m ∨ score≤C m-gap) ∧ ∀ v∈Icc (0:ℝ) 1,
      let E := fun f : ℕ → ℝ => (1-v)*f m+(v/2)*f (m-1)+(v/2)*f (m+1)
      (0≤1-v ∧ 0≤v/2) ∧ E L=E (fun i => L (2*m-i)) ∧ E C=C m-v*gap := by
  intro n b L C gap
  have ps := hs.1; have half := hs.2; have pq : 0<1-s := by linarith
  have bp k (hk : k≤n) : 0<b k := by
    have h := Nat.choose_pos hk; dsimp only [b]; positivity
  have step k : L (k+1)=L k-b (k+1) := by dsimp only [L]; rw [sum_range_succ]; ring
  have down i j (ij : i<j) (endj : j≤2*m) : L j<L i := by
    have dec k (hk : k<2*m) : L (k+1)<L k := by
      rw [step]; have h := bp (k+1) (by dsimp [n]; omega); linarith
    induction j,ij using Nat.le_induction with
    | base => exact dec i (by omega)
    | succ j hj ih => exact (dec j (by omega)).trans (ih (by omega))
  have rev i (hi : i≤2*m) : C (2*m-i)=C i := by dsimp only [C]; rw [Nat.sub_sub_self hi]; ring
  have bump i (hi : i<m) : C (i+1)-C i=b (i+1)-b (2*m-i) := by
    dsimp only [C]; rw [step i,show 2*m-i=(2*m-(i+1))+1 by omega,step]; ring
  have inc i (hi : i<m) : C i<C (i+1) := by
    have ik := show i+1≤n by dsimp only [n]; omega
    have sy := Nat.choose_symm ik
    have d := show n-(i+1)=2*m-i by dsimp only [n]; omega
    rw [d] at sy
    let h := 2*m-i-(i+1); have big : 0<h := by dsimp [h]; omega
    have e : 2*m-i=i+1+h := by dsimp [h]; omega
    have o : s^h<(1-s)^h := pow_lt_pow_left₀ (by linarith : s<1-s) ps.le big.ne'
    have cf : 0<(n.choose (i+1):ℝ)*s^(i+1)*(1-s)^(i+1) := by
      have z := Nat.choose_pos ik; positivity
    have eq : b (i+1)-b (2*m-i)=(n.choose (i+1):ℝ)*s^(i+1)*(1-s)^(i+1)*((1-s)^h-s^h) := by
      dsimp only [b]; rw [show n-(2*m-i)=i+1 by dsimp only [n]; omega,d,sy,e,pow_add,pow_add]; ring
    exact sub_pos.mp (by rw [bump i hi,eq]; exact mul_pos cf (sub_pos.mpr o))
  have before i j (ij : i≤j) (jm : j≤m) : C i≤C j := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (ih (by omega)).trans (inc j (by omega)).le
  have diff : C m-C (m-1)=gap := by
    have q := bump (m-1) (by omega)
    rw [show m-1+1=m by omega,show 2*m-(m-1)=m+1 by omega] at q
    rw [q]; dsimp only [gap,b]; have sy := Nat.choose_symm (show m≤n by dsimp only [n]; omega)
    rw [show n-m=m+1 by dsimp [n]; omega] at sy
    rw [show n-m=m+1 by dsimp [n]; omega,show n-(m+1)=m by dsimp [n]; omega,
      sy,mul_pow,pow_succ,pow_succ]; ring
  have gpos : 0<gap := by
    rw [←diff]; apply sub_pos.mpr; have h := inc (m-1) (by omega)
    rwa [show m-1+1=m by omega] at h
  have cap i (hi : i≤2*m) (ne : i≠m) : C i≤C m-gap := by
    have e : C (m-1)=C m-gap := by linarith only [diff]
    rw [←e]
    by_cases low : i<m
    · exact before i (m-1) (by omega) (by omega)
    · rw [←rev i hi]; exact before _ _ (by omega) (by omega)
  have unequal i (hi : i≤2*m) (ne : i≠m) : L i≠L (2*m-i) := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact (down i (2*m-i) (by omega) (by omega)).ne'
    · exact (down (2*m-i) i (by omega) hi).ne
  have mid : 2*m-m=m := by omega
  refine ⟨gpos,?_,?_⟩
  · intro i hi j hj t box equal score
    by_cases a : i=m <;> by_cases d : j=m
    · left; dsimp only [score]; rw [a,d]; ring
    · left; subst i; rw [mid] at equal; have z : (1-t)*(L j-L (2*m-j))=0 := by linarith only [equal]
      have u := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr (unequal j hj d))
      have et : t=1 := by linarith only [u]
      dsimp only [score]; rw [et]; ring
    · left; subst j; rw [mid] at equal; have z : t*(L i-L (2*m-i))=0 := by linarith only [equal]
      have u := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr (unequal i hi a))
      dsimp only [score]; rw [u]; ring
    · right; dsimp only [score]; nlinarith only [mul_nonneg box.1 (sub_nonneg.mpr (cap i hi a)),
        mul_nonneg (sub_nonneg.mpr box.2) (sub_nonneg.mpr (cap j hj d))]
  · intro v vv E; refine ⟨⟨sub_nonneg.mpr vv.2,div_nonneg vv.1 (by norm_num)⟩,?_⟩
    have x := rev (m-1) (by omega); rw [show 2*m-(m-1)=m+1 by omega] at x
    dsimp only [E]; rw [mid,show 2*m-(m-1)=m+1 by omega,show 2*m-(m+1)=m-1 by omega,x]
    constructor <;> linarith only [show v*(C (m-1)-C m+gap)=0 by rw [←diff]; ring]

end MathlibExt.Probability
