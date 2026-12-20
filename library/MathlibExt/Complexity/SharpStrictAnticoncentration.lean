/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset

/-- **The sharp strict-tail bound below the mean is attained by a two-point law.**
For a real score $Y$ on a finite probability space assume $E Y=1$ and
$E Y^2\le B$, where $B\ge1$. For $0\le s<1$ the smallest possible mass strictly
above $s$ is $L=(1-s)^2/(B-1+(1-s)^2)$. It is attained by the law placing mass $L$ at
$t=1+(B-1)/(1-s)>s$ and mass $1-L$ at $s$. This law has an atom at $s$ only when $B>1$; for
$B=1$ it is the point mass at $t=1$.
For the squared, normalized score this gives a strict anticoncentration inequality
using the original score's second and fourth moments.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 9.4, p. 249, which states the strict-tail lower bound
(1−t²)²/B for a nonzero B-reasonable variable. For the squared score normalized to mean one, the
sharp finite-law bound (also valid for signed scores of mean one) at 0≤s<1 and its attainment by
a two-point law are proved here, not attributed to that proposition. -/
theorem sharp_strict_anticoncentration (B s : ℝ) (hb : 1 ≤ B) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    let t := 1+(B-1)/(1-s)
    let L := (1-s)^2/(B-1+(1-s)^2)
    (∀ {I : Type} [Fintype I] (p y : I → ℝ), (∀ i,0≤p i) →
      (∑ i,p i)=1 → (∑ i,p i*y i)=1 → (∑ i,p i*(y i)^2)≤B → L≤∑ i,p i*(if s<y i then 1 else 0)) ∧
      s<t ∧ 0≤L ∧ L≤1 ∧ L*t+(1-L)*s=1 ∧ L*t^2+(1-L)*s^2=B := by
  classical
  intro t L; have e : 0<1-s := sub_pos.mpr hs.2
  have den : 0<B-1+(1-s)^2 := by nlinarith only [hb,sq_pos_of_pos e]
  have st : s<t := by dsimp [t]; linarith [div_nonneg (sub_nonneg.mpr hb) e.le,hs.2]
  have lo : 0≤L := div_nonneg (sq_nonneg _) den.le
  have hi : L≤1 := (div_le_one den).mpr (by linarith)
  have avg : L*t+(1-L)*s=1 := by dsimp [L,t]; field_simp; ring
  have sec : L*t^2+(1-L)*s^2=B := by dsimp [L,t]; field_simp; ring
  refine ⟨?_,st,lo,hi,avg,sec⟩; intro I _ p y hp mass mean mom
  let miss := ∑ i,p i*(if y i≤s then (1:ℝ) else 0)
  have cmp i : p i*(if y i≤s then (1:ℝ) else 0)*(t-s)^2≤p i*(t-y i)^2 := by
    by_cases h : y i≤s
    · rw [ite_eq_left h,mul_one]; apply mul_le_mul_of_nonneg_left _ (hp i)
      exact pow_le_pow_left₀ (sub_nonneg.mpr st.le) (by linarith) _
    · simp [h,mul_nonneg (hp i) (sq_nonneg _)]
  have ms : miss*(t-s)^2≤B-2*t+t^2 := by
    have z := sum_le_sum (s := univ) (fun i _ => cmp i); rw [← sum_mul] at z
    have ex i : p i*(t-y i)^2=p i*(y i)^2-p i*y i*(2*t)+p i*t^2 := by ring
    simp_rw [ex,sum_add_distrib,sum_sub_distrib,← sum_mul,mass,mean,one_mul] at z
    linarith only [z,mom]
  have id : B-2*t+t^2=(1-L)*(t-s)^2 := by nlinarith only [avg,sec,congrArg (fun x => x*t) avg]
  have m : miss≤1-L := (mul_le_mul_iff_left₀ (sq_pos_of_pos (sub_pos.mpr st))).mp (id ▸ ms)
  have split : (∑ i,p i*(if s<y i then (1:ℝ) else 0))+miss=1 := by
    dsimp only [miss]; rw [← sum_add_distrib]; apply Eq.trans _ mass; apply sum_congr rfl; intro i _
    rcases le_or_gt (y i) s with h|h <;> simp [h,not_lt.mpr,not_le.mpr]
  linarith only [m,split]

end MathlibExt.Complexity
