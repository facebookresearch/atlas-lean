/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Renewal duration inversion from an unsigned inspection offset.**
A duration is $k+1$ slots for $0\le k\le N$. At a uniformly inspected occupied slot,
each possible split of its $k$ other slots into elapsed and remaining parts has weight
proportional to the interval mass $p_k$. Keep only the absolute difference of the parts.
Given a normalized candidate histogram $q$, set $s_0=q_0$, $s_j=q_j/2$ for $j>0$,
extending by zero past $N$. The histogram is attainable exactly if $s_j\ge s_{j+2}$
for every $j$. In that case $p_j$ is proportional to $s_j-s_{j+2}$ and is unique.
Zero duration masses are allowed, including missing every other length.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a finite positive reference law. The
inverse for unsigned inspection offsets in length-biased intervals is proved here. -/
theorem unsigned_inspection_inverse (N : ℕ) (q : ℕ → ℝ)
    (off : ∀ i, N < i → q i = 0) (total : (∑ i ∈ range (N + 1), q i) = 1) :
    let c := fun j : ℕ => if j=0 then (1:ℝ) else 2
    let tail := fun (p : ℕ → ℝ) j => ∑ t∈range (N+1),p (j+2*t)
    let Z := fun p => ∑ j∈range (N+1),c j*tail p j
    let s := fun j => q j/c j
    let d := fun j => s j-s (j+2); let H := ∑ j∈range (N+1),d j
    let fit := fun p : ℕ → ℝ => (∀ j,0≤p j) ∧ (∀ j,N<j → p j=0) ∧
      (∑ j∈range (N+1),p j)=1 ∧ 0<Z p ∧ ∀ j,c j*tail p j/Z p=q j
    let ok := ∀ j,s (j+2)≤s j
    ((∃ p,fit p) ↔ ok) ∧ (ok → 0<H ∧ fit (fun j => d j/H)) ∧
      ∀ p,fit p → ∀ j,p j=d j/H := by
  intro c tail Z s d H fit ok
  have posC j : 0<c j := by dsimp only [c]; split_ifs <;> norm_num
  have so j (gt : N<j) : s j=0 := by dsimp only [s]; rw [off _ gt,zero_div]
  have dout j (gt : N<j) : d j=0 := by dsimp only [d]; rw [so _ gt,so _ (by omega),sub_self]
  have recover j : tail d j=s j := by
    let f := fun t => s (j+2*t)
    have step t : d (j+2*t)= -(f (t+1)-f t) := by
      dsimp only [d,f]; rw [show j+2*(t+1)=j+2*t+2 by omega]; ring
    dsimp only [tail]; simp_rw [step,sum_neg_distrib,sum_range_sub]; dsimp only [f]
    rw [so _ (by omega)]; simp
  have step (p : ℕ → ℝ) (out : ∀ i,N < i → p i=0) j : tail p j-tail p (j+2)=p j := by
    dsimp only [tail]; conv_lhs => lhs; rw [sum_range_succ']
    rw [sum_range_succ (fun t => p (j+2+2*t))]
    have eq t : p (j+2*(t+1))=p (j+2+2*t) := by congr 1; omega
    simp_rw [eq]; rw [out (j+2+2*N) (by omega)]; simp
  have inv p (f : fit p) : (∀ j,p j=Z p*d j) ∧ ok := by
    obtain ⟨np,out,_,zp,eq⟩ := f
    have e j : tail p j=Z p*s j := by
      dsimp only [s]; have v := (div_eq_iff zp.ne').mp (eq j)
      field_simp [(posC j).ne']; linarith only [v]
    have v j := step p out j; simp_rw [e] at v
    have val j : p j=Z p*d j := by dsimp only [d]; linarith only [v j]
    exact ⟨val,fun j => sub_nonneg.mp (nonneg_of_mul_nonneg_right ((val j) ▸ np j) zp)⟩
  have hp (yes : ok) : 0<H := by
    have non j : 0≤d j := sub_nonneg.mpr (yes j)
    by_contra! bad; have eq : H=0 := le_antisymm bad (sum_nonneg (fun j _ => non j))
    have every j : d j=0 := by
      by_cases gt : N<j; · exact dout j gt
      exact (sum_eq_zero_iff_of_nonneg (fun j _ => non j)).mp eq j (mem_range.mpr (by omega))
    have zero j : s j=0 := by rw [←recover]; dsimp only [tail]; simp_rw [every,sum_const_zero]
    have all j : q j=0 := (div_eq_zero_iff.mp (zero j)).resolve_right (posC j).ne'
    simp_rw [all,sum_const_zero] at total; norm_num at total
  have gen (yes : ok) : fit (fun j => d j/H) := by
    have ph := hp yes; have t j : tail (fun j => d j/H) j=s j/H := by
      dsimp only [tail]; rw [←sum_div]; exact congrArg (·/H) (recover j)
    have rel j : c j*s j=q j := by dsimp only [s]; field_simp [(posC j).ne']
    have z : Z (fun j => d j/H)=1/H := by
      dsimp only [Z]; simp_rw [t,←mul_div_assoc,rel,←sum_div,total]
    refine ⟨fun j => div_nonneg (sub_nonneg.mpr (yes j)) ph.le,?_,?_,
      z ▸ one_div_pos.mpr ph,?_⟩
    · intro j gt; change d j/H=0; rw [dout _ gt,zero_div]
    · rw [←sum_div]; exact div_self ph.ne'
    · intro j; rw [z,t,←mul_div_assoc,rel]; field_simp [ph.ne']
  refine ⟨⟨fun ⟨p,f⟩ => (inv p f).2,fun h => ⟨_,gen h⟩⟩,fun h => ⟨hp h,gen h⟩,?_⟩
  intro p f j; obtain ⟨val,yes⟩ := inv p f; have norm := f.2.2.1; simp_rw [val,←mul_sum] at norm
  change Z p*H=1 at norm; apply (eq_div_iff (hp yes).ne').mpr; rw [val]
  linear_combination (d j)*norm

end MathlibExt.Probability
