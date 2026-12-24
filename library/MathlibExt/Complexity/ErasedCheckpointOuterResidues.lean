/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

private def penalty (a b r i j : ℤ) := b*(i^2+j^2)+(b-a)*i*j-(b+r)*(i+j)

private theorem outer (a b r i j : ℤ) (pa : 0 < a) (ab : a < b) (rr : 0 ≤ r) (rb : r < b)
    (out : ¬((i=0 ∨ i=1) ∧ (j=0 ∨ j=1))) :
    min (-r) (b-a-2*r)<penalty a b r i j := by
  have f : 4*penalty a b r i j=(3*b-a)*(i+j)^2+(b+a)*(i-j)^2-4*(b+r)*(i+j) := by
    unfold penalty; ring
  have v : 0<b+a := by omega
  have u : 0<3*b-a := by omega
  by_cases low : i+j≤0
  · apply lt_of_le_of_lt ((min_le_left ..).trans (show -r≤0 by omega))
    have e := mul_nonneg u.le (sq_nonneg (i+j))
    have h := mul_nonneg v.le (sq_nonneg (i-j))
    by_cases z : i+j=0
    · have diff : i-j≠0 := by omega
      rw [z] at f; nlinarith only [f,mul_pos v (sq_pos_of_ne_zero diff)]
    · have bpos : 0<b+r := by omega
      nlinarith only [f,e,h,mul_neg_of_pos_of_neg bpos (show i+j<0 by omega)]
  by_cases high : 2 ≤ i+j
  · apply lt_of_le_of_lt (min_le_right ..)
    have g : 4*(penalty a b r i j-(b-a-2*r))=
        (i+j-2)*((3*b-a)*(i+j+2)-4*(b+r))+(b+a)*(i-j)^2 := by unfold penalty; ring
    have mid : 0<(3*b-a)*(i+j+2)-4*(b+r) := by
      nlinarith only [mul_nonneg u.le (show 0 ≤ i+j-2 by omega),ab,rb]
    by_cases z : i+j=2
    · have diff : i-j≠0 := by omega
      nlinarith only [g,mul_pos v (sq_pos_of_ne_zero diff),
        mul_nonneg (show 0 ≤ i+j-2 by omega) mid.le]
    · nlinarith only [g,mul_pos (show 0 < i+j-2 by omega) mid,mul_nonneg v.le (sq_nonneg (i-j))]
  · apply lt_of_le_of_lt (min_le_left ..); have one : j=1-i := by omega
    have nz : 0 < i*(i-1) := by
      by_cases p : i≤0
      · exact mul_pos_of_neg_of_neg (by omega) (by omega)
      · exact mul_pos (by omega) (by omega)
    rw [one]; dsimp only [penalty]; nlinarith only [mul_pos v nz]

-- Intended reading, not proved here: split a run of $N$ ticks into spans $x, y, z$ separated
-- by two saves, each erased independently with probability $a/b$; a uniformly chosen tick is
-- replayed from its latest surviving save. The expected replay work is then an increasing
-- affine function of $W$, so the theorem locates the layouts minimizing it.
/-- **Minimizers of a two-weight quadratic over integer splits sit at selected residues.**
Let $a, b, t$ be integers with $0 < a < b$, $t > 0$ and $t - \lfloor at/b\rfloor \ge 2$. Put
$N = 3t + 1 - \lfloor at/b\rfloor$, let $r$ be the remainder of $at$ modulo $b$, and for
integers $x, z$ put $y = N - x - z$ and
$W(x, z) = b^2(x^2 + y^2 + z^2) + 2ab\,y(x + z) + 2a^2 xz$. Then $(x, z)$ minimizes $W$ over
all integer pairs with $x > 0$, $z > 0$ and $x + z < N$ if and only if $(x, z) = (t, t)$ and
$r = 0$, or $(x, z)$ is $(t, t+1)$ or $(t+1, t)$ and $r \le b - a$, or $(x, z) = (t+1, t+1)$
and $b - a \le r$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, for the product probability distribution
behind the two independent erasures of the intended reading. The minimization of $W$ and its
ties are derived here. -/
theorem erased_checkpoint_outer_residues (a b t : ℤ) (pa : 0 < a) (ab : a < b)
    (pt : 0 < t) (room : 2 ≤ t - a * t / b) :
    let N := 3*t+1-a*t/b; let r := a*t%b
    let ok := fun x z : ℤ => 0<x ∧ 0<z ∧ x+z<N
    let W := fun x z : ℤ => let y := N-x-z
      b^2*(x^2+y^2+z^2)+2*a*b*y*(x+z)+2*a^2*x*z
    ∀ x z,(ok x z ∧ (∀ u v,ok u v → W x z≤W u v)) ↔
      (x=t ∧ z=t ∧ r=0) ∨ (((x=t ∧ z=t+1) ∨ (x=t+1 ∧ z=t)) ∧ r≤b-a) ∨
        (x=t+1 ∧ z=t+1 ∧ b-a≤r) := by
  intro N r ok W x z
  have bp : 0<b := by omega
  have pos : 0≤r := Int.emod_nonneg _ bp.ne'
  have cap : r<b := Int.emod_lt_of_pos _ bp
  have rem : a*t=b*(a*t/b)+r := by
    dsimp only [r]; linarith only [Int.emod_add_mul_ediv (a*t) b]
  let F := penalty a b r; let M := min (-r) (b-a-2*r)
  have scale : 0<2*(b-a) := by omega
  have form i j : W (t+i) (t+j)=W t t+2*(b-a)*F i j := by
    dsimp only [W,N,F,penalty]; linear_combination 2*(a-b)*(i+j)*rem
  have small (i j : ℤ) (hi : i=0 ∨ i=1) (hj : j=0 ∨ j=1) : ok (t+i) (t+j) := by
    dsimp only [ok,N]; omega
  have floor i j : M≤F i j ∧ (F i j=M ↔
      (i=0 ∧ j=0 ∧ r=0) ∨ (((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) ∧ r≤b-a) ∨
      (i=1 ∧ j=1 ∧ b-a≤r)) := by
    by_cases inside : (i=0 ∨ i=1) ∧ (j=0 ∨ j=1)
    · rcases inside with ⟨u|u,v|v⟩ <;> subst i <;> subst j <;> dsimp only [F,M,penalty] <;>
        norm_num <;> omega
    · have h := outer a b r i j pa ab pos cap inside; exact ⟨h.le,by dsimp only [F,M]; omega⟩
  have attained : ∃ i j : ℤ,ok (t+i) (t+j) ∧ F i j=M := by
    by_cases le : r≤b-a
    · exact ⟨0,1,small _ _ (Or.inl rfl) (Or.inr rfl),(floor 0 1).2.mpr (by omega)⟩
    · exact ⟨1,1,small _ _ (Or.inr rfl) (Or.inr rfl),(floor 1 1).2.mpr (by omega)⟩
  have rewriteAt s u : W s u=W t t+2*(b-a)*F (s-t) (u-t) := by
    have h := form (s-t) (u-t); rwa [show t+(s-t)=s by omega,show t+(u-t)=u by omega] at h
  have best : (∀ u v,ok u v → W x z≤W u v) ↔ F (x-t) (z-t)=M := by
    constructor
    · intro h; obtain ⟨i,j,o,eq⟩ := attained; have v := h _ _ o
      rw [rewriteAt x z,form i j,eq] at v
      exact le_antisymm ((mul_le_mul_iff_right₀ scale).mp (by linarith only [v])) (floor _ _).1
    · intro eq u v _; rw [rewriteAt x z,rewriteAt u v,eq]
      linarith only [mul_le_mul_of_nonneg_left (floor (u-t) (v-t)).1 scale.le]
  rw [best,(floor _ _).2]; dsimp only [ok,N]; omega

end MathlibExt.Probability
