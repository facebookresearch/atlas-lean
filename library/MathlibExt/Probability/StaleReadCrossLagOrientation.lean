/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Independent stale reads of a binary walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan represents a walk through its transition matrix.
This delay-and-gain inverse from same-time replicas and ordered lags is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.StaleReadCrossLagOrientation

/-- **Three replica and lag readings for independent, one-tick-stale sensors.**
A symmetric binary walk has lag-$k$ sign correlation $r^k$. Each read of sensor
$i$ samples the previous rather than the current sign with probability $p_i$,
with delays independent across reads and of the walk. Each output has finite unconditional second
moment. Given the walk and delays, the outputs are independent with means $g_i$ times the selected
signs.
The entries are expected pairwise products of such reads. The first entry is
from two separate reads of sensor $i$ at the same time. The others are from
$i$ followed by $j$ at lags one and two; the order of the named pair is retained.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan uses transition matrices to evolve random walks.
These lagged observations with independent latent read delays are defined here. -/
def scan {I : Type*} (r : ℝ) (p g : I → ℝ) (i j : I) :=
  let l := g i*g j*(r*((1-p i)*(1-p j)+p i*p j)+r^2*p i*(1-p j)+(1-p i)*p j)
  (g i^2*(1-2*(1-r)*p i*(1-p i)),l,r*l)

/-- **Replica and directed lag correlations classify every hidden delay fit.**
Assume a nonempty bank of sensors.
Both persistence parameters lie strictly between zero and one. Gains are positive
and delay probabilities are interior. Equal tables force identical persistence and
all gains. Either every delay probability agrees, or every sensor used the same
probability and every rival sensor uses its complement. In particular a single
pair of different delay probabilities suffices to resolve the orientation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan treats the dynamics of a walk by its matrix. The
full two-lag and same-time replica ambiguity with unknown gains is derived here. -/
theorem identify {I : Type*} (o : I) (r R : ℝ) (p q g G : I → ℝ)
    (rate : r ∈ Set.Ioo (0 : ℝ) 1 ∧ R ∈ Set.Ioo (0 : ℝ) 1)
    (live : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1 ∧ q i ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < g i ∧ 0 < G i) :
    (∀ i j,scan r p g i j=scan R q G i j) ↔ r=R ∧ g=G ∧
      (p=q ∨ ∀ i,p i=p o ∧ q i=1-p o) := by
  constructor
  · intro obs
    let l := fun i j ↦ (scan r p g i j).2.1
    have one i j : l i j=(scan R q G i j).2.1 := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (obs i j)
    have two : r*l o o=R*(scan R q G o o).2.1 := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (obs o o)
    have nz : 0<l o o := by
      dsimp only [l,scan]; obtain ⟨⟨a,b⟩,_,c,_⟩ := live o; have h := sub_pos.mpr b
      have rr := rate.1.1; positivity
    rw [←one] at two; obtain rfl := mul_right_cancel₀ nz.ne' two
    have rep i := congrArg Prod.fst (obs i i)
    have gg : g=G := by
      funext i; apply (pow_left_inj₀ (live i).2.2.1.le (live i).2.2.2.le (by decide : 2≠0)).mp
      apply mul_right_cancel₀ (show 1+r≠0 by linarith only [rate.1.1]); have z := one i i
      dsimp only [l,scan] at z rep; linear_combination (1-r)*rep i+2*z
    subst G
    have prod i : p i*(1-p i)=q i*(1-q i) := by
      have e := rep i; dsimp only [scan] at e
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (live i).2.2.1.ne')
        (sub_ne_zero.mpr rate.1.2.ne'))
      linear_combination -e/2
    have diff i j : p i-p j=q i-q j := by
      have h := one i j; have k := one j i; dsimp only [l,scan] at h k
      have ne : r^2-1≠0 := by
        nlinarith only [mul_pos (sub_pos.mpr rate.1.2) (show 0<1+r by linarith [rate.1.1])]
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (live i).2.2.1.ne' (live j).2.2.1.ne') ne)
      linear_combination h-k
    refine ⟨rfl,rfl,?_⟩; by_cases eq : p o=q o
    · left; funext i; linarith only [eq,diff i o]
    · right; have mirror : q o=1-p o := by
        have zero : (p o-q o)*(1-p o-q o)=0 := by linear_combination prod o
        linarith only [(mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr eq)]
      intro i; have v := diff i o; rw [mirror] at v
      have w : q i=p i+1-2*p o := by linarith only [v]
      have z := prod i; rw [w] at z
      have factor : (p i-p o)*(p o-q o)=0 := by rw [mirror]; linear_combination -z/2
      have same := sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (sub_ne_zero.mpr eq))
      exact ⟨same,by linarith only [w,same]⟩
  · rintro ⟨rfl,rfl,h⟩ i j; rcases h with rfl|h
    · rfl
    · dsimp only [scan]; rw [(h i).1,(h j).1,(h i).2,(h j).2]; congr 1 <;> ring

end MathlibExt.Probability.StaleReadCrossLagOrientation
