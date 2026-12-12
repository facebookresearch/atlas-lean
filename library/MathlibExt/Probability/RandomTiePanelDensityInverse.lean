/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Blind panel wins with randomized ties

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent samples, p. 24; §6.1.2, finite masses, pp. 171–174. Vadhan studies independent
samples and finite source masses. This tie-resolved panel experiment and inversion on a joint
breakpoint grid are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.RandomTiePanelDensityInverse
open Finset

/-- **Win chance inside a tied score level.** Given the candidate score, draw $k$ opponents
independently from the common reference law. Let $l$ and $u$ be the probabilities that a draw
is strictly below and weakly below the candidate, respectively. Use a uniformly random
priority permutation independent of all scores. The number of opponents preceding the
candidate is uniform from zero to $k$. Those opponents must be strictly below; the others may
tie.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent samples, p. 24; §6.1.2, finite masses, pp. 171–174. Vadhan considers
independent finite draws. This priority-resolved panel readout is defined here. -/
noncomputable def win (l u : ℝ) (k : ℕ) := (∑ j ∈ range (k+1),u^j*l^(k-j))/(k+1)

/-- **Finite panel readings determine the net density jump at every positive knot.**
On an ordered reference CDF grid each score level gives an interval between two knots, or
starts at zero. For a candidate law, its mass on an interval is its density times the interval
width. Compare the probability of beating $k$ independent opponents from the common reference
law for $k=0,\ldots,n-1$, with an independent uniform priority permutation. On a shared grid
of $n$ distinct positive right or left endpoints these readings agree exactly when the
total ending density minus starting density agrees at every positive knot. This suffices for
all panel sizes. Splitting an interval of unchanged density at a new knot cannot affect any
reading. The algebra also applies to signed densities and overlapping interval families.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent samples, p. 24; §6.1.2, finite masses, pp. 171–174. Vadhan describes
independent sampling and finite source masses. The finite recovery and invisibility of
constant-density subdivisions are proved here. -/
theorem readings {I : Type*} [Fintype I] (n : ℕ) (x : Fin n → ℝ)
    (pos : ∀ j, 0 < x j) (inj : Function.Injective x) (lo : I → Option (Fin n)) (hi : I → Fin n) :
    let left := fun i ↦ (lo i).elim 0 x
    let R := fun (f : I → ℝ) k ↦ ∑ i,f i*(x (hi i)-left i)*win (left i) (x (hi i)) k
    let J := fun (f : I → ℝ) (j : Fin n) ↦ ∑ i,((if hi i=j then f i else 0)-
      (if lo i=some j then f i else 0))
    (∀ f g : I → ℝ,((∀ k,k < n → R f k=R g k) ↔ J f=J g) ∧
      (J f=J g → ∀ k,R f k=R g k)) ∧ ∀ l u v : ℝ,∀ k : ℕ,
      (u-l)*win l u k=(v-l)*win l v k+(u-v)*win v u k := by
  classical
  intro L R J
  have cell (l u : ℝ) (k : ℕ) : ((k:ℝ)+1)*((u-l)*win l u k)=u^(k+1)-l^(k+1) := by
    dsimp [win]; have nz : (k:ℝ)+1≠0 := by positivity
    field_simp [nz]; have e := geom_sum₂_mul u l (k+1); simpa [mul_comm] using e
  have obs (f : I → ℝ) (k : ℕ) : ((k:ℝ)+1)*R f k=∑ j,J f j*(x j)^(k+1) := by
    dsimp [J,R]; simp only [mul_sum,sum_mul]
    rw [sum_comm (s := (univ : Finset (Fin n))) (t := univ)]
    apply sum_congr rfl; intro i _
    have core : ((k:ℝ)+1)*(f i*(x (hi i)-L i)*win (L i) (x (hi i)) k)=
        f i*(x (hi i)^(k+1)-(L i)^(k+1)) := by linear_combination f i*cell (L i) (x (hi i)) k
    rw [core]
    simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,mul_sub]
    cases e : lo i with
    | none => simp [L,e]
    | some z => simp [L,e]
  refine ⟨?_,?_⟩
  · intro f g; have back (eq : J f=J g) k : R f k=R g k := by
      have a := obs f k; rw [eq,← obs] at a; exact mul_left_cancel₀ (by positivity) a
    refine ⟨⟨?_,fun eq k _ ↦ back eq k⟩,back⟩; intro pref
    let v := fun j ↦ (J f j-J g j)*x j
    have mom (k : Fin n) : (∑ j,v j*(x j)^k.val)=0 := by
      have e := obs f k.val; rw [pref _ k.isLt,obs] at e
      have c j : v j*x j^k.val=J f j*x j^(k.val+1)-J g j*x j^(k.val+1) := by
        dsimp [v]; rw [pow_succ]; ring
      simp_rw [c,sum_sub_distrib,e,sub_self]
    have zero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj mom
    funext j; have z := congrFun zero j; change (J f j-J g j)*x j=0 at z
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (pos j).ne')
  · intro l u v k; apply mul_left_cancel₀ (show (k:ℝ)+1≠0 by positivity)
    rw [mul_add,cell,cell,cell]; ring

end MathlibExt.Probability.RandomTiePanelDensityInverse
