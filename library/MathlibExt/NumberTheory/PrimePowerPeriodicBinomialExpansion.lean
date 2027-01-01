/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Binomial coordinates of functions with a prime power period

## References

* P. L. Clark, [*Algebraic Number Theory II*](https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf),
  Proposition 4.6 and Theorem 4.7, pp. 130–131.
-/

namespace MetaMathlibExt
open Finset Polynomial
private lemma period {p : ℕ} [Fact p.Prime] (t i : ℕ) (hi : i < p ^ t) :
    Function.Periodic (fun x : ℕ ↦ (x.choose i : ZMod p)) (p^t) := by
  intro x; dsimp only
  rw [← coeff_X_add_one_pow,← coeff_X_add_one_pow,pow_add,add_pow_char_pow,one_pow,
    mul_add,mul_one,coeff_add,coeff_mul_X_pow',ite_eq_right (by omega),zero_add]

/-- **Binomial coordinates for functions of prime power period over a prime field.**
Let $p$ be prime, $t>0$ and $M$ a vector space over $\mathbb F_p$. For $0\le i<p^t$, the
function $x\mapsto\binom{x}{i}\bmod p$ on the natural numbers has period $p^t$. Every
$M$-valued function of that period has a unique expansion as a sum of those binomial functions
with coefficients in $M$. The indicated period need not be the least one. The hypothesis
$t > 0$ is Clark's hypothesis; the statement for every natural number $t$ (including $t = 0$) is
derived here.

Source: P. L. Clark, [*Algebraic Number Theory II*](https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf),
Proposition 4.6 and Theorem 4.7, pp. 130–131, state the periodicity and finite expansion. -/
public theorem prime_power_periodic_binomial_expansion {p t : ℕ} [Fact p.Prime]
    (M : Type*) [AddCommGroup M] [Module (ZMod p) M] :
    (∀ i : Fin (p^t), Function.Periodic (fun x : ℕ ↦ (x.choose i.val : ZMod p)) (p^t)) ∧
      ∀ f : ℕ → M, Function.Periodic f (p^t) → ∃! c : Fin (p^t) → M,
        ∀ x : ℕ, f x=∑ i, (x.choose i.val : ZMod p) • c i := by
  refine ⟨fun i ↦ period t i i.isLt,?_⟩; intro f hf
  let N := p^t
  have hN : 0<N := pow_pos (Fact.out (p := p.Prime)).pos _
  let b (k : ℕ) := (fwdDiff 1)^[k] f 0
  let c (i : Fin N) := b i.val
  let g (x : ℕ) := ∑ i : Fin N, (x.choose i.val : ZMod p) • c i
  have small {x : ℕ} (hx : x<N) : f x=g x := by
    have H := shift_eq_sum_fwdDiff_iter 1 f x 0
    have h : f x=∑ i ∈ range (x+1), x.choose i • b i := by simpa [b] using H
    rw [h]; dsimp only [g,c]; rw [Fin.sum_univ_eq_sum_range (fun i ↦ (x.choose i : ZMod p) • b i)]
    simp only [Nat.cast_smul_eq_nsmul]; apply sum_subset (range_mono (by omega))
    intro i _ h'; rw [mem_range,not_lt] at h'; simp [Nat.choose_eq_zero_of_lt (by omega : x < i)]
  have hg (x : ℕ) : g (x+N)=g x := by
    dsimp only [g]; exact sum_congr rfl (fun i _ ↦ congrArg (· • c i) (period t i i.isLt x))
  have allx (x : ℕ) : f x=g x := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases hx : x<N; · exact small hx
      have H := ih (x-N) (by omega); have eqn : x-N+N=x := by omega
      exact (eqn ▸ hf (x-N)).trans (H.trans (eqn ▸ hg (x-N)).symm)
  refine ⟨c,allx,?_⟩; intro a ha
  have uniq (n : ℕ) (hn : n<N) : a ⟨n,hn⟩=c ⟨n,hn⟩ := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      let j : Fin N := ⟨n,hn⟩
      have H : ∑ i : Fin N, (n.choose i.val : ZMod p) • (a i-c i)=0 := by
        simp only [smul_sub,sum_sub_distrib]; exact sub_eq_zero.mpr ((ha n).symm.trans (allx n))
      rw [sum_eq_single j] at H
      · apply sub_eq_zero.mp; simpa [j] using H
      · intro i _ hij
        by_cases h : i.val<n
        · rw [ih i.val h i.isLt]; simp
        · have h' : n < i.val := lt_of_le_of_ne (Nat.le_of_not_gt h) (fun e ↦ hij (Fin.ext e.symm))
          simp [Nat.choose_eq_zero_of_lt h']
      · simp
  exact funext fun i ↦ uniq i.val i.isLt

end MetaMathlibExt
