/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineExperts
import Mathlib.Tactic

/-!
# Loss against a comparator that can change expert every round

The comparator is not a single fixed expert: it may pick any sequence of actions after the
whole loss stream is known. Even a policy using the complete history cannot beat the guarantee
of choosing uniformly when evaluated against this unrestricted comparator.
-/

@[expose] public section

namespace Cslib.MachineLearning.OnlineExperts

open Finset Convexity MathlibExt.GameTheory.Regret

variable {X : Type*} [Fintype X] [Nonempty X]

private abbrev Loss (X : Type*) := X → Set.Icc (0 : ℝ) 1

omit [Nonempty X] in
private theorem total (p : StdSimplex ℝ X) : ∑ x, p.weights x = 1 :=
  ((isSimplex_iff _).mp (isSimplex_weights p)).2

private noncomputable def leastWeight (p : StdSimplex ℝ X) : X :=
  (exists_min_image univ (fun x => p.weights x) univ_nonempty).choose

private theorem small (p : StdSimplex ℝ X) : p.weights (leastWeight p) ≤ 1 / Fintype.card X := by
  have hm := (exists_min_image univ (fun x => p.weights x) univ_nonempty).choose_spec.2
  have h : ∑ _x : X, p.weights (leastWeight p) ≤ ∑ x, p.weights x :=
    sum_le_sum fun i hi => hm i hi
  rw [total, sum_const, card_univ, nsmul_eq_mul] at h
  apply (le_div_iff₀ (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card X)).mpr
  linarith

private noncomputable def penalize (a : X) : Loss X := by
  classical exact fun x => if x = a then 0 else 1

private noncomputable def freeAction (H : Policy X) (t : ℕ) : X :=
  leastWeight (H t fun u => penalize (freeAction H u.val))
termination_by t
decreasing_by exact u.isLt

omit [Nonempty X] in
private theorem single_charge (p : StdSimplex ℝ X) (a : X) :
    ∑ x, p.weights x * (penalize a x : ℝ) = 1 - p.weights a := by
  classical
  have aux (x : X) : p.weights x * (penalize a x : ℝ) =
      p.weights x - (if x = a then p.weights x else 0) := by
    by_cases h : x = a <;> simp [penalize, h]
  simp_rw [aux]; rw [sum_sub_distrib, total, Fintype.sum_ite_eq']

/-- **A switching comparator can force linear loss on every causal expert policy.**
For a finite nonempty set of $N$ experts, the policy chooses a distribution in each round
using only past losses. There exists a single binary loss stream and a comparator action
sequence such that the comparator always pays zero and the policy incurs expected loss at least
$T(1-1/N)$ for every horizon $T$. The comparator may change actions without penalty.

Source: A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.1, pp. 8–9 of the author-hosted chapter,
states the lower bound against unrestricted action sequences. Here one loss stream and one
zero-cost comparator witness the bound simultaneously for all horizons. -/
private theorem exists_switching_comparator (H : Policy X) :
    ∃ (l : ℕ → X → Set.Icc (0 : ℝ) 1) (g : ℕ → X), (∀ t x, l t x = 0 ∨ l t x = 1) ∧
      (∀ t, l t (g t) = 0) ∧ ∀ T : ℕ,
        T * (1 - 1 / (Fintype.card X : ℝ)) ≤ expectedLoss
          (fun (t : Fin T) x => (decision H l t.val).weights x) (fun t x => (l t.val x : ℝ)) := by
  classical
  let g := freeAction H
  let l := fun t => penalize (g t)
  refine ⟨l, g, ?_, ?_, ?_⟩
  · intro t x; dsimp [l, penalize]; split <;> simp
  · intro t; simp [l, penalize]
  · intro T
    have fixed (t : ℕ) : g t = leastWeight (decision H l t) := by
      change freeAction H t = _; rw [freeAction]; rfl
    have charge (t : Fin T) : 1 - 1 / (Fintype.card X : ℝ) ≤
        ∑ x, (decision H l t.val).weights x * (l t.val x : ℝ) := by
      rw [single_charge, fixed]; linarith [small (decision H l t.val)]
    simpa only [expectedLoss, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      sum_le_sum (s := univ) fun t _ => charge t

omit [Nonempty X] in
private theorem regret_one (p : StdSimplex ℝ X) (l : Loss X) (a : X) :
    (∑ x, p.weights x * (l x : ℝ)) - l a ≤ 1 - p.weights a := by
  classical
  have point (x : X) : p.weights x * ((l x : ℝ) - l a) ≤ p.weights x * (penalize a x : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ (p.weights_nonneg x)
    by_cases h : x = a
    · simp [h, penalize]
    · simp [penalize, h]; linarith [(l x).property.2, (l a).property.1]
  have z := sum_le_sum (s := univ) fun x _ => point x
  simp_rw [mul_sub] at z; rwa [sum_sub_distrib, ← sum_mul, total, one_mul, single_charge] at z

/-- **Minimax regret against freely switching experts.** Let $N>0$ be the number of experts and
$T$ a nonnegative integer horizon. At each round a causal policy chooses a distribution using
only the preceding loss vectors. A comparator may choose a different expert each round at no
switching cost. The policy’s regret is its cumulative expected loss minus the comparator’s
cumulative loss. The least real number a policy can guarantee as an upper bound on this regret,
for every loss stream in $[0,1]^N$ and every comparator path over the first $T$ rounds, is
$T(1-1/N)$. Some policy attains this guarantee, and no policy guarantees a smaller number.
The value is zero when $N=1$ or $T=0$.

Source: A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.1, pp. 8–9 of the author-hosted chapter,
gives the lower bound against all action sequences. The matching uniform-policy upper bound
for every unit-interval loss stream and the exact minimum over guarantees are proved here. -/
theorem least_switching_guarantee (X : Type*) [Fintype X] [Nonempty X] (T : ℕ) :
    IsLeast {r : ℝ | ∃ H : Policy X, ∀ (l : ℕ → X → Set.Icc (0 : ℝ) 1) (g : Fin T → X),
      expectedLoss (fun (t : Fin T) x => (decision H l t.val).weights x)
        (fun t x => (l t.val x : ℝ)) -
        (∑ t : Fin T, (l t.val (g t) : ℝ)) ≤ r} (T * (1 - 1 / (Fintype.card X : ℝ))) := by
  have np : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let u : StdSimplex ℝ X := StdSimplex.ofWeights (fun _ => 1 / Fintype.card X)
    (fun _ => by positivity) (by simp [np])
  constructor
  · refine ⟨fun _ _ => u, ?_⟩; intro l g
    have h := sum_le_sum (s := univ) fun (t : Fin T) _ => regret_one u (l t.val) (g t)
    simpa [decision, expectedLoss, sum_sub_distrib, u, mul_sub] using h
  · rintro r ⟨H, hr⟩
    obtain ⟨l, g, _, hz, hb⟩ := exists_switching_comparator H
    have bound := hr l (fun t => g t.val)
    exact (hb T).trans (by simpa [hz] using bound)

/-- **Uniform play is the only one-round minimax distribution against a switching comparator.**
For a distribution $p$ on a finite set of $N>0$ experts, the one-round excess of expected
loss over the loss of comparator action $a$ is $\sum_i p_i\ell_i-\ell_a$. This excess is at
most $1-1/N$ for every loss vector $\ell\in[0,1]^N$ and every action $a$ if and only if
$p_i=1/N$ for every expert $i$.

Source: A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.1, pp. 8–9 of the author-hosted chapter,
states the lower bound against unrestricted comparator paths. The one-round equivalence and
uniqueness of the minimax distribution are proved here. -/
theorem one_round_guarantee_iff (p : StdSimplex ℝ X) :
    (∀ (l : X → Set.Icc (0 : ℝ) 1) (a : X), (∑ x, p.weights x * (l x : ℝ)) - l a ≤
      1 - 1 / (Fintype.card X : ℝ)) ↔ ∀ a, p.weights a = 1 / Fintype.card X := by
  classical
  constructor
  · intro h
    have lew (a : X) : 1 / (Fintype.card X : ℝ) ≤ p.weights a := by
      have z := h (penalize a) a
      rw [single_charge] at z; simp [penalize] at z; rw [one_div]; linarith
    have sums : ∑ _a : X, (1 / (Fintype.card X : ℝ)) = ∑ a, p.weights a := by
      rw [total]; simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
    exact fun a => ((sum_eq_sum_iff_of_le fun b _ => lew b).mp sums a (mem_univ a)).symm
  · intro h l a; simpa [h a] using regret_one p l a

end Cslib.MachineLearning.OnlineExperts
