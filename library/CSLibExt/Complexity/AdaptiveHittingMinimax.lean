/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-!
# Sharp adaptive query risk for a hidden marked set

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9, p. 77; §2.3, Proposition 2.25, pp. 24–25. The book asks about hitting-sampler
parameters and uses zero-path indistinguishability for a deterministic integration lower bound.
The exact adaptive randomized testing tradeoff, optimum equal-error rate, and its finite-seed
arithmetic are derived here.
-/

@[expose] public section
namespace Cslib.Complexity.AdaptiveHittingMinimax
open Finset

/-- **Adaptive search tree.** An internal node queries membership of a named position and
branches on the observed bit. A leaf gives the probability of declaring that marks exist.
A family of trees drawn from a finite random seed models random queries; leaf probabilities
allow an additional final coin. Validity of the probabilities is required in risk statements.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, uses the path of a deterministic algorithm on an all-zero
oracle. The randomized testing model here permits a false positive at a leaf. -/
inductive Tree (X : Type*) where
  | leaf (p : ℚ)
  | ask (x : X) (next : Bool → Tree X)

/-- **Acceptance on a marked set.** Follow each branch according to actual membership in the
supplied finite set. Accepting means declaring the set nonempty; acceptance on the empty
set is therefore a false positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9, p. 77, defines a sampler by its probability of hitting a dense set. This
adaptive test can also accept without finding a mark. -/
def run {X : Type*} [DecidableEq X] : Tree X → Finset X → ℚ
  | .leaf p,_ => p
  | .ask x next,M => run (next (decide (x ∈ M))) M

/-- **Distinct queries on the all-negative path.** Starting at the root, always take the
negative branch and collect all its queried positions. Repeated probes contribute only once
and execution stops on encountering a leaf.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, treats queries made under zero replies. This finite set
records them for the one-tree comparison here. -/
def inspected {X : Type*} [DecidableEq X] : Tree X → Finset X
  | .leaf _ => ∅
  | .ask x next => insert x (inspected (next false))

/-- **Indistinguishability on an avoided path.** If no mark belongs to the set inspected on
the empty input, an adaptive tree has exactly the same acceptance probability as on the
empty input. In particular, adaptivity after the first positive reply cannot affect this event.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, constructs an input agreeing on the previously queried
locations. The identity here applies to every disjoint marked set. -/
theorem avoided {X : Type*} [DecidableEq X] (P : Tree X) (M : Finset X)
    (h : Disjoint (inspected P) M) : run P M = run P ∅ := by
  induction P with
  | leaf => rfl
  | ask x next ih =>
    have hx : x ∉ M := fun hM ↦ disjoint_left.mp h (mem_insert_self ..) hM
    have rest := h.mono_left (subset_insert x _)
    simpa [run,hx] using ih false rest

/-- **Uniform fixed-size masks.** The members are exactly the subsets of the finite position
space that have the prescribed size. An impossible size gives an empty family.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9, p. 77, uses a strict density threshold. We stratify by exact cardinality
rather than asserting an asymptotic sampling cost. -/
def masks (X : Type*) [Fintype X] (k : ℕ) := (univ : Finset X).powersetCard k

private lemma mask_card (X : Type*) [Fintype X] (k : ℕ) :
    (masks X k).card = (Fintype.card X).choose k := by
  simp [masks]

private theorem avoid_count {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) (k : ℕ) :
    ((masks X k).filter (Disjoint S)).card = (Fintype.card X-S.card).choose k := by
  have eq : (masks X k).filter (Disjoint S) = (univ \ S).powersetCard k := by
    ext U; simp only [mem_filter,masks,mem_powersetCard,subset_univ,true_and,subset_sdiff]
    exact ⟨fun h ↦ ⟨h.2.symm,h.1⟩,fun h ↦ ⟨h.2,h.1.symm⟩⟩
  rw [eq,card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ]

/-- **Avoidance probability of a uniform sample without replacement.** In a population of
size $N$, a uniform $k$-set avoids a specified $t$-set with probability
$\binom{N-t}{k}/\binom Nk$ for $k,t≤N$. The numerator can vanish, including when any such two
sets must overlap. The definition uses totalized rational division outside the sampling regime.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9, p. 77, asks for hitting-sampler guarantees. This finite failure probability
and its use against adaptive trees are calculated here. -/
def avoid (N t k : ℕ) : ℚ := ((N-t).choose k : ℚ) / N.choose k

private theorem transpose (N t k : ℕ) (ht : t ≤ N) (hk : k ≤ N) : avoid N t k = avoid N k t := by
  classical
  let X := Fin N
  have E (a b : ℕ) : (∑ T ∈ masks X a, ∑ U ∈ masks X b, (if Disjoint T U then 1 else 0)) =
      N.choose a * (N-a).choose b := by
    simp only [sum_boole,avoid_count,Fintype.card_fin,X]
    rw [sum_congr rfl (g := fun _ ↦ (N-a).choose b)]; swap
    · intro T hT; simp [(mem_powersetCard.mp hT).2]
    simp [mask_card]
  have eq : N.choose t * (N-t).choose k = N.choose k * (N-k).choose t := by
    rw [← E,← E,sum_comm]; apply sum_congr rfl; intro U _; apply sum_congr rfl; intro T _
    by_cases h : Disjoint T U
    · simp [h,h.symm]
    · simp [h,show ¬ Disjoint U T from fun e ↦ h e.symm]
  unfold avoid; apply (div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hk).ne')
    (by exact_mod_cast (Nat.choose_pos ht).ne')).mpr; exact_mod_cast (by nlinarith only [eq] :
      (N-t).choose k * N.choose t = (N-k).choose t * N.choose k)

private lemma null_bound {X : Type*} [Fintype X] [DecidableEq X] (P : Tree X) (k : ℕ)
    (valid : ∀ M, run P M ≤ 1) :
    (1-run P ∅)*((Fintype.card X-(inspected P).card).choose k : ℚ) ≤
      ∑ M ∈ masks X k, (1-run P M) := by
  have I (M : Finset X) : (if Disjoint (inspected P) M then 1-run P ∅ else 0) ≤ 1-run P M := by
    split_ifs with h
    · rw [avoided P M h]
    · linarith [valid M]
  have H := sum_le_sum (s := masks X k) (fun M _ ↦ I M)
  simpa [sum_ite,avoid_count,mul_comm,mul_sub] using H

/-- **Worst-case miss probability for any adaptive randomized tester.** Let a normalized
nonnegative law on finitely many seeds select valid trees on $N$ positions. On the empty
input each seed inspects at most $t≤N$ distinct positions. Write $\alpha$ for its overall
false-positive probability. For some marked set of size $k≤N$, the probability of a negative
verdict is at least $(1-\alpha)\binom{N-t}k/\binom Nk$. No limit on probes after a positive
reply is needed for this lower bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9, p. 77, asks for hitting-sampler parameters, and §2.3, Proposition 2.25, pp.
24–25, uses a zero-reply path for deterministic integration. The randomized finite minimax
obstruction combines these ideas in a different test model. -/
theorem lower {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R] (w : R → ℚ)
    (hw : ∀ r, 0 ≤ w r) (norm : ∑ r, w r = 1) (P : R → Tree X) (v : ∀ r M, run (P r) M ≤ 1)
    (k t : ℕ) (hk : k ≤ Fintype.card X) (ht : ∀ r, (inspected (P r)).card ≤ t) :
    let α := ∑ r, w r * run (P r) ∅
    ∃ M ∈ masks X k, (1-α)*avoid (Fintype.card X) t k ≤ ∑ r, w r * (1 - run (P r) M) := by
  intro α; classical
  let N := Fintype.card X
  have C := Nat.choose_pos hk
  have avg : (1-α)*((N-t).choose k : ℚ) ≤ ∑ M ∈ masks X k, ∑ r, w r * (1 - run (P r) M) := by
    rw [sum_comm]
    have L : 1-α = ∑ r, w r*(1-run (P r) ∅) := by simp [α,mul_sub,sum_sub_distrib,norm]
    rw [L,sum_mul]; apply sum_le_sum; intro r _; rw [mul_assoc,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hw r)
    apply le_trans _ (null_bound (P r) k (v r))
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (v _ _))
    exact_mod_cast Nat.choose_le_choose k (Nat.sub_le_sub_left (ht r) N)
  have ne : (masks X k).Nonempty := card_pos.mp (by rwa [mask_card])
  obtain ⟨M,hM,hm⟩ := (masks X k).exists_max_image (fun M ↦ ∑ r, w r * (1 - run (P r) M)) ne
  refine ⟨M,hM,?_⟩; have H := sum_le_sum (s := masks X k) hm
  simp only [sum_const,mask_card,nsmul_eq_mul] at H
  unfold avoid; rw [← mul_div_assoc]; apply (div_le_iff₀ (by exact_mod_cast C)).mpr
  rw [mul_comm (∑ r, _)]; exact avg.trans H

/-- **A tester on a fixed list of probes.** Return a certain positive verdict at the first
marked probe. If all probes fail, accept with the fixed probability $a$. This convention
includes empty query lists. Repeated probes do not increase detection probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9, p. 77, tests for intersection with a sample. The optional false-positive coin
on an empty intersection is local. -/
def scan {X : Type*} (a : ℚ) : List X → Tree X
  | [] => .leaf a
  | x::xs => .ask x fun b ↦ if b then .leaf 1 else scan a xs

private lemma scan_eq {X : Type*} [DecidableEq X] (a : ℚ) (l : List X) (M : Finset X) :
    run (scan a l) M = if Disjoint l.toFinset M then a else 1 := by
  induction l with
  | nil => simp [scan,run]
  | cons x xs ih => by_cases h : x ∈ M <;> simp [scan,run,h,ih,disjoint_insert_left]

/-- **Uniform probing attains the lower bound on every marked set.** On $N$ positions take
one uniform $t$-subset without replacement, scan its members and use probability $a\in[0,1]$
for a positive verdict if none is marked. The empty-input acceptance is $a$, each zero path
uses exactly $t$ distinct probes and every $k$-element marked set has miss probability
$(1-a)\binom{N-t}k/\binom Nk$. Thus randomizing the nonadaptive probe mask suffices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9, p. 77, concerns hitting dense sets. The exact without-replacement minimax
upper witness and false-positive tradeoff are proved here. -/
theorem attain {X : Type*} [Fintype X] [DecidableEq X] (M : Finset X) (t : ℕ)
    (ht : t ≤ Fintype.card X) (a : ℚ) :
    (∀ T ∈ masks X t, run (scan a T.toList) ∅ = a ∧ (inspected (scan a T.toList)).card = t) ∧
      (∑ T ∈ masks X t, (1-run (scan a T.toList) M)) / (masks X t).card =
        (1-a)*avoid (Fintype.card X) t M.card := by
  classical
  have Q (l : List X) : inspected (scan a l) = l.toFinset := by
    induction l with | nil => rfl | cons x xs ih => simp [scan,inspected,ih]
  refine ⟨fun T h ↦ ?_,?_⟩
  · simp [Q,scan_eq,(mem_powersetCard.mp h).2]
  · have E (T : Finset X) : 1-run (scan a T.toList) M = if Disjoint M T then 1-a else 0 := by
      rw [scan_eq]; simp only [toList_toFinset]; by_cases h : Disjoint T M
      · simp [h,h.symm]
      · simp [h,show ¬ Disjoint M T from fun e ↦ h e.symm]
    rw [transpose _ t M.card ht (card_le_univ M)]; simp_rw [E]; rw [sum_ite]
    simp [avoid_count,mask_card,avoid]
    ring


/-- **Equalizer criterion for optimal masks.** Let a finite nonempty seed space have the
uniform law, choose a $t$-element query mask at every seed, and declare success precisely
when it intersects the marked set. For all $k$-element targets to have miss probability at
most the minimax value, each must have *exactly* that miss probability. Equivalently, each
is avoided by exactly $|R|\binom{N-t}k/\binom Nk$ seeds. The claim includes empty masks and
repeated masks at different seeds. The mark and query sizes are bounded by the population size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9, p. 77, defines a uniform-seed hitting sampler. The equality condition concerns
exact optimality for a prescribed target size and mask size. -/
theorem equalizer {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    (T : R → Finset X) (k t : ℕ) (hk : k ≤ Fintype.card X) (ht : ∀ r, (T r).card = t) :
    let m (M : Finset X) := ((univ.filter fun r ↦ Disjoint (T r) M).card : ℚ) / Fintype.card R
    (∀ M ∈ masks X k, m M ≤ avoid (Fintype.card X) t k) ↔
      ∀ M ∈ masks X k, m M = avoid (Fintype.card X) t k := by
  classical
  intro m; let A := avoid (Fintype.card X) t k
  have pos : 0 < (Fintype.card R : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have E (M : Finset X) : m M = (∑ r, if Disjoint (T r) M then (1:ℚ) else 0)/Fintype.card R := by
    simp [m,sum_boole]
  have avg : (∑ M ∈ masks X k, m M) = (masks X k).card * A := by
    simp_rw [E]; rw [← sum_div,sum_comm]; simp only [sum_boole,avoid_count,ht,sum_const,card_univ,
      nsmul_eq_mul,mask_card,A,avoid]
    field_simp [Nat.choose_pos hk |>.ne']
  constructor
  · intro H M hM
    let f (U : Finset X) := A - m U
    have nn U (hU : U ∈ masks X k) : 0 ≤ f U := sub_nonneg.mpr (H U hU)
    have Z : ∑ U ∈ masks X k, f U = 0 := by simp [f,sum_sub_distrib,avg]
    have LE := single_le_sum nn hM; rw [Z] at LE; exact le_antisymm (H M hM) (sub_nonpos.mp LE)
  · intro H M hM; exact (H M hM).le

/-- **Necessary random-seed divisibility for attaining the minimax value.** A uniform
family of fixed-size masks giving the optimum guarantee for all $k$-subsets has seed count
$D$ satisfying $\binom Nk\mid D\binom{N-t}{k}$. This is a necessary arithmetic test, not
a construction from divisibility alone. It concerns always-declare-negative-on-miss testers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9, p. 77, asks how to obtain a hitting guarantee. Here exact attainment
constrains the size of a uniform fixed-mask family. -/
theorem divisibility {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    (T : R → Finset X) (k t : ℕ) (hk : k ≤ Fintype.card X) (ht : ∀ r, (T r).card = t)
    (opt : ∀ M ∈ masks X k, ((univ.filter fun r ↦ Disjoint (T r) M).card : ℚ) / Fintype.card R ≤
      avoid (Fintype.card X) t k) : (Fintype.card X).choose k ∣ Fintype.card R *
        (Fintype.card X - t).choose k := by
  have ne : (masks X k).Nonempty := card_pos.mp (by rw [mask_card]; exact Nat.choose_pos hk)
  obtain ⟨M,hM⟩ := ne
  have H := (equalizer T k t hk ht).mp opt M hM
  dsimp only [avoid] at H
  have eq := (div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero (α := R))
    (by exact_mod_cast (Nat.choose_pos hk).ne')).mp H
  refine ⟨(univ.filter fun r ↦ Disjoint (T r) M).card,?_⟩
  exact_mod_cast (by rw [mul_comm (Fintype.card R : ℚ),
                      mul_comm (((Fintype.card X).choose k : ℕ) : ℚ)];
                     exact eq.symm : (Fintype.card R : ℚ) * ((Fintype.card X-t).choose k : ℕ) =
                       ((Fintype.card X).choose k : ℕ) *
                         (((univ.filter fun r ↦ Disjoint (T r) M).card : ℕ) : ℚ))

/-- **Minimax tradeoff for the two error types.** On $N$ positions, take a seed law with
nonnegative weights summing to one over query trees whose acceptance values are at most one,
each seed's all-negative path inspecting at most $t$ distinct positions, with $t,k≤N$. Suppose
the tester has false-positive probability at most $a$ on the empty input and false-negative
probability at most $b$ at every $k$-set, and let $A=\binom{N-t}k/\binom Nk$. Then
$(1-a)A≤b$ and $A/(1+A)≤\max(a,b)$. Moreover, scanning one uniform $t$-subset and accepting
with probability $A/(1+A)$ on a miss has false-negative probability exactly $A/(1+A)$ at every
$k$-set. For $k=0$ the empty target is scored by both conventions. The scanning tester with a
general coin, its false-positive rate and its probe count are in `attain`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.9, p. 77, concerns finding a mark with a sampler. The two-sided equal-error
tradeoff for arbitrary adaptive queries is derived here. -/
theorem tradeoff {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R] (w : R → ℚ)
    (hw : ∀ r, 0 ≤ w r) (norm : ∑ r, w r = 1) (P : R → Tree X) (v : ∀ r M, run (P r) M ≤ 1)
    (k t : ℕ) (hk : k ≤ Fintype.card X) (ht : t ≤ Fintype.card X)
    (cost : ∀ r, (inspected (P r)).card ≤ t) (a b : ℚ)
    (fa : (∑ r, w r * run (P r) ∅) ≤ a)
    (miss : ∀ M ∈ masks X k, (∑ r, w r * (1 - run (P r) M)) ≤ b) :
    let A := avoid (Fintype.card X) t k
    (1-a)*A ≤ b ∧ A/(1+A) ≤ max a b ∧
      ∀ M ∈ masks X k, (∑ T ∈ masks X t, (1-run (scan (A/(1+A)) T.toList) M)) /
        (masks X t).card = A/(1+A) := by
  intro A; have nn : 0 ≤ A := by dsimp [A,avoid]; positivity
  obtain ⟨M,hM,h⟩ := lower w hw norm P v k t hk cost
  have lin := ((mul_le_mul_of_nonneg_right (sub_le_sub_left fa 1) nn).trans h).trans (miss M hM)
  have pos : 0 < 1+A := by linarith
  refine ⟨lin,(div_le_iff₀ pos).mpr ?_,fun U hU ↦ ?_⟩
  · nlinarith only [lin,le_max_right a b,mul_le_mul_of_nonneg_right (le_max_left a b) nn]
  · rw [(attain U t ht _).2,(mem_powersetCard.mp hU).2]; change (1-A/(1+A))*A = A/(1+A)
    field_simp; ring

end Cslib.Complexity.AdaptiveHittingMinimax
