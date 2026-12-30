/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Function.Iterate
import Mathlib.Data.List.TakeDrop

/-!
# Jacobi decoding reaches the greedy answer after at most T rounds, and may need all of them

A greedy rule $g$ gives, after every prefix, the token that a model decodes greedily after it, so
that the greedy answer of $T$ tokens satisfies $y^*_t = g(y^*_0 \cdots y^*_{t-1})$ for every
$t < T$. Jacobi decoding starts from any guess $y$ of $T$ tokens and, in one round, replaces every
token in parallel by the greedy token after the current guess of its prefix:
$(Jy)_t = g(y_0 \cdots y_{t-1})$. After $k$ rounds the first $k$ tokens are those of the greedy
answer, whatever the start, so that $T$ rounds give the greedy answer; for a nonempty set of tokens,
every rule $g$ and every length $T$, it is the unique fixed point of a round. But for every
$T \ge 1$ and any two different tokens, some rule and some start are still wrong after $T - 1$
rounds.

* `jacobiStep`: one round of Jacobi decoding.
* `jacobiStep_iterate_apply`: after $k$ rounds the first $k$ tokens are those of the greedy answer,
  whatever the start.
* `existsUnique_jacobiStep_eq`: for a nonempty set of tokens, every rule $g$ and every length $T$,
  the greedy answer exists and is the unique fixed point of a round.
* `exists_jacobiStep_iterate_ne`: for every $T \ge 1$ and any two different tokens, some rule and
  some start are still wrong after $T - 1$ rounds.

**Reading.** For an answer of $100$ tokens, $100$ rounds of Jacobi decoding give the greedy answer
from every start, and for some rules $99$ rounds do not (tests): in the worst case, decoding all
positions in parallel saves no round.

## References

* Y. Song et al., *Accelerating Feedforward Computation via Parallel Nonlinear Equation Solving*,
  ICML, 2021.
* A. Santilli et al., *Accelerating Transformer Inference for Translation via Parallel Decoding*,
  ACL, 2023.
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels.JacobiDecoding

variable {V : Type*} {T : ℕ}

/-- **One round of Jacobi decoding.** For a set $V$ of tokens, a greedy rule $g$, which gives after
every finite sequence of tokens the token that a model decodes greedily after it, and a guess
$y = y_0 \cdots y_{T-1}$ of $T$ tokens, one round replaces every token $y_t$ by
$g(y_0 \cdots y_{t-1})$, the greedy token after the current guess of its prefix; all positions are
replaced at once. A guess $y^*$ is the greedy answer of $g$ if and only if one round leaves it
unchanged.

Source: introduced here, as notation, for the Jacobi iteration of Y. Song et al., *Accelerating
Feedforward Computation via Parallel Nonlinear Equation Solving*, ICML, 2021, in substance, and A.
Santilli et al., *Accelerating Transformer Inference for Translation via Parallel Decoding*, ACL,
2023, in substance, for language models. -/
def jacobiStep (g : List V → V) (y : Fin T → V) : Fin T → V :=
  fun t => g ((List.ofFn y).take t)

-- the prefix of length `t` only depends on the first `t` tokens
private theorem take_ofFn_congr {y z : Fin T → V} (t : ℕ)
    (h : ∀ i : Fin T, (i : ℕ) < t → y i = z i) :
    (List.ofFn y).take t = (List.ofFn z).take t := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    simp only [List.length_take, List.length_ofFn, lt_min_iff] at h1
    exact h ⟨n, h1.2⟩ h1.1

-- a token occurs in the prefix of length `t` when it is one of the first `t` tokens
private theorem mem_take_ofFn {z : Fin T → V} {b : V} (t : ℕ) :
    b ∈ (List.ofFn z).take t ↔ ∃ i : Fin T, (i : ℕ) < t ∧ z i = b := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨n, hn, h⟩
    simp only [List.length_take, List.length_ofFn, lt_min_iff] at hn
    simp only [List.getElem_take, List.getElem_ofFn] at h
    exact ⟨⟨n, hn.2⟩, hn.1, h⟩
  · rintro ⟨i, hi, h⟩
    refine ⟨i, by simp [hi, i.isLt], ?_⟩
    simp only [List.getElem_take, List.getElem_ofFn]
    exact h

/-- **After $k$ rounds the first $k$ tokens are those of the greedy answer, whatever the start.**
For a greedy rule $g$, its greedy answer $y^*$ of $T$ tokens, which one round leaves unchanged, any
start $y$, any number $k$ of rounds and any position $t < k$, the token at position $t$ after $k$
rounds from $y$ is $y^*_t$.

Source: derived here, with its proof; the statement is that of Y. Song et al., *Accelerating
Feedforward Computation via Parallel Nonlinear Equation Solving*, ICML, 2021, in substance, and A.
Santilli et al., *Accelerating Transformer Inference for Translation via Parallel Decoding*, ACL,
2023, in substance, for language models. -/
theorem jacobiStep_iterate_apply (g : List V → V) {ystar : Fin T → V}
    (hstar : jacobiStep g ystar = ystar) (y : Fin T → V) (k : ℕ) (t : Fin T) (ht : (t : ℕ) < k) :
    (jacobiStep g)^[k] y t = ystar t := by
  induction k generalizing t with
  | zero => exact absurd ht (Nat.not_lt_zero _)
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← hstar]
    simp only [jacobiStep]
    congr 1
    exact take_ofFn_congr t fun i hi => ih i (by omega)

/-- **For a nonempty set of tokens, every rule $g$ and every length $T$, the greedy answer exists
and is the unique fixed point of a round.** For a nonempty set of tokens, every greedy rule $g$ and
every length $T$, exactly one sequence of $T$ tokens is left unchanged by one round of Jacobi
decoding: the greedy answer, which $T$ rounds reach from every start. The set of tokens must be
nonempty for $T \ge 1$.

Source: derived here, with its proof. -/
theorem existsUnique_jacobiStep_eq [Inhabited V] (g : List V → V) :
    ∃! ystar : Fin T → V, jacobiStep g ystar = ystar := by
  -- every fixed point is the result of `T` rounds from any start
  have key : ∀ ystar, jacobiStep g ystar = ystar → ∀ y, (jacobiStep g)^[T] y = ystar :=
    fun ystar h y => funext fun t => jacobiStep_iterate_apply g h y T t t.isLt
  -- a token that is final after `k` rounds stays the same in the next round
  have stable : ∀ (y : Fin T → V) (k : ℕ) (t : Fin T), (t : ℕ) < k →
      (jacobiStep g)^[k] y t = (jacobiStep g)^[k + 1] y t := by
    intro y k
    induction k with
    | zero => intro t ht; exact absurd ht (Nat.not_lt_zero _)
    | succ k ih =>
      intro t ht
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (k + 1)]
      simp only [jacobiStep]
      congr 1
      exact take_ofFn_congr t fun i hi => ih i (by omega)
  refine ⟨(jacobiStep g)^[T] default, ?_, fun y' hy' => (key y' hy' default).symm⟩
  funext t
  rw [← Function.iterate_succ_apply' (jacobiStep g) T default]
  exact (stable default T t t.isLt).symm

/-- **For every $T \ge 1$ and any two different tokens, some rule and some start are still wrong
after $T - 1$ rounds.** For $T \ge 1$ and tokens $a \ne b$, there are a greedy rule $g$, a start $y$
and the greedy answer $y^*$ of $g$, left unchanged by one round, such that $T - 1$ rounds from $y$
do not give $y^*$.

Source: derived here, with its proof. -/
theorem exists_jacobiStep_iterate_ne (hT : 1 ≤ T) {a b : V} (hab : a ≠ b) :
    ∃ (g : List V → V) (y ystar : Fin T → V), jacobiStep g ystar = ystar ∧
      (jacobiStep g)^[T - 1] y ≠ ystar := by
  classical
  -- the rule: `b` as soon as `b` occurs in the prefix, `a` otherwise
  obtain ⟨g, hg⟩ : ∃ g : List V → V, ∀ h, g h = if b ∈ h then b else a := ⟨_, fun _ => rfl⟩
  have hround : ∀ (k : ℕ) (t : Fin T),
      (jacobiStep g)^[k] (fun _ => b) t = if (t : ℕ) < k then a else b := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [Function.iterate_succ_apply']
      simp only [jacobiStep, hg]
      have hmem : b ∈ (List.ofFn ((jacobiStep (T := T) g)^[k] fun _ => b)).take t ↔
          k < (t : ℕ) := by
        rw [mem_take_ofFn]
        constructor
        · rintro ⟨i, hi, h⟩
          rw [ih] at h
          split_ifs at h with h'
          · exact absurd h hab
          · omega
        · intro hk
          exact ⟨⟨k, by omega⟩, hk, by rw [ih]; simp⟩
      by_cases hk : k < (t : ℕ)
      · have h1 : ¬ (t : ℕ) < k + 1 := by omega
        simp only [hmem.2 hk, h1, ite_true, ite_false]
      · have h1 : (t : ℕ) < k + 1 := by omega
        have h2 : b ∉ (List.ofFn ((jacobiStep (T := T) g)^[k] fun _ => b)).take t :=
          fun h => hk (hmem.1 h)
        simp only [h2, h1, ite_true, ite_false]
  refine ⟨g, fun _ => b, fun _ => a, ?_, fun h => ?_⟩
  · funext t
    have h2 : b ∉ (List.ofFn fun _ : Fin T => a).take t := by
      rw [mem_take_ofFn]
      rintro ⟨i, -, h⟩
      exact hab h
    simp only [jacobiStep, hg, h2, ite_false]
  · have := congrFun h ⟨T - 1, by omega⟩
    rw [hround] at this
    simp at this
    exact hab this.symm

end Cslib.MachineLearning.LanguageModels.JacobiDecoding
