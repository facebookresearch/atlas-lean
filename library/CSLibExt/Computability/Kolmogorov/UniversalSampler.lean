/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.Basic
public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTapeSimulation
public import CSLibExt.TheoryOfComputation.ProbabilisticTimeBoundedKolmogorovComplexity
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Data.BitEncoding

/-!
# The universal time-bounded sampler

Fix a machine `U` that runs a program `p` on an auxiliary string `y` with a read-only random string
`w`. The universal time-bounded sampler draws a length `k < 2 ^ m`, where `m` is the number of
binary digits of `n`, a program `p` of `k` bits and a random string `w` of `t` bits, all uniformly,
runs `U` for `t` steps, and outputs the first `n` bits that are printed, or the fixed word `0^n`.
A machine draws all of this from fair random bits in time polynomial in `n` and `t`. The sampler
outputs a string `x` of length `n` with probability at least `2 ^ (-pK^t(x | y))` up to a factor
`O(n)` whenever `pK^t(x | y) ≤ n`.
Conversely, it dominates every distribution that a machine samples from `1^n` and `y` in time
polynomial in `n` and `t`, up to a factor that is polynomial in `n` and a polynomial change of the
time bound of the sampler.

## Main definitions

* `Cslib.Kolmogorov.universalSampler`: the output distribution of the sampler, for a timed
  execution interface `U`, as in `probabilisticTimeBoundedKolmogorovComplexity`.
* `Cslib.Kolmogorov.programRun`: the interface of a random-tape machine.
* `Cslib.Kolmogorov.IsTimeEfficientlyUniversal`: interfaces that simulate every random-tape machine
  with a constant increase of the program length and a polynomial loss of time.
* `Cslib.Kolmogorov.printLaw`: the law of what a random-tape machine prints within a time bound.

## Main results

* `Cslib.Kolmogorov.universalSampler_bounds`: sampling in polynomial time with fair random bits,
  and the two bounds, for a time-efficiently universal random-tape machine.
* `Cslib.Kolmogorov.printLaw_sampler`: for every random-tape machine, a random-tape machine whose
  output law over fair random bits is the sampler's.
* `Cslib.Kolmogorov.le_universalSampler_apply`: the lower bound by `pK^t`, for every interface.
* `Cslib.Kolmogorov.exists_printLaw_le_universalSampler`: the bound for samplable distributions, for
  every time-efficiently universal interface.
* `Cslib.Kolmogorov.exists_pK_le_length_add`: for such an interface `pK^t(x | y) ≤ |x| + O(1)` once
  `t` is at least a polynomial in `|x|`.

## Conventions

A program `p` and an auxiliary string `y` are given to a random-tape machine as the input
`1^|p| 0 p y`, and the random string `w` stands on the random tape, with zeros on all other cells.
When `U` does not halt within `t` steps, or prints fewer than `n` bits, the sampler outputs the
fixed word `0^n`.
-/

@[expose] public section

namespace Cslib.Kolmogorov

open Cslib.Turing (RandomTapeTM)
open Cslib.Turing.RandomTapeTM (firstBits clockedInput)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open Cslib.ProbabilisticTimeBoundedKolmogorovComplexityWanted
open scoped ENNReal

variable {k s : ℕ}

/-! ### Definitions -/

/-- **Running a program on a random-tape machine.** For a random-tape machine $U$, a program $p$, an
auxiliary string $y$ and a random string $w$, all binary words, and a natural number $t$: what $U$
prints within $t$ steps on the input $1^{|p|} 0 p y$, with $w$ on the cells $0, \dots, |w| - 1$ of
its random tape and zeros on the other cells. The value is undefined if $U$ has not halted after
$t$ steps.

Source: derived here. -/
noncomputable def programRun (U : RandomTapeTM k s) (p y w : List Bool) (t : ℕ) :
    Option (List Bool) :=
  U.printWithin (pairDescribe p y) w t

/-- **Time-efficient universality.** Let $U$ be a timed execution interface: for a program $p$, an
auxiliary string $y$, a random string $w$ and a natural number $t$, the value $U(p, y, w, t)$ is a
binary word, read as the word printed within $t$ steps, or undefined. It is *time-efficiently
universal* when for every random-tape machine $M$, with any numbers of work tapes and states, there
are a natural number $d$ and a polynomial $q$ with natural coefficients such that every program $p$
has a program $p'$ with $|p'| \le |p| + d$ and the following property: for all binary words $y$, $w$
and $z$ and all natural numbers $t$ and $T \ge q(|p| + t)$, if $M$ prints $z$ within $t$ steps on
the program $p$, the auxiliary string $y$ and the random string $w$, then $U(p', y, w, T) = z$.

Nothing is asked of $U$ where $M$ does not halt, and $U$ need not be computable.

Source: derived here, for the machine that the repository page *Probabilistic time-bounded
Kolmogorov complexity pK^t and its conditional form* calls a time-efficient universal machine. -/
def IsTimeEfficientlyUniversal
    (U : List Bool → List Bool → List Bool → ℕ → Option (List Bool)) : Prop :=
  ∀ (k s : ℕ) (M : RandomTapeTM k s), ∃ (d : ℕ) (q : Polynomial ℕ), ∀ p : List Bool,
    ∃ p' : List Bool, p'.length ≤ p.length + d ∧
      ∀ (y w z : List Bool) (t T : ℕ), q.eval (p.length + t) ≤ T →
        programRun M p y w t = some z → U p' y w T = some z

/-- **The universal time-bounded sampler.** Let $U$ be a timed execution interface: for a program
$p$, an auxiliary string $y$, a random string $w$ and a natural number $t$, the value
$U(p, y, w, t)$ is a binary word, read as the word printed within $t$ steps, or undefined. For
natural numbers $n$ and $t$ and a binary word $y$, let $m$ be the number of binary digits of $n$
($m = 0$ for $n = 0$), so that $n < 2^m \le 2n + 1$. The sampler draws $k$ uniformly from
$\{0, 1, \dots, 2^m - 1\}$, then a uniformly random program $p \in \{0,1\}^k$ and, independently, a
uniformly random $w \in \{0,1\}^t$. If $U(p, y, w, t) = z$ with $|z| \ge n$, it outputs the first
$n$ letters of $z$; otherwise, when $z$ is shorter or $U(p, y, w, t)$ is undefined, it outputs the
fixed word $0^n$. The value of the definition is the distribution of the output on binary words. No
property of $U$ is assumed.

Drawing $k$ uniformly from $\{0, 1, \dots, 2^m - 1\}$ is drawing its $m$ binary digits as fair
random bits, so the sampler uses only fair random bits: `printLaw_sampler` gives a random-tape
machine whose output on $1^n 0 1^t 0 y$ has this distribution.

Source: S. Hirahara, R. Ilango, Z. Lu, M. Nanashima and I. C. Oliveira, *A Duality Between One-Way
Functions and Average-Case Symmetry of Information*, STOC 2023, ECCC TR23-035 (not read;
unverified), which draws $k$ from $\{0, 1, \dots, c n\}$ for a constant $c$ (not read; unverified);
the range $\{0, 1, \dots, 2^m - 1\}$ is chosen here. -/
noncomputable def universalSampler
    (U : List Bool → List Bool → List Bool → ℕ → Option (List Bool)) (n t : ℕ)
    (y : List Bool) : PMF (List Bool) :=
  (uniformOfFintype (Fin (2 ^ Nat.size n))).bind fun k ↦
    (uniformOfFintype (Fin k → Bool)).bind fun p ↦
      (uniformOfFintype (Fin t → Bool)).map fun w ↦
        firstBits n (U (List.ofFn p) y (List.ofFn w) t)

/-- **The law of what a machine prints.** For a random-tape machine $M$, an input $x$ and a natural
number $t$, the distribution of what $M$ prints within $t$ steps on $x$ when its random tape holds
$t$ independent fair bits on the cells $0, \dots, t - 1$ and zeros on the other cells. The
distribution is on the binary words together with one further value, taken when $M$ has not halted
after $t$ steps.

Source: derived here. -/
noncomputable def printLaw (M : RandomTapeTM k s) (x : List Bool) (t : ℕ) :
    PMF (Option (List Bool)) :=
  (uniformOfFintype (Fin t → Bool)).map fun w ↦ M.printWithin x (List.ofFn w) t

/-! ### Bounds for every interface -/

section Bounds

variable {U : List Bool → List Bool → List Bool → ℕ → Option (List Bool)}

/-- **Length of the output.** For every timed execution interface $U$, all natural numbers $n$ and
$t$ and every binary word $y$, each word that the universal time-bounded sampler outputs with
positive probability has length $n$.

Source: derived here. -/
theorem length_eq_of_mem_support_universalSampler {n t : ℕ} {x y : List Bool}
    (h : x ∈ (universalSampler U n t y).support) : x.length = n := by
  simp only [universalSampler, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨-, -, -, -, -, -, rfl⟩ := h
  exact RandomTapeTM.length_firstBits _ _

/-- A finite uniform law evaluates an event by counting. -/
private theorem map_uniform_apply {α β : Type*} [Fintype α] [Nonempty α] (f : α → β) (b : β) :
    ((uniformOfFintype α).map f) b =
      (Nat.card {a // f a = b} : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [uniformOfFintype_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 3
  ext a
  simp [eq_comm]

/-- The random strings on which a program of length at most `k` prints `x`. -/
private theorem card_le_sum (n t k N : ℕ) (hk : k < N) (x y : List Bool) (hx : x.length = n) :
    Nat.card {w : Fin t → Bool // ∃ p : List Bool, p.length ≤ k ∧
        U p y (List.ofFn w) t = some x} ≤
      ∑ j : Fin N, if j.val ≤ k then ∑ p : Fin j → Bool,
        Nat.card {w : Fin t → Bool // firstBits n (U (List.ofFn p) y (List.ofFn w) t) = x}
      else 0 := by
  classical
  have hsum : (∑ j : Fin N, if j.val ≤ k then ∑ p : Fin j → Bool,
        Nat.card {w : Fin t → Bool // firstBits n (U (List.ofFn p) y (List.ofFn w) t) = x}
      else 0) = Nat.card (Σ (j : {j : Fin N // j.val ≤ k}) (p : Fin j.1 → Bool),
        {w : Fin t → Bool // firstBits n (U (List.ofFn p) y (List.ofFn w) t) = x}) := by
    rw [Nat.card_sigma, ← Finset.sum_filter, Finset.sum_subtype (p := fun j : Fin N ↦ j.val ≤ k)
      _ (by simp)]
    exact Finset.sum_congr rfl fun j _ ↦ (Nat.card_sigma).symm
  rw [hsum]
  refine Nat.card_le_card_of_injective (fun w ↦
    ⟨⟨⟨w.2.choose.length, w.2.choose_spec.1.trans_lt hk⟩, w.2.choose_spec.1⟩, w.2.choose.get,
      ⟨w.1, ?_⟩⟩) ?_
  · rw [List.ofFn_get, w.2.choose_spec.2, ← hx]
    exact RandomTapeTM.firstBits_length_self x
  · intro w w' h
    exact Subtype.ext (congrArg (fun v ↦ v.2.2.1) h)

/-- **Random strings with a short program.** Let $U$ be a timed execution interface, $n$, $t$ and
$k < 2^m$ natural numbers, where $m$ is the number of binary digits of $n$, $y$ a binary word and
$x$ a binary word of length $n$. Let $\delta$ be the proportion of the $2^t$ random strings $w$ of
length $t$ for which some program $p$ of length at most $k$, which may depend on $w$, has
$U(p, y, w, t) = x$. Then the universal time-bounded sampler outputs $x$ with a probability $P$ that
satisfies $\delta \le 2^m 2^k P$.

Source: derived here. -/
theorem publicRandomSuccessCount_div_le {n t k : ℕ} (hk : k < 2 ^ Nat.size n) {x y : List Bool}
    (hx : x.length = n) :
    (publicRandomSuccessCount U t k x y : ℝ≥0∞) / 2 ^ t ≤
      2 ^ Nat.size n * 2 ^ k * universalSampler U n t y x := by
  have h1 : universalSampler U n t y x = ((2 ^ Nat.size n : ℕ) : ℝ≥0∞)⁻¹ *
      ∑ j : Fin (2 ^ Nat.size n), ∑ p : Fin j → Bool, ((2 : ℝ≥0∞) ^ j.val)⁻¹ *
        ((Nat.card {w : Fin t → Bool // firstBits n (U (List.ofFn p) y (List.ofFn w) t) = x} :
          ℝ≥0∞) * ((2 : ℝ≥0∞) ^ t)⁻¹) := by
    rw [universalSampler, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PMF.bind_apply, tsum_fintype, uniformOfFintype_apply, Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_uniform_apply, uniformOfFintype_apply]
    simp
  have hN : ((2 ^ Nat.size n : ℕ) : ℝ≥0∞) = 2 ^ Nat.size n := by push_cast; rfl
  have hN0 : ((2 ^ Nat.size n : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hNt : ((2 ^ Nat.size n : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← hN, h1, mul_right_comm, ← mul_assoc, ENNReal.mul_inv_cancel hN0 hNt, one_mul,
    Finset.sum_mul, div_eq_mul_inv]
  have hcard := card_le_sum (U := U) n t k (2 ^ Nat.size n) hk x y hx
  refine (mul_le_mul_left (Nat.cast_le.2 hcard) _).trans ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hj
  · rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have h2 : 1 ≤ ((2 : ℝ≥0∞) ^ j.val)⁻¹ * 2 ^ k := by
      rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
      exact pow_le_pow_right₀ (by norm_num) hj
    calc _ = 1 * _ := (one_mul _).symm
      _ ≤ _ := mul_le_mul_left h2 _
      _ = _ := by ring
  · simp

private theorem two_pow_size_le_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.size n ≤ 2 * n := by
  obtain ⟨m, hm⟩ : ∃ m, Nat.size n = m + 1 :=
    Nat.exists_eq_add_one_of_ne_zero (Nat.size_pos.2 hn).ne'
  have := Nat.lt_size.1 (show m < Nat.size n by omega)
  rw [hm, pow_succ]
  omega

/-- **Two thirds of the random strings.** Let $U$ be a timed execution interface, $t$ and $k$
natural numbers and $x$ and $y$ binary words. If $\mathrm{pK}^t(x \mid y) \le k$, relative to $U$,
then for at least two thirds of the $2^t$ random strings $w$ of length $t$ some program $p$ of
length at most $k$ has $U(p, y, w, t) = x$.

Source: derived here. -/
theorem two_thirds_le_publicRandomSuccessCount {t k : ℕ} {x y : List Bool}
    (h : (probabilisticTimeBoundedKolmogorovComplexity U).1.1 t x y ≤ k) :
    2 * 2 ^ t ≤ 3 * publicRandomSuccessCount U t k x y := by
  rw [(probabilisticTimeBoundedKolmogorovComplexity U).2.1] at h
  have hne : {m : ℕ∞ | ∃ j : ℕ, m = (j : ℕ∞) ∧
      3 * publicRandomSuccessCount U t j x y ≥ 2 * 2 ^ t}.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty.1 h0, sInf_empty] at h
    simp at h
  obtain ⟨j, hj, hcount⟩ := csInf_mem hne
  rw [hj] at h
  have hjk : j ≤ k := by exact_mod_cast h
  refine hcount.trans (Nat.mul_le_mul_left 3 ?_)
  exact Nat.card_le_card_of_injective
    (fun w ↦ ⟨w.1, w.2.imp fun _ hp ↦ ⟨hp.1.trans hjk, hp.2⟩⟩)
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- **Lower bound for the sampler by $\mathrm{pK}^t$.** Let $U$ be any timed execution interface,
$n \ge 1$, $t$ and $k$ natural numbers, $y$ a binary word and $x$ a binary word of length $n$. If
$\mathrm{pK}^t(x \mid y) \le k$ and $\mathrm{pK}^t(x \mid y) \le n$, relative to $U$, then the
universal time-bounded sampler outputs $x$ with probability at least
$$\frac{1}{3 n \, 2^k} .$$

The second bound on $\mathrm{pK}^t(x \mid y)$ says that the sampler draws programs that are long
enough; it follows from the first one when $k \le n$. It cannot be dropped, even for a
time-efficiently universal interface.

Source: S. Hirahara, R. Ilango, Z. Lu, M. Nanashima and I. C. Oliveira, *A Duality Between One-Way
Functions and Average-Case Symmetry of Information*, STOC 2023, ECCC TR23-035 (not read;
unverified). The constant $3$ is derived here. -/
theorem le_universalSampler_apply {n t k : ℕ} (hn : 1 ≤ n) {x y : List Bool}
    (hx : x.length = n)
    (hcn : (probabilisticTimeBoundedKolmogorovComplexity U).1.1 t x y ≤ (n : ℕ))
    (hk : (probabilisticTimeBoundedKolmogorovComplexity U).1.1 t x y ≤ k) :
    1 / (3 * n * 2 ^ k) ≤ universalSampler U n t y x := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hk)
  rw [← hm] at hk hcn
  have hmk : m ≤ k := by exact_mod_cast hk
  have hmc : m ≤ n := by exact_mod_cast hcn
  have h1 : (2 : ℝ≥0∞) * 2 ^ t ≤ 3 * publicRandomSuccessCount U t m x y := by
    exact_mod_cast two_thirds_le_publicRandomSuccessCount hm.ge
  have h2 := publicRandomSuccessCount_div_le (U := U) (t := t) (y := y)
    (hmc.trans_lt (Nat.lt_size_self n)) hx
  rw [ENNReal.div_le_iff (by simp) (by simp)] at h2
  set P := universalSampler U n t y x
  have h3 : (2 ^ Nat.size n : ℝ≥0∞) * 2 ^ m ≤ 2 * n * 2 ^ k := by
    gcongr
    · exact_mod_cast two_pow_size_le_two_mul hn
    · norm_num
  refine ENNReal.div_le_of_le_mul ?_
  have h4 : (2 * 2 ^ t : ℝ≥0∞) * 1 ≤ 2 * 2 ^ t * (P * (3 * n * 2 ^ k)) := by
    calc (2 * 2 ^ t : ℝ≥0∞) * 1 ≤ 3 * (2 ^ Nat.size n * 2 ^ m * P * 2 ^ t) := by
          rw [mul_one]
          exact h1.trans (mul_le_mul_right h2 _)
      _ ≤ 3 * (2 * n * 2 ^ k * P * 2 ^ t) := by gcongr
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by finiteness)).1 h4

/-- With more random bits than steps, the additional bits do not change the law. -/
private theorem printLaw_apply (M : RandomTapeTM k s) (x z : List Bool) {t T : ℕ} (h : t ≤ T) :
    printLaw M x t (some z) =
      (Nat.card {w : Fin T → Bool // M.printWithin x (List.ofFn w) t = some z} : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ T)⁻¹ := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  have hcard : Nat.card {w : Fin (t + e) → Bool // M.printWithin x (List.ofFn w) t = some z} =
      Nat.card {w : Fin t → Bool // M.printWithin x (List.ofFn w) t = some z} * 2 ^ e := by
    have hE : {v : (Fin t → Bool) × (Fin e → Bool) //
        M.printWithin x (List.ofFn v.1) t = some z} ≃
        {w : Fin t → Bool // M.printWithin x (List.ofFn w) t = some z} × (Fin e → Bool) :=
      { toFun v := (⟨v.1.1, v.2⟩, v.1.2)
        invFun v := ⟨(v.1.1, v.2), v.1.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    have hE' : {v : (Fin t → Bool) × (Fin e → Bool) //
        M.printWithin x (List.ofFn v.1) t = some z} ≃
        {w : Fin (t + e) → Bool // M.printWithin x (List.ofFn w) t = some z} :=
      (Fin.appendEquiv t e).subtypeEquiv fun v ↦ by
        rw [show List.ofFn (Fin.appendEquiv t e v) = List.ofFn v.1 ++ List.ofFn v.2 from
          List.ofFn_fin_append _ _, M.printWithin_append _ _ _ (by simp)]
    rw [Nat.card_congr (hE'.symm.trans hE), Nat.card_prod]
    simp
  rw [printLaw, map_uniform_apply, hcard]
  simp only [Fintype.card_pi_const, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_add, ENNReal.mul_inv (by simp) (by simp), mul_assoc]
  congr 1
  rw [mul_comm ((2 : ℝ≥0∞) ^ e), mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

/-! ### Bounds for universal interfaces -/

/-- **Universal interfaces print every string from a program of about its length.** Let $U$ be a
time-efficiently universal interface. Then there are a natural number $d$ and a polynomial $q$ with
natural coefficients such that $\mathrm{pK}^t(x \mid y) \le |x| + d$, relative to $U$, for all
binary words $x$ and $y$ and every natural number $t \ge q(|x|)$.

Source: derived here. -/
theorem exists_pK_le_length_add (hU : IsTimeEfficientlyUniversal U) :
    ∃ (d : ℕ) (q : Polynomial ℕ), ∀ (t : ℕ) (x y : List Bool), q.eval x.length ≤ t →
      (probabilisticTimeBoundedKolmogorovComplexity U).1.1 t x y ≤ (x.length + d : ℕ) := by
  obtain ⟨M, hM⟩ := RandomTapeTM.exists_printBlock
  obtain ⟨d, q, h⟩ := hU 1 2 M
  refine ⟨d, q.comp (3 * Polynomial.X + 2), fun t x y ht ↦ ?_⟩
  obtain ⟨p', hp', hsim⟩ := h x
  have hall : ∀ w : Fin t → Bool, ∃ p : List Bool, p.length ≤ x.length + d ∧
      U p y (List.ofFn w) t = some x := fun w ↦
    ⟨p', hp', hsim y _ x (2 * x.length + 2) t (le_trans (le_of_eq (by
      simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      congr 1
      ring)) ht) (hM x y _ _ le_rfl)⟩
  rw [(probabilisticTimeBoundedKolmogorovComplexity U).2.1]
  refine sInf_le ⟨_, rfl, ?_⟩
  rw [publicRandomSuccessCount, Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi_const, Fintype.card_bool]
  omega

/-- **The sampler dominates every machine with a short program.** Let $U$ be a time-efficiently
universal interface and $M$ a random-tape machine. Then there are a natural number $d$ and a
polynomial $q$ with natural coefficients such that the following holds for all natural numbers $n$,
$t$ and $T$, all binary words $y$ and $p$ and every binary word $x$ of length $n$ with
$|p| + d < 2^m$, where $m$ is the number of binary digits of $n$, and $T \ge q(|p| + t)$. If $M$
prints $x$ within $t$ steps on the input $1^{|p|} 0 p y$ with probability $\delta$ over $t$ fair
random bits, then the universal time-bounded sampler with the time bound $T$ outputs $x$ with a
probability $P$ that satisfies $\delta \le 2^m 2^{|p| + d} P$.

Source: derived here. -/
theorem exists_printLaw_le_mul_universalSampler (hU : IsTimeEfficientlyUniversal U)
    (M : RandomTapeTM k s) :
    ∃ (d : ℕ) (q : Polynomial ℕ), ∀ (n t T : ℕ) (x y p : List Bool), x.length = n →
      p.length + d < 2 ^ Nat.size n → q.eval (p.length + t) ≤ T →
        printLaw M (pairDescribe p y) t (some x) ≤
          2 ^ Nat.size n * 2 ^ (p.length + d) * universalSampler U n T y x := by
  obtain ⟨d, q, h⟩ := hU k s M
  refine ⟨d, q + Polynomial.X, fun n t T x y p hx hp hT ↦ ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X] at hT
  obtain ⟨p', hp', hsim⟩ := h p
  rw [printLaw_apply M _ _ (show t ≤ T by omega), ← div_eq_mul_inv]
  refine le_trans ?_ (publicRandomSuccessCount_div_le (U := U) (t := T) (y := y) hp hx)
  gcongr
  exact Nat.card_le_card_of_injective
    (fun w ↦ ⟨w.1, p', hp', hsim y _ x t T (by omega) w.2⟩)
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private theorem cube_le_two_pow {n : ℕ} (hn : 10 ≤ n) : n ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [sq_nonneg (n - 3 : ℤ), Nat.mul_le_mul hn hn]

/-- **The sampler dominates every samplable distribution.** Let $U$ be a time-efficiently universal
interface, $S$ a random-tape machine and $P$ a polynomial with natural coefficients. Then there are
a natural number $n_0$ and a polynomial $q$ with natural coefficients such that the following holds
for all natural numbers $n \ge n_0$ and $t$, every binary word $y$, every binary word $x$ of length
$n$ and every natural number $T \ge q(n + t)$. If $S$ prints $x$ within $P(n + t)$ steps on the
input $1^n 0 y$ with probability $\delta$ over $P(n + t)$ fair random bits, then the universal
time-bounded sampler with the time bound $T$ outputs $x$ with a probability $p$ that satisfies
$\delta \le n^4 p$.

The machine $S$ is given $n$ in unary and $y$, but not $t$, so for each $n$ and $y$ it samples one
distribution, and the time bound $P(n + t)$ only limits its run.

Source: S. Hirahara, R. Ilango, Z. Lu, M. Nanashima and I. C. Oliveira, *A Duality Between One-Way
Functions and Average-Case Symmetry of Information*, STOC 2023, ECCC TR23-035 (not read;
unverified). The exponent $4$ is derived here. -/
theorem exists_printLaw_le_universalSampler (hU : IsTimeEfficientlyUniversal U)
    (S : RandomTapeTM k s) (P : Polynomial ℕ) :
    ∃ (n₀ : ℕ) (q : Polynomial ℕ), ∀ n ≥ n₀, ∀ (t T : ℕ) (x y : List Bool), x.length = n →
      q.eval (n + t) ≤ T →
        printLaw S (List.replicate n true ++ false :: y) (P.eval (n + t)) (some x) ≤
          n ^ 4 * universalSampler U n T y x := by
  obtain ⟨N, hN⟩ := S.exists_expanded
  obtain ⟨d, q, hq⟩ := exists_printLaw_le_mul_universalSampler hU N
  refine ⟨2 * 2 ^ (d + 3) + 2, q.comp (2 * Polynomial.X + 1 +
    4 * (Polynomial.X + P + 1) ^ 2), fun n hn t T x y hx hT ↦ ?_⟩
  obtain ⟨b, hb, hsim⟩ := hN n
  set τ := P.eval (n + t) with hτ
  -- the sampler `N` that reads the digits of `n`
  have hτ' : τ ≤ 4 * (n + τ + 1) ^ 2 := by nlinarith [Nat.zero_le (n + τ)]
  have h1 : printLaw S (List.replicate n true ++ false :: y) τ (some x) ≤
      printLaw N (pairDescribe b y) (4 * (n + τ + 1) ^ 2) (some x) := by
    rw [printLaw_apply S _ _ hτ', printLaw_apply N _ _ le_rfl]
    gcongr
    exact Nat.card_le_card_of_injective (fun w ↦ ⟨w.1, hsim y _ x τ _ le_rfl w.2⟩)
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  -- the size of the description of `n`
  have hn0 : 0 < n := by omega
  obtain ⟨m, hm⟩ : ∃ m, Nat.size n = m + 1 :=
    Nat.exists_eq_add_one_of_ne_zero (Nat.size_pos.2 hn0).ne'
  have hmn : 2 ^ m ≤ n := Nat.lt_size.1 (by omega)
  have hlarge : 2 * 2 ^ (d + 3) ≤ n := by omega
  have hd8 : 8 ≤ 2 ^ (d + 3) := by
    rw [pow_add]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)
  have hn16 : 16 ≤ n := by nlinarith
  have hpow : 2 ^ (b.length + d) ≤ 2 ^ (d + 3) * n ^ 2 := by
    rw [hb, hm, show 2 * (m + 1) + 1 + d = d + 3 + (m + m) by ring, pow_add, pow_add 2 m m, sq]
    gcongr
  have hbd : b.length + d < 2 ^ Nat.size n := by
    refine lt_of_le_of_lt ?_ (Nat.lt_size_self n)
    have h2 : 2 ^ (d + 3) * n ^ 2 ≤ 2 ^ n := by
      refine le_trans ?_ (cube_le_two_pow (by omega))
      rw [pow_succ' n 2]
      gcongr
      nlinarith
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 (hpow.trans h2)
  have hqT : q.eval (b.length + 4 * (n + τ + 1) ^ 2) ≤ T := by
    refine le_trans ?_ hT
    rw [Polynomial.eval_comp]
    refine q.eval_mono ?_
    have hsize : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat, ← hτ]
    have : 4 * (n + τ + 1) ^ 2 ≤ 4 * (n + t + τ + 1) ^ 2 := by gcongr; omega
    omega
  refine h1.trans ((hq n _ T x y b hx hbd hqT).trans ?_)
  gcongr
  have h4 : 2 ^ Nat.size n * 2 ^ (b.length + d) ≤ n ^ 4 := by
    calc 2 ^ Nat.size n * 2 ^ (b.length + d) ≤ (2 * n) * (2 ^ (d + 3) * n ^ 2) := by
          gcongr
          exact two_pow_size_le_two_mul (by omega)
      _ = 2 * 2 ^ (d + 3) * n ^ 3 := by ring
      _ ≤ n * n ^ 3 := by gcongr
      _ = n ^ 4 := by ring
  exact_mod_cast h4

end Bounds

/-! ### A universal interface -/

private theorem countable_machines : Countable (Σ (k s : ℕ), RandomTapeTM k s) := by
  have hA : ∀ k s : ℕ, Finite (Turing.Action k Bool (Fin s)) := fun k s ↦
    Finite.of_injective (fun a ↦ (a.inputTape, a.workTapes, a.output, a.state)) fun a b h ↦ by
      cases a
      cases b
      simpa using h
  have hM : ∀ k s : ℕ, Finite (RandomTapeTM k s) := fun k s ↦
    haveI := hA (k + 1) s
    Finite.of_injective (fun M ↦ (M.start, M.transition)) fun M N h ↦ by
      cases M
      cases N
      simpa using h
  infer_instance

/-- **Time-efficiently universal interfaces exist.** There is a timed execution interface that is
time-efficiently universal. The interface in the proof runs, for the given number of steps, the
random-tape machine whose number in an enumeration of all random-tape machines stands in unary at
the start of the program. The statement is about an interface, not about one machine that carries
out the simulation.

Source: derived here. -/
theorem exists_isTimeEfficientlyUniversal :
    ∃ U : List Bool → List Bool → List Bool → ℕ → Option (List Bool),
      IsTimeEfficientlyUniversal U := by
  have := countable_machines
  have : Nonempty (Σ (k s : ℕ), RandomTapeTM k s) :=
    ⟨1, 2, RandomTapeTM.exists_printBlock.choose⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Σ (k s : ℕ), RandomTapeTM k s)
  refine ⟨fun p y w t ↦ programRun (f (p.takeWhile id).length).2.2 (p.dropWhile id).tail y w t,
    fun k s M ↦ ?_⟩
  obtain ⟨e, he⟩ := hf ⟨k, s, M⟩
  refine ⟨e + 1, Polynomial.X, fun p ↦ ⟨List.replicate e true ++ false :: p, ?_,
    fun y w z t T hT hz ↦ ?_⟩⟩
  · simp only [List.length_append, List.length_replicate, List.length_cons]
    omega
  · have h1 : f ((List.replicate e true ++ false :: p).takeWhile id).length = ⟨k, s, M⟩ := by
      simpa using he
    have h2 : ((List.replicate e true ++ false :: p).dropWhile id).tail = p := by simp
    rw [Polynomial.eval_X] at hT
    beta_reduce
    rw [h1, h2]
    exact RandomTapeTM.printWithin_mono (by omega) hz

/-! ### Sampling with fair random bits -/

/-- The value of the sampler at `x`, as a sum over the drawn length. -/
private theorem universalSampler_apply {U : List Bool → List Bool → List Bool → ℕ →
    Option (List Bool)} {n t : ℕ} {x y : List Bool} :
    universalSampler U n t y x = ∑ j : Fin (2 ^ Nat.size n), ((2 : ℝ≥0∞) ^ Nat.size n)⁻¹ *
      ((2 : ℝ≥0∞) ^ j.val)⁻¹ * ((2 : ℝ≥0∞) ^ t)⁻¹ *
        (∑ p : Fin j → Bool,
          Nat.card {w : Fin t → Bool // firstBits n (U (List.ofFn p) y (List.ofFn w) t) = x} :
          ℕ) := by
  rw [universalSampler, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PMF.bind_apply, tsum_fintype, uniformOfFintype_apply, Fintype.card_fin, Nat.cast_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_uniform_apply, uniformOfFintype_apply]
  simp only [Fintype.card_pi_const, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- The binary words of length `m` and the numbers below `2 ^ m`. -/
private noncomputable def bitsEquiv (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) := by
  refine Equiv.ofBijective (fun r ↦ ⟨Nat.ofBitsBE (List.ofFn r), by
    simpa using Nat.ofBitsBE_lt (List.ofFn r)⟩) ?_
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun j ↦ ?_, by simp⟩
  obtain ⟨l, hl, hlv⟩ : ∃ l : List Bool, l.length = m ∧ Nat.ofBitsBE l = j :=
    ⟨Nat.toBitsBE m j, Nat.length_toBitsBE m j, Nat.ofBitsBE_toBitsBE_of_lt j.isLt⟩
  refine ⟨fun i ↦ l[i.val]'(by omega), Fin.ext ?_⟩
  simp only
  rw [show (List.ofFn fun i : Fin m ↦ l[i.val]'(by omega)) = l from
    List.ext_getElem (by simp [hl]) fun i _ _ ↦ by simp, hlv]

/-- Counting the random words of the sampler. -/
private theorem card_sampler {t m L : ℕ} (G : ℕ → List Bool → List Bool → Prop)
    (hmL : 2 ^ m ≤ L) :
    Nat.card {v : (Fin t → Bool) × (Fin m → Bool) × (Fin L → Bool) //
        G (Nat.ofBitsBE (List.ofFn v.2.1)) (List.ofFn v.1)
          ((List.ofFn v.2.2).take (Nat.ofBitsBE (List.ofFn v.2.1)))} =
      ∑ j : Fin (2 ^ m), (∑ p : Fin j → Bool,
        Nat.card {w : Fin t → Bool // G j (List.ofFn w) (List.ofFn p)}) * 2 ^ (L - j) := by
  classical
  have e1 : {v : (Fin t → Bool) × (Fin m → Bool) × (Fin L → Bool) //
        G (Nat.ofBitsBE (List.ofFn v.2.1)) (List.ofFn v.1)
          ((List.ofFn v.2.2).take (Nat.ofBitsBE (List.ofFn v.2.1)))} ≃
      Σ r : Fin m → Bool, {v : (Fin t → Bool) × (Fin L → Bool) //
        G (Nat.ofBitsBE (List.ofFn r)) (List.ofFn v.1)
          ((List.ofFn v.2).take (Nat.ofBitsBE (List.ofFn r)))} :=
    { toFun v := ⟨v.1.2.1, ⟨(v.1.1, v.1.2.2), v.2⟩⟩
      invFun v := ⟨(v.2.1.1, v.1, v.2.1.2), v.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e1, Nat.card_sigma]
  refine Fintype.sum_equiv (bitsEquiv m) _ _ fun r ↦ ?_
  simp only [bitsEquiv, Equiv.ofBijective_apply]
  set j := Nat.ofBitsBE (List.ofFn r)
  have hj : j < 2 ^ m := by simpa [j] using Nat.ofBitsBE_lt (List.ofFn r)
  have hjL : j + (L - j) = L := by omega
  have e2 : {v : (Fin t → Bool) × (Fin L → Bool) //
        G j (List.ofFn v.1) ((List.ofFn v.2).take j)} ≃
      (Σ p : Fin j → Bool, {w : Fin t → Bool // G j (List.ofFn w) (List.ofFn p)}) ×
        (Fin (L - j) → Bool) :=
    { toFun v := ⟨⟨fun i ↦ v.1.2 (Fin.castLE (by omega) i), ⟨v.1.1, by
          have h := v.2
          rwa [show (List.ofFn v.1.2).take j = List.ofFn fun i : Fin j ↦
            v.1.2 (Fin.castLE (by omega) i) from List.ext_getElem (by simp; omega)
              fun i _ _ ↦ by simp] at h⟩⟩,
          fun i ↦ v.1.2 (Fin.cast hjL (Fin.natAdd j i))⟩
      invFun v := ⟨(v.1.2.1, fun i ↦ Fin.append v.1.1 v.2 (Fin.cast hjL.symm i)), by
          have h := v.1.2.2
          rwa [show (List.ofFn fun i ↦ Fin.append v.1.1 v.2 (Fin.cast hjL.symm i)).take j =
            List.ofFn v.1.1 from List.ext_getElem (by simp; omega) fun i hi _ ↦ by
              simp only [List.getElem_take, List.getElem_ofFn]
              have hi' : i < j := by
                rw [List.length_take, List.length_ofFn] at hi
                omega
              rw [show Fin.cast hjL.symm ⟨i, by omega⟩ = Fin.castAdd (L - j) ⟨i, hi'⟩ from
                Fin.ext rfl, Fin.append_left]]⟩
      left_inv v := by
        refine Subtype.ext (Prod.ext rfl (funext fun i ↦ ?_))
        simp only
        by_cases hi : i.val < j
        · rw [show Fin.cast hjL.symm i = Fin.castAdd (L - j) ⟨i, hi⟩ from Fin.ext rfl,
            Fin.append_left]
          rfl
        · rw [show Fin.cast hjL.symm i = Fin.natAdd j ⟨i - j, by omega⟩ from
            Fin.ext (by simp; omega), Fin.append_right]
          exact congrArg v.1.2 (Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd]; omega))
      right_inv v := by
        rcases v with ⟨⟨p, w, hw⟩, u⟩
        simp only [Prod.mk.injEq]
        refine ⟨Sigma.subtype_ext (funext fun i ↦ ?_) rfl, funext fun i ↦ ?_⟩
        · change Fin.append p u (Fin.cast hjL.symm (Fin.castLE (by omega) i)) = p i
          rw [show Fin.cast hjL.symm (Fin.castLE (by omega) i) = Fin.castAdd (L - j) i from
            Fin.ext rfl, Fin.append_left]
        · rw [show Fin.cast hjL.symm (Fin.cast hjL (Fin.natAdd j i)) = Fin.natAdd j i from
            Fin.ext rfl, Fin.append_right] }
  rw [Nat.card_congr e2, Nat.card_prod, Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi_const, Fintype.card_bool]
  rfl

private theorem inv_two_pow_mul (a b c d : ℕ) :
    ((2 : ℝ≥0∞) ^ (a + b + c + d))⁻¹ * 2 ^ d = (2 ^ a)⁻¹ * (2 ^ b)⁻¹ * (2 ^ c)⁻¹ := by
  rw [ENNReal.inv_pow, ENNReal.inv_pow, ENNReal.inv_pow, ENNReal.inv_pow, pow_add,
    pow_add, pow_add, mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    one_pow, mul_one]

/-- **The sampler of a machine, with fair random bits.** For every random-tape machine $M$ there is
a random-tape machine $N$ such that for all natural numbers $n$, $t$ and
$T \ge 11 n^2 + 30 n + 10 t + 40$ and every binary word $y$: the law of what $N$ prints within $T$
steps on the input $1^n 0 1^t 0 y$, when its random tape holds $T$ independent fair bits on the
cells $0, \dots, T - 1$ and zeros elsewhere, is the law of the universal time-bounded sampler for
the interface of $M$ with the parameters $n$, $t$ and $y$. In particular $N$ halts within $T$ steps
on every random word, and the time bound is a polynomial in $n$ and $t$ that does not depend on $M$
or $y$.

Source: derived here. -/
theorem printLaw_sampler (M : RandomTapeTM k s) :
    ∃ N : RandomTapeTM (k + 8) (s + 31), ∀ (n t : ℕ) (y : List Bool) (T : ℕ),
      11 * n ^ 2 + 30 * n + 10 * t + 40 ≤ T →
        printLaw N (clockedInput n t y) T = (universalSampler (programRun M) n t y).map some := by
  obtain ⟨N, hN⟩ := RandomTapeTM.exists_sampler M
  refine ⟨N, fun n t y T hT ↦ ?_⟩
  have hm2 : 2 ^ Nat.size n ≤ 2 * n + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have := two_pow_size_le_two_mul hn; omega
  have hmn : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  have hTm : t + Nat.size n + 2 ^ Nat.size n ≤ T := by nlinarith
  set m := Nat.size n with hm
  have hlaw : printLaw N (clockedInput n t y) T = ((uniformOfFintype (Fin T → Bool)).map
      (fun v ↦ firstBits n (M.printWithin (List.replicate (Nat.ofBitsBE
        (((List.ofFn v).drop t).take m)) true ++ false :: (((List.ofFn v).drop (t + m)).take
          (Nat.ofBitsBE (((List.ofFn v).drop t).take m)) ++ y))
        ((List.ofFn v).take t) t))).map some := by
    rw [printLaw, PMF.map_comp]
    congr 1
    funext v
    exact hN n t y (List.ofFn v) T hT (by simp; omega)
  rw [hlaw]
  congr 1
  ext x
  rw [map_uniform_apply, universalSampler_apply]
  set L := T - t - m with hL
  have hTL : t + (m + L) = T := by omega
  let E : (Fin t → Bool) × (Fin m → Bool) × (Fin L → Bool) ≃ (Fin T → Bool) :=
    (Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv m L)).trans ((Fin.appendEquiv t (m + L)).trans
      (Equiv.arrowCongr (finCongr hTL) (Equiv.refl Bool)))
  have hE : ∀ v, List.ofFn (E v) = List.ofFn v.1 ++ (List.ofFn v.2.1 ++ List.ofFn v.2.2) := by
    intro v
    simp only [E, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl]
    rw [← List.ofFn_fin_append, ← List.ofFn_fin_append]
    refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
    simp only [List.getElem_ofFn]
    rfl
  let G : ℕ → List Bool → List Bool → Prop := fun j l l' ↦
    firstBits n (M.printWithin (List.replicate j true ++ false :: (l' ++ y)) l t) = x
  have hcount : Nat.card {v : Fin T → Bool // firstBits n (M.printWithin (List.replicate
      (Nat.ofBitsBE (((List.ofFn v).drop t).take m)) true ++ false ::
        (((List.ofFn v).drop (t + m)).take (Nat.ofBitsBE
          (((List.ofFn v).drop t).take m)) ++ y)) ((List.ofFn v).take t) t) = x} =
      Nat.card {v : (Fin t → Bool) × (Fin m → Bool) × (Fin L → Bool) //
        G (Nat.ofBitsBE (List.ofFn v.2.1)) (List.ofFn v.1)
          ((List.ofFn v.2.2).take (Nat.ofBitsBE (List.ofFn v.2.1)))} := by
    refine (Nat.card_congr (E.subtypeEquiv fun v ↦ ?_)).symm
    rw [hE]
    have h1 : (List.ofFn v.1 ++ (List.ofFn v.2.1 ++ List.ofFn v.2.2)).drop t =
        List.ofFn v.2.1 ++ List.ofFn v.2.2 := List.drop_left' (by simp)
    have h2 : (List.ofFn v.2.1 ++ List.ofFn v.2.2).take m = List.ofFn v.2.1 :=
      List.take_left' (by simp)
    have h3 : (List.ofFn v.1 ++ (List.ofFn v.2.1 ++ List.ofFn v.2.2)).drop (t + m) =
        List.ofFn v.2.2 := by
      rw [← List.drop_drop, h1, List.drop_left' (by simp)]
    have h4 : (List.ofFn v.1 ++ (List.ofFn v.2.1 ++ List.ofFn v.2.2)).take t = List.ofFn v.1 :=
      List.take_left' (by simp)
    rw [h1, h2, h3, h4]
  rw [hcount, card_sampler G (by omega : 2 ^ m ≤ L)]
  simp only [Fintype.card_pi_const, Fintype.card_bool]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjL : j.val ≤ L := by have := j.isLt; omega
  have hB : (∑ p : Fin j → Bool, (Nat.card {w : Fin t → Bool //
      G j (List.ofFn w) (List.ofFn p)} : ℝ≥0∞)) = ∑ p : Fin j → Bool, (Nat.card {w : Fin t → Bool //
        firstBits n (programRun M (List.ofFn p) y (List.ofFn w) t) = x} : ℝ≥0∞) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [G, programRun, pairDescribe, List.length_ofFn]
  rw [hB, show T = t + m + j + (L - j) by omega, mul_assoc, mul_comm ((2 : ℝ≥0∞) ^ (L - j)),
    inv_two_pow_mul]
  ring

/-! ### The sampler of a universal machine -/

/-- **The universal time-bounded sampler hits every string with probability about
$2^{-\mathrm{pK}^t(x \mid y)}$.** Let $U$ be a random-tape machine whose interface, which runs a
program $p$ with an auxiliary string $y$ and a random string $w$ on the input $1^{|p|} 0 p y$, is
time-efficiently universal. For natural numbers $n$ and $t$ and a binary word $y$ let $m$ be the
number of binary digits of $n$, and let $\mathrm{USamp}(1^n, 1^t, y)$ be the sampler that draws
$k \in \{0, 1, \dots, 2^m - 1\}$, $p \in \{0,1\}^k$ and $w \in \{0,1\}^t$ uniformly, runs $U$ on
$p$, $y$ and $w$ for $t$ steps, and outputs the first $n$ letters of $z$ if $U$ has halted with an
output $z$ of at least $n$ letters, and the fixed word $0^n$ otherwise.

* *Sampling in polynomial time with fair bits.* There is a random-tape machine $N$ such that, for
  all natural numbers $n$, $t$ and $T \ge 11 n^2 + 30 n + 10 t + 40$ and every binary word $y$, the
  law of what $N$ prints within $T$ steps on the input $1^n 0 1^t 0 y$, with $T$ independent fair
  bits on its random tape, is the law of $\mathrm{USamp}(1^n, 1^t, y)$. So $N$ halts within $T$
  steps on every random word.
* *Lower bound by $\mathrm{pK}^t$.* For all natural numbers $n \ge 1$, $t$ and $k$, every binary
  word $x$ of length $n$ and every binary word $y$ with $\mathrm{pK}^t(x \mid y) \le n$: if
  $\mathrm{pK}^t(x \mid y) \le k$, then
  $$\Pr[\mathrm{USamp}(1^n, 1^t, y) = x] \ge \frac{1}{3 n \, 2^k} .$$
* *Samplable distributions.* For every random-tape machine $S$ and every polynomial $P$ with
  natural coefficients there are a natural number $n_0$ and a polynomial $q$ with natural
  coefficients such that, for all natural numbers $n \ge n_0$, $t$ and $T \ge q(n + t)$, every
  binary word $x$ of length $n$ and every binary word $y$: if $S$ prints $x$ within $P(n + t)$
  steps on the input $1^n 0 y$ with probability $\delta$, over $P(n + t)$ fair random bits, then
  $\delta \le n^4 \Pr[\mathrm{USamp}(1^n, 1^T, y) = x]$.

Here $\mathrm{pK}^t(x \mid y)$ is taken relative to $U$, and is the least $k$ for which at least two
thirds of the strings $w$ of length $t$ have a program of length at most $k$ that makes $U$ print
$x$ within $t$ steps, or $\infty$ when there is no such $k$. The condition
$\mathrm{pK}^t(x \mid y) \le n$ holds in particular when $k \le n$; by `exists_pK_le_length_add`
there is a constant $d$ with $\mathrm{pK}^t(x \mid y) \le n + d$ once $t$ is at least a polynomial
in $n$, and the condition cannot be dropped for every such $U$. The machine $S$ is given $n$ and
$y$, but not $t$. That a random-tape machine with a time-efficiently universal interface exists is
not proved here.

Source: S. Hirahara, R. Ilango, Z. Lu, M. Nanashima and I. C. Oliveira, *A Duality Between One-Way
Functions and Average-Case Symmetry of Information*, STOC 2023, ECCC TR23-035 (not read;
unverified). The range of $k$, the constants, the exponent and the range of $n$ are derived here. -/
theorem universalSampler_bounds (U : RandomTapeTM k s)
    (hU : IsTimeEfficientlyUniversal (programRun U)) :
    (∃ N : RandomTapeTM (k + 8) (s + 31), ∀ (n t : ℕ) (y : List Bool) (T : ℕ),
      11 * n ^ 2 + 30 * n + 10 * t + 40 ≤ T →
        printLaw N (clockedInput n t y) T = (universalSampler (programRun U) n t y).map some) ∧
    (∀ (n t j : ℕ) (x y : List Bool), 1 ≤ n → x.length = n →
      (probabilisticTimeBoundedKolmogorovComplexity (programRun U)).1.1 t x y ≤ (n : ℕ) →
      (probabilisticTimeBoundedKolmogorovComplexity (programRun U)).1.1 t x y ≤ j →
      1 / (3 * n * 2 ^ j) ≤ universalSampler (programRun U) n t y x) ∧
    ∀ (k' s' : ℕ) (S : RandomTapeTM k' s') (P : Polynomial ℕ),
      ∃ (n₀ : ℕ) (q : Polynomial ℕ), ∀ (n t T : ℕ) (x y : List Bool), n₀ ≤ n → x.length = n →
        q.eval (n + t) ≤ T →
        printLaw S (List.replicate n true ++ false :: y) (P.eval (n + t)) (some x) ≤
          n ^ 4 * universalSampler (programRun U) n T y x := by
  refine ⟨printLaw_sampler U, fun n t j x y hn hx hcn hj ↦ le_universalSampler_apply hn hx hcn hj,
    fun k' s' S P ↦ ?_⟩
  obtain ⟨n₀, q, h⟩ := exists_printLaw_le_universalSampler hU S P
  exact ⟨n₀, q, fun n t T x y hn hx hT ↦ h n hn t T x y hx hT⟩

end Cslib.Kolmogorov
