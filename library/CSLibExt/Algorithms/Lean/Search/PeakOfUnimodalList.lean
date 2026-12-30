/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.Sequences.Unimodal
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# The number of evaluations that find the peak of a unimodal list

The success rate of a model as a function of a setting (a temperature, a length, a learning rate)
often rises to one peak and then falls. Each evaluation is expensive. With $N$ possible settings,
how many evaluations are needed to be sure of the best one?

A list $f(0), \dots, f(N-1)$ of real numbers is strictly unimodal with peak $p$ if it is strictly
increasing on $0, \dots, p$ and strictly decreasing on $p, \dots, N - 1$. A strategy evaluates $n$
settings, each chosen from the values seen so far, and then answers a setting. Write $F_k$ for the
Fibonacci numbers, $F_1 = F_2 = 1$.

* `IsPeak`: the list $f$ is strictly unimodal with peak $p$.
* `Strategy`: an adaptive strategy with $n$ evaluations, as a decision tree.
* `result`: the answer of a strategy on a list.
* `enough`: for $N \ge 1$ and $N \le F_{n+2} - 1$, some strategy with $n$ evaluations returns the
  peak of every strictly unimodal list of $N$ values.
* `needed`: for $n \ge 1$ and $N \ge F_{n+2}$, every strategy with $n$ evaluations returns a wrong
  answer on some strictly unimodal list of $N$ values.
* `enough_iff`: for $n \ge 1$ and $N \ge 1$, $n$ evaluations are enough exactly when
  $N \le F_{n+2} - 1$: $1, 2, 4, 7, 12, 20, 33, 54, 88$ settings for $n = 1, \dots, 9$.
* `plateaus`: for $n + 2 \le N$, every strategy with $n$ evaluations fails on some weakly unimodal
  list (nondecreasing, then nonincreasing), even on a list with only one maximum: it returns another
  setting.

**Reading.** Nine evaluations find the best of $88$ settings, and eight do not. Comparing two
neighbours to halve the list uses two evaluations for each halving, at most $14$ for $88$ settings
and at most $2\lceil \log_2 N \rceil$ for $N$ settings (not formalized). The evaluations here are
exact; with noisy evaluations the question becomes a bandit problem. The method relies on
strictness: when plateaus are allowed at least $N - 1$ evaluations are needed for $N \ge 2$
settings, and a list with two peaks can mislead it (not formalized).

Nothing is claimed for noisy evaluations, the continuous version, an estimate of the value at the
peak or average numbers of evaluations.

## References

* J. Kiefer, *Sequential minimax search for a maximum*, Proceedings of the American Mathematical
  Society 4 (1953), 502–506 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Search.PeakOfUnimodalList

open Nat MathlibExt.Combinatorics.Sequences.Unimodal

/-- **Strictly unimodal list with its peak.** For a list $f(0), \dots, f(N-1)$ of real numbers and
an index $p$, the list is strictly unimodal with peak $p$ if $f(i) < f(j)$ whenever $i < j \le p$
and $f(j) < f(i)$ whenever $p \le i < j$. The peak can be an end of the list.

Source: introduced here. -/
def IsPeak {N : ℕ} (f : Fin N → ℝ) (p : Fin N) : Prop :=
  (∀ k l : Fin N, k < l → l ≤ p → f k < f l) ∧ ∀ k l : Fin N, p ≤ k → k < l → f l < f k

/-- **Adaptive strategy with $n$ evaluations.** For $N$ settings $0, \dots, N - 1$, a strategy with
$0$ evaluations is a setting, its answer. A strategy with $n + 1$ evaluations is a setting $x$ to
evaluate together with, for every real value $v$, a strategy with $n$ evaluations to follow when the
value at $x$ is $v$. A strategy may evaluate a setting more than once.

Source: introduced here. -/
inductive Strategy (N : ℕ) : ℕ → Type
  /-- The strategy without evaluation that answers the setting $p$. -/
  | answer (p : Fin N) : Strategy N 0
  /-- The strategy that evaluates the setting $x$ and then follows the strategy given for the
  value at $x$. -/
  | eval {n : ℕ} (x : Fin N) (next : ℝ → Strategy N n) : Strategy N (n + 1)

/-- **Answer of a strategy on a list.** For a list $f$ of $N$ real numbers, the answer of a strategy
without evaluation is its setting, and the answer of a strategy that evaluates $x$ is the answer on
$f$ of the strategy that it follows for the value $f(x)$.

Source: introduced here. -/
def result {N : ℕ} : {n : ℕ} → Strategy N n → (Fin N → ℝ) → Fin N
  | _, .answer p, _ => p
  | _, .eval x next, f => result (next (f x)) f

/-! ### Facts on a peak -/

-- A point that is not higher than an earlier point lies after the peak.
private theorem peak_lt {N : ℕ} {f : Fin N → ℝ} {p i j : Fin N} (hp : IsPeak f p)
    (hij : i.val < j.val) (h : f j ≤ f i) : p.val < j.val := by
  by_contra hc
  exact absurd (hp.1 i j (Fin.lt_def.2 hij) (Fin.le_def.2 (by omega))) (not_lt.2 h)

-- A point that is not higher than a later point lies before the peak.
private theorem lt_peak {N : ℕ} {f : Fin N → ℝ} {p i j : Fin N} (hp : IsPeak f p)
    (hij : i.val < j.val) (h : f i ≤ f j) : i.val < p.val := by
  by_contra hc
  exact absurd (hp.2 i j (Fin.le_def.2 (by omega)) (Fin.lt_def.2 hij)) (not_lt.2 h)

/-! ### Enough evaluations -/

-- The states that `n` more evaluations can solve.
private def Good (n L R : ℕ) : Prop := min L R + 1 ≤ fib (n + 1) ∧ max L R + 1 ≤ fib (n + 2)

-- A point of `Fin N` from a natural number, cut at `N - 1`.
private def pt {N : ℕ} (hN : 0 < N) (i : ℕ) : Fin N := ⟨min i (N - 1), by omega⟩

-- The distance of the next evaluation from the best point.
private def gap (n R : ℕ) : ℕ := max 1 (R + 1 - fib (n + 2))

-- The strategy from the state with best point `b`, `L` candidates on its left and `R` on its
-- right, the value at `b` being `vb`.
private noncomputable def build {N : ℕ} (hN : 0 < N) : (n : ℕ) → ℕ → ℕ → ℕ → ℝ → Strategy N n
  | 0, b, _, _, _ => .answer (pt hN b)
  | n + 1, b, L, R, vb =>
    if L = 0 ∧ R = 0 then .eval (pt hN b) fun _ => build hN n b 0 0 vb
    else if L ≤ R then
      .eval (pt hN (b + gap n R)) fun v =>
        if v ≤ vb then build hN n b L (gap n R - 1) vb
        else build hN n (b + gap n R) (gap n R - 1) (R - gap n R) v
    else
      .eval (pt hN (b - gap n L)) fun v =>
        if v ≤ vb then build hN n b (gap n L - 1) R vb
        else build hN n (b - gap n L) (L - gap n L) (gap n L - 1) v

-- The value of `pt` at a natural number below `N`.
private theorem pt_val {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i < N) : (pt hN i).val = i := by
  simp only [pt]
  omega

-- The strategy `build` returns the peak from every good state that contains it.
private theorem build_correct {N : ℕ} (hN : 0 < N) {f : Fin N → ℝ} {p : Fin N}
    (hp : IsPeak f p) : ∀ (n b L R : ℕ) (vb : ℝ), Good n L R → L ≤ b → b + R < N →
      f (pt hN b) = vb → b ≤ p.val + L → p.val ≤ b + R → result (build hN n b L R vb) f = p := by
  intro n
  induction n with
  | zero =>
    intro b L R vb hg hL hR _ h1 h2
    simp [Good] at hg
    simp only [build, result]
    ext
    rw [pt_val hN (by omega)]
    omega
  | succ n ih =>
    intro b L R vb hg hL hR hv h1 h2
    have hf3 : fib (n + 1 + 2) = fib (n + 1) + fib (n + 2) := fib_add_two
    have hf2 : fib (n + 1 + 1) = fib (n + 2) := rfl
    have hf12 : fib (n + 1) ≤ fib (n + 2) := fib_mono (by omega)
    have hf1 : 0 < fib (n + 1) := fib_pos.2 (by omega)
    simp only [Good] at hg
    simp only [build]
    split_ifs with h0 hLR
    · simp only [result]
      exact ih b 0 0 vb ⟨by simp; omega, by simp; omega⟩ (by omega) (by omega) hv (by omega)
        (by omega)
    · simp only [result]
      have hd1 : 1 ≤ gap n R := le_max_left _ _
      have hdR : gap n R ≤ R := by simp only [gap]; omega
      have hdF : gap n R ≤ fib (n + 1) := by simp only [gap]; omega
      have hdG : R + 1 ≤ gap n R + fib (n + 2) := by simp only [gap]; omega
      have hx : (pt hN (b + gap n R)).val = b + gap n R := pt_val hN (by omega)
      have hb : (pt hN b).val = b := pt_val hN (by omega)
      split_ifs with hle
      · have := peak_lt hp (i := pt hN b) (j := pt hN (b + gap n R)) (by omega) (hv ▸ hle)
        exact ih b L (gap n R - 1) vb ⟨by omega, by omega⟩ hL (by omega) hv h1 (by omega)
      · have := lt_peak hp (i := pt hN b) (j := pt hN (b + gap n R)) (by omega)
          (by rw [hv]; exact (lt_of_not_ge hle).le)
        exact ih (b + gap n R) (gap n R - 1) (R - gap n R) _ ⟨by omega, by omega⟩ (by omega)
          (by omega) rfl (by omega) (by omega)
    · simp only [result]
      have hd1 : 1 ≤ gap n L := le_max_left _ _
      have hdL : gap n L ≤ L := by simp only [gap]; omega
      have hdF : gap n L ≤ fib (n + 1) := by simp only [gap]; omega
      have hdG : L + 1 ≤ gap n L + fib (n + 2) := by simp only [gap]; omega
      have hx : (pt hN (b - gap n L)).val = b - gap n L := pt_val hN (by omega)
      have hb : (pt hN b).val = b := pt_val hN (by omega)
      split_ifs with hle
      · have := lt_peak hp (i := pt hN (b - gap n L)) (j := pt hN b) (by omega) (hv ▸ hle)
        exact ih b (gap n L - 1) R vb ⟨by omega, by omega⟩ (by omega) hR hv (by omega) h2
      · have := peak_lt hp (i := pt hN (b - gap n L)) (j := pt hN b) (by omega)
          (by rw [hv]; exact (lt_of_not_ge hle).le)
        exact ih (b - gap n L) (L - gap n L) (gap n L - 1) _ ⟨by omega, by omega⟩ (by omega)
          (by omega) rfl (by omega) (by omega)

/-- **For $N \ge 1$ settings and $n$ evaluations with $N \le F_{n+2} - 1$, where $F$ is the
Fibonacci sequence, some adaptive strategy with $n$ evaluations returns the peak of every strictly
unimodal list of $N$ real numbers.** Let $F_0 = 0$, $F_1 = 1$ and $F_{k+2} = F_k + F_{k+1}$ be the
Fibonacci numbers. A list $f(0), \dots, f(N-1)$ of real numbers is strictly unimodal with peak $p$
if $f(i) < f(j)$ whenever $i < j \le p$ and $f(j) < f(i)$ whenever $p \le i < j$. An adaptive
strategy with $n$ evaluations evaluates a setting $x_1$, then a setting $x_2$ chosen from the value
$f(x_1)$, and so on, each setting chosen from the values seen so far, $n$ times in all, and then
answers a setting chosen from all the values seen. Let $N \ge 1$ and $N + 1 \le F_{n+2}$, so that
$n \ge 1$. Then there is an adaptive strategy with $n$ evaluations whose answer is $p$ on every
strictly unimodal list of $N$ real numbers with peak $p$.

Source: derived here. Background: J. Kiefer, *Sequential minimax search for a maximum*, Proceedings
of the American Mathematical Society 4 (1953), 502–506 (not read; unverified). -/
theorem enough {n N : ℕ} (hN : 1 ≤ N) (hNF : N + 1 ≤ fib (n + 2)) :
    ∃ S : Strategy N n, ∀ (f : Fin N → ℝ) (p : Fin N), IsPeak f p → result S f = p := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · simp at hNF; omega
    · exact ⟨m, rfl⟩
  have hN0 : 0 < N := hN
  set x := min (fib (m + 1) - 1) (N - 1) with hx
  refine ⟨.eval (pt hN0 x) fun v => build hN0 m x x (N - 1 - x) v, fun f p hp => ?_⟩
  have hf3 : fib (m + 1 + 2) = fib (m + 1) + fib (m + 2) := fib_add_two
  have hf12 : fib (m + 1) ≤ fib (m + 2) := fib_mono (by omega)
  have hf1 : 0 < fib (m + 1) := fib_pos.2 (by omega)
  simp only [result]
  exact build_correct hN0 hp m x x (N - 1 - x) _ ⟨by omega, by omega⟩ le_rfl (by omega) rfl
    (by omega) (by omega)

/-! ### Needed evaluations -/

-- Raise the points after `c` up to `x` by one step each, so that the peak moves to `x`.
private def bumpRight {N : ℕ} (g : Fin N → ℝ) (c x : Fin N) : Fin N → ℝ := fun i =>
  if c.val < i.val ∧ i.val ≤ x.val then g c + ((i.val : ℝ) - c.val) else g i

-- Raise the points from `x` up to before `c` by one step each, so that the peak moves to `x`.
private def bumpLeft {N : ℕ} (g : Fin N → ℝ) (c x : Fin N) : Fin N → ℝ := fun i =>
  if x.val ≤ i.val ∧ i.val < c.val then g c + ((c.val : ℝ) - i.val) else g i

-- The values of `bumpRight` inside and outside the raised points.
private theorem bumpRight_in {N : ℕ} {g : Fin N → ℝ} {c x i : Fin N}
    (h : c.val < i.val ∧ i.val ≤ x.val) : bumpRight g c x i = g c + ((i.val : ℝ) - c.val) := by
  simp only [bumpRight, h, and_self, ↓reduceIte]

-- The values of `bumpRight` outside the raised points.
private theorem bumpRight_out {N : ℕ} {g : Fin N → ℝ} {c x i : Fin N}
    (h : ¬ (c.val < i.val ∧ i.val ≤ x.val)) : bumpRight g c x i = g i := by
  simp only [bumpRight, h, ↓reduceIte]

-- The values of `bumpLeft` inside the raised points.
private theorem bumpLeft_in {N : ℕ} {g : Fin N → ℝ} {c x i : Fin N}
    (h : x.val ≤ i.val ∧ i.val < c.val) : bumpLeft g c x i = g c + ((c.val : ℝ) - i.val) := by
  simp only [bumpLeft, h, and_self, ↓reduceIte]

-- The values of `bumpLeft` outside the raised points.
private theorem bumpLeft_out {N : ℕ} {g : Fin N → ℝ} {c x i : Fin N}
    (h : ¬ (x.val ≤ i.val ∧ i.val < c.val)) : bumpLeft g c x i = g i := by
  simp only [bumpLeft, h, ↓reduceIte]

-- Moving the peak to the right.
private theorem bumpRight_peak {N : ℕ} {g : Fin N → ℝ} {c x : Fin N} (hg : IsPeak g c)
    (hcx : c.val < x.val) : IsPeak (bumpRight g c x) x := by
  have hle : ∀ i : Fin N, i.val ≤ c.val → g i ≤ g c := fun i hi => by
    rcases Nat.lt_or_ge i.val c.val with h | h
    · exact (hg.1 i c (Fin.lt_def.2 h) le_rfl).le
    · rw [show i = c from Fin.ext (by omega)]
  have hlt : ∀ i : Fin N, c.val < i.val → g i < g c := fun i hi =>
    hg.2 c i le_rfl (Fin.lt_def.2 hi)
  constructor
  · intro i j hij hjx
    rw [Fin.lt_def] at hij
    rw [Fin.le_def] at hjx
    by_cases hj : c.val < j.val
    · rw [bumpRight_in ⟨hj, hjx⟩]
      have hcj : (c.val : ℝ) < j.val := by exact_mod_cast hj
      by_cases hi : c.val < i.val
      · rw [bumpRight_in ⟨hi, by omega⟩]
        have : (i.val : ℝ) < j.val := by exact_mod_cast hij
        linarith
      · rw [bumpRight_out (by omega)]
        linarith [hle i (by omega)]
    · rw [bumpRight_out (by omega), bumpRight_out (by omega)]
      exact hg.1 i j (Fin.lt_def.2 hij) (Fin.le_def.2 (by omega))
  · intro i j hxi hij
    rw [Fin.le_def] at hxi
    rw [Fin.lt_def] at hij
    rw [bumpRight_out (i := j) (by omega)]
    by_cases hi : i.val = x.val
    · rw [bumpRight_in ⟨by omega, by omega⟩]
      have : (c.val : ℝ) < i.val := by exact_mod_cast (show c.val < i.val by omega)
      linarith [hlt j (by omega)]
    · rw [bumpRight_out (by omega)]
      exact hg.2 i j (Fin.le_def.2 (by omega)) (Fin.lt_def.2 hij)

-- Moving the peak to the left.
private theorem bumpLeft_peak {N : ℕ} {g : Fin N → ℝ} {c x : Fin N} (hg : IsPeak g c)
    (hxc : x.val < c.val) : IsPeak (bumpLeft g c x) x := by
  have hle : ∀ i : Fin N, c.val ≤ i.val → g i ≤ g c := fun i hi => by
    rcases Nat.lt_or_ge c.val i.val with h | h
    · exact (hg.2 c i le_rfl (Fin.lt_def.2 h)).le
    · rw [show i = c from Fin.ext (by omega)]
  have hlt : ∀ i : Fin N, i.val < c.val → g i < g c := fun i hi =>
    hg.1 i c (Fin.lt_def.2 hi) le_rfl
  constructor
  · intro i j hij hjx
    rw [Fin.lt_def] at hij
    rw [Fin.le_def] at hjx
    rw [bumpLeft_out (i := i) (by omega)]
    by_cases hj : j.val = x.val
    · rw [bumpLeft_in ⟨by omega, by omega⟩]
      have : (j.val : ℝ) < c.val := by exact_mod_cast (show j.val < c.val by omega)
      linarith [hlt i (by omega)]
    · rw [bumpLeft_out (by omega)]
      exact hg.1 i j (Fin.lt_def.2 hij) (Fin.le_def.2 (by omega))
  · intro i j hxi hij
    rw [Fin.le_def] at hxi
    rw [Fin.lt_def] at hij
    by_cases hi : i.val < c.val
    · rw [bumpLeft_in ⟨hxi, hi⟩]
      have hic : (i.val : ℝ) < c.val := by exact_mod_cast hi
      by_cases hj : j.val < c.val
      · rw [bumpLeft_in ⟨by omega, hj⟩]
        have : (i.val : ℝ) < j.val := by exact_mod_cast hij
        linarith
      · rw [bumpLeft_out (by omega)]
        linarith [hle j (by omega)]
    · rw [bumpLeft_out (by omega), bumpLeft_out (by omega)]
      exact hg.2 i j (Fin.le_def.2 (by omega)) (Fin.lt_def.2 hij)

-- If both states after an evaluation are good for `n`, the state before is good for `n + 1`.
private theorem good_of_good {n L A B : ℕ} (hA : Good n L A) (hB : Good n A B) :
    Good (n + 1) L (A + B + 1) := by
  have hf3 : fib (n + 1 + 2) = fib (n + 1) + fib (n + 2) := fib_add_two
  have hf2 : fib (n + 1 + 1) = fib (n + 2) := rfl
  have hf12 : fib (n + 1) ≤ fib (n + 2) := fib_mono (by omega)
  simp only [Good] at hA hB ⊢
  omega

-- A good state stays good with more evaluations.
private theorem good_succ {n L R : ℕ} (h : Good n L R) : Good (n + 1) L R := by
  have hf12 : fib (n + 1) ≤ fib (n + 1 + 1) := fib_mono (by omega)
  have hf23 : fib (n + 2) ≤ fib (n + 1 + 2) := fib_mono (by omega)
  simp only [Good] at h ⊢
  omega

-- The condition is symmetric in the two sides.
private theorem good_comm {n L R : ℕ} : Good n L R ↔ Good n R L := by
  simp only [Good, min_comm, max_comm]

-- The adversary: from a bad state around the peak `c` of `g`, every strategy fails on some
-- function that agrees with `g` at `c` and outside the candidates.
private theorem adversary {N : ℕ} {n : ℕ} (S : Strategy N n) :
    ∀ (c : Fin N) (L R : ℕ) (g : Fin N → ℝ), ¬ Good n L R → L ≤ c.val → c.val + R < N →
      IsPeak g c → ∃ (f : Fin N → ℝ) (p : Fin N), IsPeak f p ∧ c.val ≤ p.val + L ∧
        p.val ≤ c.val + R ∧
        (∀ i : Fin N, (i.val = c.val ∨ i.val + L < c.val ∨ c.val + R < i.val) → f i = g i) ∧
        result S f ≠ p := by
  induction S with
  | answer a =>
    intro c L R g hbad hL hR hg
    simp only [Good, zero_add, fib_one, fib_two] at hbad
    by_cases hac : a = c
    · subst hac
      rcases (show 1 ≤ R ∨ 1 ≤ L by omega) with h | h
      · refine ⟨bumpRight g a ⟨a.val + 1, by omega⟩, ⟨a.val + 1, by omega⟩,
          bumpRight_peak hg (by simp), by simp only; omega, by simp only; omega,
          fun i hi => bumpRight_out (by simp only; omega), ?_⟩
        · simp only [result, ne_eq, Fin.ext_iff]
          omega
      · refine ⟨bumpLeft g a ⟨a.val - 1, by omega⟩, ⟨a.val - 1, by omega⟩,
          bumpLeft_peak hg (by simp only; omega), by simp only; omega, by simp only; omega,
          fun i hi => bumpLeft_out (by simp only; omega), ?_⟩
        · simp only [result, ne_eq, Fin.ext_iff]
          omega
    · exact ⟨g, c, hg, by omega, by omega, fun _ _ => rfl, hac⟩
  | @eval n x next ih =>
    intro c L R g hbad hL hR hg
    by_cases hout : x.val = c.val ∨ x.val + L < c.val ∨ c.val + R < x.val
    · have hbad' : ¬ Good n L R := fun h => hbad (good_succ h)
      obtain ⟨f, p, hfp, h1, h2, hfg, hres⟩ := ih (g x) c L R g hbad' hL hR hg
      refine ⟨f, p, hfp, h1, h2, hfg, ?_⟩
      simp only [result, hfg x hout]
      exact hres
    · rcases (show c.val < x.val ∨ x.val < c.val by omega) with hcx | hxc
      · -- the evaluation is on the right of `c`
        set d := x.val - c.val with hd
        have hsplit : ¬ Good n L (d - 1) ∨ ¬ Good n (d - 1) (R - d) := by
          by_contra h
          push Not at h
          have := good_of_good h.1 h.2
          rw [show d - 1 + (R - d) + 1 = R by omega] at this
          exact hbad this
        rcases hsplit with hb | hb
        · obtain ⟨f, p, hfp, h1, h2, hfg, hres⟩ := ih (g x) c L (d - 1) g hb hL (by omega) hg
          refine ⟨f, p, hfp, h1, by omega, fun i hi => hfg i (by omega), ?_⟩
          simp only [result, hfg x (by omega)]
          exact hres
        · obtain ⟨f, p, hfp, h1, h2, hfg, hres⟩ :=
            ih (bumpRight g c x x) x (d - 1) (R - d) (bumpRight g c x) hb (by omega) (by omega)
              (bumpRight_peak hg hcx)
          have hbg : ∀ i : Fin N, (i.val ≤ c.val ∨ x.val < i.val) → bumpRight g c x i = g i :=
            fun i hi => bumpRight_out (by omega)
          refine ⟨f, p, hfp, by omega, by omega, fun i hi => ?_, ?_⟩
          · rw [hfg i (by omega), hbg i (by omega)]
          · simp only [result, hfg x (Or.inl rfl)]
            exact hres
      · -- the evaluation is on the left of `c`
        set d := c.val - x.val with hd
        have hsplit : ¬ Good n (d - 1) R ∨ ¬ Good n (L - d) (d - 1) := by
          by_contra h
          push Not at h
          have := good_of_good (good_comm.1 h.1) (good_comm.1 h.2)
          rw [show d - 1 + (L - d) + 1 = L by omega] at this
          exact hbad (good_comm.1 this)
        rcases hsplit with hb | hb
        · obtain ⟨f, p, hfp, h1, h2, hfg, hres⟩ := ih (g x) c (d - 1) R g hb (by omega) hR hg
          refine ⟨f, p, hfp, by omega, h2, fun i hi => hfg i (by omega), ?_⟩
          simp only [result, hfg x (by omega)]
          exact hres
        · obtain ⟨f, p, hfp, h1, h2, hfg, hres⟩ :=
            ih (bumpLeft g c x x) x (L - d) (d - 1) (bumpLeft g c x) hb (by omega) (by omega)
              (bumpLeft_peak hg hxc)
          have hbg : ∀ i : Fin N, (i.val < x.val ∨ c.val ≤ i.val) → bumpLeft g c x i = g i :=
            fun i hi => bumpLeft_out (by omega)
          refine ⟨f, p, hfp, by omega, by omega, fun i hi => ?_, ?_⟩
          · rw [hfg i (by omega), hbg i (by omega)]
          · simp only [result, hfg x (Or.inl rfl)]
            exact hres

/-- **For $n \ge 1$ evaluations and $N \ge F_{n+2}$ settings, where $F$ is the Fibonacci sequence,
every adaptive strategy with $n$ evaluations returns a setting other than the peak of some strictly
unimodal list of $N$ real numbers.** Let $F_0 = 0$, $F_1 = 1$ and $F_{k+2} = F_k + F_{k+1}$ be the
Fibonacci numbers. A list $f(0), \dots, f(N-1)$ of real numbers is strictly unimodal with peak $p$
if $f(i) < f(j)$ whenever $i < j \le p$ and $f(j) < f(i)$ whenever $p \le i < j$. An adaptive
strategy with $n$ evaluations evaluates a setting $x_1$, then a setting $x_2$ chosen from the value
$f(x_1)$, and so on, each setting chosen from the values seen so far, $n$ times in all, and then
answers a setting chosen from all the values seen. Let $n \ge 1$ and $F_{n+2} \le N$. Then for every
adaptive strategy with $n$ evaluations there are a strictly unimodal list of $N$ real numbers and
its peak $p$ such that the answer of the strategy on this list is not $p$.

Source: derived here. Background: J. Kiefer, *Sequential minimax search for a maximum*, Proceedings
of the American Mathematical Society 4 (1953), 502–506 (not read; unverified). -/
theorem needed {n N : ℕ} (hn : 1 ≤ n) (hNF : fib (n + 2) ≤ N) (S : Strategy N n) :
    ∃ (f : Fin N → ℝ) (p : Fin N), IsPeak f p ∧ result S f ≠ p := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases S with
  | eval x next =>
    set g : Fin N → ℝ := fun i => -|(i.val : ℝ) - x.val| with hgdef
    have hg : IsPeak g x := by
      constructor
      · intro i j hij hjx
        rw [Fin.lt_def] at hij
        rw [Fin.le_def] at hjx
        have h1 : (i.val : ℝ) < j.val := by exact_mod_cast hij
        have h2 : (j.val : ℝ) ≤ x.val := by exact_mod_cast hjx
        simp only [hgdef]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · intro i j hxi hij
        rw [Fin.le_def] at hxi
        rw [Fin.lt_def] at hij
        have h1 : (i.val : ℝ) < j.val := by exact_mod_cast hij
        have h2 : (x.val : ℝ) ≤ i.val := by exact_mod_cast hxi
        simp only [hgdef]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
    have hf3 : fib (m + 1 + 2) = fib (m + 1) + fib (m + 2) := fib_add_two
    have hbad : ¬ Good m x.val (N - 1 - x.val) := by
      simp only [Good]
      omega
    obtain ⟨f, p, hfp, -, -, hfg, hres⟩ :=
      adversary (next (g x)) x x.val (N - 1 - x.val) g hbad le_rfl (by omega) hg
    refine ⟨f, p, hfp, ?_⟩
    simp only [result, hfg x (Or.inl rfl)]
    exact hres

/-- **For $n \ge 1$ evaluations and $N \ge 1$ settings, some adaptive strategy with $n$ evaluations
returns the peak of every strictly unimodal list of $N$ real numbers exactly when
$N \le F_{n+2} - 1$, where $F$ is the Fibonacci sequence.** Let $F_0 = 0$, $F_1 = 1$ and
$F_{k+2} = F_k + F_{k+1}$ be the Fibonacci numbers. A list $f(0), \dots, f(N-1)$ of real numbers is
strictly unimodal with peak $p$ if $f(i) < f(j)$ whenever $i < j \le p$ and $f(j) < f(i)$ whenever
$p \le i < j$. An adaptive strategy with $n$ evaluations evaluates a setting $x_1$, then a setting
$x_2$ chosen from the value $f(x_1)$, and so on, each setting chosen from the values seen so far,
$n$ times in all, and then answers a setting chosen from all the values seen. Let $n \ge 1$ and
$N \ge 1$. Then some adaptive strategy with $n$ evaluations answers $p$ on every strictly unimodal
list of $N$ real numbers with peak $p$ if and only if $N + 1 \le F_{n+2}$.

Source: derived here. Background: J. Kiefer, *Sequential minimax search for a maximum*, Proceedings
of the American Mathematical Society 4 (1953), 502–506 (not read; unverified). -/
theorem enough_iff {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    (∃ S : Strategy N n, ∀ (f : Fin N → ℝ) (p : Fin N), IsPeak f p → result S f = p) ↔
      N + 1 ≤ fib (n + 2) := by
  refine ⟨fun ⟨S, hS⟩ => ?_, enough hN⟩
  by_contra h
  obtain ⟨f, p, hfp, hres⟩ := needed hn (by omega) S
  exact hres (hS f p hfp)

/-! ### Plateaus -/

-- The points that a strategy evaluates on a function.
private def evals {N : ℕ} : {n : ℕ} → Strategy N n → (Fin N → ℝ) → Finset (Fin N)
  | _, .answer _, _ => ∅
  | _, .eval x next, f => insert x (evals (next (f x)) f)

-- A strategy with `n` evaluations evaluates at most `n` points.
private theorem card_evals_le {N : ℕ} {n : ℕ} (S : Strategy N n) (f : Fin N → ℝ) :
    (evals S f).card ≤ n := by
  induction S with
  | answer a => simp [evals]
  | eval x next ih =>
    simp only [evals]
    exact (Finset.card_insert_le _ _).trans (by have := ih (f x); omega)

-- Two functions equal at the evaluated points give the same answer.
private theorem result_congr {N : ℕ} {n : ℕ} (S : Strategy N n) {f g : Fin N → ℝ}
    (h : ∀ i ∈ evals S f, f i = g i) : result S f = result S g := by
  induction S with
  | answer a => rfl
  | eval x next ih =>
    simp only [evals, Finset.mem_insert, forall_eq_or_imp] at h
    simp only [result, ← h.1]
    exact ih (f x) h.2

/-- **For $N$ settings and $n$ evaluations with $n + 2 \le N$, every adaptive strategy with $n$
evaluations returns a setting other than the maximum of some list of $N$ real numbers that is
nondecreasing and then nonincreasing, namely a list equal to $1$ at one setting and $0$ elsewhere.**
An adaptive strategy with $n$ evaluations evaluates a setting $x_1$, then a setting $x_2$ chosen
from the value $f(x_1)$, and so on, each setting chosen from the values seen so far, $n$ times in
all, and then answers a setting chosen from all the values seen. Let $n + 2 \le N$. Then for every
adaptive strategy with $n$ evaluations there is a setting $v$ such that the list $f$ with $f(v) = 1$
and $f(i) = 0$ for $i \ne v$, which is nondecreasing up to $v$ and nonincreasing from $v$ on, makes
the strategy answer a setting other than $v$, the only maximum of $f$.

Source: derived here. -/
theorem plateaus {n N : ℕ} (h : n + 2 ≤ N) (S : Strategy N n) :
    ∃ v : Fin N, IsUnimodal (fun k => if k = v.val then 1 else 0) (N - 1) ∧
      result S (fun k => if k = v then 1 else 0) ≠ v := by
  classical
  have hcard : (insert (result S fun _ => 0) (evals S fun _ => 0)).card <
      (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have := card_evals_le S fun _ => 0
    have := Finset.card_insert_le (result S fun _ => 0) (evals S fun _ => 0)
    omega
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_insert, not_or] at hv
  refine ⟨v, ⟨v.val, by omega, fun i hi => ?_, fun i hi _ => ?_⟩, ?_⟩
  · dsimp only
    split_ifs <;> first | omega | norm_num
  · dsimp only
    split_ifs <;> first | omega | norm_num
  · rw [← result_congr S (f := fun _ => 0) fun i hi => ?_]
    · exact Ne.symm hv.1
    · have : i ≠ v := fun h => hv.2 (h ▸ hi)
      simp only [this, ↓reduceIte]

end Cslib.Algorithms.Lean.Search.PeakOfUnimodalList
