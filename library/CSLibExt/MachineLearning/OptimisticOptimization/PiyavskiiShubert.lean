/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.Log
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Piyavskii's algorithm on [0, 1]: the certified gap on a cone and on a constant function, L > 0

For maximizing $f$ on $[0, 1]$ with Lipschitz bound $L \ge 0$, Piyavskii's algorithm starts at $0$
and $1$. After evaluating $f$ at $n \ge 1$ points $x_0, \dots, x_{n-1}$ of $[0, 1]$, the envelope
$U_n(y) = \min_{i < n} (f(x_i) + L|y - x_i|)$ lies above $f$ on $[0, 1]$. For $n \ge 2$ the next
evaluation is at any point of $[0, 1]$ where $U_n$ is largest. The certified gap after $n \ge 1$
evaluations, the maximum of $U_n$ on $[0, 1]$ minus the maximum of the values seen, bounds the
excess of every value of $f$ on $[0, 1]$ over the maximum of the values seen. On the cone
$c - L|y - x^*|$ with $L > 0$ and $x^* \in [0, 1]$, every run, whatever its choice among the
maximizers of $U_n$, evaluates $x^*$ third and has certified gap $0$ after $3$ evaluations. On a
constant function with $L > 0$, whose first evaluation already attains the maximum, the certified
gap of every run after $n \ge 2$ evaluations is $L / 2^{\lfloor \log_2 (n - 1) \rfloor + 1}$,
whatever point the run takes among the maximizers of $U_n$: with $L = 1$ it is $1/512$ after $512$
evaluations and $1/1024$ after $513$.

**Setting.** A run of Piyavskii's algorithm with constant $L$ on $f : \mathbb R \to \mathbb R$ is a
sequence $x_0, x_1, \dots$ with $x_0 = 0$, $x_1 = 1$, and for every $n \ge 2$ a point $x_n$ of
$[0, 1]$ where $U_n$ is largest on $[0, 1]$; when $U_n$ is largest at several points, any one of
them may be taken.

* `envelope`, `certifiedGap`, `IsPiyavskiiRun`: the envelope $U_n$, the certified gap, and the runs
  of Piyavskii's algorithm with any choice among the maximizers.
* `le_envelope_and_certifiedGap`: for every $f$ with Lipschitz constant $K$ on $[0, 1]$ and every
  $n \ge 1$ points of $[0, 1]$, the envelope with bound $K$ lies above $f$ on $[0, 1]$, and every
  value of $f$ on $[0, 1]$ exceeds the maximum of the values seen by at most the certified gap.
* `exists_isPiyavskiiRun`: for every $L$ and $f$ there is a run.
* `isPiyavskiiRun_cone`: for $L > 0$ and $x^* \in [0, 1]$, every run on the cone $c - L|y - x^*|$
  with bound $L$ starting at $0$ and $1$ has $x_2 = x^*$ and certified gap $0$ after $3$
  evaluations.
* `certifiedGap_const`: for $L > 0$, every run on a constant function with bound $L$ starting at $0$
  and $1$ has certified gap $L / 2^{\lfloor \log_2 (n - 1) \rfloor + 1}$ after every $n \ge 2$
  evaluations.

**Reading.** For a constant function with bound $L > 0$, every run starting at $0$ and $1$ has
certified gap $L / 2^{m+1}$ after every number $n$ of evaluations with $2^m + 1 \le n \le 2^{m+1}$,
for each integer $m \ge 0$.

## References

* S. A. Piyavskii, *An algorithm for finding the absolute extremum of a function*, USSR
  Computational Mathematics and Mathematical Physics 12 (1972).
* B. O. Shubert, *A sequential method seeking the global maximum of a function*, SIAM Journal on
  Numerical Analysis 9 (1972).
* P. Hansen, B. Jaumard and S.-H. Lu, *Global optimization of univariate Lipschitz functions: I.
  Survey and properties*, Mathematical Programming 55 (1992).
-/

@[expose] public section

open Set

namespace Cslib.MachineLearning.OptimisticOptimization.PiyavskiiShubert

/-- **The envelope of Piyavskii's algorithm.** For a real number $L$, a function
$f : \mathbb R \to \mathbb R$, a sequence of points $x_0, x_1, \dots$ and a natural number $n$, the
function $U_n(y) = \min_{i < n} f(x_i) + L|y - x_i|$, the least of the cones of slope $L$ at the
first $n$ points of the graph of $f$. It is used for $n \ge 1$; for $n = 0$ it is the infimum of no
number, $0$ by the convention of the real numbers.

Source: the bounding envelope of S. A. Piyavskii, *An algorithm for finding the absolute extremum of
a function*, USSR Computational Mathematics and Mathematical Physics 12 (1972), and B. O. Shubert,
*A sequential method seeking the global maximum of a function*, SIAM Journal on Numerical Analysis 9
(1972), written here in maximization form. -/
noncomputable def envelope (L : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ⨅ j : Fin n, (f (x j) + L * |y - x j|)

/-- **The certified gap of Piyavskii's algorithm.** For a real number $L$, a function
$f : \mathbb R \to \mathbb R$, a sequence of points $x_0, x_1, \dots$ and a natural number
$n \ge 1$, the maximum on $[0, 1]$ of the envelope $U_n(y) = \min_{i < n} f(x_i) + L|y - x_i|$ minus
the maximum of the values $f(x_0), \dots, f(x_{n-1})$. For $n = 0$ it is $0$: the envelope is $0$,
and the supremum of no value is $0$ by the convention of the real numbers.

Source: the envelope-based certificate of the Piyavskii–Shubert method, written here as maximum
upper envelope minus best observed value. See B. O. Shubert, *A sequential method seeking the global
maximum of a function*, SIAM Journal on Numerical Analysis 9 (1972). The zero-evaluation value is a
totalization convention, not a certificate. -/
noncomputable def certifiedGap (L : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  sSup (envelope L f x n '' Icc 0 1) - ⨆ j : Fin n, f (x j)

/-- **A run of Piyavskii's algorithm, with any choice among the maximizers.** For a real number $L$
and a function $f : \mathbb R \to \mathbb R$, a sequence $x_0, x_1, \dots$ is a run when $x_0 = 0$,
$x_1 = 1$, and for every $n \ge 2$ the point $x_n$ lies in $[0, 1]$ and the envelope
$U_n(y) = \min_{i < n} f(x_i) + L|y - x_i|$ is largest on $[0, 1]$ at $x_n$. When $U_n$ is largest
at several points, any one of them may be $x_n$.

Source: the algorithm of S. A. Piyavskii, *An algorithm for finding the absolute extremum of a
function*, USSR Computational Mathematics and Mathematical Physics 12 (1972), and B. O. Shubert, *A
sequential method seeking the global maximum of a function*, SIAM Journal on Numerical Analysis 9
(1972), written here with endpoint initialization, arbitrary maximizing choices and no stopping
rule. -/
def IsPiyavskiiRun (L : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  x 0 = 0 ∧ x 1 = 1 ∧ ∀ n ≥ 2, x n ∈ Icc (0 : ℝ) 1 ∧
    ∀ y ∈ Icc (0 : ℝ) 1, envelope L f x n y ≤ envelope L f x n (x n)

/-! ### The envelope -/

-- The envelope lies below each of its cones.
private theorem envelope_le {L : ℝ} {f : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ} (y : ℝ) {k : ℕ}
    (hk : k < n) : envelope L f x n y ≤ f (x k) + L * |y - x k| :=
  ciInf_le (Set.finite_range _).bddBelow (⟨k, hk⟩ : Fin n)

-- A lower bound for every cone is a lower bound for the envelope.
private theorem le_envelope {L : ℝ} {f : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) {y m : ℝ}
    (h : ∀ k < n, m ≤ f (x k) + L * |y - x k|) : m ≤ envelope L f x n y := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact le_ciInf fun k => h k k.2

-- The envelope of at least one point is continuous.
private theorem continuous_envelope (L : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Continuous (envelope L f x n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h : envelope L f x n = fun y =>
      (Finset.univ : Finset (Fin n)).inf' Finset.univ_nonempty
        (fun k => f (x k) + L * |y - x k|) := by
    funext y
    exact (Finset.inf'_univ_eq_ciInf _).symm
  rw [h]
  exact Continuous.finset_inf'_apply _ fun k _ => by fun_prop

-- The envelope of at least one point is bounded above on `[0, 1]`.
private theorem bddAbove_envelope (L : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    BddAbove (envelope L f x n '' Icc 0 1) :=
  (isCompact_Icc.image (continuous_envelope L f x hn)).bddAbove

-- Each value seen is at most the maximum of the values seen.
private theorem le_iSup_values (f : ℝ → ℝ) (x : ℕ → ℝ) {n k : ℕ} (hk : k < n) :
    f (x k) ≤ ⨆ j : Fin n, f (x j) :=
  le_ciSup (f := fun j : Fin n => f (x j)) (Set.finite_range _).bddAbove ⟨k, hk⟩

/-- **For $f$ with Lipschitz constant at most $K$ on $[0, 1]$ and $n \ge 1$ points of $[0, 1]$, the
envelope with bound $K$ lies above $f$ on $[0, 1]$, and the certified gap bounds the excess of every
value of $f$ on $[0, 1]$ over the maximum of the values seen.** Let $K \ge 0$, let
$f : \mathbb R \to \mathbb R$ satisfy $|f(y) - f(z)| \le K|y - z|$ for all $y, z \in [0, 1]$, and
let $x_0, \dots, x_{n-1}$ be $n \ge 1$ points of $[0, 1]$, chosen in any way. Then for every
$y \in [0, 1]$:

1. $f(y) \le U_n(y) = \min_{i < n} f(x_i) + K|y - x_i|$;
2. $f(y) - \max_{i < n} f(x_i)$ is at most the certified gap
   $\max_{[0, 1]} U_n - \max_{i < n} f(x_i)$.

Source: S. A. Piyavskii, *An algorithm for finding the absolute extremum of a function*, USSR
Computational Mathematics and Mathematical Physics 12 (1972), and B. O. Shubert, *A sequential
method seeking the global maximum of a function*, SIAM Journal on Numerical Analysis 9 (1972). -/
theorem le_envelope_and_certifiedGap (K : NNReal) (f : ℝ → ℝ)
    (hf : LipschitzOnWith K f (Icc 0 1)) (x : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hx : ∀ k < n, x k ∈ Icc (0 : ℝ) 1) :
    (∀ y ∈ Icc (0 : ℝ) 1, f y ≤ envelope K f x n y) ∧
      ∀ y ∈ Icc (0 : ℝ) 1, f y - ⨆ j : Fin n, f (x j) ≤ certifiedGap K f x n := by
  have h1 : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ envelope K f x n y := by
    intro y hy
    refine le_envelope hn fun k hk => ?_
    have h := hf.dist_le_mul y hy (x k) (hx k hk)
    rw [Real.dist_eq, Real.dist_eq] at h
    linarith [le_abs_self (f y - f (x k))]
  refine ⟨h1, fun y hy => ?_⟩
  have h2 : f y ≤ sSup (envelope K f x n '' Icc 0 1) :=
    (h1 y hy).trans (le_csSup (bddAbove_envelope _ f x hn) (mem_image_of_mem _ hy))
  unfold certifiedGap
  linarith

/-! ### Runs exist -/

-- The envelope of a finite family of points, as `envelope` is that of the first `n` points of a
-- sequence.
private noncomputable def envOf (L : ℝ) (f : ℝ → ℝ) {n : ℕ} (v : Fin n → ℝ) (y : ℝ) : ℝ :=
  ⨅ k : Fin n, (f (v k) + L * |y - v k|)

-- The envelope of finitely many points has a maximizer on `[0, 1]`.
private theorem exists_max_envOf (L : ℝ) (f : ℝ → ℝ) {n : ℕ} (v : Fin n → ℝ) :
    ∃ z ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, envOf L f v y ≤ envOf L f v z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun y _ => ?_⟩
    simp only [envOf, Real.iInf_of_isEmpty, le_refl]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hc : Continuous (envOf L f v) := by
      have h : envOf L f v = fun y =>
          (Finset.univ : Finset (Fin n)).inf' Finset.univ_nonempty
            (fun k => f (v k) + L * |y - v k|) := by
        funext y
        exact (Finset.inf'_univ_eq_ciInf _).symm
      rw [h]
      exact Continuous.finset_inf'_apply _ fun k _ => by fun_prop
    obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      hc.continuousOn
    exact ⟨z, hz, fun y hy => hmax hy⟩

-- Start at 0 and 1; for `n ≥ 2` take a maximizer of the envelope of `v` on `[0, 1]`.
private noncomputable def nextPoint (L : ℝ) (f : ℝ → ℝ) (n : ℕ) (v : Fin n → ℝ) : ℝ :=
  if n = 0 then 0 else if n = 1 then 1 else (exists_max_envOf L f v).choose

-- The first `n` points of the run that takes `nextPoint` at each step.
private noncomputable def prefixPoints (L : ℝ) (f : ℝ → ℝ) : (n : ℕ) → Fin n → ℝ
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (α := fun _ => ℝ) (prefixPoints L f n)
      (nextPoint L f n (prefixPoints L f n))

-- The run that takes `nextPoint` at each step.
private noncomputable def runPoint (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  prefixPoints L f (n + 1) (Fin.last n)

-- The first `m` points are the first `m` points of the run.
private theorem prefixPoints_eq (L : ℝ) (f : ℝ → ℝ) :
    ∀ (m : ℕ) (k : Fin m), prefixPoints L f m k = runPoint L f k := by
  intro m
  induction m with
  | zero => intro k; exact k.elim0
  | succ m ih =>
    intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rfl
    · simp only [prefixPoints, Fin.snoc_castSucc, Fin.val_castSucc]
      exact ih j

-- The point of the run at step `n` is the next point after the first `n` points.
private theorem runPoint_eq (L : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    runPoint L f n = nextPoint L f n (prefixPoints L f n) := by
  simp only [runPoint, prefixPoints, Fin.snoc_last]

-- The envelope of the first `n` points is the envelope of the run after `n` evaluations.
private theorem envOf_prefixPoints (L : ℝ) (f : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    envOf L f (prefixPoints L f n) y = envelope L f (runPoint L f) n y := by
  simp only [envOf, envelope, prefixPoints_eq]

/-- **Piyavskii's rule starting at $0$ and $1$ has a run for every real parameter $L$ and every
function $f : \mathbb R \to \mathbb R$.** For every real number $L$ and every function
$f : \mathbb R \to \mathbb R$ there is a sequence $x_0, x_1, \dots$ with $x_0 = 0$, $x_1 = 1$, and
for every $n \ge 2$ a point $x_n$ of $[0, 1]$ where the envelope
$U_n(y) = \min_{i < n} f(x_i) + L|y - x_i|$ is largest on $[0, 1]$.

Source: derived here, with its proof. -/
theorem exists_isPiyavskiiRun (L : ℝ) (f : ℝ → ℝ) : ∃ x, IsPiyavskiiRun L f x := by
  refine ⟨runPoint L f, by rw [runPoint_eq]; rfl, by rw [runPoint_eq]; rfl, fun n hn => ?_⟩
  have hex := exists_max_envOf L f (prefixPoints L f n)
  have hrun : runPoint L f n = hex.choose := by
    rw [runPoint_eq, nextPoint, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hrun]
  obtain ⟨hz, hmax⟩ := hex.choose_spec
  refine ⟨hz, fun y hy => ?_⟩
  calc envelope L f (runPoint L f) n y = envOf L f (prefixPoints L f n) y :=
        (envOf_prefixPoints L f n y).symm
    _ ≤ envOf L f (prefixPoints L f n) hex.choose := hmax y hy
    _ = envelope L f (runPoint L f) n hex.choose := envOf_prefixPoints L f n _

/-! ### A cone -/

/-- **On the cone $c - L|y - x^*|$ with $L > 0$ and $x^* \in [0, 1]$, every run of Piyavskii's
algorithm on $[0, 1]$ with bound $L$, starting at $0$ and $1$ and allowing any maximizing choice,
evaluates $x^*$ third and has certified gap $0$ after $3$ evaluations.** Let $L > 0$, $c$ a real
number, $x^* \in [0, 1]$, and $f(y) = c - L|y - x^*|$. For every run of Piyavskii's algorithm with
constant $L$ on $f$, with $x_0 = 0$, $x_1 = 1$ and any choice among the maximizers of each envelope
$U_n(y) = \min_{i < n} f(x_i) + L|y - x_i|$ on $[0, 1]$:

1. $x_2 = x^*$;
2. the certified gap after $3$ evaluations is $0$.

Source: derived here, with its proof. -/
theorem isPiyavskiiRun_cone (L c xs : ℝ) (hL : 0 < L) (hxs : xs ∈ Icc (0 : ℝ) 1) (x : ℕ → ℝ)
    (hx : IsPiyavskiiRun L (fun y => c - L * |y - xs|) x) :
    x 2 = xs ∧ certifiedGap L (fun y => c - L * |y - xs|) x 3 = 0 := by
  obtain ⟨h0, h1, hrun⟩ := hx
  set f : ℝ → ℝ := fun y => c - L * |y - xs| with hf
  -- each cone of slope `L` at a point of the graph of `f` lies above `f`
  have hcone : ∀ y z : ℝ, f y ≤ f z + L * |y - z| := by
    intro y z
    simp only [hf]
    have h' : |z - xs| - |y - xs| ≤ |y - z| := by
      have := abs_sub_abs_le_abs_sub (z - xs) (y - xs)
      rwa [show z - xs - (y - xs) = z - y by ring, abs_sub_comm z y] at this
    nlinarith
  have hfle : ∀ y, f y ≤ c := fun y => by
    simp only [hf]
    nlinarith [abs_nonneg (y - xs)]
  have hge : ∀ n ≥ 1, ∀ y, f y ≤ envelope L f x n y := fun n hn y =>
    le_envelope hn fun k _ => hcone y (x k)
  obtain ⟨hxs0, hxs1⟩ := hxs
  have hf0 : f (x 0) = c - L * xs := by
    rw [h0, hf]
    simp only [zero_sub, abs_neg, abs_of_nonneg hxs0]
  have hf1 : f (x 1) = c - L * (1 - xs) := by
    rw [h1, hf]
    simp only [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - xs)]
  have hfxs : f xs = c := by simp [hf]
  -- the envelope of the two ends is at most `c` on `[0, 1]`, and below `c` away from `xs`
  have hup : ∀ n ≥ 2, ∀ y ∈ Icc (0 : ℝ) 1,
      envelope L f x n y ≤ c - L * |y - xs| := by
    intro n hn y hy
    have hu0 := envelope_le (L := L) (f := f) (x := x) y (show 0 < n by omega)
    have hu1 := envelope_le (L := L) (f := f) (x := x) y (show 1 < n by omega)
    rw [hf0, h0, sub_zero, abs_of_nonneg hy.1] at hu0
    rw [hf1, h1, abs_of_nonpos (by linarith [hy.2] : y - 1 ≤ 0)] at hu1
    rcases le_total y xs with hyx | hyx
    · rw [abs_of_nonpos (by linarith : y - xs ≤ 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ y - xs)]
      linarith
  obtain ⟨hx2, hmax2⟩ := hrun 2 le_rfl
  have hxs2 : x 2 = xs := by
    have hlow : c ≤ envelope L f x 2 (x 2) := by
      have h := hmax2 xs ⟨hxs0, hxs1⟩
      have h' := hge 2 (by omega) xs
      rw [hfxs] at h'
      linarith
    have h := hup 2 le_rfl (x 2) hx2
    have habs : L * |x 2 - xs| ≤ 0 := by linarith
    have habs' : |x 2 - xs| ≤ 0 := by
      by_contra hne
      linarith [mul_pos hL (not_le.1 hne)]
    have := abs_nonpos_iff.1 habs'
    linarith
  refine ⟨hxs2, ?_⟩
  have hsup : sSup (envelope L f x 3 '' Icc 0 1) = c := by
    refine IsGreatest.csSup_eq ⟨⟨xs, ⟨hxs0, hxs1⟩, le_antisymm ?_ ?_⟩, ?_⟩
    · have h := envelope_le (L := L) (f := f) (x := x) xs (show 2 < 3 by omega)
      rw [hxs2, hfxs, sub_self, abs_zero, mul_zero, add_zero] at h
      exact h
    · have h := hge 3 (by omega) xs
      rwa [hfxs] at h
    · rintro _ ⟨y, hy, rfl⟩
      have h := hup 3 (by omega) y hy
      linarith [mul_nonneg hL.le (abs_nonneg (y - xs))]
  have hval : ⨆ j : Fin 3, f (x j) = c := by
    refine le_antisymm (ciSup_le fun j => hfle _) ?_
    have h := le_iSup_values f x (show 2 < 3 by omega)
    rwa [hxs2, hfxs] at h
  unfold certifiedGap
  rw [hsup, hval, sub_self]

/-! ### A constant function -/

-- The dyadic points of level `j` in `[0, 1]`.
private noncomputable def dyadic (j : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ j + 1)).image fun m : ℕ => (m : ℝ) / 2 ^ j

-- The dyadic points of level `j` are the numbers `m / 2 ^ j` with `m ≤ 2 ^ j`.
private theorem mem_dyadic {j : ℕ} {z : ℝ} :
    z ∈ dyadic j ↔ ∃ m : ℕ, m ≤ 2 ^ j ∧ (m : ℝ) / 2 ^ j = z := by
  simp only [dyadic, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

-- There are `2 ^ j + 1` dyadic points of level `j`.
private theorem card_dyadic (j : ℕ) : (dyadic j).card = 2 ^ j + 1 := by
  rw [dyadic, Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have : (a : ℝ) = b := by
    have := congrArg (· * (2 : ℝ) ^ j) hab
    simpa [div_mul_cancel₀ _ h2.ne'] using this
  exact_mod_cast this

-- Every dyadic point of level `j` is a dyadic point of level `j + 1`.
private theorem dyadic_subset (j : ℕ) : dyadic j ⊆ dyadic (j + 1) := by
  intro z hz
  obtain ⟨m, hm, rfl⟩ := mem_dyadic.1 hz
  refine mem_dyadic.2 ⟨2 * m, by rw [pow_succ]; omega, ?_⟩
  rw [pow_succ]
  push_cast
  field_simp

-- Every point of `[0, 1]` is within `1 / 2 ^ (j + 1)` of a dyadic point of level `j`.
private theorem exists_dyadic_near (j : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ z ∈ dyadic j, |y - z| ≤ 1 / 2 ^ (j + 1) := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  set m := ⌊y * 2 ^ j + 1 / 2⌋₊ with hm
  have hnn : 0 ≤ y * 2 ^ j + 1 / 2 := by nlinarith [hy.1]
  have hle : (m : ℝ) ≤ y * 2 ^ j + 1 / 2 := Nat.floor_le hnn
  have hlt : y * 2 ^ j + 1 / 2 < m + 1 := Nat.lt_floor_add_one _
  have hm2 : m ≤ 2 ^ j := by
    have : (m : ℝ) < 2 ^ j + 1 := by nlinarith [hy.2]
    have : (m : ℝ) < ((2 ^ j + 1 : ℕ) : ℝ) := by push_cast; exact this
    have := Nat.cast_lt.1 this
    omega
  refine ⟨m / 2 ^ j, mem_dyadic.2 ⟨m, hm2, rfl⟩, ?_⟩
  have e : y - m / 2 ^ j = (y * 2 ^ j - m) / 2 ^ j := by field_simp
  have hab : |y * 2 ^ j - m| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [e, abs_div, abs_of_pos h2]
  calc |y * 2 ^ j - m| / 2 ^ j ≤ (1 / 2) / 2 ^ j := div_le_div_of_nonneg_right hab h2.le
    _ = 1 / 2 ^ (j + 1) := by rw [pow_succ]; field_simp

-- A point of `[0, 1]` at distance at least `1 / 2 ^ (j + 1)` from every dyadic point of level
-- `j` is a dyadic point of level `j + 1`.
private theorem mem_dyadic_of_far (j : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hfar : ∀ z ∈ dyadic j, 1 / 2 ^ (j + 1) ≤ |y - z|) : y ∈ dyadic (j + 1) := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  set m := ⌊y * 2 ^ j⌋₊ with hm
  have hnn : 0 ≤ y * 2 ^ j := by nlinarith [hy.1]
  have hle : (m : ℝ) ≤ y * 2 ^ j := Nat.floor_le hnn
  have hlt : y * 2 ^ j < m + 1 := Nat.lt_floor_add_one _
  have hm2 : m ≤ 2 ^ j := by
    have : (m : ℝ) ≤ 2 ^ j := by nlinarith [hy.2]
    exact_mod_cast this
  have hd0 := hfar (m / 2 ^ j) (mem_dyadic.2 ⟨m, hm2, rfl⟩)
  have hlt2 : m < 2 ^ j := by
    rcases hm2.lt_or_eq with h | h
    · exact h
    · exfalso
      have hy1 : y = 1 := by
        have hm' : (m : ℝ) = 2 ^ j := by rw [h]; push_cast; ring
        have : (2 : ℝ) ^ j ≤ y * 2 ^ j := hm' ▸ hle
        nlinarith [hy.2]
      rw [hy1, h] at hd0
      push_cast at hd0
      rw [div_self h2.ne', sub_self, abs_zero] at hd0
      have : (0 : ℝ) < 1 / 2 ^ (j + 1) := by positivity
      linarith
  have hd1 := hfar ((m + 1 : ℕ) / 2 ^ j) (mem_dyadic.2 ⟨m + 1, hlt2, rfl⟩)
  refine mem_dyadic.2 ⟨2 * m + 1, by rw [pow_succ]; omega, ?_⟩
  have e0 : y - m / 2 ^ j = (y * 2 ^ j - m) / 2 ^ j := by field_simp
  have e1 : y - ((m + 1 : ℕ) : ℝ) / 2 ^ j = (y * 2 ^ j - (m + 1)) / 2 ^ j := by
    push_cast
    field_simp
  rw [e0, abs_div, abs_of_pos h2, abs_of_nonneg (by linarith), pow_succ,
    div_le_div_iff₀ (by positivity) h2] at hd0
  rw [e1, abs_div, abs_of_pos h2, abs_of_nonpos (by linarith), pow_succ,
    div_le_div_iff₀ (by positivity) h2] at hd1
  have hA : y * 2 ^ j - m = 1 / 2 := by nlinarith
  rw [pow_succ, eq_comm, eq_div_iff (by positivity)]
  push_cast
  nlinarith

-- Two distinct dyadic points of level `j` are at least `1 / 2 ^ j` apart.
private theorem le_abs_sub_of_dyadic {j : ℕ} {z w : ℝ} (hz : z ∈ dyadic j) (hw : w ∈ dyadic j)
    (hne : z ≠ w) : 1 / 2 ^ j ≤ |z - w| := by
  obtain ⟨a, -, rfl⟩ := mem_dyadic.1 hz
  obtain ⟨b, -, rfl⟩ := mem_dyadic.1 hw
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hab : a ≠ b := fun h => hne (by rw [h])
  rw [← sub_div, abs_div, abs_of_pos h2]
  apply div_le_div_of_nonneg_right _ h2.le
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]
    linarith
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]
    linarith

-- The dyadic points lie in `[0, 1]`.
private theorem mem_Icc_of_mem_dyadic {j : ℕ} {z : ℝ} (hz : z ∈ dyadic j) :
    z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨m, hm, rfl⟩ := mem_dyadic.1 hz
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  refine ⟨by positivity, (div_le_one h2).2 ?_⟩
  exact_mod_cast hm

-- For a constant function, `L > 0`, `n ≥ 2`, `j = log₂ (n - 1)`: distinct dyadic points of level
-- `j + 1` that include every dyadic point of level `j`.
private def DyadicInv (x : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ k < n, x k ∈ dyadic (Nat.log 2 (n - 1) + 1)) ∧
    (∀ z ∈ dyadic (Nat.log 2 (n - 1)), ∃ k < n, x k = z) ∧
    ∀ k < n, ∀ k' < n, x k = x k' → k = k'

-- For such points the envelope of a constant `c` is at most `c + L / 2 ^ (j + 1)` on `[0, 1]`,
-- with equality at a dyadic point of level `j + 1` outside them.
private theorem dyadicInv_bounds (L c : ℝ) (hL : 0 < L) (x : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n)
    (h : DyadicInv x n) :
    (∀ y ∈ Icc (0 : ℝ) 1,
      envelope L (fun _ => c) x n y ≤ c + L / 2 ^ (Nat.log 2 (n - 1) + 1)) ∧
    ∃ z ∈ Icc (0 : ℝ) 1, c + L / 2 ^ (Nat.log 2 (n - 1) + 1) ≤ envelope L (fun _ => c) x n z := by
  set j := Nat.log 2 (n - 1) with hj
  obtain ⟨hmem, hcov, hinj⟩ := h
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, hyz⟩ := exists_dyadic_near j hy
    obtain ⟨k, hk, rfl⟩ := hcov z hz
    have h := envelope_le (L := L) (f := fun _ => c) (x := x) y hk
    have : L * |y - x k| ≤ L / 2 ^ (j + 1) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hyz hL.le
    linarith
  · have hsub : (Finset.range n).image x ⊆ dyadic (j + 1) := by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
      exact hmem k (Finset.mem_range.1 hk)
    have hcard : ((Finset.range n).image x).card < (dyadic (j + 1)).card := by
      rw [Finset.card_image_of_injOn, Finset.card_range, card_dyadic]
      · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n - 1)
        rw [← hj] at this
        omega
      · intro k hk k' hk' hkk
        exact hinj k (Finset.mem_range.1 hk) k' (Finset.mem_range.1 hk') hkk
    obtain ⟨z, hz, hzn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨z, mem_Icc_of_mem_dyadic hz, le_envelope (by omega) fun k hk => ?_⟩
    have hne : z ≠ x k := fun he =>
      hzn (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, he.symm⟩)
    have hd := le_abs_sub_of_dyadic hz (hmem k hk) hne
    have : L / 2 ^ (j + 1) ≤ L * |z - x k| := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hd hL.le
    linarith

-- After the two ends, the points are the dyadic points of level `0`.
private theorem dyadicInv_two (x : ℕ → ℝ) (h0 : x 0 = 0) (h1 : x 1 = 1) : DyadicInv x 2 := by
  have hl : Nat.log 2 (2 - 1) = 0 := by norm_num
  refine ⟨fun k hk => ?_, fun z hz => ?_, fun k hk k' hk' hkk => ?_⟩
  · rw [hl]
    interval_cases k
    · exact mem_dyadic.2 ⟨0, by norm_num, by rw [h0]; norm_num⟩
    · exact mem_dyadic.2 ⟨2, by norm_num, by rw [h1]; norm_num⟩
  · rw [hl] at hz
    obtain ⟨m, hm, rfl⟩ := mem_dyadic.1 hz
    interval_cases m
    · exact ⟨0, by norm_num, by rw [h0]; norm_num⟩
    · exact ⟨1, by norm_num, by rw [h1]; norm_num⟩
  · interval_cases k <;> interval_cases k' <;> simp_all

-- One more evaluation keeps the points distinct dyadic points of the right levels.
private theorem dyadicInv_succ (L c : ℝ) (hL : 0 < L) (x : ℕ → ℝ)
    (hx : IsPiyavskiiRun L (fun _ => c) x) {n : ℕ} (hn : 2 ≤ n) (h : DyadicInv x n) :
    DyadicInv x (n + 1) := by
  set j := Nat.log 2 (n - 1) with hj
  obtain ⟨hup, z, hz, hzlow⟩ := dyadicInv_bounds L c hL x hn h
  rw [← hj] at hup hzlow
  obtain ⟨hmem, hcov, hinj⟩ := h
  rw [← hj] at hmem hcov
  obtain ⟨hxn, hmax⟩ := hx.2.2 n hn
  -- the new point is at least `1 / 2 ^ (j + 1)` away from every earlier point
  have hfar : ∀ k < n, 1 / 2 ^ (j + 1) ≤ |x n - x k| := by
    intro k hk
    have h1 := envelope_le (L := L) (f := fun _ => c) (x := x) (x n) hk
    have h2 := hmax z hz
    have h3 : L * (1 / 2 ^ (j + 1)) ≤ L * |x n - x k| := by
      rw [← div_eq_mul_one_div]
      linarith
    exact le_of_mul_le_mul_left h3 hL
  have hnew : x n ∈ dyadic (j + 1) := by
    refine mem_dyadic_of_far j hxn fun w hw => ?_
    obtain ⟨k, hk, rfl⟩ := hcov w hw
    exact hfar k hk
  have hpos : (0 : ℝ) < 1 / 2 ^ (j + 1) := by positivity
  have hA : ∀ k < n + 1, x k ∈ dyadic (j + 1) := by
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact hmem k hk
    · exact hnew
  have hB : ∀ k < n + 1, ∀ k' < n + 1, x k = x k' → k = k' := by
    have hne : ∀ k < n, x n ≠ x k := fun k hk he => by
      have := hfar k hk
      rw [he, sub_self, abs_zero] at this
      linarith
    intro k hk k' hk' hkk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
    · exact hinj k hk k' hk' hkk
    · exact absurd hkk.symm (hne k hk)
    · exact absurd hkk (hne k' hk')
    · rfl
  have hle : n ≤ 2 ^ (j + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n - 1)
    rw [← hj] at this
    omega
  have hlow : 2 ^ j ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
  rcases hle.lt_or_eq with hlt | heq
  · have hj' : Nat.log 2 (n + 1 - 1) = j := by
      rw [Nat.add_sub_cancel, Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
      exact ⟨by omega, hlt⟩
    refine ⟨?_, ?_, hB⟩ <;> rw [hj']
    · exact hA
    · intro w hw
      obtain ⟨k, hk, hkw⟩ := hcov w hw
      exact ⟨k, by omega, hkw⟩
  · have hj' : Nat.log 2 (n + 1 - 1) = j + 1 := by
      rw [Nat.add_sub_cancel, Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
      refine ⟨heq.ge, ?_⟩
      rw [heq, pow_succ 2 (j + 1)]
      have : 0 < 2 ^ (j + 1) := by positivity
      omega
    have hsub : (Finset.range (n + 1)).image x ⊆ dyadic (j + 1) := by
      intro w hw
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hw
      exact hA k (Finset.mem_range.1 hk)
    have hcard : (dyadic (j + 1)).card ≤ ((Finset.range (n + 1)).image x).card := by
      rw [Finset.card_image_of_injOn, Finset.card_range, card_dyadic, heq]
      intro k hk k' hk' hkk
      exact hB k (Finset.mem_range.1 hk) k' (Finset.mem_range.1 hk') hkk
    have hfull := Finset.eq_of_subset_of_card_le hsub hcard
    refine ⟨?_, ?_, hB⟩ <;> rw [hj']
    · exact fun k hk => dyadic_subset (j + 1) (hA k hk)
    · intro w hw
      rw [← hfull] at hw
      obtain ⟨k, hk, hkw⟩ := Finset.mem_image.1 hw
      exact ⟨k, Finset.mem_range.1 hk, hkw⟩

/-- **On a constant function, every run of Piyavskii's algorithm on $[0, 1]$ with bound $L > 0$,
starting at $0$ and $1$ and allowing any maximizing choice, has certified gap
$L / 2^{\lfloor \log_2 (n - 1) \rfloor + 1}$ after $n \ge 2$ evaluations.** Let $L > 0$, $c$ a real
number, and $f(y) = c$ for every $y$. For every run of Piyavskii's algorithm with constant $L$ on
$f$, with $x_0 = 0$, $x_1 = 1$ and any choice among the maximizers of each envelope
$U_n(y) = \min_{i < n} f(x_i) + L|y - x_i|$ on $[0, 1]$, and for every $n \ge 2$, the certified gap
after $n$ evaluations is $L / 2^{\lfloor \log_2 (n - 1) \rfloor + 1}$.

Source: derived here, with its proof. -/
theorem certifiedGap_const (L c : ℝ) (hL : 0 < L) (x : ℕ → ℝ)
    (hx : IsPiyavskiiRun L (fun _ => c) x) (n : ℕ) (hn : 2 ≤ n) :
    certifiedGap L (fun _ => c) x n = L / 2 ^ (Nat.log 2 (n - 1) + 1) := by
  have hinv : DyadicInv x n := by
    induction n, hn using Nat.le_induction with
    | base => exact dyadicInv_two x hx.1 hx.2.1
    | succ m hm ih => exact dyadicInv_succ L c hL x hx hm ih
  obtain ⟨hup, z, hz, hzlow⟩ := dyadicInv_bounds L c hL x hn hinv
  have hsup : sSup (envelope L (fun _ => c) x n '' Icc 0 1) =
      c + L / 2 ^ (Nat.log 2 (n - 1) + 1) := by
    refine IsGreatest.csSup_eq ⟨⟨z, hz, le_antisymm (hup z hz) hzlow⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hup y hy
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  unfold certifiedGap
  rw [hsup, ciSup_const]
  ring

end Cslib.MachineLearning.OptimisticOptimization.PiyavskiiShubert
