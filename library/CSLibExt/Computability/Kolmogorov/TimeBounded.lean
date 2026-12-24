/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Log
import CSLibExt.Computability.Machines.Turing.MultiTape.CodeCompleteness

/-!
# Time-bounded Kolmogorov complexity and Levin's Kt

* `Cslib.Kolmogorov.timeBoundedK`: the time-bounded Kolmogorov complexity $K^t$.
* `Cslib.Kolmogorov.levinKt`: Levin's complexity $Kt$.
* `Cslib.Kolmogorov.machineK`: the unbounded complexity $K_U$ of the same machine.
* `Cslib.Kolmogorov.timeBoundedKGiven`, `Cslib.Kolmogorov.levinKtGiven`: the conditional
  versions.
* `Cslib.Kolmogorov.machineK_le_timeBoundedK`, `Cslib.Kolmogorov.timeBoundedK_antitone`,
  `Cslib.Kolmogorov.machineK_le_levinKt`: $K_U \le K^t$, $K^t$ is antitone in $t$, and
  $K_U \le Kt$.
* `Cslib.Kolmogorov.exists_K_le_machineK`, `Cslib.Kolmogorov.exists_K_le_timeBoundedK`,
  `Cslib.Kolmogorov.exists_K_le_levinKt`: $K \le K_U + O(1)$, $K \le K^t + O(1)$ and
  $K \le Kt + O(1)$ for a machine with finitely many states.

## Conventions

The machine $U$ is a parameter: a multi-tape Turing machine of CSLib's model (a read-only input
tape, work tapes and a write-only output tape) over the binary alphabet. The definitions apply to
every such machine; the repository page fixes a universal one. Complexities take values in
`ℕ∞`, where the infimum of the empty set is `⊤`. The auxiliary input $y$ of the conditional
versions is written on the input tape ahead of the program $p$, as `pairDescribe y p`.
-/

public section

set_option autoImplicit false

namespace Cslib.Kolmogorov

open _root_.Turing

variable {k : ℕ} {State : Type*}

/-- **Complexity relative to a machine.** Let $U$ be a multi-tape Turing machine over the binary
alphabet. For a binary string $x$, the complexity $K_U(x)$ is the least length $|p|$ of a binary
string $p$ on which the run of $U$ halts with $x$ written on its output tape, and
$K_U(x) = \infty$ when there is no such $p$. The repository page fixes a universal machine $U$; the
definition does not require $U$ to be universal.

Source: as defined on the repository page [Time-bounded Kolmogorov complexity K^t and Levin's
Kt](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/kolmogorov-complexity/time-bounded-kolmogorov-complexity/time-bounded-kolmogorov-complexity-and-levin-kt.md),
which gives no full reference for the works it credits and credits M. Li and P. Vitányi, *An
Introduction to Kolmogorov Complexity and Its Applications*, 4th ed., Springer, 2019 (not read;
unverified), L. A. Levin, *Universal Sequential Search Problems*, Problems of Information
Transmission 9(3), 1973 (not read; unverified), K.-I. Ko, *On the Complexity of Learning Minimum
Time-Bounded Turing Machines*, SIAM Journal on Computing 20(5), 1991 (not read; unverified), and
S. Hirahara, *Non-Black-Box Worst-Case to Average-Case Reductions within NP*, FOCS 2018 (not
read; unverified). -/
noncomputable def machineK (U : MultiTapeTM k Bool State) (x : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : U.Computes p x), (p.length : ℕ∞)

/-- **Time-bounded Kolmogorov complexity.** Let $U$ be a multi-tape Turing machine over the binary
alphabet and let $t : \mathbb{N} \to \mathbb{N}$. For a binary string $x$, the time-bounded
Kolmogorov complexity $K^t(x)$ is the least length $|p|$ of a binary string $p$ that makes $U$
output $x$ within $t(|x|)$ steps, that is, such that the run of $U$ on the input $p$ has halted
after $t(|x|)$ steps with $x$ written on its output tape; $K^t(x) = \infty$ when there is no such
$p$. When $t(|x|) = 0$ no program qualifies, since a run starts in a state that is not halted. The
repository page fixes a universal machine $U$; the definition does not require $U$ to be universal.

Source: as defined on the repository page [Time-bounded Kolmogorov complexity K^t and Levin's
Kt](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/kolmogorov-complexity/time-bounded-kolmogorov-complexity/time-bounded-kolmogorov-complexity-and-levin-kt.md),
which gives no full reference for the works it credits and credits M. Li and P. Vitányi, *An
Introduction to Kolmogorov Complexity and Its Applications*, 4th ed., Springer, 2019 (not read;
unverified), L. A. Levin, *Universal Sequential Search Problems*, Problems of Information
Transmission 9(3), 1973 (not read; unverified), K.-I. Ko, *On the Complexity of Learning Minimum
Time-Bounded Turing Machines*, SIAM Journal on Computing 20(5), 1991 (not read; unverified), and
S. Hirahara, *Non-Black-Box Worst-Case to Average-Case Reductions within NP*, FOCS 2018 (not
read; unverified). -/
noncomputable def timeBoundedK (U : MultiTapeTM k Bool State) (t : ℕ → ℕ) (x : List Bool) :
    ℕ∞ :=
  ⨅ (p : List Bool) (_ : U.Computes p x ∧ U.RunsInTime p (t x.length)), (p.length : ℕ∞)

/-- **Levin's complexity Kt.** Let $U$ be a multi-tape Turing machine over the binary alphabet.
For a binary string $x$, Levin's complexity $Kt(x)$ is the least value of
$|p| + \lceil \log_2 \tau \rceil$ over binary strings $p$ and natural numbers $\tau \ge 1$ such
that $p$ makes $U$ output $x$ within $\tau$ steps, that is, such that the run of $U$ on the input
$p$ has halted after $\tau$ steps with $x$ written on its output tape; $Kt(x) = \infty$ when there
is no such pair. The repository page fixes a universal machine $U$; the definition does not require
$U$ to be universal.

Source: as defined on the repository page [Time-bounded Kolmogorov complexity K^t and Levin's
Kt](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/kolmogorov-complexity/time-bounded-kolmogorov-complexity/time-bounded-kolmogorov-complexity-and-levin-kt.md),
which gives no full reference for the works it credits and credits M. Li and P. Vitányi, *An
Introduction to Kolmogorov Complexity and Its Applications*, 4th ed., Springer, 2019 (not read;
unverified), L. A. Levin, *Universal Sequential Search Problems*, Problems of Information
Transmission 9(3), 1973 (not read; unverified), K.-I. Ko, *On the Complexity of Learning Minimum
Time-Bounded Turing Machines*, SIAM Journal on Computing 20(5), 1991 (not read; unverified), and
S. Hirahara, *Non-Black-Box Worst-Case to Average-Case Reductions within NP*, FOCS 2018 (not
read; unverified). -/
noncomputable def levinKt (U : MultiTapeTM k Bool State) (x : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (τ : ℕ) (_ : 1 ≤ τ) (_ : U.Computes p x ∧ U.RunsInTime p τ),
    ((p.length + Nat.clog 2 τ : ℕ) : ℕ∞)

/-- **Conditional time-bounded Kolmogorov complexity.** Let $U$ be a multi-tape Turing machine
over the binary alphabet and let $t : \mathbb{N} \to \mathbb{N}$. For binary strings $x$ and $y$,
the complexity $K^t(x \mid y)$ is the least length $|p|$ of a binary string $p$ such that the run
of $U$ on the input $1^{|y|} 0 y p$, which gives $y$ to the machine ahead of the program, has
halted after $t(|x|)$ steps with $x$ written on its output tape; $K^t(x \mid y) = \infty$ when
there is no such $p$. When $t(|x|) = 0$ no program qualifies, since a run starts in a state that is
not halted. The page leaves open how $y$ is given to the machine. The repository page
fixes a universal machine $U$; the definition does not require $U$ to be universal.

Source: as defined on the repository page [Time-bounded Kolmogorov complexity K^t and Levin's
Kt](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/kolmogorov-complexity/time-bounded-kolmogorov-complexity/time-bounded-kolmogorov-complexity-and-levin-kt.md),
which gives no full reference for the works it credits and credits M. Li and P. Vitányi, *An
Introduction to Kolmogorov Complexity and Its Applications*, 4th ed., Springer, 2019 (not read;
unverified), L. A. Levin, *Universal Sequential Search Problems*, Problems of Information
Transmission 9(3), 1973 (not read; unverified), K.-I. Ko, *On the Complexity of Learning Minimum
Time-Bounded Turing Machines*, SIAM Journal on Computing 20(5), 1991 (not read; unverified), and
S. Hirahara, *Non-Black-Box Worst-Case to Average-Case Reductions within NP*, FOCS 2018 (not
read; unverified). -/
noncomputable def timeBoundedKGiven (U : MultiTapeTM k Bool State) (t : ℕ → ℕ)
    (x y : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : U.Computes (pairDescribe y p) x ∧
      U.RunsInTime (pairDescribe y p) (t x.length)), (p.length : ℕ∞)

/-- **Conditional Levin complexity.** Let $U$ be a multi-tape Turing machine over the binary
alphabet. For binary strings $x$ and $y$, the complexity $Kt(x \mid y)$ is the least value of
$|p| + \lceil \log_2 \tau \rceil$ over binary strings $p$ and natural numbers $\tau \ge 1$ such
that the run of $U$ on the input $1^{|y|} 0 y p$, which gives $y$ to the machine ahead of the
program, has halted after $\tau$ steps with $x$ written on its output tape;
$Kt(x \mid y) = \infty$ when there is no such pair. The page leaves open how $y$ is given to the
machine. The repository page fixes a universal machine $U$; the definition does not require $U$ to
be universal.

Source: as defined on the repository page [Time-bounded Kolmogorov complexity K^t and Levin's
Kt](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/kolmogorov-complexity/time-bounded-kolmogorov-complexity/time-bounded-kolmogorov-complexity-and-levin-kt.md),
which gives no full reference for the works it credits and credits M. Li and P. Vitányi, *An
Introduction to Kolmogorov Complexity and Its Applications*, 4th ed., Springer, 2019 (not read;
unverified), L. A. Levin, *Universal Sequential Search Problems*, Problems of Information
Transmission 9(3), 1973 (not read; unverified), K.-I. Ko, *On the Complexity of Learning Minimum
Time-Bounded Turing Machines*, SIAM Journal on Computing 20(5), 1991 (not read; unverified), and
S. Hirahara, *Non-Black-Box Worst-Case to Average-Case Reductions within NP*, FOCS 2018 (not
read; unverified). -/
noncomputable def levinKtGiven (U : MultiTapeTM k Bool State) (x y : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (τ : ℕ) (_ : 1 ≤ τ) (_ : U.Computes (pairDescribe y p) x ∧
      U.RunsInTime (pairDescribe y p) τ),
    ((p.length + Nat.clog 2 τ : ℕ) : ℕ∞)

/-- **Halting with an output within a time bound.** Let $U$ be a multi-tape Turing machine over
the binary alphabet, let $p$ and $x$ be binary strings and let $\tau$ be a natural number. The run
of $U$ on the input $p$ halts with $x$ written on its output tape and runs within $\tau$ steps
exactly when it has halted after $\tau$ steps with $x$ written on its output tape.

This combines `Cslib.Turing.MultiTapeTM.runsInTime_iff_halted` with
`Cslib.Turing.MultiTapeTM.computes_unique`.

Source: derived here. -/
theorem computes_and_runsInTime_iff {U : MultiTapeTM k Bool State} {p x : List Bool} {τ : ℕ} :
    U.Computes p x ∧ U.RunsInTime p τ ↔
      (U.runFrom (U.initCfg p) τ).Halted ∧ (U.runFrom (U.initCfg p) τ).output = x := by
  rw [Cslib.Turing.MultiTapeTM.runsInTime_iff_halted]
  constructor
  · rintro ⟨hc, hτ⟩
    exact ⟨hτ, Cslib.Turing.MultiTapeTM.computes_unique ⟨τ, hτ, rfl⟩ hc⟩
  · rintro ⟨hτ, ho⟩
    exact ⟨⟨τ, hτ, ho⟩, hτ⟩

/-- **Unfolding the complexity relative to a machine.** Let $U$ be a multi-tape Turing machine
over the binary alphabet and let $x$ be a binary string. Then $K_U(x)$ is the infimum, in
$\mathbb{N} \cup \{\infty\}$, of the lengths $|p|$ of the binary strings $p$ on which the run of $U$
halts with $x$ written on its output tape.

Source: derived here. -/
theorem machineK_eq (U : MultiTapeTM k Bool State) (x : List Bool) :
    machineK U x = ⨅ (p : List Bool) (_ : U.Computes p x), (p.length : ℕ∞) := by
  rw [machineK]

/-- **Unfolding the time-bounded complexity.** Let $U$ be a multi-tape Turing machine over the
binary alphabet, let $t : \mathbb{N} \to \mathbb{N}$ and let $x$ be a binary string. Then
$K^t(x)$ is the infimum, in $\mathbb{N} \cup \{\infty\}$, of the lengths $|p|$ of the binary
strings $p$ that make $U$ output $x$ within $t(|x|)$ steps.

Source: derived here. -/
theorem timeBoundedK_eq (U : MultiTapeTM k Bool State) (t : ℕ → ℕ) (x : List Bool) :
    timeBoundedK U t x =
      ⨅ (p : List Bool) (_ : U.Computes p x ∧ U.RunsInTime p (t x.length)), (p.length : ℕ∞) := by
  rw [timeBoundedK]

/-- **Unfolding Levin's complexity.** Let $U$ be a multi-tape Turing machine over the binary
alphabet and let $x$ be a binary string. Then $Kt(x)$ is the infimum, in
$\mathbb{N} \cup \{\infty\}$, of $|p| + \lceil \log_2 \tau \rceil$ over the binary strings $p$ and
the natural numbers $\tau \ge 1$ such that $p$ makes $U$ output $x$ within $\tau$ steps.

Source: derived here. -/
theorem levinKt_eq (U : MultiTapeTM k Bool State) (x : List Bool) :
    levinKt U x = ⨅ (p : List Bool) (τ : ℕ) (_ : 1 ≤ τ) (_ : U.Computes p x ∧ U.RunsInTime p τ),
      ((p.length + Nat.clog 2 τ : ℕ) : ℕ∞) := by
  rw [levinKt]

/-- **Unfolding the conditional time-bounded complexity.** Let $U$ be a multi-tape Turing machine
over the binary alphabet, let $t : \mathbb{N} \to \mathbb{N}$ and let $x$ and $y$ be binary strings.
Then $K^t(x \mid y)$ is the infimum, in $\mathbb{N} \cup \{\infty\}$, of the lengths $|p|$ of the
binary strings $p$ such that the input $1^{|y|} 0 y p$ makes $U$ output $x$ within $t(|x|)$ steps.

Source: derived here. -/
theorem timeBoundedKGiven_eq (U : MultiTapeTM k Bool State) (t : ℕ → ℕ) (x y : List Bool) :
    timeBoundedKGiven U t x y =
      ⨅ (p : List Bool) (_ : U.Computes (pairDescribe y p) x ∧
          U.RunsInTime (pairDescribe y p) (t x.length)),
        (p.length : ℕ∞) := by
  rw [timeBoundedKGiven]

/-- **Unfolding the conditional Levin complexity.** Let $U$ be a multi-tape Turing machine over
the binary alphabet and let $x$ and $y$ be binary strings. Then $Kt(x \mid y)$ is the infimum, in
$\mathbb{N} \cup \{\infty\}$, of $|p| + \lceil \log_2 \tau \rceil$ over the binary strings $p$ and
the natural numbers $\tau \ge 1$ such that the input $1^{|y|} 0 y p$ makes $U$ output $x$ within
$\tau$ steps.

Source: derived here. -/
theorem levinKtGiven_eq (U : MultiTapeTM k Bool State) (x y : List Bool) :
    levinKtGiven U x y =
      ⨅ (p : List Bool) (τ : ℕ) (_ : 1 ≤ τ) (_ : U.Computes (pairDescribe y p) x ∧
          U.RunsInTime (pairDescribe y p) τ),
        ((p.length + Nat.clog 2 τ : ℕ) : ℕ∞) := by
  rw [levinKtGiven]

/-- **The unbounded complexity is at most the time-bounded one.** Let $U$ be a multi-tape Turing
machine over the binary alphabet and let $t : \mathbb{N} \to \mathbb{N}$. For every binary string
$x$, $K_U(x) \le K^t(x)$, where $K_U$ is the complexity relative to $U$ and $K^t$ the
time-bounded Kolmogorov complexity relative to $U$.

Source: as stated on the repository page [Time-bounded Kolmogorov complexity K^t and Levin's
Kt](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/kolmogorov-complexity/time-bounded-kolmogorov-complexity/time-bounded-kolmogorov-complexity-and-levin-kt.md),
which gives no full reference for the works it credits and credits M. Li and P. Vitányi, *An
Introduction to Kolmogorov Complexity and Its Applications*, 4th ed., Springer, 2019 (not read;
unverified), L. A. Levin, *Universal Sequential Search Problems*, Problems of Information
Transmission 9(3), 1973 (not read; unverified), K.-I. Ko, *On the Complexity of Learning Minimum
Time-Bounded Turing Machines*, SIAM Journal on Computing 20(5), 1991 (not read; unverified), and
S. Hirahara, *Non-Black-Box Worst-Case to Average-Case Reductions within NP*, FOCS 2018 (not
read; unverified). -/
theorem machineK_le_timeBoundedK (U : MultiTapeTM k Bool State) (t : ℕ → ℕ) (x : List Bool) :
    machineK U x ≤ timeBoundedK U t x :=
  le_iInf₂ fun p hp ↦ iInf₂_le p hp.1

/-- **Time-bounded complexity is antitone in the time bound.** Let $U$ be a multi-tape Turing
machine over the binary alphabet and let $x$ be a binary string. If
$t, t' : \mathbb{N} \to \mathbb{N}$ satisfy $t(n) \le t'(n)$ for every $n$, then
$K^{t'}(x) \le K^t(x)$, where $K^t$ is the time-bounded Kolmogorov complexity relative to $U$.

Source: as stated on the repository page [Time-bounded Kolmogorov complexity K^t and Levin's
Kt](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/kolmogorov-complexity/time-bounded-kolmogorov-complexity/time-bounded-kolmogorov-complexity-and-levin-kt.md),
which gives no full reference for the works it credits and credits M. Li and P. Vitányi, *An
Introduction to Kolmogorov Complexity and Its Applications*, 4th ed., Springer, 2019 (not read;
unverified), L. A. Levin, *Universal Sequential Search Problems*, Problems of Information
Transmission 9(3), 1973 (not read; unverified), K.-I. Ko, *On the Complexity of Learning Minimum
Time-Bounded Turing Machines*, SIAM Journal on Computing 20(5), 1991 (not read; unverified), and
S. Hirahara, *Non-Black-Box Worst-Case to Average-Case Reductions within NP*, FOCS 2018 (not
read; unverified). -/
theorem timeBoundedK_antitone (U : MultiTapeTM k Bool State) (x : List Bool) :
    Antitone fun t : ℕ → ℕ ↦ timeBoundedK U t x := by
  intro t t' htt'
  exact le_iInf₂ fun p hp ↦ iInf₂_le p ⟨hp.1, hp.2.mono (htt' x.length)⟩

/-- **The unbounded complexity is at most Levin's complexity.** Let $U$ be a multi-tape Turing
machine over the binary alphabet. For every binary string $x$, $K_U(x) \le Kt(x)$, where $K_U$ is
the complexity relative to $U$ and $Kt$ is Levin's complexity relative to $U$.

Source: as stated on the repository page [Time-bounded Kolmogorov complexity K^t and Levin's
Kt](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/kolmogorov-complexity/time-bounded-kolmogorov-complexity/time-bounded-kolmogorov-complexity-and-levin-kt.md),
which gives no full reference for the works it credits and credits M. Li and P. Vitányi, *An
Introduction to Kolmogorov Complexity and Its Applications*, 4th ed., Springer, 2019 (not read;
unverified), L. A. Levin, *Universal Sequential Search Problems*, Problems of Information
Transmission 9(3), 1973 (not read; unverified), K.-I. Ko, *On the Complexity of Learning Minimum
Time-Bounded Turing Machines*, SIAM Journal on Computing 20(5), 1991 (not read; unverified), and
S. Hirahara, *Non-Black-Box Worst-Case to Average-Case Reductions within NP*, FOCS 2018 (not
read; unverified). -/
theorem machineK_le_levinKt (U : MultiTapeTM k Bool State) (x : List Bool) :
    machineK U x ≤ levinKt U x :=
  le_iInf fun p ↦ le_iInf fun τ ↦ le_iInf fun _ ↦ le_iInf fun hp ↦
    (iInf₂_le p hp.1).trans (by exact_mod_cast Nat.le_add_right _ _)

/-- **Kolmogorov complexity is at most the complexity relative to a machine, up to a constant.**
Let $U$ be a multi-tape Turing machine over the binary alphabet with finitely many states. There
is a natural number $c$ such that every binary string $x$ satisfies $K(x) \le K_U(x) + c$, where
$K$ is the Kolmogorov complexity of the universal description method and $K_U$ is the complexity
relative to $U$.

Source: as stated on the repository page [Time-bounded Kolmogorov complexity K^t and Levin's
Kt](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/kolmogorov-complexity/time-bounded-kolmogorov-complexity/time-bounded-kolmogorov-complexity-and-levin-kt.md),
which gives no full reference for the works it credits and credits M. Li and P. Vitányi, *An
Introduction to Kolmogorov Complexity and Its Applications*, 4th ed., Springer, 2019 (not read;
unverified), L. A. Levin, *Universal Sequential Search Problems*, Problems of Information
Transmission 9(3), 1973 (not read; unverified), K.-I. Ko, *On the Complexity of Learning Minimum
Time-Bounded Turing Machines*, SIAM Journal on Computing 20(5), 1991 (not read; unverified), and
S. Hirahara, *Non-Black-Box Worst-Case to Average-Case Reductions within NP*, FOCS 2018 (not
read; unverified). -/
theorem exists_K_le_machineK [Finite State] (U : MultiTapeTM k Bool State) :
    ∃ c : ℕ, ∀ x : List Bool, (K x : ℕ∞) ≤ machineK U x + c := by
  -- `U` is a relabelled code, whose clocked evaluator makes its outputs partial recursive
  obtain ⟨code, e, -, hrel⟩ := Cslib.Turing.MultiTapeTM.Code.exists_code_isRelabelling U
  have hD : Partrec fun p : List Bool ↦ Nat.rfindOpt fun T ↦ code.evalSteps p T :=
    Partrec.rfindOpt (Cslib.Turing.MultiTapeTM.Code.primrec_evalSteps.comp
      (Primrec.pair (Primrec.const code) Primrec.id)).to_comp
  obtain ⟨c, hc⟩ := exists_K_le_of_partrec hD
  refine ⟨c, fun x ↦ ?_⟩
  rw [← tsub_le_iff_right]
  refine le_iInf₂ fun p hp ↦ tsub_le_iff_right.2 ?_
  have hcode := (Cslib.Turing.MultiTapeTM.IsRelabelling.computes_iff hrel).2 hp
  obtain ⟨T, hT⟩ := (code.computes_iff_exists_evalSteps p x).1 hcode
  have hx : x ∈ Nat.rfindOpt fun T ↦ code.evalSteps p T :=
    (Nat.rfindOpt_mono fun hmn ha ↦ code.evalSteps_mono ha hmn).2 ⟨T, hT⟩
  exact_mod_cast hc x p hx

/-- **Kolmogorov complexity is at most the time-bounded complexity, up to a constant.** Let $U$
be a multi-tape Turing machine over the binary alphabet with finitely many states. There is a
natural number $c$ such that $K(x) \le K^t(x) + c$ for every binary string $x$ and every
$t : \mathbb{N} \to \mathbb{N}$, where $K$ is the Kolmogorov complexity of the universal
description method and $K^t$ is the time-bounded Kolmogorov complexity relative to $U$.

Source: as stated on the repository page [Time-bounded Kolmogorov complexity K^t and Levin's
Kt](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/kolmogorov-complexity/time-bounded-kolmogorov-complexity/time-bounded-kolmogorov-complexity-and-levin-kt.md),
which gives no full reference for the works it credits and credits M. Li and P. Vitányi, *An
Introduction to Kolmogorov Complexity and Its Applications*, 4th ed., Springer, 2019 (not read;
unverified), L. A. Levin, *Universal Sequential Search Problems*, Problems of Information
Transmission 9(3), 1973 (not read; unverified), K.-I. Ko, *On the Complexity of Learning Minimum
Time-Bounded Turing Machines*, SIAM Journal on Computing 20(5), 1991 (not read; unverified), and
S. Hirahara, *Non-Black-Box Worst-Case to Average-Case Reductions within NP*, FOCS 2018 (not
read; unverified). -/
theorem exists_K_le_timeBoundedK [Finite State] (U : MultiTapeTM k Bool State) :
    ∃ c : ℕ, ∀ (t : ℕ → ℕ) (x : List Bool), (K x : ℕ∞) ≤ timeBoundedK U t x + c := by
  obtain ⟨c, hc⟩ := exists_K_le_machineK U
  exact ⟨c, fun t x ↦ (hc x).trans (add_le_add (machineK_le_timeBoundedK U t x) le_rfl)⟩

/-- **Kolmogorov complexity is at most Levin's complexity, up to a constant.** Let $U$ be a
multi-tape Turing machine over the binary alphabet with finitely many states. There is a natural
number $c$ such that every binary string $x$ satisfies $K(x) \le Kt(x) + c$, where $K$ is the
Kolmogorov complexity of the universal description method and $Kt$ is Levin's complexity
relative to $U$.

Source: as stated on the repository page [Time-bounded Kolmogorov complexity K^t and Levin's
Kt](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/kolmogorov-complexity/time-bounded-kolmogorov-complexity/time-bounded-kolmogorov-complexity-and-levin-kt.md),
which gives no full reference for the works it credits and credits M. Li and P. Vitányi, *An
Introduction to Kolmogorov Complexity and Its Applications*, 4th ed., Springer, 2019 (not read;
unverified), L. A. Levin, *Universal Sequential Search Problems*, Problems of Information
Transmission 9(3), 1973 (not read; unverified), K.-I. Ko, *On the Complexity of Learning Minimum
Time-Bounded Turing Machines*, SIAM Journal on Computing 20(5), 1991 (not read; unverified), and
S. Hirahara, *Non-Black-Box Worst-Case to Average-Case Reductions within NP*, FOCS 2018 (not
read; unverified). -/
theorem exists_K_le_levinKt [Finite State] (U : MultiTapeTM k Bool State) :
    ∃ c : ℕ, ∀ x : List Bool, (K x : ℕ∞) ≤ levinKt U x + c := by
  obtain ⟨c, hc⟩ := exists_K_le_machineK U
  exact ⟨c, fun x ↦ (hc x).trans (add_le_add (machineK_le_levinKt U x) le_rfl)⟩

end Cslib.Kolmogorov
