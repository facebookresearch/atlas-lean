/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.ProbabilisticProgram

/-!
# Nielson's calculus for run-time bounds

Deterministic programs are the programs of `Cslib.IMP.ProbabilisticProgram` built from skip,
assignments, sequential composition, conditionals and loops whose assignment distributions and
guards are point masses in every state. This file defines them, a step-counting big-step semantics
with one step for each executed skip or assignment and none for a guard evaluation, validity of
correctness properties $\{P\}\, C\, \{E \Downarrow Q\}$ whose run-time bound $E$ holds up to a
constant factor, Nielson's inference system for these properties, and the Hoare calculus for
total correctness that remains when the run-time parts of that system are deleted.

## Main definitions

* `Cslib.IMP.ProbabilisticProgram.IsDeterministic`: deterministic programs.
* `Cslib.IMP.NielsonRunTime.TimedBigStep`: terminating runs with their numbers of steps.
* `Cslib.IMP.NielsonRunTime.Valid`: validity of a correctness property with a run-time bound.
* `Cslib.IMP.NielsonRunTime.Derivable`: derivability in Nielson's inference system.
* `Cslib.IMP.NielsonRunTime.TotalDerivable`: derivability in the total-correctness calculus.

## Implementation notes

Assertions and run-time expressions are given by their meanings. An assertion is a predicate on a
program state and a logical context, an element of a type `L` that gives values to the logical
variables in scope, and a run-time expression maps program states to natural numbers. A rule
that uses fresh logical variables (the variable $u$ of the sequence and loop rules, and the loop
index $z$) states its premise over the context extended by one natural-number component for each
of them: these variables are fresh by construction, and the premise is one derivation for all of
their values. Validity takes one constant factor for all program states and logical contexts,
the values of these variables included. Inside a rule, a deterministic assignment or guard is the
point mass at the value of a map from states to values or to truth values.

The step-counting semantics and validity are defined for all probabilistic programs. The
semantics has no rule for the empty program, `halt` or a choice, and it evaluates an assignment or
a guard only in states where its distribution is a point mass.

## References

* [B. L. Kaminski, J.-P. Katoen, C. Matheja and F. Olmedo, *Weakest Precondition Reasoning for
  Expected Run-Times of Probabilistic Programs* (§6 and Fig. 4, pp. 20–22; App. A.8,
  pp. 49–54)][kaminski2017weakestv2], whose Figure 4 takes the inference system from
  H. R. Nielson and F. Nielson, *Semantics with Applications: An Appetizer*, Springer, 2007
  (not read; unverified).
* [M. P. L. Haslbeck and T. Nipkow, *Hoare Logics for Time Bounds: A Study in Meta Theory*
  (§3.1 and Fig. 1, pp. 156–158)][haslbeck2018hoare], for assertions over logical variables and
  validity with one constant factor for all of their values.
-/

@[expose] public section

namespace Cslib.IMP

namespace ProbabilisticProgram

/-- **Deterministic programs.** Let $\mathcal V$ be a type of program variables and $\mathcal D$ a
type of values. A program state is a map $\sigma \colon \mathcal V \to \mathcal D$. A probabilistic
program over $\mathcal V$ and $\mathcal D$ is built from $\mathtt{empty}$, $\mathtt{skip}$,
$\mathtt{halt}$, assignments $x :\approx \mu$ of a program variable $x$, where $\mu$ sends every
program state to a discrete probability distribution on $\mathcal D$, sequential compositions
$C_1; C_2$, binary choices $\{C_1\} \,\square\, \{C_2\}$, conditionals
$\mathbf{if}\ (\xi)\ \{C_1\}\ \mathbf{else}\ \{C_2\}$ and loops $\mathbf{while}\ (\xi)\ \{C\}$,
where the guard $\xi$ sends every program state to a discrete probability distribution on the truth
values. A Dirac distribution is a distribution that puts mass $1$ on a single point. Such a program
is *deterministic* when it is

* $\mathtt{skip}$,
* an assignment $x :\approx \mu$ such that $\mu(\sigma)$ is a Dirac distribution for every
  program state $\sigma$,
* a sequential composition $C_1; C_2$ of deterministic programs $C_1$ and $C_2$,
* a conditional $\mathbf{if}\ (\xi)\ \{C_1\}\ \mathbf{else}\ \{C_2\}$ such that $\xi(\sigma)$ is a
  Dirac distribution for every program state $\sigma$ and $C_1$ and $C_2$ are deterministic, or
* a loop $\mathbf{while}\ (\xi)\ \{C\}$ such that $\xi(\sigma)$ is a Dirac distribution for every
  program state $\sigma$ and $C$ is deterministic.

A program of any other form, such as $\mathtt{empty}$, $\mathtt{halt}$ or a binary choice, is not
deterministic.

Source: [Kaminski, Katoen, Matheja and Olmedo, *Weakest Precondition Reasoning for Expected
Run-Times of Probabilistic Programs* (§6, p. 20)][kaminski2017weakestv2]. -/
def IsDeterministic {Var Val : Type*} : ProbabilisticProgram Var Val → Prop
  | .skip => True
  | .assign _ distribution => ∀ σ, ∃ v, distribution σ = PMF.pure v
  | .seq first second => first.IsDeterministic ∧ second.IsDeterministic
  | .ite guard thenBranch elseBranch =>
      (∀ σ, ∃ b, guard σ = PMF.pure b) ∧ thenBranch.IsDeterministic ∧
        elseBranch.IsDeterministic
  | .while guard body => (∀ σ, ∃ b, guard σ = PMF.pure b) ∧ body.IsDeterministic
  | .empty | .halt | .choice .. => False

end ProbabilisticProgram

namespace NielsonRunTime

universe w

/-- **Step-counting semantics of Nielson's calculus.** Let $\mathcal V$ be a type of program
variables with decidable equality and $\mathcal D$ a type of values. A program state is a map
$\sigma \colon \mathcal V \to \mathcal D$, the state $\sigma[x \mapsto v]$ sends the program
variable $x$ to the value $v$ and agrees with $\sigma$ elsewhere, and $\delta_a$ is the Dirac
distribution at $a$, which puts mass $1$ on $a$. A probabilistic program over $\mathcal V$ and
$\mathcal D$ is built from $\mathtt{empty}$, $\mathtt{skip}$, $\mathtt{halt}$, assignments
$x :\approx \mu$, sequential compositions, binary choices, conditionals and loops, where $\mu$ maps
program states to discrete probability distributions on $\mathcal D$ and each guard maps program
states to discrete probability distributions on the truth values. The relation between probabilistic
programs $C$, program states $\sigma$ and $\tau$ and natural numbers $n$ that says that $C$ runs
from $\sigma$ to $\tau$ in $n$ steps is the least relation closed under the following rules, for all
probabilistic programs $C$, $C_1$, $C_2$, program states $\sigma$, $\tau$, $\rho$, natural numbers
$m$ and $n$, program variables $x$, values $v$, maps $\mu$ from program states to probability
distributions on $\mathcal D$ and maps $\xi$ from program states to probability distributions on the
truth values.

* $\mathtt{skip}$ runs from $\sigma$ to $\sigma$ in $1$ step.
* If $\mu(\sigma) = \delta_v$, the assignment $x :\approx \mu$ runs from $\sigma$ to
  $\sigma[x \mapsto v]$ in $1$ step.
* If $C_1$ runs from $\sigma$ to $\tau$ in $m$ steps and $C_2$ runs from $\tau$ to $\rho$ in $n$
  steps, then $C_1; C_2$ runs from $\sigma$ to $\rho$ in $m + n$ steps.
* If $\xi(\sigma) = \delta_{\mathrm{true}}$ and $C_1$ runs from $\sigma$ to $\tau$ in $n$ steps,
  then $\mathbf{if}\ (\xi)\ \{C_1\}\ \mathbf{else}\ \{C_2\}$ runs from $\sigma$ to $\tau$ in $n$
  steps. The same holds with $\delta_{\mathrm{false}}$ and $C_2$ in place of
  $\delta_{\mathrm{true}}$ and $C_1$.
* If $\xi(\sigma) = \delta_{\mathrm{false}}$, then $\mathbf{while}\ (\xi)\ \{C\}$ runs from
  $\sigma$ to $\sigma$ in $0$ steps.
* If $\xi(\sigma) = \delta_{\mathrm{true}}$, $C$ runs from $\sigma$ to $\tau$ in $m$ steps and
  $\mathbf{while}\ (\xi)\ \{C\}$ runs from $\tau$ to $\rho$ in $n$ steps, then
  $\mathbf{while}\ (\xi)\ \{C\}$ runs from $\sigma$ to $\rho$ in $m + n$ steps.

Source: derived here, after [Kaminski, Katoen, Matheja and Olmedo, *Weakest Precondition
Reasoning for Expected Run-Times of Probabilistic Programs* (§6, p. 21)][kaminski2017weakestv2]
(the cost of each command). -/
inductive TimedBigStep {Var Val : Type*} [DecidableEq Var] :
    ProbabilisticProgram Var Val → (Var → Val) → ℕ → (Var → Val) → Prop where
  | skip (σ : Var → Val) : TimedBigStep .skip σ 1 σ
  | assign {x : Var} {μ : (Var → Val) → PMF Val} {σ : Var → Val} {v : Val}
      (hvalue : μ σ = PMF.pure v) :
      TimedBigStep (.assign x μ) σ 1 (Function.update σ x v)
  | seq {C₁ C₂ : ProbabilisticProgram Var Val} {σ τ ρ : Var → Val} {m n : ℕ}
      (hfirst : TimedBigStep C₁ σ m τ) (hsecond : TimedBigStep C₂ τ n ρ) :
      TimedBigStep (.seq C₁ C₂) σ (m + n) ρ
  | iteTrue {ξ : (Var → Val) → PMF Bool} {C₁ C₂ : ProbabilisticProgram Var Val}
      {σ τ : Var → Val} {n : ℕ} (hguard : ξ σ = PMF.pure true)
      (hbranch : TimedBigStep C₁ σ n τ) :
      TimedBigStep (.ite ξ C₁ C₂) σ n τ
  | iteFalse {ξ : (Var → Val) → PMF Bool} {C₁ C₂ : ProbabilisticProgram Var Val}
      {σ τ : Var → Val} {n : ℕ} (hguard : ξ σ = PMF.pure false)
      (hbranch : TimedBigStep C₂ σ n τ) :
      TimedBigStep (.ite ξ C₁ C₂) σ n τ
  | whileFalse {ξ : (Var → Val) → PMF Bool} {C : ProbabilisticProgram Var Val}
      {σ : Var → Val} (hguard : ξ σ = PMF.pure false) :
      TimedBigStep (.while ξ C) σ 0 σ
  | whileTrue {ξ : (Var → Val) → PMF Bool} {C : ProbabilisticProgram Var Val}
      {σ τ ρ : Var → Val} {m n : ℕ} (hguard : ξ σ = PMF.pure true)
      (hbody : TimedBigStep C σ m τ) (hrest : TimedBigStep (.while ξ C) τ n ρ) :
      TimedBigStep (.while ξ C) σ (m + n) ρ

/-- **Validity of a correctness property with a run-time bound.** Let $\mathcal V$ be a type of
program variables with decidable equality, $\mathcal D$ a type of values and $L$ a type of logical
contexts, whose elements give values to the logical variables. A program state is a map
$\sigma \colon \mathcal V \to \mathcal D$, an assertion is a predicate on pairs $(\sigma, \ell)$ of
a program state $\sigma$ and a logical context $\ell \in L$, and a run-time expression is a map from
program states to $\mathbb N$. A probabilistic program over $\mathcal V$ and $\mathcal D$ is built
from $\mathtt{empty}$, $\mathtt{skip}$, $\mathtt{halt}$, assignments $x :\approx \mu$, sequential
compositions, binary choices, conditionals and loops, where $\mu$ maps program states to discrete
probability distributions on $\mathcal D$ and each guard maps program states to discrete probability
distributions on the truth values. A run of such a program from $\sigma$ to $\tau$ in $n$ steps is
one of the step-counting big-step semantics: $\mathtt{skip}$ and each assignment whose distribution
at the current state is a Dirac distribution, putting mass $1$ on one value, take one step, the
evaluation of a guard whose distribution at the current state is a Dirac distribution takes none,
and a sequential composition or a loop iteration adds the steps of its parts.

For assertions $P$ and $Q$, a probabilistic program $C$ over $\mathcal V$ and $\mathcal D$ and a
run-time expression $E$, the correctness property $\{P\}\, C\, \{E \Downarrow Q\}$ is *valid* when
there is $k \in \mathbb N$ such that for every program state $\sigma$ and every logical context
$\ell$ with $P(\sigma, \ell)$, there are $n \in \mathbb N$ and a program state $\tau$ such that $C$
runs from $\sigma$ to $\tau$ in $n$ steps, $n \le k \cdot E(\sigma)$ and $Q(\tau, \ell)$.

Source: [Kaminski, Katoen, Matheja and Olmedo, *Weakest Precondition Reasoning for Expected
Run-Times of Probabilistic Programs* (§6, pp. 20–21)][kaminski2017weakestv2]. Derived here, after
[Haslbeck and Nipkow, *Hoare Logics for Time Bounds: A Study in Meta Theory* (§3.1,
p. 157)][haslbeck2018hoare]: assertions and run-time expressions are functions rather than
formulas, assertions also depend on a logical context, run-time expressions take values in
$\mathbb N$, and one constant $k$ serves all program states and logical contexts. Also derived
here: validity is defined for every probabilistic program, while the source defines it for
deterministic programs only (§6, p. 20). -/
def Valid {Var Val L : Type*} [DecidableEq Var] (P : (Var → Val) → L → Prop)
    (C : ProbabilisticProgram Var Val) (E : (Var → Val) → ℕ) (Q : (Var → Val) → L → Prop) :
    Prop :=
  ∃ k : ℕ, ∀ σ l, P σ l → ∃ n τ, TimedBigStep C σ n τ ∧ n ≤ k * E σ ∧ Q τ l

/-- **Nielson's inference system for run-time bounds.** Let $\mathcal V$ be a type of program
variables with decidable equality and $\mathcal D$ a type of values. A program state is a map
$\sigma \colon \mathcal V \to \mathcal D$, and $\sigma[x \mapsto v]$ sends the program variable $x$
to the value $v$ and agrees with $\sigma$ elsewhere. A probabilistic program over $\mathcal V$ and
$\mathcal D$ is built from $\mathtt{empty}$, $\mathtt{skip}$, $\mathtt{halt}$, assignments
$x :\approx \mu$, sequential compositions, binary choices, conditionals and loops, where $\mu$ maps
program states to discrete probability distributions on $\mathcal D$ and each guard maps program
states to discrete probability distributions on the truth values. For a type $L$ of logical
contexts, whose elements give values to the logical variables, an assertion over $L$ is a predicate
on pairs $(\sigma, \ell)$ of a program state $\sigma$ and an $\ell \in L$. A run-time expression is
a map from program states to $\mathbb N$; the constant $1$ and sums of run-time expressions are
taken pointwise. For a map $e$ from program states to $\mathcal D$, the assignment $x := e$ is
$x :\approx \mu$ where $\mu(\sigma)$ is the Dirac distribution at $e(\sigma)$, which puts mass $1$
on $e(\sigma)$. For a map $\xi$ from program states to the truth values, the conditional and the
loop with guard $\xi$ have as guard the map sending $\sigma$ to the Dirac distribution at
$\xi(\sigma)$, and in assertions $\xi$ and $\neg\xi$ say that $\xi(\sigma)$ is true, respectively
false.

Derivability of $\{P\}\, C\, \{E \Downarrow Q\}$, for a type $L$ of logical contexts, assertions
$P$ and $Q$ over $L$, a probabilistic program $C$ and a run-time expression $E$, is the least
relation closed under the following rules. They range over all types $L$ of logical contexts,
assertions $P$, $P'$, $Q$, $Q'$, $R$ over $L$, families $(P_n)_{n \in \mathbb N}$ of assertions
over $L$, probabilistic programs $C$, $C_1$, $C_2$, run-time expressions $E$, $E'$, $E_1$, $E_2$,
$E_2'$, program variables $x$, maps $e$ and $\xi$ as above, and $k \in \mathbb N$.

* Skip: $\{P\}\ \mathtt{skip}\ \{1 \Downarrow P\}$.
* Assignment: $\{Q[x/e]\}\ x := e\ \{1 \Downarrow Q\}$, where $Q[x/e]$ holds at
  $(\sigma, \ell)$ exactly when $Q$ holds at $(\sigma[x \mapsto e(\sigma)], \ell)$.
* Sequence: let $u$ be a fresh logical variable with values in $\mathbb N$, whose extended logical
  contexts are the pairs $(\ell, u) \in L \times \mathbb N$, and let $P \wedge E_2' = u$
  and $Q \wedge E_2 \le u$ be the assertions over $L \times \mathbb N$ that hold at
  $(\sigma, (\ell, u))$ exactly when $P(\sigma, \ell)$ and $E_2'(\sigma) = u$, respectively
  $Q(\sigma, \ell)$ and $E_2(\sigma) \le u$. From
  $\{P \wedge E_2' = u\}\ C_1\ \{E_1 \Downarrow Q \wedge E_2 \le u\}$ over $L \times \mathbb N$
  and $\{Q\}\ C_2\ \{E_2 \Downarrow R\}$ infer $\{P\}\ C_1; C_2\ \{E_1 + E_2' \Downarrow R\}$.
* Conditional: from $\{P \wedge \xi\}\ C_1\ \{E \Downarrow Q\}$ and
  $\{P \wedge \neg\xi\}\ C_2\ \{E \Downarrow Q\}$ infer
  $\{P\}\ \mathbf{if}\ (\xi)\ \{C_1\}\ \mathbf{else}\ \{C_2\}\ \{E \Downarrow Q\}$.
* Loop: let $z$ and $u$ be fresh logical variables with values in $\mathbb N$, whose extended
  logical contexts are the triples $(\ell, z, u) \in L \times \mathbb N \times \mathbb N$,
  and let $P(z + 1) \wedge E' = u$ and $P(z) \wedge E \le u$ be the assertions over
  $L \times \mathbb N \times \mathbb N$ that hold at $(\sigma, (\ell, z, u))$ exactly when
  $P_{z+1}(\sigma, \ell)$ and $E'(\sigma) = u$, respectively $P_z(\sigma, \ell)$ and
  $E(\sigma) \le u$. Assume that for all $n \in \mathbb N$, program states $\sigma$ and
  $\ell \in L$, $P_{n+1}(\sigma, \ell)$ implies that $\xi(\sigma)$ is true and
  $E_1(\sigma) + E'(\sigma) \le E(\sigma)$, and $P_0(\sigma, \ell)$ implies that $\xi(\sigma)$ is
  false and $1 \le E(\sigma)$. Then from
  $\{P(z + 1) \wedge E' = u\}\ C\ \{E_1 \Downarrow P(z) \wedge E \le u\}$ over
  $L \times \mathbb N \times \mathbb N$ infer
  $\{\exists z.\, P(z)\}\ \mathbf{while}\ (\xi)\ \{C\}\ \{E \Downarrow P_0\}$, where
  $\exists z.\, P(z)$ holds at $(\sigma, \ell)$ exactly when $P_n(\sigma, \ell)$ holds for some
  $n \in \mathbb N$.
* Consequence: if for all program states $\sigma$ and $\ell \in L$, $P(\sigma, \ell)$ implies
  both $P'(\sigma, \ell)$ and $E'(\sigma) \le k \cdot E(\sigma)$, and $Q'(\sigma, \ell)$ implies
  $Q(\sigma, \ell)$, then from $\{P'\}\ C\ \{E' \Downarrow Q'\}$ infer
  $\{P\}\ C\ \{E \Downarrow Q\}$.

Sources:
- [Kaminski, Katoen, Matheja and Olmedo, *Weakest Precondition Reasoning for Expected Run-Times
  of Probabilistic Programs* (§6 and Fig. 4, pp. 20–21)][kaminski2017weakestv2]; its Figure 4
  takes the rules from H. R. Nielson and F. Nielson, *Semantics with Applications: An
  Appetizer*, Springer, 2007 (not read; unverified), after H. R. Nielson, *A Hoare-like proof
  system for analysing the computation time of programs*, Science of Computer Programming 9(2),
  pp. 107–136, 1987 (not read; unverified).
- Derived here: assertions and run-time expressions are functions rather than formulas, after
  [Haslbeck and Nipkow, *Hoare Logics for Time Bounds: A Study in Meta Theory* (§3.1,
  p. 157)][haslbeck2018hoare]; the variable $u$ is a component of the logical context, with each
  premise one derivation for all of its values, after [Kaminski, Katoen, Matheja and Olmedo,
  *Weakest Precondition Reasoning for Expected Run-Times of Probabilistic Programs* (§6,
  p. 21)][kaminski2017weakestv2], which treats $u$ as a universally quantified logical variable,
  and [Haslbeck and Nipkow, *Hoare Logics for Time Bounds: A Study in Meta Theory* (Fig. 1,
  p. 158)][haslbeck2018hoare]; and the loop index $z$ is a component of the logical context, with
  the premise of the loop rule one derivation for all of its values, after [Kaminski, Katoen,
  Matheja and Olmedo, *Weakest Precondition Reasoning for Expected Run-Times of Probabilistic
  Programs* (App. A.8, proof of Theorem 9, pp. 53–54)][kaminski2017weakestv2]. -/
inductive Derivable {Var Val : Type*} [DecidableEq Var] :
    {L : Type w} → ((Var → Val) → L → Prop) → ProbabilisticProgram Var Val →
    ((Var → Val) → ℕ) → ((Var → Val) → L → Prop) → Prop where
  | skip {L : Type w} (P : (Var → Val) → L → Prop) : Derivable P .skip 1 P
  | assign {L : Type w} (x : Var) (e : (Var → Val) → Val) (Q : (Var → Val) → L → Prop) :
      Derivable (fun σ l => Q (Function.update σ x (e σ)) l)
        (.assign x fun σ => PMF.pure (e σ)) 1 Q
  | seq {L : Type w} {P Q R : (Var → Val) → L → Prop} {C₁ C₂ : ProbabilisticProgram Var Val}
      {E₁ E₂ E₂' : (Var → Val) → ℕ}
      (hfirst : Derivable (fun σ (c : L × ℕ) => P σ c.1 ∧ E₂' σ = c.2) C₁ E₁
        (fun σ (c : L × ℕ) => Q σ c.1 ∧ E₂ σ ≤ c.2))
      (hsecond : Derivable Q C₂ E₂ R) :
      Derivable P (.seq C₁ C₂) (E₁ + E₂') R
  | ite {L : Type w} {P Q : (Var → Val) → L → Prop} {ξ : (Var → Val) → Bool}
      {C₁ C₂ : ProbabilisticProgram Var Val} {E : (Var → Val) → ℕ}
      (hthen : Derivable (fun σ l => P σ l ∧ ξ σ = true) C₁ E Q)
      (helse : Derivable (fun σ l => P σ l ∧ ξ σ = false) C₂ E Q) :
      Derivable P (.ite (fun σ => PMF.pure (ξ σ)) C₁ C₂) E Q
  | «while» {L : Type w} {P : ℕ → (Var → Val) → L → Prop} {ξ : (Var → Val) → Bool}
      {C : ProbabilisticProgram Var Val} {E E' E₁ : (Var → Val) → ℕ}
      (hbody : Derivable (fun σ (c : L × ℕ × ℕ) => P (c.2.1 + 1) σ c.1 ∧ E' σ = c.2.2) C E₁
        (fun σ (c : L × ℕ × ℕ) => P c.2.1 σ c.1 ∧ E σ ≤ c.2.2))
      (hsucc : ∀ n σ l, P (n + 1) σ l → ξ σ = true ∧ E₁ σ + E' σ ≤ E σ)
      (hzero : ∀ σ l, P 0 σ l → ξ σ = false ∧ 1 ≤ E σ) :
      Derivable (fun σ l => ∃ n, P n σ l) (.while (fun σ => PMF.pure (ξ σ)) C) E (P 0)
  | consequence {L : Type w} {P P' Q Q' : (Var → Val) → L → Prop}
      {C : ProbabilisticProgram Var Val} {E E' : (Var → Val) → ℕ} (k : ℕ)
      (hpre : ∀ σ l, P σ l → P' σ l ∧ E' σ ≤ k * E σ) (hderiv : Derivable P' C E' Q')
      (hpost : ∀ σ l, Q' σ l → Q σ l) :
      Derivable P C E Q

/-- **Hoare calculus for total correctness.** Let $\mathcal V$ be a type of program variables with
decidable equality and $\mathcal D$ a type of values. A program state is a map
$\sigma \colon \mathcal V \to \mathcal D$, and $\sigma[x \mapsto v]$ sends the program variable $x$
to the value $v$ and agrees with $\sigma$ elsewhere. A probabilistic program over $\mathcal V$ and
$\mathcal D$ is built from $\mathtt{empty}$, $\mathtt{skip}$, $\mathtt{halt}$, assignments
$x :\approx \mu$, sequential compositions, binary choices, conditionals and loops, where $\mu$ maps
program states to discrete probability distributions on $\mathcal D$ and each guard maps program
states to discrete probability distributions on the truth values. For a type $L$ of logical
contexts, whose elements give values to the logical variables, an assertion over $L$ is a predicate
on pairs $(\sigma, \ell)$ of a program state $\sigma$ and an $\ell \in L$. For a map $e$ from
program states to $\mathcal D$, the assignment $x := e$ is $x :\approx \mu$ where $\mu(\sigma)$ is
the Dirac distribution at $e(\sigma)$, which puts mass $1$ on $e(\sigma)$. For a map $\xi$ from
program states to the truth values, the conditional and the loop with guard $\xi$ have as guard the
map sending $\sigma$ to the Dirac distribution at $\xi(\sigma)$, and in assertions $\xi$ and
$\neg\xi$ say that $\xi(\sigma)$ is true, respectively false.

Derivability of $\{P\}\, C\, \{\Downarrow Q\}$, for a type $L$ of logical contexts, assertions $P$
and $Q$ over $L$ and a probabilistic program $C$, is the least relation closed under the following
rules. They range over all types $L$ of logical contexts, assertions $P$, $P'$, $Q$, $Q'$, $R$
over $L$, families $(P_n)_{n \in \mathbb N}$ of assertions over $L$, probabilistic programs $C$,
$C_1$, $C_2$, program variables $x$ and maps $e$ and $\xi$ as above.

* Skip: $\{P\}\ \mathtt{skip}\ \{\Downarrow P\}$.
* Assignment: $\{Q[x/e]\}\ x := e\ \{\Downarrow Q\}$, where $Q[x/e]$ holds at $(\sigma, \ell)$
  exactly when $Q$ holds at $(\sigma[x \mapsto e(\sigma)], \ell)$.
* Sequence: from $\{P\}\ C_1\ \{\Downarrow Q\}$ and $\{Q\}\ C_2\ \{\Downarrow R\}$ infer
  $\{P\}\ C_1; C_2\ \{\Downarrow R\}$.
* Conditional: from $\{P \wedge \xi\}\ C_1\ \{\Downarrow Q\}$ and
  $\{P \wedge \neg\xi\}\ C_2\ \{\Downarrow Q\}$ infer
  $\{P\}\ \mathbf{if}\ (\xi)\ \{C_1\}\ \mathbf{else}\ \{C_2\}\ \{\Downarrow Q\}$.
* Loop: let $z$ be a fresh logical variable with values in $\mathbb N$, whose extended logical
  contexts are the pairs $(\ell, z) \in L \times \mathbb N$, and let $P(z + 1)$ and $P(z)$
  be the assertions over $L \times \mathbb N$ that hold at $(\sigma, (\ell, z))$ exactly when
  $P_{z+1}(\sigma, \ell)$, respectively $P_z(\sigma, \ell)$, holds. Assume that for all
  $n \in \mathbb N$, program states $\sigma$ and $\ell \in L$, $P_{n+1}(\sigma, \ell)$ implies
  that $\xi(\sigma)$ is true, and $P_0(\sigma, \ell)$ implies that $\xi(\sigma)$ is false. Then
  from $\{P(z + 1)\}\ C\ \{\Downarrow P(z)\}$ over $L \times \mathbb N$ infer
  $\{\exists z.\, P(z)\}\ \mathbf{while}\ (\xi)\ \{C\}\ \{\Downarrow P_0\}$, where
  $\exists z.\, P(z)$ holds at $(\sigma, \ell)$ exactly when $P_n(\sigma, \ell)$ holds for some
  $n \in \mathbb N$.
* Consequence: if for all program states $\sigma$ and $\ell \in L$, $P(\sigma, \ell)$ implies
  $P'(\sigma, \ell)$ and $Q'(\sigma, \ell)$ implies $Q(\sigma, \ell)$, then from
  $\{P'\}\ C\ \{\Downarrow Q'\}$ infer $\{P\}\ C\ \{\Downarrow Q\}$.

Source: [Kaminski, Katoen, Matheja and Olmedo, *Weakest Precondition Reasoning for Expected
Run-Times of Probabilistic Programs* (§6 and Fig. 4, p. 21)][kaminski2017weakestv2], where this
calculus is the system of Figure 4 with its run-time parts deleted. Derived here: assertions are
functions rather than formulas, after [Haslbeck and Nipkow, *Hoare Logics for Time Bounds: A Study
in Meta Theory* (§3.1, p. 157)][haslbeck2018hoare], and the loop index $z$ is a component of the
logical context, with the premise of the loop rule one derivation for all of its values, after the
proof of Theorem 8 in [Kaminski, Katoen, Matheja and Olmedo, *Weakest Precondition Reasoning for
Expected Run-Times of Probabilistic Programs* (App. A.8, pp. 51–52)][kaminski2017weakestv2]. -/
inductive TotalDerivable {Var Val : Type*} [DecidableEq Var] :
    {L : Type w} → ((Var → Val) → L → Prop) → ProbabilisticProgram Var Val →
    ((Var → Val) → L → Prop) → Prop where
  | skip {L : Type w} (P : (Var → Val) → L → Prop) : TotalDerivable P .skip P
  | assign {L : Type w} (x : Var) (e : (Var → Val) → Val) (Q : (Var → Val) → L → Prop) :
      TotalDerivable (fun σ l => Q (Function.update σ x (e σ)) l)
        (.assign x fun σ => PMF.pure (e σ)) Q
  | seq {L : Type w} {P Q R : (Var → Val) → L → Prop} {C₁ C₂ : ProbabilisticProgram Var Val}
      (hfirst : TotalDerivable P C₁ Q) (hsecond : TotalDerivable Q C₂ R) :
      TotalDerivable P (.seq C₁ C₂) R
  | ite {L : Type w} {P Q : (Var → Val) → L → Prop} {ξ : (Var → Val) → Bool}
      {C₁ C₂ : ProbabilisticProgram Var Val}
      (hthen : TotalDerivable (fun σ l => P σ l ∧ ξ σ = true) C₁ Q)
      (helse : TotalDerivable (fun σ l => P σ l ∧ ξ σ = false) C₂ Q) :
      TotalDerivable P (.ite (fun σ => PMF.pure (ξ σ)) C₁ C₂) Q
  | «while» {L : Type w} {P : ℕ → (Var → Val) → L → Prop} {ξ : (Var → Val) → Bool}
      {C : ProbabilisticProgram Var Val}
      (hbody : TotalDerivable (fun σ (c : L × ℕ) => P (c.2 + 1) σ c.1) C
        (fun σ (c : L × ℕ) => P c.2 σ c.1))
      (hsucc : ∀ n σ l, P (n + 1) σ l → ξ σ = true)
      (hzero : ∀ σ l, P 0 σ l → ξ σ = false) :
      TotalDerivable (fun σ l => ∃ n, P n σ l) (.while (fun σ => PMF.pure (ξ σ)) C) (P 0)
  | consequence {L : Type w} {P P' Q Q' : (Var → Val) → L → Prop}
      {C : ProbabilisticProgram Var Val} (hpre : ∀ σ l, P σ l → P' σ l)
      (hderiv : TotalDerivable P' C Q') (hpost : ∀ σ l, Q' σ l → Q σ l) :
      TotalDerivable P C Q

end NielsonRunTime

end Cslib.IMP
