/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.OutcomeIndistinguishability
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace Cslib.Crypto.OutcomeIndistinguishability

/-- **Binary digit of a prediction.** For $u\in[0,1]$ and $j\in\mathbb N$, digit $j$ is
one exactly when $\lfloor 2^j u\rfloor$ is odd. Place $0$ is the integer bit, and dyadic
values use their terminating expansions. -/
noncomputable def binaryDigit (u : unitInterval) (j : ℕ) : Bool :=
  decide (Nat.floor ((u : ℝ) * (2 : ℝ) ^ j) % 2 = 1)

/-- **Input and constant wires.** For an input map $x:\Omega\to\{0,1\}^d$, the initial
wires are the coordinate functions $w\mapsto x(w)_i$ and the two constant functions
$w\mapsto 0$ and $w\mapsto 1$. -/
def inputWires {Ω : Type*} {d : ℕ} (x : Ω → Fin d → Bool) : Set (Ω → Bool) :=
  Set.range (fun i : Fin d => fun w : Ω => x w i) ∪
    Set.range (fun b : Bool => fun _ : Ω => b)

/-- **Circuit construction with gate and query budgets.** Given the allowed oracle-answer
bundles $R(W)$ and an output condition $H(W)$, a set of wires $W$ meets budgets $(n,q)$
if $H(W)$ holds or one of the following steps succeeds. With $n>0$, one may adjoin
$w\mapsto g(u(w),v(w))$ for two wires $u,v\in W$ and any binary Boolean function $g$,
then continue with budgets $(n-1,q)$. With $n>0$ and $q>0$, one may instead adjoin all
wires in one bundle $B\in R(W)$ and continue with budgets $(n-1,q-1)$. Gate choices
are common to all inputs, and previously constructed wires remain available. -/
def canBuild {Ω : Type*}
    (answers : Set (Ω → Bool) → Set (Set (Ω → Bool)))
    (hasOutput : Set (Ω → Bool) → Prop) : ℕ → ℕ → Set (Ω → Bool) → Prop
  | 0, _, W => hasOutput W
  | n + 1, q, W =>
      hasOutput W ∨
        (∃ u ∈ W, ∃ v ∈ W, ∃ g : Bool → Bool → Bool,
          canBuild answers hasOutput n q (insert (fun w => g (u w) (v w)) W)) ∨
        (0 < q ∧ ∃ B ∈ answers W, canBuild answers hasOutput n (q - 1) (W ∪ B))

/-- **Predictor computed by a Boolean circuit.** A predictor $p:X\to[0,1]$ has a circuit
of size at most $s$ if one circuit with at most $s$ gates, starting from the bits of $x$
and the two free constants, outputs a finite binary expansion of $p(x)$. More precisely,
for some $m$ it has an output wire for each place from $0$ through $m$, and all later
digits vanish on $X$. Place $0$ is the integer bit, and dyadic values use their
terminating expansions. Wires may be reused.

The theorem is stated for the following specialization of bounded fan-in circuits over
the complete Boolean basis: any two-input Boolean gate is allowed, constants are free,
and size counts gates. Unlike CSLib's De Morgan circuits and their complexity on a
domain, this model charges just one gate for any binary Boolean function; the bound
counts gates in one circuit shared by all output digits. -/
def hasPredictorCircuit {d : ℕ} {X : Set (Fin d → Bool)} (s : ℕ)
    (p : X → unitInterval) : Prop :=
  canBuild (fun _ => ∅)
    (fun W => ∃ m : ℕ,
      (∀ j : ℕ, j ≤ m → (fun x : X => binaryDigit (p x) j) ∈ W) ∧
      ∀ (x : X) (j : ℕ), m < j → binaryDigit (p x) j = false)
    s 0 (inputWires (fun x : X => x.val))

/-- **Distinguisher implemented by a bounded oracle circuit.** On a single pair $(x,y)$,
each oracle program in the support of the test makes at most $q$ queries along every
answer path. One circuit with at most $s$ gates, at most $q$ of them oracle gates,
reproduces the test's output law for every pair and every predictor. It starts with
the bits of $x$, the outcome $y$, constants, and a finite independent uniform bit string.
An ordinary gate computes a Boolean function of two available wires. An oracle gate
uses $d$ available wires spelling a point of $X$ and supplies the binary digits of the
prediction there, using the terminating expansion at dyadics. Later gates may use these
wires in further queries. -/
def hasOracleCircuit {d : ℕ} {X : Set (Fin d → Bool)} (s q : ℕ)
    (A : Distinguisher X 0 1 .oracleAccess) : Prop :=
  (∀ z : Batch X 1, ∀ c ∈ (A z).support,
    Cslib.Crypto.Framework.FreeM.IsQueryBounded q c) ∧
  ∃ r : ℕ,
    let Ω := (X × Bool) × (Fin r → Bool) × (X → unitInterval)
    let inputs : Set (Ω → Bool) :=
      inputWires (fun w : Ω => w.1.1.val) ∪ {fun w : Ω => w.1.2} ∪
        Set.range (fun i : Fin r => fun w : Ω => w.2.1 i)
    let answers : Set (Ω → Bool) → Set (Set (Ω → Bool)) :=
      fun W => {B | ∃ a : Ω → X,
        (∀ i : Fin d, (fun w : Ω => (a w).val i) ∈ W) ∧
        B = Set.range (fun j : ℕ => fun w : Ω => binaryDigit (w.2.2 (a w)) j)}
    canBuild answers
      (fun W => ∃ f ∈ W, ∀ (p : X → unitInterval) (z : Batch X 1),
        (PMF.uniformFintype (Fin r → Bool)).map (fun ρ => f (z 0, ρ, p)) =
          runDistinguisher p (fun _ : Fin 0 => false) .oracleAccess A z)
      s q inputs

end Cslib.Crypto.OutcomeIndistinguishability
