/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Definitions
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Data.EReal.Basic

/-!
# Polynomial bosonic Hamiltonians

We use the conventions of the ATLAS page *Polynomial bosonic Hamiltonians and their
ground-energy problems*: Gaussian rational coefficients in normal order, a degree cap,
units with $\hbar=1$, and fixed bounds outside the input. The two languages of each promise
problem have the bitstring type used by `Cslib.Complexity.Classes.QMA.PromiseReduces`.
No assertion about decidability or hardness is made here.
-/

@[expose] public noncomputable section

open MeasureTheory Cslib.Complexity.Classes MetaMathlibExt.BitstringEncoding

namespace BosonicHamiltonian

/-- Complex Schwartz functions on the configuration space of $n$ modes. -/
abbrev Core (n : ℕ) := SchwartzMap (Fin n → ℝ) ℂ

/-- Square-integrable complex wave functions for $n$ modes, modulo equality almost everywhere
for Lebesgue measure. -/
abbrev Hilbert (n : ℕ) := Lp ℂ 2 (volume : Measure (Fin n → ℝ))

variable {n : ℕ}

/-- The position operator $X_j$ multiplies a Schwartz function by its $j$th coordinate. -/
def position (j : Fin n) : Module.End ℂ (Core n) :=
  (SchwartzMap.smulLeftCLM ℂ (fun x : Fin n → ℝ => (x j : ℂ))).toLinearMap

/-- Momentum $P_j$ acts on Schwartz functions by $-i$ times the $j$th partial derivative. -/
def momentum (j : Fin n) : Module.End ℂ (Core n) :=
  -Complex.I • ((SchwartzMap.evalCLM ℂ (Fin n → ℝ) ℂ (Pi.single j 1)).comp
    (SchwartzMap.fderivCLM ℂ (Fin n → ℝ) ℂ)).toLinearMap

/-- The number operator of mode $j$ is $(X_j^2+P_j^2-1)/2$ on the Schwartz space. -/
def number (j : Fin n) : Module.End ℂ (Core n) :=
  (2 : ℂ)⁻¹ • (position j ^ 2 + momentum j ^ 2 - 1)

/-- A term stores a pair of exponent lists and a pair of signed rational encodings for the
real and imaginary parts of its coefficient. -/
abbrev Term := (List ℕ × List ℕ) × RatEnc × RatEnc

/-- The product of powers of the operators $A_j$ in increasing mode order. Missing exponents
are read as zero and excess entries ignored; valid inputs supply exactly $n$ entries. -/
def powers (A : Fin n → Module.End ℂ (Core n)) (μ : List ℕ) : Module.End ℂ (Core n) :=
  (List.ofFn fun j : Fin n => A j ^ μ[j.val]?.getD 0).prod

/-- Evaluate a sparse polynomial on the Schwartz space, with all positions to the left of
all momenta: the term with indices $(μ,ν)$ and coefficient $h$ acts by $h X^μ P^ν$. -/
def operator (n : ℕ) (terms : List Term) : Module.End ℂ (Core n) :=
  (terms.map fun t => toComplex t.2 •
    (powers (n := n) position t.1.1 * powers (n := n) momentum t.1.2)).sum

/-- A normal form on $n$ modes has no repeated index pair. Each index has length $n$,
the two sums of exponents together are at most $d$, and the Gaussian rational coefficient
has nonzero denominators and modulus at most $C$. Omitted coefficients are zero. -/
def NormalForm (n d : ℕ) (C : ℝ) (terms : List Term) : Prop :=
  (terms.map Prod.fst).Nodup ∧ ∀ t ∈ terms,
    t.1.1.length = n ∧ t.1.2.length = n ∧ t.1.1.sum + t.1.2.sum ≤ d ∧
    t.2.1.2.2 ≠ 0 ∧ t.2.2.2.2 ≠ 0 ∧ ‖toComplex t.2‖ ≤ C

/-- A polynomial bosonic Hamiltonian of degree at most $d$ and coefficient bound $C$ is a
normal form whose operator $H$ is symmetric and essentially self-adjoint on the Schwartz
space. The latter means that the closure of its graph in $L^2 × L^2$ is exactly the graph of
a self-adjoint operator, not just contained in one. -/
def Valid (n d : ℕ) (C : ℝ) (terms : List Term) : Prop :=
  let H := operator n terms
  let ι := fun f : Core n => f.toLp 2 volume
  NormalForm n d C terms ∧
    (∀ f g, inner ℂ (ι (H f)) (ι g) = inner ℂ (ι f) (ι (H g))) ∧
    ∃ A : Hilbert n →ₗ.[ℂ] Hilbert n, IsSelfAdjoint A ∧
      (A.graph : Set (Hilbert n × Hilbert n)) = closure (Set.range fun f => (ι f, ι (H f)))

/-- A normalized state in the Schwartz space, using the $L^2$ norm. -/
abbrev State (n : ℕ) := {f : Core n // ‖f.toLp 2 volume‖ = 1}

/-- The infimum over $T$ of the real parts of the expectations of $H$. The value is $-∞$
when unbounded below and $+∞$ for an empty set of states. -/
def energy (T : Set (State n)) (H : Module.End ℂ (Core n)) : EReal :=
  ⨅ ψ ∈ T, ((inner ℂ (ψ.val.toLp 2 volume) ((H ψ.val).toLp 2 volume)).re : EReal)

/-- **Polynomial bosonic Hamiltonians and their ground-energy problems.** Fix a degree cap
$d$, a positive real coefficient bound $C$ and sets $T_n$ of normalized Schwartz functions
on $n$ modes. Each input encodes $n$ and a sparse normal form over $ℚ(i)$, symmetric and
essentially self-adjoint on the Schwartz space. Write $E$ for the extended-real infimum of
its expectations over $T_n$. The argument `yes` selects the yes or no language.

* With a real polynomial $p$ positive on natural numbers, the input also encodes rationals
  $a < b$ with nonzero denominators and $b-a ≥ 1/p(n)$. The ground-energy problem accepts
  $E ≤ a$ and rejects $E ≥ b$.
* Without a polynomial the input has no thresholds. The boundedness problem accepts $E > -∞$
  and rejects $E = -∞$.

All other strings are outside the respective promise. Taking $T_n$ to be the entire set of
normalized Schwartz functions gives the unrestricted problems.

Source: ATLAS, *Polynomial bosonic Hamiltonians and their ground-energy problems*, citing
[U. Chabaud, M. Joseph, S. Mehraban and A. Motamedi, *Bosonic quantum computational complexity*
(arXiv:2410.04274v3, §2.3.4 and Definitions 5.2 and 5.3)][chabaud2026bosonic]
(not read; unverified). -/
def problem (d : ℕ) (C : {c : ℝ // 0 < c}) (T : ∀ n, Set (State n))
    (gap : Option {p : Polynomial ℝ // ∀ n : ℕ, 0 < p.eval (n : ℝ)})
    (yes : Bool) : Set (List Bool) :=
  match gap with
  | some p => {x | ∃ (n : ℕ) (terms : List Term) (a b : RatEnc),
      bitDecode x = some (n, terms, a, b) ∧ Valid n d C.val terms ∧
      a.2.2 ≠ 0 ∧ b.2.2 ≠ 0 ∧ toRat a < toRat b ∧
      1 / p.val.eval (n : ℝ) ≤ (toRat b : ℝ) - (toRat a : ℝ) ∧
      (if yes then energy (T n) (operator n terms) ≤ ((toRat a : ℝ) : EReal)
       else ((toRat b : ℝ) : EReal) ≤ energy (T n) (operator n terms))}
  | none => {x | ∃ (n : ℕ) (terms : List Term),
      bitDecode x = some (n, terms) ∧ Valid n d C.val terms ∧
      (if yes then ⊥ < energy (T n) (operator n terms)
       else energy (T n) (operator n terms) = ⊥)}

end BosonicHamiltonian
