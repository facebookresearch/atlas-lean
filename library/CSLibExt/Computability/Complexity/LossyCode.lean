/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CountingOperators
public import CSLibExt.Computability.Complexity.PPAD

/-!
# Lossy coding and reductions to it

A reduction builds a pair of circuits from the input, then recovers the decision bit from
that input and **any** string the circuits fail to reconstruct. `LOSSY` uses polynomial-time
maps. `lossyIn C` also accounts for the cost of evaluating the two circuits: the evaluators
must work uniformly in the original input, not just for each fixed pair of circuits.

The conventions here for the class parameter are those of decision problems on bitstrings.
We use polynomially bounded outputs with an indexed bit predicate for functions, and the
coin-string convention of `ClassOperators` for zero error.

Source: ATLAS roadmap, *The lossy coding problem LossyCode and the classes LOSSY[C]*,
opening paragraph. The encodings and the explicit list of closure operations are specified here.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity

open MetaMathlibExt MetaMathlibExt.BitstringEncoding

namespace LossyCode

/-- **LossyCode instance codes.** A compressor and a decompressor, each given by a gate list
and a list of output wires. The number $k$ of compressor outputs determines both arities. -/
abbrev Instance := BoolCircuitCode × BoolCircuitCode

/-- **Valid LossyCode instances.** For $k$ output wires of the compressor, its input has
$k+1$ bits, and the decompressor has $k$ inputs and $k+1$ output wires. Both gate lists must
be well formed for their respective inputs and every output wire must refer to an input or
a gate of its circuit. In particular $k=0$ means compression of one bit to the empty word. -/
def Instance.Valid (I : Instance) : Prop :=
  let k := I.1.2.length
  I.2.2.length = k + 1 ∧
    MetaMathlibExt.Complexity.NPComplete.CircuitSat.WellFormed (k + 1, I.1.1) ∧
    (∀ v ∈ I.1.2, v < k + 1 + I.1.1.length) ∧
    MetaMathlibExt.Complexity.NPComplete.CircuitSat.WellFormed (k, I.2.1) ∧
    ∀ v ∈ I.2.2, v < k + I.2.1.length

/-- **LossyCode solutions.** For compressor $E$ with $k$ outputs and decompressor $D$, a
candidate $z$ must have $k+1$ bits and differ from $D(E(z))$. -/
def Instance.IsSolution (I : Instance) (z : List Bool) : Prop :=
  z.length = I.1.2.length + 1 ∧ I.2.eval (I.1.eval z) ≠ z

end LossyCode

/-- **LossyCode.** A word decoding to a valid circuit pair $(E,D)$ has as answers the
encodings of precisely the input words $z$ of the compressor for which $D(E(z)) \ne z$.
As for other decoded search problems, any other word has just the empty answer. -/
noncomputable def lossyCode : Cslib.SearchProblemsWanted.SearchRel :=
  decodedSearch LossyCode.Instance.Valid fun _ I z => I.IsSolution z

namespace LossyCode

/-- **Reduction to LossyCode.** On every input $x$, the constructor $A$ produces a valid
pair of circuits. The postprocessor $B$ must recover the decision bit $L(x)$ from $(x,z)$
for every solution $z$ of that instance. The search relation uses canonical encodings. -/
def Reduces (L : DecisionProblem) (A : List Bool → Instance)
    (B : List Bool × List Bool → Bool) : Prop :=
  ∀ x, (A x).Valid ∧ ∀ z : List Bool,
    lossyCode (bitEncode (A x)) (bitEncode z) = true → B (x, z) = L x

/-- **String functions computed in a decision class.** On canonically encoded inputs $x$,
the output length is polynomially bounded in the input length. One predicate in the class
on encoded triples $(x,i,b)$ recognises that position $i$ (numbered from zero) exists in
the output and contains $b$. It rejects both bits past the end. -/
def Computes (C : DecisionComplexityClass) {α : Type} [BitstringEncoding α]
    (f : α → List Bool) : Prop :=
  (∃ p : Polynomial ℕ, ∀ x, (f x).length ≤ p.eval (bitEncode x).length) ∧
    ∃ V ∈ C, ∀ (x : α) (i : ℕ) (b : Bool), V (bitEncode (x, i, b)) = true ↔ (f x)[i]? = some b

/-- **Predicates on pairs in a decision class.** Some decision problem in $C$ computes $B$
on every canonically encoded pair of words. -/
def Decides (C : DecisionComplexityClass) (B : List Bool × List Bool → Bool) : Prop :=
  ∃ V ∈ C, ∀ q, V (bitEncode q) = B q

/-- **Uniform circuit evaluation in a decision class.** Two string functions in $C$ on
pairs $(x,z)$ evaluate the compressor and decompressor constructed at $x$, respectively.
Each need only agree with its circuit on inputs of the prescribed length: $k+1$ for the
compressor and $k$ for the decompressor, with $k$ the number of compressor outputs at $x$. -/
def Evaluable (C : DecisionComplexityClass) (A : List Bool → Instance) : Prop :=
  ∃ E D : List Bool × List Bool → List Bool, Computes C E ∧ Computes C D ∧
    ∀ x z : List Bool, (z.length = (A x).1.2.length + 1 → E (x, z) = (A x).1.eval z) ∧
      (z.length = (A x).1.2.length → D (x, z) = (A x).2.eval z)

/-- **Closure for lossy coding.** The allowed compositions are constant word outputs on
words and pairs, ignoring the second input of a predicate, taking a prefix of the second
input of length one more than the number of compressor outputs of a computed instance,
substitution of a computed word for the second input of a function or predicate, testing
computed words for inequality, and conjoining a predicate with a test of a predicate's
answer against a fixed bit. These conditions concern computations, not their success rates. -/
def Closed (C : DecisionComplexityClass) : Prop :=
  (∀ w : List Bool, Computes C (fun _ : List Bool => w) ∧
    Computes C (fun _ : List Bool × List Bool => w)) ∧
  (∀ L ∈ C, Decides C (fun q => L q.1)) ∧
  (∀ A : List Bool → Instance, Computes C (fun x => bitEncode (A x)) →
    Computes C (fun q : List Bool × List Bool => q.2.take ((A q.1).1.2.length + 1))) ∧
  (∀ f g : List Bool × List Bool → List Bool, Computes C f → Computes C g →
    Computes C (fun q : List Bool × List Bool => f (q.1, g q)) ∧
    Decides C (fun q => decide (f q ≠ g q))) ∧
  (∀ (B : List Bool × List Bool → Bool) (g : List Bool × List Bool → List Bool),
    Decides C B → Computes C g → Decides C (fun q => B (q.1, g q))) ∧
  ∀ (B V : List Bool × List Bool → Bool) (b : Bool), Decides C B → Decides C V →
    Decides C (fun q => V q && (B q == b))

end LossyCode

/-- **The class LOSSY.** A decision problem reduces to LossyCode by a polynomial-time
constructor of a valid circuit pair and a polynomial-time map that takes the input and
any solution of that pair to the correct decision bit. Both use the canonical encodings. -/
def LOSSY : DecisionComplexityClass :=
  {L | ∃ (A : List Bool → LossyCode.Instance) (B : List Bool × List Bool → Bool),
    IsPolyTime A ∧ IsPolyTime B ∧ LossyCode.Reduces L A B}

/-- **The class $\mathsf{LOSSY}[C]$.** A decision problem reduces to LossyCode with the
constructor of the encoded circuit pair, the postprocessor on the input and any solution,
and uniform evaluation of both circuits all computable in $C$. String outputs use the
polynomially bounded bit graph convention; predicates use encoded pairs. -/
def lossyIn (C : DecisionComplexityClass) : DecisionComplexityClass :=
  {L | ∃ (A : List Bool → LossyCode.Instance) (B : List Bool × List Bool → Bool),
    LossyCode.Computes C (fun x => bitEncode (A x)) ∧ LossyCode.Decides C B ∧
    LossyCode.Evaluable C A ∧ LossyCode.Reduces L A B}

/-- **The zero-error operator $\mathsf{ZP}$ on decision classes.** For each answer bit $b$
there is a test in $C$ on encoded pairs of an input $x$ and a uniform string of $p(|x|)$
coins, for a polynomial $p$ with natural coefficients that may depend on $b$. The test
accepts on at least half the strings if $L(x)=b$ and on none otherwise. -/
def ClassOperators.ZP (C : DecisionComplexityClass) : DecisionComplexityClass :=
  {L | ∀ b : Bool, ∃ p : Polynomial ℕ, ∃ V ∈ C, ∀ x,
    (L x = b → 2 ^ (p.eval x.length) ≤ 2 * ClassOperators.acceptCount V x (p.eval x.length)) ∧
    (L x ≠ b → ClassOperators.acceptCount V x (p.eval x.length) = 0)}

end Cslib.Complexity
