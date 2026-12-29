/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.FairSampling
public import MathlibExt.Probability.HellingerDistance

/-!
# Trapdoor claw-free function family specifications

Exact, adaptive-hardcore-bit, and noisy families, with uniform computational requirements.

## Main definitions

* `Family`: the data shared by the three variants, with `Family.Exact`, `Family.AdaptiveExact`
  and `Family.Noisy`, the requirements of each variant.
* `trapdoorClawFreeFamily`: the three requirements, indexed by the variant.

## Implementation notes

The value of `trapdoorClawFreeFamily` sends each variant to its requirement, so its specification
holds by `Iff.rfl`. The other declarations move unchanged from the wanted module.

## References

* [Z. Brakerski, P. Christiano, U. Mahadev, U. Vazirani and T. Vidick, *A cryptographic test of
  quantumness and certifiable randomness from a single quantum device* (§2.2, equation (3), p. 13;
  §3, Definition 3.1 and equations (13) and (14), pp. 17–18)][brakerski2018cryptographic]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.TrapdoorClawFreeWanted

open Cslib.Crypto.Framework Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

abbrev Bits := List Bool
abbrev Context := Bits × Bits
local instance : MeasurableSpace Bits := ⊤

/-- The unary security parameter and a public key or trapdoor. -/
def context (n : ℕ+) (k : Bits) : Context := (List.replicate n.val true, k)

/-- Quantum circuit data: an ancilla count given by a polynomial in the input length, a list of
encoded two-local gates for each input, and a classical output map applied to the input and all
measured qubits. Polynomial-time generation and well-formed gates are the conditions of
`QuantumProgram.IsQPT`. -/
structure QuantumProgram where
  ancillas : Polynomial ℕ
  gates : Bits → List QGate
  output : Bits × Bits → Bits

/-- Number of input and ancilla qubits. -/
def QuantumProgram.qubits (A : QuantumProgram) (u : Bits) : ℕ :=
  u.length + A.ancillas.eval u.length

/-- Unitary evolution from the classical input and zero ancillas. -/
noncomputable def QuantumProgram.state (A : QuantumProgram) (u : Bits) :
    Fin (2 ^ A.qubits u) → ℂ :=
  applyCircuit (A.qubits u) (A.gates u) (bqpInitState u (A.ancillas.eval u.length))

/-- The uniform rational-entry, two-local circuit convention of `BQP`, extended to outputs.
Gate generation and classical processing have genuine machine-based polynomial time bounds.
The explicit normalization condition makes the Born-rule sums probabilities. -/
def QuantumProgram.IsQPT (A : QuantumProgram) : Prop :=
  IsPolyTime A.gates ∧ IsPolyTime A.output ∧
    (∃ p : Polynomial ℕ, ∀ u, (A.gates u).length ≤ p.eval u.length) ∧
    (∀ u, ∀ g ∈ A.gates u, QGateWellFormed (A.qubits u) g) ∧
    ∀ u, sqNorm (A.state u) = 1

open Classical in
/-- Born-rule probability of an event after computational-basis measurement and processing. -/
noncomputable def QuantumProgram.prob (A : QuantumProgram) (u : Bits) (E : Bits → Prop) : ℝ :=
  ∑ s : Fin (2 ^ A.qubits u),
    if E (A.output (u, List.ofFn fun i : Fin (A.qubits u) => decide (qBit i.val s.val = 1)))
    then Complex.normSq (A.state u s) else 0

/-- Data shared by the exact and noisy specifications: for each security parameter, a joint
distribution of public keys and trapdoors, finite sets of bitstrings for the domain and the
codomain, and a mask width; an evaluation map and an inversion map, each taking the unary parameter
with a key or a trapdoor, a branch bit and a bitstring; for each parameter, key, branch and
bitstring, a density and an approximating density on bitstrings; for each parameter and key, a
matching relation on bitstrings; an injection map and its decoder, each taking the unary parameter
and a bitstring; and for each parameter, key, branch and bitstring, a set of good masks. None of
correctness, efficiency or hardness is implicit. -/
structure Family where
  keys : ℕ+ → PMF (Bits × Bits)
  domain : ℕ+ → Finset Bits
  codomain : ℕ+ → Finset Bits
  width : ℕ+ → ℕ
  eval : Context × Bool × Bits → Bits
  invert : Context × Bool × Bits → Bits
  density : ℕ+ → Bits → Bool → Bits → PMF Bits
  approximation : ℕ+ → Bits → Bool → Bits → PMF Bits
  matching : ℕ+ → Bits → Set (Bits × Bits)
  injection : Bits × Bits → Bits
  decodeInjection : Bits × Bits → Bits
  good : ℕ+ → Bits → Bool → Bits → Set Bits

/-- Legal public key and matching trapdoor, drawn jointly. -/
def Family.Generated (S : Family) (n : ℕ+) (k t : Bits) : Prop :=
  (k, t) ∈ (S.keys n).support

/-- Efficient generation uses the exact fair-bit sampler with a negligible time-overrun convention;
inversion is computable in polynomial time; the domain and the codomain are nonempty for every
parameter; and generated public keys and trapdoors, and all domain and codomain elements, have
lengths bounded by one polynomial in the parameter. -/
def Family.Common (S : Family) : Prop :=
  (∃ G : TailAlgorithm, ∀ n, G.Realizes n [] ((S.keys n).map bitEncode)) ∧
    IsPolyTime S.invert ∧
    (∀ n, (S.domain n).Nonempty ∧ (S.codomain n).Nonempty) ∧
    ∃ p : Polynomial ℕ, ∀ n k t, S.Generated n k t →
      k.length ≤ p.eval n.val ∧ t.length ≤ p.eval n.val ∧
        ∀ z ∈ S.domain n ∪ S.codomain n, z.length ≤ p.eval n.val

/-- The key-averaged weight of an event: the sum, over key-trapdoor pairs, of the pair's generation
probability times the program's `QuantumProgram.prob` of the event at that parameter and key, on
input the encoded unary parameter and public key; a probability for programs satisfying
`QuantumProgram.IsQPT`. The adversary receives only the unary parameter and public key. The trapdoor
is sampled with that key, but is absent from the circuit input and the event's arguments. -/
noncomputable def Family.experiment (S : Family) (A : QuantumProgram)
    (E : ℕ+ → Bits → Bits → Prop) (n : ℕ+) : ℝ :=
  ∑' kt : Bits × Bits, ((S.keys n) kt).toReal *
    A.prob (bitEncode (context n kt.1)) (E n kt.1)

/-- The exact claw event: the output decodes to a pair of domain points whose images under the key's
branch-false and branch-true maps are equal. Malformed outputs and points outside the domain are
rejected. -/
def Family.Claw (S : Family) (n : ℕ+) (k z : Bits) : Prop :=
  ∃ x₀ ∈ S.domain n, ∃ x₁ ∈ S.domain n,
    bitDecode z = some (x₀, x₁) ∧
      S.eval (context n k, false, x₀) = S.eval (context n k, true, x₁)

/-- `Common`, polynomial-time evaluation, and, for every generated key, two injective maps (branch
false and branch true) from the domain into the codomain with the same image, inverted on the domain
by the trapdoor; and negligible `Claw`-finding probability against every uniform QPT program. -/
def Family.Exact (S : Family) : Prop :=
  S.Common ∧ IsPolyTime S.eval ∧
    (∀ n k t, S.Generated n k t →
      (∀ b, Set.MapsTo (fun x => S.eval (context n k, b, x)) (S.domain n) (S.codomain n) ∧
        Set.InjOn (fun x => S.eval (context n k, b, x)) (S.domain n)) ∧
      (S.domain n : Set Bits).image (fun x => S.eval (context n k, false, x)) =
        (S.domain n : Set Bits).image (fun x => S.eval (context n k, true, x)) ∧
      ∀ b x, x ∈ S.domain n →
        S.invert (context n t, b, S.eval (context n k, b, x)) = x) ∧
    ∀ A : QuantumProgram, A.IsQPT → NegligibleAdv fun n =>
      if hn : 0 < n then S.experiment A S.Claw ⟨n, hn⟩ else 0

/-- Parity of the mask times the XOR, with addition and multiplication in the bit field. -/
def parity (d u v : Bits) : Bool :=
  (List.zipWith Bool.and d (List.zipWith Bool.xor u v)).foldl Bool.xor false

/-- Correct predicted parity in the exact bitstring variant: the output decodes to a branch bit, a
domain point, a nonzero mask of the family's width and a bit, where the point is the branch's member
of a pair of domain points with equal images under the two maps, and the bit is the parity of the
mask times the XOR of the pair. Both preimages are existentially recovered from the equal-image
relation, while only the chosen one is in the output. -/
def Family.ExactHardcore (S : Family) (n : ℕ+) (k z : Bits) : Prop :=
  ∃ (b : Bool) (x d : Bits) (c : Bool), bitDecode z = some (b, x, d, c) ∧
    d.length = S.width n ∧ d ≠ List.replicate (S.width n) false ∧
    ∃ x₀ ∈ S.domain n, ∃ x₁ ∈ S.domain n,
      x = (if b then x₁ else x₀) ∧
      S.eval (context n k, false, x₀) = S.eval (context n k, true, x₁) ∧
      c = parity d x₀ x₁

/-- The ideal adaptive-hardcore-bit refinement of `Exact`: a polynomial-time map sends the unary
parameter to a string whose length is the width, the width is positive, the domain is all width-bit
strings, and for every uniform QPT program only the nonnegative excess of its `ExactHardcore`
success over $1/2$ is bounded by a negligible function. `NegligibleAdv` supplies an upper bound;
success below $1/2$ incurs zero excess. -/
def Family.AdaptiveExact (S : Family) : Prop :=
  S.Exact ∧
    (∃ W : Bits → Bits, IsPolyTime W ∧
      ∀ n, (W (List.replicate n.val true)).length = S.width n) ∧
    (∀ n, 0 < S.width n ∧ S.domain n =
      (Finset.univ : Finset (Fin (S.width n) → Bool)).image List.ofFn) ∧
    ∀ A : QuantumProgram, A.IsQPT → NegligibleAdv fun n =>
      if hn : 0 < n then max (S.experiment A S.ExactHardcore ⟨n, hn⟩ - 1 / 2) 0 else 0

/-- The noisy adaptive-hardcore-bit event: the output decodes to a branch bit, a domain point, a
mask and a bit, where the point is the branch's member of a matched pair of domain points, the mask
lies in both partners' good sets, and the bit, XORed with the flip bit, is the parity of the mask
times the XOR of the injection images of the pair. With the flip bit false this is the set H_k of
Definition 3.1, item 4(b), of Brakerski, Christiano, Mahadev, Vazirani and Vidick, arXiv:1804.00640;
with it true, that set with its last bit flipped. -/
def Family.Hardcore (S : Family) (flip : Bool) (n : ℕ+) (k z : Bits) : Prop :=
  ∃ (b : Bool) (x d : Bits) (c : Bool), bitDecode z = some (b, x, d, c) ∧
    ∃ x₀ ∈ S.domain n, ∃ x₁ ∈ S.domain n,
      (x₀, x₁) ∈ S.matching n k ∧ x = (if b then x₁ else x₀) ∧
      d ∈ S.good n k false x₀ ∩ S.good n k true x₁ ∧
      Bool.xor c flip = parity d
        (S.injection ((context n k).1, x₀)) (S.injection ((context n k).1, x₁))

/-- The range superposition of the approximating densities in a register of m qubits: the basis
state indexed by the self-delimiting encoding of a domain-codomain pair has amplitude the square
root of the approximating density at that pair divided by the square root of the domain size, as in
equation (13) of Brakerski, Christiano, Mahadev, Vazirani and Vidick, arXiv:1804.00640.
`RangePreparation` requires every such encoding to fit in the register and the state to have unit
norm. -/
noncomputable def Family.rangeState (S : Family) (n : ℕ+) (k : Bits) (b : Bool) (m : ℕ) :
    Fin (2 ^ m) → ℂ :=
  fun s => ∑ x ∈ S.domain n, ∑ y ∈ S.codomain n,
    if s.val = qNumOf (delimit (bitEncode (x, y))) then
      (Real.sqrt ((S.approximation n k b x y).toReal) /
        Real.sqrt (S.domain n).card : ℝ) else 0

/-- A single uniform QPT procedure, on input the encoded unary parameter, key and branch,
approximates the pure range state (`rangeState`) on its m low-order qubits, for one polynomial m in
the parameter that is at most the procedure's number of qubits on that input and at least the length
of every self-delimiting encoding of a domain-codomain pair, with one nonnegative negligible bound
on squared Euclidean error for every generated key and branch. The range state has unit norm, and
the error is `sqNorm` of the amplitude difference from that state tensor a normalized ancillary
state, multiplied by a unit complex phase. Thus approximation concerns the quantum state, including
relative phases, rather than only its measurement distribution. -/
def Family.RangePreparation (S : Family) : Prop :=
  ∃ A : QuantumProgram, A.IsQPT ∧ ∃ (p : Polynomial ℕ) (ε : ℕ → ℝ),
    (∀ n, 0 ≤ ε n) ∧ NegligibleAdv ε ∧
    ∀ n k t, S.Generated n k t → ∀ b,
      let u := bitEncode (context n k, b)
      let m := p.eval n.val
      m ≤ A.qubits u ∧
      (∀ x ∈ S.domain n, ∀ y ∈ S.codomain n,
        (delimit (bitEncode (x, y))).length ≤ m) ∧
      sqNorm (S.rangeState n k b m) = 1 ∧
      ∃ (χ : Fin (2 ^ (A.qubits u - m)) → ℂ) (ζ : ℂ),
        sqNorm χ = 1 ∧ Complex.normSq ζ = 1 ∧
        sqNorm (fun s => A.state u s - ζ * tensorProd (S.rangeState n k b m) χ
          ⟨s.val % 2 ^ (m + (A.qubits u - m)), Nat.mod_lt _ (by positivity)⟩) ≤ ε n.val

/-- Finite normalized densities, inversion of every support point, and distribution equality
exactly on a perfect matching. -/
def Family.NoisyPair (S : Family) : Prop :=
  ∀ n k t, S.Generated n k t →
    S.matching n k ⊆ (S.domain n : Set Bits) ×ˢ (S.domain n : Set Bits) ∧
    (∀ b x, x ∈ S.domain n →
      (S.density n k b x).support ⊆ (S.codomain n : Set Bits) ∧
        ∀ y ∈ (S.density n k b x).support, S.invert (context n t, b, y) = x) ∧
    (∀ x ∈ S.domain n, ∃! y, y ∈ S.domain n ∧ (x, y) ∈ S.matching n k) ∧
    (∀ y ∈ S.domain n, ∃! x, x ∈ S.domain n ∧ (x, y) ∈ S.matching n k) ∧
    ∀ x₀ ∈ S.domain n, ∀ x₁ ∈ S.domain n,
      S.density n k false x₀ = S.density n k true x₁ ↔ (x₀, x₁) ∈ S.matching n k

/-- `RangePreparation`, and for every generated key, branch and domain point: the approximating
density is supported in the codomain; a polynomial-time check, given the key but not the trapdoor,
decides for each codomain point whether it is in that support; and when the point is the branch's
member of a matched pair, the trapdoor inverts every support point to the first partner on branch
false and to the second partner on branch true. The uniform-domain expected squared Hellinger error
between the densities and the approximating densities has one negligible bound for all keys and
branches, as in equation (3) and Definition 3.1, item 3, of Brakerski, Christiano, Mahadev, Vazirani
and Vidick, arXiv:1804.00640. -/
def Family.Approximation (S : Family) : Prop :=
  S.RangePreparation ∧
    (∃ check : Context × Bool × Bits × Bits → Bool, IsPolyTime check ∧
      ∀ n k t, S.Generated n k t → ∀ b x, x ∈ S.domain n →
        (S.approximation n k b x).support ⊆ (S.codomain n : Set Bits) ∧
        (∀ y ∈ S.codomain n, check (context n k, b, x, y) = true ↔
          y ∈ (S.approximation n k b x).support) ∧
        ∀ x₀ ∈ S.domain n, ∀ x₁ ∈ S.domain n, (x₀, x₁) ∈ S.matching n k →
          x = (if b then x₁ else x₀) → ∀ y ∈ (S.approximation n k b x).support,
            S.invert (context n t, false, y) = x₀ ∧ S.invert (context n t, true, y) = x₁) ∧
    ∃ ε : ℕ → ℝ, NegligibleAdv ε ∧ ∀ n k t, S.Generated n k t → ∀ b,
      (∑ x ∈ S.domain n,
        MathlibExt.Probability.HellingerDistance.hellingerDist
          (S.density n k b x).toMeasure (S.approximation n k b x).toMeasure ^ 2) /
        (S.domain n).card ≤ ε n.val

/-- Efficient injective bit encoding of the domain into width-bit strings, with efficient inverse on
its range; a width bounded by a polynomial in the parameter; and polynomial-time trapdoor checks of
good width-bit masks. Good sets may contain the zero mask; excluded fractions have one uniform
negligible bound. -/
def Family.GoodMasks (S : Family) : Prop :=
  IsPolyTime S.injection ∧ IsPolyTime S.decodeInjection ∧
    (∃ p : Polynomial ℕ, ∀ n, S.width n ≤ p.eval n.val) ∧
    (∀ n, Set.InjOn (fun x => S.injection (List.replicate n.val true, x)) (S.domain n) ∧
      ∀ x ∈ S.domain n,
        (S.injection (List.replicate n.val true, x)).length = S.width n ∧
        S.decodeInjection (List.replicate n.val true,
          S.injection (List.replicate n.val true, x)) = x) ∧
    (∃ check : Context × Bits × Bool × Bits × Bits → Bool, IsPolyTime check ∧
      ∀ n k t, S.Generated n k t → ∀ b x, x ∈ S.domain n → ∀ d,
        check (context n k, t, b, x, d) = true ↔ d ∈ S.good n k b x) ∧
    (∀ n k t, S.Generated n k t → ∀ b x, x ∈ S.domain n → ∀ d ∈ S.good n k b x,
      d.length = S.width n) ∧
    ∃ ε : ℕ → ℝ, NegligibleAdv ε ∧ ∀ n k t, S.Generated n k t → ∀ b x, x ∈ S.domain n →
      (Set.ncard {d : Fin (S.width n) → Bool | List.ofFn d ∉ S.good n k b x} : ℝ) /
        2 ^ S.width n ≤ ε n.val

/-- The noisy (NTCF) variant: `Common`, `NoisyPair`, `Approximation` and `GoodMasks`, and for every
uniform QPT program the absolute difference between its success on `Hardcore` and on the flipped
event is bounded by a negligible function. Invalid outputs contribute to neither event. -/
def Family.Noisy (S : Family) : Prop :=
  S.Common ∧ S.NoisyPair ∧ S.Approximation ∧ S.GoodMasks ∧
    ∀ A : QuantumProgram, A.IsQPT → NegligibleAdv fun n =>
      if hn : 0 < n then
        |S.experiment A (S.Hardcore false) ⟨n, hn⟩ -
          S.experiment A (S.Hardcore true) ⟨n, hn⟩| else 0

/-- The ideal, ideal adaptive-hardcore-bit, and noisy variants. -/
inductive Variant where
  | exact
  | adaptiveExact
  | noisy

-- These declarations move unchanged from the wanted module, without docstrings; the docstrings of
-- `QuantumProgram`, `Family` and `trapdoorClawFreeFamily` describe them.
attribute [nolint docBlame] Bits Context instMeasurableSpaceBits QuantumProgram.ancillas
  QuantumProgram.gates QuantumProgram.output Family.keys Family.domain Family.codomain Family.width
  Family.eval Family.invert Family.density Family.approximation Family.matching Family.injection
  Family.decodeInjection Family.good

/-- **Trapdoor claw-free function family definitions**, including the adaptive-hardcore-bit
and noisy refinements. The requested data are predicates with their complete specifications;
this does not assert that any cryptographic family exists. Finite, nonempty spaces and
polynomially bounded encodings make the probability and preparation requirements meaningful.
Efficiency uses exact fair-bit sampling with negligible time overrun, canonical deterministic
polynomial time, and the uniform circuit convention documented in `QuantumProgram.IsQPT`.
The ideal bitstring variant has a positive, efficiently given public width, so valid nonzero
masks and the fair-guessing baseline are available; only positive excess over `1/2` is bounded.
For NTCF, public approximation-support checks, inversion of both partners there, and an
inverse of the injection on its range are included from the full source definition. Good
masks have the specified width without a separate nonzero restriction. Range preparation
uses a uniform negligible squared Euclidean error up to global phase and a normalized
ancillary state, interpreting efficient preparation as preparation to negligible precision.
Source: Z. Brakerski, P. Christiano, U. Mahadev, U. Vazirani and T. Vidick,
"A cryptographic test of quantumness and certifiable randomness from a single quantum device",
arXiv:1804.00640, §3, Definition 3.1 and equations (3), (13), (14). -/
def trapdoorClawFreeFamily :
    {P : Variant → Family → Prop // ∀ v S, P v S ↔
      match v with
      | .exact => S.Exact
      | .adaptiveExact => S.AdaptiveExact
      | .noisy => S.Noisy} :=
  ⟨fun v S => match v with
    | .exact => S.Exact
    | .adaptiveExact => S.AdaptiveExact
    | .noisy => S.Noisy, fun _ _ => Iff.rfl⟩

end Cslib.TrapdoorClawFreeWanted
