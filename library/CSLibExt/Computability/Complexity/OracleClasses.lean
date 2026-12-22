/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.QuantumGates.GateAction

/-!
# BQP and average-case polynomial time relative to an oracle

Two classes of decision problems relative to an oracle `O : List Bool → Bool`, built on the
circuit model and the oracle machines of `Cslib.Complexity.Classes`:

* `BQPWithOracle O` is `BQP` with oracle gates beside the 2-local gates. The oracle gate with
  query qubits `i, i + 1, …, j - 1` and answer qubit `j < N` permutes the basis indices by
  `oracleFlip O N i j`, which flips qubit `j` exactly when `O` is true at the bits of the index
  at the query qubits (`applyOracleGate`). This permutation is an involution
  (`oracleFlip_oracleFlip`), so an oracle gate maps basis states to basis states
  (`applyOracleGate_single`) and a circuit of well-formed gates preserves the squared norm of
  every state (`sqNorm_applyOracleCircuit`).
* `AvgPWithOracle O` consists of the decision problems that some decision problem of
  `PWithOracle O` agrees with on all but a fraction of the bitstrings of each length `n`, the
  fraction tending to `0` as `n → ∞`; it contains `PWithOracle O`
  (`pWithOracle_subset_avgPWithOracle`).

## References

* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, Section 2.4 (the query
  `|i, b⟩ ↦ |i, b ⊕ xᵢ⟩`).
* Scott Aaronson, Andris Ambainis, "The need for structure in quantum speedups", Theory of
  Computing 10 (2014), Section 1.1 (the class AvgP); arXiv:0911.0996.
-/

@[expose] public section

namespace Cslib.Complexity.Classes

set_option autoImplicit false

open MetaMathlibExt.ComplexityTheory

/-! ### Oracle gates -/

/-- **Oracle flip of a basis index.** Let $O$ be a function from bitstrings to booleans, let
$N$, $i$ and $j$ be natural numbers, and let $s \in \{0, \dots, 2^N - 1\}$ be a basis index.
Write $s_k = \lfloor s / 2^k \rfloor \bmod 2$ for the binary digit of $s$ at position $k$ and
$y = (s_i, s_{i+1}, \dots, s_{j-1})$ for the list of the digits at the positions
$i, \dots, j - 1$, read as booleans with $1$ as true ($y$ is empty when $j \le i$). The oracle
flip of $s$ is the index $(s \oplus 2^j) \bmod 2^N$, with $\oplus$ the bitwise exclusive or, if
$O(y)$ is true, and $s$ otherwise.

Source: R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, Section 2.4, p. 17
(the query $|i, b\rangle \mapsto |i, b \oplus x_i\rangle$). -/
def oracleFlip (O : List Bool → Bool) (N i j : ℕ) (s : Fin (2 ^ N)) : Fin (2 ^ N) :=
  if O ((List.range (j - i)).map fun k => decide (qBit (i + k) s.val = 1)) then
    QuantumGates.flipBit N j s
  else s

/-- **Applying an oracle gate to a state.** For a function $O$ from bitstrings to booleans,
natural numbers $N$, $i$ and $j$ and a state vector $\psi$ on $N$ qubits, a function from
$\{0, \dots, 2^N - 1\}$ to $\mathbb{C}$, the state whose amplitude at each basis index $s$ is
$\psi(s')$, where $s'$ is the oracle flip of $s$ for $O$, $N$, $i$ and $j$: the index $s$ with its
binary digit at position $j$ flipped when $j < N$ and $O$ is true at the digits
$(s_i, \dots, s_{j-1})$ of $s$, and $s$ itself otherwise.

Source: R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, Section 2.4, p. 17
(the query $|i, b\rangle \mapsto |i, b \oplus x_i\rangle$). -/
def applyOracleGate (O : List Bool → Bool) (N i j : ℕ) (ψ : Fin (2 ^ N) → ℂ) :
    Fin (2 ^ N) → ℂ :=
  fun s => ψ (oracleFlip O N i j s)

/-- **The oracle flip is an involution.** For every function $O$ from bitstrings to booleans,
all natural numbers $N$, $i$, $j$ and every basis index $s \in \{0, \dots, 2^N - 1\}$, applying
the oracle flip for $O$, $N$, $i$ and $j$ twice to $s$ gives back $s$.

Source: derived here. -/
theorem oracleFlip_oracleFlip (O : List Bool → Bool) (N i j : ℕ) (s : Fin (2 ^ N)) :
    oracleFlip O N i j (oracleFlip O N i j s) = s := by
  have hquery : ((List.range (j - i)).map fun k =>
      decide (qBit (i + k) (QuantumGates.flipBit N j s).val = 1)) =
      (List.range (j - i)).map fun k => decide (qBit (i + k) s.val = 1) := by
    refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.mp hk
    rw [QuantumGates.qBit_flipBit_of_ne (by omega)]
  by_cases hO : O ((List.range (j - i)).map fun k => decide (qBit (i + k) s.val = 1)) = true
  · have h₁ : oracleFlip O N i j s = QuantumGates.flipBit N j s := by
      simp only [oracleFlip, hO, ↓reduceIte]
    rw [h₁]
    simp only [oracleFlip, hquery, hO, ↓reduceIte]
    exact QuantumGates.flipBit_flipBit N j s
  · have h₁ : oracleFlip O N i j s = s := by
      simp only [oracleFlip, hO, Bool.false_eq_true, ↓reduceIte]
    rw [h₁, h₁]

/-- **An oracle gate maps basis states to basis states.** For every function $O$ from bitstrings
to booleans, all natural numbers $N$, $i$, $j$ and every basis index
$t \in \{0, \dots, 2^N - 1\}$, applying the oracle gate for $O$, $N$, $i$ and $j$ to the basis
state $|t\rangle$, the vector with entry $1$ at $t$ and $0$ elsewhere, gives the basis state
$|t'\rangle$, where $t'$ is the oracle flip of $t$ for $O$, $N$, $i$ and $j$.

Source: derived here. -/
theorem applyOracleGate_single (O : List Bool → Bool) (N i j : ℕ) (t : Fin (2 ^ N)) :
    applyOracleGate O N i j (Pi.single t 1) = Pi.single (oracleFlip O N i j t) 1 := by
  funext s
  by_cases hs : s = oracleFlip O N i j t
  · subst hs
    simp only [applyOracleGate, oracleFlip_oracleFlip, Pi.single_eq_same]
  · have hne : oracleFlip O N i j s ≠ t := by
      intro h
      apply hs
      rw [← h, oracleFlip_oracleFlip]
    simp only [applyOracleGate, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hs]

/-- **An oracle gate preserves the squared norm.** For every function $O$ from bitstrings to
booleans, all natural numbers $N$, $i$, $j$ and every state vector $\psi$ on $N$ qubits, the
squared norm $\sum_s |\psi(s)|^2$ of the state obtained by applying the oracle gate for $O$, $N$,
$i$ and $j$ to $\psi$ equals that of $\psi$.

Source: derived here. -/
theorem sqNorm_applyOracleGate (O : List Bool → Bool) (N i j : ℕ) (ψ : Fin (2 ^ N) → ℂ) :
    sqNorm (applyOracleGate O N i j ψ) = sqNorm ψ := by
  have hinv : Function.Involutive (oracleFlip O N i j) := oracleFlip_oracleFlip O N i j
  unfold sqNorm applyOracleGate
  exact Equiv.sum_comp (hinv.toPerm _) fun s => (starRingEnd ℂ (ψ s) * ψ s).re

/-! ### Quantum circuits with oracle gates and `BQP` relative to an oracle -/

/-- **Gate of a quantum oracle circuit.** A pair of a boolean and an encoded 2-local gate
$(i, j, e)$. With the boolean false it encodes the 2-local gate $(i, j, e)$ on the qubits $i$ and
$j$ with entries $e$; with the boolean true it encodes the oracle gate with query qubits
$i, i + 1, \dots, j - 1$ and answer qubit $j$, and $e$ is not used.

Source: derived here. -/
abbrev OracleCircuitGate := Bool × QGate

/-- **Well-formed gate of a quantum oracle circuit.** On $N$ qubits, a gate $(\mathrm{false}, g)$
is well-formed when the 2-local gate $g = (i, j, e)$ is, that is, when $i < j < N$ and the
$4 \times 4$ matrix $U$ encoded by $e$ satisfies $U^* U = I$, and an oracle gate
$(\mathrm{true}, (i, j, e))$ is well-formed when $i \le j < N$.

Source: derived here. -/
def OracleCircuitGateWellFormed (N : ℕ) (g : OracleCircuitGate) : Prop :=
  if g.1 then g.2.1 ≤ g.2.2.1 ∧ g.2.2.1 < N else QGateWellFormed N g.2

/-- **Applying a quantum oracle circuit to a state.** For a function $O$ from bitstrings to
booleans, a state vector $\psi$ on $N$ qubits and a list of oracle-circuit gates
$g_1, \dots, g_k$, the state obtained by applying $g_1$ to $\psi$, then $g_2$ to the result, and
so on up to $g_k$, where a gate $(\mathrm{false}, g)$ acts as the 2-local gate $g$ on $N$
qubits and a gate $(\mathrm{true}, (i, j, e))$ acts as the oracle gate for $O$, $N$, $i$ and $j$
defined above. For the empty list it is $\psi$ itself.

Source: derived here. -/
def applyOracleCircuit (O : List Bool → Bool) (N : ℕ) (gates : List OracleCircuitGate)
    (ψ : Fin (2 ^ N) → ℂ) : Fin (2 ^ N) → ℂ :=
  gates.foldl
    (fun ψ g => if g.1 then applyOracleGate O N g.2.1 g.2.2.1 ψ else applyGate N g.2 ψ) ψ

/-- **A circuit of well-formed oracle-circuit gates preserves the squared norm.** For every
function $O$ from bitstrings to booleans, every list of oracle-circuit gates each well-formed on
$N$ qubits and every state vector $\psi$ on $N$ qubits, the squared norm $\sum_s |\psi(s)|^2$ of
the state obtained by applying the circuit to $\psi$ equals that of $\psi$.

Source: derived here. -/
theorem sqNorm_applyOracleCircuit (O : List Bool → Bool) {N : ℕ} {gates : List OracleCircuitGate}
    (hgates : ∀ g ∈ gates, OracleCircuitGateWellFormed N g) (ψ : Fin (2 ^ N) → ℂ) :
    sqNorm (applyOracleCircuit O N gates ψ) = sqNorm ψ := by
  induction gates generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    have hstep : sqNorm (if g.1 then applyOracleGate O N g.2.1 g.2.2.1 ψ
        else applyGate N g.2 ψ) = sqNorm ψ := by
      have hg := hgates g List.mem_cons_self
      cases hb : g.1
      · simp only [OracleCircuitGateWellFormed, hb, Bool.false_eq_true, ↓reduceIte] at hg
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact sqNorm_applyGate hg ψ
      · simp only [↓reduceIte]
        exact sqNorm_applyOracleGate O N g.2.1 g.2.2.1 ψ
    change sqNorm (applyOracleCircuit O N gs
      (if g.1 then applyOracleGate O N g.2.1 g.2.2.1 ψ else applyGate N g.2 ψ)) = sqNorm ψ
    rw [ih (fun g' hg' => hgates g' (List.mem_cons_of_mem g hg')), hstep]

/-- **BQP relative to an oracle.** For a function $O$ from bitstrings to booleans, the class
$\mathrm{BQP}^O$ consists of the decision problems $L$ for which there are polynomials $a$ and
$s$ with natural-number coefficients and a map sending each bitstring $x$ to a list of
oracle-circuit gates, computable in polynomial time with respect to the canonical bitstring
encodings, such that, for every bitstring $x$, with $n = |x|$ and $N = n + a(n)$: the list has at
most $s(n)$ gates; each gate is well-formed on $N$ qubits, that is, either a 2-local gate on
qubits $i < j < N$ whose $4 \times 4$ matrix, with entries of rational real and imaginary parts,
is unitary, or an oracle gate with query qubits $i, \dots, j - 1$ and answer qubit $j$ for some
$i \le j < N$, which replaces the amplitude of each basis index $t$ by that of the index $t$ with
its digit at position $j$ flipped if $O(t_i, \dots, t_{j-1})$ is true; and after the gates are
applied in order to the state with $x$ in the computational basis on the $n$ low-order qubits and
$a(n)$ ancilla qubits in state $0$, the probability that qubit $0$ measures $1$ is at least $2/3$
if $L(x)$ is true and at most $1/3$ if $L(x)$ is false.

Source: R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, Section 2.4, p. 17
(the query $|i, b\rangle \mapsto |i, b \oplus x_i\rangle$, which the oracle gate makes); the
gates, the initial state and the acceptance condition are otherwise those of the class
$\mathrm{BQP}$ without an oracle. -/
def BQPWithOracle (O : List Bool → Bool) : DecisionComplexityClass :=
  {L | ∃ a s : Polynomial ℕ, ∃ gates : List Bool → List OracleCircuitGate,
    IsPolyTime gates ∧
    (∀ x, (gates x).length ≤ s.eval x.length) ∧
    (∀ x, ∀ g ∈ gates x, OracleCircuitGateWellFormed (x.length + a.eval x.length) g) ∧
    ∀ x,
      (L x = true →
        2 / 3 ≤ acceptProb
          (applyOracleCircuit O (x.length + a.eval x.length) (gates x)
            (bqpInitState x (a.eval x.length)))) ∧
      (L x = false → acceptProb
          (applyOracleCircuit O (x.length + a.eval x.length) (gates x)
            (bqpInitState x (a.eval x.length))) ≤ 1 / 3)}

/-! ### Average-case polynomial time relative to an oracle -/

/-- **Average-case polynomial time relative to an oracle.** For a function $O$ from bitstrings to
booleans, the class $\mathrm{AvgP}^O$ consists of the decision problems $L$ for which there is a
decision problem $L'$ in $\mathrm{P}^O$ such that the fraction
$|\{x \in \{0,1\}^n : L(x) \ne L'(x)\}| / 2^n$ of the bitstrings $x$ of length $n$ with
$L(x) \ne L'(x)$ tends to $0$ as $n \to \infty$. That is, some polynomial-time algorithm with
oracle $O$ solves a $1 - o(1)$ fraction of the instances of size $n$.

Source: Scott Aaronson, Andris Ambainis, "The need for structure in quantum speedups", Theory of
Computing 10 (2014), article 6, published version, Section 1.1, p. 137; arXiv:0911.0996. -/
def AvgPWithOracle (O : List Bool → Bool) : DecisionComplexityClass :=
  {L | ∃ L' ∈ PWithOracle O, Filter.Tendsto
    (fun n : ℕ => (Set.ncard {x : Fin n → Bool | L (List.ofFn x) ≠ L' (List.ofFn x)} : ℝ) / 2 ^ n)
    Filter.atTop (nhds 0)}

/-- **Polynomial time relative to an oracle is contained in average-case polynomial time.** For
every function $O$ from bitstrings to booleans, every decision problem in $\mathrm{P}^O$ is in
$\mathrm{AvgP}^O$.

Source: derived here. -/
theorem pWithOracle_subset_avgPWithOracle (O : List Bool → Bool) :
    PWithOracle O ⊆ AvgPWithOracle O := by
  intro L hL
  refine ⟨L, hL, ?_⟩
  simp only [ne_eq, not_true_eq_false, Set.ofPred_false, Set.ncard_empty, Nat.cast_zero,
    zero_div]
  exact tendsto_const_nhds

end Cslib.Complexity.Classes
