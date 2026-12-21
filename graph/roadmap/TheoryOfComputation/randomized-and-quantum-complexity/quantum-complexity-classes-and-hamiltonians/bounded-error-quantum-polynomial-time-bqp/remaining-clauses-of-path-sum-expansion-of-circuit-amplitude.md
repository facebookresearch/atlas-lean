# Acceptance probabilities of Gaussian-rational circuits as GapP ratios

Let $x \mapsto C_x$ be a polynomial-time computable family of polynomial-size circuits in the
encoded gate model of BQP. On a bitstring $x$ of length $n$, the circuit acts on $n+a(n)$ qubits,
where $a$ is a fixed polynomial with natural-number coefficients. Each gate is well formed and
its Gaussian-rational entries have polynomially many bits.

For each gate, take as a common denominator of the real and imaginary parts of its entries the
product of the denominators in its encoded entry list, counting a stored zero denominator as $1$.
Let $D(x)$ be the product of these common denominators over the gates of $C_x$, with empty product $1$.

## Expansion

- The class GapP of differences of two $\#P$ functions, with subtraction in $\mathbb Z$.
- Closure of GapP under sums over bitstrings of a prescribed polynomial length and products
  of polynomially many uniformly specified factors.
- Polynomial-time computability of the positive integer $D(x)$ from $x$.
- For every $x$ and output basis state $y$, the amplitude at $y$ after $C_x$ acts on the BQP
  initial state is $(A(x,y)+iB(x,y))/D(x)$. Both $A(x,y)$ and $B(x,y)$ are sums over paths
  from the initial basis state to $y$ of integers computable in polynomial time from $x$ and the path.
- For each such family there is a function $f$ in GapP such that for every $x$ the acceptance
  probability of $C_x$ on the BQP initial state is $f(x)/D(x)^2$.

## Depends on

- [Polynomial-time computable functions](../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [BQP](../../../complexity-classes/time-and-space-complexity-classes/bqp.md)
- [Encoded 2-local quantum gate](../../../complexity-classes/time-and-space-complexity-classes/qgate.md)
- [Gaussian-rational encodings](exact-gaussian-rational-quantum-gates/grat.md)
- [Matrix encoded by a list of entries](../../../complexity-classes/time-and-space-complexity-classes/matrix-of-entries.md)
- [Well-formed quantum gate](../../../complexity-classes/time-and-space-complexity-classes/qgate-well-formed.md)
- [Initial state of a BQP computation](../../../complexity-classes/time-and-space-complexity-classes/bqp-init-state.md)
- [Applying a quantum circuit to a state](../../../complexity-classes/time-and-space-complexity-classes/apply-circuit.md)
- [End of a computational path](path-end.md)
- [Acceptance probability of a quantum state](../../../complexity-classes/time-and-space-complexity-classes/accept-prob.md)
- [The counting class $\#P$](../../../complexity-classes/time-and-space-complexity-classes/sharp-p.md)

## Proof depends on

- [Path-sum expansion of quantum circuit amplitudes](path-sum-expansion-of-quantum-circuit-amplitudes.md)
- [Gate entries times the gate denominator](gate-matrix-mul-gate-denom.md)
- [Cleared and path-sum amplitudes](amp-num-eq-amp-sum-mul.md)
- [Integer path expansion](amp-num-eq-sum-path-num.md)
- [Explicit scaled acceptance](accept-prob-scaled-eq-acc-weight.md)

## Sources

- L. Fortnow and J. Rogers, "Complexity limitations on quantum computation", arXiv:cs/9811023, Lemma 3.2 (for a polynomial-time quantum Turing machine with amplitudes $w/5$, $|w| \le 5$, the acceptance probability is $f(x)/5^{2t(|x|)}$ with $f$ in GapP) and Theorem 2.2 (closure properties of GapP); the same path-sum argument gives the Gaussian-rational case. <https://arxiv.org/abs/cs/9811023>
- S. Aaronson, MIT 6.845 Quantum Complexity Theory, Lecture 4 (scribe notes), §2.5–2.6 (BQP ⊆ P$^{\#P}$ and BQP ⊆ PP via sums over paths, informal). <https://old.ocw.mit.edu/courses/electrical-engineering-and-computer-science/6-845-quantum-complexity-theory-fall-2010/lecture-notes/MIT6_845F10_lec04.pdf>
