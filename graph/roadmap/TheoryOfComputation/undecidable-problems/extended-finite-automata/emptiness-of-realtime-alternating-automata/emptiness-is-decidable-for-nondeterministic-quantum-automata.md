# Emptiness is decidable for nondeterministic quantum automata

A [nondeterministic quantum finite automaton](quantum-finite-automata.md) (NQFA) is a quantum finite automaton $M$
read as accepting the words of positive acceptance probability, $\{w : f_M(w) > 0\}$, so its
language is empty exactly when every word is accepted with probability $0$.

**Theorem (Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz).** The emptiness
problem for nondeterministic quantum finite automata whose operation elements and accepting
projection $P_a$ have algebraic entries — each algebraic number given by its minimal
polynomial over $\mathbb{Q}$ and an isolating rectangle in the complex plane, or an
isolating interval for a real root — is decidable; with the entries
restricted to rational numbers the decision is [polynomial-time computable](../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md) in the
binary size of the description (Theorem 4.1 and its proof).

For rational amplitudes the argument compares the given automaton with a fixed
one-state automaton that accepts every word with probability $0$: the two have the same
acceptance probability function exactly when the given automaton's language is empty, and
equivalence of rational-amplitude quantum finite automata is decidable in polynomial time.
For algebraic amplitudes the source instead minimises the given automaton and tests whether
a minimal equivalent automaton has one state and zero accepting projection, so that it accepts
no word.

## Depends on

- [Quantum finite automata](quantum-finite-automata.md)
- [Polynomial-time computable functions](../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

Both steps the source cites from earlier work, and neither has a page yet; the `## Expansion`
section lists them.

## Expansion

This page becomes ready once:

- the equivalence of quantum finite automata with rational amplitudes is decidable in
  polynomial time — Li, Qiu, Zou, Li, Wu and Mateus, *Theoretical Computer Science* 419
  (2012), 73–91, resting on Tzeng, *SIAM Journal on Computing* 21 (1992) 2, for probabilistic
  automata (proof prerequisite; not yet stated);
- a minimal equivalent quantum finite automaton is computable when the amplitudes are
  algebraic — Mateus, Qiu and Li, *Information and Computation* 218 (2012), 36–53, whose
  coverage of the general superoperator model has to be checked (proof prerequisite; not yet
  stated).

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", *Logical Methods in Computer Science* 15(3), 2019, paper 22, doi:[10.23638/LMCS-15(3:22)2019](https://doi.org/10.23638/LMCS-15(3:22)2019); numbering of arXiv:1407.0334v5 ([arXiv](https://arxiv.org/abs/1407.0334v5)): Theorem 4.1 with its proof and the paragraph after it on algebraic amplitudes.
