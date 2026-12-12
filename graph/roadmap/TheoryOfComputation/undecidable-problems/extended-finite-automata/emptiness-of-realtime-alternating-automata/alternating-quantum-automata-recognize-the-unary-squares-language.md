# Alternating quantum automata recognize the unary squares language

Let $\mathrm{USQUARE} = \{1^m \mid m = n^2 \text{ for some } n \ge 0\}$.

**Theorem (Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz).** $\mathrm{USQUARE}$ is
recognized by an [alternating quantum finite automaton](alternating-quantum-finite-automata.md) with two alternations.

The automaton of the source has two classical existential states, the initial one and an
auxiliary rejecting one, and two classical universal states, one of them the only accepting
state; its quantum register has four states. Reading the input, it stays in the existential
part for $m - 1$ letters and then passes to the universal part for the remaining $n - m + 1$:
it picks $m$ existentially and then verifies universally that $n = m^2$, the verification
being carried by the superoperators the source gives for the end-marker and for the letter in
each part. On an input that is not a perfect square every existential choice is falsified in
the universal part. The automaton also decides the empty input correctly.

Two alternations are what the result needs: an automaton with existential states only, or
with universal states only, recognizes a stochastic language of the exclusive or the
co-exclusive family, and neither family contains a nonregular unary language.

## Depends on

- [Alternating quantum finite automata](alternating-quantum-finite-automata.md)
- [Quantum finite automata](quantum-finite-automata.md)

## Proof depends on

None.

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", *Logical Methods in Computer Science* 15(3), 2019, paper 22, doi:[10.23638/LMCS-15(3:22)2019](https://doi.org/10.23638/LMCS-15(3:22)2019). Read in arXiv:1407.0334v5 ([arXiv](https://arxiv.org/abs/1407.0334v5)): Theorem 4.3 with its proof, which uses the programming techniques of the source's
  reference [35] (Abuzer Yakaryılmaz, "Quantum alternation", *Lobachevskii Journal of
  Mathematics* 37(6), 2016, pp. 637–649), and the paragraph before Theorem 4.3 for the two
  families of stochastic languages and their unary languages.
