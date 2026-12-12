# Alternating quantum automata recognize the unary squares language

Let $\mathrm{USQUARE} = \{a^n : n = m^2 \text{ for some } m \ge 0\}$ over the one-letter
alphabet $\{a\}$; the source writes the letter as $1$.

**Theorem (Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz).** $\mathrm{USQUARE}$ is
recognized by an [alternating quantum finite automaton](alternating-quantum-finite-automata.md)
with two alternations: each classical state is existential or universal, and no transition
leads from a universal state to an existential one, so every computation path has at most an
existential block followed by a universal one.

The automaton of the source has two classical existential states, the initial one and an
auxiliary rejecting one, and two classical universal states, one of them the only accepting
state; its quantum register has four states. For a positive candidate $m$ it stays in the
existential part for $m - 1$ letters and then passes to the universal part for the remaining
$n - m + 1$: it picks $m$ existentially and then verifies universally that $n = m^2$, the
verification being carried by the superoperators the source gives for the end-marker and for
the letter in each part. On an input that is not a perfect square every existential choice is
falsified in the universal part. The empty word is handled separately, since $m = 0$ would
give $-1$ letters; the automaton decides it correctly.

## Depends on

- [Alternating quantum finite automata](alternating-quantum-finite-automata.md)
- [Quantum finite automata](quantum-finite-automata.md)

## Proof depends on

None.

## Remarks

The authors note that either single branching mode alone recognizes only regular unary languages.

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", *Logical Methods in Computer Science* 15(3), 2019, paper 22, doi:[10.23638/LMCS-15(3:22)2019](https://doi.org/10.23638/LMCS-15(3:22)2019). Read in arXiv:1407.0334v5 ([arXiv](https://arxiv.org/abs/1407.0334v5)): Theorem 4.3 with its proof, which uses the programming techniques of the source's
  reference [35] (Abuzer Yakaryılmaz, "Quantum alternation", *Lobachevskii Journal of
  Mathematics* 37(6), 2016, pp. 637–649), and the paragraph before Theorem 4.3 for the two
  families of stochastic languages and their unary languages.
