# Grigoriev–Schoenebeck: linear-degree SoS lower bounds for random 3-XOR and 3-SAT

For every $\varepsilon > 0$ there is $\Delta_0(\varepsilon)$ such that for every constant $\Delta \ge \Delta_0(\varepsilon)$ there is $c = c(\Delta) > 0$ such that, with high probability, a random $3$-XOR instance (respectively random $3$-SAT instance) with $n$ variables and $\Delta n$ constraints has optimum at most $\frac{1}{2} + \varepsilon$ (respectively $\frac{7}{8} + \varepsilon$), but the degree-$c n$ sum-of-squares relaxation assigns it value $1$: there is a degree-$cn$ pseudo-expectation satisfying all constraints exactly.

## Depends on

- [Refutation of random constraint satisfaction problems](random-csp-refutation.md)
- [Degree-$d$ sum-of-squares (Lasserre) relaxation](../lasserre-hierarchy/sos-value.md)
- [Degree-$d$ pseudo-expectation](../lasserre-hierarchy/pseudo-expectation.md)

## Proof depends on

- [Unique variables in small families of random triples](unique-variables-in-random-triples.md)
- [Positive parity moments from a boundary bound](parity-moments-from-unique-variables.md)
- [Two-sided Hoeffding inequality for Bernoulli sums](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/hoeffding-bernoulli-sum-abs-tail.md)

## Expansion

Use $L=\lfloor an\rfloor$ from the random triple bound and even degree $2\lfloor L/16\rfloor$. For a clause, choose the parity opposite to the product of the three literal values at the falsifying assignment. Check the sources for the literal convention, rounding of the degree and the relation between levels and polynomial degree.

## Sources

- D. Grigoriev, "Linear lower bound on degrees of Positivstellensatz calculus proofs for the parity", Theoretical Computer Science 259 (2001) 613-622.
- G. Schoenebeck, "Linear level Lasserre lower bounds for certain k-CSPs", FOCS (2008).
