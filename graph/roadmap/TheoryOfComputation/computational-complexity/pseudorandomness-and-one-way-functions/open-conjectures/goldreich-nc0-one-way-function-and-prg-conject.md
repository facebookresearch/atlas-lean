# Goldreich's local pseudorandom generator conjecture

Goldreich's construction applies a fixed constant-arity predicate to many random small subsets of a secret input. The conjecture asks whether, with the five-bit predicate $x_1\oplus x_2\oplus x_3\oplus x_4x_5$ and output length $n^{1+\varepsilon}$, the result is pseudorandom against every polynomial-size distinguisher.

Let $P : \{0,1\}^5 \to \{0,1\}$, $P(y_1, \dots, y_5) = y_1 \oplus y_2 \oplus y_3 \oplus (y_4 \wedge y_5)$. For integers $n \ge 5$ and $m \ge 1$, a hypergraph $H = (S_1, \dots, S_m)$ is a list of ordered $5$-tuples $S_i = (s_{i,1}, \dots, s_{i,5})$ of distinct elements of $[n]$, and

$$
f_H : \{0,1\}^n \to \{0,1\}^m, \qquad f_H(x)_i = P\bigl(x_{s_{i,1}}, \dots, x_{s_{i,5}}\bigr).
$$

For a hypergraph $H$ with $m$ tuples and a circuit $A$ with $m$ inputs, write

$$
\operatorname{adv}_A(H) = \Bigl|\Pr_{x}\bigl[A(f_H(x)) = 1\bigr] - \Pr_{y}\bigl[A(y) = 1\bigr]\Bigr|,
$$

where $x$ is uniform in $\{0,1\}^n$ and $y$ is uniform in $\{0,1\}^{m}$.

**Conjecture (Goldreich's PRG, with the predicate $P$).** There are $\varepsilon > 0$ and sets $\mathcal{H}_n$ of hypergraphs with $m(n) = \lceil n^{1+\varepsilon} \rceil$ tuples such that a hypergraph $H$ of $m(n)$ independent uniformly random tuples lies in $\mathcal{H}_n$ with probability tending to $1$, and for every family of polynomial-size circuits $A_n$ and every sequence $H_n \in \mathcal{H}_n$, the advantage $\operatorname{adv}_{A_n}(H_n)$ is a negligible function of $n$.

Security is required only for most hypergraphs, not on average over all of them: a random $H$ contains two tuples that give identical output bits (for example, a repeated tuple) with inverse-polynomial probability, and such hypergraphs are easy to distinguish.

The hypergraph $H$ is public, since the circuits are nonuniform and may depend on $H_n$. Goldreich's original candidate asks for one-wayness of $f_H$ with $m = n$ and $H$ an expander; random hypergraphs are expanding with high probability. Known spectral and semidefinite methods distinguish at stretch polynomially beyond $n^{3/2}$ for this predicate, so the conjecture is posed for small $\varepsilon$.

## Depends on

- [Pseudorandom generators in NC0 with polynomial stretch](../../../../ComputerScience/cryptography/public-key/obfuscation-and-witness-encryption/obfuscation-from-well-founded-assumptions/local-prg.md)

## Proof depends on

None.

## What would settle it

A reduction from a widely believed hardness assumption to the pseudorandomness of $f_H$ at stretch $n^{1+\varepsilon}$ would settle it positively. For every fixed $\varepsilon > 0$, a polynomial-time distinguisher with non-negligible advantage on a fraction of random hypergraphs bounded away from $0$ refutes it.

## Status

As of 2026-12-12, the cited sources pose this as an open conjecture in the versions cited; this page does not certify its present status. Applebaum's survey records the pseudorandom generator form, for typical random hypergraphs, and the evidence for it. O'Donnell and Witmer showed that with this predicate the generator resists subexponential-time linear attacks and attacks based on the Lasserre/Parrilo semidefinite hierarchy at near-optimal polynomial stretch, and that known spectral and semidefinite techniques succeed at any polynomially higher stretch. Local pseudorandom generators of polynomial stretch are among the assumptions used in constructions of indistinguishability obfuscation.

## Sources

- O. Goldreich, "Candidate one-way functions based on expander graphs", ECCC TR00-090 (2000); in *Studies in Complexity and Cryptography* (2011).
- B. Applebaum, "The cryptographic hardness of random local functions: survey", *Computational Complexity* (2016); [IACR ePrint 2015/165](https://eprint.iacr.org/2015/165).
- R. O'Donnell and D. Witmer, "Goldreich's PRG: evidence for near-optimal polynomial stretch", Proceedings of the 29th IEEE Conference on Computational Complexity (2014), [https://doi.org/10.1109/CCC.2014.9](https://doi.org/10.1109/CCC.2014.9).
