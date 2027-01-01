# The complement of the nested padded codes is a real-time one-counter ω-language

Let $\Sigma=\{a,b\}$, $\Gamma=\{a,b,E\}$ and $\Omega=\{a,b,E,A,B,F,0\}$,
with seven distinct letters in $\Omega$. Fix an integer $K\ge 2$. For
$\sigma\in\Sigma^\omega$ and $x\in\Gamma^\omega$, put

$$
\begin{aligned}
g(\sigma)&=\sigma_1 E^{20}\sigma_2 E^{20^2}\sigma_3 E^{20^3}\cdots,\\
h_K(x)&=x_1\,0^K x_2\,0^{K^2}x_3\,0^{K^3}\cdots .
\end{aligned}
$$

In $h_K(g(\sigma))$ every letter of $g(\sigma)$, including each $E$, has its
own block of zeros. The map $\sigma\mapsto h_K(g(\sigma))$ is injective:
erasing all zeros and then all occurrences of $E$ recovers $\sigma$.

From $K$ one can compute a real-time Büchi one-counter automaton over $\Omega$
whose language is

$$
\Omega^\omega\setminus h_K\bigl(g(\Sigma^\omega)\bigr).
$$

More precisely, the automaton can choose between two tests and accept if
either succeeds:

1. The input is outside $h_K(\Gamma^\omega)$.
2. The subsequence of nonzero letters is infinite, consists only of letters in
   $\Gamma$ and lies outside $g(\Sigma^\omega)$.

The second test reads each zero without advancing the simulated inner automaton
or changing its counter. Only steps on nonzero letters count as visits to an
accepting state in this test.

## Depends on

- [Real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md)
- [Computable maps on coded sets](../../../degrees-and-hierarchies/many-one-reducible-mk.md), using primitive recursive encodings and decodings of finite automaton descriptions.

## Proof depends on

- [One counter detects errors in geometric padding](complement-of-geometric-padding.md), with marker $0$ and multiplier $K$ for the outer test and marker $E$ and multiplier $20$ for the inner test.

## Related topics

- [Real-time Büchi counter automata for Σ¹₁ sets of infinite words](real-time-counter-automata-for-sigma-one-one-sets.md) uses $g$.
- [One counter simulates several counters on padded words](several-counters-simulated-by-one-on-padded-words.md) uses $h_K$ for a particular choice of $K$.

## Sources

- Olivier Finkel, "Highly Undecidable Problems For Infinite Computations", *RAIRO - Theoretical Informatics and Applications* 43(2), 2009, pp. 339–364, doi:[10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001), in the numbering of arXiv:0901.0373v1, Lemmas 3.7 and 3.8 (not read; unverified), for the use of the complement of a set of codes. The statement is derived here.
