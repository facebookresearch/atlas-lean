# A definite separator after rejection

Suppose a total deterministic two-counter decider $M$ rejects $k\in\mathbb N$ in $n$ instructions, ending with both counters zero. For its [one-counter projections](counter-projections.md) $A_1,A_2$ let $\Sigma$ be the finite instruction alphabet and $L_i=L(A_i)$ for $i\in\{1,2\}$. Write $P_1$ for all prefixes of words in $L_1$, including each word itself.

The following language is [definite](definite-languages.md) and [separates](language-separation.md) $L_1$ from $L_2$:

$$
S=\{v\in L_1: |v|<n\}\ \cup\!
\bigcup_{u\in P_1,\ |u|=n}u\Sigma^*.
$$

Thus $L_1\subseteq S$ and $S\cap L_2=\varnothing$. Short words are included individually; for a word of length at least $n$, only its first $n$ letters enter the test.

## Depends on

- [Total deterministic two-counter deciders](total-two-counter-deciders.md)
- [The two one-counter projections](counter-projections.md)
- [One-counter automata and one-counter nets](one-counter-automata-and-one-counter-nets.md)
- [Definite languages](definite-languages.md)
- [Separation by a class of languages](language-separation.md)

## Proof depends on

- [Common accepted words are exactly accepting computations](common-accepted-words.md)
- [Rejection bounds common prefixes](common-prefix-bound.md)

## Sources

- W. Czerwiński and S. Lasota, [*Regular separability of one counter automata*](https://arxiv.org/pdf/1701.02808v5), *Logical Methods in Computer Science* 15(2):20 (2019), §7, proof of Proposition 31, pp. 20:24–20:25 (case (b)), and §6, p. 20:22 (expressing singletons by prefix tests).
