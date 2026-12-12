# Block coding outside a proper binary subshift

The block-coding step in Guillon and Richard's binary simulation asks for a code outside a prescribed subshift. Let $B=\{0,1\}$, let $\Sigma\subsetneq B^{\mathbb Z}$ be a subshift, and let $C$ be a finite alphabet. Write $L_k(\Sigma)$ for the length-$k$ words occurring in configurations of $\Sigma$.

## Expansion

For these data, Lemma 3.1 calls for a positive length $k$, a strongly freezing language $E\subseteq B^k\setminus L_k(\Sigma)$, and a bijection

$$
\xi:L_k(\Sigma)\times C\longrightarrow E.
$$

A construction must account for all shifts $1\le i<k$ in the nonoverlap condition, as well as the forbidden language and the size of the code.

## Depends on

- [Subshifts over monoids and groups](../group-foundations/subshifts-on-groups.md)
- [Finite patterns and cylinders](../group-foundations/finite-patterns-and-cylinders.md)
- [Strongly freezing words and languages](strongly-freezing-languages.md)

## Proof depends on

- [Every subshift is determined by its forbidden patterns](../group-foundations/subshifts-and-forbidden-patterns.md)

## Sources

- Pierre Guillon and Gaétan Richard, [*Revisiting the Rice Theorem of Cellular Automata*](https://doi.org/10.4230/LIPIcs.STACS.2010.2474), STACS 2010, pp. 442–445, Definition 1.1, the language notation in §1, and the specification in Lemma 3.1.
