# Matching is undecidable on Neary's five-pair family

No algorithm decides whether there is a match for the five-pair instances obtained from Turing machine computations in Neary's proof of Theorem 11. Here a match is a nonempty sequence of pair indices for which the concatenated first and second words agree.

The family consists of the outputs of the following simulation. Starting with a Turing machine and its input, Neary uses the binary tag system constructed in the proof of Lemma 9, with the padding chosen in the proof of Theorem 11. Write $\beta$ for its deletion number and $v=u_0\cdots u_\ell$ for the word over $\{b,c\}$ in its rules $b\to b$ and $c\to vb$. Its prescribed initial word is $u_{\beta-1}\cdots u_\ell b$. Encode the symbols by $h(b)=10^\beta1$ and $h(c)=1$, extending $h$ by concatenation. The five binary word pairs are

$$
\begin{aligned}
P=\{& (1,1h(v)10),\ (10^\beta1,110),\ (10^\beta1,0),\\
    & (1,0),\ (10^\beta1111,1111)\}.
\end{aligned}
$$

Here $0^\beta$ is a string of $\beta$ zeros. The parameters come from the simulation; the statement does not assume that arbitrary choices of $v$ and $\beta$ simulate a Turing machine.

## Proof sketch

In Lemma 9 a cyclic tag system appends a distinguished word exactly when the simulated Turing machine halts. The constructed binary tag system halts on its prescribed word exactly when that appendant is produced. In Theorem 11 the unmatched suffix of a partial match encodes the binary tag system's dataword. With the chosen padding, halting leaves a single $b$, and the last pair displayed above closes the match. Conversely, the first pair is forced and departures from the simulation cannot yield a match. Thus $P$ has a match if and only if the simulated computation halts.

## Depends on

- [The Post correspondence problem](../../post-correspondence-problem/pcp.md)
- [Tag systems and cyclic tag systems](../../../equivalence-of-models/tag-systems/tag-systems-and-cyclic-tag-systems.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

Separate the prescribed-input tag simulation of Lemma 9 from the matching simulation of Theorem 11, including the choice of padding and the converse that excludes matches that depart from a simulated computation.

## Sources

- T. Neary, [“Undecidability in Binary Tag Systems and the Post Correspondence Problem for Five Pairs of Words”](https://doi.org/10.4230/LIPIcs.STACS.2015.649), *STACS 2015*, LIPIcs 30, pp. 649–661: Lemma 9 and its proof, pp. 655–656 (the prescribed input and halting simulation); §4, Definition 10 and proof of Theorem 11, pp. 659–660 (the five pairs, equation (12), padding, and both directions of the matching criterion).
