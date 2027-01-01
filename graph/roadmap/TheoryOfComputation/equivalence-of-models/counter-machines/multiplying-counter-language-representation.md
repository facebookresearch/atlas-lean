# Multiplying counter machines represent computably enumerable languages

Let $L\subseteq\{1,2\}^*$ be a language accepted by a Turing machine. For a word $w=x_1\cdots x_n$ define its natural-number encoding by

$$
\operatorname{enc}(w)=\sum_{t=1}^{n}3^{t-1}x_t,
\qquad \operatorname{enc}(\varepsilon)=0.
$$

A [multiplying counter machine](multiplying-counter-machine.md) $M$ can be effectively constructed from the Turing machine so that, for every $i\in\mathbb N$,

$$
\bigl(\exists j\in\mathbb N:\ (q_0,2^i)\vdash_M^*(q_f,j)\bigr)
\quad\Longleftrightarrow\quad
\bigl(\exists w\in L:\ \operatorname{enc}(w)=i\bigr).
$$

The input register contains $2^i$, not $i$. The encoding has digits $1$ and $2$, with the first letter in the least significant ternary position. Numbers that encode no word in $L$ do not lead to the final state; the empty word is covered by $i=0$, whose initial register value is $1$.

## Depends on

- [Multiplying counter machines](multiplying-counter-machine.md)
- [Recognizability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

The prerequisites of the simulation proof still need to be recorded; see the Expansion.

## Expansion

Break down the simulation argument of Hartmanis and Hopcroft's 1970 paper into its prerequisites, from that proof rather than from an assumed correspondence with ordinary counter-machine instructions. Kutrib and Malcher's Theorem 10 restates the representation theorem with this attribution, but does not give its proof. Keep this page marked as still to break down until the simulation's prerequisites have been recorded.

## Sources

- M. Kutrib and A. Malcher, *Reversible Computations of One-Way Counter Automata*, NCMA 2022, EPTCS 367, pp. 126–142, Section 4, Theorem 10, p. 137, <https://doi.org/10.4204/EPTCS.367.9>. The theorem is credited there to J. Hartmanis and J. E. Hopcroft, *What Makes Some Language Theory Problems Undecidable*, J. Comput. Syst. Sci. 4 (1970), 368–376, <https://doi.org/10.1016/S0022-0000(70)80018-6>. The passage read is Theorem 10 in [arXiv:2208.14720v1](https://arxiv.org/abs/2208.14720v1), not a separately checked proof in the 1970 paper.
