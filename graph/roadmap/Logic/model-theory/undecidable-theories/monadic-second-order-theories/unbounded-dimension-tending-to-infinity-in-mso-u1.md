# Unbounded dimension of an encoded vector sequence tending to infinity is definable in MSO+U1

Monadic second-order logic over $\omega$-words with the gap predicate $\mathsf U_1$ can express that the vectors encoded by two sets of positions tend to infinity and have unbounded dimension.

Let $R,I\subseteq\mathbb N$ be disjoint with $R$ infinite, and let $r_0 < r_1 < \cdots$ enumerate $R$. The encoded vector sequence $f_{R,I}$ has as its $i$th vector the tuple whose entries are the numbers $b-a+1$, listed from left to right, for the maximal intervals $\{a,a+1,\ldots,b\}\subseteq I$ of natural numbers with $r_i < a \le b < r_{i+1}$; this tuple is empty when no element of $I$ lies strictly between $r_i$ and $r_{i+1}$, and all its entries are positive. The dimension sequence $\dim(f_{R,I})$ lists the numbers of entries of these tuples, and $f_{R,I}$ tends to infinity when every natural number is an entry of only finitely many of its vectors. Elements of $I$ below $r_0$ play no role.

Let MSO+$\mathsf U_1$ be full [monadic second-order logic](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md) on $(\mathbb N,<)$, whose set variables range over all sets of positions (all subsets of $\mathbb N$), extended by the [unbounded consecutive gaps predicate](unbounded-consecutive-gaps-predicate.md) $\mathsf U_1$. There is an MSO+$\mathsf U_1$ formula $\varphi(R,I)$ with two free set variables such that, for all $R,I\subseteq\mathbb N$, $\varphi(R,I)$ holds exactly when $R$ is infinite, $R\cap I=\varnothing$, $f_{R,I}$ tends to infinity, and $\dim(f_{R,I})$ is unbounded.

## Depends on

- [Monadic second-order logic over words](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)
- [The unbounded consecutive gaps predicate](unbounded-consecutive-gaps-predicate.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

A good expansion adds a page for each of the following.

- For a vector sequence that tends to infinity, a characterization of unbounded dimension by a sub-sequence and a strict extraction of it with the asymptotic mix property (Lemma 3.3, p. 12:10, where strict extractions, domination and asymptotic mixes are defined).
- An MSO+$\mathsf U_1$ formula expressing that property for encoded vector sequences that tend to infinity (pp. 12:11–12:12).

## Sources

- M. Bojańczyk, L. Daviaud, B. Guillon, V. Penelle and A. V. Sreejith, *Undecidability of a weak version of MSO+U*, Logical Methods in Computer Science 16(1), 2020, paper 12, [doi:10.23638/LMCS-16(1:12)2020](https://doi.org/10.23638/LMCS-16(1:12)2020); read as [arXiv:1807.08506v5](https://arxiv.org/abs/1807.08506v5): the encoding of Figure 2, p. 12:6, and tending to infinity, p. 12:6; Lemma 3.1, p. 12:7, proved in Section 3.2, pp. 12:10–12:12, through Lemma 3.3, p. 12:10.
