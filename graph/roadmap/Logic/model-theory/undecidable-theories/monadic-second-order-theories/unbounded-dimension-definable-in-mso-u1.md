# Unbounded dimension of an encoded vector sequence is definable in MSO+U1

Monadic second-order logic over $\omega$-words with the gap predicate $\mathsf U_1$ can express that the vectors encoded by two sets of positions have unbounded dimension.

Let $R,I\subseteq\mathbb N$ be disjoint with $R$ infinite, and let $r_0 < r_1 < \cdots$ enumerate $R$. The encoded vector sequence $f_{R,I}$ has as its $i$th vector the tuple whose entries are the numbers $b-a+1$, listed from left to right, for the maximal intervals $\{a,a+1,\ldots,b\}\subseteq I$ of natural numbers with $r_i < a \le b < r_{i+1}$; this tuple is empty when no element of $I$ lies strictly between $r_i$ and $r_{i+1}$, and all its entries are positive. The dimension sequence $\dim(f_{R,I})$ lists the numbers of entries of these tuples. Elements of $I$ below $r_0$ play no role.

Let MSO+$\mathsf U_1$ be full [monadic second-order logic](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md) on $(\mathbb N,<)$, whose set variables range over all sets of positions (all subsets of $\mathbb N$), extended by the [unbounded consecutive gaps predicate](unbounded-consecutive-gaps-predicate.md) $\mathsf U_1$. There is an MSO+$\mathsf U_1$ formula $\varphi(R,I)$ with two free set variables such that, for all $R,I\subseteq\mathbb N$, $\varphi(R,I)$ holds exactly when $R$ is infinite, $R\cap I=\varnothing$, and $\dim(f_{R,I})$ is unbounded, that is, for every $k\in\mathbb N$ some vector of $f_{R,I}$ has at least $k$ entries.

## Depends on

- [Monadic second-order logic over words](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)
- [The unbounded consecutive gaps predicate](unbounded-consecutive-gaps-predicate.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

A good expansion adds a page for each of the following.

- A vector sequence has unbounded dimension exactly when it has a sub-extraction that tends to infinity and has unbounded dimension, or an interval-closed sub-extraction whose entries are bounded and whose dimension is unbounded (Lemma 3.2). Here a sub-extraction keeps infinitely many of the vectors and at least one entry of each kept vector; it is interval-closed when the kept entries of each vector are consecutive; a sequence tends to infinity when each number occurs in only finitely many of its vectors.
- For a vector sequence that tends to infinity, unbounded dimension is definable in MSO+$\mathsf U_1$ (Lemma 3.1).

Lemma 2.4 combines them: Lemma 3.1 handles the first alternative of Lemma 3.2, and the second is expressed directly with the unbounded gaps predicate.

## Sources

- M. Bojańczyk, L. Daviaud, B. Guillon, V. Penelle and A. V. Sreejith, *Undecidability of a weak version of MSO+U*, Logical Methods in Computer Science 16(1), 2020, paper 12, [doi:10.23638/LMCS-16(1:12)2020](https://doi.org/10.23638/LMCS-16(1:12)2020); read as [arXiv:1807.08506v5](https://arxiv.org/abs/1807.08506v5): the encoding of Figure 2 and Lemma 2.4, p. 12:6; its proof in Section 3, pp. 12:7–12:12, through Lemmas 3.1, 3.2 and 3.3.
