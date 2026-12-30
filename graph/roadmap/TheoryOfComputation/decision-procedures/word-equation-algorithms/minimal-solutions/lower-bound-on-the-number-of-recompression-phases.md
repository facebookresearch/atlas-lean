# Lower bound on the number of recompression phases

With block compression in its improved form, every accepting run of recompression on a word equation whose length-minimal solutions have length $N$ has at least $\log_2 N / q(K)$ phases, whatever its choices, where $K$ bounds the size of the equations it holds and $q$ is a fixed polynomial.

There is a polynomial $q$ such that the following holds. Let $U = V$ be a word equation with a nonerasing solution, and let $N \ge 1$ be the length of its [length-minimal solutions](length-minimal-solution.md). Run the [recompression algorithm](../recompression/recompression.md) on $U = V$ with every block compression done as [improved block compression](improved-block-compression.md). Let $K$ be at least the number of symbols, letters and variables, of every equation that a given accepting run holds between two of its subphases. Then that run has at least

$$
\frac{\log_2 N}{q(K)}
$$

phases, whatever its nondeterministic choices.

## Proof

Let $U_0 = V_0$ be the input, $U_j = V_j$ the equation after the $j$-th of the $m$ phases of the run, and $N_j$ the length of the length-minimal solutions of $U_j = V_j$. Every step can be undone on solutions as below, so every $U_j = V_j$ has a nonerasing solution, and the last one, both of whose sides have length at most $1$, has one of length at most $1$; so $N_m \le 1$. It suffices to show $N_{j-1} \le 4 L\, N_j$ with $L = C K^2 e^{C K}$ for the constant $C$ of the [bound on minimal solutions of improved block compression's systems](minimal-solutions-of-block-compression-systems.md): then $N \le (4L)^m$, and $\log_2 (4L) \le q(K)$ for a suitable polynomial $q$.

Consider a subphase that turns $W = Z$ into $W' = Z'$, and let $\sigma'$ be a length-minimal solution of $W' = Z'$.

A pair-compression subphase pops letters out of variables and replaces explicit pairs $ab$, $a \ne b$, by fresh letters. Putting the popped letters back into the values of $\sigma'$ and replacing each fresh letter by its pair gives a nonerasing solution $\sigma$ of $W = Z$ with $|\sigma(W)| \le 2\, |\sigma'(W')|$. A phase has two such subphases.

In the block-compression subphase, the system $D$ the run built has a natural solution, hence a minimal one, $x_X = \ell_X$, $y_X = r_X$. Let $h$ replace the fresh letter of each part by $a^e$, where $a$ is the letter of its blocks and $e$ the common value of their lengths at $(\ell, r)$, and fix every other letter. Let $\sigma(X)$ be $a_X^{\ell_X}$ for a block variable, $a_X^{\ell_X} b_X^{r_X}$ for a deleted variable, and $a_X^{\ell_X}\, h(\sigma'(X))\, b_X^{r_X}$ otherwise. Then $\sigma(W) = h(\sigma'(W'))$ and $\sigma(Z) = h(\sigma'(Z'))$, so $\sigma$ is a nonerasing solution of $W = Z$, and $|\sigma(W)| \le L\, |\sigma'(W')|$: at $(\ell, r)$ every block has length at most $C (|W| + |Z|)^2 e^{C n_v} \le L$, where $n_v \le K$ is the number of occurrences of variables in $W = Z$.

## Depends on

- [Recompression algorithm for word equations](../recompression/recompression.md)
- [Improved block compression](improved-block-compression.md)
- [Length-minimal solution of a word equation](length-minimal-solution.md)

## Proof depends on

- [Minimal solutions of the systems of improved block compression](minimal-solutions-of-block-compression-systems.md)
- [Recompression operations are sound](../recompression/recompression-operations-are-sound.md)

## Sources

- Artur Jeż, "Recompression: a simple and powerful technique for word equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3; published in Journal of the ACM 63(1), Article 4 (2016), https://doi.org/10.1145/2743014; conference version STACS 2013, LIPIcs 20, 233–244, https://doi.org/10.4230/LIPIcs.STACS.2013.233, Lemma 40 and its proof (Section 8, "Double exponential bound on minimal solutions"), with the constructions in the proofs of Lemma 3 (Section 2) and of the soundness part of Lemma 18 (Section 4), and Lemma 37 (Section 8)
