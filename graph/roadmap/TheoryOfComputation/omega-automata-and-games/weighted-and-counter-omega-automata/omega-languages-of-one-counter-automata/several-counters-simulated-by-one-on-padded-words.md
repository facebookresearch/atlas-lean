# One counter simulates several counters on padded words

Let $\mathcal A$ be a [real-time Büchi $k$-counter automaton](real-time-buchi-one-counter-automata.md), $k\ge1$, over a finite alphabet $\Sigma$ that does not contain the letter $0$. Let $C=p_1p_2\cdots p_k$ be the product of the first $k$ primes and $K=C^2$. For an infinite word $x=x_1x_2x_3\cdots$ over $\Sigma$ put

$$
h_K(x)=x_1\,0^{K}\,x_2\,0^{K^2}\,x_3\,0^{K^3}\cdots,
$$

so that the letter $x_n$ is followed by $K^n$ letters $0$.

One can compute from $\mathcal A$ a real-time Büchi one-counter automaton $\mathcal B$ over $\Sigma\cup\{0\}$ such that for every $x\in\Sigma^\omega$

$$
h_K(x)\in L(\mathcal B)\iff x\in L(\mathcal A).
$$

Nothing is asserted about words over $\Sigma\cup\{0\}$ that are not of the form $h_K(x)$.

## Depends on

- [Real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md), also for Büchi automata with several counters.

## Expansion

A good expansion codes the contents $c_1,\dots,c_k$ of the counters by $v=p_1^{c_1}\cdots p_k^{c_k}$ and states which function of $v$ and $n$ the single counter contains after the $n$-th block of zeros. One such function cannot serve for all blocks, because a real-time counter changes by at most one per letter; blocks with odd and with even number are treated differently.

## Sources

- Olivier Finkel, "Highly Undecidable Problems For Infinite Computations", *RAIRO - Theoretical Informatics and Applications* 43(2), 2009, pp. 339–364, doi:[10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001), in the numbering of arXiv:0901.0373v1, Lemma 3.8 (not read; unverified), for a simulation of eight counters by one counter with the product of the first eight primes. The statement and the constant $K=C^2$ are derived here.
