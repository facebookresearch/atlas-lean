# The block-coding simulation of a one-counter automaton by four blind counters

Let $\mathcal A = (K, \Sigma, \Delta, q_0, F)$ be a [real-time Büchi one-counter automaton](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md) over a finite alphabet $\Sigma$, and let $\Gamma = \Sigma \cup \{A, B, 0\}$ be the alphabet of the [coding of infinite words by blocks of zeros](coding-of-words-by-blocks-of-zeros.md). Let $R \subseteq \Gamma^\omega$ be the set of words

$$
y = A\,0^{n_1}x(1)\;B\,0^{n_2}x(2)\;A\,0^{n_3}x(3)\;B\,0^{n_4}x(4) \cdots
$$

with $n_i \ge 1$ and $x(i) \in \Sigma$ for every $i \ge 1$, in which the $i$-th block $0^{n_i}$ is preceded by $A$ when $i$ is odd and by $B$ when $i$ is even.

The *block-coding simulation* of $\mathcal A$ is the [real-time Büchi $4$-blind-counter automaton](real-time-buchi-blind-counter-automata.md) $\mathcal B_{\mathcal A}$ over $\Gamma$, with counters $C_1, C_2, C_3, C_4$, constructed in the source as follows. It accepts no word outside $R$, and on a word $y \in R$ as above its runs are exactly the following. The finite control stores a state of $\mathcal A$, at first $q_0$, together with the bookkeeping that the steps below need. For each $i \ge 1$, call $(C_1, C_2)$ the *filling pair* and $(C_3, C_4)$ the *emptying pair* of the $i$-th block when $i$ is odd, and the other way round when $i$ is even. A run splits each block as $0^{n_i} = u_i v_i$ with $u_i, v_i \in 0^*$ and $u_1$ empty, and while the $i$-th block is read:

1. the first counter of the filling pair increases by $1$ at each letter of $u_i$, and the second at each letter of $v_i$;
2. if $i \ge 2$, then for some $k_i$ with $0 \le k_i \le n_i - 1$ the first counter of the emptying pair decreases by $1$ at each of the first $k_i$ letters of the block, the second at each of the next $n_i - 1 - k_i$ letters, and neither changes at the last letter of the block;
3. if $i \ge 2$, then $|u_i| = k_i + N_{i-1}$, for the number $N_{i-1}$ stored when $x(i-1)$ was read.

When $x(i)$ is read, the run chooses a transition $(q_{i-1}, x(i), e, q_i, N_i) \in \Delta$ of $\mathcal A$ from the stored state $q_{i-1}$, with $e = 0$ if $u_i$ is empty and $e = 1$ otherwise, and stores its target $q_i$ and its counter change $N_i \in \{-1, 0, 1\}$. No counter changes while a letter of $\Sigma$ or a separator $A$ or $B$ is read, and a run blocks as soon as a counter would become negative. A run is *accepting* if $q_i \in F$ for infinitely many $i$.

## Remarks

The source's claims beyond the statement above. The source notes that $R$ is $\omega$-regular, so that $\mathcal B_{\mathcal A}$ can be confined to words of $R$ by a product construction, and that $\mathcal B_{\mathcal A}$ can be constructed from $\mathcal A$ (the statement of Lemma 4.2 and its proof, p. 253).

## Depends on

- [Real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)
- [Real-time Büchi blind-counter automata](real-time-buchi-blind-counter-automata.md)
- [The coding of infinite words by blocks of zeros](coding-of-words-by-blocks-of-zeros.md)

## Proof depends on

None.

## Sources

- O. Finkel and M. Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088 (not read; unverified); read in arXiv:2107.04025v2, <https://arxiv.org/abs/2107.04025v2>, which carries the journal page numbers: §4, the construction of the automaton within the proof given for Lemma 4.2 (pp. 253–255).
