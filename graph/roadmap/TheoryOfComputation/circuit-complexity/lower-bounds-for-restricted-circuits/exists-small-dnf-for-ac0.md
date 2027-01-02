# Few-term DNF for a bounded-depth circuit

A circuit on $n\ge1$ inputs with NOT gates
and AND/OR gates of arbitrary positive fan-in, of size $s$ counting the input nodes and depth
at most $d\ge1$, admits an equivalent DNF on the same variables with at most $P(n)s2^{n(1-\mu)}$
terms. Here $P$ is a polynomial for fixed depth, and $\mu$ is at least the reciprocal of
$[K(\log_2(s/n)+d\log_2 d)]^{d-1}$ for an absolute positive constant $K$.

## Sources

- R. Chen, V. Kabanets, A. Kolokolova, R. Shaltiel and D. Zuckerman, *Mining Circuit Lower Bound Proofs for Meta-Algorithms*, Computational Complexity 24 (2015), [authors' copy](https://www.cs.mun.ca/~kol/papers/shrink-journal.pdf), §3.2, Lemma 3.1, p. 16; R. Impagliazzo, W. Matthews and R. Paturi, *A Satisfiability Algorithm for AC0*, SODA 2012, read as [arXiv:1107.3127v1](https://arxiv.org/abs/1107.3127v1) (2011), Theorem 1.2; both for the term bound. Neither source states the nontrivial range $s\le2^{\varepsilon n^{1/d}}$ for the term count.
