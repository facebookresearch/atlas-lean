# Derivative formula for the excess-degree generating function

Let $p$ be a probability
law on the natural numbers with finite positive mean $\mu=\sum_k k\,p_k$, and let $q$ be its
excess law
([Excess-degree distribution](../../not-yet-classified/excess-degree-law/excess-degree-law.md)):
the probability law on the natural numbers with mass $q_k=(k+1)p_{k+1}/\mu$ at $k$, so that
$\sum_k q_k=1$. Write $G_0(x)=\sum_k p_k x^k$ and $G_1(x)=\sum_k q_k x^k$ for the vertex and
excess generating functions, the probability generating functions of $p$ and of $q$. Then
$q_k=(k+1)p_{k+1}/\mu$ for every $k$, and $G_0(1)=G_1(1)=1$. For $x\in[0,1]$ the derivative of
$G_0$ at $x$ relative to $[0,1]$ equals $\mu\,G_1(x)$. At one this is the left derivative, hence
exactly $\mu$; for $x\in[0,1)$ the derivative is two-sided. No second moment is required.

For a finite degree sequence with positive total degree, the excess law of the degree law of a
uniformly chosen vertex is the law of the remaining degree $d(v)-1$ at a uniformly chosen
half-edge, as the page on uniform
[half-edge sampling](../../not-yet-classified/excess-degree-law/uniform-half-edge-excess-degree.md)
states.

## Sources

- [M. E. J. Newman, S. H. Strogatz and D. J. Watts, *Random graphs with arbitrary degree distributions and their applications*, arXiv version 2 (§II A, equations (2), (3), (5), (8)–(9), pp. 3–4)](<https://arxiv.org/abs/cond-mat/0007235v2>), for the vertex generating function $G_0$, its value $G_0(1)=1$ and derivative $G_0'(1)=\mu$ at one, and the excess generating function $G_1=G_0'/\mu$; the mass $(k+1)p_{k+1}/\mu$ is read off from (9) here; published as [M. E. J. Newman, S. H. Strogatz and D. J. Watts, *Random graphs with arbitrary degree distributions and their applications*, Physical Review E 64 (2001), 026118 (§II A)](<https://doi.org/10.1103/PhysRevE.64.026118>) (not read; unverified).
- [R. van der Hofstad, *Random Graphs and Complex Networks, Volume 1*, author's copy (§1.2, Theorem 1.1 and equations (1.2.2) and (1.2.4), pp. 2–3)](<https://rhofstad.win.tue.nl/NotesRGCN.pdf>), for the size-biased law $kp_k/\mu$ of the degree at an end of a uniformly chosen edge, which the excess law shifts down by one; published as [R. van der Hofstad, *Random Graphs and Complex Networks, Volume 1*, Cambridge University Press, 2017](<https://doi.org/10.1017/9781316779422>) (not read; unverified).
