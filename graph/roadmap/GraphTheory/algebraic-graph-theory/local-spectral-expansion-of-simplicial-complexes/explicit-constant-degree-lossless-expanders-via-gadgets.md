# Golowich: explicit constant-degree lossless expanders via gadget products

A bipartite graph $G$ with left vertex set $L(G)$ and right vertex set $R(G)$ has left degree $D$ if every left vertex has exactly $D$ distinct right neighbours. Such a graph is a (one-sided) $(\mu, \varepsilon)$-lossless expander if every $S \subseteq L(G)$ with $|S| \le \mu |L(G)|$ has at least $(1 - \varepsilon) D |S|$ distinct right neighbours. For all real numbers $\beta_1, \beta_2, \varepsilon$ with $0 < \beta_1 < \beta_2$ and $\varepsilon > 0$ there are a positive integer $D$, a real number $\mu$ with $0 < \mu \le 1$, and an algorithm that, given an integer $n$ written in unary, runs in time polynomial in $n$ and outputs two side sizes and a left-by-right adjacency table, with the following property: for infinitely many $n$, the output describes a $(\mu, \varepsilon)$-lossless expander $G$ with left degree $D$ on $n$ vertices, with both sides nonempty and $|R(G)|/|L(G)| \in (\beta_1, \beta_2)$. Outputs at the other $n$ are not constrained.

## Sources

- Louis Golowich, "New explicit constant-degree lossless expanders", SODA (2024); arXiv:2306.07551 (Definitions 1 and 4, Theorem 2, Proposition 16).
- Michael Capalbo, Omer Reingold, Salil Vadhan, Avi Wigderson, "Randomness conductors and constant-degree lossless expanders", STOC (2002).
