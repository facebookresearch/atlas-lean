# Spectral norm of planted-clique noise is O(sqrt n)

There is an absolute constant $C>0$ such that for every $n \ge 1$, every planted set $S \subseteq \{1,\dots,n\}$ and every $t > 0$, the noise matrix $W$ of $G(n,1/2,S)$ satisfies

$$
\Pr\bigl[\|W\|_{2 \to 2} > C(\sqrt n + t)\bigr] \le 4e^{-t^2};
$$

and $\Pr\bigl[\|W\|_{2 \to 2} > 2C\sqrt n\bigr] \le 4e^{-n}$. Here $G(n,1/2,S)$ is the [planted clique model](planted-clique-model.md) on the vertices $1,\dots,n$ conditioned on the planted set $S$: the random graph in which every pair of distinct vertices of $S$ is an edge and every other pair of distinct vertices is an edge independently with probability $1/2$. The noise matrix $W$ is the $n \times n$ matrix whose diagonal and $S \times S$ block are zero and whose other entries are $+1$ for an edge and $-1$ for a nonedge of the graph.

## Sources

- Noga Alon, Michael Krivelevich and Benny Sudakov, "Finding a large hidden clique in a random graph", Random Structures & Algorithms 13(3-4), 1998.
- R. Vershynin, "High-Dimensional Probability: An Introduction with Applications in Data Science", Cambridge University Press, 2018, Corollary 4.4.8 (with Theorem 4.4.5 and Example 2.5.8(c)).
- A. S. Bandeira and R. van Handel, *Sharp nonasymptotic bounds on the norm of random matrices with independent entries*, [Corollary 3.12, p. 20 of the authors' reprint](https://arxiv.org/pdf/1408.6185#page=20). For a symmetric matrix with independent, symmetrically distributed upper-triangular entries, the corollary gives a Gaussian norm tail with prefactor $n$, in terms of the largest row sum of entry variances and a uniform entry bound. The masked planted-clique specialization, the stated normalization of its tail, and the choice $C=18$ are not stated there and are proved here.
