# Graph pair of a binary linear constraint system

Let $\mathcal F$ have $n$ variables and $m$ indexed constraints, where $n$ and $m$ are finite nonnegative integers. For each $1\le \ell\le m$, the constraint is $\sum_{i\in S_\ell}x_i=b_\ell$ over the field $\mathbb F_2$ of two elements, with $S_\ell\subseteq\{1,\ldots,n\}$ and $b_\ell\in\mathbb F_2$. An empty sum is zero. The associated graph pair is $(G_{\mathcal F},G_{\mathcal F_0})$, where $\mathcal F_0$ keeps the same constraint indices and supports but replaces every $b_\ell$ by zero. The finite undirected simple graph $G_{\mathcal F}$ has a vertex $(\ell,f)$ for each $1\le \ell\le m$ and each function $f:S_\ell\to\mathbb F_2$ with $\sum_{i\in S_\ell}f(i)=b_\ell$. Two distinct vertices $(\ell,f)$ and $(k,g)$ are adjacent exactly when $f(i)\ne g(i)$ for some $i\in S_\ell\cap S_k$. Apply the same graph rule to $\mathcal F_0$ to obtain $G_{\mathcal F_0}$.

## Depends on

- [Linear constraint system games and operator solutions](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/linear-constraint-system-games.md)

## Proof depends on

None.

## Sources

- Albert Atserias, Laura Mančinska, David E. Roberson, Robert Šámal, Simone Severini and Antonios Varvitsiotis, "Quantum and non-signalling graph isomorphisms", Journal of Combinatorial Theory, Series B 136:289–328 (2019), doi:10.1016/j.jctb.2018.11.002, arXiv:1611.09837v3, §6.2, p. 25, graph construction and homogenization preceding equation (31).
