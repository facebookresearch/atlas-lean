# Hardness of a pseudorandom generator

For integers $\ell > k \ge 1$, a function $G : \{0,1\}^k \to \{0,1\}^\ell$, a *generator* stretching seeds of length $k$ to strings of length $\ell$, has *hardness* $H(G)$ the least $s$ for which some De Morgan circuit $C$ on $\ell$ inputs of size at most $s$ satisfies

$$\Bigl|\Pr_{x \in \{0,1\}^k}[C(G(x)) = 1] - \Pr_{y \in \{0,1\}^\ell}[C(y) = 1]\Bigr| \ge \frac{1}{s},$$

with $x$ and $y$ uniform: no circuit of size $s < H(G)$ has advantage $1/s$ or more. Since $\ell > k$, $H(G)$ is always defined: the circuit deciding membership in the image of $G$ has advantage at least $1 - 2^{k - \ell} \ge 1/2$. A family $G_k : \{0,1\}^k \to \{0,1\}^{2k}$ is *strong* if there is $\delta > 0$ with $H(G_k) > 2^{k^\delta}$ for all sufficiently large $k$.

## Depends on

- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)

## Sources

- Valentine Kabanets, Jin-Yi Cai, "Circuit Minimization Problem", *Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (STOC)*, 2000, https://doi.org/10.1145/335305.335314; read in the full version dated 15 November 1999, ECCC TR99-045, <https://eccc.weizmann.ac.il/report/1999/045/>, whose numbering the locators follow: Section 2.1, where the definition is given for output length $\ell = 2k$ and applied in Theorem 5 to generators $\{0,1\}^{dn} \to \{0,1\}^{2^n}$.
