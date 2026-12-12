# Gács–Körner common information

The common randomness two parties can extract from i.i.d. correlated observations without communication has rate equal to the entropy of their maximal common function, which is typically much smaller than their mutual information.

**Theorem (Gács–Körner, 1973; Witsenhausen, 1975).** Let $(X_i, Y_i)$ be i.i.d. with law $P_{XY}$ on finite alphabets. The common part $K$ of $(X, Y)$ is the label of the connected component, containing $(X, Y)$, of the bipartite graph on $\mathcal{X} \sqcup \mathcal{Y}$ with an edge $x$–$y$ whenever $P_{XY}(x, y) > 0$ (restricted to symbols of positive probability); thus $K = f(X) = g(Y)$ almost surely, and every random variable that is almost surely both a function of $X$ and a function of $Y$ is a function of $K$. Define $C_{\mathrm{GK}}(X; Y)$ as the supremum of rates $R$ such that for every $\epsilon > 0$ and all large $n$ there are functions $f_n$ on $\mathcal{X}^n$ and $g_n$ on $\mathcal{Y}^n$ with values in a common finite set (of size at most $\min\{|\mathcal{X}|, |\mathcal{Y}|\}^n$) with $P[f_n(X^n) \ne g_n(Y^n)] \le \epsilon$ and $\frac1n H(f_n(X^n)) \ge R - \epsilon$, entropies in bits. Then

$$
C_{\mathrm{GK}}(X; Y) = H(K) \le I(X; Y),
$$

so $C_{\mathrm{GK}} = 0$ whenever the bipartite support graph is connected.

## Expansion

Achievability: compute $K^n$ symbolwise. Converse: Witsenhausen's argument uses the maximal correlation $\rho_m(X; Y)$, which tensorizes ($\rho_m(X^n; Y^n) = \rho_m(X; Y)$) and is less than $1$ when the support graph is connected; two functions that agree with high probability must then be nearly constant. Conditioning on $K^n$ reduces the general case to the connected case component by component.

Key unstated prerequisites needed before this node is ready for formalization:

- Maximal (Hirschfeld–Gebelein–Rényi) correlation and its tensorization.
- Common functions of two random variables and connected components of the support graph.

## Depends on

- [Mutual information of a finite joint law](finite-mutual-information.md)
- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)

## Proof depends on

- [Mutual information of a finite joint law](finite-mutual-information.md)
- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)
- [Fano's inequality](../../information-inequalities/fano-s-inequality/fano-inequality.md)
- [Chain rule for mutual information](finite-mutual-information-chain-rule.md)

## Sources

- P. Gács and J. Körner, "Common information is far less than mutual information", *Problems of Control and Information Theory* 2(2) (1973), 149–162 (main theorem).
- H. S. Witsenhausen, "On sequences of pairs of dependent random variables", *SIAM Journal on Applied Mathematics* 28(1) (1975), 100–113, [doi:10.1137/0128010](https://doi.org/10.1137/0128010) (main theorems, giving a proof of the Gács–Körner result via maximal correlation).
