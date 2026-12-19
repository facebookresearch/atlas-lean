# Forest coefficients of powers of the universal implicit series

**Lemma (Sokal, Proposition 3.2, equation (3.4)).** Let $g=(g_n)_{n\ge 0}$ be independent indeterminates, and let $\Phi\in\mathbb Z[[g]]$ be the unique series with zero constant term satisfying $\Phi=\sum_{n\ge 0}g_n\Phi^n$. Let $\ell\ge 1$ be an integer and let $k=(k_n)_{n\ge 0}$ be a finitely supported sequence of nonnegative integers. Write $g^k=\prod_{n\ge 0}g_n^{k_n}$ and $m=\sum_{n\ge 0}k_n$. Then

$$
[g^k]\Phi^\ell=\begin{cases}
\displaystyle\frac{\ell(m-1)!}{\prod_{n\ge 0}k_n!}, & \displaystyle\sum_{n\ge 0}(n-1)k_n=-\ell,\\
0, & \text{otherwise}.
\end{cases}
$$

Here $[g^k]$ extracts the coefficient of the monomial $g^k$. The first case requires $m\ge 1$, and factors with $k_n=0$ contribute $0!=1$ to the denominator.

In the proof of Proposition 3.2, weighting each vertex with $n$ children by $g_n$ makes the generating series for plane rooted trees satisfy the defining equation of $\Phi$. The children at each vertex are ordered, and the vertices are unlabeled. Hence $\Phi^\ell$ counts ordered lists of $\ell$ such trees, and $[g^k]$ selects the forests with $k_n$ vertices of each outdegree $n$.

## Depends on

- [A unit derivative gives a unique implicit formal series](a-unique-solution-with-zero-constant-term.md), for the universal fixed point.

## Expansion

Supply the enumeration of ordered plane forests with prescribed numbers of vertices of each outdegree. The proof of Proposition 3.2 invokes this count as [42, Theorem 5.3.10]; Remark 3.4 identifies its proof as a bijection with words on a finite alphabet.

## Sources

- Alan D. Sokal, [*A Ridiculously Simple and Explicit Implicit Function Theorem*](https://www.mat.univie.ac.at/~slc/wpapers/s61Asokal2.pdf), *Séminaire Lotharingien de Combinatoire* 61A (2009), article B61Ad, final version of 15 July 2009, §3, Proposition 3.2, equation (3.4) and its proof, pp. 10–11, and Remark 3.4, p. 12.
