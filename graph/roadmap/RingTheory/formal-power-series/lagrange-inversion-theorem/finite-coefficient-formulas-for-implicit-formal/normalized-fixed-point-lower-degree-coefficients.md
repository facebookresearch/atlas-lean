# The normalized fixed-point expression depends on lower-degree coefficients

**Lemma (Sokal, §3, proof of Proposition 3.1(b), equation (3.3), p. 10).** Let $R$ be a commutative ring with identity, let $I$ be any index set, and let $R[[w]]$ be the ring of formal power series over $R$ in the indeterminates $w=(w_i)_{i\in I}$. Write $h(0)$ for the constant coefficient of a series $h$, and regard elements of $R$ as constant series. Let $(g_k(w))_{k\ge 0}$ be a sequence in $R[[w]]$ such that $g_0(0)=0$ and $u=1-g_1(0)$ is a unit in $R$. For $\psi\in R[[w]]$ with $\psi(0)=0$, put

$$
T(\psi)=u^{-1}\left(g_0(w)+(g_1(w)-g_1(0))\psi+\sum_{k\ge 2}g_k(w)\psi^k\right).
$$

For a finitely supported multi-index $\alpha:I\to\mathbb{N}$ of nonnegative integers, write $w^\alpha=\prod_{i\in I}w_i^{\alpha_i}$ and $|\alpha|=\sum_{i\in I}\alpha_i$. Since $\psi(0)=0$, the coefficient of $w^\alpha$ in $g_k(w)\psi^k$ vanishes for $k>|\alpha|$, so the sum defining $T(\psi)$ is well-defined coefficientwise. Moreover, $T(\psi)(0)=0$.

Fix a multi-index $\alpha$ of positive total degree $d=|\alpha|$. If $\psi_1,\psi_2\in R[[w]]$ have zero constant coefficient and agree on the coefficient of every monomial $w^\beta$ with $|\beta|<d$, then $T(\psi_1)$ and $T(\psi_2)$ have the same coefficient at $w^\alpha$.

The term $g_0(w)$ is independent of $\psi$. In the linear term, any contributing monomial from $g_1(w)-g_1(0)$ has positive degree, so the corresponding monomial from $\psi$ has degree less than $d$. In each term with $2\le k\le d$, every contributing monomial from a factor of $\psi$ has positive degree. Since at least two such factors contribute and their degrees sum to at most $d$, each has degree less than $d$. The stated agreement therefore gives the same coefficient in every contributing term. At degree zero, $g_0(0)=0$ and every other term contains a factor of $\psi$, giving the claimed zero constant coefficient.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Sources

- Alan D. Sokal, [*A Ridiculously Simple and Explicit Implicit Function Theorem*](https://www.mat.univie.ac.at/~slc/wpapers/s61Asokal2.pdf), *Séminaire Lotharingien de Combinatoire* 61A (2009), article B61Ad, final version of 15 July 2009, §3, proof of Proposition 3.1(b), equations (3.1)–(3.3), pp. 9–10.
