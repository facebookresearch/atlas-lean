# Dwork congruences characterize big Witt ghost sequences

Let $T$ be a divisor-closed subset of the positive integers, possibly empty, and let $A$ be a commutative ring with identity. For every prime $p\in T$, fix a unital ring endomorphism $\varphi_p:A\to A$ such that $\varphi_p(u)\equiv u^p\pmod{pA}$ for every $u\in A$. For a positive integer $m$, write $v_p(m)$ for the largest nonnegative integer $k$ such that $p^k\mid m$.

A family $x=(x_m)_{m\in T}\in A^T$ belongs to the image of the big Witt ghost map $w:W_T(A)\to A^T$ if and only if, for every $m\in T$ and every prime $p\mid m$,

$$
x_m\equiv\varphi_p(x_{m/p})\pmod{p^{v_p(m)}A}.
$$

Both $p$ and $m/p$ belong to $T$ by divisor-closure.

## Depends on

- [The big Witt ring determined by its ghost polynomials](big-witt-ring-and-ghost-components.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

- [The big Witt ring determined by its ghost polynomials](big-witt-ring-and-ghost-components.md)

## Proof outline

The binomial theorem gives $u^p\equiv v^p\pmod{p^{k+1}A}$ whenever $u,v\in A$ and $u\equiv v\pmod{p^k A}$ for an integer $k\ge 1$. Fix $m\in T$ and a prime $p\mid m$. For every $e\mid m/p$, iterating this congruence gives

$$
e\varphi_p(a_e)^{m/(pe)}\equiv e a_e^{m/e}\pmod{p^{v_p(m)}A}
$$

for any $a_e\in A$: the exponent $m/(pe)$ has valuation $v_p(m)-v_p(e)-1$, and the factor $e$ supplies the remaining power of $p$. For $e\mid m$ with $e\nmid m/p$, the coefficient $e$ is divisible by $p^{v_p(m)}$. Applying these two facts to the ghost sums proves the required congruence for $x=w(a)$.

Conversely, choose the Witt coordinates in order of increasing index. If the previously chosen coordinates give the prescribed ghosts at the proper divisors of $m$, the same term comparison shows that $x_m-\sum_{e\mid m,\ e<m}e a_e^{m/e}$ belongs to $p^{v_p(m)}A$ for each prime $p\mid m$. These ideals are pairwise comaximal, so their intersection is their product $mA$. Choose $a_m$ whose multiple by $m$ equals the difference. At $m=1$, the proper-divisor sum is empty and $a_1=x_1$.

## Sources

- Lars Hesselholt, *The big de Rham–Witt complex*, *Acta Mathematica* **214** (2015), 135–207, [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3), §1, Lemma 1.1 and the binomial congruence in its proof, p. 6 of the linked version.
