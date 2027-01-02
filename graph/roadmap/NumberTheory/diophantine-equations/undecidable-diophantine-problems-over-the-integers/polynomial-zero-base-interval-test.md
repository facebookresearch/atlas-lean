# An interval test for a polynomial zero using base encoding

Let $\nu$ be a nonnegative integer, let $\delta,L$ be positive integers, and let $z_0,\ldots,z_\nu$ be nonnegative integers. Put $I=\{(i_0,\ldots,i_\nu)\in\{0,1,2,\ldots\}^{\nu+1}: i_0+\cdots+i_\nu\le\delta\}$. Write $|i|=\sum_{j=0}^{\nu}i_j$ for $i\in I$. Let $P(Z_0,\ldots,Z_\nu)=\sum_{i\in I}a_i\prod_{j=0}^{\nu}Z_j^{i_j}$ have integer coefficients with $|a_i|\le L$. Set $h=(\delta+1)^{\nu+1}$ and define

$$
\begin{aligned}
C(X)&=\left(1+\sum_{j=0}^{\nu}z_jX^{(\delta+1)^j}\right)^\delta,\\
D(X)&=\sum_{i\in I}a_i(\delta-|i|)!\left(\prod_{j=0}^{\nu}i_j!\right)X^{h-\sum_{j=0}^{\nu}i_j(\delta+1)^j}.
\end{aligned}
$$

For each integer $B>2(1+\sum_{j=0}^{\nu}z_j)^\delta\delta!L$, the value $P(z_0,\ldots,z_\nu)$ is zero if and only if the closed interval centered at $C(B)D(B)/B^{h+1}$ with radius $1/(2B)$ contains an integer.

## Depends on

None.

## Proof depends on

None.

## Sources

- Zhi-Wei Sun, "Mixed quantifier prefixes over Diophantine equations with integer variables", J. Syst. Sci. Complex. 38 (2025), 2226–2251, doi:10.1007/s11424-024-4159-z; arXiv:2103.08302v3, Section 2, Lemma 2.3 and equation (2.2), pp. 11–13.
