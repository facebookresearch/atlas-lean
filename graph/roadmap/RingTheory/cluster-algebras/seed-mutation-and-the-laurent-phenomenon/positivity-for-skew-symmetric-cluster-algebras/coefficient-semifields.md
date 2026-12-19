# Coefficient semifields and geometric type

A **coefficient semifield** $\mathbb P$ is an abelian group under multiplication, with a second operation $\oplus$ that is commutative and associative and satisfies $a(b\oplus c)=ab\oplus ac$. Its integral group ring $\mathbb Z[\mathbb P]$ uses formal sums of group elements, not $\oplus$. Write $S=\mathbb Z_{\ge0}[\mathbb P]$ for finite sums of group elements with nonnegative integer multiplicities. Products use the group law and distribute over formal sums.

A cluster algebra is of **geometric type** when its coefficient semifield is tropical. This means that $\mathbb P$ is free abelian on generators $u_1,\ldots,u_m$ and, for integer exponent vectors $a,b$, the auxiliary sum is

$$
\left(\prod_{j=1}^m u_j^{a_j}\right)\oplus\left(\prod_{j=1}^m u_j^{b_j}\right)
=\prod_{j=1}^m u_j^{\min(a_j,b_j)}.
$$

## Depends on

- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

None.

## Sources

- Kyungyong Lee and Ralf Schiffler, [*Positivity for cluster algebras*](https://arxiv.org/pdf/1306.2415v3), arXiv:1306.2415v3 (11 October 2014), §2, equation (1), pp. 3–4, for the group ring, auxiliary addition and geometric type; Conjecture 2.6, p. 5, for the coefficient convention.
- The [arXiv record](https://arxiv.org/abs/1306.2415) identifies v3 as the final version accepted for *Annals of Mathematics* (listing read 19 December 2026). Journal edition: [*Ann. of Math.* (2) **182** (2015), no. 1, 73–125](https://doi.org/10.4007/annals.2015.182.1.2) (not read; unverified).
