# The strict lower cut in the measure-mixture upper bound

Fix a finite output alphabet $\mathcal X$ with at least two symbols and a
universal monotone machine $U$. Write $M_U(x)$ for the probability that the
output on fair random input begins with the finite word $x$. Its measure
mixture is

$$
\overline M_U(x)=\lim_{m\to\infty}\sum_{y\in\mathcal X^m} M_U(xy).
$$

The upper-bound question is to give a sourced $\Pi^0_2$ description of
$\{(x,q)\in\mathcal X^*\times\mathbb Q:\overline M_U(x)>q\}$ for every
such $U$. The description must characterize the **strict** comparison,
including the case $q=\overline M_U(x)$ when the mass is rational. The
source studies the nonincreasing sums over word extensions using computable
lower approximations to $M_U$.

## Depends on

- [Solomonoff's prior and the measure mixture](solomonoff-s-prior-and-the-measure-mixture.md)
- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

None.

## Sources

- J. Leike and M. Hutter, [*On the Computability of Solomonoff Induction and Knowledge-Seeking*](https://doi.org/10.1007/978-3-319-24486-0_24), ALT 2015, pp. 364–378. [arXiv:1507.04124v1](https://arxiv.org/abs/1507.04124v1), Definition 1 (strict lower cut), Eq. (4), and Theorem 3(i), (v) with its proof.
