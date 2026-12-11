# Testing whether a nonnegative bilinear growth rate is at most one is undecidable

Let $d\ge 1$. A bilinear system on $\mathbb R^d$ is specified by a seed $s$ and an operation $(x*y)_k=\sum_{i,j=1}^d c_{ijk}x_i y_j$. For $n\ge 1$, let $g(n)$ be the largest coordinate attained by any bracketing of $n$ copies of $s$. Write

$$
\lambda=\limsup_{n\to\infty}g(n)^{1/n}.
$$

**Rosenfeld's theorem.** No algorithm, given $d$, the coefficients $c_{ijk}$ and the entries of $s$ as nonnegative rational numbers, always halts and decides whether $\lambda\le 1$.

## Proof idea

Bui encodes a pair $A,B$ of nonnegative rational $r\times r$ matrices in a bilinear system on $\mathbb R^{r^2+2}$. Write a vector as $(C,i,j)$ with an $r\times r$ matrix block $C$ and two scalars. Take the seed $u=(0,1,0)$ and the product

$$
(C,i,j)*(D,k,\ell)=(CD+i\ell A+jkB,\,0,\,ik).
$$

The two bracketings $u*(u*u)$ and $(u*u)*u$ have matrix blocks $A$ and $B$, respectively, and both have zero scalar coordinates. Every word of length $t\ge 1$ in $A,B$ occurs at $3t$ leaves, and every nonzero matrix block at $3t$ leaves is such a product. The largest entry there is the maximum entry of those products. For $n\ge 3$ not divisible by three the largest entry is zero. Thus the growth rate is the cube root of the joint spectral radius of $\{A,B\}$, so the two tests at one agree.

## Depends on

- [Bilinear systems and their growth rate](bilinear-systems-and-their-growth-rate.md)
- [Rational data for a bilinear system](rational-data.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of the joint spectral radius test for two nonnegative matrices](nonnegative-matrix-pair-radius-threshold.md)
- [Decidability pulls back along a many-one reduction](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Vuong Bui, “Growth of bilinear maps III: Decidability,” *Theoretical Computer Science* 1056 (2025), 115515, [doi:10.1016/j.tcs.2025.115515](https://doi.org/10.1016/j.tcs.2025.115515); [arXiv:2201.09850v3](https://arxiv.org/abs/2201.09850v3), §1 (growth rate) and §2, Theorem 1 and its proof, equations (3)–(4). Bui credits the theorem to M. Rosenfeld, “It is undecidable whether the growth rate of a given bilinear system is 1,” *Linear Algebra and its Applications* 651 (2022), 131–143, and gives the matrix-pair reduction above.
