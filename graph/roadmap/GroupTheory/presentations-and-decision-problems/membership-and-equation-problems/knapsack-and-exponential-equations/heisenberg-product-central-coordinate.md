# Central coordinate of a product of Heisenberg powers

Let $H_3(\mathbb Z)$ be the group of $3\times 3$ integer matrices under multiplication with diagonal entries $1$ and entries below the diagonal $0$. Let $\ell\ge 1$ be an integer. For each $1\le i\le\ell$, let $A_i\in H_3(\mathbb Z)$ have entries $a_i,b_i,c_i$ in positions $(1,2),(2,3),(1,3)$, respectively, and let $x_i$ be a nonnegative integer. The central coordinate, meaning the $(1,3)$ entry, of the ordered product $A_1^{x_1}\cdots A_\ell^{x_\ell}$ is

$$
\sum_{i=1}^{\ell} c_i x_i + \sum_{i=1}^{\ell} a_i b_i\frac{x_i(x_i-1)}{2} + \sum_{1\le i<j\le\ell} a_i b_j x_i x_j.
$$

Thus for fixed matrices the central coordinate is a polynomial of total degree at most two in the exponents.

## Depends on

- [Group](../../../group-basics/group.md)

## Proof depends on

None.

## Sources

- D. König, M. Lohrey and G. Zetzsche, "Knapsack and subset sum problems in nilpotent, polycyclic, and co-context-free groups", in Algebra and Computer Science, Contemporary Mathematics 677, American Mathematical Society (2016), 129–144, doi:10.1090/conm/677/13625; arXiv:1507.05145v1, Section 6.2, proof of Theorem 6.8, p. 13.
