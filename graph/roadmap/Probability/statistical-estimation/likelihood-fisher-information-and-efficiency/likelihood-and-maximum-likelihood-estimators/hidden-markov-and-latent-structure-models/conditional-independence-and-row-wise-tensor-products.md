# Conditional independence and row-wise tensor products

Let $r,q,a_1,\ldots,a_q$ be positive integers, and write $[m]=\{1,\ldots,m\}$ for every positive integer $m$. On a common probability space let $Z$ take values in $[r]$, with $\Pr(Z=i)>0$ for every $i\in[r]$, and let $X_j$ take values in $[a_j]$ for each $j\in[q]$. Write $A_j(i,u)=\Pr(X_j=u\mid Z=i)$ for $i\in[r]$ and $u\in[a_j]$. Let $A$ have entries $A(i,x)=\Pr((X_1,\ldots,X_q)=x\mid Z=i)$ for $i\in[r]$ and $x=(x_1,\ldots,x_q)\in\prod_{\ell=1}^q[a_\ell]$.

The variables $X_1,\ldots,X_q$ are mutually independent given $Z$ if and only if $A$ is the row-wise tensor product of $A_1,\ldots,A_q$. In this product representation the factors are unique among matrices with nonnegative entries and row sums one, and are given by

$$
A_j(i,u)=\sum_{\substack{x\in\prod_{\ell=1}^q[a_\ell]\\x_j=u}} A(i,x),\qquad j\in[q],\quad i\in[r],\quad u\in[a_j].
$$

The case $q=1$ gives a single conditional probability table and the marginal sum has one term.

## Depends on

- [Row-wise tensor product of matrices](row-wise-tensor-product.md).

## Proof depends on

- The factorization criterion for mutual independence under each conditional law $\Pr(\,\cdot\mid Z=i)$.
- Finite marginalization: when a product row is summed over all but one coordinate, the factors that are summed out each contribute their row sum of $1$. This also gives uniqueness among row-stochastic factorizations.

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure models with many observed variables*, Annals of Statistics 37 (2009), 3099–3132, §8, Lemma 12 and its use for grouped variables (arXiv p. 22), and Lemma 14 (arXiv p. 24). <https://arxiv.org/pdf/0809.5032>
