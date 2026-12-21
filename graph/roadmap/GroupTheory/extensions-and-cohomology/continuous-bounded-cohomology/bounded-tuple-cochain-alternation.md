# Contractive alternation of bounded tuple cochains

Let $X$ be a nonempty set and let $V$ be the continuous dual of a real Banach space, with its dual norm. For each integer $n\ge 0$, let $B^n$ be the space of bounded functions $X^{n+1}\to V$ with the supremum norm. Give these spaces the deletion coboundary

$$
(d^n f)(x_0,\ldots,x_{n+1})=\sum_{i=0}^{n+1}(-1)^i f(x_0,\ldots,\widehat{x_i},\ldots,x_{n+1}),
$$

where the hat denotes omission. Let $B^n_{\mathrm{alt}}$ consist of those $f$ for which permuting the entries of any tuple multiplies the value by the sign of the permutation. Write $S_{n+1}$ for the permutation group of $\{0,\ldots,n\}$. For each $n\ge 0$ and each tuple in $X^{n+1}$, define

$$
(A^n f)(x_0,\ldots,x_n)=\frac{1}{(n+1)!}\sum_{\sigma\in S_{n+1}}\operatorname{sgn}(\sigma)f(x_{\sigma(0)},\ldots,x_{\sigma(n)}).
$$

The alternating spaces form a subcomplex, and $A^\bullet$ is a contractive cochain retraction onto it: each $A^n$ has image in $B^n_{\mathrm{alt}}$, fixes that subspace pointwise, has operator norm at most one, and satisfies $d^n A^n=A^{n+1}d^n$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Roberto Frigerio, Bounded Cohomology of Discrete Groups, Mathematical Surveys and Monographs 227, American Mathematical Society (2017), doi:10.1090/surv/227, arXiv:1610.08339v2, §4.10, proof of Proposition 4.26 and the argument for Theorem 4.27 specialized to the trivial group.
