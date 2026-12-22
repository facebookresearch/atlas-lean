# The standard adelic character is trivial on the diagonal field

Let $K$ be a number field and $\mathbb A$ its adele ring, the restricted product of the
completions $K_v$ with respect to the finite valuation rings $\mathcal O_v$. For each place
$v$ take the standard local character $\psi_v$, with the negative exponential at infinity
and the positive exponential on the rational prime-power denominators at the finite places,
extended by trace. For $x=(x_v)_v\in\mathbb A$ put

$$
\psi(x)=\prod_v\psi_v(x_v).
$$

Only finitely many factors differ from $1$. This is a nontrivial continuous additive
character into the complex unit circle, and $\psi(k)=1$ for every diagonally embedded $k\in K$.

## Depends on

- [The standard local characters](standard-local-characters.md), including their conductors.
- [Adelic norm](../adeles-and-ideles/adelic-norm.md), for the indexing of the completions.

## Proof depends on

- [Global trace as a sum of local traces](../../discriminants-ramification/completions-of-number-fields-at-finite-places/global-norm-and-trace-as-products-and-sums-over/algebra-map-trace-eq-sum-adic-completion.md), for $K/\mathbb Q$: the sum of the traces of $k$ over the places above $p$ is the image of $\operatorname{Tr}_{K/\mathbb Q}(k)$ in $\mathbb Q_p$.
- [Trace as a sum over embeddings](../../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/trace-sum-of-embeddings.md), for $K/\mathbb Q$ with target $\mathbb C$: each real embedding contributes once and each conjugate pair contributes twice the real part of either value.

## Sources

- B. Poonen, *Tate's thesis*, MIT 18.786, Spring 2015, PDF of 2025-10-11, §5.2, Proposition 5.3 (not read; unverified).
