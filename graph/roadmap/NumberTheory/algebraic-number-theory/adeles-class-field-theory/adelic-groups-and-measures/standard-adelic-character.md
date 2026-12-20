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

- [Base change to a finite completion](../../discriminants-ramification/completions-of-number-fields-at-finite-places/the-finite-place-completion-tensor-product/completion-tensor-product-alg-equiv.md), to express the rational trace in $\mathbb Q_p$ as the sum of the traces above $p$.
- [Archimedean base change](../adeles-and-ideles/arch-base-change.md), for the map to the product of the archimedean factors; the trace there counts both members of a complex pair.

## Sources

- B. Poonen, *Tate's thesis*, MIT 18.786, Spring 2015, PDF of 2025-10-11, §5.2, Proposition 5.3 (not read; unverified).
