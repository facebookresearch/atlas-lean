# Odd-prime Steenrod reduced powers and Adem relations

For every odd prime $p$, there exists a unique family of stable cohomology operations $P^i \colon H^n(X, A; \mathbb{F}_p) \to H^{n+2i(p-1)}(X, A; \mathbb{F}_p)$ ($i \ge 0$) satisfying $P^0 = \mathrm{id}$, $P^k(x) = x^p$ for $|x| = 2k$, $P^k(x) = 0$ for $2k > |x|$, the Cartan formula, and the odd-prime Adem relations with the Bockstein $\beta$.

Fix an odd prime $p$. For every integer $i \ge 0$, there exist unique natural $\mathbb{F}_p$-linear stable cohomology operations of degree $2i(p - 1)$ on CW pairs $(X, A)$,

$$
P^i \colon H^n(X, A; \mathbb{F}_p) \longrightarrow H^{n + 2i(p-1)}(X, A; \mathbb{F}_p),
$$

satisfying:

1. **Normalization and instability:** $P^0 = \mathrm{id}$; for $x \in H^n(X, A; \mathbb{F}_p)$, $P^k(x) = x^p$ when $n = 2k$ and $P^k(x) = 0$ whenever $2k > n$.
2. **Cartan formula:** $P^k(x \smile y) = \sum_{i+j=k} P^i(x) \smile P^j(y)$, and $\beta(x \smile y) = \beta(x) \smile y + (-1)^{|x|} x \smile \beta(y)$ for the mod-$p$ Bockstein $\beta$ of degree $1$ (with $\beta^2 = 0$).
3. **Odd-prime Adem relations:** for all integers $0 < a < pb$,

$$
P^a P^b = \sum_{c=0}^{\lfloor a/p \rfloor} (-1)^{a+c} \binom{(p-1)(b-c) - 1}{a - pc} P^{a+b-c} P^c \pmod p,
$$

and for all integers $0 < a \le pb$,

$$
P^a \beta P^b = \sum_{c=0}^{\lfloor a/p \rfloor} (-1)^{a+c} \binom{(p-1)(b-c)}{a - pc} \beta P^{a+b-c} P^c + \sum_{c=0}^{\lfloor (a-1)/p \rfloor} (-1)^{a+c-1} \binom{(p-1)(b-c) - 1}{a - pc - 1} P^{a+b-c} \beta P^c \pmod p.
$$

## Expansion

Construct $P^i$ via the cyclic-group ($C_p$) extended power construction on the singular cochain complex with $\mathbb{F}_p$ coefficients (Steenrod–Epstein, Chapters VII–VIII), establish naturality, stability, and the Cartan formula, and derive both families of odd-prime Adem relations from the action on $H^*(B(\mathbb{Z}/p)^m; \mathbb{F}_p)$ and the symmetric-group transfer.

## Depends on

- [Cohomology operations](../unstable-to-stable-and-serre-finiteness/cohomology-operation.md)
- [The cup product](../../homology-cohomology/cup-product.md)
- [The cohomology long exact sequence of a pair](../../homology-cohomology/cohomology-long-exact-sequence-pair.md)

## Proof depends on

- [Cohomology operations](../unstable-to-stable-and-serre-finiteness/cohomology-operation.md)
- [Classification of unstable cohomology operations](../unstable-to-stable-and-serre-finiteness/cohomology-operations-classification.md)
- [The cup product](../../homology-cohomology/cup-product.md)
- [Eilenberg-Zilber theorem: the singular chain complex of X × Y is chain homotopy equivalent to C(X) ⊗ C(Y)](../../homology-cohomology/eilenberg-zilber-theorem.md)
- [Graded commutativity of the cup product](../../homology-cohomology/cup-product-graded-commutativity.md)
- [The $p$th power of a sum of commuting elements in characteristic $p$](../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/prime-power-of-a-sum-of-commuting-elements.md)
- [Every element of a field with $q$ elements satisfies $a^q = a$](../../../../FieldTheory/finite-fields/structure-of-finite-fields/every-element-is-a-root-of-x-pow-q-sub-x.md)

## Sources

- N. E. Steenrod and D. B. A. Epstein, [*Cohomology Operations*](https://doi.org/10.1515/9781400881734), Annals of Mathematics Studies **50**, Princeton University Press, 1962, Chapter VI, Sections 1–2, and Chapter VIII.
- H. Cartan, [“Sur l'itération des opérations de Steenrod”](https://doi.org/10.1007/BF02564552), *Commentarii Mathematici Helvetici* **29** (1955), 40–58.
