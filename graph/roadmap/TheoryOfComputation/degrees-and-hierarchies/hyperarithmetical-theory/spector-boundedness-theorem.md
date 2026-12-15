# Spector's boundedness theorem

Every $\Sigma^1_1$ set of computable well-orderings has order types bounded by a computable ordinal, that is, strictly below the Church–Kleene ordinal.

**Theorem (Spector, 1955).** Let $\omega_1^{\mathrm{CK}}$ be the least non-computable ordinal and let $\mathrm{WO} \subseteq \mathbb{N}$ be the set of indices $e$ of computable binary relations $\le_e$ on $\mathbb{N}$ that are well-orders, with order type $|e|$. If $S \subseteq \mathrm{WO}$ is $\Sigma^1_1$, then $\sup\{|e| : e \in S\} < \omega_1^{\mathrm{CK}}$.

## Expansion

$\mathrm{WO}$ is $\Pi^1_1$-complete, so it is not $\Sigma^1_1$. If a $\Sigma^1_1$ subset $S$ of $\mathrm{WO}$ had unbounded order types below $\omega_1^{\mathrm{CK}}$, then $e \in \mathrm{WO}$ would hold iff there is $d \in S$ and an order-preserving embedding of $\le_e$ into $\le_d$, a $\Sigma^1_1$ condition; this would make $\mathrm{WO}$ a $\Sigma^1_1$ set, a contradiction.

Key unstated prerequisites needed before this node is ready for formalization:

- $\Pi^1_1$-completeness of the set $\mathrm{WO}$ of computable well-orders
- The Church–Kleene ordinal $\omega_1^{\mathrm{CK}}$
- Comparison of well-orders by order-preserving embeddings

## Depends on

- [Analytical hierarchy](../analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../analytical-class-sigma-1-1.md)
- [Kleene's theorem: the $\Delta^1_1$ sets are the hyperarithmetical sets](../../computability/hyperarithmetical-sets-are-the-delta-1-1-sets.md)

## Proof depends on

- [Analytical hierarchy](../analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../analytical-class-sigma-1-1.md)
- [Kleene's theorem: the $\Delta^1_1$ sets are the hyperarithmetical sets](../../computability/hyperarithmetical-sets-are-the-delta-1-1-sets.md)

## Sources

- C. Spector, "Recursive well-orderings", *Journal of Symbolic Logic* 20 (1955), 151–163, [https://doi.org/10.2307/2266902](https://doi.org/10.2307/2266902) (the boundedness theorem).
