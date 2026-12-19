# Symmetric two-product separators from the identity

Let $\Sigma$ be a finite alphabet, $D=\{(w,w):w\in\Sigma^*\}$ the identity relation and
$E \subseteq \Sigma^* \times \Sigma^*$ an automatic relation with $E=E^{-1}$. Then the
following are equivalent:

1. Some $2\text{-PROD}$ relation separates $E$ from $D$.
2. There are regular languages $A,B \subseteq \Sigma^*$ such that
   $(A \times B) \cup (B \times A)$ contains $E$ and is disjoint from $D$.

## Depends on

- [Regular relations](regular-relations.md)
- [Separators with a bounded number of products](product-separators.md)

## Proof depends on

None.

## Sources

- P. Barceló, D. Figueira and R. Morvan, *Separating Automatic Relations*, MFCS 2023, full version [arXiv:2305.08727v2](https://arxiv.org/abs/2305.08727v2), §5, Lemma 5.3 and its proof, p. 11.
