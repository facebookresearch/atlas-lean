# Maximal chains and families of finite character

Let $R$ be a binary relation on a type $X$. An $R$-chain is a subset in which each pair of distinct elements is related in at least one direction. For a chain admitting a strictly larger chain, choose such an extension as its successor; otherwise leave the set unchanged. Form the smallest family closed under this successor operation and arbitrary unions, including the empty union. The union of the whole family is an $R$-chain not properly contained in any other $R$-chain.

## Idea

Closure under unions allows a chain to grow through stages that have no immediate predecessor.

## Statements

- [Hausdorff's maximal chain principle (`maxChain_spec`)](hausdorff-s-maximal-chain-principle.md).
- [The Teichmüller–Tukey lemma (`Order.IsOfFiniteCharacter.exists_maximal`)](the-teichm-ller-tukey-lemma.md). The finite-character principle gives a maximal extension inside an inclusion-ordered family, rather than a maximal chain for a relation.
