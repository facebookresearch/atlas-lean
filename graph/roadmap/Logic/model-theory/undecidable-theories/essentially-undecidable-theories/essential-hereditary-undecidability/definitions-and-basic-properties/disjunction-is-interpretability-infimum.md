# The disjunction of two theories is their interpretability infimum

Let $U$ and $V$ be recursively enumerable first-order theories in finite signatures. Their [disjunction](disjunction-of-first-order-theories.md) $U \curlyvee V$ is an infimum of $U$ and $V$ in the [interpretability](interpretability-of-first-order-theories.md) preorder $\lhd$:

1. $U \curlyvee V \lhd U$ and $U \curlyvee V \lhd V$;
2. for every recursively enumerable theory $W$ in a finite signature, if $W \lhd U$ and $W \lhd V$, then $W \lhd U \curlyvee V$.

This holds for every choice of the notion of interpretation allowed in Section 2.1 of the source (with or without parameters, piecewise or one-piece, multidimensional, relativized, with congruence for identity).

The statement imposes no consistency restriction on $U$, $V$ or $W$.

## Depends on

- [Disjunction of first-order theories](disjunction-of-first-order-theories.md)
- [Interpretability of first-order theories](interpretability-of-first-order-theories.md)

## Proof depends on

None.

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 2.1, p. 531.
