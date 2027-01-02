# Tarski's semigroup theorem on additive measures

In a commutative monoid $(S, +, 0)$ with distinguished element $e$, there exists a monoid homomorphism $\mu \colon S \to [0, \infty]$ with $\mu(e) = 1$ if and only if $(n + 1) e \not\le n e$ for every positive integer $n$.

**Theorem (Tarski, 1938).** Let $(S, +, 0)$ be a commutative monoid with algebraic preorder $\alpha \le \beta$ defined by $\exists \gamma \in S,\; \alpha + \gamma = \beta$, and let $e \in S$. Then the following conditions are equivalent:

1. there exists an additive map $\mu \colon S \to [0, \infty]$ satisfying $\mu(0) = 0$, $\mu(\alpha + \beta) = \mu(\alpha) + \mu(\beta)$ for all $\alpha, \beta \in S$, and $\mu(e) = 1$;
2. for every positive integer $n \ge 1$, $(n + 1)e \not\le n e$ in $S$.

## Depends on

None.

## Proof depends on

- [The cancellation quotient of the bounded submonoid](bounded-submonoid-cancellation.md)
- [The interval of values for a one-step additive extension](one-step-additive-extension.md)
- [Extending an additive measure with infinity off the bounded submonoid](extension-off-the-bounded-submonoid.md)

## Expansion

Separate the comparison of positive multiples under condition 2: $ke\le le$ implies $k\le l$ for positive integers $k,l$.

## Related topics

- [Tarski type semigroup of a group action](tarski-semigroup-of-equidecomposability.md)
- [Hahn–Banach extension of a linear functional dominated by a sublinear functional](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-real-sublinear.md)

## Sources

- Alfred Tarski, *Algebraische Fassung des Maßproblems*, Fund. Math. 31 (1938), 207–223, [DOI 10.4064/fm-31-1-207-223](https://doi.org/10.4064/fm-31-1-207-223).
  Read 24 December 2026 in the ICM scan, §1, Definition 1.9, Corollary 1.10, Remark 1.13, Theorem 1.58 and Remark 1.59 (printed pp. 49–50 and 56).
- Stan Wagon, *The Banach–Tarski Paradox*, Cambridge University Press (1993), [DOI 10.1017/CBO9780511609596](https://doi.org/10.1017/CBO9780511609596), Chapter 9, Theorem 9.1.
