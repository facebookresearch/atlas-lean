# Tate's trace estimate for a totally ramified Z_p-extension

Let $K$, $v_K$, $e$, $K_\infty$, $\Gamma_n$ and $K_n$ be as on [Different of the layers of a totally ramified Z_p-extension](different-of-the-layers-of-a-totally-ramified-z-p-extension.md): $K$ a $p$-adic field in the sense of Fontaine–Ouyang, $v_K(K^\times) = \mathbb{Z}$, $e = v_K(p)$, and $K_n$ the layers of a totally ramified $\mathbb{Z}_p$-extension $K_\infty/K$, $[K_n : K] = p^n$. Then:

1. there is a constant $c$, independent of $n$, such that for all $n \ge 0$ and all $x \in K_n$

    $$v_K\bigl(p^{-n}\operatorname{Tr}_{K_n/K}(x)\bigr) \ge v_K(x) - c; \qquad (1.71)$$

2. $v_K(\mathfrak{D}_{K_{n+1}/K_n}) = e + p^{-n}b_n$ with $(b_n)$ bounded, and there is a constant $a$, independent of $n$, such that for all $n \ge 0$ and all $x \in K_{n+1}$

    $$v_K\bigl(p^{-1}\operatorname{Tr}_{K_{n+1}/K_n}(x)\bigr) \ge v_K(x) - ap^{-n}.$$

## Depends on

- [Trace of an element of a commutative algebra](../../../../../../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-trace.md), for the field traces $\operatorname{Tr}_{K_n/K}$ and $\operatorname{Tr}_{K_{n+1}/K_n}$
- [Different and discriminant ideals](../../../../../../../../RingTheory/ramification/different-and-discriminant-ideals/README.md), for the different $\mathfrak{D}_{K_{n+1}/K_n}$

## Proof depends on

- [Different of the layers of a totally ramified Z_p-extension](different-of-the-layers-of-a-totally-ramified-z-p-extension.md), for (1.70) for $K_n/K$ and $K_{n+1}/K$
- Transitivity of the different in $K \subseteq K_n \subseteq K_{n+1}$ (Mathlib, `differentIdeal_eq_differentIdeal_mul_differentIdeal`)
- [Additive valuations scale by the ramification index](../../../../../../../../RingTheory/ramification/ramification-index-and-inertia-degree/add-val-algebra-map-eq-ramification-idx.md), for the factor $p^n$ relating the normalized valuations of $K_n$ and $K$ on $\mathcal O_K$
- [Trace of powers of the maximal ideal](../../../../../../../../RingTheory/ramification/different-and-discriminant-ideals/map-trace-maximal-ideal-zpow.md), for $\operatorname{Tr}_{K_{n+1}/K_n}(\mathfrak{m}_{n+1}^i) = \mathfrak{m}_n^j$ with $j = \lfloor (i + d_{n+1})/p \rfloor$, where $\mathfrak{D}_{K_{n+1}/K_n} = \mathfrak{m}_{n+1}^{d_{n+1}}$
- [Composition of traces in a tower](../../../../../../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/trace-in-a-tower.md), for $\operatorname{Tr}_{K_{n+1}/K} = \operatorname{Tr}_{K_n/K} \circ \operatorname{Tr}_{K_{n+1}/K_n}$
- [The real geometric series](../../../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md), for $\sum_{n \ge 0} p^{-n} = (1-p^{-1})^{-1}$

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by J. Tate, "p-Divisible groups", Proc. Conf. on Local Fields (T. A. Springer, ed.), Springer, 1967, 158–183 (locator to be checked).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.2, Corollary 1.99 ((1.71)) with its proof, p. 38.
