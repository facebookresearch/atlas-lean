# Tate's trace estimate for a totally ramified Z_p-extension

Let $K$, $v_K$, $e$, $K_\infty$, $\Gamma_n$ and $K_n$ be as on [Different of the layers of a totally ramified Z_p-extension](different-of-the-layers-of-a-totally-ramified-z-p-extension.md): $K$ a $p$-adic field in the sense of Fontaine–Ouyang, $v_K(K^\times) = \mathbb{Z}$, $e = v_K(p)$, and $K_n$ the layers of a totally ramified $\mathbb{Z}_p$-extension $K_\infty/K$, $[K_n : K] = p^n$. Then:

1. there is a constant $c$, independent of $n$, such that for all $n \ge 0$ and all $x \in K_n$

    $$v_K\bigl(p^{-n}\operatorname{Tr}_{K_n/K}(x)\bigr) \ge v_K(x) - c; \qquad (1.71)$$

2. $v_K(\mathfrak{D}_{K_{n+1}/K_n}) = e + p^{-n}b_n$ with $(b_n)$ bounded, and there is a constant $a$, independent of $n$, such that for all $n \ge 0$ and all $x \in K_{n+1}$

    $$v_K\bigl(p^{-1}\operatorname{Tr}_{K_{n+1}/K_n}(x)\bigr) \ge v_K(x) - ap^{-n}.$$

Clause 1 follows from clause 2 by the transitivity of traces, $\operatorname{Tr}_{K_n/K} = \operatorname{Tr}_{K_1/K} \circ \dots \circ \operatorname{Tr}_{K_n/K_{n-1}}$, and the convergence of $\sum_n ap^{-n}$. In clause 2 the value of the different comes from (1.70) and the transitivity of the different.

## Depends on

- [Different and discriminant ideals](../../../../../../../../RingTheory/ramification/different-and-discriminant-ideals/README.md), for the different $\mathfrak{D}_{K_{n+1}/K_n}$

## Proof depends on

- [Different of the layers of a totally ramified Z_p-extension](different-of-the-layers-of-a-totally-ramified-z-p-extension.md), for (1.70) for $K_n/K$ and $K_{n+1}/K$
- [Trace of powers of the maximal ideal](../../../../../../../../RingTheory/ramification/different-and-discriminant-ideals/map-trace-maximal-ideal-zpow.md), for $\operatorname{Tr}_{K_{n+1}/K_n}(\mathfrak{m}_{n+1}^i) = \mathfrak{m}_n^j$ with $j = \lfloor (i + d_{n+1})/p \rfloor$, where $\mathfrak{D}_{K_{n+1}/K_n} = \mathfrak{m}_{n+1}^{d_{n+1}}$

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by J. Tate, "p-Divisible groups", Proc. Conf. on Local Fields (T. A. Springer, ed.), Springer, 1967, 158–183 (locator to be checked).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.2, Corollary 1.99 ((1.71)) with its proof, p. 38.
