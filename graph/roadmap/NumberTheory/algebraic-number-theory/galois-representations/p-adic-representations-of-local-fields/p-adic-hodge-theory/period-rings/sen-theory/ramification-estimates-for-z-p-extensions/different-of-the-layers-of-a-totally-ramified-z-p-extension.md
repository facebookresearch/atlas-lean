# Different of the layers of a totally ramified Z_p-extension

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $v_K$ the valuation of $\bar K$ with $v_K(K^\times) = \mathbb{Z}$, $e = v_K(p)$, and $K_\infty/K$ a totally ramified Galois extension with $\Gamma = \operatorname{Gal}(K_\infty/K) \cong \mathbb{Z}_p$, $\Gamma_n = \Gamma^{p^n}$ and $K_n = K_\infty^{\Gamma_n}$. Then there are a constant $c$ and a bounded sequence $(a_n)_{n \ge 0}$ of real numbers with

$$v_K(\mathfrak{D}_{K_n/K}) = en + c + p^{-n}a_n \qquad (1.70)$$

for all $n \ge 0$. The proof evaluates (1.54), $v_K(\mathfrak{D}_{K_n/K}) = \int_{-1}^{\infty} (1 - |\operatorname{Gal}(K_n/K)^v|^{-1})\,dv$, with $|\operatorname{Gal}(K_n/K)^v| = p^{n-i}$ for $v_i < v \le v_{i+1}$, $i < n$, by (1.68).

## Depends on

- [Different and discriminant ideals](../../../../../../../../RingTheory/ramification/different-and-discriminant-ideals/README.md), for the different $\mathfrak{D}_{K_n/K}$

## Proof depends on

- [The different through the ramification groups](../../../../../../../../RingTheory/ramification/decomposition-and-inertia-groups/different-ramification-properties-of-sep.md), for (1.54) for $K_n/K$
- [Ramification of totally ramified Z_p-extensions](../ramification-of-totally-ramified-z-p-extensions.md), for (1.68) and $v_{n+1} = v_n + e$ for $n \gg 0$

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.2, Proposition 1.98 ((1.70)) with its proof ("We apply (1.68) and (1.54)"), p. 38.
