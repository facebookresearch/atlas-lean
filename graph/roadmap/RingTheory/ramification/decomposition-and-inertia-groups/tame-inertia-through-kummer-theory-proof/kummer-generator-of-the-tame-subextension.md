# A Kummer generator of the maximal tamely ramified subextension

Let $L/K$ be a finite Galois extension of complete discretely valued fields whose residue fields are perfect of
characteristic $p > 0$, $G = \operatorname{Gal}(L/K)$ with ramification groups $G_i$, $L_0 = L^{G_0}$ and
$L_1 = L^{G_1}$, and let $N = (G_0 : G_1) = [L_1 : L_0]$. Then there is a uniformizer $\varpi$ of $L_0$ such that
$L_1 = L_0(\alpha)$ with $\alpha$ a root of $X^N - \varpi$.

Fontaine–Ouyang obtain $\varpi$ by Kummer theory, after noting that $L_0$ contains a primitive $N$-th root of
unity.

## Depends on

- [Ramification groups of a finite Galois extension of local fields](../../ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md), for $G_0$, $G_1$, $L_0$ and $L_1$

## Proof depends on

- [Structure of the quotients of the ramification filtration](../../ramification-groups-in-the-lower-numbering/structure-of-the-ramification-quotients.md), for $\operatorname{Gal}(L_1/L_0) = G_0/G_1$, cyclic of order $N$ prime to $p$
- [Ramification groups of a subgroup](../../ramification-groups-in-the-lower-numbering/ramification-groups-of-a-subgroup.md), for the inertia groups of $L/L_0$ and of $L/L_1$
- [Order of the inertia group](../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/card-inertia-eq-ramification-idx-in-mul.md), for the ramification indices of $L/L_0$ and of $L/L_1$
- [Kummer theory for abelian extensions of exponent dividing n](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/kummer-theory.md), for $L_1 = L_0(\alpha)$ with $\alpha^N \in L_0$
- [Teichmüller representatives of a complete discrete valuation ring](teichmuller-representatives.md), for the roots of unity of $L_0$

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24,
  2022), archived at <https://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.1, p. 23, the passage after Remark 1.65 ("Let $N = e'_{L/K} = [L_1 : L_0]$." … "By Hensel's lemma, $L_0$
  contains a primitive $N$-th root of unity. By Kummer theory, there exists a uniformizing parameter $\varpi$ of
  $L_0$ such that $L_1 = L_0(\alpha)$ with $\alpha$ a root of $X^N - \varpi$.").
