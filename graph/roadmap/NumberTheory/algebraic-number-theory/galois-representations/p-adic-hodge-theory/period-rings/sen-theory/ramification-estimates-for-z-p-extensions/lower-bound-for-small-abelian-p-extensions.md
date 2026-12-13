# Lower bound for the lower ramification break of a small abelian p-extension

Let $K$, $L$, $G$, $e_G$, $v_G$ and $G[n]$ be as on [Largest upper ramification break of a finite abelian p-extension](largest-upper-break-of-a-finite-abelian-p-extension.md), and with the lower numbering $G_u$ of [The Herbrand function of a finite Galois extension of local fields](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/the-herbrand-function.md) put

$$u_G = \inf\{u \ge 0 : G_u = 1\}, \qquad (1.57)$$

so that $u_G = \Psi_G(v_G) \le |G|\,v_G$ (1.58), where $\Psi_G = \psi_{L/K}$; define $u_{G/H}$ in the same way for the group $G/H$ of $L^H/K$. Call $G$ **small** if $v_G \le \frac{p}{p-1}e_G$. If $G$ is small, then for every $m \ge 1$

$$u_G \ge p^{m-1}(p-1)\,(G[p^m] : G[p])\,u_{G/G[p^m]}.$$

Fontaine–Ouyang print the right-hand side of (1.60) with $u_{G/G[p]}$; their proof ends with $u_{G/G[p^m]}$, the form stated here, which is also the form their proof of Proposition 1.91 uses (with $u_{n+1} = u_{A/A[p^{r-1}]}$ for $m = r - 1$).

## Depends on

- [Largest upper ramification break of a finite abelian p-extension](largest-upper-break-of-a-finite-abelian-p-extension.md), for $v_G$
- [The Herbrand function of a finite Galois extension of local fields](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/the-herbrand-function.md), for $G_u$
- [Properties of the Herbrand function](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/properties-of-the-herbrand-function.md), for $\psi_{L/K}$

## Proof depends on

- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for $\psi_{L/K}(v) = \int_0^v (G^0 : G^w)\,dw$ ((1.44)), which gives (1.58) and the lower bound $u_G \ge (v_G - p^{-1}v_G - \varepsilon)(G : G^{p^{-1}v_G + \varepsilon})$
- [p-th powers of the upper ramification groups of a finite abelian p-extension](p-th-powers-of-upper-ramification-groups.md), for $(G^{p^{-1}v_G + \varepsilon})^p = 1$, so that $G^{p^{-1}v_G + \varepsilon} \subseteq G[p]$
- [Largest upper ramification break of a finite abelian p-extension](largest-upper-break-of-a-finite-abelian-p-extension.md), for $v_G \ge p^m v_{G/G[p^m]}$ (clause 1)

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by S. Sen, "Ramification in p-adic Lie extensions", Invent. Math. 17 (1972), 44–50 (locator to be checked), of which no readable copy is written on main.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, (1.57)–(1.58), p. 32; Definition 1.88 and Lemma 1.89 ((1.60)) with its proof, p. 34; proof of Proposition 1.91, p. 35.
