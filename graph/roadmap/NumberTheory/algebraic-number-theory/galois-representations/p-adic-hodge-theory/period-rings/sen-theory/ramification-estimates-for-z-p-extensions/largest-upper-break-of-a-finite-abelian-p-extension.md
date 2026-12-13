# Largest upper ramification break of a finite abelian p-extension

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $v_K$ its normalized valuation, $L/K$ a totally ramified finite Galois extension whose group $G$ is an abelian $p$-group, and $e_G = v_K(p)$. With the ramification groups $G^v$ in the upper numbering of [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), put

$$v_G = \inf\{v \ge 0 : G^v = 1\}, \qquad (1.56)$$

and define $v_{G/H}$ in the same way for the group $G/H$ of the fixed field $L^H$ of a subgroup $H$ over $K$. For $n \ge 1$ let $G[n]$ be the $n$-torsion subgroup of $G$. Then:

1. if $v_G \le \frac{p}{p-1}e_G$, then $v_G \ge p^m v_{G/G[p^m]}$ for all $m \ge 1$;
2. if $v_G > \frac{p}{p-1}e_G$, then $v_G = v_{G/G[p]} + e_G$.

## Remarks

See also on main: [The largest upper break of a finite abelian `p`-extension](../../../upper-break-upper-ramification-group.md).

## Depends on

- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for the groups $G^v$

## Proof depends on

- [p-th powers of the upper ramification groups of a finite abelian p-extension](p-th-powers-of-upper-ramification-groups.md), for (1.59), applied just above $t_m = p^{-m}v_G \le e_G/(p-1)$ in the proof of clause 1 and just above $t = v_G - e_G > e_G/(p-1)$ in the proof of clause 2
- [The upper numbering is compatible with quotients](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-and-quotients.md), for $(G/H)^v = G^vH/H$, so that $(G/H)^v = 1$ exactly when $G^v \subseteq H$

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by Serre, *Local Fields* (locator to be checked), of which no readable copy is written on main.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, (1.56), p. 32; Corollary 1.87, p. 33, with its proof, p. 34.
