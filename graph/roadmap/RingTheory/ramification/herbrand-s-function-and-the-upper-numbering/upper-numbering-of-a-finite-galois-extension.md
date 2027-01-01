# Upper numbering of the ramification groups of a finite Galois extension

Let a finite group $G$ act faithfully by ring automorphisms on a discrete valuation ring $B$ with maximal ideal $\mathfrak{m}_B$, let $G_u$ be the ramification group of $G$ at $\mathfrak{m}_B$ of index $\lceil u \rceil$ for real $u$, $\varphi$ the Herbrand function of $G$ at $\mathfrak{m}_B$ and $\psi$ its inverse, as in [The Herbrand function of a finite Galois extension of local fields](the-herbrand-function.md) and [The inverse Herbrand function `ψ`](herbrand-psi.md). The **ramification groups in the upper numbering** are

$$G^v = G_{\psi(v)}.$$

Then $G^{\varphi(u)} = G_u$ for every real $u$; $G^{-1} = G$; $G^0 = G_0$; there is $v_0$ with $G^v = 1$ for every $v \ge v_0$; and for every real $v$

$$\psi(v) = \int_0^v (G^0 : G^w)\,dw,$$

$(G^0 : G^w)$ being the relative index of $G^w$ in $G^0$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.3, p. 28, the upper numbering (1.43), "$G^{\Phi(u)} = G_u$. We have $G^{-1} = G$, $G^0 = G_0$ and $G^v = 1$ for
  $v \gg 0$", and the formula (1.44).
