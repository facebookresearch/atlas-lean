# Upper ramification groups of a totally ramified extension with a Lie filtration

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $e = v_K(p)$, and $L/K$ a totally ramified Galois extension whose group $G = \operatorname{Gal}(L/K)$ is a $p$-adic Lie group of dimension $d > 0$ with a **Lie filtration** $(G(n))_{n \ge 1}$: $G(1)$ is a non-trivial pro-$p$ group and

$$G(n) = G(n+1)^{p^{-1}} = \{s \in G : s^p \in G(n+1)\},$$

each $G(n)$ being an open normal subgroup of $G$ (Fontaine–Ouyang treat the quotients $G/G(n)$ as Galois groups of finite subextensions). Let $G^v$ be the ramification groups in the upper numbering of [Upper numbering of an infinite Galois extension of a local field](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-an-infinite-galois-extension.md), $G_u$ those in the lower numbering of a finite quotient, and for the group $Q$ of a finite subextension put $v_Q = \inf\{v \ge 0 : Q^v = 1\}$ and $u_Q = \inf\{u \ge 0 : Q_u = 1\}$ ((1.56)–(1.57)). Put

$$\Psi_n = \Psi_{G/G(n)}, \quad v_n = v_{G/G(n)}, \quad u_n = u_{G/G(n)} = \Psi_n(v_n), \quad e_n = e_{G(n)}, \qquad (1.61)$$

where $e_{G(n)}$ is the absolute ramification index $v(p)$ of the fixed field $L^{G(n)}$ in its normalized valuation, and $G(n)^w$ denotes the upper numbering of $L/L^{G(n)}$. Then for each $n \ge 1$ and $v \ge 0$,

$$G^v \cap G(n) = G(n)^{\Psi_n(v)}.$$

In particular $G^v = G(n)^{u_n + (v - v_n)(G : G(n))}$ for $v > v_n$ (1.62), that is, $G^{v_n + te} = G(n)^{u_n + te_n}$ for $t > 0$ (1.63); and for $n, r \ge 1$,

$$v_{G(n)/G(n+r)} = u_n + (v_{n+r} - v_n)(G : G(n)). \qquad (1.64)$$

## Depends on

- [Lie filtration of a p-adic Lie group](../../../../../../../../GroupTheory/profinite-and-topological-groups/totally-disconnected-locally-compact-groups/p-adic-lie-groups/lie-filtration-of-a-p-adic-lie-group.md), for Lie filtrations
- [Upper numbering of an infinite Galois extension of a local field](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-an-infinite-galois-extension.md), for the upper numbering of $G$, of $G(n)$ and of the finite quotients
- [The Herbrand function of a finite Galois extension of local fields](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/the-herbrand-function.md), for the lower numbering of the finite quotients

## Proof depends on

- [Upper numbering of an infinite Galois extension under subgroups and quotients](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-infinite-extensions-under-subgroups-and-quotients.md), for $G^v \cap H = H^{\Psi_{G/H}(v)}$ for an open normal subgroup $H$ (Fontaine–Ouyang, Proposition 1.74 (1))
- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for $\Psi_n(v) = \Psi_n(v_n) + \int_{v_n}^{v} (G : G(n))\,dw$ when $G^w \subseteq G(n)$ for $w > v_n$ ((1.44))

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.4, Proposition 1.74, p. 29; §1.4.1, the Lie filtration, (1.61) and Proposition 1.90 ((1.62)–(1.64)), p. 34, with its proof, p. 35.
