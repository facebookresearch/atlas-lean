# Ramification of totally ramified Z_p-extensions

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $v_K$ the valuation of $\bar K$ with $v_K(K^\times) = \mathbb{Z}$, $e = v_K(p)$, and $K_\infty \subset \bar K$ a totally ramified Galois extension of $K$ with $\Gamma = \operatorname{Gal}(K_\infty/K) \cong \mathbb{Z}_p$; for $n \ge 0$ let $\Gamma_n = \Gamma^{p^n} \cong p^n\mathbb{Z}_p$ and $K_n = K_\infty^{\Gamma_n}$. Let $\Gamma^v$ ($v \ge -1$) be the ramification groups in the upper numbering of the infinite Galois extension $K_\infty/K$, as on [Upper numbering of an infinite Galois extension of a local field](../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-an-infinite-galois-extension.md), and define the real numbers $v_0 \le v_1 \le \dots$ by $\Gamma^v = \Gamma_n$ for $v_n < v \le v_{n+1}$ (and $\Gamma^v = \Gamma$ for $v \le v_0$). Then:

1. $v_{n+1} = v_n + e$ for all large $n$;
2. for every $n \ge 0$, $\operatorname{Gal}(K_n/K)^v = \Gamma^v\Gamma_n/\Gamma_n$, which is $\Gamma/\Gamma_n$ for $v \le v_0$, $\Gamma_i/\Gamma_n$ for $v_i < v \le v_{i+1}$ with $i < n$, and trivial for $v > v_n$. $\quad$ (1.68)

These are the ramification estimates on which [Tate's normalized traces](tate-normalized-traces.md) and Sen's almost étale descent are built; the folder [Ramification estimates for totally ramified Z_p-extensions](ramification-estimates-for-z-p-extensions/README.md) states the others: the different through the upper numbering, Sen's filtration theorem, Tate's trace theorem and the almost étale condition, and Tate's trace estimate.

## Depends on

- [Upper numbering of an infinite Galois extension of a local field](../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-an-infinite-galois-extension.md), for the upper numbering $\Gamma^v$ of the infinite Galois extension $K_\infty/K$
- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for the upper numbering $\operatorname{Gal}(K_n/K)^v$ of its layers

## Proof depends on

- [Upper ramification breaks of a totally ramified Z_p-extension](ramification-estimates-for-z-p-extensions/upper-breaks-of-a-totally-ramified-z-p-extension.md), for $w_{n+1} = w_n + e$ for $n \ge n_1$, where $w_n = \inf\{v \ge 0 : \operatorname{Gal}(K_n/K)^v = 1\}$, which equals $v_n$ by clause 2
- [Upper numbering of an infinite Galois extension under subgroups and quotients](../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-infinite-extensions-under-subgroups-and-quotients.md), for $(G/H)^v = G^vH/H$ for the closed normal subgroup $H = \Gamma_n$ of $G = \Gamma$ (Fontaine–Ouyang, Proposition 1.74 (2), the form of Herbrand's theorem for infinite extensions), which gives clause 2

## Remarks

- See also on main: [Upper Break](../../upper-break.md).
- See also on main: [The largest upper break of a finite abelian `p`-extension](../../upper-break-upper-ramification-group.md).

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: §13.1, the upper numbering of an infinite Galois extension by passage to the limit, its compatibility with quotients (p. 200), Example 13.1.5 (the jumps of the upper filtration of $\Gamma \cong \mathbb{Z}_p$, pp. 200–201), and Lemma 13.1.6 with its proof (consecutive jumps eventually differ by $e$, p. 201).
- For comparison, J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.4, (1.45) and Proposition 1.74, pp. 28–29; §1.4.2, p. 37 (setting; "suppose $\Gamma^v = \Gamma_n$ for $v_n < v \le v_{n+1}$, then by Proposition 1.91 or by Wyman's result [Wym69], we have $v_{n+1} = v_n + e$ for $n \gg 0$. By Herbrand's Theorem (Theorem 1.71)", followed by (1.68)). Fontaine–Ouyang print the value $1$ "otherwise" in (1.68); for $v \le v_0$ the quotient $\Gamma^v\Gamma_n/\Gamma_n$ is $\Gamma/\Gamma_n$.
