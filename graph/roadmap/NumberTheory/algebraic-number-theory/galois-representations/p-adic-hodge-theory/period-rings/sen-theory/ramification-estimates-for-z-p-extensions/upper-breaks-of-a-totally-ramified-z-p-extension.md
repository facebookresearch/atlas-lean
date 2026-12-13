# Upper ramification breaks of a totally ramified Z_p-extension

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $v_K$ its normalized valuation, $e = v_K(p)$, and $K_\infty/K$ a totally ramified Galois extension with $\Gamma = \operatorname{Gal}(K_\infty/K) \cong \mathbb{Z}_p$; for $n \ge 0$ let $\Gamma_n = \Gamma^{p^n}$ and $K_n = K_\infty^{\Gamma_n}$, so that $\operatorname{Gal}(K_n/K) = \Gamma/\Gamma_n$. With the upper numbering of [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), put

$$w_n = \inf\{v \ge 0 : \operatorname{Gal}(K_n/K)^v = 1\}.$$

Then there are an integer $n_1$ and a constant $c$ such that for all $n \ge n_1$

$$w_{n+1} = w_n + e \quad \text{and} \quad w_n = ne + c.$$

This is Fontaine–Ouyang's Proposition 1.91 for $G = \Gamma$, of dimension $d = 1$, with the Lie filtration $G(n) = \Gamma_{n-1}$ ($n \ge 1$): $G(1) = \Gamma$ is a non-trivial pro-$p$ group, and $\{s \in \Gamma : s^p \in \Gamma_n\} = \Gamma_{n-1}$ as $\mathbb{Z}_p$ is torsion free; their $v_n = v_{G/G(n)}$ is $w_{n-1}$, and the isomorphisms (1.65) are the identifications $\Gamma_n/\Gamma_{n+r} \cong p^n\mathbb{Z}_p/p^{n+r}\mathbb{Z}_p \cong \mathbb{Z}/p^r\mathbb{Z}$. Fontaine–Ouyang note in their Remark 1.93 that for $G = \mathbb{Z}_p$ the result is due to Wyman, without class field theory.

## Depends on

- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for the groups $\operatorname{Gal}(K_n/K)^v$

## Proof depends on

- [Upper ramification groups of a totally ramified extension with a Lie filtration](ramification-and-a-lie-filtration.md), for (1.63), which allows replacing $\Gamma$ by $\Gamma_{n_0}$, and for (1.64)
- [Lower bound for the lower ramification break of a small abelian p-extension](lower-bound-for-small-abelian-p-extensions.md), applied to $A = \Gamma_{n-1}/\Gamma_{n+r-1}$ with $m = r - 1$, which shows that these quotients are not all small for $r = d + 3 = 4$
- [Largest upper ramification break of a finite abelian p-extension](largest-upper-break-of-a-finite-abelian-p-extension.md), for clause 2 (a quotient that is not small has $v_A = v_{A/A[p]} + e_A$), which starts the induction $w_{n+1} = w_n + e$
- [Embeddings of the quotients of the ramification filtration into the unit filtration](../../../../../../../RingTheory/ramification/ramification-groups-in-the-lower-numbering/embeddings-of-the-ramification-quotients.md), for the bound $u_n/e_n \le 1/(p-1)$ on the largest lower break that the proof uses without proof; it follows from the injections $\theta_i \colon G_i/G_{i+1} \hookrightarrow U_L^i/U_L^{i+1}$ and the $p$-th power map on principal units

## Expansion

This node is still to be broken down. Brinon–Conrad state the first equation, $w_{n+1} = w_n + e$ for large $n$, as their Lemma 13.1.6 (p. 201). A good expansion settles the second equation, $w_n = ne + c$, from a source that states it.

## Remarks

- See also on main: [The largest upper break of a finite abelian `p`-extension](../../../upper-break-upper-ramification-group.md).

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: §13.1, Lemma 13.1.6 with its proof (p. 201): the jumps $y_m$ of the upper filtration of $\Gamma$ satisfy $y_{m+1} = y_m + e$ for all large $m$.
- For comparison, J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, the Lie filtration and (1.61), p. 34; Proposition 1.91 with its proof and (1.65), p. 35 (the bound "the sequence $u_n/e_n \le \frac{1}{p-1}$ is bounded" is in that proof); Remark 1.93, p. 36; §1.4.2, p. 37 (the setting $\Gamma_n$, $K_n$, and "by Proposition 1.91 or by Wyman's result [Wym69], we have $v_{n+1} = v_n + e$ for $n \gg 0$").
