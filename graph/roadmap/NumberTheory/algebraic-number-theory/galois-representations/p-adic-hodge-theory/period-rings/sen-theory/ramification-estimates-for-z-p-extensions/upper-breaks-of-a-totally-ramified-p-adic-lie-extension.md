# Upper ramification breaks of a totally ramified p-adic Lie extension

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $v_K$ its normalized valuation, $e = v_K(p)$, and $L/K$ a totally ramified Galois extension whose group $G = \operatorname{Gal}(L/K)$ is a $p$-adic Lie group of dimension $d > 0$ with a Lie filtration $(G(n))_{n \ge 1}$, as on [Lie filtration of a p-adic Lie group](../../../../../../../GroupTheory/profinite-and-topological-groups/totally-disconnected-locally-compact-groups/p-adic-lie-groups/lie-filtration-of-a-p-adic-lie-group.md). With the upper numbering of [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), put, for $n \ge 1$,

$$v_n = v_{G/G(n)} = \inf\{v \ge 0 : (G/G(n))^v = 1\},$$

the upper numbering being that of the finite Galois extension $L^{G(n)}/K$ with group $G/G(n)$ ((1.56), (1.61)). Then there are an integer $n_1$ and a constant $c$ such that for all $n \ge n_1$

$$v_{n+1} = v_n + e \quad \text{and} \quad v_n = ne + c.$$

For $G \cong \mathbb{Z}_p$, of dimension $d = 1$, this is [Upper ramification breaks of a totally ramified Z_p-extension](upper-breaks-of-a-totally-ramified-z-p-extension.md).

## Depends on

- [Lie filtration of a p-adic Lie group](../../../../../../../GroupTheory/profinite-and-topological-groups/totally-disconnected-locally-compact-groups/p-adic-lie-groups/lie-filtration-of-a-p-adic-lie-group.md), for $(G(n))$
- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for the groups $(G/G(n))^v$

## Proof depends on

- [A Lie filtration is eventually given by the exponential of a lattice in the Lie algebra](../../../../../../../GroupTheory/profinite-and-topological-groups/totally-disconnected-locally-compact-groups/p-adic-lie-groups/lie-filtration-eventually-given-by-the-exponential-of-a-lattice.md), for (1.65), after replacing $G$ by $G(n_0)$: $(G : G(n)) = p^{nd}$ and $G(n)/G(n+r) \cong (\mathbb{Z}/p^r\mathbb{Z})^d$ for $r \le n + 1$, so that $G(n)/G(n + d + 3)$ is abelian for large $n$
- [Upper ramification groups of a totally ramified extension with a Lie filtration](ramification-and-a-lie-filtration.md), for (1.63), which allows that replacement, and for (1.64)
- [Lower bound for the lower ramification break of a small abelian p-extension](lower-bound-for-small-abelian-p-extensions.md), applied to $A = G(n)/G(n+r)$ with $m = r - 1$, which gives $u_{n+r}/e_{n+r} \ge (p-1)p^{r-2-d}\,u_{n+1}/e_{n+1}$ when $A$ is small, so that for $r = d + 3$ these quotients are not all small
- [Largest upper ramification break of a finite abelian p-extension](largest-upper-break-of-a-finite-abelian-p-extension.md), for clause 2 (a quotient that is not small has $v_A = v_{A/A[p]} + e_A$), which starts the induction $v_{n+1} = v_n + e$
- [Embeddings of the quotients of the ramification filtration into the unit filtration](../../../../../../../RingTheory/ramification/ramification-groups-in-the-lower-numbering/embeddings-of-the-ramification-quotients.md), for the bound $u_n/e_n \le 1/(p-1)$ on the largest lower break that the proof uses without proof

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, (1.56), p. 32; the Lie filtration and (1.61), p. 34; Proposition 1.91 ("There exists an integer $n_1$ and a constant $c$ such that for all $n \ge n_1$, $v_{n+1} = v_n + e$ and $v_n = ne + c$") with its proof and (1.65), p. 35 ("Thus $G(n)/G(n + d + 3)$ is abelian for sufficient large $n$"; "$\frac{u_{n+r}}{e_{n+r}} \ge (p-1)p^{r-2-d} \cdot \frac{u_{n+1}}{e_{n+1}}$"; "But note that the sequence $u_n/e_n \le \frac{1}{p-1}$ is bounded, then for $r = d + 3$, $G(n)/G(n + d + 3)$ can not be all small"). Fontaine–Ouyang follow S. Sen, "Ramification in p-adic Lie extensions", Invent. Math. 17 (1972), 44–50 (§1.4.1, p. 32).
