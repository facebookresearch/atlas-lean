# Independent-set density gap from the 2-to-2 Games Theorem

For a finite simple graph $G=(V,E)$ with $|V|\ge 1$, let $\alpha(G)$ be the largest cardinality of a subset of $V$ containing no edge. The maximum independent-set density is $\alpha(G)/|V|$.

**Theorem (Khot–Minzer–Safra, §1.3.1).** For every fixed constant $\varepsilon$ with $0<\varepsilon<\frac{1}{2}(1-1/\sqrt{2})$, it is NP-hard, given a finite simple graph $G=(V,E)$ with $|V|\ge 1$, to distinguish the following cases under the promise that one of them holds:

- $\alpha(G)/|V|\ge 1-1/\sqrt{2}-\varepsilon$.
- $\alpha(G)/|V|\le \varepsilon$.

## Proof depends on

- [The 2-to-2 Games Theorem (imperfect completeness)](two-to-two-games-and-grassmann-tests/two-to-two-theorem.md)

## Sources

- S. Khot, D. Minzer and M. Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*, Annals of Mathematics 198 (2023), 1–92. The gap is stated in §1.3.1, “Hardness Results,” second item, p. 6 of [ECCC TR18-006, revision 2](https://eccc.weizmann.ac.il/report/2018/006/revision/2/download/). The 2-to-2 Games Theorem is Theorem 1.4, §1.3, on the same page.
