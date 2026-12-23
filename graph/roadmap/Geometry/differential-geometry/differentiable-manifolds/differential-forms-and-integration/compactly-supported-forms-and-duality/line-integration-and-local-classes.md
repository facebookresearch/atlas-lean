# Integration along a line and the local compact class

On a real-line fibre, integrating a form from the left produces a primitive candidate, but the result can have a constant tail on the right. A fixed bump of total mass one removes that tail. This gives a degree shift for compact supports rather than the degree-preserving equivalence of an ordinary contraction. Let $N$ be a smooth Hausdorff second-countable manifold without boundary; all forms are real.

## Expansion

- **Homotopy and degree shift.** For the compactly supported operator $K$ defined by subtracting the normalized bump tail, establish $dK+Kd=1-Ep_!$ in the fibre-first convention: the horizontal derivatives cancel and the coefficient of $dt$ is $v_t-\rho(t)p_!\beta$. Use this identity and $p_!E=1$ to obtain $H_c^q(N\times\mathbb R)\cong H_c^{q-1}(N)$ with inverse induced by $E$, taking negative degrees to be zero.
- **Euclidean classes.** Compute $H_c^0(\mathrm{pt})=\mathbb R$ and use the shift to show that only degree $n$ survives on $\mathbb R^n$. Show that integration in the standard coordinate orientation vanishes on compactly supported exact top forms and sends a product of unit-integral bumps times $dx^1\wedge\cdots\wedge dx^n$ to $1$. In dimension zero, integration is evaluation at the positively oriented point. This normalizes the top-degree isomorphism with $\mathbb R$; when comparing orders of fibre integration, account for the signs from reordering the coordinate differentials.

## Depends on


- [The compact subcomplex and its cohomology](proper-pullback-and-gluing-by-zero.md)
- [Fibre integration anticommutes with the exterior derivative](compact-line-fibre-integral.md)
- [A normalized bump splits fibre integration](normalized-line-bump-section.md)

## Proof depends on


- [Interchange of integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [The tail-subtracted fibre primitive has compact support](tail-subtracted-primitive-support.md)
- [A one-form on the line has a compactly supported primitive exactly when its integral is zero](line-compact-primitive-criterion.md)

## Sources

- Lorenzo Sadun, [*Notes on Differential Forms*](https://arxiv.org/pdf/1604.07862v1), ch. 6, §1, Th. 1.1 and the construction around (26)–(27), pp. 49–52. Sadun writes the fibre differential last; writing it first gives the anticommutation identities above.
- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf), ENS, 2006–07, §6.5, Lemma 6.48, pp. 264–265; [*Variétés différentielles et formes différentielles*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf), Paris-Saclay, 2018–19, §4.5, Lemma 4.48, pp. 122–123.
- Tau Ceti Project, [differential geometry roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md), §6.4 (Euclidean computation).
