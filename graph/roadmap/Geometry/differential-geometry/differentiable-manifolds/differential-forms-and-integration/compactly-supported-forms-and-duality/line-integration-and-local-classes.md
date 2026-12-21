# Integration along a line and the local compact class

On a real-line fibre, integrating a form from the left produces a primitive candidate, but the result can have a constant tail on the right. A fixed bump of total mass one removes that tail. This gives a degree shift for compact supports rather than the degree-preserving equivalence of an ordinary contraction. Let $N$ be a smooth Hausdorff second-countable manifold without boundary; all forms are real.

## Expansion

- **Fibre integral.** For the projection $p:N\times\mathbb R\to N$, write a compactly supported form as $\beta=h_t+dt\wedge v_t$, with $h_t,v_t$ forms on $N$. Set $p_!\beta=\int_{\mathbb R}v_t\,dt$ (zero on functions). This is smooth, with support in $p(\operatorname{supp}\beta)$. Since the vertical coefficient of $d\beta$ is $\partial_t h_t-d_Nv_t$ and $h_t$ vanishes at both ends, $p_!d=-d_Np_!$.
- **Bump insertion.** Fix $\rho\in C_c^\infty(\mathbb R)$ with $\int\rho=1$. The map $E\alpha=\rho(t)\,dt\wedge p^*\alpha$ on compactly supported forms raises degree by one and satisfies $dE=-Ed_N$ and $p_!E=1$. The signs correspond to writing $dt$ first in both maps.
- **Removing the tail.** Put $R(t)=\int_{-\infty}^t\rho(s)\,ds$ and $K\beta=\int_{-\infty}^t v_s\,ds-R(t)\,p_!\beta$, read as a horizontal form on the product. It vanishes outside $p(\operatorname{supp}\beta)\times[a,b]$ if $[a,b]$ contains both the fibre coordinates of the support and $\operatorname{supp}\rho$. Differentiation gives $dK+Kd=1-Ep_!$: the horizontal derivatives cancel and the vertical coefficient is $v_t-\rho(t)p_!\beta$. Thus $p_!$ induces $H_c^q(N\times\mathbb R)\cong H_c^{q-1}(N)$, with inverse induced by $E$ (negative degrees are zero).
- **The one-dimensional obstruction.** For $f\in C_c^\infty(\mathbb R)$, the unique primitive of $f(t)\,dt$ vanishing far to the left is $t\mapsto\int_{-\infty}^t f(s)\,ds$. It vanishes far to the right exactly when $\int_{\mathbb R} f=0$. In particular a unit-integral bump is ordinarily exact but is not the derivative of a compactly supported function.
- **Euclidean classes.** Starting from $H_c^0(\mathrm{pt})=\mathbb R$, iterate the shift to see that only degree $n$ survives on $\mathbb R^n$. With its standard orientation, integration identifies $H_c^n(\mathbb R^n)$ with $\mathbb R$: compactly supported exact top forms have zero integral, while a product bump times $dx^1\wedge\cdots\wedge dx^n$ can have integral one. This fixes the generator's sign independently of the order of fibre integrations.

## Depends on

- [The compact subcomplex and its cohomology](proper-pullback-and-gluing-by-zero.md)

## Proof depends on

- [Interchange of integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Sources

- Lorenzo Sadun, [*Notes on Differential Forms*](https://arxiv.org/pdf/1604.07862v1), ch. 6, §1, Th. 1.1 and the construction around (26)–(27), pp. 49–52. Sadun writes the fibre differential last; writing it first gives the anticommutation identities above.
- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf), ENS, 2006–07, §6.5, Lemma 6.48, pp. 264–265; [*Variétés différentielles et formes différentielles*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf), Paris-Saclay, 2018–19, §4.5, Lemma 4.48, pp. 122–123.
- Tau Ceti Project, [differential geometry roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md), §6.4 (Euclidean computation).
