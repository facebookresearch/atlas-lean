# Extension of consistent measures on the canonical filtration of continuous paths

Let $E$ be a Polish space, $\Omega=C([0,\infty),E)$ with coordinate maps $X_t(\omega)=\omega(t)$, $\mathcal F_t=\sigma(X_s:s\le t)$ and $\mathcal F=\sigma\bigl(\bigcup_{t\ge0}\mathcal F_t\bigr)$. Let $P_t$, $t\ge0$, be probability measures on $(\Omega,\mathcal F_t)$ that are consistent: $P_u$ restricted to $\mathcal F_t$ is $P_t$ whenever $t\le u$. Then there is a unique probability measure $P$ on $(\Omega,\mathcal F)$ whose restriction to $\mathcal F_t$ is $P_t$ for every $t\ge0$.

## Depends on

- [Polish space](../../Topology/descriptive-set-theory/polish-spaces/polish-spaces.md)
- [Continuous map between topological spaces](../../Topology/topological-spaces/continuous-map.md)
- [Borel σ-algebra](../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Natural filtration of a family of functions](../stochastic-processes/filtrations/filtration-natural.md)
- [Probability measure](probability-measures/is-probability-measure.md)

## Proof depends on

- [The natural filtration as a pullback from the product of past coordinates](../stochastic-processes/filtrations/natural-filtration-as-a-pullback.md)
- [Evaluations generate the Borel σ-algebra on continuous maps](../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/borel-sigma-algebra-of-continuous-maps.md)
- [Second countability of the compact-open topology](second-countable-compact-open.md)
- [Completeness for uniform convergence on compact sets](complete-compact-convergence.md)
- [Continuity of restriction in the compact-open topology](continuous-restriction-compact-open.md)
- [Constant extension preserves a continuous map on its interval](constant-extension-on-interval.md)
- [Supremum over a cofinal family of indices](supremum-cofinal-family.md)
- [Law of a random element](probability-measures/probability-measure-map.md)
- [Finite measures on Polish spaces are inner regular](../../MeasureTheory/measures/regular-measures/inner-regularity-of-finite-measures-on-polish-spaces/inner-regular-compact-closed-of-finite.md)
- [Tychonoff's theorem](../../Topology/compactness/tychonoff-theorem.md)
- [The set where two continuous maps into a Hausdorff space agree is closed](../../Topology/general-topology/hausdorff-separation/hausdorff-agreement-set-closed.md)
- [Restriction recovers the pieces of a glued continuous map](restriction-of-glued-continuous-map.md)
- [Kolmogorov extension theorem](kolmogorov-extension-theorem/kolmogorov-extension.md)
- [Countable additivity by approximation from a compact system](countable-additivity-compact-system.md)
- [Countably additive contents are countably subadditive](countably-additive-content-subadditive.md)
- [Existence of the Carathéodory extension](../../MeasureTheory/measures/carath-odory-s-extension-theorem/exists-measure-extension.md)
- [Every algebra of sets is a π-system](../../MeasureTheory/measures/carath-odory-s-extension-theorem/is-set-algebra-is-pi-system.md)
- [Dynkin's π–λ theorem](../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Expansion

Write $C_t=C([0,t],E)$ with the compact-open topology and $r_t(\omega)=\omega|_{[0,t]}$.
The following steps still need sources and links in the generality of a Polish state space:

1. Show that $C_t$ is Polish and that $\mathcal F_t=r_t^{-1}(\mathcal B(C_t))$, including $t=0$.
   Distinguish the product of all coordinate spaces from the space of continuous paths.
   Check continuity and surjectivity of restriction both from $\Omega$ and between finite horizons.
2. Reduce to integer times. On $\mathcal A=\bigcup_{n\ge0}\mathcal F_n$, verify the algebra laws and
   show that assigning $m(A)=P_n(A)$ for $A\in\mathcal F_n$ gives a well-defined additive content.
3. Prove that the sets $r_n^{-1}(K)$ with $K\subseteq C_n$ compact form a compact system on $\Omega$.
   Account for compatibility of the finite paths on overlaps and for gluing them into a single path.
   Establish the inner approximation hypothesis for $m$ using the laws of $r_n$ under $P_n$, and hence
   countable additivity on $\mathcal A$.
4. Apply Carathéodory's theorem, verify the mass and all the restrictions of the extension, and prove
   uniqueness by the $\pi$–$\lambda$ theorem.

## Remarks

The source's claims beyond the statement above.

Najnudel and Nikeghbali give a counterexample when the filtration is enlarged. On real continuous paths,
add all subsets of Wiener-null events from the full coordinate $\sigma$-algebra to every $\mathcal F_t$.
On these enlarged $\sigma$-algebras the densities $\exp(X_t-t/2)$ relative to completed Wiener measure
specify consistent probabilities with no common extension. The event that the path never goes below $-1$
already has probability zero at time zero, whereas Brownian motion with drift one would give it positive
probability (§1, pp. 2–4).

## Sources

- D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Springer, 1979, Chapter 1.
- J. Najnudel and A. Nikeghbali, [*A new kind of augmentation of filtrations*](https://arxiv.org/abs/0910.4959v2),
  ESAIM: Probability and Statistics 15 (2011), S39–S57. In arXiv:0910.4959v2 see §1, pp. 2–4 for the
  counterexample and the end of the proof of Proposition 4.2, p. 17 for passing from integer restrictions
  to all times. Proposition 4.3, p. 18 treats Euclidean state spaces.
