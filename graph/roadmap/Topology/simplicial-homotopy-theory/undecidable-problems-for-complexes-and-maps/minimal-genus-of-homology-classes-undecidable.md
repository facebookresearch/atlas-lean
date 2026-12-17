# The minimal genus of a homology class in a finite 2-complex is not computable

There is no algorithm that decides, for a finite $2$-complex $X$, a class $\omega \in H_2(X; \mathbb{Z})$ and a bound $B$, whether $\omega$ is represented by a map of a closed oriented surface of total genus at most $B$; the same holds for the complexity $\chi^-$.

Let $X$ be a CW complex and $\omega \in H_2(X; \mathbb{Z})$. A *surface representative* of $\omega$ is a continuous map $f : \Sigma \to X$, not necessarily an embedding, of a closed oriented, possibly disconnected, surface $\Sigma$ with $f_*[\Sigma] = \omega$. With sums over the connected components $\Sigma'$ of $\Sigma$, set

$$
g(\Sigma) = \sum_{\Sigma'} g(\Sigma'), \qquad \chi^-(\Sigma) = \sum_{\Sigma'} \max\{0, -\chi(\Sigma')\},
$$

and let $g(\omega)$ and $\chi^-(\omega)$ be the minima of these invariants over all surface representatives of $\omega$.

**Theorem (Kastenholz–Pedron).** Let $B$ be a positive integer and let $i$ be either $\chi^-$ or $g$. There is no algorithm that takes as input (an encoding of) a finite $2$-complex $X$ and a homology class $\omega \in H_2(X; \mathbb{Z})$, and outputs whether $i(\omega) \le B$.

Conventions: $B$ is fixed and the complex and class are the input; for each fixed $B$ the problem is undecidable, so in particular $g$ and $\chi^-$ are not computable functions of $(X, \omega)$. For a connected surface that is not a sphere, $\chi^- = 2g - 2$, but for disconnected surfaces the two minimization problems can differ. In contrast, the source gives an algorithm computing both invariants for a class of complexes that includes all $2$-dimensional CAT($-1$) complexes.

## Depends on

- [Integral singular homology](../../algebraic-topology/homology-cohomology/hurewicz-theorem/integral-homology.md)
- [R-orientation of a topological manifold](../../algebraic-topology/orientation-duality/homological-orientation.md)
- [Fundamental class of a closed R-oriented manifold](../../algebraic-topology/orientation-duality/fundamental-class.md)
- [Continuous map between topological spaces](../../topological-spaces/continuous-map.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Novikov–Boone theorem (unsolvability of the word problem)](../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)
- [Gordon’s presentation associated to a word](gordon-word-presentation.md)
- [The generator a in Gordon’s presentation is a commutator](gordon-a-commutator.md)
- [The generator b in Gordon’s presentation is a commutator](gordon-b-commutator.md)
- [The surface attachment in the minimal-genus reduction](minimal-genus-reduction-complex.md)

## Expansion

Establish Gordon’s word-dependent dichotomy: $G_{\Pi,w}$ is trivial when $w=1$ in $G_{\Pi}$, while both attaching generators $a$ and $b$ have infinite order when $w\ne 1$. Section 7 attributes this step to the proof of Gordon’s Theorem 3. Specify how the relative fundamental class of $\Sigma_{B,2}$ and the two commutator fillings give the integral class $\omega_{\Pi,w}$, and show how to encode the resulting complex and class effectively from $(\Pi,w)$. Prove the genus bound $g(\omega_{\Pi,w})\le B$ when $w=1$ and the obstruction to this bound when $w\ne 1$, then apply the word-problem theorem. For the $\chi^-$ reduction, justify when minimizers can be chosen with exactly one nonspherical component, rather than asserting this for every minimizer: a torus mapped constantly adds no $\chi^-$. Use the connected-surface formula to give the threshold comparison and specify the attachment genus for each fixed positive $\chi^-$ bound.

## Sources

- Thorben Kastenholz and Mark Pedron, *The minimal genus of homology classes in a finite 2-complex*, Algebr. Geom. Topol. 22 (2022), no. 3, 1375–1415, https://doi.org/10.2140/agt.2022.22.1375, read in the copy arXiv:2002.08485v1, whose numbering is used here: the statement is Theorem A ("Minimal Genus is Undecidable") in its introduction, with the definitions of $g$ and $\chi^-$ at the start of the introduction, Gordon's construction and the proof of Theorem A in Section 7 ("Undecidability").
