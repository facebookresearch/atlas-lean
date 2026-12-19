# Reduction from Σ₂ finite graph validity to separated Σ₄ sentences over continuous real functions

Validity of $\Sigma_2$ sentences over finite antireflexive symmetrical relations reduces effectively to truth of separated $\Sigma_4$ sentences over all continuous real functions.

**Lemma (Friedman and Seress).** Let $F$ be the family of all [continuous](../../../../../Topology/topological-spaces/continuous-map.md) functions from $\mathbb{R}$ to $\mathbb{R}$. There is an algorithm that associates with every $\Sigma_2$ sentence $\varphi_R$ of [finite graph theory](finite-graph-theory-gsf.md) ($\mathrm{GSF}$) a separated $\Sigma_4$ [FS sentence](fs-language-and-separated-sentences.md) $\varphi$ such that $(\forall R)\,\varphi_R$ is true if and only if $(\forall f \in F)\,\varphi$ is true (Cantone, Omodeo and Spartà, 2012, Section 1.2, p. 325).

## Depends on

- [First-order sentences about one real function and separated formulas](fs-language-and-separated-sentences.md)
- [First-order theory of finite symmetric irreflexive relations](finite-graph-theory-gsf.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

None.

## Expansion

Cantone, Omodeo and Spartà (2012, Section 1.2, pp. 325–326) state the existence of this algorithm without giving its construction or proof, attributing the result to Friedman and Seress (1989, Section 4, Theorem 4.2) (not read; unverified). A good expansion reads Friedman and Seress (1989), defines the effective translation $\varphi_R \mapsto \varphi$, and breaks out the lemmas proving that $(\forall R)\,\varphi_R$ holds if and only if $(\forall f \in F)\,\varphi$ holds for all continuous $f : \mathbb{R} \to \mathbb{R}$.

## Sources

- D. Cantone, E. G. Omodeo and G. T. Spartà, "Solvable (and unsolvable) cases of the decision problem for fragments of analysis", *Rendiconti dell'Istituto di Matematica dell'Università di Trieste* 44, pp. 313–348, 2012, <https://rendiconti.dmi.units.it/volumi/44/170.pdf>: Section 1.2, pp. 325–326.
- H. Friedman and Á. Seress, "Decidability in elementary analysis. I", *Advances in Mathematics* 76(1), pp. 94–115, 1989, doi:[10.1016/0001-8708(89)90044-3](https://doi.org/10.1016/0001-8708(89)90044-3): cited by Cantone, Omodeo and Spartà (2012, p. 326) as Section 4, Theorem 4.2 (not read; unverified).
