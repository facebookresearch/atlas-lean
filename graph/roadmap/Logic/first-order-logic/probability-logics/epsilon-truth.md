# ε-truth in a structure with a probability measure

Let $\mathcal L$ be a first-order language with a countable signature, possibly with equality, and let $\epsilon \in [0, 1]$. Let $\mathcal M$ be an $\mathcal L$-structure with universe $M$, and let $\mathcal D$ be a [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on $M$ defined on a [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md) $\operatorname{dom} \mathcal D$ of subsets of $M$. For an $\mathcal L$-formula $\phi$ whose free variables have been replaced by elements of $M$ (parameters), the relation $(\mathcal M, \mathcal D) \models_\epsilon \phi$, read "$\phi$ is $\epsilon$E-true in $(\mathcal M, \mathcal D)$", is defined by induction on $\phi$:

1. For atomic $\phi$: $(\mathcal M, \mathcal D) \models_\epsilon \phi$ if and only if $\mathcal M \models \phi$.
2. $(\mathcal M, \mathcal D) \models_\epsilon \phi \wedge \psi$ if and only if $(\mathcal M, \mathcal D) \models_\epsilon \phi$ and $(\mathcal M, \mathcal D) \models_\epsilon \psi$; $(\mathcal M, \mathcal D) \models_\epsilon \phi \vee \psi$ if and only if $(\mathcal M, \mathcal D) \models_\epsilon \phi$ or $(\mathcal M, \mathcal D) \models_\epsilon \psi$.
3. $(\mathcal M, \mathcal D) \models_\epsilon \exists x\, \phi(x)$ if and only if $(\mathcal M, \mathcal D) \models_\epsilon \phi(a)$ for some $a \in M$.
4. $(\mathcal M, \mathcal D) \models_\epsilon \forall x\, \phi(x)$ if and only if the set $\{a \in M : (\mathcal M, \mathcal D) \models_\epsilon \phi(a)\}$ belongs to $\operatorname{dom} \mathcal D$ and has $\mathcal D$-measure at least $1 - \epsilon$.
5. Negation: for atomic $\phi$, $(\mathcal M, \mathcal D) \models_\epsilon \neg\phi$ if and only if $(\mathcal M, \mathcal D) \not\models_\epsilon \phi$; $\neg(\phi \wedge \psi)$ is evaluated as $\neg\phi \vee \neg\psi$ and $\neg(\phi \vee \psi)$ as $\neg\phi \wedge \neg\psi$; $\neg\neg\phi$ as $\phi$; $\neg\exists x\, \phi$ as $\forall x\, \neg\phi$; and $\neg\forall x\, \phi$ as $\exists x\, \neg\phi$.
6. $\phi \to \psi$ is evaluated as $\neg\phi \vee \psi$, and $\phi \leftrightarrow \psi$ as $(\phi \to \psi) \wedge (\psi \to \phi)$.

Each universal quantifier binds a single variable, so a block $\forall x_1 \cdots \forall x_n$ is evaluated one quantifier at a time by clause 4. The logic with this notion of truth is called $\epsilon$E-logic.

## Remarks

The source's claims beyond the statement above. A footnote to Definition 2.1.1 (Section 2.1, pp. 6–7) says that the definition is adapted from the source's reference [10], R. Kuyper's paper on satisfiability in probability logic (p. 6). For an atomic formula with free variables the source reads the relation as holding when the formula holds for every tuple $(a_1, \ldots, a_n)$ of elements of $M$ (p. 6); the page states the definition for formulas whose free variables have all been replaced by parameters. On measurability, the source says that a claim that a set has measure at least $1/2$ tacitly includes the claim that the set is measurable (Section 1.1.2, p. 5).

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)

## Sources

- G. Yang, "Computability of validity and satisfiability in probability logics over finite and countable models", *Journal of Applied Non-Classical Logics* 25(4), pp. 324–372, 2015, doi:[10.1080/11663081.2016.1139967](https://doi.org/10.1080/11663081.2016.1139967). The published version was not read; read in arXiv:1410.3059v2 ([arXiv](https://arxiv.org/abs/1410.3059v2)), the latest arXiv version, titled "Computabilities of validity and satisfiability in probability logics over finite and countable models", whose numbering and page numbers are given: Section 1.1.2, p. 5, and Definition 2.1.1, pp. 6–7.
