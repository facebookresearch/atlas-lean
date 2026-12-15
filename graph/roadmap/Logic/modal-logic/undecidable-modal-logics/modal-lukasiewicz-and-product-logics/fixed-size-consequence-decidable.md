# Global consequence over models with a fixed number of worlds is decidable when propositional consequence is

Let $\mathbb{A}$ be a class of $\mathrm{FL}_{ew}$-algebras whose propositional consequence relation $\models_{\mathbb{A}}$ is decidable, and let $j \in \mathbb{N}$. Then global consequence over models with $j$ worlds is decidable: there is an algorithm that, given a finite set $\Gamma$ of many-valued modal formulas and a many-valued modal formula $\varphi$, decides whether $\Gamma \vdash_{jK\mathbb{A}} \varphi$, that is, whether $\mathfrak{M} \models \Gamma$ implies $\mathfrak{M} \models \varphi$ for every $\mathbf{A} \in \mathbb{A}$ and every safe $\mathbf{A}$-Kripke model $\mathfrak{M}$ whose set of worlds has exactly $j$ elements.

The page assumes that the algebras of $\mathbb{A}$ are $\mathrm{FL}_{ew}$-algebras, and that formulas are coded by natural numbers in a standard computable way.

## Remarks

The source states: "Corollary 4.2. Let $\mathbb{A}$ be a class of residuated lattices for which $\models_{\mathbb{A}}$ is decidable, and $j \in \mathbb{N}$. Then the problem of determining whether a formula $\varphi$ follows globally from a finite set of formulas $\Gamma$ in all $\mathbb{A}$-models of cardinality $j$ (denoted by $\vdash_{jK\mathbb{A}}$) is decidable." (p. 1593). The page adds the hypothesis that the algebras of $\mathbb{A}$ are $\mathrm{FL}_{ew}$-algebras, for which the source defines $\models_{\mathbb{A}}$ (p. 1581) and Kripke models (Definition 2.3, p. 1583).

## Depends on

- [Bounded commutative integral residuated lattice](../modal-many-valued-logics/flew-algebra.md)
- [Many-valued modal formula](../modal-many-valued-logics/modal-formula.md)
- [Safe many-valued Kripke model](../modal-many-valued-logics/safe-kripke-model.md)
- [Global consequence in many-valued Kripke models](../modal-many-valued-logics/global-consequence.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Global consequence over a finite frame is decidable when propositional consequence is](finite-frame-consequence-decidable.md)

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §4, Corollary 4.2 and its proof (p. 1593). Its numbering agrees with the [author's preprint (version 2)](https://arxiv.org/abs/2101.08767v2).
