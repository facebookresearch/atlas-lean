# Global non-consequence over finite models is recursively enumerable when propositional consequence is decidable

Let $\mathbb{A}$ be a class of $\mathrm{FL}_{ew}$-algebras whose propositional consequence relation $\models_{\mathbb{A}}$ is decidable, and let $\omega K\mathbb{A}$ be the class of safe $\mathbf{A}$-Kripke models with finitely many worlds and $\mathbf{A} \in \mathbb{A}$. Then the set

$$
\{\langle \Gamma, \varphi \rangle \in \mathcal{P}_{\omega}(\mathit{Fm}) \times \mathit{Fm} : \Gamma \nvdash_{\omega K\mathbb{A}} \varphi\}
$$

of pairs of a finite set $\Gamma$ of many-valued modal formulas and a many-valued modal formula $\varphi$ that does not follow globally from $\Gamma$ in $\omega K\mathbb{A}$ is recursively enumerable.

The page assumes that the algebras of $\mathbb{A}$ are $\mathrm{FL}_{ew}$-algebras, and that formulas and finite sets of formulas are coded by natural numbers in a standard computable way.

## Remarks

The source states: "Lemma 4.3. Let $\mathbb{A}$ be a class of residuated lattices for which $\models_{\mathbb{A}}$ is decidable. Then the set $\{\langle \Gamma, \varphi \rangle \in \mathcal{P}_{\omega}(Fm) \times Fm \colon \Gamma \nvdash_{\omega K\mathbb{A}} \varphi\}$ is recursively enumerable." (p. 1593). The page adds the hypothesis that the algebras of $\mathbb{A}$ are $\mathrm{FL}_{ew}$-algebras, for which the source defines $\models_{\mathbb{A}}$ (p. 1581) and Kripke models (Definition 2.3, p. 1583).

## Depends on

- [Bounded commutative integral residuated lattice](../modal-many-valued-logics/flew-algebra.md)
- [Many-valued modal formula](../modal-many-valued-logics/modal-formula.md)
- [Safe many-valued Kripke model](../modal-many-valued-logics/safe-kripke-model.md)
- [Global consequence in many-valued Kripke models](../modal-many-valued-logics/global-consequence.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Global consequence over models with a fixed number of worlds is decidable when propositional consequence is](fixed-size-consequence-decidable.md)

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §4, Lemma 4.3 and its proof (p. 1593), with $\omega K\mathbb{A}$ defined after Definition 2.3 (p. 1583). Its numbering agrees with the [author's preprint (version 2)](https://arxiv.org/abs/2101.08767v2).
