# Global consequence over a finite frame is decidable when propositional consequence is

Let $\mathbb{A}$ be a class of $\mathrm{FL}_{ew}$-algebras whose propositional consequence relation $\models_{\mathbb{A}}$ is decidable, where, for a finite set $\Gamma \cup \{\varphi\}$ of formulas without modalities, $\Gamma \models_{\mathbb{A}} \varphi$ means that for every $\mathbf{A} \in \mathbb{A}$ and every homomorphism $h$ from the algebra of such formulas into $\mathbf{A}$, if $h(\gamma) = 1$ for each $\gamma \in \Gamma$, then $h(\varphi) = 1$. Let $\mathfrak{F} = \langle W, R \rangle$ be a finite Kripke frame. Then global consequence over $\mathfrak{F}$ is decidable: there is an algorithm that, given a finite set $\Gamma$ of many-valued modal formulas and a many-valued modal formula $\varphi$, decides whether $\Gamma \vdash_{\mathfrak{F}_{\mathbb{A}}} \varphi$, that is, whether $\mathfrak{M} \models \Gamma$ implies $\mathfrak{M} \models \varphi$ for every $\mathbf{A} \in \mathbb{A}$ and every safe $\mathbf{A}$-Kripke model $\mathfrak{M}$ with frame $\mathfrak{F}$.

The page assumes that the algebras of $\mathbb{A}$ are $\mathrm{FL}_{ew}$-algebras, and that formulas are coded by natural numbers in a standard computable way.

## Remarks

The source states: "Lemma 4.1. Let $\mathfrak{F}$ be a finite frame, and $\mathbb{A}$ a class of residuated lattices for which $\models_{\mathbb{A}}$ is decidable. Then $\vdash_{\mathfrak{F}_{\mathbb{A}}}$ is decidable." (p. 1592). It defines $\models_{\mathbb{A}}$ and $\mathbf{A}$-Kripke models for "a class of $\mathbf{FL_{ew}}$-algebras $\mathbb{A}$" (p. 1581) and for "an $\mathbf{FL_{ew}}$-algebra" (Definition 2.3, p. 1583); the page adds the hypothesis that the algebras of $\mathbb{A}$ are $\mathrm{FL}_{ew}$-algebras.

## Depends on

- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Bounded commutative integral residuated lattice](../modal-many-valued-logics/flew-algebra.md)
- [Many-valued modal formula](../modal-many-valued-logics/modal-formula.md)
- [Safe many-valued Kripke model](../modal-many-valued-logics/safe-kripke-model.md)
- [Global consequence in many-valued Kripke models](../modal-many-valued-logics/global-consequence.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §4, Lemma 4.1 and its proof (pp. 1592–1593), with $\models_{\mathbb{A}}$ defined in §2 (p. 1581) and $\vdash_{\mathfrak{F}_{\mathbf{A}}}$ after Definition 2.4 (p. 1584). Its numbering agrees with the [author's preprint (version 2)](https://arxiv.org/abs/2101.08767v2).
