# Global consequence over finite standard Łukasiewicz or product Kripke models is not recursively enumerable

Let $\omega K\mathrm{Ł}$ be the class of safe $[0,1]_{\mathrm{Ł}}$-Kripke models with finitely many worlds over the standard MV-algebra $[0,1]_{\mathrm{Ł}}$, and $\omega K\Pi$ the class of safe $[0,1]_{\Pi}$-Kripke models with finitely many worlds over the standard product algebra $[0,1]_{\Pi}$. Then neither of the sets

$$
\{\langle \Gamma, \varphi \rangle \in \mathcal{P}_{\omega}(\mathit{Fm}) \times \mathit{Fm} : \Gamma \vdash_{\omega K\mathrm{Ł}} \varphi\}, \qquad \{\langle \Gamma, \varphi \rangle \in \mathcal{P}_{\omega}(\mathit{Fm}) \times \mathit{Fm} : \Gamma \vdash_{\omega K\Pi} \varphi\}
$$

of pairs of a finite set $\Gamma$ of many-valued modal formulas and a many-valued modal formula $\varphi$ that follows globally from $\Gamma$ in the class is recursively enumerable.

The page assumes that formulas and finite sets of formulas are coded by natural numbers in a standard computable way.

## Remarks

The source states: "The previous lemma implies that, for every class of algebras $\mathbb{C}$ satisfying the premises of Theorem 3.1 for which $\models_{\mathbb{C}}$ is decidable, the logic $\vdash_{\omega K\mathbb{C}}$ is not recursively enumerable." (pp. 1593–1594), "Since Ł and $\Pi$ are decidable logics [26], their standard completeness implies that $\models_{[0,1]_{\mathrm{Ł}}}$ and $\models_{[0,1]_{\Pi}}$ are decidable too, leading to the following corollary." and "Corollary 4.4. The logics $\vdash_{\omega K\mathrm{Ł}}$ and $\vdash_{\omega K\Pi}$ are not axiomatizable." (p. 1594). It defines: "We will say that a logic is *axiomatizable* whenever it can be axiomatized using a recursive set of finitary rules." and states: "Observation. A finitary logic is recursively enumerable if and only if it is axiomatizable." (p. 1581).

## Depends on

- [The standard MV-algebra](standard-mv-algebra.md)
- [The standard product algebra](standard-product-algebra.md)
- [Many-valued modal formula](../modal-many-valued-logics/modal-formula.md)
- [Safe many-valued Kripke model](../modal-many-valued-logics/safe-kripke-model.md)
- [Global consequence in many-valued Kripke models](../modal-many-valued-logics/global-consequence.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Global non-consequence over finite models is recursively enumerable when propositional consequence is decidable](finite-model-nonconsequence-re.md)
- [Global modal many-valued consequence is undecidable](../modal-many-valued-logics/global-consequence-undecidable.md)
- [The standard MV-algebra and the standard product algebra are weakly saturated and not contractive](standard-algebras-weakly-saturated.md)
- [Post's theorem for multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable-iff-tm2-recognizable-and-t.md)

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §4, the paragraph after Lemma 4.3 and Corollary 4.4 (pp. 1593–1594), with $K\mathrm{Ł}$, $K\Pi$ and $\omega\mathbb{C}$ defined after Definition 2.3 (p. 1583) and axiomatizability on p. 1581. Its numbering agrees with the [author's preprint (version 2)](https://arxiv.org/abs/2101.08767v2).
