# Global standard Łukasiewicz modal consequence is not recursively enumerable

Let $K\mathrm{Ł}$ be the class of safe $[0,1]_{\mathrm{Ł}}$-Kripke models over the standard MV-algebra $[0,1]_{\mathrm{Ł}}$. Then the set

$$
\{\langle \Gamma, \varphi \rangle \in \mathcal{P}_{\omega}(\mathit{Fm}) \times \mathit{Fm} : \Gamma \vdash_{K\mathrm{Ł}} \varphi\}
$$

of pairs of a finite set $\Gamma$ of many-valued modal formulas and a many-valued modal formula $\varphi$ that follows globally from $\Gamma$ in $K\mathrm{Ł}$ is not recursively enumerable.

The page assumes that formulas and finite sets of formulas are coded by natural numbers in a standard computable way.

## Remarks

The source states: "Theorem 4.8. $\vdash_{K\mathrm{Ł}}$ is not axiomatizable." (p. 1597), whose proof opens "Assume $\vdash_{K\mathrm{Ł}}$ is axiomatizable, and so, recursively enumerable." (p. 1597), and, after Corollary 4.10: "We have proven that $\vdash_{K\mathrm{Ł}}$ and $\vdash_{K\Pi}$ are not in $\Sigma_1$ from the Arithmetical Hierarchy." (p. 1598). It defines: "We will say that a logic is *axiomatizable* whenever it can be axiomatized using a recursive set of finitary rules." and states: "Observation. A finitary logic is recursively enumerable if and only if it is axiomatizable." (p. 1581).

## Depends on

- [The standard MV-algebra](standard-mv-algebra.md)
- [Many-valued modal formula](../modal-many-valued-logics/modal-formula.md)
- [Safe many-valued Kripke model](../modal-many-valued-logics/safe-kripke-model.md)
- [Global consequence in many-valued Kripke models](../modal-many-valued-logics/global-consequence.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Post correspondence reduces to global modal nonconsequence](../modal-many-valued-logics/pcp-global-nonentailment.md)
- [The standard MV-algebra and the standard product algebra are weakly saturated and not contractive](standard-algebras-weakly-saturated.md)
- [The complement of PCP is not recognizable](../../../../TheoryOfComputation/undecidable-problems/undecidable-problems-for-context-free-grammars/exists-not-tm2-recognizable-not-pcp.md)
- [Recognizability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §4.1, Theorem 4.8 (p. 1597), and the paragraph after Corollary 4.10 (p. 1598), with Theorem 3.2 (p. 1586) and the classes of §3 (p. 1585). Its numbering agrees with the [author's preprint (version 2)](https://arxiv.org/abs/2101.08767v2).
