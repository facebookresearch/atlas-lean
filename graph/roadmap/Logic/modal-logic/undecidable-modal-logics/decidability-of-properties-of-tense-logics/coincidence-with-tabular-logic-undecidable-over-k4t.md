# Coincidence with a fixed tabular transitive tense logic is undecidable in NExt K4ₜ

Let $L$ be a tabular tense logic. The page assumes that $L$ is transitive, that is, that it contains $\mathsf{K4}_t$. Then the set $\{\varphi \in \mathcal{L}_t : \mathsf{K4}_t \oplus \varphi = L\}$ is undecidable.

Write $\mathcal{L}_t$ for the set of formulas of the tense language of [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md), with the future and past boxes $\Box$ and $\blacksquare$ and their duals $\Diamond$ and $\blacklozenge$; tense logics are as on that page. For a tense logic $L$ and a set $\Sigma \subseteq \mathcal{L}_t$, $L \oplus \Sigma$ is the least tense logic containing $L \cup \Sigma$, and $L \oplus \varphi$ is $L \oplus \{\varphi\}$. $\mathsf{K}_t$ is the least tense logic, and $\mathsf{K4}_t = \mathsf{K}_t \oplus (\Diamond\Diamond p \to \Diamond p)$ for a propositional variable $p$. A tense logic is *tabular* if it is the set of formulas valid in some finite Kripke frame, the property that the source defines in Section 2.1 and that [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md) recalls, with Kripke frames and validity in them as on [Kripke model](../../kripke-semantics/kripke-model.md). The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable; a set of formulas is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

The source states: "Corollary 3.13. The following sets are undecidable:" "8. $\{\varphi \in \mathscr{L}_t : \mathsf{K4}_t \oplus \varphi = L\}$, where $L$ is an arbitrarily fixed tabular logic," (p. 199).

The page adds the hypothesis that $L$ is transitive, a notion the source defines: "A tense logic $L$ is transitive if $L$ extends $\mathsf{K4}_t$, i.e., $L \supseteq \mathsf{K4}_t$." (p. 192).

The source's proof states: "For (8), take any tabular tense logic $L$. It follows from [13, Theorem 3.9] that there exists a formula $\alpha$ such that $L = \mathsf{K4}_t \oplus \alpha$ (this also follows from a general fact in universal algebra proved by Birkhoff [2]; see also [1, Theorem 5.27]), and every extension of $L$ is again tabular. Since $\mathsf{Log}(\mathbb{F})$ is non-tabular, we have $\mathbb{F} \not\models \alpha$. By Theorem 3.5, (8) is undecidable." (p. 199).

The source titles Section 3 "Undecidable properties in $\mathsf{NExtK4}_t$" (p. 193) and states: "We identify a property $P$ in the lattice $\mathsf{NExt}(L_0)$ with the set of logics in $\mathsf{NExt}(L_0)$ that satisfy $P$" (p. 192).

The source states: "A tense logic is a normal bimodal logic containing the axioms $p \to \Box_0\Diamond_1 p$ and $p \to \Box_1\Diamond_0 p$. For tense logics, we write $\mathscr{L}_t$ for the formal language, $\Box$ for $\Box_0$ and $\blacksquare$ for $\Box_1$. Let $\mathsf{K}_t$ denote the minimal tense logic. For each tense logic $L$, let $\mathsf{NExt}L$ denote the lattice of all normal extensions of $L$. For every tense logic $L$ and set of formulas $\Sigma$, let $L \oplus \Sigma$ denote the smallest tense logic containing $L \cup \Sigma$. We write $L \oplus \varphi$ for $L \oplus \{\varphi\}$." (p. 191), and: "Then $\mathsf{K4}_t := \mathsf{K}_t \oplus \Diamond\Diamond p \to \Diamond p$ is the tense logic of transitive frames." (p. 192).

The source states, of a tense logic $L$: "(iii) $L$ is tabular, if $L = \mathsf{Log}(\mathfrak{F})$ for some finite frame $\mathfrak{F}$;" (p. 192).

## Depends on

- [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)

## Proof depends on

- [A sufficient condition for a property to be undecidable in NExt K4ₜ](criterion-for-undecidable-properties-over-k4t.md)
- [Reachability from a fixed configuration of a fixed Minsky program is undecidable](../../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/fixed-minsky-configuration-reachability-is-undecidable.md)
- [The general frame of the configurations a Minsky program reaches](general-frame-of-minsky-reachability.md)
- [General frames for tense logic](general-frames-for-tense-logic.md)

## Sources

- Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in M. Bílková, M. Gattinger, I. van der Giessen, M. Girlando and Y. Wang (eds.), *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, [doi:10.4204/EPTCS.447.11](https://doi.org/10.4204/EPTCS.447.11); read as [arXiv:2606.31863v1](https://arxiv.org/abs/2606.31863v1), the copy the DOI resolves to, which carries the EPTCS page numbers used here: Section 2.1, pp. 191–192 (tense logics, $\oplus$, $\mathsf{K}_t$, $\mathsf{K4}_t$, transitive tense logics and tabularity), Section 2.2, p. 192 (properties in a lattice), Section 3, p. 193 (its title), and Corollary 3.13, item 8, with its proof, p. 199.
