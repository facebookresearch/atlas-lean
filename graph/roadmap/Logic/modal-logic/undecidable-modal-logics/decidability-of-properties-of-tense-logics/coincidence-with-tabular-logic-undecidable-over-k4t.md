# Coincidence with a fixed tabular transitive tense logic is undecidable in NExt K4ₜ

Let $L$ be a tabular tense logic. The page assumes that $L$ is transitive, that is, that it contains $\mathsf{K4}_t$. Then the set $\{\varphi \in \mathcal{L}_t : \mathsf{K4}_t \oplus \varphi = L\}$ is undecidable.

Write $\mathcal{L}_t$ for the set of formulas of the tense language of [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md), with the future and past boxes $\Box$ and $\blacksquare$ and their duals $\Diamond$ and $\blacklozenge$; tense logics are as on that page. For a tense logic $L$ and a set $\Sigma \subseteq \mathcal{L}_t$, $L \oplus \Sigma$ is the least tense logic containing $L \cup \Sigma$, and $L \oplus \varphi$ is $L \oplus \{\varphi\}$. $\mathsf{K}_t$ is the least tense logic, and $\mathsf{K4}_t = \mathsf{K}_t \oplus (\Diamond\Diamond p \to \Diamond p)$ for a propositional variable $p$. A tense logic is *tabular* if it is the set of formulas valid in some finite Kripke frame, the property that the source defines in Section 2.1 and that [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md) recalls, with Kripke frames and validity in them as on [Kripke model](../../kripke-semantics/kripke-model.md). The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable; a set of formulas is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

The source lists, in Corollary 3.13, sets that it proves undecidable; its item 8 is $\{\varphi \in \mathscr{L}_t : \mathsf{K4}_t \oplus \varphi = L\}$ for an arbitrary fixed tabular logic $L$ (p. 199).

The page adds the hypothesis that $L$ is transitive, which the source defines as extending $\mathsf{K4}_t$, that is, $L \supseteq \mathsf{K4}_t$ (p. 192).

The source's proof of item 8 runs as follows (p. 199). For a tabular tense logic $L$, [13, Theorem 3.9] gives a formula $\alpha$ with $L = \mathsf{K4}_t \oplus \alpha$ (the source adds that a general result of Birkhoff [2] in universal algebra also gives this, see also [1, Theorem 5.27]), and each extension of $L$ is tabular again. As $\mathsf{Log}(\mathbb{F})$ is not tabular, $\mathbb{F} \not\models \alpha$, and Theorem 3.5 then makes the set of item 8 undecidable.

The source titles Section 3 "Undecidable properties in $\mathsf{NExtK4}_t$" (p. 193), and it treats a property $P$ of the lattice $\mathsf{NExt}(L_0)$ as the set of logics of that lattice having $P$ (p. 192).

On p. 191 the source defines a tense logic as a normal bimodal logic containing the axioms $p \to \Box_0\Diamond_1 p$ and $p \to \Box_1\Diamond_0 p$. For tense logics it writes $\mathscr{L}_t$ for the language, $\Box$ for $\Box_0$, $\blacksquare$ for $\Box_1$ and $\mathsf{K}_t$ for the least tense logic; for a tense logic $L$ it writes $\mathsf{NExt}L$ for the lattice of its normal extensions; and for a set of formulas $\Sigma$ it writes $L \oplus \Sigma$ for the least tense logic containing $L \cup \Sigma$, and $L \oplus \varphi$ for $L \oplus \{\varphi\}$. On p. 192 it sets $\mathsf{K4}_t := \mathsf{K}_t \oplus \Diamond\Diamond p \to \Diamond p$ and notes that this is the tense logic of transitive frames.

In its item (iii) on tense logics $L$, the source calls $L$ tabular when $L = \mathsf{Log}(\mathfrak{F})$ for some finite frame $\mathfrak{F}$ (p. 192).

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
