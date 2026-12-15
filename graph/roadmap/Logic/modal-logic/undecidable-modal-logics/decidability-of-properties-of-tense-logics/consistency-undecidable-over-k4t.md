# Consistency is undecidable in NExt K4ₜ

The set $\{\varphi \in \mathcal{L}_t : \mathsf{K4}_t \oplus \varphi \text{ is consistent}\}$ is undecidable, where a tense logic is consistent if it does not contain $\bot$.

Write $\mathcal{L}_t$ for the set of formulas of the tense language of [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md), with the future and past boxes $\Box$ and $\blacksquare$ and their duals $\Diamond$ and $\blacklozenge$; tense logics are as on that page. For a tense logic $L$ and a set $\Sigma \subseteq \mathcal{L}_t$, $L \oplus \Sigma$ is the least tense logic containing $L \cup \Sigma$, and $L \oplus \varphi$ is $L \oplus \{\varphi\}$. $\mathsf{K}_t$ is the least tense logic, and $\mathsf{K4}_t = \mathsf{K}_t \oplus (\Diamond\Diamond p \to \Diamond p)$ for a propositional variable $p$. The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable; a set of formulas is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

The source states: "Corollary 3.13. The following sets are undecidable:" "9. $\{\varphi \in \mathscr{L}_t : \mathsf{K4}_t \oplus \varphi \text{ is consistent}\}$." (p. 199), and: "A tense logic $L$ is consistent if $\bot \notin L$, and so the only inconsistent tense logic is $\mathscr{L}_t$." (p. 191).

The source's proof states: "For (9), it suffices to show the complement, namely, the inconsistency is undecidable. This follows from Theorem 3.5 by taking $\alpha = \bot$." (p. 199).

The source states: "A tense logic is a normal bimodal logic containing the axioms $p \to \Box_0\Diamond_1 p$ and $p \to \Box_1\Diamond_0 p$. For tense logics, we write $\mathscr{L}_t$ for the formal language, $\Box$ for $\Box_0$ and $\blacksquare$ for $\Box_1$. Let $\mathsf{K}_t$ denote the minimal tense logic. For each tense logic $L$, let $\mathsf{NExt}L$ denote the lattice of all normal extensions of $L$. For every tense logic $L$ and set of formulas $\Sigma$, let $L \oplus \Sigma$ denote the smallest tense logic containing $L \cup \Sigma$. We write $L \oplus \varphi$ for $L \oplus \{\varphi\}$." (p. 191), and: "Then $\mathsf{K4}_t := \mathsf{K}_t \oplus \Diamond\Diamond p \to \Diamond p$ is the tense logic of transitive frames." (p. 192).

## Depends on

- [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A sufficient condition for a property to be undecidable in NExt K4ₜ](criterion-for-undecidable-properties-over-k4t.md)
- [Reachability from a fixed configuration of a fixed Minsky program is undecidable](../../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/fixed-minsky-configuration-reachability-is-undecidable.md)
- [The general frame of the configurations a Minsky program reaches](general-frame-of-minsky-reachability.md)
- [General frames for tense logic](general-frames-for-tense-logic.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/not.md)

## Sources

- Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in M. Bílková, M. Gattinger, I. van der Giessen, M. Girlando and Y. Wang (eds.), *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, [doi:10.4204/EPTCS.447.11](https://doi.org/10.4204/EPTCS.447.11); read as [arXiv:2606.31863v1](https://arxiv.org/abs/2606.31863v1), the copy the DOI resolves to, which carries the EPTCS page numbers used here: Section 2.1, pp. 191–192 (tense logics, $\oplus$, $\mathsf{K}_t$, $\mathsf{K4}_t$ and consistency), and Section 3, Corollary 3.13, item 9, with its proof, p. 199.
