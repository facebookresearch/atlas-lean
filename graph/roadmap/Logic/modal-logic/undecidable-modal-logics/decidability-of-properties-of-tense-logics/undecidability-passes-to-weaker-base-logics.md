# Undecidability of a property passes from a finitely axiomatized extension to its base

Let $L$ be a tense logic, let $\varphi_1, \dots, \varphi_r$ be tense formulas, let $L' = L \oplus \{\varphi_1, \dots, \varphi_r\}$, and let $P$ be a class of tense logics. If the set $\{\psi \in \mathcal{L}_t : L' \oplus \psi \in P\}$ is undecidable, then the set $\{\psi \in \mathcal{L}_t : L \oplus \psi \in P\}$ is undecidable.

Here tense logics and the tense language are as on [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md), and $\mathcal{L}_t$ is its set of formulas. For a tense logic $L$ and a set $\Sigma \subseteq \mathcal{L}_t$, $L \oplus \Sigma$ is the least tense logic containing $L \cup \Sigma$, and $L \oplus \varphi$ is $L \oplus \{\varphi\}$. The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable; a set of formulas is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

The source states: "Proposition 2.2. Let $L \in \mathsf{NExtK}_n$ and $L'$ be an extension of $L$ with finitely many axioms. If a property $P$ is undecidable in $\mathsf{NExt}L'$, then it is undecidable in $\mathsf{NExt}L$." (p. 192), and proves it: "We may assume $L' = L \oplus \varphi$ for a formula $\varphi$. We prove the contrapositive. Let $P$ be a decidable property in $\mathsf{NExt}L$. Then, given a formula $\psi$, we can determine whether $L' \oplus \psi$ has $P$ by asking whether $L \oplus \varphi \wedge \psi$ has $P$ since the two logics are the same." (p. 192).

The source states: "We identify a property $P$ in the lattice $\mathsf{NExt}(L_0)$ with the set of logics in $\mathsf{NExt}(L_0)$ that satisfy $P$, that is, $P = \{L \in \mathsf{NExt}(L_0) : L \text{ satisfies } P\}$." and "Definition 2.1. Let $L_0$ be a tense logic. A property $P$ is decidable in $\mathsf{NExt}(L_0)$ iff the set $\{\varphi : L_0 \oplus \varphi \in P\}$ is decidable." (p. 192).

The source states: "A tense logic is a normal bimodal logic containing the axioms $p \to \Box_0\Diamond_1 p$ and $p \to \Box_1\Diamond_0 p$. For tense logics, we write $\mathscr{L}_t$ for the formal language, $\Box$ for $\Box_0$ and $\blacksquare$ for $\Box_1$. Let $\mathsf{K}_t$ denote the minimal tense logic. For each tense logic $L$, let $\mathsf{NExt}L$ denote the lattice of all normal extensions of $L$. For every tense logic $L$ and set of formulas $\Sigma$, let $L \oplus \Sigma$ denote the smallest tense logic containing $L \cup \Sigma$. We write $L \oplus \varphi$ for $L \oplus \{\varphi\}$." (p. 191), and: "Then $\mathsf{K4}_t := \mathsf{K}_t \oplus \Diamond\Diamond p \to \Diamond p$ is the tense logic of transitive frames." (p. 192).

## Depends on

- [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in M. Bílková, M. Gattinger, I. van der Giessen, M. Girlando and Y. Wang (eds.), *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, [doi:10.4204/EPTCS.447.11](https://doi.org/10.4204/EPTCS.447.11); read as [arXiv:2606.31863v1](https://arxiv.org/abs/2606.31863v1), the copy the DOI resolves to, which carries the EPTCS page numbers used here: Section 2.1, p. 191 (tense logics and $\oplus$), and Section 2.2, Definition 2.1 and Proposition 2.2 with its proof, p. 192.
