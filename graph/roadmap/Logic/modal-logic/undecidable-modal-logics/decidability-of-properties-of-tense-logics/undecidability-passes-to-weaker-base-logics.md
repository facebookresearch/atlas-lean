# Undecidability of a property passes from a finitely axiomatized extension to its base

Let $L$ be a tense logic, let $\varphi_1, \dots, \varphi_r$ be tense formulas, let $L' = L \oplus \{\varphi_1, \dots, \varphi_r\}$, and let $P$ be a class of tense logics. If the set $\{\psi \in \mathcal{L}_t : L' \oplus \psi \in P\}$ is undecidable, then the set $\{\psi \in \mathcal{L}_t : L \oplus \psi \in P\}$ is undecidable.

Here tense logics and the tense language are as on [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md), and $\mathcal{L}_t$ is its set of formulas. For a tense logic $L$ and a set $\Sigma \subseteq \mathcal{L}_t$, $L \oplus \Sigma$ is the least tense logic containing $L \cup \Sigma$, and $L \oplus \varphi$ is $L \oplus \{\varphi\}$. The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable; a set of formulas is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

The source's Proposition 2.2 says that, for $L \in \mathsf{NExtK}_n$ and a finitely axiomatized extension $L'$ of $L$, a property that is undecidable in $\mathsf{NExt}L'$ is undecidable in $\mathsf{NExt}L$ too (p. 192). Its proof, on the same page, may take $L' = L \oplus \varphi$ for one formula $\varphi$ and argues by contraposition: if a property $P$ is decidable in $\mathsf{NExt}L$, then whether $L' \oplus \psi$ has $P$, for a given formula $\psi$, is settled by asking whether $L \oplus \varphi \wedge \psi$ has $P$, the two logics being equal.

On p. 192 the source treats a property $P$ of the lattice $\mathsf{NExt}(L_0)$ as the set of logics of that lattice having it, $P = \{L \in \mathsf{NExt}(L_0) : L \text{ satisfies } P\}$, and its Definition 2.1 calls $P$ decidable in $\mathsf{NExt}(L_0)$, for a tense logic $L_0$, exactly when $\{\varphi : L_0 \oplus \varphi \in P\}$ is decidable.

On p. 191 the source defines a tense logic as a normal bimodal logic containing the axioms $p \to \Box_0\Diamond_1 p$ and $p \to \Box_1\Diamond_0 p$. For tense logics it writes $\mathscr{L}_t$ for the language, $\Box$ for $\Box_0$, $\blacksquare$ for $\Box_1$ and $\mathsf{K}_t$ for the least tense logic; for a tense logic $L$ it writes $\mathsf{NExt}L$ for the lattice of its normal extensions; and for a set of formulas $\Sigma$ it writes $L \oplus \Sigma$ for the least tense logic containing $L \cup \Sigma$, and $L \oplus \varphi$ for $L \oplus \{\varphi\}$. On p. 192 it sets $\mathsf{K4}_t := \mathsf{K}_t \oplus \Diamond\Diamond p \to \Diamond p$ and notes that this is the tense logic of transitive frames.

## Depends on

- [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in M. Bílková, M. Gattinger, I. van der Giessen, M. Girlando and Y. Wang (eds.), *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, [doi:10.4204/EPTCS.447.11](https://doi.org/10.4204/EPTCS.447.11); read as [arXiv:2606.31863v1](https://arxiv.org/abs/2606.31863v1), the copy the DOI resolves to, which carries the EPTCS page numbers used here: Section 2.1, p. 191 (tense logics and $\oplus$), and Section 2.2, Definition 2.1 and Proposition 2.2 with its proof, p. 192.
