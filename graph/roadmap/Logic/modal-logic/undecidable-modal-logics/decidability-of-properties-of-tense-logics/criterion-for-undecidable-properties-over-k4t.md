# A sufficient condition for a property to be undecidable in NExt K4ₜ

Let $M$ be a deterministic two-register Minsky program and $\langle s, n, m\rangle \in \mathbb{N}^3$ a configuration such that the set of configurations that $M$ reaches from $\langle s, n, m\rangle$ is undecidable, and let $\mathbb{F}$ be the [general frame of $M$ and $\langle s, n, m\rangle$](general-frame-of-minsky-reachability.md). Let $\mathsf{KC}$ and $\mathsf{DEC}$ be the sets of the Kripke complete logics and of the decidable logics in $\mathrm{NExt}\,\mathsf{K4}_t$. Let $P \subseteq \mathrm{NExt}\,\mathsf{K4}_t$ and let $\alpha \in \mathcal{L}_t$ be a formula such that $\mathbb{F} \not\models \alpha$, $\mathsf{K4}_t \oplus \alpha \in P$ and $P \subseteq \mathsf{KC} \cup \mathsf{DEC}$. Then the set $\{\varphi \in \mathcal{L}_t : \mathsf{K4}_t \oplus \varphi \in P\}$ is undecidable.

Write $\mathcal{L}_t$ for the set of formulas of the tense language of [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md), with the future and past boxes $\Box$ and $\blacksquare$ and their duals $\Diamond$ and $\blacklozenge$; tense logics are as on that page. For a tense logic $L$ and a set $\Sigma \subseteq \mathcal{L}_t$, $L \oplus \Sigma$ is the least tense logic containing $L \cup \Sigma$, and $L \oplus \varphi$ is $L \oplus \{\varphi\}$. $\mathsf{K}_t$ is the least tense logic, and $\mathsf{K4}_t = \mathsf{K}_t \oplus (\Diamond\Diamond p \to \Diamond p)$ for a propositional variable $p$. $\mathrm{NExt}\,L$ is the set of tense logics that contain $L$. Kripke completeness and decidability of a tense logic are the properties that the source defines in Section 2.1 and that [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md) recalls, with Kripke frames as on [Kripke model](../../kripke-semantics/kripke-model.md). Minsky programs, configurations and reachability are as on [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/computability/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md), and $\mathbb{F} \not\models \alpha$ means that $\alpha$ is not valid in $\mathbb{F}$, as on [General frames for tense logic](general-frames-for-tense-logic.md). The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable; a set of formulas, a logic included, is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), a set of configurations is decidable when it is so as a predicate on $\mathbb{N}^3$, and a set is *undecidable* when it is not decidable.

## Remarks

The source states: "Let $\mathsf{KC} = \{L \in \mathsf{NExtK4}_t : L \text{ is Kripke complete}\}$ and $\mathsf{DEC} = \{L \in \mathsf{NExtK4}_t : L \text{ is decidable}\}$. Theorem 3.5. Let $P$ be a property and $\alpha \in \mathscr{L}_t$ be a formula such that $\mathbb{F} \not\models \alpha$ and $\mathsf{K4}_t \oplus \alpha \in P$ and $P \subseteq \mathsf{KC} \cup \mathsf{DEC}$. Then $P$ is undecidable, i.e., the set $\{\varphi \in \mathscr{L}_t : \mathsf{K4}_t \oplus \varphi \in P\}$ is undecidable." (p. 195).

The source states: "Let $\mathsf{M}$ be a Minsky machine and $\langle s, n, m\rangle$ be a configuration of $\mathsf{M}$ such that the set $\{\langle t, k, l\rangle : \mathsf{M} : \langle s, n, m\rangle \rightsquigarrow \langle t, k, l\rangle\}$ is undecidable, given by Theorem 2.4." (p. 193).

The source's proof ends: "Thus, we obtain a reduction from the set $\{\langle t, k, l\rangle : \langle s, n, m\rangle \rightsquigarrow \langle t, k, l\rangle\}$, which is undecidable, to the set $\{\varphi \in \mathscr{L}_t : \mathsf{K4}_t \oplus \varphi \in P\}$, which is therefore also undecidable." (p. 199).

The source states: "A tense logic is a normal bimodal logic containing the axioms $p \to \Box_0\Diamond_1 p$ and $p \to \Box_1\Diamond_0 p$. For tense logics, we write $\mathscr{L}_t$ for the formal language, $\Box$ for $\Box_0$ and $\blacksquare$ for $\Box_1$. Let $\mathsf{K}_t$ denote the minimal tense logic. For each tense logic $L$, let $\mathsf{NExt}L$ denote the lattice of all normal extensions of $L$. For every tense logic $L$ and set of formulas $\Sigma$, let $L \oplus \Sigma$ denote the smallest tense logic containing $L \cup \Sigma$. We write $L \oplus \varphi$ for $L \oplus \{\varphi\}$." (p. 191), and: "Then $\mathsf{K4}_t := \mathsf{K}_t \oplus \Diamond\Diamond p \to \Diamond p$ is the tense logic of transitive frames." (p. 192).

The source states: "Let $L$ be a tense logic. Then (i) $L$ is Kripke complete, if $L = \mathsf{Log}(\mathsf{Fr}(L))$;" and: "Finally, we say that $L$ is decidable if there is an algorithm that, given a formula $\varphi$, decides whether $\varphi \in L$." (p. 192).

## Depends on

- [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md)
- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/computability/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [General frames for tense logic](general-frames-for-tense-logic.md)
- [The general frame of the configurations a Minsky program reaches](general-frame-of-minsky-reachability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Valid axiom4 iff](../valid-axiom4-iff.md)

## Sources

- Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in M. Bílková, M. Gattinger, I. van der Giessen, M. Girlando and Y. Wang (eds.), *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, [doi:10.4204/EPTCS.447.11](https://doi.org/10.4204/EPTCS.447.11); read as [arXiv:2606.31863v1](https://arxiv.org/abs/2606.31863v1), the copy the DOI resolves to, which carries the EPTCS page numbers used here: Section 2.1, pp. 191–192 (tense logics, $\oplus$, $\mathsf{K}_t$, $\mathsf{K4}_t$, Kripke completeness and decidability), Section 3, p. 193 (the machine and the configuration), and Theorem 3.5, p. 195, with its proof, Lemmas 3.4 and 3.6 to 3.12, pp. 194–199.
