# Kripke completeness, canonicity, first-order definability, the finite model property, local tabularity, tabularity and decidability are undecidable in NExt K4ₜ

Each of the following seven sets of tense formulas is undecidable:

1. $\{\varphi \in \mathcal{L}_t : \mathsf{K4}_t \oplus \varphi \text{ is Kripke complete}\}$;
2. $\{\varphi \in \mathcal{L}_t : \mathsf{K4}_t \oplus \varphi \text{ is canonical}\}$;
3. $\{\varphi \in \mathcal{L}_t : \mathsf{K4}_t \oplus \varphi \text{ is first-order definable}\}$;
4. $\{\varphi \in \mathcal{L}_t : \mathsf{K4}_t \oplus \varphi \text{ has the finite model property}\}$;
5. $\{\varphi \in \mathcal{L}_t : \mathsf{K4}_t \oplus \varphi \text{ is locally tabular}\}$;
6. $\{\varphi \in \mathcal{L}_t : \mathsf{K4}_t \oplus \varphi \text{ is tabular}\}$;
7. $\{\varphi \in \mathcal{L}_t : \mathsf{K4}_t \oplus \varphi \text{ is decidable}\}$.

Write $\mathcal{L}_t$ for the set of formulas of the tense language of [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md), with the future and past boxes $\Box$ and $\blacksquare$ and their duals $\Diamond$ and $\blacklozenge$; tense logics are as on that page. For a tense logic $L$ and a set $\Sigma \subseteq \mathcal{L}_t$, $L \oplus \Sigma$ is the least tense logic containing $L \cup \Sigma$, and $L \oplus \varphi$ is $L \oplus \{\varphi\}$. $\mathsf{K}_t$ is the least tense logic, and $\mathsf{K4}_t = \mathsf{K}_t \oplus (\Diamond\Diamond p \to \Diamond p)$ for a propositional variable $p$. The seven properties of a tense logic are those that the source defines in Section 2.1 and that [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md) recalls, with Kripke frames and validity in them as on [Kripke model](../../kripke-semantics/kripke-model.md), and first-order definability read in the [first-order language of Kripke frames](../../standard-translation-of-modal-logic/frame-language.md), a Kripke frame being [a first-order structure](../../standard-translation-of-modal-logic/frame-structure.md). The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable; a set of formulas is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

Corollary 3.13 of the source collects undecidable sets; items 1 to 7 range over the formulas $\varphi \in \mathscr{L}_t$ and ask, item by item, that $\mathsf{K4}_t \oplus \varphi$ be Kripke complete, be canonical, be first-order definable, have the FMP, be locally tabular, be tabular, or be decidable (p. 199).

The proof (p. 199) runs: all seven properties sit inside $\mathsf{KC} \cup \mathsf{DEC}$; the logic $\mathsf{Log}(\bullet) = \mathsf{K4}_t \oplus \Box\bot \wedge \blacksquare\bot$ is tabular, hence enjoys all seven; and obviously $\mathbb{F} \not\models \Box\bot \wedge \blacksquare\bot$. Theorem 3.5, applied with $\alpha = \Box\bot \wedge \blacksquare\bot$, gives undecidability of each of the seven sets.

On p. 191 the source defines a tense logic as a normal bimodal logic containing the axioms $p \to \Box_0\Diamond_1 p$ and $p \to \Box_1\Diamond_0 p$. For tense logics it writes $\mathscr{L}_t$ for the language, $\Box$ for $\Box_0$, $\blacksquare$ for $\Box_1$ and $\mathsf{K}_t$ for the least tense logic; for a tense logic $L$ it writes $\mathsf{NExt}L$ for the lattice of its normal extensions; and for a set of formulas $\Sigma$ it writes $L \oplus \Sigma$ for the least tense logic containing $L \cup \Sigma$, and $L \oplus \varphi$ for $L \oplus \{\varphi\}$. On p. 192 it sets $\mathsf{K4}_t := \mathsf{K}_t \oplus \Diamond\Diamond p \to \Diamond p$ and notes that this is the tense logic of transitive frames.

The properties themselves are recalled on p. 192. For a tense logic $L$, the source's items are: (i) Kripke completeness, $L = \mathsf{Log}(\mathsf{Fr}(L))$; (ii) the finite model property (FMP), $L = \mathsf{Log}(\mathsf{Fin}(L))$; (iii) tabularity, $L = \mathsf{Log}(\mathfrak{F})$ with $\mathfrak{F}$ a finite frame; (iv) canonicity, $L = \mathsf{Log}(\mathfrak{F}^L)$ with $\mathfrak{F}^L$ the canonical frame of $L$; (v) first-order definability, $L = \mathsf{Log}(\mathcal{K})$ with $\mathcal{K}$ the class of Kripke frames satisfying some set of first-order sentences. Local tabularity asks that, for each $n \in \omega$, the formulas in $p_0, \cdots, p_{n-1}$ split into finitely many classes modulo $L$-equivalence; decidability asks for an algorithm answering, for each formula $\varphi$, whether $\varphi \in L$.

## Depends on

- [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)
- [First-order language of Kripke frames](../../standard-translation-of-modal-logic/frame-language.md)
- [A frame as a first-order structure](../../standard-translation-of-modal-logic/frame-structure.md)

## Proof depends on

- [A sufficient condition for a property to be undecidable in NExt K4ₜ](criterion-for-undecidable-properties-over-k4t.md)
- [Reachability from a fixed configuration of a fixed Minsky program is undecidable](../../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/fixed-minsky-configuration-reachability-is-undecidable.md)
- [The general frame of the configurations a Minsky program reaches](general-frame-of-minsky-reachability.md)
- [General frames for tense logic](general-frames-for-tense-logic.md)

## Sources

- Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in M. Bílková, M. Gattinger, I. van der Giessen, M. Girlando and Y. Wang (eds.), *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, [doi:10.4204/EPTCS.447.11](https://doi.org/10.4204/EPTCS.447.11); read as [arXiv:2606.31863v1](https://arxiv.org/abs/2606.31863v1), the copy the DOI resolves to, which carries the EPTCS page numbers used here: Section 2.1, pp. 191–192 (tense logics, $\oplus$, $\mathsf{K}_t$, $\mathsf{K4}_t$ and the properties), and Section 3, Corollary 3.13, items 1 to 7, with its proof, p. 199.
