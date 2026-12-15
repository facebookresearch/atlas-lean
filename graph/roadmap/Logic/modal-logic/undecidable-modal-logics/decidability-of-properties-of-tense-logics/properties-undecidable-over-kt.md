# Undecidable properties of logics in NExt Kₜ

Each of the following sets of tense formulas is undecidable:

1. $\{\varphi \in \mathcal{L}_t : \mathsf{K}_t \oplus \varphi \text{ is Kripke complete}\}$;
2. $\{\varphi \in \mathcal{L}_t : \mathsf{K}_t \oplus \varphi \text{ is canonical}\}$;
3. $\{\varphi \in \mathcal{L}_t : \mathsf{K}_t \oplus \varphi \text{ is first-order definable}\}$;
4. $\{\varphi \in \mathcal{L}_t : \mathsf{K}_t \oplus \varphi \text{ has the finite model property}\}$;
5. $\{\varphi \in \mathcal{L}_t : \mathsf{K}_t \oplus \varphi \text{ is locally tabular}\}$;
6. $\{\varphi \in \mathcal{L}_t : \mathsf{K}_t \oplus \varphi \text{ is tabular}\}$;
7. $\{\varphi \in \mathcal{L}_t : \mathsf{K}_t \oplus \varphi \text{ is decidable}\}$;
8. $\{\varphi \in \mathcal{L}_t : \mathsf{K}_t \oplus \varphi = L\}$, for each tabular tense logic $L$;
9. $\{\varphi \in \mathcal{L}_t : \mathsf{K}_t \oplus \varphi \text{ is consistent}\}$.

The page assumes, in item 8, that $L$ is transitive, that is, that it contains $\mathsf{K4}_t$. Write $\mathcal{L}_t$ for the set of formulas of the tense language of [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md), with the future and past boxes $\Box$ and $\blacksquare$ and their duals $\Diamond$ and $\blacklozenge$; tense logics are as on that page. For a tense logic $L$ and a set $\Sigma \subseteq \mathcal{L}_t$, $L \oplus \Sigma$ is the least tense logic containing $L \cup \Sigma$, and $L \oplus \varphi$ is $L \oplus \{\varphi\}$. $\mathsf{K}_t$ is the least tense logic, and $\mathsf{K4}_t = \mathsf{K}_t \oplus (\Diamond\Diamond p \to \Diamond p)$ for a propositional variable $p$. The properties of a tense logic in items 1 to 7 are those that the source defines in Section 2.1 and that [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md) recalls, with Kripke frames and validity in them as on [Kripke model](../../kripke-semantics/kripke-model.md), and first-order definability read in the [first-order language of Kripke frames](../../standard-translation-of-modal-logic/frame-language.md), a Kripke frame being [a first-order structure](../../standard-translation-of-modal-logic/frame-structure.md). A tense logic is consistent if it does not contain $\bot$. The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable; a set of formulas is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

The source states: "Remark 3.14. Since $\mathsf{K4}_t = \mathsf{K}_t \oplus \Diamond\Diamond p \to \Diamond p$, it follows from Proposition 2.2 that the properties mentioned in Corollary 3.13 are also undecidable in the lattice $\mathsf{NExtK}_t$." (p. 199).

The page adds, in item 8, the hypothesis that $L$ is transitive, a notion the source defines: "A tense logic $L$ is transitive if $L$ extends $\mathsf{K4}_t$, i.e., $L \supseteq \mathsf{K4}_t$." (p. 192). The source's proof of Corollary 3.13 states: "For (8), take any tabular tense logic $L$. It follows from [13, Theorem 3.9] that there exists a formula $\alpha$ such that $L = \mathsf{K4}_t \oplus \alpha$" (p. 199).

The source states: "A tense logic is a normal bimodal logic containing the axioms $p \to \Box_0\Diamond_1 p$ and $p \to \Box_1\Diamond_0 p$. For tense logics, we write $\mathscr{L}_t$ for the formal language, $\Box$ for $\Box_0$ and $\blacksquare$ for $\Box_1$. Let $\mathsf{K}_t$ denote the minimal tense logic. For each tense logic $L$, let $\mathsf{NExt}L$ denote the lattice of all normal extensions of $L$. For every tense logic $L$ and set of formulas $\Sigma$, let $L \oplus \Sigma$ denote the smallest tense logic containing $L \cup \Sigma$. We write $L \oplus \varphi$ for $L \oplus \{\varphi\}$." (p. 191), and: "Then $\mathsf{K4}_t := \mathsf{K}_t \oplus \Diamond\Diamond p \to \Diamond p$ is the tense logic of transitive frames." (p. 192).

The source states: "Let us recall some properties of tense logics. Let $L$ be a tense logic. Then (i) $L$ is Kripke complete, if $L = \mathsf{Log}(\mathsf{Fr}(L))$; (ii) $L$ has the finite model property (FMP), if $L = \mathsf{Log}(\mathsf{Fin}(L))$; (iii) $L$ is tabular, if $L = \mathsf{Log}(\mathfrak{F})$ for some finite frame $\mathfrak{F}$; (iv) $L$ is canonical, if $L = \mathsf{Log}(\mathfrak{F}^L)$, where $\mathfrak{F}^L$ is the canonical frame for $L$; (v) $L$ is first-order definable, if $L = \mathsf{Log}(\mathcal{K})$, where $\mathcal{K}$ is a class of Kripke frames defined by a set of first-order sentences. Moreover, we say that $L$ is locally tabular if for each $n \in \omega$, $L$ contains only finitely many non-$L$-equivalent formulas built up from the propositional variables $p_0, \cdots, p_{n-1}$. Finally, we say that $L$ is decidable if there is an algorithm that, given a formula $\varphi$, decides whether $\varphi \in L$." (p. 192).

## Depends on

- [Normal extensions of transitive tense logic](../normal-extensions-of-transitive-tense-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)
- [First-order language of Kripke frames](../../standard-translation-of-modal-logic/frame-language.md)
- [A frame as a first-order structure](../../standard-translation-of-modal-logic/frame-structure.md)

## Proof depends on

- [Undecidability of a property passes from a finitely axiomatized extension to its base](undecidability-passes-to-weaker-base-logics.md)
- [Kripke completeness, canonicity, first-order definability, the finite model property, local tabularity, tabularity and decidability are undecidable in NExt K4ₜ](completeness-fmp-and-decidability-undecidable-over-k4t.md)
- [Coincidence with a fixed tabular transitive tense logic is undecidable in NExt K4ₜ](coincidence-with-tabular-logic-undecidable-over-k4t.md)
- [Consistency is undecidable in NExt K4ₜ](consistency-undecidable-over-k4t.md)

## Sources

- Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in M. Bílková, M. Gattinger, I. van der Giessen, M. Girlando and Y. Wang (eds.), *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, [doi:10.4204/EPTCS.447.11](https://doi.org/10.4204/EPTCS.447.11); read as [arXiv:2606.31863v1](https://arxiv.org/abs/2606.31863v1), the copy the DOI resolves to, which carries the EPTCS page numbers used here: Section 2.1, pp. 191–192 (tense logics, $\oplus$, $\mathsf{K}_t$, $\mathsf{K4}_t$, transitive tense logics and the properties), and Section 3, Corollary 3.13, item 8, and Remark 3.14, p. 199.
