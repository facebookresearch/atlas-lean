# Sahlqvist's canonicity and completeness theorem

Every Sahlqvist formula is canonical, so any normal modal logic axiomatized by Sahlqvist formulas is strongly complete with respect to the elementary class of frames defined by the universal closures of the local first-order correspondents of its axioms.

**Theorem (Sahlqvist, 1975).** For a Sahlqvist formula $\gamma$ of basic modal logic, let $\chi_\gamma(x)$ be its local first-order correspondent, a formula with one free variable $x$ in the first-order language of frames computed by the Sahlqvist–van Benthem algorithm, such that for every frame $\mathfrak F$ and world $w$, $\gamma$ is valid at $w$ in $\mathfrak F$ (true at $w$ under every valuation) iff $\mathfrak F \models \chi_\gamma(w)$; hence $\gamma$ is valid on $\mathfrak F$ iff $\mathfrak F \models \forall x\, \chi_\gamma(x)$. (For the axiom $\mathrm T$, $\Box p \rightarrow p$, the local correspondent is $R(x, x)$ and frame validity corresponds to $\forall x\, R(x, x)$.) Let $\Gamma$ be a set of Sahlqvist formulas and $\mathbf K \Gamma$ the smallest normal modal logic containing $\Gamma$. Then every formula of $\Gamma$ is valid on the canonical frame of $\mathbf K \Gamma$, and consequently $\mathbf K \Gamma$ is strongly complete with respect to the class of frames satisfying the sentences $\{ \forall x\, \chi_\gamma(x) : \gamma \in \Gamma \}$: every $\mathbf K\Gamma$-consistent set of formulas is satisfied at some world of some frame in this class under some valuation.

## Expansion

Correspondence is established by witness-relativized minimal valuations (the Sahlqvist–van Benthem algorithm). After distributing disjunctions and existential modalities ($\Diamond$) out of the Sahlqvist antecedent via the standard translation, one treats each disjunct of the antecedent separately. In a disjunct one first fixes a first-order witness tuple $\bar y$ for the diamonds that do not lie inside a negative subformula (an antecedent such as $\Diamond p$ has no single least valuation globally, since distinct successors yield incomparable minimal singleton valuations). Relative to a fixed witness tuple $\bar y$, the boxed atoms $\Box^k p$ determine a unique *least* valuation $V_{\bar y}$ of the proposition letters — each letter $p$ is interpreted as the finite union of $R^k$-accessible regions from the corresponding witness worlds — which is explicitly definable in first-order logic over frames. The negative subformulas serve as tests: the tuple $\bar y$ is *admissible* if its worlds are related as the diamonds require and every negative subformula of the disjunct holds at its world under $V_{\bar y}$. No case is lost in this way: if the disjunct is true with the witnesses $\bar y$ under some valuation $V$, then $V$ extends $V_{\bar y}$, and since negative formulas are antitone in the proposition letters, the negative subformulas are true under $V_{\bar y}$ as well. (A diamond inside a negative subformula cannot be given a place in the tuple: in $\Box\Diamond\neg p$ it may need a different witness at each of infinitely many successors.) Because the consequent is positive (monotone in all proposition letters), validity under all valuations holds at $w$ if and only if the consequent holds under $V_{\bar y}$ for every admissible witness tuple $\bar y$, eliminating second-order quantification in favor of the local first-order correspondent $\chi_\gamma(x)$. Canonicity is proved by showing that on the canonical frame validity of a Sahlqvist formula reduces to its first-order correspondent, using descriptive general frames and the intersection lemma for closed sets; strong completeness then follows from the canonical model construction (Lindenbaum's lemma and the truth lemma) for $\mathbf K \Gamma$.

Key unstated prerequisites needed before this node is ready for formalization:

- Minimal valuations and the Sahlqvist–van Benthem correspondence algorithm
- Descriptive general frames and the intersection lemma
- Canonical models for normal modal logics

## Depends on

- [Sahlqvist formulas](is-sahlqvist.md)
- [First-order language of Kripke frames](../standard-translation-of-modal-logic/frame-language.md)
- [Global validity in a Kripke model](../kripke-semantics/valid.md)

## Proof depends on

- [Sahlqvist correspondence](sahlqvist-correspondence.md)
- [Soundness and completeness of K](../soundness-and-completeness-of-normal-modal-logic/derivable-k-iff.md)

## Sources

- H. Sahlqvist, "Completeness and correspondence in the first and second order semantics for modal logic", in *Proceedings of the Third Scandinavian Logic Symposium*, Studies in Logic and the Foundations of Mathematics 82, North-Holland (1975), 110–143, [doi:10.1016/S0049-237X(08)70728-6](https://doi.org/10.1016/S0049-237X%2808%2970728-6) (main theorem).
