# The modal logic K4.3.D.X

Let $p$ and $q$ be distinct proposition letters of the [propositional modal language](../../kripke-semantics/formula.md), whose formulas are built from proposition letters and $\bot$ with $\to$ and $\Box$, and in which $\top$, $\neg$, $\vee$, $\wedge$ and $\Diamond$ are defined as usual; for a formula $\varphi$, let $\Box^+\varphi = \varphi \wedge \Box\varphi$. Let $\mathbf{K}$ be the minimal propositional normal modal logic, the set of [theorems of K](../../normal-modal-logics/derivable.md) with [no extra axioms](../../normal-modal-logics/k.md). For a set $\Gamma$ of formulas and a formula $\varphi$, let $\Gamma \oplus \varphi$ be the closure of $\Gamma \cup \{\varphi\}$ under modus ponens, necessitation and the substitution of formulas for proposition letters, with $\oplus$ applied from left to right. Then

$$
\mathbf{K4.3.D.X} = \mathbf{K} \oplus (\Box p \to \Box\Box p) \oplus \big(\Box(\Box^+ p \to q) \vee \Box(\Box^+ q \to p)\big) \oplus \Diamond\top \oplus (\Box\Box p \to \Box p).
$$

Here $\Box p \to \Box\Box p$ is an instance of [axiom 4](../../kripke-semantics/axiom-four.md).

## Remarks

The source writes: "Let $\mathbf{K}$ be the minimal propositional normal modal logic and, for a set of formulas $\Gamma$ and a formula $\varphi$, let $\Gamma\oplus\varphi$ be the closure of $\Gamma\cup\{\varphi\}$ under modus ponens, necessitation and propositional substitution. Recall the following definitions of propositional modal logics: [...] $\mathbf{K4.3.D.X} = \mathbf{K} \oplus \Box p \to \Box\Box p \oplus \Box (\Box^+ p \to q) \vee \Box (\Box^+ q \to p) \oplus \Diamond \top \oplus \Box \Box p \to \Box p$." (p. 21). It defines "$\Box^{+} \varphi = \varphi \wedge \Box \varphi$" (p. 17).

## Depends on

- [Modal formulas](../../kripke-semantics/formula.md)
- [Theorems of K with extra axioms](../../normal-modal-logics/derivable.md)
- [Extra axioms of the modal logic K](../../normal-modal-logics/k.md)
- [Axiom 4](../../kripke-semantics/axiom-four.md)

## Sources

- M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of linear Kripke frames in restricted languages", *Journal of Logic and Computation* 31(5):1266–1288, 2021, doi:[10.1093/logcom/exab030](https://doi.org/10.1093/logcom/exab030); read as [arXiv:2105.11811v1](https://arxiv.org/abs/2105.11811v1), whose numbering and page numbers are used: Section 5, p. 21 ($\mathbf{K}$, $\oplus$ and $\mathbf{K4.3.D.X}$), and Section 4, p. 17 ($\Box^+$).
