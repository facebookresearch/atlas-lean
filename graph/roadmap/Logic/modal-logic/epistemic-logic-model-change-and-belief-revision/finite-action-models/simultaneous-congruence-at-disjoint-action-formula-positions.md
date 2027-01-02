# Simultaneous congruence at disjoint action formula positions

Let $L$ be [action-friendly](action-friendly-logic.md). Write $\vdash$ for theoremhood in
$\mathrm{EAL}(L)$ without common knowledge and $F\leftrightarrow G$ for $(F\to G)\land(G\to F)$.

In the syntax tree of $H\in\mathcal L_L$ with Boolean abbreviations expanded, mark finitely
many positions, numbered $1,\ldots,n$ with $n\ge 0$. A position starts at the root and may
descend into either argument of an implication,
into the argument of individual knowledge or into the scope $U$ of $[A,e]U$. It may not enter
any event precondition. The positions are pairwise disjoint: they are distinct and none is
an ancestor of another.

Let $F_i$ be the subformula at position $i$. For each $i$ choose $G_i\in\mathcal L_L$ with
$\vdash F_i\leftrightarrow G_i$. Form $H'$ by replacing the marked occurrences simultaneously
by their respective $G_i$. Unmarked occurrences of the same text are not selected by this operation.
Each enclosing action keeps its model and designated event. Then

$$
\vdash H\leftrightarrow H' .
$$

The root may itself be selected. With no marks $H'=H$.

## Depends on

- [Action-friendly modal logics](action-friendly-logic.md)
- [Action models](action-model.md), for the event preconditions excluded from replacement
- [Modal formulas](../../kripke-semantics/formula.md), for the basic formula constructors
- [Formulas of epistemic action logic](formula.md), for the individual knowledge and action constructors
- [Theorems of epistemic action logic](derivable.md)

## Proof depends on

- [Normality of a fixed action from Boolean reduction and necessitation](normality-of-a-fixed-action-from-boolean-reduction-and-necessitation.md), for congruence under actions and individual knowledge

## Expansion

Separate congruence in the two arguments of implication from the induction on marked positions.
In particular, allow a child of an unmarked node to contain no selected position.

## Sources

The replacement theorem is derived here.

- For the language and calculus only: A. Baltag and B. Renne, *Dynamic Epistemic Logic*, Stanford Encyclopedia of Philosophy, Fall 2026 edition, [§3.3, language (EAL) and the axiomatic theory EAL](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#LogiEpisActi) (not read; unverified).
