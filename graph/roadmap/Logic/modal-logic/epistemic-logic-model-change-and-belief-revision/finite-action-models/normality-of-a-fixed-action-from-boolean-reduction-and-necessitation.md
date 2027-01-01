# Normality of a fixed action from Boolean reduction and necessitation

Let $L$ be [action-friendly](action-friendly-logic.md) and write $\vdash$ for theoremhood in
$\mathrm{EAL}(L)$ without common knowledge. Fix a permitted pointed action model $(A,e)$ and
write $BF$ for $[A,e]F$. For formulas $F,G\in\mathcal L_L$, use the abbreviations
$\neg F=(F\to\bot)$, $F\land G=\neg(F\to\neg G)$ and
$F\leftrightarrow G=(F\to G)\land(G\to F)$.

For $D=B$ and for $D=K_a$ with any fixed agent $a$, the following rules are admissible:

$$
\vdash F\to G\quad\Longrightarrow\quad\vdash DF\to DG,
$$

$$
\vdash F\leftrightarrow G\quad\Longrightarrow\quad\vdash DF\leftrightarrow DG .
$$

The premises are theorems, not derivations from local assumptions. The action model,
including every event precondition, and its designated event stay fixed. The action rules
require only classical propositional reasoning, action necessitation and the reduction
schemes for negation and conjunction.

## Depends on

- [Action-friendly modal logics](action-friendly-logic.md)
- [Action models](action-model.md), for the pointed action and its preconditions
- [Formulas of epistemic action logic](formula.md), for the staged syntax and Boolean abbreviations
- [Theorems of epistemic action logic](derivable.md)

## Proof depends on

- [Reduction axioms for epistemic action logic](reduction-axioms.md), for negation and conjunction
- [Conjunction encoded with implication and falsity](../epistemic-logic/and.md), for the literal expansion of $G\land G$

## Expansion

Separate the implication under the designated event's precondition from the vacuity of the
action modality when that precondition fails.

## Sources

The rules for a fixed modality are derived here.

- For the language and calculus only: A. Baltag and B. Renne, *Dynamic Epistemic Logic*, Stanford Encyclopedia of Philosophy, Fall 2026 edition, [§3.3, language (EAL) and the axiomatic theory EAL](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#LogiEpisActi) (not read; unverified).
