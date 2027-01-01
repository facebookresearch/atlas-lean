# Arithmetization of syntax and the diagonal lemma

This node covers the coding of a formal language in arithmetic and its use in the incompleteness
theorems for formal systems $F$ containing Robinson arithmetic $\mathsf{Q}$. A set $S$ of natural
numbers is strongly representable in $F$ when some formula $A(x)$ with one free variable satisfies
$F \vdash A(\overline{n})$ for every $n \in S$ and $F \vdash \neg A(\overline{n})$ for every
$n \notin S$, where $\overline{n}$ is the numeral of $n$. An arithmetization (Gödel numbering) is an
effective correspondence between the expressions of the language and natural numbers, written
$\ulcorner E \urcorner$ for the code of $E$. The diagonalization lemma: for every formula $A(x)$ of
the language of $F$ with only one free variable, a sentence $D$ can be constructed mechanically such
that $F \vdash D \leftrightarrow A(\ulcorner D \urcorner)$.

## Expansion

Choose a single effective numbering of terms, formulas, and derivations and define the corresponding substitution operation on codes. Prove in Robinson arithmetic $\mathsf{Q}$ the representability needed for numeral substitution, including the numeralwise uniqueness used in the fixed-point argument, and strong representability of the coded proof relation for a recursively axiomatized system $F$. Decidability of proof checking supplies an external algorithm, not the latter representability proof. Give the diagonalization lemma with its proof for the chosen coding, then instantiate the abstract incompleteness schemas using that coding. Retain $\mathsf{Q}$ wherever it suffices; state any result that requires stronger arithmetic, such as $\Sigma_1$ induction, separately.

## Background

- [Gödel's incompleteness theorems](g-del-s-incompleteness-theorems/README.md): the abstract forms of
  the theorems that this coding instantiates.

## Depends on

- [Robinson's arithmetic Q](../first-order-logic/peano-arithmetic-and-robinson-s-q/qtheory.md)
- [Strong representability of a numerical relation](strong-representability.md)

## Proof depends on

- [Weak representability of a numerical relation](weak-representability.md)
- [Decidability of the coded proof relation](decidable-coded-proof-relation.md)

## Sources

- P. Raatikainen, *Gödel's incompleteness theorems*, Stanford Encyclopedia of Philosophy, substantive
  revision 8 October 2025, §2.1–§2.4. <https://plato.stanford.edu/entries/goedel-incompleteness/>
