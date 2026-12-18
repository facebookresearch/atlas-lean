# SCI is conservative over classical propositional logic

Adding sentential identity does not change which formulas of the classical propositional language are theorems.

**Conservativity (Golińska-Pilarek and Welle, §2, Fact 2).** For every classical propositional formula $A$, classical logic proves $A$ if and only if SCI proves $A$. There are no premises and $A$ contains no identity connective. In this route's $\neg,\to$ presentation, expand classical abbreviations first.

**Why both directions hold.** Start with any SCI model and assignment $v$. Give each atom $p$ the Boolean value $t(v(p))$, where $t(x)=1$ exactly when $x\in D$. By induction on an identity-free formula $B$, its Boolean value is $t(v(B))$: the atom case is the assignment; negation reverses the bit; implication returns $0$ exactly for input bits $(1,0)$. Therefore a classical tautology is valid in every SCI model. This induction stops at identity: $t(x)=t(y)$ need not imply $x=y$.

Conversely, if $A$ is not a classical tautology, take a Boolean assignment falsifying it. Use $U=\{0,1\}$, $D=\{1\}$, ordinary Boolean negation and implication, and $e(x,y)=1$ exactly when $x=y$, with output $0$ otherwise. This is an SCI model. Keep the Boolean assignment on atoms: the same induction gives $A$ value $0$. Thus every classical countervaluation is also an SCI counterexample. The equivalence of validities gives the equivalence of provabilities by classical and [SCI soundness and completeness](sci-hilbert.md).

## Expansion

**Derived consequence version.** Fact 2 is about theorems. The same two arguments also work with premises. Write $\Gamma\models A$ when every interpretation satisfying all members of $\Gamma$ satisfies $A$. For any set $\Gamma$ of identity-free formulas and any identity-free $A$,

$$
\Gamma\models_{\mathrm{SCI}} A\quad\Longleftrightarrow\quad\Gamma\models_{\mathrm{CPL}} A.
$$

In the projection argument every designated premise projects to true. In the counterexample argument the two-element model preserves the truth of every premise as well as the falsity of the conclusion. Neither argument needs $\Gamma$ to be finite.

## Depends on

- [SCI formulas and denotations](sci-denotations.md)
- [Hilbert derivability in SCI](sci-hilbert.md)
- [Classical derivability and truth-table validity](../propositional-natural-deduction/derivable-in-cpl-iff.md)

## Proof depends on

- [SCI formulas and denotations](sci-denotations.md)
- [Truth-table evaluation](../propositional-natural-deduction/eval-bool.md)
- [Hilbert soundness and completeness for SCI](sci-hilbert.md)
- [Classical completeness for truth tables](../propositional-natural-deduction/derivable-in-cpl-iff.md)

## Sources

- Golińska-Pilarek and Welle, [*Deduction in Non-Fregean Propositional Logic SCI*](https://www.mdpi.com/2075-1680/8/4/115), §2, Fact 2 (classical formulas) and Theorem 2 (soundness and completeness).
- Golińska-Pilarek, Huuskonen and Zawidzki, [CADE-28 (2021)](https://doi.org/10.1007/978-3-030-79876-5_3), [arXiv:2104.14697v1](https://arxiv.org/abs/2104.14697v1), §2, clauses (1)–(3) and the observation about singleton truth-status classes.
