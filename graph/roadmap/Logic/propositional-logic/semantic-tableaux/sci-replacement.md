# Replacing identical propositions in a formula context

An SCI identity lets us replace any chosen occurrences of a subformula without changing the denotation of the whole formula. A material biconditional promises only agreement in truth.

**Replacement theorem (Golińska-Pilarek and Welle, §2, Proposition 1).** Fix an SCI model $M$, an assignment $v$, a formula $F$ containing the subformula $A$, and a formula $B$. Select any occurrences of $A$ in $F$, and let $F'$ replace precisely these occurrences by $B$. If $M,v\models A\equiv B$, then $M,v\models F\equiv F'$.

**One occurrence.** Removing one occurrence leaves a context $C[-]$ with one distinguished hole. In this case the assertion is

$$
 v(A)=v(B)\quad\Longrightarrow\quad v(C[A])=v(C[B]).
$$

Thus $(A\equiv B)\to(C[A]\equiv C[B])$ is valid. In particular $(A\equiv B)\to(A\leftrightarrow B)$ is valid: if the antecedent is designated, its arguments have one denotation, hence one status; both material implications are then designated. If the antecedent is not designated, the implication is designated anyway.

**Proof by induction on the context.** At the hole the conclusion is the hypothesis. If $C=\neg H$, apply the same unary function $n$ to the equal values given by the induction hypothesis for $H$. If $C=H\mathbin{\#}E$, with $\#\in\{\to,\equiv\}$, the left input is equal by induction and the right input is the fixed $v(E)$; the corresponding function $i$ or $e$ therefore gives equal outputs. For $C=E\mathbin{\#}H$, hold the left input fixed instead. This exhausts the grammar, including both argument positions of identity. For the general statement, mark the selected occurrences in the original tree. Distinct occurrences of the same finite subformula cannot contain one another. Replace the marked copies one at a time, keeping all other subtrees fixed at each step. The one-hole result preserves the denotation at every step, so $v(F)=v(F')$. With no marked occurrences there is nothing to change. Expand abbreviated connectives first.

**Where a classical replacement stops.** Within an identity-free context, equal input *statuses* suffice for equal output statuses, by induction using the first two model clauses. At $C[-]=([-]\equiv p)$, however, the output tests equality to $v(p)$, not membership in $D$. Try replacing $p$ by $\neg\neg p$ there before opening the [worked countermodel](sci-three-denotations.md). This use of a hole is different from a uniform substitution, which replaces each occurrence of an atom throughout a formula or axiom scheme.

## Depends on

- [SCI formulas and denotations](sci-denotations.md)

## Proof depends on

- [SCI formulas and denotations](sci-denotations.md)

## Sources

- Golińska-Pilarek and Welle, [*Deduction in Non-Fregean Propositional Logic SCI*](https://www.mdpi.com/2075-1680/8/4/115), §2, Proposition 1 (replacement preserves denotation).
- Golińska-Pilarek, Huuskonen and Zawidzki, [CADE-28 (2021)](https://doi.org/10.1007/978-3-030-79876-5_3), [arXiv:2104.14697v1](https://arxiv.org/abs/2104.14697), §2, identity schemes (4)–(8), semantic clauses (1)–(3) and the replacement discussion after Example 1. The induction spells out the compositional argument.
