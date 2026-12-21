# Hilbert derivability and validity in SCI

A Hilbert proof is a finite list of formulas; validity quantifies over interpretations. Soundness and completeness say that these two tests select the same formulas. Neither means that two pieces of syntax are identical.

**Theorem (Golińska-Pilarek and Welle, §2, Theorem 2).** For every formula $F$ in their Hilbert calculus for SCI, $\vdash_{\mathrm{SCI}}F$ if and only if $\models_{\mathrm{SCI}}F$. Their presentation takes classical propositional axioms (with SCI formulas allowed as instances), the identity schemes below, and modus ponens as its sole inference rule. Write $I(A,B)$ for the **formula** $A\equiv B$.

1. $I(A,A)$.
2. $I(A,B)\to I(\neg A,\neg B)$.
3. $I(A,B)\to(A\to B)$.
4. $(I(A,B)\land I(E,F))\to I(A\mathbin{\#}E,B\mathbin{\#}F)$ for $\#\in\{\land,\lor,\to,\leftrightarrow,\equiv\}$.

The 2019 calculus allows primitive $\land,\lor,\leftrightarrow$ as well as $\neg,\to,\equiv$. For the smaller language in this route, [the 2021 presentation, §2](https://arxiv.org/abs/2104.14697) gives three classical schemes and schemes (4)–(8) for identity, with the two binary congruences curried.

**A Hilbert derivation, with classical steps grouped.** Work under the temporary assumption $I(p,q)$. In the following steps, using an implication means modus ponens; conjunction introduction and discharge abbreviate ordinary classical Hilbert derivations.

1. Reflexivity gives $I(p,p)$. Congruence for $\#$ equal to $\equiv$, using $I(p,q)$ and $I(p,p)$, gives $I(I(p,p),I(q,p))$.
2. Scheme 3 applied to that last identity gives $I(p,p)\to I(q,p)$. Use the reflexive line to obtain $I(q,p)$. This is symmetry derived, not assumed.
3. Apply scheme 3 to $I(p,q)$ and to $I(q,p)$ to get $p\to q$ and $q\to p$. Conjoin them and discharge the assumption: $\vdash (p\equiv q)\to(p\leftrightarrow q)$.

Soundness takes a derivation to validity: each axiom instance designates and modus ponens preserves designation. Completeness is the converse existence theorem about a finite derivation, not a truth-table algorithm for computing denotations. Uniformly instantiating an axiom is not the [replacement of co-denoting subformulas](sci-replacement.md), and neither operation asserts that two formula trees are literally equal.

## Expansion

**Derived comparison of the signatures.** To apply the 2019 semantic theorem on the common language, forget the extra functions in one direction; in the other, expand any smaller model by choosing a designated and a non-designated representative and using them as the outputs of the extra classical truth tables. This preserves the denotations of primitive-fragment formulas. Our written abbreviations always mean their expansions, never a tacit identification with primitive connectives in an identity context.

## Depends on

- [SCI formulas and denotations](sci-denotations.md)
- [Propositional calculi with modus ponens and substitution](../intuitionistic-many-valued-and-substructural-logics/recognizing-problems-for-propositional-calculi/propositional-calculi-with-modus-ponens-and.md)

## Proof depends on

- [SCI formulas and denotations](sci-denotations.md)
- [Propositional calculi with modus ponens and substitution](../intuitionistic-many-valued-and-substructural-logics/recognizing-problems-for-propositional-calculi/propositional-calculi-with-modus-ponens-and.md)

## Sources

- Golińska-Pilarek and Welle, [*Deduction in Non-Fregean Propositional Logic SCI*](https://www.mdpi.com/2075-1680/8/4/115), §2, schemes $(\equiv1)$–$(\equiv4)$ and Theorem 2, citing Bloom and Suszko. The three-step derivation is an application of those schemes.
- Golińska-Pilarek, Huuskonen and Zawidzki, [CADE-28 (2021)](https://doi.org/10.1007/978-3-030-79876-5_3), §2, schemes (1)–(8) and the note on primitive versus defined connectives.
