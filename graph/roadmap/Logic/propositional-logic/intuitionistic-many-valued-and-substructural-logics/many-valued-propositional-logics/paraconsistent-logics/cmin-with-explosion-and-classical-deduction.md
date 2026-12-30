# Cmin with explosion and classical natural deduction simulate each other

Let $\Gamma$ be any set of formulas of the [Hilbert calculus Cmin](the-hilbert-calculus-cmin.md), possibly empty or infinite, and let $A$ be a formula. Write $E$ for the set of all formulas $B\to(\neg B\to C)$, with $B$ and $C$ arbitrary formulas of this language.

For [natural deduction](../../../propositional-natural-deduction/natural-deduction-for-propositional-logic/derivation.md), take as atoms the same $p_n$ for $n\in\mathbb N$ and one further atom $\bot$. The translation $\tau$ fixes each $p_n$, commutes with $\wedge$, $\vee$ and $\to$, and sends $\neg B$ to $\tau(B)\to\bot$. Let $T_\Gamma$ be the theory consisting of all [double-negation elimination axioms](../../../propositional-natural-deduction/propositions-and-theories/cpl.md) in this language together with all $\tau(B)$ for $B\in\Gamma$.

**Theorem.** $\Gamma\cup E\vdash_{\mathrm{C_{min}}} A$ if and only if the sequent $\varnothing\vdash\tau(A)$ has a natural-deduction derivation in $T_\Gamma$.

## Depends on

- [The Hilbert calculus Cmin](the-hilbert-calculus-cmin.md)
- [Propositions over a type of atoms](../../../propositional-natural-deduction/propositions-and-theories/proposition.md)
- [Classical propositional logic](../../../propositional-natural-deduction/propositions-and-theories/cpl.md)
- [Derivations in a theory](../../../propositional-natural-deduction/natural-deduction-for-propositional-logic/derivation.md)

## Proof depends on

- [Deduction metatheorem for Cmin (Remarks)](the-hilbert-calculus-cmin.md)
- [Excluded middle in a classical theory](../../../propositional-natural-deduction/natural-deduction-for-propositional-logic/lem.md)
- [Ex falso as a derived rule](../../../propositional-natural-deduction/natural-deduction-for-propositional-logic/efq-rule.md)

## Expansion

A formalization needs the translation $\tau$ from Cmin formulas to propositions with a distinguished bottom atom.

## Sources

The equivalence under $\tau$ is derived here. The calculus conventions are those of ATLAS: `MathlibExt.Logic.Cmin.Derives` for Cmin, and `Cslib.Logic.LegacyPL.Theory.CPL` and `Cslib.Logic.LegacyPL.Theory.Derivation` for classical natural deduction.
