# Forward translation of explosive Cmin derivations into classical natural deduction

Let $\Gamma$ be any set of Cmin formulas, possibly empty or infinite, and let $A$ be a Cmin
formula. Write $E$ for the set of all instances $B\to(\neg B\to C)$, with $B,C$ arbitrary
Cmin formulas. Negation is a primitive connective of Cmin.

In natural deduction take the atoms $p_n$ for $n\in\mathbb N$ and one further atom $\bot$,
distinct from every $p_n$. The translation $\tau$ fixes the $p_n$, commutes with
$\wedge,\vee,\to$ and satisfies

$$
\tau(\neg B)=\tau(B)\to\bot.
$$

Let $T_\Gamma$ be the union of the translated premises and all instances of double-negation
elimination in the target language:

$$
T_\Gamma=\{\tau(B):B\in\Gamma\}\cup
\{((X\to\bot)\to\bot)\to X:X\text{ a natural-deduction formula}\}.
$$

If $\Gamma\cup E\vdash_{\mathrm{C_{min}}} A$, then the sequent
$\varnothing\vdash\tau(A)$ has a natural-deduction derivation in $T_\Gamma$.
The local context is empty. The translated premises belong to the theory, not to the
finite set of local assumptions.

## Depends on

- [The Hilbert calculus Cmin](the-hilbert-calculus-cmin.md)
- [Propositions over a type of atoms](../../../propositional-natural-deduction/propositions-and-theories/proposition.md) and [negation by implication to the bottom atom](../../../propositional-natural-deduction/propositions-and-theories/neg.md)
- [Classical propositional logic](../../../propositional-natural-deduction/propositions-and-theories/cpl.md)
- [Derivations in a theory](../../../propositional-natural-deduction/natural-deduction-for-propositional-logic/derivation.md)

## Proof depends on

- [Classical inference systems](../../../propositional-natural-deduction/propositions-and-theories/is-classical.md)
- [Weakening the context of a derivation](../../../propositional-natural-deduction/natural-deduction-for-propositional-logic/weak-ctx.md)
- [Excluded middle in a classical theory](../../../propositional-natural-deduction/natural-deduction-for-propositional-logic/lem.md)
- [Ex falso as a derived rule](../../../propositional-natural-deduction/natural-deduction-for-propositional-logic/efq-rule.md)

## Sources

The forward implication is derived here. The calculus conventions are those of ATLAS:
`MathlibExt.Logic.Cmin.Derives` for Cmin and `Cslib.Logic.LegacyPL.Theory.CPL` and
`Cslib.Logic.LegacyPL.Theory.Derivation` for natural deduction (not read; unverified).
