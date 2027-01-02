# Back translation with a definable contradiction for Cmin

Let $\Gamma$ be any set of Cmin formulas, possibly empty or infinite, and let $A$ be a Cmin
formula. Let $E$ consist of all formulas $B\to(\neg B\to C)$ for arbitrary Cmin formulas
$B,C$.

Use the atoms $p_n$ for $n\in\mathbb N$ and a separate bottom atom $\bot$ in natural
deduction. The translation $\tau$ fixes each $p_n$, preserves $\wedge,\vee,\to$ and sends
$\neg B$ to $\tau(B)\to\bot$. The theory $T_\Gamma$ consists of the formulas $\tau(B)$
for $B\in\Gamma$ and the axioms $((X\to\bot)\to\bot)\to X$ for every target formula $X$.

The back translation fixes each $p_n$, preserves $\wedge,\vee,\to$ and sends $\bot$ to
the Cmin formula $D=p_0\wedge\neg p_0$. There is no new constant in Cmin, and $p_0$ may
occur in $\Gamma$ or $A$.

Every natural-deduction derivation of $\varnothing\vdash\tau(A)$ in $T_\Gamma$ yields
a Cmin derivation of $A$ from $\Gamma\cup E$. Thus the two derivability relations agree:

$$
\Gamma\cup E\vdash_{\mathrm{C_{min}}} A
\quad\Longleftrightarrow\quad
\varnothing\vdash_{T_\Gamma}\tau(A),
$$

where the right side means that a derivation exists with empty local context.

## Depends on

- [The Hilbert calculus Cmin](the-hilbert-calculus-cmin.md)
- [Propositions over a type of atoms](../../../propositional-natural-deduction/propositions-and-theories/proposition.md) and [negation by implication to the bottom atom](../../../propositional-natural-deduction/propositions-and-theories/neg.md)
- [Classical propositional logic](../../../propositional-natural-deduction/propositions-and-theories/cpl.md)
- [Derivations in a theory](../../../propositional-natural-deduction/natural-deduction-for-propositional-logic/derivation.md)

## Proof depends on

- [Proof by cases in Cmin](proof-by-cases-in-cmin.md) and the deduction metatheorem in the Remarks on the Hilbert calculus Cmin
- [Forward translation of explosive Cmin derivations into classical natural deduction](forward-translation-of-explosive-cmin-derivations-into-classical-natural-deducti.md)

## Sources

The equivalence under $\tau$ is derived here. The calculus conventions are those of ATLAS:
`MathlibExt.Logic.Cmin.Derives` for Cmin and `Cslib.Logic.LegacyPL.Theory.CPL` and
`Cslib.Logic.LegacyPL.Theory.Derivation` for natural deduction (not read; unverified).
