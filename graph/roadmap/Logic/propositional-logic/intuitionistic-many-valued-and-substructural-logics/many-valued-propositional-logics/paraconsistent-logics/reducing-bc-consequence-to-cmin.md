# Reducing bC consequence to Cmin with one premise per consistency subformula

Let $\Gamma$ be any set of formulas of [bC](the-basic-logic-of-inconsistency-bc.md), possibly empty or infinite, and let $F$ be a bC formula. Write $\circ B$ for the consistency connective applied to a formula $B$. Let $S$ consist of all distinct subformulas of this form in $\Gamma\cup\{F\}$, including whole formulas and occurrences nested inside other consistency formulas.

Choose injections $i:\mathbb N\to\mathbb N$ and $j:S\to\mathbb N$ with disjoint ranges. On the subformulas of $\Gamma\cup\{F\}$ define a translation $t$ into the language of [Cmin](the-hilbert-calculus-cmin.md). It sends each variable $p_n$ with $n\in\mathbb N$ to $p_{i(n)}$, sends each $C\in S$ to the variable $p_{j(C)}$, and commutes with conjunction $\wedge$, disjunction $\vee$, implication $\to$ and negation $\neg$.

Write $t[\Gamma]=\{t(A):A\in\Gamma\}$. For each $\circ B\in S$ put

$$
G_B=t(\circ B)\to\bigl(t(B)\to(\neg t(B)\to t(F))\bigr).
$$

Then derivability in the two Hilbert calculi satisfies

$$
\Gamma\vdash_{\mathrm{bC}} F
\quad\Longleftrightarrow\quad
t[\Gamma]\cup\{G_B:\circ B\in S\}\vdash_{\mathrm{C_{min}}} t(F).
$$

When $S$ is empty there are no extra premises.

## Depends on

- [The Hilbert calculus Cmin](the-hilbert-calculus-cmin.md)
- [The basic logic of (in)consistency bC](the-basic-logic-of-inconsistency-bc.md)

## Proof depends on

- [Removing implications out of the goal in Cmin](removing-implications-out-of-the-goal.md)
- [Uniform substitution from Cmin to bC](substitution-from-cmin-to-bc.md)

## Expansion

Check the translation of an instance of (bc1) whose consistency formula occurs only in a derivation, not in the premises or the conclusion. Keep the extra implications used in that derivation distinct from the stated premises.

## Sources

The reduction is derived here. The opening definitions of [The Hilbert calculus Cmin](the-hilbert-calculus-cmin.md) and [The basic logic of (in)consistency bC](the-basic-logic-of-inconsistency-bc.md) supply only the syntax, axiom schemas and conventions for derivability.
