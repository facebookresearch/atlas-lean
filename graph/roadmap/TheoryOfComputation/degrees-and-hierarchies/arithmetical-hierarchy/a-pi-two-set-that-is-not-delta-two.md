# A Π₂ set that is not Δ₂

With the classes [$\Sigma_n$](is-sigma.md), [$\Pi_n$](is-pi.md) and [$\Delta_n$](is-delta.md) of the arithmetical hierarchy, there is a set $A \subseteq \mathbb{N}$ with
$A \in \Pi_2$ and $A \notin \Sigma_2$. In particular $A \notin \Delta_2$, and its complement is in $\Sigma_2$ but not in $\Pi_2$.

## Depends on

- [The arithmetical class $\Sigma_n$](is-sigma.md)
- [The arithmetical class $\Pi_n$](is-pi.md)
- [The class Δₙ of the arithmetical hierarchy](is-delta.md)

## Proof depends on

- [The arithmetical hierarchy is strict](../hierarchy-strict.md): at $n=2$, a set $A\in\Sigma_3$ with $A\notin\Sigma_2$.
- [The arithmetical class $\Sigma_n$](is-sigma.md): $A\in\Sigma_3$ is $\{x:\exists y\ \langle x,y\rangle\in B\}$ for some $B\in\Pi_2$.
- [An existential quantifier over a Σₙ set stays in Σₙ](an-existential-quantifier-over-a-sigma-n-set-stays-in-sigma-n.md): an existential quantifier over a $\Sigma_2$ set gives a $\Sigma_2$ set.
- [The class Δₙ of the arithmetical hierarchy](is-delta.md): $\Delta_2=\Sigma_2\cap\Pi_2$.
- Complements exchange $\Sigma_m$ and $\Pi_m$ (main's Lean proof of the strictness of the hierarchy, private `compl_aux`, library/CSLibExt/TheoryOfComputation/HierarchyStrictness.lean:43–58; plain text), and double negation $\neg\neg P\leftrightarrow P$ (Mathlib, `not_not`) recovers a set from the complement of its complement.

## Expansion

- Formalize the statement, derived here.

## Sources

- The result is derived here from the pages listed above.
