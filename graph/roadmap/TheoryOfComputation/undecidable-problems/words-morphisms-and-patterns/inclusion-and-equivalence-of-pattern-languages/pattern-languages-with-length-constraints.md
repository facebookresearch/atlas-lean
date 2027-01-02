# Pattern languages with length constraints

Let $\Sigma$ be a finite nonempty alphabet and $X$ a countably infinite set of variables disjoint from $\Sigma$.
Let $p$ be a nonempty word over $\Sigma \cup X$ and $V$ the set of variables occurring in $p$. A length constraint
$\ell$ on $p$ is a finite disjunction of finite systems of linear inequalities with integer coefficients. Only
variables in $V$ may occur in these inequalities. A substitution $h$ satisfies $\ell$ if at least one system holds
in full when each $x \in V$ is assigned the length $|h(x)|$. A single system has no disjunction; an empty system
imposes no restriction.

Let $r$ assign a regular language $r(x) \subseteq \Sigma^*$ to each $x \in V$. For $M \in \{E,NE\}$, define
$L_M(p,r,\ell)$ to consist of the words $h(p)$ for substitutions $h$ satisfying $\ell$ and the following conditions:

- $h(x) \in r(x)$ for every $x \in V$;
- if $M=NE$, then $h(x)$ is nonempty for every $x \in V$.

Here $h$ fixes the letters of $\Sigma$ and replaces all occurrences of a variable by the same word. In the erasing
case $M=E$, that word may be empty if the constraints permit it. Write $L_M(p,\ell)$ when every $r(x)=\Sigma^*$.

## Depends on

- [Pattern languages with regular constraints](pattern-languages-with-regular-constraints.md)
- [Applying a substitution to a pattern](subst-word.md)

## Proof depends on

None.

## Sources

- D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern languages with length constraints is undecidable", CPM 2025, LIPIcs 331, paper 4, doi:10.4230/LIPIcs.CPM.2025.4, arXiv:2411.06904v2, §2.1 (substitutions and both types of constraints) and §3, proof of Proposition 4 (empty length constraint).
