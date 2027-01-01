# Loos–Weispfenning virtual substitution for linear real arithmetic

Quantifiers in linear real arithmetic can be eliminated by substituting finitely many virtual test points, built from the lower bounds in the formula together with infinitesimal and infinite perturbations, without computing solution sets.

**Theorem (Loos and Weispfenning, 1993).** Let $\exists x \, \varphi(x, \bar y)$ be a formula of the first-order theory of $(\mathbb R, +, <, 0, 1)$ with $\varphi$ quantifier-free, and assume $\varphi$ is in negation normal form with negations eliminated into atoms, each atom containing $x$ solved for $x$, so that the atoms are of the forms $x = t$, $x \ne t$, $x < t$, $x \le t$, $x > t$, $x \ge t$ with linear terms $t$ in $\bar y$, or do not contain $x$. Let $E$ be the set of terms $t$ occurring in atoms $x = t$ or $x \ge t$ (weak lower bounds) and $E'$ the set of terms $t$ occurring in atoms $x > t$ or $x \ne t$. Then $\exists x \, \varphi$ is equivalent in $\mathbb R$ to the quantifier-free formula

$$
\varphi[-\infty/x] \;\vee\; \bigvee_{e \in E} \varphi[e/x] \;\vee\; \bigvee_{e \in E'} \varphi[e + \varepsilon/x],
$$

where the virtual substitutions of $-\infty$ and of $e + \varepsilon$ ($\varepsilon$ a positive infinitesimal) are defined atom by atom by explicit rewriting rules giving the truth value of the atom for all sufficiently small $x$, respectively for all $x$ slightly above $e$ (for example $x < t$ becomes true under $-\infty$, and $x \le t$ becomes $e < t$ under $e + \varepsilon$). Iterating this elimination decides the theory, and the size of the result grows at most doubly exponentially in the number of eliminated variables.

## Expansion

For fixed values of the parameters $\bar y$, the set of $x$ satisfying $\varphi$ is a finite union of intervals whose endpoints are among the values of the terms in the atoms. If it is nonempty, either it is unbounded below, which the $-\infty$ test detects, or it has a least element or infimum: a least element is attained at some weak lower bound or equation, a term in $E$; an infimum not attained is a strict lower bound or a point excluded by a disequation, a term in $E'$, and points just above it satisfy $\varphi$. Negation normal form is essential: without it, $\exists x\, \neg(x \le 0)$ would offer only the test $-\infty$, since the atom $x \le 0$ gives neither a weak or strict lower bound nor an equation or disequation, and at $-\infty$ the formula $\neg(x \le 0)$ is false, although $\exists x\, \neg(x \le 0)$ is true; after normalization the atom is $x > 0$, giving the test $0 + \varepsilon$. Equality-only and constant cases and cases unbounded below are covered by $E$, by atoms without $x$, and by the $-\infty$ test respectively; a set that is unbounded above only, such as that of $x > 0$, is found by a test point at its lower end.

Key unstated prerequisites needed before this node is ready for formalization:

- Negation normal form and solving linear atoms for the eliminated variable
- Virtual substitution rules for $-\infty$ and infinitesimal perturbations
- Interval structure of solution sets of linear constraints

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Loos and V. Weispfenning, "Applying linear quantifier elimination", The Computer Journal 36(5) (1993), 450–462, [doi:10.1093/comjnl/36.5.450](https://doi.org/10.1093/comjnl/36.5.450) (elimination theorem for linear real arithmetic).
