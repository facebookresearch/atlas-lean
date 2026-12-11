# Pattern languages with length constraints

Let $\Sigma$ be a nonempty finite alphabet and $X$ a countable set of variables disjoint from it. A pattern $\alpha$ is a nonempty word over $\Sigma\cup X$. A *length constraint* $\ell_\alpha$ is a disjunction of systems of linear Diophantine inequalities. For $(\alpha,\ell_\alpha)$ to be a pattern with length constraints, every variable in $\ell_\alpha$ must occur in $\alpha$.

A substitution $h:(\Sigma\cup X)^*\to\Sigma^*$ is a morphism that fixes each terminal. It is *valid* for $\ell_\alpha$ when replacing each variable $x$ in the constraint by the length $|h(x)|$ satisfies the constraint. Write $H_{\ell_\alpha}$ for these valid substitutions and $\mathrm{var}(\alpha)$ for the variables occurring in $\alpha$. The erasing and non-erasing languages are respectively

$$
L_E(\alpha,\ell_\alpha)=\{h(\alpha):h\in H_{\ell_\alpha}\},
$$

$$
L_{NE}(\alpha,\ell_\alpha)=\{h(\alpha):h\in H_{\ell_\alpha},\ h(x)\ne\varepsilon\text{ for every }x\in\mathrm{var}(\alpha)\}.
$$

Here $\varepsilon$ is the empty word. A terminal-free pattern is a nonempty word over $X$ alone.

## Depends on

- [Pattern](pattern.md)
- [Applying a substitution to a pattern](subst-word.md)

## Proof depends on

This definition has no proof prerequisites.

## Sources

- Dirk Nowotka and Max Wiedenhöft, [“The Equivalence Problem of E-Pattern Languages with Length Constraints Is Undecidable”](https://doi.org/10.4230/LIPIcs.CPM.2025.4), CPM 2025, §2 and §2.1, pp. 4:3–4:4.
