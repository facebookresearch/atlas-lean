# Pattern languages with regular and length constraints

Let $\alpha$ be a nonempty pattern over a nonempty finite terminal alphabet $\Sigma$ and a disjoint countable variable set $X$. A pattern with regular and length constraints is a triple $(\alpha,r_\alpha,\ell_\alpha)$. The regular constraint $r_\alpha$ assigns a regular language over $\Sigma$ to each variable, with $\Sigma^*$ as the default; the length constraint $\ell_\alpha$ is a disjunction of systems of linear Diophantine inequalities on variables occurring in $\alpha$.

A terminal-preserving substitution $h$ is valid for the triple if $h(x)\in r_\alpha(x)$ for every variable $x$ occurring in $\alpha$ **and** the lengths $|h(x)|$ satisfy $\ell_\alpha$. The erasing language $L_E(\alpha,r_\alpha,\ell_\alpha)$ consists of the images $h(\alpha)$ under all such substitutions. The non-erasing language $L_{NE}(\alpha,r_\alpha,\ell_\alpha)$ uses only valid substitutions for which every variable occurring in $\alpha$ has a nonempty image.

## Depends on

- [Pattern languages with regular constraints](pattern-languages-with-regular-constraints.md)
- [Pattern languages with length constraints](pattern-languages-with-length-constraints.md)

## Proof depends on

This definition has no proof prerequisites.

## Sources

- Dirk Nowotka and Max Wiedenhöft, [“The Equivalence Problem of E-Pattern Languages with Length Constraints Is Undecidable”](https://doi.org/10.4230/LIPIcs.CPM.2025.4), CPM 2025, §2.1, pp. 4:4–4:5.
