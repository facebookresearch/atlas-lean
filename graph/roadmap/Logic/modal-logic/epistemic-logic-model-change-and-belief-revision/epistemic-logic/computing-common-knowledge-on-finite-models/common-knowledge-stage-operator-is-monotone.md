# The common-knowledge stage operator is monotone

Let $M$ be an epistemic model with a finite set $W$ of worlds, let $G$ be a finite set of agents, and let $S \subseteq W$. Write $E_G(X) = \{w \in W : \forall v \in W,\ w R_G v \implies v \in X\}$ for the worlds all of whose $G$-successors lie in $X$, and let

$$F(X) = S \cap E_G(X)$$

be the operator whose iterates are the [stages of the common-knowledge iteration](common-knowledge-stages.md).

Then $F$ is monotone for inclusion: if $X \subseteq Y \subseteq W$ then $F(X) \subseteq F(Y)$.

Indeed $E_G$ is monotone, since a world whose $G$-successors all lie in $X$ has all of them in the larger $Y$, and intersecting with the fixed set $S$ preserves inclusion. The case $G = \varnothing$ is included: then $E_G(X) = W$ for every $X$ and $F$ is constantly $S$, which is monotone.

Monotonicity is what makes the stages a decreasing chain and what lets the general [finite greatest-fixed-point](../../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/gfp-fin.md) results apply to $F$, since those assume exactly this hypothesis.

## Depends on

- [Finite stages of the common-knowledge iteration](common-knowledge-stages.md)
- [One accessibility step by a group member](../group-rel.md)

## Proof depends on

None.

## Sources

- R. Rendsvig, J. Symons and Y. Wang, [*Epistemic Logic*](https://plato.stanford.edu/entries/logic-epistemic/), Stanford Encyclopedia of Philosophy, substantive revision 1 December 2023, §3.2, "Notions of Group Knowledge" (common knowledge as the reflexive transitive closure of the union of the group's relations).
- J. Bradfield and I. Walukiewicz, ["The mu-calculus and Model Checking"](https://doi.org/10.1007/978-3-319-10575-8_26), *Handbook of Model Checking*, Springer, 2018, [author manuscript](https://www.labri.fr/perso/igw/Papers/igw-mu.pdf), §2.1, pp. 4–5 (monotonicity of the body of a fixed-point formula built from conjunction and the universal modality).
