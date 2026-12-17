# The auxiliary rule is unused in a labelled family reduction

Let $R_u$, $s=s_{t_{id}}$, and $t$ be from the fixed labelled ground-rule family, with $t_{id}$ ground over $\Sigma_{id}$. Let $\Sigma_u$ consist of the symbols of $R_u$ and $f_u$. Add a fresh binary symbol $\mathrm{cons}$ and a fresh constant $\mathrm{nil}$, and let $\theta$ assign ground terms in the expanded signature to the eight individual variables of the constraint. Suppose there is a finite reduction from $s\theta$ to $t\theta$ using $R_u\cup\{\mathrm{cons}(t\theta,\mathrm{nil})\to\mathrm{nil}\}$, with each step replacing one occurrence of a ground left-hand side. Then the four source-variable images $x_0\theta,x_2\theta,y_4\theta,y_6\theta$ are ground over $\Sigma_u$. No rule has a left-hand side headed by $f_u$, so no step rewrites at the root. The reductions projected onto arguments $1,2,5,6$ of $f_u$ go, respectively, from those images to $q_{mv}^{(0)},q_{mv}^{(2)},q_{id}^{(4)},q_{id}^{(6)}$ and use only $R_u$. The given reduction itself also uses only $R_u$.

## Depends on

- [The labelled ground-rule family used in rigid reachability](labelled-ground-rule-family-for-rigid-reachability.md)
- [Rigid reachability problems](rigid-reachability-problems.md)

## Proof depends on

None.

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid reachability", Advances in Computing Science (ASIAN 98), LNCS 1538:4–21 (1998), doi:10.1007/3-540-49366-2_2, Section 4, Lemma 5, final part of the converse proof after equation (7).
