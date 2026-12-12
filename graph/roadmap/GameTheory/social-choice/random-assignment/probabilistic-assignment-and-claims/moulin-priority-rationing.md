# Moulin's priority rules for rationing

Rationing methods that are consistent, scale invariant and compose both upward and downward are exactly those that serve priority classes of agents in sequence and, within a class, use the proportional method or a weighted uniform-gains or uniform-losses method; only a class of exactly two agents may use any other fixed two-agent method that is scale invariant and composes in both directions.

**Setting.** Division rules on the variable-population domain of [claims problems](claims-problem-and-rule.md), with consistency as defined there, no symmetry assumed. Additional axioms:

- scale invariance: $R(tc,tE)=t\,R(c,E)$ for all $t>0$;
- composition up: $R(c,E')=R(c,E)+R(c-R(c,E),E'-E)$ for $E<E'$;
- composition down: $R(c,E)=R(R(c,E'),E)$ for $E<E'$.

**Theorem (Moulin 2000).** A rule satisfies consistency, scale invariance, composition up and composition down if and only if there is an ordering of the potential agents into priority classes such that, in every problem, classes are served in order (a lower class receives nothing until every higher-class claim present is met in full), and within each class the amount reaching it is divided by a fixed method. For a class of exactly two agents this is any two-agent division rule satisfying scale invariance, composition up and composition down; for every other class it is one of

- the proportional rule;
- a weighted uniform-gains rule, $x_i=\min\{c_i,w_i\lambda\}$;
- a weighted uniform-losses rule, $x_i=\max\{c_i-w_i\lambda,0\}$;

with fixed positive weights $w_i$.

The exception for two agents is needed. Give agents $1$ and $2$ priority together, serve all others afterwards in a fixed order, and divide between $1$ and $2$ equally subject to the claims if $c_1<c_2$ and proportionally if $c_1\ge c_2$. This rule satisfies all four axioms, and neither of the two agents has priority over the other. Small estates are divided in the ratios $1:1$, $2:1$ and $3:1$ at the claims $(1,2)$, $(2,1)$ and $(3,1)$, which no proportional rule and no choice of fixed weights gives.

The members of the family giving equal awards to equal claims are exactly the proportional, constrained equal awards and constrained equal losses rules. For indivisible units, the analogous axioms characterize priority rules alone.

## Expansion

- Composition up and down make the award path monotone and determined by its local behavior; scale invariance makes it homogeneous.
- Two-agent analysis: strict priority, the proportional method and weighted uniform gains and losses are homogeneous and composable, but the two-agent axioms alone allow other methods, such as equal awards when the first claim is the smaller one and proportional division otherwise. There awards and remaining claims keep the weak order of the two claims, and the two formulas agree at equal claims, so both compositions and scale invariance hold.
- For a consistent rule check the two composition identities on pairs of agents only. The two sides of an identity are allocations of the same total; if they differed, two agents would have differences of opposite signs. By consistency and the identities for this pair, both restrictions are awards of the two-agent problem with the same pair of claims, for two estates. Composition orders such awards coordinatewise, a contradiction.
- Consistency glues two-agent methods into a population-wide method, forcing a priority ordering of classes and, within each class of at least three agents, a common method type from the list. A class of two agents keeps its own two-agent method.

## Depends on

- [Claims problem and division rule](claims-problem-and-rule.md)

## Proof depends on

- [Claims problem and division rule](claims-problem-and-rule.md)

## Sources

- H. Moulin, Priority Rules and Other Asymmetric Rationing Methods, Econometrica 68 (2000), 643–684: [doi:10.1111/1468-0262.00126](https://doi.org/10.1111/1468-0262.00126).
- H. Moulin, [Axiomatic cost and surplus sharing](http://www.ruf.rice.edu/~econ/papers/2001papers/06Moulin.pdf), Rice University working paper 2001-06, Theorem 1.5: the list of the three methods is stated there for at least three agents, and the case of two agents is separate.
