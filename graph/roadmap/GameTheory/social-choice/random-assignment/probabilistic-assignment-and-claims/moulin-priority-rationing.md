# Moulin's priority rules for rationing

Rationing methods that are consistent, scale invariant and compose both upward and downward are exactly those that serve priority classes of agents in sequence and, within a class, use the proportional method or a weighted uniform-gains or uniform-losses method.

**Setting.** Division rules on the variable-population domain of [claims problems](claims-problem-and-rule.md), with consistency as defined there, no symmetry assumed. Additional axioms:

- scale invariance: $R(tc,tE)=t\,R(c,E)$ for all $t>0$;
- composition up: $R(c,E')=R(c,E)+R(c-R(c,E),E'-E)$ for $E<E'$;
- composition down: $R(c,E)=R(R(c,E'),E)$ for $E<E'$.

**Theorem (Moulin 2000).** A rule satisfies consistency, scale invariance, composition up and composition down if and only if there is an ordering of the potential agents into priority classes such that, in every problem, classes are served in order (a lower class receives nothing until every higher-class claim present is met in full), and within each class the amount reaching it is divided by one of

- the proportional rule;
- a weighted uniform-gains rule, $x_i=\min\{c_i,w_i\lambda\}$;
- a weighted uniform-losses rule, $x_i=\max\{c_i-w_i\lambda,0\}$;

with fixed positive weights $w_i$. The members giving equal awards to equal claims are exactly the proportional, constrained equal awards and constrained equal losses rules. For indivisible units, the analogous axioms characterize priority rules alone.

## Expansion

- Composition up and down make the award path monotone and determined by its local behavior; scale invariance makes it homogeneous.
- Two-agent analysis: the homogeneous composable two-agent methods are strict priority, proportional, or weighted uniform gains or losses.
- Consistency glues two-agent methods into a population-wide method, forcing a priority ordering of classes and a common method type within each class.

## Depends on

- [Claims problem and division rule](claims-problem-and-rule.md)

## Proof depends on

- [Claims problem and division rule](claims-problem-and-rule.md)

## Sources

- H. Moulin, Priority Rules and Other Asymmetric Rationing Methods, Econometrica 68 (2000), 643–684: [doi:10.1111/1468-0262.00126](https://doi.org/10.1111/1468-0262.00126).
