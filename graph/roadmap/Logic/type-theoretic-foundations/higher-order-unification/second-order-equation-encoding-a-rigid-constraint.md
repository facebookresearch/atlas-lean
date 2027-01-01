# One second-order equation for a rigid reachability constraint

Each constraint of the undecidable rigid reachability family is equivalent to one second-order equation in which one function variable occurs twice.

**Lemma (Ganzinger, Jacquemard and Veanes).** Let $R_u = \{l_i \to r_i : 1 \le i \le m\}$, the sources $s_{t_{id}}$ and the target $t$ be from the [fixed labelled ground-rule family](labelled-ground-rule-family-for-rigid-reachability.md), and let $\Sigma_u$ consist of the symbols of $R_u$ and $f_u$. Let $F$ be a function variable of arity $m + 1$, $\mathrm{cons}$ a new binary function symbol and $\mathrm{nil}$ a new constant. Then for every ground term $t_{id}$ over $\Sigma_{id}$, the constraint $(R_u, s_{t_{id}}, t)$ has a solution if and only if the [second-order equation](second-order-unification-problems.md)

$$F(l_1, \dots, l_m, \mathrm{cons}(t, \mathrm{nil})) \overset{?}{=} \mathrm{cons}(s_{t_{id}}, F(r_1, \dots, r_m, \mathrm{nil}))$$

over $\Sigma_u \cup \{\mathrm{cons}, \mathrm{nil}\}$ has a unifier.

The equation contains one function variable, with two occurrences, and the eight individual variables of the constraint; the argument $\mathrm{cons}(t, \mathrm{nil})$ of its left occurrence is not ground. The equation is computed from $t_{id}$.

## Depends on

- [Fixed labelled ground-rule family](labelled-ground-rule-family-for-rigid-reachability.md)
- [Second-order unification problems](second-order-unification-problems.md)

## Proof depends on


- Lemmas 1 and 2 of M. Veanes, "The relation between second-order unification and simultaneous rigid E-unification" (LICS 1998), which the source cites for both directions. Not yet pages; not read here.
- [List form of unifiers of the reachability equation](rewrite-equation-unifier-normal-form.md)
- [Extending a substitution to the list equation](ground-rewriting-list-equation.md)
- [A labelled unifier gives a reduction with one auxiliary rule](labelled-unifier-auxiliary-reduction.md)
- [The auxiliary rule is unused in a labelled family reduction](labelled-reduction-excludes-auxiliary-rule.md)

## Expansion

For the forward direction, a rigid solution supplies ground instances over $\Sigma_u$ of both endpoints and all rule terms, even though the target is not syntactically ground. For the converse, Section 2 of Ganzinger, Jacquemard and Veanes allows a closed grounding unifier to be chosen. Its list body yields a reduction with the auxiliary rule. In the four projections ending at state constants, an occurrence of $\mathrm{nil}$ could not disappear: the ground rules in $R_u$ do not mention it, and the auxiliary rule retains it. Thus those projections use only $R_u$, which cannot erase an occurrence of $\mathrm{cons}$ either. The resulting source instance lies over $\Sigma_u$, so no step of the full reduction can introduce either fresh symbol or apply the auxiliary rule.

The empty-list boundary case compares substituted endpoints, not the original terms. For $s=x$, $t=a$, $x\theta=a$, and $F\theta$ the last-argument projection, both equation sides reduce to $f(a,c)$ even though $x\ne a$ as terms.

Levy and Veanes, Section 3, Example 3, isolates the base-signature restriction. Over the signature with constants $a,b,d$ and binary $g$, the constraint with sole rule $X\to b$ and endpoints $g(a,d),g(b,b)$ is unsolvable: changing the two distinct arguments to $b$ would require two different ground left-hand sides, and rewriting at the root would leave the constant $b$. The encoded equation nevertheless has a unifier in the expanded signature: assign $F$ the first-argument projection and assign $X$ the term $f(g(a,d),b)$. The latter is ground but not over the original signature.

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid reachability", in *Advances in Computing Science (ASIAN 98)*, Lecture Notes in Computer Science 1538, Springer, 1998, pp. 4–21, doi:10.1007/3-540-49366-2_2; read in the authors' copy at <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/98ASIAN.pdf>, whose numbering is used here: Section 4, the language $L_u$ with the first-order variables $x_0, x_1, x_2, y_3, \dots, y_7$, the expansion $L_1$ with $F_u$, cons and nil, equation (6) and Lemma 5 with its proof.
- J. Levy and M. Veanes, "On the undecidability of second-order unification", *Information and Computation* 159(1–2):125–150, 2000, doi:[10.1006/inco.2000.2877](https://doi.org/10.1006/inco.2000.2877); read in the authors' copy at <https://www.iiia.csic.es/~levy/papers/sou.pdf>, whose numbering is used here: Section 3, Lemmas 1 and 2 and Examples 2 and 3.
