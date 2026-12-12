# Rigid reachability problems

Rigid reachability asks whether one substitution can make the rules, the source and the target of a rewriting constraint ground so that the source rewrites to the target, each rule being used only in that one instance, as often as needed.

**Rewriting with ground rules.** Fix a signature $\Sigma$ with at least one constant and a set of first-order variables; terms and substitutions are as for [first-order unification](../../first-order-logic/equational-unification/equational-unification-problems.md). A *rule* is an ordered pair of terms, written $l \to r$, and a *system* is a finite set of rules. For a system $R$ of ground rules and ground terms $s$ and $t$, $s$ *rewrites* in $R$ to $t$, written $s \to_R t$, if $t$ is obtained from $s$ by replacing one occurrence of a subterm $l$ by $r$ for some rule $l \to r$ of $R$; and $s$ *reduces* in $R$ to $t$, written $s \to_R^* t$, if $s = t$ or $s$ rewrites in $R$ to a term that reduces in $R$ to $t$.

**Constraints.** A *reachability constraint* is a triple $(R, s, t)$ of a system $R$ and terms $s$ and $t$, its *rule set*, *source* and *target*. A substitution $\theta$ *solves* $(R, s, t)$ if $R\theta$, $s\theta$ and $t\theta$ are ground and $s\theta \to_{R\theta}^* t\theta$. *Rigid reachability* is the problem of deciding whether a given constraint has a solution.

Rigidity means that each rule $l \to r$ of $R$ is used only in the single instance $l\theta \to r\theta$, where $\theta$ also instantiates the variables of $s$ and $t$. That instance is a ground rule, and the reduction $s\theta \to_{R\theta}^* t\theta$ may apply it any number of times, at any occurrences. For a system of ground rules rigidity is no restriction, since $R\theta = R$: the question is then whether some ground instances of $s$ and $t$ are related by ordinary ground rewriting.

## Remarks

*Simultaneous rigid reachability* asks for one substitution that solves every constraint of a finite system of constraints. When the rule set contains with each rule its converse, the constraint is a *rigid equation*, and the problem is rigid $E$-unification. These are related problems, not additional judgments in the single-constraint definition.

## Examples

Let $R$ consist of the ground rules $h(a) \to a$ and $g(a) \to a$, let $s = h(g(h(a)))$ and let $t = a$. Then $s \to_R h(g(a)) \to_R h(a) \to_R a$, using the rule $h(a) \to a$ twice (Levy and Veanes, Example 1).

With a variable in a rule, rigidity matters. Take constants $a$, $b$, $c$, a binary function symbol $h$ and $R = \{x \to b\}$.

- The constraint $(R, h(a,a), h(b,b))$ is solved by $\theta = \{x \mapsto a\}$: its single instance $a \to b$ is applied twice, $h(a,a) \to h(b,a) \to h(b,b)$.
- The constraint $(R, h(a,c), h(b,b))$ has no solution, although $h(a,c)$ reduces to $h(b,b)$ by ordinary rewriting with the rule $x \to b$, using two of its instances, $a \to b$ and $c \to b$. For $\theta(x) = a$ only the first argument can change, for $\theta(x) = c$ only the second, for $\theta(x) = h(a,c)$ the only step leads to $b$, and any other ground $\theta(x)$ allows no step.

## Depends on

- [First-order terms and substitutions](../../first-order-logic/equational-unification/equational-unification-problems.md), term positions and finite sequences of contextual replacements. A general equational congruence does not replace this directed reduction.

## Proof depends on

None.

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid reachability", in *Advances in Computing Science (ASIAN 98)*, Lecture Notes in Computer Science 1538, Springer, 1998, pp. 4–21, doi:10.1007/3-540-49366-2_2; read in the authors' copy at <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/98ASIAN.pdf>, whose numbering is used here: Section 1 (rigid reachability: a ground substitution $\sigma$ such that $s\sigma$ rewrites in some number of steps via $R\sigma$ into $t\sigma$; "for no rule more than one instance can be used") and Section 2 (signatures, rewriting with ground rules, reachability constraints, solutions, simultaneous rigid reachability and rigid $E$-unification).
- J. Levy and M. Veanes, "On the undecidability of second-order unification", *Information and Computation* 159(1–2):125–150, 2000, doi:[10.1006/inco.2000.2877](https://doi.org/10.1006/inco.2000.2877); read in the authors' copy at <https://www.iiia.csic.es/~levy/papers/sou.pdf>, whose numbering is used here: Section 2.2 ("$s$ rewrites in 0 or more steps") and Examples 1 and 2 of Section 3 (repeated and parallel uses of one ground rule).

The second pair of examples is computed from the definition; it is not taken from a source.
