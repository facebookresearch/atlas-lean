# ETR-INV is $\exists\mathbb{R}$-complete

The decision problem [ETR-INV](the-problem-etr-inv.md) is [$\exists\mathbb{R}$-complete](existential-theory-of-the-reals-and-the-class-er.md): it belongs to $\exists\mathbb{R}$, and ETR reduces to it in polynomial time.

## Expansion

The hardness proof is a chain of polynomial-time reductions through restricted forms of ETR. For a real constant $c$, an instance of $\mathrm{ETR}^{c,+,\cdot}$ is a finite system of equations of the forms $x = c$, $x + y = z$ and $x \cdot y = z$ in real variables, which asks for a real solution, and $\mathrm{ETR}^{c,+,\cdot}_{[a,b]}$ asks moreover that every variable take its value in $[a, b]$.

1. ETR reduces to $\mathrm{ETR}^{1,+,\cdot}$.
2. $\mathrm{ETR}^{1,+,\cdot}$ reduces to $\mathrm{ETR}^{1/8,+,\cdot}_{[-1/8,1/8]}$.
3. $\mathrm{ETR}^{1/8,+,\cdot}_{[-1/8,1/8]}$ reduces to $\mathrm{ETR}^{1,+,\cdot}_{[1/2,2]}$; in the resulting instances multiplication occurs only between variables with values in $[7/8, 9/8]$.
4. These instances reduce to ETR-INV.

Pages needed: the problems $\mathrm{ETR}^{c,+,\cdot}$ and $\mathrm{ETR}^{c,+,\cdot}_{[a,b]}$; the degree-4 polynomial whose real zeros project onto the solutions of a quantifier-free formula; the ball meeting every non-empty semialgebraic set of bounded description length; and the four reductions, each with the ranges of its auxiliary variables.

## Depends on

- [The problem ETR-INV](the-problem-etr-inv.md)
- [The problem ETR and the class $\exists\mathbb{R}$](existential-theory-of-the-reals-and-the-class-er.md)

## Proof depends on

- [Transitivity of polynomial-time many-one reductions](../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/poly-many-one-red-trans.md)

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is $\exists\mathbb{R}$-complete*, in Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 65–73, doi:[10.1145/3188745.3188868](https://doi.org/10.1145/3188745.3188868); numbering and pages of the full version read, arXiv:1704.06969v4: Theorem 7 and its proof, §3, pp. 11–15, with Definition 6, p. 11, Lemma 8 and Corollary 9, p. 12, both credited there to Schaefer and Štefankovič, the reductions to $\mathrm{ETR}^{1,+,\cdot}$, pp. 11–12, to $\mathrm{ETR}^{1/8,+,\cdot}_{[-1/8,1/8]}$, pp. 12–13, and to $\mathrm{ETR}^{1,+,\cdot}_{[1/2,2]}$, p. 13, and the reduction to ETR-INV with membership in $\exists\mathbb{R}$, pp. 14–15. <https://arxiv.org/abs/1704.06969v4>
- M. Schaefer and D. Štefankovič, *Fixed points, Nash equilibria, and the existential theory of the reals*, Theory of Computing Systems 60(2) (2017), 172–193, for the degree-4 polynomial and the ball bound, as credited by Abrahamsen, Adamaszek and Miltzow, Lemma 8 and Corollary 9, p. 12 (not read; unverified).
