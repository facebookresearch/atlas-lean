# Analytic convergence is strictly harder than boundedness

For identically encoded analytic-machine instances, let $\mathbb B$ be the
boundedness problem, counting finite output as bounded, and let $\mathbb K$
be the convergence problem, not counting finite output as convergent. Then

$$
\mathbb B\preceq\mathbb K\quad\text{and}\quad\mathbb K\not\preceq\mathbb B,
$$

where $\preceq$ means reducibility by a total BSS-computable many-one map.
The separation uses the equivalence of $\mathbb B$ with the second real
halting problem $\mathbb H^{\mathbb H}$ and of $\mathbb K^{\mathrm c}$ with
$\mathbb H^{\mathbb H^{\mathbb H}}$, the halting problem relative to
$\mathbb H^{\mathbb H}$. It does not identify $\mathbb K$ with that third
halting problem.

For the forward reduction, the level-two normal form has an existential
natural followed by a universal natural, with a BSS-decidable matrix. The
complement has the reverse quantifiers; a dummy leading existential puts it
in the third-level normal form. Thus $\mathbb B^{\mathrm c}\preceq\mathbb K^{\mathrm c}$,
and taking complements keeps the same total reduction. In the other
direction, if $\mathbb K\preceq\mathbb B$, then the third halting problem
reduces to $\mathbb B^{\mathrm c}$, which is decidable with the second halting
problem as oracle. This contradicts the strictness of the real halting jump.

## Depends on

- [The boundedness problem for analytic machines is not decidable relative to the real halting problem](the-boundedness-problem-for-analytic-machines-is.md)
- [The convergence problem for analytic machines](analytic-machine-convergence.md)
- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)

## Proof depends on

- [The convergence complement and the third real halting problem](convergence-complement-third-real-halting.md)
- [A natural-quantifier normal form for the third real halting problem](third-real-halting-normal-form.md)

## Sources

- T. Gärtner and M. Ziegler, “Real analytic machines and degrees: a topological view on algebraic limiting computation”, *Logical Methods in Computer Science* 7(3):11 (2011), [arXiv:1006.0398v3](https://arxiv.org/abs/1006.0398v3): §1.5, Fact 1.3 and Eq. (1.3); §3.1, Proposition 3.2 and the degree comparison after Definition 3.3; §3.3, Theorem 3.11(c,d) and the strict comparison immediately following its statement, pp. 17–18.
