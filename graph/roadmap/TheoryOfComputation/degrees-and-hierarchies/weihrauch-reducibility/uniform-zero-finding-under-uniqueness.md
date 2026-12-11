# A unique zero is computable uniformly

Restrict $\mathrm{IVT}$ to continuous functions $f:[0,1]\to\mathbb R$ with $f(0)f(1)<0$ and exactly one zero. The resulting single-valued function is computable: one procedure takes any name of such an $f$ to a Cauchy name of its unique zero. No computability assumption on the input name is required.

## Proof sketch

Brattka and Gherardi use the single-valued weak computability theorem. Any single-valued problem with values in a computable metric space that is Weihrauch reducible to $\mathrm C_I$ is computable, since $\mathrm C_I$ is weakly computable. The unique-zero restriction is such a problem, with values in $[0,1]$.

## Depends on

- [Zero finding in the intermediate value theorem](intermediate-value-problem.md)
- [Represented spaces, problems and realizers](represented-spaces-and-realizers.md)

## Proof depends on

- [The strong Weihrauch degree of the intermediate value problem](strong-weihrauch-degree-of-the-intermediate-value-problem.md)
- [Interval choice reduces to weak König's lemma](choice-and-computability/interval-choice-is-weakly-computable.md)
- [Single-valued weakly computable functions are computable](choice-and-computability/single-valued-weakly-computable-functions.md)
- [Weihrauch reducibility](weihrauch-reducibility-of-problems.md)

## Sources

- V. Brattka and G. Gherardi, [*Effective choice and boundedness principles in computable analysis*](https://doi.org/10.2178/bsl/1294186663), *Bulletin of Symbolic Logic* 17 (2011), 73–117. [arXiv:0905.4685v4](https://arxiv.org/abs/0905.4685v4): Corollary 2.11 (p. 11), item 3 following Definition 6.1 (p. 28), and the discussion of uniquely determined solutions following Theorem 6.2 (p. 29).
