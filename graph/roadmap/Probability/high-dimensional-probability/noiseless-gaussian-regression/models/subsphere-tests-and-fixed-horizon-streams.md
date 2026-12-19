# Affine subsphere tests and the radius-weighted functional

Fix $d$ and $n$. An affine subsphere test of dimension $n$ is a real linear subspace $V \subseteq \mathbb R^d$ of dimension $n$, a center $a \in V^\perp$, and a radius $r > 0$ with $\|a\|^2 + r^2 = 1$; then $u \mapsto a + r u$ maps the unit sphere of $V$ into the unit sphere of $\mathbb R^d$. For a function $g$ from the unit sphere of $\mathbb R^d$ to $[0, \infty]$, not necessarily measurable, the lower mean of $g$ for the test is the lower integral of $u \mapsto g(a + r u)$ against spherical volume on the unit sphere of $V$ divided by its total mass (zero when $n = 0$). The radius-weighted functional of $g$ is the supremum in $[0, \infty]$, over all affine subsphere tests of dimension $n$, of $r^{d/16}$ times the lower mean of $g$ for the test, with real division in the exponent; the empty supremum is $0$.

## Remarks

The source's claims beyond the statement above. Other pages state them as follows.

- The lower mean is the lower integral of $g$ against the affine test measure on the ambient sphere ([lower mean as a lower integral](../lower-mean-eq-lintegral-law.md)), whose mass on a measurable set is the ratio of the spherical volume of its inverse image to the total spherical volume, zero when the latter is zero ([mass of an affine test event](../law-apply.md)).
- The law of the rows gives a rectangle the product of its standard Gaussian masses ([Gaussian row rectangles](../rows-law-pi.md)). A fixed-horizon stream starts at its initial state law ([execution at time zero](../run-zero-2.md)), feeds row $i$, labelled by the exact inner product, into the transition at time $i + 1$ ([execution of an available row](../run-succ-2.md)), and takes no transition from the horizon on ([execution after the horizon](../run-succ-of-le-2.md)). On a finite state type with measurable singletons its output law gives a measurable event the sum of the statewise masses weighted by the terminal state probabilities ([terminal output law](../output-law-apply.md)).
- The suffix rule starts at the specified point mass ([suffix initial distribution](../suffix-initial.md)), uses the original transition at time offset plus local time ([suffix transition](../suffix-transition.md)), and keeps the output measure at each state ([suffix output](../suffix-output.md)). Unit concentration means that at each state the output law has mass one on the unit-norm set ([unit concentration](../unit-concentrated-iff.md)).

## Sources

- [Pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L10-L97)
- [Pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L125-L184)
- [Pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L237-L322)
- [Pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L386-L423)
