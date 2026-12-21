# Unique correction of a standard étale root across a square-zero ideal

Let $R$ be a commutative ring with identity, $(f,g)$ a standard étale pair, $S$ a commutative unital $R$-algebra, and $I\subseteq S$ an ideal with $I^2=0$. Fix $x\in S$ and denote its image in $S/I$ by $\bar x$. Suppose $f(\bar x)=0$ and $g(\bar x)$ is a unit in $S/I$. Then there exists exactly one $\varepsilon\in I$ for which

$$
f(x+\varepsilon)=0\quad\text{and}\quad g(x+\varepsilon)\in S^\times.
$$

The correction and both conditions in the conclusion are in $S$.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.144.2(1), Tag 00UC](https://stacks.math.columbia.edu/tag/00UC), for étaleness of the localized monic presentation.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.150.1, Tag 00UQ](https://stacks.math.columbia.edu/tag/00UQ), for the square-zero lifting condition (Definition 10.150.1); the finite-presentation comparison is [Lemma 10.150.3](https://stacks.math.columbia.edu/tag/00UR). The pinned result describes the lift as a correction to a fixed representative.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [StandardEtalePair.existsUnique_hasMap_of_hasMap_quotient_of_sq_eq_bot](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/StandardEtale.lean#L147 "StandardEtalePair.existsUnique_hasMap_of_hasMap_quotient_of_sq_eq_bot").
