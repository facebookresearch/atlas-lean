# Congruence preservation by divided powers

Let $I$ and $K$ be ideals of a commutative ring $A$ with identity, and suppose $\gamma$ is a divided-power structure on $I$. The intersection $K\cap I$ is a divided-power subideal of $(I,\gamma)$ if and only if, for every $n\geq0$ and all $x,y\in I$,

$$
x-y\in K\quad\Longrightarrow\quad\gamma_n(x)-\gamma_n(y)\in K.
$$

## Sources

- The Stacks Project, *Divided Power Algebra*, [Lemma 23.4.3 (Tag 07H2)](https://stacks.math.columbia.edu/tag/07H2), revision 58aa52616ac4dd2abbe09658e4f090f126371076, part (2) and the proof of (a) implies (b), where congruence within the ideal makes the quotient operation well defined; the declaration expresses the test for all natural indices.
- Mathlib: [DividedPowers.isSubDPIdeal_inf_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/DividedPowers/SubDPIdeal.lean#L135 "DividedPowers.isSubDPIdeal_inf_iff").
