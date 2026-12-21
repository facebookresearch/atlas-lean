# The coefficient test for a strongly transcendental element

Let $R$ and $S$ be commutative rings with identity, with an $R$-algebra structure on $S$ given by $\iota:R\to S$. An element $x\in S$ is **strongly transcendental over $R$ in $S$** if, for every $u\in S$ and every polynomial $p(T)=\sum_i a_iT^i$ over $R$, one has

$$u\sum_i\iota(a_i)x^i=0\quad\Longrightarrow\quad u\,\iota(a_i)=0\quad\text{for every }i.$$

The coefficient equations take place in $S$. Neither injectivity of $\iota$ nor cancellation of $u$ is assumed.

## Sources

- M. E. Alonso, T. Coquand and H. Lombardi, [*Revisiting Zariski Main Theorem from a constructive point of view*](https://arxiv.org/pdf/1602.00597v1), *Journal of Algebra* **406** (2014), 46–68; locators in the corrected arXiv:1602.00597v1 (2016): §2.2, p. 6, definition and the observation about the images of the coefficients.
- The Stacks Project, *Algebra*, §10.123, [Definition 10.123.7, Tag 00PZ](https://stacks.math.columbia.edu/tag/00PZ), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, for the formulation when the base ring is a subring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsStronglyTranscendental](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/StronglyTranscendental.lean#L38 "IsStronglyTranscendental").
