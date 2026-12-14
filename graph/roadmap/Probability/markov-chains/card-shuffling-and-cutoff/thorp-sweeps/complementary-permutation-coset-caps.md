# Complementary permutation coset caps

Let $X$ be a finite set partitioned into $b>0$ nonempty blocks $M_i$, and put $G=\operatorname{Sym}(X)$. The block subgroup $H_i$ consists of the permutations that fix every point outside $M_i$. For $f:G\to\mathbb R$ and $B\in\mathbb R$, the left-coset cap on $H_i$ is the condition

$$
\sum_{h\in H_i} f(gh)\le \frac{B}{[G:H_i]}\qquad(g\in G).
$$

The mass of $f$ is $\sum_g f(g)$. For a unitary complex representation $\rho$ on a finite-dimensional inner-product space, use the unnormalized Fourier operator $\widehat f(\rho)=\sum_g f(g)\rho(g)$.

Index the complex irreducibles of $S_n$ by the isotypic components of its left regular representation. For each index $\lambda$, take $d_\lambda$ to be the dimension of one simple summand of that component, not the dimension of the component itself. For $u>0$ set

$$
C(u)=\sup_{n\ge 1}\sum_\lambda d_\lambda^{-u},
$$

with the supremum read as the totalized real supremum. Boundedness of the set in this supremum is not part of the definition.

The cap permits signed weights and imposes no mass-one condition. The choice of a simple summand supplies the degree in the displayed sum; the construction does not use the dimension of the whole isotypic component. These conventions specify the data, not a Fourier-norm bound.

The partition hypotheses specify the source model. The construction takes a stabilizer separately for each block, including an empty one; it does not require the blocks to be disjoint or to cover the label set. If there are no blocks there are no caps to define, and the mass, Fourier and degree conventions still make sense.

## Sources

- [`OAI.PartialPermutation` model definitions and finite comparison statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/RepresentationTheory/PartialPermutation/Model.lean#L9-L108).
- [Challenge statement with the same model and hypotheses](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/PartialPermutation.lean#L9-L111). The challenge leaves the theorem body blank; the [checked solution](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/RepresentationTheory/PartialPermutation/Main.lean#L11-L51) is separate.
