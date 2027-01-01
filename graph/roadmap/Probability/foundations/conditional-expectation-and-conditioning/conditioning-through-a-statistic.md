# Conditioning on a statistic through which the kernel factors

Let $P$ be an s-finite measure on a measurable space $\Omega$, let
$Z:\Omega\to S$ and $Y:\Omega\to E$ be functions into measurable spaces,
and let $f:S\to F$ be measurable, with $F$ a measurable space. Let $K$
be an s-finite kernel from $F$ to $E$. Here s-finite means a countable
sum of finite measures or of kernels with uniformly bounded finite mass,
respectively.

Suppose $Y$ has [conditional law](conditional-law-by-joint-measure.md)
$z\mapsto K(f(z),\cdot)$ given $Z$ under $P$: the pair $(Z,Y)$ is
$P$-almost everywhere measurable and its law is the composition-product
of the law of $Z$ with this kernel. Then $Y$ has conditional law $K$
given $f(Z)$ under $P$. That is, $(f(Z),Y)$ is also $P$-almost everywhere
measurable, and its image measure satisfies

$$P_{(f(Z),Y)}=P_{f(Z)}\otimes K.$$

## Sources

- Mathlib, [`ProbabilityTheory.HasCondDistrib.comp_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/HasCondDistrib.lean#L88-L103), with the s-finiteness assumptions on line 64.
