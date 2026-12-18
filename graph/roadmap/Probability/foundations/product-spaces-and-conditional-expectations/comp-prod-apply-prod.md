# Mass of a rectangle under a measure and a kernel

Let $U$ and $V$ be measurable spaces. Let $\mu$ be an s-finite measure
on $U$, that is, a countable sum of finite measures. Let $K$ be an
s-finite kernel from $U$ to $V$: it assigns a measure $K(u,\cdot)$ to
each $u\in U$, with $u\mapsto K(u,B)$ measurable for every measurable
$B\subseteq V$, and is a countable sum of kernels each having a finite
bound on its total mass uniform in $u$.

Write $\mu\otimes K$ for the composition-product on $U\times V$. It
assigns to each measurable set $D$ the integral with respect to $\mu$ of
$u\mapsto K(u,\{v\in V:(u,v)\in D\})$.
For every measurable $A\subseteq U$ and $B\subseteq V$,

$$
(\mu\otimes K)(A\times B)=\int_A K(u,B)\,\mu(du).
$$

The integral is nonnegative and may be infinite.

## Sources

- [Mathlib, `MeasureTheory.Measure.compProd_apply` and `MeasureTheory.Measure.compProd_apply_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/MeasureCompProd.lean#L60-L71).
