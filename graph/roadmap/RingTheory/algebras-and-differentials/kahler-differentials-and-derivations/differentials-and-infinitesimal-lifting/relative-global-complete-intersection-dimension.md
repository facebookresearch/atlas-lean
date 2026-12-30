# Dimension of a relative global complete intersection over a field

Let $k$ be a field and let $A$ be a nonzero $k$-algebra with presentation $A=k[x_1,\ldots,x_n]/(f_1,\ldots,f_c)$, where $n,c$ are nonnegative integers and the $f_j$ are polynomials in the displayed variables. Assume this presentation exhibits $k\to A$ as a relative global complete intersection: every nonempty fiber of $\operatorname{Spec} A\to\operatorname{Spec} k$ has Krull dimension $n-c$. Put $X=\operatorname{Spec} A$. Then

$$
\dim X=n-c\qquad\text{and}\qquad\dim_x X=n-c\quad\text{for every }x\in X.
$$

The nonzero hypothesis ensures that the fiber is nonempty. The formula uses a presentation witnessing the complete intersection condition, not an arbitrary list of generators for the defining ideal.

## Depends on

- [Finitely generated algebra](../../generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [Prime spectrum and residue fields of a ring](prime-spectrum-of-a-ring.md)
- [Krull dimension of a scheme at a point](krull-dimension-at-a-point.md)

## Proof depends on

- [Prime spectrum and residue fields of a ring](prime-spectrum-of-a-ring.md) (the correspondence of primes under localization)

## Proof

Since $\operatorname{Spec} k$ is a single point with residue field $k$, its only fiber is $X$ itself. Thus $\dim X=n-c$ by the assumption on the presentation. To pass from this global equality to the pointwise one, let $\mathfrak m$ be any maximal ideal of $A$ and let $\mathfrak n$ be its inverse image in $P=k[x_1,\ldots,x_n]$. This is a maximal ideal of $P$, so $P_{\mathfrak n}$ has dimension $n$ by Stacks Lemma 10.114.1. The ring $A_{\mathfrak m}$ is the quotient of $P_{\mathfrak n}$ by the images of the $c$ equations. Successive quotients by these elements of the maximal ideal drop dimension by at most $c$ in total (Stacks Lemma 10.60.13), giving $\dim A_{\mathfrak m}\geq n-c$. Localization embeds chains of primes in $A_{\mathfrak m}$ into chains in $A$, so $\dim A_{\mathfrak m}\leq\dim X=n-c$.

For the prime of $A$ corresponding to any $x\in X$, Stacks Lemma 10.114.5 identifies $\dim_x X$ with the minimum of $\dim A_{\mathfrak m}$ over the maximal ideals $\mathfrak m$ containing that prime. Each such dimension is $n-c$, as required.

## Sources

- The Stacks Project Authors, *The Stacks Project* (2026), Section 10.136, “Syntomic morphisms,” Definition 10.136.5, <https://stacks.math.columbia.edu/tag/00SK>.
- The Stacks Project Authors, *The Stacks Project* (2026), Section 10.135, “Local complete intersections,” Definition 10.135.1 and the paragraph immediately following it (dimension at maximal ideals and equidimensionality), <https://stacks.math.columbia.edu/tag/00S8>.
- The Stacks Project Authors, *The Stacks Project* (2026), Section 10.114, “Dimension of finite type algebras over fields,” Lemmas 10.114.1 and 10.114.5, <https://stacks.math.columbia.edu/tag/00OO>; and Lemma 10.60.13 (dimension after quotienting by one element), <https://stacks.math.columbia.edu/tag/00KW>.
