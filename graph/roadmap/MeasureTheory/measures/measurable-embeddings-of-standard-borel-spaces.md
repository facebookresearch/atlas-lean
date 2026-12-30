# Measurable injections from standard Borel spaces into countably separated spaces are measurable embeddings

Let $X$ and $Y$ be measurable spaces. Suppose $X$ is standard Borel, meaning that its σ-algebra is the Borel σ-algebra of some Polish topology on $X$. Suppose $Y$ is countably separated: there is a countable family of measurable sets in $Y$ such that for any two distinct points, some member contains exactly one of them.

If $f : X \to Y$ is measurable and injective, then $f$ is a measurable embedding: it is injective and measurable, and $f(A)$ is measurable in $Y$ for every measurable $A \subseteq X$. The statement allows $X$ to be empty.

## Sources

- Mathlib, [`Measurable.measurableEmbedding`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L883-L889) in `Mathlib.MeasureTheory.Constructions.Polish.Basic`.
