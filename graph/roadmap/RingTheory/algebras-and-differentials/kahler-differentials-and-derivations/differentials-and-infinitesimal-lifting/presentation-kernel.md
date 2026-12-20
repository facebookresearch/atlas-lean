# The presentation kernel and the first naive cotangent homology

Let $R\to A$ be a map of commutative rings and let $(a_i)_{i\in J}$
generate $A$ as an $R$-algebra. Put $P=R[X_i\mid i\in J]$, with
$X_i\mapsto a_i$, and $I=\ker(P\to A)$. Write $K(P)$ for the kernel of

$$
I/I^2\longrightarrow A\otimes_P\Omega_{P/R},\qquad
x+I^2\longmapsto 1\otimes dx.
$$

There is an $A$-linear isomorphism from $K(P)$ to the first homology of
the naive cotangent complex, defined as $K(R[X_a\mid a\in A])$ using the
presentation $X_a\mapsto a$. The family need not be finite; it may be
empty if $R\to A$ is surjective. This compares presentation kernels, not
complexes in all degrees.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/RingTheory/Extension/Cotangent/Basic.lean:59–65,331,532–535,544,576–578`, `Algebra.Extension.cotangentComplex`, `Algebra.H1Cotangent` and `Algebra.Generators.equivH1Cotangent`.
