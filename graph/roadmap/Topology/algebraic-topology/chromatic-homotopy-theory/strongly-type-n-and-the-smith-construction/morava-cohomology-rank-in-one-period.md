# Counting the rank of Morava cohomology over one period

Let $p$ be an odd prime, $n>0$ an integer and $d=2(p^n-1)$. Suppose $X$ is a finite CW complex based at a vertex and its reduced mod-$p$ cohomology vanishes outside an integer interval $[a,b]$ with $0\le a\le b$ and $b-a\le d$. Use the cohomological grading $K(n)^*=\mathbb F_p[v_n^{\pm1}]$ with $|v_n|=-d$.

For every integer $q$,

$$
\dim_{\mathbb F_p}\widetilde K(n)^q(X)
=\sum_{\substack{a\le s\le b\\s\equiv q\pmod d}}
\dim_{\mathbb F_p}\widetilde H^s(X;\mathbb F_p).
$$

Consequently the graded rank over $K(n)^*$, counting each homogeneous basis element once, is the sum of these dimensions on the left for $0\le q<d$, hence the total reduced mod-$p$ dimension. When $b-a=d$ both endpoints enter the same residue class.

## Depends on

- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Cohomology represented by a spectrum](../../stable-homotopy-theory/spectrum-cohomology.md)
- [Singular cohomology with coefficients](../../homology-cohomology/singular-cohomology-coefficients.md)
- [Morava K-theory](../morava-k-theory.md)

## Proof depends on

- [The reduced summand of the cohomological Atiyah–Hirzebruch sequence](basepoint-summand-in-the-cohomological-skeletal-sequence.md)
- [Convergence and extensions](../../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md)

## Expansion

Check the source for the cohomological sign of the periodicity degree. Separate the count in each residue class from any choice of splitting of the filtration.

## Sources

- D. C. Ravenel, *Nilpotence and Periodicity in Stable Homotopy Theory*, Annals of Mathematics Studies 128, Princeton University Press, 1992. The formulation here is derived from the linked results.
