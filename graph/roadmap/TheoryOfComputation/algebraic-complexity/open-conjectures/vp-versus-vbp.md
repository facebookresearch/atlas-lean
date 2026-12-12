# VP vs. VBP (Arithmetic Circuits vs. Algebraic Branching Programs)

It is open whether every polynomial family with polynomial-size arithmetic circuits and polynomially bounded degree also has polynomial-size algebraic branching programs, that is, whether $\mathsf{VP} = \mathsf{VBP}$; equivalently, whether the determinant is complete for $\mathsf{VP}$. The separation is conjectured.

Fix a field $F$ and the classes $\mathsf{VBP}_F \subseteq \mathsf{VP}_F$ of the page on [Valiant's conjecture](../valiant-s-vp-versus-vnp-conjecture.md): $\mathsf{VP}_F$ consists of families $(f_n)$ computed by multiplicatively disjoint circuits of size polynomial in $n$, which bounds $\deg f_n$ polynomially, and $\mathsf{VBP}_F$ of families computed by weakly skew circuits of polynomial size. By Malod and Portier, $\mathsf{VBP}_F$ is also the class of families computed by algebraic branching programs of polynomial size (layered directed acyclic graphs with edges labeled by affine linear forms, computing the sum over source-sink paths of the products of labels), and by Toda and by Malod and Portier the determinant family is $\mathsf{VBP}_F$-complete under p-projections.

**Question.** Is $\mathsf{VBP}_F = \mathsf{VP}_F$? Equivalently, is every family in $\mathsf{VP}_F$ a p-projection of $(\det_n)$? The conjecture is $\mathsf{VBP}_F \ne \mathsf{VP}_F$ for every field $F$.

The classes are nonuniform and use p-projections as reductions; the question is open over every field, in particular over $\mathbb{Q}$, $\mathbb{C}$ and finite fields.

## Depends on

- [Valiant's VP versus VNP conjecture](../valiant-s-vp-versus-vnp-conjecture.md)

## Proof depends on

None.

## What would settle it

A separation is a family in $\mathsf{VP}_F$ with a superpolynomial lower bound on its algebraic branching program size (equivalently on its determinantal complexity). Equality would follow from polynomial-size branching programs for any $\mathsf{VP}$-complete family under p-projections. Since $\mathsf{VBP} \ne \mathsf{VNP}$ is implied by $\mathsf{VP} \ne \mathsf{VNP}$, a separation of $\mathsf{VBP}$ from $\mathsf{VP}$ would not settle Valiant's conjecture.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. The Valiant-Skyum-Berkowitz-Rackoff depth reduction ([page](../depth-reduction-and-chasms/vsbr-depth-reduction.md)) gives every $\mathsf{VP}$ family formulas, and so branching programs, of size $n^{O(\log n)}$, so $\mathsf{VBP} \subseteq \mathsf{VP}$ is at most a quasipolynomial gap. The analogous question $\mathsf{VF} = \mathsf{VBP}$, for formulas, is also open.

## Sources

- G. Malod, N. Portier, "Characterizing Valiant's algebraic complexity classes", *Journal of Complexity* 24(1) (2008), [doi:10.1016/j.jco.2006.09.006](https://doi.org/10.1016/j.jco.2006.09.006).
- P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*, Algorithms and Computation in Mathematics 7, Springer (2000), [doi:10.1007/978-3-662-04179-6](https://doi.org/10.1007/978-3-662-04179-6).
- M. Mahajan, "Algebraic complexity classes", in *Perspectives in Computational Complexity*, Birkhäuser (2014); arXiv:1307.3863v2.
- A. Shpilka, A. Yehudayoff, "Arithmetic circuits: a survey of recent results and open questions", *Foundations and Trends in Theoretical Computer Science* 5(3-4) (2010) 207-388, [doi:10.1561/0400000039](https://doi.org/10.1561/0400000039).
