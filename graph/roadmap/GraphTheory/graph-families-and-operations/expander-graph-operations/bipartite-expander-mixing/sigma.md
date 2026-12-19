# Nontrivial singular value of the bipartite walk

For a bijection between the left and
right darts of a regular bipartite multigraph, let $W$ send a function on the right to its
average over neighbors on the left, with multiplicity. The normalized nontrivial singular value
$\sigma_2$ is the norm of $W$ on functions of mean zero, using the root-mean-square norm on
each side. At each left vertex, $Wf$ averages $f$ over the incident right endpoints, with
multiplicity. An empty average is taken as zero.

## Sources

- S. De Winter, J. Schillewaert and J. Verstraete, *Large incidence-free sets in geometries*, [§3.2, Lemma 8 and its proof, p. 7](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i4p24/pdf#page=7), use the unnormalized adjacency eigenvalues for bipartite graphs; the dart-bijection formulation uses the normalized walk.
- S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, [§2.4, pp. 454-455](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/HLW06/hlw06.pdf#page=16), define, for one $d$-regular graph, the largest absolute value $\lambda$ of an adjacency eigenvalue other than $d$, and the normalized value $\lambda/d$. The bipartite singular-value form above is this definition's convention.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of 8 January 2007, §7.A.1, [Definition 7.25, p. 135](https://theory.cs.princeton.edu/complexity/book.pdf#page=151), define, for one regular graph, $\lambda(G)$ as the largest norm of the normalized adjacency matrix applied to a unit vector orthogonal to the uniform distribution. The bipartite singular-value form above is this definition's convention.
