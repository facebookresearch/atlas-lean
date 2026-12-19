# Nontrivial singular value of the bipartite walk

Let $L$, $R$ and $I$ be finite types of
left vertices, right vertices and ports, and let $B : L \times I \to R \times I$ be a bijection
between left and right darts. The walk $W$ sends a function $f$ on $R$ to the function on $L$
whose value at $x$ is the average of $f$ over the right endpoints of the darts $B(x, i)$,
$i \in I$, with multiplicity. An empty average is taken as zero, so with no ports $W$ is the
zero map, even when $L$ and $R$ have different sizes. Using the root-mean-square norm on each
side (an empty mean is zero), the normalized nontrivial singular value $\sigma_2$ is the
infimum of the reals $c \ge 0$ with $\|Wf\| \le c\,\|f\|$ for every function $f$ of mean zero
on $R$: the norm of $W$ on mean-zero functions. With no ports, or when the only mean-zero
function is $0$ (when $R$ has at most one element), every $c \ge 0$ qualifies and
$\sigma_2 = 0$, although a literal second singular value need not exist.

## Sources

- [S. De Winter, J. Schillewaert and J. Verstraete, *Large incidence-free sets in geometries* (§3.2, Lemma 8 and its proof, pp. 7-8)](<https://www.combinatorics.org/ojs/index.php/eljc/article/view/v19i4p24>) use the unnormalized adjacency eigenvalues of a biregular bipartite graph; the dart-bijection formulation with the normalized walk is an adaptation, this definition's convention.
- [S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications* (§2.3, p. 453; §2.4, pp. 454-455)](<https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/HLW06/hlw06.pdf>) list the adjacency eigenvalues of one $d$-regular graph with multiplicity as $d = \lambda_1 \ge \lambda_2 \ge \cdots \ge \lambda_n$, with the constant eigenvector for $\lambda_1$, and define $\lambda(G) = \max(|\lambda_2|, |\lambda_n|)$ and the normalized value $\lambda(G)/d$. Only $\lambda_1$ is removed, once, so a repeated eigenvalue $d$ still counts in $\lambda(G)$. The bipartite singular-value form above is an adaptation of this definition, this definition's convention.
- [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (web draft of 8 January 2007, §7.A.1, Definition 7.25, p. 135)](<https://theory.cs.princeton.edu/complexity/book.pdf>) define, for one regular graph, $\lambda(G)$ as the largest norm of the normalized adjacency matrix applied to a unit vector orthogonal to the uniform distribution. The bipartite singular-value form above is an adaptation of this definition, this definition's convention.
