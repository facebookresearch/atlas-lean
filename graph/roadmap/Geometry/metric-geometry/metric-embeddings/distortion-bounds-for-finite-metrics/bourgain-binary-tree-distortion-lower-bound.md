# Bourgain's distortion lower bound for complete binary trees

The complete binary tree of depth k needs distortion of order the square root of log k to embed into Hilbert space, and uniformly bounded distortion for all these trees characterizes non-superreflexive Banach spaces.

**Theorem (Bourgain, 1986).** For metric spaces $(X, d_X)$ and $(Y, d_Y)$ with $|X| \ge 2$, an injective map $f : X \to Y$ has *distortion* $\sup_{x \ne y} \frac{d_Y(f(x), f(y))}{d_X(x, y)} \cdot \sup_{x \ne y} \frac{d_X(x, y)}{d_Y(f(x), f(y))}$, and $c_Y(X)$ denotes the least distortion of an embedding of $X$ into $Y$; by convention every map from a space with at most one point has distortion $1$. For an integer $k \ge 1$ let $B_k$ be the complete binary tree of depth $k$: its vertices are the binary strings of length at most $k$ (the empty string is the root), each string $w$ of length less than $k$ is joined to $w0$ and $w1$, and the metric is the shortest-path distance with unit edge lengths; $B_k$ has $2^{k+1} - 1$ vertices. For a Banach space $Z$ write $c_Z(B_k) = \infty$ if no injective map exists. There is an absolute constant $c > 0$ such that $c_{\ell_2}(B_k) \ge c \sqrt{\log k}$ for all $k \ge 2$; hence, with $n = 2^{k+1} - 1$, these $n$-point tree metrics have Euclidean distortion at least $c' \sqrt{\log \log n}$ for an absolute constant $c' > 0$. Moreover, for every Banach space $Z \ne \{0\}$ the following are equivalent: (i) $\sup_{k \ge 1} c_Z(B_k) < \infty$; (ii) $Z$ is not superreflexive, equivalently (by Enflo's renorming theorem) $Z$ admits no equivalent uniformly convex norm.

## Expansion

Lower bound: for uniformly convex $Z$ with modulus of convexity of power type $2$ (in particular $\ell_2$), consider a non-contracting embedding $f$ of $B_k$ with Lipschitz constant $D$. Bourgain shows that, along many root-to-leaf paths and their branchings, $f$ maps some *fork* (a path segment together with two branches of equal length leaving its endpoint) almost isometrically onto nearly collinear configurations at some scale; uniform convexity forbids the two branches from both being nearly collinear with the stem while staying far apart, so each of about $\log k$ dyadic scales forces a definite loss, and summing the squared losses gives $D \ge c\sqrt{\log k}$. The $n$-point form follows from $\log k \ge c'' \log\log n$ for $k \ge 2$.

Characterization: if $Z$ is superreflexive it has an equivalent uniformly convex norm (Enflo), and indeed one of power type $q < \infty$ (Pisier), and the same fork argument shows $c_Z(B_k) \to \infty$. If $Z$ is not superreflexive, James's characterization provides, for every $k$, finite trees of vectors in $Z$ with uniformly separated and bounded increments, from which Bourgain constructs embeddings of $B_k$ with distortion bounded independently of $k$.

Key unstated prerequisites needed before this node is ready for formalization:

- Uniform convexity, its modulus and power type (Enflo's renorming and Pisier's theorem)
- James's characterization of superreflexivity by finite trees of vectors
- Forks in binary trees and the multiscale argument giving $\sqrt{\log k}$
- Distortion of tree metrics, with depth $k \ge 2$ and labelled vertices

## Depends on

- [Distortion of a metric embedding and the Euclidean dimension-reduction function](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/bi-lipschitz-distortion-of-metric-embeddings.md)
- [Tree metrics satisfy the four-point condition](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/four-point-condition-2.md)
- [Bourgain's $O(\log n)$-distortion metric embedding into $\ell_2$](../bourgain-metric-embedding/bourgain-metric-embedding-l2.md)

## Proof depends on

- [Distortion of a metric embedding and the Euclidean dimension-reduction function](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/bi-lipschitz-distortion-of-metric-embeddings.md)
- [Tree metrics satisfy the four-point condition](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/four-point-condition-2.md)
- [Bourgain's $O(\log n)$-distortion metric embedding into $\ell_2$](../bourgain-metric-embedding/bourgain-metric-embedding-l2.md)

## Sources

- J. Bourgain, "The metrical interpretation of superreflexivity in Banach spaces", *Israel Journal of Mathematics* 56(2) (1986), 222–230, [https://doi.org/10.1007/bf02766125](https://doi.org/10.1007/bf02766125) (main theorems on the distortion of binary trees and the characterization of superreflexivity).
