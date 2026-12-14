# Alon–Roichman logarithmic moment bound

Fix constants $b,c>0$. For the random Cayley graph of the [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md), let $G$ have order $n$, let $k=c\log_2 n$ be the number of generators, and choose positive integral moments $m$ with

$$
2m\sim \frac{\ln n}{b}
\qquad (n\to\infty).
$$

Let $|\mu_1^*|$ denote the largest absolute eigenvalue of the normalized adjacency matrix on the orthogonal complement of the constant vector. Then

$$
E(|\mu_1^*|)
\le
(1+o(1))
\left[
e^b\left(\frac{\ln 4}{cb}\right)^{1/2}
+
e^{-b}
\right].
$$

Here $\ln$ is the natural logarithm, $\log_2$ is the base-two logarithm, $e$ is the base of the natural exponential, $\sim$ means that the ratio tends to $1$, and $o(1)$ tends to $0$ for fixed $b,c$.

## Depends on

- [Spectral expander](../../../GraphTheory/graph-families-and-operations/expander-graphs/is-spectral-expander.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md)
- [Alon–Roichman trace-method reduction](alon-roichman-trace-method-reduction.md)
- [Alon–Roichman closed-walk probability bound](alon-roichman-closed-walk-probability-bound.md)
- [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md)
- [Free group](../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)

## Proof depends on

- [Alon–Roichman trace-method reduction](alon-roichman-trace-method-reduction.md)
- [Alon–Roichman closed-walk probability bound](alon-roichman-closed-walk-probability-bound.md)
- The root estimates and asymptotic substitution $2m\sim \ln n/b$ at the end of Section 2.1.

## Expansion

Resolve the identity-sequence Fact cited as [BS] or [Lu], Section 4.5, and the other open dependencies of the closed-walk bound. State the source's root estimates separately, and justify any rounded generator formulation. This asymptotic estimate does not give an explicit constant valid for every finite $n$.

## Remarks

The source's claims beyond the statement above.

> For every fixed $1 > \delta > 0$ one can obviously choose $b$ and $c$ so that the last quantity is smaller than $1 - \delta$.

Alon–Roichman, Section 2.1, end of the proof of Theorem 1 (open copy, printed p. 5).

> In particular, if $\delta < 1 - \frac{1}{e}$ then $b = 1$ and $c \ge (1 + o(1)) 2e^4 \ln 2/[(1 - \delta)e - 1]^2$ imply $E|\mu^*_1| \le 1 - \delta$.

Alon–Roichman, Section 2.1, end of the proof of Theorem 1 (open copy, printed p. 5).

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Section 2.1, end of the proof of Theorem 1, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203). Open copy: the authors' posted version, [exp1.pdf](https://www.tau.ac.il/~nogaa/PDFS/exp1.pdf); page numbers marked "open copy, printed p." refer to it.
