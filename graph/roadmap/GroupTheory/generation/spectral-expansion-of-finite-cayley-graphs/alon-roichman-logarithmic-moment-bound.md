# Alon–Roichman logarithmic moment bound

Fix constants $b,c>0$. For the random [Cayley graph](alon-roichman-closed-walk-probability-bound.md) of the [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md), let the [group](../../group-basics/group.md) $G$ have order $n$, let $k=c\log_2 n$ be the number of generators, and choose positive integral moments $m$ with

$$
2m\sim \frac{\ln n}{b}
\qquad (n\to\infty).
$$

Let $|\mu_1^*|$ denote the largest absolute [eigenvalue](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) of the normalized [adjacency matrix](alon-roichman-trace-method-reduction.md) on the orthogonal complement of the constant vector. Then the [expected value](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md) $E(|\mu_1^*|)$ over the random graph satisfies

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

## Depends on

- [Spectral expander](../../../GraphTheory/graph-families-and-operations/expander-graphs/is-spectral-expander.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md)
- [Alon–Roichman trace-method reduction](alon-roichman-trace-method-reduction.md)
- [Alon–Roichman closed-walk probability bound](alon-roichman-closed-walk-probability-bound.md)
- [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md)
- [Free group](../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Group](../../group-basics/group.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Alon–Roichman trace-method reduction](alon-roichman-trace-method-reduction.md)
- [Alon–Roichman closed-walk probability bound](alon-roichman-closed-walk-probability-bound.md)

## Expansion

Prove the root estimates $\Pr(A)^{1/(2m)}\le 2(2/k)^{\ln\ln(2m)/(2\ln(2m))}$ and $\Pr(B)^{1/(2m)}\le 2^{L/(2m)}(m/k)^{L/(4m)}$, with $A$, $B$ and $L$ from the [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md).

Prove that substituting $k=c\log_2 n$ and $2m\sim\ln n/b$ into $n^{1/(2m)}\left[2(2/k)^{\ln\ln(2m)/(2\ln(2m))}+2^{1-o(1)}(m/k)^{1/2-o(1)}\right]+(O(m/n))^{1/(2m)}$ yields the stated asymptotic bound.

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Section 2.1, end of the proof of Theorem 1, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203). Open copy: the authors' posted version, [exp1.pdf](https://www.tau.ac.il/~nogaa/PDFS/exp1.pdf); page numbers marked "open copy, printed p." refer to it.
