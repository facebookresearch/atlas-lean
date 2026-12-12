# Characterization of impossibility domains

Let $m \ge 1$ and let $X \subseteq \{0, 1\}^m$ be non-degenerate. For a finite non-empty society $N$, an *aggregator* is a map $f : X^N \to X$. It is *independent of irrelevant alternatives* (IIA) if for every issue $j$ and profiles $x, y \in X^N$ with $x^i_j = y^i_j$ for all $i \in N$ one has $f(x)_j = f(y)_j$; *Paretian* if $f(x) = z$ whenever $x^i = z$ for every $i \in N$; and *dictatorial* if there is $d \in N$ with $f(x) = x^d$ for every $x \in X^N$. $X$ is an *impossibility domain* if for every finite non-empty society $N$, every IIA and Paretian aggregator $f : X^N \to X$ is dictatorial.

Then $X$ is an impossibility domain if and only if $X$ is totally blocked and $X$ is not an affine subspace of $\{0, 1\}^m$, regarded as a vector space over the two-element field $\mathbb{F}_2$.

Here an *affine subspace* of $\{0, 1\}^m$ is a set of the form $L + w = \{x + w : x \in L\}$ for a linear subspace $L$ of $\mathbb{F}_2^m$ and a vector $w$, addition being coordinatewise modulo $2$.

## Depends on

- [Totally blocked feasible sets](totally-blocked-feasible-set.md)

## Proof depends on

None beyond the statement prerequisites; the source's proof (Section 3, Claims 3.1 to 3.7) is self-contained, as its authors note, apart from its own Proposition 2.1 on affine subspaces of $\{0, 1\}^m$, which it proves in Section 2.

## Sources

- E. Dokow and R. Holzman, "Aggregation of binary evaluations", *Journal of Economic Theory* 145(2) (2010), 495–511, <https://doi.org/10.1016/j.jet.2007.10.004>; published version, on R. Holzman's Technion page: <https://holzman.net.technion.ac.il/files/2012/09/jetagg.pdf>. Theorem 2.2, with the definitions of Section 2.
