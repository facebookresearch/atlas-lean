# Interior balls in GPT state and effect spaces

Let $d \ge 0$ be an integer and $(\mathcal{S}, \mathcal{E})$ a [single-party GPT](generalized-probabilistic-theories.md) on $\mathbb{R}^{d+1}$ whose state and effect cones are full-dimensional. Choose coordinates with unit effect $u = (1, 0, \dots, 0)^\top$ and normalized states $\omega(v) = (1, v)^\top$ for $v \in \mathbb{R}^d$. Let $\|\cdot\|$ be the Euclidean norm and $\Sigma_{a,\epsilon} = \{a\,(1, v) : v \in \mathbb{R}^d,\ \|v\| \le \epsilon\}$ for $a > 0$ and $\epsilon > 0$.

Then there exist $v_* \in \mathbb{R}^d$ and $\epsilon, \epsilon' > 0$ with $\{(1, v_* + x) : x \in \mathbb{R}^d,\ \|x\| \le \epsilon\} \subseteq \mathcal{S}$ and $\Sigma_{1/2,\epsilon'} \subseteq \mathcal{E}$. If every $\omega(v) = (1, v)^\top \in \mathcal{S}$ also satisfies $\omega^-(v) = (1, -v)^\top \in \mathcal{S}$, equivalently if $J = \begin{pmatrix} 1 & 0 \\ 0 & -\mathbb{I} \end{pmatrix}$ with $\mathbb{I}$ the $d \times d$ identity preserves $\mathcal{S}$, then the state inclusion holds with $v_* = 0$, i.e. $\Sigma_{1,\epsilon} \subseteq \mathcal{S}$ for some $\epsilon > 0$.

## Depends on

- [Generalized probabilistic theories and consistency of transformations](generalized-probabilistic-theories.md)

## Proof depends on

None.

## Expansion

- Prove that a [convex](../../../Geometry/convex-geometry/convex-set.md) subset of $\mathbb{R}^n$ that is contained in no affine hyperplane has nonempty interior (used without proof in Massar, 2026, proof of Lemma 2).

## Sources

- Serge Massar, "Undecidability of consistency of generalized probabilistic theories", *Physical Review A* 114(4):042201, 2026, doi:[10.1103/42zl-6wmw](https://doi.org/10.1103/42zl-6wmw). Numbering of the version read, arXiv:2603.07002v4: Lemma 2.
