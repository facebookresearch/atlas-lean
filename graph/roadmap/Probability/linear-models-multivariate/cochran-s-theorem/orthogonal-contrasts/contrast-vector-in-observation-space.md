# Vector of a contrast in the space of observations

Consider a one-way layout with $g \ge 1$ groups, in which group $i$ has $n_i \ge 1$ responses, $N = n_1 + \dots + n_g$, and the response vector $y = (y_{ij}) \in \mathbb R^N$ is indexed by the pairs $(i, j)$ with $1 \le i \le g$ and $1 \le j \le n_i$. Give $\mathbb R^N$ the [inner product](../../../../Analysis/hilbert-spaces/hilbert-direct-sum-finite.md) $\langle s, t\rangle = \sum_{i,j} s_{ij}t_{ij}$, with norm $\|t\| = \langle t, t\rangle^{1/2}$. Let $M \subseteq \mathbb R^N$ be the [subspace](../../../../Algebra/modules/submodule.md) of the vectors that are constant within each group ($t_{ij} = t_{ik}$ for all $i, j, k$), $Y$ the [orthogonal projection](../../../../Analysis/hilbert-spaces/of-complete-space.md) of $y$ onto $M$, which is finite-dimensional and so [complete](../../../../Topology/topological-modules/complete-of-finite-dimensional.md), and $\mathbf 1 \in \mathbb R^N$ the vector whose entries are all $1$. For a [contrast](contrast.md) $w = (w_1, \dots, w_g)$, let $t(w) \in \mathbb R^N$ be the vector with entries $t(w)_{ij} = w_i/n_i$. Then:

- $t(w) \in M$ and $\langle t(w), \mathbf 1\rangle = 0$;
- $\langle t(w), t(w^\star)\rangle = \sum_{i=1}^g w_iw^\star_i/n_i$ for every contrast $w^\star$.

In particular $\|t(w)\|^2 = \sum_i w_i^2/n_i$, so $t(w) \ne 0$ when $w \ne 0$, and two contrasts are [orthogonal](orthogonal-contrasts.md) exactly when their vectors are orthogonal in $\mathbb R^N$. For $w \ne 0$ the [sum of squares](contrast-sum-of-squares.md) of $w$ is

$$SS_w = \frac{\langle t(w), Y\rangle^2}{\|t(w)\|^2} = \frac{\langle t(w), y\rangle^2}{\|t(w)\|^2}.$$

## Remarks

The source's claims beyond the statement above. "Every contrast determines a model $C(t)$, and we may compute a sum of squares for this model via $SS(t) = (t'Y)^2/t't$" (App. A.7, p. 578); "The sum of squares for a contrast is the sum of squares for $C(t)$, the model subspace spanned by the contrast." (App. A.8, p. 579).

## Depends on

- [Contrast in group means](contrast.md)
- [Orthogonal contrasts](orthogonal-contrasts.md)
- [Sum of squares of a contrast](contrast-sum-of-squares.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../../../Analysis/hilbert-spaces/hilbert-direct-sum-finite.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Finite-dimensional subspaces are complete](../../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [A complete subspace has an orthogonal projection](../../../../Analysis/hilbert-spaces/of-complete-space.md)

## Proof depends on

- [A complete subspace has an orthogonal projection](../../../../Analysis/hilbert-spaces/of-complete-space.md): $y - Y$ is orthogonal to $t(w) \in M$, so $\langle t(w), Y\rangle = \langle t(w), y\rangle$.

## Sources

- Gary W. Oehlert, [*A First Course in Design and Analysis of Experiments*](https://users.stat.umn.edu/~gary/book/fcdae.pdf#page=596), W. H. Freeman, 2000, App. A.6, pp. 576–578 (the vectors $t \in M$, with common value $s_i$ on group $i$, the coefficients $n_is_i$ of the estimable function they give, and $h'b = t'Xb = t'Y$, p. 576), App. A.7, pp. 578–579 (contrasts as the $t \in M$ with $t'\mathbf 1 = 0$, their coefficients $w_i$, orthogonality, $SS(t) = (t'Y)^2/t't$, and $t'y = h'b$, p. 579), and App. A.8, p. 579 (the sum of squares for a contrast is the sum of squares for $C(t)$); read in the author's 2010 PDF, whose page numbers are used.
