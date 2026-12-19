# Two unipotent matrices freely generate a free subgroup of SL(2, ℤ)

The homomorphism $\rho$ from the [free group](../../../../GroupTheory/free-groups/free-group.md) $F(\{a, b\})$ to $\mathrm{SL}(2, \mathbb{Z})$ with

$$\rho(a) = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}, \qquad \rho(b) = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$$

is injective: the two matrices freely generate a free subgroup of rank $2$ of $\mathrm{SL}(2, \mathbb{Z})$.

## Depends on

- [Free group](../../../../GroupTheory/free-groups/free-group.md)

## Proof depends on

- [Ping-pong lemma](ping-pong-lemma.md)

## Proof sketch

Let $\mathrm{SL}(2, \mathbb{Z})$ act on $\mathbb{R}^2$ and let $A = \{(x, y) : |x| > |y|\}$ and $B = \{(x, y) : |x| < |y|\}$. For $m \ne 0$ and $(x, y) \in B$, $\rho(a)^m (x, y) = (x + 2my, y)$ with $|x + 2my| \ge 2|y| - |x| > |y|$, so $\rho(a)^m B \subseteq A$, and likewise $\rho(b)^m A \subseteq B$. The [Ping-pong lemma](ping-pong-lemma.md) applies.

## Related topics

- [Free points in the complex plane](../../../../GroupTheory/linear-groups/subgroups-of-linear-groups/free-subgroups-of-linear-groups/is-free-point.md): in its terms, $2$ is a free point.

## Sources

- C. Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), <https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf>: Section 3.4.1, Example 3.4.1 (a free subgroup of $\mathrm{SL}(2, \mathbb{Z})$), pp. 75–76.
