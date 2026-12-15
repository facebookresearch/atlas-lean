# Rows of the Knuth–Robinson–Schensted two-line array

Let $\Sigma$ be a nonempty standard bitableau whose common shape has $k$ boxes. The Knuth–Robinson–Schensted deletion step takes one box off the shape and gives out a pair of numbers, the first from the left tableau and the second from the right one. Repeat it until the diagram is empty, and number backwards in time: write $\Sigma_i$ for the bitableau with $i$ boxes that occurs on the way, and $(\ell_i,r_i)$ for the pair given out when $\Sigma_i$ shrinks to $\Sigma_{i-1}$. Thus $\Sigma_k=\Sigma$, the pair $(\ell_k,r_k)$ comes out first and $(\ell_1,r_1)$ last. The two-line array lists these pairs by their index:

$$
\mathrm{KRS}(\Sigma)=\begin{pmatrix}\ell_1 & \ell_2 & \dots & \ell_k \\ r_1 & r_2 & \dots & r_k\end{pmatrix}.
$$

Then:

1. $\ell_i\le\ell_{i+1}$ for all $i$;
2. if $\ell_i=\ell_{i+1}$, then $r_i\ge r_{i+1}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Define standard bitableaux (Bruns and Conca, 2003, §4).
- Define the Knuth–Robinson–Schensted deletion step on a standard bitableau (Bruns and Conca, 2003, §4).
- Define the pivot position of a deletion step (Bruns and Conca, 2003, §4).
- Define the two-line array $\mathrm{KRS}(\Sigma)$ (Bruns and Conca, 2003, §4, Definition 4.4).
- Prove that the left tableau of $\Sigma_i$ is obtained from the left tableau of $\Sigma_{i+1}$ by removing one largest entry, equal to $\ell_{i+1}$ (Bruns and Conca, 2003, §4, Definition 4.3(1)–(2) and the paragraph after Definition 4.4).
- For equal upper entries, prove weak descent of output letters by reverse insertion, including pivots in the same column. (In a column of two boxes with equal left entries the lower box is deleted first, and its pivot is neither left of nor above the next one.)

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §4, Definitions 4.3 and 4.4 and properties (a) and (b) of the two-line array, with the paragraph proving them. Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.
