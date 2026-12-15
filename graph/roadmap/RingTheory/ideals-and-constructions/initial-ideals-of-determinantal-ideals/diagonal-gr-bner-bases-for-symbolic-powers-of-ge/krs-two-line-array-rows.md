# Rows of the Knuth–Robinson–Schensted two-line array

Let $\Sigma$ be a non-empty standard bitableau of shape $s_1,\dots,s_p$, let $k=s_1+\dots+s_p$, and let

$$
\mathrm{KRS}(\Sigma)=\begin{pmatrix}\ell_1 & \ell_2 & \dots & \ell_k \\ r_1 & r_2 & \dots & r_k\end{pmatrix}
$$

be the two-line array produced from $\Sigma_k=\Sigma$ by applying the Knuth–Robinson–Schensted deletion step to $\Sigma_i$ for $i=k,k-1,\dots,1$, each step producing the bitableau $\Sigma_{i-1}$ and the pair $(\ell_i,r_i)$. Then:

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
- Prove that if $\ell_i=\ell_{i+1}$, then the pivot position of the $(i+1)$th deletion step lies left of or above the pivot position of the $i$th deletion step (Bruns and Conca, 2003, §4).
- Prove that if the pivot position of the $(i+1)$th deletion step lies left of or above the pivot position of the $i$th deletion step, then the element pushed out by the $(i+1)$th step is not larger than the element pushed out by the $i$th step (Bruns and Conca, 2003, §4).

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §4, Definitions 4.3 and 4.4 and properties (a) and (b) of the two-line array, with the paragraph proving them. Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.
