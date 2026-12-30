# The halving count equals the middle switch count

Let $m$ be a positive natural number, set $n=2m$ and $I_n=\{i\in\mathbb N:i<n\}$, and let $P:I_n\to\mathbb R^2$ be generic in the sense of [generic perturbation](generic-perturbation-preserves-planar-halving-count.md). Write $P(i)=(x_i,y_i)$. For $i<j$ in $I_n$, let $s_{ij}=(y_j-y_i)/(x_j-x_i)$, which is defined because the first coordinates are distinct. The count below the line through the pair is the number of labels $\ell\in I_n$ with $y_\ell-s_{ij}x_\ell<y_i-s_{ij}x_i$.

For a natural number $k$, let $S_k(P)$ be the number of pairs $i<j$ with $0<k<n$ and with exactly $k-1$ labels below their line. In particular, $S_k(P)=0$ if $k=0$ or $k\ge n$. If $H(P)$ denotes the planar halving-pair count, then

$$
H(P)=S_m(P).
$$

## Depends on

- [Planar halving-pair count](planar-halving-pair-count.md)
- [Generic perturbation preserves the planar halving count](generic-perturbation-preserves-planar-halving-count.md), for the genericity hypotheses.

## Proof depends on

- The factorization of the orientation determinant into the first-coordinate difference times the signed height difference, and the partition of the other labels into the two open sides.

## Expansion

Factor $D_P(i,j,\ell)=(x_j-x_i)\bigl((y_\ell-s_{ij}x_\ell)-(y_i-s_{ij}x_i)\bigr)$ to match the below and above counts with the two orientation side counts among the $2m-2$ remaining labels.

## Sources

- Derived here from the linked definitions; see also OpenAI, *Power savings for planar halving lines and k-sets* (2026) (not read; unverified).
- The only source given for this statement is OpenAI's published material (OpenAI, *Power savings for planar halving lines and k-sets*), which we have not read; we have not checked the statement against a source.
