# The swapping relation on integer pairs is definable from the other relations

Let $\mathcal{S} = \langle \mathbb{Z} \times \mathbb{Z}, +, \mid, \mathcal{Z}, \mathcal{W} \rangle$ where $+$ denotes component-wise addition of pairs of integers, $\mid$ denotes a binary relation such that for all $n,m,s \in \mathbb{Z}$, $(n,1) \mid (m,s)$ if and only if $m = ns$, $\mathcal{Z}$ denotes a unary predicate such that for all $n,m \in \mathbb{Z}$, $\mathcal{Z}(n,m)$ if and only if $m = 0$, and $\mathcal{W}$ denotes a binary predicate such that for all $m,n,r,s \in \mathbb{Z}$, $\mathcal{W}((m,n),(r,s))$ if and only if $m = s$ and $n = r$.

For all $(a,b),(x,y) \in \mathbb{Z} \times \mathbb{Z}$, $\mathcal{W}((a,b),(x,y))$ holds if and only if $(1,1) \mid ((x,y)+(a,b))$ and $(-1,1) \mid ((x,y)-(a,b))$, where $+$ and $-$ are component-wise addition and subtraction. Hence $\mathcal{W}$ is definable entirely in terms of the other relations.

## Depends on

None.

## Proof depends on

None.

## Expansion

None.

## Sources

- Kirsten Eisenträger (Eisentraeger), *Hilbert's tenth problem for function fields of varieties over $\mathbb{C}$*, Int. Math. Res. Not. 2004, no. 59, 3191–3205, https://doi.org/10.1155/S1073792804141354, read in the copy arXiv:math/0609540v1 (numbering of that version): Proposition 2.1.
