# The strip construction in the real sequence Hilbert space

Let $\mathbb N=\{0,1,\ldots\}$ and let $e_i$ be the coordinate unit vectors of the real square-summable sequence space $H=\ell^2(\mathbb N;\mathbb R)$ with its usual norm. Use the pairing bijection

$$
P(a,b)=\begin{cases}b^2+a,&a<b,\\a^2+a+b,&a\ge b,\end{cases}
\qquad a,b\in\mathbb N.
$$

At level $j=P(P(a,b),k)$ with $a,b,k\in\mathbb N$, put $N_j=a+1$, $W_j=b+1$ and $s_j=1000^{-(j+1)}$. For $p=(x,y)\in\mathbb R^2$, a color $i\in\{0,\ldots,N_j-1\}$ is allowed at level $j$ if there is an integer $q\equiv i\pmod{N_j}$ such that

$$
q s_j<y<(q+1)s_j\quad\text{or}\quad q W_j s_j<x<(q+1)W_j s_j.
$$

Define $S$ to be the set of all vectors

$$
x e_0+y e_1+\sum_{j\in J}s_j e_{2+P(j,i_j)}
$$

as $p$ ranges over the plane, $J$ over all finite subsets of $\mathbb N$ including the empty set, and $i_j$ over the colors allowed at $p$ for each $j\in J$.

## Depends on

- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Sources

- [`Model.lean`, `RealL2`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/Model.lean#L7).
- [`Construction.lean`, the scales, open strips, admissible labels and `constructedSet`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/Construction.lean#L14-L68).
- [Mathlib, `Nat.pair`, `Nat.unpair` and their inverse identities](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Data/Nat/Pairing.lean#L38-L64).
