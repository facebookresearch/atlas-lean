# A free subgroup of rank two in SL(2, Z)

The matrices

$$
a=\begin{pmatrix}1&2\\0&1\end{pmatrix},\qquad b=\begin{pmatrix}1&0\\2&1\end{pmatrix}
$$

in $\mathrm{SL}(2,\mathbb{Z})$ freely generate a free subgroup of rank $2$.

Proof sketch: for the linear action on $\mathbb{R}^2$ and the disjoint non-empty sets $A=\{(x,y):|x|>|y|\}$ and $B=\{(x,y):|x|<|y|\}$, one has $a^n\cdot B\subseteq A$ and $b^n\cdot A\subseteq B$ for every integer $n\ne0$. By the ping-pong lemma for free products, applied to the two infinite cyclic groups $\langle a\rangle$ and $\langle b\rangle$, the subgroup $\langle a,b\rangle$ is their free product $\mathbb{Z}\ast\mathbb{Z}$, a free group of rank $2$.

## Expansion

Statement prerequisites:

- [Free group](../../../GroupTheory/free-groups/free-group.md)

Proof prerequisites:

- [Ping-pong lemma for free products](ping-pong-lemma-for-free-products.md)

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Example 3.4.1.
