# Coupled recurrences in affine rank two

Let $x_1,x_2$ be algebraically independent over $\mathbb Q$. In $\mathbb Q(x_1,x_2)$ let $(x_m)_{m\in\mathbb Z}$ be the cluster variables with $x_{m-1}x_{m+1}=x_m^2+1$ for every integer $m$. Take the sequence with $s_{-1}=0$, $s_0=1$, $s_1=x_0x_3-x_1x_2$ and $s_n=s_1s_{n-1}-s_{n-2}$ for $n\ge2$. For every integer $n\ge0$,

$$
x_1x_{n+3}=s_n+x_2x_{n+2},\qquad x_2s_n=x_{n+2}+x_1s_{n-1}.
$$

## Depends on

- [Initial cluster of the ambient field](../../seed-mutation-and-the-laurent-phenomenon/initial-cluster.md) for $x_1,x_2$.
- [Algebraically independent family](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md) over $\mathbb Q$.
- [Cluster variables of a seed pattern](../../seed-mutation-and-the-laurent-phenomenon/cluster-variables.md)
- [Rank-two exchange recurrence](../rank-two-seq.md) with both exchange exponents equal to $2$.
- [The auxiliary sequence in affine rank two](the-auxiliary-sequence-in-affine-rank-two.md)

## Proof depends on

- [Constant-coefficient recurrence for affine cluster variables](constant-coefficient-recurrence-for-affine-cluster-variables.md)
- [Well-founded induction](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md) on the nonnegative index, starting with $0$ and $1$.

## Sources

- Andrei Zelevinsky, [*Semicanonical basis generators of the cluster algebra of type $A_1^{(1)}$*](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v14i1n4/pdf), [*Electronic Journal of Combinatorics* **14** (2007), no. 1, N4](https://doi.org/10.37236/1005), §3, (11)–(12) with the convention for $s_{-1}$, p. 3, and the simultaneous induction on pp. 3–4. The corresponding locators in [arXiv:math/0606775v1](https://arxiv.org/abs/math/0606775v1) (2006) are (11)–(12), p. 2, and their proof on p. 3.
