# Induction of unramified representations along an unramified extension

Let $K$ be a finite extension of $\mathbb Q_p$, let $L\subseteq\bar K$ be an unramified extension of $K$ of degree $f\ge1$, and let $\Phi\in W_K$ be an element whose image in $\mathbb Z$ under the exact sequence $1\to I_K\to W_K\to\mathbb Z\to1$ of the [Weil group](weil-group-of-a-p-adic-field.md) is $1$, that is, a lift of the geometric Frobenius of $K$.

1. $I_L=I_K$, the subgroup $W_L$ is normal of index $f$ in $W_K$, the classes of $1,\Phi,\dots,\Phi^{f-1}$ are its cosets, and $\Phi^f\in W_L$ is a lift of the geometric Frobenius of $L$.
2. Let $\rho$ be a representation of $W_L$ on a complex vector space $V$ of dimension $n$ that is trivial on $I_L$, and suppose that $\rho(\Phi^f)$ is diagonalizable with the eigenvalues $t_1,\dots,t_n$. Then the induced representation $\operatorname{Ind}_{W_L}^{W_K}\rho$ has dimension $nf$, is trivial on $I_K$, and $\Phi$ acts on it with the characteristic polynomial $\prod_{i=1}^n(X^f-t_i)$. Its action is diagonalizable, with the eigenvalues $\zeta^jT_i$ for $0\le j<f$ and $1\le i\le n$, where $T_i^f=t_i$ and $\zeta$ is a primitive $f$-th root of unity.

Here $\operatorname{Ind}_{W_L}^{W_K}\rho$ is the induced module $\mathbb C[W_K]\otimes_{\mathbb C[W_L]}V$. As $W_L$ has finite index, it is the direct sum of the translates $\Phi^jV$, $0\le j<f$, and it is finite dimensional; the open subgroup $I_K$ of $W_K$ acts trivially on it, so it is a smooth representation of $W_K$, the smooth induction. For $f=1$ the induced representation is $\rho$ itself.

## Depends on

- [Weil group of a p-adic field](weil-group-of-a-p-adic-field.md)
- [Inertia and tame inertia of a p-adic field](inertia-and-tame-inertia-of-a-p-adic-field.md)

## Proof depends on

- [Coset decomposition of an induced module](../../../../RepresentationTheory/representations-of-groups/restriction-induction-and-coinduction-of-represe/clifford-theory/coset-decomposition-of-an-induced-module.md), for the induced space $\mathbb C[W_K]\otimes_{\mathbb C[W_L]}V$ as the direct sum of the translates of $V$ by the coset representatives and for the action of $W_K$ on them
- [Weil group of a p-adic field](weil-group-of-a-p-adic-field.md), for $W_L=W_K\cap G_L$, its finite index and the map to $\mathbb Z$ by powers of the geometric Frobenius
- [Inertia and tame inertia of a p-adic field](inertia-and-tame-inertia-of-a-p-adic-field.md), for $I_K=\operatorname{Gal}(\bar K/K^{\mathrm{ur}})$ and the common quotient $G_K/I_K\cong\operatorname{Gal}(\bar k/k)$ of residue fields

## Expansion

The proof writes the induced space as the direct sum of the translates of $V$ by the coset representatives $1,\Phi,\dots,\Phi^{f-1}$, and computes the characteristic polynomial of $\Phi$ on each cyclic block by expanding its determinant. No further steps need pages.

## Sources

The statement and its proof are derived here.
