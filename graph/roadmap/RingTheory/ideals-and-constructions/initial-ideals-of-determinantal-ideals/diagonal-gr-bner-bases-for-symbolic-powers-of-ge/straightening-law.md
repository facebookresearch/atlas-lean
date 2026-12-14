# The straightening law for standard bitableaux

Let $K$ be a [field](../../../../Algebra/rings-and-fields/field.md) and $m,n\ge1$ integers. Let $X=(X_{ij})$ be an $m\times n$ matrix of independent variables and $R=K[X]$ the polynomial ring in the $mn$ variables $X_{ij}$.

A minor of $X$ is the [determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md) of a $t\times t$ submatrix $(X_{a_ib_j})$ with strictly increasing row indices $a_1<\dots<a_t$ and column indices $b_1<\dots<b_t$; its size is $t$. By convention the empty minor is $1$.

A bitableau is a product $\Delta=\delta_1\cdots\delta_w$ of minors with non-increasing sizes $|\delta_1|\ge\dots\ge|\delta_w|$. Its shape $|\Delta|$ is the sequence $(|\delta_1|,\dots,|\delta_w|)$; appending empty factors extends the shape by $0$s. The empty product is allowed.

For a minor $\gamma$ of size $t$ with rows $a_1<\dots<a_t$ and columns $b_1<\dots<b_t$, and a minor $\eta$ of size $u$ with rows $c_1<\dots<c_u$ and columns $d_1<\dots<d_u$, set $\gamma\preceq\eta$ when $t\ge u$ and $a_i\le c_i$ and $b_i\le d_i$ for $i=1,\dots,u$; write $\gamma\prec\eta$ when $\gamma\preceq\eta$ and $\gamma\ne\eta$. A product $\Delta=\delta_1\cdots\delta_w$ is a standard bitableau when $\delta_1\preceq\dots\preceq\delta_w$; the empty product is standard. The letter $\Sigma$ denotes standard bitableaux.

(a) The standard bitableaux are a $K$-vector-space [basis](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md) of $K[X]$.

(b) If the product $\gamma\delta$ of two minors is not a standard bitableau, then $\gamma\delta=\sum x_i\epsilon_i\eta_i$ with $x_i\in K$, $x_i\ne0$, where each $\epsilon_i\eta_i$ is a standard bitableau, $\epsilon_i\prec\gamma$ and $\delta\prec\eta_i$, allowing $\eta_i=1$.

(c) The standard representation of an arbitrary bitableau $\Delta$, its expression as a $K$-linear combination of standard bitableaux $\Sigma$, can be found by successive application of the relations in (b).

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for minors as determinants of submatrices.
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md), for the vector-space basis.

## Proof depends on

Bruns–Conca prove spanning via the Plücker relations (Lemma 1.2) and linear independence via the KRS correspondence (§4) or the alternatives in Remark 1.4.

## Expansion

Prove (a) spanning in Bruns–Conca, §1, Theorem 1.1: every element of $R$ is a $K$-linear combination of standard bitableaux, via the Plücker relations (Lemma 1.2).

Prove (a) linear independence: the standard bitableaux are linearly independent over $K$, via the KRS correspondence (§4) or the alternatives in Remark 1.4.

Prove (b) the straightening relations for a nonstandard product of two minors, and (c) that the standard representation can be found by successive application of the relations in (b).

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §1, pp. 3–4 (order on minors and standard products); §1, Theorem 1.1. Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.
