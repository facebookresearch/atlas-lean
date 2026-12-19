# Ramos’s zero theorem for a product of two spheres

Let $n\ge 1$ be an integer, let $S^n$ be the unit sphere in $\mathbb R^{n+1}$, and let $f=(f_1,\ldots,f_{2n}):S^n\times S^n\to\mathbb R^{2n}$ be continuous. Suppose a $2n$-by-$2$ matrix $A=(a_{ij})$ with entries in $\{0,1\}$ prescribes how each coordinate changes when one input is replaced by its antipode: for every $i$ and every $(x,y)\in S^n\times S^n$,

$$
f_i(-x,y)=(-1)^{a_{i1}}f_i(x,y),\qquad
f_i(x,-y)=(-1)^{a_{i2}}f_i(x,y).
$$

Write $D=\{1,\ldots,2n\}$. The generalized permanent chooses one entry from each row and uses each column exactly $n$ times:

$$
P(A)=\sum_{\substack{J\subseteq D\\ |J|=n}}
\left(\prod_{i\in J}a_{i1}\right)\left(\prod_{i\in D\setminus J}a_{i2}\right).
$$

If the integer $P(A)$ is odd, there is a pair $(x,y)$ at which **all** $2n$ coordinates vanish. In particular, for $n$ rows $(1,0)$ and $n$ rows $(0,1)$, only one choice contributes to the sum, and $P(A)=1$.

## Depends on

Unit spheres with their antipodal maps, continuity on a product, and finite sums and products.

## Proof depends on

- The mod-two degree obstruction for products of spheres: a map with no zero normalizes to a map to the target sphere and has obstruction zero (Chan, Chen, Frick and Hull, §2, Lemmas 2.3–2.4).
- Their recursion for this obstruction (Theorem 2.5) removes one row at a time. A $1$ in its first or second column contributes the term with the corresponding sphere dimension decreased by one. The [intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md) supplies the one-dimensional antipodal base case (Remark 2.6). Iterating counts, modulo two, precisely the choices in $P(A)$.

## Expansion

Give separate proof pages for the mod-two degree obstruction to a zero-free map (Chan, Chen, Frick and Hull, Lemmas 2.3–2.4) and the recursion that computes this obstruction from the antipodality matrix (Theorem 2.5). Link both as proof prerequisites here.

## Sources

- T. Kaiser, [*Transversals of d-Intervals*](https://doi.org/10.1007/PL00009315), *Discrete & Computational Geometry* **18** (1997), §3, p. 202, Theorem 3.2 (Ramos), with two factors of dimension $n$. The proof of Lemma 3.3 on the same page uses the two blocks of rows above.
- Y. H. Chan, S. Chen, F. Frick and J. T. Hull, [*Borsuk–Ulam theorems for products of spheres and Stiefel manifolds revisited*](https://doi.org/10.12775/TMNA.2019.103), *Topological Methods in Nonlinear Analysis* **55** (2020), 553–564, §2, Lemmas 2.3–2.4, Theorem 2.5 and Remarks 2.6–2.7.
