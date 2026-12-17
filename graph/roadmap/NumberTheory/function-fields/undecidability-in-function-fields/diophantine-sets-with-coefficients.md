# Diophantine sets with coefficients in a subring

Let $R_0\subseteq R$ be commutative rings with the same identity, let $m\ge 0$ be an integer, and let $A\subseteq R^m$. The set $A$ is Diophantine over $R$ with coefficients in $R_0$ if there are integers $s,r\ge 1$ and $n\ge 0$ and polynomials $f_{ji}\in R_0[T_1,\ldots,T_m,X_1,\ldots,X_n]$ for $1\le j\le s$ and $1\le i\le r$ such that

$$
\mathbf t\in A\quad\Longleftrightarrow\quad \exists\mathbf x\in R^n\;\bigvee_{j=1}^{s}\;\bigwedge_{i=1}^{r}\bigl(f_{ji}(\mathbf t,\mathbf x)=0\bigr)
$$

for every $\mathbf t\in R^m$. The polynomial indeterminates are distinct; a tuple of length zero is the empty tuple. If no coefficient subring is specified, take $R_0=R$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

None.

## Sources

- Laurent Moret-Bailly and Alexandra Shlapentokh, "Diophantine undecidability of holomorphy rings of function fields of characteristic 0", Ann. Inst. Fourier (Grenoble) 59 (2009), 2103–2118, doi:10.5802/aif.2484, arXiv:0805.3458v2, Definition 2.1 and Remark 2.2.
