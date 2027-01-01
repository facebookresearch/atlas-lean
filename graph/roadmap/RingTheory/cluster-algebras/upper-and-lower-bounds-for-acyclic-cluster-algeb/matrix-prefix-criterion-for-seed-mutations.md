# The matrix prefix criterion for seed mutations

Let $n\ge 1$ be an integer, let $\mathbb P$ be a torsion-free abelian group written multiplicatively, and let $\Sigma$ be a rank-$n$ BFZ seed over $\mathbb P$ with exchange matrix $B$. Let $m\ge 0$ be an integer and let $(k_1,\ldots,k_m)$ be a word in $\{1,\ldots,n\}$. Define integer matrices $B^{(0)}=B$ and $B^{(j)}=\mu_{k_j}(B^{(j-1)})$ for $1\le j\le m$, where $\mu_k$ denotes matrix mutation in direction $k$. These matrices are computed by the matrix formula whether or not they are exchange matrices of seeds.

There is a chain of BFZ seeds starting at $\Sigma$, in the same ambient field and over the same coefficient group, with successive seed mutations in directions $k_1,\ldots,k_m$, if and only if $B^{(j)}$ is sign-skew-symmetric for every $0\le j\le m$. Here sign-skew-symmetric means that the diagonal is zero and each pair of opposite off-diagonal entries is either both zero or of opposite signs. For $m=0$, both conditions hold because $\Sigma$ is already a seed.

## Depends on

- [Mutation of a BFZ seed](mutation-of-a-bfz-seed.md)
- [Matrix mutation](../seed-mutation-and-the-laurent-phenomenon/matrix-mutation.md)

## Proof depends on

- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md), for the change of transcendence basis at each step.

## Proof

In a seed chain, the exchange matrix after the $j$th step is $B^{(j)}$ by the matrix clause of seed mutation. Every seed has a sign-skew-symmetric exchange matrix, giving necessity.

Conversely, suppose all the prefix matrices are sign-skew-symmetric. Given a seed at the preceding prefix, the exchange in the next direction replaces one variable by the exchange polynomial divided by that variable. The exchange polynomial is nonzero and depends only on the unchanged variables, so the exchange is a reversible change of transcendence basis over the coefficient field. Swap the two coefficients in the mutated direction. In every other direction the prescribed ratio is some $r\in\mathbb P$, which can be realized by the pair $(r,1)$, with $1$ the group identity. The next matrix is sign-skew-symmetric by hypothesis, so these data give a seed. Induction constructs the chain. The same argument extends any already chosen lift of a prefix.

## Sources

- A. Berenstein, S. Fomin, and A. Zelevinsky, [*Cluster algebras III: Upper bounds and double Bruhat cells*](https://arxiv.org/pdf/math/0305434v3), *Duke Mathematical Journal* 126 (2005), 1–52. In arXiv:math/0305434v3, see §1.2, Definitions 1.2–1.3, equations (1.4)–(1.5), and the discussion of when seed mutation exists, p. 4. The criterion follows by iterating these clauses.
