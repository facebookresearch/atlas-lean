# Quantum homomorphisms between finite relational structures

Let $\sigma$ be a finite set of relation symbols, each with a positive integer arity. Let $\mathcal M$ and $\mathcal N$ be $\sigma$-structures with finite universes $M$ and $N$, respectively. Thus each $r$-ary symbol $R$ has interpretations $R^{\mathcal M}\subseteq M^r$ and $R^{\mathcal N}\subseteq N^r$. Let $\mathcal H$ be a real or complex Hilbert space. An $\mathcal H$-quantum homomorphism from $\mathcal M$ to $\mathcal N$ is a family of orthogonal projectors $(F_{m,n})_{(m,n)\in M\times N}$ on $\mathcal H$ with the following properties:

1. For each $m\in M$, $\sum_{n\in N}F_{m,n}=I_{\mathcal H}$, where $I_{\mathcal H}$ is the identity operator and the empty sum is the zero operator.
2. For each $r$-ary $R\in\sigma$ and each $(m_1,\ldots,m_r)\in R^{\mathcal M}$, the projectors $F_{m_i,n}$ and $F_{m_j,n'}$ commute for all $1\le i,j\le r$ and all $n,n'\in N$.
3. For each $r$-ary $R\in\sigma$, each $(m_1,\ldots,m_r)\in R^{\mathcal M}$, and each $(n_1,\ldots,n_r)\in N^r\setminus R^{\mathcal N}$, the operator product $F_{m_1,n_1}\cdots F_{m_r,n_r}$ is zero.

## Depends on

- [Projectors](projector.md)

## Proof depends on

None.

## Sources

- Anuj Dawar and Nihil Shah, "Complexity of Satisfiability in Kochen–Specker Partial Boolean Algebras", 41st Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2026), LIPIcs 380, doi:10.4230/LIPIcs.LICS.2026.37, arXiv:2602.24164v1, Definition 7.1.
