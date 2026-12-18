# Viable prefix set for a quantum state

Let $n,d$ be integers with $n,d\ge 2$, let $\Omega$ be a unit vector in $(\mathbb C^d)^{\otimes n}$, and fix an integer $1\le i\le n$ and a real number $\delta>0$. A set $S\subseteq(\mathbb C^d)^{\otimes i}$ is $(i,\delta)$-viable for $\Omega$ if there is a unit vector $\phi$ on all $n$ sites with $|\langle\phi,\Omega\rangle|\ge 1-\delta$ such that the range of the density operator obtained from $|\phi\rangle\langle\phi|$ by tracing out sites $i+1$ through $n$ is contained in $\operatorname{span}_{\mathbb C}S$. Such a vector $\phi$ is a witness. At $i=n$ no sites are traced out. For positive integers $s,b$, the set is $(i,s,b,\delta)$-viable if it is $(i,\delta)$-viable, has at most $s$ elements, and each element admits an open-boundary matrix product representation with all internal bond dimensions at most $b$: its coefficient at $|a_1\rangle\otimes\cdots\otimes|a_i\rangle$, with $1\le a_k\le d$, is the scalar product of matrices $A_1(a_1)\cdots A_i(a_i)$ of sizes $D_{k-1}\times D_k$, where $D_0=D_i=1$ and $1\le D_k\le b$ for $1\le k<i$.

## Depends on

- [Rényi area law implies efficient matrix product state approximation](area-law-implies-efficient-mps-approximation.md)

## Proof depends on

None.

## Sources

- Z. Landau, U. Vazirani and T. Vidick, A polynomial time algorithm for the ground state of one-dimensional gapped local Hamiltonians, Nature Physics 11 (2015), 566–569, doi:10.1038/nphys3345; arXiv:1307.5143v1, Definition 0.1, p. 3, and Section 1, p. 5 (matrix product state convention).
