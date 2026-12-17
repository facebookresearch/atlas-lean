# The self-dual lattice model of the Heisenberg representation

Let $F$ be a nonarchimedean local field of odd residue characteristic, with ring of integers $\mathcal O_F$. Let $W$ be a finite-dimensional symplectic $F$-vector space with nondegenerate alternating form $\langle\,,\,\rangle$, and let $\psi$ be a nontrivial continuous additive character of $F$ with values in the complex unit circle. Use the Heisenberg group $H(W)=W\times F$ with product $(w,t)(w',t')=(w+w',t+t'+\tfrac12\langle w,w'\rangle)$. Let $L$ be a finitely generated $\mathcal O_F$-submodule spanning $W$ over $F$, and assume it is self-dual for $\psi$, meaning $L=\{w\in W:\psi(\langle w,\ell\rangle)=1\text{ for every }\ell\in L\}$. On the subgroup $H_L=L\times F$, put $\psi_L(\ell,t)=\psi(t)$. This is a character: $2$ is a unit in $\mathcal O_F$, so $\ell/2\in L$ for every $\ell\in L$, and self-duality gives $\psi(\tfrac12\langle\ell,\ell'\rangle)=1$ for all $\ell,\ell'\in L$.

The lattice model attached to $L$ is the smooth induction of $\psi_L$ from $H_L$ to $H(W)$. Its vectors are functions $f:H(W)\to\mathbb C$ satisfying $f(ah)=\psi_L(a)f(h)$ for all $a\in H_L$ and $h\in H(W)$, for which some open additive subgroup $U\subseteq W$ satisfies $f(h(u,0))=f(h)$ for every $h\in H(W)$ and $u\in U$. The action of $g\in H(W)$ sends $f$ to the function $h\mapsto f(hg)$.

## Depends on

- [Stone–von Neumann theorem for Heisenberg groups over local fields](stone-von-neumann-theorem.md)

## Proof depends on

None.

## Sources

- S. S. Kudla, "Notes on the local theta correspondence", European School in Group Theory lecture notes (1996), https://www.math.toronto.edu/~skudla/castle.pdf, §I.2, p. 6 (induced model for a self-annihilating closed subgroup); §VI.3, pp. 94–95 (self-dual lattices in odd residue characteristic).
