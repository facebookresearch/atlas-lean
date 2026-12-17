# A trivial conjugacy stabilizer lets orbit queries decide membership

Let $K$ be a group with finite element names and computable multiplication and inversion. Fix subgroups $A\le B\le \mathrm{Aut}(K)$, where $\mathrm{Aut}(K)$ is the group of invertible homomorphisms from $K$ to itself. An input from $B$ is a finite description of an automorphism $\beta$, and a single algorithm computes a name for $\beta(x)$ from any valid description of $\beta\in B$ and any name for $x\in K$. Suppose there is a fixed $v\in K$ such that the identity is the only $\beta\in B$ for which $\beta(v)=k^{-1}vk$ for some $k\in K$. Call $A$ orbit decidable if an algorithm decides, for every pair of inputs $u,w\in K$, whether $\alpha(u)=k^{-1}wk$ for some $\alpha\in A$ and $k\in K$; otherwise call it orbit undecidable. If $A$ is orbit decidable, then an algorithm decides, for every input $\beta\in B$, whether $\beta\in A$. Equivalently, undecidable membership in $A$ within $B$ implies that $A$ is orbit undecidable.

## Depends on

- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- O. Bogopolski, A. Martino and E. Ventura, "Orbit decidability and the conjugacy problem for some extensions of groups", Transactions of the American Mathematical Society 362 (2010), 2003–2036, doi:10.1090/S0002-9947-09-04817-X; arXiv:0712.3104v1, Section 7, Proposition 7.3, pp. 25–26.
