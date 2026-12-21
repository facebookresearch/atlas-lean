# Five equivalent conditions for a real matrix to be orthogonal

Fix a real $n\times n$ matrix $A$, with the usual dot product and norm on $\mathbb R^n$. The following conditions are equivalent:

1. Every column of $A$ has norm one, and distinct columns have dot product zero.
2. $A$ is invertible with inverse $A^{\mathsf T}$.
3. $\langle Ax,Ay\rangle=\langle x,y\rangle$ for all $x,y\in\mathbb R^n$.
4. $\|Ax-Ay\|=\|x-y\|$ for all $x,y\in\mathbb R^n$.
5. $\|Ax\|=\|x\|$ for all $x\in\mathbb R^n$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)

## Proof depends on

- [Real $n$-space with the Euclidean norm](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [The standard basis extracts matrix entries](standard-basis-extracts-matrix-entries.md)
- [The real polarization identity in $\mathbb R^n$](real-polarization-identity.md)


## Sources

Source: Thomas W. Judson, [*Abstract Algebra: Theory and Applications*](https://judsonbooks.org/aata-files/aata-20260811.pdf), edition dated 4 August 2026, §12.1, Theorem 12.1.8 and proof, pp. 151–152.

Source: For the definition of an orthonormal family, the mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Orthonormal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Orthonormal.lean#L51 "Orthonormal").
