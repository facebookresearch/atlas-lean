# Modularity of a lattice

Let $L$ be a lattice, with binary join $\vee$, binary meet $\wedge$ and order $\le$. The lattice is modular if and only if, for all $x,y,z\in L$ with $x\le z$, one has $(x\vee y)\wedge z\le x\vee(y\wedge z)$.

## Idea

For subspaces, think of $x$ as already lying inside $z$. When a sum of a vector from $x$ and a vector from $y$ belongs to $z$, subtracting the first vector leaves a vector in both $y$ and $z$.

## Statements

- [Modular lattice (`IsModularLattice`)](modular-lattice.md).
