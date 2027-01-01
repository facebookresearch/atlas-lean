# Irreducible Lie modules

Let $R$ be a commutative ring, $L$ a Lie ring and $M$ an $R$-module. Suppose $L$ acts on $M$ by a map $(x,m)\mapsto [x,m]$ that is additive in each argument and satisfies

$$
[x,[y,m]] - [y,[x,m]] = [[x,y],m]
$$

for all $x,y\in L$ and $m\in M$. The module $M$ is **irreducible** for this action if $M\ne 0$ and the only $R$-submodules $N$ of $M$ satisfying $[x,n]\in N$ for every $x\in L$ and $n\in N$ are $0$ and $M$.

## Sources

- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `LieModule.IsIrreducible` (`Mathlib/Algebra/Lie/Semisimple/Defs.lean`, lines 29–34), `LieRingModule` (`Mathlib/Algebra/Lie/Basic.lean`, lines 83–89), `LieSubmodule` (`Mathlib/Algebra/Lie/Submodule.lean`, lines 36–43) and `IsSimpleOrder` (`Mathlib/Order/Atoms.lean`, lines 604–606).
