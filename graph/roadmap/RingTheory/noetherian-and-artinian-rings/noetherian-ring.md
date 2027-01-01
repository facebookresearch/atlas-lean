# Noetherian ring

A commutative ring $R$ with identity is *Noetherian* if it satisfies the ascending chain condition on ideals: for every chain $I_1 \subseteq I_2 \subseteq I_3 \subseteq \cdots$ of ideals of $R$ there is an integer $k \ge 1$ with $I_n = I_k$ for all $n \ge k$.

## Remarks

- Mathlib calls a semiring with identity, commutative or not, Noetherian if every left ideal is finitely generated. For a commutative ring $R$ this agrees with the chain condition above: see [A module is Noetherian iff every increasing chain of submodules stabilizes](noetherian-acc.md) for $R$ as a module over itself, whose submodules are the ideals of $R$.

## Sources

- David S. Dummit and Richard M. Foote, Abstract Algebra, 3rd edition, John Wiley & Sons, 2004.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`IsNoetherianRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Noetherian/Defs.lean#L190 "IsNoetherianRing").
