# Postcomposing a derivation with a linear map

Let $R$ be a commutative semiring with identity, $A$ a commutative unital $R$-algebra, and $M,N$ semimodules over $A$ with compatible $R$-actions through $R\to A$. For any $A$-linear map $u:M\to N$, postcomposition defines an $A$-linear map

$$ \operatorname{Der}_R(A,M)\longrightarrow\operatorname{Der}_R(A,N),\qquad D\longmapsto u\circ D. $$

Here $A$ acts on the derivations through their values; the map between the two spaces of derivations is linear over $A$, not just over $R$.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [definition of relative derivations and change of target](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L33794-L33820), for composition with a module map and the module operations on derivations in the ring case. The pinned construction is linear on the semimodules of derivations.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [LinearMap.compDer](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/Basic.lean#L291 "LinearMap.compDer").
