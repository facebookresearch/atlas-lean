# A surjective scalar map preserves module length

Let $S$ be a commutative ring with identity, $R$ an associative unital $S$-algebra, and $\varphi:S\to R$ its structure map. Let $M$ be a left $R$-module and an $S$-module with compatible actions, so $s\cdot m=\varphi(s)m$. If $\varphi$ is surjective, then

$$\ell_S(M)=\ell_R(M).$$

No finiteness assumption is imposed on either length.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Lemma 10.52.5, Tag 00IX](https://stacks.math.columbia.edu/tag/00IX), the surjective case for a map of commutative rings; the declaration presents the target as an algebra with a compatible action on the module.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Module.length_eq_of_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L133 "Module.length_eq_of_surjective").
