# The primes where a module is free

Let $R$ be a commutative ring with identity and $M$ an $R$-module. Its **free locus** is the subset

$$U_R(M)=\{\mathfrak p\in\operatorname{Spec}R\mid M_{\mathfrak p}\text{ is free over }R_{\mathfrak p}\}.$$

Here the module and ring are localized at $\mathfrak p$, inverting all elements of $R\setminus\mathfrak p$. A prime is tested on its stalk, not on the vector space obtained by tensoring with the residue field. The definition does not require finite generation or finite presentation.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Definition (13.49), p. 82, for the related neighborhood notion of local freeness of finite rank. The unrestricted pointwise set defined here is the pinned definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.freeLocus](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/FreeLocus.lean#L45 "Module.freeLocus").
