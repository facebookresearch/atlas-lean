# Building a linear map into a completion from compatible quotient maps

Let $R$ be a commutative ring with identity, $I$ an ideal, and $P,N$ two $R$-modules. Suppose $f_n:P\to N/I^nN$ is $R$-linear for every $n\ge0$. For $m\le n$ let $\rho_{nm}:N/I^nN\to N/I^mN$ be reduction and assume $\rho_{nm}\circ f_n=f_m$. The induced $R$-linear map has source $P$ and target $\widehat N_I$; it sends $x\in P$ to the family $(f_n(x))_{n\ge0}$. No completeness assumption on $P$ or $N$ is needed.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (22.5), pp. 131–132, for the map into the inverse limit of a system of modules, and Proposition (22.8), pp. 132–133, for the target in the adic case. The credited declaration constructs the map, rather than stating the entire universal property.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [§10.96, Tag 00M9](https://stacks.math.columbia.edu/tag/00M9), opening description of completion by compatible residue classes.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AdicCompletion.lift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/Basic.lean#L578 "AdicCompletion.lift").
