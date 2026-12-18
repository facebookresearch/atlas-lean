# Almost integral elements and a common denominator for their powers

Let $\varphi:R\to S$ give a commutative ring $S$ the structure of an algebra over a commutative ring $R$, with identities. An element $x\in S$ is **almost integral over $R$**, in the denominator sense, if some non-zero-divisor $d\in R$ satisfies

$$
\varphi(d)x^n\in\varphi(R)\qquad\text{for every }n\geq0.
$$

The same $d$ must work for all exponents. Being a non-zero-divisor here means that multiplication by $d$ is injective on $R$; the map $\varphi$ itself need not be injective.

## Sources

- R. Gilmer, [*On complete integral closure and Archimedean valuation domains*](https://doi.org/10.1017/S1446788700000458), J. Austral. Math. Soc. Ser. A 61 (1996), 377–380, p. 378, first paragraph, for the common-denominator formulation in the fraction field of a domain. The finite-submodule formulation on p. 377 for other ambient rings is not the definition being credited here.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, Definition 10.37.3(1), Tag 00GW](https://stacks.math.columbia.edu/tag/00GW), for $R$ a domain embedded in its fraction field, where the allowed denominators are precisely the nonzero elements. The declaration uses the image of a general algebra map and regular denominators in its source.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsAlmostIntegral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegral/AlmostIntegral.lean#L27 "IsAlmostIntegral").
