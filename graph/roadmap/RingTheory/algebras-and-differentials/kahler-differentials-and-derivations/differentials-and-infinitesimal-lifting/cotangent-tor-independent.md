# Ordinary base change under Tor independence

Let $R\to A$ and $R\to S$ be maps of commutative rings, and let
$B=A\otimes_R S$ be their ordinary pushout. Which comparison is available
for the cotangent objects when $\operatorname{Tor}_i^R(S,A)=0$ for all
$i>0$?

## Expansion

1. How can the pushout square define a map
   $B\otimes_A^{\mathbf L}L_{A/R}\to L_{B/S}$ without using Tor vanishing?
2. For a free simplicial polynomial resolution $P\to A$, where does
   Tor independence enter the test that $S\otimes_R P\to B$ is a
   resolution? What further checks would allow the ordinary pushout
   equivalence for differentials to compare the two complexes?
3. When is the derived map an isomorphism, natural in maps of spans?
   If one uses a derived pushout instead, what separate discreteness
   result is needed to return to $B$?

## Depends on

- [Cotangent maps for commutative squares](cotangent-functoriality.md)
- [Tor by deriving a tensor factor](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/tor-by-deriving-the-second-tensor-factor/statement.md)

## Proof depends on

- [Base change to a derived pushout](cotangent-pushout.md)
- [Differentials with coefficients in a pushout](../extended-differentials-in-an-algebra-pushout/coefficient-pushout-equiv.md)
- [The ordinary pushout equivalence on generators](../extended-differentials-in-an-algebra-pushout/coefficient-pushout-equiv-tmul-d.md)
- [The standard simplicial polynomial resolution](standard-polynomial-resolution.md)
- [Quasi-isomorphisms before and after normalization](../../../../Topology/not-yet-classified/quasi-iso/quasi-iso-normalized-map-iff-alternating.md)

## Sources

- ATLAS, `KaehlerDifferential.coefficientPushoutEquiv` and `coefficientPushoutEquiv_tmul_D`, for ordinary differential modules and the generator formula.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `CategoryTheory.Tor`, for the Tor groups in the hypothesis.
