# Skorobogatov's bielliptic counterexample to the Brauer–Manin obstruction

Skorobogatov constructed a smooth projective bielliptic surface $X/\mathbb{Q}$ with $X(\mathbb{A}_{\mathbb{Q}})^{\operatorname{Br}} \ne \emptyset$ yet $X(\mathbb{A}_{\mathbb{Q}})^{\mathrm{\acute{e}t}, \operatorname{Br}} = \emptyset$ and $X(\mathbb{Q}) = \emptyset$, proving that the Brauer–Manin obstruction does not account for all failures of the Hasse principle on smooth projective surfaces.

**Theorem (Skorobogatov, 1999).** There exists a smooth projective bielliptic surface $X = (C \times E)/(\mathbb{Z}/2\mathbb{Z})$ over $\mathbb{Q}$ such that:

1. (**Nonempty Brauer–Manin set**) $X(\mathbb{A}_{\mathbb{Q}})^{\operatorname{Br}} \ne \emptyset$, i.e. there is no Brauer–Manin obstruction (algebraic or transcendental) to the existence of a $\mathbb{Q}$-rational point on $X$;
2. (**Empty étale Brauer–Manin set**) For the finite étale $(\mathbb{Z}/2\mathbb{Z})$-torsor $f \colon C \times E \to X$ and every twist $d \in H^1(\mathbb{Q}, \mathbb{Z}/2\mathbb{Z}) = \mathbb{Q}^\times/(\mathbb{Q}^\times)^2$, either $C^d(\mathbb{A}_{\mathbb{Q}}) = \emptyset$, or $E^d(\mathbb{A}_{\mathbb{Q}}) = \emptyset$, or $C^d(\mathbb{A}_{\mathbb{Q}})^{\operatorname{Br}} = \emptyset$ (arising from a nontrivial $2$-torsion element of $\text{Ш}(\operatorname{Jac}(C^d)/\mathbb{Q})$); consequently,

$$
X(\mathbb{A}_{\mathbb{Q}})^{\mathrm{\acute{e}t}, \operatorname{Br}} \subseteq X(\mathbb{A}_{\mathbb{Q}})^{f, \operatorname{Br}} = \emptyset,
$$

and therefore $X(\mathbb{Q}) = \emptyset$.

In item 2, when both factors have points everywhere locally, the nontrivial $2$-torsion element means the torsor class $[C^d]$, not a class pairing nontrivially with it.

## Depends on

- [Skorobogatov's bielliptic surface construction](skorobogatov-bielliptic-surface-construction.md)
- [Manin's Brauer–Manin pairing and Brauer–Manin set](../brauer-manin-obstruction/brauer-manin-pairing.md), for the full Brauer–Manin set
- [Étale Brauer–Manin obstruction](etale-brauer-manin-obstruction.md)
- [Colliot-Thélène–Sansuc torsor descent set](colliot-thelene-sansuc-torsor-descent-set.md), for twists by cohomology classes
- [The Shafarevich–Tate group of an elliptic curve over a number field](../../cassels-tate-pairing/elliptic-tate-shafarevich.md), for the group of everywhere locally trivial classes

## Proof depends on

- [Algebraicity of the Brauer group of Skorobogatov's surface](algebraicity-of-the-brauer-group-of-skorobogatovs-surface.md), for the reduction to algebraic classes in item 1
- [Hochschild–Serre algebraic Brauer isomorphism](../hasse-principle-and-brauer-groups/hochschild-serre-algebraic-brauer-isomorphism.md), for the description of the algebraic part modulo constants
- [Locally soluble twists of Skorobogatov's double cover](locally-soluble-twists-of-skorobogatovs-double-cover.md), for the restriction on the twists in item 2
- [Brauer–Manin obstruction for genus-one curves and the Cassels–Tate pairing](../brauer-manin-obstruction/brauer-manin-for-genus-one-curves-and-sha.md)
- [Nondegeneracy of the Cassels–Tate pairing](../../cassels-tate-pairing/proof-of-the-nondegeneracy-of-the-cassels-tate-pairing/nondegeneracy-of-the-cassels-tate-pairing.md), for the kernel modulo divisible classes

## Expansion

- For the specific quotient in the two lemmas, compute the pullback of algebraic classes along the cover obtained by replacing $C$ with a locally soluble two-covering. Construct an adelic point orthogonal to the full Brauer group by pairing the lifted points with a fixed rational point of $E$.
- On the remaining twist, identify $[C]$ in the Shafarevich–Tate group of its Jacobian, prove its nontriviality and establish the finiteness input for that group. Apply the genus-one obstruction and pull back along projection to $C$.
- Pass from the empty union over twists of this torsor to the empty étale Brauer–Manin set.

## Sources

- B. Poonen, [*Rational Points on Varieties*](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=262), Graduate Studies in Mathematics 186 (2017), §8.6.1, pp. 248–249, Theorem 8.6.1 and the example after Warning 8.6.3, for the surface, the nonempty Brauer–Manin set and the obstruction on the double cover and its twists.
- D. Harari and A. N. Skorobogatov, [*Non-abelian Cohomology and Rational Points*](https://www.ma.imperial.ac.uk/~anskor/HS_CM.pdf#page=25), Compositio Mathematica 130 (2002), §5.1, p. 265, for the genus-one factors and the relation $[C]=2[C']$ in the Shafarevich–Tate group of the Jacobian of $C$; p. 266, the paragraph before the proof of Proposition 5.1 and the paragraph after that proof, for finiteness in this example and the obstruction on the twists of $Y$.
- A. N. Skorobogatov, [*Beyond the Manin obstruction*](https://doi.org/10.1007/s002220050291), Inventiones Mathematicae 135 (1999), §3 (not read; unverified).
- A. N. Skorobogatov, [*Torsors and Rational Points*](https://doi.org/10.1017/CBO9780511549588), Cambridge Tracts in Mathematics 144 (2001), §8.1 (not read; unverified).
