# Kodaira–Néron classification of special fibers and Tate's algorithm

Over a complete discrete valuation ring with perfect residue field, the geometric special fiber of the minimal regular model of an elliptic curve falls into Kodaira's list of fiber types, determining the Néron component group and conductor exponent.

Let $R$ be a complete discrete valuation ring with fraction field $K$ and perfect residue field $k$, and let $E$ be an elliptic curve over $K$ with minimal regular proper model $\mathcal{C}/R$ and Néron model $\mathcal{E}/R$. Then:

1. the smooth locus $\mathcal{C}^{\mathrm{sm}}$ of $\mathcal{C}$ over $R$ is canonically isomorphic to the Néron model $\mathcal{E}$;
2. the geometric special fiber $\mathcal{C}_{\bar{k}}$ has one of the Kodaira–Néron types $I_0$, $I_n$ ($n \ge 1$), $I_n^*$ ($n \ge 0$), $II$, $III$, $IV$, $II^*$, $III^*$, or $IV^*$;
3. the identity component $\mathcal{E}^0_k$ is an elliptic curve in type $I_0$ (good reduction), a one-dimensional torus in type $I_n$ (multiplicative reduction), and $\mathbb{G}_{a,k}$ in all remaining types (additive reduction);
4. the geometric component group $\Phi_{\bar{k}} = \mathcal{E}_{\bar{k}}/\mathcal{E}^0_{\bar{k}}$ is trivial for $I_0, II, II^*$, $\mathbb{Z}/n\mathbb{Z}$ for $I_n$, $\mathbb{Z}/2\mathbb{Z}$ for $III, III^*$, $\mathbb{Z}/3\mathbb{Z}$ for $IV, IV^*$, $(\mathbb{Z}/2\mathbb{Z})^2$ for $I_{2m}^*$, and $\mathbb{Z}/4\mathbb{Z}$ for $I_{2m+1}^*$;
5. letting $m_v$ denote the number of irreducible components of $\mathcal{C}_{\bar{k}}$ (ignoring multiplicities) and $f_v$ the conductor exponent of $E/K$, Ogg–Saito's formula holds:

$$
v(\Delta_{\min}) = f_v + m_v - 1.
$$

## Expansion

Remaining results following Silverman ATAEC Chapter IV, §§7–11 and Tate (1975):

- existence and uniqueness of the minimal proper regular model $\mathcal{C}/R$ of a smooth curve of genus $1$ (Silverman ATAEC IV.4.4–IV.4.5);
- the intersection pairing on the components of $\mathcal{C}_{\bar{k}}$;
- Kodaira's classification of the fiber configurations of arithmetic genus $1$ with negative-semidefinite intersection matrix (Silverman ATAEC IV.8.2);
- identification of $\mathcal{C}^{\mathrm{sm}}$ with the Néron model $\mathcal{E}$ (Silverman ATAEC IV.9.1);
- the group structures on the smooth loci of nodal and cuspidal Weierstrass cubics over $k$;
- the geometric component group of each Kodaira fiber;
- correctness of Tate's 11-step algorithm for the minimal Weierstrass equation, Kodaira type, component group $\Phi_k$ and conductor exponent $f_v$ (Silverman ATAEC IV.9.4; Tate 1975);
- Ogg–Saito's conductor-discriminant formula, including residue characteristics $2$ and $3$ (Silverman ATAEC IV.11.1).

## Depends on

- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for the Néron model $\mathcal{E}$ of an elliptic curve over a DVR
- [The smooth locus of a Weierstrass model](../../../../AlgebraicGeometry/elliptic-curves/reduction-and-integral-models/reduction-of-elliptic-curves/smooth-locus.md), for the smooth locus of an integral Weierstrass model
- [Existence of a minimal Weierstrass equation over a discrete valuation ring](minimal-weierstrass-equation-over-a-dvr.md), for the local minimum $v(\Delta_{\min})$
- [Minimal discriminant of an elliptic curve over a number field](../../../../AlgebraicGeometry/elliptic-curves/reduction-and-integral-models/reduction-of-elliptic-curves/minimal-discriminant.md), for the minimal discriminant ideal in the number field setting
- [Reduction of a minimal Weierstrass equation](reduction-of-a-minimal-weierstrass-equation.md), for the valuation conditions defining good, multiplicative and additive reduction

## Proof depends on

- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for existence of the Néron model
- [Uniqueness of Néron models](../../../../AlgebraicGeometry/arithmetic-geometry/neron-models/exists-unique-iso.md), for uniqueness of the isomorphism extending the identity on $E$
- [The smooth locus of a Weierstrass model](../../../../AlgebraicGeometry/elliptic-curves/reduction-and-integral-models/reduction-of-elliptic-curves/smooth-locus.md), for the open subscheme where the Weierstrass model is smooth over $R$
- [Discriminant orders of minimal equations](../../../../AlgebraicGeometry/elliptic-curves/reduction-and-integral-models/minimal-weierstrass-equations/valuation-eq-of-is-minimal.md), for invariance of $v(\Delta_{\min})$ under changes between minimal equations
- [Reduction of a minimal Weierstrass equation](reduction-of-a-minimal-weierstrass-equation.md), for exhaustiveness of the three valuation cases
- [Singular points of Weierstrass cubics](../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/weierstrass-curves/singular-points-of-weierstrass-cubics/singular-points-of-weierstrass-cubic.md), for the smooth, nodal and cuspidal cases of the reduced cubic over $\bar{k}$
- [Minimal Weierstrass models and the identity component of the Néron model](../../../../AlgebraicGeometry/elliptic-curves/faltings-height-of-elliptic-curves/minimal-weierstrass-model-and-neron-model.md), for the isomorphism of the smooth locus of a minimal Weierstrass model with $\mathcal{E}^0$

## Sources

- Joseph H. Silverman, [*Advanced Topics in the Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-1-4612-0851-8), GTM 151, Springer, 1994, Chapter IV, §§8–11, Theorem IV.8.2, Theorem IV.9.1, Theorem IV.9.4, and Ogg's Formula IV.11.1, pp. 354–393.
- John Tate, [*Algorithm for determining the type of a singular fiber in an elliptic pencil*](https://doi.org/10.1007/BFb0097582), in *Modular Functions of One Variable IV*, Lecture Notes in Mathematics 476, Springer, 1975, pp. 33–52.
