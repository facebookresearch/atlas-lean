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

Decompose the proof into dedicated sub-results following Silverman ATAEC Chapter IV, §§7–11 and Tate (1975):

- existence and uniqueness of the minimal proper regular model $\mathcal{C}/R$ of a smooth curve of genus $1$ (Silverman ATAEC IV.4.4–IV.4.5);
- intersection pairing on the special fiber $\mathcal{C}_{\bar{k}}$ and Kodaira's classification of negative-semidefinite intersection matrices of arithmetic genus $1$ (Silverman ATAEC IV.8.2);
- identification of $\mathcal{C}^{\mathrm{sm}}$ with the Néron model $\mathcal{E}$ (Silverman ATAEC IV.9.1);
- Tate's 11-step algorithm computing the minimal Weierstrass model, Kodaira type, component group $\Phi_k$, and conductor exponent $f_v$ from valuation conditions on $a_1, a_2, a_3, a_4, a_6, \Delta$ (Silverman ATAEC IV.9.4; Tate 1975);
- Saito's proof of Ogg's conductor-discriminant formula valid in residue characteristics $2$ and $3$ (Silverman ATAEC IV.11.1).

## Depends on

- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for the Néron model $\mathcal{E}$ of an elliptic curve over a DVR
- [The smooth locus of a Weierstrass model](../../../../AlgebraicGeometry/elliptic-curves/over-local-fields-and-reduction/reduction-of-elliptic-curves/smooth-locus.md), for the smooth locus of an integral Weierstrass model
- [Minimal discriminant of an elliptic curve over a number field](../../../../AlgebraicGeometry/elliptic-curves/over-local-fields-and-reduction/reduction-of-elliptic-curves/minimal-discriminant.md), for the minimal discriminant valuation $v(\Delta_{\min})$

## Proof depends on

- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for existence of the Néron model
- [Uniqueness of Néron models](../../../../AlgebraicGeometry/arithmetic-geometry/neron-models/exists-unique-iso.md), for uniqueness identifying $\mathcal{C}^{\mathrm{sm}}$ with $\mathcal{E}$
- [The smooth locus of a Weierstrass model](../../../../AlgebraicGeometry/elliptic-curves/over-local-fields-and-reduction/reduction-of-elliptic-curves/smooth-locus.md), for smoothness of the nonsingular locus of a Weierstrass model

## Sources

- Joseph H. Silverman, [*Advanced Topics in the Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-1-4612-0851-8), GTM 151, Springer, 1994, Chapter IV, §§8–11, Theorem IV.8.2, Theorem IV.9.1, Theorem IV.9.4, and Ogg's Formula IV.11.1, pp. 354–393.
- John Tate, [*Algorithm for determining the type of a singular fiber in an elliptic pencil*](https://doi.org/10.1007/BFb0097582), in *Modular Functions of One Variable IV*, Lecture Notes in Mathematics 476, Springer, 1975, pp. 33–52.
