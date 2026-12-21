# Goerss–Hopkins–Miller realization of Morava E-theory

The assignment sending a perfect field $k$ of characteristic $p$ and a formal group $\Gamma$ of finite height $n \ge 1$ over $k$ to its Lubin–Tate Morava $E$-theory spectrum $E(k, \Gamma)$ lifts essentially uniquely to a functor into $E_\infty$-ring spectra. In particular, the extended Morava stabilizer group $\mathbb{G}_n$ acts on $E_n$ by $E_\infty$-ring automorphisms.

Let $\mathcal{FGL}_p$ be the groupoid whose objects are pairs $(k, \Gamma)$ consisting of a perfect field $k$ of characteristic $p$ and a one-dimensional commutative formal group $\Gamma$ of finite height $n \ge 1$ over $k$, and whose morphisms $(k, \Gamma) \to (k', \Gamma')$ are pairs consisting of a field homomorphism $i \colon k \to k'$ and an isomorphism $i^* \Gamma \xrightarrow{\sim} \Gamma'$. There is a functor from $\mathcal{FGL}_p$ to the $\infty$-category $\mathrm{CAlg}(\mathrm{Sp})$ of commutative ($E_\infty$) ring spectra sending $(k, \Gamma)$ to the Landweber-exact Lubin–Tate spectrum $E(k, \Gamma)$ with coefficients

$$
\pi_* E(k, \Gamma) \cong W(k)[[u_1, \dots, u_{n-1}]][u^{\pm 1}], \qquad |u| = -2,
$$

such that for all objects $(k, \Gamma)$ and $(k', \Gamma')$ of $\mathcal{FGL}_p$, the mapping space of $E_\infty$-ring maps is discrete with

$$
\pi_0 \operatorname{Map}_{\mathrm{CAlg}(\mathrm{Sp})}\bigl(E(k, \Gamma), E(k', \Gamma')\bigr) \cong \operatorname{Hom}_{\mathcal{FGL}_p}\bigl((k, \Gamma), (k', \Gamma')\bigr),
$$

and $\pi_m \operatorname{Map}_{\mathrm{CAlg}(\mathrm{Sp})}(E(k, \Gamma), E(k', \Gamma')) = 0$ for all $m \ge 1$. Specializing to $(\mathbb{F}_{p^n}, \Gamma_n)$ endows $E_n$ with a canonical coherent action of the extended Morava stabilizer group $\mathbb{G}_n$ through $E_\infty$-ring automorphisms.

## Expansion

The remaining inputs are:

- The universal Lubin–Tate deformation and Landweber exactness for each pair $(k, \Gamma)$ over a perfect field of characteristic $p$.
- The description of the completed cooperations $\pi_* L_{K(n)}(E_n \wedge E_n)$ as continuous functions from $\mathbb{G}_n$ to $\pi_* E_n$ and the corresponding étaleness results after reduction modulo powers of the maximal ideal.
- The Goerss–Hopkins obstruction theory for $E_\infty$ realizations and maps, the vanishing of the relevant André–Quillen obstruction groups for algebras with power operations, and the compatibility of the mapping-space identification with composition.

## Depends on

- [Perfect field](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md)
- [One-dimensional formal group laws](../../../../RingTheory/formal-power-series/formal-group-laws-and-cartier-modules/formal-group-law.md)
- [Commutativity of a formal group law](../../../../RingTheory/formal-power-series/formal-group-laws-and-cartier-modules/commutative-formal-group-law.md)
- [Height of a formal group law](../../complex-oriented-cohomology/formal-group-law-height-and-strict-isomorphisms/formal-group-height.md)
- [Base change of a formal group law](../../../../RingTheory/formal-power-series/formal-group-laws-and-cartier-modules/base-change-of-a-formal-group-law.md)
- [Isomorphism of formal group laws](../../../../RingTheory/formal-power-series/power-series-quotients-and-subrings/homomorphisms-and-isomorphisms-of-formal-group-l/law-iso.md)
- [Homotopy groups of a spectrum](../../stable-homotopy-theory/stable-homotopy-groups.md)
- [Path component of a point](../../../general-topology/path-component.md)
- [Higher homotopy groups of a pointed space](../../homotopy-theory/higher-homotopy-groups/homotopy-group.md)
- [Morava E-theory](../morava-e-theory.md)
- [Morava stabilizer group](morava-stabilizer-group.md)
- [Ring spectra](../../stable-homotopy-theory/ring-spectra.md)
- [Landweber exact functor theorem](../../complex-oriented-cohomology/landweber-exactness.md)

## Proof depends on

- [Reduction and completeness of Witt vectors over a perfect ring](../../../../NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/period-rings/ring-r-and-b-dr/witt-vectors-of-a-perfect-ring.md)
- [The smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md)
- [Chromatic localization](../chromatic-localization.md)
- [Bundled continuous maps](../../../function-spaces/continuous-maps-and-evaluation/bundled-continuous-maps.md)
- [Morava E-theory](../morava-e-theory.md)
- [Morava stabilizer group](morava-stabilizer-group.md)
- [Ring spectra](../../stable-homotopy-theory/ring-spectra.md)
- [Landweber exact functor theorem](../../complex-oriented-cohomology/landweber-exactness.md)

## Sources

- P. G. Goerss and M. J. Hopkins, [“Moduli spaces of commutative ring spectra”](https://doi.org/10.1017/CBO9780511529955.009), in *Structured Ring Spectra*, LMS Lecture Note Series **315**, Cambridge University Press, 2004, Section 7, Corollaries 7.6 and 7.7.
- C. Rezk, [“Notes on the Hopkins–Miller theorem”](https://doi.org/10.1090/conm/220/03095), in *Homotopy Theory via Algebraic Geometry and Group Representations*, Contemporary Mathematics **220**, AMS, 1998, 313–366.
