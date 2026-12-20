# Reading route: core graduate commutative algebra

This route covers the core of a first graduate course in commutative algebra, most of the scope of the course syllabus and lecture notes cited below and of the corresponding parts of the Stacks Project's chapter on commutative algebra: the spectrum, modules and flatness, localization, chain conditions, primary decomposition, integral dependence, Krull dimension, and discrete valuation rings and Dedekind domains. It is a chosen standard core, not a complete account of the subject; the syllabus's filtrations and Hilbert polynomials, in particular, are left beyond it. It assumes elementary ring theory: ideals and quotient rings, prime and maximal ideals, principal ideal and unique factorization domains, and polynomial rings. Completion, depth, regular and Cohen–Macaulay rings, and homological methods continue beyond it, as listed at the end.

Throughout, rings are commutative with identity, ring homomorphisms preserve the identity, and an integral domain is a nonzero ring without zero divisors. Each stage links wiki pages and cites further standard results through their Mathlib declarations at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842; Mathlib often states them for commutative semirings or in greater generality, which its statement makes precise. The stages follow the order of Gathmann's notes, definitions before the theorems that use them. The examples and exercises are standard and are meant to be worked by hand alongside each stage.

## 1. Prime ideals and the spectrum

- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../commutative-rings/ideals-and-ideal-operations/maximal-ideal-field.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-intersection-primes.md)
- [Units characterization of the Jacobson radical of a commutative ring](../commutative-rings/ideals-and-ideal-operations/jacobson-radical-unit-characterization.md)

Further standard results:

- The prime spectrum $\operatorname{Spec} R$, the set of prime ideals, with the zero loci $V(T) = \{\mathfrak p : T \subseteq \mathfrak p\}$ for $T \subseteq R$: [`PrimeSpectrum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Defs.lean#L34 "PrimeSpectrum") and [`PrimeSpectrum.zeroLocus`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Basic.lean#L137 "PrimeSpectrum.zeroLocus").
- The Zariski topology, whose closed sets are exactly the zero loci: [`PrimeSpectrum.zariskiTopology`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L124 "PrimeSpectrum.zariskiTopology"). Its closed points are the maximal ideals, and it is quasi-compact, though rarely Hausdorff: [`PrimeSpectrum.compactSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L289 "PrimeSpectrum.compactSpace").
- The nilradical, the ideal of nilpotent elements, is the intersection of all prime ideals, the case $I = 0$ of the radical page above: [`nilradical_eq_sInf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Nilpotent/Lemmas.lean#L53 "nilradical_eq_sInf").
- Prime avoidance: if an ideal $I$ is contained in the union of finitely many ideals $I_1, \dots, I_n$, all but at most two of which are prime, then $I \subseteq I_k$ for some $k$: [`Ideal.subset_union_prime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L1057 "Ideal.subset_union_prime").

Examples and exercises: describe $\operatorname{Spec} \mathbb Z$, $\operatorname{Spec} k[x]$ and $\operatorname{Spec} \mathbb Z[x]$ with their closed points; show that the sets $D(f) = \operatorname{Spec} R \setminus V(\{f\})$ form a basis of the topology and that $D(f) = \emptyset$ exactly when $f$ is nilpotent; show that $\operatorname{Spec} R$ is irreducible when the nilradical of $R$ is prime; show that prime avoidance fails for three ideals none of which is prime, using $(x, y) = (x) \cup (y) \cup (x + y)$ in $\mathbb F_2[x, y]/(x, y)^2$.

## 2. Modules, tensor products and flatness

- [Finitely generated module](../modules/finitely-generated-module.md)
- [Nakayama's lemma for finitely generated submodules](../local-rings/nakayama-lemma.md)
- [Nakayama's lemma for maps onto a finite module](../local-rings/nakayama-surjectivity-criterion.md)
- [Tensor products and multilinear algebra](../../LinearAlgebra/multilinear-algebra/README.md)
- [Tensoring with a flat module preserves exactness](../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md)
- [Ideal criterion for flatness of a module over a commutative ring](../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md)

Further standard results:

- The tensor product $M \otimes_R N$ of modules over a commutative ring: [`TensorProduct`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Defs.lean#L72 "TensorProduct").
- Cayley–Hamilton for finitely generated modules, the determinant trick: if $M$ is generated by $n$ elements, $n$ minimal, and $\varphi$ is an endomorphism of $M$ with $\varphi(M) \subseteq IM$ for an ideal $I$, then $\varphi^n + a_1 \varphi^{n-1} + \cdots + a_n = 0$ for some $a_j \in I^j$: [`LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/LinearMap.lean#L206 "LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero"). With $I = R$, every endomorphism of a finitely generated module is a root of a monic polynomial: [`LinearMap.exists_monic_and_aeval_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/LinearMap.lean#L232 "LinearMap.exists_monic_and_aeval_eq_zero").

Examples and exercises: compute $\mathbb Z/m \otimes_{\mathbb Z} \mathbb Z/n \cong \mathbb Z/\gcd(m, n)$ and $\mathbb Q \otimes_{\mathbb Z} \mathbb Z/n = 0$; show that $\mathbb Q$ is a flat $\mathbb Z$-module that is not projective; use Nakayama's lemma to show that a minimal generating set of a finitely generated module over a local ring lifts a basis of $M/\mathfrak m M$; deduce Nakayama's lemma from the determinant trick applied to the identity of $M$; show that a surjective endomorphism of a finitely generated module is injective.

## 3. Localization

- [Localization of a module at a multiplicatively closed subset](../../Algebra/modules/module-localization.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Residue field of a local ring](../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [An ideal is the intersection of its contracted localizations at maximal ideals](localization-of-rings-and-modules/localization-of-ideals-and-submodules/eq-i-inf-comap-map-localization-maximal.md)
- [Support of a module](../modules/module-support.md)

Further standard results:

- Local rings, those with exactly one maximal ideal, defined by asking that $0 \neq 1$ and that $a$ or $b$ be a unit whenever $a + b = 1$: [`IsLocalRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Defs.lean#L28 "IsLocalRing"); for commutative rings this is a unique maximal ideal, [`IsLocalRing.of_unique_max_ideal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Basic.lean#L71 "IsLocalRing.of_unique_max_ideal") and [`IsLocalRing.maximal_ideal_unique`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/MaximalIdeal/Basic.lean#L49 "IsLocalRing.maximal_ideal_unique").
- A localization $T^{-1}R$ is a flat $R$-module, so localization of modules is exact: [`IsLocalization.flat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Localization.lean#L37 "IsLocalization.flat").
- A module whose localizations at all maximal ideals vanish is zero: [`Module.subsingleton_of_localization_maximal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalProperties/Submodule.lean#L111 "Module.subsingleton_of_localization_maximal").
- A sequence $M \to N \to L$ is exact at $N$ if it is exact after localizing at every maximal ideal: [`exact_of_localized_maximal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalProperties/Exactness.lean#L119 "exact_of_localized_maximal"). With the exactness of localization, exactness, injectivity and surjectivity are local properties.

Examples and exercises: describe $\mathbb Z_{(p)}$, $\mathbb Z[1/n]$ and $k[x]_{(x)}$; show that $R_f = 0$ exactly when $f$ is nilpotent; show that the nilradical commutes with localization and that being reduced is a local property.

## 4. Noetherian and Artinian rings

- [A module is Noetherian iff every increasing chain of submodules stabilizes](../noetherian-and-artinian-rings/noetherian-acc.md)
- [Maximal condition for Noetherian modules](../noetherian-and-artinian-rings/noetherian-maximal-condition.md)
- [Finitely generated modules over a Noetherian ring are Noetherian](../noetherian-and-artinian-rings/finitely-generated-module-noetherian.md)
- [Hilbert basis theorem: a polynomial ring over a commutative Noetherian ring is Noetherian](../noetherian-and-artinian-rings/hilbert-basis-theorem.md)
- [Artinian ring](../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-ring.md)
- [A commutative Artinian ring has finitely many maximal ideals](../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-finitely-many-maximal.md)

Further standard results:

- The length of a module, the supremum of the lengths of strictly increasing chains of submodules, possibly infinite: [`Module.length`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L29 "Module.length"). It is zero exactly for the zero module, [`Module.length_eq_zero_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L46 "Module.length_eq_zero_iff"), and additive on short exact sequences, [`Module.length_eq_add_of_exact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L167 "Module.length_eq_add_of_exact").
- The Akizuki–Hopkins theorem: a commutative ring is Artinian if and only if it is Noetherian and every prime ideal is maximal: [`isArtinianRing_iff_isNoetherianRing_krullDimLE_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HopkinsLevitzki.lean#L177 "isArtinianRing_iff_isNoetherianRing_krullDimLE_zero").
- The Jacobson radical of an Artinian ring is nilpotent: [`IsArtinianRing.isNilpotent_jacobson`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Ring.lean#L54 "IsArtinianRing.isNilpotent_jacobson").
- The structure theorem: the spectrum of an Artinian ring is discrete, [an instance in `Mathlib/RingTheory/Spectrum/Prime/Noetherian.lean`, line 55](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Noetherian.lean#L55), and finite, since every prime ideal is maximal and [there are finitely many maximal ideals](../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-finitely-many-maximal.md); a ring with discrete spectrum is isomorphic to the product of its localizations at its finitely many maximal ideals, [`MaximalSpectrum.toPiLocalizationEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L766 "MaximalSpectrum.toPiLocalizationEquiv"); each factor is a local ring, and Artinian as a localization of an Artinian ring, [`IsArtinianRing.localization_artinian`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Ring.lean#L98 "IsArtinianRing.localization_artinian"). A reduced Artinian ring is the product of its residue fields: [`IsArtinianRing.equivPi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L622 "IsArtinianRing.equivPi").

Examples and exercises: show that $k[x_1, x_2, \dots]$ is not Noetherian and that its quotient by $(x_1, x_2^2, x_3^3, \dots)$ has a unique prime ideal; decompose $\mathbb Z/360\mathbb Z$ and $\mathbb Q[x]/(x^2(x-1)^3)$ as products of Artinian local rings; show that a finite-dimensional algebra over a field is Artinian; show that the length of $\mathbb Z/n\mathbb Z$ over $\mathbb Z$ is the number of prime factors of $n$ counted with multiplicity, and that $k[x]/(x^m)$ has length $m$ over itself.

## 5. Primary decomposition and associated primes

- [Lasker–Noether theorem: primary decomposition in a Noetherian module](../noetherian-and-artinian-rings/lasker-noether-theorem.md)
- [Over a Noetherian ring, the annihilator of a nonzero element lies in an associated prime](../noetherian-and-artinian-rings/associated-primes-of-modules/associated-primes-nonempty.md)
- [A finitely generated module over a Noetherian ring has only finitely many associated primes](../noetherian-and-artinian-rings/associated-primes-of-modules/associated-primes-finite.md)
- [The zero divisors on a module over a Noetherian ring are the elements of its associated primes](../noetherian-and-artinian-rings/associated-primes-of-modules/zero-divisors-associated-primes.md)
- [Minimal primes over the annihilator of a finitely generated module over a Noetherian ring are associated primes](../noetherian-and-artinian-rings/associated-primes-of-modules/minimal-primes-associated.md)

Further standard results:

- Associated primes: a prime $\mathfrak p$ is associated to an $R$-module $M$ when $\mathfrak p = \sqrt{\operatorname{Ann}(x)}$ for some $x \in M$, which over a Noetherian ring is the same as $\mathfrak p = \operatorname{Ann}(x)$: [`IsAssociatedPrime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L97 "IsAssociatedPrime") and [`Submodule.isAssociatedPrime_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L74 "Submodule.isAssociatedPrime_iff").
- Minimal primary decompositions, with distinct radicals and no superfluous component, exist whenever primary decompositions do: [`Submodule.exists_minimal_isPrimary_decomposition_of_isPrimary_decomposition`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Lasker.lean#L90 "Submodule.exists_minimal_isPrimary_decomposition_of_isPrimary_decomposition").
- The first uniqueness theorem: the radicals of the components of a minimal primary decomposition of $N$ are exactly the associated primes of $N$: [`Submodule.IsMinimalPrimaryDecomposition.image_radical_eq_associated_primes`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Lasker.lean#L127 "Submodule.IsMinimalPrimaryDecomposition.image_radical_eq_associated_primes").
- The second uniqueness theorem, on the components belonging to isolated sets of associated primes: [`Submodule.IsMinimalPrimaryDecomposition.comap_localized₀_eq_iInf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Lasker.lean#L197 "Submodule.IsMinimalPrimaryDecomposition.comap_localized₀_eq_iInf").

Examples and exercises: find two different minimal primary decompositions of $(x^2, xy)$ in $k[x, y]$ and check that their radicals agree; show that for the prime ideal $\mathfrak p = (\bar x, \bar z)$ of $k[x, y, z]/(xy - z^2)$ the power $\mathfrak p^2$ is not primary; compute $\operatorname{Ass}_{\mathbb Z}(\mathbb Z/n\mathbb Z)$.

## 6. Integral dependence

- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../integral-extensions/integral-extension.md)
- [The elements integral over a commutative ring form a subalgebra](../integral-extensions/algebraic-integers-ring.md)
- [A finite-type integral commutative algebra over a commutative ring is module-finite](../integral-extensions/integral-algebra-finite.md)
- [Transitivity of integrality](../integral-extensions/integrality-transitive.md)
- [For an integral extension R ⊆ S with S an integral domain, R is a field if and only if S is](../integral-extensions/integral-extension-field-criterion.md)
- [Noether normalization for nonzero finite-type commutative algebras over a field](../integral-extensions/noether-normalization.md)
- [Hilbert's Nullstellensatz](hilbert-s-nullstellensatz/README.md)

Further standard results, for an $R$-algebra $S$ integral over $R$ with structure map $\varphi$:

- Integrally closed domains, those containing every element of their field of fractions integral over them: [`IsIntegrallyClosed`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean#L74 "IsIntegrallyClosed"). A domain is integrally closed if its localizations at its nonzero maximal ideals are: [`IsIntegrallyClosed.of_localization_maximal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalProperties/IntegrallyClosed.lean#L69 "IsIntegrallyClosed.of_localization_maximal").
- Lying over: when $\varphi$ is injective, every prime ideal of $R$ is $\varphi^{-1}(\mathfrak q)$ for a prime ideal $\mathfrak q$ of $S$: [`Ideal.nonempty_primesOver`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingUp.lean#L356 "Ideal.nonempty_primesOver").
- Going up: if $\mathfrak q$ is a prime of $S$ and $\varphi^{-1}(\mathfrak q) \subseteq \mathfrak p$ for a prime $\mathfrak p$ of $R$, there is a prime $\mathfrak q' \supseteq \mathfrak q$ with $\varphi^{-1}(\mathfrak q') = \mathfrak p$: [`Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingUp.lean#L329 "Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime").
- Incomparability: if $\mathfrak q \subsetneq J$ with $\mathfrak q$ prime, then $\varphi^{-1}(\mathfrak q) \subsetneq \varphi^{-1}(J)$: [`Ideal.IsIntegral.under_lt_under`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingUp.lean#L238 "Ideal.IsIntegral.under_lt_under").
- A prime of $S$ is maximal if and only if its contraction is: [`Ideal.isMaximal_under_of_isIntegral_of_isMaximal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingUp.lean#L219 "Ideal.isMaximal_under_of_isIntegral_of_isMaximal") and [`Ideal.isMaximal_of_isIntegral_of_isMaximal_under`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingUp.lean#L175 "Ideal.isMaximal_of_isIntegral_of_isMaximal_under").
- The going-down property of an algebra: [`Algebra.HasGoingDown`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingDown.lean#L43 "Algebra.HasGoingDown"). It holds for flat algebras, [`Algebra.HasGoingDown.of_flat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingDown.lean#L153 "Algebra.HasGoingDown.of_flat"), and for an integral extension $R \subseteq S$ of domains with $R$ integrally closed, by [an instance in `Mathlib/RingTheory/IntegralClosure/GoingDown.lean`, line 47](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/GoingDown.lean#L47).

Examples and exercises: show that $\mathbb Z[i]$ and $\mathbb Z[(1 + \sqrt 5)/2]$ are integral over $\mathbb Z$ while $\mathbb Z[1/2]$ is not; show that $\mathbb Z[\sqrt{-3}]$ is not integrally closed and find its integral closure; show that the integral closure of $k[x, y]/(y^2 - x^3)$ is $k[t]$ through $x = t^2$, $y = t^3$; describe the primes of $\mathbb Z[i]$ over $2$, $3$ and $5$; show that going down fails for $\mathbb Z \to \mathbb Z \times \mathbb Z/2\mathbb Z$, $n \mapsto (n, n \bmod 2)$.

## 7. Krull dimension

- [Krull dimension](../local-rings/krull-dimension/README.md), with its invariance under injective integral maps
- [The height of a prime ideal of a commutative ring equals the Krull dimension of the localization at it](../local-rings/height-equals-dimension-localization.md)
- [Krull's principal ideal theorem for commutative Noetherian rings](../local-rings/krull-principal-ideal-theorem.md)
- [Krull's height theorem for commutative Noetherian rings](../local-rings/krull-height-theorem.md)
- [The Krull dimension of a Noetherian local ring is at most the number of generators of its maximal ideal](../local-rings/noetherian-local-dimension-bound.md)
- [Artin–Rees lemma for modules over a commutative Noetherian ring](../local-rings/adic-and-derived-completion/artin-rees-lemma.md)
- [Krull's intersection theorem for finitely generated modules over a Noetherian local ring](../local-rings/adic-and-derived-completion/krull-intersection-theorem.md)

Further standard results:

- For a Noetherian ring $R$, $\dim R[x] = \dim R + 1$: [`Polynomial.ringKrullDim_of_isNoetherianRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Polynomial.lean#L108 "Polynomial.ringKrullDim_of_isNoetherianRing").

Examples and exercises: show that $\dim k[x_1, \dots, x_n] = n$ using Noether normalization and going up; show that $\dim \mathbb Z[x] = 2$; find a Noetherian domain with maximal ideals of different heights.

## 8. Discrete valuation rings and Dedekind domains

- [Dedekind domains are the integrally closed Noetherian domains of dimension at most one](../dedekind-domains/characterizations-of-dedekind-domains/integrally-closed-dimension-leone-iff-is.md)
- [DVR localizations in a Noetherian domain](../dedekind-domains/characterizations-of-dedekind-domains/is-discrete-valuation-ring-localization.md)
- [Unique factorisation of ideals in a Dedekind domain](../dedekind-domains/ideal-unique-factorization.md)
- [Invertible fractional ideals](../dedekind-domains/invertible-fractional-ideals/README.md)
- [Ideal class group](../dedekind-domains/ideal-class-group/README.md)
- [Krull–Akizuki theorem](../valuation-rings/krull-akizuki-theorem/README.md)
- [The ring of integers of a number field is a Dedekind domain](../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers-dedekind.md)

Further standard results:

- Valuation rings, the integral domains whose elements are totally ordered by divisibility: [`ValuationRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/ValuationRing.lean#L63 "ValuationRing").
- Discrete valuation rings, the local principal ideal domains that are not fields: [`IsDiscreteValuationRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/DiscreteValuationRing/Basic.lean#L56 "IsDiscreteValuationRing"). For a Noetherian local domain $R$ that is not a field, with maximal ideal $\mathfrak m$ and residue field $k = R/\mathfrak m$, being a discrete valuation ring is equivalent to being a valuation ring, to being a Dedekind domain, to being integrally closed with exactly one nonzero prime, to $\mathfrak m$ being principal, to $\dim_k \mathfrak m/\mathfrak m^2 = 1$, and to every nonzero ideal being a power of $\mathfrak m$: [`IsDiscreteValuationRing.TFAE`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/DiscreteValuationRing/TFAE.lean#L208 "IsDiscreteValuationRing.TFAE").
- Dedekind domains, the Noetherian integrally closed domains in which every nonzero prime is maximal: [`IsDedekindDomain`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/DedekindDomain/Basic.lean#L149 "IsDedekindDomain"). This convention, also that of the Stacks Project, includes fields; Gathmann's Definition 13.1 asks for dimension exactly one and so excludes them. The integral closure of a Dedekind domain in a finite separable extension of its fraction field is a Dedekind domain: [`integralClosure.isDedekindDomain`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/DedekindDomain/IntegralClosure.lean#L234 "integralClosure.isDedekindDomain").

Examples and exercises: factor $(6)$ into prime ideals in $\mathbb Z[\sqrt{-5}]$ and show that $(2, 1 + \sqrt{-5})$ is not principal; show that $k[x]_{(x)}$ and $\mathbb Z_{(p)}$ are discrete valuation rings with uniformizers $x$ and $p$; show that a Dedekind domain with finitely many primes is a principal ideal domain.

## Beyond this route

The following continue the subject and are not part of the core above: filtrations, Hilbert polynomials and Hilbert–Samuel functions, [adic completion](../local-rings/adic-and-derived-completion/adic-completion/README.md), [depth and regular sequences](../local-rings/depth-and-regular-sequences/README.md), [regular local rings](../local-rings/regular-local-rings/README.md), Cohen–Macaulay rings, [Henselian rings and Hensel's lemma](../valuation-rings/henselian-rings-and-hensel-s-lemma/README.md), [syzygies and free resolutions](../syzygies-and-resolutions/README.md), [Kähler differentials](../algebras-and-differentials/kahler-differentials-and-derivations/k-hler-differentials/README.md) and [ramification theory](../ramification/README.md).

## Sources

- Andreas Gathmann, *Commutative Algebra*, class notes, TU Kaiserslautern, 2013/14, Chapters 1–13, https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf (the order of the stages; in particular Propositions 6.21 and 6.27 for localization, 7.16, 7.17 and 7.20 for Artinian rings, Definitions 8.20 and 8.25, Corollary 8.21 and Propositions 8.27 and 8.34 for primary decomposition, Propositions 9.18, 9.20, 9.24 and 9.27 and Corollary 9.21 for integral extensions, Propositions 12.8 and 12.14 for valuation rings, and Definition 13.1 and Lemma 13.3 for Dedekind domains).
- The Stacks Project Authors, *The Stacks Project*, version a04446e (28 July 2026), Chapter 10, Commutative Algebra, [Tag 00AO](https://stacks.math.columbia.edu/tag/00AO). In particular:
    - Section [10.9](https://stacks.math.columbia.edu/tag/00CM) (Localization).
    - Section [10.12](https://stacks.math.columbia.edu/tag/00CV) (Tensor products).
    - Section [10.15](https://stacks.math.columbia.edu/tag/00DR) (Miscellany), Lemma [10.15.2](https://stacks.math.columbia.edu/tag/00DS) (prime avoidance).
    - Section [10.16](https://stacks.math.columbia.edu/tag/05G6) (Cayley-Hamilton), Lemma [10.16.3](https://stacks.math.columbia.edu/tag/05G7).
    - Section [10.17](https://stacks.math.columbia.edu/tag/00DY) (The spectrum of a ring), Definitions [10.17.1](https://stacks.math.columbia.edu/tag/00DZ) and [10.17.3](https://stacks.math.columbia.edu/tag/00E1), and Lemma [10.17.8](https://stacks.math.columbia.edu/tag/00E8).
    - Section [10.20](https://stacks.math.columbia.edu/tag/07RC) (Nakayama's lemma).
    - Section [10.23](https://stacks.math.columbia.edu/tag/00EN) (Glueing properties), Lemma [10.23.1](https://stacks.math.columbia.edu/tag/00HN).
    - Section [10.36](https://stacks.math.columbia.edu/tag/00GH) (Finite and integral ring extensions), Lemmas [10.36.17](https://stacks.math.columbia.edu/tag/00GQ), [10.36.20](https://stacks.math.columbia.edu/tag/00GT) and [10.36.22](https://stacks.math.columbia.edu/tag/00GU).
    - Section [10.37](https://stacks.math.columbia.edu/tag/037B) (Normal rings).
    - Section [10.38](https://stacks.math.columbia.edu/tag/037E) (Going down for integral over normal), Proposition [10.38.7](https://stacks.math.columbia.edu/tag/00H8).
    - Section [10.39](https://stacks.math.columbia.edu/tag/00H9) (Flat modules and flat ring maps), Lemmas [10.39.18](https://stacks.math.columbia.edu/tag/00HT) and [10.39.19](https://stacks.math.columbia.edu/tag/00HS).
    - Section [10.41](https://stacks.math.columbia.edu/tag/00HU) (Going up and going down).
    - Section [10.50](https://stacks.math.columbia.edu/tag/00I8) (Valuation rings).
    - Section [10.52](https://stacks.math.columbia.edu/tag/00IU) (Length), Lemma [10.52.3](https://stacks.math.columbia.edu/tag/00IV).
    - Section [10.53](https://stacks.math.columbia.edu/tag/00J4) (Artinian rings).
    - Section [10.60](https://stacks.math.columbia.edu/tag/00KD) (Dimension), Lemma [10.60.5](https://stacks.math.columbia.edu/tag/00KH).
    - Section [10.63](https://stacks.math.columbia.edu/tag/00L9) (Associated primes).
    - Section [10.119](https://stacks.math.columbia.edu/tag/00P7) (Around Krull–Akizuki), Lemma [10.119.7](https://stacks.math.columbia.edu/tag/00PD).
    - Section [10.120](https://stacks.math.columbia.edu/tag/034O) (Factorization), Lemmas [10.120.17](https://stacks.math.columbia.edu/tag/034X) and [10.120.18](https://stacks.math.columbia.edu/tag/09IG).
- MIT OpenCourseWare, 18.705 Commutative Algebra, Fall 2008, syllabus, https://ocw.mit.edu/courses/18-705-commutative-algebra-fall-2008/pages/syllabus/ (the scope of a standard graduate course: rings and ideals, modules, integral dependence, localization, primary decomposition, Dedekind domains, dimension theory, tensor products and length).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the declarations linked above.
