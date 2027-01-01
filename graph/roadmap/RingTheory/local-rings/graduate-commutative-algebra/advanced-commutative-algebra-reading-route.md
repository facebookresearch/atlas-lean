# Reading route: graduate commutative algebra

This route orders the graduate and elective part of commutative algebra kept in the wiki, from the
definitions to the central theorems. Rings are commutative with $1$; "local" means a ring with a
unique maximal ideal $\mathfrak m$ and residue field $\kappa$; most results assume a Noetherian
local ring and a finitely generated module. The basic course (Noetherian rings, localization,
flatness, integral extensions, Dedekind domains and discrete valuation rings) is assumed. The
scope chosen here is a standard second course in commutative algebra plus three electives: local
cohomology and duality, differentials and smoothness, and Gröbner bases, together with Tor, Ext and
Koszul complexes as tools. Topics such as the homological conjectures, rigidity of Tor, tight
closure, Macaulayfication and patching are outside it.

The main source throughout is the Stacks Project, version a04446e (28 July 2026), Chapter 10 (Commutative Algebra), with
Chapter 47 (Dualizing Complexes) and Chapter 51 (Local Cohomology) for the electives.

## 1. Adic filtrations, Artin–Rees and completion

1. $I$-filtrations, stability and the Rees algebra. An $I$-filtration of a module $M$ is a
   decreasing sequence of submodules $N_i$ with $I N_i \subseteq N_{i+1}$
   ([`Ideal.Filtration`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Filtration.lean#L51 "Ideal.Filtration")); it is stable when
   $I N_n = N_{n+1}$ for large $n$ ([`Ideal.Filtration.Stable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Filtration.lean#L172 "Ideal.Filtration.Stable")).
   The Rees algebra $R[IX] = \bigoplus_n I^n$ ([`reesAlgebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/ReesAlgebra.lean#L38 "reesAlgebra"),
   Stacks Definition 10.70.1) turns a filtration into a graded module, and a filtration by finitely
   generated submodules is stable exactly when that module is finitely generated
   ([`Ideal.Filtration.submodule_fg_iff_stable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Filtration.lean#L335 "Ideal.Filtration.submodule_fg_iff_stable"),
   the engine of the proof of Stacks Lemma 10.51.2).
2. [Artin–Rees lemma](../adic-and-derived-completion/artin-rees-lemma.md) and
   [Krull's intersection theorem](../adic-and-derived-completion/krull-intersection-theorem.md).
3. [Nakayama's lemma](../nakayama-lemma.md), used throughout.
4. [Adic completion](../adic-and-derived-completion/adic-completion/README.md): complete modules,
   flatness and Noetherianity of the completion.
5. [Cohen rings](../adic-and-derived-completion/adic-completion/cohen-ring.md) and the
   [Cohen structure theorem](../adic-and-derived-completion/adic-completion/cohen-structure-theorem.md).

Exercises: show that the $I$-adic and $J$-adic topologies agree when $\sqrt I = \sqrt J$ in a
Noetherian ring; compute the completion of $k[x]$ at $(x)$ and of $\mathbb Z$ at $(p)$; show that
Krull's intersection theorem fails for the ring of germs of smooth functions at $0$.

## 2. Length, Hilbert functions and dimension

1. [Length of a module](filtrations-and-hilbert-functions/module-length.md).
2. [Hilbert polynomials of graded modules](filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md)
   and the [multigraded Hilbert–Serre theorem](../../syzygies-and-resolutions/hilbert-serre.md).
   A rational series $p(t)/(1-t)^d$ over a field of characteristic $0$ has coefficients given
   eventually by a unique polynomial ([`Polynomial.existsUnique_hilbertPoly`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/HilbertPoly.lean#L203 "Polynomial.existsUnique_hilbertPoly")).
3. [Hilbert–Samuel function](filtrations-and-hilbert-functions/hilbert-samuel-function.md)
   and [its polynomial](filtrations-and-hilbert-functions/hilbert-samuel-polynomial.md).
4. [Krull dimension](../krull-dimension/README.md),
   [Krull's principal ideal theorem](../krull-principal-ideal-theorem.md),
   [Krull's height theorem](../krull-height-theorem.md) and
   [height as dimension of a localization](../height-equals-dimension-localization.md).
5. The [dimension theorem](filtrations-and-hilbert-functions/dimension-theorem.md):
   $\dim R$, the degree of the Hilbert–Samuel polynomial and the least number of generators of an
   $\mathfrak m$-primary ideal agree; a generating sequence of that length is a
   [system of parameters](filtrations-and-hilbert-functions/system-of-parameters.md).
6. [Hilbert–Samuel multiplicity](filtrations-and-hilbert-functions/hilbert-samuel-multiplicity.md)
   and the [associativity formula](filtrations-and-hilbert-functions/associativity-formula.md).

Exercises: compute the Hilbert–Samuel polynomial of $k[[x, y]]/(xy)$ and of $k[[x,y]]/(y^2 - x^3)$
and read off the dimension and the multiplicity (the normalized leading coefficient); show
$\dim k[[x_1, \ldots, x_n]] = n$ from the dimension theorem.

## 3. Regular sequences, depth and Cohen–Macaulay rings

1. [Regular sequences](../regular-sequence.md).
2. [Depth with respect to an ideal](../depth-and-regular-sequences/ideal-depth.md),
   [depth over a local ring](../depth-and-regular-sequences/local-depth.md) and
   [Rees's theorem](../depth-and-regular-sequences/depth-via-regular-sequences.md)
   comparing the Ext and regular-sequence definitions.
3. [Depth is at most dimension](../depth-and-regular-sequences/depth-at-most-dimension.md).
4. [Cohen–Macaulay modules](../depth-and-regular-sequences/cohen-macaulay-module.md)
   and [rings](../depth-and-regular-sequences/cohen-macaulay-local-ring.md),
   [their localizations](../depth-and-regular-sequences/cohen-macaulay-localization.md)
   and [the dimension formula](../depth-and-regular-sequences/cohen-macaulay-local-ring-dimension-formula.md).
5. [In the maximal ideal of a Noetherian local ring, regular sequences are the Koszul-regular sequences](../depth-and-regular-sequences/koszul-regular-iff-regular.md),
   the bridge to the Koszul complexes of Section 6.

Exercises: show that $k[[x, y]]/(x^2, xy)$ has depth $0$ and dimension $1$; show that a
one-dimensional Noetherian local domain is Cohen–Macaulay; show that $k[[x,y,z,w]]/(x,y) \cap (z,w)$
is not Cohen–Macaulay.

## 4. Regular local rings

1. [Regular local ring](../regular-local-rings/regular-local-ring.md) and
   [its associated graded ring](../regular-local-rings/associated-graded-polynomial.md).
2. [Regular local rings are domains](../regular-local-rings/regular-local-rings-are-domains/README.md)
   and [Cohen–Macaulay](../regular-local-rings/regular-local-cohen-macaulay.md).
3. [Power series over a regular local ring](../regular-local-rings/power-series-over-a-regular-local-ring/README.md).
4. [Localizations are regular](../regular-local-rings/localization-regular.md)
   and [regular local rings are factorial](../regular-local-rings/regular-local-ufd.md),
   both through the homological theory of Section 6.

Exercises: decide which of $k[[x,y]]/(y^2 - x^3)$, $k[[x,y,z]]/(xy - z^2)$ and $\mathbb Z_p[[x]]/(x^2 - p)$
are regular; show that a regular local ring of dimension one is a discrete valuation ring.

## 5. Gorenstein rings and complete intersections

1. [Injective dimension](../../syzygies-and-resolutions/projective-and-global-dimension/injective-dimension.md)
   and [Gorenstein local rings](../depth-and-regular-sequences/gorenstein-local-ring.md).
2. [Complete intersection local rings](../depth-and-regular-sequences/complete-intersection-local-ring.md).
3. The hierarchy regular $\Rightarrow$ complete intersection $\Rightarrow$ Gorenstein
   $\Rightarrow$ Cohen–Macaulay. A regular local ring is a complete intersection, its completion
   being a regular ring modulo the empty sequence;
   [complete intersections are Gorenstein](../depth-and-regular-sequences/complete-intersection-gorenstein.md),
   whose proof uses that [regular local rings are Gorenstein](../regular-local-rings/regular-local-gorenstein.md),
   and [Gorenstein implies Cohen–Macaulay](../depth-and-regular-sequences/gorenstein-cohen-macaulay.md).

Exercises: show that an Artinian local ring is Gorenstein exactly when its socle is
one-dimensional; check that $k[x,y]/(x^2, y^2)$ is Gorenstein and $k[x,y]/(x^2, xy, y^2)$ is not.

## 6. Homological methods: Tor, Ext, Koszul complexes and dimension

1. [Derived functors, Tor and Ext](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/README.md),
   including [extensions classified by $\mathrm{Ext}^1$](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/classification-of-short-exact-extensions-by-ext/README.md).
2. [Koszul complexes](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/koszul-complexes/koszul-complexes-of-finite-families/README.md),
   [their exactness for regular sequences](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/koszul-complexes/positive-degree-exactness-of-weakly-regular-kosz/README.md)
   and [the resulting resolutions](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/koszul-complexes/projective-resolutions-from-weakly-regular-koszu/README.md).
3. [Projective dimension](../../syzygies-and-resolutions/projective-and-global-dimension/projective-dimension.md),
   [of a quotient by a regular sequence](../../syzygies-and-resolutions/projective-and-global-dimension/projective-dimension-regular-quotient.md),
   and [global dimension](../../syzygies-and-resolutions/projective-and-global-dimension/global-dimension.md).
4. The [Auslander–Buchsbaum formula](../../syzygies-and-resolutions/projective-and-global-dimension/auslander-buchsbaum-formula.md)
   and [Serre's characterization of regular local rings](../../syzygies-and-resolutions/projective-and-global-dimension/serre-regularity-criterion.md).
5. [Hilbert's syzygy theorem](../../syzygies-and-resolutions/hilbert-syzygy.md) and
   [multigraded Betti numbers](../../syzygies-and-resolutions/multigraded-betti-numbers-and-poincar-series/README.md).

Exercises: compute $\mathrm{Tor}^R_i(\kappa, \kappa)$ for $R = k[[x,y]]$ with the Koszul complex;
use Auslander–Buchsbaum to find the projective dimension of $k[[x,y,z]]/(x, y) \cap (z)$ over
$k[[x,y,z]]$.

## 7. Local cohomology and duality

1. [Local cohomology](local-cohomology-and-duality/local-cohomology.md).
2. [Depth as the first nonvanishing local cohomology](local-cohomology-and-duality/depth-via-local-cohomology.md).
3. [Grothendieck's vanishing theorem](local-cohomology-and-duality/grothendieck-vanishing.md)
   and [nonvanishing in the top degree](local-cohomology-and-duality/top-local-cohomology-nonvanishing.md).
4. [Injective hulls](local-cohomology-and-duality/injective-hull.md),
   [the endomorphisms of the injective hull of the residue field](local-cohomology-and-duality/matlis-endomorphism-ring.md)
   and [Matlis duality](local-cohomology-and-duality/matlis-duality.md).
5. [Dualizing complexes](local-cohomology-and-duality/dualizing-complex.md),
   the [local duality theorem](local-cohomology-and-duality/matlis-and-local-duality.md),
   [canonical modules](local-cohomology-and-duality/canonical-module.md)
   and [local duality for Cohen–Macaulay rings](local-cohomology-and-duality/local-duality-cohen-macaulay.md).

Exercises: compute $H^i_{(x,y)}(k[x,y])$ with the Čech complex; show that a Noetherian local ring
is Cohen–Macaulay exactly when $H^i_{\mathfrak m}(R)$ is nonzero only for $i = \dim R$.

## 8. Differentials, smooth and étale algebras

1. [Kähler differentials](../../algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md),
   with their universal property $\operatorname{Hom}_S(\Omega_{S/R}, M) \cong \operatorname{Der}_R(S, M)$
   ([`KaehlerDifferential.linearMapEquivDerivation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Basic.lean#L355 "KaehlerDifferential.linearMapEquivDerivation"), Stacks Lemma 10.131.3),
   the first fundamental sequence $B \otimes_A \Omega_{A/R} \to \Omega_{B/R} \to \Omega_{B/A} \to 0$
   ([`KaehlerDifferential.exact_mapBaseChange_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Basic.lean#L781 "KaehlerDifferential.exact_mapBaseChange_map"), Stacks Lemma 10.131.7)
   and the conormal sequence $I/I^2 \to B \otimes_A \Omega_{A/R} \to \Omega_{B/R} \to 0$ for $B = A/I$
   ([`KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Basic.lean#L864 "KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange"), Stacks Lemma 10.131.9),
   and the [results on particular algebras](../../algebras-and-differentials/kahler-differentials-and-derivations/k-hler-differentials/README.md).
   Exercise: for $S = k[x, y]/(y^2 - x^3)$, show $\Omega_{S/k}$ is generated by $dx, dy$ with the
   single relation $2y\, dy = 3x^2\, dx$.
2. Formally smooth algebras
   ([`Algebra.FormallySmooth`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Basic.lean#L68 "Algebra.FormallySmooth")),
   characterized by lifting along square-zero thickenings
   ([`Algebra.FormallySmooth.iff_comp_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Basic.lean#L368 "Algebra.FormallySmooth.iff_comp_surjective"), Stacks Definition 10.138.1),
   and [smooth algebras](../../algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/smooth-algebra.md).
3. Formally unramified algebras, with $\Omega_{A/R} = 0$
   ([`Algebra.FormallyUnramified`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Unramified/Basic.lean#L55 "Algebra.FormallyUnramified"), Stacks Definition 10.148.1 and Lemma 10.148.3, [Tag 00UO](https://stacks.math.columbia.edu/tag/00UO)),
   formally étale algebras, both formally unramified and formally smooth
   ([`Algebra.FormallyEtale`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Basic.lean#L44 "Algebra.FormallyEtale"), Stacks Definition 10.150.1 and the remark after it),
   and étale algebras, formally étale of finite presentation
   ([`Algebra.Etale`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Basic.lean#L202 "Algebra.Etale"), Stacks Definition 10.143.1, equivalent by Lemma 10.150.3, [Tag 00UR](https://stacks.math.columbia.edu/tag/00UR));
   [finite étale algebras and the trace form](../../algebras-and-differentials/norms-traces-and-discriminants/tale-algebras-and-the-trace-form/README.md),
   and [localizations of smooth and étale algebras](../../algebras-and-differentials/localizations-of-smooth-and-tale-algebras/README.md).
4. The [Jacobian criterion over a field](../../algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/jacobian-criterion-over-a-field.md)
   and the local structure of [smooth](../../algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/smooth-algebras-are-locally-standard-smooth.md)
   and [étale](../../algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/etale-algebras-are-locally-standard-etale.md) algebras.
5. Geometric versions: [smooth morphisms of schemes](../../../AlgebraicGeometry/schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/README.md)
   and [étale morphisms](../../../AlgebraicGeometry/schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md).

Exercises: compute $\Omega_{B/A}$ for $B = A[x]/(f)$ and show that $B$ is étale over $A$ when $f$
is monic with $f'$ a unit in $B$; show that a finite field extension is étale exactly when it is
separable.

## 9. Gröbner bases and elimination

1. [Monomial orders](../../ideals-and-constructions/gr-bner-bases/monomial-order.md) and the
   [division algorithm](../../ideals-and-constructions/gr-bner-bases/division-algorithm.md).
2. [Gröbner bases](../../ideals-and-constructions/gr-bner-bases/is-groebner-basis.md),
   [ideal membership](../../ideals-and-constructions/gr-bner-bases/mem-iff-remainder-eq-zero.md)
   and [Buchberger's criterion](../../ideals-and-constructions/gr-bner-bases/is-groebner-basis-of-s-polynomial.md).
3. Dickson's lemma, in two equivalent forms: exponent vectors in finitely many variables are
   well-quasi-ordered
   ([`Finsupp.wellQuasiOrderedLE`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/PWO.lean#L36 "Finsupp.wellQuasiOrderedLE")),
   and every monomial ideal of $k[x_1, \ldots, x_n]$ is generated by finitely many monomials
   (Hassett Lecture 4, Proposition 4.1);
   [existence of finite Gröbner bases](../../ideals-and-constructions/gr-bner-bases/existence-of-groebner-bases.md)
   and [termination of Buchberger's algorithm](../../ideals-and-constructions/gr-bner-bases/buchberger-algorithm-terminates.md).
4. The [elimination theorem](../../ideals-and-constructions/gr-bner-bases/elimination.md).

Exercises: compute a Gröbner basis of $(x^2 - y, xy - 1)$ in lexicographic order and use it to
solve the system; eliminate $t$ from $x = t^2, y = t^3$ to find the cusp $y^2 = x^3$.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Chapter 10 (Commutative Algebra), <https://stacks.math.columbia.edu/tag/00AO>.
- The Stacks Project, version a04446e (28 July 2026), Chapter 47 (Dualizing Complexes), <https://stacks.math.columbia.edu/tag/08XG>.
- The Stacks Project, version a04446e (28 July 2026), Chapter 51 (Local Cohomology), <https://stacks.math.columbia.edu/tag/0DWN>.
- B. Hassett, *Math 465 Lecture Notes*, spring 2002, Lectures 2 to 5 (<https://www.math.brown.edu/bhassett/teaching/465spring02/465lec2.pdf>,
  <https://www.math.brown.edu/bhassett/teaching/465spring02/465lec3.pdf>, <https://www.math.brown.edu/bhassett/teaching/465spring02/465lec4.pdf>, <https://www.math.brown.edu/bhassett/teaching/465spring02/465lec5.pdf>).
- C. Huneke, *Commutative Algebra III*, lecture notes taken by A. Banerjee, A. De Stefani and B. Stone, University of Kansas, 2011, Chapter 1, <https://home.adelphi.edu/~bstone/commalg-notes/commalg-3/algebra-notes-iii.pdf>.
