# Localization of modules and algebras

Here $S$ denotes the sphere spectrum. For a commutative $S$-algebra
$R$, a family $X$ of homogeneous classes in $\pi_*R$ specifies which
suspended actions to invert. The telescope and all results about
$M[X^{-1}]$ below use a countably cofinal system of finite products
from $X$. The localization map starts at the original module $M$.

Localization at a cell module $E$ instead tests maps by smashing with
$E$. For a cell associative algebra over a $q$-cofibrant commutative
$S$-algebra, the localization map is an algebra inclusion. The extension
property concerns algebra maps and homotopies, not an equivalence of
whole derived mapping spaces. The unit in EKMM VIII, Theorem 4.2 starts
at $R$. Comparing the underlying modules for a general algebra $A$ is
a separate question.

## Mapping spaces in the point-set models

- [The mapping space axiom for a topological model category](topological-model-category.md)
- [Topological models for sphere algebras and their modules](module-models.md)
- [Topological models for algebras over a commutative sphere algebra](algebra-models.md)

## Inverting classes of the coefficient ring

- [The telescope of suspended coefficient actions](module-telescope.md)
- [Maps out of the localization telescope](module-universal-property.md)
- [Algebraic localization of a graded module](graded-module-localization.md)
- [Existence and uniqueness of the algebraic localization of a graded module](existence-of-graded-module-localizations.md)
- [Graded homotopy groups of a localized module](graded-homotopy.md)
- [Coefficient localization as a relative smash product](coefficient-localization-as-a-relative-smash.md)
- [Coefficient localization is independent of the order of the inverted classes](independence-of-the-order-of-inverted-classes.md)
- [Iterated coefficient localization](iterated-coefficient-localization.md)
- [Localization of a product in the derived module category](localized-product.md)

## Localization at a cell module

- [Equivalences, local objects and localization at a module](module-locality.md)
- [Strict extension into an E-local module](strict-extension-into-an-e-local-module.md)
- [Testing E-locality by acyclic cell inclusions](testing-e-locality-by-acyclic-cell-inclusions.md)
- [Free associative algebras preserve equivalences detected by a cell module](free-associative.md)
- [Pushing out an acyclic algebra subcomplex inclusion](cell-pushouts.md)
- [Localization of a cell associative algebra](cell-algebras.md)

## Changing the coefficient algebra

- [Smashing localization of modules](smashing.md)
- [Extension to the localized algebra on finite cell modules](finite-cell.md)
- [Coinduction from the regular algebra bimodule](coinduction-from-the-regular-algebra-bimodule.md)
- [The derived adjoint triple at an algebra unit](the-derived-adjoint-triple-at-an-algebra-unit.md)
- [Three descriptions of the category of local modules](local-categories.md)
- [Detecting smashing by restriction of scalars](smashing-criterion.md)
- [Wolbert’s comparison for smashing localization](smashing-equivalence.md)

## The Bousfield interpretation of coefficient inversion

For $E=R[X^{-1}]$, the first two statements give the two conditions for
$M\to E\wedge_R^{\mathbf L}M$ to be the Bousfield localization of $M$ at $E$.

- [The coefficient inversion map is an equivalence after smashing](coefficient-inversion-equivalence.md)
- [Locality of the target of coefficient inversion](coefficient-inversion-local-target.md)
- [Realizing coefficient localization as a cell algebra unit](cell-unit.md)

## Further scope

The following questions are distinct from the statements listed above.

- **Arbitrary sets of classes.** Without a countably cofinal system of
  products, the goal is a filtered homotopy colimit of suspended actions
  over a system cofinal among all finite products from $X$. This requires
  a coherent diagram and a map from $M$ at the empty product, not a
  choice of sequence in
  the [telescope notation of EKMM V, (1.11) and Definition 1.12](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=107).
- **Commutative cell algebras.** For a $q$-cofibrant commutative
  $S$-algebra $R$, a cell $R$-module $E$ and a cell commutative $R$-algebra
  $A$, the commutative case of [EKMM VIII, Theorem 2.2](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=173)
  calls for a subcomplex inclusion $A\hookrightarrow A_E$ of cell
  commutative $R$-algebras, an $E$-equivalence with $E$-local target
  on underlying modules. The goal is to extend each commutative
  $R$-algebra map $A\to B$ with $B$ local as an $R$-module for $E$
  across this inclusion, uniquely up to homotopy through commutative
  $R$-algebra maps. Retaining the associated $E_\infty$ structure is
  part of this comparison; see also
  [the operadic model](../concrete-e-infinity.md).
- **The underlying module of a localized algebra.** With $R$ as in the
  commutative case and $X$ as in the countably cofinal case, take a cell
  $R$-module representative $E$ of $R[X^{-1}]$. For a cell associative or
  cell commutative $R$-algebra $A$, the comparison sought in the derived
  category of $R$-modules is between the underlying map of
  $A\to A_E$ and the telescope unit $A\to A[X^{-1}]$, with target
  $A_E\simeq A[X^{-1}]\simeq R[X^{-1}]\wedge_R^{\mathbf L}A$ under $A$.
  The comparison concerns [EKMM VIII, Theorems 2.1–2.2](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=173),
  [V, Lemma 1.15](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=108)
  and [VIII, Proposition 4.1](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=179),
  not just the unit out of $R$ in VIII, Theorem 4.2.

## Source scope

These results concern ordinary $S$-module spectra. The coefficient
calculation is not an Ore localization theorem for arbitrary $E_1$ ring
spectra or a theorem about inverting tensor coordinates in presentable
categories. The comparison questions about full derived mapping spaces,
module localization and graded Ore localization in differential graded
algebras are separate. The dg reference below is not a source for any
of the spectral statements.

The change-of-scalars comparisons distinguish the category of local
modules from the whole module category over the new base. For comparisons
of model structures, see the separate hypotheses for
[monoidal localization](../left-bousfield-localization.md) and
[change of base](../indexed-base-change.md).

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  V, (1.11), Definition 1.12, Lemmas 1.13 and 1.15 and (1.14), pp. 94–95;
  VII, Definition 4.2 and Corollaries 4.8 and 4.10, pp. 141–142;
  VIII, §2, Theorems 2.1–2.2, pp. 159–162; Proposition 3.2, Theorems 3.3–3.4
  and Corollary 3.5, pp. 163–165; Proposition 4.1 and Theorem 4.2, p. 166.
- C. Braun, J. Chuang and A. Lazarev,
  [*Derived localisation of algebras and modules*](https://openaccess.city.ac.uk/id/eprint/19012/1/localisation.pdf),
  Advances in Mathematics **328** (2018), 555–622, for the dg comparison only:
  §3.2, Proposition 3.17 and Theorem 3.18; §4.2, Theorem 4.26;
  §5.2, Definition 5.12, Proposition 5.14 and Remark 5.17 (not read; unverified).
