# Positive models and rectification

Positive stable model structures on symmetric R-spectra support transferred models for strict commutative algebras and rectification from a concrete E-infinity operad. The positive cofibrations, the localization maps, symmetric orbit conditions and the replacement form of the unit axiom have distinct roles. The unit need not be positively cofibrant.

## Depends on

- [Stable models for general T-spectra](stable-spectrum-models.md)
- [Closed symmetric monoidal stable structure](stable-monoidal-structure.md)
- [Transfer to operadic algebras and modules](algebra-module-transfer.md)
- [A concrete E-infinity operad and algebra model](concrete-e-infinity.md)
- [Quillen equivalence](../quillen-equivalences-and-their-recognition/is-quillen-equivalence.md)

## Proof depends on

- [Cancelling an isomorphism from an invertible composite](../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/isomorphisms-between-objects/isomorphism-of-the-second-factor.md)
- [A lift makes an arrow a retract of its first factor](../../../CategoryTheory/morphism-and-object-properties/lifting-properties-and-factorization-systems/weak-factorization-systems-and-the-retract-argum/retract-of-the-first-factor.md)

## Expansion

- **10.1** Ordinary and positive stable $R$-module models under either published hypothesis and their identity Quillen equivalence
- **10.2** Transfer to strict commutative $R$-algebras and rectification of the concrete $E_\infty$ operad under the symmetric orbit conditions
- **10.3** Change-of-operad Quillen equivalence for a stable weak equivalence on every profile, including nullary profiles
- **10.4** Comparison adjunction between tensor-operadic algebras and strict commutative objects
- **10.5** Degree-zero cofibration rule, positive Omega and internal Hom tests, full symmetric power and orbit conditions, and both replacement-unit maps
- **10.6** Unit law for a cofibrant replacement of the possibly noncofibrant positive tensor unit

## Source-specific criteria

### Two published hypotheses for the R-module target

Let \(\mathcal C\) be a complete and cocomplete closed symmetric monoidal model category, and let \(R\) be a commutative monoid in its symmetric sequences, with Day convolution. Use either of the following hypotheses.

1. **Tractable spectral context.** The category \(\mathcal C\) is h-monoidal, flat, pretty small and tractable. Choose admissible models on \(\Sigma_m\)-objects as in Pavlov–Scholbach, Definition 2.3.3(1)–(4): they are tractable, their weak equivalences are the underlying weak equivalences, their cofibrations lie between projective and underlying cofibrations, and induction of the pushout product along \(\Sigma_p\times\Sigma_q\subset\Sigma_{p+q}\) is a left Quillen bifunctor. No cofibrancy of the components of \(R\) is imposed in this case.
2. **Cellular variant.** The category \(\mathcal C\) is h-monoidal, flat, cellular, cofibrantly generated, quasitractable and strongly admissibly generated. Use projective models on finite-group objects and assume that every underlying component \(R_m\), including \(R_0\), is cofibrant in \(\mathcal C\). These are the hypotheses of Pavlov–Scholbach, §9; Lemma 9.1 supplies the localization existence argument in place of combinatoriality.

Here flatness means that \(y\mathbin\square i\) is weak whenever \(y\) is a weak equivalence and \(i\) a cofibration. H-monoidality controls arbitrary coefficient tensors of cofibrations as h-cofibrations, with the corresponding acyclic condition. Pretty smallness uses an auxiliary cofibrantly generated model with the same weak equivalences, fewer cofibrations, and generating cofibrations with compact domains and codomains. Tractability includes local presentability and the cofibrant-source generation condition; quasitractability retains the latter condition. Strong admissible generation requires compactness of the chosen generating cofibration domains and codomains relative to the finite-family equivariant tensor/pushout-product cell classes. See *Symmetric operads*, §2.1, Definition 2.3.1 and §9, and *Admissibility*, Definition 2.1.

These are assumptions on the base \(\mathcal C\). The conclusions below concern \(\mathrm{Mod}_R\), and the operadic transfer conclusion concerns \(\mathrm{Mod}_R^{s,+}\).

### Positive level models and the exact level-zero rule

The ordinary and positive level models on R-modules are transferred from the corresponding models on symmetric sequences. Positive generating free-R maps occur only in degrees \(m>0\); positive level weak equivalences and fibrations are tested only in those degrees. Their degree-zero components are unrestricted. See Definitions 3.1.3–3.1.5 and the level-model construction in the proof of Theorem 3.2.1, or Lemma 9.1 for the cellular case.

A map of R-modules is a positive cofibration precisely when it is an ordinary cofibration and its level-zero component is an isomorphism. Here is the argument for arbitrary R. Every positive generating free-R map is an isomorphism at zero, and evaluation at zero preserves the cell colimits and retracts. Thus every positive cofibration is an ordinary cofibration and an isomorphism at zero. Conversely, factor an ordinary cofibration \(f\) with \(f_0\) an isomorphism as \(f=i\,p\), where \(i\) is a positive cofibration and \(p\) a positive level trivial fibration. Since \(i_0\) and \(f_0\) are isomorphisms, so is \(p_0\). Therefore \(p\) is an ordinary level trivial fibration. Lifting \(f\) against \(p\) exhibits \(f\) as an arrow retract of \(i\), proving the converse. For classical topological sphere spectra this rule is also stated explicitly in Mandell–May–Schwede–Shipley, Theorem 14.1.

In particular, a positive cofibrant object has initial level zero. If \(R_0\) is noninitial, the tensor unit R is not positive cofibrant.

### The original stabilization maps and monoidal saturation

Write \(G_m\) for the symmetric-sequence functor placing a \(\Sigma_m\)-object in degree m. The ordinary free/evaluation adjunction is

\[
F_m:\mathcal C\rightleftarrows\mathrm{Mod}_R:\operatorname{Ev}_m,
\qquad F_m(X)=R\otimes G_m(\Sigma_m\cdot X),
\]

where evaluation forgets both the R-module structure and the symmetric-group action. Let \(Q_{\mathcal C}R_m\to R_m\) be the base cofibrant replacement. Its ordinary adjoint defines the literal maps

\[
\xi_m^R:F_m(Q_{\mathcal C}R_m)\longrightarrow R,
\qquad m\geq0.
\]

Both the ordinary and positive versions of Definition 3.1.6 use this entire family, including \(\xi_0^R\). Replacing \(Q_{\mathcal C}R_m\) by a projective equivariant replacement of the given \(\Sigma_m\)-action changes the source family; such a replacement is not this definition. Remark 3.1.8 explains that the displayed ordinary adjoint computes the derived adjoint for positive degrees \(m\geq1\). That observation does not delete \(\xi_0^R\).

Define \(\mathrm{Mod}_R^{s}\) and \(\mathrm{Mod}_R^{s,+}\) by **symmetric monoidal** left Bousfield localization at these maps. By §2.1, the underlying localization uses the monoidal saturation: cofibrant replacements of the arrows \(\xi_m^R\) tensored with cofibrant R-modules. In the tractable case, one may tensor with the domains and codomains of the chosen generating cofibrations with cofibrant sources. Use the corresponding positive generators for the positive model. A plain localization at the displayed maps without this monoidal saturation is not the definition used in Theorems 3.2.1, 4.1 or 4.6.

### Fibrant objects and the positive Omega test

Theorem 3.2.1, with §9 for the cellular variant, constructs these monoidal localizations. Their cofibrations are unchanged. Fibrant objects W are level-fibrant in the selected ordinary or positive level model and satisfy

\[
\mathbf R\underline{\mathrm{Hom}}_R(\xi_m^R,W)
\quad\text{is a weak equivalence for every }m\geq0,
\]

where the derived internal Hom is computed in that selected level model. These are internal-Hom local tests, retaining all original indices.

For \(R=S(T)=\operatorname{Sym}(G_1T)\) with T cofibrant, the free/evaluation adjunction identifies these tests with the corresponding derived adjoint bonding-map tests in positive degrees. For classical simplicial or topological symmetric \(S^1\)-spectra, this is the positive Omega-spectrum condition
\(W_m\to\Omega W_{m+1}\) weak for \(m>0\), with no extra level-zero fibrancy requirement; see Mandell–May–Schwede–Shipley, Theorem 14.2.

The name “stable” in Definition 3.1.6 denotes this localization and does not by itself prove suspension stability for arbitrary R. Proposition 3.4.1 proves that suspension and loops are inverse Quillen equivalences when \(\mathcal C\) is pointed and \(R_1\) is weakly equivalent to \(S^1\otimes B\), where \(S^1\) is a cofibrant representative of the suspension of the tensor unit and B is cofibrant.

### Ordinary comparison and the replacement unit axiom

Proposition 3.3.1 identifies the ordinary and positive stable weak equivalences. The identity from the positive to the ordinary model is therefore a Quillen equivalence. This compares the two stable model structures on the same R-module category; it does not identify their level weak equivalences or their cofibrations.

Let \(q:Q^+R\to R\) be a positive stable cofibrant replacement of the tensor unit, and let X be positive cofibrant. The common stable weak class makes q an ordinary stable weak equivalence, and the level-zero rule makes X ordinarily cofibrant. Ordinary stable flatness from Proposition 3.4.2 then gives

\[
q\otimes_R X:Q^+R\otimes_R X\longrightarrow R\otimes_R X,
\qquad
X\otimes_R q:X\otimes_R Q^+R\longrightarrow X\otimes_R R
\]

as stable weak equivalences. Symmetry gives the second from the first. These are the replacement form of the positive **stable** unit axiom; no positive cofibrancy of R is required.

### Full finite-group orbit conditions

Proposition 3.5.1 proves symmetric flatness and symmetric h-monoidality of \(\mathrm{Mod}_R^{s,+}\). Explicitly, for a nonempty finite family of positive cofibrations \(v_i\), positive multiplicities \(n_i\),
\(G=\prod_i\Sigma_{n_i}\), and \(p=\mathop\square_i v_i^{\square n_i}\), the map

\[
y\mathbin\square_G p
\]

is a stable weak equivalence for every G-equivariant stable weak equivalence y. For an arbitrary G-equivariant coefficient Y, \(Y\otimes_G p\) is an h-cofibration, with the corresponding acyclic conclusion for families of trivial cofibrations. All coefficient actions and the complete product group are retained. The multi-index condition is needed for weak saturation, transfer and monoidal localization; see equations (3.5.2)–(3.5.3) and Remark 4.8. It is stronger than an assertion only about \(y\otimes_{\Sigma_n}X^{\otimes n}\).

These positive orbit conditions do not assert that the entire outer equivariant spectrum arrow is projectively cofibrant in an ordinary action model. Nullary operations remain in the operads and their algebra constructions; they are not removed by using positive multiplicities in this orbit condition.

### Transfer, underlying cofibrancy and strict commutative rectification

For a small set of colors W and a W-colored operad O **in R-modules**, Theorem 4.1 constructs a full transferred model on \(\operatorname{Alg}_O(\mathrm{Mod}_R)\), with weak equivalences and fibrations created in \((\mathrm{Mod}_R^{s,+})^W\). The tensor operations include empty profiles and constants. Theorem 4.1 with §9 has this same R-module target in the cellular case. In particular, the one-colored operad having R in every arity gives the model of strictly commutative R-algebras.

For the stronger underlying-cofibrancy assertion, impose Definition 2.3.3(5)'s strongly Y-admissible finite-action condition and require each component of the operadic unit map to lie in \(\operatorname{cof}(R\otimes Y)\). Theorem 4.4 then sends a positive cofibration of O-algebras with cofibrant source to an **ordinary** R-module cofibration. Its object consequence is ordinary underlying cofibrancy, not positive underlying cofibrancy. The empty and unary profiles are part of the unit-map hypothesis.

For a map \(\psi:O\to P\) of operads in R-modules, Theorem 4.6 gives the extension/restriction Quillen adjunction between these positive stable algebra models. If every profile component of \(\psi\), including nullary profiles, is a weak equivalence in the common stable weak class, this is a Quillen equivalence. Applied to the full augmented Barratt–Eccles operad, it gives the comparison with strict commutative algebras of Example 4.7. Proposition 3.5.1 supplies the symmetric h-monoidality and symmetric flatness used by this theorem.

For comparison with the general operadic criterion, Pavlov–Scholbach's *Admissibility*, Theorem 7.5, assumes a tractable symmetric monoidal model category, with weak equivalences stable under filtered colimits or strong admissible generation, and admissibility of both operads. Its criterion is weakness of \(\psi\circ A\) for every cofibrant color-family A. Symmetric flatness together with symmetric h-monoidality is a sufficient source for that criterion. In the present R-spectrum context those properties are proved by Proposition 3.5.1; they are not replaced by aritywise contractibility alone. The cellular R-spectrum extension is covered separately by §9 of *Symmetric operads*.

## References

- D. Pavlov and J. Scholbach, *Symmetric operads in abstract symmetric spectra*, Journal of the Institute of Mathematics of Jussieu **18** (2019), 707–758: §2.1, Definitions 2.3.1, 2.3.3 and 3.1.3–3.1.6, Remark 3.1.8, Theorem 3.2.1, Propositions 3.3.1, 3.4.1–3.4.2 and 3.5.1, Theorems 4.1, 4.4 and 4.6, Example 4.7, and §9/Lemma 9.1. [Published article](https://doi.org/10.1017/S1474748017000202); [published author reprint](https://jakobscholbach.github.io/reprints/Symmetric%20operads%20in%20abstract%20symmetric%20spectra.pdf).
- D. Pavlov and J. Scholbach, *Admissibility and rectification of colored symmetric operads*, Journal of Topology **11** (2018), 559–601: Definition 2.1, Remark 5.13 and Theorem 7.5. [Published article](https://doi.org/10.1112/topo.12008).
- M. A. Mandell, J. P. May, S. Schwede and B. Shipley, *Model categories of diagram spectra*, Proceedings of the London Mathematical Society **82** (2001), 441–512: Theorems 14.1–14.2. [Published article](https://doi.org/10.1112/S0024611501012692); [author PDF](https://www.math.uchicago.edu/~may/PAPERS/mmssLMSDec30.pdf).
