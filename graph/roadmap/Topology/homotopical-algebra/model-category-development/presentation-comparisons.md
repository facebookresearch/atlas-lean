# Quillen presentation comparisons and coherence

Compare sequential, symmetric and other spectrum presentations by Quillen adjunctions or zigzags of Quillen equivalences, under the hypotheses of the chosen comparison theorem. Retain the units and counits and their compatibility with shifts, stabilization and mappings. For composable Quillen functors, construct derived composition and identity comparisons with their coherence laws. Monoidal comparisons include their own source conditions.

## Depends on

- [Stable models for general T-spectra](stable-spectrum-models.md)
- [Weak preservation, replacement choices and accessibility](functorial-replacements.md)
- [Derived mapping objects and stable invariants](derived-mappings.md)
- [Closed symmetric monoidal stable structure](stable-monoidal-structure.md)
- [Quillen equivalence](../quillen-equivalences-and-their-recognition/is-quillen-equivalence.md)

## Proof depends on

- [The unit of a composite adjunction](../../../CategoryTheory/adjunctions-and-kan-extensions/composite-unit-components.md)
- [The counit of a composite adjunction](../../../CategoryTheory/adjunctions-and-kan-extensions/composite-counit-components.md)
- [Right cancellation of Quillen equivalences](../quillen-equivalences-and-their-recognition/cancel-right.md)

## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **6.1** Provide the specified Quillen adjunctions or zigzags between sequential, symmetric, and other supported spectrum presentations, and between compatible enriched base models.

- **6.2** prove Quillen equivalence under the stated hypotheses; expose derived units/counits and compatibility with shifts, stabilization, and mappings.

- **6.3** Give monoidal compatibility where available.

- **6.4** For composable Quillen functors, provide natural comparisons for derived composition and identity with their coherence laws.

## Source-specific criteria

### The cyclic-symmetry presentation criterion

Let V be a left proper cellular symmetric monoidal model category with cofibrant unit and generating cofibrations with cofibrant domains. Let C be a left proper cellular V-model category, and let T be cofibrant in V. Assume either that T is symmetric in Hovey’s Definition 10.2, with its specified unit interval and homotopy from the cyclic permutation of T cubed to the identity, or that the generating cofibrations of C have cofibrant domains and T is weakly equivalent to a symmetric object. Write G_C(X)=X⊗T, and let G_Σ be the tensor-with-T action on Sp^Σ(C,T) inherited from its V-model structure.

Hovey’s published Theorems 10.1 and 10.3, summarized by Corollary 10.4, give the two-leg zigzag of V-Quillen equivalences

Sp^Σ(C,T) → E ← Sp^N(C,G_C),

where E=Sp^N(Sp^Σ(C,T),G_Σ), with the stable model structures. The left leg is the free-zero ordinary-spectrum adjunction. The right leg is the free-zero symmetric-spectrum adjunction into E′=Sp^Σ(Sp^N(C,G_C),T), followed by the coordinate-switch isomorphism E′≅E constructed in the proof of Theorem 10.1. This particular coordinate switch retains the two T-actions and their twist compatibility.

Retain the two adjoint pairs L_Σ⊣R_Σ and L_N⊣R_N, their units η_i:Id→R_iL_i and counits ε_i:L_iR_i→Id, and the derived units and counits formed from them and the replacement maps. The resulting comparison of homotopy categories is the total right derived functor of R_N composed with the total left derived functor of L_Σ; its inverse uses the total right derived functor of R_Σ and the total left derived functor of L_N. Theorem 10.1 also gives the natural comparison of maps from F_0A to F_0B. This general criterion states a zigzag; direct sequential/symmetric adjunctions have the separate simplicial and topological source cases below.

### The direct simplicial and topological comparison cases

For the usual sphere coordinate in pointed simplicial sets, Hovey–Shipley–Smith’s published Theorem 4.2.5 states that the forgetful functor U:Sp^Σ→Sp^N and its left adjoint V form a Quillen equivalence of the stable model categories. Section 4.3 constructs V. Retain this adjunction’s original unit and counit and the derived comparison maps used in the proof.

For the based topological diagram spectra of Mandell–May–Schwede–Shipley, use the original prolongation–restriction adjunctions P⊣U. Proposition 3.2 supplies prolongation and the free-object comparison on the relevant diagram or spectrum indexing categories; Proposition 3.4 gives the sphere-module formulation in its stated monoidal scope. Lemma 10.1 gives Quillen behavior; Lemmas 10.2 and 10.3 give the indicated weak-equivalence creation and cofibrant-unit results. Theorem 10.4 proves the direct N/orthogonal and symmetric/orthogonal Quillen equivalences, as well as the separate orthogonal/W-space case. Corollary 10.5 proves the direct N/symmetric adjunction a Quillen equivalence by cancellation through orthogonal spectra. Retain η:Id→UP, ε:PU→Id and the full cofibrant-source/fibrant-target adjoint-map criterion for each pair.

The weak-equivalence creation assertions of Lemma 10.2 have their stated restriction functors; the symmetric-to-N forgetful functor is explicitly excluded from that assertion. Monoidal naturality of units and counits is supplied by Proposition 3.3 when the index functor is strong symmetric monoidal. The derived smash comparison involving N-spectra uses Theorem 0.3 and Section 11, rather than following from Quillen equivalence alone.

### Full derived compositor coherence

For composable left Quillen functors, their total left derived functors form a pseudofunctor; the analogous result holds for right Quillen functors. Their natural compositor and identity isomorphisms satisfy the associativity and unit coherence diagrams, including the pentagon and unit triangle laws. Shulman’s Theorem 3.2 states these laws. With chosen cofibrant replacements Q_C and Q_D, the left compositor is represented by

L_2 Q_D L_1 Q_C → L_2 L_1 Q_C,

using the original replacement counit q_D; the identity comparison uses q_C. Retain the dual original fibrant-replacement maps for right derived functors. Theorem 7.6 gives the double pseudofunctor of homotopy categories for mixed left/right derived transformations and mates, and Corollary 7.7 supplies the derived adjunction of each original Quillen adjunction. Retain its units, counits and triangle identities with these compositor constraints.

### Separate full-iteration and native comparison assertions

Treat higher-power stabilization and its closed transposes separately from the full function-iteration, monoid-axiom, all-stage Gamma and final stable-index comparison assertions. Each latter assertion retains its own source hypotheses, complete maps and coherence requirements; a finite family of stabilization or free-unit identities does not establish those larger assertions.

### The primary native comparison constructions

For the native sequential, symmetric and orthogonal indices, construct restriction, weighted-coend prolongation, full free-coefficient comparisons and the module/operator presentations, including the complete coend actions. Prove stable Quillen behavior, weak reflection at the cited fibrant scope, and units on every cofibrant source through the original maps F_n(S^n)→F_0(S^0), their shifted stabilization maps, cellular histories and retracts. Retain the full induced symmetric action, balancing, and tensor associativity/unit coherence. The additional orthogonal-to-W theorem uses the continuous category of finite based CW complexes and its full based mapping objects; it is a separate source case.

### The scope of native integer and stable tests

Native sequential/orthogonal, symmetric/orthogonal and sequential/symmetric comparisons use their actual model-local weak classes and quantify over every cofibrant source, fibrant target and original adjoint map. Orthogonal stable integer recognition applies to arbitrary endpoints. Symmetric raw homotopy-group tests retain the semistability boundary and must not replace the original local weak class.

### Original orthogonal Gamma and arbitrary-endpoint recognition

Retain the original maps γ_n:F_n(S^n)→F_0(S^0), their shifted stabilization maps, all sphere coefficients, free/evaluation maps and signed integer degrees. Derive orthogonal arbitrary-endpoint integer recognition using the actual replacement of an arrow, its unit/counit squares and the Gamma comparisons, then transfer both recognition directions back to the original endpoints. Free-zero co-Yoneda formulas do not supply the all-degree, all-cofibrant unit argument by themselves.

### The exact adopted native comparison scope

The adopted native presentation comparisons are sequential/orthogonal, symmetric/orthogonal and sequential/symmetric, with the complete all-cofibrant-source/fibrant-target criterion. Keep their original derived units, counits, replacement triangles and full free-coefficient comparisons. The orthogonal-to-W theorem is additional source context and requires its own carrier and model if adopted. Realization/singular is an alternative proof route, not a substitute for the original native comparison maps. Keep any ordered shifted-stabilization-word statement separate from a free-zero or free-sphere unit statement.

### Cancellation and the full derived-unit criterion

Prove right cancellation for composable Quillen adjunctions: equivalence of the second adjunction and of the composite implies equivalence of the first, using the full cofibrant-source/fibrant-target criterion. Prove the derived-unit recognition criterion from chosen fibrant replacements, actual trivial-cofibration inclusions, the complete derived-unit maps and weak reflection between fibrant objects. These general criteria still require the particular native unit and reflection hypotheses to be established.

### Complete native Kan composition

Construct the sequential/symmetric, symmetric/orthogonal and sequential/orthogonal weighted-coend adjunctions with all six prolongation and restriction functors. Compare the composite with the direct pair using both complete Hom directions, the full units, counits and triangles, and the literal composite unit/counit equations. Preserve every original coefficient map and enriched index action in both comparison directions.

### Complete free-zero Kan units

Construct the complete free-zero Kan unit and its operator-weight/co-Yoneda inverse for the sequential/orthogonal and symmetric/orthogonal pairs, for arbitrary coefficients. Identify the forward maps with the original Kan units and prove both inverse equations as whole natural transformations, retaining the coefficient right-unitor insertion. Treat the extension to all degrees and all cofibrant sources as a separate shifted/cellular unit argument.

### Related source criteria

- See [Coherent change of indexing and base](indexed-base-change.md#source-specific-criteria).
- See [Stable models for general T-spectra](stable-spectrum-models.md#source-specific-criteria).

## References

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://doi.org/10.1016/S0022-4049(00)00172-9), *Journal of Pure and Applied Algebra* 165 (2001), 63–127, Theorem 10.1 and its proof, Definition 10.2, Theorem 10.3 and Corollary 10.4. [Readable published PDF](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-symm.pdf).
- Mark Hovey, Brooke Shipley and Jeff Smith, [*Symmetric spectra*](https://doi.org/10.1090/S0894-0347-99-00320-3), *Journal of the American Mathematical Society* 13 (2000), 149–208, Theorem 4.2.5 and Section 4.3. [Readable published PDF](https://homepages.math.uic.edu/~bshipley/symmetric.pdf).
- Michael A. Mandell, J. Peter May, Stefan Schwede and Brooke Shipley, [*Model categories of diagram spectra*](https://doi.org/10.1112/S0024611501012692), *Proceedings of the London Mathematical Society* (3) 82 (2001), 441–512, Propositions 3.2–3.4, Lemmas 10.1–10.3, Theorem 10.4, Corollary 10.5 and Lemma A.2; Theorem 0.3 and Section 11 for derived smash comparisons. [Readable published PDF](https://www.math.uni-bonn.de/~schwede/MMSS.pdf).
- Michael Shulman, [*Comparing composites of left and right derived functors*](https://nyjm.albany.edu/j/2011/17-5p.pdf), *New York Journal of Mathematics* 17 (2011), 75–125, Theorem 3.2, Theorem 7.6 and Corollary 7.7.
- Mark Hovey, [*Model Categories*](https://doi.org/10.1090/surv/063), AMS, 1999, Theorem 1.3.7 and Theorem 1.4.3, for the derived comparison laws.
