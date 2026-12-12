# Localization and stabilization comparison

When the same left adjoint defines the spectrum coordinate before and after coefficient localization, the identity on coefficients induces a comparison on spectra. Free spectra carry the coefficient localizing maps into each degree. Their derived adjunctions explain the objectwise locality test alongside the stabilization test.

## Depends on

- [Stable models for general T-spectra](stable-spectrum-models.md)
- [Derived mapping objects and stable invariants](derived-mappings.md)
- [Closed symmetric monoidal stable structure](stable-monoidal-structure.md)
- [Enriched and monoidal left Bousfield localization](left-bousfield-localization.md)
- [Quillen equivalence](../quillen-equivalences-and-their-recognition/is-quillen-equivalence.md)

## Expansion

- **15.1** Compare sequential spectra over V and L_S V on their common underlying category.
- **15.2** Use the coefficient localization and the same coordinate adjunction to obtain the stable identity Quillen pair and, under the cellular hypotheses below, the sequential identity Quillen equivalence.
- **15.3** Compare the free images, their evaluations and the induced derived mapping tests in every degree.
- **15.4** For a tensor coordinate T, verify that tensoring cofibrant approximations of the coefficient localizing maps with T gives local equivalences.
- **15.5** Test the free images F_n(Qs) by objectwise locality and keep the original adjoint structure tests for stabilization.

## Source-specific criteria

### Quillen comparison on the original spectrum carrier

Let V be a left proper cellular model category, let S be a set of maps, and give L_S V the cellular left Bousfield localization. Fix the original adjunction G ⊣ U on V, with G left Quillen. Suppose G carries cofibrant approximations of S to S-local equivalences. The composite V → L_S V of G with the localization identity is left Quillen and inverts S after deriving. The left localization universal property makes G left Quillen on L_S V with the same right adjoint U. In particular, U preserves coefficient-local fibrant objects. For the tensor coordinate one takes G = (−) tensor T and U the right T-cotensor. [Hirschhorn, Proposition 3.3.18 and Theorems 3.3.19 and 4.1.1](https://doi.org/10.1090/surv/099)

For sequential spectra use the identity on coefficients and the identity comparison with G in Hovey's definition of a Quillen map of pairs. It gives the identity Quillen adjunction on the underlying sequential spectra, both for their projective models and for their stable models. The left adjoint carries each free spectrum F_n(A) to the free spectrum on the same coefficient A. For the symmetric version of the comparison, use the fixed C-action and the left proper cellular C-model category and cofibrant generating-domain hypotheses of Theorem 9.3. [Hovey, Definition 5.4, Proposition 5.5 and Theorem 9.3](https://doi.org/10.1016/S0022-4049(00)00172-9)

### Free images of the coefficient localizing family

Let Q be cofibrant replacement in V. For every s:A → B in S and every degree n, use F_n(Qs). On a stable fibrant spectrum X, the mapping-space test for this free map is the map from the derived maps out of QB into X_n to the derived maps out of QA into X_n. The left Quillen F_n takes cosimplicial resolutions of the cofibrant coefficients to cosimplicial resolutions of their free spectra. The ordinary free/evaluation adjunction in each resolution degree gives the derived mapping comparison, natural in Qs. Hence the cellular localization of the original stable model at all these free maps has fibrant objects exactly the level-fibrant spectra whose entries are S-local in V and whose adjoint G-structure maps are weak equivalences in V. The adjoint-structure test comes from the original free stabilization maps on the generating-cofibration domains and codomains. [Hirschhorn, Theorem 4.1.1 and Propositions 16.2.1 and 17.4.16](https://doi.org/10.1090/surv/099) [Hovey, Definition 3.3, Theorems 2.2 and 3.4, and Definition 8.7 and Theorem 8.8 for the symmetric case](https://doi.org/10.1016/S0022-4049(00)00172-9)

### Sequential stabilization after coefficient localization

Let V be a left proper cellular model category, S a set of maps, and G ⊣ U a Quillen endoadjunction of V. Let Q be a functorial cofibrant replacement in V and assume G(Qs) is an S-local equivalence for every s in S. Write P for the original projective model of sequential G-spectra, A for the localization of the original stable model at all F_n(Qs), and B for the stable model of sequential G-spectra over L_S V. The cellular existence and descent theorems give both models on the same category of spectra. The original generating cofibrations I still generate the coefficient cofibrations after localization. The free images F_n(I) detect the same projective trivial fibrations in every degree, so the stable localizations A and B have the same cofibrations and trivial fibrations as P. [Hirschhorn, Proposition 3.3.3, Proposition 3.3.18 and Theorem 4.1.1](https://doi.org/10.1090/surv/099) [Hovey, Theorem 1.13, Definition 3.3 and Theorem A.9](https://doi.org/10.1016/S0022-4049(00)00172-9)

In A the free-image tests require every entry X_n to be S-local fibrant, and the original stabilization test requires each adjoint bond X_n → U X_(n+1) to be a weak equivalence in V. In B the entries are again S-local fibrant, and the adjoint bonds are tested for weak equivalence in L_S V. Since U is right Quillen on L_S V, both ends of each bond are S-local fibrant. The local Whitehead theorem identifies the two tests, giving the same fibrant objects in A and B. [Hirschhorn, Theorem 3.2.13 and Proposition 17.4.16](https://doi.org/10.1090/surv/099) [Hovey, Theorem 3.4](https://doi.org/10.1016/S0022-4049(00)00172-9)

The identities from P to A and B are left Quillen. Apply the same projective cofibrant replacement functor to any map of spectra, and take functorial projective cosimplicial resolutions of the resulting cofibrant endpoints. The two identities preserve these resolutions, and the fibrant targets are the same in A and B. Thus the homotopy function complexes give the same weak-equivalence test in both models. Their fibrations then agree by lifting against the common trivial cofibrations. The identity is a Quillen equivalence with identical model classes on the original sequential spectrum category. [Hirschhorn, Propositions 16.2.1 and 17.5.4 and Theorem 17.7.7](https://doi.org/10.1090/surv/099) [Hovey, Proposition 5.5](https://doi.org/10.1016/S0022-4049(00)00172-9)

### Related source criteria

- See [Coherent change of indexing and base](indexed-base-change.md#source-specific-criteria).
- See [Enriched and monoidal left Bousfield localization](left-bousfield-localization.md#source-specific-criteria).
- See [Stable models for general T-spectra](stable-spectrum-models.md#source-specific-criteria).

## References

- Philip S. Hirschhorn, [*Model Categories and Their Localizations*](https://doi.org/10.1090/surv/099), AMS, 2003. [Readable text](https://doi.org/10.1090/surv/099) [2018 errata](https://math.mit.edu/~psh/MCATL-errata-2018-08-01.pdf)
- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://doi.org/10.1016/S0022-4049(00)00172-9), *Journal of Pure and Applied Algebra* 165 (2001), 63–127. [Readable published text](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-symm.pdf)
