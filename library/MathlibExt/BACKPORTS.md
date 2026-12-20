# Mathlib backports

These `MathlibExt` files hold Mathlib code that the pinned Mathlib lacks. Each
keeps the upstream copyright, license and authors, and a `BACKPORT` comment
names its upstream commit and local changes.

After a Mathlib bump, delete a file and repoint its importers only once the
pinned Mathlib has compatible versions of its declarations, or once no importer
needs it. A newer pin alone is not enough.

| File | Upstream | Remove when the pinned Mathlib has |
|---|---|---|
| `Algebra/Category/Grp/Monoidal.lean` | [PR #42860 at 4d9c97a](https://github.com/leanprover-community/mathlib4/blob/4d9c97ac1bb4deb8ce8e6005aca99087372c2d77/Mathlib/Algebra/Category/Grp/Monoidal.lean) | the symmetric monoidal closed structure on abelian groups under `⊗[ℤ]` |
| `Algebra/Category/Grp/ZModuleEquivalenceCompat.lean` | [PR #42860 at 4d9c97a](https://github.com/leanprover-community/mathlib4/blob/4d9c97ac1bb4deb8ce8e6005aca99087372c2d77/Mathlib/Algebra/Category/Grp/ZModuleEquivalence.lean) | `ModuleCat.intEquivalence` |
| `AlgebraicTopology/SimplicialSet/ProdStdSimplexCompat.lean` | [PR #42435 at e09070f](https://github.com/leanprover-community/mathlib4/blob/e09070f786c9fc0a688e6239d71230b618b045ff/Mathlib/AlgebraicTopology/SimplicialSet/ProdStdSimplex.lean) | `SSet.prodStdSimplex.mem_ofSimplex_obj_iff` |
| `AlgebraicTopology/SimplicialSet/StdSimplexCompat.lean` | [PR #42435 at e09070f](https://github.com/leanprover-community/mathlib4/blob/e09070f786c9fc0a688e6239d71230b618b045ff/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean) | the eight declarations listed in the file's header |
| `CategoryTheory/Limits/Shapes/EqualizersCompat.lean` | [PR #42860 at 4d9c97a](https://github.com/leanprover-community/mathlib4/blob/4d9c97ac1bb4deb8ce8e6005aca99087372c2d77/Mathlib/CategoryTheory/Limits/Shapes/Equalizers.lean) | `Fork.IsLimit.ofMono` and `Cofork.IsColimit.ofEpi` |
| `CategoryTheory/Localization/BousfieldCompat.lean` | [PR #42860 at 4d9c97a](https://github.com/leanprover-community/mathlib4/blob/4d9c97ac1bb4deb8ce8e6005aca99087372c2d77/Mathlib/CategoryTheory/Localization/Bousfield.lean) | `ObjectProperty.isLocal_of_isColimit` |
| `CategoryTheory/TrivialBundleWithFiberTerminal.lean` | [PR #41750 at 78cb073](https://github.com/leanprover-community/mathlib4/blob/78cb073b61a059e5450d7763216c398c12d8c89f/Mathlib/CategoryTheory/MorphismProperty/TrivialBundles.lean) | the terminal-base trivial bundles as data, not only as a `Prop` |
| `LinearAlgebra/TensorProduct/BasicCompat.lean` | [PR #42860 at 4d9c97a](https://github.com/leanprover-community/mathlib4/blob/4d9c97ac1bb4deb8ce8e6005aca99087372c2d77/Mathlib/LinearAlgebra/TensorProduct/Basic.lean) | `TensorProduct.liftAddEquivNat` and `TensorProduct.liftAddEquivInt` |
| `Probability/PaleyZygmund.lean` | [PR #40835 at f40c173](https://github.com/leanprover-community/mathlib4/blob/f40c173c1d2fbebef5c010f5443ae34ec1ed7023/Mathlib/Probability/PaleyZygmund.lean) | `ProbabilityTheory.paley_zygmund` |
| `Probability/ProbabilityMassFunction/Uniform.lean` | [v4.34.1 at d13f23b](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Probability/Distributions/Uniform.lean), retired in v4.35 | `PMF`-valued uniform samplers on finite sets and finite types (the `Measure`-valued ones do not count) |
