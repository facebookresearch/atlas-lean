/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Centralizer
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Equivariant
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Reconstruction

/-!
# Uchida's theorem for global function fields

Every topological group isomorphism between absolute Galois groups of two global function
fields is induced by a unique isomorphism between their separable closures that sends one
function field to the other. This theorem, first proved by Kôji Uchida (*Isomorphisms of Galois
groups of algebraic function fields*, Annals of Mathematics 106 (1977), no. 3, 589–598, Main
Theorem), is formalized here. The formalization makes no claim of independence or priority.

## Map of the proof

Files are in the folder `UchidaGlobalFunctionField`, and statements in the namespace
`MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal`. `K` is a global function field,
that is, `FunctionField F K` for a finite field `F`; `p` is its characteristic and `K'` a separable
closure. `A` and `B` are valuation subrings of a separable closure, always other than the whole
field, and `D_A` and `I_A` are the decomposition and inertia groups of `A` in the absolute Galois
group. For a natural number `n`, an element `s` of a topological group is pro-`n` if every open
subgroup contains some `s ^ (n ^ k)`. `ℓ` is a prime. `K₁`, `K₂`, their separable closures `K₁'`,
`K₂'` and `ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)`, a group isomorphism and a homeomorphism, are those of
the theorem.

### 1. Uniqueness, and what has to be constructed

- `Centralizer`: at most one ring isomorphism `σ : K₂' ≃+* K₁'` has `ϕ g = σ⁻¹ ∘ g ∘ σ` for all `g`
  (`ringEquiv_eq_of_forall_conj`). Indeed, a ring automorphism of `K₁'` commuting with `Gal(K₁'/K₁)`
  preserves every intermediate field. On each `K₁(y)` with `y ∈ K₁'`, Kummer theory (`Kummer`) and
  the places of `K₁(y)` (`FunctionFieldKummer`, `PlacesOfClosure`) show that its restriction is the
  identity.
- `Equivariant`: if a ring isomorphism `σ : K₂' ≃+* K₁'` is equivariant, that is,
  `σ (ϕ g y) = g (σ y)` for all `g` and `y`, then it maps `K₂` onto `K₁` and `ϕ g = σ⁻¹ ∘ g ∘ σ` for
  all `g` (`range_map_eq_of_equivariant`, `conj_eq_of_equivariant`). So the theorem needs one
  equivariant `σ`, which the other parts construct.

### 2. Decomposition and inertia groups of one field

- `DecompositionDeterminesPrime`: `D_A ≤ D_B` implies `A = B` (`eq_of_decompositionSubgroup_le`), by
  Artin–Schreier equations (`ArtinSchreier`) and conjugacy under `Gal(K'/E)` of valuation subrings
  of `K'` lying over the same place of a finite intermediate field `E` of `K'/K` (`Transitivity`).
  Part 3 uses this to turn inclusions of decomposition groups into equalities.
- `InertiaCorrespondence`: for `n ≠ 0` divisible by `p`, `I_A` is the largest subgroup of `D_A` that
  is normalised by `D_A` and has only pro-`n` commutators
  (`isNormalProPowCommutator_inertiaSubgroupIn` and
  `le_inertiaSubgroupIn_of_isNormalProPowCommutator`). This characterisation is preserved by
  topological isomorphisms of the ambient absolute Galois groups, so part 3 can transport `I_A` by
  `ϕ` once it matches `D_A`. The proof studies how `D_A` and `I_A` act on roots of unity
  (`LocalStructure`, `CyclotomicPrimes`) and on other roots of elements of `K` (`WildInertia`,
  `TameInertia`).
- `Uniqueness`, with `ProEll`: for `ℓ` other than `2` and `p`, a pro-`ℓ` element `s ≠ 1` of
  `Gal(K'/K)` lies in `D_A` for at most one `A`
  (`eq_of_mem_decompositionSubgroup_of_isProPowElement`).
- `Gluing`: let `ℓ` be other than `2` and `p`, and let a closed subgroup `M` of `Gal(K'/K)` contain
  a pro-`ℓ` element `s ≠ 1` of `I_A`. If `M` also contains every `h ∈ D_A` for which some pro-`ℓ`
  element `t ≠ 1` of `M` has `h⁻¹ * t * h ∈ M`, then `D_A ≤ M`
  (`decompositionSubgroup_le_of_absorbing`). Part 3 uses this and `Uniqueness` to go from a small
  subgroup of `D_A` to `D_A`.

### 3. The isomorphism matches decomposition groups and inertia groups

- `LocalGlobal`: a topological group is of local type at `ℓ` (`IsLocalType`) if all its elements are
  pro-`ℓ`, some surjective homomorphism to `ℤ/ℓ × ℤ/ℓ` has an open kernel, and it is transfer rigid
  at `ℓ` (`IsTransferRigid`), a condition on its homomorphisms to `ℤ/ℓ` with open kernel and on
  those of their kernels. Topological isomorphisms preserve all this.
- `LocalType`: for `ℓ` other than `2` and `p`, `D_A` has a closed subgroup of local type at `ℓ` that
  contains some `s ≠ 1` of `I_A` (`exists_isLocalType_le_decompositionSubgroup`).
- `Henselian`: conversely, for `ℓ > 3` other than `p`, every closed subgroup `T` of `Gal(K'/K)` of
  local type at `ℓ` lies in `D_B` for some `B` (`exists_le_decompositionSubgroup_of_isLocalType`).
  Write `E` for the fixed field of `T`. The pro-`ℓ` condition ensures that `T` fixes a primitive
  `ℓ`-th root of unity (`ProEll`). For `x ∈ E` not an `ℓ`-th power in `E`, transfer rigidity gives
  `1 - x = x ^ i * h ^ ℓ` for some `i : ℕ` and `h ∈ E` (`Rigidity`). Together with two independent
  classes, this gives a proper valuation subring of `E` in which every principal unit is an `ℓ`-th
  power in `E` (`RigidLine`, `RigidValuation`, `FixedFieldValuation`). Using `KummerValuation`,
  `Henselian` shows that `T` preserves every extension of this valuation subring to `K'`.
- `Henselian`: for every `A` of `K₁'`, some `B` of `K₂'` has `ϕ(D_A) ≤ D_B`
  (`exists_decompositionSubgroup_map_le_of_localGlobal`). For `ℓ > 3` other than both
  characteristics, the last two statements give this for a small subgroup of `D_A`, and `Uniqueness`
  and `Gluing` extend it to `D_A`.
- `Reconstruction`: for every `A` of `K₁'`, exactly one `B` of `K₂'` has `ϕ(D_A) = D_B`
  (`existsUnique_decompositionSubgroup_map_eq`), by the previous statement for `ϕ` and `ϕ⁻¹` and by
  `DecompositionDeterminesPrime`. If `ϕ(D_A) = D_B`, then `ϕ(I_A) = I_B` (`inertiaSubgroup_map_eq`),
  by `InertiaCorrespondence` with `n` the product of the two characteristics, which are not yet
  known to agree.

Call `A` and `B` matched if `ϕ(D_A) = D_B`. Each statement of parts 4 and 5 names those of the
following properties of `ϕ` that it assumes. Part 3 has proved the first three, and part 4 proves
the other two.

- (D) Every `A` of `K₁'` is matched with some `B` of `K₂'`.
- (D') Every `B` of `K₂'` is matched with some `A` of `K₁'`.
- (I) If `A` and `B` are matched, then `ϕ(I_A) = I_B`.
- (P) `F₁` and `F₂`, the finite fields of `K₁` and `K₂`, have the same characteristic `p`.
- (C) Let `m` be invertible in `K₁` and in `K₂`, and let `ζ ∈ K₁'` and `ζ' ∈ K₂'` be primitive
  `m`-th roots of unity. If `g ∈ Gal(K₁'/K₁)` has `g ζ = ζ ^ k`, then `ϕ g ζ' = ζ' ^ k`.

### 4. Equal characteristic and roots of unity

- `CyclotomicMatching`: if `A` and `B` are matched and `ϕ(I_A) = I_B`, then (C) holds for all
  `g ∈ D_A` (`pow_eq_of_decompositionSubgroup_map_eq`), because every homomorphism with open kernel
  from `I_A` to the `m`-th roots of unity is a power of the tame character.
- `ReconstructionSteps`: (D) and (I) imply (P) (`ringChar_eq_of_local_correspondence`). Let `Q` be
  the size of the residue field of `A ∩ K`. For each primitive `m`-th root of unity `ζ` with `m`
  invertible in `K`, every `g ∈ D_A` sends `ζ` to `ζ ^ (Q ^ i)` for some `i : ℕ`, and some `g ∈ D_A`
  sends `ζ` to `ζ ^ Q` (`FrobeniusImage`). If the characteristics differed, applying
  `CyclotomicMatching` and `PrimePowerDivisors` in both directions would give equal residue-field
  sizes for `A ∩ K₁` and `B ∩ K₂` at matched `A` and `B`, which is impossible.
- `SplitCompletely`: a homomorphism with open kernel from `Gal(K'/K)` to a group is trivial if it is
  trivial on every `D_A` (`eq_one_of_forall_decompositionSubgroup`), because no finite Galois
  extension of `K` other than `K` splits completely at every place, by a count of effective
  divisors. So (D) and (I) imply (C) (`pow_eq_of_local_correspondence` in `ReconstructionSteps`).
- `RootIso`, with `TameRatio`: (D), (D'), (I), (P) and (C) imply that some `ι : K₁' → K₂'` has the
  properties `IsRootIso ϕ ι` and `IsTameCompat ϕ ι` (`exists_rootIso_isTameCompat`). The first says
  that, for every `m` invertible in `K₁`, `ι` is a multiplicative bijection from the `m`-th roots of
  unity of `K₁'` to those of `K₂'`, with `ι (g ζ) = ϕ g (ι ζ)` for all `g`. The second says that
  `ι (s ϖ₁ / ϖ₁) = ϕ s ϖ₂ / ϖ₂` if `A` and `B` are matched, `s ∈ I_A`, `m` is invertible in `K₁`,
  and `ϖ₁ ^ m` and `ϖ₂ ^ m` are uniformizers of `A ∩ K₁` and `B ∩ K₂`. Part 5 needs `ι` to compare
  Kummer classes, whose values are roots of unity.

### 5. The field from its Kummer classes

- `KummerCore`: for nonzero `x ∈ K₁'` and `y ∈ K₂'`, `KRel ϕ ι x y` says that the Kummer classes of
  `x` and `y` match on one open subgroup `U` that fixes `x` and whose image under `ϕ` fixes `y`: for
  every `m` invertible in `K₁`, each `m`-th root `α` of `x` has an `m`-th root `β` of `y` with
  `ι (g α / α) = ϕ g β / β` for all `g ∈ U`. Call `y` a partner of `x`. Given (P), an `x` has at
  most one partner (`KRel.uniq`); given `IsRootIso ϕ ι`, a `y` is the partner of at most one `x`
  (`KRel.inj`).
- `KummerCompat`: assume (I), (P), `IsRootIso ϕ ι` and `IsTameCompat ϕ ι`. If `y` is a partner of
  `x`, and `A` and `B` are matched, then `x ∈ A` exactly when `y ∈ B`, and likewise for the maximal
  ideals (`isValCompat_of_isTameCompat`). If moreover `x - ζ` is in the maximal ideal of `A`, where
  `ζ ^ m = 1` for some `m` invertible in `K₁`, then `y - ι ζ` is in that of `B`
  (`isResCompat_of_isTameCompat`). Also, some `ι'` has `IsRootIso ϕ⁻¹ ι'` and `IsTameCompat ϕ⁻¹ ι'`,
  and `KRel ϕ⁻¹ ι' y x` implies `KRel ϕ ι x y` (`exists_rootIso_symm`).
- `KummerPartners`: (D'), (I), (P), `IsRootIso ϕ ι` and `IsTameCompat ϕ ι` imply that, for every
  nonzero `x ∈ K₁'`, some `x ^ p ^ N` has a partner (`exists_right_of_isTameCompat`). Hilbert's
  theorem 90 matches the classes for one `m` at a time (`Hilbert90`, `KummerCore`), and the
  finiteness of the class group of degree zero, from the library's
  `Curve/EffectiveDivisorsFiniteField`, then gives a partner. With (D), the same for `ϕ⁻¹` and `ι'`
  shows that, for every nonzero `y ∈ K₂'`, some `y ^ p ^ N` is a partner.
- `Additivity`: assume (D), (D'), (P), `IsRootIso ϕ ι`, the first two conclusions of `KummerCompat`
  (`IsValCompat ϕ ι` and `IsResCompat ϕ ι`), and that for every nonzero `x ∈ K₁'` some `x ^ p ^ N`
  has a partner. If `y` is a partner of `u` and `z` is a partner of `1 + u`, then `z = 1 + y`
  (`add_one_of_compat`). The proof uses functions with a single pole, from the bound for
  `deg D - ℓ(D)` in `EffectiveDivisors`.
- `KummerRelation`: let `R` be a relation between `K₁'` and `K₂'`, both of characteristic `p`, with
  the properties listed in `IsKummerRel ϕ p R`. Suppose that there are `N` and `M` such that, for
  all nonzero `x ∈ K₁'` and `y ∈ K₂'`, `x ^ p ^ N` is related to an element of `K₂'` and an element
  of `K₁'` is related to `y ^ p ^ M`. Suppose also that some `t ∈ K₂'` lies in no proper subfield of
  `K₂'` that contains all `p`-th powers. Then an equivariant `σ` exists
  (`IsKummerRel.exists_ringEquiv`).
- `ReconstructionSteps`: (D), (D'), (I), (P) and (C) imply that an equivariant `σ` exists
  (`exists_equivariant_of_cyclotomic`). Indeed, `KRel ϕ ι` has the properties `IsKummerRel` by the
  statements above and by its compatibility with products, `p`-th powers and Galois actions
  (`KummerCore`), and such `N`, `M` and `t` exist for separable closures of global function fields.
  `Reconstruction`: parts 3 and 4 prove the five properties for every `ϕ` as in the theorem, so an
  equivariant `σ` exists (`exists_equivariant_ringEquiv`). With part 1 this proves the theorem.
-/

@[expose] public section

namespace WantedExt.AlgebraicGeometry.UchidaGlobalFunctionFieldWanted

open MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

/-- **Uchida's theorem for global function fields.** Let $K_1$ and $K_2$ be global function
fields over finite constant fields $F_1$ and $F_2$ with separable closures $K_1^s$ and $K_2^s$,
and let $\varphi \colon \mathrm{Gal}(K_1^s/K_1) \to \mathrm{Gal}(K_2^s/K_2)$ be a group
isomorphism that is a homeomorphism for the Krull topologies. Then there is a unique field
isomorphism $\sigma \colon K_2^s \to K_1^s$ that maps the image of $K_2$ in $K_2^s$ onto the
image of $K_1$ in $K_1^s$ and satisfies
$\varphi(g) = \sigma^{-1} \circ g \circ \sigma$ for every $g \in \mathrm{Gal}(K_1^s/K_1)$.
A global function field is formalized as `FunctionField F K` (a finite extension of the
rational function field $F(X)$) over a finite field $F$; over a finite (hence perfect)
constant field this is the same as a finitely generated extension of transcendence degree $1$.

Sources: Kôji Uchida, *Isomorphisms of Galois groups of algebraic function fields*, Annals of
Mathematics 106 (1977), no. 3, 589–598, Main Theorem
(https://doi.org/10.2307/1971069); Jürgen Neukirch, Alexander Schmidt, Kay Wingberg,
*Cohomology of Number Fields*, 2nd ed., Chapter XII, Theorem 12.2.2
(https://doi.org/10.1007/978-3-540-37889-1). -/
theorem uchida_global_function_field
    {F₁ F₂ K₁ K₂ K₁' K₂' : Type*} [Field F₁] [Field F₂] [Finite F₁] [Finite F₂]
    [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂]
    [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂']
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (he : IsHomeomorph ϕ) :
    ∃! σ : K₂' ≃+* K₁', (algebraMap K₂ K₂').range.map σ.toRingHom = (algebraMap K₁ K₁').range ∧
      ∀ g : Gal(K₁'/K₁), ϕ g = σ.trans (g.toRingEquiv.trans σ.symm) := by
  obtain ⟨σ, hσ⟩ := exists_equivariant_ringEquiv (F₁ := F₁) (F₂ := F₂) ϕ he
  refine ⟨σ, ⟨range_map_eq_of_equivariant ϕ σ hσ, conj_eq_of_equivariant ϕ σ hσ⟩, ?_⟩
  rintro σ' ⟨-, h'⟩
  exact ringEquiv_eq_of_forall_conj (F₁ := F₁) ϕ h' (conj_eq_of_equivariant ϕ σ hσ)

end WantedExt.AlgebraicGeometry.UchidaGlobalFunctionFieldWanted
