/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Invariant.Basic

/-!
# Lower numbering of ramification groups

Let a group `G` act on a commutative ring `B` by ring automorphisms and let `P` be an ideal
of `B`. For an integer `i`, the `i`-th (lower) ramification group of `G` at `P` is the subgroup
`Ideal.ramificationGroup G P i` of those `σ` with `σ • b - b ∈ P ^ (i + 1)` for every `b : B`,
where the exponent is `(i + 1).toNat` (so every `i ≤ -1` gives the whole group). It is
Mathlib's inertia subgroup of the ideal `P ^ (i + 1)`.

This matches the lower numbering of Fontaine–Ouyang, *Theory of p-adic Galois Representations*,
§1.3.1, p. 22, Lemma 1.58 and Proposition 1.59 ("let `G_i` be the set of `s ∈ G` satisfying the
conditions of Lemma 1.58"), for a finite Galois extension `L/K` of local fields with Galois group
`G` acting on `B = 𝒪_L`, `P = 𝔪_L` and `i ≥ -1`: for a discrete valuation ring `B`, the condition
`σ • b - b ∈ 𝔪_B ^ n` is `v_B(σ • b - b) ≥ n`
(`IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal`).

## Main results

* `Ideal.ramificationGroup`: the lower ramification groups; `Ideal.ramificationGroup_neg_one`
  (`G_{-1} = G`), `Ideal.ramificationGroup_zero` (`G_0` is `Ideal.inertia G P`),
  `Ideal.ramificationGroup_antitone`.
* `Ideal.mem_ramificationGroup_iff_mk_eq`: `σ ∈ G_i` iff `σ` acts trivially on `B ⧸ P ^ (i + 1)`.
* `Ideal.mem_ramificationGroup_iff_of_adjoin_eq_top` and
  `Ideal.mem_ramificationGroup_maximalIdeal_iff_le_addVal`: the test through a generator of `B`
  as an algebra over a ring `A` on which `G` acts trivially (Fontaine–Ouyang, Lemma 1.58,
  (2) ⇔ (3)).
* `Ideal.ramificationGroup_subgroup` and `Ideal.map_ramificationGroup_subgroup`: the
  ramification groups of a subgroup `H` are `G_i ∩ H` (Fontaine–Ouyang, Remark 1.61,
  Proposition 1.67), with `Algebra.adjoin_eq_top_of_isScalarTower` for the generator over an
  intermediate ring.
* `IsLocalRing.residueAutHom`, `IsLocalRing.residueAutHom_surjective`,
  `IsLocalRing.ker_residueAutHom` and `IsLocalRing.quotientRamificationGroupZeroEquiv`: for a
  local ring `B`, the map from `G` to the automorphisms of the residue ring is surjective (for
  finite `G` and `A` the invariants) with kernel `G_0`, so `G ⧸ G_0` is isomorphic to it.
-/

@[expose] public section

open IsLocalRing Pointwise

namespace Ideal

variable {B : Type*} [CommRing B] (G : Type*) [Group G] [MulSemiringAction G B]

/-- **Lower ramification groups.** For a group `G` acting on a commutative ring `B` by ring
automorphisms, an ideal `P` of `B` and an integer `i`, `ramificationGroup G P i` is the subgroup
of those `σ : G` with `σ • b - b ∈ P ^ (i + 1).toNat` for every `b : B`; it is defined as
Mathlib's inertia subgroup `Ideal.inertia G (P ^ (i + 1).toNat)`. For `i ≥ -1` the exponent is
`i + 1`; every `i ≤ -1` gives the whole group. -/
def ramificationGroup (P : Ideal B) (i : ℤ) : Subgroup G :=
  Ideal.inertia G (P ^ (i + 1).toNat)

variable {G}

/-- Membership in the lower ramification group: `σ ∈ ramificationGroup G P i` if and only if
`σ • b - b ∈ P ^ (i + 1).toNat` for every `b : B`. -/
theorem mem_ramificationGroup {P : Ideal B} {i : ℤ} {σ : G} :
    σ ∈ ramificationGroup G P i ↔ ∀ b : B, σ • b - b ∈ P ^ (i + 1).toNat :=
  Ideal.mem_inertia

/-- `σ ∈ ramificationGroup G P i` if and only if `σ` acts trivially on the quotient ring
`B ⧸ P ^ (i + 1).toNat`, that is, `σ • b` and `b` have the same image there for every `b : B`
(Fontaine–Ouyang, Lemma 1.58, (1) ⇔ (2), with `P = 𝔪_L`). -/
theorem mem_ramificationGroup_iff_mk_eq {P : Ideal B} {i : ℤ} {σ : G} :
    σ ∈ ramificationGroup G P i ↔
      ∀ b : B, Ideal.Quotient.mk (P ^ (i + 1).toNat) (σ • b) =
        Ideal.Quotient.mk (P ^ (i + 1).toNat) b := by
  simp only [mem_ramificationGroup, Ideal.Quotient.eq]

variable (G) in
/-- `G_{-1} = G`: the ramification group of index `-1` is the whole group, for every ideal `P`
(Fontaine–Ouyang, Proposition 1.59). -/
@[simp]
theorem ramificationGroup_neg_one (P : Ideal B) : ramificationGroup G P (-1) = ⊤ := by
  ext σ
  simp [mem_ramificationGroup]

variable (G) in
/-- `G_0` is the inertia subgroup: the ramification group of index `0` is Mathlib's
`Ideal.inertia G P`, for every ideal `P` (Fontaine–Ouyang, Proposition 1.59 and
Definition 1.60). -/
@[simp]
theorem ramificationGroup_zero (P : Ideal B) : ramificationGroup G P 0 = Ideal.inertia G P := by
  simp [ramificationGroup]

variable (G) in
/-- The lower ramification groups decrease: `i ≤ j` implies
`ramificationGroup G P j ≤ ramificationGroup G P i`, for every ideal `P`. Normality is not
stated here. -/
theorem ramificationGroup_antitone (P : Ideal B) : Antitone (ramificationGroup G P) := by
  intro i j hij σ hσ
  rw [mem_ramificationGroup] at hσ ⊢
  exact fun b => Ideal.pow_le_pow_right (Int.toNat_le_toNat (by omega)) (hσ b)

/-- **The test through a generator, for any ideal.** Let `G` act on `B` by ring automorphisms
fixing the image of a commutative ring `A` (`SMulCommClass G A B`), and let `x : B` generate `B`
as an `A`-algebra. Then for every ideal `I` of `B` and `σ : G`, `σ • b - b ∈ I` holds for all
`b : B` if and only if it holds for `b = x`. -/
theorem forall_smul_sub_mem_iff_of_adjoin_eq_top {A : Type*} [CommRing A] [Algebra A B]
    [SMulCommClass G A B] {x : B} (hx : Algebra.adjoin A {x} = ⊤) (I : Ideal B) (σ : G) :
    (∀ b : B, σ • b - b ∈ I) ↔ σ • x - x ∈ I := by
  refine ⟨fun h => h x, fun h b => ?_⟩
  have hb : b ∈ Algebra.adjoin A {x} := by
    rw [hx]
    exact Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff.mp hy]
    exact h
  | algebraMap r =>
    rw [smul_algebraMap, sub_self]
    exact I.zero_mem
  | add y z _ _ hy hz =>
    rw [smul_add, add_sub_add_comm]
    exact I.add_mem hy hz
  | mul y z _ _ hy hz =>
    have e : σ • (y * z) - y * z = σ • y * (σ • z - z) + (σ • y - y) * z := by
      rw [smul_mul']
      ring
    rw [e]
    exact I.add_mem (I.mul_mem_left _ hz) (I.mul_mem_right _ hy)

/-- **Ramification groups through a generator.** Let `G` act on `B` by ring automorphisms fixing
the image of a commutative ring `A`, and let `x : B` generate `B` as an `A`-algebra. Then for
every ideal `P` of `B`, integer `i` and `σ : G`, `σ ∈ ramificationGroup G P i` if and only if
`σ • x - x ∈ P ^ (i + 1).toNat` (Fontaine–Ouyang, Lemma 1.58, (2) ⇔ (3)). -/
theorem mem_ramificationGroup_iff_of_adjoin_eq_top {A : Type*} [CommRing A] [Algebra A B]
    [SMulCommClass G A B] {x : B} (hx : Algebra.adjoin A {x} = ⊤) (P : Ideal B) (i : ℤ) (σ : G) :
    σ ∈ ramificationGroup G P i ↔ σ • x - x ∈ P ^ (i + 1).toNat := by
  rw [mem_ramificationGroup]
  exact forall_smul_sub_mem_iff_of_adjoin_eq_top hx _ σ

end Ideal

namespace IsDiscreteValuationRing

/-- In a discrete valuation ring `B`, an element `y` lies in `𝔪_B ^ n` if and only if its
normalized additive valuation `addVal B y` is at least `n`. -/
theorem mem_maximalIdeal_pow_iff_le_addVal {B : Type*} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] (n : ℕ) (y : B) :
    y ∈ maximalIdeal B ^ n ↔ (n : ℕ∞) ≤ addVal B y := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible B
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← addVal_le_iff_dvd, addVal_pow, addVal_uniformizer hϖ, nsmul_one]

end IsDiscreteValuationRing

namespace Ideal

variable {B : Type*} [CommRing B] {G : Type*} [Group G] [MulSemiringAction G B]

/-- **Ramification groups through a generator, valuation form.** Let `B` be a discrete
valuation ring with normalized additive valuation `v_B = addVal B`, let `G` act on `B` by ring
automorphisms fixing the image of a commutative ring `A`, and let `x : B` generate `B` as an
`A`-algebra. Then for every integer `i` and `σ : G`, `σ` lies in the `i`-th ramification group
at `𝔪_B` if and only if `v_B(σ • x - x) ≥ (i + 1).toNat`; for `i ≥ -1` this is
`v_B(σ • x - x) ≥ i + 1` (Fontaine–Ouyang, Lemma 1.58, (2) ⇔ (3)). -/
theorem mem_ramificationGroup_maximalIdeal_iff_le_addVal [IsDomain B]
    [IsDiscreteValuationRing B] {A : Type*} [CommRing A] [Algebra A B] [SMulCommClass G A B]
    {x : B} (hx : Algebra.adjoin A {x} = ⊤) (i : ℤ) (σ : G) :
    σ ∈ ramificationGroup G (maximalIdeal B) i ↔
      ((i + 1).toNat : ℕ∞) ≤ IsDiscreteValuationRing.addVal B (σ • x - x) := by
  rw [mem_ramificationGroup_iff_of_adjoin_eq_top hx,
    IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal]

/-- **Ramification groups of a subgroup.** For a subgroup `H` of `G`, acting on `B` by
restriction, an ideal `P` of `B` and an integer `i`, the `i`-th ramification group of `H` at `P`
is `ramificationGroup G P i ∩ H`, as a subgroup of `H` (Fontaine–Ouyang, Remark 1.61 and
Proposition 1.67, `H_i = G_i ∩ H`). -/
theorem ramificationGroup_subgroup (H : Subgroup G) (P : Ideal B) (i : ℤ) :
    ramificationGroup H P i = (ramificationGroup G P i).subgroupOf H := by
  ext h
  simp only [Subgroup.mem_subgroupOf, mem_ramificationGroup, Subgroup.smul_def]

/-- **Ramification groups of a subgroup, in `G`.** For a subgroup `H` of `G`, an ideal `P` of
`B` and an integer `i`, the image in `G` of the `i`-th ramification group of `H` at `P` is
`ramificationGroup G P i ⊓ H` (Fontaine–Ouyang, Proposition 1.67). This is Mathlib's
`AddSubgroup.inertia_map_subtype` for the ideal `P ^ (i + 1).toNat`. -/
theorem map_ramificationGroup_subgroup (H : Subgroup G) (P : Ideal B) (i : ℤ) :
    (ramificationGroup H P i).map H.subtype = ramificationGroup G P i ⊓ H :=
  AddSubgroup.inertia_map_subtype _ H

/-- **Higher ramification groups through the inertia group.** For an ideal `P` of `B` and an
integer `i ≥ 0`, the image in `G` of the `i`-th ramification group of the inertia subgroup
`ramificationGroup G P 0` is `ramificationGroup G P i` (Fontaine–Ouyang, Remark 1.61: the higher
ramification groups of `G` are those of `G_0`). -/
theorem map_ramificationGroup_ramificationGroup_zero (P : Ideal B) {i : ℤ} (hi : 0 ≤ i) :
    (ramificationGroup (ramificationGroup G P 0) P i).map (ramificationGroup G P 0).subtype =
      ramificationGroup G P i := by
  rw [map_ramificationGroup_subgroup, inf_eq_left]
  exact ramificationGroup_antitone G P hi

end Ideal

/-- **A generator stays a generator over an intermediate ring.** For a tower `A → A' → B` of
commutative rings, if `x : B` generates `B` as an `A`-algebra then it generates `B` as an
`A'`-algebra (Fontaine–Ouyang, Remark 1.61, for `A' = 𝒪_{K'}`). -/
theorem Algebra.adjoin_eq_top_of_isScalarTower {A A' B : Type*} [CommRing A] [CommRing A']
    [CommRing B] [Algebra A A'] [Algebra A B] [Algebra A' B] [IsScalarTower A A' B] {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) : Algebra.adjoin A' {x} = ⊤ := by
  have hle : Algebra.adjoin A {x} ≤ (Algebra.adjoin A' {x}).restrictScalars A :=
    Algebra.adjoin_le Algebra.subset_adjoin
  refine top_unique fun b _ => hle ?_
  rw [hx]
  exact Algebra.mem_top

namespace IsLocalRing

variable {B : Type*} [CommRing B] [IsLocalRing B] (G : Type*) [Group G] [MulSemiringAction G B]

variable {G} in
/-- Every ring automorphism in a group acting on a local ring `B` fixes its maximal ideal:
`σ • 𝔪_B = 𝔪_B`. -/
theorem smul_maximalIdeal (σ : G) : σ • maximalIdeal B = maximalIdeal B := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact eq_maximalIdeal (Ideal.comap_isMaximal_of_equiv _)

variable {G} in
/-- Every element of a group acting on a local ring `B` fixes every power of its maximal ideal:
`σ • 𝔪_B ^ n = 𝔪_B ^ n`. -/
theorem smul_maximalIdeal_pow (σ : G) (n : ℕ) : σ • maximalIdeal B ^ n = maximalIdeal B ^ n := by
  rw [Ideal.pointwise_smul_def, Ideal.map_pow, ← Ideal.pointwise_smul_def, smul_maximalIdeal]

/-- The stabilizer of the maximal ideal of a local ring `B` under a group acting on `B` by ring
automorphisms is the whole group (the decomposition group of `𝔪_B` is all of `G`). -/
theorem stabilizer_maximalIdeal : MulAction.stabilizer G (maximalIdeal B) = ⊤ :=
  eq_top_iff.mpr fun σ _ => MulAction.mem_stabilizer_iff.mpr (smul_maximalIdeal σ)

/-- For a group acting on a local ring `B` by ring automorphisms, every ramification group at
the maximal ideal `𝔪_B` is a normal subgroup. -/
instance ramificationGroup_maximalIdeal_normal (i : ℤ) :
    (Ideal.ramificationGroup G (maximalIdeal B) i).Normal where
  conj_mem t ht s := by
    rw [Ideal.mem_ramificationGroup] at ht ⊢
    intro b
    have h := Ideal.smul_mem_pointwise_smul s _ _ (ht (s⁻¹ • b))
    rw [smul_maximalIdeal_pow] at h
    simpa only [mul_smul, smul_sub, smul_inv_smul] using h

variable {A : Type*} [CommRing A] [Algebra A B] [SMulCommClass G A B] (p : Ideal A)
  [(maximalIdeal B).LiesOver p]

/-- **The residue action.** For a group `G` acting on a local ring `B` by ring automorphisms
fixing the image of `A`, and an ideal `p` of `A` under `𝔪_B`, `residueAutHom G p σ` is the
`(A ⧸ p)`-algebra automorphism of the residue ring `B ⧸ 𝔪_B` induced by `σ`. It is Mathlib's
`Ideal.Quotient.stabilizerHom` composed with the identification of `G` with the stabilizer of
`𝔪_B`. -/
noncomputable def residueAutHom : G →* ((B ⧸ maximalIdeal B) ≃ₐ[A ⧸ p] (B ⧸ maximalIdeal B)) :=
  (Ideal.Quotient.stabilizerHom (maximalIdeal B) p G).comp
    ((MonoidHom.id G).codRestrict (MulAction.stabilizer G (maximalIdeal B))
      fun σ => MulAction.mem_stabilizer_iff.mpr (smul_maximalIdeal σ))

/-- `residueAutHom G p σ` sends the class of `b` to the class of `σ • b`. -/
theorem residueAutHom_apply_mk (σ : G) (b : B) :
    residueAutHom G p σ (Ideal.Quotient.mk (maximalIdeal B) b) =
      Ideal.Quotient.mk (maximalIdeal B) (σ • b) :=
  Ideal.Quotient.stabilizerHom_apply _ _ _ _ _

/-- **Surjectivity onto the residue automorphisms.** For a finite group `G` acting on a local
ring `B` by ring automorphisms, with `A` the invariants (`Algebra.IsInvariant A B G`) and `p` an
ideal of `A` under `𝔪_B`, every `(A ⧸ p)`-algebra automorphism of `B ⧸ 𝔪_B` is induced by an
element of `G`. -/
theorem residueAutHom_surjective [Finite G] [Algebra.IsInvariant A B G] :
    Function.Surjective (residueAutHom (B := B) G p) := by
  intro f
  obtain ⟨⟨σ, hσ⟩, rfl⟩ := Ideal.Quotient.stabilizerHom_surjective G p (maximalIdeal B) f
  exact ⟨σ, rfl⟩

/-- **The kernel of the residue action is `G_0`.** For a group `G` acting on a local ring `B`
by ring automorphisms fixing the image of `A`, the kernel of `residueAutHom G p` is the
ramification group `G_0 = ramificationGroup G 𝔪_B 0`, the inertia subgroup. -/
theorem ker_residueAutHom :
    (residueAutHom (B := B) G p).ker = Ideal.ramificationGroup G (maximalIdeal B) 0 := by
  ext σ
  rw [MonoidHom.mem_ker, Ideal.ramificationGroup_zero, Ideal.mem_inertia]
  constructor
  · intro h b
    have hb := DFunLike.congr_fun h (Ideal.Quotient.mk (maximalIdeal B) b)
    rw [residueAutHom_apply_mk, AlgEquiv.one_apply] at hb
    exact Ideal.Quotient.eq.mp hb
  · intro h
    ext y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [residueAutHom_apply_mk, AlgEquiv.one_apply, Ideal.Quotient.eq]
    exact h b

/-- **The residue Galois group as the quotient by inertia.** For a finite group `G` acting on a
local ring `B` by ring automorphisms, with `A` the invariants and `p` an ideal of `A` under
`𝔪_B`, the quotient of `G = G_{-1}` by `G_0 = ramificationGroup G 𝔪_B 0` is isomorphic to the
group of `(A ⧸ p)`-algebra automorphisms of the residue ring `B ⧸ 𝔪_B`, the class of `σ` acting
by `b ↦ σ • b`. That the residue extension is Galois is not stated here. -/
noncomputable def quotientRamificationGroupZeroEquiv [Finite G] [Algebra.IsInvariant A B G] :
    G ⧸ Ideal.ramificationGroup G (maximalIdeal B) 0 ≃*
      ((B ⧸ maximalIdeal B) ≃ₐ[A ⧸ p] (B ⧸ maximalIdeal B)) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_residueAutHom (B := B) G p).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (residueAutHom_surjective (B := B) G p))

/-- `quotientRamificationGroupZeroEquiv G p` sends the class of `σ` to `residueAutHom G p σ`. -/
theorem quotientRamificationGroupZeroEquiv_apply [Finite G] [Algebra.IsInvariant A B G] (σ : G) :
    quotientRamificationGroupZeroEquiv G p (σ : G ⧸ Ideal.ramificationGroup G (maximalIdeal B) 0) =
      residueAutHom G p σ :=
  rfl

end IsLocalRing
