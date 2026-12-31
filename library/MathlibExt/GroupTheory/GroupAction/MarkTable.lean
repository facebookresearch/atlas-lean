/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Tables of marks, orbit–coset decompositions, and subduced cycle indices

For a finite group `G` acting on finite sets, this module packages the reusable group-action
infrastructure around tables of marks and orbit–stabilizer decompositions:

* `MulAction.orbitEquivQuotient` and `MulAction.selfEquivSigmaOrbitsQuotient`: equivariant
  identifications of orbits with coset spaces `G ⧸ K`, built from
  `MulAction.orbitEquivQuotientStabilizer` and `MulAction.ofQuotientStabilizer_smul`.
* `MulAction.card_fixed_orbit_eq_card_fixed_quotient`: fixed-point counts of a subgroup `H ≤ G`
  on an orbit `α` match fixed cosets in `G ⧸ K`.
* `MulAction.mark_diag_pos`, `MulAction.mark_below_diag_zero`, `MulAction.isUnit_det_markMatrix`:
  upper-triangularity and invertibility of the table of marks over `ℚ`.
* `MulAction.burnside_mark_table`: decomposition of `Kᵢ`-fixed points into stabilizer-class orbit
  counts via `F = A Mᵀ`.
* `MulAction.card_fixed_fun_content_eq_coeff_finprod`: prescribed-content fixed-map counts as a
  coefficient of a product of power-sum symmetric polynomials over `Kᵢ`-orbits on cosets.

## References

* W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
  Comput. Chem. 61 (2009), 149–216 (§9, pp. 201–204).
* S. Fujita, *Standard mark table and standard USCI-CF table of the point group $D_{6h}$.
  Unification of candidates derived from different $D_{6h}$-skeletons*, MATCH Commun. Math.
  Comput. Chem. 87 (2022), 481–525 (§5–§6, pp. 498–500).
-/

@[expose] public section

namespace MulAction

private theorem isConj_refl {G : Type*} [Group G] (K : Subgroup G) :
    ∃ g : G, ∀ x : G, x ∈ K ↔ g * x * g⁻¹ ∈ K :=
  ⟨1, fun x => by simp⟩

private theorem quotientEquivOfEq_symm_smul {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (h : H₁ = H₂) (g : G) (q : G ⧸ H₂) :
    (Subgroup.quotientEquivOfEq h).symm (g • q) =
      g • (Subgroup.quotientEquivOfEq h).symm q := by
  induction q using Quotient.inductionOn'
  rfl

/-- **Orbit-to-coset equivalence for a prescribed stabilizer.** Given an orbit `α` of a group
action of `G` on `X` and a subgroup `K ≤ G` equal to the stabilizer of some point in `α`,
identifies `α.orbit` with the left-coset space `G ⧸ K` via
`MulAction.orbitEquivQuotientStabilizer`.

Source: derived here from `MulAction.orbitEquivQuotientStabilizer`. -/
noncomputable def orbitEquivQuotient {G X : Type*} [Group G] [MulAction G X]
    (α : MulAction.orbitRel.Quotient G X) (K : Subgroup G)
    (hx : ∃ x ∈ α.orbit, MulAction.stabilizer G x = K) :
    α.orbit ≃ G ⧸ K :=
  let x₀ := Classical.choose hx
  let hx₀_mem : x₀ ∈ α.orbit := (Classical.choose_spec hx).1
  let hx₀_stab : MulAction.stabilizer G x₀ = K := (Classical.choose_spec hx).2
  let horb : α.orbit = MulAction.orbit G x₀ := by
    have hq : (Quotient.mk'' x₀ : MulAction.orbitRel.Quotient G X) = α :=
      MulAction.orbitRel.Quotient.mem_orbit.mp hx₀_mem
    rw [← hq]
    rfl
  ((Set.equivOfEq horb).trans (MulAction.orbitEquivQuotientStabilizer G x₀)).trans
    (Subgroup.quotientEquivOfEq hx₀_stab)

/-- The inverse of `MulAction.orbitEquivQuotient` is `G`-equivariant. -/
theorem orbitEquivQuotient_symm_smul {G X : Type*} [Group G] [MulAction G X]
    (α : MulAction.orbitRel.Quotient G X) (K : Subgroup G)
    (hx : ∃ x ∈ α.orbit, MulAction.stabilizer G x = K) (g : G) (q : G ⧸ K) :
    (orbitEquivQuotient α K hx).symm (g • q) =
      g • (orbitEquivQuotient α K hx).symm q := by
  apply Subtype.ext
  change MulAction.ofQuotientStabilizer G (Classical.choose hx)
      ((Subgroup.quotientEquivOfEq (Classical.choose_spec hx).2).symm (g • q)) =
    g • MulAction.ofQuotientStabilizer G (Classical.choose hx)
      ((Subgroup.quotientEquivOfEq (Classical.choose_spec hx).2).symm q)
  rw [quotientEquivOfEq_symm_smul, MulAction.ofQuotientStabilizer_smul]

/-- `MulAction.orbitEquivQuotient` is `G`-equivariant. -/
theorem orbitEquivQuotient_smul {G X : Type*} [Group G] [MulAction G X]
    (α : MulAction.orbitRel.Quotient G X) (K : Subgroup G)
    (hx : ∃ x ∈ α.orbit, MulAction.stabilizer G x = K) (g : G) (y : α.orbit) :
    orbitEquivQuotient α K hx (g • y) = g • orbitEquivQuotient α K hx y := by
  apply (orbitEquivQuotient α K hx).symm.injective
  rw [Equiv.symm_apply_apply, orbitEquivQuotient_symm_smul, Equiv.symm_apply_apply]

/-- **Orbit decomposition into prescribed coset spaces.** Given a subgroup `K (typ α)`
realized as the stabilizer of a point in each `G`-orbit `α` of `X`, identifies `X`
`G`-equivariantly with `Σ α, G ⧸ K (typ α)`.

Source: derived here from `MulAction.selfEquivSigmaOrbits'` and
`MulAction.orbitEquivQuotient`. -/
noncomputable def selfEquivSigmaOrbitsQuotient {G X ι : Type*} [Group G] [MulAction G X]
    (K : ι → Subgroup G) (typ : MulAction.orbitRel.Quotient G X → ι)
    (htyp : ∀ α, ∃ x ∈ α.orbit, MulAction.stabilizer G x = K (typ α)) :
    X ≃ Σ α : MulAction.orbitRel.Quotient G X, G ⧸ K (typ α) :=
  (MulAction.selfEquivSigmaOrbits' G X).trans
    (Equiv.sigmaCongrRight fun α => orbitEquivQuotient α (K (typ α)) (htyp α))

/-- The inverse of `MulAction.selfEquivSigmaOrbitsQuotient` is `G`-equivariant in the coset
fibre. -/
theorem selfEquivSigmaOrbitsQuotient_symm_smul {G X ι : Type*} [Group G] [MulAction G X]
    (K : ι → Subgroup G) (typ : MulAction.orbitRel.Quotient G X → ι)
    (htyp : ∀ α, ∃ x ∈ α.orbit, MulAction.stabilizer G x = K (typ α))
    (g : G) (α : MulAction.orbitRel.Quotient G X) (q : G ⧸ K (typ α)) :
    (selfEquivSigmaOrbitsQuotient K typ htyp).symm ⟨α, g • q⟩ =
      g • (selfEquivSigmaOrbitsQuotient K typ htyp).symm ⟨α, q⟩ := by
  dsimp only [selfEquivSigmaOrbitsQuotient]
  simp only [Equiv.symm_trans_apply, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply]
  rw [orbitEquivQuotient_symm_smul]
  rfl

/-- `MulAction.selfEquivSigmaOrbitsQuotient` is `G`-equivariant in the coset fibre. -/
theorem selfEquivSigmaOrbitsQuotient_smul {G X ι : Type*} [Group G] [MulAction G X]
    (K : ι → Subgroup G) (typ : MulAction.orbitRel.Quotient G X → ι)
    (htyp : ∀ α, ∃ x ∈ α.orbit, MulAction.stabilizer G x = K (typ α))
    (g : G) (x : X) :
    selfEquivSigmaOrbitsQuotient K typ htyp (g • x) =
      ⟨(selfEquivSigmaOrbitsQuotient K typ htyp x).1,
        g • (selfEquivSigmaOrbitsQuotient K typ htyp x).2⟩ := by
  let e := selfEquivSigmaOrbitsQuotient K typ htyp
  apply e.symm.injective
  rw [e.symm_apply_apply, selfEquivSigmaOrbitsQuotient_symm_smul]
  congr 1
  exact (e.symm_apply_apply x).symm

/-- **Fixed-point count on a single orbit.** If an orbit `α` of `G` on `X` contains a point
with stabilizer `K`, then for every subgroup `H ≤ G`, the number of `H`-fixed points in `α`
equals the number of `H`-fixed left cosets in `G ⧸ K`.

Source: derived here from `MulAction.orbitEquivQuotient`. -/
theorem card_fixed_orbit_eq_card_fixed_quotient {G X : Type*} [Group G] [MulAction G X]
    (α : MulAction.orbitRel.Quotient G X) (K H : Subgroup G)
    (hx : ∃ x ∈ α.orbit, MulAction.stabilizer G x = K) :
    Nat.card {x : X // Quotient.mk'' x = α ∧ ∀ h ∈ H, h • x = x} =
      Nat.card {q : G ⧸ K // ∀ h ∈ H, h • q = q} := by
  let eOrb : {x : X // Quotient.mk'' x = α ∧ ∀ h ∈ H, h • x = x} ≃
      {y : α.orbit // ∀ h ∈ H, h • y = y} :=
    { toFun := fun x =>
        ⟨⟨x.1, MulAction.orbitRel.Quotient.mem_orbit.mpr x.2.1⟩, fun h hh =>
          Subtype.ext (x.2.2 h hh)⟩
      invFun := fun y =>
        ⟨y.1.1, MulAction.orbitRel.Quotient.mem_orbit.mp y.1.2, fun h hh =>
          congrArg Subtype.val (y.2 h hh)⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let eQ := orbitEquivQuotient α K hx
  let eFix : {y : α.orbit // ∀ h ∈ H, h • y = y} ≃
      {q : G ⧸ K // ∀ h ∈ H, h • q = q} :=
    Equiv.subtypeEquiv eQ fun y => by
      constructor
      · intro hy h hh
        rw [← orbitEquivQuotient_smul α K hx h y, hy h hh]
      · intro hq h hh
        apply eQ.injective
        rw [orbitEquivQuotient_smul α K hx h y]
        exact hq h hh
  exact Nat.card_congr (eOrb.trans eFix)

/-- **Positive diagonal of the table of marks.** For a finite group `G` and subgroup `K`,
the number of left cosets in `G ⧸ K` fixed by `K` is positive, since `K` fixes `1 : G ⧸ K`.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (§9, p. 203). -/
theorem mark_diag_pos {G : Type*} [Group G] [Finite G] (K : Subgroup G) :
    (0 : ℚ) < (Nat.card {y : G ⧸ K // ∀ k ∈ K, k • y = y} : ℚ) := by
  have : Nonempty {y : G ⧸ K // ∀ k ∈ K, k • y = y} :=
    ⟨⟨(1 : G), fun k hk => by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
      simpa using K.inv_mem hk⟩⟩
  exact Nat.cast_pos.mpr Nat.card_pos

/-- **Triangularity of the table of marks.** Let `G` be a finite group and `K₀, ..., Kₛ` be
subgroups such that every subgroup of `G` is conjugate to a unique `Kⱼ` and
`|K₀| ≤ ... ≤ |Kₛ|`. Then for `b < a`, no coset in `G ⧸ K_b` is fixed by every element of
`K_a`.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (§9, p. 203, adapted from decreasing to nondecreasing
subgroup order). -/
theorem mark_below_diag_zero {G : Type*} [Group G] [Finite G] {s : ℕ}
    (K : Fin (s + 1) → Subgroup G)
    (hK_uniq : ∀ H : Subgroup G, ∃! j, ∃ g : G, ∀ x : G, x ∈ H ↔ g * x * g⁻¹ ∈ K j)
    (hK_mono : Monotone (fun j => Nat.card (K j)))
    {a b : Fin (s + 1)} (hba : b < a) :
    (Nat.card {y : G ⧸ K b // ∀ k ∈ K a, k • y = y} : ℚ) = 0 := by
  by_contra hne
  have hpos : 0 < Nat.card {y : G ⧸ K b // ∀ k ∈ K a, k • y = y} := by
    by_contra hz
    have h0 : Nat.card {y : G ⧸ K b // ∀ k ∈ K a, k • y = y} = 0 :=
      Nat.eq_zero_of_not_pos hz
    exact hne (by simp [h0])
  obtain ⟨⟨y, hy⟩⟩ := Nat.card_pos_iff.mp hpos |>.1
  obtain ⟨g, rfl⟩ := Quotient.exists_rep y
  have hconj_sub : ∀ k ∈ K a, g⁻¹ * k * g ∈ K b := fun k hk => by
    have hky := hy k hk
    change (k • (g : G ⧸ K b)) = (g : G ⧸ K b) at hky
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at hky
    simpa [mul_inv_rev, mul_assoc] using (K b).inv_mem hky
  let φ : K a → K b := fun k => ⟨g⁻¹ * k.1 * g, hconj_sub k.1 k.2⟩
  have hφ_inj : Function.Injective φ := fun k₁ k₂ h =>
    Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h)))
  let instKa : Fintype (K a) := Fintype.ofFinite (K a)
  let instKb : Fintype (K b) := Fintype.ofFinite (K b)
  have hle1 : Nat.card (K a) ≤ Nat.card (K b) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact @Fintype.card_le_of_injective _ _ instKa instKb φ hφ_inj
  have hcard_eq : Nat.card (K a) = Nat.card (K b) := le_antisymm hle1 (hK_mono hba.le)
  have hbij : Function.Bijective φ := by
    rw [@Fintype.bijective_iff_injective_and_card _ _ instKa instKb]
    exact ⟨hφ_inj, by simpa only [Nat.card_eq_fintype_card] using hcard_eq⟩
  have hconj : ∃ g' : G, ∀ x : G, x ∈ K b ↔ g' * x * g'⁻¹ ∈ K a := by
    refine ⟨g, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨⟨k, hk⟩, hk_eq⟩ := hbij.2 ⟨x, hx⟩
      have heq : g⁻¹ * k * g = x := congrArg Subtype.val hk_eq
      have hkx : g * x * g⁻¹ = k := by
        calc g * x * g⁻¹ = g * (g⁻¹ * k * g) * g⁻¹ := by rw [heq]
          _ = k := by group
      rwa [hkx]
    · simpa [mul_assoc] using hconj_sub (g * x * g⁻¹) hx
  exact absurd ((hK_uniq (K b)).unique hconj (isConj_refl (K b))) hba.ne'

/-- **Invertibility of the table of marks.** Under the hypotheses of
`MulAction.mark_below_diag_zero`, the `(s + 1) × (s + 1)` mark matrix over `ℚ` has invertible
determinant.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (§9, p. 203). -/
theorem isUnit_det_markMatrix {G : Type*} [Group G] [Finite G] {s : ℕ}
    (K : Fin (s + 1) → Subgroup G)
    (hK_uniq : ∀ H : Subgroup G, ∃! j, ∃ g : G, ∀ x : G, x ∈ H ↔ g * x * g⁻¹ ∈ K j)
    (hK_mono : Monotone (fun j => Nat.card (K j))) :
    IsUnit (Matrix.of fun i j : Fin (s + 1) =>
      (Nat.card {y : G ⧸ K j // ∀ k ∈ K i, k • y = y} : ℚ)).det := by
  let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ :=
    Matrix.of fun i j => (Nat.card {y : G ⧸ K j // ∀ k ∈ K i, k • y = y} : ℚ)
  have hupper : Matrix.IsUpperTriangular M := fun _ _ hba =>
    mark_below_diag_zero K hK_uniq hK_mono hba
  rw [isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hupper, Finset.prod_ne_zero_iff]
  intro a _
  exact (mark_diag_pos (K a)).ne'

private noncomputable def subducedOrbMap {G X ι : Type*} [Group G] [MulAction G X]
    {K : ι → Subgroup G} {typ : MulAction.orbitRel.Quotient G X → ι}
    (htyp : ∀ α, ∃ x ∈ α.orbit, MulAction.stabilizer G x = K (typ α))
    (H : Subgroup G) (x : X) :
    Σ α : MulAction.orbitRel.Quotient G X,
      MulAction.orbitRel.Quotient H (G ⧸ K (typ α)) :=
  let p := selfEquivSigmaOrbitsQuotient K typ htyp x
  ⟨p.1, Quotient.mk'' p.2⟩

private theorem subducedOrbMap_surjective {G X ι : Type*} [Group G] [MulAction G X]
    {K : ι → Subgroup G} {typ : MulAction.orbitRel.Quotient G X → ι}
    (htyp : ∀ α, ∃ x ∈ α.orbit, MulAction.stabilizer G x = K (typ α))
    (H : Subgroup G) : Function.Surjective (subducedOrbMap htyp H) := by
  rintro ⟨α, o⟩
  let e := selfEquivSigmaOrbitsQuotient K typ htyp
  refine ⟨e.symm ⟨α, o.out⟩, ?_⟩
  unfold subducedOrbMap
  have h1 : e (e.symm ⟨α, o.out⟩) = ⟨α, o.out⟩ := e.apply_symm_apply ⟨α, o.out⟩
  change (⟨(e (e.symm ⟨α, o.out⟩)).1, Quotient.mk'' (e (e.symm ⟨α, o.out⟩)).2⟩ :
    Σ a, MulAction.orbitRel.Quotient H (G ⧸ K (typ a))) = ⟨α, o⟩
  rw [h1]
  exact congrArg (Sigma.mk α) o.out_eq'

private theorem subducedOrbMap_smul {G X ι : Type*} [Group G] [MulAction G X]
    {K : ι → Subgroup G} {typ : MulAction.orbitRel.Quotient G X → ι}
    (htyp : ∀ α, ∃ x ∈ α.orbit, MulAction.stabilizer G x = K (typ α))
    (H : Subgroup G) (h : H) (x : X) :
    subducedOrbMap htyp H (h.1 • x) = subducedOrbMap htyp H x := by
  let e := selfEquivSigmaOrbitsQuotient K typ htyp
  have hsm := selfEquivSigmaOrbitsQuotient_smul K typ htyp h.1 x
  rcases hx : e x with ⟨α, q⟩
  have hk : e (h.1 • x) = ⟨α, h.1 • q⟩ := by rw [hsm, hx]
  change (⟨(e (h.1 • x)).1, Quotient.mk'' (e (h.1 • x)).2⟩ :
    Σ a, MulAction.orbitRel.Quotient H (G ⧸ K (typ a))) =
    ⟨(e x).1, Quotient.mk'' (e x).2⟩
  rw [hx, hk]
  exact congrArg (Sigma.mk α) (Quotient.sound ⟨h, rfl⟩)

private theorem subducedOrbMap_eq_iff {G X ι : Type*} [Group G] [MulAction G X]
    {K : ι → Subgroup G} {typ : MulAction.orbitRel.Quotient G X → ι}
    (htyp : ∀ α, ∃ x ∈ α.orbit, MulAction.stabilizer G x = K (typ α))
    (H : Subgroup G) {x y : X} :
    subducedOrbMap htyp H x = subducedOrbMap htyp H y ↔ ∃ h : H, h.1 • x = y := by
  constructor
  · intro heq0
    let e := selfEquivSigmaOrbitsQuotient K typ htyp
    rcases hcx : e x with ⟨α, q₁⟩
    rcases hcy : e y with ⟨β, q₂⟩
    have hmk : ∀ (z : X) {γ q}, e z = ⟨γ, q⟩ →
        subducedOrbMap htyp H z = ⟨γ, Quotient.mk'' q⟩ := by
      intro z γ q hz
      unfold subducedOrbMap
      change (fun p : Σ a : MulAction.orbitRel.Quotient G X, G ⧸ K (typ a) =>
        (⟨p.1, Quotient.mk'' p.2⟩ :
          Σ a, MulAction.orbitRel.Quotient H (G ⧸ K (typ a)))) (e z) =
        ⟨γ, Quotient.mk'' q⟩
      rw [hz]
    have heq : (⟨α, Quotient.mk'' q₁⟩ :
        Σ a, MulAction.orbitRel.Quotient H (G ⧸ K (typ a))) =
        ⟨β, Quotient.mk'' q₂⟩ :=
      (hmk x hcx).symm.trans (heq0.trans (hmk y hcy))
    obtain ⟨rfl, h2⟩ := Sigma.ext_iff.mp heq
    have h2' : (Quotient.mk'' q₁ : MulAction.orbitRel.Quotient H (G ⧸ K (typ α))) =
        Quotient.mk'' q₂ := eq_of_heq h2
    obtain ⟨h, hh⟩ := Quotient.exact h2'
    refine ⟨h⁻¹, ?_⟩
    apply e.injective
    rw [selfEquivSigmaOrbitsQuotient_smul K typ htyp (h⁻¹ : H).1 x, hcx, hcy]
    refine congrArg (Sigma.mk α) ?_
    have hh' : h.1 • q₂ = q₁ := hh
    change (h.1)⁻¹ • q₁ = q₂
    rw [← hh', inv_smul_smul]
  · rintro ⟨h, rfl⟩
    exact (subducedOrbMap_smul htyp H h x).symm

private theorem sigma_cast_eq {α : Type*} {β : α → Type*} {x y : Σ a, β a} (h : x = y) :
    cast (congrArg β (Sigma.ext_iff.mp h).1) x.2 = y.2 := by
  cases h; rfl

private theorem sigma_mk_cast {α : Type*} {β : α → Type*} (a : α) (p : Σ b, β b)
    (h : p.1 = a) : (⟨a, cast (congrArg β h) p.2⟩ : Σ b, β b) = p := by
  rcases p with ⟨b, q⟩
  dsimp only at h
  subst h
  rfl

private theorem card_fiber_subducedOrbMap {G X ι : Type*} [Group G] [MulAction G X]
    {K : ι → Subgroup G} {typ : MulAction.orbitRel.Quotient G X → ι}
    (htyp : ∀ α, ∃ x ∈ α.orbit, MulAction.stabilizer G x = K (typ α))
    (H : Subgroup G) (α : MulAction.orbitRel.Quotient G X)
    (o : MulAction.orbitRel.Quotient H (G ⧸ K (typ α))) :
    Nat.card {x : X // subducedOrbMap htyp H x = ⟨α, o⟩} = Nat.card o.orbit := by
  let e := selfEquivSigmaOrbitsQuotient K typ htyp
  let e1 : {x : X // subducedOrbMap htyp H x = ⟨α, o⟩} ≃
      {q : G ⧸ K (typ α) // Quotient.mk'' q = o} :=
    { toFun := fun ⟨x, hx⟩ =>
        let p := e x
        have h1 : p.1 = α := (Sigma.ext_iff.mp hx).1
        have h2 : HEq (Quotient.mk'' p.2 : MulAction.orbitRel.Quotient H (G ⧸ K (typ p.1)))
            o := (Sigma.ext_iff.mp hx).2
        ⟨cast (congrArg (fun a => G ⧸ K (typ a)) h1) p.2, by
          cases h1
          exact eq_of_heq h2⟩
      invFun := fun ⟨q, hq⟩ => ⟨e.symm ⟨α, q⟩, by
        unfold subducedOrbMap
        have hsymm : e (e.symm ⟨α, q⟩) = ⟨α, q⟩ := e.apply_symm_apply ⟨α, q⟩
        change (⟨(e (e.symm ⟨α, q⟩)).1, Quotient.mk'' (e (e.symm ⟨α, q⟩)).2⟩ :
          Σ a, MulAction.orbitRel.Quotient H (G ⧸ K (typ a))) = ⟨α, o⟩
        rw [hsymm, hq]⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext <| by
        have h1 : (e x).1 = α := (Sigma.ext_iff.mp hx).1
        dsimp only
        rw [sigma_mk_cast α (e x) h1, e.symm_apply_apply]
      right_inv := fun ⟨q, hq⟩ => Subtype.ext <|
        sigma_cast_eq (e.apply_symm_apply ⟨α, q⟩) }
  let e2 : {q : G ⧸ K (typ α) // Quotient.mk'' q = o} ≃ o.orbit :=
    Equiv.subtypeEquivRight fun _ => MulAction.orbitRel.Quotient.mem_orbit.symm
  exact Nat.card_congr (e1.trans e2)

private theorem polya_prod_coeff {L Idx : Type*} [Fintype L] [Fintype Idx]
    (w : Idx → ℕ) (θ : L → ℕ) :
    (∏ p : Idx, MvPolynomial.psum L ℚ (w p)).coeff
        (Finsupp.equivFunOnFinite.symm θ) =
      (Nat.card {h : Idx → L //
        ∑ p : Idx, Finsupp.single (h p) (w p) = Finsupp.equivFunOnFinite.symm θ} : ℚ) := by
  classical
  change (∏ p : Idx, ∑ l : L, (MvPolynomial.X l : MvPolynomial L ℚ) ^ w p).coeff
      (Finsupp.equivFunOnFinite.symm θ) = _
  rw [Fintype.prod_sum]
  have hprod : ∀ h : Idx → L,
      (∏ p : Idx, (MvPolynomial.X (h p) : MvPolynomial L ℚ) ^ w p) =
        MvPolynomial.monomial (∑ p : Idx, Finsupp.single (h p) (w p)) (1 : ℚ) := by
    intro h
    have aux : ∀ fs : Finset Idx,
        (∏ p ∈ fs, (MvPolynomial.X (h p) : MvPolynomial L ℚ) ^ w p) =
          MvPolynomial.monomial (∑ p ∈ fs, Finsupp.single (h p) (w p)) 1 := by
      intro fs
      induction fs using Finset.induction_on with
      | empty =>
          rw [Finset.prod_empty, Finset.sum_empty, MvPolynomial.monomial_zero', map_one]
      | insert a fs ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact aux Finset.univ
  have hsum_poly :
      (∑ h : Idx → L, ∏ p : Idx, (MvPolynomial.X (h p) : MvPolynomial L ℚ) ^ w p) =
        ∑ h : Idx → L,
          MvPolynomial.monomial (∑ p : Idx, Finsupp.single (h p) (w p)) (1 : ℚ) :=
    Finset.sum_congr rfl fun h _ => hprod h
  rw [hsum_poly, MvPolynomial.coeff_sum]
  have hcoeff :
      (∑ h : Idx → L,
        (MvPolynomial.monomial (∑ p : Idx, Finsupp.single (h p) (w p)) (1 : ℚ)).coeff
          (Finsupp.equivFunOnFinite.symm θ)) =
        ∑ h : Idx → L,
          if ∑ p : Idx, Finsupp.single (h p) (w p) = Finsupp.equivFunOnFinite.symm θ
          then (1 : ℚ) else 0 :=
    Finset.sum_congr rfl fun h _ => MvPolynomial.coeff_monomial _ _ _
  rw [hcoeff, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem subduced_fiber_content_iff {G X L ι : Type*} [Group G]
    [MulAction G X] [Finite X] [Finite L] {K : ι → Subgroup G}
    {typ : MulAction.orbitRel.Quotient G X → ι}
    (htyp : ∀ α, ∃ x ∈ α.orbit, MulAction.stabilizer G x = K (typ α)) (H : Subgroup G)
    (θ : L → ℕ)
    [Fintype (MulAction.orbitRel.Quotient G X)]
    [∀ α : MulAction.orbitRel.Quotient G X,
      Fintype (MulAction.orbitRel.Quotient H (G ⧸ K (typ α)))]
    (h : (Σ α : MulAction.orbitRel.Quotient G X,
      MulAction.orbitRel.Quotient H (G ⧸ K (typ α))) → L) :
    (∀ l, Nat.card {x // (h ∘ subducedOrbMap htyp H) x = l} = θ l) ↔
      (∑ p : Σ α : MulAction.orbitRel.Quotient G X,
          MulAction.orbitRel.Quotient H (G ⧸ K (typ α)),
        Finsupp.single (h p) (Nat.card p.2.orbit)) =
        Finsupp.equivFunOnFinite.symm θ := by
  classical
  let Ω := MulAction.orbitRel.Quotient G X
  let Q (α : Ω) := MulAction.orbitRel.Quotient H (G ⧸ K (typ α))
  have hfib : ∀ l : L,
      Nat.card {x : X // (h ∘ subducedOrbMap htyp H) x = l} =
        (∑ p : Σ α : Ω, Q α, Finsupp.single (h p) (Nat.card p.2.orbit)) l := by
    intro l
    dsimp only [Function.comp_apply]
    let eSub : {x : X // h (subducedOrbMap htyp H x) = l} ≃
        Σ p : {p : Σ α : Ω, Q α // h p = l},
          {x : X // subducedOrbMap htyp H x = p.1} :=
      { toFun := fun x => ⟨⟨subducedOrbMap htyp H x.1, x.2⟩, ⟨x.1, rfl⟩⟩
        invFun := fun ⟨p, x⟩ => ⟨x.1, by simp [x.2, p.2]⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, hx⟩⟩ => by cases hx; rfl }
    rw [Nat.card_congr eSub, Nat.card_sigma]
    have hcard_sum :
        (∑ p : {p : Σ α : Ω, Q α // h p = l},
          Nat.card {x : X // subducedOrbMap htyp H x = p.1}) =
          ∑ p : {p : Σ α : Ω, Q α // h p = l}, Nat.card p.1.2.orbit :=
      Finset.sum_congr rfl fun p _ => by
        rw [← Sigma.eta p.1, card_fiber_subducedOrbMap htyp H p.1.1 p.1.2]
    rw [hcard_sum, Finset.sum_apply']
    simp_rw [Finsupp.single_apply]
    let fs := (Finset.univ : Finset (Σ α : Ω, Q α)).filter (fun p => h p = l)
    have hfil :
        (∑ p : {p : Σ α : Ω, Q α // h p = l}, Nat.card p.1.2.orbit) =
          Finset.sum fs (fun p => Nat.card p.2.orbit) := by
      let esub : {p : Σ α : Ω, Q α // h p = l} ≃ fs :=
        { toFun := fun p => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩
          invFun := fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Finset.sum_coe_sort fs]
      exact Fintype.sum_equiv esub _ _ fun _ => rfl
    rw [hfil, Finset.sum_filter]
  constructor
  · intro hm
    ext l
    rw [← hfib l, hm l]
    rfl
  · intro heq l
    rw [hfib l, heq]
    rfl

private theorem prod_sigma_eq_finprod {Ω : Type*} {Q : Ω → Type*} {M : Type*} [CommMonoid M]
    [Fintype Ω] [∀ α, Fintype (Q α)] (f : (α : Ω) → Q α → M) :
    (∏ᶠ α : Ω, ∏ᶠ o : Q α, f α o) = ∏ p : Σ α : Ω, Q α, f p.1 p.2 := by
  simp_rw [finprod_eq_prod_of_fintype]
  exact (Fintype.prod_sigma' f).symm

/-- **Prescribed-content fixed-map count via subduced cycle indices.** For a finite group `G`
acting on a finite set `X`, a finite label set `L`, orbit stabilizer representatives
`K (typ α)`, a subgroup `H ≤ G`, and a content `θ : L → ℕ`, the number of `H`-invariant maps
`f : X → L` (`∀ h ∈ H, ∀ x, f (h⁻¹ • x) = f x`) with fibre sizes `θ` equals the
coefficient of `∏ l, X l ^ θ l` in `∏ α, ∏ o, MvPolynomial.psum L ℚ |o|`, where
`α` runs over `G`-orbits on `X` and `o` runs over `H`-orbits on `G ⧸ K (typ α)`.

Source: S. Fujita, *Standard mark table and standard USCI-CF table of the point group $D_{6h}$.
Unification of candidates derived from different $D_{6h}$-skeletons*, MATCH Commun. Math.
Comput. Chem. 87 (2022), 481–525 (§5, pp. 498–499, unit subduced cycle indices); the
prescribed-content coefficient extraction with `MvPolynomial.psum` is derived here. -/
theorem card_fixed_fun_content_eq_coeff_finprod {G X L ι : Type*} [Group G] [Finite G]
    [MulAction G X] [Finite X] [Fintype L] (K : ι → Subgroup G)
    (typ : MulAction.orbitRel.Quotient G X → ι)
    (htyp : ∀ α, ∃ x ∈ α.orbit, MulAction.stabilizer G x = K (typ α))
    (H : Subgroup G) (θ : L → ℕ) :
    (Nat.card {f : X → L // (∀ l, Nat.card {x // f x = l} = θ l) ∧
        ∀ h ∈ H, ∀ x, f (h⁻¹ • x) = f x} : ℚ) =
      (∏ᶠ α, ∏ᶠ o : MulAction.orbitRel.Quotient H (G ⧸ K (typ α)),
        MvPolynomial.psum L ℚ (Nat.card o.orbit)).coeff
          (Finsupp.equivFunOnFinite.symm θ) := by
  let Ω := MulAction.orbitRel.Quotient G X
  let Q (α : Ω) := MulAction.orbitRel.Quotient H (G ⧸ K (typ α))
  let instΩ : Fintype Ω := Fintype.ofFinite Ω
  let instQ (α : Ω) : Fintype (Q α) := Fintype.ofFinite (Q α)
  let instIdx : Fintype (Σ α : Ω, Q α) := @Sigma.instFintype Ω Q instQ instΩ
  have hfin := @prod_sigma_eq_finprod Ω Q (MvPolynomial L ℚ) _ instΩ instQ
    (fun _ o => MvPolynomial.psum L ℚ (Nat.card o.orbit))
  change _ = (∏ᶠ α : Ω, ∏ᶠ o : Q α, MvPolynomial.psum L ℚ (Nat.card o.orbit)).coeff _
  rw [hfin]
  have hpol := @polya_prod_coeff L (Σ α : Ω, Q α) _ instIdx (fun p => Nat.card p.2.orbit) θ
  rw [hpol]
  let eC : {h : (Σ α : Ω, Q α) → L //
        ∀ l, Nat.card {x // (h ∘ subducedOrbMap htyp H) x = l} = θ l} ≃
      {h : (Σ α : Ω, Q α) → L //
        @Finset.sum (Σ α : Ω, Q α) (L →₀ ℕ) _ (@Finset.univ _ instIdx)
          (fun p => Finsupp.single (h p) (Nat.card p.2.orbit)) =
            Finsupp.equivFunOnFinite.symm θ} :=
    Equiv.subtypeEquivRight fun h =>
      @subduced_fiber_content_iff G X L ι _ _ _ _ K typ htyp H θ instΩ instQ h
  let eF : {f : X → L // (∀ l, Nat.card {x // f x = l} = θ l) ∧
        ∀ h ∈ H, ∀ x, f (h⁻¹ • x) = f x} ≃
      {h : (Σ α : Ω, Q α) → L //
        ∀ l, Nat.card {x // (h ∘ subducedOrbMap htyp H) x = l} = θ l} :=
    { toFun := fun f =>
        ⟨fun p => f.1 (Classical.choose (subducedOrbMap_surjective htyp H p)), by
          have heq :
              (fun p => f.1 (Classical.choose (subducedOrbMap_surjective htyp H p))) ∘
                subducedOrbMap htyp H = f.1 := by
            funext x
            obtain ⟨h, hh⟩ := (subducedOrbMap_eq_iff htyp H).mp
              (Classical.choose_spec
                (subducedOrbMap_surjective htyp H (subducedOrbMap htyp H x)))
            change f.1 (Classical.choose _) = f.1 x
            rw [eq_inv_smul_iff.mpr hh]
            exact f.2.2 h.1 h.2 x
          rw [heq]
          exact f.2.1⟩
      invFun := fun h => ⟨h.1 ∘ subducedOrbMap htyp H, h.2, fun k hk x =>
        congrArg h.1 (subducedOrbMap_smul htyp H ⟨k⁻¹, H.inv_mem hk⟩ x)⟩
      left_inv := fun f => Subtype.ext <| funext fun x => by
        obtain ⟨h, hh⟩ := (subducedOrbMap_eq_iff htyp H).mp
          (Classical.choose_spec
            (subducedOrbMap_surjective htyp H (subducedOrbMap htyp H x)))
        change f.1 (Classical.choose _) = f.1 x
        rw [eq_inv_smul_iff.mpr hh]
        exact f.2.2 h.1 h.2 x
      right_inv := fun h => Subtype.ext <| funext fun p =>
        congrArg h.1 (Classical.choose_spec (subducedOrbMap_surjective htyp H p)) }
  exact congrArg (Nat.cast : ℕ → ℚ) (Nat.card_congr (eF.trans eC))

private theorem sum_by_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → β) (g : α → ℕ) :
    (∑ a : α, g a) = ∑ b : β, ∑ a : {a : α // p a = b}, g a.1 := by
  rw [← Fintype.sum_sigma']
  exact (Fintype.sum_equiv (Equiv.sigmaFiberEquiv p) _ _ fun _ => rfl).symm

private theorem stabilizer_conj_orbit {G Y : Type*} [Group G] [MulAction G Y]
    {y₁ y₂ : Y} {K : Subgroup G}
    (hy : Quotient.mk'' y₁ = (Quotient.mk'' y₂ : MulAction.orbitRel.Quotient G Y)) :
    (∃ g : G, ∀ x : G, x ∈ MulAction.stabilizer G y₁ ↔ g * x * g⁻¹ ∈ K) ↔
      (∃ g : G, ∀ x : G, x ∈ MulAction.stabilizer G y₂ ↔ g * x * g⁻¹ ∈ K) := by
  obtain ⟨h, rfl⟩ := Quotient.exact hy
  have hs : ∀ x : G,
      x ∈ MulAction.stabilizer G (h • y₂) ↔
        h⁻¹ * x * h ∈ MulAction.stabilizer G y₂ := fun x => by
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, Subgroup.mem_map_equiv,
      MulAut.conj_symm_apply]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g * h, fun y => ?_⟩
    have h1 :
        y ∈ MulAction.stabilizer G y₂ ↔
          h * y * h⁻¹ ∈ MulAction.stabilizer G (h • y₂) := by
      simpa [mul_assoc] using (hs (h * y * h⁻¹)).symm
    exact h1.trans ((hg (h * y * h⁻¹)).trans (by simp [mul_assoc]))
  · rintro ⟨g, hg⟩
    refine ⟨g * h⁻¹, fun x => ?_⟩
    exact (hs x).trans ((hg (h⁻¹ * x * h)).trans (by simp [mul_assoc]))

private theorem stabilizer_smul_eq_of_conj {G Y : Type*} [Group G] [MulAction G Y]
    {y : Y} {g : G} {K : Subgroup G}
    (hg : ∀ x : G, x ∈ MulAction.stabilizer G y ↔ g * x * g⁻¹ ∈ K) :
    MulAction.stabilizer G (g • y) = K := by
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  ext z
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  simpa [mul_assoc] using hg (g⁻¹ * z * g)

/-- **Fixed-point decomposition along the table of marks.** Let a group `G` act on a finite set
`Y`, and let `K₀, ..., Kₛ` be conjugacy class representatives for all subgroups of `G`. Writing
`M i j` for the number of `Kᵢ`-fixed cosets in `G ⧸ Kⱼ`, `F i` for the number of `Kᵢ`-fixed
points of `Y`, and `A j` for the number of `G`-orbits on `Y` whose point stabilizers are
conjugate to `Kⱼ`, we have `F = A Mᵀ` and `∑ j, A j = |Y / G|`.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (§9, pp. 202–204); the total-orbit count
`∑ j, A j = |Y / G|` is derived here from the stabilizer-class partition of orbits. -/
theorem burnside_mark_table {G Y : Type*} [Group G] [MulAction G Y] [Finite Y]
    {s : ℕ} (K : Fin (s + 1) → Subgroup G)
    (hK_uniq : ∀ H : Subgroup G,
      ∃! j, ∃ g : G, ∀ x : G, x ∈ H ↔ g * x * g⁻¹ ∈ K j) :
    let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ :=
      Matrix.of fun i j => (Nat.card {q : G ⧸ K j // ∀ k ∈ K i, k • q = q} : ℚ)
    let F : Fin (s + 1) → ℚ := fun i =>
      (Nat.card {y : Y // ∀ k ∈ K i, k • y = y} : ℚ)
    let A : Fin (s + 1) → ℚ := fun j =>
      (Nat.card {o : MulAction.orbitRel.Quotient G Y //
        ∃ y, Quotient.mk'' y = o ∧ ∃ g : G,
          ∀ x : G, x ∈ MulAction.stabilizer G y ↔ g * x * g⁻¹ ∈ K j} : ℚ)
    F = Matrix.vecMul A M.transpose ∧
      ∑ j, A j = (Nat.card (MulAction.orbitRel.Quotient G Y) : ℚ) := by
  classical
  let Ω := MulAction.orbitRel.Quotient G Y
  let cls (o : Ω) : Fin (s + 1) :=
    Classical.choose
      (hK_uniq (MulAction.stabilizer G (Classical.choose (Quot.exists_rep o)))).exists
  have hcls_spec (o : Ω) : ∀ j,
      (∃ y, Quotient.mk'' y = o ∧
        ∃ g : G, ∀ x : G, x ∈ MulAction.stabilizer G y ↔ g * x * g⁻¹ ∈ K j) ↔
        cls o = j := by
    intro j
    let y₀ := Classical.choose (Quot.exists_rep o)
    have hy₀ : Quotient.mk'' y₀ = o := Classical.choose_spec (Quot.exists_rep o)
    have huniq := Classical.choose_spec (hK_uniq (MulAction.stabilizer G y₀)).exists
    constructor
    · rintro ⟨y, hy, hc⟩
      have hc0 := (stabilizer_conj_orbit (hy₀.trans hy.symm)).mpr hc
      exact (hK_uniq (MulAction.stabilizer G y₀)).unique huniq hc0
    · rintro rfl
      exact ⟨y₀, hy₀, huniq⟩
  have hA_card : ∀ j,
      Nat.card {o : Ω // ∃ y, Quotient.mk'' y = o ∧
          ∃ g : G, ∀ x : G, x ∈ MulAction.stabilizer G y ↔ g * x * g⁻¹ ∈ K j} =
        Nat.card {o : Ω // cls o = j} := fun j =>
    Nat.card_congr (Equiv.subtypeEquivRight fun o => hcls_spec o j)
  have hsumA : ∑ j : Fin (s + 1),
      (Nat.card {o : Ω // ∃ y, Quotient.mk'' y = o ∧
          ∃ g : G, ∀ x : G, x ∈ MulAction.stabilizer G y ↔ g * x * g⁻¹ ∈ K j} : ℚ) =
      (Nat.card Ω : ℚ) := by
    have hnat : (∑ j : Fin (s + 1), Nat.card {o : Ω // cls o = j}) = Nat.card Ω := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv cls)
    simp_rw [hA_card]
    exact_mod_cast hnat
  refine ⟨funext fun i => ?_, hsumA⟩
  rw [Matrix.vecMul_apply_eq_sum]
  dsimp only [Matrix.of_apply, Matrix.transpose_apply]
  let y₀ (o : Ω) : Y := Classical.choose (Quot.exists_rep o)
  let g₀ (o : Ω) : G :=
    Classical.choose (Classical.choose_spec
      (hK_uniq (MulAction.stabilizer G (y₀ o))).exists)
  let yStar (o : Ω) : Y := g₀ o • y₀ o
  have hyStar_mem (o : Ω) : yStar o ∈ o.orbit := by
    rw [MulAction.orbitRel.Quotient.mem_orbit]
    have hy₀ : (Quotient.mk'' (y₀ o) : Ω) = o := Classical.choose_spec (Quot.exists_rep o)
    have hq : (Quotient.mk'' (yStar o) : Ω) = Quotient.mk'' (y₀ o) :=
      Quotient.sound ⟨g₀ o, rfl⟩
    exact hq.trans hy₀
  have hyStar_stab (o : Ω) : MulAction.stabilizer G (yStar o) = K (cls o) :=
    stabilizer_smul_eq_of_conj (Classical.choose_spec (Classical.choose_spec
      (hK_uniq (MulAction.stabilizer G (y₀ o))).exists))
  have hfix_orbit : ∀ o : Ω,
      Nat.card {y : Y // Quotient.mk'' y = o ∧ ∀ k ∈ K i, k • y = y} =
        Nat.card {q : G ⧸ K (cls o) // ∀ k ∈ K i, k • q = q} := fun o =>
    card_fixed_orbit_eq_card_fixed_quotient o (K (cls o)) (K i)
      ⟨yStar o, hyStar_mem o, hyStar_stab o⟩
  have hsum_nat :
      Nat.card {y : Y // ∀ k ∈ K i, k • y = y} =
        ∑ j : Fin (s + 1),
          Nat.card {o : Ω // ∃ y, Quotient.mk'' y = o ∧
              ∃ g : G, ∀ x : G, x ∈ MulAction.stabilizer G y ↔ g * x * g⁻¹ ∈ K j} *
            Nat.card {q : G ⧸ K j // ∀ k ∈ K i, k • q = q} := by
    let instΩ : Fintype Ω := Fintype.ofFinite Ω
    let ePart : {y : Y // ∀ k ∈ K i, k • y = y} ≃
        Σ o : Ω, {y : Y // Quotient.mk'' y = o ∧ ∀ k ∈ K i, k • y = y} :=
      { toFun := fun ⟨y, hy⟩ => ⟨Quotient.mk'' y, ⟨y, rfl, hy⟩⟩
        invFun := fun ⟨_, ⟨y, _, hy⟩⟩ => ⟨y, hy⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨o, ⟨y, hq, hy⟩⟩ => by subst hq; rfl }
    rw [Nat.card_congr ePart, @Nat.card_sigma _ _ instΩ _]
    have hgroup := @sum_by_fiber Ω (Fin (s + 1)) instΩ _ _ cls
      (fun o => Nat.card {y : Y // Quotient.mk'' y = o ∧ ∀ k ∈ K i, k • y = y})
    rw [hgroup]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA_card j]
    have hcon :
        (@Finset.sum {o : Ω // cls o = j} ℕ _ (@Finset.univ _ (@Subtype.fintype _ _ _ instΩ))
          (fun o => Nat.card {y : Y // Quotient.mk'' y = o.1 ∧ ∀ k ∈ K i, k • y = y})) =
          @Finset.sum {o : Ω // cls o = j} ℕ _ (@Finset.univ _ (@Subtype.fintype _ _ _ instΩ))
            (fun _ => Nat.card {q : G ⧸ K j // ∀ k ∈ K i, k • q = q}) :=
      Finset.sum_congr rfl fun o _ => by
        rw [hfix_orbit o.1, o.2]
    rw [hcon, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← @Nat.card_eq_fintype_card _ (@Subtype.fintype _ _ _ instΩ)]
  exact_mod_cast hsum_nat

end MulAction
