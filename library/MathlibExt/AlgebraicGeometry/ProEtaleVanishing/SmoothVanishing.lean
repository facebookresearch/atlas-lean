/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.SmoothCochains
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Vanishing of cohomology of smooth modules in degrees at least two

Let `G` be a compact group such that every invariant locally constant two-cocycle of every open
subgroup with values in `ZMod ℓ` has a primitive. Then every smooth module killed by `ℓ` has no
cohomology in degrees at least two.
-/

@[expose] public section

open Topology

universe u

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

-- Every invariant locally constant two-cocycle with values in `ZMod ℓ` has a primitive.
def VanishTwoConst (ℓ : ℕ) (Γ : Type*) [Group Γ] (Y : Type*) [TopologicalSpace Y]
    [MulAction Γ Y] : Prop :=
  ∀ φ : Y × Y × Y → ZMod ℓ, IsLocallyConstant φ → (∀ (g : Γ) x, φ (g • x) = φ x) →
    IsCocycleTwo φ → ∃ ψ : Y × Y → ZMod ℓ, IsLocallyConstant ψ ∧
      (∀ (g : Γ) x, ψ (g • x) = ψ x) ∧ IsPrimitive ψ φ

section PGroup

universe v

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] {Y : Type*} [TopologicalSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y]

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
-- A nonzero finite module killed by `ℓ` on which every element acts with order a power of `ℓ` has a
-- nonzero fixed vector.
theorem exists_fixed_ne_zero {M : Type*} [AddCommGroup M] [DistribMulAction Γ M] [Finite M]
    [Nontrivial M] (hM : ∀ m : M, ℓ • m = 0) (hp : ∀ g : Γ, ∃ k : ℕ, ∀ m : M, g ^ ℓ ^ k • m = m) :
    ∃ m : M, m ≠ 0 ∧ ∀ g : Γ, g • m = m := by
  let P := (MulAction.toPermHom Γ M).range
  have hP : IsPGroup ℓ P := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨k, hk⟩ := hp g
    refine ⟨k, Subtype.ext ?_⟩
    change (MulAction.toPermHom Γ M g) ^ ℓ ^ k = 1
    rw [← map_pow]
    exact Equiv.ext hk
  have hdvd : ℓ ∣ Nat.card M := by
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have h1 : addOrderOf m = ℓ := addOrderOf_eq_prime (hM m) hm
    rw [← h1]
    exact addOrderOf_dvd_natCard m
  obtain ⟨m, hm, hm0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hdvd
    (a := (0 : M)) (by
      rintro ⟨_, g, rfl⟩
      exact smul_zero g)
  exact ⟨m, hm0.symm, fun g ↦ hm ⟨_, g, rfl⟩⟩

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [ContinuousSMul Γ Y] in
theorem vanishTwo_of_subsingleton {M : Type*} [AddCommGroup M] [DistribMulAction Γ M]
    [Subsingleton M] : VanishTwo Γ Y M := fun _ _ _ ↦
  ⟨fun _ ↦ 0, ⟨IsLocallyConstant.const _, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
    fun _ _ _ ↦ Subsingleton.elim _ _⟩

-- **Devissage for finite modules.**
theorem vanishTwo_of_finite {ρ : Y → Γ} (hρ : Continuous ρ)
    (hρ' : ∀ (g : Γ) y, ρ (g • y) = g * ρ y) (hZ : VanishTwoConst ℓ Γ Y) (n : ℕ) :
    ∀ (M : Type v) [AddCommGroup M] [DistribMulAction Γ M] [Finite M], Nat.card M ≤ n →
      IsSmooth Γ M → (∀ m : M, ℓ • m = 0) →
      (∀ g : Γ, ∃ k : ℕ, ∀ m : M, g ^ ℓ ^ k • m = m) → VanishTwo Γ Y M := by
  induction n with
  | zero =>
    intro M _ _ _ hn
    exact absurd hn (by have := Nat.card_pos (α := M); omega)
  | succ n ih =>
    intro M _ _ _ hn hsm hM hp
    rcases subsingleton_or_nontrivial M with h | h
    · exact vanishTwo_of_subsingleton
    obtain ⟨m, hm0, hm⟩ := exists_fixed_ne_zero (Γ := Γ) hM hp
    let i : ZMod ℓ →+ M := ZMod.lift ℓ ⟨zmultiplesHom M m, by
      change ((ℓ : ℤ) • m) = 0
      rw [natCast_zsmul, hM]⟩
    have hi1 : ∀ z : ℤ, i (z : ZMod ℓ) = z • m := fun z ↦ ZMod.lift_coe _ _ z
    have hinj : Function.Injective i := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
      rw [hi1] at ha
      have h1 : addOrderOf m = ℓ := addOrderOf_eq_prime (hM m) hm0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← h1]
      exact addOrderOf_dvd_iff_zsmul_eq_zero.2 ha
    have hifix : ∀ (g : Γ) a, g • i a = i a := fun g a ↦ by
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
      rw [hi1, smul_comm, hm]
    let S := i.range
    have hS : ∀ (g : Γ), ∀ x ∈ S, g • x ∈ S := by
      rintro g _ ⟨a, rfl⟩
      exact ⟨a, (hifix g a).symm⟩
    let _ : DistribMulAction Γ (M ⧸ S) := quotientAction S hS
    let _ : DistribMulAction Γ (ZMod ℓ) :=
      { smul := fun _ a ↦ a
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl
        smul_zero := fun _ ↦ rfl
        smul_add := fun _ _ _ ↦ rfl }
    have hq : ∀ (g : Γ) (x : M), QuotientAddGroup.mk' S (g • x) = g • QuotientAddGroup.mk' S x :=
      fun _ _ ↦ rfl
    have hcard : Nat.card (M ⧸ S) ≤ n := by
      have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S
      have h2 : 1 < Nat.card S := by
        have : Nontrivial S := ⟨⟨i 1, 1, rfl⟩, 0, fun h ↦ by
          have h3 : i 1 = i 0 := (congrArg Subtype.val h).trans (map_zero i).symm
          exact one_ne_zero (hinj h3)⟩
        exact Finite.one_lt_card
      have h3 : 0 < Nat.card (M ⧸ S) := Nat.card_pos
      nlinarith
    have hquot := ih (M ⧸ S) hcard
      (fun x ↦ by
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨U, hU, hUy⟩ := hsm y
        exact ⟨U, hU, fun u hu ↦ congrArg (QuotientAddGroup.mk' S) (hUy u hu)⟩)
      (fun x ↦ by
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact congrArg (QuotientAddGroup.mk' S) (hM y))
      (fun g ↦ by
        obtain ⟨k, hk⟩ := hp g
        refine ⟨k, fun x ↦ ?_⟩
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact congrArg (QuotientAddGroup.mk' S) (hk y))
    refine VanishTwo.extension hρ hρ' (M' := ZMod ℓ) (N := M ⧸ S)
      (fun a ↦ ⟨⊤, isOpen_univ, fun _ _ ↦ rfl⟩) hsm i (QuotientAddGroup.mk' S)
      (fun g a ↦ (hifix g a).symm) hq hinj (QuotientAddGroup.mk'_surjective S)
      (fun x ↦ by rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]; rfl) ?_ hquot
    intro φ hφ hcoc
    obtain ⟨ψ, h1, h2, h3⟩ := hZ φ hφ.lc (fun g x ↦ hφ.equiv g trivial x) hcoc
    exact ⟨ψ, ⟨h1, fun g _ x ↦ h2 g x⟩, h3⟩

end PGroup

section Finite

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

omit [CompactSpace G] in
-- **From trivial coefficients to finite modules.**
theorem vanishTwo_of_finite' (hZ : ∀ H : Subgroup G, IsOpen (H : Set G) → VanishTwoConst ℓ H G)
    (M : Type*) [AddCommGroup M] [DistribMulAction G M] [Finite M] (hsm : IsSmooth G M)
    (hM : ∀ m : M, ℓ • m = 0) : VanishTwo G G M := by
  intro φ hφ hcoc
  let τ := MulAction.toPermHom G M
  let P : Sylow ℓ τ.range := default
  let H : Subgroup G := (P : Subgroup τ.range).comap τ.rangeRestrict
  have hidx : H.index = (P : Subgroup τ.range).index :=
    Subgroup.index_comap_of_surjective _ τ.rangeRestrict_surjective
  have hcop : Nat.Coprime H.index ℓ := by
    rw [hidx, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ.out]
    exact P.not_dvd_index
  have : H.FiniteIndex := ⟨fun h ↦ by
    rw [h] at hcop
    exact hℓ.out.one_lt.ne' (by simpa using hcop)⟩
  -- the kernel of the action is open
  have hker : IsOpen (τ.ker : Set G) := by
    choose U hU hUm using hsm
    have h1 : (⋂ m, (U m : Set G)) ⊆ τ.ker := fun g hg ↦
      MonoidHom.mem_ker.2 (Equiv.ext fun m ↦ hUm m g (Set.mem_iInter.1 hg m))
    exact Subgroup.isOpen_of_mem_nhds _ (g := 1)
      (Filter.mem_of_superset ((isOpen_iInter_of_finite hU).mem_nhds
        (Set.mem_iInter.2 fun m ↦ (U m).one_mem)) h1)
  have hHo : IsOpen (H : Set G) := by
    refine Subgroup.isOpen_mono (fun g hg ↦ ?_) hker
    have : τ.rangeRestrict g = 1 := Subtype.ext (MonoidHom.mem_ker.1 hg)
    change τ.rangeRestrict g ∈ (P : Subgroup τ.range)
    rw [this]
    exact one_mem _
  obtain ⟨ρ, hρ, hρH, hρ'⟩ := exists_equivariant_subgroup (Y := G) (ρ := id) continuous_id
    (fun _ _ ↦ rfl) H hHo
  have hsmH : IsSmooth H M := fun m ↦ by
    obtain ⟨U, hU, hUm⟩ := hsm m
    exact ⟨U.subgroupOf H, hU.preimage continuous_subtype_val, fun u hu ↦ hUm u hu⟩
  obtain ⟨ψ, hψ, hψφ⟩ := vanishTwo_of_finite (Γ := H) (Y := G) (ρ := fun g ↦ ⟨ρ g, hρH g⟩)
    (hρ.subtype_mk _) (fun g y ↦ Subtype.ext (hρ' g g.2 y)) (hZ H hHo) (Nat.card M) M le_rfl hsmH
    hM (fun g ↦ by
      obtain ⟨k, hk⟩ := P.isPGroup ⟨_, g.2⟩
      refine ⟨k, fun m ↦ ?_⟩
      have h1 : τ (g : G) ^ ℓ ^ k = 1 :=
        congrArg (fun x : (P : Subgroup τ.range) ↦ ((x : τ.range) : Equiv.Perm M)) hk
      rw [← map_pow] at h1
      exact Equiv.ext_iff.1 h1 m) φ ⟨hφ.lc, fun u _ x ↦ hφ.equiv u trivial x⟩ hcoc
  exact exists_primitive_of_coprime (U := H) hcop hM hφ
    ⟨hψ.lc, fun u hu x ↦ hψ.equiv ⟨u, hu⟩ trivial x⟩ hψφ

-- **From finite modules to smooth modules.**
theorem vanishTwo_of_isSmooth (hZ : ∀ H : Subgroup G, IsOpen (H : Set G) → VanishTwoConst ℓ H G)
    (M : Type*) [AddCommGroup M] [DistribMulAction G M] (hsm : IsSmooth G M)
    (hM : ∀ m : M, ℓ • m = 0) : VanishTwo G G M := by
  intro φ hφ hcoc
  have hfin : (Set.range φ).Finite := hφ.lc.range_finite
  -- orbits are finite
  have horb : ∀ m : M, (MulAction.orbit G m).Finite := fun m ↦ by
    obtain ⟨U, hU, hUm⟩ := hsm m
    have hlc : IsLocallyConstant fun g : G ↦ g • m :=
      isLocallyConstant_smul hsm continuous_id (IsLocallyConstant.const m)
    exact hlc.range_finite
  let T : Set M := ⋃ m ∈ Set.range φ, MulAction.orbit G m
  have hT : T.Finite := hfin.biUnion fun m _ ↦ horb m
  let S := AddSubgroup.closure T
  have hTS : ∀ (g : G), ∀ m ∈ T, g • m ∈ T := by
    intro g m hm
    obtain ⟨n, hn, hmn⟩ := Set.mem_iUnion₂.1 hm
    exact Set.mem_iUnion₂.2 ⟨n, hn, (MulAction.orbit_eq_iff.2 hmn) ▸ MulAction.smul_orbit_subset g n
      |> fun _ ↦ by
        obtain ⟨h, rfl⟩ := hmn
        exact ⟨g * h, mul_smul g h n⟩⟩
  have hS : ∀ (g : G), ∀ m ∈ S, g • m ∈ S := fun g m hm ↦ by
    have h1 : S ≤ S.comap (DistribSMul.toAddMonoidHom M g) :=
      (AddSubgroup.closure_le _).2 fun x hx ↦ AddSubgroup.subset_closure (hTS g x hx)
    exact h1 hm
  let _ : DistribMulAction G S := subAction S hS
  have hSfin : Finite S := by
    have h0 : S.FG := (AddSubgroup.fg_iff S).2 ⟨T, rfl, hT⟩
    have : AddGroup.FG S := (AddGroup.fg_iff_addSubgroup_fg S).2 h0
    exact AddCommGroup.finite_of_fg_isAddTorsion S fun m ↦
      isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨ℓ, hℓ.out.pos, Subtype.ext (hM m)⟩
  have hφS : ∀ x, φ x ∈ S := fun x ↦ AddSubgroup.subset_closure
    (Set.mem_iUnion₂.2 ⟨φ x, ⟨x, rfl⟩, MulAction.mem_orbit_self _⟩)
  obtain ⟨ψ, hψ, hψφ⟩ := vanishTwo_of_finite' hZ S
    (fun m ↦ by
      obtain ⟨U, hU, hUm⟩ := hsm m
      exact ⟨U, hU, fun u hu ↦ Subtype.ext (hUm u hu)⟩)
    (fun m ↦ Subtype.ext (hM m)) (fun x ↦ ⟨φ x, hφS x⟩)
    ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x ↦
      ((IsLocallyConstant.iff_eventually_eq _).1 hφ.lc x).mono fun _ h ↦ Subtype.ext h,
      fun u hu x ↦ Subtype.ext (hφ.equiv u hu x)⟩
    (fun a b c d ↦ Subtype.ext (hcoc a b c d))
  exact ⟨fun x ↦ ψ x, hψ.map (Subtype.val : S → M) fun _ _ _ ↦ rfl,
    fun a b c ↦ congrArg Subtype.val (hψφ a b c)⟩

end Finite

section Higher

variable {ℓ : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

-- The homogeneous differential.
def dFin {Y M : Type*} [AddCommGroup M] {n : ℕ} (ψ : (Fin n → Y) → M) : (Fin (n + 1) → Y) → M :=
  fun x ↦ ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • ψ (x ∘ i.succAbove)

theorem dFin_dFin {Y M : Type*} [AddCommGroup M] {n : ℕ} (ψ : (Fin n → Y) → M)
    (x : Fin (n + 2) → Y) : dFin (dFin ψ) x = 0 := by
  unfold dFin
  simp only [Finset.smul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun a _ ↦ (a.1.succAbove a.2, a.2.predAbove a.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ -
    have h1 : (x ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
        (x ∘ i.succAbove) ∘ j.succAbove := funext fun k ↦
      congrArg x (Fin.succAbove_succAbove_succAbove_predAbove i j k)
    simp only [h1, smul_smul, ← add_smul, ← pow_add]
    have h2 : (-1 : ℤ) ^ ((i.succAbove j : ℕ) + (j.predAbove i : ℕ)) =
        - (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) := by
      rcases Fin.lt_or_le j.castSucc i with h | h
      · obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) = m + 1 := ⟨i - 1, by have := Fin.lt_def.1 h; omega⟩
        rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
        simp only [Fin.val_castSucc, Fin.val_pred, hm, Nat.add_sub_cancel]
        ring
      · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
        simp only [Fin.val_succ, Fin.coe_castPred]
        ring
    rw [h2, add_neg_cancel, zero_smul]
  · rintro ⟨i, j⟩ - - h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · rintro ⟨i, j⟩ -
    exact Finset.mem_univ _
  · rintro ⟨i, j⟩ -
    refine Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.ext ?_)
    simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
      Fin.val_pred, Fin.coe_castPred, dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
    split_ifs <;> lia

theorem dFin_map {Y M N : Type*} [AddCommGroup M] [AddCommGroup N] {n : ℕ} (p : M →+ N)
    (ψ : (Fin n → Y) → M) (x : Fin (n + 1) → Y) : dFin (fun y ↦ p (ψ y)) x = p (dFin ψ x) := by
  simp only [dFin, map_sum, map_zsmul]

theorem dFin_sub {Y M : Type*} [AddCommGroup M] {n : ℕ} (ψ χ : (Fin n → Y) → M)
    (x : Fin (n + 1) → Y) : dFin (fun y ↦ ψ y - χ y) x = dFin ψ x - dFin χ x := by
  simp only [dFin, smul_sub, Finset.sum_sub_distrib]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem IsCochain.dFin {M : Type*} [AddCommGroup M] [DistribMulAction G M] {n : ℕ}
    {ψ : (Fin n → G) → M} (hψ : IsCochain (⊤ : Subgroup G) ψ) :
    IsCochain (⊤ : Subgroup G) (dFin ψ) := by
  refine ⟨?_, fun u hu x ↦ ?_⟩
  · have h1 : ∀ i : Fin (n + 1), IsLocallyConstant fun x : Fin (n + 1) → G ↦
        ψ (x ∘ i.succAbove) := fun i ↦ hψ.lc.comp_continuous (by fun_prop)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h2 := Filter.eventually_all.2 fun i ↦ (IsLocallyConstant.iff_eventually_eq _).1 (h1 i) x
    filter_upwards [h2] with y hy
    exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (hy i)
  · simp only [ProEtaleVanishing.dFin, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm u]
    exact congrArg _ (hψ.equiv u hu (x ∘ i.succAbove))

-- The coinduced module of locally constant functions on the group.
def Coind (G M : Type*) [TopologicalSpace G] := LocallyConstant G M

namespace Coind

variable {M : Type*} [AddCommGroup M] [DistribMulAction G M]

instance instAddCommGroup : AddCommGroup (Coind G M) :=
  inferInstanceAs (AddCommGroup (LocallyConstant G M))

-- The value at a point.
def ev (x : G) : Coind G M →+ M where
  toFun f := LocallyConstant.toFun f x
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [DistribMulAction G M] in
theorem ext {f f' : Coind G M} (h : ∀ x, ev x f = ev x f') : f = f' :=
  LocallyConstant.ext h

instance instDistribMulAction : DistribMulAction G (Coind G M) where
  smul g f := (⟨fun x ↦ g • ev (g⁻¹ * x) f, (LocallyConstant.isLocallyConstant
    (f : LocallyConstant G M) |>.comp_continuous (continuous_const.mul continuous_id)).comp
      (g • ·)⟩ : LocallyConstant G M)
  one_smul f := ext fun x ↦ by
    change (1 : G) • ev ((1 : G)⁻¹ * x) f = ev x f
    rw [one_smul, inv_one, one_mul]
  mul_smul g h f := ext fun x ↦ by
    change (g * h) • ev ((g * h)⁻¹ * x) f = g • h • ev (h⁻¹ * (g⁻¹ * x)) f
    rw [mul_smul, mul_inv_rev, mul_assoc]
  smul_zero g := ext fun x ↦ smul_zero g
  smul_add g f f' := ext fun x ↦ smul_add g _ _

omit [CompactSpace G] in
theorem ev_smul (g x : G) (f : Coind G M) : ev x (g • f) = g • ev (g⁻¹ * x) f := rfl

theorem isSmooth (hM : IsSmooth G M) : IsSmooth G (Coind G M) := by
  intro f
  have hf : IsLocallyConstant fun x ↦ ev x f :=
    LocallyConstant.isLocallyConstant (f : LocallyConstant G M)
  -- near `1`, `g` fixes `f`
  have h1 : ∀ᶠ g in 𝓝 (1 : G), ∀ x : G, g • ev (g⁻¹ * x) f = ev x f := by
    have h2 : IsLocallyConstant fun q : G × G ↦ q.1 • ev (q.1⁻¹ * q.2) f :=
      isLocallyConstant_smul hM continuous_fst
        (hf.comp_continuous (continuous_fst.inv.mul continuous_snd))
    have h2' : IsLocallyConstant fun q : G × G ↦ ev q.2 f := hf.comp_continuous continuous_snd
    have h3 := isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := (1 : G)) (K := (Set.univ : Set G))
      (P := fun g x ↦ g • ev (g⁻¹ * x) f = ev x f) fun x _ ↦ by
        filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 h2 (1, x),
          (IsLocallyConstant.iff_eventually_eq _).1 h2' (1, x)] with q hq hq'
        rw [hq, hq', inv_one, one_mul, one_smul]
    exact h3.mono fun g hg x ↦ hg x trivial
  refine ⟨MulAction.stabilizer G f, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_,
    fun u hu ↦ MulAction.mem_stabilizer_iff.1 hu⟩
  exact Filter.mem_of_superset h1 fun g hg ↦ MulAction.mem_stabilizer_iff.2 (ext hg)

end Coind

-- **Vanishing in degrees at least two**, by dimension shifting.
theorem exists_dFin_eq
    (h2 : ∀ (M : Type (u + 1)) [AddCommGroup M] [DistribMulAction G M], IsSmooth G M →
      (∀ m : M, ℓ • m = 0) → VanishTwo G G M) (n : ℕ) :
    ∀ (M : Type (u + 1)) [AddCommGroup M] [DistribMulAction G M], IsSmooth G M →
      (∀ m : M, ℓ • m = 0) → ∀ φ : (Fin (n + 3) → G) → M, IsCochain (⊤ : Subgroup G) φ →
        (∀ x, dFin φ x = 0) →
          ∃ ψ : (Fin (n + 2) → G) → M, IsCochain (⊤ : Subgroup G) ψ ∧ ∀ x, dFin ψ x = φ x := by
  induction n with
  | zero =>
    intro M _ _ hsm hM φ hφ hcoc
    obtain ⟨ψ, hψ, hψφ⟩ := h2 M hsm hM (fun x ↦ φ ![x.1, x.2.1, x.2.2])
      (hφ.comp (f := fun x : G × G × G ↦ ![x.1, x.2.1, x.2.2])
        (by
          refine continuous_pi fun i ↦ ?_
          fin_cases i
          · exact continuous_fst
          · exact continuous_fst.comp continuous_snd
          · exact continuous_snd.comp continuous_snd) fun g x ↦ by
          ext i
          fin_cases i <;> rfl) (fun a b c d ↦ by
        have h3 : ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • φ (![a, b, c, d] ∘ i.succAbove) = 0 :=
          hcoc ![a, b, c, d]
        rw [Fin.sum_univ_four] at h3
        have e0 : ![a, b, c, d] ∘ (0 : Fin 4).succAbove = ![b, c, d] := by
          ext i; fin_cases i <;> rfl
        have e1 : ![a, b, c, d] ∘ (1 : Fin 4).succAbove = ![a, c, d] := by
          ext i; fin_cases i <;> rfl
        have e2 : ![a, b, c, d] ∘ (2 : Fin 4).succAbove = ![a, b, d] := by
          ext i; fin_cases i <;> rfl
        have e3 : ![a, b, c, d] ∘ (3 : Fin 4).succAbove = ![a, b, c] := by
          ext i; fin_cases i <;> rfl
        rw [e0, e1, e2, e3] at h3
        rw [← h3]
        norm_num
        abel)
    refine ⟨fun x ↦ ψ (x 0, x 1), hψ.comp (f := fun x : Fin 2 → G ↦ (x 0, x 1)) (by fun_prop)
      fun _ _ ↦ rfl, fun x ↦ ?_⟩
    have h3 := hψφ (x 0) (x 1) (x 2)
    have h4 : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
    simp only [h4] at h3
    rw [← h3]
    refine (Fin.sum_univ_three (fun i : Fin 3 ↦ (-1 : ℤ) ^ (i : ℕ) •
      ψ ((x ∘ i.succAbove) 0, (x ∘ i.succAbove) 1))).trans ?_
    change (-1 : ℤ) ^ 0 • ψ (x 1, x 2) + (-1 : ℤ) ^ 1 • ψ (x 0, x 2) +
      (-1 : ℤ) ^ 2 • ψ (x 0, x 1) = _
    norm_num
    abel
  | succ n ih =>
    intro M _ _ hsm hM φ hφ hcoc
    have hsm1 : IsSmooth G (Coind G M) := Coind.isSmooth hsm
    let c : M →+ Coind G M :=
      { toFun := LocallyConstant.const G
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hc : ∀ (g : G) m, c (g • m) = g • c m := fun g m ↦ Coind.ext fun _ ↦ rfl
    have hcinj : Function.Injective c := fun a b h ↦ congrArg (Coind.ev (1 : G)) h
    let S := c.range
    have hS : ∀ (g : G), ∀ m ∈ S, g • m ∈ S := by
      rintro g _ ⟨m, rfl⟩
      exact ⟨g • m, hc g m⟩
    let _ : DistribMulAction G (Coind G M ⧸ S) := quotientAction S hS
    let p := QuotientAddGroup.mk' S
    have hp : ∀ (g : G) x, p (g • x) = g • p x := fun _ _ ↦ rfl
    let ψ : (Fin (n + 3) → G) → Coind G M := fun x ↦
      (⟨fun t ↦ φ (Fin.cons t x), hφ.lc.comp_continuous (by fun_prop)⟩ : LocallyConstant G M)
    have hψ : IsCochain (⊤ : Subgroup G) ψ := by
      refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_, fun g hg x ↦ ?_⟩
      · have h3 := isCompact_univ.eventually_forall_of_forall_eventually
          (x₀ := x) (K := (Set.univ : Set G))
          (P := fun y t ↦ φ (Fin.cons t y) = φ (Fin.cons t x)) fun t _ ↦ by
            have h4 : IsLocallyConstant fun q : (Fin (n + 3) → G) × G ↦
                φ (Fin.cons (α := fun _ ↦ G) q.2 q.1) := hφ.lc.comp_continuous (by fun_prop)
            have h5 : IsLocallyConstant fun q : (Fin (n + 3) → G) × G ↦
                φ (Fin.cons (α := fun _ ↦ G) q.2 x) := hφ.lc.comp_continuous (by fun_prop)
            filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 h4 (x, t),
              (IsLocallyConstant.iff_eventually_eq _).1 h5 (x, t)] with q hq hq'
            rw [hq, hq']
        exact h3.mono fun y hy ↦ Coind.ext fun t ↦ hy t trivial
      · refine Coind.ext fun t ↦ ?_
        change φ (Fin.cons t (g • x)) = g • φ (Fin.cons (g⁻¹ * t) x)
        rw [← hφ.equiv g hg]
        congr 1
        ext i
        refine Fin.cases ?_ (fun j ↦ rfl) i
        change t = g * (g⁻¹ * t)
        rw [mul_inv_cancel_left]
    have hdψ : ∀ x, dFin ψ x = c (φ x) := fun x ↦ Coind.ext fun t ↦ by
      have h3 := hcoc (Fin.cons t x)
      unfold dFin at h3 ⊢
      rw [Fin.sum_univ_succ] at h3
      change Coind.ev t _ = φ x
      rw [map_sum]
      simp only [map_zsmul]
      have h4 : (Fin.cons t x : Fin (n + 5) → G) ∘ (0 : Fin (n + 5)).succAbove = x := by
        ext i
        simp
      have h5 : ∀ i : Fin (n + 4), (Fin.cons t x : Fin (n + 5) → G) ∘ i.succ.succAbove =
          Fin.cons t (x ∘ i.succAbove) := fun i ↦ by
        ext j
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · simp
        · simp
      rw [h4] at h3
      simp only [h5, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one,
        neg_smul, Finset.sum_neg_distrib] at h3
      exact (add_neg_eq_zero.1 h3).symm
    obtain ⟨χb, hχb, hχψ⟩ := ih (Coind G M ⧸ S)
      (fun x ↦ by
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨U, hU, hUy⟩ := hsm1 y
        exact ⟨U, hU, fun u hu ↦ congrArg p (hUy u hu)⟩)
      (fun x ↦ by
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact congrArg p (Coind.ext fun t ↦ (map_nsmul (Coind.ev t) ℓ y).trans (hM _)))
      (fun x ↦ p (ψ x)) (hψ.map p fun u _ ↦ hp u) fun x ↦ by
        rw [dFin_map, hdψ]
        exact (QuotientAddGroup.eq_zero_iff _).2 ⟨_, rfl⟩
    obtain ⟨χ, hχ, hχ'⟩ := IsCochain.exists_lift (X := Fin (n + 2) → G) hsm1
      (ρ := fun x ↦ x 0) (continuous_apply 0) (fun _ ↦ trivial) (fun _ _ _ ↦ rfl) p
      (fun u _ ↦ hp u) hχb fun x ↦ QuotientAddGroup.mk'_surjective S _
    obtain ⟨θ, hθ, hθ'⟩ := IsCochain.exists_lift (X := Fin (n + 3) → G) hsm
      (ρ := fun x ↦ x 0) (continuous_apply 0) (fun _ ↦ trivial) (fun _ _ _ ↦ rfl) c
      (fun u _ ↦ hc u) (hψ.sub hχ.dFin) fun x ↦ by
        have h3 : p (ψ x - dFin χ x) = 0 := by
          rw [map_sub, ← dFin_map, ← hχψ x, sub_eq_zero]
          simp only [hχ']
        exact (QuotientAddGroup.eq_zero_iff _).1 h3
    refine ⟨θ, hθ, fun x ↦ hcinj ?_⟩
    rw [← dFin_map]
    simp only [hθ']
    rw [dFin_sub, dFin_dFin, sub_zero, hdψ]

end Higher

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
