/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.LieBridge
public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.StabilityCore
import Mathlib.Tactic.Abel

/-!
# Subgroups from the elements of degree one

Let `D` be a finite group. Automorphisms of `D` act on the elements of degree one of the Gaussian
extension of its Lie ring (`autD1`), and a subgroup `M` of these elements gives the subgroup
`pull M` of the elements of `D` with symbol in `M`. The symbols of the elements of
`γ_{k+1}(pull M)` are sums of brackets of `k + 1` elements of `M` (`iota_sym_mem`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.LieActions

open Subgroup AssociatedLieRing GradedLieRing GaussianExtension LieBridge StabilityCore
open scoped commutatorElement

/-- **The index of a sum.** Let `A ≤ C` and `A' ≤ C'` be subgroups of a finite abelian group. The
index of `A ⊔ A'` in `C ⊔ C'` is at most the product of the indices of `A` in `C` and of `A'` in
`C'`. -/
private theorem relIndex_sup_sup_le {V : Type*} [AddCommGroup V] [Finite V]
    {A A' C C' : AddSubgroup V}
    (hA : A ≤ C) (hA' : A' ≤ C') :
    (A ⊔ A').relIndex (C ⊔ C') ≤ A.relIndex C * A'.relIndex C' := by
  have h1 : A ⊔ A' ≤ A ⊔ C' := sup_le_sup_left hA' A
  have h2 : A ⊔ C' ≤ C ⊔ C' := sup_le_sup_right hA C'
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ h1 h2, mul_comm]
  refine Nat.mul_le_mul ?_ ?_
  · have h3 : C ⊔ C' = C ⊔ (A ⊔ C') := by rw [← sup_assoc, sup_eq_left.mpr hA]
    rw [h3, AddSubgroup.relIndex_sup_right]
    exact AddSubgroup.relIndex_le_of_le_left le_sup_left AddSubgroup.index_ne_zero_of_finite
  · have h3 : A ⊔ C' = C' ⊔ (A ⊔ A') := by
      rw [sup_comm A A', ← sup_assoc, sup_eq_left.mpr hA', sup_comm]
    rw [h3, AddSubgroup.relIndex_sup_right]
    exact AddSubgroup.relIndex_le_of_le_left le_sup_right AddSubgroup.index_ne_zero_of_finite

variable {D : Type*} [Group D] [Finite D]

private theorem grAut_mul (α β : MulAut D) (a : GrLie D) : grAut (α * β) a = grAut α
    (grAut β a) := by
  induction a using induction_sym with
  | h0 => simp only [map_zero]
  | ha a b ha hb => rw [map_add, ha, hb, map_add, map_add]
  | hs i x hx =>
    rw [grAut_sym, grAut_sym, grAut_sym]
    rfl

private theorem grAut_one (a : GrLie D) : grAut (1 : MulAut D) a = a := by
  induction a using induction_sym with
  | h0 => simp only [map_zero]
  | ha a b ha hb => rw [map_add, ha, hb]
  | hs i x hx =>
    rw [grAut_sym]
    rfl

/-- For a finite group `D`, the product of two automorphisms of `D` acts on the Gaussian extension
as the composite of their actions. -/
theorem ext'_grAut_mul (α β : MulAut D) (u : Cx (GrLie D)) :
    ext' (grAut (α * β)) u = ext' (grAut α) (ext' (grAut β) u) :=
  ext (by simp only [re_ext', grAut_mul]) (by simp only [im_ext', grAut_mul])

/-- For a finite group `D`, the identity automorphism of `D` acts on the Gaussian extension as the
identity. -/
theorem ext'_grAut_one (u : Cx (GrLie D)) : ext' (grAut (1 : MulAut D)) u = u :=
  ext (by simp only [re_ext', grAut_one]) (by simp only [im_ext', grAut_one])

omit [Finite D] in
/-- The extension to the Gaussian extension of an additive map that preserves brackets preserves
iterated brackets. -/
theorem ext'_br (s : GrLie D →+ GrLie D) (hs : ∀ a b, s ⁅a, b⁆ = ⁅s a, s b⁆)
    (u : Cx (GrLie D)) (l : List (Cx (GrLie D))) :
    ext' s (br u l) = br (ext' s u) (l.map (ext' s)) := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [List.map_cons, br, br, ext'_lie s hs, ih]

variable (D) in
/-- The elements of degree one of the Gaussian extension, as a type. -/
abbrev CxD1 := ↥(cxDeg1 : AddSubgroup (Cx (GrLie D)))

/-- For a finite group `D`, the action of an automorphism of `D` on the elements of degree one of
the Gaussian extension. -/
noncomputable def autD1 (α : MulAut D) : CxD1 D →+ CxD1 D :=
  ((ext' (grAut α)).comp (cxDeg1 : AddSubgroup (Cx (GrLie D))).subtype).codRestrict cxDeg1
    fun u => ext'_mem_cxDeg1 α u.2

/-- For a finite group `D`, the product of two automorphisms of `D` acts in degree one as the
composite of their actions. -/
theorem autD1_mul (α β : MulAut D) (u : CxD1 D) : autD1 (α * β) u = autD1 α (autD1 β u) :=
  Subtype.ext (ext'_grAut_mul α β u)

/-- For a finite group `D`, the identity automorphism of `D` acts in degree one as the identity. -/
theorem autD1_one (u : CxD1 D) : autD1 (1 : MulAut D) u = u :=
  Subtype.ext (ext'_grAut_one (u : Cx (GrLie D)))

/-- For a finite group `D`, the action of a group `B` on the elements of degree one given by a
homomorphism `ρ` from `B` to the automorphisms of `D`. -/
@[instance_reducible]
noncomputable def actD1 {B : Type*} [Group B] (ρ : B →* MulAut D) :
    DistribMulAction B (CxD1 D) where
  smul b u := autD1 (ρ b) u
  one_smul u := by
    change autD1 (ρ 1) u = u
    rw [map_one, autD1_one]
  mul_smul a b u := by
    change autD1 (ρ (a * b)) u = autD1 (ρ a) (autD1 (ρ b) u)
    rw [map_mul, autD1_mul]
  smul_zero b := map_zero (autD1 (ρ b))
  smul_add b u v := map_add (autD1 (ρ b)) u v

/-- The symbol of degree one of `x`, in the Gaussian extension. -/
private def symCx (x : D) : CxD1 D := ⟨ι (sym1 x), ⟨⟨x, rfl⟩, zero_mem _⟩⟩

omit [Finite D] in
private theorem symCx_mul (x y : D) : symCx (x * y) = symCx x + symCx y := Subtype.ext (ext
  (by
    simp only [symCx, AddSubgroup.coe_add, re_add, ι, re_mk]
    exact sym_mul (mem_wt_one x) (mem_wt_one y))
  (by simp only [symCx, AddSubgroup.coe_add, im_add, ι, im_mk, add_zero]))

omit [Finite D] in
private theorem symCx_one : symCx (1 : D) = 0 := Subtype.ext (ext (sym_eq_zero _ (one_mem _)) rfl)

omit [Finite D] in
private theorem symCx_inv (x : D) : symCx x⁻¹ = -symCx x := by
  have h1 := symCx_mul x⁻¹ x
  rw [inv_mul_cancel, symCx_one] at h1
  exact (neg_eq_of_add_eq_zero_left h1.symm).symm

private theorem autD1_symCx (α : MulAut D) (x : D) : autD1 α (symCx x) = symCx (α x) :=
    Subtype.ext (ext
  (grAut_sym1 α x) (map_zero (grAut α)))

/-- The subgroup of the elements of `D` whose symbol of degree one lies in `M`. -/
private def pull (M : AddSubgroup (CxD1 D)) : Subgroup D where
  carrier := {x | symCx x ∈ M}
  mul_mem' {x y} hx hy := by
    change symCx (x * y) ∈ M
    rw [symCx_mul]
    exact add_mem hx hy
  one_mem' := by
    change symCx 1 ∈ M
    rw [symCx_one]
    exact zero_mem _
  inv_mem' {x} hx := by
    change symCx x⁻¹ ∈ M
    rw [symCx_inv]
    exact neg_mem hx

omit [Finite D] in
private theorem mem_pull {M : AddSubgroup (CxD1 D)} {x : D} : x ∈ pull M ↔ symCx x ∈ M := Iff.rfl

omit [Finite D] in
private theorem index_pull_le (M : AddSubgroup (CxD1 D)) [Finite (CxD1 D)] :
    (pull M).index ≤ M.index := by
  have hinj : Function.Injective (Quotient.lift (s := QuotientGroup.leftRel (pull M))
      (fun x : D => ((symCx x : CxD1 D) : CxD1 D ⧸ M)) (by
        intro x y hxy
        have h1 : x⁻¹ * y ∈ pull M := QuotientGroup.leftRel_apply.mp hxy
        refine QuotientAddGroup.eq.mpr ?_
        rwa [mem_pull, symCx_mul, symCx_inv] at h1)) := by
    intro c₁ c₂ h
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c₁
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c₂
    have h1 := QuotientAddGroup.eq.mp h
    refine QuotientGroup.eq.mpr ?_
    rwa [mem_pull, symCx_mul, symCx_inv]
  calc (pull M).index = Nat.card (D ⧸ pull M) := index_eq_card _
    _ ≤ Nat.card (CxD1 D ⧸ M) := Nat.card_le_card_of_injective _ hinj
    _ = M.index := (AddSubgroup.index_eq_card M).symm

/-- The elements of a subgroup `M` of `CxD1 D`, as a subset of the Gaussian extension. -/
def vals (M : AddSubgroup (CxD1 D)) : Set (Cx (GrLie D)) := {z | ∃ u ∈ M, z = (u : Cx (GrLie D))}

omit [Finite D] in
/-- **Symbols of the lower central series of `pull M`.** An element of the term `k` of the lower
central series of `pull M` lies in `wt D (k + 1)`, and its symbol of degree `k + 1` lies in the span
of the iterated brackets of `k + 1` elements of `M`. -/
private theorem iota_sym_mem (M : AddSubgroup (CxD1 D)) (k : ℕ) :
    ∀ q ∈ (pull M).lowerCentralSeries k, ∃ hq : q ∈ wt D (k + 1),
      ι (sym (k + 1) q hq) ∈ spanBr (vals M) (vals M) k := by
  -- the elements with this property form a subgroup
  let S : ∀ k : ℕ, Subgroup D := fun k =>
    { carrier := {q | ∃ hq : q ∈ wt D (k + 1),
        ι (sym (k + 1) q hq) ∈ spanBr (vals M) (vals M) k}
      mul_mem' := by
        rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
        refine ⟨mul_mem hx hy, ?_⟩
        have h1 : ι (sym (k + 1) (x * y) (mul_mem hx hy)) =
            ι (sym (k + 1) x hx) + ι (sym (k + 1) y hy) := ext
          (by simp only [re_add, ι, re_mk]; exact sym_mul hx hy) (by simp [ι])
        rw [h1]
        exact add_mem ex ey
      one_mem' := ⟨one_mem _, by
        have h1 : ι (sym (k + 1) (1 : D) (one_mem _)) = 0 :=
          ext (by simp only [ι, re_mk]; exact sym_eq_zero _ (one_mem _)) (by simp [ι])
        rw [h1]
        exact zero_mem _⟩
      inv_mem' := by
        rintro x ⟨hx, ex⟩
        refine ⟨inv_mem hx, ?_⟩
        have e1 : sym (k + 1) x⁻¹ (inv_mem hx) = -sym (k + 1) x hx := by
          refine eq_neg_of_add_eq_zero_left ?_
          rw [← sym_mul]
          exact sym_eq_zero _ (by rw [inv_mul_cancel]; exact one_mem _)
        have h1 : ι (sym (k + 1) x⁻¹ (inv_mem hx)) = -ι (sym (k + 1) x hx) :=
          ext (by simp [ι, e1]) (by simp [ι])
        rw [h1]
        exact neg_mem ex }
  have hle : ∀ k, (pull M).lowerCentralSeries k ≤ S k := by
    intro k
    induction k with
    | zero =>
      intro q hq
      rw [lowerCentralSeries_zero] at hq
      exact ⟨mem_wt_one q, AddSubgroup.subset_closure ⟨_, ⟨symCx q, hq, rfl⟩, [], by simp, rfl,
        rfl⟩⟩
    | succ k ih =>
      rw [lowerCentralSeries_succ, commutator_le]
      intro x hx y hy
      obtain ⟨hx', ex⟩ := ih hx
      refine ⟨commutator_mem_wt (j := 1) hx' (mem_wt_one y), ?_⟩
      have h1 : ι (sym (k + 1 + 1) ⁅x, y⁆ (commutator_mem_wt (j := 1) hx' (mem_wt_one y))) =
          ⁅ι (sym (k + 1) x hx'), ι (sym1 y)⁆ := by
        rw [lie_ι]
        congr 1
        exact (lie_sym (i := k + 1) (j := 1) hx' (mem_wt_one y)).symm
      rw [h1]
      exact lie_mem_spanBr ex (AddSubgroup.subset_closure ⟨symCx y, hy, rfl⟩)
  exact fun q hq => hle k hq

/-- The subgroup of the elements of degree `k` of `GrLie D`: the symbols of degree `k`. -/
def degS (D : Type*) [Group D] (k : ℕ) : AddSubgroup (GrLie D) where
  carrier := {a | ∃ w hw, a = sym k w hw}
  zero_mem' := ⟨1, one_mem _, (sym_eq_zero _ (one_mem _)).symm⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, mul_mem hx hy, (sym_mul hx hy).symm⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x⁻¹, inv_mem hx, (eq_neg_of_add_eq_zero_left ?_).symm⟩
    rw [← sym_mul]
    exact sym_eq_zero _ (by rw [inv_mul_cancel]; exact one_mem _)

omit [Finite D] in
private theorem lie_mem_degS {i j : ℕ} {a b : GrLie D} (ha : a ∈ degS D i) (hb : b ∈ degS D j) :
    ⁅a, b⁆ ∈ degS D (i + j) := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact ⟨⁅x, y⁆, commutator_mem_wt hx hy, lie_sym _ _⟩

omit [Finite D] in
/-- The components of the iterated bracket of an element of degree one with the letters of a list
`l` of elements of degree one have degree `l.length + 1`. -/
theorem br_mem_degS {y : Cx (GrLie D)} (hy : y ∈ (cxDeg1 : AddSubgroup (Cx (GrLie D))))
    (l : List (Cx (GrLie D))) (hl : ∀ z ∈ l, z ∈ (cxDeg1 : AddSubgroup (Cx (GrLie D)))) :
    re (br y l) ∈ degS D (l.length + 1) ∧ im (br y l) ∈ degS D (l.length + 1) := by
  have h1 : ∀ a ∈ (deg1 : AddSubgroup (GrLie D)), a ∈ degS D 1 := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, mem_wt_one x, rfl⟩
  induction l with
  | nil => exact ⟨h1 _ hy.1, h1 _ hy.2⟩
  | cons z l ih =>
    obtain ⟨ih1, ih2⟩ := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have hz := hl z List.mem_cons_self
    change re ⁅br y l, z⁆ ∈ degS D (l.length + 1 + 1) ∧ im ⁅br y l, z⁆ ∈ degS D (l.length + 1 + 1)
    rw [re_lie, im_lie]
    exact ⟨sub_mem (lie_mem_degS ih1 (h1 _ hz.1)) (lie_mem_degS ih2 (h1 _ hz.2)),
      add_mem (lie_mem_degS ih1 (h1 _ hz.2)) (lie_mem_degS ih2 (h1 _ hz.1))⟩

omit [Finite D] in
private theorem J_br (y : Cx (GrLie D)) (l : List (Cx (GrLie D))) : J (br y l) = br (J y) l := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [br, br, ← J_lie, ih]

omit [Finite D] in
private theorem J_mem_spanBr {T : Set (Cx (GrLie D))} (hT : ∀ z ∈ T, J z ∈ T) {k : ℕ}
    {u : Cx (GrLie D)}
    (hu : u ∈ spanBr T T k) : J u ∈ spanBr T T k := by
  induction hu using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨y, hy, l, hl, hlen, rfl⟩ := hu
    exact AddSubgroup.subset_closure ⟨J y, hT y hy, l, hl, hlen, J_br y l⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

variable (D) in
/-- The subgroup generated by the iterated brackets of `k + 1` elements of degree one. -/
abbrev spanD1 (k : ℕ) : AddSubgroup (Cx (GrLie D)) :=
  spanBr (cxDeg1 : AddSubgroup (Cx (GrLie D))) (cxDeg1 : AddSubgroup (Cx (GrLie D))) k

/-- For a finite group `D`, the action of an automorphism of `D` maps `spanD1 D k` into itself. -/
theorem ext'_mem_spanBr (α : MulAut D) {k : ℕ} {u : Cx (GrLie D)} (hu : u ∈ spanD1 D k) :
    ext' (grAut α) u ∈ spanD1 D k := by
  induction hu using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨y, hy, l, hl, hlen, rfl⟩ := hu
    refine AddSubgroup.subset_closure ⟨_, ext'_mem_cxDeg1 α hy, l.map (ext' (grAut α)),
      fun z hz => ?_, by rw [List.length_map]; exact hlen, ext'_br _ (grAut_lie α) _ _⟩
    obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
    exact ext'_mem_cxDeg1 α (hl z' hz')
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

/-- Multiplication by `i` on the elements of degree one. -/
def Jv : CxD1 D →+ CxD1 D :=
  (J.comp (cxDeg1 : AddSubgroup (Cx (GrLie D))).subtype).codRestrict cxDeg1
    fun u => J_mem_cxDeg1 u.2

private theorem autD1_Jv (α : MulAut D) (u : CxD1 D) : autD1 α (Jv u) = Jv (autD1 α u) :=
  Subtype.ext (ext'_J _ _)

/-- **The stable core.** Let `σ` be an automorphism of a finite group `D` with `σ⁴ = 1`, let a group
`B` act on `D` by `ρ`, and let `τ` be an automorphism of `B` with `τ² = 1` and
`σ (ρ b x) = ρ (τ b) (σ x)`. A subgroup `M₀` of `CxD1 D` that is stable under a `τ`-stable subgroup
`B'` of `B` contains a subgroup stable under `B'`, `σ` and `Jv` of index at most `M₀.index ^ 8` in
`CxD1 D`. The indices are natural numbers, zero if infinite. -/
theorem exists_core (σ : MulAut D) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x)
    {B : Type*} [Group B] (ρ : B →* MulAut D) (τ : MulAut B) (hτ : ∀ b, τ (τ b) = b)
    (hρσ : ∀ (b : B) (x : D), σ (ρ b x) = ρ (τ b) (σ x)) {B' : Subgroup B}
    (hB' : ∀ b ∈ B', τ b ∈ B') {M₀ : AddSubgroup (CxD1 D)}
    (hM₀ : ∀ b ∈ B', ∀ x ∈ M₀, autD1 (ρ b) x ∈ M₀) :
    ∃ M ≤ M₀, M.index ≤ M₀.index ^ 8 ∧ (∀ x ∈ M, autD1 σ x ∈ M) ∧ (∀ x ∈ M, Jv x ∈ M) ∧
      ∀ b ∈ B', ∀ x ∈ M, autD1 (ρ b) x ∈ M := by
  let _ := actD1 (D := D) ρ
  have hσ₁4 : ∀ x : CxD1 D, autD1 σ (autD1 σ (autD1 σ (autD1 σ x))) = x := fun x => by
    have h1 : σ * σ * σ * σ = 1 := MulEquiv.ext fun y => hσ4 y
    rw [← autD1_mul, ← autD1_mul, ← autD1_mul, h1, autD1_one]
  have hcomm : ∀ (b : B) (x : CxD1 D), autD1 σ (b • x) = τ b • autD1 σ x := fun b x => by
    have h1 : σ * ρ b = ρ (τ b) * σ := MulEquiv.ext fun x => hρσ b x
    change autD1 σ (autD1 (ρ b) x) = autD1 (ρ (τ b)) (autD1 σ x)
    rw [← autD1_mul, ← autD1_mul, h1]
  obtain ⟨M₁, hM₁₀, hM₁i, hM₁σ, hM₁B⟩ := exists_stable_core τ hτ (autD1 σ) hcomm hσ₁4 hB'
    (M₀ := M₀) hM₀
  have hJJ : ∀ u : CxD1 D, Jv (Jv u) = -u := fun u => Subtype.ext (J_J (u : Cx (GrLie D)))
  have hJsurj : Function.Surjective (Jv : CxD1 D →+ CxD1 D) := fun y => ⟨-Jv y, by
    rw [map_neg, hJJ, neg_neg]⟩
  refine ⟨M₁ ⊓ M₁.comap Jv, inf_le_left.trans hM₁₀, ?_, fun x hx => ⟨hM₁σ x hx.1, ?_⟩,
    fun x hx => ⟨hx.2, ?_⟩, fun b hb x hx => ⟨hM₁B b hb x hx.1, ?_⟩⟩
  · refine AddSubgroup.index_inf_le.trans ?_
    rw [AddSubgroup.index_comap_of_surjective _ hJsurj]
    calc M₁.index * M₁.index ≤ M₀.index ^ 4 * M₀.index ^ 4 := Nat.mul_le_mul hM₁i hM₁i
      _ = M₀.index ^ 8 := by ring
  · change Jv (autD1 σ x) ∈ M₁
    rw [← autD1_Jv]
    exact hM₁σ _ hx.2
  · change Jv (Jv x) ∈ M₁
    rw [hJJ]
    exact neg_mem hx.1
  · change Jv (autD1 (ρ b) x) ∈ M₁
    rw [← autD1_Jv]
    exact hM₁B b hb _ hx.2

/-- **A real fixed point.** Let `D` be a finite group, `e` an element of weight zero for `σ` with
both components of degree `k`, and `T` a set stable under multiplication by `i`. If `e` lies outside
`spanBr T T j`, then so does some element of degree `k` of the Lie ring `GrLie D` that is fixed by
`σ`. -/
private theorem exists_real_fixed {σ : MulAut D} {e : Cx (GrLie D)} (he : e ∈ Wt σ 0) {k j : ℕ}
    (hdeg : re e ∈ degS D k ∧ im e ∈ degS D k) {T : Set (Cx (GrLie D))} (hT : ∀ z ∈ T, J z ∈ T)
    (heT : e ∉ spanBr T T j) : ∃ r ∈ degS D k, grAut σ r = r ∧ ι r ∉ spanBr T T j := by
  by_contra hne
  push Not at hne
  obtain ⟨h0r, h0i⟩ := mem_W_zero.mp he
  have h3 : e = ι (re e) + J (ι (im e)) := ext (by simp [ι]) (by simp [ι])
  refine heT ?_
  rw [h3]
  exact add_mem (hne _ hdeg.1 h0r) (J_mem_spanBr hT (hne _ hdeg.2 h0i))

/-- Let `D` be a finite group of odd order with a finite Gaussian extension, and let `σ²` invert
`D / [D, D]`. Subgroups of index at most `g` in `V₁ σ` and in `V₃ σ` together generate a subgroup of
index at most `g * g` in the elements of degree one. -/
theorem index_sup_le [Finite (Cx (GrLie D))] (hodd : Odd (Nat.card D)) (σ : MulAut D)
    (hσ2 : ∀ y, σ (σ y) * y ∈ wt D 2) (X₁ : AddSubgroup (V₁ σ)) (X₃ : AddSubgroup (V₃ σ)) {g : ℕ}
    (hX₁ : X₁.index ≤ g) (hX₃ : X₃.index ≤ g) :
    ((X₁.map (V₁ σ).subtype ⊔ X₃.map (V₃ σ).subtype).addSubgroupOf cxDeg1).index ≤ g * g := by
  have hgen : (cxDeg1 : AddSubgroup (Cx (GrLie D))) = V₁ σ ⊔ V₃ σ :=
    le_antisymm (fun u hu => mem_V₁_sup_V₃ hodd σ hσ2 hu) (sup_le inf_le_right inf_le_right)
  change (X₁.map (V₁ σ).subtype ⊔ X₃.map (V₃ σ).subtype).relIndex cxDeg1 ≤ g * g
  rw [hgen]
  refine (relIndex_sup_sup_le (AddSubgroup.map_subtype_le X₁)
    (AddSubgroup.map_subtype_le X₃)).trans (Nat.mul_le_mul ?_ ?_)
  · change ((X₁.map (V₁ σ).subtype).comap (V₁ σ).subtype).index ≤ g
    rw [AddSubgroup.comap_map_eq_self_of_injective (AddSubgroup.subtype_injective _)]
    exact hX₁
  · change ((X₃.map (V₃ σ).subtype).comap (V₃ σ).subtype).index ≤ g
    rw [AddSubgroup.comap_map_eq_self_of_injective (AddSubgroup.subtype_injective _)]
    exact hX₃

section Steps

variable {B : Type*} [Group B]

/-- **The setting of the two stability steps.** The group `D` has odd order, `σ⁴ = 1`, `σ²` inverts
`D` modulo its commutator subgroup, and the action `ρ` of `B` on `D` is compatible with `σ` and an
automorphism `τ` of `B` with `τ² = 1`. -/
structure Compatible (σ : MulAut D) (ρ : B →* MulAut D) (τ : MulAut B) : Prop where
  /-- The group `D` has odd order. -/
  odd : Odd (Nat.card D)
  /-- The fourth power of `σ` is trivial. -/
  four : ∀ x, σ (σ (σ (σ x))) = x
  /-- The square of `σ` inverts `D` modulo its commutator subgroup `wt D 2`. -/
  sq : ∀ y, σ (σ y) * y ∈ wt D 2
  /-- The square of `τ` is trivial. -/
  inv : ∀ b, τ (τ b) = b
  /-- The action `ρ` of `B` on `D` satisfies `σ (ρ b x) = ρ (τ b) (σ x)`. -/
  comm : ∀ (b : B) (x : D), σ (ρ b x) = ρ (τ b) (σ x)

/-- **A missed fixed point,** the conclusion of the two stability steps. A subgroup `B'` of `B` of
index at most `n₁` is stable under `τ`, a subgroup `Q` of the finite group `D` of index at most `n₂`
is stable under `σ` and `B'`, and `σ` fixes the symbol of an element of `γ_{i+1}(D)` that is not the
symbol of an element of `γ_{i+1}(Q)`. The index is a natural number, zero if it is infinite. -/
def Missed (σ : MulAut D) (ρ : B →* MulAut D) (τ : MulAut B) (i n₁ n₂ : ℕ) : Prop :=
  ∃ B' : Subgroup B, B'.index ≤ n₁ ∧ (∀ b ∈ B', τ b ∈ B') ∧ ∃ Q : Subgroup D, Q.index ≤ n₂ ∧
    (∀ x ∈ Q, σ x ∈ Q) ∧ (∀ b ∈ B', ∀ x ∈ Q, ρ b x ∈ Q) ∧ ∃ (w : D) (hw : w ∈ wt D (i + 1)),
      grAut σ (sym (i + 1) w hw) = sym (i + 1) w hw ∧
        ∀ q ∈ Q.lowerCentralSeries i, ∀ hq : q ∈ wt D (i + 1),
          sym (i + 1) q hq ≠ sym (i + 1) w hw

/-- Let `D` and `CxD1 D` be finite. Let `B'` be a `τ`-stable subgroup of `B` of index at most `n₁`,
as a natural number that is zero for infinite index. Let `M ≤ CxD1 D` have index at most `n₂` and be
stable under `B'` acting via `ρ`, under `σ` and under `Jv`. If the brackets of `i + 1` elements of
`M` fail to span a weight-zero element whose two components have degree `i + 1`, then
`Missed σ ρ τ i n₁ n₂` holds. -/
theorem missed_of_not_mem_spanBr [Finite (CxD1 D)] {σ : MulAut D} {ρ : B →* MulAut D}
    {τ : MulAut B} {i n₁ n₂ : ℕ} {B' : Subgroup B} (hB'i : B'.index ≤ n₁)
    (hB'τ : ∀ b ∈ B', τ b ∈ B') {M : AddSubgroup (CxD1 D)} (hMi : M.index ≤ n₂)
    (hMσ : ∀ x ∈ M, autD1 σ x ∈ M) (hMJ : ∀ x ∈ M, Jv x ∈ M)
    (hMB : ∀ b ∈ B', ∀ x ∈ M, autD1 (ρ b) x ∈ M) {e : Cx (GrLie D)} (he : e ∈ Wt σ 0)
    (hdeg : re e ∈ degS D (i + 1) ∧ im e ∈ degS D (i + 1))
    (heM : e ∉ spanBr (vals M) (vals M) i) : Missed σ ρ τ i n₁ n₂ := by
  obtain ⟨_, ⟨w, hw, rfl⟩, hfix, hnot⟩ := exists_real_fixed he hdeg (by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨Jv u, hMJ u hu, rfl⟩) heM
  refine ⟨B', hB'i, hB'τ, pull M, (index_pull_le M).trans hMi, fun x hx => ?_, fun b hb x hx => ?_,
    w, hw, hfix, fun q hq hq' heq => ?_⟩
  · rw [mem_pull, ← autD1_symCx]
    exact hMσ _ hx
  · rw [mem_pull, ← autD1_symCx]
    exact hMB b hb _ hx
  · obtain ⟨_, h1⟩ := iota_sym_mem M i q hq
    refine hnot ?_
    rw [← heq]
    exact h1

end Steps

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.LieActions
