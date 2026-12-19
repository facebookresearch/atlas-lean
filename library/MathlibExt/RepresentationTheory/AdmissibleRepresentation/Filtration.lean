/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from `ZInQKernel/Contrib/OneProof/DeRhamHTMult/Graded.lean`
(https://github.com/Deicyde/diophantine-z-q), compared with the source file at commit
`1cb9b236c5cae24eeef94ed844b6ddd27b38da9e`.
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.DecreasingFiltration
public import MathlibExt.RepresentationTheory.AdmissibleRepresentation.Regular

/-!
# Filtered rings of periods

Let `F` be a field, `G` a group acting on a commutative `F`-algebra `S` through a family
`act : G → (S →ₐ[F] S)` of `F`-algebra maps, `H` a subgroup of `G`, `E = S^H` the ring of
invariants and `ρ` a representation of `G` on an `F`-vector space `V`, with
`D_S(V) = (S ⊗_F V)^H` (`Representation.periods`). Let `(Fil^i S)_{i ∈ ℤ}` be a decreasing,
separated and exhaustive filtration of `S` by `F`-subspaces (`DecreasingFiltration F S`) whose
steps are stable under multiplication by `E`, such as the filtration of Fontaine's field `B_dR`.
Following J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994),
Exposé III, §3.4 p. 140 and §3.7 pp. 141–142, we define `Fil^i D_S(V) = (Fil^i S ⊗_F V)^H`
(`Representation.periodsFiltration`): the elements of `D_S(V)` lying in the image of
`Fil^i S ⊗_F V` in `S ⊗_F V`, an `E`-submodule. It is decreasing, exhaustive and separated
(`Representation.exists_mem_periodsFiltration`,
`Representation.eq_zero_of_forall_mem_periodsFiltration`), by
`DecreasingFiltration.exists_mem_range_rTensor` and
`DecreasingFiltration.eq_zero_of_forall_mem_range_rTensor`, with no finiteness assumption.

If `E` is a field, as it is for a regular ring `S` (`Representation.IsRegularPeriodRing.isField`),
these subspaces make `D_S(V)` a filtered `E`-vector space
(`Representation.periodsDecreasingFiltration`), with graded pieces
`gr^i D_S(V) = Fil^i D_S(V) / Fil^{i+1} D_S(V)` (`DecreasingFiltration.gr`); an `F`-linear map on
`Fil^i D_S(V)` vanishing on `Fil^{i+1} D_S(V)` induces a map on `gr^i D_S(V)`
(`Representation.periodsGrLift`).

## Main results

For a regular ring `S` and a finite-dimensional `V`, `D_S(V)` is finite-dimensional over `E`
(`Representation.IsRegularPeriodRing.finite_periods`), so that:

* the filtration of `D_S(V)` is finite: `Fil^i D_S(V) = D_S(V)` for `i` small enough
  (`Representation.exists_periodsFiltration_eq_periods`) and `Fil^i D_S(V) = 0` for `i` large
  enough (`Representation.exists_periodsFiltration_eq_bot`);
* `dim_E D_S(V) = Σᵢ dim_E gr^i D_S(V)` (`Representation.finrank_periods_eq_finsum_finrank_gr`),
  the sum having finite support (`Representation.finite_support_finrank_gr`), and
  `dim_F gr^i D_S(V) = [E : F] · dim_E gr^i D_S(V)` (`Representation.finrank_mul_finrank_gr`).

As in `MathlibExt.RepresentationTheory.AdmissibleRepresentation`, the actions are abstract group
actions: no topology is involved.

## Implementation notes

The field structure of `E` is `IsField.toField`, which depends on a proof that `E` is a field, so
the statements about `Representation.periodsDecreasingFiltration` introduce it with `letI`. Its
ring structure is that of the subalgebra `E`. The graded pieces get their additive group and their
module structures over `E`, with the ring structure of the subalgebra, and over `F` here: finding
them through `DecreasingFiltration.gr` for a field structure that is not an instance is slow for
large rings such as `B_dR`. The declarations that need instances on `Fil^i D_S(V)` and
`gr^i D_S(V)` for this field structure set `maxSynthPendingDepth 2`.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Representation

variable {F G S V : Type*} [Field F] [Group G] [CommRing S] [Algebra F S] [AddCommGroup V]
  [Module F V]

/-! ### `Fil^i S ⊗ V` inside `S ⊗ V` -/

section Tensor

variable (act : G → S →ₐ[F] S) (H : Subgroup G)

/-- If an `F`-subspace `W` of `S` is stable under multiplication by `S^H`, then so is the image of
`W ⊗_F V` in `S ⊗_F V`. -/
theorem smul_mem_range_rTensor {W : Submodule F S}
    (hW : ∀ c ∈ fixedSubalgebra S act H, ∀ x ∈ W, c * x ∈ W) (c : fixedSubalgebra S act H)
    {z : S ⊗[F] V} (hz : z ∈ LinearMap.range (LinearMap.rTensor V W.subtype)) :
    c • z ∈ LinearMap.range (LinearMap.rTensor V W.subtype) := by
  obtain ⟨y, rfl⟩ := hz
  induction y using TensorProduct.inductionOn with
  | tmul w v =>
    refine ⟨⟨(c : S) * w, hW c c.2 w w.2⟩ ⊗ₜ v, ?_⟩
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    exact (TensorProduct.smul_tmul' c (w : S) v).symm
  | add x y hx hy => rw [map_add, smul_add]; exact add_mem hx hy

end Tensor

/-! ### The filtration of `D_S(V)` -/

section Filtration

variable (ρ : Representation F G V) (act : G → S →ₐ[F] S) (H : Subgroup G)
  (fil : DecreasingFiltration F S)
  (hfil : ∀ i, ∀ c ∈ fixedSubalgebra S act H, ∀ x ∈ fil.Fil i, c * x ∈ fil.Fil i)

/-- **The filtration of `D_S(V)`** (J.-M. Fontaine, *Représentations p-adiques semi-stables*,
Astérisque 223 (1994), Exposé III, §3.7 p. 141, for `S = B_dR`): for a decreasing, separated and
exhaustive filtration `(Fil^i S)_{i ∈ ℤ}` of `S` by `F`-subspaces stable under multiplication by
`S^H`, and `i ∈ ℤ`, `Fil^i D_S(V) = (Fil^i S ⊗_F V)^H` is the `S^H`-submodule of `S ⊗_F V` of the
elements of `D_S(V) = (S ⊗_F V)^H` lying in the image of `Fil^i S ⊗_F V`. -/
def periodsFiltration (i : ℤ) : Submodule (fixedSubalgebra S act H) (S ⊗[F] V) where
  carrier := {x | x ∈ ρ.periods act H ∧
    x ∈ LinearMap.range (LinearMap.rTensor V (fil.Fil i).subtype)}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  smul_mem' c _ hx := ⟨Submodule.smul_mem _ c hx.1, smul_mem_range_rTensor act H (hfil i) c hx.2⟩

/-- For a filtration `(Fil^i S)` of `S` stable under multiplication by `S^H`, `x ∈ Fil^i D_S(V)`
if and only if `x ∈ D_S(V)` and `x` lies in the image of `Fil^i S ⊗_F V`. -/
theorem mem_periodsFiltration {i : ℤ} {x : S ⊗[F] V} :
    x ∈ ρ.periodsFiltration act H fil hfil i ↔
      x ∈ ρ.periods act H ∧ x ∈ LinearMap.range (LinearMap.rTensor V (fil.Fil i).subtype) :=
  Iff.rfl

/-- For a filtration `(Fil^i S)` of `S` stable under multiplication by `S^H`,
`Fil^i D_S(V) ⊆ D_S(V)`. -/
theorem periodsFiltration_le_periods (i : ℤ) :
    ρ.periodsFiltration act H fil hfil i ≤ ρ.periods act H :=
  fun _ hx => hx.1

/-- **The filtration of `D_S(V)` is decreasing**, for a decreasing filtration `(Fil^i S)` of `S`
stable under multiplication by `S^H`. -/
theorem periodsFiltration_antitone : Antitone (ρ.periodsFiltration act H fil hfil) := by
  intro i j hij x hx
  obtain ⟨y, hy⟩ := hx.2
  refine ⟨hx.1, LinearMap.rTensor V (Submodule.inclusion (fil.antitone hij)) y, ?_⟩
  rw [← hy, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, Submodule.subtype_comp_inclusion]

/-- **The filtration of `D_S(V)` is exhaustive**: for an exhaustive filtration `(Fil^i S)` of `S`
stable under multiplication by `S^H`, every `x ∈ D_S(V)` lies in `Fil^i D_S(V)` for some `i`,
whatever the dimension of `V` (`DecreasingFiltration.exists_mem_range_rTensor`). -/
theorem exists_mem_periodsFiltration {x : S ⊗[F] V} (hx : x ∈ ρ.periods act H) :
    ∃ i, x ∈ ρ.periodsFiltration act H fil hfil i :=
  (fil.exists_mem_range_rTensor x).imp fun _ hi => ⟨hx, hi⟩

/-- **The filtration of `D_S(V)` is separated**: for a separated filtration `(Fil^i S)` of `S`
stable under multiplication by `S^H`, an element of `Fil^i D_S(V)` for every `i` is `0`, whatever
the dimension of `V` (`DecreasingFiltration.eq_zero_of_forall_mem_range_rTensor`). -/
theorem eq_zero_of_forall_mem_periodsFiltration {x : S ⊗[F] V}
    (hx : ∀ i, x ∈ ρ.periodsFiltration act H fil hfil i) : x = 0 :=
  fil.eq_zero_of_forall_mem_range_rTensor fun i => (hx i).2

end Filtration

/-! ### The filtered vector space `D_S(V)` when `S^H` is a field -/

section Field

variable (ρ : Representation F G V) (act : G → S →ₐ[F] S) (H : Subgroup G)
  (hE : IsField (fixedSubalgebra S act H)) (fil : DecreasingFiltration F S)
  (hfil : ∀ i, ∀ c ∈ fixedSubalgebra S act H, ∀ x ∈ fil.Fil i, c * x ∈ fil.Fil i)

/-- **`D_S(V)` as a filtered vector space** (Fontaine, *Représentations p-adiques semi-stables*,
Exposé III, §3.4 p. 140 and §3.7 p. 141, for `S = B_dR`): if `S^H` is a field, as it is for a
regular ring (`Representation.IsRegularPeriodRing.isField`), and `(Fil^i S)` is a decreasing,
separated and exhaustive filtration of `S` by `F`-subspaces stable under multiplication by `S^H`,
the subspaces `Fil^i D_S(V) = (Fil^i S ⊗_F V)^H` (`Representation.periodsFiltration`) form a
decreasing, separated and exhaustive filtration of the `S^H`-vector space `D_S(V)`, whatever the
dimension of `V`. Its graded pieces are `DecreasingFiltration.gr`. -/
def periodsDecreasingFiltration :
    letI := hE.toField
    DecreasingFiltration (fixedSubalgebra S act H) (ρ.periods act H) :=
  letI := hE.toField
  { Fil i := (ρ.periodsFiltration act H fil hfil i).comap (ρ.periods act H).subtype
    antitone _ _ hij := Submodule.comap_mono (ρ.periodsFiltration_antitone act H fil hfil hij)
    iInf_eq_bot := eq_bot_iff.2 fun x hx => (Submodule.mem_bot _).2 <| Subtype.ext <|
      ρ.eq_zero_of_forall_mem_periodsFiltration act H fil hfil fun i =>
        (Submodule.mem_iInf _).1 hx i
    iSup_eq_top := eq_top_iff.2 fun x _ => by
      obtain ⟨i, hi⟩ := ρ.exists_mem_periodsFiltration act H fil hfil x.2
      exact Submodule.mem_iSup_of_mem i hi }

/-- If `S^H` is a field and `(Fil^i S)` is a filtration of `S` stable under multiplication by
`S^H`, the step `i` of `Representation.periodsDecreasingFiltration` is the preimage of
`Fil^i D_S(V)` in `D_S(V)`. -/
@[simp]
theorem periodsDecreasingFiltration_fil (i : ℤ) :
    letI := hE.toField
    (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i =
      (ρ.periodsFiltration act H fil hfil i).comap (ρ.periods act H).subtype :=
  rfl

/-- If `S^H` is a field and `(Fil^i S)` is a filtration of `S` stable under multiplication by
`S^H`, `x ∈ D_S(V)` lies in the step `i` of `Representation.periodsDecreasingFiltration` if and
only if `x ∈ Fil^i D_S(V)`. -/
theorem mem_periodsDecreasingFiltration {i : ℤ} {x : ρ.periods act H} :
    letI := hE.toField
    x ∈ (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i ↔
      (x : S ⊗[F] V) ∈ ρ.periodsFiltration act H fil hfil i :=
  Iff.rfl

set_option maxSynthPendingDepth 2 in
/-- If `S^H` is a field, the steps `Fil^i D_S(V)` of `Representation.periodsDecreasingFiltration`
are additive groups. -/
instance (priority := high) instAddCommGroupFil (i : ℤ) :
    AddCommGroup (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i) :=
  letI := hE.toField
  inferInstance

set_option maxSynthPendingDepth 2 in
/-- If `S^H` is a field, the steps `Fil^i D_S(V)` of `Representation.periodsDecreasingFiltration`
are `F`-vector spaces. -/
instance (priority := high) instModuleFieldFil (i : ℤ) :
    Module F (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i) :=
  letI := hE.toField
  inferInstance

set_option maxSynthPendingDepth 2 in
/-- If `S^H` is a field, `gr^i D_S(V)` (`DecreasingFiltration.gr` of
`Representation.periodsDecreasingFiltration`) is an additive group. -/
instance (priority := high) instAddCommGroupGr (i : ℤ) :
    AddCommGroup (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).gr i) :=
  letI := hE.toField
  inferInstance

set_option maxSynthPendingDepth 2 in
/-- If `S^H` is a field, `gr^i D_S(V)` is a module over `S^H`, with the ring structure of the
subalgebra `S^H`. -/
instance (priority := high) instModuleGr (i : ℤ) :
    Module (fixedSubalgebra S act H)
      (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).gr i) :=
  letI := hE.toField
  Submodule.Quotient.module _

set_option maxSynthPendingDepth 2 in
/-- If `S^H` is a field, `gr^i D_S(V)` is an `F`-vector space. -/
instance (priority := high) instModuleFieldGr (i : ℤ) :
    Module F (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).gr i) :=
  letI := hE.toField
  inferInstance

set_option maxSynthPendingDepth 2 in
/-- The class in `gr^i D_S(V)` of `x ∈ Fil^i D_S(V)`, if `S^H` is a field. -/
abbrev periodsGrMk {i : ℤ}
    (x : letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i) :
    letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).gr i :=
  letI := hE.toField
  Submodule.Quotient.mk x

set_option maxSynthPendingDepth 2 in
/-- **The map `gr^i D_S(V) → W` induced by an `F`-linear map `f : Fil^i D_S(V) → W` vanishing on
`Fil^{i+1} D_S(V)`**, if `S^H` is a field and `(Fil^i S)` is a filtration of `S` stable under
multiplication by `S^H`. -/
def periodsGrLift {W : Type*} [AddCommGroup W] [Module F W] {i : ℤ}
    (f : (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i) →ₗ[F] W)
    (hf : ∀ x : (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i),
      (x : ρ.periods act H) ∈
        (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil (i + 1)) →
          f x = 0) :
    (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).gr i) →ₗ[F] W :=
  letI := hE.toField
  ((((ρ.periodsDecreasingFiltration act H hE fil hfil).Fil (i + 1)).comap
      ((ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i).subtype).restrictScalars F).liftQ
      f (fun x hx => LinearMap.mem_ker.2 (hf x hx)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv F _).symm.toLinearMap

set_option maxSynthPendingDepth 2 in
variable {ρ act H hE fil hfil} in
/-- The map induced by `f` on `gr^i D_S(V)` sends the class of `x` to `f x`, if `S^H` is a field
and `(Fil^i S)` is a filtration of `S` stable under multiplication by `S^H`. -/
@[simp]
theorem periodsGrLift_mk {W : Type*} [AddCommGroup W] [Module F W] {i : ℤ}
    (f : (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i) →ₗ[F] W)
    (hf : ∀ x : (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i),
      (x : ρ.periods act H) ∈
        (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil (i + 1)) →
          f x = 0)
    (x : letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i) :
    ρ.periodsGrLift act H hE fil hfil f hf (ρ.periodsGrMk act H hE fil hfil x) = f x :=
  rfl

set_option maxSynthPendingDepth 2 in
variable {ρ act H hE fil hfil} in
/-- The map induced by `f` on `gr^i D_S(V)` is injective if the kernel of `f` is
`Fil^{i+1} D_S(V)`, if `S^H` is a field and `(Fil^i S)` is a filtration of `S` stable under
multiplication by `S^H`. -/
theorem periodsGrLift_injective {W : Type*} [AddCommGroup W] [Module F W] {i : ℤ}
    (f : (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i) →ₗ[F] W)
    (hf : ∀ x : (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i),
      (x : ρ.periods act H) ∈
        (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil (i + 1)) →
          f x = 0)
    (hf' : ∀ x : (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil i),
      f x = 0 → (x : ρ.periods act H) ∈
        (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).Fil (i + 1))) :
    Function.Injective (ρ.periodsGrLift act H hE fil hfil f hf) := by
  let := hE.toField
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact (Submodule.Quotient.mk_eq_zero _).2 (hf' x hq)

set_option maxSynthPendingDepth 2 in
/-- **`dim_F gr^i D_S(V) = [S^H : F] · dim_{S^H} gr^i D_S(V)`**, if `S^H` is a field and
`(Fil^i S)` is a filtration of `S` stable under multiplication by `S^H`; no finiteness is
assumed, `Module.finrank` being `0` for infinite dimension. -/
theorem finrank_mul_finrank_gr (i : ℤ) :
    Module.finrank F (fixedSubalgebra S act H) *
        Module.finrank (fixedSubalgebra S act H)
          (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).gr i) =
      Module.finrank F
        (letI := hE.toField; (ρ.periodsDecreasingFiltration act H hE fil hfil).gr i) := by
  let := hE.toField
  exact Module.finrank_mul_finrank F (fixedSubalgebra S act H) _

end Field

/-! ### Finiteness of the filtration over a regular ring -/

section Regular

variable [IsDomain S] {act : G →* (S →ₐ[F] S)} {H : Subgroup G} (hS : IsRegularPeriodRing act H)
  (ρ : Representation F G V) (fil : DecreasingFiltration F S)
  (hfil : ∀ i, ∀ c ∈ fixedSubalgebra S act H, ∀ x ∈ fil.Fil i, c * x ∈ fil.Fil i)

include hS in
/-- **`Fil^i D_S(V) = D_S(V)` for `i` small enough** (Fontaine, *Représentations p-adiques
semi-stables*, Exposé III, §3.7 p. 141, for `S = B_dR`): for a regular ring `S`, a
finite-dimensional `V` and a decreasing, separated and exhaustive filtration `(Fil^i S)` of `S`
stable under multiplication by `S^H`, since `D_S(V)` is finite-dimensional over the field `S^H`
(`DecreasingFiltration.exists_fil_eq_top`). -/
theorem exists_periodsFiltration_eq_periods [FiniteDimensional F V] :
    ∃ a, ∀ i ≤ a, ρ.periodsFiltration act H fil hfil i = ρ.periods act H := by
  let := hS.isField.toField
  have := hS.finite_periods ρ
  obtain ⟨a, ha⟩ := (ρ.periodsDecreasingFiltration act H hS.isField fil hfil).exists_fil_eq_top
  refine ⟨a, fun i hi => le_antisymm (ρ.periodsFiltration_le_periods act H fil hfil i)
    fun x hx => ?_⟩
  have h : (⟨x, hx⟩ : ρ.periods act H) ∈
      (ρ.periodsDecreasingFiltration act H hS.isField fil hfil).Fil i := by
    rw [(ρ.periodsDecreasingFiltration act H hS.isField fil hfil).fil_eq_top_of_le ha hi]
    exact Submodule.mem_top
  exact h

include hS in
/-- **`Fil^i D_S(V) = 0` for `i` large enough**: for a regular ring `S`, a finite-dimensional `V`
and a decreasing, separated and exhaustive filtration `(Fil^i S)` of `S` stable under
multiplication by `S^H`, since `D_S(V)` is finite-dimensional over the field `S^H`
(`DecreasingFiltration.exists_fil_eq_bot`). -/
theorem exists_periodsFiltration_eq_bot [FiniteDimensional F V] :
    ∃ b, ∀ i, b ≤ i → ρ.periodsFiltration act H fil hfil i = ⊥ := by
  let := hS.isField.toField
  have := hS.finite_periods ρ
  obtain ⟨b, hb⟩ := (ρ.periodsDecreasingFiltration act H hS.isField fil hfil).exists_fil_eq_bot
  refine ⟨b, fun i hi => eq_bot_iff.2 fun x hx => ?_⟩
  have h : (⟨x, ρ.periodsFiltration_le_periods act H fil hfil i hx⟩ : ρ.periods act H) ∈
      (ρ.periodsDecreasingFiltration act H hS.isField fil hfil).Fil i := hx
  rw [(ρ.periodsDecreasingFiltration act H hS.isField fil hfil).fil_eq_bot_of_le hb hi,
    Submodule.mem_bot] at h
  exact (Submodule.mem_bot _).2 (congrArg Subtype.val h)

/-- **The graded pieces `gr^i D_S(V)` vanish for all but finitely many `i`**: for a regular ring
`S`, a finite-dimensional `V` and a decreasing, separated and exhaustive filtration `(Fil^i S)` of
`S` stable under multiplication by `S^H`, `dim_{S^H} gr^i D_S(V) = 0` for all but finitely many
`i` (`DecreasingFiltration.finite_support_finrank_gr`). -/
theorem finite_support_finrank_gr [FiniteDimensional F V] :
    (Function.support fun i => Module.finrank (fixedSubalgebra S act H)
      (letI := hS.isField.toField;
        (ρ.periodsDecreasingFiltration act H hS.isField fil hfil).gr i)).Finite := by
  let := hS.isField.toField
  have := hS.finite_periods ρ
  exact (ρ.periodsDecreasingFiltration act H hS.isField fil hfil).finite_support_finrank_gr

/-- **`dim_{S^H} D_S(V) = Σᵢ dim_{S^H} gr^i D_S(V)`**: for a regular ring `S`, a
finite-dimensional `V` and a decreasing, separated and exhaustive filtration `(Fil^i S)` of `S`
stable under multiplication by `S^H`, the dimension of `D_S(V)` over the field `S^H` is the sum of
the dimensions of its graded pieces (`DecreasingFiltration.finrank_eq_finsum_finrank_gr`). For
`S = B_dR`, `D_S(V)` is the filtered vector space `D_dR(V)` of Fontaine, *Représentations
p-adiques semi-stables*, Exposé III, §3.4 p. 140 and §3.7 p. 141. -/
theorem finrank_periods_eq_finsum_finrank_gr [FiniteDimensional F V] :
    Module.finrank (fixedSubalgebra S act H) (ρ.periods act H) =
      ∑ᶠ i, Module.finrank (fixedSubalgebra S act H)
        (letI := hS.isField.toField;
          (ρ.periodsDecreasingFiltration act H hS.isField fil hfil).gr i) := by
  let := hS.isField.toField
  have := hS.finite_periods ρ
  exact (ρ.periodsDecreasingFiltration act H hS.isField fil hfil).finrank_eq_finsum_finrank_gr

end Regular

end Representation
