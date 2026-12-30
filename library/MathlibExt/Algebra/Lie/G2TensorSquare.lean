/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The statement of `g2_irrep_tensor_square_decomp` (including its docstring and the scoped
instance `lieModuleToEnvelopingModule` used to state it) is adapted from
`LeanEval.RepresentationTheory.ExceptionalLieTensorSquare` in leanprover/lean-eval at
38361be884302c7edce1908c4aef8296eb2cb27e, manifest
`manifests/problems/g2_irrep_tensor_square_decomp.toml`, rev 1, submitter Kim Morrison.
Copyright 2026 Lean FRO, LLC.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The statement was namespaced and converted to a Batteries `theorem_wanted` in ATLAS, then
moved here with its instance and proved. The mathematics of the statement is unchanged.
The proof and its supporting declarations are original to ATLAS.
-/

module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.SerreConstruction
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import MathlibExt.Algebra.Lie.UniversalEnveloping.Induction

/-!
# Tensor square of the 64-dimensional representation of 𝔤₂

The exceptional Lie algebra is the Serre presentation over ℂ with Cartan matrix
`CartanMatrix.G₂`. The tensor square carries the diagonal Lie action. The components
are counted as isomorphism classes of simple submodules over the enveloping algebra.
-/

noncomputable section
open scoped InnerProductSpace TensorProduct
open Module CartanMatrix LieModule

namespace MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory

/-- The enveloping algebra acts via the lift of the Lie action to endomorphisms. -/
public scoped instance lieModuleToEnvelopingModule
    (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    Module (UniversalEnvelopingAlgebra R L) M :=
  Module.compHom M
    (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M)).toRingHom

namespace G2

private abbrev Root := Fin 2
private abbrev Gen := Generators Root
private abbrev Free := FreeLieAlgebra ℂ Gen
private abbrev rel := Relations.toIdeal ℂ G₂
private abbrev L := LieAlgebra.g₂ ℂ
private abbrev U := UniversalEnvelopingAlgebra ℂ L
private abbrev Weight := ℤ × ℤ

private def coord (r : Root) (w : Weight) : ℤ := if r = 0 then w.1 else w.2
private def q : Free →ₗ⁅ℂ⁆ L := rel.mkQ
private def gen (a : Gen) := q (FreeLieAlgebra.of ℂ a)
private abbrev H (r : Root) := gen (.H r)
private abbrev E (r : Root) := gen (.E r)
private abbrev F (r : Root) := gen (.F r)

private theorem kill {z : Free} (hz : z ∈ Relations.toSet ℂ G₂) : q z = 0 :=
  rel.mkQ_eq_zero.mpr (LieSubmodule.subset_lieSpan hz)

private theorem he (r s : Root) : ⁅H r, E s⁆ = G₂ r s • E s := by
  have h := kill (z := Relations.HE ℂ G₂ (r, s))
    (Or.inl (Or.inl (Or.inl (Or.inr ⟨(r, s), rfl⟩))))
  simpa only [gen, H, E, F, Relations.HE, Function.uncurry_apply_pair, Function.comp_apply, map_sub,
    LieHom.map_lie, map_zsmul, sub_eq_zero] using h

private theorem hf (r s : Root) : ⁅H r, F s⁆ = -(G₂ r s • F s) := by
  have h := kill (z := Relations.HF ℂ G₂ (r, s))
    (Or.inl (Or.inl (Or.inr ⟨(r, s), rfl⟩)))
  simpa only [gen, H, E, F, Relations.HF, Function.uncurry_apply_pair, Function.comp_apply, map_add,
    LieHom.map_lie, map_zsmul, ← eq_neg_iff_add_eq_zero] using h

private theorem ef (r s : Root) : ⁅E r, F s⁆ = if r = s then H r else 0 := by
  have h := kill (z := Relations.EF ℂ (r, s))
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(r, s), rfl⟩)))))
  by_cases hrs : r = s
  · subst s
    simpa [Relations.EF, sub_eq_zero, LieHom.map_lie, H, E, F, gen] using h
  · simpa [Relations.EF, hrs, LieHom.map_lie, E, F, gen] using h

private theorem gen_span (S : LieSubalgebra ℂ L) (h : ∀ a, gen a ∈ S) (x : L) : x ∈ S := by
  let g := FreeLieAlgebra.lift ℂ (fun a => (⟨gen a, h a⟩ : S))
  have e : S.incl.comp g = q := by
    apply FreeLieAlgebra.hom_ext
    intro a
    simp [g, gen]
  have hs : Function.Surjective q := rel.surjective_mkQ
  obtain ⟨y, rfl⟩ := hs x
  rw [← e]
  exact (g y).property

section Highest

variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [LieRingModule L M] [LieModule ℂ L M]

private def Eigen (w : Weight) (x : M) : Prop := ∀ r, ⁅H r, x⁆ = (coord r w : ℂ) • x

private structure High (w : Weight) (x : M) : Prop where
  ne : x ≠ 0
  eig : Eigen w x
  top : ∀ r, ⁅E r, x⁆ = 0

private def Stable (S : Submodule ℂ M) : Prop := ∀ (a : L) (x : M), x ∈ S → ⁅a, x⁆ ∈ S

private theorem stable_of_gen (S : Submodule ℂ M)
    (h : ∀ a x, x ∈ S → ⁅gen a, x⁆ ∈ S) : Stable S := by
  let K : LieSubalgebra ℂ L :=
    { carrier := {a | ∀ x ∈ S, ⁅a, x⁆ ∈ S}
      add_mem' := fun ha hb x hx => by rw [add_lie]; exact S.add_mem (ha x hx) (hb x hx)
      zero_mem' := fun x _ => by rw [zero_lie]; exact S.zero_mem
      smul_mem' := fun c a ha x hx => by rw [smul_lie]; exact S.smul_mem c (ha x hx)
      lie_mem' := fun ha hb x hx => by
        rw [lie_lie]; exact S.sub_mem (ha _ (hb x hx)) (hb _ (ha x hx)) }
  exact fun a => show a ∈ K from gen_span K h a

private def Adjoint (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [LieRingModule L M] : Prop := ∀ (r : Root) (x y : M), ⟪x, ⁅F r, y⁆⟫_ℂ = ⟪⁅E r, x⁆, y⟫_ℂ

-- Lowering words, including the empty word, span the cyclic module of a highest vector.
private def word (x : M) : List Root → M
  | [] => x
  | r :: rs => ⁅F r, word x rs⁆

private def cyclic (x : M) := Submodule.span ℂ (Set.range (word x))

omit [LieModule ℂ L M] in
private theorem word_mem (x : M) (rs : List Root) : word x rs ∈ cyclic x :=
  Submodule.subset_span (Set.mem_range_self rs)

omit [LieModule ℂ L M] in
private theorem cyclic_le {S : Submodule ℂ M} (h : Stable S) {x : M} (hx : x ∈ S) :
    cyclic x ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨rs, rfl⟩
  induction rs with
  | nil => exact hx
  | cons r rs ih => exact h _ _ ih

private theorem cyclic_closed {x : M} (a : L) (h : ∀ rs, ⁅a, word x rs⁆ ∈ cyclic x)
    (y : M) (hy : y ∈ cyclic x) : ⁅a, y⁆ ∈ cyclic x := by
  suffices cyclic x ≤ (cyclic x).comap (toEnd ℂ L M a) from this hy
  apply Submodule.span_le.mpr
  rintro _ ⟨rs, rfl⟩
  exact h rs

private theorem stable_cyclic {x : M} {w : Weight} (hx : High w x) : Stable (cyclic x) := by
  have f (r : Root) := cyclic_closed (x := x) (F r) (fun rs => word_mem x (r :: rs))
  have h (r : Root) : ∀ rs, ⁅H r, word x rs⁆ ∈ cyclic x := by
    intro rs
    induction rs with
    | nil => rw [word, hx.eig]; exact (cyclic x).smul_mem _ (word_mem x [])
    | cons s rs ih =>
      rw [word, leibniz_lie, hf, neg_lie, ← Int.cast_smul_eq_zsmul ℂ, smul_lie]
      exact (cyclic x).add_mem ((cyclic x).neg_mem ((cyclic x).smul_mem _
        (word_mem x (s :: rs)))) (f s _ ih)
  apply stable_of_gen
  intro a
  cases a with
  | H r => exact cyclic_closed _ (h r)
  | F r => exact f r
  | E r =>
    apply cyclic_closed
    intro rs
    induction rs with
    | nil => rw [word, hx.top]; exact (cyclic x).zero_mem
    | cons s rs ih =>
      rw [word, leibniz_lie, ef]
      refine (cyclic x).add_mem ?_ (f s _ ih)
      split
      · exact h r rs
      · rw [zero_lie]; exact (cyclic x).zero_mem

-- Every singular vector pairs to zero with all nonempty lowering words.
private theorem proportional (adj : Adjoint M) {x y : M}
    (hx : ∀ r, ⁅E r, x⁆ = 0) (hy : ∀ r, ⁅E r, y⁆ = 0) (h : y ∈ cyclic x) :
    ∃ c : ℂ, y = c • x := by
  have aux (v : M) (hv : v ∈ cyclic x) :
      ∃ c : ℂ, ∀ z : M, (∀ r, ⁅E r, z⁆ = 0) → ⟪z, v⟫_ℂ = c * ⟪z, x⟫_ℂ := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨rs, rfl⟩ := hv
      cases rs with
      | nil => exact ⟨1, by simp [word]⟩
      | cons r rs => exact ⟨0, fun z hz => by simp [word, adj r z, hz]⟩
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨c, hc⟩ := hu
      obtain ⟨d, hd⟩ := hv
      exact ⟨c + d, fun z hz => by rw [inner_add_right, hc z hz, hd z hz, add_mul]⟩
    | smul a v _ hv =>
      obtain ⟨c, hc⟩ := hv
      exact ⟨a * c, fun z hz => by rw [inner_smul_right, hc z hz, mul_assoc]⟩
  obtain ⟨c, hc⟩ := aux y h
  refine ⟨c, sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℂ) |>.mp ?_)⟩
  rw [inner_sub_right, inner_smul_right, hc _ (by intro r; simp [lie_sub, lie_smul, hx, hy]),
    sub_self]

private theorem High.dominant [FiniteDimensional ℂ M] {w : Weight} {x : M}
    (hx : High w x) (r : Root) : 0 ≤ coord r w := by
  by_cases hr : H r = 0
  · have h := hx.eig r
    rw [hr, zero_lie, eq_comm, smul_eq_zero_iff_left hx.ne, Int.cast_eq_zero] at h
    exact h.ge
  have t : IsSl2Triple (H r) (E r) (F r) :=
    ⟨hr, by simp [ef], by
      rw [he, G₂_diag, ← Int.cast_smul_eq_zsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ]; norm_num, by
      rw [hf, G₂_diag, neg_inj, ← Int.cast_smul_eq_zsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ]; norm_num⟩
  have v : t.HasPrimitiveVectorWith x (coord r w : ℂ) := ⟨hx.ne, hx.eig r, hx.top r⟩
  obtain ⟨n, hn⟩ := v.exists_nat
  have : coord r w = (n : ℤ) := by exact_mod_cast hn
  omega

variable {ι : Type} {b : Basis ι ℂ M} {wt : ι → Weight}

private theorem repr_h (diag : ∀ j, Eigen (wt j) (b j)) (i : ι) (r : Root) (x : M) :
    b.repr ⁅H r, x⁆ i = (coord r (wt i) : ℂ) * b.repr x i := by
  classical
  have h : (b.coord i).comp (toEnd ℂ L M (H r)) = (coord r (wt i) : ℂ) • b.coord i := by
    apply b.ext
    intro j
    by_cases hij : j = i
    · subst j; simp [diag i r]
    · simp [diag j r, Basis.coord_apply, hij]
  exact LinearMap.congr_fun h x

private theorem eq_weight {v w : Weight} (h : ∀ r, coord r v = coord r w) : v = w :=
  Prod.ext (h 0) (h 1)

omit [LieRingModule L M] [LieModule ℂ L M] in
private theorem coord_ne {x : M} (b : Basis ι ℂ M) (hx : x ≠ 0) : ∃ i, b.repr x i ≠ 0 := by
  by_contra! h
  exact hx (b.ext_elem fun i => by simp [h])

private theorem exists_weight (diag : ∀ j, Eigen (wt j) (b j)) {w : Weight} {x : M}
    (hx : x ≠ 0) (hw : Eigen w x) : w ∈ Set.range wt := by
  obtain ⟨i, hi⟩ := coord_ne b hx
  refine ⟨i, eq_weight fun r => ?_⟩
  have h := repr_h diag i r x
  rw [hw r, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  exact Int.cast_injective (α := ℂ) (mul_right_cancel₀ hi h.symm)

-- A nonzero vector of minimal support in a stable subspace is a joint eigenvector.
private theorem exists_eigen (diag : ∀ j, Eigen (wt j) (b j)) {S : Submodule ℂ M}
    (hs : Stable S) (hn : S ≠ ⊥) : ∃ w, ∃ x ∈ S, x ≠ 0 ∧ Eigen w x := by
  classical
  obtain ⟨x, ⟨hx, hx0⟩, hmin⟩ := (measure fun x => (b.repr x).support.card).wf.has_min
    {x | x ∈ S ∧ x ≠ 0} (S.ne_bot_iff.mp hn)
  obtain ⟨i, hi⟩ := coord_ne b hx0
  refine ⟨wt i, x, hx, hx0, fun r => sub_eq_zero.mp ?_⟩
  by_contra h
  apply hmin _ ⟨S.sub_mem (hs _ _ hx) (S.smul_mem _ hx), h⟩
  apply Finset.card_lt_card
  constructor
  · intro j hj
    simp only [Finsupp.mem_support_iff, map_sub, map_smul, Finsupp.sub_apply,
      Finsupp.smul_apply, repr_h diag] at hj ⊢
    exact fun heq => hj (by simp [heq])
  · intro hsub
    have := hsub (Finsupp.mem_support_iff.mpr hi)
    simp [Finsupp.mem_support_iff, repr_h diag] at this

variable [Finite ι]

-- Both simple roots raise the integral height 3a + 5b by one.
private theorem exists_high (diag : ∀ j, Eigen (wt j) (b j)) {S : Submodule ℂ M}
    (hs : Stable S) (hn : S ≠ ⊥) : ∃ w ∈ Set.range wt, ∃ x ∈ S, High w x := by
  let T := {w | ∃ x ∈ S, x ≠ 0 ∧ Eigen w x}
  have ht : T ⊆ Set.range wt := by
    rintro w ⟨x, _, hx, hw⟩
    exact exists_weight diag hx hw
  obtain ⟨w, hw, hm⟩ := Set.exists_max_image T (fun w => 3 * w.1 + 5 * w.2)
    ((Set.finite_range wt).subset ht) (exists_eigen diag hs hn)
  refine ⟨w, ht hw, ?_⟩
  obtain ⟨x, hx, hx0, heig⟩ := hw
  refine ⟨x, hx, hx0, heig, fun s => ?_⟩
  by_contra h
  let v : Weight := (w.1 + G₂ 0 s, w.2 + G₂ 1 s)
  have hv : Eigen v ⁅E s, x⁆ := by
    intro r
    have hc : coord r v = coord r w + G₂ r s := by fin_cases r <;> rfl
    rw [leibniz_lie, he, ← Int.cast_smul_eq_zsmul ℂ, smul_lie, heig, lie_smul,
      hc, Int.cast_add, add_smul, add_comm]
  have := hm v ⟨_, hs _ _ hx, h, hv⟩
  fin_cases s <;> norm_num [v, G₂] at this <;> omega

private theorem cyclic_simple (diag : ∀ j, Eigen (wt j) (b j)) (adj : Adjoint M)
    {x : M} {w : Weight} (hx : High w x) {S : Submodule ℂ M}
    (hs : Stable S) (hn : S ≠ ⊥) (hle : S ≤ cyclic x) : x ∈ S := by
  obtain ⟨_, _, y, hy, hy'⟩ := exists_high diag hs hn
  obtain ⟨c, rfl⟩ := proportional adj hx.top hy'.top (hle hy)
  exact (S.smul_mem_iff (left_ne_zero_of_smul hy'.ne)).mp hy

open UniversalEnvelopingAlgebra

private theorem scalar_action (c : ℂ) (x : M) : algebraMap ℂ U c • x = c • x := by
  change (lift ℂ (toEnd ℂ L M)) (algebraMap ℂ U c) x = _
  rw [AlgHom.commutes]; rfl

private theorem lie_action (a : L) (x : M) : UniversalEnvelopingAlgebra.ι ℂ a • x = ⁅a, x⁆ := by
  change (lift ℂ (toEnd ℂ L M)) (UniversalEnvelopingAlgebra.ι ℂ a) x = _
  rw [lift_ι_apply]; rfl

private def underlying (S : Submodule U M) : Submodule ℂ M :=
  { S.toAddSubmonoid with
    smul_mem' := fun c x hx => by rw [← scalar_action]; exact S.smul_mem _ hx }

private theorem underlying_stable (S : Submodule U M) : Stable (underlying S) := by
  intro a x hx
  rw [← lie_action]
  exact S.smul_mem _ hx

private theorem underlying_ne {S : Submodule U M} (h : S ≠ ⊥) : underlying S ≠ ⊥ :=
  (underlying S).ne_bot_iff.mpr (S.ne_bot_iff.mp h)

private theorem span_le_cyclic {w : Weight} {x : M} (hx : High w x) :
    underlying (U ∙ x) ≤ cyclic x := by
  have h (a : U) : ∀ y ∈ cyclic x, a • y ∈ cyclic x := by
    induction a using UniversalEnvelopingAlgebra.induction ℂ L with
    | algebraMap c => intro y hy; rw [scalar_action]; exact (cyclic x).smul_mem _ hy
    | ι a => intro y hy; rw [lie_action]; exact stable_cyclic hx _ _ hy
    | mul u v hu hv => intro y hy; rw [mul_smul]; exact hu _ (hv _ hy)
    | add u v hu hv => intro y hy; rw [add_smul]; exact (cyclic x).add_mem (hu _ hy) (hv _ hy)
  intro y hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (show y ∈ U ∙ x from hy)
  exact h _ _ (word_mem x [])

private theorem simple_span (diag : ∀ j, Eigen (wt j) (b j)) (adj : Adjoint M)
    {w : Weight} {x : M} (hx : High w x) : IsSimpleModule U ↥(U ∙ x) := by
  apply isSimpleModule_iff_isAtom.mpr
  refine ⟨(U ∙ x).ne_bot_iff.mpr ⟨x, Submodule.mem_span_singleton_self _, hx.ne⟩, ?_⟩
  intro S h
  by_contra hn
  have le : underlying S ≤ underlying (U ∙ x) := h.le
  exact h.not_ge ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (cyclic_simple diag adj hx (underlying_stable S) (underlying_ne hn)
      (le.trans (span_le_cyclic hx))))

private def component (x : M) := isotypicComponent U M ↥(U ∙ x)

private theorem mem_component (x : M) : x ∈ component x :=
  (U ∙ x).le_isotypicComponent (Submodule.mem_span_singleton_self _)

-- Transport a highest vector along an isomorphism of simple summands.
private theorem different_component (adj : Adjoint M) {v w : Weight} {x y : M}
    (hx : High v x) (hy : High w y) [IsSimpleModule U ↥(U ∙ x)] [IsSimpleModule U ↥(U ∙ y)]
    (h : component x = component y) : v = w := by
  have le : U ∙ x ≤ component y := h ▸ (U ∙ x).le_isotypicComponent
  obtain ⟨f⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent U M ↥(U ∙ y)) _ le
  let x' : ↥(U ∙ x) := ⟨x, Submodule.mem_span_singleton_self _⟩
  let z : M := f x'
  have hz : z ≠ 0 := fun he => hx.ne (congrArg Subtype.val
    (f.map_eq_zero_iff.mp (Subtype.ext he) : x' = 0))
  have transfer (a : U) (c : ℂ) (ha : a • x = c • x) : a • z = c • z := by
    rw [← scalar_action] at ha ⊢
    have e : a • x' = algebraMap ℂ U c • x' := Subtype.ext ha
    exact congrArg (fun t : ↥(U ∙ y) => t.val) (by rw [← f.map_smul, ← f.map_smul, e] :
      a • f x' = algebraMap ℂ U c • f x')
  have htop (r : Root) : ⁅E r, z⁆ = 0 := by
    simpa only [lie_action, zero_smul] using transfer (UniversalEnvelopingAlgebra.ι ℂ (E r)) 0
      (by rw [lie_action, hx.top, zero_smul])
  obtain ⟨c, hc⟩ := proportional adj hy.top htop (span_le_cyclic hy (f x').property)
  apply eq_weight
  intro r
  have hv := transfer (UniversalEnvelopingAlgebra.ι ℂ (H r)) (coord r v)
    (by rw [lie_action, hx.eig])
  have hw : ⁅H r, z⁆ = (coord r w : ℂ) • z := by rw [hc, lie_smul, hy.eig, smul_comm]
  rw [lie_action, hw] at hv
  exact Int.cast_injective (α := ℂ) (smul_left_injective ℂ hz hv.symm)

-- The sum of two highest vectors of the same weight is again singular. Independence
-- of isotypic components rules out the two vectors lying in different components.
private theorem same_component (diag : ∀ j, Eigen (wt j) (b j)) (adj : Adjoint M)
    {w : Weight} {x y : M} (hx : High w x) (hy : High w y) : component x = component y := by
  let T := isotypicComponents U M
  have hc {z : M} (hz : High w z) : component z ∈ T := ⟨_, simple_span diag adj hz, rfl⟩
  have hi := sSupIndep_isotypicComponents U M
  by_contra h
  have hn : y ∉ component x := fun he => hy.ne
    ((Submodule.disjoint_def.mp (hi.pairwiseDisjoint (hc hx) (hc hy) h)) y he (mem_component y))
  have hxy : High w (x + y) := by
    refine ⟨fun he => hn ?_, fun r => ?_, fun r => ?_⟩
    · rw [eq_neg_of_add_eq_zero_right he]; exact (component x).neg_mem (mem_component x)
    · rw [lie_add, hx.eig, hy.eig, smul_add]
    · rw [lie_add, hx.top, hy.top, zero_add]
  have ne : component (x + y) ≠ component x := by
    intro he
    have hm := mem_component (x + y)
    rw [he] at hm
    exact hn (by simpa using (component x).sub_mem hm (mem_component x))
  have hmem {z : M} (hz : High w z) (hne : component z ≠ component x) :
      z ∈ sSup (T \ {component x}) :=
    (le_sSup (s := T \ {component x}) (a := component z) ⟨hc hz, hne⟩) (mem_component z)
  apply hx.ne
  apply (Submodule.disjoint_def.mp (hi (hc hx))) x (mem_component x)
  simpa using (sSup (T \ {component x})).sub_mem (hmem hxy ne) (hmem hy (Ne.symm h))

private theorem count [FiniteDimensional ℂ M]
    (diag : ∀ j, Eigen (wt j) (b j)) (adj : Adjoint M)
    (ws : Fin 14 → Weight) (inj : Function.Injective ws)
    (bound : ∀ j, 0 ≤ (wt j).1 → 0 ≤ (wt j).2 → wt j ∈ Set.range ws)
    (witness : ∀ k, ∃ x : M, High (ws k) x) : (isotypicComponents U M).ncard = 14 := by
  choose x hx using witness
  let f := fun k => component (x k)
  have hs (k) := simple_span diag adj (hx k)
  have fi : Function.Injective f := by
    intro i j h
    let := hs i
    let := hs j
    exact inj (different_component adj (hx i) (hx j) h)
  suffices isotypicComponents U M = Set.range f by
    rw [this, Set.ncard_range_of_injective fi, Nat.card_fin]
  ext C
  constructor
  · rintro ⟨S, hS, rfl⟩
    have ha := isSimpleModule_iff_isAtom.mp hS
    obtain ⟨_, ⟨i, rfl⟩, y, hy, hy'⟩ := exists_high diag (underlying_stable S)
      (underlying_ne ha.ne_bot)
    obtain ⟨k, hk⟩ := bound i (hy'.dominant 0) (hy'.dominant 1)
    have he : U ∙ y = S := (ha.le_iff_eq (isSimpleModule_iff_isAtom.mp
      (simple_span diag adj hy')).ne_bot).mp ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
    refine ⟨k, ?_⟩
    change component (x k) = _
    rw [same_component diag adj (hx k) (show High (ws k) y by rw [hk]; exact hy')]
    unfold component
    rw [he]
  · rintro ⟨k, rfl⟩
    exact ⟨_, hs k, rfl⟩

end Highest

attribute [local instance 100] LieRing.ofAssociativeRing

section Presentation

variable {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

-- The off-diagonal Serre relations are the ends of the two adjoint sl₂ strings.
private theorem serre_zero {h e f y : End ℂ M} (t : IsSl2Triple h e f) (n : ℕ)
    (hy : ⁅h, y⁆ = (n : ℂ) • y) (he : ⁅e, y⁆ = 0) :
    (LieAlgebra.ad ℂ _ f ^ n) ⁅f, y⁆ = 0 := by
  by_cases hy0 : y = 0
  · simp [hy0]
  have p : t.HasPrimitiveVectorWith y (n : ℂ) := ⟨hy0, hy, he⟩
  have z := p.pow_toEnd_f_eq_zero_of_eq_nat (n := n) rfl
  rw [pow_succ, mul_apply_eq_comp] at z
  exact z

omit [FiniteDimensional ℂ M] in
private theorem map_ad (g : Free →ₗ⁅ℂ⁆ End ℂ M) (x y : Free) (n : ℕ) :
    g ((LieAlgebra.ad ℂ _ x ^ n) y) = (LieAlgebra.ad ℂ _ (g x) ^ n) (g y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LieAlgebra.ad_apply,
      LieAlgebra.ad_apply, LieHom.map_lie, ih]

private theorem realize (h e f : Root → End ℂ M)
    (hn : ∀ i, h i ≠ 0) (hh : ∀ i j, ⁅h i, h j⁆ = 0)
    (hef : ∀ i j, ⁅e i, f j⁆ = if i = j then h i else 0)
    (hhe : ∀ i j, ⁅h i, e j⁆ = G₂ i j • e j)
    (hhf : ∀ i j, ⁅h i, f j⁆ = -(G₂ i j • f j)) :
    ∃ ρ : L →ₗ⁅ℂ⁆ End ℂ M, (∀ i, ρ (H i) = h i) ∧ (∀ i, ρ (E i) = e i) ∧
      (∀ i, ρ (F i) = f i) := by
  have t (i) : IsSl2Triple (h i) (e i) (f i) := by
    refine ⟨hn i, by simp [hef], ?_, ?_⟩
    · rw [hhe, G₂_diag, ← Int.cast_smul_eq_zsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ]; norm_num
    · rw [hhf, G₂_diag, ← Int.cast_smul_eq_zsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ]; norm_num
  let k : Gen → End ℂ M
    | .H i => h i
    | .E i => e i
    | .F i => f i
  let g := FreeLieAlgebra.lift ℂ k
  have hn' {i j : Root} (hij : i ≠ j) : (((-G₂ i j).toNat : ℕ) : ℂ) = -(G₂ i j : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr (G₂_off_diag_nonpos i j hij)),
      Int.cast_neg]
  have hrel : rel ≤ g.ker := by
    apply LieSubmodule.lieSpan_le.mpr
    rintro z hz
    apply LieHom.mem_ker.mpr
    rcases hz with ((((⟨⟨i,j⟩, rfl⟩ | ⟨⟨i,j⟩, rfl⟩) | ⟨⟨i,j⟩, rfl⟩) | ⟨⟨i,j⟩, rfl⟩) |
      ⟨⟨i,j⟩, rfl⟩) | ⟨⟨i,j⟩, rfl⟩
    · simp [Relations.HH, g, k, LieHom.map_lie, hh]
    · by_cases hij : i = j <;> simp [Relations.EF, g, k, LieHom.map_lie, hef, hij]
    · simp [Relations.HE, g, k, LieHom.map_lie, hhe]
    · simp [Relations.HF, g, k, LieHom.map_lie, hhf]
    · rw [Relations.adE, Function.uncurry_apply_pair, map_ad, LieHom.map_lie]
      simp only [Function.comp_apply, g, FreeLieAlgebra.lift_of_apply, k]
      by_cases hij : i = j
      · simp [hij]
      apply serre_zero (t i).symm
      · rw [neg_lie, hhe, hn' hij, neg_smul, Int.cast_smul_eq_zsmul]
      · rw [← lie_skew (f i) (e j), hef, ite_eq_right (Ne.symm hij), neg_zero]
    · rw [Relations.adF, Function.uncurry_apply_pair, map_ad, LieHom.map_lie]
      simp only [Function.comp_apply, g, FreeLieAlgebra.lift_of_apply, k]
      by_cases hij : i = j
      · simp [hij]
      apply serre_zero (t i)
      · rw [hhf, hn' hij, neg_smul, Int.cast_smul_eq_zsmul]
      · simp [hef, hij]
  let g' : L →ₗ[ℂ] End ℂ M :=
    rel.toSubmodule.liftQ g.toLinearMap (show rel.toSubmodule ≤ g.toLinearMap.ker from hrel)
  have mapq (x : Free) : g' (q x) = g x := rfl
  have hs : Function.Surjective q := rel.surjective_mkQ
  let ρ : L →ₗ⁅ℂ⁆ End ℂ M :=
    { g' with
      map_lie' := by
        intro x y
        obtain ⟨x, rfl⟩ := hs x
        obtain ⟨y, rfl⟩ := hs y
        change g' ⁅q x, q y⁆ = ⁅g' (q x), g' (q y)⁆
        rw [← LieHom.map_lie, mapq, mapq, mapq, LieHom.map_lie] }
  have hg (a : Gen) : ρ (gen a) = k a := FreeLieAlgebra.lift_of_apply k a
  exact ⟨ρ, fun i => hg (.H i), fun i => hg (.E i), fun i => hg (.F i)⟩

end Presentation

private abbrev Idx := Fin 64

private abbrev Col (I : Type) := List (I × ℤ)

private def entry {α : Type} {n : ℕ} (i : Fin n) (xs : Vector α n) : α := xs[i]

-- Sparse matrices of the 64-dimensional module, in an orthogonal weight basis.
-- To reproduce these data, start in the third tensor power of the seven-dimensional
-- module at v₀ ⊗ (v₀ ⊗ v₁ - v₁ ⊗ v₀). The lowering chain on v₀,...,v₆ uses roots
-- 0,1,0,0,1,0 with coefficients 1,1,1,2,1,1; only v₃ has squared norm 2 instead of 1.
-- Visit basis vectors in order, try F₀ before F₁, subtract orthogonal projections
-- onto the preceding vectors, and clear denominators and common factors without
-- changing signs. Record half the resulting squared norms in `normSq`.
-- `up r i` and `down r i` are columns for Eᵣ and Fᵣ multiplied by `denom`;
-- `wt` records the two H eigenvalues. All checks use these tables directly.
private def denom : ℤ := 5971680

private def normSq (i : Idx) : ℤ :=
    entry i #v[1, 1, 1, 2, 14, 5, 1, 105, 4, 5, 28, 105, 1, 8, 32, 56, 2016, 3, 13, 4, 3003, 693,
      28, 5, 3, 105, 13, 3003, 693, 1, 10, 1, 210, 30, 630, 3, 87, 5, 5481, 105, 189, 4, 3, 28,
      87, 5481, 189, 8, 1, 56, 32, 2016, 6, 4, 14, 28, 1, 6, 14, 2, 14, 1, 1, 1]

private def wt (i : Idx) : ℤ × ℤ :=
    entry i #v[(1, 1), (-1, 2), (4, -1), (2, 0), (2, 0), (0, 1), (5, -2), (0, 1), (-2, 2),
      (3, -1), (-2, 2), (3, -1), (-4, 3), (1, 0), (1, 0), (1, 0), (1, 0), (-1, 1), (-1, 1),
      (4, -2), (-1, 1), (-1, 1), (4, -2), (-3, 2), (2, -1), (-3, 2), (2, -1), (2, -1), (2, -1),
      (-5, 3), (0, 0), (5, -3), (0, 0), (0, 0), (0, 0), (-2, 1), (-2, 1), (3, -2), (-2, 1),
      (3, -2), (-2, 1), (-4, 2), (1, -1), (-4, 2), (1, -1), (1, -1), (1, -1), (-1, 0), (4, -3),
      (-1, 0), (-1, 0), (-1, 0), (-3, 1), (2, -2), (-3, 1), (2, -2), (-5, 2), (0, -1), (0, -1),
      (-2, 0), (-2, 0), (-4, 1), (1, -2), (-1, -1)]

private def up (r : Fin 2) (i : Idx) : Col Idx :=
  if r = 0 then
    entry i #v[[], [(0, 5971680)], [], [(2, 5971680)], [(2, 41801760)],
      [(4, 2985840), (3, 14929200)], [], [(4, 35830080)], [(7, 1194336), (5, 9554688)],
      [(6, 29858400)], [(7, 5971680)], [], [(10, 1492920), (8, 4478760)],
      [(11, 1194336), (9, 9554688)], [(11, -1194336), (9, 38218752)], [(11, 5971680)],
      [(11, 17915040)], [(15, 1492920), (13, 4478760)],
      [(16, 186615), (15, -746460), (14, 8770905), (13, 9703980)], [],
      [(16, -5598450), (15, 2985840), (14, 86216130)], [(16, 2985840), (15, 26872560)], [],
      [(21, 542880), (20, 13920), (18, 3674880), (17, 9952800)], [(22, 1492920), (19, 4478760)],
      [(21, -1085760), (20, 1503360), (18, 38586240)], [(22, -1492920), (19, 19407960)],
      [(22, 5971680)], [(22, 53745120)], [(25, 1194336), (23, 2388672)],
      [(28, 542880), (27, 13920), (26, 3674880), (24, 19905600)], [],
      [(28, -1085760), (27, 1503360), (26, 38586240)],
      [(28, -542880), (27, -626400), (26, 13780800)], [(28, 11943360)],
      [(32, 1194336), (30, 2388672)],
      [(34, 1791504), (33, 3583008), (32, -597168), (30, 34635744)], [(31, 29858400)],
      [(34, -11346192), (33, 150486336), (32, 26872560)], [], [(34, 5971680)],
      [(38, 205920), (36, 1304160), (35, 7962240)], [(39, 1194336), (37, 2388672)],
      [(40, 2654080), (38, -434720), (36, 4324320)], [(39, -1194336), (37, 69271488)],
      [(39, 53745120)], [], [(45, 205920), (44, 1304160), (42, 15924480)], [],
      [(46, 2654080), (45, -434720), (44, 4324320)], [(46, -663520), (45, -45760), (44, 9884160)],
      [(46, 9952800), (45, 3981120)], [(51, 186615), (50, 2799225), (47, 8957520)],
      [(48, 23886720)], [(51, -186615), (50, 9144135), (49, 2985840)], [],
      [(54, 2985840), (52, 2985840)], [(53, 17915040)], [(55, 5971680)],
      [(58, 2985840), (57, 2985840)], [(58, -2985840), (57, 20900880)],
      [(60, 2985840), (59, 2985840)], [], [(62, 5971680)]]
  else
    entry i #v[[], [], [(0, 5971680)], [(1, 11943360)], [], [], [(3, 5971680)], [], [],
      [(5, 5971680)], [], [(7, 5971680)], [], [(8, 11943360)], [], [(10, 11943360)], [],
      [(12, 17915040)], [], [(13, 5971680)], [], [], [(15, 5971680)], [], [(17, 11943360)], [],
      [(18, 5971680)], [(20, 5971680)], [(21, 5971680)], [], [(23, 11943360)], [(24, 5971680)],
      [(25, 11943360)], [], [], [(29, 17915040)], [], [(30, 5971680)], [], [(32, 5971680)], [],
      [], [(35, 11943360)], [], [(36, 5971680)], [(38, 5971680)], [(40, 5971680)],
      [(41, 11943360)], [(42, 5971680)], [(43, 11943360)], [], [], [], [(47, 5971680)], [],
      [(49, 5971680)], [], [(52, 5971680)], [(54, 5971680)], [(56, 11943360)], [], [],
      [(59, 5971680)], [(61, 5971680)]]

private def down (r : Fin 2) (i : Idx) : Col Idx :=
  if r = 0 then
    entry i #v[[(1, 5971680)], [], [(4, 2985840), (3, 2985840)], [(5, 5971680)],
      [(7, 4777344), (5, 8360352)], [(8, 11943360)], [(9, 5971680)],
      [(10, 22393800), (8, 31351320)], [(12, 17915040)], [(14, 5971680), (13, 5971680)],
      [(12, 41801760)], [(16, 933075), (15, 11196900), (14, -3918915), (13, 15675660)], [],
      [(18, 5971680), (17, 11943360)], [(20, 918720), (18, 21589920)],
      [(21, 2171520), (20, 55680), (18, -3215520), (17, 27867840)],
      [(21, 8686080), (20, -3758400), (18, 28939680)], [(23, 5971680)],
      [(25, 4777344), (23, 9554688)], [(26, 5971680), (24, 5971680)],
      [(25, 42996096), (23, 8360352)], [(25, -7166016), (23, 75243168)],
      [(28, 2171520), (27, 55680), (26, -3215520), (24, 13933920)], [(29, 11943360)],
      [(30, 5971680)], [(29, 125405280)], [(33, 5971680), (32, 2388672), (30, 4777344)],
      [(33, -62702640), (32, 21498048), (30, 4180176)],
      [(34, 13137696), (33, -12540528), (32, -3583008), (30, 37621584)], [],
      [(36, 3981120), (35, 7962240)], [(37, 5971680)],
      [(38, 1029600), (36, -1441440), (35, 83603520)], [(38, 823680), (36, 1235520)],
      [(40, 19905600), (38, -1304160), (36, 12972960)], [(41, 5971680)],
      [(43, 13436280), (41, 28365480)], [(44, 3981120), (42, 3981120)],
      [(43, -85096440), (41, 282161880)], [(45, 1029600), (44, -1441440), (42, 41801760)],
      [(43, 17915040)], [], [(47, 5971680)], [], [(50, 26872560), (49, 6718140), (47, 14182740)],
      [(51, 10823670), (50, -7837830), (49, -42548220), (47, 141080940)],
      [(51, 933075), (50, -3918915), (49, 8957520)], [(52, 11943360)], [(53, 5971680)],
      [(54, 11943360)], [(54, 20900880), (52, 14929200)], [(54, -26872560), (52, 62702640)],
      [(56, 17915040)], [(57, 11943360)], [(56, 41801760)], [(58, 11943360)], [],
      [(60, 8957520), (59, 8957520)], [(60, -2985840), (59, 20900880)], [(61, 5971680)],
      [(61, 41801760)], [], [(63, 5971680)], []]
  else
    entry i #v[[(2, 5971680)], [(3, 5971680)], [], [(6, 11943360)], [], [(9, 5971680)], [],
      [(11, 5971680)], [(13, 5971680)], [], [(15, 5971680)], [], [(17, 5971680)],
      [(19, 11943360)], [], [(22, 11943360)], [], [(24, 11943360)], [(26, 5971680)], [],
      [(27, 5971680)], [(28, 5971680)], [], [(30, 5971680)], [(31, 17915040)], [(32, 5971680)],
      [], [], [], [(35, 5971680)], [(37, 11943360)], [], [(39, 11943360)], [], [],
      [(42, 11943360)], [(44, 5971680)], [], [(45, 5971680)], [], [(46, 5971680)],
      [(47, 5971680)], [(48, 17915040)], [(49, 5971680)], [], [], [], [(53, 11943360)], [],
      [(55, 11943360)], [], [], [(57, 5971680)], [], [(58, 5971680)], [], [(59, 5971680)], [], [],
      [(62, 11943360)], [], [(63, 5971680)], [], []]

-- For i ≠ 0, the pair (j, r) records a column Fᵣ Bⱼ with leading entry at i.
private def prev (i : Idx) : Idx × Fin 2 :=
    entry i #v[(0, 0), (0, 0), (0, 1), (1, 1), (2, 0), (3, 0), (3, 1), (4, 0), (5, 0), (5, 1),
      (7, 0), (7, 1), (8, 0), (8, 1), (9, 0), (10, 1), (11, 0), (12, 1), (13, 0), (13, 1),
      (14, 0), (15, 0), (15, 1), (17, 0), (17, 1), (18, 0), (18, 1), (20, 1), (21, 1), (23, 0),
      (23, 1), (24, 1), (25, 1), (26, 0), (28, 0), (29, 1), (30, 0), (30, 1), (32, 0), (32, 1),
      (34, 0), (35, 0), (35, 1), (36, 0), (36, 1), (38, 1), (40, 1), (41, 1), (42, 1), (43, 1),
      (44, 0), (45, 0), (47, 0), (47, 1), (49, 0), (49, 1), (52, 0), (52, 1), (54, 1), (56, 1),
      (57, 0), (59, 0), (59, 1), (61, 1)]

private def tops (i : Fin 14) : ℤ × ℤ :=
    entry i #v[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2),
      (3, 0), (3, 1), (4, 0), (5, 0)]

-- One nonzero joint highest vector per dominant weight. Entries are indexed by
-- pairs (i, j) for the basis Bᵢ ⊗ Bⱼ and have been cleared of denominators.
private def highest : Fin 14 → Col (Idx × Idx)
  | 0 =>
    [((0, 63), 627026400), ((1, 62), -627026400), ((2, 61), -627026400), ((3, 59), 313513200),
      ((4, 60), 44787600), ((5, 57), -62702640), ((5, 58), -62702640), ((6, 56), -627026400),
      ((7, 57), -20900880), ((7, 58), 8957520), ((8, 53), 117567450), ((8, 55), 39189150),
      ((9, 52), 62702640), ((9, 54), 62702640), ((10, 53), 39189150), ((10, 55), -16795350),
      ((11, 52), 20900880), ((11, 54), -8957520), ((12, 48), -627026400), ((13, 47), -58783725),
      ((13, 49), -19594575), ((14, 50), -19594575), ((15, 47), -19594575), ((15, 49), 8397675),
      ((16, 51), -311025), ((17, 42), 209008800), ((18, 44), 16632000), ((18, 45), 369600),
      ((18, 46), 5359200), ((19, 41), 117567450), ((19, 43), 39189150), ((20, 44), 554400),
      ((20, 45), -48000), ((20, 46), -696000), ((21, 45), 301600), ((21, 46), -603200),
      ((22, 41), 39189150), ((22, 43), -16795350), ((23, 37), -50162112), ((23, 39), -25081056),
      ((24, 35), -209008800), ((25, 37), -25081056), ((25, 39), 2388672), ((26, 36), -16632000),
      ((26, 38), -369600), ((26, 40), -5359200), ((27, 36), -554400), ((27, 38), 48000),
      ((27, 40), 696000), ((28, 38), -301600), ((28, 40), 603200), ((29, 31), 627026400),
      ((30, 30), 25081056), ((30, 32), 12540528), ((31, 29), 627026400), ((32, 30), 12540528),
      ((32, 32), -1194336), ((33, 33), 8360352), ((33, 34), 4180176), ((34, 33), 4180176),
      ((34, 34), -398112), ((35, 24), -209008800), ((36, 26), -16632000), ((36, 27), -554400),
      ((37, 23), -50162112), ((37, 25), -25081056), ((38, 26), -369600), ((38, 27), 48000),
      ((38, 28), -301600), ((39, 23), -25081056), ((39, 25), 2388672), ((40, 26), -5359200),
      ((40, 27), 696000), ((40, 28), 603200), ((41, 19), 117567450), ((41, 22), 39189150),
      ((42, 17), 209008800), ((43, 19), 39189150), ((43, 22), -16795350), ((44, 18), 16632000),
      ((44, 20), 554400), ((45, 18), 369600), ((45, 20), -48000), ((45, 21), 301600),
      ((46, 18), 5359200), ((46, 20), -696000), ((46, 21), -603200), ((47, 13), -58783725),
      ((47, 15), -19594575), ((48, 12), -627026400), ((49, 13), -19594575), ((49, 15), 8397675),
      ((50, 14), -19594575), ((51, 16), -311025), ((52, 9), 62702640), ((52, 11), 20900880),
      ((53, 8), 117567450), ((53, 10), 39189150), ((54, 9), 62702640), ((54, 11), -8957520),
      ((55, 8), 39189150), ((55, 10), -16795350), ((56, 6), -627026400), ((57, 5), -62702640),
      ((57, 7), -20900880), ((58, 5), -62702640), ((58, 7), 8957520), ((59, 3), 313513200),
      ((60, 4), 44787600), ((61, 2), -627026400), ((62, 1), -627026400), ((63, 0), 627026400)]
  | 1 =>
    [((0, 47), 13063050), ((0, 49), 18288270), ((0, 50), -10450440), ((1, 42), -34834800),
      ((1, 44), 1201200), ((1, 45), 800800), ((1, 46), -9289280), ((2, 41), -26126100),
      ((2, 43), -36576540), ((3, 35), 34834800), ((3, 36), -600600), ((3, 38), -400400),
      ((3, 40), 4644640), ((4, 36), 4684680), ((4, 38), -194480), ((4, 40), 1658800),
      ((5, 30), -4180176), ((5, 32), -2090088), ((5, 33), 4180176), ((5, 34), -2090088),
      ((6, 29), -104504400), ((7, 30), -4180176), ((7, 32), 398112), ((7, 34), -398112),
      ((8, 24), 8708700), ((8, 26), 4019400), ((8, 27), 609000), ((8, 28), 2850120),
      ((9, 23), 8360352), ((9, 25), 4180176), ((10, 24), 12192180), ((10, 26), -803880),
      ((10, 27), -212280), ((10, 28), 678600), ((11, 23), 8360352), ((11, 25), -796224),
      ((12, 19), -26126100), ((12, 22), -36576540), ((13, 17), -8708700), ((13, 18), -2009700),
      ((13, 20), -304500), ((13, 21), -1425060), ((14, 18), -4521825), ((14, 20), -91350),
      ((14, 21), 356265), ((15, 17), -12192180), ((15, 18), 401940), ((15, 20), 106140),
      ((15, 21), -339300), ((16, 18), -301455), ((16, 20), 39150), ((16, 21), -69745),
      ((17, 13), 8708700), ((17, 15), 12192180), ((18, 13), 2009700), ((18, 14), 4521825),
      ((18, 15), -401940), ((18, 16), 301455), ((19, 12), 26126100), ((20, 13), 304500),
      ((20, 14), 91350), ((20, 15), -106140), ((20, 16), -39150), ((21, 13), 1425060),
      ((21, 14), -356265), ((21, 15), 339300), ((21, 16), 69745), ((22, 12), 36576540),
      ((23, 9), -8360352), ((23, 11), -8360352), ((24, 8), -8708700), ((24, 10), -12192180),
      ((25, 9), -4180176), ((25, 11), 796224), ((26, 8), -4019400), ((26, 10), 803880),
      ((27, 8), -609000), ((27, 10), 212280), ((28, 8), -2850120), ((28, 10), -678600),
      ((29, 6), 104504400), ((30, 5), 4180176), ((30, 7), 4180176), ((32, 5), 2090088),
      ((32, 7), -398112), ((33, 5), -4180176), ((34, 5), 2090088), ((34, 7), 398112),
      ((35, 3), -34834800), ((36, 3), 600600), ((36, 4), -4684680), ((38, 3), 400400),
      ((38, 4), 194480), ((40, 3), -4644640), ((40, 4), -1658800), ((41, 2), 26126100),
      ((42, 1), 34834800), ((43, 2), 36576540), ((44, 1), -1201200), ((45, 1), -800800),
      ((46, 1), 9289280), ((47, 0), -13063050), ((49, 0), -18288270), ((50, 0), 10450440)]
  | 2 =>
    [((0, 17), 72800), ((0, 18), -50400), ((0, 20), 5600), ((1, 13), 27300), ((1, 14), -6825),
      ((1, 15), -27300), ((1, 16), 6825), ((2, 12), -218400), ((3, 8), -27300), ((3, 10), 27300),
      ((4, 8), 27300), ((4, 10), 3900), ((5, 5), 17472), ((5, 7), -8736), ((7, 5), -8736),
      ((7, 7), -832), ((8, 3), -27300), ((8, 4), 27300), ((10, 3), 27300), ((10, 4), 3900),
      ((12, 2), -218400), ((13, 1), 27300), ((14, 1), -6825), ((15, 1), -27300), ((16, 1), 6825),
      ((17, 0), 72800), ((18, 0), -50400), ((20, 0), 5600)]
  | 3 =>
    [((0, 1), -1), ((1, 0), 1)]
  | 4 =>
    [((0, 58), -459819360), ((1, 55), 459819360), ((2, 54), 459819360), ((3, 49), -229909680),
      ((4, 50), -100585485), ((4, 51), 2052765), ((5, 44), 66594528), ((5, 45), -6694688),
      ((5, 46), 40872832), ((6, 43), 459819360), ((7, 44), 22198176), ((7, 45), 201344),
      ((7, 46), -5838976), ((8, 37), -482810328), ((8, 39), 45981936), ((9, 36), -66594528),
      ((9, 38), 6694688), ((9, 40), -40872832), ((10, 37), -160936776), ((10, 39), -6568848),
      ((11, 36), -22198176), ((11, 38), -201344), ((11, 40), 5838976), ((12, 31), 3218735520),
      ((13, 30), 241405164), ((13, 32), -22990968), ((14, 33), -20117097), ((14, 34), 11495484),
      ((15, 30), 80468388), ((15, 32), 3284424), ((16, 33), 4789785), ((16, 34), 912340),
      ((17, 24), -1072911840), ((18, 27), 3215520), ((18, 28), -16077600), ((19, 23), -482810328),
      ((19, 25), 45981936), ((20, 26), 3215520), ((20, 27), -473280), ((20, 28), -83520),
      ((21, 26), -16077600), ((21, 27), -83520), ((21, 28), -1930240), ((22, 23), -160936776),
      ((22, 25), -6568848), ((23, 19), 482810328), ((23, 22), 160936776), ((24, 17), 1072911840),
      ((25, 19), -45981936), ((25, 22), 6568848), ((26, 20), -3215520), ((26, 21), 16077600),
      ((27, 18), -3215520), ((27, 20), 473280), ((27, 21), 83520), ((28, 18), 16077600),
      ((28, 20), 83520), ((28, 21), 1930240), ((30, 13), -241405164), ((30, 15), -80468388),
      ((31, 12), -3218735520), ((32, 13), 22990968), ((32, 15), -3284424), ((33, 14), 20117097),
      ((33, 16), -4789785), ((34, 14), -11495484), ((34, 16), -912340), ((36, 9), 66594528),
      ((36, 11), 22198176), ((37, 8), 482810328), ((37, 10), 160936776), ((38, 9), -6694688),
      ((38, 11), 201344), ((39, 8), -45981936), ((39, 10), 6568848), ((40, 9), 40872832),
      ((40, 11), -5838976), ((43, 6), -459819360), ((44, 5), -66594528), ((44, 7), -22198176),
      ((45, 5), 6694688), ((45, 7), -201344), ((46, 5), -40872832), ((46, 7), 5838976),
      ((49, 3), 229909680), ((50, 4), 100585485), ((51, 4), -2052765), ((54, 2), -459819360),
      ((55, 1), -459819360), ((58, 0), 459819360)]
  | 5 =>
    [((0, 30), -384384), ((0, 32), 48048), ((0, 33), 96096), ((0, 34), 48048), ((1, 24), 1281280),
      ((1, 26), -295680), ((1, 27), -1120), ((1, 28), -43680), ((2, 23), 768768),
      ((2, 25), -96096), ((3, 17), -1281280), ((3, 18), 147840), ((3, 20), 560), ((3, 21), 21840),
      ((4, 20), 3120), ((4, 21), -15600), ((5, 13), 288288), ((5, 14), -90090), ((5, 15), 96096),
      ((5, 16), -6006), ((6, 12), 3843840), ((7, 13), -24024), ((7, 15), 3432), ((7, 16), 2288),
      ((8, 9), 72072), ((8, 11), -96096), ((9, 8), -576576), ((9, 10), -192192), ((10, 9), 24024),
      ((10, 11), 13728), ((11, 8), 48048), ((11, 10), -6864), ((12, 6), -480480),
      ((13, 5), -36036), ((13, 7), 48048), ((14, 5), 153153), ((14, 7), 36036), ((15, 5), -12012),
      ((15, 7), -6864), ((16, 5), -9009), ((16, 7), 572), ((17, 3), 160160), ((18, 3), -18480),
      ((18, 4), -166320), ((20, 3), -24640), ((20, 4), -3360), ((21, 4), 6240), ((23, 2), -96096),
      ((24, 1), -160160), ((25, 2), 192192), ((26, 1), 36960), ((27, 1), 49280), ((30, 0), 48048),
      ((32, 0), -96096), ((33, 0), 240240)]
  | 6 =>
    [((0, 5), 14), ((0, 7), -2), ((1, 3), -35), ((1, 4), 5), ((3, 1), 35), ((4, 1), -5),
      ((5, 0), -14), ((7, 0), 2)]
  | 7 =>
    [((0, 46), 126), ((2, 40), -126), ((4, 34), 18), ((7, 28), -6), ((10, 22), 54), ((11, 21), 6),
      ((15, 15), -27), ((16, 16), -1), ((21, 11), 6), ((22, 10), 54), ((28, 7), -6),
      ((34, 4), 18), ((40, 2), -126), ((46, 0), 126)]
  | 8 =>
    [((0, 13), -8820), ((0, 14), 2205), ((0, 15), 3780), ((0, 16), -525), ((2, 8), 17640),
      ((2, 10), -7560), ((4, 5), -4032), ((4, 7), 576), ((7, 3), 1680), ((7, 4), -240),
      ((11, 1), -3360), ((16, 0), 1120)]
  | 9 =>
    [((0, 0), 1)]
  | 10 =>
    [((0, 27), -5040), ((0, 28), 560), ((2, 20), 5040), ((2, 21), -560), ((4, 14), -10395),
      ((4, 16), 715), ((7, 9), 11088), ((7, 11), -704), ((10, 6), -55440), ((11, 5), -11088),
      ((11, 7), 704), ((15, 3), 27720), ((16, 4), 440), ((21, 2), -6160), ((22, 1), -55440),
      ((28, 0), 6160)]
  | 11 =>
    [((0, 3), 7), ((0, 4), -1), ((2, 1), -14), ((4, 0), 2)]
  | 12 =>
    [((0, 11), 7), ((2, 7), -7), ((4, 4), 6), ((7, 2), -7), ((11, 0), 7)]
  | _ =>
    [((0, 2), -1), ((2, 0), 1)]

private def scaled {I : Type} (n : ℤ) (c : Col I) : Col I := c.map (fun t => (t.1, n * t.2))

private def applyCol {I : Type} (f : I → Col I) (c : Col I) : Col I :=
  c.flatMap fun t => scaled t.2 (f t.1)

private def tensorCol (f : Idx → Col Idx) (p : Idx × Idx) : Col (Idx × Idx) :=
  ((f p.1).map fun t => ((t.1, p.2), t.2)) ++ ((f p.2).map fun t => ((p.1, t.1), t.2))

-- Combine terms at a common index before checking that a sparse column vanishes.
private def accumulate {I : Type} [DecidableEq I] (t : I × ℤ) : Col I → Col I
  | [] => [t]
  | (j, z) :: c =>
    if t.1 = j then (j, t.2 + z) :: c else (j, z) :: accumulate t c

private def cancels {I : Type} [DecidableEq I] (c : Col I) : Bool :=
  (c.foldr accumulate []).all fun t => t.2 == 0

private def coeff {I : Type} [DecidableEq I] (i : I) : Col I → ℤ
  | [] => 0
  | (j, b) :: xs => (if i = j then b else 0) + coeff i xs

section Columns

variable {I M : Type} [AddCommGroup M] [Module ℂ M]

private def evalCol (b : I → M) (c : Col I) : M :=
  (c.map (fun t => (t.2 : ℂ) • b t.1)).sum

private theorem eval_cons (b : I → M) (i : I) (a : ℤ) (c : Col I) :
    evalCol b ((i, a) :: c) = (a : ℂ) • b i + evalCol b c := by simp [evalCol]

private theorem eval_append (b : I → M) (c d : Col I) :
    evalCol b (c ++ d) = evalCol b c + evalCol b d := by simp [evalCol]

private theorem eval_scaled (b : I → M) (c : Col I) (a : ℤ) :
    evalCol b (scaled a c) = (a : ℂ) • evalCol b c := by
  induction c with
  | nil => simp [evalCol, scaled]
  | cons p c ih =>
    obtain ⟨i, z⟩ := p
    rw [show scaled a ((i, z) :: c) = (i, a * z) :: scaled a c from rfl,
      eval_cons, eval_cons, ih, Int.cast_mul, mul_smul, smul_add]

private theorem eval_apply (b : I → M) (f : I → Col I) (u : End ℂ M)
    (hu : ∀ i, u (b i) = evalCol b (f i)) (c : Col I) :
    evalCol b (applyCol f c) = u (evalCol b c) := by
  induction c with
  | nil => simp [applyCol, evalCol]
  | cons p c ih =>
    obtain ⟨i, z⟩ := p
    rw [show applyCol f ((i, z) :: c) = scaled z (f i) ++ applyCol f c from rfl,
      eval_append, eval_scaled, ih, eval_cons, map_add, map_smul, hu]

private theorem eval_zero [DecidableEq I] (b : I → M) (c : Col I)
    (h : cancels c = true) : evalCol b c = 0 := by
  have ins (t : I × ℤ) (v : Col I) :
      evalCol b (accumulate t v) = (t.2 : ℂ) • b t.1 + evalCol b v := by
    obtain ⟨i, a⟩ := t
    induction v with
    | nil => simp [accumulate, evalCol]
    | cons u v ih =>
      obtain ⟨j, z⟩ := u
      by_cases he : i = j
      · subst j; simp [accumulate, eval_cons, add_smul, add_assoc]
      · simp only [accumulate, he, ite_false, eval_cons, ih]
        exact add_left_comm ..
  have fold (v : Col I) : evalCol b (v.foldr accumulate []) = evalCol b v := by
    induction v with
    | nil => rfl
    | cons t v ih => rw [List.foldr_cons, ins, ih, eval_cons]
  rw [← fold]
  simp only [cancels, List.all_eq_true, beq_iff_eq] at h
  generalize c.foldr accumulate [] = v at h ⊢
  induction v with
  | nil => rfl
  | cons t v ih =>
    rw [eval_cons, h t List.mem_cons_self, Int.cast_zero, zero_smul, zero_add]
    exact ih fun s hs => h s (List.mem_cons_of_mem _ hs)

private theorem repr_eval [DecidableEq I] (b : Basis I ℂ M) (i : I) (c : Col I) :
    b.repr (evalCol b c) i = (coeff i c : ℂ) := by
  induction c with
  | nil => simp [evalCol, coeff]
  | cons t c ih =>
    obtain ⟨j, a⟩ := t
    by_cases hij : j = i
    · subst j; simp [eval_cons, coeff, ih]
    · simp [eval_cons, coeff, ih, Ne.symm hij]

private theorem eval_eigen (b : I → M) (h : End ℂ M) (wt : I → ℤ)
    (diag : ∀ i, h (b i) = (wt i : ℂ) • b i) (a : ℤ) (c : Col I)
    (hc : ∀ t ∈ c, wt t.1 = a) : h (evalCol b c) = (a : ℂ) • evalCol b c := by
  induction c with
  | nil => simp [evalCol]
  | cons t c ih =>
    obtain ⟨i, z⟩ := t
    rw [eval_cons, map_add, map_smul, diag, hc (i, z) List.mem_cons_self,
      ih (fun t ht => hc t (List.mem_cons_of_mem _ ht)), smul_add, smul_comm (z : ℂ)]

end Columns

private abbrev V := EuclideanSpace ℂ Idx

private theorem positive_normSq : ∀ i, 0 < normSq i := by decide +kernel

private def B : Basis Idx ℂ V :=
  (EuclideanSpace.basisFun Idx ℂ).toBasis.unitsSMul fun i =>
    Units.mk0 (Real.sqrt (normSq i) : ℂ) (by
      have h : (0 : ℝ) < normSq i := by exact_mod_cast positive_normSq i
      exact_mod_cast (Real.sqrt_pos.mpr h).ne')

private theorem inner_basis (i j : Idx) : ⟪B i, B j⟫_ℂ = if i = j then (normSq i : ℂ) else 0 := by
  have hv (t) : B t = (Real.sqrt (normSq t) : ℂ) • EuclideanSpace.basisFun Idx ℂ t := by
    rw [B, Basis.unitsSMul_apply]; rfl
  rw [hv, hv, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have he := (EuclideanSpace.basisFun Idx ℂ).orthonormal
  by_cases hij : i = j
  · subst j
    have h : (0 : ℝ) < normSq i := by exact_mod_cast positive_normSq i
    rw [inner_self_eq_norm_sq_to_K, he.1 i]
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt h.le]
  · rw [he.inner_eq_zero hij, mul_zero, mul_zero, ite_eq_right hij]

private def weightOp (r : Root) : End ℂ V :=
  B.constr ℂ fun i => (coord r (wt i) : ℂ) • B i

private theorem weightOp_apply (r i) : weightOp r (B i) = (coord r (wt i) : ℂ) • B i :=
  Basis.constr_basis ..

private def op (c : Idx → Col Idx) : End ℂ V := B.constr ℂ fun i => evalCol B (c i)

private theorem op_apply (c i) : op c (B i) = evalCol B (c i) := Basis.constr_basis ..

private def normalize (c : Idx → Col Idx) := (denom : ℂ)⁻¹ • op c

private theorem weight_bracket (r : Root) (c : Idx → Col Idx) (a : ℤ)
    (hc : ∀ i, ∀ t ∈ c i, coord r (wt t.1) = coord r (wt i) + a) :
    ⁅weightOp r, normalize c⁆ = a • normalize c := by
  apply B.ext
  intro i
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, ← Int.cast_smul_eq_zsmul ℂ, LinearMap.smul_apply,
    weightOp_apply, map_smul, normalize, LinearMap.smul_apply, op_apply, map_smul,
    eval_eigen B (weightOp r) (fun j => coord r (wt j)) (weightOp_apply r) _ _ (hc i),
    Int.cast_add, add_smul, smul_add, smul_comm (denom : ℂ)⁻¹, smul_comm (denom : ℂ)⁻¹]
  abel

private theorem ef_check : ∀ r s i, cancels (applyCol (up r) (down s i) ++
    scaled (-1) (applyCol (down s) (up r i)) ++
    [(i, if r = s then -(denom * denom * coord r (wt i)) else 0)]) = true := by decide +kernel

private theorem denom_ne : (denom : ℂ) ≠ 0 := by norm_num [denom]

private theorem ef_bracket (r s : Root) :
    ⁅normalize (up r), normalize (down s)⁆ = if r = s then weightOp r else 0 := by
  apply B.ext
  intro i
  have h := eval_zero B _ (ef_check r s i)
  rw [eval_append, eval_append, eval_scaled, eval_apply B _ _ (op_apply (up r)),
    eval_apply B _ _ (op_apply (down s)), eval_cons, show evalCol B [] = 0 by rfl, add_zero,
    Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg, ← eq_neg_iff_add_eq_zero] at h
  rw [normalize, normalize, smul_lie, lie_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    op_apply, op_apply, h]
  split
  · rw [weightOp_apply, Int.cast_neg, neg_smul, neg_neg, Int.cast_mul, Int.cast_mul,
      mul_smul, mul_smul, inv_smul_smul₀ denom_ne, inv_smul_smul₀ denom_ne]
  · simp

private theorem representation :
    ∃ ρ : L →ₗ⁅ℂ⁆ End ℂ V, (∀ r, ρ (H r) = weightOp r) ∧
      (∀ r, ρ (E r) = normalize (up r)) ∧ (∀ r, ρ (F r) = normalize (down r)) := by
  have hu : ∀ r s i, ∀ t ∈ up s i, coord r (wt t.1) = coord r (wt i) + G₂ r s := by
    decide +kernel
  have hd : ∀ r s i, ∀ t ∈ down s i, coord r (wt t.1) = coord r (wt i) + -G₂ r s := by
    decide +kernel
  refine realize _ _ _ ?_ ?_ ef_bracket (fun i j => weight_bracket i _ _ (hu i j)) ?_
  · intro i hi
    have he := weightOp_apply i 0
    have hz : coord i (wt 0) = 1 := by fin_cases i <;> decide +kernel
    rw [hi, LinearMap.zero_apply, hz, Int.cast_one, one_smul] at he
    exact B.ne_zero 0 he.symm
  · intro i j
    apply B.ext
    intro k
    rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, weightOp_apply, weightOp_apply, map_smul, map_smul,
      weightOp_apply, weightOp_apply, smul_comm, sub_self, LinearMap.zero_apply]
  · intro i j
    rw [weight_bracket i _ _ (hd i j), neg_smul]

private theorem inner_col (i : Idx) (c : Col Idx) :
    ⟪B i, evalCol B c⟫_ℂ = (coeff i c : ℂ) * normSq i := by
  induction c with
  | nil => simp [evalCol, coeff]
  | cons t c ih =>
    obtain ⟨j, a⟩ := t
    rw [eval_cons, inner_add_right, inner_smul_right, inner_basis, ih]
    by_cases hij : i = j <;> simp [coeff, hij, add_mul]

private theorem adj_check : ∀ r i j, coeff j (up r i) * normSq j =
    coeff i (down r j) * normSq i := by decide +kernel

private theorem adj_normalize (r : Root) (x y : V) :
    ⟪x, normalize (down r) y⟫_ℂ = ⟪normalize (up r) x, y⟫_ℂ := by
  have he (i j) : ⟪B i, normalize (down r) (B j)⟫_ℂ =
      ⟪normalize (up r) (B i), B j⟫_ℂ := by
    rw [normalize, normalize, LinearMap.smul_apply, LinearMap.smul_apply, op_apply, op_apply,
      inner_smul_right, inner_smul_left, inner_col, ← inner_conj_symm, inner_col]
    simp only [map_inv₀, map_intCast, map_mul]
    congr 1
    exact_mod_cast (adj_check r i j).symm
  have ext (u v : V) (h : ∀ i, ⟪B i, u⟫_ℂ = ⟪B i, v⟫_ℂ) : u = v := by
    apply ext_inner_left ℂ
    intro z
    rw [← B.sum_repr z]
    simp only [sum_inner, inner_smul_left, h]
  have ha : LinearMap.adjoint (normalize (up r)) = normalize (down r) := by
    apply B.ext
    intro j
    exact ext _ _ (fun i => by rw [LinearMap.adjoint_inner_right, he])
  rw [← ha, LinearMap.adjoint_inner_right]

private theorem parent_check : ∀ i : Idx, i ≠ 0 → (prev i).1 < i ∧
    (match down (prev i).2 (prev i).1 with
    | [] => false
    | (j, a) :: c => i == j && a != 0 && c.all (fun t => t.1 < i)) = true := by
  decide +kernel

private theorem generated (S : Submodule ℂ V) (h0 : B 0 ∈ S)
    (hf : ∀ r x, x ∈ S → normalize (down r) x ∈ S) : S = ⊤ := by
  have h (i : Idx) : B i ∈ S := by
    induction i using (wellFounded_lt (α := Idx)).induction with
    | h i ih =>
      by_cases hi : i = 0
      · rwa [hi]
      obtain ⟨hlt, hc⟩ := parent_check i hi
      have hm := hf (prev i).2 _ (ih _ hlt)
      rw [normalize, LinearMap.smul_apply, op_apply, S.smul_mem_iff (inv_ne_zero denom_ne)] at hm
      generalize down (prev i).2 (prev i).1 = col at hc hm
      cases col with
      | nil => contradiction
      | cons p c =>
        obtain ⟨j, a⟩ := p
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true,
          decide_eq_true_eq] at hc
        obtain ⟨⟨rfl, ha⟩, ht⟩ := hc
        rw [eval_cons] at hm
        have htail : evalCol B c ∈ S := by
          apply list_sum_mem
          intro x hx
          obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hx
          exact S.smul_mem _ (ih _ (ht t ht'))
        exact (S.smul_mem_iff (show (a : ℂ) ≠ 0 by exact_mod_cast ha)).mp
          (by simpa using S.sub_mem hm htail)
  rw [eq_top_iff, ← B.span_eq]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h)

private def action := representation.choose

private local instance instLieRingModuleV : LieRingModule L V := LieRingModule.compLieHom V action
private local instance instLieModuleV : LieModule ℂ L V := LieModule.compLieHom V action

private theorem e_action (r : Root) (x : V) : ⁅E r, x⁆ = normalize (up r) x :=
  LinearMap.congr_fun (representation.choose_spec.2.1 r) x

private theorem f_action (r : Root) (x : V) : ⁅F r, x⁆ = normalize (down r) x :=
  LinearMap.congr_fun (representation.choose_spec.2.2 r) x

private theorem diag_v (i : Idx) : Eigen (wt i) (B i) := fun r =>
  (LinearMap.congr_fun (representation.choose_spec.1 r) (B i)).trans (weightOp_apply r i)

private theorem adj_v : Adjoint V := by
  intro r x y
  rw [e_action, f_action, adj_normalize]

private theorem irreducible : LieModule.IsIrreducible ℂ L V := by
  have hx : High (wt 0) (B 0) := by
    refine ⟨B.ne_zero _, diag_v _, fun r => ?_⟩
    have hz : ∀ r, up r 0 = [] := by decide +kernel
    rw [e_action, normalize, LinearMap.smul_apply, op_apply, hz]
    simp [evalCol]
  have htop : cyclic (B 0) = ⊤ := by
    apply generated _ (word_mem (B 0) [])
    intro r x h
    rw [← f_action]
    exact stable_cyclic hx _ _ h
  apply LieModule.IsIrreducible.mk
  intro S hn
  have hs : Stable S.toSubmodule := fun _ _ h => S.lie_mem h
  have hne : S.toSubmodule ≠ ⊥ := fun he => hn (LieSubmodule.toSubmodule_injective he)
  have hmem := cyclic_simple diag_v adj_v hx hs hne (by rw [htop]; exact le_top)
  apply LieSubmodule.toSubmodule_injective
  exact top_unique (htop ▸ cyclic_le hs hmem : ⊤ ≤ S.toSubmodule)

private abbrev Square := V ⊗[ℂ] V
private def BB : Basis (Idx × Idx) ℂ Square := B.tensorProduct B
private def sumWt (ij : Idx × Idx) : Weight := wt ij.1 + wt ij.2

private theorem tensor_diag (p : Idx × Idx) : Eigen (sumWt p) (BB p) := by
  obtain ⟨i, j⟩ := p
  intro r
  have hc : coord r (sumWt (i, j)) = coord r (wt i) + coord r (wt j) := by
    fin_cases r <;> rfl
  rw [BB, Basis.tensorProduct_apply, TensorProduct.LieModule.lie_tmul_right,
    diag_v i r, diag_v j r, hc, Int.cast_add, add_smul, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]

private theorem tensor_adj : Adjoint Square := by
  intro r x y
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [inner_add_left, hx, hy, lie_add, inner_add_left]
  | tmul x x' =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [lie_add, inner_add_right, hy, hz, inner_add_right]
    | tmul y y' =>
      simp only [TensorProduct.LieModule.lie_tmul_right, inner_add_left, inner_add_right,
        TensorProduct.inner_tmul, adj_v r]

private theorem tensor_op (c : Idx → Col Idx) (p : Idx × Idx) :
    ((op c).rTensor V + (op c).lTensor V) (BB p) = evalCol BB (tensorCol c p) := by
  obtain ⟨i, j⟩ := p
  have l (v : Col Idx) : evalCol BB (v.map (fun t => ((t.1, j), t.2))) =
      evalCol B v ⊗ₜ[ℂ] B j := by
    induction v with
    | nil => simp [evalCol]
    | cons t v ih =>
      obtain ⟨k, a⟩ := t
      rw [List.map_cons, eval_cons, eval_cons, ih, TensorProduct.add_tmul,
        ← TensorProduct.smul_tmul', BB, Basis.tensorProduct_apply]
  have m (v : Col Idx) : evalCol BB (v.map (fun t => ((i, t.1), t.2))) =
      B i ⊗ₜ[ℂ] evalCol B v := by
    induction v with
    | nil => simp [evalCol]
    | cons t v ih =>
      obtain ⟨k, a⟩ := t
      rw [List.map_cons, eval_cons, eval_cons, ih, TensorProduct.tmul_add,
        TensorProduct.tmul_smul, BB, Basis.tensorProduct_apply]
  rw [tensorCol, eval_append, l, m, BB, Basis.tensorProduct_apply, LinearMap.add_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, op_apply, op_apply]

private theorem tensor_e (r : Root) (x : Square) :
    ⁅E r, x⁆ = (denom : ℂ)⁻¹ • (((op (up r)).rTensor V + (op (up r)).lTensor V) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [lie_add, hx, hy, map_add, smul_add]
  | tmul x y =>
    rw [TensorProduct.LieModule.lie_tmul_right, e_action, e_action, normalize,
      LinearMap.smul_apply, LinearMap.smul_apply, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, smul_add]

private theorem tensor_witness (k : Fin 14) : ∃ x : Square, High (tops k) x := by
  have nz : ∀ k, coeff ((highest k).headD ((0, 0), 0)).1 (highest k) ≠ 0 := by decide +kernel
  have hom : ∀ k, ∀ t ∈ highest k, sumWt t.1 = tops k := by decide +kernel
  have cancel : ∀ k r, cancels (applyCol (tensorCol (up r)) (highest k)) = true := by
    decide +kernel
  refine ⟨evalCol BB (highest k), ?_, ?_, ?_⟩
  · intro h
    have h' := repr_eval BB ((highest k).headD ((0, 0), 0)).1 (highest k)
    rw [h, map_zero, Finsupp.zero_apply, eq_comm, Int.cast_eq_zero] at h'
    exact nz k h'
  · intro r
    exact eval_eigen BB (toEnd ℂ L Square (H r)) (fun i => coord r (sumWt i))
      (fun i => tensor_diag i r) _ _ (fun t ht => congrArg (coord r) (hom k t ht))
  · intro r
    rw [tensor_e, ← eval_apply BB _ _ (tensor_op (up r)), eval_zero BB _ (cancel k r),
      smul_zero]

-- The two bounds are in simple-root coordinates, whereas the tables use H eigenvalues.
private theorem tensor_bound (p : Idx × Idx) (ha : 0 ≤ (sumWt p).1) (hb : 0 ≤ (sumWt p).2) :
    sumWt p ∈ Set.range tops := by
  have hw : ∀ i, 2 * (wt i).1 + 3 * (wt i).2 ≤ 5 ∧ (wt i).1 + 2 * (wt i).2 ≤ 3 := by
    decide +kernel
  have h : 2 * (sumWt p).1 + 3 * (sumWt p).2 ≤ 10 ∧ (sumWt p).1 + 2 * (sumWt p).2 ≤ 6 := by
    obtain ⟨i, j⟩ := p
    have := hw i
    have := hw j
    simp only [sumWt, Prod.fst_add, Prod.snd_add]
    omega
  have key : ∀ (i : Fin 6) (j : Fin 4), 2 * i.val + 3 * j.val ≤ 10 →
      i.val + 2 * j.val ≤ 6 → ∃ k, tops k = ((i.val : ℤ), (j.val : ℤ)) := by decide +kernel
  obtain ⟨k, hk⟩ := key ⟨(sumWt p).1.toNat, by omega⟩ ⟨(sumWt p).2.toNat, by omega⟩
    (by dsimp only; omega) (by dsimp only; omega)
  exact ⟨k, by simpa [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] using hk⟩

private theorem tensor_count : (isotypicComponents U Square).ncard = 14 := by
  have inj : ∀ k l, tops k = tops l → k = l := by decide +kernel
  exact count tensor_diag tensor_adj tops (fun {k l} => inj k l) tensor_bound tensor_witness

end G2

open G2 in
/-- **Tensor square of an irreducible $\mathfrak{g}_2$-representation of dimension $64$.**
There exist a complex vector space $V$ and a representation of the exceptional Lie algebra
$\mathfrak{g}_2$ over $\mathbb{C}$ on $V$ such that $V$ has dimension $64$ over $\mathbb{C}$,
$V$ is irreducible, and the tensor square $V \otimes_{\mathbb{C}} V$, with the representation
$x \cdot (v \otimes w) = (x \cdot v) \otimes w + v \otimes (x \cdot w)$ viewed as a module over the
universal enveloping algebra of $\mathfrak{g}_2$, has exactly $14$ isotypic components.

Source: Classical: representation theory of the exceptional Lie algebra g₂. Via
leanprover/lean-eval@38361be, problem `g2_irrep_tensor_square_decomp`. -/
public theorem g2_irrep_tensor_square_decomp :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : LieRingModule (LieAlgebra.g₂ ℂ) V) (_ : LieModule ℂ (LieAlgebra.g₂ ℂ) V),
      Module.finrank ℂ V = 64 ∧
      LieModule.IsIrreducible ℂ (LieAlgebra.g₂ ℂ) V ∧
      (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.g₂ ℂ))
        (V ⊗[ℂ] V)).ncard = 14 := by
  exact ⟨V, inferInstance, inferInstance, instLieRingModuleV, instLieModuleV,
    by simp [V, Idx], irreducible, tensor_count⟩

end MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory
