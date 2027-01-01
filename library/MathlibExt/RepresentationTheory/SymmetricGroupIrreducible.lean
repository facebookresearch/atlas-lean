/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.YoungTableaux.HookLength
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RepresentationTheory.Irreducible
import MathlibExt.Combinatorics.YoungTableaux.SumSYTCountSq
import MathlibExt.RepresentationTheory.CharacterInvEqConj
import MathlibExt.RepresentationTheory.CharacterSumOfSquares
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RepresentationTheory.Maschke

/-!
# Irreducible representations of symmetric groups from Young diagrams

The Young diagrams with `n` cells index pairwise inequivalent irreducible complex representations
of the symmetric group on `n` letters, and the dimension of the representation of a diagram is the
number of its standard Young tableaux.

The representations are Specht modules. A labelling of a diagram by a finite type `α` assigns to
each label its row, and the symmetric group acts on the complex functions of assignments `α → ℕ`.
The Specht module of a diagram is spanned in this space by the polytabloids, the column-alternating
sums of the row assignments of its labellings.
-/

open Equiv Finset

namespace MathlibExt.RepresentationTheory.SymmetricGroupIrreducible

variable {α : Type*} {μ : YoungDiagram}

/-- Permutations of the labels act on the functions of row assignments. -/
private def relabel (α : Type*) : Representation ℂ (Perm α) ((α → ℕ) → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ fun f : α → ℕ ↦ f ∘ g
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The row of a label. -/
private def row (T : α ≃ μ) (a : α) : ℕ := (T a).1.1

/-- The column of a label. -/
private def col (T : α ≃ μ) (a : α) : ℕ := (T a).1.2

private theorem eq_of_row_eq_of_col_eq (T : α ≃ μ) {a b : α} (hr : row T a = row T b)
    (hc : col T a = col T b) : a = b :=
  T.injective (Subtype.ext (Prod.ext hr hc))

variable [Fintype α]

private theorem card_row_eq (T : α ≃ μ) (i : ℕ) : #{a | row T a = i} = μ.rowLen i := by
  rw [YoungDiagram.rowLen_eq_card]
  refine card_bij (fun a _ ↦ (T a).1) (fun a ha ↦ ?_) (fun a _ b _ h ↦ ?_) fun c hc ↦ ?_
  · exact YoungDiagram.mem_row_iff.mpr ⟨(T a).2, (mem_filter.mp ha).2⟩
  · exact T.injective (Subtype.ext h)
  · obtain ⟨hc, hci⟩ := YoungDiagram.mem_row_iff.mp hc
    exact ⟨T.symm ⟨c, hc⟩, mem_filter.mpr ⟨mem_univ _, by simpa [row] using hci⟩, by simp⟩

variable [DecidableEq α]

/-- The permutations that keep every label in its column. -/
private def colPerms (T : α ≃ μ) : Finset (Perm α) := {σ | ∀ a, col T (σ a) = col T a}

private theorem mem_colPerms {T : α ≃ μ} {σ : Perm α} :
    σ ∈ colPerms T ↔ ∀ a, col T (σ a) = col T a := by
  simp [colPerms]

private theorem mul_mem_colPerms {T : α ≃ μ} {σ τ : Perm α} (hσ : σ ∈ colPerms T)
    (hτ : τ ∈ colPerms T) : σ * τ ∈ colPerms T := by
  rw [mem_colPerms] at hσ hτ ⊢
  exact fun a ↦ (hσ (τ a)).trans (hτ a)

private theorem inv_mem_colPerms {T : α ≃ μ} {σ : Perm α} (hσ : σ ∈ colPerms T) :
    σ⁻¹ ∈ colPerms T := by
  rw [mem_colPerms] at hσ ⊢
  intro a
  rw [← hσ (σ⁻¹ a), ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]

private theorem card_colPerms_ne_zero (T : α ≃ μ) : (#(colPerms T) : ℂ) ≠ 0 := by
  rw [Nat.cast_ne_zero, card_ne_zero]
  exact ⟨1, mem_colPerms.mpr fun _ ↦ rfl⟩

private theorem sign_mul_sign (σ : Perm α) : ((σ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

/-! ### Alternating sums over the columns -/

/-- The signed sum of the permutations that keep every label in its column. -/
private def alternate (T : α ≃ μ) : ((α → ℕ) → ℂ) →ₗ[ℂ] ((α → ℕ) → ℂ) :=
  ∑ σ ∈ colPerms T, ((σ.sign : ℤ) : ℂ) • relabel α σ

private theorem alternate_apply (T : α ≃ μ) (F : (α → ℕ) → ℂ) (f : α → ℕ) :
    alternate T F f = ∑ σ ∈ colPerms T, ((σ.sign : ℤ) : ℂ) * F (f ∘ σ) := by
  simp only [alternate, LinearMap.sum_apply, Finset.sum_apply]
  rfl

private theorem alternate_comp (T : α ≃ μ) (F : (α → ℕ) → ℂ) (f : α → ℕ) {τ : Perm α}
    (hτ : τ ∈ colPerms T) : alternate T F (f ∘ τ) = ((τ.sign : ℤ) : ℂ) * alternate T F f := by
  rw [alternate_apply, alternate_apply, mul_sum]
  refine sum_bij (fun σ _ ↦ τ * σ) (fun σ hσ ↦ mul_mem_colPerms hτ hσ)
    (fun _ _ _ _ h ↦ mul_left_cancel h)
    (fun σ hσ ↦ ⟨τ⁻¹ * σ, mul_mem_colPerms (inv_mem_colPerms hτ) hσ, by simp⟩) fun σ _ ↦ ?_
  rw [Perm.sign_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, ← mul_assoc, sign_mul_sign, one_mul]
  rfl

private theorem alternate_eq_zero (T : α ≃ μ) (F : (α → ℕ) → ℂ) {f : α → ℕ} {a b : α}
    (hab : a ≠ b) (hc : col T a = col T b) (hf : f a = f b) : alternate T F f = 0 := by
  have key : ∀ (g : α → ℕ), g a = g b → g ∘ swap a b = g := by
    intro g hg
    funext x
    rw [Function.comp_apply]
    rcases eq_or_ne x a with rfl | hxa
    · rw [swap_apply_left, hg]
    rcases eq_or_ne x b with rfl | hxb
    · rw [swap_apply_right, hg]
    · rw [swap_apply_of_ne_of_ne hxa hxb]
  have h := alternate_comp T F f (mem_colPerms.mpr (congrFun (key (col T) hc)))
  rw [key f hf, Perm.sign_swap hab] at h
  simpa [self_eq_neg] using h

/-- An assignment that is injective on every column is bounded below by the row assignment after a
suitable permutation within the columns. -/
private theorem exists_colPerm_row_le (T : α ≃ μ) {f : α → ℕ}
    (hf : ∀ a b, col T a = col T b → f a = f b → a = b) :
    ∃ σ ∈ colPerms T, ∀ a, row T (σ a) ≤ f a := by
  let ρ : α → ℕ := fun a ↦ #{b | col T b = col T a ∧ f b < f a}
  have hρ : ∀ a, ρ a ≤ f a := by
    intro a
    have hinj : Set.InjOn f ({b | col T b = col T a ∧ f b < f a} : Finset α) := by
      intro b hb c hc h
      exact hf b c ((mem_filter.mp hb).2.1.trans (mem_filter.mp hc).2.1.symm) h
    refine (card_image_of_injOn hinj).symm.trans_le
      ((card_le_card (t := range (f a)) fun x hx ↦ ?_).trans_eq (card_range _))
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (mem_filter.mp hb).2.2
  have hlt : ∀ a b, col T a = col T b → f a < f b → ρ a < ρ b := by
    intro a b hc h
    refine card_lt_card ((ssubset_iff_of_subset fun x hx ↦ ?_).mpr ⟨a, by simp [hc, h], by simp⟩)
    obtain ⟨-, hxc, hxf⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, hxc.trans hc, hxf.trans h⟩
  have hmem : ∀ a, (ρ a, col T a) ∈ μ := by
    intro a
    by_contra hnot
    have hinj : Set.InjOn (row T) ({b | col T b = col T a} : Finset α) := by
      intro b hb c hc h
      exact eq_of_row_eq_of_col_eq T h ((mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm)
    have h : #{b | col T b = col T a} ≤ ρ a := by
      refine (card_image_of_injOn hinj).symm.trans_le
        ((card_le_card (t := range (ρ a)) fun x hx ↦ ?_).trans_eq (card_range _))
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      by_contra hle
      refine hnot (μ.up_left_mem (not_lt.mp fun h ↦ hle (mem_range.mpr h)) le_rfl ?_)
      rw [← (mem_filter.mp hb).2]
      exact (T b).2
    refine h.not_gt (card_lt_card ((ssubset_iff_of_subset fun b hb ↦ ?_).mpr
      ⟨a, by simp, by simp⟩))
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2.1⟩
  let σ : α → α := fun a ↦ T.symm ⟨(ρ a, col T a), hmem a⟩
  have hσr : ∀ a, row T (σ a) = ρ a := fun a ↦ by simp [σ, row]
  have hσc : ∀ a, col T (σ a) = col T a := fun a ↦ by simp [σ, col]
  have hinj : Function.Injective σ := by
    intro a b h
    have hc : col T a = col T b := by rw [← hσc a, ← hσc b, h]
    have hr : ρ a = ρ b := by rw [← hσr a, ← hσr b, h]
    refine hf a b hc (le_antisymm (not_lt.mp fun h ↦ ?_) (not_lt.mp fun h ↦ ?_))
    · exact (hlt b a hc.symm h).ne' hr
    · exact (hlt a b hc h).ne hr
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj), mem_colPerms.mpr hσc,
    fun a ↦ (hσr a).trans_le (hρ a)⟩

private theorem alternate_ne_zero {T : α ≃ μ} {F : (α → ℕ) → ℂ} {f : α → ℕ}
    (h : alternate T F f ≠ 0) :
    (∃ σ ∈ colPerms T, ∀ a, row T (σ a) ≤ f a) ∧ ∃ τ ∈ colPerms T, F (f ∘ τ) ≠ 0 := by
  refine ⟨exists_colPerm_row_le T fun a b hc hf ↦ ?_, ?_⟩
  · by_contra hab
    exact h (alternate_eq_zero T F hab hc hf)
  · by_contra hall
    refine h ((alternate_apply T F f).trans (sum_eq_zero fun σ hσ ↦ ?_))
    by_contra hne
    exact hall ⟨σ, hσ, right_ne_zero_of_mul hne⟩

/-! ### Polytabloids -/

/-- The column-alternating sum of the row assignment of a labelling. -/
private def polytabloid (T : α ≃ μ) : (α → ℕ) → ℂ := alternate T (Pi.single (row T) 1)

private theorem exists_of_polytabloid_ne_zero {T : α ≃ μ} {f : α → ℕ} (h : polytabloid T f ≠ 0) :
    ∃ σ ∈ colPerms T, f = row T ∘ σ := by
  obtain ⟨-, σ, hσ, h⟩ := alternate_ne_zero h
  refine ⟨σ⁻¹, inv_mem_colPerms hσ, ?_⟩
  have h' : f ∘ σ = row T := by
    by_contra hne
    exact h (Pi.single_eq_of_ne hne 1)
  rw [← h']
  funext a
  simp

private theorem polytabloid_row (T : α ≃ μ) : polytabloid T (row T) = 1 := by
  rw [polytabloid, alternate_apply, sum_eq_single 1]
  · simp
  · intro σ hσ hne
    rw [Pi.single_eq_of_ne, mul_zero]
    exact fun h ↦ hne (Equiv.ext fun a ↦
      eq_of_row_eq_of_col_eq T (congrFun h a) (mem_colPerms.mp hσ a))
  · exact fun h ↦ absurd (mem_colPerms.mpr fun _ ↦ rfl) h

private theorem polytabloid_ne_zero (T : α ≃ μ) : polytabloid T ≠ 0 := by
  intro h
  have h' := polytabloid_row T
  rw [h] at h'
  exact zero_ne_one h'

/-- The alternating sum of a function supported on the rearrangements of the row assignment is a
multiple of the polytabloid. -/
private theorem alternate_eq_smul (T : α ≃ μ) {F : (α → ℕ) → ℂ}
    (hF : ∀ f, F f ≠ 0 → ∃ g : Perm α, f = row T ∘ g) :
    alternate T F = alternate T F (row T) • polytabloid T := by
  funext f
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases h : ∃ σ ∈ colPerms T, f = row T ∘ σ
  · obtain ⟨σ, hσ, rfl⟩ := h
    rw [alternate_comp T F _ hσ, polytabloid, alternate_comp T _ _ hσ, ← polytabloid,
      polytabloid_row, mul_one, mul_comm]
  · have h₁ : polytabloid T f = 0 := by
      by_contra hne
      exact h (exists_of_polytabloid_ne_zero hne)
    rw [h₁, mul_zero]
    by_contra hne
    obtain ⟨⟨σ, hσ, hle⟩, τ, -, hτ⟩ := alternate_ne_zero hne
    obtain ⟨g, hg⟩ := hF _ hτ
    have e₁ : ∑ a, f a = ∑ a, row T a := by
      rw [← Equiv.sum_comp τ f, ← Equiv.sum_comp g (row T)]
      exact sum_congr rfl fun a _ ↦ congrFun hg a
    have e₂ : ∑ a, row T (σ a) = ∑ a, f a := by rw [e₁, Equiv.sum_comp σ (row T)]
    exact h ⟨σ, hσ, funext fun a ↦
      ((sum_eq_sum_iff_of_le fun a _ ↦ hle a).mp e₂ a (mem_univ a)).symm⟩

private theorem alternate_polytabloid (T : α ≃ μ) :
    alternate T (polytabloid T) = (#(colPerms T) : ℂ) • polytabloid T := by
  funext f
  rw [alternate_apply, Pi.smul_apply, smul_eq_mul, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun σ hσ ↦ ?_
  rw [polytabloid, alternate_comp T _ _ hσ, ← mul_assoc, sign_mul_sign, one_mul]

private theorem relabel_polytabloid (g : Perm α) (T : α ≃ μ) :
    relabel α g (polytabloid T) = polytabloid (g.symm.trans T) := by
  funext f
  change polytabloid T (f ∘ g) = _
  rw [polytabloid, polytabloid, alternate_apply, alternate_apply]
  refine sum_bij (fun σ _ ↦ g * σ * g⁻¹) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ by simpa using h)
    (fun σ hσ ↦ ⟨g⁻¹ * σ * g, ?_, by group⟩) fun σ _ ↦ ?_
  · refine mem_colPerms.mpr fun a ↦ ?_
    simpa [col] using mem_colPerms.mp hσ (g⁻¹ a)
  · refine mem_colPerms.mpr fun a ↦ ?_
    simpa [col] using mem_colPerms.mp hσ (g a)
  · rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_inv, mul_right_comm, Int.units_mul_self, one_mul]
    congr 1
    have h₁ : f ∘ ⇑(g * σ * g⁻¹) = (f ∘ g ∘ σ) ∘ ⇑g.symm := rfl
    have h₂ : row (g.symm.trans T) = row T ∘ ⇑g.symm := rfl
    simp only [Pi.single_apply, h₁, h₂]
    exact if_congr ⟨fun h ↦ congrArg (· ∘ ⇑g.symm) h,
      fun h ↦ g.symm.surjective.injective_comp_right h⟩ rfl rfl

/-! ### Specht modules -/

/-- The span of the polytabloids of all labellings of a diagram. -/
private def specht (α : Type*) [Fintype α] [DecidableEq α] (μ : YoungDiagram) :
    Subrepresentation (relabel α) where
  toSubmodule := Submodule.span ℂ (Set.range fun T : α ≃ μ ↦ polytabloid T)
  apply_mem_toSubmodule := by
    intro g F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨T, rfl⟩ := hF
      exact Submodule.subset_span ⟨g.symm.trans T, (relabel_polytabloid g T).symm⟩
    | zero => simp
    | add F F' _ _ h h' => simpa only [map_add] using Submodule.add_mem _ h h'
    | smul c F _ h => simpa only [map_smul] using Submodule.smul_mem _ c h

/-- The action of the symmetric group on a Specht module. -/
private noncomputable abbrev spechtRep (α : Type*) [Fintype α] [DecidableEq α]
    (μ : YoungDiagram) : Representation ℂ (Perm α) (specht α μ).toSubmodule :=
  (specht α μ).toRepresentation

private instance instFiniteDimensionalSpecht (μ : YoungDiagram) :
    FiniteDimensional ℂ (specht α μ).toSubmodule :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- The polytabloid of a labelling, as a member of the Specht module. -/
private def spechtPolytabloid (T : α ≃ μ) : (specht α μ).toSubmodule :=
  ⟨polytabloid T, Submodule.subset_span ⟨T, rfl⟩⟩

private theorem spechtPolytabloid_ne_zero (T : α ≃ μ) : spechtPolytabloid T ≠ 0 :=
  fun h ↦ polytabloid_ne_zero T (congrArg Subtype.val h)

private theorem exists_of_mem_specht {F : (α → ℕ) → ℂ} (hF : F ∈ (specht α μ).toSubmodule)
    (T : α ≃ μ) {f : α → ℕ} (hf : F f ≠ 0) : ∃ g : Perm α, f = row T ∘ g := by
  revert f
  induction hF using Submodule.span_induction with
  | mem F hF =>
    intro f hf
    obtain ⟨T', rfl⟩ := hF
    obtain ⟨σ, -, rfl⟩ := exists_of_polytabloid_ne_zero hf
    exact ⟨σ.trans (T'.trans T.symm), funext fun a ↦ by simp [row]⟩
  | zero => exact fun h ↦ absurd rfl h
  | add F F' _ _ h h' =>
    intro f hf
    by_cases h₀ : F f = 0
    · refine h' (f := f) fun h₁ ↦ hf ?_
      rw [Pi.add_apply, h₀, h₁, add_zero]
    · exact h h₀
  | smul c F _ h =>
    intro f hf
    exact h (right_ne_zero_of_mul hf)

/-- The signed sum of the column permutations, inside any representation. -/
private def alternateRep (T : α ≃ μ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Perm α) V) (v : V) : V :=
  ∑ σ ∈ colPerms T, ((σ.sign : ℤ) : ℂ) • ρ σ v

private theorem coe_alternateRep (T : α ≃ μ) {ν : YoungDiagram} (v : (specht α ν).toSubmodule) :
    (alternateRep T (spechtRep α ν) v).1 = alternate T v.1 := by
  rw [alternateRep, alternate, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
  rfl

private theorem alternateRep_spechtPolytabloid (T : α ≃ μ) :
    alternateRep T (spechtRep α μ) (spechtPolytabloid T) =
      (#(colPerms T) : ℂ) • spechtPolytabloid T :=
  Subtype.ext ((coe_alternateRep T _).trans (alternate_polytabloid T))

/-- A subrepresentation that contains a polytabloid is the whole Specht module. -/
private theorem eq_top_of_mem (T : α ≃ μ) (U : Subrepresentation (spechtRep α μ))
    (h : spechtPolytabloid T ∈ U.toSubmodule) : U = ⊤ := by
  apply Subrepresentation.toSubmodule_injective
  change U.toSubmodule = ⊤
  rw [eq_top_iff]
  rintro ⟨F, hF⟩ -
  induction hF using Submodule.span_induction with
  | mem F hF' =>
    obtain ⟨T', rfl⟩ := hF'
    convert! U.apply_mem_toSubmodule (T.trans T'.symm) h using 1
    apply Subtype.ext
    change polytabloid T' = relabel α (T.trans T'.symm) (polytabloid T)
    rw [relabel_polytabloid]
    congr 1
    exact Equiv.ext fun a ↦ by simp
  | zero => exact U.toSubmodule.zero_mem
  | add F F' hF hF' h h' => exact U.toSubmodule.add_mem h h'
  | smul c F hF h => exact U.toSubmodule.smul_mem c h

private theorem isIrreducible_spechtRep (T : α ≃ μ) : (spechtRep α μ).IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ ?_⟩, eq_bot_or_eq_top := fun U ↦ ?_ }
  · have h' : spechtPolytabloid T ∈ (⊥ : Subrepresentation (spechtRep α μ)).toSubmodule := by
      rw [h]
      exact Submodule.mem_top
    exact spechtPolytabloid_ne_zero T ((Submodule.mem_bot ℂ).mp h')
  · have : NeZero (Nat.card (Perm α) : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    obtain ⟨U', hU⟩ := exists_isCompl U
    have hsup : U.toSubmodule ⊔ U'.toSubmodule = ⊤ :=
      congrArg Subrepresentation.toSubmodule hU.sup_eq_top
    obtain ⟨u, hu, u', hu', huu⟩ := Submodule.mem_sup.mp
      (hsup ▸ Submodule.mem_top : spechtPolytabloid T ∈ U.toSubmodule ⊔ U'.toSubmodule)
    -- the alternating sum maps both components to multiples of the polytabloid
    have key : ∀ (W : Subrepresentation (spechtRep α μ)) (w : (specht α μ).toSubmodule),
        w ∈ W.toSubmodule → alternate T w (row T) ≠ 0 → W = ⊤ := by
      intro W w hw hne
      refine eq_top_of_mem T W ((Submodule.smul_mem_iff _ hne).mp ?_)
      have h : alternateRep T (spechtRep α μ) w = alternate T w (row T) • spechtPolytabloid T :=
        Subtype.ext ((coe_alternateRep T w).trans
          (alternate_eq_smul T fun f hf ↦ exists_of_mem_specht w.2 T hf))
      rw [← h]
      exact Submodule.sum_mem _ fun σ _ ↦
        Submodule.smul_mem _ _ (W.apply_mem_toSubmodule σ hw)
    by_cases h : alternate T u (row T) = 0
    · have h' : alternate T u' (row T) ≠ 0 := by
        have h₁ := congrFun (congrArg (fun w ↦ alternate T w.1) huu) (row T)
        change alternate T (u + u') (row T) = alternate T (polytabloid T) (row T) at h₁
        rw [map_add, Pi.add_apply, h, zero_add, alternate_polytabloid, Pi.smul_apply,
          polytabloid_row, smul_eq_mul, mul_one] at h₁
        rw [h₁]
        exact card_colPerms_ne_zero T
      rw [key U' u' hu' h'] at hU
      exact Or.inl (eq_bot_of_isCompl_top hU)
    · exact Or.inr (key U u hu h)

/-- An equivalence of Specht modules bounds the sum of the rows, with equality only if the two row
assignments are rearrangements of each other. -/
private theorem sum_row_le {ν : YoungDiagram} (T : α ≃ μ) (T' : α ≃ ν)
    (φ : (spechtRep α μ).Equiv (spechtRep α ν)) :
    ∑ a, row T a ≤ ∑ a, row T' a ∧
      (∑ a, row T a = ∑ a, row T' a → ∃ g : Perm α, row T = row T' ∘ g) := by
  have h₁ : alternateRep T (spechtRep α ν) (φ (spechtPolytabloid T)) =
      (#(colPerms T) : ℂ) • φ (spechtPolytabloid T) := by
    rw [← map_smul, ← alternateRep_spechtPolytabloid, alternateRep, alternateRep, map_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [map_smul]
    exact congrArg _
      (Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap σ _).symm
  have h₂ : φ (spechtPolytabloid T) ≠ 0 := fun h ↦
    spechtPolytabloid_ne_zero T (by simpa using congrArg φ.symm h)
  obtain ⟨f, hf⟩ : ∃ f, alternate T (φ (spechtPolytabloid T) : (α → ℕ) → ℂ) f ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine h₂ ((smul_eq_zero.mp (h₁.symm.trans (Subtype.ext ?_))).resolve_left
      (card_colPerms_ne_zero T))
    exact (coe_alternateRep T _).trans (funext hall)
  obtain ⟨⟨σ, -, hσ⟩, τ, -, hτ⟩ := alternate_ne_zero hf
  obtain ⟨g, hg⟩ := exists_of_mem_specht (φ (spechtPolytabloid T)).2 T' hτ
  have e₁ : ∑ a, f a = ∑ a, row T' a := by
    rw [← Equiv.sum_comp τ f, ← Equiv.sum_comp g (row T')]
    exact sum_congr rfl fun a _ ↦ congrFun hg a
  have e₂ : ∑ a, row T (σ a) = ∑ a, row T a := Equiv.sum_comp σ (row T)
  refine ⟨?_, fun h ↦ ⟨σ.symm.trans (τ.symm.trans g), funext fun a ↦ ?_⟩⟩
  · rw [← e₁, ← e₂]
    exact sum_le_sum fun a _ ↦ hσ a
  · have h₃ := (sum_eq_sum_iff_of_le fun a _ ↦ hσ a).mp (e₂.trans (h.trans e₁.symm))
      (σ.symm a) (mem_univ _)
    have h₄ := congrFun hg (τ.symm (σ.symm a))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h₃ h₄
    exact h₃.trans h₄

private theorem eq_of_equiv {ν : YoungDiagram} (T : α ≃ μ) (T' : α ≃ ν)
    (φ : (spechtRep α μ).Equiv (spechtRep α ν)) : μ = ν := by
  obtain ⟨h₁, h₂⟩ := sum_row_le T T' φ
  obtain ⟨g, hg⟩ := h₂ (le_antisymm h₁ (sum_row_le T' T φ.symm).1)
  have h : ∀ i, μ.rowLen i = ν.rowLen i := by
    intro i
    rw [← card_row_eq T, ← card_row_eq T', hg]
    exact card_bijective g g.bijective fun a ↦ by simp
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, h]

/-! ### The dimension -/

section Standard

open MetaMathlibExt MathlibExt.Combinatorics.YoungTableaux.HookLength

variable {n : ℕ}

/-- A labelling by `0, …, n - 1` is standard if the labels increase along rows and columns. -/
private def IsStandard (T : Fin n ≃ μ) : Prop := ∀ a b, (T a : ℕ × ℕ) ≤ T b → a ≤ b

/-- A nontrivial column permutation lowers the row assignment of a standard labelling in the
colexicographic order. -/
private theorem row_comp_lt {T : Fin n ≃ μ} (hT : IsStandard T) {τ : Perm (Fin n)}
    (hτ : τ ∈ colPerms T) (hne : τ ≠ 1) : toColex (row T ∘ τ) < toColex (row T) := by
  have hex : ({a | τ a ≠ a} : Finset (Fin n)).Nonempty := by
    by_contra h
    refine hne (Equiv.ext fun a ↦ ?_)
    by_contra ha
    exact h ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  obtain ⟨i, hi, hmax⟩ := exists_max_image {a | τ a ≠ a} id hex
  have hfix : ∀ j, i < j → τ j = j := by
    intro j hj
    by_contra h
    exact (hmax j (mem_filter.mpr ⟨mem_univ _, h⟩)).not_gt hj
  have hlt : τ i < i := by
    refine lt_of_le_of_ne (not_lt.mp fun h ↦ ?_) (mem_filter.mp hi).2
    exact (mem_filter.mp hi).2 (τ.injective (hfix _ h))
  refine ⟨i, fun j hj ↦ congrArg (row T) (hfix j hj), not_le.mp fun h ↦ ?_⟩
  exact (hT i (τ i) (Prod.mk_le_mk.mpr ⟨h, (mem_colPerms.mp hτ i).ge⟩)).not_gt hlt

private theorem col_le_of_row_eq {T T' : Fin n ≃ μ} (hT' : IsStandard T') (h : row T = row T')
    (a : Fin n) (ih : ∀ b < a, col T b = col T' b) : col T' a ≤ col T a := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨b, hb⟩ := T'.surjective (T a)
  have h₂ : col T' b = col T a := congrArg (fun c : μ ↦ c.1.2) hb
  have h₃ : row T' b = row T a := congrArg (fun c : μ ↦ c.1.1) hb
  have hle : b ≤ a := hT' b a (Prod.le_def.mpr ⟨(h₃.trans (congrFun h a)).le, h₂.trans_le hlt.le⟩)
  have hne : b ≠ a := by
    rintro rfl
    exact hlt.ne' h₂
  exact hne (eq_of_row_eq_of_col_eq T ((congrFun h b).trans h₃)
    ((ih b (lt_of_le_of_ne hle hne)).trans h₂))

/-- The row assignment determines a standard labelling. -/
private theorem eq_of_row_eq {T T' : Fin n ≃ μ} (hT : IsStandard T) (hT' : IsStandard T')
    (h : row T = row T') : T = T' := by
  have hc : ∀ a, col T a = col T' a := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      exact le_antisymm (col_le_of_row_eq hT h.symm a fun b hb ↦ (ih b hb).symm)
        (col_le_of_row_eq hT' h a ih)
  exact Equiv.ext fun a ↦ Subtype.ext (Prod.ext (congrFun h a) (hc a))

private theorem linearIndependent_polytabloid :
    LinearIndependent ℂ fun T : {T : Fin n ≃ μ // IsStandard T} ↦ polytabloid T.1 := by
  classical
  have := Fintype.ofFinite {T : Fin n ≃ μ // IsStandard T}
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  rw [not_forall] at hne
  obtain ⟨T₀, hT₀⟩ := hne
  obtain ⟨T, hT, hmax⟩ := exists_max_image
    ({T | c T ≠ 0} : Finset {T : Fin n ≃ μ // IsStandard T}) (fun T ↦ toColex (row T.1))
    ⟨T₀, mem_filter.mpr ⟨mem_univ _, hT₀⟩⟩
  have h := congrFun hc (row T.1)
  rw [Finset.sum_apply, sum_eq_single T (fun T' _ hT' ↦ ?_) fun h ↦ absurd (mem_univ T) h,
    Pi.smul_apply, polytabloid_row, smul_eq_mul, mul_one] at h
  · exact (mem_filter.mp hT).2 h
  · rw [Pi.smul_apply, smul_eq_mul]
    by_contra h₁
    obtain ⟨σ, hσ, hrow⟩ := exists_of_polytabloid_ne_zero (right_ne_zero_of_mul h₁)
    have h₂ := hmax T' (mem_filter.mpr ⟨mem_univ _, left_ne_zero_of_mul h₁⟩)
    by_cases hσ1 : σ = 1
    · subst hσ1
      exact hT' (Subtype.ext (eq_of_row_eq T'.2 T.2 hrow.symm))
    · refine h₂.not_gt ?_
      rw [hrow]
      exact row_comp_lt T'.2 hσ hσ1

private theorem entry_bijOn (S : SkewStandardYoungTableau (straightShape μ)) :
    Set.BijOn (fun c : ℕ × ℕ ↦ S.entry c.1 c.2) (μ : Set (ℕ × ℕ)) (Set.Icc 1 μ.card) := by
  have h := S.bijOn
  simp only [straightShape, YoungDiagram.cells_bot, Finset.sdiff_empty] at h
  exact h

private theorem entry_mono (S : SkewStandardYoungTableau (straightShape μ)) {a b : ℕ × ℕ}
    (hab : a ≤ b) (hb : b ∈ μ) : S.entry a.1 a.2 ≤ S.entry b.1 b.2 := by
  obtain ⟨i, j⟩ := a
  obtain ⟨i', j'⟩ := b
  obtain ⟨hi, hj⟩ := Prod.mk_le_mk.mp hab
  have hm : (i, j') ∈ μ := μ.up_left_mem hi le_rfl hb
  have h : S.entry i j ≤ S.entry i j' := by
    rcases hj.eq_or_lt with rfl | hj
    · rfl
    · exact S.row_weak hj (μ.up_left_mem hi hj.le hb) (YoungDiagram.notMem_bot _) hm
        (YoungDiagram.notMem_bot _)
  refine h.trans ?_
  rcases hi.eq_or_lt with rfl | hi
  · rfl
  · exact (S.col_strict hi hm (YoungDiagram.notMem_bot _) hb (YoungDiagram.notMem_bot _)).le

/-- The entries of a standard Young tableau, numbered from `0`. -/
private noncomputable def entryEquiv (hμ : μ.card = n)
    (S : SkewStandardYoungTableau (straightShape μ)) : μ ≃ Fin n :=
  Equiv.ofBijective (fun c ↦ ⟨S.entry c.1.1 c.1.2 - 1, by
    have h : S.entry c.1.1 c.1.2 ∈ Set.Icc 1 μ.card := (entry_bijOn S).mapsTo c.2
    have := h.1
    have := h.2
    omega⟩) (by
    have hS := entry_bijOn S
    constructor
    · intro c d h
      have h := Fin.mk.inj h
      have h₁ : 1 ≤ S.entry c.1.1 c.1.2 := (hS.mapsTo c.2).1
      have h₂ : 1 ≤ S.entry d.1.1 d.1.2 := (hS.mapsTo d.2).1
      exact Subtype.ext (hS.injOn c.2 d.2 (show S.entry _ _ = S.entry _ _ by omega))
    · intro k
      obtain ⟨c, hc, hck⟩ := hS.surjOn (show (k : ℕ) + 1 ∈ Set.Icc 1 μ.card from
        ⟨by omega, by rw [hμ]; exact k.2⟩)
      change S.entry c.1 c.2 = k + 1 at hck
      exact ⟨⟨c, hc⟩, Fin.ext (show S.entry c.1 c.2 - 1 = k by omega)⟩)

private theorem sytCount_le_finrank (hμ : μ.card = n) :
    sytCount μ ≤ Module.finrank ℂ (specht (Fin n) μ).toSubmodule := by
  have := Fintype.ofFinite {T : Fin n ≃ μ // IsStandard T}
  have h₁ : sytCount μ ≤ Nat.card {T : Fin n ≃ μ // IsStandard T} := by
    refine Nat.card_le_card_of_injective
      (fun S ↦ ⟨(entryEquiv hμ S).symm, fun a b hab ↦ ?_⟩) fun S S' h ↦ ?_
    · have h := entry_mono S hab ((entryEquiv hμ S).symm b).2
      have ha := congrArg Fin.val ((entryEquiv hμ S).apply_symm_apply a)
      have hb := congrArg Fin.val ((entryEquiv hμ S).apply_symm_apply b)
      change S.entry _ _ - 1 = _ at ha hb
      rw [Fin.le_def, ← ha, ← hb]
      exact Nat.sub_le_sub_right h 1
    · have h' : entryEquiv hμ S = entryEquiv hμ S' :=
        Equiv.symm_bijective.injective (congrArg Subtype.val h)
      apply SkewStandardYoungTableau.ext'
      funext i j
      by_cases hc : (i, j) ∈ μ
      · have h₂ := congrArg Fin.val (Equiv.congr_fun h' ⟨(i, j), hc⟩)
        change S.entry i j - 1 = S'.entry i j - 1 at h₂
        have h₃ : 1 ≤ S.entry i j := ((entry_bijOn S).mapsTo hc).1
        have h₄ : 1 ≤ S'.entry i j := ((entry_bijOn S').mapsTo hc).1
        omega
      · rw [S.zeros fun h ↦ hc h.1, S'.zeros fun h ↦ hc h.1]
  have h₂ : LinearIndependent ℂ
      fun T : {T : Fin n ≃ μ // IsStandard T} ↦ spechtPolytabloid T.1 :=
    LinearIndependent.of_comp (specht (Fin n) μ).toSubmodule.subtype linearIndependent_polytabloid
  rw [Nat.card_eq_fintype_card] at h₁
  exact h₁.trans h₂.fintype_card_le_finrank

end Standard

/-- The squares of the dimensions of pairwise inequivalent irreducible representations of a finite
group add up to at most the order of the group. -/
private theorem sum_finrank_sq_le {G ι : Type} [Group G] [Fintype G] [Fintype ι] {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (h : ∀ i j, i ≠ j → ¬ Nonempty ((ρ i).Equiv (ρ j))) :
    ∑ i, Module.finrank ℂ (V i) ^ 2 ≤ Fintype.card G := by
  classical
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  set D := ∑ i, Module.finrank ℂ (V i) ^ 2 with hD
  let χ : G → ℂ := fun g ↦ ∑ i, (Module.finrank ℂ (V i) : ℂ) * (ρ i).character g
  have h₁ := CharacterTheory.character_selfPairing_eq_sum_sq ρ h
    (fun i ↦ Module.finrank ℂ (V i)) χ fun _ ↦ rfl
  have h₂ : ∀ g, χ g⁻¹ = starRingEnd ℂ (χ g) := by
    intro g
    simp only [χ, map_sum, map_mul, CharacterTheory.char_inv_eq_conj, map_natCast]
  have h₃ : χ 1 = (D : ℂ) := by
    simp [χ, hD, sq]
  have h₄ : ∑ g, Complex.normSq (χ g) = Fintype.card G * D := by
    have h₅ : (Nat.card G : ℂ) * (D : ℂ) = ∑ g, χ g * χ g⁻¹ := by
      rw [hD, Nat.cast_sum]
      simp only [Nat.cast_pow]
      rw [← h₁, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
    simp only [h₂, Complex.mul_conj] at h₅
    rw [Nat.card_eq_fintype_card] at h₅
    exact_mod_cast h₅.symm
  have h₅ : D * D ≤ Fintype.card G * D := by
    have h₆ := single_le_sum (fun g _ ↦ Complex.normSq_nonneg (χ g)) (mem_univ 1)
    rw [h₄, h₃, Complex.normSq_natCast] at h₆
    exact_mod_cast h₆
  rcases Nat.eq_zero_or_pos D with h₀ | h₀
  · omega
  · exact Nat.le_of_mul_le_mul_right h₅ h₀

open MathlibExt.Combinatorics.YoungTableaux.HookLength
open MathlibExt.Combinatorics.YoungTableaux.HookLengthWanted

private noncomputable def labelling {n : ℕ} (hμ : μ.card = n) : Fin n ≃ μ :=
  (μ.cells.equivFinOfCardEq hμ).symm

private theorem finrank_specht {n : ℕ} (hμ : μ.card = n) :
    Module.finrank ℂ (specht (Fin n) μ).toSubmodule = sytCount μ := by
  let T := fun p : n.Partition ↦ labelling (YoungDiagram.card_ofPartition p)
  have hirr : ∀ p : n.Partition, (spechtRep (Fin n) (YoungDiagram.ofPartition p)).IsIrreducible :=
    fun p ↦ isIrreducible_spechtRep (T p)
  have h₁ := sum_finrank_sq_le (G := Perm (Fin n))
    (fun p : n.Partition ↦ spechtRep (Fin n) (YoungDiagram.ofPartition p)) fun p q hpq ⟨φ⟩ ↦
      hpq (YoungDiagram.equivPartition.symm.injective (Subtype.ext (eq_of_equiv (T p) (T q) φ)))
  rw [Fintype.card_perm, Fintype.card_fin, ← sum_sytCount_sq n] at h₁
  have h₂ : ∀ p ∈ (univ : Finset n.Partition), sytCount (YoungDiagram.ofPartition p) ^ 2 ≤
      Module.finrank ℂ (specht (Fin n) (YoungDiagram.ofPartition p)).toSubmodule ^ 2 :=
    fun p _ ↦ Nat.pow_le_pow_left (sytCount_le_finrank (YoungDiagram.card_ofPartition p)) 2
  have h₃ := (sum_eq_sum_iff_of_le h₂).mp (le_antisymm (sum_le_sum h₂) h₁)
    (μ.toPartition hμ) (mem_univ _)
  rw [YoungDiagram.ofPartition_toPartition] at h₃
  exact (Nat.pow_left_injective two_ne_zero h₃).symm

/-- **Irreducible representations of symmetric groups from Young diagrams.** For every natural
number `n` there is a family of complex representations of the group of permutations of
`{0, …, n - 1}`, indexed by the Young diagrams with `n` cells, such that every representation of
the family is irreducible, the representations of two different diagrams are not equivalent, and
the dimension of the representation of a diagram is the number of standard Young tableaux of its
shape. -/
public theorem exists_isIrreducible_finrank_eq_sytCount (n : ℕ) :
    ∃ (V : {μ : YoungDiagram // μ.card = n} → Type) (_ : ∀ μ, AddCommGroup (V μ))
      (_ : ∀ μ, Module ℂ (V μ)) (ρ : ∀ μ, Representation ℂ (Perm (Fin n)) (V μ)),
      (∀ μ, (ρ μ).IsIrreducible) ∧ (∀ μ ν, Nonempty ((ρ μ).Equiv (ρ ν)) → μ = ν) ∧
        ∀ μ, Module.finrank ℂ (V μ) = sytCount μ.1 :=
  ⟨fun μ ↦ (specht (Fin n) μ.1).toSubmodule, inferInstance, inferInstance,
    fun μ ↦ spechtRep (Fin n) μ.1, fun μ ↦ isIrreducible_spechtRep (labelling μ.2),
    fun μ ν ⟨φ⟩ ↦ Subtype.ext (eq_of_equiv (labelling μ.2) (labelling ν.2) φ),
    fun μ ↦ finrank_specht μ.2⟩

end MathlibExt.RepresentationTheory.SymmetricGroupIrreducible
