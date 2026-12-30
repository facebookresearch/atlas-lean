/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Magnus rewriting and the HNN presentation at exponent sum zero
-/

public section

namespace MathlibExt.GroupTheory.Internal.Freiheitssatz.Magnus

section Splitting

open FreeGroup SemidirectProduct

variable {X : Type*} [DecidableEq X] (t : X)

/-- The generators other than the distinguished letter. -/
abbrev Other := {x : X // x ≠ t}

private def shiftEquiv (k : ℤ) : (Other t × ℤ) ≃ (Other t × ℤ) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight k)

private theorem freeGroupCongr_of' {α β : Type*} (e : α ≃ β) (a : α) :
    FreeGroup.freeGroupCongr e (FreeGroup.of a) = FreeGroup.of (e a) := by
  simp [FreeGroup.freeGroupCongr]

/-- The integer action on the free group shifting the height of each generator. -/
def shiftAut : Multiplicative ℤ →* MulAut (FreeGroup (Other t × ℤ)) where
  toFun k := FreeGroup.freeGroupCongr (shiftEquiv t k.toAdd)
  map_one' := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    rintro ⟨a, j⟩
    simp [shiftEquiv]
  map_mul' j k := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    rintro ⟨a, i⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply, freeGroupCongr_of', shiftEquiv,
      Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.coe_addRight, Prod.map, id, toAdd_mul]
    congr 2
    ring

omit [DecidableEq X] in
/-- The action of an integer adds it to the height of a generator. -/
theorem shiftAut_of (k : Multiplicative ℤ) (a : Other t) (j : ℤ) :
    shiftAut t k (FreeGroup.of (a, j)) = FreeGroup.of (a, j + k.toAdd) := by
  simp [shiftAut, shiftEquiv]

/-- The semidirect product of the free group on indexed letters by the shift. -/
abbrev Split := FreeGroup (Other t × ℤ) ⋊[shiftAut t] Multiplicative ℤ

/-- Send the distinguished generator to the shift and the others to height zero. -/
def toSplit : FreeGroup X →* Split t :=
  FreeGroup.lift fun x =>
    if h : x = t then inr (Multiplicative.ofAdd 1) else inl (FreeGroup.of (⟨x, h⟩, 0))

/-- Send indexed letters to conjugates by powers of the distinguished generator. -/
def ofSplit : Split t →* FreeGroup X :=
  SemidirectProduct.lift
    (FreeGroup.lift fun p => FreeGroup.of t ^ p.2 * FreeGroup.of p.1.1 * (FreeGroup.of t ^ p.2)⁻¹)
    (zpowersHom (FreeGroup X) (FreeGroup.of t))
    (fun k => by
      apply FreeGroup.ext_hom
      rintro ⟨a, j⟩
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        shiftAut_of, lift_apply_of, zpowersHom_apply]
      rw [zpow_add]
      group)

private theorem ofSplit_toSplit : (ofSplit t).comp (toSplit t) = MonoidHom.id _ := by
  ext x
  by_cases h : x = t
  · subst h
    simp [toSplit, ofSplit]
  · simp [toSplit, ofSplit, h]

private theorem toSplit_ofSplit : (toSplit t).comp (ofSplit t) = MonoidHom.id _ := by
  apply SemidirectProduct.hom_ext
  · apply FreeGroup.ext_hom
    rintro ⟨a, j⟩
    simp only [MonoidHom.comp_apply, ofSplit, lift_inl, lift_apply_of, _root_.map_mul,
      _root_.map_inv, map_zpow, MonoidHom.id_apply]
    have ht : toSplit t (FreeGroup.of t) = inr (Multiplicative.ofAdd 1) := by
      simp [toSplit]
    have ha : toSplit t (FreeGroup.of a.1) = inl (FreeGroup.of (a, 0)) := by
      simp [toSplit, a.2]
    rw [ht, ha, ← map_zpow, ← _root_.map_inv, ← inl_aut, shiftAut_of]
    simp
  · apply MonoidHom.ext_mint
    simp [ofSplit, toSplit]

/-- A generator other than the distinguished one maps to the same letter at height zero. -/
theorem toSplit_of_ne {x : X} (hx : x ≠ t) :
    toSplit t (FreeGroup.of x) = inl (FreeGroup.of (⟨x, hx⟩, 0)) := by
  simp [toSplit, hx]

/-- The distinguished generator maps to the unit shift. -/
theorem toSplit_of_self : toSplit t (FreeGroup.of t) = inr (Multiplicative.ofAdd 1) := by
  simp [toSplit]

-- When the exponent sum vanishes, the split relator lies in the base factor.
theorem toSplit_rel (r : FreeGroup X) (hr : (toSplit t r).right = 1) :
    toSplit t r = inl (toSplit t r).left := by
  ext
  · simp
  · simp [hr]

-- A generator at a given height is sent to the corresponding conjugate.
omit [DecidableEq X] in
theorem ofSplit_inl_of (a : Other t) (j : ℤ) :
    ofSplit t (inl (FreeGroup.of (a, j))) =
      FreeGroup.of t ^ j * FreeGroup.of a.1 * (FreeGroup.of t ^ j)⁻¹ := by
  simp [ofSplit]

/-- Splitting a free word and recombining its factors gives the original word. -/
theorem ofSplit_toSplit_apply (w : FreeGroup X) : ofSplit t (toSplit t w) = w := by
  simpa using congrArg (fun f => f w) (ofSplit_toSplit t)

/-- Combining the factors and splitting again gives the original pair. -/
theorem toSplit_ofSplit_apply (w : Split t) : toSplit t (ofSplit t w) = w := by
  simpa using congrArg (fun f => f w) (toSplit_ofSplit t)

/-- The indexed word of the nondistinguished letters, starting at the given height. -/
@[expose] def rewriteAux : ℤ → List (X × Bool) → List ((Other t × ℤ) × Bool)
  | _, [] => []
  | h, (x, b) :: L =>
    if hx : x = t then rewriteAux (h + if b then 1 else -1) L
    else ((⟨x, hx⟩, h), b) :: rewriteAux h L

/-- The signed exponent sum of the distinguished letter in a word. -/
def expSumList : List (X × Bool) → ℤ
  | [] => 0
  | (x, b) :: L => (if x = t then (if b then 1 else -1) else 0) + expSumList L

/-- The length lost in rewriting is the number of occurrences of the distinguished letter. -/
theorem length_rewriteAux (h : ℤ) (L : List (X × Bool)) :
    (rewriteAux t h L).length + L.countP (fun p => p.1 = t) = L.length := by
  induction L generalizing h with
  | nil => simp [rewriteAux]
  | cons p L ih =>
    obtain ⟨x, b⟩ := p
    by_cases hx : x = t
    · subst hx
      have := ih (h + if b then 1 else -1)
      simp only [rewriteAux, dite_true, List.length_cons, List.countP_cons]
      simp only [decide_true, ite_true]
      omega
    · have := ih h
      simp only [rewriteAux, hx, dite_false, List.length_cons, List.countP_cons]
      simp only [decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

omit [DecidableEq X] in
private theorem mk_cons (x : X) (b : Bool) (L : List (X × Bool)) :
    FreeGroup.mk ((x, b) :: L) = (if b then FreeGroup.of x else (FreeGroup.of x)⁻¹) *
      FreeGroup.mk L := by
  rw [show FreeGroup.mk ((x, b) :: L) = FreeGroup.mk [(x, b)] * FreeGroup.mk L from
    (FreeGroup.mul_mk (L₁ := [(x, b)]) (L₂ := L)).symm]
  cases b <;> simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

private theorem toSplit_mk (h : ℤ) (L : List (X × Bool)) :
    inr (Multiplicative.ofAdd h) * toSplit t (FreeGroup.mk L) =
      inl (FreeGroup.mk (rewriteAux t h L)) *
        inr (Multiplicative.ofAdd (h + expSumList t L)) := by
  induction L generalizing h with
  | nil =>
    rw [show (FreeGroup.mk [] : FreeGroup X) = 1 from rfl]
    simp only [_root_.map_one, mul_one, rewriteAux, expSumList, add_zero]
    rw [show (FreeGroup.mk [] : FreeGroup (Other t × ℤ)) = 1 from rfl, _root_.map_one, one_mul]
  | cons p L ih =>
    obtain ⟨x, b⟩ := p
    rw [mk_cons, _root_.map_mul, ← mul_assoc]
    by_cases hx : x = t
    · subst hx
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [_root_.map_inv, toSplit_of_self, ← _root_.map_inv, ← _root_.map_mul,
          show Multiplicative.ofAdd h * (Multiplicative.ofAdd 1)⁻¹ =
            Multiplicative.ofAdd (h + -1) from rfl, ih]
        simp [rewriteAux, expSumList, add_assoc]
      · simp only [↓reduceIte]
        rw [toSplit_of_self, ← _root_.map_mul,
          show Multiplicative.ofAdd h * Multiplicative.ofAdd 1 =
            Multiplicative.ofAdd (h + 1) from rfl, ih]
        simp [rewriteAux, expSumList, add_assoc]
    · have key : ∀ (g : Multiplicative ℤ) (w : FreeGroup (Other t × ℤ)),
          (inr g : Split t) * inl w = inl (shiftAut t g w) * inr g := by
        intro g w
        rw [inl_aut, mul_assoc _ (inr g⁻¹), ← _root_.map_mul, inv_mul_cancel, _root_.map_one,
          mul_one]
      have hrw : rewriteAux t h ((x, b) :: L) = ((⟨x, hx⟩, h), b) :: rewriteAux t h L := by
        simp [rewriteAux, hx]
      have hes : expSumList t ((x, b) :: L) = expSumList t L := by
        simp [expSumList, hx]
      rw [hrw, hes, mk_cons, _root_.map_mul]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, _root_.map_inv]
        rw [toSplit_of_ne t hx, ← _root_.map_inv, key, mul_assoc, ih, ← mul_assoc,
          ← _root_.map_mul, _root_.map_inv, shiftAut_of]
        simp
      · simp only [↓reduceIte]
        rw [toSplit_of_ne t hx, key, mul_assoc, ih, ← mul_assoc, ← _root_.map_mul, shiftAut_of]
        simp

private theorem toSplit_mk_eq (L : List (X × Bool)) :
    toSplit t (FreeGroup.mk L) = inl (FreeGroup.mk (rewriteAux t 0 L)) *
      inr (Multiplicative.ofAdd (expSumList t L)) := by
  have := toSplit_mk t 0 L
  simpa using this

/-- The left component of a word is represented by its rewriting from height zero. -/
theorem toSplit_mk_left (L : List (X × Bool)) :
    (toSplit t (FreeGroup.mk L)).left = FreeGroup.mk (rewriteAux t 0 L) := by
  rw [toSplit_mk_eq]
  simp

/-- The right component of a word records the exponent sum of the distinguished letter. -/
theorem toSplit_mk_right (L : List (X × Bool)) :
    (toSplit t (FreeGroup.mk L)).right = Multiplicative.ofAdd (expSumList t L) := by
  rw [toSplit_mk_eq]
  simp

end Splitting

section Windows

open FreeGroup SemidirectProduct

variable {X : Type*} (t : X)

/-- The indexed letters whose heights lie in the prescribed intervals. -/
abbrev Win (μ ν : Other t → ℤ) := {p : Other t × ℤ // μ p.1 ≤ p.2 ∧ p.2 ≤ ν p.1}

variable {t}

/-- Raise a letter below its upper endpoint by one level. -/
@[expose] def Win.up {μ ν : Other t → ℤ} (p : Win t μ ν) (hp : p.1.2 < ν p.1.1) : Win t μ ν :=
  ⟨(p.1.1, p.1.2 + 1), by
    have := p.2
    change μ p.1.1 ≤ p.1.2 + 1 ∧ p.1.2 + 1 ≤ ν p.1.1
    constructor <;> omega⟩

/-- The indexed letter at the chosen height for a generator. -/
@[expose] def Win.base {μ ν : Other t → ℤ} (h : Other t → ℤ)
    (hμ : ∀ x, μ x ≤ h x) (hν : ∀ x, h x ≤ ν x)
    (x : Other t) : Win t μ ν := ⟨(x, h x), hμ x, hν x⟩

section HNN

variable {μ ν : Other t → ℤ} (rI : FreeGroup (Win t μ ν))

/-- The group on the indexed letters with the indicated single relator. -/
abbrev Base := PresentedGroup ({rI} : Set (FreeGroup (Win t μ ν)))

/-- The subgroup generated by the indexed letters below their upper endpoints. -/
abbrev lowerSub : Subgroup (Base rI) :=
  Subgroup.closure {g | ∃ p : Win t μ ν, p.1.2 < ν p.1.1 ∧ g = PresentedGroup.of p}

/-- The subgroup generated by the indexed letters above their lower endpoints. -/
abbrev upperSub : Subgroup (Base rI) :=
  Subgroup.closure {g | ∃ p : Win t μ ν, μ p.1.1 < p.1.2 ∧ g = PresentedGroup.of p}

/-- Every generator below its upper endpoint belongs to the lower subgroup. -/
theorem of_mem_lowerSub (p : Win t μ ν) (hp : p.1.2 < ν p.1.1) :
    (PresentedGroup.of p : Base rI) ∈ lowerSub rI :=
  Subgroup.subset_closure ⟨p, hp, rfl⟩

end HNN

end Windows

section HNNIso

open FreeGroup SemidirectProduct

variable {X : Type*} {t : X}

variable {μ ν : Other t → ℤ} (rI : FreeGroup (Win t μ ν)) (φ : lowerSub rI ≃* upperSub rI)
  (hφ : ∀ (p : Win t μ ν) (hp : p.1.2 < ν p.1.1),
    ((φ ⟨PresentedGroup.of p, of_mem_lowerSub rI p hp⟩ : upperSub rI) : Base rI) =
      PresentedGroup.of (Win.up p hp))
  (h : Other t → ℤ) (hμ : ∀ x, μ x ≤ h x) (hν : ∀ x, h x ≤ ν x)

local notation "HNN" => HNNExtension (Base rI) (lowerSub rI) (upperSub rI) φ

include hφ in
private theorem window_step (p : Win t μ ν) (hp : p.1.2 < ν p.1.1) :
    (HNNExtension.of (PresentedGroup.of (Win.up p hp)) : HNN) =
      HNNExtension.t * HNNExtension.of (PresentedGroup.of p) * HNNExtension.t⁻¹ := by
  have := HNNExtension.equiv_eq_conj (φ := φ) ⟨PresentedGroup.of p, of_mem_lowerSub rI p hp⟩
  rw [hφ p hp] at this
  exact this

include hφ in
private theorem window (p : Win t μ ν) :
    (HNNExtension.t : HNN) ^ (p.1.2 - h p.1.1) *
      HNNExtension.of (PresentedGroup.of (Win.base h hμ hν p.1.1)) *
      (HNNExtension.t : HNN) ^ (-(p.1.2 - h p.1.1)) = HNNExtension.of (PresentedGroup.of p) := by
  obtain ⟨⟨x, i⟩, hia, hib⟩ := p
  simp only
  have key : ∀ j : ℤ, ∀ (hj : μ x ≤ j ∧ j ≤ ν x),
      (HNNExtension.t : HNN) ^ (j - h x) *
        HNNExtension.of (PresentedGroup.of (Win.base h hμ hν x)) *
        (HNNExtension.t : HNN) ^ (-(j - h x)) =
      HNNExtension.of (PresentedGroup.of (⟨(x, j), hj⟩ : Win t μ ν)) := by
    intro j
    induction j using Int.inductionOn' (b := h x) with
    | zero => intro hj; simp only [sub_self, zpow_zero, one_mul, neg_zero, mul_one]; rfl
    | succ j hj ih =>
      intro hj1
      have hj' : μ x ≤ j ∧ j ≤ ν x := by have := hμ x; constructor <;> omega
      have hjb : (⟨(x, j), hj'⟩ : Win t μ ν).1.2 < ν (⟨(x, j), hj'⟩ : Win t μ ν).1.1 := by
        simp only; omega
      have hw : (⟨(x, j + 1), hj1⟩ : Win t μ ν) = Win.up ⟨(x, j), hj'⟩ hjb := rfl
      rw [hw, window_step rI φ hφ, ← ih hj', show j + 1 - h x = (j - h x) + 1 by ring, zpow_add,
        zpow_one, neg_add, zpow_add, zpow_neg_one]
      group
    | pred j hj ih =>
      intro hj1
      have hj' : μ x ≤ j ∧ j ≤ ν x := by have := hν x; constructor <;> omega
      have hjb : (⟨(x, j - 1), hj1⟩ : Win t μ ν).1.2 < ν (⟨(x, j - 1), hj1⟩ : Win t μ ν).1.1 := by
        simp only; omega
      have hw : (⟨(x, j), hj'⟩ : Win t μ ν) = Win.up ⟨(x, j - 1), hj1⟩ hjb := by
        apply Subtype.ext
        simp [Win.up]
      have h1 := ih hj'
      rw [hw, window_step rI φ hφ] at h1
      have h2 : (HNNExtension.of (PresentedGroup.of (⟨(x, j - 1), hj1⟩ : Win t μ ν)) : HNN) =
          (HNNExtension.t : HNN)⁻¹ * (HNNExtension.t ^ (j - h x) *
            HNNExtension.of (PresentedGroup.of (Win.base h hμ hν x)) *
            HNNExtension.t ^ (-(j - h x))) * HNNExtension.t := by
        rw [h1]
        group
      rw [h2, show j - 1 - h x = (j - h x) + (-1) by ring, zpow_add, zpow_neg_one, neg_add,
        neg_neg, zpow_add, zpow_one]
      group
  exact key i ⟨hia, hib⟩

variable [DecidableEq X]

/-- Send the shift to the stable letter and indexed letters to shifted base generators. -/
@[expose] def splitToHNN : Split t →* HNN :=
  SemidirectProduct.lift
    (FreeGroup.lift fun q => (HNNExtension.t : HNN) ^ (q.2 - h q.1) *
      HNNExtension.of (PresentedGroup.of (Win.base h hμ hν q.1)) *
      (HNNExtension.t : HNN) ^ (-(q.2 - h q.1)))
    (zpowersHom HNN HNNExtension.t)
    (fun k => by
      apply FreeGroup.ext_hom
      rintro ⟨x, j⟩
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, shiftAut_of, lift_apply_of,
        MulAut.conj_apply, zpowersHom_apply]
      rw [show j + Multiplicative.toAdd k - h x = Multiplicative.toAdd k + (j - h x) by ring,
        zpow_add, neg_add, zpow_add]
      group)

omit [DecidableEq X] in
include hφ in
private theorem splitToHNN_inl_map (w : FreeGroup (Win t μ ν)) :
    splitToHNN rI φ h hμ hν (inl (FreeGroup.map Subtype.val w)) =
      HNNExtension.of (PresentedGroup.mk _ w) := by
  have : (splitToHNN rI φ h hμ hν).comp (inl.comp (FreeGroup.map Subtype.val)) =
      HNNExtension.of.comp (PresentedGroup.mk _) := by
    apply FreeGroup.ext_hom
    intro p
    simp only [MonoidHom.comp_apply, FreeGroup.map.of, splitToHNN, lift_inl, lift_apply_of]
    exact window rI φ hφ h hμ hν p
  exact congrArg (fun F => F w) this

variable (r : FreeGroup X) (hr : (toSplit t r).right = 1)
  (hrI : FreeGroup.map Subtype.val rI = (toSplit t r).left)

include hφ hr hrI in
/-- The homomorphism to the HNN extension induced by the splitting of the generators. -/
@[expose] def presentedToHNN : PresentedGroup ({r} : Set (FreeGroup X)) →* HNN :=
  PresentedGroup.toGroup (f := fun x => splitToHNN rI φ h hμ hν (toSplit t (FreeGroup.of x))) (by
    intro r₀ hr₀
    rw [Set.mem_singleton_iff.mp hr₀]
    have : FreeGroup.lift (fun x => splitToHNN rI φ h hμ hν (toSplit t (FreeGroup.of x))) =
        (splitToHNN rI φ h hμ hν).comp (toSplit t) := FreeGroup.ext_hom _ _ (fun _ => by simp)
    rw [this, MonoidHom.comp_apply, toSplit_rel t r hr, ← hrI,
      splitToHNN_inl_map rI φ hφ h hμ hν, PresentedGroup.one_of_mem (Set.mem_singleton _),
      _root_.map_one])

-- Send each letter of the height interval to the corresponding conjugate.
include hr hrI in
@[expose] def baseToPresented : Base rI →* PresentedGroup ({r} : Set (FreeGroup X)) :=
  PresentedGroup.toGroup
    (f := fun p => PresentedGroup.mk _ (ofSplit t (inl (FreeGroup.of p.1)))) (by
    intro r₀ hr₀
    rw [Set.mem_singleton_iff.mp hr₀]
    have : FreeGroup.lift (fun p : Win t μ ν =>
          PresentedGroup.mk ({r} : Set (FreeGroup X)) (ofSplit t (inl (FreeGroup.of p.1)))) =
        ((PresentedGroup.mk _).comp ((ofSplit t).comp inl)).comp
          (FreeGroup.map Subtype.val) := FreeGroup.ext_hom _ _ (fun _ => by simp)
    rw [this, MonoidHom.comp_apply, hrI, MonoidHom.comp_apply, MonoidHom.comp_apply,
      ← toSplit_rel t r hr, ofSplit_toSplit_apply, PresentedGroup.one_of_mem (Set.mem_singleton _)])

-- Evaluation of the base homomorphism on a generator of the interval.
theorem baseToPresented_of (p : Win t μ ν) :
    baseToPresented rI r hr hrI (PresentedGroup.of p) =
      PresentedGroup.mk _ (FreeGroup.of t ^ p.1.2 * FreeGroup.of p.1.1.1 *
        (FreeGroup.of t ^ p.1.2)⁻¹) := by
  rw [baseToPresented, PresentedGroup.toGroup.of, ofSplit_inl_of]

include hφ in
private theorem baseToPresented_conj (g : Base rI) (hg : g ∈ lowerSub rI) :
    PresentedGroup.mk ({r} : Set (FreeGroup X)) (FreeGroup.of t) * baseToPresented rI r hr hrI g =
      baseToPresented rI r hr hrI (φ ⟨g, hg⟩ : Base rI) *
        PresentedGroup.mk ({r} : Set (FreeGroup X)) (FreeGroup.of t) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨p, hp, rfl⟩ := hg
    rw [hφ p hp, baseToPresented_of, baseToPresented_of]
    simp only [Win.up, _root_.map_mul, _root_.map_inv, map_zpow]
    rw [zpow_add, zpow_one]
    group
  | one =>
    have : φ ⟨1, Subgroup.one_mem _⟩ = 1 := map_one φ
    rw [this]
    simp
  | mul g h hg hh ihg ihh =>
    have : φ ⟨g * h, Subgroup.mul_mem _ hg hh⟩ = φ ⟨g, hg⟩ * φ ⟨h, hh⟩ :=
      map_mul φ ⟨g, hg⟩ ⟨h, hh⟩
    rw [this, Subgroup.coe_mul, _root_.map_mul, _root_.map_mul, ← mul_assoc, ihg, mul_assoc, ihh,
      ← mul_assoc]
  | inv g hg ihg =>
    have : φ ⟨g⁻¹, Subgroup.inv_mem _ hg⟩ = (φ ⟨g, hg⟩)⁻¹ := map_inv φ ⟨g, hg⟩
    rw [this, Subgroup.coe_inv, _root_.map_inv, _root_.map_inv]
    have h' : baseToPresented rI r hr hrI (φ ⟨g, hg⟩ : Base rI) =
        PresentedGroup.mk ({r} : Set (FreeGroup X)) (FreeGroup.of t) *
          baseToPresented rI r hr hrI g *
          (PresentedGroup.mk ({r} : Set (FreeGroup X)) (FreeGroup.of t))⁻¹ := by
      rw [ihg]
      group
    rw [h']
    group

include hφ in
/-- The map sending the stable letter to the distinguished generator. -/
@[expose] def hnnToPresented : HNN →* PresentedGroup ({r} : Set (FreeGroup X)) :=
  HNNExtension.lift (baseToPresented rI r hr hrI)
    (PresentedGroup.mk ({r} : Set (FreeGroup X)) (FreeGroup.of t))
    (by exact fun g => baseToPresented_conj rI φ hφ r hr hrI g.1 g.2)

/-- The HNN presentation for a rewritten relator with a compatible shift at exponent sum zero. -/
@[expose] def magnusHNNEquiv : PresentedGroup ({r} : Set (FreeGroup X)) ≃* HNN where
  toFun := presentedToHNN rI φ hφ h hμ hν r hr hrI
  invFun := hnnToPresented rI φ hφ r hr hrI
  left_inv g := by
    have : (hnnToPresented rI φ hφ r hr hrI).comp (presentedToHNN rI φ hφ h hμ hν r hr hrI) =
        MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro x
      simp only [MonoidHom.comp_apply, presentedToHNN, PresentedGroup.toGroup.of,
        MonoidHom.id_apply]
      by_cases hx : x = t
      · subst hx
        rw [toSplit_of_self, splitToHNN, lift_inr, zpowersHom_apply, toAdd_ofAdd, zpow_one,
          hnnToPresented, HNNExtension.lift_t]
        rfl
      · rw [toSplit_of_ne t hx, splitToHNN, lift_inl, FreeGroup.lift_apply_of]
        simp only [_root_.map_mul, map_zpow, hnnToPresented, HNNExtension.lift_t,
          HNNExtension.lift_of, baseToPresented_of, _root_.map_inv, Win.base]
        change PresentedGroup.mk _ (FreeGroup.of t) ^ (0 - h ⟨x, hx⟩) *
            (PresentedGroup.mk _ (FreeGroup.of t) ^ h ⟨x, hx⟩ *
              PresentedGroup.mk _ (FreeGroup.of x) *
              (PresentedGroup.mk _ (FreeGroup.of t) ^ h ⟨x, hx⟩)⁻¹) *
            PresentedGroup.mk _ (FreeGroup.of t) ^ (-(0 - h ⟨x, hx⟩)) =
          PresentedGroup.mk ({r} : Set (FreeGroup X)) (FreeGroup.of x)
        group
    exact congrArg (fun F => F g) this
  right_inv g := by
    have : (presentedToHNN rI φ hφ h hμ hν r hr hrI).comp (hnnToPresented rI φ hφ r hr hrI) =
        MonoidHom.id _ := by
      apply HNNExtension.hom_ext
      · apply PresentedGroup.ext
        intro p
        simp only [MonoidHom.comp_apply, hnnToPresented, HNNExtension.lift_of, baseToPresented_of,
          MonoidHom.id_apply]
        rw [← window rI φ hφ h hμ hν p]
        simp only [_root_.map_mul, _root_.map_inv, map_zpow, presentedToHNN]
        rw [show PresentedGroup.mk ({r} : Set (FreeGroup X)) (FreeGroup.of t) =
          PresentedGroup.of t from rfl, show PresentedGroup.mk ({r} : Set (FreeGroup X))
          (FreeGroup.of p.1.1.1) = PresentedGroup.of p.1.1.1 from rfl,
          PresentedGroup.toGroup.of, PresentedGroup.toGroup.of, toSplit_of_self,
          toSplit_of_ne t p.1.1.2]
        simp only [splitToHNN, lift_inr, lift_inl, zpowersHom_apply, toAdd_ofAdd, zpow_one,
          FreeGroup.lift_apply_of]
        group
      · simp only [MonoidHom.comp_apply, hnnToPresented, HNNExtension.lift_t, MonoidHom.id_apply]
        rw [show PresentedGroup.mk ({r} : Set (FreeGroup X)) (FreeGroup.of t) =
          PresentedGroup.of t from rfl, presentedToHNN, PresentedGroup.toGroup.of, toSplit_of_self]
        simp [splitToHNN]
    exact congrArg (fun F => F g) this
  map_mul' := (presentedToHNN rI φ hφ h hμ hν r hr hrI).map_mul

end HNNIso

section

open FreeGroup

variable {X : Type*} [DecidableEq X] (t : X)

private theorem rewriteAux_append (h : ℤ) (L₁ L₂ : List (X × Bool)) :
    rewriteAux t h (L₁ ++ L₂) = rewriteAux t h L₁ ++ rewriteAux t (h + expSumList t L₁) L₂ := by
  induction L₁ generalizing h with
  | nil => simp [rewriteAux, expSumList]
  | cons p L ih =>
    obtain ⟨x, b⟩ := p
    by_cases hx : x = t
    · subst hx
      simp only [List.cons_append, rewriteAux, dite_true, expSumList, ite_true, ih]
      congr 2
      ring
    · simp only [List.cons_append, rewriteAux, hx, dite_false, expSumList, ite_false, zero_add,
        ih, List.cons_append]

private theorem rewriteAux_head_t (b : Bool) (L : List (X × Bool)) (hL : IsReduced ((t, b) :: L))
    (h : ℤ) (q : (Other t × ℤ) × Bool) (hq : q ∈ (rewriteAux t h ((t, b) :: L)).head?) :
    (b = true → h < q.1.2) ∧ (b = false → q.1.2 < h) := by
  induction L generalizing h b with
  | nil => simp [rewriteAux] at hq
  | cons p L ih =>
    obtain ⟨x, c⟩ := p
    simp only [rewriteAux, dite_true] at hq
    by_cases hx : x = t
    · subst hx
      have hbc : b = c := (isReduced_cons_cons.mp hL).1 rfl
      subst hbc
      have := ih b (isReduced_cons_cons.mp hL).2 _ hq
      cases b <;> simp_all <;> omega
    · simp only [hx, dite_false, List.head?_cons, Option.mem_def,
        Option.some.injEq] at hq
      subst hq
      cases b <;> simp

private theorem isReduced_rewriteAux (L : List (X × Bool)) (hL : IsReduced L) (h : ℤ) :
    IsReduced (rewriteAux t h L) := by
  induction L generalizing h with
  | nil => simp [rewriteAux]
  | cons p L ih =>
    obtain ⟨x, b⟩ := p
    have hL' : IsReduced L := hL.tail
    by_cases hx : x = t
    · subst hx
      simp only [rewriteAux, dite_true]
      exact ih hL' _
    · simp only [rewriteAux, hx, dite_false]
      unfold FreeGroup.IsReduced
      rw [List.isChain_cons]
      refine ⟨fun q hq => ?_, ih hL' h⟩
      intro hxq
      rcases L with _ | ⟨⟨y, c⟩, L⟩
      · simp [rewriteAux] at hq
      · by_cases hy : y = t
        · rw [hy] at hL' hq
          have := rewriteAux_head_t t c L hL' h q hq
          have hh : q.1.2 = h := by
            have := congrArg Prod.snd hxq
            simpa using this.symm
          rw [hh] at this
          cases c <;> simp at this
        · simp only [rewriteAux, hy, dite_false, List.head?_cons, Option.mem_def,
            Option.some.injEq] at hq
          subst hq
          have hxy : x = y := by
            have := congrArg (fun p => (p.1 : X)) hxq
            simpa using this
          exact (isReduced_cons_cons.mp hL).1 hxy

-- A word whose square is reduced is cyclically reduced.
theorem isCyclicallyReduced_of_isReduced_append_self {α : Type*} {L : List (α × Bool)}
    (h : IsReduced (L ++ L)) : IsCyclicallyReduced L := by
  unfold FreeGroup.IsReduced at h
  rw [List.isChain_append] at h
  obtain ⟨h1, -, h3⟩ := h
  exact ⟨h1, fun a ha b hb => h3 a ha b hb⟩

-- The square of a cyclically reduced word is reduced.
theorem isReduced_append_self {α : Type*} {L : List (α × Bool)}
    (h : IsCyclicallyReduced L) :
    IsReduced (L ++ L) := by
  have := (IsCyclicallyReduced.flatten_replicate h 2).isReduced
  simpa using this

/-- Rewriting at exponent sum zero preserves cyclic reduction. -/
theorem isCyclicallyReduced_rewriteAux (L : List (X × Bool)) (hL : IsCyclicallyReduced L)
    (hσ : expSumList t L = 0) : IsCyclicallyReduced (rewriteAux t 0 L) := by
  apply isCyclicallyReduced_of_isReduced_append_self
  have := isReduced_rewriteAux t (L ++ L) (isReduced_append_self hL) 0
  rwa [rewriteAux_append, hσ, zero_add] at this

private theorem all_t_of_rewriteAux_eq_nil
    (L : List (X × Bool)) (h : ℤ) (hL : rewriteAux t h L = []) :
    ∀ p ∈ L, p.1 = t := by
  induction L generalizing h with
  | nil => simp
  | cons p L ih =>
    obtain ⟨x, b⟩ := p
    by_cases hx : x = t
    · subst hx
      simp only [rewriteAux, dite_true] at hL
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · rfl
      · exact ih _ hL q hq
    · simp [rewriteAux, hx] at hL

private theorem expSumList_all_t (b : Bool) (L : List (X × Bool)) (hL : IsReduced ((t, b) :: L))
    (hall : ∀ p ∈ L, p.1 = t) :
    expSumList t ((t, b) :: L) = (if b then 1 else -1) * ((L.length : ℤ) + 1) := by
  induction L with
  | nil => simp [expSumList]
  | cons p L ih =>
    obtain ⟨x, c⟩ := p
    have hx : x = t := hall _ (List.mem_cons_self)
    subst hx
    have hbc : b = c := (isReduced_cons_cons.mp hL).1 rfl
    subst hbc
    have := ih (isReduced_cons_cons.mp hL).2 (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    simp only [expSumList, ite_true] at this ⊢
    rw [this]
    simp only [List.length_cons]
    push_cast
    split_ifs <;> ring

/-- A reduced word containing the letter has a height change or nonzero exponent sum. -/
theorem exists_height_ne_or (L : List (X × Bool)) (hL : IsReduced L) (h : ℤ)
    (ht : ∃ b, (t, b) ∈ L) :
    (∃ q ∈ rewriteAux t h L, q.1.2 ≠ h) ∨ expSumList t L ≠ 0 := by
  induction L generalizing h with
  | nil => simp at ht
  | cons p L ih =>
    obtain ⟨x, b⟩ := p
    by_cases hx : x = t
    · subst hx
      -- the word starts with the letter `t`
      by_cases hnt : ∃ q ∈ rewriteAux x h ((x, b) :: L), True
      · obtain ⟨q, hq, -⟩ := hnt
        left
        -- the first rewritten letter is off the height
        obtain ⟨q₀, hq₀⟩ : ∃ q₀, (rewriteAux x h ((x, b) :: L)).head? = some q₀ := by
          rcases hlist : rewriteAux x h ((x, b) :: L) with _ | ⟨q₀, _⟩
          · rw [hlist] at hq; simp at hq
          · exact ⟨q₀, rfl⟩
        have := rewriteAux_head_t x b L hL h q₀ hq₀
        refine ⟨q₀, List.mem_of_mem_head? hq₀, ?_⟩
        cases b <;> simp at this <;> omega
      · push Not at hnt
        right
        have hnil : rewriteAux x h ((x, b) :: L) = [] := by
          rcases hlist : rewriteAux x h ((x, b) :: L) with _ | ⟨q₀, _⟩
          · rfl
          · exact absurd (hnt q₀ (by rw [hlist]; exact List.mem_cons_self)) id
        have hall := all_t_of_rewriteAux_eq_nil x _ h hnil
        rw [expSumList_all_t x b L hL (fun q hq => hall q (List.mem_cons_of_mem _ hq))]
        split_ifs <;> omega
    · have hL' : IsReduced L := hL.tail
      have ht' : ∃ b, (t, b) ∈ L := by
        obtain ⟨c, hc⟩ := ht
        rcases List.mem_cons.mp hc with h' | h'
        · exact absurd (congrArg Prod.fst h').symm hx
        · exact ⟨c, h'⟩
      rcases ih hL' h ht' with ⟨q, hq, hqh⟩ | hσ
      · left
        refine ⟨q, ?_, hqh⟩
        simp only [rewriteAux, hx, dite_false]
        exact List.mem_cons_of_mem _ hq
      · right
        simpa [expSumList, hx] using hσ

end

end MathlibExt.GroupTheory.Internal.Freiheitssatz.Magnus
