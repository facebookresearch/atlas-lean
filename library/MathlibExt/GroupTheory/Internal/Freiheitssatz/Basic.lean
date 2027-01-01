/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.Freiheitssatz.Magnus
import Mathlib.Tactic.Group
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# Free subsets of generators and changes of relator
-/

public section

namespace MathlibExt.GroupTheory.Internal.Freiheitssatz

open FreeGroup Magnus

universe u

section

/-- The canonical homomorphism from the free group on a subset of the generators. -/
@[expose] def subMap {Y : Type u} (r : FreeGroup Y) (P : Y → Prop) :
    FreeGroup {y // P y} →* PresentedGroup ({r} : Set (FreeGroup Y)) :=
  (PresentedGroup.mk _).comp (FreeGroup.map Subtype.val)

/-- The canonical homomorphism on the generators other than the omitted letter. -/
@[expose] def magnusMap {X : Type u} (r : FreeGroup X) (y : X) :
    FreeGroup {x // x ≠ y} →* PresentedGroup ({r} : Set (FreeGroup X)) :=
  subMap r (· ≠ y)

/-- The generators remaining after one letter is omitted freely generate their subgroup. -/
@[expose] def FS {X : Type u} (r : FreeGroup X) (y : X) : Prop := Function.Injective (magnusMap r y)

private def killY {X : Type u} [DecidableEq X] (y : X) : FreeGroup X →* FreeGroup {x // x ≠ y} :=
  FreeGroup.lift fun x => if h : x = y then 1 else FreeGroup.of ⟨x, h⟩

private theorem fs_of_killY {X : Type u} [DecidableEq X] (r : FreeGroup X) (y : X)
    (hr : killY y r = 1) : FS r y := by
  let ρ : PresentedGroup ({r} : Set (FreeGroup X)) →* FreeGroup {x // x ≠ y} :=
    PresentedGroup.toGroup (f := fun x => if h : x = y then 1 else FreeGroup.of ⟨x, h⟩) (by
      intro r₀ hr₀
      rw [Set.mem_singleton_iff.mp hr₀]
      exact hr)
  have hρ : ρ.comp (magnusMap r y) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro ⟨x, hx⟩
    simp only [magnusMap, subMap, MonoidHom.comp_apply, FreeGroup.map.of, MonoidHom.id_apply]
    change ρ (PresentedGroup.of x) = _
    simp [ρ, hx]
  intro a b hab
  have := congrArg ρ hab
  simpa [← MonoidHom.comp_apply, hρ] using this

/-- If the relator uses only the omitted letter, the remaining generators are free. -/
theorem fs_of_only {X : Type u} [DecidableEq X] (r : FreeGroup X) (y : X)
    (hr : ∀ p ∈ r.toWord, p.1 = y) : FS r y := by
  apply fs_of_killY
  rw [← FreeGroup.mk_toWord (x := r)]
  generalize r.toWord = L at hr
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨x, b⟩ := p
    have hx : x = y := hr _ (List.mem_cons_self)
    rw [show FreeGroup.mk ((x, b) :: L) = FreeGroup.mk [(x, b)] * FreeGroup.mk L from
      (FreeGroup.mul_mk (L₁ := [(x, b)]) (L₂ := L)).symm, _root_.map_mul,
      ih (fun q hq => hr q (List.mem_cons_of_mem _ hq))]
    subst hx
    cases b <;> simp [killY, FreeGroup.of]

-- Conjugating the relator does not change the presented group up to isomorphism.
@[expose] def conjEquiv {X : Type u} (r g : FreeGroup X) :
    PresentedGroup ({r} : Set (FreeGroup X)) ≃*
      PresentedGroup ({g * r * g⁻¹} : Set (FreeGroup X)) :=
  QuotientGroup.quotientMulEquivOfEq (by
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      have : g⁻¹ * (g * r * g⁻¹) * g⁻¹⁻¹ ∈ Subgroup.normalClosure ({g * r * g⁻¹} : Set _) :=
        Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure rfl) _
      simpa [mul_assoc] using this
    · apply Subgroup.normalClosure_le_normal
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure rfl) _)

/-- Conjugating the relator preserves freeness of the remaining generators. -/
theorem fs_conj_iff
    {X : Type u} (r g : FreeGroup X) (y : X) : FS (g * r * g⁻¹) y ↔ FS r y := by
  have h : magnusMap (g * r * g⁻¹) y = (conjEquiv r g : _ →* _).comp (magnusMap r y) := by
    apply FreeGroup.ext_hom
    intro x
    rfl
  unfold FS
  rw [h, MonoidHom.coe_comp]
  exact (conjEquiv r g).injective.of_comp_iff _

end

section Rotation

variable {X : Type u}

private theorem isCyclicallyReduced_rotate {p : X × Bool} {L : List (X × Bool)}
    (h : IsCyclicallyReduced (p :: L)) : IsCyclicallyReduced (L ++ [p]) := by
  obtain ⟨hred, hcyc⟩ := h
  unfold FreeGroup.IsReduced at hred
  rw [List.isChain_cons] at hred
  obtain ⟨hhead, hchain⟩ := hred
  constructor
  · unfold FreeGroup.IsReduced
    rw [List.isChain_append]
    refine ⟨hchain, List.isChain_singleton _, fun x hx y hy => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have hx' : x ∈ (p :: L).getLast? := by
      rcases L with _ | ⟨q, L⟩
      · simp at hx
      · simpa [List.getLast?_cons_cons] using hx
    exact hcyc x hx' p (by simp)
  · intro a ha b hb
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.mem_def, Option.some.injEq] at ha
    subst ha
    rcases L with _ | ⟨q, L⟩
    · simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      intro _; rfl
    · simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      intro hab
      exact hhead q (by simp) hab

variable [DecidableEq X]

-- Cyclic rotation preserves cyclic reduction and gives a conjugate word.
omit [DecidableEq X] in
theorem rotate_props (L : List (X × Bool)) (hL : IsCyclicallyReduced L) (k : ℕ) :
    IsCyclicallyReduced (L.rotate k) ∧
      ∃ g : FreeGroup X, FreeGroup.mk (L.rotate k) = g * FreeGroup.mk L * g⁻¹ := by
  induction k generalizing L with
  | zero => exact ⟨by simpa using hL, 1, by simp⟩
  | succ k ih =>
    rcases L with _ | ⟨p, L⟩
    · exact ⟨by simp, 1, by simp⟩
    · rw [List.rotate_cons_succ]
      have h1 := isCyclicallyReduced_rotate hL
      obtain ⟨h2, g, hg⟩ := ih (L ++ [p]) h1
      refine ⟨h2, g * (FreeGroup.mk [p])⁻¹, ?_⟩
      rw [hg, show FreeGroup.mk (L ++ [p]) = (FreeGroup.mk [p])⁻¹ * FreeGroup.mk (p :: L) *
        FreeGroup.mk [p] by
          rw [← FreeGroup.mul_mk, show p :: L = [p] ++ L from rfl, ← FreeGroup.mul_mk]
          group]
      group

/-- A cyclically reduced word using another letter has a cyclic shift starting with one. -/
theorem exists_conj_head_ne (r : FreeGroup X) (hr : IsCyclicallyReduced r.toWord) (t : X)
    (hx : ∃ p ∈ r.toWord, p.1 ≠ t) :
    ∃ g : FreeGroup X, IsCyclicallyReduced (g * r * g⁻¹).toWord ∧
      (g * r * g⁻¹).toWord.length = r.toWord.length ∧
      (∀ p, p ∈ (g * r * g⁻¹).toWord ↔ p ∈ r.toWord) ∧
      ∃ q ∈ (g * r * g⁻¹).toWord.head?, q.1 ≠ t := by
  obtain ⟨p, hp, hpt⟩ := hx
  obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hp
  obtain ⟨hcr, g, hg⟩ := rotate_props r.toWord hr k
  have hconj : g * r * g⁻¹ = FreeGroup.mk (r.toWord.rotate k) := by
    rw [hg, FreeGroup.mk_toWord]
  have hw : (g * r * g⁻¹).toWord = r.toWord.rotate k := by
    rw [hconj, FreeGroup.toWord_mk, hcr.isReduced.reduce_eq]
  refine ⟨g, hw ▸ hcr, by rw [hw, List.length_rotate], fun q => by rw [hw, List.mem_rotate], ?_⟩
  refine ⟨p, ?_, hpt⟩
  rw [hw, List.head?_rotate hk, List.getElem?_eq_getElem hk, hkp]
  rfl

end Rotation

/-- A generator occurs, with either sign, in the reduced word of the relator. -/
@[expose] def Occurs {X : Type u} [DecidableEq X] (r : FreeGroup X) (y : X) : Prop :=
  ∃ b, (y, b) ∈ r.toWord

/-- The Freiheitssatz for all cyclically reduced relators shorter than a given bound. -/
@[expose] def FSBelow (n : ℕ) : Prop :=
  ∀ ⦃X : Type u⦄ [DecidableEq X] (r : FreeGroup X), IsCyclicallyReduced r.toWord →
    r.toWord.length < n → ∀ y, Occurs r y → FS r y

section SubFree

variable {Y : Type u} [DecidableEq Y] (r : FreeGroup Y)

omit [DecidableEq Y] in
/-- Freeness after removing one letter implies freeness on every subset omitting it. -/
theorem subMap_injective (P : Y → Prop) (z : Y) (hz : FS r z) (hPz : ¬ P z) :
    Function.Injective (subMap r P) := by
  have hsub : ∀ y : {y // P y}, (y : Y) ≠ z := fun y hy => hPz (hy ▸ y.2)
  let ι : {y // P y} → {y // y ≠ z} := fun y => ⟨y, hsub y⟩
  have hι : Function.Injective ι := fun a b h => Subtype.ext (by
    have := congrArg Subtype.val h
    exact this)
  have : subMap r P = (magnusMap r z).comp (FreeGroup.map ι) := by
    apply FreeGroup.ext_hom
    intro y
    rfl
  rw [this, MonoidHom.coe_comp]
  exact hz.comp (FreeGroup.map_injective hι)

omit [DecidableEq Y] in
/-- The subset map has range the subgroup generated by the chosen letters. -/
theorem range_subMap (P : Y → Prop) :
    (subMap r P).range =
      Subgroup.closure {g | ∃ y : Y, P y ∧ g = PresentedGroup.of y} := by
  rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y.1, y.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨FreeGroup.of ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩

end SubFree

section HNNData

variable {X : Type u} [DecidableEq X] {t : X} {μ ν : Other t → ℤ}
  (rI : FreeGroup (Win t μ ν))

private def shiftLowUp :
    {p : Win t μ ν // p.1.2 < ν p.1.1} ≃ {p : Win t μ ν // μ p.1.1 < p.1.2} where
  toFun p := ⟨Win.up p.1 p.2, by have := p.1.2; simp only [Win.up]; omega⟩
  invFun p := ⟨⟨(p.1.1.1, p.1.1.2 - 1), by
      have := p.1.2; have := p.2
      change μ p.1.1.1 ≤ p.1.1.2 - 1 ∧ p.1.1.2 - 1 ≤ ν p.1.1.1
      constructor <;> omega⟩,
    by have := p.1.2; change p.1.1.2 - 1 < ν p.1.1.1; omega⟩
  left_inv p := by
    apply Subtype.ext; apply Subtype.ext
    simp [Win.up]
  right_inv p := by
    apply Subtype.ext; apply Subtype.ext
    simp [Win.up]

section Generic

variable (hiA : Function.Injective (subMap rI fun p : Win t μ ν => p.1.2 < ν p.1.1))
  (hiB : Function.Injective (subMap rI fun p : Win t μ ν => μ p.1.1 < p.1.2))

/-- The free basis isomorphism for the lower subgroup when its generators are free. -/
@[expose] noncomputable def lowerEquiv' :
    FreeGroup {p : Win t μ ν // p.1.2 < ν p.1.1} ≃* lowerSub rI :=
  ((subMap rI _).ofInjective hiA).trans (MulEquiv.subgroupCongr (range_subMap rI _))

private noncomputable def upperEquiv' :
    FreeGroup {p : Win t μ ν // μ p.1.1 < p.1.2} ≃* upperSub rI :=
  ((subMap rI _).ofInjective hiB).trans (MulEquiv.subgroupCongr (range_subMap rI _))

/-- The shift isomorphism when the lower and upper sets of letters freely generate. -/
noncomputable def shiftPhi' : lowerSub rI ≃* upperSub rI :=
  (lowerEquiv' rI hiA).symm.trans
    ((FreeGroup.freeGroupCongr (shiftLowUp (μ := μ) (ν := ν))).trans (upperEquiv' rI hiB))

omit [DecidableEq X] in
/-- The shift isomorphism raises each lower generator by one level. -/
theorem shiftPhi'_of (p : Win t μ ν) (hp : p.1.2 < ν p.1.1) :
    ((shiftPhi' rI hiA hiB ⟨PresentedGroup.of p, of_mem_lowerSub rI p hp⟩ :
      upperSub rI) : Base rI) = PresentedGroup.of (Win.up p hp) := by
  have h1 : (lowerEquiv' rI hiA).symm ⟨PresentedGroup.of p, of_mem_lowerSub rI p hp⟩ =
      FreeGroup.of ⟨p, hp⟩ := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  simp only [shiftPhi', MulEquiv.trans_apply, h1]
  rfl

end Generic

variable (zl zu : Win t μ ν) (hzl : FS rI zl) (hzu : FS rI zu)
  (hzl' : ¬ zl.1.2 < ν zl.1.1) (hzu' : ¬ μ zu.1.1 < zu.1.2)

/-- The shift isomorphism given freeness after deleting suitable boundary letters. -/
noncomputable def shiftPhi : lowerSub rI ≃* upperSub rI :=
  shiftPhi' rI (subMap_injective rI _ zl hzl hzl') (subMap_injective rI _ zu hzu hzu')

omit [DecidableEq X] in
/-- On generators this isomorphism raises the height by one. -/
theorem shiftPhi_of (p : Win t μ ν) (hp : p.1.2 < ν p.1.1) :
    ((shiftPhi rI zl zu hzl hzu hzl' hzu' ⟨PresentedGroup.of p, of_mem_lowerSub rI p hp⟩ :
      upperSub rI) : Base rI) = PresentedGroup.of (Win.up p hp) :=
  shiftPhi'_of rI _ _ p hp

end HNNData

section ListMinMax

/-- The minimum of zero and the listed heights. -/
@[expose] def lmin (l : List ℤ) : ℤ := l.foldr min 0

/-- The maximum of zero and the listed heights. -/
@[expose] def lmax (l : List ℤ) : ℤ := l.foldr max 0

/-- The minimum is at most zero and at most each listed height. -/
theorem lmin_le (l : List ℤ) : lmin l ≤ 0 ∧ ∀ x ∈ l, lmin l ≤ x := by
  induction l with
  | nil => simp [lmin]
  | cons a l ih =>
    simp only [lmin, List.foldr_cons] at ih ⊢
    refine ⟨le_trans (min_le_right _ _) ih.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih.2 x hx)

/-- The maximum is at least zero and at least each listed height. -/
theorem le_lmax (l : List ℤ) : 0 ≤ lmax l ∧ ∀ x ∈ l, x ≤ lmax l := by
  induction l with
  | nil => simp [lmax]
  | cons a l ih =>
    simp only [lmax, List.foldr_cons] at ih ⊢
    refine ⟨le_trans ih.1 (le_max_right _ _), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih.2 x hx) (le_max_right _ _)

/-- The minimum is zero or occurs in the list. -/
theorem lmin_attained (l : List ℤ) : lmin l = 0 ∨ lmin l ∈ l := by
  induction l with
  | nil => simp [lmin]
  | cons a l ih =>
    simp only [lmin, List.foldr_cons] at ih ⊢
    rcases min_choice a (l.foldr min 0) with h | h
    · rw [h]; right; exact List.mem_cons_self
    · rw [h]
      rcases ih with h' | h'
      · left; exact h'
      · right; exact List.mem_cons_of_mem _ h'

/-- The maximum is zero or occurs in the list. -/
theorem lmax_attained (l : List ℤ) : lmax l = 0 ∨ lmax l ∈ l := by
  induction l with
  | nil => simp [lmax]
  | cons a l ih =>
    simp only [lmax, List.foldr_cons] at ih ⊢
    rcases max_choice a (l.foldr max 0) with h | h
    · rw [h]; right; exact List.mem_cons_self
    · rw [h]
      rcases ih with h' | h'
      · left; exact h'
      · right; exact List.mem_cons_of_mem _ h'

end ListMinMax

section MapReduced

variable {α β : Type*} (f : α → β) (hf : Function.Injective f)

-- An injective relabelling preserves and reflects reduction of words.
include hf in
theorem isReduced_map_iff (L : List (α × Bool)) :
    IsReduced (L.map fun p => (f p.1, p.2)) ↔ IsReduced L := by
  unfold FreeGroup.IsReduced
  rw [List.isChain_map]
  constructor
  · intro h
    exact h.imp fun a b hab hab' => hab (by rw [hab'])
  · intro h
    exact h.imp fun a b hab hab' => hab (hf hab')

include hf in
/-- An injective renaming preserves and reflects cyclic reduction. -/
theorem isCyclicallyReduced_map_iff (L : List (α × Bool)) :
    IsCyclicallyReduced (L.map fun p => (f p.1, p.2)) ↔ IsCyclicallyReduced L := by
  rw [isCyclicallyReduced_iff, isCyclicallyReduced_iff, isReduced_map_iff f hf]
  apply and_congr_right
  intro _
  constructor
  · intro h a ha b hb hab
    have ha' : (f a.1, a.2) ∈ (L.map fun p => (f p.1, p.2)).getLast? := by
      rw [List.getLast?_map]
      exact Option.mem_map_of_mem _ ha
    have hb' : (f b.1, b.2) ∈ (L.map fun p => (f p.1, p.2)).head? := by
      rw [List.head?_map]
      exact Option.mem_map_of_mem _ hb
    exact h _ ha' _ hb' (by simp [hab])
  · intro h a ha b hb hab
    rw [List.getLast?_map] at ha
    rw [List.head?_map] at hb
    obtain ⟨a', ha', rfl⟩ := Option.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Option.mem_map.mp hb
    exact h a' ha' b' hb' (hf (by simpa using hab))

end MapReduced

section ExpSum

variable {Y : Type*} [DecidableEq Y]

/-- The exponent sum of a chosen generator as a homomorphism to the integers. -/
@[expose] def expSumHom (a : Y) : FreeGroup Y →* Multiplicative ℤ :=
  FreeGroup.lift fun b => if b = a then Multiplicative.ofAdd 1 else 1

/-- The second component of the splitting is the exponent sum homomorphism. -/
theorem toSplit_right_eq (t : Y) (w : FreeGroup Y) : (toSplit t w).right = expSumHom t w := by
  have : (SemidirectProduct.rightHom).comp (toSplit t) = expSumHom t := by
    apply FreeGroup.ext_hom
    intro b
    by_cases hb : b = t
    · subst hb
      simp [toSplit_of_self, expSumHom]
    · simp [toSplit_of_ne t hb, expSumHom, hb]
  exact congrArg (fun F => F w) this

/-- The exponent sum is invariant under conjugation. -/
theorem expSumHom_conj (a : Y) (g w : FreeGroup Y) :
    expSumHom a (g * w * g⁻¹) = expSumHom a w := by
  rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, mul_comm (expSumHom a g), mul_assoc,
    mul_inv_cancel, mul_one]

private theorem expSumHom_mk_of_notMem (a : Y) (L : List (Y × Bool)) (h : ∀ p ∈ L, p.1 ≠ a) :
    expSumHom a (FreeGroup.mk L) = 1 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨b, c⟩ := p
    rw [show FreeGroup.mk ((b, c) :: L) = FreeGroup.mk [(b, c)] * FreeGroup.mk L from
      (FreeGroup.mul_mk (L₁ := [(b, c)]) (L₂ := L)).symm, _root_.map_mul,
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    have hb : b ≠ a := h _ List.mem_cons_self
    cases c <;> simp [expSumHom, hb]

/-- A nonzero exponent sum implies occurrence in the reduced word. -/
theorem occurs_of_expSumHom_ne (a : Y) (w : FreeGroup Y) (h : expSumHom a w ≠ 1) :
    Occurs w a := by
  by_contra hno
  apply h
  rw [← FreeGroup.mk_toWord (x := w)]
  refine expSumHom_mk_of_notMem a _ fun p hp hpa => hno ⟨p.2, ?_⟩
  rw [← hpa]
  exact hp

end ExpSum

section CycRed

variable {Y : Type*} [DecidableEq Y]

/-- Every word is conjugate to a cyclically reduced sublist of its reduced word. -/
theorem exists_cyclicallyReduced_conj (w : FreeGroup Y) :
    ∃ v c : FreeGroup Y, IsCyclicallyReduced v.toWord ∧ w = c * v * c⁻¹ ∧
      v.toWord.Sublist w.toWord := by
  set L := w.toWord
  set R := FreeGroup.reduceCyclically L
  set C := FreeGroup.reduceCyclically.conjugator L
  have hR : IsCyclicallyReduced R :=
    FreeGroup.reduceCyclically.isCyclicallyReduced isReduced_toWord
  have hL : C ++ R ++ FreeGroup.invRev C = L :=
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically L
  refine ⟨FreeGroup.mk R, FreeGroup.mk C, ?_, ?_, ?_⟩
  · rwa [FreeGroup.toWord_mk, hR.isReduced.reduce_eq]
  · have : w = FreeGroup.mk L := FreeGroup.mk_toWord.symm
    rw [this, ← hL, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  · rw [FreeGroup.toWord_mk, hR.isReduced.reduce_eq, ← hL]
    exact (List.sublist_append_right C R).trans (List.sublist_append_left _ _)

end CycRed

section PowList

variable {Y : Type*}

-- The word for an integral power of a generator, with the sign encoded in each letter.
@[expose]
def powList (a : Y) (k : ℤ) : List (Y × Bool) := List.replicate k.natAbs (a, decide (0 < k))

private theorem mk_replicate (p : Y × Bool) (n : ℕ) :
    FreeGroup.mk (List.replicate n p) = (FreeGroup.mk [p]) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, show FreeGroup.mk (p :: List.replicate n p) =
      FreeGroup.mk [p] * FreeGroup.mk (List.replicate n p) from
        (FreeGroup.mul_mk (L₁ := [p]) (L₂ := _)).symm, ih, pow_succ']

-- The power word evaluates to the corresponding integral power.
theorem mk_powList (a : Y) (k : ℤ) : FreeGroup.mk (powList a k) = FreeGroup.of a ^ k := by
  rw [powList, mk_replicate]
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : decide (0 < (n : ℤ)) = true := by simp; omega
      rw [this, Int.natAbs_natCast, zpow_natCast]
      rfl
  · have : decide (0 < k) = false := by simp; omega
    rw [this]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    have hk' : k = -(n : ℤ) := by omega
    subst hk'
    rw [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast,
      show FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ by
        simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev], inv_pow]

end PowList

section Psi

variable {X : Type*} [DecidableEq X] (x y : X) (α β : ℤ)

/-- For distinct letters, replace one by a new power and append a correction to the other. -/
@[expose] def psiGen (w : X) : FreeGroup (Option X) :=
  if w = x then FreeGroup.of none ^ β
  else if w = y then FreeGroup.of (some y) * FreeGroup.of none ^ (-α) else FreeGroup.of (some w)

/-- The substitution homomorphism into the free group with one new generator. -/
@[expose] def psi : FreeGroup X →* FreeGroup (Option X) := FreeGroup.lift (psiGen x y α β)

private def psiImg (p : X × Bool) : List (Option X × Bool) :=
  if p.1 = x then (if p.2 then powList none β else powList none (-β))
  else if p.1 = y then
    (if p.2 then (some y, true) :: powList none (-α) else powList none α ++ [(some y, false)])
  else [(some p.1, p.2)]

private theorem mk_psiImg (p : X × Bool) :
    FreeGroup.mk (psiImg x y α β p) =
      if p.2 then psiGen x y α β p.1 else (psiGen x y α β p.1)⁻¹ := by
  obtain ⟨w, b⟩ := p
  simp only [psiImg, psiGen]
  by_cases hx : w = x
  · cases b <;> simp [hx, mk_powList, zpow_neg]
  · by_cases hy : w = y
    · subst hy
      cases b
      · simp only [hx, ite_false, ite_true, Bool.false_eq_true]
        rw [← FreeGroup.mul_mk, mk_powList, mul_inv_rev, zpow_neg, inv_inv]
        simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      · simp only [hx, ite_false, ite_true]
        rw [show ((some w, true) :: powList none (-α)) = [(some w, true)] ++ powList none (-α)
          from rfl, ← FreeGroup.mul_mk, mk_powList]
        rfl
    · cases b <;> simp [hx, hy, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

private theorem psi_mk (L : List (X × Bool)) :
    psi x y α β (FreeGroup.mk L) = FreeGroup.mk (L.flatMap (psiImg x y α β)) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [show FreeGroup.mk (p :: L) = FreeGroup.mk [p] * FreeGroup.mk L from
      (FreeGroup.mul_mk (L₁ := [p]) (L₂ := L)).symm, _root_.map_mul, ih, List.flatMap_cons,
      ← FreeGroup.mul_mk, mk_psiImg]
    congr 1
    obtain ⟨w, b⟩ := p
    cases b
    · simp [psi]
    · change psi x y α β (FreeGroup.of w) = _
      simp [psi]

private theorem countP_psiImg (L : List (X × Bool)) :
    (L.flatMap (psiImg x y α β)).countP (fun p => p.1 ≠ none) = L.countP (fun p => p.1 ≠ x) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_cons]
    obtain ⟨w, b⟩ := p
    by_cases hx : w = x
    · subst hx
      cases b <;> simp [psiImg, powList, List.countP_replicate]
    · by_cases hy : w = y
      · subst hy
        cases b <;> simp [psiImg, powList, List.countP_replicate, hx, List.countP_append] <;> omega
      · cases b <;> simp [psiImg, hx, hy] <;> omega

/-- For distinct letters, the new exponent sum is the weighted difference of the two original
sums. -/
theorem expSumHom_none_psi (hxy : x ≠ y) (w : FreeGroup X) :
    expSumHom none (psi x y α β w) = (expSumHom x w) ^ β * (expSumHom y w) ^ (-α) := by
  have : (expSumHom none).comp (psi x y α β) =
      (zpowGroupHom β).comp (expSumHom x) * (zpowGroupHom (-α)).comp (expSumHom y) := by
    apply FreeGroup.ext_hom
    intro b
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, psi, lift_apply_of, psiGen,
      zpowGroupHom_apply]
    by_cases hb : b = x
    · subst hb
      simp [expSumHom, hxy, ← ofAdd_zsmul]
    · by_cases hb' : b = y
      · subst hb'
        simp [expSumHom, hb, ← ofAdd_zsmul]
      · simp [expSumHom, hb, hb']
  exact congrArg (fun F => F w) this

/-- The substitution preserves the exponent sum of the second of two distinct letters. -/
theorem expSumHom_some_psi (hxy : x ≠ y) (w : FreeGroup X) :
    expSumHom (some y) (psi x y α β w) = expSumHom y w := by
  have : (expSumHom (some y)).comp (psi x y α β) = expSumHom y := by
    apply FreeGroup.ext_hom
    intro b
    simp only [MonoidHom.comp_apply, psi, lift_apply_of, psiGen]
    by_cases hb : b = x
    · subst hb
      simp [expSumHom, hxy]
    · by_cases hb' : b = y
      · subst hb'
        simp [expSumHom, hb]
      · simp [expSumHom, hb, hb']
  exact congrArg (fun F => F w) this

end Psi

section RewritingLength

variable {X : Type u} [DecidableEq X] (x y : X) (α β : ℤ)

-- Only the nondistinguished letters contribute to the length after rewriting.
theorem length_rewriteAux_eq_countP {Y : Type*} [DecidableEq Y] (t : Y) (h : ℤ)
    (L : List (Y × Bool)) :
    (rewriteAux t h L).length = L.countP (fun p => p.1 ≠ t) := by
  induction L generalizing h with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨w, b⟩ := p
    by_cases hw : w = t
    · subst hw
      simp [rewriteAux, ih]
    · simp [rewriteAux, hw, ih]

-- Omitting a letter that occurs strictly decreases the length.
theorem countP_ne_lt {Y : Type*} [DecidableEq Y] (a : Y) (L : List (Y × Bool))
    (h : ∃ c, (a, c) ∈ L) : L.countP (fun p => p.1 ≠ a) < L.length := by
  induction L with
  | nil => simp at h
  | cons p L ih =>
    obtain ⟨c, hc⟩ := h
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp only [List.countP_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ite_false, add_zero, List.length_cons]
      exact Nat.lt_succ_of_le (List.countP_le_length)
    · have := ih ⟨c, hc'⟩
      simp only [List.countP_cons, List.length_cons]
      split_ifs <;> omega

/-- If the replaced letter occurs in the relator, rewriting any reduced sublist of the substituted
relator's reduced word gives a word shorter than the relator. -/
theorem shorter_rewriting (r : FreeGroup X) (v : FreeGroup (Option X)) (hx : Occurs r x)
    (hsub : v.toWord.Sublist (psi x y α β r).toWord) (n : ℕ) (hlen : r.toWord.length = n) :
    (rewriteAux (none : Option X) 0 v.toWord).length < n := by
  rw [length_rewriteAux_eq_countP]
  have h3 := hsub.countP_le (p := fun p : Option X × Bool => decide (p.1 ≠ none))
  have hraw : (psi x y α β r).toWord.Sublist (r.toWord.flatMap (psiImg x y α β)) := by
    have : psi x y α β r = FreeGroup.mk (r.toWord.flatMap (psiImg x y α β)) := by
      conv_lhs => rw [← FreeGroup.mk_toWord (x := r)]
      exact psi_mk x y α β _
    rw [this, FreeGroup.toWord_mk]
    exact FreeGroup.Red.sublist FreeGroup.reduce.red
  have h4 := hraw.countP_le (p := fun p : Option X × Bool => decide (p.1 ≠ none))
  have h5 := countP_psiImg x y α β r.toWord
  have h6 := countP_ne_lt x r.toWord hx
  omega

end RewritingLength

end MathlibExt.GroupTheory.Internal.Freiheitssatz
