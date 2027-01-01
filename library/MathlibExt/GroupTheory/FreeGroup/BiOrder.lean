/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Orderability
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.Chain
import Mathlib.Order.Extension.Well
import Mathlib.Order.PiLex
import Mathlib.Tactic.Ring

/-!
# A two-sided order on a free group

Every free group has a linear order invariant under multiplication on both sides. The order
compares coefficients indexed by words with distinct consecutive letters, giving priority to
shorter words.

## References

* [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
  (§2, p. 389, use of free-group orderability)][hollandMeklerShelah1985].
-/

namespace MathlibExt.GroupTheory.FreeGroupBiOrder

private abbrev Alt {X : Type*} (u : List X) := u.IsChain (· ≠ ·)
private abbrev Word (X : Type*) := {u : List X // Alt u}

private def poly {X : Type*} [DecidableEq X] : List (X × ℤ) → List X → ℤ
  | [], w => if w = [] then 1 else 0
  | _ :: l, [] => poly l []
  | (i, z) :: l, a :: u => poly l (a :: u) + if i = a then z * poly l u else 0

private theorem poly_nil {X : Type*} [DecidableEq X] (l : List (X × ℤ)) : poly l [] = 1 := by
  induction l with
  | nil => rfl
  | cons p _ h => cases p; exact h

private theorem poly_append {X : Type*} [DecidableEq X] (l : List (X × ℤ)) (i a : X) (z : ℤ)
    (u : List X) : poly (l ++ [(i,z)]) (u ++ [a]) =
      poly l (u ++ [a]) + if i = a then z * poly l u else 0 := by
  induction l generalizing u with
  | nil => cases u <;> simp [poly]
  | cons p l ih =>
    obtain ⟨j,k⟩ := p
    cases u with
    | nil =>
      have h := ih []
      simp only [List.nil_append, poly_nil, mul_one] at h
      simp only [List.nil_append, List.cons_append, poly, poly_nil, mul_one, h]; ac_rfl
    | cons b v =>
      have h := ih (b :: v)
      simp only [List.cons_append] at h
      simp only [List.cons_append, poly, h, ih]
      split <;> split <;> ring

private def signed {X : Type*} (l : List (X × Bool)) :=
  l.map (fun p ↦ (p.1, cond p.2 (1 : ℤ) (-1)))

private theorem poly_cancel {X : Type*} [DecidableEq X] (i : X) (z : ℤ) (t : List (X × ℤ))
    (u : List X) (hu : Alt u) : poly ((i,z) :: (i,-z) :: t) u = poly t u := by
  cases u with
  | nil => rfl
  | cons a u =>
    by_cases hi : i = a
    · subst a
      cases u with
      | nil => simp [poly]
      | cons b u =>
        have hne := (List.isChain_cons_cons.mp hu).1
        simp [poly, hne]
    · simp [poly, hi]

private theorem poly_prefix {X : Type*} [DecidableEq X] (p : List (X × ℤ))
    {s t : List (X × ℤ)} (h : ∀ u, Alt u → poly s u = poly t u) :
    ∀ u, Alt u → poly (p ++ s) u = poly (p ++ t) u := by
  induction p with
  | nil => exact h
  | cons x p ih =>
    obtain ⟨i,z⟩ := x
    rintro (_ | ⟨a,u⟩) hu
    · exact ih [] hu
    · simp only [List.cons_append, poly, ih _ hu, ih _ (List.isChain_cons.mp hu).2]

private def coeff {X : Type*} [DecidableEq X] (g : FreeGroup X) (w : Word X) : ℤ :=
  Quot.liftOn g (fun l ↦ poly (signed l) w.val) fun _ _ step ↦ by
    cases step with
    | @not p t i b =>
      have hsign : cond (!b) (1 : ℤ) (-1) = -(cond b (1 : ℤ) (-1)) := by cases b <;> rfl
      simp only [signed, List.map_append, List.map_cons, hsign]
      exact poly_prefix _ (poly_cancel i (cond b (1 : ℤ) (-1)) _) _ w.property

private def front {X : Type*} [DecidableEq X] (i : X) (f : Word X → ℤ) : Word X → ℤ
  | ⟨[], _⟩ => 0
  | ⟨a :: u, h⟩ => if i = a then f ⟨u, (List.isChain_cons.mp h).2⟩ else 0

private def advance {X : Type*} [DecidableEq X] (i : X) (z : ℤ) (f : Word X → ℤ) (w : Word X) :=
  f w + z * front i f w

private theorem advance_add {X : Type*} [DecidableEq X] (i : X) (z k : ℤ) (f : Word X → ℤ) :
    advance i z (advance i k f) = advance i (z + k) f := by
  funext ⟨u, hu⟩
  cases u with
  | nil => simp [advance, front]
  | cons a u =>
    by_cases hi : i = a
    · subst a
      cases u with
      | nil => simp [advance, front]; ring
      | cons b u => simp [advance, front, (List.isChain_cons_cons.mp hu).1]; ring
    · simp [advance, front, hi]

private theorem coeff_left {X : Type*} [DecidableEq X] (i : X) (b : Bool) (g : FreeGroup X) :
    coeff (FreeGroup.mk [(i,b)] * g) = advance i (cond b (1 : ℤ) (-1)) (coeff g) := by
  obtain ⟨l⟩ := g
  funext ⟨w, hw⟩
  change poly ((i, cond b (1 : ℤ) (-1)) :: signed l) w =
    advance i (cond b (1 : ℤ) (-1)) (coeff (FreeGroup.mk l)) ⟨w, hw⟩
  cases w with
  | nil => simp [advance, front, poly, coeff, poly_nil]
  | cons a u => by_cases he : i = a <;> simp [advance, front, poly, he, coeff]

private theorem coeff_left_zpow {X : Type*} [DecidableEq X] (i : X) (z : ℤ) (g : FreeGroup X) :
    coeff (FreeGroup.of i ^ z * g) = advance i z (coeff g) := by
  induction z using Int.induction_on with
  | zero => funext w; simp [advance]
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, mul_assoc, ← FreeGroup.mk_eq_of, coeff_left,
      FreeGroup.mk_eq_of, ih, advance_add]
    rfl
  | pred n ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, mul_assoc, ← FreeGroup.mk_eq_inv_of, coeff_left,
      ih, advance_add]
    rfl

private theorem coeff_right {X : Type*} [DecidableEq X] (i a : X) (b : Bool) (g : FreeGroup X)
    (u : List X) (hu : Alt (u ++ [a])) :
    coeff (g * FreeGroup.mk [(i,b)]) ⟨u ++ [a],hu⟩ = coeff g ⟨u ++ [a],hu⟩ +
      if i = a then cond b (1 : ℤ) (-1) * coeff g ⟨u, by simpa using hu.dropLast⟩ else 0 := by
  obtain ⟨l⟩ := g
  change poly (signed (l ++ [(i,b)])) (u ++ [a]) = _
  simp only [signed, List.map_append, List.map_cons, List.map_nil, poly_append, coeff]

private theorem coeff_nil {X : Type*} [DecidableEq X] (g : FreeGroup X) (h : Alt ([] : List X)) :
    coeff g ⟨[], h⟩ = 1 := by
  obtain ⟨l⟩ := g
  exact poly_nil (signed l)

private def syll {X : Type*} : List (X × ℤ) → FreeGroup X
  | [] => 1
  | (i,z) :: l => FreeGroup.of i ^ z * syll l

private def HasSyllables {X : Type*} (g : FreeGroup X) : Prop :=
  ∃ l : List (X × ℤ), Alt (l.map Prod.fst) ∧ (∀ p ∈ l, p.2 ≠ 0) ∧ syll l = g

private theorem syll_prepend {X : Type*} {g : FreeGroup X} (hg : HasSyllables g) (i : X)
    {z : ℤ} (hz : z ≠ 0) : HasSyllables (FreeGroup.of i ^ z * g) := by
  obtain ⟨l, hl, hn, rfl⟩ := hg
  cases l with
  | nil => exact ⟨[(i,z)], List.isChain_singleton _, by simpa, rfl⟩
  | cons p l =>
    obtain ⟨j,k⟩ := p
    by_cases h : i = j
    · subst j
      have he : FreeGroup.of i ^ z * syll ((i,k) :: l) = FreeGroup.of i ^ (z+k) * syll l := by
        simp only [syll, zpow_add, mul_assoc]
      by_cases hzk : z + k = 0
      · exact ⟨l, (List.isChain_cons.mp hl).2, fun p hp ↦ hn p (List.mem_cons_of_mem _ hp),
          by rw [he, hzk, zpow_zero, one_mul]⟩
      · exact ⟨(i,z+k) :: l, hl, List.forall_mem_cons.mpr
            ⟨hzk, fun p hp ↦ hn p (List.mem_cons_of_mem _ hp)⟩, he.symm⟩
    · exact ⟨(i,z) :: (j,k) :: l, List.isChain_cons_cons.mpr ⟨h, hl⟩,
        List.forall_mem_cons.mpr ⟨hz, hn⟩, rfl⟩

private theorem has_syllables {X : Type*} (g : FreeGroup X) : HasSyllables g := by
  have h (w : FreeGroup X) : ∀ v, HasSyllables v → HasSyllables (w * v) := by
    induction w using FreeGroup.induction_on with
    | one => simp
    | of i => exact fun v hv ↦ by simpa using syll_prepend hv i (z := 1) one_ne_zero
    | inv_of i _ => exact fun v hv ↦ by simpa using syll_prepend hv i (z := -1) (by decide)
    | mul a b ha hb => exact fun v hv ↦ mul_assoc a b v ▸ ha (b * v) (hb v hv)
  simpa using h g 1 ⟨[], List.isChain_nil, by simp, rfl⟩

private theorem coeff_one {X : Type*} [DecidableEq X] (w : Word X) :
    coeff 1 w = if w.val = [] then 1 else 0 := rfl

private theorem above_top {X : Type*} [DecidableEq X] (l : List (X × ℤ)) (w : Word X)
    (hw : l.length < w.val.length) : coeff (syll l) w = 0 := by
  induction l generalizing w with
  | nil => exact (coeff_one w).trans (ite_eq_right (fun he ↦ by simp [he] at hw))
  | cons p l ih =>
    obtain ⟨i,z⟩ := p
    obtain ⟨u, ha⟩ := w
    cases u with
    | nil => simp at hw
    | cons a u =>
      have hl : l.length < u.length := by simpa using hw
      have h₀ := ih ⟨a::u,ha⟩ (hl.trans (Nat.lt_succ_self _))
      have h₁ := ih ⟨u,(List.isChain_cons.mp ha).2⟩ hl
      simp [syll, coeff_left_zpow, advance, front, h₀, h₁]

private theorem at_top {X : Type*} [DecidableEq X] (l : List (X × ℤ)) (ha : Alt (l.map Prod.fst)) :
    coeff (syll l) ⟨l.map Prod.fst, ha⟩ = (l.map Prod.snd).prod := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i,z⟩ := p
    have h₀ := above_top l ⟨i :: l.map Prod.fst, ha⟩ (by simp)
    simp [syll, coeff_left_zpow, advance, front, h₀, ih (List.isChain_cons.mp ha).2]

private theorem eq_one_of_coeff {X : Type*} [DecidableEq X] {g : FreeGroup X}
    (h : coeff g = coeff 1) : g = 1 := by
  obtain ⟨l, ha, hn, rfl⟩ := has_syllables g
  cases l with
  | nil => rfl
  | cons p l =>
    have ht := at_top (p::l) ha
    rw [h, coeff_one] at ht
    simp only [List.map_cons, List.cons_ne_nil, ↓reduceIte] at ht
    have hmem : (0 : ℤ) ∈ (p :: l).map Prod.snd := List.prod_eq_zero_iff.mp ht.symm
    obtain ⟨q, hq, hzero⟩ := List.mem_map.mp hmem
    exact (hn q hq hzero).elim

private theorem coeff_injective {X : Type*} [DecidableEq X] :
    Function.Injective (coeff (X := X)) := by
  have translate (g : FreeGroup X) : ∀ x y, coeff x = coeff y → coeff (g * x) = coeff (g * y) := by
    induction g using FreeGroup.induction_on with
    | one => simp
    | of i => intro x y h; rw [← FreeGroup.mk_eq_of, coeff_left, coeff_left, h]
    | inv_of i _ => intro x y h; rw [← FreeGroup.mk_eq_inv_of, coeff_left, coeff_left, h]
    | mul a b ha hb => intro x y h; simpa only [mul_assoc] using ha _ _ (hb _ _ h)
  intro x y he
  have h : coeff (x⁻¹ * y) = coeff 1 := by simpa using translate x⁻¹ y x he.symm
  exact inv_mul_eq_one.mp (eq_one_of_coeff h)

private theorem lex_shift {W : Type*} [LinearOrder W]
    {p q p' q' : W → ℤ} (h : toLex p < toLex q)
    (shift : ∀ u, (∀ v, v < u → p v = q v) → p' u - p u = q' u - q u) : toLex p' < toLex q' := by
  change ∃ u, (∀ v, v < u → p v = q v) ∧ p u < q u at h
  change ∃ u, (∀ v, v < u → p' v = q' v) ∧ p' u < q' u
  obtain ⟨u, hu, hlt⟩ := h
  refine ⟨u, fun v hv ↦ ?_, ?_⟩
  · have he := hu v hv
    have hd := shift v (fun k hk ↦ hu k (hk.trans hv))
    omega
  · have hd := shift u hu
    omega

private theorem letter_mono {X : Type*} [DecidableEq X] [LinearOrder (Word X)]
    (hlen : ∀ u v : Word X, u.val.length < v.val.length → u < v)
    (i : X) (b : Bool) {x y : FreeGroup X} (h : toLex (coeff x) < toLex (coeff y)) :
    toLex (coeff (FreeGroup.mk [(i,b)] * x)) < toLex (coeff (FreeGroup.mk [(i,b)] * y)) ∧
    toLex (coeff (x * FreeGroup.mk [(i,b)])) < toLex (coeff (y * FreeGroup.mk [(i,b)])) := by
  constructor
  · apply lex_shift h
    rintro ⟨(_ | ⟨a,u⟩),hu⟩ ht
    · simp only [coeff_nil]
    · have hs := ht ⟨u,(List.isChain_cons.mp hu).2⟩ (hlen _ _ (Nat.lt_succ_self _))
      simp only [coeff_left, advance, front, hs, add_sub_cancel_left]
  · apply lex_shift h
    rintro ⟨l, hl⟩ ht
    rcases l.eq_nil_or_concat with rfl | ⟨u, a, he⟩
    · simp only [coeff_nil]
    · rw [List.concat_eq_append] at he
      subst l
      have hs := ht ⟨u, by simpa using hl.dropLast⟩ (hlen _ _ (by simp))
      simp only [coeff_right, hs, add_sub_cancel_left]

private theorem translate_mono {X : Type*} [DecidableEq X] [LinearOrder (Word X)]
    (hlen : ∀ u v : Word X, u.val.length < v.val.length → u < v)
    (g : FreeGroup X) : ∀ x y : FreeGroup X, toLex (coeff x) < toLex (coeff y) →
    toLex (coeff (g * x)) < toLex (coeff (g * y)) ∧
    toLex (coeff (x * g)) < toLex (coeff (y * g)) := by
  induction g using FreeGroup.induction_on with
  | one => simp
  | of i => exact fun _ _ h ↦ letter_mono hlen i true h
  | inv_of i _ => exact fun _ _ h ↦ letter_mono hlen i false h
  | mul a b ha hb =>
    intro x y h
    constructor
    · simpa only [mul_assoc] using (ha _ _ (hb _ _ h).1).1
    · simpa only [mul_assoc] using (hb _ _ (ha _ _ h).2).2

/-- **Free groups have a bi-invariant linear order.** For any set of generators the free group
has a total order preserved by multiplication on either side.

Source: [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
(p. 389, start of §2)][hollandMeklerShelah1985]. -/
public theorem freeGroup_isOrderable (X : Type*) : IsOrderable (FreeGroup X) := by
  classical
  let r (u v : Word X) := u.val.length < v.val.length
  have hwf : WellFounded r := (measure fun u : Word X ↦ u.val.length).wf
  obtain ⟨s, hs, hwell⟩ := WellFounded.exists_well_order_ge r
  let wordOrder : LinearOrder (Word X) := linearOrderOfSTO s
  have wordWF : WellFoundedLT (Word X) := hwell.wf
  let f (g : FreeGroup X) := toLex (coeff g)
  have hf : Function.Injective f := toLex.injective.comp coeff_injective
  refine ⟨LinearOrder.lift' f hf, fun a b hab c ↦ ?_⟩
  change f a ≤ f b at hab
  change f (c * a) ≤ f (c * b) ∧ f (a * c) ≤ f (b * c)
  rcases hab.lt_or_eq with hlt | he
  · have h := translate_mono (fun u v hlen ↦ hs u v hlen) c a b hlt
    exact ⟨h.1.le, h.2.le⟩
  · rw [hf he]; exact ⟨le_rfl, le_rfl⟩

end MathlibExt.GroupTheory.FreeGroupBiOrder
