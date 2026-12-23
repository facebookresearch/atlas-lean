/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Nilpotent
public import MathlibExt.ModelTheory.GroupLanguage
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Elementarily equivalent finitely generated nilpotent groups

For finitely generated nilpotent groups, elementary equivalence in the first-order language of
groups does not imply isomorphism.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems,
Problem 1.26 (not read; unverified).
UnsolvedMath record UM-00700021 (`KOU-1.26`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.ModelTheory.ElementarilyEquivalentNilpotentGroupsKourovka1Problem26Wanted

open FirstOrder Language

/-- The assertion that a finitely generated nilpotent group is determined up to isomorphism by
its first-order theory in the language of groups.

Source: M. I. Kargapolov, Kourovka 1.26 (not read; unverified). -/
def elemEquivFGNilpotentGroupsIsomorphic : Prop :=
  ∀ (G H : Type) [Group G] [Group H], Group.FG G → Group.FG H → Group.IsNilpotent G →
    Group.IsNilpotent H →
      (letI := groupLanguageStructure G; letI := groupLanguageStructure H;
        groupLanguage.ElementarilyEquivalent G H) → Nonempty (G ≃* H)

open Multiplicative SemidirectProduct

private abbrev R := ZMod 25

private theorem char_eq : (25 : R) = 0 := by decide

private def twist (a : R) (z : Multiplicative ℤ) : R := 1 + 5 * a * (z.toAdd : R)

private theorem twist_mul (a : R) (z w : Multiplicative ℤ) :
    twist a (z * w) = twist a z * twist a w := by
  simp only [twist, toAdd_mul, Int.cast_add]
  linear_combination -(a ^ 2 * (z.toAdd : R) * (w.toAdd : R)) * char_eq

private theorem twist_one (a : R) : twist a 1 = 1 := by simp [twist]

private def action (a : R) : Multiplicative ℤ →* MulAut (Multiplicative R) where
  toFun z :=
    { toFun := fun x => ofAdd (twist a z * x.toAdd)
      invFun := fun x => ofAdd (twist a z⁻¹ * x.toAdd)
      left_inv := by intro x; simp [← mul_assoc, ← twist_mul, twist_one]
      right_inv := by intro x; simp [← mul_assoc, ← twist_mul, twist_one]
      map_mul' := by intro x y; simp [mul_add] }
  map_one' := by ext x; change ofAdd (twist a 1 * x.toAdd) = x; simp [twist_one]
  map_mul' := by
    intro z w
    ext x
    change ofAdd (twist a (z * w) * x.toAdd) = ofAdd (twist a z * (twist a w * x.toAdd))
    rw [twist_mul, mul_assoc]

private abbrev P (a : R) := Multiplicative R ⋊[action a] Multiplicative ℤ

variable {a b : ZMod 25}

private theorem generated (a : R) : Group.FG (P a) := by
  have h : (inl : Multiplicative R →* P a).range ⊔ (inr : Multiplicative ℤ →* P a).range = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    rw [← inl_left_mul_inr_right x]
    exact Subgroup.mul_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  rw [Group.fg_def, ← h]
  infer_instance

private def abelianProjection (a : R) : P a →* Multiplicative R × Multiplicative ℤ where
  toFun x := (ofAdd (5 * x.left.toAdd), x.right)
  map_one' := by simp
  map_mul' x y := by
    refine Prod.ext (congrArg ofAdd ?_) rfl
    change 5 * (x.left.toAdd + twist a x.right * y.left.toAdd) = 5 * x.left.toAdd + 5 * y.left.toAdd
    unfold twist
    linear_combination (a * (x.right.toAdd : R) * y.left.toAdd) * char_eq

private theorem nilpotent (a : R) : Group.IsNilpotent (P a) := by
  apply Subgroup.isNilpotent_of_ker_le_center (abelianProjection a)
  intro x hx
  change (ofAdd (5 * x.left.toAdd), x.right) = (1, 1) at hx
  have hl : 5 * x.left.toAdd = 0 := congrArg (fun p => p.1.toAdd) hx
  have hr : x.right = 1 := congrArg Prod.snd hx
  refine Subgroup.mem_center_iff.mpr fun y => SemidirectProduct.ext ?_ (mul_comm _ _)
  apply toAdd.injective
  change y.left.toAdd + twist a y.right * x.left.toAdd =
    x.left.toAdd + twist a x.right * y.left.toAdd
  rw [hr, twist_one]
  unfold twist
  linear_combination (a * (y.right.toAdd : R)) * hl

private def generator (a : R) : P a := inr (ofAdd 1)

private theorem vertical (e : P a ≃* P b) (u : Multiplicative R) :
    (e (inl u)).right = 1 := by
  have hu : u ^ 25 = 1 := by
    apply toAdd.injective
    simp [nsmul_eq_mul, char_eq]
  have h : (e (inl u)).right ^ 25 = 1 := by
    change (rightHom (e (inl u))) ^ 25 = 1
    rw [← map_pow, ← map_pow, ← map_pow, hu, map_one, map_one, map_one]
  apply toAdd.injective
  simpa [nsmul_eq_mul] using congrArg toAdd h

private theorem degree (e : P a ≃* P b) (x : P a) :
    (e x).right.toAdd = x.right.toAdd * (e (generator a)).right.toAdd := by
  have hh : inr x.right = (generator a) ^ x.right.toAdd := by
    unfold generator
    rw [← map_zpow]
    simp [← ofAdd_zsmul]
  calc
    _ = (e (inl x.left * inr x.right)).right.toAdd := by rw [inl_left_mul_inr_right]
    _ = _ := by
      rw [hh, map_mul, mul_right, vertical, one_mul, map_zpow]
      change (rightHom (e (generator a) ^ x.right.toAdd)).toAdd = _
      rw [map_zpow, toAdd_zpow, zsmul_eq_mul]
      rfl

private theorem conjugation {x y : P a} (hy : y.right = 1) (k : ℕ)
    (hk : twist a x.right = k) : x * y = y ^ k * x := by
  have hy' : y = inl y.left := SemidirectProduct.ext rfl hy
  rw [hy', ← map_pow]
  refine SemidirectProduct.ext (toAdd.injective ?_) (by rw [mul_right, mul_right, right_inl,
    right_inl, mul_one, one_mul])
  change x.left.toAdd + twist a x.right * y.left.toAdd =
    (y.left ^ k).toAdd + twist a 1 * x.left.toAdd
  rw [twist_one, hk, toAdd_pow, nsmul_eq_mul, one_mul, add_comm]

private theorem nonisomorphic (e : P 1 ≃* P 2) : False := by
  obtain ⟨x, hx⟩ := e.surjective (generator 2)
  have hu : x.right.toAdd * (e (generator 1)).right.toAdd = 1 := by
    rw [← degree, hx]; rfl
  let s : P 1 := inl (ofAdd 1)
  have hs : (e s).right = 1 := vertical e _
  have h (k : ℕ) (hk : twist 2 (e (generator 1)).right = k) : (6 : R) = k := by
    have eq : generator 1 * s = s ^ k * generator 1 := by
      apply e.injective
      rw [map_mul, map_mul, map_pow]
      exact conjugation hs k hk
    unfold s at eq
    rw [← map_pow] at eq
    have he := congrArg (fun g : P 1 => g.left.toAdd) eq
    change 0 + (6 : R) * 1 = (ofAdd (1 : R) ^ k).toAdd + twist 1 1 * 0 at he
    simpa [nsmul_eq_mul] using he
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hu with ⟨_, hp⟩ | ⟨_, hn⟩
  · exact (by decide : (6 : R) ≠ (↑(11 : ℕ) : R)) (h 11 (by unfold twist; rw [hp]; decide))
  · exact (by decide : (6 : R) ≠ (↑(16 : ℕ) : R)) (h 16 (by unfold twist; rw [hn]; decide))

variable {n : ℕ}

private abbrev Form (n : ℕ) := (Fin n → ℤ) →+ ℤ

private def initial (f : Form (n + 1)) : Form n where
  toFun x := f (Fin.snoc x 0)
  map_zero' := by
    have h : Fin.snoc (0 : Fin n → ℤ) 0 = (0 : Fin (n + 1) → ℤ) := by
      funext i; cases i using Fin.lastCases <;> simp
    rw [h, map_zero]
  map_add' x y := by
    rw [← map_add]
    congr 1
    funext i; cases i using Fin.lastCases <;> simp

private def coeff (f : Form (n + 1)) : ℤ := f (Fin.snoc (0 : Fin n → ℤ) 1)

private theorem eval_snoc (f : Form (n + 1)) (x : Fin n → ℤ) (u : ℤ) :
    f (Fin.snoc x u) = initial f x + coeff f * u := by
  have h : Fin.snoc x u = (Fin.snoc x 0 : Fin (n + 1) → ℤ) +
      u • (Fin.snoc (0 : Fin n → ℤ) 1 : Fin (n + 1) → ℤ) := by
    funext i; cases i using Fin.lastCases <;> simp
  rw [h, map_add, map_zsmul, zsmul_eq_mul, mul_comm]
  rfl

private def Aligned (s : Finset (Form n)) (m c : ℤ) (x y : Fin n → ℤ) : Prop :=
  (∀ f : Form n, m ∣ f y - c * f x) ∧ ∀ f ∈ s, f x = 0 ↔ f y = 0

private theorem Aligned.restrict {s t : Finset (Form n)} {m l c : ℤ} {x y : Fin n → ℤ}
    (h : Aligned s m c x y) (ht : t ⊆ s) (hl : l ∣ m) : Aligned t l c x y :=
  ⟨fun f => hl.trans (h.1 f), fun f hf => h.2 f (ht hf)⟩

private theorem Aligned.reverse {s : Finset (Form n)} {m c d : ℤ} {x y : Fin n → ℤ}
    (h : Aligned s m c x y) (hd : m ∣ d * c - 1) : Aligned s m d y x := by
  refine ⟨fun f => ?_, fun f hf => (h.2 f hf).symm⟩
  rw [show f x - d * f y = -(d * (f y - c * f x) + (d * c - 1) * f x) by ring]
  exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right (h.1 f) _) (dvd_mul_of_dvd_left hd _))

private def eliminate (f g : Form (n + 1)) : Form n :=
  coeff f • initial g - coeff g • initial f

private theorem eliminate_zero (f g : Form (n + 1)) {x : Fin n → ℤ} {u : ℤ}
    (hf : coeff f ≠ 0) (hx : f (Fin.snoc x u) = 0) :
    eliminate f g x = 0 ↔ g (Fin.snoc x u) = 0 := by
  have he : eliminate f g x = coeff f * g (Fin.snoc x u) := by
    simp only [eliminate, AddMonoidHom.sub_apply, AddMonoidHom.zsmul_apply, zsmul_eq_mul,
      eval_snoc] at hx ⊢
    linear_combination -coeff g * hx
  rw [he, mul_eq_zero, or_iff_right hf]

private theorem lift_coordinate (s : Finset (Form (n + 1))) :
    ∃ (t : Finset (Form n)) (l : ℤ), l ≠ 0 ∧ ∀ {m c : ℤ} {x y : Fin n → ℤ},
      m ≠ 0 → Aligned t (m * l) c x y → ∀ u : ℤ, ∃ v : ℤ,
        Aligned s m c (Fin.snoc x u) (Fin.snoc y v) := by
  classical
  let factor := fun f : Form (n + 1) => if coeff f = 0 then 1 else coeff f
  let l := s.prod factor
  let pairs := fun p : Form (n + 1) × Form (n + 1) => eliminate p.1 p.2
  refine ⟨s.image initial ∪ (s ×ˢ s).image pairs, l, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun f _ => by split <;> simp_all
  intro m c x y hm h u
  suffices ∃ z : ℤ, ∀ f ∈ s, f (Fin.snoc x u) = 0 ↔ f (Fin.snoc y (c * u + m * z)) = 0 by
    obtain ⟨z, hz⟩ := this
    refine ⟨_, fun f => ?_, hz⟩
    obtain ⟨w, hw⟩ := h.1 (initial f)
    rw [eval_snoc, eval_snoc]
    exact ⟨l * w + coeff f * z, by linear_combination hw⟩
  by_cases he : ∃ f ∈ s, coeff f ≠ 0 ∧ f (Fin.snoc x u) = 0
  · obtain ⟨f, hf, hk, hu⟩ := he
    have hd : coeff f ∣ l := by
      simpa only [factor, ite_eq_right hk] using Finset.dvd_prod_of_mem factor hf
    obtain ⟨w, hw⟩ := (mul_dvd_mul_left m hd).trans (h.1 (initial f))
    have hv : f (Fin.snoc y (c * u + m * -w)) = 0 := by
      rw [eval_snoc] at hu ⊢
      linear_combination hw + c * hu
    refine ⟨-w, fun g hg => ?_⟩
    rw [← eliminate_zero f g hk hu, ← eliminate_zero f g hk hv]
    exact h.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem pairs
      (Finset.mem_product.mpr ⟨hf, hg⟩ : (f, g) ∈ s ×ˢ s)))
  · let bad := fun f : Form (n + 1) => -(initial f y + coeff f * (c * u)) / (coeff f * m)
    obtain ⟨z, hz⟩ := (s.image bad).exists_notMem
    refine ⟨z, fun f hf => ?_⟩
    by_cases hk : coeff f = 0
    · simpa only [eval_snoc, hk, zero_mul, add_zero] using
        h.2 (initial f) (Finset.mem_union_left _ (Finset.mem_image_of_mem initial hf))
    · refine iff_of_false (fun hu => he ⟨f, hf, hk, hu⟩) fun hv => hz ?_
      refine Finset.mem_image.mpr ⟨f, hf, ?_⟩
      rw [eval_snoc] at hv
      exact Int.ediv_eq_of_eq_mul_right (mul_ne_zero hk hm) (by linear_combination -hv)

attribute [local instance] groupLanguageStructure

private def heights (x : Fin n → P a) : Fin n → ℤ := fun i => (x i).right.toAdd

private theorem heights_snoc (x : Fin n → P a) (u : P a) :
    heights (Fin.snoc x u) = Fin.snoc (heights x) u.right.toAdd := by
  funext i; cases i using Fin.lastCases <;> simp [heights]

private theorem left_snoc {x : Fin n → P a} {y : Fin n → P b}
    (h : ∀ i, (x i).left = (y i).left) {u : P a} {v : P b} (hu : u.left = v.left)
    (i : Fin (n + 1)) : (Fin.snoc (α := fun _ => P a) x u i).left =
      (Fin.snoc (α := fun _ => P b) y v i).left := by
  cases i using Fin.lastCases <;> simp [hu, h]

private theorem twist_match {z w : Multiplicative ℤ}
    (h : (w.toAdd : R) = 3 * (z.toAdd : R)) : twist 1 z = twist 2 w := by
  unfold twist
  rw [h]
  linear_combination -(z.toAdd : R) * char_eq

private abbrev value (t : groupLanguage.Term (Empty ⊕ Fin n)) (x : Fin n → P a) : P a :=
  t.realize (Sum.elim default x)

private theorem term_coordinates (t : groupLanguage.Term (Empty ⊕ Fin n)) :
    ∃ f : Form n, (∀ {a : R} (x : Fin n → P a), (value t x).right.toAdd = f (heights x)) ∧
      ∀ (x : Fin n → P 1) (y : Fin n → P 2), (∀ i, (x i).left = (y i).left) →
        (∀ g : Form n, (g (heights y) : R) = 3 * (g (heights x) : R)) →
        (value t x).left = (value t y).left := by
  induction t with
  | var i =>
    rcases i with i | i
    · exact i.elim
    · exact ⟨Pi.evalAddMonoidHom (fun _ => ℤ) i, fun _ => rfl, fun _ _ h _ => h i⟩
  | func sym ts ih =>
    change GroupFunction _ at sym
    cases sym with
    | one => exact ⟨0, fun _ => rfl, fun _ _ _ _ => rfl⟩
    | inv =>
      obtain ⟨f, hf, he⟩ := ih 0
      refine ⟨-f, ?_, ?_⟩
      · intro a x
        change (value (ts 0) x)⁻¹.right.toAdd = _
        rw [inv_right, toAdd_inv, hf]; rfl
      · intro x y hl hg
        change (value (ts 0) x)⁻¹.left = (value (ts 0) y)⁻¹.left
        apply toAdd.injective
        change twist 1 (value (ts 0) x).right⁻¹ * (value (ts 0) x).left⁻¹.toAdd =
          twist 2 (value (ts 0) y).right⁻¹ * (value (ts 0) y).left⁻¹.toAdd
        rw [he x y hl hg, twist_match]
        simp only [toAdd_inv, hf, Int.cast_neg, hg, mul_neg]
    | mul =>
      obtain ⟨f, hf, he⟩ := ih 0
      obtain ⟨g, hg, hj⟩ := ih 1
      refine ⟨f + g, ?_, ?_⟩
      · intro a x
        change (value (ts 0) x * value (ts 1) x).right.toAdd = _
        rw [mul_right, toAdd_mul, hf, hg]; rfl
      · intro x y hl hd
        change (value (ts 0) x * value (ts 1) x).left = (value (ts 0) y * value (ts 1) y).left
        apply toAdd.injective
        change (value (ts 0) x).left.toAdd + twist 1 (value (ts 0) x).right *
            (value (ts 1) x).left.toAdd = (value (ts 0) y).left.toAdd +
            twist 2 (value (ts 0) y).right * (value (ts 1) y).left.toAdd
        rw [he x y hl hd, hj x y hl hd, twist_match]
        rw [hf, hf, hd]

private theorem eq_iff_coords (x y : P a) :
    x = y ↔ x.left = y.left ∧ x.right.toAdd = y.right.toAdd :=
  ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => SemidirectProduct.ext h.1 (toAdd.injective h.2)⟩

private theorem formula_transfer (φ : groupLanguage.BoundedFormula Empty n) :
    ∃ (s : Finset (Form n)) (m : ℤ), m ≠ 0 ∧
      ∀ (x : Fin n → P 1) (y : Fin n → P 2) (c d : ℤ), (c : R) = 3 → m ∣ d * c - 1 →
        (∀ i, (x i).left = (y i).left) → Aligned s m c (heights x) (heights y) →
        (φ.Realize default x ↔ φ.Realize default y) := by
  classical
  induction φ with
  | falsum => exact ⟨∅, 1, one_ne_zero, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | rel r _ => exact Empty.elim r
  | @equal n t t' =>
    obtain ⟨f, hf, he⟩ := term_coordinates t
    obtain ⟨g, hg, hj⟩ := term_coordinates t'
    refine ⟨{f - g}, 25, by decide, ?_⟩
    intro x y c d hc _ hl h
    have hd (p : Form n) : (p (heights y) : R) = 3 * (p (heights x) : R) := by
      obtain ⟨w, hw⟩ := h.1 p
      have hh := congrArg (fun z : ℤ => (z : R)) hw
      simpa [Int.cast_sub, hc, char_eq, sub_eq_zero] using hh
    change value t x = value t' x ↔ value t y = value t' y
    rw [eq_iff_coords, eq_iff_coords, hf, hg, hf, hg, he x y hl hd, hj x y hl hd]
    apply and_congr_right'
    simpa only [AddMonoidHom.sub_apply, sub_eq_zero] using h.2 (f - g) (Finset.mem_singleton_self _)
  | imp _ _ ih ik =>
    obtain ⟨s, m, hm, hs⟩ := ih
    obtain ⟨t, l, hl, ht⟩ := ik
    refine ⟨s ∪ t, m * l, mul_ne_zero hm hl, ?_⟩
    intro x y c d hc hd he h
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp]
    exact imp_congr (hs x y c d hc ((dvd_mul_right m l).trans hd) he
      (h.restrict Finset.subset_union_left (dvd_mul_right m l)))
      (ht x y c d hc ((dvd_mul_left l m).trans hd) he
        (h.restrict Finset.subset_union_right (dvd_mul_left l m)))
  | @all n ψ ih =>
    obtain ⟨s, m, hm, hs⟩ := ih
    obtain ⟨t, l, hl, step⟩ := lift_coordinate s
    refine ⟨t, m * l, mul_ne_zero hm hl, ?_⟩
    intro x y c d hc hd he h
    have hd' := (dvd_mul_right m l).trans hd
    have more (u : P 1) (v : P 2) (hu : u.left = v.left)
        (hv : Aligned s m c (Fin.snoc (heights x) u.right.toAdd)
          (Fin.snoc (heights y) v.right.toAdd)) :
        ψ.Realize default (Fin.snoc x u) ↔ ψ.Realize default (Fin.snoc y v) := by
      apply hs _ _ c d hc hd' (left_snoc he hu)
      rwa [heights_snoc, heights_snoc]
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro hψ v
      obtain ⟨z, hz⟩ := step hm (h.reverse hd) v.right.toAdd
      exact (more ⟨v.left, ofAdd z⟩ v rfl (hz.reverse (by rw [mul_comm]; exact hd'))).mp (hψ _)
    · intro hψ u
      obtain ⟨z, hz⟩ := step hm h u.right.toAdd
      exact (more u ⟨u.left, ofAdd z⟩ rfl hz).mpr (hψ _)

private theorem lift_unit (m : ℤ) (hm : m ≠ 0) : ∃ c d : ℤ, (c : R) = 3 ∧ m ∣ d * c - 1 := by
  let N := 25 * m.natAbs
  have : NeZero N := ⟨mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hm)⟩
  have hN : 25 ∣ N := dvd_mul_right _ _
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hN (ZMod.unitOfCoprime 3 (by decide))
  obtain ⟨c, hc⟩ := ZMod.intCast_surjective (u : ZMod N)
  obtain ⟨d, hd⟩ := ZMod.intCast_surjective (↑u⁻¹ : ZMod N)
  refine ⟨c, d, ?_, ?_⟩
  · have hv := congrArg Units.val hu
    rw [ZMod.unitsMap_val, ← hc, ZMod.cast_intCast hN] at hv
    exact hv
  · have hw : ↑N ∣ d * c - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_one, hd, hc, Units.inv_mul, sub_self])
    exact Int.natAbs_dvd.mp ((Int.natCast_dvd_natCast.mpr (dvd_mul_left m.natAbs 25)).trans hw)

private theorem same_theory : groupLanguage.ElementarilyEquivalent (P 1) (P 2) := by
  apply elementarilyEquivalent_iff.mpr
  intro φ
  obtain ⟨s, m, hm, h⟩ := formula_transfer φ
  obtain ⟨c, d, hc, hd⟩ := lift_unit m hm
  specialize h default default c d hc hd (fun i => Fin.elim0 i)
  suffices Aligned s m c (heights (default : Fin 0 → P 1)) (heights (default : Fin 0 → P 2)) by
    simp only [Sentence.Realize, Formula.Realize]
    convert h this using 2
  have h0 (a : R) : heights (default : Fin 0 → P a) = 0 := Subsingleton.elim _ _
  rw [h0, h0]
  exact ⟨fun f => by rw [map_zero, mul_zero, sub_zero]; exact dvd_zero _, fun _ _ => Iff.rfl⟩

/--
Two nonisomorphic finitely generated nilpotent groups can satisfy exactly the same first-order
sentences in the language of groups.

Source: E. I. Khukhro and V. D. Mazurov (eds.),
Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026),
Archive of Solved Problems, Problem 1.26 (not read; unverified);
resolution: B. I. Zil'ber, An example
of two elementarily equivalent, but nonisomorphic finitely generated metabelian groups, Algebra and
Logic 10 (1971), 192-197 (Zbl 0256.20004).
-/
public theorem elemEquivFGNilpotentGroupsIsomorphic_refuted :
    ¬ elemEquivFGNilpotentGroupsIsomorphic := by
  intro h
  obtain ⟨e⟩ := h (P 1) (P 2) (generated 1) (generated 2) (nilpotent 1) (nilpotent 2) same_theory
  exact nonisomorphic e

end MathlibExt.ModelTheory.ElementarilyEquivalentNilpotentGroupsKourovka1Problem26Wanted
