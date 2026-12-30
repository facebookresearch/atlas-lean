/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-!
# The Lie ring associated with the lower central series of a group

The direct sum of the quotients `γᵢ / γᵢ₊₁` of the lower central series of a group `D`, with the
bracket induced by commutators, is a Lie ring `GrLie D`. The action of the automorphisms of a finite
group `D` on it is in `AssociatedLieRingBrackets`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.AssociatedLieRing

open Subgroup
open scoped commutatorElement DirectSum

variable (D : Type*) [Group D]

/-- The lower central series of `D`, indexed so that commutators add the indices:
`wt D 0 = wt D 1 = ⊤`. -/
def wt (i : ℕ) : Subgroup D := (⊤ : Subgroup D).lowerCentralSeries (i - 1)

/-- The terms `wt D i` of the lower central series are normal. -/
instance wt_normal (i : ℕ) : (wt D i).Normal := by
  unfold wt
  infer_instance

variable {D}

/-- Every element of `D` lies in `wt D 1`. -/
theorem mem_wt_one (x : D) : x ∈ wt D 1 := mem_top x

/-- The lower central series decreases: `wt D j ≤ wt D i` for `i ≤ j`. -/
theorem wt_anti {i j : ℕ} (h : i ≤ j) : wt D j ≤ wt D i :=
  lowerCentralSeries_antitone ⊤ (Nat.sub_le_sub_right h 1)

/-- The commutator subgroup of the terms `i` and `j` of the lower central series, numbered from
zero, lies in the term `i + j + 1`. -/
private theorem commutator_lcs_le (j : ℕ) : ∀ i : ℕ,
    ⁅(⊤ : Subgroup D).lowerCentralSeries i, (⊤ : Subgroup D).lowerCentralSeries j⁆ ≤
      (⊤ : Subgroup D).lowerCentralSeries (i + j + 1) := by
  induction j with
  | zero => exact fun i => le_rfl
  | succ j ih =>
    intro i
    let N := (⊤ : Subgroup D).lowerCentralSeries (i + (j + 1) + 1)
    have h1 : ⁅⁅(⊤ : Subgroup D), (⊤ : Subgroup D).lowerCentralSeries i⁆,
        (⊤ : Subgroup D).lowerCentralSeries j⁆ ≤ N := by
      rw [commutator_comm (⊤ : Subgroup D)]
      refine (ih (i + 1)).trans (le_of_eq ?_)
      congr 1
      omega
    have h2 : ⁅⁅(⊤ : Subgroup D).lowerCentralSeries i, (⊤ : Subgroup D).lowerCentralSeries j⁆,
        (⊤ : Subgroup D)⁆ ≤ N := commutator_mono (ih i) le_rfl
    -- the three subgroups lemma in the quotient by `N`
    have key : ∀ {A : Subgroup D}, A ≤ N ↔ A.map (QuotientGroup.mk' N) = ⊥ := fun {A} => by
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    rw [commutator_comm]
    refine key.mpr ?_
    rw [lowerCentralSeries_succ, map_commutator, map_commutator]
    refine commutator_commutator_eq_bot_of_rotate ?_ ?_
    · rw [← map_commutator, ← map_commutator]
      exact key.mp h1
    · rw [← map_commutator, ← map_commutator]
      exact key.mp h2

private theorem commutator_wt_le (i j : ℕ) : ⁅wt D i, wt D j⁆ ≤ wt D (i + j) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Nat.zero_add]
    exact commutator_le_right _ _
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact commutator_le_left _ _
    · refine (commutator_lcs_le (j - 1) (i - 1)).trans (le_of_eq ?_)
      unfold wt
      congr 1
      omega

/-- If `x ∈ wt D i` and `y ∈ wt D j`, then `⁅x, y⁆ ∈ wt D (i + j)`. -/
theorem commutator_mem_wt {i j : ℕ} {x y : D} (hx : x ∈ wt D i) (hy : y ∈ wt D j) :
    ⁅x, y⁆ ∈ wt D (i + j) := commutator_wt_le i j (commutator_mem_commutator hx hy)

/-- Elements of `wt D n` are central modulo `wt D (n + 1)`. -/
private theorem central_mod {n : ℕ} {c : D} (hc : c ∈ wt D n) (d : D) :
    (c : D ⧸ wt D (n + 1)) * d = d * c := by
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  have h1 : (c * d)⁻¹ * (d * c) = ⁅d⁻¹, c⁻¹⁆ := by
    rw [commutatorElement_def]
    group
  rw [h1, Nat.add_comm]
  exact commutator_mem_wt (mem_wt_one _) (inv_mem hc)

/-- If `x' ∈ wt D i` and `y ∈ wt D j`, then `⁅x * x', y⁆` equals `⁅x, y⁆ * ⁅x', y⁆` modulo
`wt D (i + j + 1)`. -/
private theorem mk_commutator_mul_left {i j : ℕ} {x x' y : D} (hx' : x' ∈ wt D i)
    (hy : y ∈ wt D j) :
    ((⁅x * x', y⁆ : D) : D ⧸ wt D (i + j + 1)) = (⁅x, y⁆ : D) * (⁅x', y⁆ : D) := by
  have hc := central_mod (commutator_mem_wt hx' hy)
  have h1 : ⁅x * x', y⁆ = x * ⁅x', y⁆ * x⁻¹ * ⁅x, y⁆ := by
    simp only [commutatorElement_def]
    group
  rw [h1, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, ← hc x,
    QuotientGroup.mk_inv, mul_inv_cancel_right, hc]

/-- If `x ∈ wt D i` and `y' ∈ wt D j`, then `⁅x, y * y'⁆` equals `⁅x, y⁆ * ⁅x, y'⁆` modulo
`wt D (i + j + 1)`. -/
private theorem mk_commutator_mul_right {i j : ℕ} {x y y' : D} (hx : x ∈ wt D i)
    (hy' : y' ∈ wt D j) :
    ((⁅x, y * y'⁆ : D) : D ⧸ wt D (i + j + 1)) = (⁅x, y⁆ : D) * (⁅x, y'⁆ : D) := by
  have hc := central_mod (commutator_mem_wt hx hy')
  have h1 : ⁅x, y * y'⁆ = ⁅x, y⁆ * (y * ⁅x, y'⁆ * y⁻¹) := by
    simp only [commutatorElement_def]
    group
  rw [h1, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, ← hc y,
    QuotientGroup.mk_inv, mul_inv_cancel_right]

variable (D) in
/-- The quotient `wt D i / wt D (i + 1)`, written additively. -/
def Piece (i : ℕ) : Type _ := Additive (wt D i ⧸ (wt D (i + 1)).subgroupOf (wt D i))

/-- The commutative group structure of `wt D i / wt D (i + 1)`. -/
instance pieceCommGroup (i : ℕ) : CommGroup (wt D i ⧸ (wt D (i + 1)).subgroupOf (wt D i)) :=
  { QuotientGroup.Quotient.group _ with
    mul_comm := by
      intro a b
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      refine QuotientGroup.eq.mpr ?_
      have h1 := QuotientGroup.eq.mp (central_mod x.2 (y : D))
      exact h1 }

/-- The additive commutative group structure of `Piece D i`. -/
instance instAddCommGroupPiece (i : ℕ) : AddCommGroup (Piece D i) :=
  inferInstanceAs (AddCommGroup (Additive (wt D i ⧸ (wt D (i + 1)).subgroupOf (wt D i))))

/-- The class in `Piece D i` of an element `x` of `wt D i`. -/
def cls (i : ℕ) (x : D) (hx : x ∈ wt D i) : Piece D i :=
  Additive.ofMul (QuotientGroup.mk (⟨x, hx⟩ : wt D i))

/-- Two elements of `wt D i` have the same class in `Piece D i` exactly when they agree modulo
`wt D (i + 1)`. -/
private theorem cls_eq_iff {i : ℕ} {x y : D} (hx : x ∈ wt D i) (hy : y ∈ wt D i) :
    cls i x hx = cls i y hy ↔ (x : D ⧸ wt D (i + 1)) = y := by
  rw [QuotientGroup.eq]
  exact Additive.ofMul.injective.eq_iff.trans QuotientGroup.eq

/-- The class of a product of two elements of `wt D i` is the sum of their classes. -/
private theorem cls_mul {i : ℕ} {x y : D} (hx : x ∈ wt D i) (hy : y ∈ wt D i) :
    cls i (x * y) (mul_mem hx hy) = cls i x hx + cls i y hy := rfl

/-- Every element of `Piece D i` is the class of an element of `wt D i`. -/
theorem cls_surjective {i : ℕ} (a : Piece D i) : ∃ x hx, a = cls i x hx := by
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
  exact ⟨x, x.2, (congrArg Additive.ofMul hx).symm⟩

/-- The class of the identity is zero. -/
private theorem cls_one (i : ℕ) : cls i (1 : D) (one_mem _) = 0 := rfl

/-- The class in `Piece D i` of an element of `wt D (i + 1)` is zero. -/
private theorem cls_eq_zero {i : ℕ} {x : D} (hx : x ∈ wt D i) (h : x ∈ wt D (i + 1)) :
    cls i x hx = 0 := by
  rw [← cls_one i, cls_eq_iff, QuotientGroup.mk_one]
  exact (QuotientGroup.eq_one_iff x).mpr h

/-- The product of a class of degree `i` and a class of degree `j`: the class of degree `i + j` of
the commutator of the elements. -/
private def pieceMul {i j : ℕ} (a : Piece D i) (b : Piece D j) : Piece D (i + j) :=
  Quotient.liftOn₂' (Additive.toMul a) (Additive.toMul b)
    (fun x y => cls (i + j) ⁅(x : D), (y : D)⁆ (commutator_mem_wt x.2 y.2)) (by
      intro x y x' y' hx hy
      rw [QuotientGroup.leftRel_apply] at hx hy
      rw [cls_eq_iff]
      have h1 : (x' : D) = x * (x⁻¹ * x' : wt D i) := by simp
      have h2 : (y' : D) = y * (y⁻¹ * y' : wt D j) := by simp
      have hu : ((x⁻¹ * x' : wt D i) : D) ∈ wt D (i + 1) := hx
      have hv : ((y⁻¹ * y' : wt D j) : D) ∈ wt D (j + 1) := hy
      have e1 : ((⁅(x : D), (y : D)⁆ : D) : D ⧸ wt D (i + j + 1)) = (⁅(x' : D), (y : D)⁆ : D) := by
        have h3 := commutator_mem_wt hu y.2
        rw [show i + 1 + j = i + j + 1 by omega] at h3
        rw [h1, mk_commutator_mul_left (x⁻¹ * x' : wt D i).2 y.2,
          (QuotientGroup.eq_one_iff _).mpr h3, mul_one]
      have e2 : ((⁅(x' : D), (y : D)⁆ : D) : D ⧸ wt D (i + j + 1)) =
          (⁅(x' : D), (y' : D)⁆ : D) := by
        have h3 := commutator_mem_wt x'.2 hv
        rw [show i + (j + 1) = i + j + 1 by omega] at h3
        rw [h2, mk_commutator_mul_right x'.2 (y⁻¹ * y' : wt D j).2,
          (QuotientGroup.eq_one_iff _).mpr h3, mul_one]
      exact e1.trans e2)

/-- The product of two classes is the class of the commutator. -/
private theorem pieceMul_cls {i j : ℕ} {x y : D} (hx : x ∈ wt D i) (hy : y ∈ wt D j) :
    pieceMul (cls i x hx) (cls j y hy) = cls (i + j) ⁅x, y⁆ (commutator_mem_wt hx hy) := rfl

/-- The biadditive product of the components `Piece D i` given by commutators. -/
@[no_expose] instance instGNonUnitalNonAssocSemiringPiece :
    DirectSum.GNonUnitalNonAssocSemiring (Piece D) where
  mul := pieceMul
  mul_zero {i j} a := by
    obtain ⟨x, hx, rfl⟩ := cls_surjective a
    rw [← cls_one, pieceMul_cls]
    exact cls_eq_zero _ (by rw [commutatorElement_one_right]; exact one_mem _)
  zero_mul {i j} b := by
    obtain ⟨x, hx, rfl⟩ := cls_surjective b
    rw [← cls_one, pieceMul_cls]
    exact cls_eq_zero _ (by rw [commutatorElement_one_left]; exact one_mem _)
  mul_add {i j} a b c := by
    obtain ⟨x, hx, rfl⟩ := cls_surjective a
    obtain ⟨y, hy, rfl⟩ := cls_surjective b
    obtain ⟨z, hz, rfl⟩ := cls_surjective c
    rw [← cls_mul hy hz, pieceMul_cls, pieceMul_cls, pieceMul_cls, ← cls_mul, cls_eq_iff,
      QuotientGroup.mk_mul]
    exact mk_commutator_mul_right hx hz
  add_mul {i j} a b c := by
    obtain ⟨x, hx, rfl⟩ := cls_surjective a
    obtain ⟨y, hy, rfl⟩ := cls_surjective b
    obtain ⟨z, hz, rfl⟩ := cls_surjective c
    rw [← cls_mul hx hy, pieceMul_cls, pieceMul_cls, pieceMul_cls, ← cls_mul, cls_eq_iff,
      QuotientGroup.mk_mul]
    exact mk_commutator_mul_left hy hz

variable (D) in
/-- The Lie ring associated with the lower central series of `D`: the direct sum of the components
`Piece D i`. -/
def GrLie : Type _ := ⨁ i, Piece D i

/-- The biadditive product of `GrLie D` given by commutators. -/
instance instNonUnitalNonAssocRingGrLie : NonUnitalNonAssocRing (GrLie D) :=
  inferInstanceAs (NonUnitalNonAssocRing (⨁ i, Piece D i))

/-- The symbol of degree `i` of an element `x` of `wt D i`: its class, as an element of `GrLie D`.
-/
def sym (i : ℕ) (x : D) (hx : x ∈ wt D i) : GrLie D := DirectSum.of (Piece D) i (cls i x hx)

/-- The symbol of degree `i` of a product of two elements of `wt D i` is the sum of their symbols.
-/
theorem sym_mul {i : ℕ} {x y : D} (hx : x ∈ wt D i) (hy : y ∈ wt D i) :
    sym i (x * y) (mul_mem hx hy) = sym i x hx + sym i y hy := by
  rw [sym, cls_mul]
  exact map_add _ _ _

/-- The symbol of degree `i` of an element depends only on `i` and on the element modulo
`wt D (i + 1)`. -/
theorem sym_congr {i j : ℕ} (h : i = j) {x y : D} (hx : x ∈ wt D i) (hy : y ∈ wt D j)
    (hxy : (x : D ⧸ wt D (i + 1)) = y) : sym i x hx = sym j y hy := by
  subst h
  rw [sym, sym, (cls_eq_iff hx hy).mpr hxy]

/-- The symbol of degree `i` of an element of `wt D (i + 1)` is zero. -/
theorem sym_eq_zero {i : ℕ} {x : D} (hx : x ∈ wt D i) (h : x ∈ wt D (i + 1)) : sym i x hx = 0 := by
  rw [sym, cls_eq_zero hx h]
  exact map_zero _

/-- The product of two symbols is the symbol of the commutator. -/
private theorem sym_mul_sym {i j : ℕ} {x y : D} (hx : x ∈ wt D i) (hy : y ∈ wt D j) :
    sym i x hx * sym j y hy = sym (i + j) ⁅x, y⁆ (commutator_mem_wt hx hy) :=
  DirectSum.of_mul_of _ _

/-- A property that holds for zero and for all symbols, and holds for a sum if it holds for the two
terms, holds for every element of `GrLie D`. -/
theorem induction_sym {P : GrLie D → Prop} (h0 : P 0) (hs : ∀ i x hx, P (sym i x hx))
    (ha : ∀ a b, P a → P b → P (a + b)) (a : GrLie D) : P a := by
  refine DirectSum.induction_on a h0 (fun i b => ?_) ha
  obtain ⟨x, hx, rfl⟩ := cls_surjective b
  exact hs i x hx

/-- For `x ∈ wt D i`, `y ∈ wt D j` and `z ∈ wt D k`, `⁅x, ⁅y, z⁆⁆` equals
`⁅⁅x, y⁆, z⁆ * ⁅y, ⁅x, z⁆⁆` modulo `wt D (i + j + k + 1)`. -/
private theorem mk_jacobi {i j k : ℕ} {x y z : D} (hx : x ∈ wt D i) (hy : y ∈ wt D j)
    (hz : z ∈ wt D k) :
    ((⁅x, ⁅y, z⁆⁆ : D) : D ⧸ wt D (i + j + k + 1)) =
      (⁅⁅x, y⁆, z⁆ : D) * (⁅y, ⁅x, z⁆⁆ : D) := by
  have triv : ∀ {i j k : ℕ} {x y z : D}, x ∈ wt D i → y ∈ wt D j → z ∈ wt D k →
      ∀ {n}, n ≤ i + j + k → ((⁅x, ⁅y, z⁆⁆ : D) : D ⧸ wt D n) =
        (⁅⁅x, y⁆, z⁆ : D) * (⁅y, ⁅x, z⁆⁆ : D) := fun {i j k x y z} hx hy hz {n} hn => by
    have h1 : ⁅x, ⁅y, z⁆⁆ ∈ wt D n := wt_anti (by omega : n ≤ i + (j + k))
      (commutator_mem_wt hx (commutator_mem_wt hy hz))
    have h2 : ⁅⁅x, y⁆, z⁆ ∈ wt D n := wt_anti hn (commutator_mem_wt (commutator_mem_wt hx hy) hz)
    have h3 : ⁅y, ⁅x, z⁆⁆ ∈ wt D n := wt_anti (by omega : n ≤ j + (i + k))
      (commutator_mem_wt hy (commutator_mem_wt hx hz))
    rw [(QuotientGroup.eq_one_iff _).mpr h1, (QuotientGroup.eq_one_iff _).mpr h2,
      (QuotientGroup.eq_one_iff _).mpr h3, one_mul]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact triv (mem_wt_one x) hy hz (by omega)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact triv hx (mem_wt_one y) hz (by omega)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact triv hx hy (mem_wt_one z) (by omega)
  set N := wt D (i + j + k + 1)
  -- the commutators involved, and which of them commute modulo `N`
  have hu := commutator_mem_wt hx hy
  have hv := commutator_mem_wt hx hz
  have hw := commutator_mem_wt hy hz
  have com : ∀ {a b : D}, ⁅a, b⁆ ∈ N → (a : D ⧸ N) * b = b * a := fun {a b} h => by
    have h1 := (QuotientGroup.eq_one_iff (N := N) _).mpr h
    rw [← QuotientGroup.mk'_apply, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm] at h1
    exact h1
  have cvw := com (wt_anti (by omega : i + j + k + 1 ≤ i + k + (j + k)) (commutator_mem_wt hv hw))
  have cuw := com (wt_anti (by omega : i + j + k + 1 ≤ i + j + (j + k)) (commutator_mem_wt hu hw))
  have c1 : ∀ d : D, ((⁅y, ⁅x, z⁆⁆ : D) : D ⧸ N) * d = d * (⁅y, ⁅x, z⁆⁆ : D) := fun d => by
    have h1 := wt_anti (by omega : i + j + k ≤ j + (i + k)) (commutator_mem_wt hy hv)
    exact central_mod h1 d
  have c2 : ∀ d : D, ((⁅⁅x, y⁆, z⁆ : D) : D ⧸ N) * d = d * (⁅⁅x, y⁆, z⁆ : D) := fun d =>
    central_mod (commutator_mem_wt hu hz) d
  have e : ⁅x, ⁅y, z⁆⁆ = ⁅x, y⁆ * ⁅y, ⁅x, z⁆⁆ * (⁅x, z⁆ * ⁅y, z⁆ * ⁅x, z⁆⁻¹) * ⁅x, y⁆⁻¹ *
      (⁅⁅x, y⁆, ⁅x, z⁆⁆ * (⁅x, z⁆ * ⁅⁅x, y⁆, z⁆ * ⁅x, z⁆⁻¹)) * ⁅y, z⁆⁻¹ := by
    simp only [commutatorElement_def]
    group
  have huv : ((⁅⁅x, y⁆, ⁅x, z⁆⁆ : D) : D ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).mpr
    (wt_anti (by omega : i + j + k + 1 ≤ i + j + (i + k)) (commutator_mem_wt hu hv))
  have a1 : ((⁅x, z⁆ : D) : D ⧸ N) * (⁅y, z⁆ : D) * ((⁅x, z⁆ : D) : D ⧸ N)⁻¹ = (⁅y, z⁆ : D) := by
    rw [cvw, mul_inv_cancel_right]
  have a2 : ((⁅x, y⁆ : D) : D ⧸ N) * (⁅y, ⁅x, z⁆⁆ : D) * (⁅y, z⁆ : D) * ((⁅x, y⁆ : D) : D ⧸ N)⁻¹ =
      (⁅y, ⁅x, z⁆⁆ : D) * (⁅y, z⁆ : D) := by
    rw [← c1, mul_assoc ((⁅y, ⁅x, z⁆⁆ : D) : D ⧸ N), cuw, ← mul_assoc, mul_inv_cancel_right]
  have a3 : ((⁅x, z⁆ : D) : D ⧸ N) * (⁅⁅x, y⁆, z⁆ : D) * ((⁅x, z⁆ : D) : D ⧸ N)⁻¹ =
      (⁅⁅x, y⁆, z⁆ : D) := by
    rw [← c2, mul_inv_cancel_right]
  rw [e]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [huv, one_mul, a1, a2, a3, mul_assoc ((⁅y, ⁅x, z⁆⁆ : D) : D ⧸ N), ← c2 ⁅y, z⁆, ← mul_assoc,
    mul_inv_cancel_right, c1]

private theorem sym_skew {i j : ℕ} {x y : D} (hx : x ∈ wt D i) (hy : y ∈ wt D j) :
    sym i x hx * sym j y hy + sym j y hy * sym i x hx = 0 := by
  rw [sym_mul_sym, sym_mul_sym, sym_congr (Nat.add_comm j i) (commutator_mem_wt hy hx)
    (by rw [Nat.add_comm]; exact commutator_mem_wt hy hx) rfl, ← sym_mul]
  refine sym_eq_zero _ ?_
  have h1 : ⁅x, y⁆ * ⁅y, x⁆ = 1 := by
    simp only [commutatorElement_def]
    group
  rw [h1]
  exact one_mem _

/-- The product of `GrLie D` is antisymmetric: `a * b + b * a = 0`. -/
private theorem mul_skew (a b : GrLie D) : a * b + b * a = 0 := by
  induction a using induction_sym with
  | h0 => rw [zero_mul, mul_zero, add_zero]
  | ha a a' h h' =>
    calc (a + a') * b + b * (a + a') = (a * b + b * a) + (a' * b + b * a') := by
          rw [add_mul, mul_add]; abel
      _ = 0 := by rw [h, h', add_zero]
  | hs i x hx =>
    induction b using induction_sym with
    | h0 => rw [zero_mul, mul_zero, add_zero]
    | ha b b' h h' =>
      calc sym i x hx * (b + b') + (b + b') * sym i x hx =
            (sym i x hx * b + b * sym i x hx) + (sym i x hx * b' + b' * sym i x hx) := by
            rw [add_mul, mul_add]; abel
        _ = 0 := by rw [h, h', add_zero]
    | hs j y hy => exact sym_skew hx hy

/-- The Lie ring structure of `GrLie D`, whose bracket is the product given by commutators. -/
instance instLieRingGrLie : LieRing (GrLie D) :=
  { (inferInstance : AddCommGroup (GrLie D)) with
    bracket := fun a b => a * b
    add_lie := fun a b c => add_mul a b c
    lie_add := fun a b c => mul_add a b c
    lie_self := fun a => by
      change a * a = 0
      induction a using induction_sym with
      | h0 => rw [mul_zero]
      | ha a b h h' =>
        calc (a + b) * (a + b) = a * a + (a * b + b * a) + b * b := by
              rw [add_mul, mul_add, mul_add]; abel
          _ = 0 := by rw [h, h', mul_skew, add_zero, add_zero]
      | hs i x hx =>
        rw [sym_mul_sym]
        exact sym_eq_zero _ (by rw [commutatorElement_self]; exact one_mem _)
    leibniz_lie := fun a b c => by
      change a * (b * c) = a * b * c + b * (a * c)
      induction a using induction_sym with
      | h0 => simp only [zero_mul, mul_zero, add_zero]
      | ha a a' h h' =>
        rw [add_mul, h, h', add_mul, add_mul, add_mul, mul_add]
        abel
      | hs i x hx =>
        induction b using induction_sym with
        | h0 => simp only [zero_mul, mul_zero, add_zero]
        | ha b b' h h' =>
          rw [add_mul, mul_add, h, h', mul_add, add_mul, add_mul]
          abel
        | hs j y hy =>
          induction c using induction_sym with
          | h0 => simp only [mul_zero, add_zero]
          | ha c c' h h' =>
            rw [mul_add, mul_add, h, h', mul_add, mul_add, mul_add]
            abel
          | hs k z hz =>
            have m3 := commutator_mem_wt hy (commutator_mem_wt hx hz)
            rw [sym_mul_sym, sym_mul_sym, sym_mul_sym, sym_mul_sym, sym_mul_sym, sym_mul_sym,
              sym_congr (show j + (i + k) = i + j + k by omega) m3
                (by rw [show i + j + k = j + (i + k) by omega]; exact m3) rfl, ← sym_mul]
            exact sym_congr (by omega) _ _ (by
              rw [show i + (j + k) + 1 = i + j + k + 1 by omega]
              rw [QuotientGroup.mk_mul]
              exact mk_jacobi hx hy hz) }

/-- The bracket of two symbols is the symbol of the commutator. -/
theorem lie_sym {i j : ℕ} {x y : D} (hx : x ∈ wt D i) (hy : y ∈ wt D j) :
    ⁅sym i x hx, sym j y hy⁆ = sym (i + j) ⁅x, y⁆ (commutator_mem_wt hx hy) := sym_mul_sym hx hy

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.AssociatedLieRing
