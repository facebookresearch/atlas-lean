/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusDecoration
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusLoopCharacter

/-!

# Windings of torus loops and seam crossings

The winding of a closed torus walk counted by signed seam crossings, and its homology class equal to
that of its edge set.

## i. Overview

A closed walk of darts on the torus winds `m₁` times horizontally, where `L m₁` is its total
horizontal displacement. Counting with sign the darts that cross the vertical seam (`x = -1 → 0`
eastward, `x = 0 → -1` westward) gives `m₁`, and similarly for `m₂`. When the walk uses each torus
edge at most once, the parity of `m₁` is the parity of the number of its edges on the vertical seam.
So the homology class of the edge set of the walk equals the winding parity, and the boundary phase
of the loop is the linear spin character of that class.

## ii. Key results

- `ons_xWrapSign` : signed crossing of the vertical seam
- `ons_sum_dirExponentX_eq_wrap` : displacement equals `L` times the signed seam crossings
- `ons_evenHomology_dartEdgeSet_eq_windingParity` : the homology class of the edge set is the
  winding parity
- `ons_loopWeight_spinPhase_eq_spinCharacter` : twisted loop weights as spin characters

## iii. Table of contents

- A. Seam crossings
- B. Displacement and winding
- C. Edge sets of loops
- D. Homology of loops

## iv. References

- N. P. Dolbilin, Yu. M. Zinov'ev, A. S. Mishchenko, M. A. Shtan'ko and M. I. Shtogrin, *Homological
  properties of two-dimensional coverings of lattices on surfaces*, Funct. Anal. Appl. 30 (1996)
  163-173

-/

@[expose] public section

namespace StatMech.Onsager

open BigOperators StatMech.Ising

/-! ## A. Seam crossings -/

/-- A dart crosses the vertical seam between the columns `x = -1` and `x = 0`. -/
def ons_xWrap {L : ℕ} (d : ons_Dart L) : Prop :=
  (d.2 = 0 ∧ d.1.1 = -1) ∨ (d.2 = 2 ∧ d.1.1 = 0)

/-- A dart crosses the horizontal seam between the rows `y = -1` and `y = 0`. -/
def ons_yWrap {L : ℕ} (d : ons_Dart L) : Prop :=
  (d.2 = 1 ∧ d.1.2 = -1) ∨ (d.2 = 3 ∧ d.1.2 = 0)

/-- Decidability of crossing the vertical seam. -/
instance {L : ℕ} (d : ons_Dart L) : Decidable (ons_xWrap d) := by
  unfold ons_xWrap
  infer_instance

/-- Decidability of crossing the horizontal seam. -/
instance {L : ℕ} (d : ons_Dart L) : Decidable (ons_yWrap d) := by
  unfold ons_yWrap
  infer_instance

/-- The signed crossing of the vertical seam by a dart: `1` eastward, `-1` westward, `0` otherwise.
-/
def ons_xWrapSign {L : ℕ} (d : ons_Dart L) : ℤ :=
  if d.2 = 0 ∧ d.1.1 = -1 then 1
  else if d.2 = 2 ∧ d.1.1 = 0 then -1 else 0

/-- The signed crossing of the horizontal seam by a dart: `1` northward, `-1` southward, `0`
otherwise. -/
def ons_yWrapSign {L : ℕ} (d : ons_Dart L) : ℤ :=
  if d.2 = 1 ∧ d.1.2 = -1 then 1
  else if d.2 = 3 ∧ d.1.2 = 0 then -1 else 0

/-! ## B. Displacement and winding -/

lemma ons_zmod_val_neg_one (L : ℕ) [NeZero L] :
    (-1 : ZMod L).val = L - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [ZMod.val_neg_one]
  omega

/-- For a residue `a` modulo `L > 0`, adding one changes its least nonnegative representative
by `1 - L` if `a = -1` and by `1` otherwise. -/
private lemma ons_one_eq_val_add_one_sub {L : ℕ} [NeZero L] (a : ZMod L) :
    (1 : ℤ) = ((a + 1).val : ℤ) - (a.val : ℤ) + (L : ℤ) * if a = -1 then 1 else 0 := by
  have hlt := ZMod.val_lt a
  by_cases ha : a = -1
  · rw [ite_eq_left ha, ha, neg_add_cancel, ZMod.val_zero, ons_zmod_val_neg_one, mul_one]
    omega
  · have hne : a.val ≠ L - 1 := fun h =>
      ha (ZMod.val_injective L (h.trans (ons_zmod_val_neg_one L).symm))
    have hv : a.val + 1 < L := by omega
    rw [ite_eq_right ha, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
      Nat.mod_eq_of_lt hv, mul_zero]
    omega

/-- For a residue `a` modulo `L > 0`, subtracting one changes its least nonnegative representative
by `L - 1` if `a = 0` and by `-1` otherwise. -/
private lemma ons_neg_one_eq_val_sub_one_sub {L : ℕ} [NeZero L] (a : ZMod L) :
    (-1 : ℤ) = ((a - 1).val : ℤ) - (a.val : ℤ) + (L : ℤ) * if a = 0 then -1 else 0 := by
  have h := ons_one_eq_val_add_one_sub (a - 1)
  simp only [sub_add_cancel, sub_eq_neg_self] at h
  split_ifs at h ⊢ <;> linear_combination -h

lemma ons_dirExponentX_eq_val_diff_add_wrap
    {L : ℕ} [Fact (2 < L)] (d : ons_Dart L) :
    ons_dirExponentX d.2 =
      (((ons_dirStep L d.2 d.1).1.val : ℕ) : ℤ) -
        ((d.1.1.val : ℕ) : ℤ) + (L : ℤ) * ons_xWrapSign d := by
  rcases d with ⟨p, mu⟩
  fin_cases mu <;> simp [ons_dirExponentX, ons_dirStep, ons_xWrapSign]
  · simpa using ons_one_eq_val_add_one_sub p.1
  · simpa using ons_neg_one_eq_val_sub_one_sub p.1

lemma ons_dirExponentY_eq_val_diff_add_wrap
    {L : ℕ} [Fact (2 < L)] (d : ons_Dart L) :
    ons_dirExponentY d.2 =
      (((ons_dirStep L d.2 d.1).2.val : ℕ) : ℤ) -
        ((d.1.2.val : ℕ) : ℤ) + (L : ℤ) * ons_yWrapSign d := by
  rcases d with ⟨p, mu⟩
  fin_cases mu <;> simp [ons_dirExponentY, ons_dirStep, ons_yWrapSign]
  · simpa using ons_one_eq_val_add_one_sub p.2
  · simpa using ons_neg_one_eq_val_sub_one_sub p.2

/-- For a nonempty cyclic sequence of torus darts in which each dart starts where the next ends,
the changes of any integer-valued site function sum to zero. -/
private lemma ons_sum_step_sub_eq_zero {L n : ℕ} [NeZero n] (g : ons_V L → ℤ)
    (d : Fin n → ons_Dart L)
    (hvalid : ∀ k : Fin n, (d k).1 = ons_dirStep L (d (k + 1)).2 (d (k + 1)).1) :
    ∑ k, (g (ons_dirStep L (d k).2 (d k).1) - g (d k).1) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero, eq_comm]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun k => congrArg g (hvalid k)

lemma ons_sum_dirExponentX_eq_wrap
    {L n : ℕ} [Fact (2 < L)] [NeZero n]
    (d : Fin n → ons_Dart L)
    (hvalid : ∀ k : Fin n,
      (d k).1 = ons_dirStep L (d (k + 1)).2 (d (k + 1)).1) :
    (∑ k, ons_dirExponentX (d k).2) =
      (L : ℤ) * ∑ k, ons_xWrapSign (d k) := by
  simp only [ons_dirExponentX_eq_val_diff_add_wrap, Finset.sum_add_distrib, Finset.mul_sum]
  rw [ons_sum_step_sub_eq_zero (fun p => (p.1.val : ℤ)) d hvalid, zero_add]

lemma ons_sum_dirExponentY_eq_wrap
    {L n : ℕ} [Fact (2 < L)] [NeZero n]
    (d : Fin n → ons_Dart L)
    (hvalid : ∀ k : Fin n,
      (d k).1 = ons_dirStep L (d (k + 1)).2 (d (k + 1)).1) :
    (∑ k, ons_dirExponentY (d k).2) =
      (L : ℤ) * ∑ k, ons_yWrapSign (d k) := by
  simp only [ons_dirExponentY_eq_val_diff_add_wrap, Finset.sum_add_distrib, Finset.mul_sum]
  rw [ons_sum_step_sub_eq_zero (fun p => (p.2.val : ℤ)) d hvalid, zero_add]

private lemma ons_two_ne_zero {L : ℕ} [Fact (2 < L)] :
    (2 : ZMod L) ≠ 0 := by
  rw [Ne, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hdvd
  have := (Fact.out : 2 < L)
  omega

/-! ## C. Edge sets of loops -/

private lemma ons_portEdge_ne_seam_of_coord_eq {L : ℕ} [hL : Fact (2 < L)]
    (coord : ZMod L × ZMod L → ZMod L) {d : ons_Dart L} {e : Sym2 (ZMod L × ZMod L)}
    (hstep : coord d.1 = coord (ons_dirStep L d.2 d.1))
    (hseam : e.map coord = s(0, -1)) : ons_portEdge L d ≠ e := by
  have : Fact (1 < L) := ⟨lt_trans (by decide : 1 < 2) hL.out⟩
  intro heq
  have hdiag : ((ons_portEdge L d).map coord).IsDiag := hstep
  rw [heq, hseam, Sym2.mk_isDiag_iff] at hdiag
  exact one_ne_zero (neg_eq_zero.mp hdiag.symm)

lemma ons_xSeamEdge_portEdge_iff {L : ℕ} [Fact (2 < L)]
    (d : ons_Dart L) :
    ons_xSeamEdge L (ons_portEdge L d) ↔ ons_xWrap d := by
  rcases d with ⟨p, mu⟩
  fin_cases mu <;> simp only [ons_xWrap] <;> norm_num
  · exact show ons_xSeamEdge L (ons_portEdge L (p, 0)) ↔ p.1 = -1 from by
      simp only [ons_xSeamEdge, ons_portEdge, ons_dirStep, Sym2.eq_iff,
        Prod.mk.injEq]
      constructor
      · rintro ⟨y, (⟨hp, hstep, -⟩ | ⟨hp, -, -⟩)⟩
        · have hx : p.1 = 0 := congrArg Prod.fst hp
          rw [hx] at hstep
          exfalso
          apply (ons_two_ne_zero (L := L))
          linear_combination hstep
        · simpa using congrArg Prod.fst hp
      · intro hp
        refine ⟨p.2, Or.inr ⟨Prod.ext hp rfl, ?_, rfl⟩⟩
        rw [hp]
        simp
  · exact show ¬ons_xSeamEdge L (ons_portEdge L (p, 1)) from by
      rintro ⟨y, heq⟩
      exact ons_portEdge_ne_seam_of_coord_eq Prod.fst rfl rfl heq
  · exact show ons_xSeamEdge L (ons_portEdge L (p, 2)) ↔ p.1 = 0 from by
      simp only [ons_xSeamEdge, ons_portEdge, ons_dirStep, Sym2.eq_iff,
        Prod.mk.injEq]
      constructor
      · rintro ⟨y, (⟨hp, -, -⟩ | ⟨hp, hstep, -⟩)⟩
        · simpa using congrArg Prod.fst hp
        · have hx : p.1 = -1 := congrArg Prod.fst hp
          rw [hx] at hstep
          exfalso
          apply (ons_two_ne_zero (L := L))
          linear_combination -hstep
      · intro hp
        refine ⟨p.2, Or.inl ⟨Prod.ext hp rfl, ?_, rfl⟩⟩
        rw [hp]
        simp
  · exact show ¬ons_xSeamEdge L (ons_portEdge L (p, 3)) from by
      rintro ⟨y, heq⟩
      exact ons_portEdge_ne_seam_of_coord_eq Prod.fst rfl rfl heq

lemma ons_ySeamEdge_portEdge_iff {L : ℕ} [Fact (2 < L)]
    (d : ons_Dart L) :
    ons_ySeamEdge L (ons_portEdge L d) ↔ ons_yWrap d := by
  rcases d with ⟨p, mu⟩
  fin_cases mu <;> simp only [ons_yWrap] <;> norm_num
  · exact show ¬ons_ySeamEdge L (ons_portEdge L (p, 0)) from by
      rintro ⟨x, heq⟩
      exact ons_portEdge_ne_seam_of_coord_eq Prod.snd rfl rfl heq
  · exact show ons_ySeamEdge L (ons_portEdge L (p, 1)) ↔ p.2 = -1 from by
      simp only [ons_ySeamEdge, ons_portEdge, ons_dirStep, Sym2.eq_iff,
        Prod.mk.injEq]
      constructor
      · rintro ⟨x, (⟨hp, -, hstep⟩ | ⟨hp, -, -⟩)⟩
        · have hy : p.2 = 0 := congrArg Prod.snd hp
          rw [hy] at hstep
          exfalso
          apply (ons_two_ne_zero (L := L))
          linear_combination hstep
        · simpa using congrArg Prod.snd hp
      · intro hp
        refine ⟨p.1, Or.inr ⟨Prod.ext rfl hp, rfl, ?_⟩⟩
        rw [hp]
        simp
  · exact show ¬ons_ySeamEdge L (ons_portEdge L (p, 2)) from by
      rintro ⟨x, heq⟩
      exact ons_portEdge_ne_seam_of_coord_eq Prod.snd rfl rfl heq
  · exact show ons_ySeamEdge L (ons_portEdge L (p, 3)) ↔ p.2 = 0 from by
      simp only [ons_ySeamEdge, ons_portEdge, ons_dirStep, Sym2.eq_iff,
        Prod.mk.injEq]
      constructor
      · rintro ⟨x, (⟨hp, -, -⟩ | ⟨hp, -, hstep⟩)⟩
        · simpa using congrArg Prod.snd hp
        · have hy : p.2 = -1 := congrArg Prod.snd hp
          rw [hy] at hstep
          exfalso
          apply (ons_two_ne_zero (L := L))
          linear_combination -hstep
      · intro hp
        refine ⟨p.1, Or.inl ⟨Prod.ext rfl hp, rfl, ?_⟩⟩
        rw [hp]
        simp

/-- Decidability of `ons_xSeamEdge`, by classical logic. -/
noncomputable instance ons_xSeamEdge_decidable {L : ℕ}
    (e : Sym2 (ZMod L × ZMod L)) : Decidable (ons_xSeamEdge L e) :=
  Classical.propDecidable _

/-- Decidability of `ons_ySeamEdge`, by classical logic. -/
noncomputable instance ons_ySeamEdge_decidable {L : ℕ}
    (e : Sym2 (ZMod L × ZMod L)) : Decidable (ons_ySeamEdge L e) :=
  Classical.propDecidable _

/-- The set of torus edges traversed by a closed walk of darts. -/
noncomputable def ons_dartEdgeSet {L n : ℕ}
    (d : Fin n → ons_Dart L) :
    Finset (Sym2 (ZMod L × ZMod L)) :=
  Finset.univ.image (fun k => ons_portEdge L (d k))

lemma ons_portEdge_loop_injective {L n : ℕ}
    [Fact (2 < L)] [NeZero n]
    (d : Fin n → ons_Dart L)
    (hvalid : ∀ k : Fin n,
      (d k).1 = ons_dirStep L (d (k + 1)).2 (d (k + 1)).1)
    (hsite : Function.Injective (fun k => (d k).1))
    (hnu : ∀ k : Fin n, (d k).2 ≠ (d (k + 1)).2 + 2) :
    Function.Injective (fun k => ons_portEdge L (d k)) := by
  intro i j hij
  rcases (ons_portEdge_eq_iff L (d j) (d i)).mp hij with hsame | hrev
  · exact hsite (congrArg Prod.fst hsame)
  · have hj : j - 1 + 1 = j := by abel
    have hsites : (d i).1 = (d (j - 1)).1 := by
      calc
        (d i).1 = (ons_dartRev L (d j)).1 := congrArg Prod.fst hrev
        _ = ons_dirStep L (d j).2 (d j).1 := rfl
        _ = (d (j - 1)).1 := by
          have h := hvalid (j - 1)
          rw [hj] at h
          exact h.symm
    have hi : i = j - 1 := hsite hsites
    have hdir := congrArg Prod.snd hrev
    subst i
    exfalso
    apply (hnu (j - 1))
    rw [hj]
    simpa only [ons_dartRev] using hdir

lemma ons_dartEdgeSet_filter_x {L n : ℕ} [Fact (2 < L)]
    (d : Fin n → ons_Dart L) :
    (ons_dartEdgeSet d).filter (ons_xSeamEdge L) =
      (Finset.univ.filter (fun k => ons_xWrap (d k))).image
        (fun k => ons_portEdge L (d k)) := by
  rw [ons_dartEdgeSet, Finset.filter_image]
  simp only [ons_xSeamEdge_portEdge_iff]

lemma ons_dartEdgeSet_filter_y {L n : ℕ} [Fact (2 < L)]
    (d : Fin n → ons_Dart L) :
    (ons_dartEdgeSet d).filter (ons_ySeamEdge L) =
      (Finset.univ.filter (fun k => ons_yWrap (d k))).image
        (fun k => ons_portEdge L (d k)) := by
  rw [ons_dartEdgeSet, Finset.filter_image]
  simp only [ons_ySeamEdge_portEdge_iff]

lemma ons_dartEdgeSet_xSeam_card {L n : ℕ}
    [Fact (2 < L)] [NeZero n]
    (d : Fin n → ons_Dart L)
    (hvalid : ∀ k : Fin n,
      (d k).1 = ons_dirStep L (d (k + 1)).2 (d (k + 1)).1)
    (hsite : Function.Injective (fun k => (d k).1))
    (hnu : ∀ k : Fin n, (d k).2 ≠ (d (k + 1)).2 + 2) :
    ((ons_dartEdgeSet d).filter (ons_xSeamEdge L)).card =
      (Finset.univ.filter (fun k => ons_xWrap (d k))).card := by
  rw [ons_dartEdgeSet_filter_x]
  exact Finset.card_image_iff.mpr
    ((ons_portEdge_loop_injective d hvalid hsite hnu).injOn)

lemma ons_dartEdgeSet_ySeam_card {L n : ℕ}
    [Fact (2 < L)] [NeZero n]
    (d : Fin n → ons_Dart L)
    (hvalid : ∀ k : Fin n,
      (d k).1 = ons_dirStep L (d (k + 1)).2 (d (k + 1)).1)
    (hsite : Function.Injective (fun k => (d k).1))
    (hnu : ∀ k : Fin n, (d k).2 ≠ (d (k + 1)).2 + 2) :
    ((ons_dartEdgeSet d).filter (ons_ySeamEdge L)).card =
      (Finset.univ.filter (fun k => ons_yWrap (d k))).card := by
  rw [ons_dartEdgeSet_filter_y]
  exact Finset.card_image_iff.mpr
    ((ons_portEdge_loop_injective d hvalid hsite hnu).injOn)

/-! ## D. Homology of loops -/

lemma ons_intParity_eq_zmod (m : ℤ) :
    ons_intParity m = (m : ZMod 2) := by
  apply Fin.ext
  by_cases hm : Even m
  · simp only [ons_intParity, ite_eq_left hm, Fin.val_zero]
    have hz : (m : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact even_iff_two_dvd.mp hm
    have hv := congrArg ZMod.val hz
    exact hv.symm
  · have ho := Int.not_even_iff_odd.mp hm
    simp only [ons_intParity, ite_eq_right hm, Fin.val_one]
    rcases ho with ⟨k, rfl⟩
    have htwo : (2 : ZMod 2) = 0 := by decide
    have hz : (((2 * k + 1 : ℤ) : ZMod 2)) = 1 := by
      push_cast
      rw [htwo, zero_mul, zero_add]
    have hv := congrArg ZMod.val hz
    exact hv.symm

lemma ons_xWrapSign_cast {L : ℕ} (d : ons_Dart L) :
    ((ons_xWrapSign d : ℤ) : ZMod 2) =
      if ons_xWrap d then 1 else 0 := by
  rcases d with ⟨p, mu⟩
  fin_cases mu <;> simp [ons_xWrapSign, ons_xWrap]

lemma ons_yWrapSign_cast {L : ℕ} (d : ons_Dart L) :
    ((ons_yWrapSign d : ℤ) : ZMod 2) =
      if ons_yWrap d then 1 else 0 := by
  rcases d with ⟨p, mu⟩
  fin_cases mu <;> simp [ons_yWrapSign, ons_yWrap]

/-- If the terms of a finite integer sequence reduce modulo two to the indicator of a decidable
predicate, the parity of their sum is the number of matching indices modulo two. -/
private lemma ons_intParity_sum {n : ℕ} (s : Fin n → ℤ) (P : Fin n → Prop) [DecidablePred P]
    (h : ∀ k, (s k : ZMod 2) = if P k then 1 else 0) :
    ons_intParity (∑ k, s k) =
      ⟨(Finset.univ.filter P).card % 2, Nat.mod_lt _ (by decide)⟩ := by
  simp only [ons_intParity_eq_zmod, Int.cast_sum, h, Finset.sum_boole]
  exact Fin.ext (ZMod.val_natCast 2 _)

lemma ons_intParity_sum_xWrapSign {L n : ℕ}
    (d : Fin n → ons_Dart L) :
    ons_intParity (∑ k, ons_xWrapSign (d k)) =
      ⟨(Finset.univ.filter (fun k => ons_xWrap (d k))).card % 2,
        Nat.mod_lt _ (by decide)⟩ :=
  ons_intParity_sum _ _ fun k => ons_xWrapSign_cast (d k)

lemma ons_intParity_sum_yWrapSign {L n : ℕ}
    (d : Fin n → ons_Dart L) :
    ons_intParity (∑ k, ons_yWrapSign (d k)) =
      ⟨(Finset.univ.filter (fun k => ons_yWrap (d k))).card % 2,
        Nat.mod_lt _ (by decide)⟩ :=
  ons_intParity_sum _ _ fun k => ons_yWrapSign_cast (d k)

lemma ons_evenHomology_dartEdgeSet_eq_windingParity
    {L n : ℕ} [Fact (2 < L)] [NeZero n]
    (d : Fin n → ons_Dart L)
    (hvalid : ∀ k : Fin n,
      (d k).1 = ons_dirStep L (d (k + 1)).2 (d (k + 1)).1)
    (hsite : Function.Injective (fun k => (d k).1))
    (hnu : ∀ k : Fin n, (d k).2 ≠ (d (k + 1)).2 + 2)
    (mx my : ℤ)
    (hmx : (∑ k, ons_dirExponentX (d k).2) = (L : ℤ) * mx)
    (hmy : (∑ k, ons_dirExponentY (d k).2) = (L : ℤ) * my) :
    ons_evenHomology L (ons_dartEdgeSet d) =
      ons_windingParity mx my := by
  have hL : (L : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_trans (by decide : 0 < 2)
      (Fact.out : 2 < L)))
  have hxwrap := ons_sum_dirExponentX_eq_wrap d hvalid
  have hywrap := ons_sum_dirExponentY_eq_wrap d hvalid
  have hx : mx = ∑ k, ons_xWrapSign (d k) := by
    apply mul_left_cancel₀ hL
    exact hmx.symm.trans hxwrap
  have hy : my = ∑ k, ons_yWrapSign (d k) := by
    apply mul_left_cancel₀ hL
    exact hmy.symm.trans hywrap
  apply Prod.ext
  · change
      ⟨((ons_dartEdgeSet d).filter (ons_xSeamEdge L)).card % 2,
          Nat.mod_lt _ (by decide)⟩ = ons_intParity mx
    rw [ons_dartEdgeSet_xSeam_card d hvalid hsite hnu, hx]
    exact (ons_intParity_sum_xWrapSign d).symm
  · change
      ⟨((ons_dartEdgeSet d).filter (ons_ySeamEdge L)).card % 2,
          Nat.mod_lt _ (by decide)⟩ = ons_intParity my
    rw [ons_dartEdgeSet_ySeam_card d hvalid hsite hnu, hy]
    exact (ons_intParity_sum_yWrapSign d).symm

lemma ons_dartEdgeSet_card {L n : ℕ} [Fact (2 < L)] [NeZero n]
    (d : Fin n → ons_Dart L)
    (hvalid : ∀ k : Fin n,
      (d k).1 = ons_dirStep L (d (k + 1)).2 (d (k + 1)).1)
    (hsite : Function.Injective (fun k => (d k).1))
    (hnu : ∀ k : Fin n, (d k).2 ≠ (d (k + 1)).2 + 2) :
    (ons_dartEdgeSet d).card = n := by
  rw [ons_dartEdgeSet, Finset.card_image_iff.mpr
    ((ons_portEdge_loop_injective d hvalid hsite hnu).injOn),
    Finset.card_univ, Fintype.card_fin]

lemma ons_loopWeight_spinPhase_eq_homology
    {L n : ℕ} [Fact (2 < L)] [NeZero n]
    (x omega : ℂ) (a b : Fin 2) (d : Fin n → ons_Dart L)
    (hvalid : ∀ k : Fin n,
      (d k).1 = ons_dirStep L (d (k + 1)).2 (d (k + 1)).1)
    (hsite : Function.Injective (fun k => (d k).1))
    (hnu : ∀ k : Fin n, (d k).2 ≠ (d (k + 1)).2 + 2) :
    ons_loopWeight (ons_KWmatPhase L x omega
        (ons_spinPhase L a) (ons_spinPhase L b)) d =
      ons_spinLinearCharacter a b
          (ons_evenHomology L (ons_dartEdgeSet d)) *
        ons_loopWeight (ons_KWmat L x omega) d := by
  obtain ⟨mx, my, hmx, hmy⟩ := ons_loop_winding_exists d hvalid
  rw [ons_loopWeight_spinPhase_of_winding x omega a b d mx my hmx hmy,
    ons_spinPhase_character]
  rw [ons_evenHomology_dartEdgeSet_eq_windingParity
    d hvalid hsite hnu mx my hmx hmy]

lemma ons_loopWeight_spinPhase_eq_spinCharacter
    {L n : ℕ} [Fact (2 < L)] [NeZero n]
    (x omega : ℂ) (a b : Fin 2) (d : Fin n → ons_Dart L)
    (hvalid : ∀ k : Fin n,
      (d k).1 = ons_dirStep L (d (k + 1)).2 (d (k + 1)).1)
    (hsite : Function.Injective (fun k => (d k).1))
    (hnu : ∀ k : Fin n, (d k).2 ≠ (d (k + 1)).2 + 2)
    (hgeom : ons_loopWeight (ons_KWmat L x omega) d =
      -(ons_spinCharacter 0 0
          (ons_evenHomology L (ons_dartEdgeSet d)) : ℂ) * x ^ n) :
    ons_loopWeight (ons_KWmatPhase L x omega
        (ons_spinPhase L a) (ons_spinPhase L b)) d =
      -(ons_spinCharacter a b
          (ons_evenHomology L (ons_dartEdgeSet d)) : ℂ) * x ^ n := by
  rw [ons_loopWeight_spinPhase_eq_homology
    x omega a b d hvalid hsite hnu, hgeom]
  have hchar := ons_spinLinear_mul_quadratic a b
    (ons_evenHomology L (ons_dartEdgeSet d))
  calc
    ons_spinLinearCharacter a b (ons_evenHomology L (ons_dartEdgeSet d)) *
        (-(ons_spinCharacter 0 0
          (ons_evenHomology L (ons_dartEdgeSet d)) : ℂ) * x ^ n) =
      -(ons_spinLinearCharacter a b
          (ons_evenHomology L (ons_dartEdgeSet d)) *
        (ons_spinCharacter 0 0
          (ons_evenHomology L (ons_dartEdgeSet d)) : ℂ)) * x ^ n := by ring
    _ = -(ons_spinCharacter a b
          (ons_evenHomology L (ons_dartEdgeSet d)) : ℂ) * x ^ n := by
      rw [hchar]

end StatMech.Onsager
