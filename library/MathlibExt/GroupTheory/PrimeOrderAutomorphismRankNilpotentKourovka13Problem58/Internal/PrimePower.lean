/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58.Internal.Rank
import MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58.Internal.ClassReduction
import MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58.Internal.GradedLieRank
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Automorphisms of finite groups of prime power order

For prime `p`, a finite group of prime power order with an automorphism `φ` satisfying `φ ^ p = 1`
whose fixed subgroup has rank at most `r` has a normal subgroup of class bounded in terms of `p`
alone whose quotient has rank bounded in terms of `r` and `p` (`exists_primePower_bound`).
-/

namespace MathlibExt.GroupTheory.PrimeOrderAutomorphism.Internal

open MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58Wanted
  (RankLE fixedSubgroup)

open Subgroup

open scoped commutatorElement

variable {G H : Type} [Group G] [Group H] {p r c d : ℕ}

namespace GradedLie

variable {L : Type} [LieRing L] {p : ℕ} {X Y T Z : Space p L} [NeZero p]
  {n m q : ℕ} [Fact q.Prime] [Finite L]

/-! ### Groups modelled by a graded Lie ring -/

/-- Properties used from the lower central model. No surjectivity is required:
only the last layer needs to detect whether a group element is trivial. -/
private structure Model (G : Type) [Group G] (X : Space p L) (c : ℕ) where
  f : ℕ → G → L
  into : ∀ x, f 0 x ∈ ⨆ i, X i
  one : ∀ i, f i 1 = 0
  mul : ∀ i, ∀ x ∈ (⊤ : Subgroup G).lowerCentralSeries i,
    ∀ y ∈ (⊤ : Subgroup G).lowerCentralSeries i, f i (x * y) = f i x + f i y
  comm : ∀ i, ∀ x ∈ (⊤ : Subgroup G).lowerCentralSeries i,
    ∀ y : G, f (i + 1) ⁅x, y⁆ = ⁅f i x, f 0 y⁆
  detect : ∀ x ∈ (⊤ : Subgroup G).lowerCentralSeries c, f c x = 0 → x = 1

namespace Model

variable (M : Model G X c)

/-- The elements of the `i`-th term whose image lies in `U`. -/
private def testSub (i : ℕ) (U : AddSubgroup L) : Subgroup G where
  carrier := {x | x ∈ (⊤ : Subgroup G).lowerCentralSeries i ∧ M.f i x ∈ U}
  one_mem' := ⟨Subgroup.one_mem _, by rw [M.one]; exact U.zero_mem⟩
  mul_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, k⟩
    exact ⟨Subgroup.mul_mem _ hx hy, by rw [M.mul i x hx y hy]; exact U.add_mem h k⟩
  inv_mem' := by
    rintro x ⟨hx, h⟩
    have hi := Subgroup.inv_mem _ hx
    have he := M.mul i x hx x⁻¹ hi
    rw [mul_inv_cancel, M.one, eq_comm, add_eq_zero_iff_eq_neg'] at he
    exact ⟨hi, by rw [he]; exact U.neg_mem h⟩

/-- The first map of a model, as a homomorphism. -/
private def initial : G →* Multiplicative L where
  toFun x := Multiplicative.ofAdd (M.f 0 x)
  map_one' := congrArg Multiplicative.ofAdd (M.one 0)
  map_mul' x y :=
    congrArg Multiplicative.ofAdd (M.mul 0 x (Subgroup.mem_top _) y (Subgroup.mem_top _))

omit [NeZero p] [Finite L] in
include M in
private lemma class_of_model {J : Space p L} (K : Subgroup G) (hk : ∀ x ∈ K, M.f 0 x ∈ ⨆ i, J i)
    (hn : action J J c = ⊥) : K.lowerCentralSeries c = ⊥ := by
  have aux (n : ℕ) : K.lowerCentralSeries n ≤ M.testSub n (⨆ i, action J J n i) := by
    induction n with
    | zero => exact fun x hx => ⟨Subgroup.mem_top _, hk x hx⟩
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      intro x hx y hy
      obtain ⟨hx', hf⟩ := ih hx
      refine ⟨Subgroup.commutator_mem_commutator hx' (Subgroup.mem_top y), ?_⟩
      rw [M.comm n x hx' y, action]
      exact total_bracket _ _ (bracket_mem hf (hk y hy))
  apply bot_unique
  intro x hx
  obtain ⟨ht, hf⟩ := aux c hx
  refine Subgroup.mem_bot.mpr (M.detect x ht ?_)
  change M.f c x ∈ ⨆ i, action J J c i at hf
  simpa [hn] using hf

include M in
/-- For `p ≠ 0` and a model `M : Model G X c` in a finite Lie ring, if `Close X J d` and
`action J J c = ⊥`, then `G` has a normal subgroup of class at most `c` whose quotient has rank at
most `p * d`. -/
private lemma pullback {J : Space p L} (hcost : Close X J d)
    (hn : action J J c = ⊥) : NilpotentByRankLE G c (p * d) := by
  choose W hw hcover using hcost
  let U := (⨆ i, J i).toSubgroup
  let B := (⨆ i, W i).toSubgroup
  have hb : RankLE B (p * d) := by
    have h := thin_sup W hw
    rw [ZMod.card] at h
    exact h
  have hle : (⨆ i, X i) ≤ (⨆ i, J i) ⊔ (⨆ i, W i) :=
    iSup_le fun i => (hcover i).trans (sup_le_sup (le_iSup J _) (le_iSup W _))
  let e := QuotientGroup.mk' U
  let g := e.comp M.initial
  have hmap : g.range ≤ B.map e := by
    rw [MonoidHom.range_comp, Subgroup.map_le_iff_le_comap, Subgroup.comap_map_eq,
      QuotientGroup.ker_mk', sup_comm]
    unfold U B
    rw [← map_sup AddSubgroup.toSubgroup]
    rintro _ ⟨x, rfl⟩
    exact hle (M.into x)
  have hr := RankTools.rank_mono hmap (rankLE_surj _ (e.subgroupMap_surjective B) hb)
  refine ⟨g.ker, inferInstance, ?_,
    RankTools.rank_iso (QuotientGroup.quotientKerEquivRange g).symm hr⟩
  rw [← Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top,
    ← Subgroup.map_subtype_inj, Subgroup.top_subtype_lowerCentralSeries, Subgroup.map_bot]
  exact M.class_of_model _ (fun x hx => (QuotientGroup.eq_one_iff (N := U) (M.initial x)).mp hx) hn

end Model

/-- There exists a finite Lie ring `L` with `IsPGroup q (Multiplicative L)` admitting a closed
family `X` graded modulo `p` of class at most `c + 1` with degree zero of rank at most
`p * (c + 1) * r` and a model `Model G X c`. -/
private def build (p q r c : ℕ) (G : Type) [Group G] : Prop :=
  ∃ (L : Type) (_ : LieRing L) (_ : Finite L), IsPGroup q (Multiplicative L) ∧
    ∃ X : Space p L, SetLike.GradedBracket X X ∧ Thin (X 0) (p * (c + 1) * r) ∧
      action X X (c + 1) = ⊥ ∧ Nonempty (Model G X c)

end GradedLie

namespace LowerCentral

open scoped DirectSum

/-! ### The associated graded Lie ring of the lower central series, with a cyclic grading -/

section Group

variable {G : Type} [Group G]

/-- The terms of the lower central series. -/
private abbrev gam (G : Type) [Group G] (i : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries i

private lemma gam_comm (i j : ℕ) : ⁅gam G i, gam G j⁆ ≤ gam G (i + j + 1) := by
  have h := IteratedAction.lower_action (K := (⊤ : Subgroup G)) i (gam G j)
  rw [show actSeries (gam G j) ⊤ (i + 1) = gam G (i + j + 1) by
    rw [gam, IteratedAction.lcs, ← IteratedAction.add, ← IteratedAction.lcs,
      show j + (i + 1) = i + j + 1 by omega]] at h
  exact h

private lemma gam_mem {i j k : ℕ} {x y : G} (hx : x ∈ gam G i) (hy : y ∈ gam G j)
    (h : k ≤ i + j + 1) : ⁅x, y⁆ ∈ gam G k :=
  lowerCentralSeries_antitone _ h (gam_comm i j (commutator_mem_commutator hx hy))

private lemma gam_map (φ : G ≃* G) {i : ℕ} {x : G} (hx : x ∈ gam G i) : φ x ∈ gam G i :=
  (characteristic_iff_map_eq.mp (inferInstance : (gam G i).Characteristic) φ).le
    (mem_map_of_mem φ.toMonoidHom hx)

/-- For `x, y, z` whose pairwise commutators commute with one another, if `⁅⁅x, y⁆, z⁆` and
`⁅y, ⁅x, z⁆⁆` are central, then `⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ * ⁅y, ⁅x, z⁆⁆`. -/
private lemma jacobi_group (x y z : G) (h1 : Commute ⁅x, y⁆ ⁅x, z⁆) (h2 : Commute ⁅x, z⁆ ⁅y, z⁆)
    (h3 : Commute ⁅x, y⁆ ⁅y, z⁆) (h4 : ∀ g, Commute ⁅⁅x, y⁆, z⁆ g)
    (h5 : ∀ g, Commute ⁅y, ⁅x, z⁆⁆ g) : ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ * ⁅y, ⁅x, z⁆⁆ := by
  have e1 : x * ⁅y, z⁆ * x⁻¹ = ⁅⁅x, y⁆ * y, ⁅x, z⁆ * z⁆ := by
    rw [conjugate_commutatorElement]
    simp [commutatorElement_def, mul_assoc]
  have e2 : ⁅y, ⁅x, z⁆ * z⁆ = ⁅y, ⁅x, z⁆⁆ * ⁅y, z⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅y, ⁅x, z⁆⁆, h2.eq, mul_assoc,
      mul_inv_cancel_right]
  have e3 : ⁅⁅x, y⁆, ⁅x, z⁆ * z⁆ = ⁅⁅x, y⁆, z⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj, h1.commutator_eq, one_mul, ← (h4 _).eq,
      mul_inv_cancel_right]
  have e4 : ⁅x, y⁆ * (⁅y, ⁅x, z⁆⁆ * ⁅y, z⁆) * ⁅x, y⁆⁻¹ = ⁅y, ⁅x, z⁆⁆ * ⁅y, z⁆ := by
    rw [((h5 _).symm.mul_right h3).eq, mul_inv_cancel_right]
  rw [commutatorElement_def x ⁅y, z⁆, e1, commutatorElement_mul_left_eq_conj_mul, e2, e3, e4,
    mul_assoc ⁅y, ⁅x, z⁆⁆, ← (h4 _).eq, ← mul_assoc, mul_inv_cancel_right, (h4 _).eq]

private instance instCommGroupFactor (i : ℕ) :
    CommGroup (gam G i ⧸ (gam G (i + 1)).subgroupOf (gam G i)) where
  mul_comm := by
    rintro ⟨x⟩ ⟨y⟩
    refine QuotientGroup.eq.mpr (mem_subgroupOf.mpr ?_)
    have h : ⁅y.val⁻¹, x.val⁻¹⁆ ∈ gam G (i + 1) :=
      gam_mem (inv_mem y.property) (inv_mem x.property) (by omega)
    simpa [commutatorElement_def, mul_assoc] using h

/-- A factor of the lower central series, written additively. -/
private def Layer (G : Type) [Group G] (i : ℕ) : Type :=
  Additive (gam G i ⧸ (gam G (i + 1)).subgroupOf (gam G i))

private instance instAddCommGroupLayer (i : ℕ) : AddCommGroup (Layer G i) :=
  inferInstanceAs (AddCommGroup (Additive (gam G i ⧸ (gam G (i + 1)).subgroupOf (gam G i))))

private instance instFiniteLayer [Finite G] (i : ℕ) : Finite (Layer G i) :=
  inferInstanceAs (Finite (gam G i ⧸ (gam G (i + 1)).subgroupOf (gam G i)))

/-- The class of an element in a factor of the lower central series. -/
private def cl (i : ℕ) (x : gam G i) : Layer G i := Additive.ofMul (QuotientGroup.mk x)

private lemma cl_mul {i : ℕ} (x y : gam G i) : cl i (x * y) = cl i x + cl i y := rfl

private lemma cl_one (i : ℕ) : cl i (1 : gam G i) = 0 := rfl

private lemma cl_eq_zero {i : ℕ} (x : gam G i) : cl i x = 0 ↔ x.val ∈ gam G (i + 1) :=
  (QuotientGroup.eq_one_iff x).trans mem_subgroupOf

private lemma cl_surj {i : ℕ} (a : Layer G i) : ∃ x, cl i x = a :=
  QuotientGroup.mk_surjective (Additive.toMul a)

/-- The homomorphism from `Layer G i` induced by a homomorphism on `gam G i` trivial on
`gam G (i + 1)`. -/
private def lift {A : Type} [AddCommGroup A] {i : ℕ} (f : gam G i →* Multiplicative A)
    (h : ∀ x : gam G i, x.val ∈ gam G (i + 1) → f x = 1) : Layer G i →+ A :=
  MonoidHom.toAdditiveLeft (QuotientGroup.lift _ f (fun x hx => h x (mem_subgroupOf.mp hx)))

variable {p : ℕ}

/-- The direct sum of lower central factors indexed by `ℕ × ZMod p`. -/
private def Alg (G : Type) [Group G] (p : ℕ) : Type := ⨁ d : ℕ × ZMod p, Layer G d.1

private instance instAddCommGroupAlg : AddCommGroup (Alg G p) :=
  inferInstanceAs (AddCommGroup (⨁ d : ℕ × ZMod p, Layer G d.1))

/-- The homogeneous component. -/
private def comp (i : ℕ) (s : ZMod p) : Layer G i →+ Alg G p :=
  DirectSum.of (fun d : ℕ × ZMod p => Layer G d.1) (i, s)

/-- The homogeneous element given by a member of the lower central series. -/
private def el (i : ℕ) (s : ZMod p) (x : G) (hx : x ∈ gam G i) : Alg G p := comp i s (cl i ⟨x, hx⟩)

private lemma el_congr {i j : ℕ} {s t : ZMod p} {x y : G} (h : i = j) (h' : s = t) (h'' : x = y)
    (hx : x ∈ gam G i) (hy : y ∈ gam G j) : el i s x hx = el j t y hy := by
  subst h h' h''; rfl

private lemma el_mul {i : ℕ} (s : ZMod p) {x y : G} (hx : x ∈ gam G i) (hy : y ∈ gam G i) :
    el i s (x * y) (mul_mem hx hy) = el i s x hx + el i s y hy :=
  (congrArg (comp i s) (cl_mul ⟨x, hx⟩ ⟨y, hy⟩)).trans (map_add _ _ _)

private lemma el_zero {i : ℕ} (s : ZMod p) {x : G} (hx : x ∈ gam G i) (h : x ∈ gam G (i + 1)) :
    el i s x hx = 0 := by
  rw [el, (cl_eq_zero _).mpr h, map_zero]

private lemma el_inv {i : ℕ} (s : ZMod p) {x : G} (hx : x ∈ gam G i) :
    el i s x⁻¹ (inv_mem hx) = -el i s x hx := by
  rw [eq_neg_iff_add_eq_zero, ← el_mul s (inv_mem hx) hx]
  exact el_zero s _ (by rw [inv_mul_cancel]; exact one_mem _)

private lemma el_mod {i : ℕ} (s : ZMod p) {x y : G} (hx : x ∈ gam G i) (hy : y ∈ gam G i)
    (h : QuotientGroup.mk' (gam G (i + 1)) x = QuotientGroup.mk' (gam G (i + 1)) y) :
    el i s x hx = el i s y hy := by
  have hz : x * y⁻¹ ∈ gam G (i + 1) := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' (gam G (i + 1)) (x * y⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  rw [← sub_eq_zero, sub_eq_add_neg, ← el_inv, ← el_mul]
  exact el_zero s _ hz

private lemma el_conj {i : ℕ} (s : ZMod p) (g : G) {x : G} (hx : x ∈ gam G i) :
    el i s (g * x * g⁻¹) ((inferInstance : (gam G i).Normal).conj_mem x hx g) = el i s x hx := by
  apply el_mod
  have hz : ⁅g, x⁆ ∈ gam G (i + 1) := gam_mem (i := 0) (mem_top g) hx (by omega)
  have he : QuotientGroup.mk' (gam G (i + 1)) ⁅g, x⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hz
  rw [show g * x * g⁻¹ = ⁅g, x⁆ * x by simp [commutatorElement_def], map_mul, he, one_mul]

@[elab_as_elim]
private lemma el_induction {motive : Alg G p → Prop} (u : Alg G p)
    (hel : ∀ i s x hx, motive (el i s x hx))
    (hadd : ∀ u v, motive u → motive v → motive (u + v)) : motive u := by
  refine DirectSum.induction_on (motive := motive) u ?_ ?_ hadd
  · have h := hel 0 0 1 (one_mem _)
    rwa [el_zero 0 _ (one_mem _)] at h
  · rintro ⟨i, s⟩ a
    obtain ⟨x, rfl⟩ := cl_surj a
    exact hel i s x.val x.property

/-- Homomorphisms given on the homogeneous components. -/
private def total {A : Type} [AddCommGroup A] (f : ∀ i : ℕ, ZMod p → (Layer G i →+ A)) :
    Alg G p →+ A :=
  DirectSum.toAddMonoid (fun d : ℕ × ZMod p => f d.1 d.2)

private lemma total_el {A : Type} [AddCommGroup A] (f : ∀ i : ℕ, ZMod p → (Layer G i →+ A))
    (i : ℕ) (s : ZMod p) (x : G) (hx : x ∈ gam G i) :
    total f (el i s x hx) = f i s (cl i ⟨x, hx⟩) :=
  DirectSum.toAddMonoid_of (fun d : ℕ × ZMod p => f d.1 d.2) (i, s) _

/-- Bracketing with a fixed element. -/
private def inner (i : ℕ) (s : ZMod p) (x : gam G i) (j : ℕ) (t : ZMod p) : Layer G j →+ Alg G p :=
  lift
    { toFun := fun y => Multiplicative.ofAdd (el (i + j + 1) (s + t) ⁅x.val, y.val⁆
        (gam_mem x.property y.property le_rfl))
      map_one' := congrArg Multiplicative.ofAdd (el_zero _ _ (by
        rw [coe_one, commutatorElement_one_right]; exact one_mem _))
      map_mul' := by
        intro y z
        rw [← ofAdd_add]
        congr 1
        rw [← el_conj (s + t) y.val (gam_mem x.property z.property le_rfl), ← el_mul]
        exact el_congr rfl rfl (by
          rw [coe_mul, commutatorElement_mul_right_eq_mul_conj]; simp only [mul_assoc]) _ _ }
    (fun y hy => congrArg Multiplicative.ofAdd (el_zero _ _ (gam_mem x.property hy (by omega))))

private lemma inner_cl (i : ℕ) (s : ZMod p) (x : gam G i) (j : ℕ) (t : ZMod p) (y : gam G j) :
    inner i s x j t (cl j y) = el (i + j + 1) (s + t) ⁅x.val, y.val⁆
      (gam_mem x.property y.property le_rfl) := rfl

/-- The bracket of two homogeneous components. -/
private def pair (i : ℕ) (s : ZMod p) (j : ℕ) (t : ZMod p) : Layer G i →+ (Layer G j →+ Alg G p) :=
  lift
    { toFun := fun x => Multiplicative.ofAdd (inner i s x j t)
      map_one' := by
        refine congrArg Multiplicative.ofAdd (AddMonoidHom.ext fun a => ?_)
        obtain ⟨y, rfl⟩ := cl_surj a
        rw [inner_cl]
        exact el_zero _ _ (by rw [coe_one, commutatorElement_one_left]; exact one_mem _)
      map_mul' := by
        intro x z
        rw [← ofAdd_add]
        refine congrArg Multiplicative.ofAdd (AddMonoidHom.ext fun a => ?_)
        obtain ⟨y, rfl⟩ := cl_surj a
        rw [AddMonoidHom.add_apply, inner_cl, inner_cl, inner_cl]
        refine Eq.trans ?_ (add_comm _ _)
        rw [← el_conj (s + t) x.val (gam_mem z.property y.property le_rfl), ← el_mul]
        exact el_congr rfl rfl (by rw [coe_mul, commutatorElement_mul_left_eq_conj_mul]) _ _ }
    (fun x hx => by
      refine congrArg Multiplicative.ofAdd (AddMonoidHom.ext fun a => ?_)
      obtain ⟨y, rfl⟩ := cl_surj a
      rw [inner_cl]
      exact el_zero _ _ (gam_mem hx y.property (by omega)))

private lemma pair_cl (i : ℕ) (s : ZMod p) (x : gam G i) (j : ℕ) (t : ZMod p) (y : gam G j) :
    pair i s j t (cl i x) (cl j y) = el (i + j + 1) (s + t) ⁅x.val, y.val⁆
      (gam_mem x.property y.property le_rfl) := rfl

/-- The bracket as a biadditive map. -/
private def brk : Alg G p →+ (Alg G p →+ Alg G p) :=
  total fun i s => (total fun j t => (pair i s j t).flip).flip

private lemma brk_el {i j : ℕ} (s t : ZMod p) {x y : G} (hx : x ∈ gam G i) (hy : y ∈ gam G j) :
    brk (el i s x hx) (el j t y hy) = el (i + j + 1) (s + t) ⁅x, y⁆ (gam_mem hx hy le_rfl) := by
  rw [brk, total_el, AddMonoidHom.flip_apply, total_el, AddMonoidHom.flip_apply, pair_cl]

private lemma brk_skew (u v : Alg G p) : brk u v = -brk v u := by
  induction u using el_induction with
  | hadd u w hu hw => rw [map_add, AddMonoidHom.add_apply, hu, hw, map_add, neg_add]
  | hel i s x hx =>
    induction v using el_induction with
    | hadd u w hu hw => rw [map_add, hu, hw, map_add, AddMonoidHom.add_apply, neg_add]
    | hel j t y hy =>
      rw [brk_el, brk_el, ← el_inv]
      exact el_congr (by omega) (add_comm _ _) (commutatorElement_inv _ _).symm _ _

private lemma brk_self (u : Alg G p) : brk u u = 0 := by
  induction u using el_induction with
  | hadd u w hu hw =>
    rw [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hu, hw,
      brk_skew u w]
    simp
  | hel i s x hx =>
    rw [brk_el]
    exact el_zero _ _ (by rw [commutatorElement_self]; exact one_mem _)

/-- The Jacobi identity for the bracket. -/
private lemma brk_jacobi (u v w : Alg G p) :
    brk u (brk v w) = brk (brk u v) w + brk v (brk u w) := by
  induction u using el_induction with
  | hadd u u' hu hu' =>
    simp only [map_add, AddMonoidHom.add_apply, hu, hu']
    abel
  | hel i s x hx =>
    induction v using el_induction with
    | hadd u u' hu hu' =>
      simp only [map_add, AddMonoidHom.add_apply, hu, hu']
      abel
    | hel j t y hy =>
      induction w using el_induction with
      | hadd u u' hu hu' =>
        simp only [map_add, hu, hu']
        abel
      | hel k l z hz =>
        simp only [brk_el]
        let n := i + j + k + 2
        have hxy : ⁅x, y⁆ ∈ gam G (i + j + 1) := gam_mem hx hy le_rfl
        have hxz : ⁅x, z⁆ ∈ gam G (i + k + 1) := gam_mem hx hz le_rfl
        have hyz : ⁅y, z⁆ ∈ gam G (j + k + 1) := gam_mem hy hz le_rfl
        have h1 : ⁅x, ⁅y, z⁆⁆ ∈ gam G n := gam_mem hx hyz (by omega)
        have h2 : ⁅⁅x, y⁆, z⁆ ∈ gam G n := gam_mem hxy hz (by omega)
        have h3 : ⁅y, ⁅x, z⁆⁆ ∈ gam G n := gam_mem hy hxz (by omega)
        rw [el_congr (show i + (j + k + 1) + 1 = n by omega) (add_assoc s t l).symm rfl _ h1,
          el_congr (show i + j + 1 + k + 1 = n by omega) rfl rfl _ h2,
          el_congr (show j + (i + k + 1) + 1 = n by omega)
            (show t + (s + l) = s + t + l by abel) rfl _ h3, ← el_mul]
        apply el_mod
        let e := QuotientGroup.mk' (gam G (n + 1))
        have hc {a b : G} {m m' : ℕ} (ha : a ∈ gam G m) (hb : b ∈ gam G m')
            (h : n + 1 ≤ m + m' + 1) : Commute (e a) (e b) := by
          rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
          exact (QuotientGroup.eq_one_iff _).mpr (gam_mem ha hb h)
        have hcen {a : G} (ha : a ∈ gam G n) (g : G ⧸ gam G (n + 1)) : Commute (e a) g := by
          obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ g
          exact hc (m' := 0) ha (mem_top b) (by omega)
        change e _ = e _
        simp only [map_mul, map_commutatorElement]
        apply jacobi_group
        · simpa only [map_commutatorElement] using hc hxy hxz (by omega)
        · simpa only [map_commutatorElement] using hc hxz hyz (by omega)
        · simpa only [map_commutatorElement] using hc hxy hyz (by omega)
        · simpa only [map_commutatorElement] using hcen h2
        · simpa only [map_commutatorElement] using hcen h3

private instance instLieRingAlg : LieRing (Alg G p) where
  bracket u v := brk u v
  add_lie u v w := by change brk (u + v) w = brk u w + brk v w; rw [map_add]; rfl
  lie_add u v w := map_add (brk u) v w
  lie_self := brk_self
  leibniz_lie := brk_jacobi

private lemma lie_el {i j : ℕ} (s t : ZMod p) {x y : G} (hx : x ∈ gam G i) (hy : y ∈ gam G j) :
    ⁅el i s x hx, el j t y hy⁆ = el (i + j + 1) (s + t) ⁅x, y⁆ (gam_mem hx hy le_rfl) :=
  brk_el s t hx hy

/-- Translation of the cyclic degree. -/
private def shift (a : ZMod p) : Alg G p →+ Alg G p := total fun i s => comp i (s + a)

private lemma shift_el (a : ZMod p) (i : ℕ) (s : ZMod p) (x : G) (hx : x ∈ gam G i) :
    shift a (el i s x hx) = el i (s + a) x hx := total_el _ _ _ _ _

/-- The action of an automorphism. -/
private def act (φ : G ≃* G) : Alg G p →+ Alg G p := total fun i s => lift
  { toFun := fun x => Multiplicative.ofAdd (el i s (φ x.val) (gam_map φ x.property))
    map_one' := congrArg Multiplicative.ofAdd (el_zero _ _ (by
      rw [coe_one, map_one]; exact one_mem _))
    map_mul' := by
      intro x y
      rw [← ofAdd_add, ← el_mul]
      exact congrArg Multiplicative.ofAdd (el_congr rfl rfl (map_mul φ x.val y.val) _ _) }
  (fun _ hx => congrArg Multiplicative.ofAdd (el_zero _ _ (gam_map φ hx)))

private lemma act_el (φ : G ≃* G) (i : ℕ) (s : ZMod p) (x : G) (hx : x ∈ gam G i) :
    act φ (el i s x hx) = el i s (φ x) (gam_map φ hx) := total_el _ _ _ _ _

private lemma act_lie (φ : G ≃* G) (u v : Alg G p) : act φ ⁅u, v⁆ = ⁅act φ u, act φ v⁆ := by
  induction u using el_induction with
  | hadd u u' hu hu' => simp only [map_add, add_lie, hu, hu']
  | hel i s x hx =>
    induction v using el_induction with
    | hadd u u' hu hu' => simp only [map_add, lie_add, hu, hu']
    | hel j t y hy =>
      rw [lie_el, act_el, act_el, act_el, lie_el]
      exact el_congr rfl rfl (map_commutatorElement φ x y) _ _

private lemma shift_lie (a b : ZMod p) (u v : Alg G p) :
    ⁅shift a u, shift b v⁆ = shift (a + b) ⁅u, v⁆ := by
  induction u using el_induction with
  | hadd u u' hu hu' => simp only [map_add, add_lie, hu, hu']
  | hel i s x hx =>
    induction v using el_induction with
    | hadd u u' hu hu' => simp only [map_add, lie_add, hu, hu']
    | hel j t y hy =>
      rw [lie_el, shift_el, shift_el, shift_el, lie_el]
      exact el_congr rfl (by abel) rfl _ _

open GradedLie

/-- In degree `a`, the elements on which `act φ` agrees with `shift a`. -/
private def eig (φ : G ≃* G) : Space p (Alg G p) := fun a => (act φ).eqLocus (shift a)

private lemma mem_eig {φ : G ≃* G} {a : ZMod p} {u : Alg G p} : u ∈ eig φ a ↔ act φ u = shift a u :=
  Iff.rfl

private lemma eig_closed (φ : G ≃* G) :
    SetLike.GradedBracket (eig (p := p) φ) (eig (p := p) φ) := by
  apply gradedBracket_iff.mpr
  apply prod_point.mpr
  intro i j u hu v hv
  rw [mem_eig, act_lie, mem_eig.mp hu, mem_eig.mp hv, shift_lie]

/-- The span of the components of large degree. -/
private def deg (G : Type) [Group G] (p n : ℕ) : AddSubgroup (Alg G p) :=
  AddSubgroup.closure {u | ∃ i s x hx, n ≤ i ∧ el i s x hx = u}

private lemma deg_top (u : Alg G p) : u ∈ deg G p 0 := by
  induction u using el_induction with
  | hel i s x hx => exact AddSubgroup.subset_closure ⟨i, s, x, hx, Nat.zero_le _, rfl⟩
  | hadd u v hu hv => exact add_mem hu hv

private lemma deg_lie {n : ℕ} {u : Alg G p} (hu : u ∈ deg G p n) (v : Alg G p) :
    ⁅u, v⁆ ∈ deg G p (n + 1) := by
  induction hu using AddSubgroup.closure_induction with
  | zero => rw [zero_lie]; exact zero_mem _
  | add u u' _ _ hu hu' => rw [add_lie]; exact add_mem hu hu'
  | neg u _ hu => rw [neg_lie]; exact neg_mem hu
  | mem u hu =>
    obtain ⟨i, s, x, hx, hi, rfl⟩ := hu
    induction v using el_induction with
    | hadd v v' hv hv' => rw [lie_add]; exact add_mem hv hv'
    | hel j t y hy =>
      rw [lie_el]
      exact AddSubgroup.subset_closure ⟨_, _, _, _, by omega, rfl⟩

private lemma deg_bot {n : ℕ} (h : gam G n = ⊥) : deg G p n = ⊥ := by
  apply bot_unique
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨i, s, x, hx, hi, rfl⟩
  have hx' : x = 1 := Subgroup.mem_bot.mp (h ▸ lowerCentralSeries_antitone _ hi hx)
  exact AddSubgroup.mem_bot.mpr (el_zero _ _ (by rw [hx']; exact one_mem _))

private lemma action_deg (X : Space p (Alg G p)) (n : ℕ) (i : ZMod p) :
    action X X n i ≤ deg G p n := by
  induction n generalizing i with
  | zero => exact fun u _ => deg_top u
  | succ n ih =>
    have h : prod (action X X n) X ≤ fun _ => deg G p (n + 1) :=
      prod_point.mpr fun i j u hu v _ => deg_lie (ih i hu) v
    exact h i

/-- The coordinate of a homogeneous component. -/
private def pr (i : ℕ) (s : ZMod p) : Alg G p →+ Layer G i :=
  DFinsupp.evalAddMonoidHom (β := fun d : ℕ × ZMod p => Layer G d.1) (i, s)

private lemma pr_same {i : ℕ} (s : ZMod p) {x : G} (hx : x ∈ gam G i) :
    pr i s (el i s x hx) = cl i ⟨x, hx⟩ :=
  DirectSum.of_eq_same (β := fun d : ℕ × ZMod p => Layer G d.1) (i, s) _

private lemma pr_ne {i j : ℕ} {s t : ZMod p} {x : G} (hx : x ∈ gam G i) (h : (j, t) ≠ (i, s)) :
    pr j t (el i s x hx) = 0 :=
  DirectSum.of_eq_of_ne (β := fun d : ℕ × ZMod p => Layer G d.1) (i, s) (j, t) _ h

/-- The action of an automorphism on a factor of the lower central series. -/
private def lact (φ : G ≃* G) (i : ℕ) : Layer G i →+ Layer G i := lift
  { toFun := fun x => Multiplicative.ofAdd (cl i ⟨φ x.val, gam_map φ x.property⟩)
    map_one' := congrArg Multiplicative.ofAdd ((cl_eq_zero _).mpr (by
      change φ (1 : gam G i).val ∈ _
      rw [coe_one, map_one]; exact one_mem _))
    map_mul' := by
      intro x y
      rw [← ofAdd_add, ← cl_mul]
      exact congrArg (fun z => Multiplicative.ofAdd (cl i z))
        (Subtype.ext (map_mul φ x.val y.val)) }
  (fun _ hx => congrArg Multiplicative.ofAdd ((cl_eq_zero _).mpr (gam_map φ hx)))

private lemma lact_cl (φ : G ≃* G) (i : ℕ) (x : gam G i) :
    lact φ i (cl i x) = cl i ⟨φ x.val, gam_map φ x.property⟩ := rfl

private lemma pr_act (φ : G ≃* G) (i : ℕ) (s : ZMod p) (u : Alg G p) :
    pr i s (act φ u) = lact φ i (pr i s u) := by
  induction u using el_induction with
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hel j t x hx =>
    rw [act_el]
    by_cases h : (i, s) = (j, t)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [pr_same, pr_same, lact_cl]
    · rw [pr_ne _ h, pr_ne _ h, map_zero]

private lemma shift_zero (u : Alg G p) : shift 0 u = u := by
  induction u using el_induction with
  | hadd u v hu hv => rw [map_add, hu, hv]
  | hel j t x hx => rw [shift_el]; exact el_congr rfl (add_zero t) rfl _ _

/-- For distinct primes `p` and `q`, in a finite `q`-group with `φ ^ p = 1`, every fixed class of a
lower central factor has a representative fixed by `φ`. -/
private lemma fixed_class {q : ℕ} [Fact p.Prime] [Fact q.Prime] [Finite G] (hG : IsPGroup q G)
    (hne : q ≠ p) (φ : G ≃* G) (he : φ ^ p = 1) {i : ℕ} (a : Layer G i) (h : lact φ i a = a) :
    ∃ z : gam G i, z.val ∈ fixedSubgroup φ ∧ cl i z = a := by
  obtain ⟨x, rfl⟩ := cl_surj a
  let N := gam G (i + 1)
  have hN (z : G) : φ z ∈ N ↔ z ∈ N := by
    refine ⟨fun hz => ?_, gam_map φ⟩
    have h1 := gam_map φ.symm hz
    rwa [MulEquiv.symm_apply_apply] at h1
  have hx : (φ x.val)⁻¹ * x.val ∈ N := by
    rw [lact_cl] at h
    have h' := QuotientGroup.eq.mp (Additive.ofMul.injective h)
    exact mem_subgroupOf.mp h'
  obtain ⟨z, hz⟩ := fixed_fiber hG hne φ he N (QuotientGroup.mk' N x.val) (by
    intro z
    have h1 : QuotientGroup.mk' N x.val = QuotientGroup.mk' N (φ x.val) :=
      (QuotientGroup.eq.mpr hx).symm
    rw [h1]
    refine (QuotientGroup.eq (s := N)).trans ?_
    rw [← map_inv, ← map_mul, hN, ← h1]
    exact (QuotientGroup.eq (s := N)).symm)
  have hz' : z.val⁻¹ * x.val ∈ N := QuotientGroup.eq.mp hz
  have hmem : z.val ∈ gam G i := by
    have h1 : z.val⁻¹ * x.val ∈ gam G i := lowerCentralSeries_antitone _ (Nat.le_succ i) hz'
    have h2 := mul_mem x.property (inv_mem h1)
    rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h2
  exact ⟨⟨z.val, hmem⟩, z.property, congrArg Additive.ofMul
    (QuotientGroup.eq.mpr (mem_subgroupOf.mpr hz'))⟩

/-- The homomorphism sending `x` in `gam G i` to its homogeneous element in degree `(i, s)`. -/
private def span (i : ℕ) (s : ZMod p) : gam G i →* Multiplicative (Alg G p) where
  toFun x := Multiplicative.ofAdd (el i s x.val x.property)
  map_one' := congrArg Multiplicative.ofAdd (el_zero _ _ (one_mem _))
  map_mul' x y := by rw [← ofAdd_add, ← el_mul]; rfl

/-- The image of the fixed elements in a homogeneous component. -/
private def fixedPart (φ : G ≃* G) (i : ℕ) (s : ZMod p) : AddSubgroup (Alg G p) :=
  AddSubgroup.toSubgroup.symm (((fixedSubgroup φ).comap (gam G i).subtype).map (span i s))

private lemma fixedPart_thin (φ : G ≃* G) {r : ℕ} (hr : RankLE (fixedSubgroup φ) r) (i : ℕ)
    (s : ZMod p) : Thin (fixedPart φ i s) r := by
  unfold Thin fixedPart
  rw [OrderIso.apply_symm_apply]
  refine rankLE_surj _ ((span i s).subgroupMap_surjective _) ?_
  let f : ((fixedSubgroup φ).comap (gam G i).subtype) →* fixedSubgroup φ :=
    ((gam G i).subtype.comp (Subgroup.subtype _)).codRestrict _ (fun x => x.property)
  exact rankLE_inj f (fun x y h => Subtype.ext (Subtype.ext
    (congrArg (fun z : fixedSubgroup φ => z.val) h))) hr

private lemma comp_pr_sum (u : Alg G p) (S : AddSubgroup (Alg G p))
    (h : ∀ i s, comp i s (pr i s u) ∈ S) : u ∈ S := by
  classical
  have hu : (∑ d ∈ DFinsupp.support (β := fun d : ℕ × ZMod p => Layer G d.1) u,
      DirectSum.of (fun d : ℕ × ZMod p => Layer G d.1) d
        (DFinsupp.evalAddMonoidHom (β := fun d : ℕ × ZMod p => Layer G d.1) d u)) = u :=
    DirectSum.sum_support_of (β := fun d : ℕ × ZMod p => Layer G d.1) u
  rw [← hu]
  exact sum_mem fun d _ => h d.1 d.2

/-- For distinct primes `p` and `q`, let `G` be a finite `q`-group of class at most `c + 1` with
`φ ^ p = 1` and fixed subgroup of rank at most `r`. In the finite Lie ring `Alg G p` the degree
zero eigenspace has rank at most `p * (c + 1) * r`. -/
private lemma eig_zero_thin {q r c : ℕ} [Fact p.Prime] [Fact q.Prime] [Finite G] [Finite (Alg G p)]
    (hG : IsPGroup q G) (hne : q ≠ p) (φ : G ≃* G) (he : φ ^ p = 1)
    (hr : RankLE (fixedSubgroup φ) r) (hcl : gam G (c + 1) = ⊥) :
    Thin (eig (p := p) φ 0) (p * (c + 1) * r) := by
  have h := thin_sup (fun t : Fin (c + 1) × ZMod p => fixedPart φ t.1.val t.2)
    (fun t => fixedPart_thin φ hr _ _)
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm (c + 1) p] at h
  refine h.mono fun u hu => comp_pr_sum u _ fun i s => ?_
  have hu' : lact φ i (pr i s u) = pr i s u := by
    rw [← pr_act, mem_eig.mp hu, shift_zero]
  obtain ⟨z, hz, hzu⟩ := fixed_class hG hne φ he _ hu'
  rw [← hzu]
  by_cases hi : i < c + 1
  · refine (le_iSup (fun t : Fin (c + 1) × ZMod p => fixedPart φ t.1.val t.2) (⟨i, hi⟩, s)) ?_
    exact ⟨z, hz, rfl⟩
  · have hz1 : z.val ∈ gam G (i + 1) := by
      have h1 := lowerCentralSeries_antitone (⊤ : Subgroup G) (not_lt.mp hi) z.property
      rw [show (⊤ : Subgroup G).lowerCentralSeries (c + 1) = ⊥ from hcl, Subgroup.mem_bot] at h1
      rw [h1]; exact one_mem _
    rw [(cl_eq_zero z).mpr hz1, map_zero]
    exact zero_mem _

private lemma finite_alg [NeZero p] [Finite G] {n : ℕ} (hcl : gam G n = ⊥) : Finite (Alg G p) := by
  let f : Alg G p → ∀ t : Fin n × ZMod p, Layer G t.1.val := fun u t => pr t.1.val t.2 u
  refine Finite.of_injective f fun u v h => sub_eq_zero.mp ?_
  have hz : u - v ∈ (⊥ : AddSubgroup (Alg G p)) := by
    refine comp_pr_sum _ _ fun i s => ?_
    suffices h0 : pr i s (u - v) = 0 by rw [h0, map_zero]; exact zero_mem _
    by_cases hi : i < n
    · rw [map_sub, sub_eq_zero]
      exact congrFun h (⟨i, hi⟩, s)
    · obtain ⟨z, hz⟩ := cl_surj (pr i s (u - v))
      have h1 := lowerCentralSeries_antitone (⊤ : Subgroup G) (not_lt.mp hi) z.property
      rw [show (⊤ : Subgroup G).lowerCentralSeries n = ⊥ from hcl, Subgroup.mem_bot] at h1
      rw [← hz, cl_eq_zero, h1]
      exact one_mem _
  exact AddSubgroup.mem_bot.mp hz

private lemma el_pow {i : ℕ} (s : ZMod p) {x : G} (hx : x ∈ gam G i) (n : ℕ) :
    el i s (x ^ n) (pow_mem hx n) = n • el i s x hx := by
  induction n with
  | zero => rw [zero_nsmul]; exact el_zero _ _ (by rw [pow_zero]; exact one_mem _)
  | succ n ih =>
    rw [succ_nsmul, ← ih, ← el_mul]
    exact el_congr rfl rfl (pow_succ x n) _ _

private lemma pgroup_alg {q : ℕ} [Fact q.Prime] [Finite G] (hG : IsPGroup q G) :
    IsPGroup q (Multiplicative (Alg G p)) := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  have h (u : Alg G p) : (q ^ n) • u = 0 := by
    induction u using el_induction with
    | hadd u v hu hv => rw [nsmul_add, hu, hv, add_zero]
    | hel i s x hx =>
      rw [← el_pow]
      exact el_zero _ _ (by rw [← hn, pow_card_eq_one']; exact one_mem _)
  exact fun u => ⟨n, congrArg Multiplicative.ofAdd (h u.toAdd)⟩

section Averages

variable [NeZero p]

/-- For `p ≠ 0` and `x ∈ gam G i`, the element `p • el i 0 x hx` minus the sum of `el i s x hx`
over all cyclic degrees `s`. -/
private def avg (i : ℕ) (x : G) (hx : x ∈ gam G i) : Alg G p :=
  p • el i 0 x hx - ∑ s : ZMod p, el i s x hx

private lemma sum_el_add (i : ℕ) (a : ZMod p) (x : G) (hx : x ∈ gam G i) :
    ∑ s : ZMod p, el i (s + a) x hx = ∑ s : ZMod p, el i s x hx :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

private lemma avg_lie {i j : ℕ} {x y : G} (hx : x ∈ gam G i) (hy : y ∈ gam G j) :
    ⁅avg (p := p) i x hx, avg j y hy⁆ =
      p • avg (p := p) (i + j + 1) ⁅x, y⁆ (gam_mem hx hy le_rfl) := by
  simp only [avg, lie_sub, sub_lie, lie_nsmul, nsmul_lie, sum_lie, lie_sum, lie_el]
  simp only [add_zero, zero_add, sum_el_add, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, ← Finset.smul_sum, smul_sub]
  abel

/-- For `p ≠ 0` and `x ∈ gam G i`, the sum over `s : ZMod p` of the homogeneous elements of
`(φ ^ s.val) x` in degrees `(i, b - a * s)`. -/
private def orbitSum (φ : G ≃* G) (i : ℕ) (a b : ZMod p) (x : G) (hx : x ∈ gam G i) : Alg G p :=
  ∑ s : ZMod p, el i (b - a * s) ((φ ^ s.val) x) (gam_map _ hx)

private lemma pow_val_add_one (φ : G ≃* G) (he : φ ^ p = 1) (s : ZMod p) :
    φ ^ (s + 1).val = φ * φ ^ s.val := by
  rw [← pow_succ', ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, ← pow_eq_pow_mod _ he]

private lemma orbitSum_mem (φ : G ≃* G) (he : φ ^ p = 1) (i : ℕ) (a b : ZMod p) (x : G)
    (hx : x ∈ gam G i) : orbitSum φ i a b x hx ∈ eig φ a := by
  rw [mem_eig, orbitSum, map_sum, map_sum]
  simp only [act_el, shift_el]
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun s => ?_
  refine el_congr rfl ?_ ?_ _ _
  · rw [Equiv.coe_addRight]; ring
  · rw [Equiv.coe_addRight, pow_val_add_one φ he]; rfl

/-- For prime `p`, `φ ^ p = 1` and `x ∈ gam G i`, the normalised element `avg i x hx` belongs to
the sum of the eigenspaces of `φ`. -/
private lemma avg_mem [Fact p.Prime] (φ : G ≃* G) (he : φ ^ p = 1) (i : ℕ) (x : G)
    (hx : x ∈ gam G i) :
    avg i x hx ∈ ⨆ a, eig (p := p) φ a := by
  have key : avg (p := p) i x hx = ∑ a : ZMod p, orbitSum φ i a 0 x hx -
      ∑ b : ZMod p, orbitSum φ i 0 b x hx := by
    have h2 : ∑ b : ZMod p, orbitSum φ i 0 b x hx =
        ∑ s : ZMod p, ∑ b : ZMod p, el i (b - 0 * s) ((φ ^ s.val) x) (gam_map _ hx) :=
      Finset.sum_comm
    have h3 : ∑ a : ZMod p, orbitSum φ i a 0 x hx =
        ∑ s : ZMod p, ∑ a : ZMod p, el i (0 - a * s) ((φ ^ s.val) x) (gam_map _ hx) :=
      Finset.sum_comm
    rw [h2, h3, ← Finset.sum_sub_distrib, Finset.sum_eq_single (0 : ZMod p)]
    · rw [avg]
      congr 1
      · rw [Finset.sum_congr rfl (fun a _ => el_congr rfl (show (0 : ZMod p) - a * 0 = 0 by ring)
          (show (φ ^ (0 : ZMod p).val) x = x by rw [ZMod.val_zero, pow_zero]; rfl) _ hx),
          Finset.sum_const, Finset.card_univ, ZMod.card]
      · exact Finset.sum_congr rfl (fun a _ => el_congr rfl (by ring)
          (by rw [ZMod.val_zero, pow_zero]; rfl) _ _)
    · intro s _ hs
      rw [sub_eq_zero]
      refine Fintype.sum_equiv (Equiv.mulRight₀ (-s) (neg_ne_zero.mpr hs)) _ _ fun a => ?_
      exact el_congr rfl (by simp) rfl _ _
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [key]
  refine sub_mem (sum_mem fun a _ => ?_) (sum_mem fun b _ => ?_)
  · exact le_iSup (eig (p := p) φ) a (orbitSum_mem φ he i a 0 x hx)
  · exact le_iSup (eig (p := p) φ) 0 (orbitSum_mem φ he i 0 b x hx)

private lemma avg_mul (i : ℕ) {x y : G} (hx : x ∈ gam G i) (hy : y ∈ gam G i) :
    avg (p := p) i (x * y) (mul_mem hx hy) = avg i x hx + avg i y hy := by
  have h (s : ZMod p) : el i s (x * y) (mul_mem hx hy) = el i s x hx + el i s y hy :=
    el_mul s hx hy
  simp only [avg, h, Finset.sum_add_distrib, smul_add]
  abel

private lemma avg_one (i : ℕ) : avg (p := p) i (1 : G) (one_mem _) = 0 := by
  have h (s : ZMod p) : el i s (1 : G) (one_mem _) = 0 := el_zero _ _ (one_mem _)
  simp only [avg, h, smul_zero, Finset.sum_const_zero, sub_zero]

private lemma avg_detect [Fact p.Prime] {q c n : ℕ} [Fact q.Prime] (hG : IsPGroup q G) (hne : q ≠ p)
    (hcl : gam G (c + 1) = ⊥) {x : G} (hx : x ∈ gam G c)
    (h : (p ^ n) • avg (p := p) c x hx = 0) : x = 1 := by
  have h01 : ((c, (1 : ZMod p)) : ℕ × ZMod p) ≠ (c, 0) := fun h => one_ne_zero (Prod.mk.inj h).2
  have hs : ∑ s : ZMod p, pr c 1 (el c s x hx) = cl c ⟨x, hx⟩ := by
    rw [Finset.sum_eq_single (1 : ZMod p), pr_same]
    · exact fun s _ hs => pr_ne hx (fun h => hs (Prod.mk.inj h).2.symm)
    · exact fun h => absurd (Finset.mem_univ _) h
  have h1 := congrArg (pr c 1) h
  rw [map_nsmul, avg, map_sub, map_nsmul, pr_ne hx h01, map_sum, hs, smul_zero, zero_sub, smul_neg,
    map_zero, neg_eq_zero] at h1
  have h2 (m : ℕ) : m • cl c ⟨x, hx⟩ = cl c ((⟨x, hx⟩ : gam G c) ^ m) := by
    induction m with
    | zero => rw [zero_nsmul, pow_zero, cl_one]
    | succ m ih => rw [succ_nsmul, ih, pow_succ, cl_mul]
  rw [h2, cl_eq_zero, hcl, Subgroup.mem_bot, coe_pow] at h1
  obtain ⟨k, hk⟩ := hG x
  have hco : Nat.Coprime (p ^ n) (q ^ k) := Nat.Coprime.pow _ _
    ((Nat.coprime_primes Fact.out Fact.out).mpr hne.symm)
  have h3 : x ^ Nat.gcd (p ^ n) (q ^ k) = 1 := pow_gcd_eq_one.mpr ⟨h1, hk⟩
  rwa [hco, pow_one] at h3

/-- For distinct primes `p` and `q` and a `q`-group `G` of class at most `c + 1` with `φ ^ p = 1`,
a model of `G` from the family `eig φ` in the graded Lie ring. -/
private noncomputable def model [Fact p.Prime] {q c : ℕ} [Fact q.Prime] (hG : IsPGroup q G)
    (hne : q ≠ p) (φ : G ≃* G) (he : φ ^ p = 1) (hcl : gam G (c + 1) = ⊥) :
    Model G (eig (p := p) φ) c := by
  classical
  let f : ℕ → G → Alg G p := fun i x => if h : x ∈ gam G i then (p ^ i) • avg i x h else 0
  have hf {i : ℕ} {x : G} (h : x ∈ gam G i) : f i x = (p ^ i) • avg i x h := dite_eq_left h
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hf (mem_top x : x ∈ gam G 0)]
    exact nsmul_mem (avg_mem φ he 0 x _) _
  · intro i
    rw [hf (one_mem (gam G i)), avg_one, smul_zero]
  · intro i x hx y hy
    rw [hf hx, hf hy, hf (mul_mem hx hy), avg_mul i hx hy, smul_add]
  · intro i x hx y
    have hy : y ∈ gam G 0 := mem_top y
    have hxy : ⁅x, y⁆ ∈ gam G (i + 1) := gam_mem hx hy le_rfl
    rw [hf hx, hf hy, hf hxy, pow_zero, one_nsmul, nsmul_lie, avg_lie hx hy, pow_succ, mul_smul]
  · intro x hx h
    rw [hf hx] at h
    exact avg_detect hG hne hcl hx h

end Averages

end Group

end LowerCentral

namespace GradedLie

open LowerCentral

/-- For distinct primes `p` and `q`, a finite `q`-group of class at most `c + 1` with an
automorphism `φ` satisfying `φ ^ p = 1` and fixed-subgroup rank at most `r` satisfies
`build p q r c G`. -/
private theorem model_exists {G : Type} [Group G] {p r c : ℕ} {q : ℕ} [Finite G] (hp : p.Prime)
    (hq : q.Prime) (hne : q ≠ p) (hG : IsPGroup q G) (φ : G ≃* G) (he : φ ^ p = 1)
    (hr : RankLE (fixedSubgroup φ) r)
    (hcl : (⊤ : Subgroup G).lowerCentralSeries (c + 1) = ⊥) : build p q r c G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have := finite_alg (p := p) hcl
  refine ⟨Alg G p, inferInstance, inferInstance, pgroup_alg hG, eig φ, eig_closed φ,
    eig_zero_thin hG hne φ he hr hcl, ?_, ⟨model hG hne φ he hcl⟩⟩
  exact bot_unique fun i => (action_deg _ _ i).trans (deg_bot hcl).le

end GradedLie

/-- There are functions `f` and `g` such that `ClassReduction.Drop p r (f p) (r * g r p)` holds for
every prime `p` and every natural number `r`. The quotient-rank bound is zero when `r = 0`. -/
private theorem exists_drop : ∃ (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ),
    ∀ p r : ℕ, p.Prime → ClassReduction.Drop p r (f p) (r * g r p) := by
  let f := GradedLie.classBound
  let g := fun r p => p * GradedLie.entireCost p (p * (f p + 1) * r) (f p + 1)
  refine ⟨f, g, ?_⟩
  intro p r hp q hq hne G _ _ hG φ he hr hcl
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨L, inst, hfin, hL, X, hx, h0, hn, ⟨M⟩⟩ :=
    GradedLie.model_exists hp hq hne hG φ he hr hcl
  obtain ⟨J, _, _, hcost, hnil⟩ := GradedLie.large_nilpotent hL hx h0 hn
  have hh : NilpotentByRankLE G (f p) (g r p) := M.pullback hcost hnil
  refine hh.mono le_rfl ?_
  by_cases h : r = 0
  · subst r
    simp [g, GradedLie.zero_cost]
  · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)

/-- There are functions `f` and `g` such that `PrimePowerCase p r (f p) (g r p)` holds for every
prime `p` and every natural number `r`. -/
public theorem exists_primePower_bound : ∃ (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ),
    ∀ p r : ℕ, p.Prime → PrimePowerCase p r (f p) (g r p) := by
  obtain ⟨f, g, h⟩ := exists_drop
  refine ⟨fun p => max 1 (ClassReduction.finalClass p (f p)),
    fun r p => max (SamePrime.autBound (p * r))
      (ClassReduction.finalRank p r (f p) (r * g r p)), ?_⟩
  intro p r hp q hq G _ _ hG φ hφ hr
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  by_cases hqp : q = p
  · subst q
    exact (SamePrime.samePrime hG φ hφ hr).mono (le_max_left _ _) (le_max_left _ _)
  · have h0 := h p 0 hp
    rw [zero_mul] at h0
    exact (ClassReduction.from_drop hG hp hqp hφ hr (h p r hp) h0).mono (le_max_right _ _)
      (le_max_right _ _)

end MathlibExt.GroupTheory.PrimeOrderAutomorphism.Internal
