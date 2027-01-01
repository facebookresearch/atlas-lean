/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Solvable
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.LinearCombination

/-!
# Automorphisms fixing only the identity conjugacy class (Kourovka Notebook Problem 3.51)

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026) (not read; unverified), Archive of Solved Problems, Problem 3.51 (A. I.
Saksonov). UnsolvedMath record UM-00700200 (`KOU-3.51`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`Φ` is a subgroup of `MulAut G`. "Leaves only the identity class fixed" means that no conjugacy
class of a non-identity element is mapped onto itself by every element of `Φ`: for each `g ≠ 1` some
`φ ∈ Φ` maps `g` outside its class (`¬ IsConj (φ g) g`). This is the reading of Fine, who restates
the problem as: must a finite group with no characteristic conjugacy class of non-trivial elements
be soluble? (Taking `Φ = Aut(G)` gives the weakest hypothesis, so the two forms are equivalent.)

We use the augmentation subgroup of a regular wreath product over `A₅`, with coefficients modulo
its order. There are more rows than possible row values, so every element has two identical rows.
Conjugation in the ambient wreath product detects the top component; elementary changes of rows
then detect every nonzero element of the base.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AutomorphismsFixingOnlyIdentityClassKourovka3Problem51Wanted

/-- The group `Φ` of automorphisms of `G` leaves only the identity conjugacy class fixed: every
conjugacy class of a non-identity element `g` is moved by some `φ ∈ Φ`, that is, `φ(g)` is not
conjugate to `g`. -/
def FixesOnlyIdentityClass {G : Type*} [Group G] (Φ : Subgroup (MulAut G)) : Prop :=
  ∀ g : G, g ≠ 1 → ∃ φ ∈ Φ, ¬ IsConj (φ g) g

/-- Kourovka 3.51 (A. I. Saksonov): every finite group `G` with a group `Φ` of automorphisms
leaving only the identity conjugacy class fixed is soluble. -/
def solubleIfAutomorphismsFixOnlyIdentityClass : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (Φ : Subgroup (MulAut G)),
    FixesOnlyIdentityClass Φ → Group.IsSolvable G

private abbrev Coeff (A : Type) [Fintype A] := ZMod (Fintype.card A)
private abbrev Wreath (A I : Type) [Group A] [Fintype A] :=
  RegularWreathProduct (I → Multiplicative (Coeff A)) A

section Construction

variable {A I : Type} [Group A] [Fintype A]

-- Inverse indexing turns the action on each row into right translation.
private def row (w : Wreath A I) (i : I) (x : A) : Coeff A := (w.left x⁻¹ i).toAdd

private lemma row_mul (v w : Wreath A I) (i : I) (x : A) :
    row (v * w) i x = row v i x + row w i (x * v.right) := by
  simp only [row, mul_inv_rev]
  rfl

private def ofRows (a : A) (v : I → A → Coeff A) : Wreath A I :=
  ⟨fun x i ↦ .ofAdd (v i x⁻¹), a⟩

private lemma row_ofRows (a : A) (v : I → A → Coeff A) (i : I) (x : A) :
    row (ofRows a v) i x = v i x := by simp [row, ofRows]

private def mass (A I : Type) [Group A] [Fintype A] :
    Wreath A I →* I → Multiplicative (Coeff A) where
  toFun w i := .ofAdd (∑ x, row w i x)
  map_one' := by funext i; change (∑ _ : A, (0 : Coeff A)) = 0; simp
  map_mul' v w := by
    funext i
    change (∑ x, row (v * w) i x) = (∑ x, row v i x) + ∑ x, row w i x
    simp only [row_mul, Finset.sum_add_distrib]
    exact congrArg (_ + ·) (Equiv.sum_comp (Equiv.mulRight v.right) (row w i))

private abbrev Aug (A I : Type) [Group A] [Fintype A] := (mass A I).ker

private lemma zero_mass (g : Aug A I) (i : I) : ∑ x, row g.val i x = 0 :=
  congrFun (show mass A I g.val = 1 from g.property) i

private lemma aug_ext {g h : Aug A I} (ha : g.val.right = h.val.right)
    (hv : ∀ i x, row g.val i x = row h.val i x) : g = h := by
  apply Subtype.ext
  apply RegularWreathProduct.ext _ ha
  funext x i
  apply Multiplicative.toAdd.injective
  simpa only [row, inv_inv] using hv i x⁻¹

/-- A period of a function of total mass one is trivial: its order divides both the modulus
and the mass, by summing over the cosets of the cyclic subgroup it generates. -/
private lemma period_eq_one (a : A) (u : A → Coeff A) (hs : ∑ x, u x = 1)
    (hu : ∀ x, u (x * a) = u x) : a = 1 := by
  classical
  let H := Subgroup.zpowers a
  let v (q : A ⧸ H) := u q.out
  let e : A ≃ (A ⧸ H) × H := Subgroup.groupEquivQuotientProdSubgroup
  have hpow (x : A) (k : ℕ) : u (x * a ^ k) = u x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, hu, ih]
  have he (x : A) : v (e x).1 = u x := by
    let y := (x : A ⧸ H).out
    have hmem : y⁻¹ * x ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' (x : A ⧸ H))
    obtain ⟨k, hk⟩ : ∃ k : ℕ, a ^ k = y⁻¹ * x :=
      (isOfFinOrder_of_finite a).mem_powers_iff_mem_zpowers.mpr hmem
    change u y = u x
    simpa only [hk, mul_inv_cancel_left] using (hpow y k).symm
  have hcard : Fintype.card H = orderOf a :=
    (Nat.card_eq_fintype_card (α := H)).symm.trans (Nat.card_zpowers a)
  have hm : (orderOf a : Coeff A) * (∑ q, v q) = 1 := by
    simpa only [he, hs, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard, ← Finset.mul_sum] using (e.sum_comp (fun p : (A ⧸ H) × H ↦ v p.1)).symm
  have hc := (ZMod.isUnit_iff_coprime (orderOf a) (Fintype.card A)).mp (IsUnit.of_mul_eq_one _ hm)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc dvd_rfl orderOf_dvd_card)

/-- A characteristic class can be conjugated back after putting a unit mass in just one row.
The resulting centralizer element has row difference of mass one and period `g.right`. -/
private lemma fixed_top (g : Aug A I) (fixed : ∀ φ : MulAut (Aug A I), IsConj (φ g) g)
    {i j : I} (hne : i ≠ j) (he : row g.val i = row g.val j) : g.val.right = 1 := by
  classical
  let d : Wreath A I := ofRows 1 fun l x ↦ if l = i ∧ x = 1 then 1 else 0
  obtain ⟨k, hk⟩ := isConj_iff.mp (fixed (MulAut.conjNormal d))
  let c : Wreath A I := k.val * d
  have hcomm : c * g.val = g.val * c := by
    have h := congrArg Subtype.val (mul_inv_eq_iff_eq_mul.mp hk)
    change k.val * (d * g.val * d⁻¹) = g.val * k.val at h
    calc
      _ = (k.val * (d * g.val * d⁻¹)) * d := by simp [c, mul_assoc]
      _ = _ := by rw [h, mul_assoc]
  have hm (l : I) : (∑ x, row c l x) = ∑ x, row d l x := by
    have hz : mass A I c = mass A I d := by
      rw [show c = k.val * d from rfl, map_mul, show mass A I k.val = 1 from k.property, one_mul]
    exact congrFun hz l
  apply period_eq_one g.val.right (fun x ↦ row c i x - row c j x)
  · simp [Finset.sum_sub_distrib, hm, d, row_ofRows, hne.symm]
  · intro x
    have h₁ := congrArg (fun w : Wreath A I ↦ row w i x) hcomm
    have h₂ := congrArg (fun w : Wreath A I ↦ row w j x) hcomm
    simp only [row_mul, he] at h₁ h₂
    linear_combination h₂ - h₁

-- Reflect row i across row k: vᵢ ↦ vₖ - vᵢ. For k ≠ i this is an involution
-- commuting with translations.
private def reflect [DecidableEq I] (i k : I) (g : Aug A I) : Aug A I :=
  ⟨ofRows g.val.right (fun l x ↦ if l = i then row g.val k x - row g.val i x else row g.val l x), by
    change mass A I _ = 1
    funext l
    change (∑ x, row (ofRows _ _) l x) = 0
    by_cases hl : l = i <;> simp [row_ofRows, hl, Finset.sum_sub_distrib, zero_mass]⟩

private lemma row_reflect [DecidableEq I] (i k l : I) (g : Aug A I) (x : A) :
    row (reflect i k g).val l x =
      if l = i then row g.val k x - row g.val i x else row g.val l x := by
  simp only [reflect, row_ofRows]

private def reflectAut [DecidableEq I] (i k : I) (hk : k ≠ i) : MulAut (Aug A I) := by
  have inv : Function.Involutive (reflect (A := A) i k) := by
    intro g
    refine aug_ext ?_ ?_
    · rfl
    intro l x
    by_cases hl : l = i <;> simp [row_reflect, hl, hk]
  exact
    { toFun := reflect i k
      invFun := reflect i k
      left_inv := inv
      right_inv := inv
      map_mul' := by
        intro g h
        refine aug_ext ?_ ?_
        · rfl
        intro l x
        change row (reflect i k (g * h)).val l x =
          row ((reflect i k g).val * (reflect i k h).val) l x
        have ha : (reflect i k g).val.right = g.val.right := rfl
        by_cases hl : l = i <;> simp [row_mul, row_reflect, hl, ha, sub_add_sub_comm] }

private lemma fixed_base (g : Aug A I) (fixed : ∀ φ : MulAut (Aug A I), IsConj (φ g) g)
    {i j : I} (hne : i ≠ j) (he : row g.val i = row g.val j) (ha : g.val.right = 1) : g = 1 := by
  classical
  have hrel (k : I) (hk : k ≠ i) (x : A) : row g.val k x - row g.val i x = row g.val j x := by
    let φ : MulAut (Aug A I) := reflectAut i k hk
    obtain ⟨w, hw⟩ := isConj_iff.mp (fixed φ).symm
    have hc := congrArg Subtype.val (mul_inv_eq_iff_eq_mul.mp hw)
    change w.val * g.val = (reflect i k g).val * w.val at hc
    have h₁ := congrArg (fun z : Wreath A I ↦ row z i x) hc
    have h₂ := congrArg (fun z : Wreath A I ↦ row z j x) hc
    have hra : (reflect i k g).val.right = 1 := ha
    simp only [row_mul, row_reflect, ite_true, ite_eq_right hne.symm, hra, mul_one, he] at h₁ h₂
    rw [he]
    linear_combination h₂ - h₁
  have hz (x : A) : row g.val j x = 0 := by simpa [he] using (hrel j hne.symm x).symm
  apply aug_ext ha
  intro l x
  change row g.val l x = 0
  by_cases hl : l = i
  · simp [hl, he, hz]
  · simpa [he, hz] using hrel l hl x

private lemma only_identity [Finite I] (hI : Nat.card (A → Coeff A) < Nat.card I) :
    FixesOnlyIdentityClass (⊤ : Subgroup (MulAut (Aug A I))) := by
  classical
  intro g hg
  by_contra h
  have hf (φ : MulAut (Aug A I)) : IsConj (φ g) g :=
    Classical.byContradiction fun hn ↦ h ⟨φ, Subgroup.mem_top φ, hn⟩
  let _ : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (row g.val)
    (by simpa only [Nat.card_eq_fintype_card] using hI)
  exact hg (fixed_base g hf hne he (fixed_top g hf hne he))

private lemma top_solvable (h : Group.IsSolvable (Aug A I)) : Group.IsSolvable A := by
  let π : Aug A I →* A := RegularWreathProduct.rightHom.comp (mass A I).ker.subtype
  apply Group.isSolvable_of_surjective (f := π)
  intro a
  refine ⟨⟨ofRows a (fun _ _ ↦ 0), ?_⟩, rfl⟩
  change mass A I _ = 1
  funext i
  change (∑ x, row (ofRows a (fun _ _ ↦ 0)) i x) = 0
  simp [row_ofRows]

end Construction

private lemma solvable_of_claim (A : Type) [Group A] [Finite A]
    (h : solubleIfAutomorphismsFixOnlyIdentityClass) : Group.IsSolvable A := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let I := Fin (Nat.card (A → Coeff A) + 1)
  let _ : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  have hI : Nat.card (A → Coeff A) < Nat.card I := by
    rw [Nat.card_fin]
    exact Nat.lt_succ_self _
  exact top_solvable (A := A) (I := I) (h (Aug A I) ⊤ (only_identity (A := A) (I := I) hI))

/--
Resolved false: Fine (Theorem 2) constructs, for every finite group `A`, a finite group `G = H ⋊ A`
with `H` solvable and no characteristic conjugacy class of non-trivial cyclic subgroups; for
non-solvable `A` (e.g. `A₅`) the group `G` is non-soluble and `Φ = Aut(G)` fixes no non-identity
conjugacy class. The Kourovka Archive answers 3.51 "No, not always". Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue
(2026) (not read; unverified), Archive of Solved Problems, Problem 3.51 (A. I. Saksonov); resolution: Y.
Fine, Characteristic classes of involutions in nonsolvable groups, J. Group Theory 22 (2019), no. 6,
1077-1087, Section 1, Question 1 (Kourovka 3.51 in the form: must a finite group with no
characteristic conjugacy class of non-trivial elements be solvable?) and Theorem 2: for every finite
group `A` there is a finite group `G = H ⋊ A`, `H` solvable, with no characteristic conjugacy class
of non-trivial cyclic subgroups; the paper states that Theorem 2 answers Question 1 in the negative;
Kourovka Archive of Solved Problems, Problem 3.51: No, not always,
https://doi.org/10.1515/jgth-2019-0040.
-/
public theorem solubleIfAutomorphismsFixOnlyIdentityClass_refuted :
    ¬ solubleIfAutomorphismsFixOnlyIdentityClass := by
  classical
  intro h
  let A := alternatingGroup (Fin 5)
  have hsol : Group.IsSolvable A := solvable_of_claim A h
  have : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  have hc : IsMulCommutative A := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hsol⟩⟩
  have := (alternatingGroup.isMulCommutative_iff_card_le_three (α := Fin 5)).mp hc
  simp at this

end MathlibExt.GroupTheory.AutomorphismsFixingOnlyIdentityClassKourovka3Problem51Wanted
