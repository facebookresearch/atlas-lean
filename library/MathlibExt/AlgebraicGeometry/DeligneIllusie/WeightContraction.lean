/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.FrobeniusMonomials
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Projection to weight zero

For one coordinate let I be contraction by the dual coordinate times that
coordinate. The Cartan operator dI + Id counts the exponent of the coordinate
plus the number of occurrences of its differential. Subtracting the (p−1)st
power of this operator from the identity kills precisely the nonzero weights.
On cycles the subtracted term is a boundary.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie

open KaehlerDifferential ExteriorAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra (ZMod p) A]

abbrev Forms (p : ℕ) (A : Type) [CommRing A] [Algebra (ZMod p) A] :=
  ExteriorAlgebra A Ω[A⁄ZMod p]

namespace Weight

variable (v : Dual A Ω[A⁄ZMod p])

def interior : Forms p A →ₗ[A] Forms p A :=
  CliffordAlgebra.contractLeft (Q := 0) v

theorem interior_mul (x : Ω[A⁄ZMod p]) (y : Forms p A) :
    interior v (ι A x * y) = v x • y - ι A x * interior v y :=
  CliffordAlgebra.contractLeft_ι_mul (Q := 0) v x y

def lie : Forms p A →+ Forms p A :=
  (deRham (ZMod p) A).comp (interior v).toAddMonoidHom +
    (interior v).toAddMonoidHom.comp (deRham (ZMod p) A)

theorem lie_apply (x : Forms p A) :
    lie v x = deRham (ZMod p) A (interior v x) + interior v (deRham (ZMod p) A x) := rfl

theorem lie_d (x : Forms p A) :
    lie v (deRham (ZMod p) A x) = deRham (ZMod p) A (lie v x) := by
  rw [lie_apply, lie_apply, map_add, deRham_deRham, deRham_deRham, map_zero, add_zero, zero_add]

theorem lie_smul (a : A) (x : Forms p A) :
    lie v (a • x) = v (D (ZMod p) A a) • x + a • lie v x := by
  rw [lie_apply, lie_apply, map_smul, deRham_smul, deRham_smul, map_add, interior_mul,
    map_smul, smul_add]
  abel

theorem lie_exact_mul (a : A) (x : Forms p A) :
    lie v (ι A (D (ZMod p) A a) * x) =
      ι A (D (ZMod p) A (v (D (ZMod p) A a))) * x + ι A (D (ZMod p) A a) * lie v x := by
  have e (y : Ω[A⁄ZMod p]) : CliffordAlgebra.involute (ι A y) = -ι A y :=
    CliffordAlgebra.involute_ι (Q := 0) _
  rw [lie_apply, lie_apply, interior_mul, map_sub, deRham_smul, deRham_mul,
    deRham_mul, deRham_ι_D, zero_mul, zero_mul, zero_add, zero_add, e, neg_mul,
    neg_mul, map_neg, interior_mul, mul_add]
  abel

variable (x : Fin d → A) (b : Basis (Fin d) A Ω[A⁄ZMod p])

def euler (j : Fin d) : Dual A Ω[A⁄ZMod p] := x j • b.coord j

variable (hb : ∀ i, b i = D (ZMod p) A (x i))

theorem euler_apply (j i : Fin d) : euler x b j (b i) = if i = j then x i else 0 := by
  by_cases h : i = j
  · subst i
    simp [euler]
  · simp [euler, h, Ne.symm h]

include hb in
theorem euler_product (j : Fin d) (w : Residues p d) :
    euler x b j (D (ZMod p) A (powerProduct x w)) = (w j).val • powerProduct x w := by
  have h (s : Finset (Fin d)) :
      euler x b j (D (ZMod p) A (∏ i ∈ s, x i ^ (w i).val)) =
        if j ∈ s then (w j).val • (∏ i ∈ s, x i ^ (w i).val) else 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Derivation.leibniz, map_add, map_smul, map_smul, ih,
        Derivation.leibniz_pow, map_nsmul, map_smul, ← hb, euler_apply]
      by_cases hij : i = j
      · subst i
        rw [ite_eq_right hi, ite_eq_left rfl, ite_eq_left (Finset.mem_insert_self _ _),
          smul_zero, zero_add,
          smul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, smul_eq_mul]
        cases he : (w j).val with
        | zero => simp
        | succ k => rw [Nat.succ_sub_one, pow_succ]; ring
      · simp only [ite_eq_right hij, smul_zero, add_zero, Finset.mem_insert, Ne.symm hij, false_or]
        split <;> simp [nsmul_eq_mul, mul_left_comm]
  simpa only [powerProduct, Finset.mem_univ, ite_true] using h Finset.univ

include hb in
theorem lie_wedge (j : Fin d) {r : ℕ} (f : Fin r → Fin d) :
    lie (euler x b j) (ιMulti A r (b ∘ f)) =
      (∑ k, if f k = j then 1 else 0 : ℕ) • ιMulti A r (b ∘ f) := by
  induction r with
  | zero =>
    rw [ιMulti_zero_apply, lie_apply, deRham_one, map_zero, add_zero,
      show interior (euler x b j) 1 = 0 from CliffordAlgebra.contractLeft_one _ _]
    simp
  | succ r ih =>
    rw [ιMulti_succ_apply, Fin.sum_univ_succ, add_smul]
    change lie _ (ι A (b (f 0)) * ιMulti A r (b ∘ (f ∘ Fin.succ))) = _
    rw [hb (f 0), lie_exact_mul, ← hb, euler_apply, ih (f ∘ Fin.succ), mul_smul_comm]
    split <;> simp [hb, Function.comp_def, Matrix.vecTail]

include hb in
theorem lie_monomial (j : Fin d) (w : Residues p d) {r : ℕ} (f : Fin r → Fin d) :
    lie (euler x b j) (powerProduct x w • ιMulti A r (b ∘ f)) =
      ((w j).val + ∑ k, if f k = j then 1 else 0 : ℕ) •
        (powerProduct x w • ιMulti A r (b ∘ f)) := by
  rw [lie_smul, euler_product x b hb, lie_wedge x b hb, add_smul, smul_assoc,
    smul_comm (powerProduct x w)]

def filterOne : Forms p A →+ Forms p A :=
  AddMonoidHom.id _ - AddMonoidHom.mk' ((lie v)^[p - 1]) (by
    intro x y
    generalize p - 1 = n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
        Function.iterate_succ_apply'])

theorem filterOne_apply (z : Forms p A) :
    filterOne v z = z - (lie v)^[p - 1] z := by
  rfl

theorem filterOne_d (z : Forms p A) :
    filterOne v (deRham (ZMod p) A z) = deRham (ZMod p) A (filterOne v z) := by
  rw [filterOne_apply, filterOne_apply, map_sub]
  exact congrArg (_ - ·) ((show Function.Commute (lie v) (deRham (ZMod p) A)
    from lie_d v).iterate_left (p - 1) z)

theorem filterOne_eigen (z : Forms p A) (n : ℕ) (hz : lie v z = n • z) :
    filterOne v z = if p ∣ n then z else 0 := by
  have h (m : ℕ) : (lie v)^[m] z = (n ^ m : ZMod p) • z := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply, hz, show ((lie v)^[m]) (n • z) =
        n • ((lie v)^[m] z) from ((show Function.Commute (lie v) (n • ·)
          from fun x => map_nsmul _ _ x).iterate_left m z), ih, pow_succ',
        ← Nat.cast_smul_eq_nsmul (ZMod p), mul_smul]
  rw [filterOne_apply, h]
  split
  · rename_i hn
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hn, zero_pow (by
      have := (Fact.out : p.Prime).two_le
      omega), zero_smul, sub_zero]
  · rename_i hn
    rw [ZMod.pow_card_sub_one_eq_one (mt (ZMod.natCast_eq_zero_iff _ _).mp hn),
      one_smul, sub_self]

theorem filterOne_boundary (z : Forms p A) (hz : deRham (ZMod p) A z = 0) :
    ∃ y, deRham (ZMod p) A y = z - filterOne v z := by
  let a := (lie v)^[p - 2] z
  have ha : deRham (ZMod p) A a = 0 := by
    unfold a
    rw [← (show Function.Commute (lie v) (deRham (ZMod p) A)
      from lie_d v).iterate_left (p - 2) z, hz]
    exact Function.iterate_fixed (map_zero (lie v)) _
  refine ⟨interior v a, ?_⟩
  have e : p - 1 = p - 2 + 1 := by
    have := (Fact.out : p.Prime).two_le
    omega
  rw [filterOne_apply, sub_sub_cancel, e, Function.iterate_succ_apply', lie_apply]
  change _ = _ + interior v (deRham (ZMod p) A a)
  rw [ha, map_zero, add_zero]

def project : List (Fin d) → (Forms p A →+ Forms p A)
  | [] => AddMonoidHom.id _
  | j :: js => (filterOne (euler x b j)).comp (project js)

theorem project_d (js : List (Fin d)) (z : Forms p A) :
    project x b js (deRham (ZMod p) A z) = deRham (ZMod p) A (project x b js z) := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [project, AddMonoidHom.comp_apply, ih, filterOne_d]; rfl

theorem project_smul (js : List (Fin d)) (a : A) (z : Forms p A) :
    project x b js (a ^ p • z) = a ^ p • project x b js z := by
  have hp : (p : A) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) A), ZMod.natCast_self, map_zero]
  induction js with
  | nil => rfl
  | cons j js ih =>
    have hc : Function.Commute (lie (euler x b j)) (fun t => a ^ p • t) := by
      intro t
      dsimp
      rw [lie_smul, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, hp, zero_smul,
        map_zero, zero_smul, zero_add]
    rw [project, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ih, filterOne_apply,
      filterOne_apply, smul_sub]
    exact congrArg (_ - ·) (hc.iterate_left _ _)

theorem project_boundary (js : List (Fin d)) (z : Forms p A) (hz : deRham (ZMod p) A z = 0) :
    ∃ y, deRham (ZMod p) A y = z - project x b js z := by
  induction js with
  | nil => exact ⟨0, by rw [map_zero]; exact (sub_self z).symm⟩
  | cons j js ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := filterOne_boundary (euler x b j) (project x b js z)
      (by rw [← project_d, hz, map_zero])
    exact ⟨u + v, by rw [map_add, hu, hv, sub_add_sub_cancel]; rfl⟩

variable {r : ℕ}

def residue (p : ℕ) [Fact p.Prime] (f : Fin r → Fin d) : Residues p d :=
  fun j => ⟨if j ∈ Finset.univ.image f then p - 1 else 0, by
    have := (Fact.out : p.Prime).pos
    split <;> omega⟩

theorem residue_weight (w : Residues p d) (f : Fin r → Fin d) (hf : Function.Injective f)
    (j : Fin d) :
    p ∣ ((w j).val + ∑ k, if f k = j then 1 else 0 : ℕ) ↔ w j = residue p f j := by
  have hp := (Fact.out : p.Prime).pos
  have hw := (w j).isLt
  rw [Fin.ext_iff]
  unfold residue
  by_cases h : j ∈ Finset.univ.image f
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
    simp only [ite_eq_left h, hf.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine ⟨fun hd => ?_, fun e => ?_⟩
    · have := Nat.le_of_dvd (by omega) hd
      omega
    · rw [e, Nat.sub_add_cancel hp]
  · have e (k) : f k ≠ j := fun he => h (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, he⟩)
    simp only [ite_eq_right h, ite_eq_right (e _), Finset.sum_const_zero, add_zero]
    exact ⟨fun hd => by by_contra hn; exact hw.not_ge (Nat.le_of_dvd (by omega) hd),
      fun he => he ▸ dvd_zero p⟩

theorem residue_wedge (f : Fin r → Fin d) (hf : Function.Injective f) :
    powerProduct x (residue p f) • ιMulti A r (b ∘ f) =
      ιMulti A r (fun i => x (f i) ^ (p - 1) • b (f i)) := by
  rw [AlternatingMap.map_smul_univ]
  suffices powerProduct x (residue p f) = ∏ i, x (f i) ^ (p - 1) by rw [this]; rfl
  rw [← Finset.prod_image hf.injOn (f := fun i => x i ^ (p - 1))]
  unfold powerProduct
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f)) (by
    intro i _ hi
    simp [residue, hi])]
  exact Finset.prod_congr rfl fun i hi => by simp [residue, hi]

abbrev all (x : Fin d → A) (b : Basis (Fin d) A Ω[A⁄ZMod p]) :=
  project x b (List.finRange d)

include hb in
theorem project_monomial (w : Residues p d) (f : Fin r → Fin d) (hf : Function.Injective f) :
    all x b (powerProduct x w • ιMulti A r (b ∘ f)) =
      if w = residue p f then powerProduct x w • ιMulti A r (b ∘ f) else 0 := by
  classical
  let z := powerProduct x w • ιMulti A r (b ∘ f)
  have h (js : List (Fin d)) :
      project x b js z = if ∀ j ∈ js, w j = residue p f j then z else 0 := by
    induction js with
    | nil => simp [project]
    | cons j js ih =>
      rw [project, AddMonoidHom.comp_apply, ih]
      by_cases he : ∀ k ∈ js, w k = residue p f k
      · rw [ite_eq_left he, filterOne_eigen _ z _ (lie_monomial x b hb j w f)]
        simp only [residue_weight w f hf, List.forall_mem_cons]
        exact if_congr (and_iff_left he).symm rfl rfl
      · rw [ite_eq_right he, map_zero]
        simp [he]
  simpa only [all, List.mem_finRange, forall_const, true_implies, ← funext_iff] using
    h (List.finRange d)

end Weight

end MathlibExt.AlgebraicGeometry.DeligneIllusie
