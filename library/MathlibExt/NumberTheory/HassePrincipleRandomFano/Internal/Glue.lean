/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Pairs
public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Algebra
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coefficient vectors as points of Euclidean space
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open Finset

variable {d n : ℕ}

/-- The Euclidean space of real coefficient vectors. -/
abbrev Sp (d n : ℕ) := EuclideanSpace ℝ (Mon d n)

/-- Integer coefficient vectors inside the Euclidean space. -/
noncomputable def toE (a : Vec d n) : Sp d n := WithLp.toLp 2 fun m => (a m : ℝ)

/-- The coordinates of `toE a` are the coefficients of `a` cast to `ℝ`. -/
lemma toE_apply (a : Vec d n) (m : Mon d n) : toE a m = a m := rfl

private lemma toE_add (a b : Vec d n) : toE (a + b) = toE a + toE b := by
  ext m; simp [toE]

/-- The embedding `toE` of integer coefficient vectors is injective. -/
lemma toE_injective : Function.Injective (toE (d := d) (n := n)) := by
  intro a b h
  funext m
  have := congrArg (fun u : Sp d n => u m) h
  simpa [toE] using this

/-- The additive map behind `toE`. -/
noncomputable def toEHom : Vec d n →+ Sp d n where
  toFun := toE
  map_zero' := by ext m; simp [toE]
  map_add' := by exact toE_add

/-- Integer points of the coefficient space. -/
noncomputable def Zint (d n : ℕ) : AddSubgroup (Sp d n) := (toEHom (d := d) (n := n)).range

/-- The norm of `toE a` is `lengthVec d n a`. -/
lemma norm_toE (a : Vec d n) : ‖toE a‖ = lengthVec d n a := by
  rw [EuclideanSpace.norm_eq, lengthVec]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [toE, Real.norm_eq_abs, sq_abs]

/-- The monomial vector of an integer point. -/
def nu (x : Fin (n + 1) → ℤ) : Vec d n := fun m => ∏ i, x i ^ (m.1 i)

/-- Integer evaluation is the dot product of the coefficient and monomial vectors. -/
lemma ev_eq_sum (a : Vec d n) (x : Fin (n + 1) → ℤ) : ev d n a x = ∑ m, a m * nu x m := rfl

/-- Integer evaluation cast to `ℝ` is the inner product of the embedded coefficient and monomial
vectors. -/
lemma ev_eq_inner (a : Vec d n) (x : Fin (n + 1) → ℤ) :
    (ev d n a x : ℝ) = inner ℝ (toE a) (toE (nu (d := d) x)) := by
  simp [ev_eq_sum, toE, PiLp.inner_apply, mul_comm]

/-- A closed ball about zero contains only finitely many integral coefficient vectors. -/
lemma zint_finite (R : ℝ) : {u : Sp d n | u ∈ Zint d n ∧ ‖u‖ ≤ R}.Finite := by
  refine ((bounded_finite (d := d) (n := n) R).image toE).subset ?_
  rintro u ⟨⟨a, rfl⟩, hu⟩
  refine ⟨a, ?_, rfl⟩
  change lengthVec d n a ≤ R
  rw [← norm_toE]; exact hu

/-- The pair of values at two points, as a real linear map. -/
noncomputable def vals (x y : Fin (n + 1) → ℤ) : Sp d n →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun u := ![inner ℝ u (toE (nu (d := d) x)), inner ℝ u (toE (nu (d := d) y))]
  map_add' u v := by ext i; fin_cases i <;> simp [inner_add_left]
  map_smul' r u := by ext i; fin_cases i <;> simp [inner_smul_left]

open Classical in
/-- For the value pair realised by `g`, the count in `forms d n A` equals the number of integral
points of norm at most `A` in `toE g + ker (vals x y)`. -/
lemma cnt_eq (A : ℝ) (x y : Fin (n + 1) → ℤ) (g : Vec d n) :
    cnt (forms d n A) x y (ev d n g x) (ev d n g y) =
      ({u : Sp d n | u ∈ Zint d n ∧ u - toE g ∈ LinearMap.ker (vals x y) ∧ ‖u‖ ≤ A}.ncard : ℝ) := by
  unfold cnt
  congr 1
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun u hu => (hu.1.choose)) ?_ ?_ ?_
  · rintro u ⟨hZ, hk, hA⟩
    have hc := hZ.choose_spec
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, forms, Set.Finite.mem_toFinset]
    have hc' : toE hZ.choose = u := hc
    refine ⟨by rw [← norm_toE, hc']; exact hA, ?_, ?_⟩
    · have := congrFun (LinearMap.mem_ker.mp hk) 0
      simp only [vals, LinearMap.coe_mk, AddHom.coe_mk, map_sub, Pi.sub_apply,
        Matrix.cons_val_zero, Pi.zero_apply, sub_eq_zero] at this
      exact_mod_cast (show ((ev d n hZ.choose x : ℤ) : ℝ) = ev d n g x by
        rw [ev_eq_inner, ev_eq_inner, hc', this])
    · have := congrFun (LinearMap.mem_ker.mp hk) 1
      simp only [vals, LinearMap.coe_mk, AddHom.coe_mk, map_sub, Pi.sub_apply,
        Matrix.cons_val_one, Pi.zero_apply, sub_eq_zero] at this
      have this' : inner ℝ u (toE (nu (d := d) y)) = inner ℝ (toE g) (toE (nu (d := d) y)) := by
        simpa using this
      exact_mod_cast (show ((ev d n hZ.choose y : ℤ) : ℝ) = ev d n g y by
        rw [ev_eq_inner, ev_eq_inner, hc', this'])
  · intro u v hu hv h
    rw [← hu.1.choose_spec, ← hv.1.choose_spec]
    change toE _ = toE _
    rw [h]
  · intro a ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, forms, Set.Finite.mem_toFinset] at ha
    obtain ⟨hA, hx, hy⟩ := ha
    have hZ : toE a ∈ Zint d n := ⟨a, rfl⟩
    refine ⟨toE a, ⟨hZ, ?_, by rw [norm_toE]; exact hA⟩, ?_⟩
    · rw [LinearMap.mem_ker]
      ext i; fin_cases i
      · simp only [vals, LinearMap.coe_mk, AddHom.coe_mk, map_sub, Pi.sub_apply,
          Matrix.cons_val_zero, Pi.zero_apply, sub_eq_zero, Fin.zero_eta]
        rw [← ev_eq_inner, ← ev_eq_inner, hx]
      · simp only [vals, LinearMap.coe_mk, AddHom.coe_mk, map_sub, Pi.sub_apply,
          Matrix.cons_val_one, Pi.zero_apply, sub_eq_zero, Fin.mk_one]
        rw [← ev_eq_inner, ← ev_eq_inner, hy]
    · exact toE_injective hZ.choose_spec

/-- If integral vectors of norm at most `D` span `V`, it has an injective parametrisation of
dimension `r = finrank ℝ V` taking integer vectors to integral vectors and mapping `[0,1)ʳ` into the
closed ball of radius `rD`. -/
lemma exists_param (V : Submodule ℝ (Sp d n)) (S : Set (Sp d n)) (hSV : Submodule.span ℝ S = V)
    (hSZ : S ⊆ Zint d n) {D : ℝ} (hD : ∀ v ∈ S, ‖v‖ ≤ D) :
    ∃ r : ℕ, ∃ Φ : (Fin r → ℝ) →ₗ[ℝ] Sp d n, Function.Injective Φ ∧ LinearMap.range Φ = V ∧
      (∀ m : Fin r → ℤ, Φ (fun i => (m i : ℝ)) ∈ Zint d n) ∧
      (∀ s : Fin r → ℝ, (∀ i, 0 ≤ s i ∧ s i < 1) → ‖Φ s‖ ≤ r * D) ∧
      r = Module.finrank ℝ V := by
  classical
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℝ S
  have hbfin : b.Finite := hli.set_finite_of_isNoetherian
  let B := hbfin.toFinset
  let e := B.equivFin.symm
  let v : Fin B.card → Sp d n := fun i => (e i : Sp d n)
  have hv : ∀ i, v i ∈ b := fun i => hbfin.mem_toFinset.mp (e i).2
  have hvli : LinearIndependent ℝ v := by
    have : v = (Subtype.val : b → Sp d n) ∘ (fun i => ⟨v i, hv i⟩) := rfl
    rw [this]
    refine hli.comp _ fun i j h => ?_
    have : (e i : Sp d n) = e j := by
      have := congrArg Subtype.val h; simpa [v] using this
    exact e.injective (Subtype.ext this)
  have hrange : Set.range v = b := by
    ext u; constructor
    · rintro ⟨i, rfl⟩; exact hv i
    · intro hu
      refine ⟨e.symm ⟨u, hbfin.mem_toFinset.mpr hu⟩, ?_⟩
      simp [v]
  refine ⟨B.card, Fintype.linearCombination ℝ v,
    hvli.fintypeLinearCombination_injective, ?_, ?_, ?_,
    ?_⟩
  · rw [Fintype.range_linearCombination, hrange, hspan, hSV]
  · intro m
    rw [Fintype.linearCombination_apply]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [show ((m i : ℝ)) • v i = m i • v i from (Int.cast_smul_eq_zsmul ℝ (m i) (v i))]
    exact AddSubgroup.zsmul_mem _ (hSZ (hbS (hv i))) _
  · intro t ht
    rw [Fintype.linearCombination_apply]
    calc ‖∑ i, t i • v i‖ ≤ ∑ i, ‖t i • v i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin B.card, D := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht i).1]
          calc t i * ‖v i‖ ≤ 1 * ‖v i‖ := by gcongr; exact (ht i).2.le
            _ ≤ D := by rw [one_mul]; exact hD _ (hbS (hv i))
      _ = B.card * D := by simp
  · rw [← hSV, ← hspan, ← hrange, finrank_span_eq_card hvli, Fintype.card_fin]

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
