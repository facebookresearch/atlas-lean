/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.GradedFiniteness
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring

/-!
# Hilbert series of sums and shifted products of subspaces

A finite collection of free summands with assigned degrees occurs in two different ambient
spaces. Compute the series before mapping into either space. For nested pairs, comparison
of the two series reduces to subquotients of a sum and an intersection.
-/

@[expose] public noncomputable section

namespace MathlibExt.OrbitSeries

open Module PowerSeries

variable {k M N ι : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
variable {P Q : ℕ → Submodule k M}

/-- The series of zero subspaces is zero. -/
@[simp] theorem hilbert_bot : hilbert (⊥ : ℕ → Submodule k M) = 0 := by
  ext; simp [hilbert]

/-- The Hilbert series is unchanged by mapping each piece along a fixed injective linear map. -/
theorem hilbert_map (P : ℕ → Submodule k M) {f : M →ₗ[k] N} (hf : Function.Injective f) :
    hilbert (fun m => (P m).map f) = hilbert P := by
  ext m
  rw [hilbert, hilbert, coeff_mk, coeff_mk, ← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj (f := f.domRestrict (P m))
      (fun _ _ e => Subtype.ext (hf e))]

/-- The series of sums and intersections of two families of finite-dimensional subspaces
add to the sum of the original series, by `Submodule.finrank_sup_add_finrank_inf_eq`. -/
theorem hilbert_sup_inf (hp : ∀ m, FiniteDimensional k (P m))
    (hq : ∀ m, FiniteDimensional k (Q m)) :
    hilbert (P ⊔ Q) + hilbert (P ⊓ Q) = hilbert P + hilbert Q := by
  ext m
  simp only [map_add, hilbert, coeff_mk, ← Nat.cast_add]
  exact congrArg Nat.cast (Submodule.finrank_sup_add_finrank_inf_eq (P m) (Q m))

/-- The family of tuples whose `i`th entry in degree `m` lies in `P (m - d i)` if
`d i ≤ m` and is zero otherwise. -/
def shiftedPi (d : ι → ℕ) (P : ℕ → Submodule k M) (m : ℕ) : Submodule k (ι → M) :=
  Submodule.pi Set.univ fun i => if d i ≤ m then P (m - d i) else ⊥

/-- Membership in the shifted product is the componentwise delayed membership test. -/
theorem mem_shiftedPi {d : ι → ℕ} {m : ℕ} {v : ι → M} : v ∈ shiftedPi d P m ↔
    ∀ i, if d i ≤ m then v i ∈ P (m - d i) else v i = 0 := by
  simp only [shiftedPi, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  apply forall_congr'
  intro i
  split <;> simp

/-- Inclusion of families is preserved by forming the product with fixed delays. -/
theorem shiftedPi_mono (d : ι → ℕ) (h : Q ≤ P) : shiftedPi d Q ≤ shiftedPi d P := by
  intro m
  apply Submodule.pi_mono
  intro i _
  split
  · exact h _
  · exact le_rfl

private def piSpace (V : ι → Submodule k M) :
    (Submodule.pi Set.univ V) ≃ₗ[k] ((i : ι) → V i) where
  toFun v i := ⟨v.val i, v.property i (Set.mem_univ i)⟩
  invFun v := ⟨fun i => (v i).val, fun i _ => (v i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite-dimensional pieces remain finite-dimensional after a finite product with delays. -/
theorem finite_shiftedPi [Finite ι] (d : ι → ℕ) (h : ∀ m, FiniteDimensional k (P m)) (m : ℕ) :
    FiniteDimensional k (shiftedPi d P m) := by
  let V (i : ι) := if d i ≤ m then P (m - d i) else ⊥
  have hf (i : ι) : FiniteDimensional k (V i) :=
    Submodule.finiteDimensional_of_le (show V i ≤ P (m - d i) by unfold V; split <;> simp)
  exact Module.Finite.of_injective (piSpace V).toLinearMap (piSpace V).injective

/-- When every factor has the same independent pieces, those product pieces are independent. -/
theorem independent_pi (ι : Type*) (h : iSupIndep P) :
    iSupIndep (shiftedPi (0 : ι → ℕ) P) := by
  rw [iSupIndep_def] at h ⊢
  intro m
  apply Submodule.disjoint_def.mpr
  intro v hv hw
  funext i
  have he : v i ∈ P m := by simpa using mem_shiftedPi.mp hv i
  have hle : (⨆ j, ⨆ _ : j ≠ m, shiftedPi (0 : ι → ℕ) P j) ≤
      (⨆ j, ⨆ _ : j ≠ m, P j).comap (LinearMap.proj i) := by
    apply iSup₂_le
    intro j hj w hw
    have hwi : w i ∈ P j := by simpa using mem_shiftedPi.mp hw i
    exact (le_iSup₂_of_le j hj le_rfl : P j ≤ (⨆ a, ⨆ _ : a ≠ m, P a)) hwi
  exact Submodule.disjoint_def.mp (h m) (v i) he (hle hw)

/-- The series of a finite product of delayed finite-dimensional families is the sum of
the delayed series, by `Module.finrank_pi_fintype`. -/
theorem hilbert_shiftedPi [Fintype ι] (d : ι → ℕ) (h : ∀ m, FiniteDimensional k (P m)) :
    hilbert (shiftedPi d P) = ∑ i, X ^ d i * hilbert P := by
  ext m
  let V (i : ι) := if d i ≤ m then P (m - d i) else ⊥
  have hf (i : ι) : FiniteDimensional k (V i) :=
    Submodule.finiteDimensional_of_le (show V i ≤ P (m - d i) by unfold V; split <;> simp)
  have he : finrank k (shiftedPi d P m) = ∑ i, finrank k (V i) :=
    (piSpace V).finrank_eq.trans (Module.finrank_pi_fintype k)
  rw [hilbert, coeff_mk, he, Nat.cast_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_X_pow_mul']
  split
  · rename_i hi
    rw [show V i = P (m - d i) by simp [V, hi], hilbert, coeff_mk]
  · rename_i hi
    rw [show V i = ⊥ by simp [V, hi]]
    simp

/-- The two coefficients at a common exponent add over a finite sum of rational series. -/
theorem PoleJet.sum {F : ι → PowerSeries ℚ} {a b : ι → ℚ} {n : ℕ} (s : Finset ι)
    (h : ∀ i ∈ s, PoleJet (F i) n (a i) (b i)) :
    PoleJet (∑ i ∈ s, F i) n (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PoleJet.zero n
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- For a finite family of delays, the leading coefficient at exponent `n` is multiplied
by the cardinality. The next is multiplied by the cardinality and decreased by the sum
of the delays times the original leading coefficient. -/
theorem PoleJet.shifts [Fintype ι] {F : PowerSeries ℚ} {n : ℕ} {a b : ℚ}
    (h : PoleJet F n a b) (d : ι → ℕ) :
    PoleJet (∑ i, X ^ d i * F) n (Fintype.card ι * a)
      (Fintype.card ι * b - (∑ i, (d i : ℚ)) * a) := by
  simpa only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] using PoleJet.sum (F := fun i => X ^ d i * F)
      (a := fun _ => a) (b := fun i => b - d i * a) Finset.univ (fun i _ => h.delay (d i))

/-- For nested families with finite-dimensional larger pieces, a difference of shifted
product series has second coefficient multiplied by the cardinality when its unshifted
counterpart has vanishing leading term at the same exponent. -/
theorem PoleJet.shiftedPi_sub [Fintype ι] {n : ℕ} {b : ℚ}
    (h : PoleJet (hilbert P - hilbert Q) n 0 b) (d : ι → ℕ)
    (hp : ∀ m, FiniteDimensional k (P m)) (le : Q ≤ P) :
    PoleJet (hilbert (shiftedPi d P) - hilbert (shiftedPi d Q)) n 0 (Fintype.card ι * b) := by
  have hq (m : ℕ) := Submodule.finiteDimensional_of_le (le m)
  rw [hilbert_shiftedPi d hp, hilbert_shiftedPi d hq, ← Finset.sum_sub_distrib]
  simpa only [mul_sub, mul_zero, sub_zero] using h.shifts d

end MathlibExt.OrbitSeries
