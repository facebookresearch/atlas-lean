/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.IntegralProjective.Tail
public import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.FreeModule.Int
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Trace

/-!
# Stabilization of tails over finite integral group rings

For two-sided ideals `J ≤ I ≤ L` of equal additive rank with `I * J = J`, the
regular trace gives `|G| L ≤ I`, independently of the index of `J` in `L`.
Thus after the rank drops stop, the tails are detected in a finite quotient.
-/

noncomputable section

namespace IntegralProjective

open Module MonoidAlgebra LinearMap

private theorem clearIndex {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {N : Submodule ℤ M} (h : finrank ℤ N = finrank ℤ M) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ x : M, d • x ∈ N := by
  let b := Submodule.smithNormalFormOfRankEq (finBasis ℤ M) h
  exact ⟨N.toAddSubgroup.index, b.toAddSubgroup_index_ne_zero_iff.mpr rfl,
    N.toAddSubgroup.nsmul_index_mem⟩

private theorem image_mem {R : Type*} [Ring R] {I J : Ideal R} [I.IsTwoSided]
    (hm : I * J = J) (b : J →ₗ[R] R) (x : J) : b x ∈ I := by
  have h : (x : R) ∈ I * J := by rw [hm]; exact x.property
  suffices ∃ hx : (x : R) ∈ J, b ⟨x, hx⟩ ∈ I from this.choose_spec
  refine Submodule.smul_induction_on (I := I) (N := J)
    (p := fun z => ∃ hz : z ∈ J, b ⟨z, hz⟩ ∈ I) h ?_ ?_
  · intro r hr y hy
    refine ⟨J.mul_mem_left r hy, ?_⟩
    change b (r • (⟨y, hy⟩ : J)) ∈ I
    rw [map_smul, smul_eq_mul]
    exact I.mul_mem_right _ hr
  · rintro y z ⟨hy', hy⟩ ⟨hz', hz⟩
    refine ⟨J.add_mem hy' hz', ?_⟩
    change b ((⟨y, hy'⟩ : J) + ⟨z, hz'⟩) ∈ I
    rw [map_add]
    exact I.add_mem hy hz

variable {G : Type*} [Group G]

local notation "A" => MonoidAlgebra ℤ G

private def action (J : Ideal A) (z : A) : J →ₗ[ℤ] J :=
  (mulLeft ℤ z).restrict (p := J.restrictScalars ℤ) (q := J.restrictScalars ℤ)
    fun _ h => J.mul_mem_left z h

variable [Fintype G]

private theorem trace_regular (z : A) :
    trace ℤ A (mulLeft ℤ z) = Fintype.card G • z.coeff 1 := by
  classical
  rw [trace_eq_matrix_trace ℤ (MonoidAlgebra.basis G ℤ), Matrix.trace]
  change ∑ i : G, toMatrix _ _ _ i i = _
  simp only [toMatrix_apply, mulLeft_apply, MonoidAlgebra.basis_apply]
  change ∑ i : G, (z * single i 1).coeff i = _
  simp

private theorem trace_action (J : Ideal A) (z : A) (d : ℕ) (hd : d ≠ 0)
    (h : ∀ y : A, d • (z * y) ∈ J) :
    trace ℤ J (action J z) = Fintype.card G • z.coeff 1 := by
  let f : A →ₗ[ℤ] J := (d • mulLeft ℤ z).codRestrict (J.restrictScalars ℤ) h
  let g : J →ₗ[ℤ] A := (J.restrictScalars ℤ).subtype
  have hf : f.comp g = d • action J z := rfl
  have hg : g.comp f = d • mulLeft ℤ z := rfl
  have ht := trace_comp_comm' f g
  rw [hf, hg, map_nsmul, map_nsmul, trace_regular, nsmul_eq_mul, nsmul_eq_mul] at ht
  exact (mul_left_cancel₀ (Int.natCast_ne_zero.mpr hd) ht).symm

/-- Extend an integral functional on a left ideal equivariantly, by using all
translates of the functional as its group coefficients. -/
private def dual (J : Ideal A) (c : J →ₗ[ℤ] ℤ) : J →ₗ[A] A where
  toFun x := ofCoeff (Finsupp.equivFunOnFinite.symm fun g : G => c (of ℤ G g⁻¹ • x))
  map_add' x y := by
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro g
    change c (of ℤ G g⁻¹ • (x + y)) = c (of ℤ G g⁻¹ • x) + c (of ℤ G g⁻¹ • y)
    rw [smul_add, map_add]
  map_smul' a x := by
    let b := fun y : J => ofCoeff (Finsupp.equivFunOnFinite.symm fun g : G => c (of ℤ G g⁻¹ • y))
    change b (a • x) = a * b x
    induction a using MonoidAlgebra.induction_on with
    | of k =>
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro g
      rw [of_apply, coeff_single_mul_apply, one_mul]
      change c (of ℤ G g⁻¹ • (single k 1 • x)) = c (of ℤ G (k⁻¹ * g)⁻¹ • x)
      rw [mul_inv_rev, inv_inv, map_mul, mul_smul, of_apply ℤ G k]
    | add a a' ha ha' =>
      rw [add_mul, ← ha, ← ha', add_smul]
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro g
      change c (of ℤ G g⁻¹ • (a • x + a' • x)) =
        c (of ℤ G g⁻¹ • (a • x)) + c (of ℤ G g⁻¹ • (a' • x))
      rw [smul_add, map_add]
    | smul r a ha =>
      rw [smul_mul_assoc, ← ha, smul_assoc]
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro g
      change c (of ℤ G g⁻¹ • (r • a • x)) = r • c (of ℤ G g⁻¹ • (a • x))
      rw [smul_comm, map_smul]

private theorem card_smul_mem {I J L : Ideal A} [I.IsTwoSided] [L.IsTwoSided]
    (hjl : J ≤ L) (hr : finrank ℤ J = finrank ℤ L) (hm : I * J = J) {x : A} (hx : x ∈ L) :
    Fintype.card G • x ∈ I := by
  classical
  let N := (J.restrictScalars ℤ).comap (L.restrictScalars ℤ).subtype
  have hn : finrank ℤ N = finrank ℤ L :=
    (Submodule.comapSubtypeEquivOfLe (Submodule.restrictScalars_mono ℤ hjl)).finrank_eq.trans hr
  obtain ⟨d, hd, hdJ⟩ := clearIndex hn
  let b := finBasis ℤ J
  let t := ∑ j, dual J (b.coord j) (b j)
  have ht : t ∈ I := I.sum_mem fun _ _ => image_mem hm _ _
  suffices x * t = Fintype.card G • x by rw [← this]; exact I.mul_mem_left x ht
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  let z := of ℤ G g⁻¹ * x
  have hz : z ∈ L := L.mul_mem_left _ hx
  have hc := trace_action J z d hd fun y => hdJ ⟨z * y, L.mul_mem_right _ hz⟩
  rw [trace_eq_matrix_trace ℤ b, Matrix.trace] at hc
  change (x * ∑ j, dual J (b.coord j) (b j)).coeff g = _
  rw [Finset.mul_sum, coeff_sum, Finsupp.finsetSum_apply, coeff_smul, Finsupp.smul_apply]
  calc
    _ = ∑ j, toMatrix b b (action J z) j j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_eq_mul, ← map_smul, toMatrix_apply]
      change b.repr (of ℤ G g⁻¹ • (x • b j)) j = _
      rw [← mul_smul]
      rfl
    _ = Fintype.card G • z.coeff 1 := hc
    _ = _ := by simp [z, of_apply]

private theorem stable_of_mod {R ι : Type*} [Ring R] (f : Finset ι → Ideal R)
    (hf : Antitone f) (F : Finset ι) [Module.Finite ℤ (f F)] (n : ℕ) [NeZero n]
    (h : ∀ H, F ⊆ H → ∀ x : f F, n • (x : R) ∈ f H) :
    ∃ T, ∀ H, T ⊆ H → f H = f T := by
  let q : f F →+ ModN (f F) n := ModN.mkQ n
  let im (H : Finset ι) := q '' {x : f F | (x : R) ∈ f H}
  let S := im '' {H | F ⊆ H}
  have hfin : S.Finite := Set.finite_univ.subset (Set.subset_univ _)
  obtain ⟨_, ⟨T, hT, rfl⟩, hmin⟩ := hfin.exists_minimal ⟨im F, F, Finset.Subset.refl F, rfl⟩
  refine ⟨T, fun H hH => le_antisymm (hf hH) ?_⟩
  have hFH : F ⊆ H := Finset.Subset.trans hT hH
  have hle : im T ⊆ im H := hmin ⟨H, hFH, rfl⟩ (Set.image_mono fun _ hx => hf hH hx)
  intro x hx
  let x' : f F := ⟨x, hf hT hx⟩
  obtain ⟨y, hy, he⟩ := hle ⟨x', hx, rfl⟩
  obtain ⟨z, hz⟩ := (Submodule.Quotient.eq (range (lsmul ℤ (f F) n)) (x := x') (y := y)).mp he.symm
  have heq : n • (z : R) = x - (y : R) := by
    rw [lsmul_apply, Nat.cast_smul_eq_nsmul] at hz
    exact congrArg Subtype.val hz
  have hsub : x - (y : R) ∈ f H := heq ▸ h H hFH z
  simpa only [sub_add_cancel] using (f H).add_mem hsub hy

omit [Fintype G] in
/-- After discarding a suitable finite set of split coordinates over `ℤ[G]`,
where `G` is finite, no further finite exclusion changes the tail ideal. -/
public theorem exists_stable_tail [Finite G] {P : Type*} [AddCommGroup P] [Module A P]
    (s : P →ₗ[A] P →₀ A) (hs : Function.LeftInverse (Finsupp.linearCombination A id) s) :
    ∃ F, ∀ H, F ⊆ H → tail s H = tail s F := by
  let _ := Fintype.ofFinite G
  obtain ⟨F, hmin⟩ := exists_minimalFor_of_wellFoundedLT (fun _ : Finset P => True)
    (fun F => finrank ℤ (tail s F)) ⟨∅, trivial⟩
  refine stable_of_mod (tail s) (tail_antitone s) F (Fintype.card G) ?_
  intro H hFH x
  obtain ⟨K, hHK, hm⟩ := exists_tail_mul_eq s hs H
  have hle := tail_antitone s (Finset.Subset.trans hFH hHK)
  have hr : finrank ℤ (tail s K) = finrank ℤ (tail s F) :=
    le_antisymm (Submodule.finrank_mono (Submodule.restrictScalars_mono ℤ hle))
      (hmin.le (j := K) trivial)
  exact card_smul_mem hle hr hm x.property

end IntegralProjective
