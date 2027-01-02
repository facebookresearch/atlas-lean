/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Codimension from finite partitions

For a family of partitions in which two distinct points meet at most once, Bessel's
inequality bounds the dimension of the common kernel of the fiber sums. We apply this
to the annihilator of a subspace containing the images of all the pullbacks.
-/

noncomputable section

namespace FreeGroup.FixedInertia

variable {I A : Type} [Fintype I] {m : ℕ}

private theorem neighbor_bound (L : Submodule ℝ (EuclideanSpace ℝ I))
    (S : I → Finset I) (l : ℕ) (hm : 0 < m) (hd : ∀ i, (S i).card ≤ m * l)
    (hs : ∀ x ∈ L, ∀ i, ∑ a ∈ S i, x a = -(m : ℝ) * x i) :
    Module.finrank ℝ L * m ≤ Fintype.card I * l := by
  classical
  let b := stdOrthonormalBasis ℝ L
  let v (j : Fin (Module.finrank ℝ L)) := (b j).val
  have hv : Orthonormal ℝ v := ⟨fun j => b.orthonormal.1 j, fun _ _ h => b.orthonormal.2 h⟩
  let z (i : I) : EuclideanSpace ℝ I := WithLp.toLp 2 (fun k => if k ∈ S i then 1 else 0)
  have hz (i : I) : ‖z i‖ ^ 2 ≤ ((m * l : ℕ) : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [z, apply_ite] using (Nat.cast_le (α := ℝ)).mpr (hd i)
  have hin (j : Fin (Module.finrank ℝ L)) (i : I) :
      inner ℝ (v j) (z i) = -(m : ℝ) * v j i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, ← hs _ (b j).property]
    simp [v, dotProduct, z, ite_mul]
  have hi (i : I) : ∑ j, ‖inner ℝ (v j) (z i)‖ ^ 2 ≤ ((m * l : ℕ) : ℝ) :=
    (Orthonormal.sum_inner_products_le (s := Finset.univ) (z i) hv).trans (hz i)
  have hj (j : Fin (Module.finrank ℝ L)) : ∑ i, ‖inner ℝ (v j) (z i)‖ ^ 2 = (m : ℝ) ^ 2 := by
    simp only [hin, norm_mul, norm_neg, mul_pow, ← Finset.mul_sum,
      ← EuclideanSpace.norm_sq_eq, hv.1 j]
    simp
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_comm] at h
  simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have h' : Module.finrank ℝ L * m ^ 2 ≤ Fintype.card I * (m * l) := by exact_mod_cast h
  rw [pow_two, ← mul_assoc, mul_comm m l, ← mul_assoc] at h'
  exact le_of_mul_le_mul_right h' hm

private theorem partition_bound [DecidableEq A] (f : Fin m → I → A) (l : ℕ) (hm : 0 < m)
    (hsize : ∀ i b, (Finset.univ.filter fun j => f b j = f b i).card ≤ l)
    (hsep : ∀ i j, i ≠ j → ∀ u v, f u i = f u j → f v i = f v j → u = v)
    (L : Submodule ℝ (EuclideanSpace ℝ I))
    (h : ∀ x ∈ L, ∀ b y, ∑ i ∈ Finset.univ.filter (fun i => f b i = y), x i = 0) :
    Module.finrank ℝ L * m ≤ Fintype.card I * l := by
  classical
  let N (i : I) (b : Fin m) := (Finset.univ.filter fun j => f b j = f b i).erase i
  apply neighbor_bound L (fun i => Finset.univ.biUnion (N i)) l hm
  · intro i
    refine le_trans Finset.card_biUnion_le ?_
    have he (b : Fin m) : (N i b).card ≤ l := Finset.card_erase_le.trans (hsize i b)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun b _ => he b)
  intro x hx i
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) (N i) := by
    intro u _ v _ huv
    apply Finset.disjoint_left.mpr
    intro j hu hv
    obtain ⟨hji, h₁⟩ := Finset.mem_erase.mp hu
    have h₂ := (Finset.mem_erase.mp hv).2
    exact huv (hsep j i hji u v (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)
  have he (b : Fin m) : ∑ j ∈ N i b, x j = -x i := by
    apply eq_neg_of_add_eq_zero_left
    unfold N
    rw [Finset.sum_erase_add _ _ (by simp : i ∈ Finset.univ.filter (fun j => f b j = f b i))]
    exact h x hx b (f b i)
  rw [Finset.sum_biUnion hdis]
  simp [he]

/-- Let a surjective real linear map from functions on a finite set to a finite-dimensional
space send every function pulled back along any of `m > 0` maps into a subspace `L`.
Assume the common target of those maps has decidable equality.
If fibers have size at most `l` and two distinct points share a fiber in at most one map,
then `m` times the codimension of `L` is at most `l` times the size of the set. -/
public theorem codim_le_of_partitions {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DecidableEq A] (f : Fin m → I → A) (l : ℕ) (hm : 0 < m)
    (hsize : ∀ i b, (Finset.univ.filter fun j => f b j = f b i).card ≤ l)
    (hsep : ∀ i j, i ≠ j → ∀ u v, f u i = f u j → f v i = f v j → u = v)
    (B : (I → ℝ) →ₗ[ℝ] V) (hB : Function.Surjective B) (L : Submodule ℝ V)
    (h : ∀ b (z : A → ℝ), B (z ∘ f b) ∈ L) :
    (Module.finrank ℝ V - Module.finrank ℝ L) * m ≤ Fintype.card I * l := by
  classical
  let e := Pi.basisFun ℝ I
  let E : L.dualAnnihilator →ₗ[ℝ] EuclideanSpace ℝ I :=
    { toFun := fun p => WithLp.toLp 2 fun i => p.val (B (e i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective E := by
    intro p q hpq
    have he : p.val.comp B = q.val.comp B :=
      e.ext fun i => congrArg (fun x : EuclideanSpace ℝ I => x i) hpq
    apply Subtype.ext
    ext v
    obtain ⟨z, rfl⟩ := hB v
    exact DFunLike.congr_fun he z
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  rw [← hd, Nat.add_sub_cancel_left, ← LinearMap.finrank_range_of_inj hi]
  apply partition_bound f l hm hsize hsep
  rintro _ ⟨p, rfl⟩ b y
  have hz : (∑ i ∈ Finset.univ.filter (fun i => f b i = y), e i) =
      (Pi.single y (1 : ℝ)) ∘ f b := by
    ext i
    simp [Finset.sum_apply, e, Pi.single_apply]
  change ∑ i ∈ Finset.univ.filter (fun i => f b i = y), p.val (B (e i)) = 0
  rw [← map_sum, ← map_sum, hz]
  exact (Submodule.mem_dualAnnihilator _).mp p.property _ (h b _)

end FreeGroup.FixedInertia
