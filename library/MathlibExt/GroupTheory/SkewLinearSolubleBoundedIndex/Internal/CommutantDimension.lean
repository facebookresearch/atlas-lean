/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.TensorProduct.Finite
import MathlibExt.Algebra.Central.SkolemNoether

/-!
# Dimension of a common commutant

Let `D` and `B` be finite-dimensional simple algebras over a field `K`, with `D` central, and let
both act on a finite-dimensional `K`-vector space `V` by commuting `K`-algebra maps. The
endomorphisms of `V` that commute with both actions form an algebra `C` with
`[C : K] * ([D : K] * [B : K]) = [V : K] ^ 2` (`finrank_centralizer_tensor_mul_eq`).

Since `D ⊗ B` is simple, this is the case of one matrix algebra `M_N(Γ)` over a division algebra
`Γ`: there `V` is a sum of `N` copies of a vector space `W` over `Γ`, and `C` is the algebra of
endomorphisms of `W` over `Γ`.
-/

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

open Module
open scoped TensorProduct

-- The commutant of `M_N(Γ)` acting on `V` has dimension `[V : K] ^ 2 / (N ^ 2 * [Γ : K])`.
private theorem finrank_centralizer_mul_eq {K Γ V : Type*} [Field K] [DivisionRing Γ] [Algebra K Γ]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {N : ℕ} [NeZero N]
    (Ψ : Matrix (Fin N) (Fin N) Γ →ₐ[K] Module.End K V) :
    finrank K (Subalgebra.centralizer K (Set.range Ψ)) * (N ^ 2 * finrank K Γ) =
      finrank K V ^ 2 := by
  classical
  let E (a b : Fin N) : Module.End K V := Ψ (Matrix.single a b 1)
  let P : Module.End K V := E 0 0
  have hEE (a b c d : Fin N) : E a b * E c d = if b = c then E a d else 0 := by
    split_ifs with h
    · subst h; simp only [E, ← map_mul, Matrix.single_mul_single_same, mul_one]
    · change Ψ _ * Ψ _ = 0
      rw [← map_mul, Matrix.single_mul_single_of_ne (h := h), map_zero]
  have hsum : ∑ a, E a a = 1 := by
    simp only [E, ← map_sum, Matrix.sum_single_one, map_one]
  let sc : Γ →+* Module.End K V := Ψ.toRingHom.comp (Matrix.scalar (Fin N))
  have hscE (γ : Γ) (a b : Fin N) : sc γ * E a b = E a b * sc γ := by
    simp only [sc, E, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← map_mul]
    congr 1
    rw [Matrix.scalar_apply]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [Matrix.single_apply]
    split_ifs <;> simp
  have hsmul (c : K) (γ : Γ) : sc (c • γ) = c • sc γ := by
    simp only [sc, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← map_smul]
    congr 1
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply]
  let _ : Module Γ V := Module.compHom V sc
  have hsc (γ : Γ) (v : V) : γ • v = sc γ v := rfl
  have : IsScalarTower K Γ V := ⟨fun c γ v => by rw [hsc, hsc, hsmul]; rfl⟩
  have hPP : P * P = P := by simpa using hEE 0 0 0 0
  let W : Submodule Γ V :=
    { carrier := {v | P v = v}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at *
        rw [map_add, hx, hy]
      zero_mem' := by simp
      smul_mem' := fun γ v hv => by
        simp only [Set.mem_ofPred_eq] at *
        rw [hsc, ← mul_apply_eq_comp, ← hscE, mul_apply_eq_comp, hv] }
  have hW (v : V) : v ∈ W ↔ P v = v := Iff.rfl
  have hPmem (v : V) : P v ∈ W := by
    rw [hW, ← mul_apply_eq_comp, hPP]
  have hE0 (a : Fin N) (v : V) : E 0 a v ∈ W := by
    rw [hW, ← mul_apply_eq_comp, hEE]
    simp
  have : Module.Finite K W :=
    Module.Finite.of_injective (W.subtype.restrictScalars K) Subtype.val_injective
  have : Module.Finite Γ W := Module.Finite.of_restrictScalars_finite K Γ W
  let ΦV : V ≃ₗ[K] (Fin N → W) :=
    { toFun := fun v a => ⟨E 0 a v, hE0 a v⟩
      map_add' := fun x y => by ext a; simp
      map_smul' := fun c x => by ext a; simp
      invFun := fun t => ∑ a, E a 0 (t a)
      left_inv := fun v => by
        change ∑ a, E a 0 (E 0 a v) = v
        simp only [← mul_apply_eq_comp, hEE, ite_true]
        rw [← LinearMap.sum_apply, hsum, one_apply_eq_self]
      right_inv := fun t => by
        funext b
        apply Subtype.ext
        change E 0 b (∑ a, E a 0 (t a)) = t b
        rw [map_sum]
        simp only [← mul_apply_eq_comp, hEE]
        rw [Finset.sum_eq_single b]
        · simp only [ite_true]
          exact (hW _).mp (t b).2
        · intro a _ hab
          rw [ite_eq_right (Ne.symm hab), LinearMap.zero_apply]
        · simp }
  -- the commutant
  let Comm := Subalgebra.centralizer K (Set.range Ψ)
  have hcomm (f : Comm) (x : Matrix (Fin N) (Fin N) Γ) : Ψ x * (f : Module.End K V) =
      (f : Module.End K V) * Ψ x :=
    (Subalgebra.mem_centralizer_iff K).mp f.2 _ ⟨x, rfl⟩
  have hfP (f : Comm) (v : V) : P ((f : Module.End K V) v) = (f : Module.End K V) (P v) := by
    rw [← mul_apply_eq_comp, hcomm f, mul_apply_eq_comp]
  have hfsc (f : Comm) (γ : Γ) (v : V) :
      (f : Module.End K V) (sc γ v) = sc γ ((f : Module.End K V) v) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp]
    exact LinearMap.congr_fun (hcomm f _).symm v
  let b := Module.finBasis Γ W
  let w := finrank Γ W
  let Pw : V →ₗ[K] W := LinearMap.codRestrict (W.restrictScalars K) P hPmem
  let G (t : Fin w → W) : Module.End K V :=
    ((b.constr ℕ fun j => (t j : V)).restrictScalars K).comp Pw
  have hGsc (t : Fin w → W) (γ : Γ) : G t * sc γ = sc γ * G t := by
    refine LinearMap.ext fun v => ?_
    change (b.constr ℕ fun j => (t j : V)) (Pw (sc γ v)) =
      sc γ ((b.constr ℕ fun j => (t j : V)) (Pw v))
    have h1 : Pw (sc γ v) = γ • Pw v := by
      apply Subtype.ext
      change P (sc γ v) = sc γ (P v)
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hscE]
    rw [h1, LinearMap.map_smul, hsc]
  let F (t : Fin w → W) : Module.End K V := ∑ a, E a 0 * G t * E 0 a
  have hEE' (a b c d : Fin N) (Y : Module.End K V) :
      E a b * (E c d * Y) = if b = c then E a d * Y else 0 := by
    rw [← mul_assoc, hEE]
    split_ifs <;> simp
  have hscY (γ : Γ) (a b : Fin N) (Y : Module.End K V) :
      E a b * (sc γ * Y) = sc γ * (E a b * Y) := by
    rw [← mul_assoc, ← hscE, mul_assoc]
  have hGY (t : Fin w → W) (γ : Γ) (Y : Module.End K V) : G t * (sc γ * Y) = sc γ * (G t * Y) := by
    rw [← mul_assoc, hGsc, mul_assoc]
  have hsingle (γ : Γ) (a b : Fin N) : Ψ (Matrix.single a b γ) = sc γ * E a b := by
    simp only [sc, E, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← map_mul]
    congr 1
    rw [Matrix.scalar_apply]
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.single_apply]
    split_ifs <;> simp_all
  have hgen (t : Fin w → W) (γ : Γ) (a b : Fin N) :
      (sc γ * E a b) * F t = F t * (sc γ * E a b) := by
    simp only [F, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
    · rw [hscY, hEE, ite_eq_left rfl, hGY, hscY, hEE', ite_eq_left rfl]
    · intro c _ hc
      rw [hscY, hEE, ite_eq_right hc]
      simp
    · simp
    · intro c _ hc
      rw [hEE', ite_eq_right (Ne.symm hc), mul_zero]
    · simp
  have hFmem (t : Fin w → W) : F t ∈ Comm := by
    rw [Subalgebra.mem_centralizer_iff K]
    rintro _ ⟨x, rfl⟩
    rw [Matrix.matrix_eq_sum_single x]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum, hsingle, hgen]
  let ΦC : Comm ≃ₗ[K] (Fin w → W) :=
    { toFun := fun f j => ⟨(f : Module.End K V) (b j), by
        rw [hW, hfP, (hW _).mp (b j).2]⟩
      map_add' := fun f g => by ext j; simp
      map_smul' := fun c f => by ext j; simp
      invFun := fun t => ⟨F t, hFmem t⟩
      left_inv := fun f => by
        apply Subtype.ext
        let fW : W →ₗ[Γ] V :=
          { toFun := fun x => (f : Module.End K V) x
            map_add' := fun x y => by simp
            map_smul' := fun γ x => hfsc f γ x }
        have hcon : (b.constr ℕ fun j => (f : Module.End K V) (b j)) = fW :=
          b.ext fun j => by rw [Module.Basis.constr_basis]; rfl
        refine LinearMap.ext fun v => ?_
        change (∑ a, E a 0 * ((b.constr ℕ fun j => (f : Module.End K V) (b j)).restrictScalars K
          ∘ₗ Pw) * E 0 a) v = (f : Module.End K V) v
        rw [hcon, LinearMap.sum_apply]
        have hterm (a : Fin N) : (E a 0 * ((fW.restrictScalars K) ∘ₗ Pw) * E 0 a) v =
            (f : Module.End K V) ((E a 0 * E 0 a) v) := by
          change E a 0 ((f : Module.End K V) (P (E 0 a v))) = _
          rw [← mul_apply_eq_comp P, hEE, ite_eq_left rfl]
          have hEf : E a 0 * (f : Module.End K V) = (f : Module.End K V) * E a 0 := hcomm f _
          change (E a 0 * (f : Module.End K V)) ((E 0 a) v) =
            (f : Module.End K V) ((E a 0 * E 0 a) v)
          rw [hEf, mul_apply_eq_comp, mul_apply_eq_comp]
        simp only [hterm, hEE, ite_true]
        rw [← map_sum, ← LinearMap.sum_apply, hsum]
        rfl
      right_inv := fun t => by
        funext j
        apply Subtype.ext
        change (∑ a, E a 0 * G t * E 0 a) (b j : V) = (t j : V)
        rw [LinearMap.sum_apply, Finset.sum_eq_single 0]
        · have hb : Pw (b j : V) = b j := Subtype.ext ((hW _).mp (b j).2)
          change E 0 0 ((b.constr ℕ fun j => (t j : V)) (Pw (E 0 0 (b j : V)))) = _
          change P ((b.constr ℕ fun j => (t j : V)) (Pw (P (b j : V)))) = _
          rw [(hW _).mp (b j).2, hb, Module.Basis.constr_basis]
          exact (hW _).mp (t j).2
        · intro a _ ha
          change E a 0 (G t (E 0 a (b j : V))) = 0
          rw [← (hW _).mp (b j).2, ← mul_apply_eq_comp (E 0 a), hEE, ite_eq_right ha,
            LinearMap.zero_apply, map_zero, map_zero]
        · simp }
  have h1 : finrank K V = N * finrank K W := by
    rw [ΦV.finrank_eq, Module.finrank_pi_fintype]
    simp
  have h2 : finrank K Comm = w * finrank K W := by
    rw [ΦC.finrank_eq, Module.finrank_pi_fintype]
    simp
  have h3 : finrank K Γ * w = finrank K W := Module.finrank_mul_finrank K Γ W
  rw [h2, h1, ← h3]
  ring

-- The endomorphisms that commute with a central simple algebra `D` and a simple algebra `B` form an
-- algebra of dimension `[V : K] ^ 2 / ([D : K] * [B : K])`.
public theorem finrank_centralizer_tensor_mul_eq {K D B V : Type*} [Field K] [Ring D] [Algebra K D]
    [Algebra.IsCentral K D] [IsSimpleRing D] [FiniteDimensional K D] [Ring B] [Algebra K B]
    [IsSimpleRing B] [FiniteDimensional K B] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (α : D →ₐ[K] Module.End K V) (β : B →ₐ[K] Module.End K V)
    (hαβ : ∀ d b, Commute (α d) (β b)) :
    finrank K (Subalgebra.centralizer K (Set.range α ∪ Set.range β)) *
      (finrank K D * finrank K B) = finrank K V ^ 2 := by
  have : IsSimpleRing (D ⊗[K] B) :=
    MathlibExt.Algebra.Central.SkolemNoether.isSimpleRing_tensorProduct
  have : IsArtinianRing (D ⊗[K] B) := IsArtinianRing.of_finite K (D ⊗[K] B)
  obtain ⟨N, hN, Γ, _, _, _, ⟨φ⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K (D ⊗[K] B)
  let L : D ⊗[K] B →ₐ[K] Module.End K V := Algebra.TensorProduct.lift α β hαβ
  let Ψ : Matrix (Fin N) (Fin N) Γ →ₐ[K] Module.End K V := L.comp φ.symm.toAlgHom
  have hrange : Set.range Ψ = Set.range L := by
    ext f
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨φ.symm x, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨φ y, by simp [Ψ]⟩
  have hcent : Subalgebra.centralizer K (Set.range Ψ) =
      Subalgebra.centralizer K (Set.range α ∪ Set.range β) := by
    rw [hrange]
    ext z
    simp only [Subalgebra.mem_centralizer_iff]
    constructor
    · rintro h g (⟨d, rfl⟩ | ⟨b, rfl⟩)
      · exact h _ ⟨d ⊗ₜ 1, by simp [L]⟩
      · exact h _ ⟨1 ⊗ₜ b, by simp [L]⟩
    · rintro h g ⟨y, rfl⟩
      induction y using TensorProduct.inductionOn with
      | tmul d b =>
        rw [Algebra.TensorProduct.lift_tmul, mul_assoc, h _ (Or.inr ⟨b, rfl⟩), ← mul_assoc,
          h _ (Or.inl ⟨d, rfl⟩), mul_assoc]
      | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  have hdim : finrank K D * finrank K B = N ^ 2 * finrank K Γ := by
    rw [← Module.finrank_tensorProduct, φ.toLinearEquiv.finrank_eq, Module.finrank_matrix,
      Fintype.card_fin]
    ring
  rw [hdim, ← hcent]
  exact finrank_centralizer_mul_eq Ψ

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
