/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.NumberTheory.Cyclotomic.Basic

import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Rational group algebras of split metacyclic `p`-groups

This module gives the three Wedderburn decompositions for the rational group
algebra of a split metacyclic group with the specified cyclic factors and generator action.

The proof is adapted from the upstream formalization of R. K. Choudhary and
S. K. Prajapati's paper *A combinatorial formula for the Wedderburn decomposition
of rational group algebras of split metacyclic p-groups* (arXiv:2401.13994v1,
Theorem 1), `FormalizedPapers/GroupTheory/ChoudharyPrajapati2024/SplitMetacyclicWedderburn/Main.lean`.
-/

noncomputable section

namespace MonoidAlgebra

universe u

/-- The decomposition of case (1), `n - s ≥ m`. -/
private abbrev DecompositionA (p n m s : ℕ) :=
  ℚ × ((i : Set.Icc 1 m) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
    ((i : Set.Icc (m + 1) (n - s)) → Fin (p ^ m) → CyclotomicField (p ^ i.1) ℚ) ×
      ((t : Set.Icc 1 s) → Fin (p ^ (m - t.1)) →
        Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ))

/-- The decomposition of case (2a), `m = (n - s) + k` with `k ≤ s`. -/
private abbrev DecompositionB (p n m s k : ℕ) :=
  ℚ × ((i : Set.Icc 1 (n - s)) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
    ((i : Set.Icc (n - s + 1) m) → Fin (p ^ (n - s)) → CyclotomicField (p ^ i.1) ℚ) ×
      ((t : Set.Icc 1 (k - 1)) → Fin (p ^ (n - s)) →
        Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ)) ×
        ((t : Set.Icc 1 (k - 1)) → (i : Set.Icc ((n - s) + 1) (m - t.1)) →
        Fin (p ^ (n - s) - p ^ ((n - s) - 1)) →
          Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ i.1) ℚ)) ×
          ((t : Set.Icc k s) → Fin (p ^ (m - t.1)) →
        Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ))

/-- The decomposition of case (2b), `m = (n - s) + k` with `k > s`. -/
private abbrev DecompositionC (p n m s : ℕ) :=
  ℚ × ((i : Set.Icc 1 (n - s)) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
    ((i : Set.Icc (n - s + 1) m) → Fin (p ^ (n - s)) → CyclotomicField (p ^ i.1) ℚ) ×
      ((t : Set.Icc 1 s) → Fin (p ^ (n - s)) →
        Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ)) ×
        ((t : Set.Icc 1 s) → (i : Set.Icc ((n - s) + 1) (m - t.1)) →
        Fin (p ^ (n - s) - p ^ ((n - s) - 1)) →
          Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ i.1) ℚ))


namespace MetacyclicProof

private lemma exists_one_zero {R S T : Type*} [Ring R] [Ring S] [Ring T]
    [IsSimpleRing S] (f : R →+* S) (g : R →+* T)
    (hf : Function.Surjective f)
    (h : ∃ x : R, g x = 0 ∧ f x ≠ 0) :
    ∃ x : R, f x = 1 ∧ g x = 0 := by
  obtain ⟨x, hg, hfx⟩ := h
  have : ((RingHom.ker g).map f).IsTwoSided := ⟨fun b hc ↦ by
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hc
    obtain ⟨b, rfl⟩ := hf b
    rw [← map_mul]
    exact Ideal.mem_map_of_mem f (Ideal.mul_mem_right b _ ha)⟩
  have hh := IsSimpleRing.one_mem_of_ne_zero_mem ((RingHom.ker g).map f).toTwoSided hfx
    (Ideal.mem_toTwoSided.mpr (Ideal.mem_map_of_mem f hg))
  obtain ⟨a, ha, hfa⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp (Ideal.mem_toTwoSided.mp hh)
  exact ⟨a, hfa, ha⟩

private lemma exists_separator {R : Type*} [Ring R] {ι : Type*}
    {S : ι → Type*} [∀ i, Ring (S i)]
    (f : ∀ i, R →+* S i) (i : ι) (s : Finset ι)
    (h : ∀ j ∈ s, j ≠ i → ∃ x : R, f i x = 1 ∧ f j x = 0) :
    ∃ x : R, f i x = 1 ∧ ∀ j ∈ s, j ≠ i → f j x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, map_one _, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨x, hix, hx⟩ := ih (fun a ha ↦ h a (Finset.mem_insert_of_mem ha))
    by_cases hji : j = i
    · refine ⟨x, hix, ?_⟩
      intro a ha hai
      rcases Finset.mem_insert.mp ha with haj | has
      · exact (hai (haj.trans hji)).elim
      · exact hx a has hai
    · obtain ⟨y, hiy, hjy⟩ := h j (Finset.mem_insert_self _ _) hji
      refine ⟨x * y, by rw [map_mul, hix, hiy, one_mul], ?_⟩
      intro a ha hai
      rcases Finset.mem_insert.mp ha with rfl | has
      · rw [map_mul, hjy, mul_zero]
      · rw [map_mul, hx a has hai, zero_mul]

private lemma pi_surjective_of_simple {R : Type*} [Ring R] {ι : Type*} [Finite ι]
    {S : ι → Type*} [∀ i, Ring (S i)] [∀ i, IsSimpleRing (S i)]
    (f : ∀ i, R →+* S i) (hf : ∀ i, Function.Surjective (f i))
    (hd : ∀ i j, i ≠ j → ∃ x : R, f j x = 0 ∧ f i x ≠ 0) :
    Function.Surjective (fun x i ↦ f i x) := by
  have := Fintype.ofFinite ι
  classical
  intro a
  choose b hb using fun i ↦ hf i (a i)
  have hs (i : ι) : ∃ x : R, f i x = 1 ∧ ∀ j, j ≠ i → f j x = 0 := by
    obtain ⟨x, hx, hh⟩ := exists_separator f i Finset.univ
      (fun j _ hji ↦ exists_one_zero (f i) (f j) (hf i) (hd i j hji.symm))
    exact ⟨x, hx, fun j hji ↦ hh j (Finset.mem_univ _) hji⟩
  choose e he using hs
  refine ⟨∑ i, b i * e i, funext fun j ↦ ?_⟩
  change f j (∑ i, b i * e i) = a j
  rw [map_sum, Finset.sum_eq_single j]
  · rw [map_mul, (he j).1, mul_one, hb]
  · intro i _ hij
    rw [map_mul, (he i).2 j hij.symm, mul_zero]
  · simp

private lemma algEquiv_of_surjective_of_finrank_eq
    {F R S : Type*} [Field F] [Ring R] [Ring S]
    [Algebra F R] [Algebra F S] [FiniteDimensional F R] [FiniteDimensional F S]
    (f : R →ₐ[F] S) (hf : Function.Surjective f)
    (hd : Module.finrank F R = Module.finrank F S) : Nonempty (R ≃ₐ[F] S) := by
  exact ⟨AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := f.toLinearMap)).mpr hf, hf⟩⟩

private def twistedOperator {F K : Type*} [Field F] [Field K] [Algebra F K]
    (c : K) (σ : K ≃ₐ[F] K) : Module.End F K :=
  c • σ.toLinearEquiv.toLinearMap

private lemma twistedOperator_mul {F K : Type*} [Field F] [Field K] [Algebra F K]
    (c d : K) (σ τ : K ≃ₐ[F] K) :
    twistedOperator c σ * twistedOperator d τ = twistedOperator (c * σ d) (σ * τ) := by
  ext x
  simp [mul_apply_eq_comp, map_mul, mul_assoc,
    twistedOperator, AlgEquiv.mul_apply]

private lemma twistedOperator_one {F K : Type*} [Field F] [Field K] [Algebra F K] :
    twistedOperator (1 : K) (1 : K ≃ₐ[F] K) = 1 := by
  ext x
  simp [twistedOperator]

private lemma sum_automorphisms_surjective {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] :
    Function.Surjective (fun c : (K ≃ₐ[F] K) → K ↦
      ∑ σ, twistedOperator (c σ) σ) := by
  let L : ((K ≃ₐ[F] K) → K) →ₗ[F] Module.End F K :=
    { toFun := fun c ↦ ∑ σ, twistedOperator (c σ) σ
      map_add' := by
        intro c d
        simp [twistedOperator, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        simp [twistedOperator, Finset.smul_sum] }
  have hL : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    have hh : ∑ σ : K ≃ₐ[F] K, c σ • σ.toAlgHom.toLinearMap = 0 := hc
    exact funext ((Fintype.linearIndependent_iff.mp
      ((linearIndependent_algHom_toLinearMap F K K).comp
        (fun σ : K ≃ₐ[F] K ↦ σ.toAlgHom) AlgEquiv.coe_toAlgHom_injective)) c hh)
  have hd : Module.finrank F ((K ≃ₐ[F] K) → K) =
      Module.finrank F (Module.End F K) := by
    rw [Module.finrank_pi_fintype, Module.finrank_linearMap]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    rfl
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := L)).mp hL

private def periodicPower {M : Type*} [Monoid M] (d : ℕ) [NeZero d]
    (x : M) (hx : x ^ d = 1) : Multiplicative (ZMod d) →* M where
  toFun j := x ^ j.toAdd.val
  map_one' := by simp
  map_mul' := by
    intro i j
    change x ^ (i.toAdd + j.toAdd).val = x ^ i.toAdd.val * x ^ j.toAdd.val
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]

private lemma periodicPower_nat {M : Type*} [Monoid M] (d : ℕ) [NeZero d]
    (x : M) (hx : x ^ d = 1) (j : ℕ) :
    periodicPower d x hx (Multiplicative.ofAdd (j : ZMod d)) = x ^ j := by
  change x ^ (j : ZMod d).val = x ^ j
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hx]

private lemma semidirect_compatible {N H M : Type*} [Group N] [Group H] [Group M]
    (φ : H →* MulAut N) (a : N) (b : H)
    (ha : ∀ n : N, ∃ j : ℕ, a ^ j = n)
    (hb : ∀ h : H, ∃ j : ℕ, b ^ j = h)
    (f : N →* M) (g : H →* M)
    (h : f (φ b a) = g b * f a * (g b)⁻¹) :
    ∀ x : H, f.comp (φ x).toMonoidHom = (MulAut.conj (g x)).toMonoidHom.comp f := by
  have h1 : ∀ n : N, f (φ b n) = g b * f n * (g b)⁻¹ := by
    intro n
    obtain ⟨j, rfl⟩ := ha n
    rw [map_pow, map_pow, h, _root_.conj_pow, map_pow]
  intro x
  obtain ⟨j, rfl⟩ := hb x
  apply MonoidHom.ext
  intro n
  change f (φ (b ^ j) n) = g (b ^ j) * f n * (g (b ^ j))⁻¹
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', map_mul, MulAut.mul_apply, h1, ih, map_mul]
    simp [mul_assoc]

private def semidirectRepresentation {N H A F : Type*} [Group N] [Group H]
    [Field F] [Ring A] [Algebra F A] (φ : H →* MulAut N)
    (f : N →* A) (g : H →* A)
    (h : ∀ x : H, f.toHomUnits.comp (φ x).toMonoidHom =
      (MulAut.conj (g.toHomUnits x)).toMonoidHom.comp f.toHomUnits) :
    MonoidAlgebra F (N ⋊[φ] H) →ₐ[F] A :=
  MonoidAlgebra.lift F A _ ((Units.coeHom A).comp
    (SemidirectProduct.lift f.toHomUnits g.toHomUnits h))

private def metacyclicLift {N M : ℕ} [NeZero N] [NeZero M]
    {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (φ : Multiplicative (ZMod M) →* MulAut (Multiplicative (ZMod N)))
    (r : ZMod N)
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd r)
    (A B : R) (hA : A ^ N = 1) (hB : B ^ M = 1)
    (hcomm : B * A = A ^ r.val * B) :
    MonoidAlgebra F (Multiplicative (ZMod N) ⋊[φ] Multiplicative (ZMod M)) →ₐ[F] R := by
  let f := periodicPower N A hA
  let g := periodicPower M B hB
  apply semidirectRepresentation φ f g
  apply semidirect_compatible φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  · intro n
    exact ⟨n.toAdd.val, by apply Multiplicative.toAdd.injective; simp⟩
  · intro n
    exact ⟨n.toAdd.val, by apply Multiplicative.toAdd.injective; simp⟩
  · apply Units.ext
    change f (φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)) =
      g (Multiplicative.ofAdd 1) * f (Multiplicative.ofAdd 1) *
        (↑(g.toHomUnits (Multiplicative.ofAdd 1))⁻¹ : R)
    have hf : f (Multiplicative.ofAdd 1) = A := by
      simpa [f] using periodicPower_nat N A hA 1
    have hg : g (Multiplicative.ofAdd 1) = B := by
      simpa [g] using periodicPower_nat M B hB 1
    rw [hφ, hf, hg, hcomm, mul_assoc]
    have hi : B * (↑(g.toHomUnits (Multiplicative.ofAdd 1))⁻¹ : R) = 1 := by
      rw [← hg]
      exact Units.mul_inv (g.toHomUnits (Multiplicative.ofAdd 1))
    rw [hi, mul_one]
    rfl

private lemma metacyclicLift_inl {N M : ℕ} [NeZero N] [NeZero M]
    {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (φ : Multiplicative (ZMod M) →* MulAut (Multiplicative (ZMod N)))
    (r : ZMod N) (hφ) (A B : R) (hA : A ^ N = 1) (hB : B ^ M = 1) (hcomm) :
    metacyclicLift (F := F) φ r hφ A B hA hB hcomm
      (MonoidAlgebra.single (SemidirectProduct.inl (Multiplicative.ofAdd 1)) 1) = A := by
  simpa [metacyclicLift, semidirectRepresentation] using periodicPower_nat N A hA 1

private lemma metacyclicLift_inr {N M : ℕ} [NeZero N] [NeZero M]
    {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (φ : Multiplicative (ZMod M) →* MulAut (Multiplicative (ZMod N)))
    (r : ZMod N) (hφ) (A B : R) (hA : A ^ N = 1) (hB : B ^ M = 1) (hcomm) :
    metacyclicLift (F := F) φ r hφ A B hA hB hcomm
      (MonoidAlgebra.single (SemidirectProduct.inr (Multiplicative.ofAdd 1)) 1) = B := by
  simpa [metacyclicLift, semidirectRepresentation] using periodicPower_nat M B hB 1

private def blockDiagonal {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {ι : Type*} : (ι → Module.End F V) →ₐ[F] Module.End F (ι → V) where
  toFun c := LinearMap.piMap c
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The block-diagonal endomorphism of `ι → V` with blocks `c` acts on the coordinate `i` of a
vector by `c i`. -/
private lemma blockDiagonal_apply {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {ι : Type*} (c : ι → Module.End F V) (v : ι → V) (i : ι) :
    blockDiagonal c v i = c i (v i) := rfl

private def shiftN {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (d : ℕ) (hd : 0 < d) (j : ℕ) :
    Module.End F (Fin d → V) where
  toFun v i := (T ^ ((i.val + j) / d)) (v ⟨(i.val + j) % d, Nat.mod_lt _ hd⟩)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma shiftN_zero {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (d : ℕ) (hd : 0 < d) : shiftN T d hd 0 = 1 := by
  apply LinearMap.ext
  intro v
  funext i
  simp [shiftN, Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt]

private lemma shiftN_add {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (d : ℕ) (hd : 0 < d) (j k : ℕ) :
    shiftN T d hd (j + k) = shiftN T d hd j * shiftN T d hd k := by
  apply LinearMap.ext
  intro v
  funext i
  have hdiv : (i.val + (j + k)) / d = (i.val + j) / d + ((i.val + j) % d + k) / d := by
    conv_lhs => rw [← add_assoc, ← Nat.mod_add_div (i.val + j) d]
    rw [add_right_comm, Nat.add_mul_div_left _ _ hd, add_comm]
  have hmod : (i.val + (j + k)) % d = ((i.val + j) % d + k) % d := by
    rw [Nat.mod_add_mod, add_assoc]
  simp only [mul_apply_eq_comp, shiftN, LinearMap.coe_mk, AddHom.coe_mk,
    hdiv, pow_add, hmod]

private lemma shiftN_pow {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (d : ℕ) (hd : 0 < d) (j : ℕ) :
    shiftN T d hd 1 ^ j = shiftN T d hd j := by
  induction j with
  | zero => exact (shiftN_zero T d hd).symm
  | succ j ih => rw [pow_succ, ih, ← shiftN_add]

private lemma shiftN_multiple {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (d : ℕ) (hd : 0 < d) (j : ℕ) :
    shiftN T d hd (d * j) = blockDiagonal (fun _ : Fin d ↦ T ^ j) := by
  apply LinearMap.ext
  intro v
  funext i
  simp [shiftN, blockDiagonal_apply, Nat.add_mul_div_left _ _ hd,
    Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]

private def entryOperator {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {ι : Type*} [DecidableEq ι] (i j : ι) (f : Module.End F V) :
    Module.End F (ι → V) where
  toFun v := Pi.single i (f (v j))
  map_add' _ _ := by simp [Pi.single_add]
  map_smul' _ _ := by simp [Pi.single_smul]

private lemma sum_entryOperator {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Module.End F (ι → V)) :
    ∑ i, ∑ j, entryOperator i j
      ((LinearMap.proj i).comp (f.comp (LinearMap.single F (fun _ : ι ↦ V) j))) = f := by
  apply LinearMap.ext
  intro v
  funext i
  simp only [LinearMap.sum_apply, entryOperator, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, LinearMap.comp_apply, LinearMap.single_apply, LinearMap.proj_apply]
  rw [Finset.sum_comm]
  simp only [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (∑ j, f (Pi.single j (v j)) i) = f v i
  rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]

private lemma block_full_of_entries {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {ι : Type*} [Finite ι] [DecidableEq ι]
    (S : Subalgebra F (Module.End F (ι → V)))
    (hS : ∀ i j f, entryOperator i j f ∈ S) : S = ⊤ := by
  have := Fintype.ofFinite ι
  apply Algebra.eq_top_iff.mpr
  intro f
  rw [← sum_entryOperator f]
  exact S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ hS _ _ _

private lemma entry_from_diagonal_shift {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (Tinv : Module.End F V) (hT : Tinv * T = 1)
    (d : ℕ) (hd : 0 < d) (i j : Fin d) (f : Module.End F V) :
    blockDiagonal (Pi.single i (f * Tinv)) * shiftN T d hd (j.val + d - i.val) =
      entryOperator i j f := by
  apply LinearMap.ext
  intro v
  funext a
  by_cases hai : a = i
  · subst a
    have he : i.val + (j.val + d - i.val) = j.val + d := by omega
    have hediv : (j.val + d) / d = 1 := by
      rw [Nat.add_div_right _ hd, Nat.div_eq_of_lt j.isLt, zero_add]
    have hemod : (j.val + d) % d = j.val := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    simp only [mul_apply_eq_comp, blockDiagonal_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_eq_same, shiftN, he, hediv, hemod, pow_one, entryOperator]
    change f (Tinv (T (v j))) = f (v j)
    rw [← mul_apply_eq_comp Tinv T, hT]
    rfl
  · simp [blockDiagonal_apply, entryOperator, Pi.single_eq_of_ne hai]

private lemma full_of_diagonal_and_shift {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (hT : IsUnit T) (d : ℕ) (hd : 0 < d)
    (S : Subalgebra F (Module.End F (Fin d → V)))
    (hdiag : ∀ c : Fin d → Module.End F V, blockDiagonal c ∈ S)
    (hshift : shiftN T d hd 1 ∈ S) : S = ⊤ := by
  apply block_full_of_entries
  intro i j f
  obtain ⟨u, rfl⟩ := hT
  rw [← entry_from_diagonal_shift (u : Module.End F V) (↑u⁻¹)
    (Units.inv_mul u) d hd i j f, ← shiftN_pow]
  exact S.mul_mem (hdiag _) (S.pow_mem hshift _)

private lemma twistedOperator_pow {F K : Type*} [Field F] [Field K] [Algebra F K]
    (c : K) (σ : K ≃ₐ[F] K) (j : ℕ) :
    twistedOperator c σ ^ j =
      twistedOperator (∏ i ∈ Finset.range j, (σ ^ i) c) (σ ^ j) := by
  induction j with
  | zero => simp [twistedOperator_one]
  | succ j ih =>
    rw [pow_succ, ih, twistedOperator_mul, Finset.prod_range_succ, pow_succ]

private lemma diagonal_twisted_span {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] {ι : Type*} [Finite ι]
    (S : Subalgebra F (Module.End F (ι → K)))
    (σ : K ≃ₐ[F] K) (hσ : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ)
    (c : K) (hc : c ≠ 0)
    (hdiag : ∀ a : ι → K,
      blockDiagonal (fun i ↦ Algebra.lmul F K (a i)) ∈ S)
    (hT : blockDiagonal (fun _ : ι ↦ twistedOperator c σ) ∈ S) :
    ∀ a : ι → Module.End F K, blockDiagonal a ∈ S := by
  classical
  have := Fintype.ofFinite ι
  classical
  have hpow (j : ℕ) :
      blockDiagonal (fun _ : ι ↦ twistedOperator c σ ^ j) ∈ S := by
    have hh := S.pow_mem hT j
    rwa [← map_pow] at hh
  have htw (a : ι → K) (τ : K ≃ₐ[F] K) :
      blockDiagonal (fun i ↦ twistedOperator (a i) τ) ∈ S := by
    obtain ⟨j, _, hj⟩ := (isOfFinOrder_of_finite σ).mem_zpowers_iff_mem_range_orderOf.mp
      (hσ τ) |> Finset.mem_image.mp
    let v : K := ∏ i ∈ Finset.range j, (σ ^ i) c
    have hv : v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (map_ne_zero (σ ^ i)).mpr hc
    have hh := S.mul_mem (hdiag (fun i ↦ a i / v)) (hpow j)
    rw [← map_mul] at hh
    convert hh using 1
    apply congrArg blockDiagonal
    funext i
    rw [Pi.mul_apply, twistedOperator_pow, hj]
    apply LinearMap.ext
    intro x
    change a i * τ x = (a i / v) * (v * τ x)
    rw [← mul_assoc, div_mul_cancel₀ _ hv]
  intro a
  choose b hb using fun i ↦ sum_automorphisms_surjective (a i)
  have he : blockDiagonal a =
      ∑ τ : K ≃ₐ[F] K, blockDiagonal (fun i ↦ twistedOperator (b i τ) τ) := by
    apply LinearMap.ext
    intro x
    funext i
    simp only [LinearMap.sum_apply, blockDiagonal_apply, Finset.sum_apply]
    rw [← LinearMap.sum_apply]
    exact congrArg (fun g : Module.End F K ↦ g (x i)) (hb i).symm
  rw [he]
  exact S.sum_mem fun τ _ ↦ htw _ _

private lemma shift_semiconjugates {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (d : ℕ) (hd : 0 < d)
    (A C : Fin d → Module.End F V)
    (h : ∀ i : Fin d,
      T ^ ((i.val + 1) / d) * A ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩ =
        C i * T ^ ((i.val + 1) / d)) :
    shiftN T d hd 1 * blockDiagonal A = blockDiagonal C * shiftN T d hd 1 := by
  apply LinearMap.ext
  intro v
  funext i
  exact congrArg (fun f : Module.End F V ↦ f (v ⟨(i.val + 1) % d,
    Nat.mod_lt _ hd⟩)) (h i)

private lemma isUnit_twistedOperator {F K : Type*} [Field F] [Field K] [Algebra F K]
    (c : K) (hc : c ≠ 0) (σ : K ≃ₐ[F] K) : IsUnit (twistedOperator c σ) := by
  refine ⟨⟨twistedOperator c σ, twistedOperator (σ.symm c⁻¹) σ⁻¹, ?_, ?_⟩, rfl⟩
  · rw [twistedOperator_mul, AlgEquiv.apply_symm_apply, mul_inv_cancel₀ hc,
      mul_inv_cancel, twistedOperator_one]
  · rw [twistedOperator_mul, inv_mul_cancel]
    have he : σ.symm c⁻¹ * σ.symm c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    change twistedOperator (σ.symm c⁻¹ * σ.symm c) 1 = 1
    rw [he, twistedOperator_one]

private lemma semilinear_diagonal_commutes {F K : Type*} [Field F] [Field K] [Algebra F K]
    (c z z' : K) (σ : K ≃ₐ[F] K) (hz : σ z = z') :
    twistedOperator c σ * Algebra.lmul F K z =
      Algebra.lmul F K z' * twistedOperator c σ := by
  apply LinearMap.ext
  intro x
  change c * σ (z * x) = z' * (c * σ x)
  rw [map_mul, hz]
  ac_rfl

private def diagonalLmulHom {F K : Type*} [Field F] [Field K] [Algebra F K]
    (ι : Type*) : (ι → K) →ₐ[F] Module.End F (ι → K) :=
  blockDiagonal.comp ((Algebra.lmul F K).compLeft ι)

private lemma all_diagonals_of_distinct_minpolys {F K : Type*} [Field F] [Field K] [Algebra F K]
    {ι : Type*} [Finite ι] (a : ι → K)
    (ha : ∀ i, IsIntegral F (a i))
    (hgen : ∀ i, Algebra.adjoin F {a i} = ⊤)
    (hne : Function.Injective (fun i ↦ minpoly F (a i)))
    (S : Subalgebra F (Module.End F (ι → K)))
    (hA : diagonalLmulHom ι a ∈ S) :
    ∀ b : ι → K, diagonalLmulHom ι b ∈ S := by
  have := Fintype.ofFinite ι
  have hs (i : ι) : Function.Surjective (Polynomial.aeval (R := F) (a i)) := by
    intro x
    have hx : x ∈ Algebra.adjoin F {a i} := (hgen i) ▸ Algebra.mem_top
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at hx
  have hd (i j : ι) (hij : i ≠ j) : ∃ q : Polynomial F,
      Polynomial.aeval (a j) q = 0 ∧ Polynomial.aeval (a i) q ≠ 0 := by
    refine ⟨minpoly F (a j), minpoly.aeval _ _, ?_⟩
    intro he
    exact hij (hne ((minpoly.eq_iff_aeval_minpoly_eq_zero (ha j)).mpr he).symm)
  intro b
  obtain ⟨q, hq⟩ := pi_surjective_of_simple
    (fun i ↦ (Polynomial.aeval (R := F) (a i)).toRingHom) hs hd b
  have hh : Polynomial.aeval a q = b := by
    funext i
    rw [Polynomial.aeval_pi_apply₂]
    exact congrFun hq i
  rw [← hh, ← Polynomial.aeval_algHom_apply]
  have haeval : Polynomial.aeval (diagonalLmulHom (F := F) ι a) q ∈
      Algebra.adjoin F {diagonalLmulHom (F := F) ι a} := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨q, rfl⟩
  exact (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hA)) haeval

private def scalarExtensionSubalgebra {F A : Type*} [Field F] [Ring A]
    [Algebra ℚ A] [Algebra F A]
    (S : Subalgebra ℚ A) (h : ∀ x : F, algebraMap F A x ∈ S) : Subalgebra F A where
  carrier := S
  zero_mem' := S.zero_mem
  one_mem' := S.one_mem
  add_mem' := S.add_mem
  mul_mem' := S.mul_mem
  algebraMap_mem' := h

private lemma contains_scalars_of_generators {F A : Type*} [Field F] [Algebra ℚ F] [Ring A]
    [Algebra ℚ A] [Algebra F A] [IsScalarTower ℚ F A]
    (S : Subalgebra ℚ A) (z w : F) (hz : algebraMap F A z ∈ S)
    (hw : algebraMap F A w ∈ S) (hgen : Algebra.adjoin ℚ {z, w} = ⊤) :
    ∀ x : F, algebraMap F A x ∈ S := by
  intro x
  have hx : x ∈ Algebra.adjoin ℚ {z, w} := hgen ▸ Algebra.mem_top
  have hs : Algebra.adjoin ℚ {z, w} ≤ S.comap (IsScalarTower.toAlgHom ℚ F A) := by
    apply Algebra.adjoin_le
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hz
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact hw
  exact hs hx

private lemma shift_representation_surjective {F K : Type*} [Field F] [Field K]
    [Algebra ℚ F] [Algebra ℚ K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K]
    {G : Type*} [Group G] (d : ℕ)
    (ρ : MonoidAlgebra ℚ G →ₐ[ℚ] Module.End F (Fin d → K))
    (hd : 0 < d) (σ : K ≃ₐ[F] K) (c : K) (hc : c ≠ 0)
    (hσ : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ)
    (a : Fin d → K) (hint : ∀ i, IsIntegral F (a i))
    (hgen : ∀ i, Algebra.adjoin F {a i} = ⊤)
    (hne : Function.Injective (fun i ↦ minpoly F (a i)))
    (hA : diagonalLmulHom (F := F) (Fin d) a ∈ ρ.range)
    (hB : shiftN (twistedOperator c σ) d hd 1 ∈ ρ.range)
    (hscalars : ∀ x : F, algebraMap F (Module.End F (Fin d → K)) x ∈ ρ.range) :
    Function.Surjective ρ := by
  let S := scalarExtensionSubalgebra ρ.range hscalars
  have hdiag : ∀ b : Fin d → K, diagonalLmulHom (F := F) (Fin d) b ∈ S :=
    all_diagonals_of_distinct_minpolys a hint hgen hne S hA
  have hT : blockDiagonal (fun _ : Fin d ↦ twistedOperator c σ) ∈ S := by
    have h := S.pow_mem hB d
    rw [shiftN_pow] at h
    have he := shiftN_multiple (twistedOperator c σ) d hd 1
    simp only [Nat.mul_one, pow_one] at he
    exact he ▸ h
  have hfull : S = ⊤ := full_of_diagonal_and_shift (twistedOperator c σ)
    (isUnit_twistedOperator c hc σ) d hd S
    (diagonal_twisted_span S σ hσ c hc hdiag hT) hB
  intro y
  have hmem : y ∈ S := hfull ▸ Algebra.mem_top
  exact hmem

private lemma cyclic_shift_relation {F K : Type*} [Field F] [Field K] [Algebra F K]
    (d : ℕ) (hd : 0 < d) (c z : K) (σ : K ≃ₐ[F] K) (r : ℕ)
    (hσ : σ z = z ^ (r ^ d)) :
    shiftN (twistedOperator c σ) d hd 1 *
      diagonalLmulHom (F := F) (Fin d) (fun i ↦ z ^ (r ^ i.val)) =
    diagonalLmulHom (F := F) (Fin d) (fun i ↦ z ^ (r ^ i.val)) ^ r *
      shiftN (twistedOperator c σ) d hd 1 := by
  rw [← map_pow]
  refine shift_semiconjugates _ d hd (fun i ↦ Algebra.lmul F K (z ^ (r ^ i.val)))
    (fun i ↦ Algebra.lmul F K ((z ^ (r ^ i.val)) ^ r)) fun i ↦ ?_
  by_cases hi : i.val + 1 < d
  · have he : i.val + 1 < d := hi
    simp only [Nat.div_eq_of_lt he, pow_zero, one_mul, mul_one,
      Nat.mod_eq_of_lt he]
    congr 1
    rw [← pow_mul, pow_succ]
  · have he : i.val + 1 = d := by omega
    simp only [he, Nat.div_self hd, pow_one, Nat.mod_self, pow_zero]
    have hz : (z ^ (r ^ i.val)) ^ r = z ^ (r ^ d) := by
      rw [← pow_mul, ← pow_succ, he]
    rw [hz]
    exact semilinear_diagonal_commutes c z _ σ hσ

private lemma cyclic_shift_power_scalar {F K : Type*} [Field F] [Field K] [Algebra F K]
    (d D : ℕ) (hd : 0 < d) (c : K) (σ : K ≃ₐ[F] K)
    (w : F) (hσ : σ ^ D = 1)
    (hc : ∏ i ∈ Finset.range D, (σ ^ i) c = algebraMap F K w) :
    shiftN (twistedOperator c σ) d hd 1 ^ (d * D) =
      algebraMap F (Module.End F (Fin d → K)) w := by
  rw [shiftN_pow, shiftN_multiple, twistedOperator_pow, hσ, hc]
  apply LinearMap.ext
  intro x
  funext i
  simp [blockDiagonal_apply, twistedOperator, Algebra.smul_def]

private lemma primitive_diagonal_period {F K : Type*} [Field F] [Field K] [Algebra F K]
    (d N r : ℕ) (z : K) (hz : z ^ N = 1) :
    diagonalLmulHom (F := F) (Fin d) (fun i ↦ z ^ (r ^ i.val)) ^ N = 1 := by
  rw [← map_pow, ← map_one (diagonalLmulHom (F := F) (Fin d))]
  congr 1
  funext i
  simp [pow_right_comm, hz]

end MetacyclicProof


namespace MetacyclicArithmetic

private lemma same_power_subgroup {M : Type*} [Monoid M] [Finite Mˣ] [IsCyclic Mˣ]
    {x y : M} (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (h : orderOf x = orderOf y) :
    Subgroup.zpowers hx.unit = Subgroup.zpowers hy.unit := by
  apply IsCyclic.subgroup_eq_iff_card_eq.mpr
  simp only [Nat.card_zpowers]
  change orderOf hx.unit = orderOf hy.unit
  rw [← orderOf_units, ← orderOf_units]
  exact h

private lemma orderOf_cast_of_orderOf_eq {p n s v : ℕ} (r : ℤ)
    (hp : p.Prime) (hodd : Odd p) (hs : s < n) (hv : v ≤ n)
    (hr : orderOf (r : ZMod (p ^ n)) = p ^ s) :
    orderOf (r : ZMod (p ^ v)) = p ^ (v - (n - s)) := by
  have hnz : n - s ≠ 0 := by omega
  have hp2 : p ≠ 2 := hodd.ne_two_of_dvd_nat (dvd_refl p)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hm : n - s + 2 ≤ p * (n - s) := by
    have hpos : 1 ≤ n - s := Nat.one_le_iff_ne_zero.mpr hnz
    calc
      n - s + 2 ≤ 3 * (n - s) := by omega
      _ ≤ p * (n - s) := Nat.mul_le_mul_right (n - s) hp3
  let q : ℤ := 1 + (p : ℤ) ^ (n - s)
  have hq (v : ℕ) (h : n - s ≤ v) :
      orderOf (q : ZMod (p ^ v)) = p ^ (v - (n - s)) := by
    have he : v - (n - s) + (n - s) = v := Nat.sub_add_cancel h
    have hh := ZMod.orderOf_one_add_mul_prime_pow hp (n - s) hm
      1 (by exact_mod_cast hp.not_dvd_one) (v - (n - s))
    rw [he] at hh
    simpa only [q, Int.cast_add, Int.cast_one, Int.cast_pow, Int.cast_natCast,
      mul_one] using hh
  have hqn : orderOf (q : ZMod (p ^ n)) = p ^ s := by
    simpa only [Nat.sub_sub_self (Nat.le_of_lt hs)] using hq n (Nat.sub_le _ _)
  have hx : IsOfFinOrder (r : ZMod (p ^ n)) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨p ^ s, pow_pos hp.pos s, hr ▸ pow_orderOf_eq_one _⟩
  have hy : IsOfFinOrder (q : ZMod (p ^ n)) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨p ^ s, pow_pos hp.pos s, hqn ▸ pow_orderOf_eq_one _⟩
  let : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let : IsCyclic (ZMod (p ^ n))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 n
  have heq := same_power_subgroup hx hy (hr.trans hqn.symm)
  let f := ZMod.unitsMap (pow_dvd_pow p hv)
  have heq' := congrArg (fun H : Subgroup (ZMod (p ^ n))ˣ ↦ H.map f) heq
  rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers] at heq'
  have hcard := congrArg (fun H : Subgroup (ZMod (p ^ v))ˣ ↦ Nat.card H) heq'
  rw [Nat.card_zpowers, Nat.card_zpowers, ← orderOf_units, ← orderOf_units] at hcard
  have hcastx : (f hx.unit : ZMod (p ^ v)) = r := by
    change ((r : ZMod (p ^ n)).cast : ZMod (p ^ v)) = r
    exact ZMod.cast_intCast (pow_dvd_pow p hv) r
  have hcasty : (f hy.unit : ZMod (p ^ v)) = q := by
    change ((q : ZMod (p ^ n)).cast : ZMod (p ^ v)) = q
    exact ZMod.cast_intCast (pow_dvd_pow p hv) q
  rw [hcastx, hcasty] at hcard
  rw [hcard]
  by_cases h : n - s ≤ v
  · exact hq v h
  · have hv' : v ≤ n - s := by omega
    have hzero : (p : ZMod (p ^ v)) ^ (n - s) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p hv'
    simp [q, hzero, Nat.sub_eq_zero_of_le hv']

private lemma residueOrder (p n s : ℕ) (r : ℤ) (hp : p.Prime) (hodd : Odd p)
    (hs : s < n) (hr : orderOf (r : ZMod (p ^ n)) = p ^ s) :
    let r₀ := (r : ZMod (p ^ n)).val
    ∀ v ≤ n, orderOf (r₀ : ZMod (p ^ v)) = p ^ (v - (n - s)) := by
  dsimp only
  intro v hv
  have hcast : ((r : ZMod (p ^ n)).val : ZMod (p ^ v)) = (r : ZMod (p ^ v)) := by
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    calc
      _ = ZMod.castHom (pow_dvd_pow p hv) (ZMod (p ^ v))
        ((r : ZMod (p ^ n)).val : ZMod (p ^ n)) := (map_natCast _ _).symm
      _ = ZMod.castHom (pow_dvd_pow p hv) (ZMod (p ^ v)) (r : ZMod (p ^ n)) :=
        congrArg _ (ZMod.natCast_zmod_val _)
      _ = _ := map_intCast _ _
  rw [hcast]
  exact orderOf_cast_of_orderOf_eq r hp hodd hs hv hr

private lemma natural_coprime_of_order {p n h : ℕ} (r : ℕ) (hp : p.Prime)
    (hn : 1 ≤ n) (hh : 1 ≤ h)
    (hr : ∀ v ≤ n, orderOf (r : ZMod (p ^ v)) = p ^ (v - h)) :
    Nat.Coprime r p := by
  have he := hr 1 hn
  rw [pow_one, Nat.sub_eq_zero_of_le hh, pow_zero, orderOf_eq_one_iff] at he
  apply Nat.Coprime.symm
  apply (hp.coprime_iff_not_dvd).mpr
  intro hd
  have hz : (r : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  let : Fact p.Prime := ⟨hp⟩
  exact zero_ne_one (hz.symm.trans he)

private lemma action_power_order {p h v L r : ℕ} (hp : p.Prime) (hhL : h ≤ L) (hLv : L ≤ v)
    (hr : orderOf (r : ZMod (p ^ v)) = p ^ (v - h)) :
    orderOf ((r : ZMod (p ^ v)) ^ (p ^ (L - h))) = p ^ (v - L) := by
  have hd : p ^ (L - h) ∣ orderOf (r : ZMod (p ^ v)) := by
    rw [hr]
    exact pow_dvd_pow p (Nat.sub_le_sub_right hLv h)
  rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) hd, hr]
  have he : p ^ (v - h) = p ^ (L - h) * p ^ (v - L) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he, Nat.mul_div_right _ (pow_pos hp.pos _)]

private lemma power_fix_lower {p h L r : ℕ}
    (hr : orderOf (r : ZMod (p ^ L)) = p ^ (L - h)) :
    r ^ (p ^ (L - h)) ≡ 1 [MOD p ^ L] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_pow, Nat.cast_one, hr] using
    pow_orderOf_eq_one (r : ZMod (p ^ L))

private lemma pow_one_of_order {p n h r : ℕ} (hhn : h ≤ n)
    (hr : ∀ v ≤ n, orderOf (r : ZMod (p ^ v)) = p ^ (v - h)) :
    (r : ZMod (p ^ h)) = 1 := by
  have he := hr h hhn
  simpa only [Nat.sub_self, pow_zero, orderOf_eq_one_iff] using he

end MetacyclicArithmetic

section

set_option backward.isDefEq.respectTransparency false


namespace MetacyclicCyclotomic

private lemma finrank_primePower (p e : ℕ) (hp : p.Prime) (K : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {p ^ e} ℚ K] : Module.finrank ℚ K = (p ^ e).totient :=
  have : NeZero p := ⟨hp.ne_zero⟩
  IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos (p ^ e)))

private lemma adjoin_over_larger_field {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    {z : L} (hz : Algebra.adjoin K {z} = ⊤) : Algebra.adjoin F {z} = ⊤ := by
  rw [← Algebra.adjoin_adjoin_of_tower K, hz]
  exact top_unique Algebra.subset_adjoin

private lemma relative_finrank {p v l : ℕ} (hp : p.Prime) (hl : 1 ≤ l) (hlv : l ≤ v)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p ^ v} ℚ K]
    (F : IntermediateField ℚ K) [IsCyclotomicExtension {p ^ l} ℚ F] :
    Module.finrank F K = p ^ (v - l) := by
  have hmul := Module.finrank_mul_finrank ℚ F K
  have hF : Module.finrank ℚ F = (p ^ l).totient := by
    convert finrank_primePower p l hp F using 1
    congr 1
    exact Subsingleton.elim _ _
  rw [finrank_primePower p v hp K, hF] at hmul
  have hv : 1 ≤ v := le_trans hl hlv
  rw [Nat.totient_prime_pow hp hl,
    Nat.totient_prime_pow hp hv] at hmul
  have hpow : p ^ (v - 1) = p ^ (l - 1) * p ^ (v - l) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hmul
  have hpos : 0 < p ^ (l - 1) * (p - 1) :=
    Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
  apply Nat.mul_left_cancel hpos
  convert hmul using 1
  ac_rfl

private lemma relative_minpoly {p v l : ℕ} (hp : p.Prime) (hl : 1 ≤ l) (hlv : l ≤ v)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p ^ v} ℚ K]
    (F : IntermediateField ℚ K) [IsCyclotomicExtension {p ^ l} ℚ F]
    (z : K) (hz : IsPrimitiveRoot z (p ^ v))
    (w : F) (hw : z ^ (p ^ (v - l)) = algebraMap F K w) :
    minpoly F z = Polynomial.X ^ (p ^ (v - l)) - Polynomial.C w := by
  let : NeZero (p ^ v) := ⟨pow_ne_zero v hp.ne_zero⟩
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p ^ v} ℚ K
  let pb : PowerBasis F K := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite F z)
    (adjoin_over_larger_field (K := ℚ)
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top hz))
  have hdeg : (minpoly F z).natDegree = p ^ (v - l) := by
    rw [← show pb.gen = z from rfl, pb.natDegree_minpoly, ← pb.finrank]
    exact relative_finrank hp hl hlv F
  symm
  apply minpoly.unique_of_degree_le_degree_minpoly F z
    (Polynomial.monic_X_pow_sub_C w (pow_ne_zero _ hp.ne_zero))
  · simp [hw]
  · rw [Polynomial.degree_X_pow_sub_C (pow_pos hp.pos _),
      Polynomial.degree_eq_natDegree (minpoly.ne_zero (IsIntegral.of_finite F z)), hdeg]

private lemma relative_norm {p v l : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hl : 1 ≤ l) (hlv : l ≤ v)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p ^ v} ℚ K]
    (F : IntermediateField ℚ K) [IsCyclotomicExtension {p ^ l} ℚ F]
    (z : K) (hz : IsPrimitiveRoot z (p ^ v))
    (w : F) (hw : z ^ (p ^ (v - l)) = algebraMap F K w) :
    Algebra.norm F z = w := by
  let : NeZero (p ^ v) := ⟨pow_ne_zero v hp.ne_zero⟩
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p ^ v} ℚ K
  let pb : PowerBasis F K := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite F z)
    (adjoin_over_larger_field (K := ℚ)
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top hz))
  have hmin := relative_minpoly hp hl hlv F z hz w hw
  have hd : pb.dim = p ^ (v - l) := by
    rw [← pb.finrank]
    exact relative_finrank hp hl hlv F
  rw [← show pb.gen = z from rfl, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    show pb.gen = z from rfl, hmin, hd]
  simp [Polynomial.coeff_X_pow,
    (pow_ne_zero (v - l) hp.ne_zero).symm, hodd.pow.neg_one_pow]

private lemma automorphism_powers_product {F K : Type*} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    (σ : K ≃ₐ[F] K) (hσ : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ)
    (z : K) :
    ∏ i ∈ Finset.range (Module.finrank F K), (σ ^ i) z = algebraMap F K (Algebra.norm F z) := by
  classical
  rw [Algebra.norm_eq_prod_automorphisms, ← IsCyclic.image_range_orderOf hσ,
    ← IsGalois.card_aut_eq_finrank, ← orderOf_eq_card_of_forall_mem_zpowers hσ,
    Finset.prod_image (by simpa using pow_injOn_Iio_orderOf)]

private lemma primePower_pow_root {K : Type*} [Field K] {p v l : ℕ}
    (hp : p.Prime) (hlv : l ≤ v) {z : K} (hz : IsPrimitiveRoot z (p ^ v)) :
    IsPrimitiveRoot (z ^ (p ^ (v - l))) (p ^ l) :=
  hz.pow (pow_pos hp.pos v) (by rw [← pow_add, Nat.sub_add_cancel hlv])

private lemma adjoin_pow_cyclotomic {p v l : ℕ} (hp : p.Prime) (hlv : l ≤ v)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p ^ v} ℚ K]
    (z : K) (hz : IsPrimitiveRoot z (p ^ v)) :
    IsCyclotomicExtension {p ^ l} ℚ
      (IntermediateField.adjoin ℚ {z ^ (p ^ (v - l))}) := by
  let : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  let : Algebra.IsIntegral ℚ K := IsCyclotomicExtension.integral {p ^ v} ℚ K
  convert (primePower_pow_root hp hlv hz).intermediateField_adjoin_isCyclotomicExtension ℚ using 1
  exact Subsingleton.elim _ _

private lemma exists_relative_automorphism {p v l : ℕ} (hp : p.Prime)
    (hl : 1 ≤ l) (hlv : l ≤ v)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p ^ v} ℚ K]
    (z : K) (hz : IsPrimitiveRoot z (p ^ v))
    (r : (ZMod (p ^ v))ˣ)
    (hfix : (r : ZMod (p ^ v)).val ≡ 1 [MOD p ^ l])
    (hr : orderOf (r : ZMod (p ^ v)) = p ^ (v - l)) :
    let F := IntermediateField.adjoin ℚ {z ^ (p ^ (v - l))}
    ∃ σ : K ≃ₐ[F] K,
      σ z = z ^ (r : ZMod (p ^ v)).val ∧
      (∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ) := by
  let : NeZero (p ^ v) := ⟨pow_ne_zero v hp.ne_zero⟩
  let : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p ^ v} ℚ K
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p ^ v} ℚ K
  let F := IntermediateField.adjoin ℚ {z ^ (p ^ (v - l))}
  let : IsCyclotomicExtension {p ^ l} ℚ F := adjoin_pow_cyclotomic hp hlv z hz
  have hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos (p ^ v))
  let e := IsCyclotomicExtension.autEquivPow K hirr
  have hσ : e.symm r z = z ^ (r : ZMod (p ^ v)).val := by
    simpa [e] using
      IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one K hirr (e.symm r) hz.pow_eq_one
  have hfixed : e.symm r ∈ F.fixingSubgroup := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      ((IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ (e.symm r)).mpr ?_)
    rintro _ rfl
    rw [AlgEquiv.smul_def, map_pow, hσ, pow_right_comm]
    exact (pow_eq_pow_of_modEq hfix (primePower_pow_root hp hlv hz).pow_eq_one).trans
      (pow_one _)
  let τ := F.fixingSubgroupEquiv ⟨e.symm r, hfixed⟩
  refine ⟨τ, hσ, ?_⟩
  have ho : orderOf τ = p ^ (v - l) := by
    rw [MulEquiv.orderOf_eq, Subgroup.orderOf_mk, MulEquiv.orderOf_eq, ← orderOf_units, hr]
  have htop : Subgroup.zpowers τ = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top (Subgroup.zpowers τ)).mp
    rw [Nat.card_zpowers, IsGalois.card_aut_eq_finrank, relative_finrank hp hl hlv F, ho]
  intro τ'
  rw [htop]
  trivial

end MetacyclicCyclotomic

namespace MetacyclicConstruction

open MetacyclicProof MetacyclicArithmetic MetacyclicCyclotomic

private structure BlockData (p L d v qA qB : ℕ) (G : Type*) [Group G] (a b : G) where
  root : CyclotomicField (p ^ L) ℚ
  primitive : IsPrimitiveRoot root (p ^ L)
  hom : MonoidAlgebra ℚ G →ₐ[ℚ]
    Matrix (Fin d) (Fin d) (CyclotomicField (p ^ L) ℚ)
  surjective : Function.Surjective hom
  a_power : hom (MonoidAlgebra.single a 1) ^ d =
    algebraMap (CyclotomicField (p ^ L) ℚ) _ (root ^ qA)
  b_power : hom (MonoidAlgebra.single b 1) ^ d =
    algebraMap (CyclotomicField (p ^ L) ℚ) _ (root ^ qB)
  a_cyclotomic : Polynomial.aeval (hom (MonoidAlgebra.single a 1))
    (Polynomial.cyclotomic (p ^ v) ℚ) = 0

private lemma primitive_aeval_cyclotomic {K : Type*} [Field K] [Algebra ℚ K]
    {d : ℕ} (hd : 0 < d) {z : K} (hz : IsPrimitiveRoot z d) :
    Polynomial.aeval z (Polynomial.cyclotomic d ℚ) = 0 := by
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero (d : K) := hz.neZero'
  rw [← Polynomial.eval_map_algebraMap, Polynomial.map_cyclotomic]
  exact hz.isRoot_cyclotomic hd

private lemma diagonal_cyclotomic {F K : Type*} [Field F] [Field K]
    [Algebra ℚ F] [Algebra ℚ K] [Algebra F K]
    {ι : Type*} (z : ι → K) {v : ℕ} (hv : 0 < v)
    (hz : ∀ i, IsPrimitiveRoot (z i) v) :
    Polynomial.aeval (diagonalLmulHom (F := F) ι z)
      (Polynomial.cyclotomic v ℚ) = 0 := by
  let f := (diagonalLmulHom (F := F) (K := K) ι).restrictScalars ℚ
  have hh : Polynomial.aeval z (Polynomial.cyclotomic v ℚ) = 0 := by
    funext i
    rw [Polynomial.aeval_pi_apply₂]
    exact primitive_aeval_cyclotomic hv (hz i)
  change Polynomial.aeval (f z) (Polynomial.cyclotomic v ℚ) = 0
  rw [Polynomial.aeval_algHom_apply, hh, map_zero]

private def endoMatrixEquiv {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (d : ℕ) (hd : Module.finrank F V = d) :
    Module.End F V ≃ₐ[F] Matrix (Fin d) (Fin d) F :=
  LinearMap.toMatrixAlgEquiv ((Module.finBasis F V).reindex (finCongr hd))

private lemma transport_block {G : Type*} [Group G] (a b : G)
    {p L d v qA qB : ℕ} (hp : p.Prime)
    {F V : Type*} [Field F] [Algebra ℚ F]
    [IsCyclotomicExtension {p ^ L} ℚ F]
    [AddCommGroup V] [Module F V] [Module ℚ V] [IsScalarTower ℚ F V]
    [FiniteDimensional F V]
    (ζ : F) (hζ : IsPrimitiveRoot ζ (p ^ L))
    (ρ : MonoidAlgebra ℚ G →ₐ[ℚ] Module.End F V) (hρ : Function.Surjective ρ)
    (hd : Module.finrank F V = d)
    (ha : ρ (MonoidAlgebra.single a 1) ^ d = algebraMap F _ (ζ ^ qA))
    (hb : ρ (MonoidAlgebra.single b 1) ^ d = algebraMap F _ (ζ ^ qB))
    (hc : Polynomial.aeval (ρ (MonoidAlgebra.single a 1))
      (Polynomial.cyclotomic (p ^ v) ℚ) = 0) :
    Nonempty (BlockData p L d v qA qB G a b) := by
  let : NeZero (p ^ L) := ⟨pow_ne_zero L hp.ne_zero⟩
  let eF : F ≃ₐ[ℚ] CyclotomicField (p ^ L) ℚ :=
    IsCyclotomicExtension.algEquiv {p ^ L} ℚ F _
  let eV := endoMatrixEquiv (V := V) d hd
  let e : Module.End F V ≃ₐ[ℚ]
      Matrix (Fin d) (Fin d) (CyclotomicField (p ^ L) ℚ) :=
    (eV.restrictScalars ℚ).trans (eF.mapMatrix (m := Fin d))
  have hscalar (x : F) : e (algebraMap F (Module.End F V) x) =
      algebraMap (CyclotomicField (p ^ L) ℚ) _ (eF x) := by
    change eF.mapMatrix (eV (algebraMap F (Module.End F V) x)) = _
    rw [eV.commutes]
    ext i j
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp
  refine ⟨⟨eF ζ, hζ.map_of_injective eF.injective,
    e.toAlgHom.comp ρ, e.surjective.comp hρ, ?_, ?_, ?_⟩⟩
  · change e (ρ (MonoidAlgebra.single a 1)) ^ d = _
    rw [← map_pow, ha, hscalar, map_pow]
  · change e (ρ (MonoidAlgebra.single b 1)) ^ d = _
    rw [← map_pow, hb, hscalar, map_pow]
  · change Polynomial.aeval (e (ρ (MonoidAlgebra.single a 1))) _ = 0
    exact (Polynomial.aeval_algHom_apply e.toAlgHom _ _).trans
      ((congrArg e hc).trans e.map_zero)

private lemma pow_congr_mod {K : Type*} [Field K] {N : ℕ} {z : K}
    (hz : z ^ N = 1) {i j : ℕ} (h : (i : ZMod N) = (j : ZMod N)) :
    z ^ i = z ^ j :=
  pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp h) hz

/-- If `z` is a primitive `N`-th root of unity with `N ≠ 0` and `r` has multiplicative order `k`
modulo `N`, then the powers `z ^ (r ^ i)` with `i < k` are pairwise distinct. -/
private lemma orbit_injective {K : Type*} [Field K] {N k r : ℕ} {z : K}
    (hz : IsPrimitiveRoot z N) (hN : N ≠ 0) (hr : orderOf (r : ZMod N) = k) :
    Function.Injective (fun i : Fin k ↦ z ^ (r ^ i.val)) := by
  subst k
  intro i j hij
  have he := (hz.isOfFinOrder hN).pow_eq_pow_iff_modEq.mp hij
  rw [← hz.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow] at he
  exact Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt he)

private lemma full_cyclotomic_diagonals {p h v L r : ℕ} (hp : p.Prime)
    (hh : 1 ≤ h) (hhL : h ≤ L) (hLv : L ≤ v)
    {K : Type*} [Field K] [Algebra ℚ K] [IsCyclotomicExtension {p ^ v} ℚ K]
    (z : K) (hz : IsPrimitiveRoot z (p ^ v)) (hrp : Nat.Coprime r p)
    (hrL : orderOf (r : ZMod (p ^ L)) = p ^ (L - h)) :
    let F := IntermediateField.adjoin ℚ {z ^ (p ^ (v - L))}
    (∀ i : Fin (p ^ (L - h)),
      Algebra.adjoin F {z ^ (r ^ i.val)} = ⊤) ∧
    Function.Injective (fun i : Fin (p ^ (L - h)) ↦ minpoly F (z ^ (r ^ i.val))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let F := IntermediateField.adjoin ℚ {z ^ (p ^ (v - L))}
  let : IsCyclotomicExtension {p ^ L} ℚ F := adjoin_pow_cyclotomic hp hLv z hz
  have hprim (i : ℕ) : IsPrimitiveRoot (z ^ (r ^ i)) (p ^ v) :=
    hz.pow_of_coprime _ ((hrp.pow_left i).pow_right v)
  refine ⟨fun i ↦ adjoin_over_larger_field (K := ℚ)
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top (hprim i.val)), ?_⟩
  intro i j hij
  change minpoly F (z ^ (r ^ i.val)) = minpoly F (z ^ (r ^ j.val)) at hij
  let w : F := ⟨z ^ (p ^ (v - L)), IntermediateField.mem_adjoin_simple_self _ _⟩
  have hmin (i : ℕ) : minpoly F (z ^ (r ^ i)) =
      Polynomial.X ^ (p ^ (v - L)) - Polynomial.C (w ^ (r ^ i)) := by
    apply relative_minpoly hp (le_trans hh hhL) hLv F _ (hprim i)
    change (z ^ (r ^ i)) ^ (p ^ (v - L)) =
      (z ^ (p ^ (v - L))) ^ (r ^ i)
    exact pow_right_comm z _ _
  rw [hmin i.val, hmin j.val, sub_right_inj, Polynomial.C_inj] at hij
  have hprimw : IsPrimitiveRoot w (p ^ L) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp (primePower_pow_root hp hLv hz)
  exact orbit_injective hprimw (NeZero.ne _) hrL hij

private lemma orbit_scalar_power {p h t r : ℕ}
    {K : Type*} [Field K] (z : K) (hz : z ^ (p ^ (h + t)) = 1)
    (hfix : (r : ZMod (p ^ h)) = 1) (i : ℕ) : (z ^ (r ^ i)) ^ (p ^ t) = z ^ (p ^ t) := by
  rw [pow_right_comm]
  have hz' : (z ^ (p ^ t)) ^ (p ^ h) = 1 := by
    rw [← pow_mul, ← pow_add, add_comm, hz]
  have hmod : ((r ^ i : ℕ) : ZMod (p ^ h)) = (1 : ℕ) := by
    rw [Nat.cast_pow, hfix, one_pow, Nat.cast_one]
  exact (pow_congr_mod hz' hmod).trans (pow_one _)

private lemma adjoin_pair_top_left {F : Type*} [Field F] [Algebra ℚ F] (z w : F)
    (hz : Algebra.adjoin ℚ {z} = ⊤) : Algebra.adjoin ℚ {z, w} = ⊤ := by
  apply top_unique
  rw [← hz]
  exact Algebra.adjoin_mono (by intro x hx; simp only [Set.mem_singleton_iff] at hx; simp [hx])

private lemma adjoin_pair_top_right {F : Type*} [Field F] [Algebra ℚ F] (z w : F)
    (hw : Algebra.adjoin ℚ {w} = ⊤) : Algebra.adjoin ℚ {z, w} = ⊤ := by
  rw [Set.pair_comm]
  exact adjoin_pair_top_left w z hw

private lemma units_lift_inverse {p h L : ℕ} (hp : p.Prime) (hhL : h ≤ L)
    (a : (ZMod (p ^ h))ˣ) :
    ∃ l : ℕ, Nat.Coprime l (p ^ L) ∧ (l * (a : ZMod (p ^ h)).val : ZMod (p ^ h)) = 1 := by
  let : NeZero (p ^ L) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ h) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (pow_dvd_pow p hhL) a⁻¹
  refine ⟨(u : ZMod (p ^ L)).val, ZMod.val_coe_unit_coprime u, ?_⟩
  have he : ((u : ZMod (p ^ L)).val : ZMod (p ^ h)) = (a⁻¹ : (ZMod (p ^ h))ˣ) := by
    have hc := congrArg (fun x : (ZMod (p ^ h))ˣ ↦ (x : ZMod (p ^ h))) hu
    simpa only [ZMod.unitsMap_val, ZMod.cast_eq_val] using hc
  rw [he, ZMod.natCast_zmod_val]
  exact Units.inv_mul a

/-- There is block data `BlockData p L d v qA qB` for the semidirect product of cyclic groups of
orders `N` and `M` with action `φ`, taken at its two standard generators. -/
private abbrev HasBlock {N M : ℕ} (φ : Multiplicative (ZMod M) →* MulAut (Multiplicative (ZMod N)))
    (p L d v qA qB : ℕ) : Prop :=
  Nonempty (BlockData p L d v qA qB (Multiplicative (ZMod N) ⋊[φ] Multiplicative (ZMod M))
    (SemidirectProduct.inl (Multiplicative.ofAdd 1))
    (SemidirectProduct.inr (Multiplicative.ofAdd 1)))

section Blocks

variable {p n m h r : ℕ} (hp : p.Prime)
  (hr : ∀ v ≤ n, orderOf (r : ZMod (p ^ v)) = p ^ (v - h))
  (φ : Multiplicative (ZMod (p ^ m)) →* MulAut (Multiplicative (ZMod (p ^ n))))
  (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
    Multiplicative.ofAdd (r : ZMod (p ^ n)))

include hp hr hφ

/-- A block obtained from the cyclic shift by `σ` twisted by `c`. The prime `p`, the action `φ`
sending the generator to its `r`-th power, and the orders `p ^ (v - h)` of `r` modulo `p ^ v` for
`v ≤ n` are as in this section, with `h ≤ n`. Suppose `v ≤ n`, `v ≤ h + t` and `t ≤ m`, let `K / F`
be a finite Galois extension of fields of characteristic zero whose automorphisms are all powers of
`σ`, and let `F` be a `p ^ L`-th cyclotomic extension of `ℚ` with a primitive `p ^ L`-th root of
unity `ζ`. Let `z` in `K` be such that every `z ^ (r ^ i)` is a primitive `p ^ v`-th root of unity,
`z ^ (p ^ t) = ζ ^ qA` and `σ z = z ^ (r ^ d)`, where `0 < d` and `d * [K : F] = p ^ t`, and let
`c ≠ 0` in `K` have norm `ζ ^ qB`. If the `p ^ (m - t)`-th power of `ζ ^ qB` is `1`, `ζ ^ qA` and
`ζ ^ qB` generate `F` over `ℚ`, each `z ^ (r ^ i)` with `i < d` generates `K` over `F`, and these
elements have pairwise distinct minimal polynomials over `F`, then the block exists. -/
private lemma shift_block {t v L d qA qB : ℕ} (hhn : h ≤ n) (hvn : v ≤ n) (hvh : v ≤ h + t)
    (htm : t ≤ m) {F K : Type*} [Field F] [Field K] [Algebra ℚ F] [Algebra ℚ K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] [IsCyclotomicExtension {p ^ L} ℚ F]
    (z : K) (hz : ∀ i, IsPrimitiveRoot (z ^ (r ^ i)) (p ^ v))
    (ζ : F) (hζ : IsPrimitiveRoot ζ (p ^ L)) (hζA : z ^ (p ^ t) = algebraMap F K (ζ ^ qA))
    (hζB : (ζ ^ qB) ^ (p ^ (m - t)) = 1) (hgens : Algebra.adjoin ℚ {ζ ^ qA, ζ ^ qB} = ⊤)
    (hd : 0 < d) (hdD : d * Module.finrank F K = p ^ t)
    (c : K) (hc : c ≠ 0) (hnorm : Algebra.norm F c = ζ ^ qB)
    (σ : K ≃ₐ[F] K) (hσgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ)
    (hσ : σ z = z ^ (r ^ d)) (hg : ∀ i : Fin d, Algebra.adjoin F {z ^ (r ^ i.val)} = ⊤)
    (hne : Function.Injective (fun i : Fin d ↦ minpoly F (z ^ (r ^ i.val)))) :
    HasBlock φ p L (p ^ t) v qA qB := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hz0 : IsPrimitiveRoot z (p ^ v) := by simpa using hz 0
  have hσD : σ ^ Module.finrank F K = 1 := by
    rw [← IsGalois.card_aut_eq_finrank, ← orderOf_eq_card_of_forall_mem_zpowers hσgen]
    exact pow_orderOf_eq_one σ
  let A := diagonalLmulHom (F := F) (Fin d) (fun i ↦ z ^ (r ^ i.val))
  let B := shiftN (twistedOperator c σ) d hd 1
  have hA : A ^ (p ^ n) = 1 :=
    primitive_diagonal_period d _ r z ((hz0.pow_eq_one_iff_dvd _).mpr (pow_dvd_pow p hvn))
  have hBpow : B ^ (p ^ t) = algebraMap F _ (ζ ^ qB) := by
    rw [← hdD]
    exact cyclic_shift_power_scalar d _ hd c σ _ hσD
      (by rw [automorphism_powers_product σ hσgen, hnorm])
  have hB : B ^ (p ^ m) = 1 := by
    rw [← Nat.add_sub_of_le htm, pow_add, pow_mul, hBpow, ← map_pow, hζB, map_one]
  have hcomm : B * A = A ^ (r : ZMod (p ^ n)).val * B := by
    rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hA]
    exact cyclic_shift_relation d hd c z σ r hσ
  let ρ := metacyclicLift (F := ℚ) φ (r : ZMod (p ^ n)) hφ A B hA hB hcomm
  have hρA := metacyclicLift_inl (F := ℚ) φ (r : ZMod (p ^ n)) hφ A B hA hB hcomm
  have hρB := metacyclicLift_inr (F := ℚ) φ (r : ZMod (p ^ n)) hφ A B hA hB hcomm
  have hApow : A ^ (p ^ t) = algebraMap F _ (ζ ^ qA) := by
    rw [← map_pow]
    apply LinearMap.ext
    intro x
    funext i
    change (z ^ (r ^ i.val)) ^ (p ^ t) * x i = (ζ ^ qA) • x i
    rw [Algebra.smul_def, orbit_scalar_power z ((hz0.pow_eq_one_iff_dvd _).mpr (pow_dvd_pow p hvh))
      (pow_one_of_order hhn hr), hζA]
  have hsurj : Function.Surjective ρ := by
    apply shift_representation_surjective d ρ hd σ c hc hσgen
      (fun i ↦ z ^ (r ^ i.val)) (fun i ↦ IsIntegral.of_finite F _) hg hne ⟨_, hρA⟩ ⟨_, hρB⟩
    apply contains_scalars_of_generators ρ.range (ζ ^ qA) (ζ ^ qB) _ _ hgens
    · rw [← hApow]
      exact ρ.range.pow_mem ⟨_, hρA⟩ _
    · rw [← hBpow]
      exact ρ.range.pow_mem ⟨_, hρB⟩ _
  apply transport_block _ _ hp ζ hζ ρ hsurj (by simpa [Module.finrank_pi_fintype] using hdD)
  · rw [hρA, hApow]
  · rw [hρB, hBpow]
  · rw [hρA]
    exact diagonal_cyclotomic _ (NeZero.pos _) fun i ↦ hz i.val

/-- The block over the `p ^ L`-th cyclotomic field cut out of a `p ^ (h + t)`-th one, with the prime
`p`, the action `φ` by `r`-th powers and the orders of `r` as in this section. Here `p` is odd, `r`
is coprime to `p`, `1 ≤ h ≤ L ≤ h + t ≤ n` and `t ≤ m`, the number `l` is coprime to `p ^ L`, and
the exponents satisfy `p ^ (h + t - L) * (l * qA) ≡ p ^ t` modulo `p ^ (h + t)`,
`p ^ L ∣ qB * p ^ (m - t)`, and `qA = 1` or `qB = 1`. -/
private lemma build_shift_block {t L l qA qB : ℕ} (hodd : Odd p) (hh : 1 ≤ h) (hhL : h ≤ L)
    (hLv : L ≤ h + t) (hvn : h + t ≤ n) (htm : t ≤ m) (hrp : Nat.Coprime r p)
    (hl : Nat.Coprime l (p ^ L))
    (hqA : p ^ (h + t - L) * (l * qA) ≡ p ^ t [MOD p ^ (h + t)])
    (hqB : p ^ L ∣ qB * p ^ (m - t)) (hq : qA = 1 ∨ qB = 1) :
    HasBlock φ p L (p ^ t) (h + t) qA qB := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let K := CyclotomicField (p ^ (h + t)) ℚ
  let z := IsCyclotomicExtension.zeta (p ^ (h + t)) ℚ K
  have hz := IsCyclotomicExtension.zeta_spec (p ^ (h + t)) ℚ K
  let F := IntermediateField.adjoin ℚ {z ^ (p ^ (h + t - L))}
  let w : F := ⟨z ^ (p ^ (h + t - L)), IntermediateField.mem_adjoin_simple_self _ _⟩
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p ^ (h + t)} ℚ K
  let : IsCyclotomicExtension {p ^ L} ℚ F := adjoin_pow_cyclotomic hp hLv z hz
  have hζ : IsPrimitiveRoot (w ^ l) (p ^ L) := (IsPrimitiveRoot.coe_submonoidClass_iff.mp
    (primePower_pow_root hp hLv hz)).pow_of_coprime l hl
  have hgen := IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) (B := F) hζ
  let d := p ^ (L - h)
  let u : (ZMod (p ^ (h + t)))ˣ := ZMod.unitOfCoprime (r ^ d)
    ((hrp.pow_left d).pow_right (h + t))
  have hfixu : (u : ZMod (p ^ (h + t))).val ≡ 1 [MOD p ^ L] := by
    have hfix := power_fix_lower (h := h) (hr L (le_trans hLv hvn))
    have he : ((u : ZMod (p ^ (h + t))).val : ZMod (p ^ L)) = (r ^ d : ℕ) := by
      have hcast := congrArg (ZMod.castHom (pow_dvd_pow p hLv) (ZMod (p ^ L)))
        (ZMod.natCast_zmod_val (u : ZMod (p ^ (h + t))))
      simpa only [u, map_natCast, ZMod.coe_unitOfCoprime, map_pow, map_natCast] using hcast
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [he]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hfix
  have huorder : orderOf (u : ZMod (p ^ (h + t))) = p ^ (h + t - L) := by
    simp only [u, ZMod.coe_unitOfCoprime, Nat.cast_pow]
    exact action_power_order hp hhL hLv (hr (h + t) hvn)
  obtain ⟨σ, hσz, hσgen⟩ := exists_relative_automorphism hp
    (le_trans hh hhL) hLv z hz u hfixu huorder
  obtain ⟨hg, hne⟩ := full_cyclotomic_diagonals hp hh hhL hLv z hz hrp
    (hr L (le_trans hLv hvn))
  refine shift_block hp hr φ hφ (by omega) hvn le_rfl htm z
    (fun i ↦ hz.pow_of_coprime _ ((hrp.pow_left i).pow_right _)) (w ^ l) hζ ?_ ?_ ?_
    (d := d) (pow_pos hp.pos _) ?_ (z ^ (l * qB)) (pow_ne_zero _ (hz.ne_zero (NeZero.ne _))) ?_
    σ hσgen ?_ hg hne
  · change z ^ (p ^ t) = ((z ^ (p ^ (h + t - L))) ^ l) ^ qA
    rw [← pow_mul, ← pow_mul]
    exact (pow_eq_pow_of_modEq hqA hz.pow_eq_one).symm
  · rw [← pow_mul]
    exact (hζ.pow_eq_one_iff_dvd _).mpr hqB
  · rcases hq with rfl | rfl <;> rw [pow_one]
    · exact adjoin_pair_top_left _ _ hgen
    · exact adjoin_pair_top_right _ _ hgen
  · rw [relative_finrank hp (le_trans hh hhL) hLv F, ← pow_add]
    congr 1
    omega
  · rw [map_pow, relative_norm hp hodd (le_trans hh hhL) hLv F z hz w rfl, pow_mul]
  · rw [hσz]
    apply pow_congr_mod hz.pow_eq_one
    simp [u]

private lemma base_block {t : ℕ} (hodd : Odd p) (hh : 1 ≤ h)
    (hvn : h + t ≤ n) (htm : t ≤ m) (hrp : Nat.Coprime r p)
    (j : Fin (p ^ min h (m - t))) :
    HasBlock φ p h (p ^ t) (h + t) 1 (p ^ (h - min h (m - t)) * j.val) := by
  refine build_shift_block hp hr φ hφ (l := 1) hodd hh le_rfl (Nat.le_add_right _ _) hvn htm hrp
    (Nat.coprime_one_left _) ?_ ?_ (.inl rfl)
  · rw [Nat.add_sub_cancel_left, mul_one, mul_one]
  · rw [mul_right_comm, ← pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _

private lemma tail_block_small {t L : ℕ} (hodd : Odd p) (hh : 1 ≤ h)
    (hhL : h < L) (hLv : L ≤ h + t) (hLm : L ≤ m - t)
    (hvn : h + t ≤ n) (htm : t ≤ m) (hrp : Nat.Coprime r p) (a : (ZMod (p ^ h))ˣ) :
    HasBlock φ p L (p ^ t) (h + t) (p ^ (L - h) * (a : ZMod (p ^ h)).val) 1 := by
  obtain ⟨l, hl, hla⟩ := units_lift_inverse hp hhL.le a
  refine build_shift_block hp hr φ hφ hodd hh hhL.le hLv hvn htm hrp hl ?_ ?_ (.inr rfl)
  · have he : p ^ t = p ^ (h + t - L) * p ^ (L - h) := by
      rw [← pow_add]; congr 1; omega
    have hla' : l * (a : ZMod (p ^ h)).val ≡ 1 [MOD p ^ h] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_mul, Nat.cast_one] using hla)
    have hmul := hla'.mul_left' (p ^ t)
    rw [← pow_add, add_comm t, mul_one] at hmul
    convert hmul using 1
    rw [he]
    ac_rfl
  · rw [one_mul]
    exact pow_dvd_pow p hLm

/-- The block in which the `p ^ L`-th cyclotomic field is both the ground field and the extension,
with the prime `p`, the action `φ` by `r`-th powers and the orders of `r` as in this section. Here
`h ≤ n`, `v ≤ n`, `v - h ≤ m` and `r` is coprime to `p`. The exponents are such that, for each
primitive `p ^ L`-th root of unity `ζ` in that field, `ζ ^ e` is a primitive `p ^ v`-th root of
unity, and they satisfy `e * p ^ (v - h) = qA`, `p ^ L ∣ qB * p ^ (m - (v - h))`, and
`qA = 1` or `qB = 1`. -/
private lemma field_block {v L e qA qB : ℕ} (hhn : h ≤ n) (hvn : v ≤ n) (htm : v - h ≤ m)
    (hrp : Nat.Coprime r p)
    (he : ∀ ζ : CyclotomicField (p ^ L) ℚ, IsPrimitiveRoot ζ (p ^ L) →
      IsPrimitiveRoot (ζ ^ e) (p ^ v))
    (hqA : e * p ^ (v - h) = qA) (hqB : p ^ L ∣ qB * p ^ (m - (v - h))) (hq : qA = 1 ∨ qB = 1) :
    HasBlock φ p L (p ^ (v - h)) v qA qB := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let K := CyclotomicField (p ^ L) ℚ
  let ζ := IsCyclotomicExtension.zeta (p ^ L) ℚ K
  have hζ := IsCyclotomicExtension.zeta_spec (p ^ L) ℚ K
  have hgen := IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) (B := K) hζ
  refine shift_block hp hr φ hφ hhn hvn (by omega) htm (F := K) (ζ ^ e)
    (fun i ↦ (he ζ hζ).pow_of_coprime _ ((hrp.pow_left i).pow_right _)) ζ hζ ?_ ?_ ?_
    (pow_pos hp.pos _) (by rw [Module.finrank_self, mul_one])
    (ζ ^ qB) (pow_ne_zero _ (hζ.ne_zero (NeZero.ne _))) (by rw [Algebra.norm_self]; rfl)
    1 (fun τ ↦ Subsingleton.elim 1 τ ▸ Subgroup.one_mem _) ?_
    (fun i ↦ Algebra.eq_top_iff.mpr fun x ↦ Subalgebra.algebraMap_mem _ x) ?_
  · rw [← pow_mul, hqA]
    rfl
  · rw [← pow_mul]
    exact (hζ.pow_eq_one_iff_dvd _).mpr hqB
  · rcases hq with rfl | rfl <;> rw [pow_one]
    · exact adjoin_pair_top_left _ _ hgen
    · exact adjoin_pair_top_right _ _ hgen
  · refine (pow_one _).symm.trans (pow_congr_mod (he ζ hζ).pow_eq_one ?_)
    rw [Nat.cast_one, Nat.cast_pow, ← hr v hvn, pow_orderOf_eq_one]
  · intro i j hij
    refine orbit_injective (he ζ hζ) (NeZero.ne _) (hr v hvn) ?_
    simpa only [minpoly.eq_X_sub_C', sub_right_inj, Polynomial.C_inj] using hij

private lemma tail_block_large {t L : ℕ} (hh : 1 ≤ h) (hvL : h + t ≤ L) (hLm : L ≤ m - t)
    (hvn : h + t ≤ n) (htm : t ≤ m) (hrp : Nat.Coprime r p) (a : (ZMod (p ^ h))ˣ) :
    HasBlock φ p L (p ^ t) (h + t) (p ^ (L - h) * (a : ZMod (p ^ h)).val) 1 := by
  have ha : Nat.Coprime (a : ZMod (p ^ h)).val p :=
    (ZMod.val_coe_unit_coprime a).of_dvd_right (dvd_pow_self p (by omega : h ≠ 0))
  have he : p ^ (L - h) = p ^ (L - (h + t)) * p ^ t := by
    rw [← pow_add]; congr 1; omega
  simpa only [Nat.add_sub_cancel_left] using field_block hp hr φ hφ (v := h + t) (L := L)
    (e := p ^ (L - (h + t)) * (a : ZMod (p ^ h)).val) (by omega) hvn (by omega) hrp
    (fun ζ hζ ↦ pow_mul ζ _ _ ▸
      (primePower_pow_root hp hvL hζ).pow_of_coprime _ (ha.pow_right _))
    (by rw [Nat.add_sub_cancel_left, he]; ac_rfl)
    (by rw [Nat.add_sub_cancel_left, one_mul]; exact pow_dvd_pow p hLm) (.inr rfl)

private lemma linear_base {v : ℕ} (hhn : h ≤ n) (hvh : v ≤ h) (hrp : Nat.Coprime r p)
    (j : Fin (p ^ min v m)) :
    HasBlock φ p v 1 v 1 (p ^ (v - min v m) * j.val) := by
  simpa only [Nat.sub_eq_zero_of_le hvh, pow_zero] using field_block hp hr φ hφ (v := v) (L := v)
    (e := 1) hhn (by omega) (by omega) hrp (fun ζ hζ ↦ by rwa [pow_one])
    (by rw [Nat.sub_eq_zero_of_le hvh, pow_zero, mul_one])
    (by
      rw [mul_right_comm, ← pow_add]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _) (.inl rfl)

private lemma linear_tail {v L : ℕ} (hhn : h ≤ n) (hvh : v ≤ h) (hvL : v < L) (hLm : L ≤ m)
    (hrp : Nat.Coprime r p) (a : (ZMod (p ^ v))ˣ) :
    HasBlock φ p L 1 v (p ^ (L - v) * (a : ZMod (p ^ v)).val) 1 := by
  simpa only [Nat.sub_eq_zero_of_le hvh, pow_zero] using field_block hp hr φ hφ (v := v) (L := L)
    (e := p ^ (L - v) * (a : ZMod (p ^ v)).val) hhn (by omega) (by omega) hrp
    (fun ζ hζ ↦ pow_mul ζ _ _ ▸
      (primePower_pow_root hp hvL.le hζ).pow_of_coprime _ (ZMod.val_coe_unit_coprime a))
    (by rw [Nat.sub_eq_zero_of_le hvh, pow_zero, mul_one])
    (by rw [one_mul]; exact pow_dvd_pow p (by omega)) (.inr rfl)

end Blocks

end MetacyclicConstruction

namespace MetacyclicSeparation

open MetacyclicProof MetacyclicConstruction

/-- If `f x` is a root of the `n`-th cyclotomic polynomial over `ℚ`, `g x` is a root of the `m`-th
one, `n ≠ m` and the target `A` of `f` is nontrivial, then some element of the group algebra is
killed by `g` but not by `f`. -/
private lemma separate_cyclotomic {G : Type*} [Group G] (x : MonoidAlgebra ℚ G)
    {A B : Type*} [Ring A] [Ring B] [Nontrivial A] [Algebra ℚ A] [Algebra ℚ B]
    (f : MonoidAlgebra ℚ G →ₐ[ℚ] A) (g : MonoidAlgebra ℚ G →ₐ[ℚ] B)
    (n m : ℕ) (hnm : n ≠ m)
    (hf : Polynomial.aeval (f x) (Polynomial.cyclotomic n ℚ) = 0)
    (hg : Polynomial.aeval (g x) (Polynomial.cyclotomic m ℚ) = 0) :
    ∃ y : MonoidAlgebra ℚ G, g y = 0 ∧ f y ≠ 0 := by
  refine ⟨Polynomial.aeval x (Polynomial.cyclotomic m ℚ), ?_, ?_⟩ <;>
    rw [← Polynomial.aeval_algHom_apply]
  · exact hg
  · exact (Polynomial.aeval_ne_zero_of_isCoprime
      (Polynomial.cyclotomic.isCoprime_rat hnm) _).resolve_left (not_not.mpr hf)

private lemma scalar_map_injective {F : Type*} [Field F] {d : ℕ} (hd : 0 < d) :
    Function.Injective (algebraMap F (Matrix (Fin d) (Fin d) F)) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact (algebraMap F _).injective

private lemma separate_scalar_power {G : Type*} [Group G] (a b : G)
    {F K A B : Type*} [Field F] [Field K] [Ring A] [Ring B]
    [Algebra ℚ A] [Algebra ℚ B]
    [Algebra F A] [Algebra K B]
    (hA : Function.Injective (algebraMap F A))
    (f : MonoidAlgebra ℚ G →ₐ[ℚ] A) (g : MonoidAlgebra ℚ G →ₐ[ℚ] B)
    (d q : ℕ) (u v : F) (u' v' : K)
    (hfa : f (MonoidAlgebra.single a 1) ^ d = algebraMap F A u)
    (hfb : f (MonoidAlgebra.single b 1) ^ d = algebraMap F A v)
    (hga : g (MonoidAlgebra.single a 1) ^ d = algebraMap K B u')
    (hgb : g (MonoidAlgebra.single b 1) ^ d = algebraMap K B v')
    (he : v' = u' ^ q) (hne : v ≠ u ^ q) :
    ∃ x : MonoidAlgebra ℚ G, g x = 0 ∧ f x ≠ 0 := by
  refine ⟨MonoidAlgebra.single b 1 ^ d - (MonoidAlgebra.single a 1 ^ d) ^ q, ?_, ?_⟩
  · rw [map_sub, map_pow, map_pow, map_pow, hga, hgb, he, map_pow, sub_self]
  · simp only [map_sub, map_pow, hfa, hfb]
    rw [← map_pow, ← map_sub]
    exact fun he ↦ hne (sub_eq_zero.mp (hA (he.trans (map_zero _).symm)))

private lemma distinct_root_powers {F : Type*} [Field F] {N : ℕ}
    {z : F} (hz : IsPrimitiveRoot z N) {i j : ℕ} (hi : i < N) (hj : j < N)
    (hij : i ≠ j) : z ^ i ≠ z ^ j := fun h ↦ hij (hz.pow_inj hi hj h)

private lemma scaled_index_lt {p h e : ℕ} (hp : p.Prime) (he : e ≤ h) (i : Fin (p ^ e)) :
    p ^ (h - e) * i.val < p ^ h := by
  have hmul := Nat.mul_lt_mul_of_pos_left i.isLt (pow_pos hp.pos (h - e))
  rwa [← pow_add, Nat.sub_add_cancel he] at hmul

private lemma separation_reverse {R A B : Type*} [Ring R] [Ring A] [Ring B]
    [IsSimpleRing A] [Nontrivial B] (f : R →+* A) (g : R →+* B)
    (hf : Function.Surjective f) (h : ∃ x, g x = 0 ∧ f x ≠ 0) :
    ∃ x, f x = 0 ∧ g x ≠ 0 := by
  obtain ⟨x, hfx, hgx⟩ := exists_one_zero f g hf h
  exact ⟨1 - x, by rw [map_sub, map_one, hfx, sub_self], by
    rw [map_sub, map_one, hgx, sub_zero]; exact one_ne_zero⟩

private lemma scalar_cyclotomic {F A : Type*} [Field F] [Ring A] [Algebra ℚ F] [Algebra ℚ A]
    [Algebra F A] [IsScalarTower ℚ F A] {n : ℕ} (hn : 0 < n) {z : F}
    (hz : IsPrimitiveRoot z n) :
    Polynomial.aeval (algebraMap F A z) (Polynomial.cyclotomic n ℚ) = 0 := by
  exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ F A) _ _).trans
    ((congrArg (algebraMap F A) (primitive_aeval_cyclotomic hn hz)).trans (map_zero _))

private lemma tail_not_power {F : Type*} [Field F] {p H L : ℕ} (hp : p.Prime) (hHL : H < L)
    (z : F) (hz : IsPrimitiveRoot z (p ^ L)) (a q : ℕ) :
    z ≠ (z ^ (p ^ (L - H) * a)) ^ q := by
  intro he
  have hpow : z ^ (p ^ H) = 1 := by
    nth_rw 1 [he]
    rw [← pow_mul, ← pow_mul]
    have hh : p ^ L ∣ (p ^ (L - H) * a) * q * p ^ H := by
      have hpw : p ^ L = p ^ (L - H) * p ^ H := by
        rw [← pow_add, Nat.sub_add_cancel hHL.le]
      rw [show (p ^ (L - H) * a) * q * p ^ H =
        (p ^ (L - H) * p ^ H) * (a * q) by ac_rfl, ← hpw]
      exact dvd_mul_right _ _
    exact (hz.pow_eq_one_iff_dvd _).mpr (by simpa only [mul_assoc] using hh)
  exact (Nat.not_le_of_gt hHL) ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    ((hz.pow_eq_one_iff_dvd _).mp hpow))

end MetacyclicSeparation

namespace MetacyclicAssembly

open MetacyclicProof MetacyclicArithmetic MetacyclicCyclotomic MetacyclicConstruction
  MetacyclicSeparation

private abbrev Range (l u : ℕ) := {i : ℕ // l ≤ i ∧ i ≤ u}

private abbrev Index (p H M : ℕ) :=
  Fin (p ^ min H M) ⊕ (Σ _L : Range (H + 1) M, (ZMod (p ^ H))ˣ)

private def level {p H M : ℕ} : Index p H M → ℕ
  | .inl _ => H
  | .inr i => i.1.val

private def firstPower {p H M : ℕ} : Index p H M → ℕ
  | .inl _ => 1
  | .inr i => p ^ (i.1.val - H) * (i.2 : ZMod (p ^ H)).val

private def secondPower {p H M : ℕ} : Index p H M → ℕ
  | .inl j => p ^ (H - min H M) * j.val
  | .inr _ => 1

private abbrev Component (p H M d : ℕ) (i : Index p H M) :=
  Matrix (Fin d) (Fin d) (CyclotomicField (p ^ level i) ℚ)

private abbrev ShellAlgebra (p H M d : ℕ) := (i : Index p H M) → Component p H M d i

private lemma make_nonlinear {p n m h t r : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hh : 1 ≤ h)
    (hvn : h + t ≤ n) (htm : t ≤ m) (hrp : Nat.Coprime r p)
    (hr : ∀ v ≤ n, orderOf (r : ZMod (p ^ v)) = p ^ (v - h))
    (φ : Multiplicative (ZMod (p ^ m)) →*
      MulAut (Multiplicative (ZMod (p ^ n))))
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r : ZMod (p ^ n)))
    (i : Index p h (m - t)) :
    HasBlock φ p (level i) (p ^ t) (h + t) (firstPower i) (secondPower i) := by
  rcases i with j | ⟨L, a⟩
  · exact base_block hp hr φ hφ hodd hh hvn htm hrp j
  · by_cases hLv : L.val ≤ h + t
    · exact tail_block_small hp hr φ hφ hodd hh (by omega) hLv L.prop.2 hvn htm hrp a
    · exact tail_block_large hp hr φ hφ hh (by omega) L.prop.2 hvn htm hrp a

private lemma make_linear {p n m h v r : ℕ} (hp : p.Prime) (hhn : h ≤ n) (hvh : v ≤ h)
    (hrp : Nat.Coprime r p)
    (hr : ∀ w ≤ n, orderOf (r : ZMod (p ^ w)) = p ^ (w - h))
    (φ : Multiplicative (ZMod (p ^ m)) →*
      MulAut (Multiplicative (ZMod (p ^ n))))
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r : ZMod (p ^ n))) (i : Index p v m) :
    HasBlock φ p (level i) 1 v (firstPower i) (secondPower i) := by
  rcases i with j | ⟨L, a⟩
  · exact linear_base hp hr φ hφ hhn hvh hrp j
  · exact linear_tail hp hr φ hφ hhn hvh (by omega) L.prop.2 hrp a

private lemma separates_base {G : Type*} [Group G] (a b : G) {p H M d v : ℕ}
    (hp : p.Prime) (hd : 0 < d) (i j : Fin (p ^ min H M)) (hij : i ≠ j)
    (f : BlockData p H d v 1 (p ^ (H - min H M) * i.val) G a b)
    (g : BlockData p H d v 1 (p ^ (H - min H M) * j.val) G a b) :
    ∃ x, g.hom x = 0 ∧ f.hom x ≠ 0 := by
  apply separate_scalar_power a b (scalar_map_injective hd) f.hom g.hom
    d (p ^ (H - min H M) * j.val) (f.root ^ 1) _ (g.root ^ 1) _
    f.a_power f.b_power g.a_power g.b_power
  · rw [pow_one]
  · rw [pow_one]
    exact distinct_root_powers f.primitive
      (scaled_index_lt hp (min_le_left H M) i) (scaled_index_lt hp (min_le_left H M) j)
      (fun h ↦ hij (Fin.ext (Nat.mul_left_cancel (pow_pos hp.pos _) h)))

private lemma separates_tail_same_level {G : Type*} [Group G] (a b : G) {p H L d v : ℕ}
    (hp : p.Prime) (hHL : H ≤ L) (hd : 0 < d)
    (i j : (ZMod (p ^ H))ˣ) (hij : i ≠ j)
    (f : BlockData p L d v (p ^ (L - H) * (i : ZMod (p ^ H)).val) 1 G a b)
    (g : BlockData p L d v (p ^ (L - H) * (j : ZMod (p ^ H)).val) 1 G a b) :
    ∃ x, g.hom x = 0 ∧ f.hom x ≠ 0 := by
  let : NeZero (p ^ H) := ⟨pow_ne_zero H hp.ne_zero⟩
  apply separate_scalar_power b a (scalar_map_injective hd) f.hom g.hom
    d (p ^ (L - H) * (j : ZMod (p ^ H)).val) (f.root ^ 1) _ (g.root ^ 1) _
    f.b_power f.a_power g.b_power g.a_power
  · rw [pow_one]
  · rw [pow_one]
    apply distinct_root_powers f.primitive
    · exact scaled_index_lt hp hHL ⟨(i : ZMod (p ^ H)).val, ZMod.val_lt _⟩
    · exact scaled_index_lt hp hHL ⟨(j : ZMod (p ^ H)).val, ZMod.val_lt _⟩
    · intro he
      apply hij
      apply Units.ext
      apply ZMod.val_injective
      exact Nat.mul_left_cancel (pow_pos hp.pos _) he

private lemma separates_tail_levels {G : Type*} [Group G] (a b : G) {p H L L' d v : ℕ}
    (hp : p.Prime) (hd : 0 < d) (hLL : L ≠ L')
    (i j : (ZMod (p ^ H))ˣ)
    (f : BlockData p L d v (p ^ (L - H) * (i : ZMod (p ^ H)).val) 1 G a b)
    (g : BlockData p L' d v (p ^ (L' - H) * (j : ZMod (p ^ H)).val) 1 G a b) :
    ∃ x, g.hom x = 0 ∧ f.hom x ≠ 0 := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  apply separate_cyclotomic (.single b 1 ^ d) f.hom g.hom (p ^ L) (p ^ L')
    (fun he ↦ hLL ((Nat.pow_right_injective hp.two_le) he))
  · rw [map_pow, f.b_power, pow_one]
    exact scalar_cyclotomic (pow_pos hp.pos _) f.primitive
  · rw [map_pow, g.b_power, pow_one]
    exact scalar_cyclotomic (pow_pos hp.pos _) g.primitive

private lemma separates_tail_base {G : Type*} [Group G] (a b : G) {p H L M d v : ℕ}
    (hp : p.Prime) (hd : 0 < d) (hHL : H < L)
    (i : (ZMod (p ^ H))ˣ) (j : Fin (p ^ min H M))
    (f : BlockData p L d v (p ^ (L - H) * (i : ZMod (p ^ H)).val) 1 G a b)
    (g : BlockData p H d v 1 (p ^ (H - min H M) * j.val) G a b) :
    ∃ x, g.hom x = 0 ∧ f.hom x ≠ 0 := by
  apply separate_scalar_power a b (scalar_map_injective hd) f.hom g.hom
    d (p ^ (H - min H M) * j.val) _ (f.root ^ 1) (g.root ^ 1) _
    f.a_power f.b_power g.a_power g.b_power
  · rw [pow_one]
  · rw [pow_one]
    exact tail_not_power hp hHL f.root f.primitive _ _

private lemma shell_separates {G : Type*} [Group G] (a b : G) {p H M d v : ℕ}
    (hp : p.Prime) (hd : 0 < d)
    (f : (i : Index p H M) → BlockData p (level i) d v (firstPower i) (secondPower i) G a b)
    (i j : Index p H M) (hij : i ≠ j) :
    ∃ x, (f j).hom x = 0 ∧ (f i).hom x ≠ 0 := by
  classical
  rcases i with i | ⟨L, i⟩ <;> rcases j with j | ⟨L', j⟩
  · exact separates_base a b hp hd i j (fun h ↦ hij (congrArg Sum.inl h)) _ _
  · let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact separation_reverse ((f (.inr ⟨L', j⟩)).hom.toRingHom)
      ((f (.inl i)).hom.toRingHom) (f _).surjective
      (separates_tail_base (H := H) (L := L'.val) a b hp hd (by omega) j i _ _)
  · exact separates_tail_base (H := H) (L := L.val) a b hp hd (by omega) i j _ _
  · by_cases hL : L = L'
    · subst L'
      exact separates_tail_same_level (H := H) (L := L.val) a b hp (by omega) hd i j
        (fun h ↦ hij (by subst j; rfl)) _ _
    · exact separates_tail_levels a b hp hd (fun he ↦ hL (Subtype.ext he)) i j _ _

end MetacyclicAssembly

section

open MetacyclicAssembly

local instance finiteRange (l u : ℕ) : Fintype (Range l u) :=
  Set.instFintypeIcc l u

namespace MetacyclicCounting

open MetacyclicAssembly MetacyclicProof MetacyclicCyclotomic

private lemma sum_rangeIndex {A : Type*} [AddCommMonoid A] (f : ℕ → A) (l u : ℕ) :
    (∑ i : Range l u, f i.val) = ∑ j ∈ Finset.range (u + 1 - l), f (l + j) := by
  rw [← Finset.sum_Ico_eq_sum_range]
  exact (Finset.sum_subtype _ (by simp) f).symm

private lemma sum_totient_prime_pow (p : ℕ) (hp : p.Prime) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (p ^ i).totient = p ^ m := by
  rw [← Nat.sum_divisors_prime_pow hp, Nat.sum_totient]

private lemma sum_totient_interval (p l u : ℕ) (hp : p.Prime) (hlu : l ≤ u) :
    (∑ i : Range (l + 1) u, (p ^ i.val).totient) + p ^ l = p ^ u := by
  rw [sum_rangeIndex (fun i ↦ (p ^ i).totient) (l + 1) u]
  have he : u + 1 = (l + 1) + (u - l) := by omega
  have hsum := sum_totient_prime_pow p hp u
  rw [he, Finset.sum_range_add, sum_totient_prime_pow p hp l] at hsum
  simpa [show u + 1 - (l + 1) = u - l by omega, add_comm] using hsum

private lemma shell_weight (p H M : ℕ) (hp : p.Prime) :
    (p ^ min H M) * (p ^ H).totient +
      (p ^ H).totient * (∑ i : Range (H + 1) M, (p ^ i.val).totient) =
    (p ^ H).totient * p ^ M := by
  by_cases hHM : H ≤ M
  · have hs := sum_totient_interval p H M hp hHM
    rw [min_eq_left hHM, mul_comm (p ^ H)]
    rw [← mul_add, add_comm (p ^ H), hs]
  · have hempty : IsEmpty (Range (H + 1) M) := ⟨fun i ↦ by have := i.prop; omega⟩
    simp [min_eq_right (Nat.le_of_not_ge hHM), mul_comm]

private lemma finrank_shell (p H M d : ℕ) (hp : p.Prime) :
    Module.finrank ℚ (ShellAlgebra p H M d) = d * d * (p ^ H).totient * p ^ M := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  have hf (i : Index p H M) : Module.finrank ℚ (Component p H M d i) =
      d * d * (p ^ level i).totient := by
    rw [Module.finrank_matrix, Fintype.card_fin,
      finrank_primePower p (level i) hp (CyclotomicField _ ℚ)]
  rw [Module.finrank_pi_fintype]
  simp_rw [hf]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [level, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hu : Fintype.card (ZMod (p ^ H))ˣ = (p ^ H).totient := ZMod.card_units_eq_totient _
  rw [hu]
  rw [Finset.sum_congr rfl (fun i _ ↦ show
    (p ^ H).totient * (d * d * (p ^ i.val).totient) =
      d * d * (p ^ H).totient * (p ^ i.val).totient by ac_rfl)]
  rw [← Finset.mul_sum]
  calc
    _ = d * d * ((p ^ min H M) * (p ^ H).totient +
        (p ^ H).totient * (∑ i : Range (H + 1) M, (p ^ i.val).totient)) := by
          change (p ^ min H M) * (d * d * (p ^ H).totient) +
            (d * d * (p ^ H).totient) * (∑ i : Range (H + 1) M, (p ^ i.val).totient) = _
          ring
    _ = _ := by rw [shell_weight p H M hp]; ac_rfl

private lemma nonlinear_dimensions (p h m s : ℕ) (hp : p.Prime) (hh : 1 ≤ h) (hsm : s ≤ m) :
    p ^ (h + m) +
      ∑ t : Range 1 s, p ^ t.val * p ^ t.val * (p ^ h).totient * p ^ (m - t.val) =
    p ^ (h + s + m) := by
  induction s with
  | zero =>
    have : IsEmpty (Range 1 0) := ⟨fun t ↦ by have := t.prop; omega⟩
    simp
  | succ s ih =>
    have hsm' : s ≤ m := by omega
    have hs := ih hsm'
    rw [sum_rangeIndex (fun t ↦ p ^ t * p ^ t * (p ^ h).totient * p ^ (m - t)) 1 s] at hs
    rw [sum_rangeIndex (fun t ↦ p ^ t * p ^ t * (p ^ h).totient * p ^ (m - t)) 1 (s + 1)]
    simp only [Nat.add_sub_cancel] at hs ⊢
    rw [Finset.sum_range_succ, ← add_assoc, hs]
    have hpow : p ^ (s + 1) * p ^ (s + 1) * p ^ (m - (s + 1)) = p ^ (s + 1 + m) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have he : p ^ (1 + s) * p ^ (1 + s) * (p ^ h).totient * p ^ (m - (1 + s)) =
        p ^ (h + s + m) * (p - 1) := by
      rw [Nat.totient_prime_pow hp hh]
      calc
        _ = (p ^ (s + 1) * p ^ (s + 1) * p ^ (m - (s + 1))) * p ^ (h - 1) * (p - 1) := by
          rw [Nat.add_comm 1 s]
          ring
        _ = _ := by rw [hpow, ← pow_add]; congr 2; omega
    rw [he, add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_lt.le]
    rw [← pow_succ]
    congr 1
    omega

end MetacyclicCounting

namespace MetacyclicDecomposition

open MetacyclicProof MetacyclicArithmetic MetacyclicCyclotomic MetacyclicConstruction
  MetacyclicSeparation MetacyclicAssembly MetacyclicCounting

private abbrev TotalIndex (p h m s : ℕ) :=
  (Σ v : Range 0 h, Index p v.val m) ⊕ (Σ t : Range 1 s, Index p h (m - t.val))

private def totalLevel {p h m s : ℕ} : TotalIndex p h m s → ℕ
  | .inl i => level i.2
  | .inr i => level i.2

private def totalDimension {p h m s : ℕ} : TotalIndex p h m s → ℕ
  | .inl _ => 1
  | .inr i => p ^ i.1.val

private def totalExponent {p h m s : ℕ} : TotalIndex p h m s → ℕ
  | .inl i => i.1.val
  | .inr i => h + i.1.val

private def totalFirst {p h m s : ℕ} : TotalIndex p h m s → ℕ
  | .inl i => firstPower i.2
  | .inr i => firstPower i.2

private def totalSecond {p h m s : ℕ} : TotalIndex p h m s → ℕ
  | .inl i => secondPower i.2
  | .inr i => secondPower i.2

private abbrev TotalComponent (p h m s : ℕ) (i : TotalIndex p h m s) :=
  Matrix (Fin (totalDimension i)) (Fin (totalDimension i))
    (CyclotomicField (p ^ totalLevel i) ℚ)

private abbrev TotalAlgebra (p h m s : ℕ) := (i : TotalIndex p h m s) → TotalComponent p h m s i

private lemma total_dimension_pos {p h m s : ℕ} (hp : p.Prime) (i : TotalIndex p h m s) :
    0 < totalDimension i := by
  rcases i with i | i
  · exact Nat.zero_lt_one
  · exact pow_pos hp.pos _

private lemma total_separates {p h m s : ℕ} (hp : p.Prime) {G : Type*} [Group G] (a b : G)
    (f : (i : TotalIndex p h m s) → BlockData p (totalLevel i) (totalDimension i)
      (totalExponent i) (totalFirst i) (totalSecond i) G a b)
    (i j : TotalIndex p h m s) (hij : i ≠ j) :
    ∃ x, (f j).hom x = 0 ∧ (f i).hom x ≠ 0 := by
  classical
  let : Nonempty (Fin (totalDimension i)) := ⟨⟨0, total_dimension_pos hp i⟩⟩
  by_cases he : totalExponent i = totalExponent j
  · rcases i with ⟨v, i⟩ | ⟨t, i⟩ <;> rcases j with ⟨v', j⟩ | ⟨t', j⟩
    · have hv : v = v' := Subtype.ext he
      subst v'
      exact shell_separates (H := v.val) (M := m) (v := v.val) (d := 1) a b hp Nat.zero_lt_one
        (fun x ↦ f (.inl ⟨v, x⟩)) i j (fun hx ↦ hij (by subst j; rfl))
    · have hv := v.prop; have ht := t'.prop
      simp only [totalExponent] at he
      omega
    · have hv := v'.prop; have ht := t.prop
      simp only [totalExponent] at he
      omega
    · have ht : t = t' := Subtype.ext (Nat.add_left_cancel he)
      subst t'
      exact shell_separates (H := h) (M := m - t.val) (v := h + t.val) (d := p ^ t.val)
        a b hp (pow_pos hp.pos _)
        (fun x ↦ f (.inr ⟨t, x⟩)) i j (fun hx ↦ hij (by subst j; rfl))
  · exact separate_cyclotomic (.single a 1) (f i).hom (f j).hom _ _
      (fun hx ↦ he ((Nat.pow_right_injective hp.two_le) hx))
      (f i).a_cyclotomic (f j).a_cyclotomic

private lemma total_finrank (p h m s : ℕ) (hp : p.Prime) (hh : 1 ≤ h) (hsm : s ≤ m) :
    Module.finrank ℚ (TotalAlgebra p h m s) = p ^ (h + s + m) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [Module.finrank_pi_fintype, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  have hlin (v : Range 0 h) :
      (∑ i : Index p v.val m, Module.finrank ℚ (TotalComponent p h m s (.inl ⟨v, i⟩))) =
      (p ^ v.val).totient * p ^ m := by
    rw [← Module.finrank_pi_fintype]
    exact (finrank_shell p v.val m 1 hp).trans (by simp)
  have hnon (t : Range 1 s) :
      (∑ i : Index p h (m - t.val), Module.finrank ℚ (TotalComponent p h m s (.inr ⟨t, i⟩))) =
      p ^ t.val * p ^ t.val * (p ^ h).totient * p ^ (m - t.val) := by
    rw [← Module.finrank_pi_fintype]
    exact finrank_shell p h (m - t.val) (p ^ t.val) hp
  simp_rw [hlin, hnon]
  rw [← Finset.sum_mul, sum_rangeIndex (fun v ↦ (p ^ v).totient) 0 h]
  simp only [Nat.sub_zero, zero_add]
  rw [sum_totient_prime_pow p hp h, ← pow_add]
  exact nonlinear_dimensions p h m s hp hh hsm

private lemma total_decomposition {p n m h s r : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hh : 1 ≤ h) (hn : n = h + s) (hsm : s ≤ m)
    (hrp : Nat.Coprime r p)
    (hr : ∀ v ≤ n, orderOf (r : ZMod (p ^ v)) = p ^ (v - h))
    (φ : Multiplicative (ZMod (p ^ m)) →*
      MulAut (Multiplicative (ZMod (p ^ n))))
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r : ZMod (p ^ n))) :
    Nonempty (MonoidAlgebra ℚ
      (Multiplicative (ZMod (p ^ n)) ⋊[φ] Multiplicative (ZMod (p ^ m))) ≃ₐ[ℚ]
      TotalAlgebra p h m s) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let G := Multiplicative (ZMod (p ^ n)) ⋊[φ] Multiplicative (ZMod (p ^ m))
  let a : G := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  let b : G := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have hf (i : TotalIndex p h m s) : Nonempty (BlockData p (totalLevel i) (totalDimension i)
      (totalExponent i) (totalFirst i) (totalSecond i) G a b) := by
    rcases i with ⟨v, i⟩ | ⟨t, i⟩
    · exact make_linear hp (by omega) v.prop.2 hrp hr φ hφ i
    · exact make_nonlinear hp hodd hh (by have := t.prop; omega)
        (le_trans t.prop.2 hsm) hrp hr φ hφ i
  let f (i : TotalIndex p h m s) := (hf i).some
  let ρ : MonoidAlgebra ℚ G →ₐ[ℚ] TotalAlgebra p h m s := AlgHom.pi (fun i ↦ (f i).hom)
  have : ∀ i : TotalIndex p h m s, Nonempty (Fin (totalDimension i)) :=
    fun i ↦ ⟨⟨0, total_dimension_pos hp i⟩⟩
  have hsurj : Function.Surjective ρ := pi_surjective_of_simple
    (fun i ↦ (f i).hom.toRingHom) (fun i ↦ (f i).surjective)
    (total_separates hp a b f)
  let : Fintype G := Fintype.ofEquiv
    (Multiplicative (ZMod (p ^ n)) × Multiplicative (ZMod (p ^ m)))
    SemidirectProduct.equivProd.symm
  apply algEquiv_of_surjective_of_finrank_eq ρ hsurj
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℚ), total_finrank p h m s hp hh hsm]
  rw [Fintype.card_eq_nat_card, SemidirectProduct.card]
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, Nat.card_zmod, ← pow_add, hn]

end MetacyclicDecomposition

namespace MetacyclicReindex

open MetacyclicProof MetacyclicArithmetic MetacyclicCyclotomic MetacyclicConstruction
  MetacyclicSeparation MetacyclicAssembly MetacyclicCounting MetacyclicDecomposition

private def piSigma {F : Type*} [CommSemiring F] {ι : Type*} {J : ι → Type*}
    (A : (i : ι) → J i → Type*) [∀ i j, Semiring (A i j)] [∀ i j, Algebra F (A i j)] :
    ((ij : Sigma J) → A ij.1 ij.2) ≃ₐ[F] ((i : ι) → (j : J i) → A i j) :=
  .ofLinearEquiv (LinearEquiv.piCurry F A) rfl fun _ _ ↦ rfl

/-- As an `F`-algebra, the product of a family of `F`-algebras over a disjoint union `ι ⊕ Σ k, J k`
is the product of its part over `ι` and, for each `k`, its part over `J k`. -/
private def piSumSigma {F : Type*} [CommSemiring F] {ι κ : Type*} {J : κ → Type*}
    (A : ι ⊕ Sigma J → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra F (A i)] :
    ((i : ι ⊕ Sigma J) → A i) ≃ₐ[F]
      ((i : ι) → A (.inl i)) × ((k : κ) → (j : J k) → A (.inr ⟨k, j⟩)) :=
  (AlgEquiv.ofLinearEquiv (LinearEquiv.sumPiEquivProdPi F ι (Sigma J) A) rfl fun _ _ ↦ rfl).trans
    (AlgEquiv.prodCongr AlgEquiv.refl (piSigma fun k j ↦ A (.inr ⟨k, j⟩)))

private def piReindex {F : Type*} [CommSemiring F] {ι κ : Type*}
    {A : ι → Type*} {B : κ → Type*}
    [∀ i, Semiring (A i)] [∀ j, Semiring (B j)]
    [∀ i, Algebra F (A i)] [∀ j, Algebra F (B j)]
    (e : ι ≃ κ) (f : ∀ i, A i ≃ₐ[F] B (e i)) :
    ((i : ι) → A i) ≃ₐ[F] ((j : κ) → B j) :=
  (AlgEquiv.piCongrRight f).trans (AlgEquiv.piCongrLeft F B e)

private def piRangeSplit {F : Type*} [CommSemiring F] (A : ℕ → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra F (A i)]
    (l k u : ℕ) (hlk : l ≤ k + 1) (hku : k ≤ u) :
    ((i : Range l u) → A i.val) ≃ₐ[F]
      ((i : Range l k) → A i.val) × ((i : Range (k + 1) u) → A i.val) where
  toFun f := (fun i ↦ f ⟨i.val, i.prop.1, le_trans i.prop.2 hku⟩,
    fun i ↦ f ⟨i.val, le_trans hlk i.prop.1, i.prop.2⟩)
  invFun f i := if hi : i.val ≤ k then f.1 ⟨i.val, i.prop.1, hi⟩
    else f.2 ⟨i.val, by omega, i.prop.2⟩
  left_inv f := by funext i; dsimp; split <;> rfl
  right_inv f := by
    apply Prod.ext
    · funext i; simp only [i.prop.2, dite_true]
    · funext i; simp only [show ¬i.val ≤ k by have := i.prop; omega, dite_false]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

section

private abbrev Fib {ι κ : Type*} (f : ι → κ) (k : κ) := {i // f i = k}

local instance finiteFib {ι κ : Type*} [Fintype ι] (f : ι → κ) (k : κ) :
    Fintype (Fib f k) := by classical exact Fintype.ofFinite _

private lemma fiberCard_sum {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → τ) (g : κ → τ) (t : τ) :
    Fintype.card (Fib (Sum.elim f g) t) = Fintype.card (Fib f t) + Fintype.card (Fib g t) := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeSum (p := fun x ↦ Sum.elim f g x = t))]
  exact Fintype.card_sum

private lemma fiberCard_sigma {ι : Type*} [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)]
    {τ : Type*} (f : (i : ι) → J i → τ) (t : τ) :
    Fintype.card (Fib (fun ij : Sigma J ↦ f ij.1 ij.2) t) =
      ∑ i, Fintype.card (Fib (f i) t) := by
  classical
  let e : Fib (fun ij : Sigma J ↦ f ij.1 ij.2) t ≃ Σ i, Fib (f i) t :=
    { toFun := fun x ↦ ⟨x.val.1, x.val.2, x.prop⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.val⟩, x.2.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]

private lemma fiberCard_const {ι τ : Type*} [Fintype ι] [DecidableEq τ] (a t : τ) :
    Fintype.card (Fib (fun _ : ι ↦ a) t) = if a = t then Fintype.card ι else 0 := by
  classical
  by_cases h : a = t
  · simp [Fib, h]
  · have : IsEmpty (Fib (fun _ : ι ↦ a) t) := ⟨fun i ↦ h i.prop⟩
    simp [h]

private lemma range_fiber_sum {A : Type*} [AddCommMonoid A] (l u k : ℕ) (f : ℕ → A) :
    (∑ i : Range l u, if i.val = k then f i.val else 0) =
      if l ≤ k ∧ k ≤ u then f k else 0 :=
  (Finset.sum_subtype (Finset.Icc l u) (by simp) fun i ↦ if i = k then f i else 0).symm.trans
    (by simp)

private lemma fiberCard_level (p H M L : ℕ) [NeZero p] :
    Fintype.card (Fib (level (p := p) (H := H) (M := M)) L) =
      (if H = L then p ^ min H M else 0) +
      (if H + 1 ≤ L ∧ L ≤ M then (p ^ H).totient else 0) := by
  classical
  have he : level (p := p) (H := H) (M := M) =
      Sum.elim (fun _ : Fin (p ^ min H M) ↦ H)
        (fun i : Σ L : Range (H + 1) M, (ZMod (p ^ H))ˣ ↦ i.1.val) := by
    funext i; cases i <;> rfl
  rw [he]
  rw [fiberCard_sum, fiberCard_const,
    fiberCard_sigma (fun (i : Range (H + 1) M) (_ : (ZMod (p ^ H))ˣ) ↦ i.val) L]
  simp_rw [fiberCard_const]
  rw [Fintype.card_fin, ZMod.card_units_eq_totient,
    range_fiber_sum (H + 1) M L (fun _ ↦ (p ^ H).totient)]

private abbrev LinearIndex (p h m : ℕ) := Σ v : Range 0 h, Index p v.val m

private def linearLevel {p h m : ℕ} (i : LinearIndex p h m) : ℕ := level i.2

private lemma linear_level_bound {p h m : ℕ} (i : LinearIndex p h m) :
    linearLevel i ≤ max h m := by
  rcases i with ⟨v, j | ⟨L, a⟩⟩
  · exact le_trans v.prop.2 (le_max_left h m)
  · exact le_trans L.prop.2 (le_max_right h m)

private lemma sum_totient_below (p h L : ℕ) (hp : p.Prime) :
    (∑ v : Range 0 h, if v.val + 1 ≤ L then (p ^ v.val).totient else 0) =
      if L = 0 then 0 else p ^ min h (L - 1) := by
  by_cases hL : L = 0
  · subst L
    simp
  · rw [ite_eq_right hL, ← sum_totient_prime_pow p hp, sum_rangeIndex
      (fun v ↦ if v + 1 ≤ L then (p ^ v).totient else 0), ← Finset.sum_filter]
    simp only [zero_add]
    refine Finset.sum_congr (Finset.ext fun v ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_range]
    omega

private def linearMultiplicity (p h m L : ℕ) : ℕ :=
  (if L ≤ h then p ^ min L m else 0) +
    (if L ≤ m then if L = 0 then 0 else p ^ min h (L - 1) else 0)

private lemma fiberCard_linearLevel (p h m L : ℕ) [NeZero p] (hp : p.Prime) :
    Fintype.card (Fib (linearLevel (p := p) (h := h) (m := m)) L) =
      linearMultiplicity p h m L := by
  classical
  unfold linearLevel
  rw [fiberCard_sigma (fun (v : Range 0 h) (i : Index p v.val m) ↦ level i) L]
  simp_rw [fiberCard_level p _ m L]
  rw [Finset.sum_add_distrib, range_fiber_sum 0 h L (fun v ↦ p ^ min v m)]
  simp only [Nat.zero_le, true_and]
  by_cases hLm : L ≤ m
  · simp only [hLm, and_true]
    rw [sum_totient_below p h L hp]
    simp [linearMultiplicity, hLm]
  · simp [linearMultiplicity, hLm]

private lemma linearMultiplicity_zero (p h m : ℕ) : linearMultiplicity p h m 0 = 1 := by
  simp [linearMultiplicity]

private lemma linearMultiplicity_low {p h m L : ℕ} (hL : 1 ≤ L) (hb : L ≤ min h m) :
    linearMultiplicity p h m L = p ^ L + p ^ (L - 1) := by
  have hLh := (le_min_iff.mp hb).1
  have hLm := (le_min_iff.mp hb).2
  simp [linearMultiplicity, hLh, hLm, show L ≠ 0 by omega,
    min_eq_right (show L - 1 ≤ h by omega)]

private lemma linearMultiplicity_high {p h m L : ℕ} (hlo : min h m < L) (hhi : L ≤ max h m) :
    linearMultiplicity p h m L = p ^ min h m := by
  rcases le_total h m with hhm | hmh
  · have hLh : ¬L ≤ h := by simpa [min_eq_left hhm] using not_le.mpr hlo
    have hLm : L ≤ m := by simpa [max_eq_right hhm] using hhi
    simp [linearMultiplicity, hLh, hLm, show L ≠ 0 by omega,
      min_eq_left (show h ≤ L - 1 by omega), min_eq_left hhm]
  · have hLm : ¬L ≤ m := by simpa [min_eq_right hmh] using not_le.mpr hlo
    have hLh : L ≤ h := by simpa [max_eq_left hmh] using hhi
    simp [linearMultiplicity, hLh, hLm, min_eq_right (by omega : m ≤ L), min_eq_right hmh]

private def fiberReindex {ι κ : Type*} [Fintype ι]
    (f : ι → κ) (c : κ → ℕ) (hc : ∀ k, Fintype.card (Fib f k) = c k) :
    ι ≃ Σ k, Fin (c k) :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight (fun k ↦ Fintype.equivFinOfCardEq (hc k)))

private def piFibers {F : Type*} [CommSemiring F] {ι κ : Type*} [Fintype ι]
    (f : ι → κ) (c : κ → ℕ) (hc : ∀ k, Fintype.card (Fib f k) = c k)
    (A : κ → Type*) [∀ k, Semiring (A k)] [∀ k, Algebra F (A k)] :
    ((i : ι) → A (f i)) ≃ₐ[F] ((k : κ) → Fin (c k) → A k) :=
  (piReindex (fiberReindex f c hc) (fun _ ↦ AlgEquiv.refl)).trans
    (piSigma (fun k (_ : Fin (c k)) ↦ A k))

private def rationalCyclotomic : CyclotomicField 1 ℚ ≃ₐ[ℚ] ℚ := by
  letI : IsCyclotomicExtension {1} ℚ ℚ :=
    IsCyclotomicExtension.singleton_one_of_algebraMap_bijective (fun x ↦ ⟨x, rfl⟩)
  exact IsCyclotomicExtension.algEquiv {1} ℚ (CyclotomicField 1 ℚ) ℚ

private abbrev LinearAlgebra (p h m : ℕ) :=
  (i : LinearIndex p h m) → Matrix (Fin 1) (Fin 1) (CyclotomicField (p ^ linearLevel i) ℚ)

private abbrev LinearFormula (p l u : ℕ) :=
  ℚ × ((i : Set.Icc 1 l) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
    ((i : Set.Icc (l + 1) u) → Fin (p ^ l) → CyclotomicField (p ^ i.1) ℚ)

/-- For `p` prime, `l = min h m` and `u = max h m`, the product `LinearAlgebra p h m` of the
one-dimensional blocks is isomorphic over `ℚ` to the explicit product `LinearFormula p l u`. -/
private lemma linear_formula (p h m l u : ℕ) (hp : p.Prime) (hl : min h m = l) (hu : max h m = u) :
    Nonempty (LinearAlgebra p h m ≃ₐ[ℚ] LinearFormula p l u) := by
  classical
  subst hl hu
  let : NeZero p := ⟨hp.ne_zero⟩
  let f : LinearIndex p h m → Range 0 (max h m) :=
    fun i ↦ ⟨linearLevel i, Nat.zero_le _, linear_level_bound i⟩
  have hf (L : Range 0 (max h m)) :
      Fintype.card (Fib f L) = linearMultiplicity p h m L.val := by
    let e : Fib f L ≃ Fib (linearLevel (p := p) (h := h) (m := m)) L.val :=
      { toFun := fun i ↦ ⟨i.val, congrArg Subtype.val i.prop⟩
        invFun := fun i ↦ ⟨i.val, Subtype.ext i.prop⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, fiberCard_linearLevel p h m L.val hp]
  let e0 : LinearAlgebra p h m ≃ₐ[ℚ]
      ((L : Range 0 (max h m)) → Fin (linearMultiplicity p h m L.val) →
        CyclotomicField (p ^ L.val) ℚ) :=
    (AlgEquiv.piCongrRight (fun _ ↦ by
      convert! Matrix.uniqueAlgEquiv (m := Fin 1) (R := ℚ))).trans
      (piFibers f (fun L ↦ linearMultiplicity p h m L.val) hf
        (fun L ↦ CyclotomicField (p ^ L.val) ℚ))
  let A (L : ℕ) := Fin (linearMultiplicity p h m L) → CyclotomicField (p ^ L) ℚ
  let e1 := piRangeSplit (F := ℚ) A 0 0 (max h m) (by omega) (Nat.zero_le _)
  let e2 := piRangeSplit (F := ℚ) A 1 (min h m) (max h m) (by omega) (min_le_max)
  have eunit : Nonempty (((L : Range 0 0) → A L.val) ≃ₐ[ℚ] ℚ) := by
    have e : ((L : Range 0 0) → A L.val) ≃ₐ[ℚ] (Range 0 0 → A 0) :=
      AlgEquiv.piCongrRight (fun L ↦ AlgEquiv.cast (A := A) (by have := L.prop; omega))
    refine ⟨e.trans ((AlgEquiv.funUnique ℚ (Set.Icc (0 : ℕ) 0) (A 0)).trans ?_)⟩
    change (Fin (linearMultiplicity p h m 0) → CyclotomicField (p ^ 0) ℚ) ≃ₐ[ℚ] ℚ
    rw [linearMultiplicity_zero, pow_zero]
    exact (AlgEquiv.funUnique ℚ (Fin 1) _).trans rationalCyclotomic
  have elo : Nonempty (((L : Range 1 (min h m)) → A L.val) ≃ₐ[ℚ]
      ((i : Set.Icc 1 (min h m)) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ)) := by
    refine ⟨AlgEquiv.piCongrRight fun L ↦ ?_⟩
    exact AlgEquiv.piCongrLeft' ℚ _ (finCongr (linearMultiplicity_low L.prop.1 L.prop.2))
  have ehi : Nonempty (((L : Range (min h m + 1) (max h m)) → A L.val) ≃ₐ[ℚ]
      ((i : Set.Icc (min h m + 1) (max h m)) → Fin (p ^ min h m) → CyclotomicField (p ^ i.1) ℚ)) := by
    refine ⟨AlgEquiv.piCongrRight fun L ↦ ?_⟩
    exact AlgEquiv.piCongrLeft' ℚ _
      (finCongr (linearMultiplicity_high (by have := L.prop; omega) L.prop.2))
  exact ⟨e0.trans (e1.trans
    (AlgEquiv.prodCongr eunit.some (e2.trans (AlgEquiv.prodCongr elo.some ehi.some))))⟩

end

private def shell_split (p H M d : ℕ) : ShellAlgebra p H M d ≃ₐ[ℚ]
    (Fin (p ^ min H M) → Matrix (Fin d) (Fin d) (CyclotomicField (p ^ H) ℚ)) ×
    ((L : Range (H + 1) M) → (ZMod (p ^ H))ˣ →
      Matrix (Fin d) (Fin d) (CyclotomicField (p ^ L.val) ℚ)) :=
  piSumSigma (Component p H M d)

private lemma shell_short (p H M d : ℕ) (hMH : M ≤ H) :
    Nonempty (ShellAlgebra p H M d ≃ₐ[ℚ]
      (Fin (p ^ M) → Matrix (Fin d) (Fin d) (CyclotomicField (p ^ H) ℚ))) := by
  classical
  have : IsEmpty (Range (H + 1) M) := ⟨fun L ↦ by have := L.prop; omega⟩
  refine ⟨(shell_split p H M d).trans (AlgEquiv.prodUnique.trans ?_)⟩
  exact AlgEquiv.piCongrLeft' ℚ _ (finCongr (congrArg (p ^ ·) (min_eq_right hMH)))

private lemma shell_long (p H M d : ℕ) (hp : p.Prime) (hH : 1 ≤ H) (hHM : H ≤ M) :
    Nonempty (ShellAlgebra p H M d ≃ₐ[ℚ]
      (Fin (p ^ H) → Matrix (Fin d) (Fin d) (CyclotomicField (p ^ H) ℚ)) ×
      ((L : Range (H + 1) M) → Fin (p ^ H - p ^ (H - 1)) →
        Matrix (Fin d) (Fin d) (CyclotomicField (p ^ L.val) ℚ))) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Fintype.card (ZMod (p ^ H))ˣ = p ^ H - p ^ (H - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hH]
    have he : p ^ H = p ^ (H - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hH]
    rw [he, Nat.mul_sub_left_distrib, mul_one]
  refine ⟨(shell_split p H M d).trans (AlgEquiv.prodCongr ?_ ?_)⟩
  · exact AlgEquiv.piCongrLeft' ℚ _ (finCongr (congrArg (p ^ ·) (min_eq_left hHM)))
  · exact AlgEquiv.piCongrRight fun _ ↦
      AlgEquiv.piCongrLeft' ℚ _ (Fintype.equivFinOfCardEq hcard)

private def piProd {F : Type*} [CommSemiring F] {ι : Type*} (A B : ι → Type u)
    [∀ i, Semiring (A i)] [∀ i, Semiring (B i)]
    [∀ i, Algebra F (A i)] [∀ i, Algebra F (B i)] :
    ((i : ι) → A i × B i) ≃ₐ[F] ((i : ι) → A i) × ((i : ι) → B i) where
  __ := Equiv.arrowProdEquivProdArrow ι A B
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private def prodAssoc {F A B C : Type*} [CommSemiring F] [Semiring A] [Semiring B] [Semiring C]
    [Algebra F A] [Algebra F B] [Algebra F C] : ((A × B) × C) ≃ₐ[F] A × (B × C) :=
  .ofLinearEquiv (LinearEquiv.prodAssoc F A B C) rfl fun _ _ ↦ rfl

private def total_split (p h m s : ℕ) : TotalAlgebra p h m s ≃ₐ[ℚ]
    LinearAlgebra p h m × ((t : Range 1 s) → ShellAlgebra p h (m - t.val) (p ^ t.val)) :=
  piSumSigma (TotalComponent p h m s)

private lemma nonlinear_short (p h m l u : ℕ) (hb : ∀ t : Range l u, m - t.val ≤ h) :
    Nonempty (((t : Range l u) → ShellAlgebra p h (m - t.val) (p ^ t.val)) ≃ₐ[ℚ]
      ((t : Set.Icc l u) → Fin (p ^ (m - t.1)) →
        Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ h) ℚ))) := by
  exact ⟨AlgEquiv.piCongrRight fun t ↦ (shell_short p h (m - t.val) (p ^ t.val) (hb t)).some⟩

private lemma nonlinear_long (p h m l u : ℕ) (hp : p.Prime) (hh : 1 ≤ h)
    (hb : ∀ t : Range l u, h ≤ m - t.val) :
    Nonempty (((t : Range l u) → ShellAlgebra p h (m - t.val) (p ^ t.val)) ≃ₐ[ℚ]
      ((t : Set.Icc l u) → Fin (p ^ h) →
        Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ h) ℚ)) ×
      ((t : Set.Icc l u) → (i : Set.Icc (h + 1) (m - t.1)) →
        Fin (p ^ h - p ^ (h - 1)) →
          Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ i.1) ℚ))) := by
  refine ⟨(AlgEquiv.piCongrRight (fun t ↦
    (shell_long p h (m - t.val) (p ^ t.val) hp hh (hb t)).some)).trans ?_⟩
  exact piProd _ _

private def appendTriple {F A B C D : Type*} [CommSemiring F] [Semiring A] [Semiring B]
    [Semiring C] [Semiring D] [Algebra F A] [Algebra F B] [Algebra F C] [Algebra F D] :
    ((A × B × C) × D) ≃ₐ[F] A × B × C × D :=
  prodAssoc.trans (AlgEquiv.prodCongr AlgEquiv.refl prodAssoc)

private lemma formulaA_equiv (p n m s : ℕ) (hp : p.Prime) (hcase : m ≤ n - s) :
    Nonempty (TotalAlgebra p (n - s) m s ≃ₐ[ℚ] DecompositionA p n m s) := by
  classical
  have hl := linear_formula p (n - s) m m (n - s) hp (min_eq_right hcase) (max_eq_left hcase)
  have hn := nonlinear_short p (n - s) m 1 s
    (fun t ↦ le_trans (Nat.sub_le m t.val) hcase)
  exact ⟨(total_split p (n - s) m s).trans
    ((AlgEquiv.prodCongr hl.some hn.some).trans appendTriple)⟩

private lemma formulaB_equiv (p n m s k : ℕ) (hp : p.Prime) (hh : 1 ≤ n - s)
    (hk : 1 ≤ k) (hm : m = n - s + k) (hks : k ≤ s) :
    Nonempty (TotalAlgebra p (n - s) m s ≃ₐ[ℚ] DecompositionB p n m s k) := by
  classical
  have hcase : n - s ≤ m := by omega
  have hl := linear_formula p (n - s) m (n - s) m hp (min_eq_left hcase) (max_eq_right hcase)
  have hlow := nonlinear_long p (n - s) m 1 (k - 1) hp hh (by
    intro t
    have := t.prop
    omega)
  have hhigh := nonlinear_short p (n - s) m k s (by
    intro t
    have := t.prop
    omega)
  have hs : Nonempty (((t : Range 1 s) → ShellAlgebra p (n - s) (m - t.val) (p ^ t.val)) ≃ₐ[ℚ]
      (((t : Range 1 (k - 1)) → ShellAlgebra p (n - s) (m - t.val) (p ^ t.val)) ×
        ((t : Range k s) → ShellAlgebra p (n - s) (m - t.val) (p ^ t.val)))) := by
    have e := piRangeSplit (F := ℚ) (fun t ↦ ShellAlgebra p (n - s) (m - t) (p ^ t))
      1 (k - 1) s (by omega) (by omega)
    refine ⟨e.trans (AlgEquiv.prodCongr AlgEquiv.refl ?_)⟩
    exact AlgEquiv.cast (A := fun l : ℕ ↦
      ((t : Range l s) → ShellAlgebra p (n - s) (m - t.val) (p ^ t.val)))
      (Nat.sub_add_cancel hk)
  have hn := hs.some.trans ((AlgEquiv.prodCongr hlow.some hhigh.some).trans prodAssoc)
  exact ⟨(total_split p (n - s) m s).trans
    ((AlgEquiv.prodCongr hl.some hn).trans appendTriple)⟩

private lemma formulaC_equiv (p n m s k : ℕ) (hp : p.Prime) (hh : 1 ≤ n - s)
    (hm : m = n - s + k) (hks : s < k) :
    Nonempty (TotalAlgebra p (n - s) m s ≃ₐ[ℚ] DecompositionC p n m s) := by
  classical
  have hcase : n - s ≤ m := by omega
  have hl := linear_formula p (n - s) m (n - s) m hp (min_eq_left hcase) (max_eq_right hcase)
  have hn := nonlinear_long p (n - s) m 1 s hp hh (by
    intro t
    have := t.prop
    omega)
  exact ⟨(total_split p (n - s) m s).trans
    ((AlgEquiv.prodCongr hl.some hn.some).trans appendTriple)⟩

end MetacyclicReindex

end

end

/-- The explicit Wedderburn decomposition of the rational group algebra of a split metacyclic
group `G` presented as `ZMod (p ^ n) ⋊ ZMod (p ^ m)` via `eG`, with the cyclic groups
written multiplicatively. Here `p` is an odd prime, `2 ≤ n`, `s ≤ n - 1` and `s ≤ m`.
The action of the second cyclic generator sends the first generator to `r` modulo `p ^ n`,
and this residue has multiplicative order `p ^ s`.

The three products apply when `m ≤ n - s`, when `m = (n - s) + k` with `1 ≤ k ≤ s`,
and when `m = (n - s) + k` with `1 ≤ k` and `s < k`, respectively. A function type
indexed by `Fin c` denotes `c` copies of the indicated algebra. The hypotheses allow
`s = 0`, so they include the trivial action. -/
public theorem exists_algEquiv_splitMetacyclic
    (p n m s : ℕ) (r : ℤ) (hp : p.Prime) (hpodd : Odd p)
    (hn : 2 ≤ n) (hsn : s ≤ n - 1) (hsm : s ≤ m)
    (horder : orderOf (r : ZMod (p ^ n)) = p ^ s)
    (φ : Multiplicative (ZMod (p ^ m)) →*
      MulAut (Multiplicative (ZMod (p ^ n))))
    (hφ : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r : ZMod (p ^ n)))
    (G : Type*) [Group G]
    (eG : G ≃* SemidirectProduct (Multiplicative (ZMod (p ^ n)))
      (Multiplicative (ZMod (p ^ m))) φ) :
    (m ≤ n - s →
      Nonempty (MonoidAlgebra ℚ G ≃ₐ[ℚ]
        (ℚ ×
          ((i : Set.Icc 1 m) → Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
          ((i : Set.Icc (m + 1) (n - s)) → Fin (p ^ m) → CyclotomicField (p ^ i.1) ℚ) ×
          ((t : Set.Icc 1 s) → Fin (p ^ (m - t.1)) →
            Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ))))) ∧
    (∀ k : ℕ, 1 ≤ k → m = (n - s) + k →
      (k ≤ s →
        Nonempty (MonoidAlgebra ℚ G ≃ₐ[ℚ]
          (ℚ ×
            ((i : Set.Icc 1 (n - s)) →
              Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
            ((i : Set.Icc (n - s + 1) m) →
              Fin (p ^ (n - s)) → CyclotomicField (p ^ i.1) ℚ) ×
            ((t : Set.Icc 1 (k - 1)) → Fin (p ^ (n - s)) →
              Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ)) ×
            ((t : Set.Icc 1 (k - 1)) → (i : Set.Icc (n - s + 1) (m - t.1)) →
              Fin (p ^ (n - s) - p ^ (n - s - 1)) →
                Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ i.1) ℚ)) ×
            ((t : Set.Icc k s) → Fin (p ^ (m - t.1)) →
              Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ))))) ∧
      (s < k →
        Nonempty (MonoidAlgebra ℚ G ≃ₐ[ℚ]
          (ℚ ×
            ((i : Set.Icc 1 (n - s)) →
              Fin (p ^ i.1 + p ^ (i.1 - 1)) → CyclotomicField (p ^ i.1) ℚ) ×
            ((i : Set.Icc (n - s + 1) m) →
              Fin (p ^ (n - s)) → CyclotomicField (p ^ i.1) ℚ) ×
            ((t : Set.Icc 1 s) → Fin (p ^ (n - s)) →
              Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ (n - s)) ℚ)) ×
            ((t : Set.Icc 1 s) → (i : Set.Icc (n - s + 1) (m - t.1)) →
              Fin (p ^ (n - s) - p ^ (n - s - 1)) →
                Matrix (Fin (p ^ t.1)) (Fin (p ^ t.1)) (CyclotomicField (p ^ i.1) ℚ)))))) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  have hsn' : s < n := by omega
  have hh : 1 ≤ n - s := by omega
  let r₀ := (r : ZMod (p ^ n)).val
  have hr : ∀ v ≤ n, orderOf (r₀ : ZMod (p ^ v)) = p ^ (v - (n - s)) :=
    MetacyclicArithmetic.residueOrder p n s r hp hpodd hsn' horder
  have hrp : Nat.Coprime r₀ p :=
    MetacyclicArithmetic.natural_coprime_of_order r₀ hp (by omega) hh hr
  have hφ' : φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (r₀ : ZMod (p ^ n)) := by
    simpa only [r₀, ZMod.natCast_zmod_val] using hφ
  obtain ⟨e⟩ := MetacyclicDecomposition.total_decomposition hp hpodd hh
    (Nat.sub_add_cancel (Nat.le_of_lt hsn')).symm hsm hrp hr φ hφ'
  let E : MonoidAlgebra ℚ G ≃ₐ[ℚ] MetacyclicDecomposition.TotalAlgebra p (n - s) m s :=
    (MonoidAlgebra.domCongr ℚ ℚ eG).trans e
  constructor
  · intro hcase
    exact ⟨E.trans (MetacyclicReindex.formulaA_equiv p n m s hp hcase).some⟩
  · intro k hk hmk
    constructor
    · intro hks
      exact ⟨E.trans (MetacyclicReindex.formulaB_equiv p n m s k hp hh hk hmk hks).some⟩
    · intro hsk
      exact ⟨E.trans (MetacyclicReindex.formulaC_equiv p n m s k hp hh hmk hsk).some⟩

end MonoidAlgebra

end
