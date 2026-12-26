/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Quotient.Bilinear
import MathlibExt.LinearAlgebra.BilinearForm.SymplecticBasis
import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm

/-!
# When a nilpotent operator is skew-adjoint for a symplectic form

An odd-length nilpotent Jordan chain needs a partner of the same length; an even-length
chain already carries a signed antidiagonal alternating form. The obstruction is intrinsic:
every even power of a skew-adjoint operator for a symplectic form has even rank.
-/

namespace LinearMap.BilinForm

open Module
open LinearMap (BilinForm)

/-- Every even power of a skew-adjoint endomorphism of a finite-dimensional space with a
nondegenerate alternating form has even rank, in arbitrary characteristic. -/
private theorem IsAlt.even_finrank_range_pow_two_mul {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {B : BilinForm K V} {T : Module.End K V}
    (hB : B.IsAlt) (hN : B.Nondegenerate) (hT : B.IsSkewAdjoint T) (k : ℕ) :
    Even (finrank K (LinearMap.range (T ^ (2 * k)))) := by
  -- Moving a power across the pairing preserves vanishing, regardless of the sign.
  have movePow (n : ℕ) (x y : V) : B ((T ^ n) x) y = 0 ↔ B x ((T ^ n) y) = 0 := by
    induction n generalizing x y with
    | zero => simp
    | succ n ih =>
      calc
        B ((T ^ (n + 1)) x) y = 0 ↔ B ((T ^ n) x) (T y) = 0 := by
          rw [pow_succ', mul_apply_eq_comp, hT]
          simp
        _ ↔ B x ((T ^ n) (T y)) = 0 := ih x (T y)
        _ ↔ B x ((T ^ (n + 1)) y) = 0 := by rw [pow_succ, mul_apply_eq_comp]
  -- This form agrees up to sign with the pullback of B by T^k.
  let F := T ^ (2 * k)
  let C : BilinForm K V := LinearMap.comp B F
  have hC : C.IsAlt := by
    intro x
    change B ((T ^ (2 * k)) x) x = 0
    rw [two_mul, pow_add, mul_apply_eq_comp]
    exact (movePow k ((T ^ k) x) x).mpr (hB.self_eq_zero _)
  have hker : LinearMap.ker C = LinearMap.ker F :=
    LinearMap.ker_comp_of_ker_eq_bot F hN.ker_eq_bot
  let D : BilinForm K (V ⧸ LinearMap.ker F) :=
    LinearMap.IsRefl.liftQ₂ C _ hC.isRefl hker.ge
  have hD : D.IsAlt := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ v => exact hC.self_eq_zero v
  have hDnd : D.Nondegenerate := by
    apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hD.isRefl).mpr
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ v =>
      intro hv
      rw [Submodule.Quotient.mk_eq_zero]
      apply hN.1
      exact fun w => hv (Submodule.Quotient.mk w)
  exact F.quotKerEquivRange.finrank_eq ▸ hD.even_finrank hDnd

end LinearMap.BilinForm

open Module

namespace JordanChain

variable {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {n : ℕ} {d : Fin n → ℕ} (T : Module.End K V)
    (b : Basis (Σ i : Fin n, Fin (d i + 1)) K V)
    (hzero : ∀ i, T (b ⟨i, 0⟩) = 0)
    (hsucc : ∀ i (j : Fin (d i)), T (b ⟨i, j.succ⟩) = b ⟨i, j.castSucc⟩)

include hsucc in
private theorem pow_shift (i : Fin n) (j k : ℕ) (h : j + k < d i + 1) :
    (T ^ k) (b ⟨i, ⟨j + k, h⟩⟩) = b ⟨i, ⟨j, by omega⟩⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp]
    exact (congrArg (T ^ k) (hsucc i ⟨j + k, by omega⟩)).trans (ih (by omega))

include hzero hsucc in
private theorem pow_kills (i : Fin n) (j : Fin (d i + 1)) (k : ℕ) (h : j.val < k) :
    (T ^ k) (b ⟨i, j⟩) = 0 := by
  obtain ⟨j, hj⟩ := j
  change j < k at h
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + j := ⟨k - (1 + j), by omega⟩
  rw [pow_add, mul_apply_eq_comp]
  have hbot := pow_shift T b hsucc i 0 j (by omega)
  simp only [Nat.zero_add] at hbot
  rw [hbot, pow_succ, mul_apply_eq_comp]
  have hz : (⟨0, by omega⟩ : Fin (d i + 1)) = 0 := Fin.ext (by simp)
  rw [hz, hzero, map_zero]

variable [StrongRankCondition K]

include hzero hsucc in
/-- Each chain of length `d i + 1` contributes `d i + 1 - k` to the rank of `T ^ k`. -/
private theorem finrank_range_pow (k : ℕ) :
    finrank K (LinearMap.range (T ^ k)) = ∑ i, (d i + 1 - k) := by
  let e : (Σ i : Fin n, Fin (d i + 1 - k)) → (Σ i : Fin n, Fin (d i + 1)) :=
    fun ⟨i, j⟩ => ⟨i, ⟨j.val, by have := j.isLt; omega⟩⟩
  have he : Function.Injective e := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hi : i = i' := congrArg Sigma.fst h
    subst i'
    have hj : j.val = j'.val := congrArg (fun x : Σ i, Fin (d i + 1) => x.2.val) h
    rw [Fin.ext hj]
  have hr : LinearMap.range (T ^ k) = Submodule.span K (Set.range (b ∘ e)) := by
    apply le_antisymm
    · rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
      by_cases h : j.val < k
      · rw [pow_kills T b hzero hsucc i j k h]
        exact Submodule.zero_mem _
      · have hj := j.isLt
        let q : Fin (d i + 1 - k) := ⟨j.val - k, by omega⟩
        have hq : q.val + k = j.val := Nat.sub_add_cancel (by omega)
        have hv := pow_shift T b hsucc i q.val k (by omega)
        simp only [hq] at hv
        rw [hv]
        exact Submodule.subset_span ⟨⟨i, q⟩, rfl⟩
    · rw [Submodule.span_le, Set.range_subset_iff]
      rintro ⟨i, j⟩
      have h : j.val + k < d i + 1 := by have := j.isLt; omega
      exact ⟨b ⟨i, ⟨j.val + k, h⟩⟩, pow_shift T b hsucc i j.val k h⟩
  rw [hr, finrank_span_eq_card (b.linearIndependent.comp e he), Fintype.card_sigma]
  simp

include hzero hsucc in
/-- The second difference of the ranks recovers the multiplicity of the block size `s + 1`,
written additively to avoid truncated subtraction. -/
private theorem rank_second_difference (s : ℕ) :
    finrank K (LinearMap.range (T ^ s)) + finrank K (LinearMap.range (T ^ (s + 2))) =
      2 * finrank K (LinearMap.range (T ^ (s + 1))) +
        Fintype.card {i : Fin n // d i + 1 = s + 1} := by
  simp only [finrank_range_pow T b hzero hsucc, Fintype.card_subtype, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> omega

include hzero hsucc in
/-- Even ranks of the even powers force every odd block size to have even multiplicity. -/
private theorem even_card_of_even_rank_pow
    (hrank : ∀ k : ℕ, Even (finrank K (LinearMap.range (T ^ (2 * k))))) :
    ∀ r : ℕ, Odd r → Even (Fintype.card {i : Fin n // d i + 1 = r}) := by
  intro r hr
  obtain ⟨k, rfl⟩ := hr.exists_bit1
  have h := rank_second_difference T b hzero hsucc (2 * k)
  have h₀ := (Nat.even_iff.mp (hrank k))
  have h₂ := (Nat.even_iff.mp (hrank (k + 1)))
  rw [Nat.mul_add, Nat.mul_one] at h₂
  rw [Nat.even_iff]
  omega

end JordanChain

namespace MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

open LinearMap (BilinForm)

variable {K : Type*} [Field K] {s : ℕ}

/-- The Gram matrix with alternating signs down the antidiagonal, starting with `1`. -/
private def jordanChainGram (K : Type*) [Field K] (s : ℕ) : Matrix (Fin s) (Fin s) K :=
  fun i j => if i.rev = j then (-1 : K) ^ i.val else 0

/-- The signed antidiagonal pairing in chain coordinates. -/
private noncomputable def jordanChainForm (K : Type*) [Field K] (s : ℕ) : BilinForm K (Fin s → K) :=
  Matrix.toBilin' (jordanChainGram K s)

private theorem jordanChainForm_apply (x y : Fin s → K) :
    jordanChainForm K s x y = ∑ i, x i * (-1 : K) ^ i.val * y i.rev := by
  simp [jordanChainForm, Matrix.toBilin'_apply, jordanChainGram, mul_ite, ite_mul]

/-- Each row reads exactly one coordinate, with a nonzero coefficient. -/
private theorem jordanChainForm_nondegenerate (K : Type*) [Field K] (s : ℕ) :
    (jordanChainForm K s).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingRight
  intro y hy
  funext i
  have hi := hy (Pi.single i.rev 1)
  simpa [jordanChainForm_apply, Pi.single_apply, ite_mul] using hi

private theorem mul_jordanChainGram_apply (M : Matrix (Fin s) (Fin s) K) (i j : Fin s) :
    (M * jordanChainGram K s) i j = M i j.rev * (-1 : K) ^ j.rev.val := by
  simp [Matrix.mul_apply, jordanChainGram, Fin.rev_eq_iff, mul_ite]

private theorem jordanChainGram_mul_apply (M : Matrix (Fin s) (Fin s) K) (i j : Fin s) :
    (jordanChainGram K s * M) i j = (-1 : K) ^ i.val * M i.rev j := by
  simp [Matrix.mul_apply, jordanChainGram, ite_mul]

/-- Moving the nilpotent shift across the Gram matrix changes its sign. -/
private theorem jordanBlock_transpose_mul_jordanChainGram (K : Type*) [Field K] (s : ℕ) :
    (jordanBlock s (0 : K)).transpose * jordanChainGram K s =
      -(jordanChainGram K s * jordanBlock s (0 : K)) := by
  ext i j
  rw [mul_jordanChainGram_apply, Matrix.neg_apply, jordanChainGram_mul_apply,
    Matrix.transpose_apply]
  have h : j.rev.val + 1 = i.val ↔ i.rev.val + 1 = j.val := by
    simp only [Fin.val_rev]
    omega
  by_cases hij : j.rev.val + 1 = i.val
  · simp only [jordanBlock_apply, ite_eq_left hij, ite_eq_left (h.mp hij), one_mul, mul_one]
    rw [← hij, pow_succ, mul_neg_one, neg_neg]
  · simp only [jordanBlock_apply, ite_eq_right hij, ite_eq_right (mt h.mpr hij), ite_self, zero_mul,
      mul_zero, neg_zero]

/-- The nilpotent Jordan block is skew-adjoint for the chain pairing, in every size. -/
private theorem jordanChainForm_isSkewAdjoint (K : Type*) [Field K] (s : ℕ) :
    (jordanChainForm K s).IsSkewAdjoint (jordanBlock s (0 : K)).mulVecLin := by
  let N := jordanBlock s (0 : K)
  let G := jordanChainGram K s
  have hm : G.IsAdjointPair G N (-N) := by
    change N.transpose * G = G * (-N)
    rw [mul_neg]
    exact jordanBlock_transpose_mul_jordanChainGram K s
  have hb := (isAdjointPair_toLinearMap₂' G G N (-N)).mpr hm
  intro x y
  change (Matrix.toBilin' G (N.mulVecLin x)) y = Matrix.toBilin' G x (-(N.mulVecLin y))
  simpa only [map_neg, LinearMap.neg_apply, Matrix.toBilin'_apply', Matrix.toLinearMap₂'_apply',
    Matrix.mulVecLin_apply, Matrix.mulVecBilin_apply] using hb x y

/-- In even size the reverse indices have opposite parity and no index is fixed.
Pairing their summands proves alternation, even in characteristic two. -/
private theorem jordanChainForm_isAlt (hs : Even s) : (jordanChainForm K s).IsAlt := by
  intro x
  rw [jordanChainForm_apply]
  have hs' := Nat.even_iff.mp hs
  apply Finset.sum_ninvolution Fin.rev
  · intro i
    have hsign : (-1 : K) ^ i.rev.val = -((-1 : K) ^ i.val) := by
      rw [neg_one_pow_eq_pow_mod_two i.rev.val, neg_one_pow_eq_pow_mod_two i.val]
      rw [Fin.val_rev]
      rcases Nat.mod_two_eq_zero_or_one i.val with h | h
      · simp [h, show (s - (i.val + 1)) % 2 = 1 by omega]
      · simp [h, show (s - (i.val + 1)) % 2 = 0 by omega]
    rw [Fin.rev_rev, hsign]
    ring
  · intro i _ heq
    have h := congrArg Fin.val heq
    rw [Fin.val_rev] at h
    omega
  · simp
  · exact Fin.rev_rev

/-- A single nilpotent Jordan chain admits a nondegenerate skew-adjoint pairing;
the same pairing is alternating whenever the chain length is even. -/
private theorem exists_jordanBlock_chainForm (K : Type*) [Field K] (s : ℕ) :
    ∃ C : BilinForm K (Fin s → K), C.Nondegenerate ∧
      C.IsSkewAdjoint (jordanBlock s (0 : K)).mulVecLin ∧ (Even s → C.IsAlt) :=
  ⟨jordanChainForm K s, jordanChainForm_nondegenerate K s,
    jordanChainForm_isSkewAdjoint K s, jordanChainForm_isAlt⟩

end MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

open LinearMap (BilinForm)
open scoped BigOperators

namespace MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

variable {K : Type*} [Field K]

private abbrev HasAltForm {V : Type*} [AddCommGroup V] [Module K V] (T : V →ₗ[K] V) :=
  ∃ B : BilinForm K V, B.IsAlt ∧ B.Nondegenerate ∧ B.IsSkewAdjoint T

private theorem nondegenerate_of_alt_left {V : Type*} [AddCommGroup V] [Module K V]
    {B : BilinForm K V} (ha : B.IsAlt) (hl : B.SeparatingLeft) : B.Nondegenerate :=
  ⟨hl, fun y hy => hl y fun x => by rw [← ha.neg_eq x y, hy, neg_zero]⟩

private theorem pull_altForm {V U : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] {T : V →ₗ[K] V} {S : U →ₗ[K] U} (e : V ≃ₗ[K] U)
    (comm : ∀ x, e (T x) = S (e x)) (h : HasAltForm S) : HasAltForm T := by
  obtain ⟨B, ha, hn, hs⟩ := h
  refine ⟨LinearMap.BilinForm.congr e.symm B, fun x => ha (e x), hn.congr e.symm, ?_⟩
  intro x y
  change B (e (T x)) (e y) = B (e x) (e (-T y))
  rw [map_neg, comm, comm]
  exact hs (e x) (e y)

private theorem pi_altForm {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (T : ∀ i, V i →ₗ[K] V i)
    (h : ∀ i, HasAltForm (T i)) : HasAltForm (LinearMap.piMap T) := by
  classical
  let _ := Fintype.ofFinite ι
  choose C ha hn hs using h
  let B : BilinForm K ((i : ι) → V i) := ∑ i, (C i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)
  have ev (x y : (i : ι) → V i) : B x y = ∑ i, C i (x i) (y i) := by
    simp [B, LinearMap.sum_apply, LinearMap.compl₁₂_apply]
  have alt : B.IsAlt := fun x => by simp [ev, fun i => ha i (x i)]
  refine ⟨B, alt, nondegenerate_of_alt_left alt ?_, ?_⟩
  · intro x hx
    funext i
    apply (hn i).1
    intro v
    have hv := hx (Pi.single i v)
    rw [ev, Finset.sum_eq_single i] at hv
    · simpa using hv
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  · intro x y
    rw [ev, ev]
    exact Finset.sum_congr rfl fun i _ => hs i (x i) (y i)

private theorem double_altForm {V : Type*} [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (C : BilinForm K V) (hn : C.Nondegenerate) (hs : C.IsSkewAdjoint T) :
    HasAltForm (T.prodMap T) := by
  let D := C.compl₁₂ (LinearMap.fst K V V) (LinearMap.snd K V V)
  let B : BilinForm K (V × V) := D - D.flip
  have ev (x y : V × V) : B x y = C x.1 y.2 - C y.1 x.2 := rfl
  have alt : B.IsAlt := fun x => sub_self _
  refine ⟨B, alt, nondegenerate_of_alt_left alt ?_, ?_⟩
  · intro x hx
    apply Prod.ext
    · apply hn.1
      intro v
      simpa [ev] using hx (0, v)
    · apply hn.2
      intro v
      simpa [ev] using hx (v, 0)
  · intro x y
    change C (T x.1) y.2 - C y.1 (T x.2) = C x.1 (-T y.2) - C (-T y.1) x.2
    have hxy := hs x.1 y.2
    have hyx := hs y.1 x.2
    change C (T x.1) y.2 = C x.1 (-T y.2) at hxy
    change C (T y.1) x.2 = C y.1 (-T x.2) at hyx
    simp only [map_neg, LinearMap.neg_apply] at hxy hyx ⊢
    rw [hxy, hyx, neg_neg]

private def halvesEquiv {ι H V : Type*} [AddCommGroup V] [Module K V] (e : H ⊕ H ≃ ι) :
    (ι → V) ≃ₗ[K] (H → V × V) where
  toFun x j := (x (e (.inl j)), x (e (.inr j)))
  invFun y i := Sum.elim (fun j => (y j).1) (fun j => (y j).2) (e.symm i)
  left_inv x := by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j <;> simp
  right_inv y := by funext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem fiber_altForm {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (C : BilinForm K V) (hn : C.Nondegenerate) (hs : C.IsSkewAdjoint T)
    (h : C.IsAlt ∨ Even (Fintype.card ι)) : HasAltForm (LinearMap.piMap fun _ : ι => T) := by
  rcases h with ha | ⟨m, hm⟩
  · exact pi_altForm _ fun _ => ⟨C, ha, hn, hs⟩
  · let e : Fin m ⊕ Fin m ≃ ι := Fintype.equivOfCardEq (by simp [hm])
    exact pull_altForm (halvesEquiv e) (S := LinearMap.piMap fun _ : Fin m => T.prodMap T)
      (fun _ => rfl) (pi_altForm _ fun _ => double_altForm T C hn hs)

private theorem group_altForm {ι ρ : Type*} [Finite ρ] (t : ι → ρ) (V : ρ → Type*)
    [∀ r, AddCommGroup (V r)] [∀ r, Module K (V r)] (T : ∀ r, V r →ₗ[K] V r)
    (h : ∀ r, HasAltForm (LinearMap.piMap fun _ : {i // t i = r} => T r)) :
    HasAltForm (LinearMap.piMap fun i => T (t i)) := by
  let P (r : ρ) := {i // t i = r} → V r
  let f : ((r : ρ) → P r) →ₗ[K] ((i : ι) → V (t i)) :=
    { toFun := fun x i => x (t i) ⟨i, rfl⟩, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro x y hxy
    funext r ⟨i, hi⟩
    subst r
    exact congrFun hxy i
  have surj : Function.Surjective f := by
    intro x
    exact ⟨fun _ i => i.property ▸ x i.val, rfl⟩
  let e := LinearEquiv.ofBijective f ⟨inj, surj⟩
  let S := LinearMap.piMap fun r => LinearMap.piMap fun _ : {i // t i = r} => T r
  refine pull_altForm e.symm (S := S) (fun x => e.injective ?_) (pi_altForm _ h)
  rw [e.apply_symm_apply]
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [e.symm_apply_apply]
  rfl

/-- Glue single-block forms across a family of nilpotent Jordan blocks. Even-sized blocks
retain their own alternating form; odd-sized blocks of each size occur in pairs. -/
private theorem exists_isAlt_nondegenerate_isSkewAdjoint_pi_jordanBlock {k : ℕ} (s : Fin k → ℕ)
    (hsingle : ∀ r, ∃ C : BilinForm K (Fin r → K), C.Nondegenerate ∧
      C.IsSkewAdjoint (jordanBlock r (0 : K)).mulVecLin ∧ (Even r → C.IsAlt))
    (hpair : ∀ r, Odd r → Even (Fintype.card {i : Fin k // s i = r})) :
    ∃ B : BilinForm K ((i : Fin k) → Fin (s i) → K), B.IsAlt ∧ B.Nondegenerate ∧
      B.IsSkewAdjoint (LinearMap.piMap fun i => (jordanBlock (s i) (0 : K)).mulVecLin) := by
  classical
  let sizes := Finset.univ.image s
  let t (i : Fin k) : sizes := ⟨s i, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩
  apply group_altForm t (fun r => Fin r.val → K) (fun r => (jordanBlock r.val (0 : K)).mulVecLin)
  intro r
  obtain ⟨C, hn, hs, ha⟩ := hsingle r.val
  apply fiber_altForm _ C hn hs
  rcases Nat.even_or_odd r.val with he | ho
  · exact Or.inl (ha he)
  · let e : {i // t i = r} ≃ {i // s i = r.val} :=
      Equiv.subtypeEquivRight fun _ => Subtype.ext_iff
    exact Or.inr ((Fintype.card_congr e).symm ▸ hpair r.val ho)

end MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

open Module Matrix
open LinearMap (BilinForm)
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

namespace Module.End
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Symplectic forms for a nilpotent Jordan basis.** Let $T$ be an endomorphism over a field
with a finite basis of nilpotent Jordan chains. Then there exists a nondegenerate alternating
bilinear form $B$ with $B(Tx,y)=-B(x,Ty)$ if and only if, for every odd size $r$, the number
of chains of length $r$ is even. There is no restriction on the number of chains of even size.
Alternating means $B(x,x)=0$ for every vector $x$, including in characteristic two.

Source: M. C. Clarke, *Computing nilpotent and unipotent canonical forms: a symmetric approach*,
Math. Proc. Cambridge Philos. Soc. 152 (2012), no. 1, 35–53, DOI 10.1017/S0305004111000636, read in
[arXiv:1004.1116v2, §3, pp. 14–15](https://arxiv.org/pdf/1004.1116v2#page=14), states the
odd-part condition for type $C$ nilpotent orbits over an algebraically closed field of
characteristic different from two. The existence criterion for a form on the given space over
an arbitrary field, including characteristic two, is proved here; it does not classify orbits
under the symplectic group over that field. -/
public theorem exists_isAlt_nondegenerate_isSkewAdjoint_iff_of_jordanBasis
    (T : End K V) {n : ℕ} (d : Fin n → ℕ) (b : Basis (Σ i, Fin (d i + 1)) K V)
    (hzero : ∀ i, T (b ⟨i, 0⟩) = 0)
    (hsucc : ∀ i (j : Fin (d i)), T (b ⟨i, j.succ⟩) = b ⟨i, j.castSucc⟩) :
    (∃ B : BilinForm K V, B.IsAlt ∧ B.Nondegenerate ∧ B.IsSkewAdjoint T) ↔
      ∀ r : ℕ, Odd r → Even (Fintype.card {i : Fin n // d i + 1 = r}) := by
  constructor
  · rintro ⟨B, ha, hn, hs⟩
    let _ := Module.Finite.of_basis b
    exact JordanChain.even_card_of_even_rank_pow T b hzero hsucc
      (ha.even_finrank_range_pow_two_mul hn hs)
  · intro h
    let e := b.equivFun.trans (LinearEquiv.piCurry K fun i (_ : Fin (d i + 1)) => K)
    apply pull_altForm e
      (S := LinearMap.piMap fun i => (jordanBlock (d i + 1) (0 : K)).mulVecLin)
    · intro x
      have hb := LinearMap.toMatrix_eq_blockDiagonal_jordanBlock d b T (fun _ => (0 : K))
        (by simpa using hzero) (by simpa using hsucc)
      have hv := T.toMatrix_mulVec_repr b b x
      rw [hb] at hv
      funext i j
      change b.repr (T x) ⟨i, j⟩ = _
      rw [← congrFun hv ⟨i, j⟩]
      change (∑ p : Σ l, Fin (d l + 1),
        blockDiagonal' (fun l => jordanBlock (d l + 1) (0 : K)) ⟨i, j⟩ p * b.repr x p) =
        ∑ l, jordanBlock (d i + 1) (0 : K) j l * b.repr x ⟨i, l⟩
      rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp
      · intro l _ hl; simp [blockDiagonal'_apply_ne _ _ _ hl.symm]
      · simp
    · exact exists_isAlt_nondegenerate_isSkewAdjoint_pi_jordanBlock (fun i => d i + 1)
        (exists_jordanBlock_chainForm K) h

/-- **Symplectic partition criterion for nilpotent endomorphisms over any field.**
Let $T$ be nilpotent on a finite-dimensional vector space over a field $K$. A nondegenerate
alternating $K$-bilinear form making $T$ skew-adjoint exists exactly when $T$ admits a basis
of Jordan chains in which each odd chain length has even multiplicity. Each chain indexed by
$i$ has length $d_i+1$.

Source: M. C. Clarke, *Computing nilpotent and unipotent canonical forms: a symmetric approach*,
Math. Proc. Cambridge Philos. Soc. 152 (2012), no. 1, 35–53, DOI 10.1017/S0305004111000636, read in
[arXiv:1004.1116v2, §3, pp. 14–15](https://arxiv.org/pdf/1004.1116v2#page=14), gives the
partition condition for symplectic nilpotent orbits over an algebraically closed field of
characteristic other than two. Existence of a suitable form for a fixed operator over any
field, without classifying rational orbits, is derived here. -/
public theorem exists_isAlt_nondegenerate_isSkewAdjoint_iff_of_isNilpotent [FiniteDimensional K V]
    (T : End K V) (hT : IsNilpotent T) :
    (∃ B : BilinForm K V, B.IsAlt ∧ B.Nondegenerate ∧ B.IsSkewAdjoint T) ↔
      ∃ (n : ℕ) (d : Fin n → ℕ) (b : Basis (Σ i, Fin (d i + 1)) K V),
        (∀ i, T (b ⟨i, 0⟩) = 0) ∧
        (∀ i (j : Fin (d i)), T (b ⟨i, j.succ⟩) = b ⟨i, j.castSucc⟩) ∧
        ∀ r : ℕ, Odd r → Even (Fintype.card {i : Fin n // d i + 1 = r}) := by
  constructor
  · intro hB
    obtain ⟨n, d, b, hz, hs, _⟩ := T.exists_jordanBasis_of_isNilpotent hT
    exact ⟨n, d, b, hz, hs, (T.exists_isAlt_nondegenerate_isSkewAdjoint_iff_of_jordanBasis
      d b hz hs).mp hB⟩
  · rintro ⟨_, d, b, hz, hs, h⟩
    exact (T.exists_isAlt_nondegenerate_isSkewAdjoint_iff_of_jordanBasis d b hz hs).mpr h

end Module.End
