/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# High-order auxiliary vectors

Horner evaluation inserts one vector of polynomials per step. The matrices change the
coordinate basis and multiply by the form. A Laurent left inverse bounds the possible loss of
order when a step with zero polynomial input is removed. Only the original ring elements are
needed in the resulting vector, not the entries of the left inverses.
-/

open Matrix Finset Module
open scoped LaurentSeries PowerSeries

namespace AutomaticDecimalTranscendence

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

private theorem recover_order {m n : ℕ} (A : Matrix (Fin n) (Fin m) K⟦X⟧)
    (hi : Function.Injective (A.map (HahnSeries.ofPowerSeries ℤ K)).mulVec) :
    ∃ C : ℕ, ∀ (x : Fin m → K⟦X⟧) (N : ℕ),
      (∀ j k, k < N + C → PowerSeries.coeff k (A.mulVec x j) = 0) →
      ∀ i k, k < N → PowerSeries.coeff k (x i) = 0 := by
  let e := HahnSeries.ofPowerSeries ℤ K
  let M := A.map e
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (toLin' M)
    (LinearMap.ker_eq_bot.mpr hi)
  let B := toLin'.symm g
  have hb : B * M = 1 := by
    apply toLin'.injective
    rw [toLin'_mul, toLin'_one, show toLin' B = g from toLin'.apply_symm_apply g, hg]
  let C := univ.sup fun i => univ.sup fun j => (B i j).order.natAbs
  refine ⟨C, ?_⟩
  intro x N hx i k hk
  let y := e ∘ (A *ᵥ x)
  have he : B *ᵥ y = e ∘ x := by
    have hy : y = M *ᵥ (e ∘ x) := funext (e.map_mulVec A x)
    rw [hy, mulVec_mulVec, hb, one_mulVec]
  rw [← LaurentSeries.coeff_coe_powerSeries]
  change ((e ∘ x) i).coeff (k : ℤ) = 0
  rw [← he]
  simp only [Matrix.mulVec, dotProduct, HahnSeries.coeff_sum]
  apply sum_eq_zero
  intro j _
  change (B i j * y j).coeff (k : ℤ) = 0
  by_cases hz : B i j = 0
  · simp [hz]
  by_cases hw : y j = 0
  · simp [hw]
  have hc : (B i j).order.natAbs ≤ C := by
    refine le_trans (le_sup (f := fun l => (B i l).order.natAbs) (mem_univ j)) ?_
    exact le_sup (f := fun l => univ.sup fun r => (B l r).order.natAbs) (mem_univ i)
  have hv : (N : ℤ) + C ≤ (y j).order := by
    by_contra! h
    apply hw
    apply HahnSeries.coeff_order_eq_zero.mp
    generalize (y j).order = r at h ⊢
    change (e ((A *ᵥ x) j)).coeff r = 0
    rw [PowerSeries.coeff_coe]
    split
    · rfl
    · exact hx j _ (by omega)
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hz hw]
  omega

private abbrev Blocks (K : Type) (u : ℕ → ℕ) (H n : ℕ) :=
  ∀ i : Fin n, Fin (u (i.val + 1)) → Fin H → K

variable {u : ℕ → ℕ} (z : R) (A : ∀ n, Matrix (Fin (u (n + 1))) (Fin (u n)) R)

private noncomputable def horner {H : ℕ} : ∀ n, Blocks K u H n → (Fin (u n) → R)
  | 0, _ => 0
  | n + 1, c => A n *ᵥ horner n (fun i => c i.castSucc) +
    fun j : Fin (u (n + 1)) => ∑ r : Fin H, c (Fin.last n) j r • z ^ r.val

private theorem horner_add {H : ℕ} (n : ℕ) (c d : Blocks K u H n) :
    horner z A n (c + d) = horner z A n c + horner z A n d := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    let c' : Blocks K u H n := fun i => c i.castSucc
    let d' : Blocks K u H n := fun i => d i.castSucc
    rw [horner, horner, horner]
    rw [show (fun i : Fin n => (c + d) i.castSucc) = c' + d' from rfl,
      ih, mulVec_add, add_add_add_comm]
    congr 1
    funext j
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem horner_smul {H : ℕ} (n : ℕ) (a : K) (c : Blocks K u H n) :
    horner z A n (a • c) = a • horner z A n c := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    let c' : Blocks K u H n := fun i => c i.castSucc
    rw [horner, horner, show (fun i : Fin n => (a • c) i.castSucc) = a • c' from rfl,
      ih, mulVec_smul, smul_add]
    congr 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

variable (P : R →ₐ[K] K⟦X⟧)

private theorem high_order {H t N m : ℕ} (hm : 0 < m) (hl : ∀ j, m ≤ u j)
    (hu : u t ≤ 2 * m) (ht : 2 * N < t * H) :
    ∃ c : Blocks K u H t, c ≠ 0 ∧ ∀ i k, k < N →
      PowerSeries.coeff k (P (horner z A t c i)) = 0 := by
  let L : Blocks K u H t →ₗ[K] (Fin (u t) → Fin N → K) :=
    { toFun := fun c i k => PowerSeries.coeff k.val (P (horner z A t c i))
      map_add' := by
        intro c d
        funext i k
        simp only [horner_add, Pi.add_apply, map_add]
      map_smul' := by
        intro a c
        funext i k
        simp only [horner_smul, Pi.smul_apply, map_smul, RingHom.id_apply] }
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Blocks, Module.finrank_pi_fintype, Fintype.card_fin, Module.finrank_self,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    calc
      _ ≤ 2 * m * N := Nat.mul_le_mul_right _ hu
      _ = 2 * N * m := by ring
      _ < t * H * m := Nat.mul_lt_mul_of_pos_right ht hm
      _ = ∑ _ : Fin t, m * H := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right H (hl _)
  obtain ⟨c, hc, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨c, hn, fun i k hk => ?_⟩
  exact congrFun (congrFun (LinearMap.mem_ker.mp hc) i) ⟨k, hk⟩

private theorem strip (C : ℕ → ℕ)
    (hc : ∀ n (x : Fin (u n) → K⟦X⟧) (N : ℕ),
      (∀ j k, k < N + C n → PowerSeries.coeff k (((A n).map P).mulVec x j) = 0) →
      ∀ i k, k < N → PowerSeries.coeff k (x i) = 0)
    {H N : ℕ} (t : ℕ) (c : Blocks K u H t) (hne : c ≠ 0)
    (h : ∀ i k, k < N + ∑ n ∈ range t, C n → PowerSeries.coeff k (P (horner z A t c i)) = 0) :
    ∃ n < t, ∃ b : Fin (u (n + 1)) → Fin H → K, b ≠ 0 ∧ ∃ x : Fin (u n) → R,
      ∀ i k, k < N → PowerSeries.coeff k
        (P ((A n *ᵥ x) i + ∑ r : Fin H, b i r • z ^ r.val)) = 0 := by
  induction t with
  | zero => exact (hne (funext fun i => Fin.elim0 i)).elim
  | succ n ih =>
    let d : Blocks K u H n := fun i => c i.castSucc
    let x := horner z A n d
    by_cases hb : c (Fin.last n) = 0
    · have hd : d ≠ 0 := by
        intro hz
        apply hne
        funext i
        cases i using Fin.lastCases with
        | last => exact hb
        | cast i => exact congrFun hz i
      have hv : ∀ i k, k < N + ∑ l ∈ range n, C l →
          PowerSeries.coeff k (P (horner z A n d i)) = 0 := by
        apply hc n (P ∘ x)
        intro j k hk
        have hh := h j k (by rw [sum_range_succ, ← add_assoc]; exact hk)
        simp only [horner, hb, Pi.zero_apply, zero_smul, sum_const_zero, Pi.add_apply,
          add_zero] at hh
        change PowerSeries.coeff k (P ((A n *ᵥ x) j)) = 0 at hh
        exact (congrArg (PowerSeries.coeff k) (P.toRingHom.map_mulVec (A n) x j)).symm.trans hh
      obtain ⟨i, hi, b, hne', y, hy⟩ := ih d hd hv
      exact ⟨i, Nat.lt_succ_of_lt hi, b, hne', y, hy⟩
    · refine ⟨n, Nat.lt_succ_self n, c (Fin.last n), hb, x, ?_⟩
      intro i k hk
      exact h i k (hk.trans_le (Nat.le_add_right _ _))

/-- Let `A n` be a sequence of matrices of sizes `u (n+1)` by `u n` over a commutative
`K`-algebra, whose images under a `K`-algebra homomorphism `P` to `K⟦X⟧` are injective over
`K((X))`. Suppose `m > 0` bounds all sizes from below, `u t ≤ 2m`, and `2a < t`. For any
`z` in the algebra and natural `D`, at some step `n < t` a nonzero array of coefficients of
length `H` gives a vector of polynomials in `z` which, after adding a vector in the image of
`A n` and applying `P`, has all coefficients through order `a(H + D)` zero. -/
public theorem auxiliary_vector
    (hi : ∀ n, Function.Injective ((A n).map ((HahnSeries.ofPowerSeries ℤ K) ∘ P)).mulVec)
    {t m a : ℕ} (hm : 0 < m) (hl : ∀ j, m ≤ u j) (hu : u t ≤ 2 * m)
    (ht : 2 * a < t) (D : ℕ) : ∃ H, ∃ n < t,
      ∃ b : Fin (u (n + 1)) → Fin H → K, b ≠ 0 ∧ ∃ x : Fin (u n) → R,
        ∀ i k, k < a * (H + D) + 1 → PowerSeries.coeff k
          (P ((A n *ᵥ x) i + ∑ r : Fin H, b i r • z ^ r.val)) = 0 := by
  choose C hc using fun n => recover_order ((A n).map P) (hi n)
  let s := ∑ n ∈ range t, C n
  let H := 2 * (a * D + 1 + s) + 1
  have hh : 2 * (a * (H + D) + 1 + s) < t * H := by
    calc
      _ = 2 * a * H + 2 * (a * D + 1 + s) := by ring
      _ < 2 * a * H + H := by unfold H; omega
      _ = (2 * a + 1) * H := by ring
      _ ≤ t * H := Nat.mul_le_mul_right _ ht
  obtain ⟨c, hc', hv⟩ := high_order z A P hm hl hu hh
  exact ⟨H, strip z A P C hc t c hc' hv⟩

end AutomaticDecimalTranscendence
