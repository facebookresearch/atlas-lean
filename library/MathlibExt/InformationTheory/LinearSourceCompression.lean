/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Matrix Real
open scoped Matrix

private lemma collision {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ}
    (u v : Fin n → F) (hne : u ≠ v) :
    (∑ H : Matrix (Fin m) (Fin n) F, if H *ᵥ u = H *ᵥ v then (1:ℝ) else 0) =
      Fintype.card (Matrix (Fin m) (Fin n) F) / (Fintype.card F : ℝ)^m := by
  classical
  let ev : Matrix (Fin m) (Fin n) F →+ (Fin m → F) :=
    { toFun := fun H => H *ᵥ (u-v)
      map_zero' := zero_mulVec _
      map_add' := fun A B => add_mulVec A B (u-v) }
  have idx : ∃ i, (u-v) i ≠ 0 := by contrapose! hne; funext i; exact sub_eq_zero.mp (hne i)
  obtain ⟨j,hj⟩ := idx
  have onto : Function.Surjective ev := fun w => ⟨Matrix.of (fun k => Pi.single j (w k/(u-v) j)), by
    ext k; change Pi.single j (w k/(u-v) j) ⬝ᵥ (u-v) = w k
    rw [single_dotProduct,div_mul_cancel₀ _ hj]⟩
  have cnt := AddSubgroup.card_ker_mul_card_of_surjective onto
  let S := univ.filter (fun H : Matrix (Fin m) (Fin n) F => H *ᵥ u = H *ᵥ v)
  have e : ev.ker ≃ S := Equiv.subtypeEquivRight fun H => by
    simp [ev,S,AddMonoidHom.mem_ker,mulVec_sub,sub_eq_zero]
  rw [Nat.card_congr e,Nat.card_eq_fintype_card (α := S),Fintype.card_coe,
    Nat.card_eq_fintype_card (α := Fin m → F),Fintype.card_fun,Fintype.card_fin,
    Nat.card_eq_fintype_card] at cnt
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]
  exact_mod_cast cnt

/-- **One-shot source compression by a linear map.** Let $p$ be any law on words of length $n$
over a finite field of size $q$. For $k$ field-symbol measurements and slack $t>0$, one can
choose a $k$-row matrix and a decoder such that the probability of not recovering the input
is at most the mass of words with $p(x)<q^{t-k}$ plus $q^{-t}$. Decoding may report failure,
which is included in the error. The compression map need not have full rank.
The proof does not require the textbook restriction to positive slack.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §11.3, Theorem 11.8, pp. 219–220.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem linear_source_compression {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (p : (Fin n → F) → ℝ) (hp : ∀ x, 0 ≤ p x) (pn : ∑ x, p x = 1) {t : ℝ}
    (_ht : 0 < t) : let q := (Fintype.card F : ℝ)
    ∃ (H : Matrix (Fin k) (Fin n) F) (g : (Fin k → F) → Option (Fin n → F)),
      (∑ x, if g (H *ᵥ x) = some x then 0 else p x) ≤
        (∑ x, if p x < q ^ (t - k) then p x else 0) + q ^ (-t) := by
  classical
  intro q
  let M := Matrix (Fin k) (Fin n) F
  let N := (Fintype.card M : ℝ)
  have np : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have qp : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let c := q^(t-k)
  have cp : 0 < c := rpow_pos_of_pos qp _
  let S := univ.filter fun x => c ≤ p x
  have size : (S.card:ℝ)*c ≤ 1 := by
    rw [← nsmul_eq_mul,← sum_const]; exact (sum_le_sum fun x hx => (mem_filter.mp hx).2).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hp x)).trans_eq pn)
  let g := fun (H : M) w => if h : ∃ x ∈ S, H *ᵥ x = w then some h.choose else none
  let miss := fun (H : M) x => if g H (H *ᵥ x) = some x then (0:ℝ) else 1
  have bound (x) (hx : x ∈ S) : (∑ H, miss H x) ≤ N*q^(-t) := by
    have point (H : M) : miss H x ≤ ∑ z ∈ S.erase x, if H *ᵥ x = H *ᵥ z then (1:ℝ) else 0 := by
      have h : ∃ z ∈ S, H *ᵥ z = H *ᵥ x := ⟨x,hx,rfl⟩
      by_cases eq : h.choose = x
      · simp [miss,g,h,eq]
      · have a := single_le_sum (f := fun z => if H *ᵥ x = H *ᵥ z then (1:ℝ) else 0)
          (fun z (_ : z ∈ S.erase x) => by split <;> norm_num) (mem_erase.mpr ⟨eq,h.choose_spec.1⟩)
        simpa [miss,g,h,eq,h.choose_spec.2] using a
    have h := sum_le_sum (s := univ) fun H _ => point H
    rw [sum_comm] at h
    have e := sum_congr (s₁ := S.erase x) rfl fun z hz =>
      collision (m := k) x z (mem_erase.mp hz).1.symm
    rw [e,sum_const,nsmul_eq_mul] at h; apply h.trans
    have hn : ((S.erase x).card:ℝ) ≤ 1/c :=
      (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans
        ((le_div_iff₀ cp).mpr size)
    change _*(N/q^k) ≤ _; calc
      _ ≤ (1/c)*(N/q^k) := by gcongr
      _ = N*q^(-t) := by dsimp [c]; rw [rpow_sub qp,rpow_natCast,rpow_neg qp.le]; field_simp
  let loss := fun H => ∑ x, p x*miss H x
  obtain ⟨H,_,best⟩ := exists_min_image (univ : Finset M) loss univ_nonempty
  have avg := sum_le_sum (s := univ) fun B hB => best B hB
  rw [sum_const,nsmul_eq_mul] at avg
  have row (x) : p x*(∑ B, miss B x) ≤ N*((if p x < c then p x else 0)+p x*q^(-t)) := by
    by_cases h : p x < c
    · have m1 : (∑ B, miss B x) ≤ N := (sum_le_sum (s := univ) fun B _ =>
        (show miss B x ≤ 1 by dsimp only [miss]; split <;> norm_num)).trans_eq (by simp [N])
      simp only [h,ite_true]; have h0 := rpow_nonneg qp.le (-t)
      nlinarith [mul_le_mul_of_nonneg_left m1 (hp x),mul_nonneg np.le (mul_nonneg (hp x) h0)]
    · simp only [h,ite_false,zero_add]; nlinarith [mul_le_mul_of_nonneg_left
        (bound x (mem_filter.mpr ⟨mem_univ _,le_of_not_gt h⟩)) (hp x)]
  have rows := sum_le_sum (s := univ) fun x _ => row x
  have swap : (∑ B, loss B) = ∑ x, p x*∑ B, miss B x := by
    dsimp [loss]; rw [sum_comm]; simp [mul_sum]
  rw [swap] at avg; rw [← mul_sum,sum_add_distrib,← sum_mul,pn,one_mul] at rows
  have total := (mul_le_mul_iff_right₀ np).mp (avg.trans rows)
  refine ⟨H,g H,?_⟩; simpa [loss,miss,mul_ite,c] using total

end InformationTheory
