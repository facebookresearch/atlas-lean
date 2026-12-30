/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBounds
public import CSLibExt.Complexity.Algebraic.StrassenCircuit
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CSLibExt.Complexity.Algebraic.CoppersmithWinograd
import CSLibExt.Complexity.Algebraic.BilinearRecursionSize
import CSLibExt.TheoryOfComputation.CoppersmithWinogradBorderRank
import MathlibExt.InformationTheory.MethodOfTypes
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand

/-!
# Coppersmith–Winograd bound on the square exponent

The Coppersmith–Winograd tensor yields an arithmetic-circuit exponent of at most
`2.375477` over every field. The proof extracts coefficients from powers of its
polynomial rank certificate and uses progression-free sets to isolate independent
matrix multiplication tensors.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

open Cslib.Complexity.Algebraic
open MatrixMultiplicationExponent Polynomial

universe u v w x y

section BorderRank

variable {R : Type u} [CommSemiring R] {A : Type v} {B : Type w} {C : Type x}
variable {T : A → B → C → R} {r : ℕ}

private theorem rankFromSum {I : Type y} [Fintype I] (p : I → RankOneTrilinearTerm R A B C)
    (hp : ∀ a b c, T a b c = ∑ i, (p i).eval a b c) :
    HasTrilinearRankAtMost T (Fintype.card I) := by
  classical
  refine ⟨Finset.univ.toList.map p, by simp, fun a b c ↦ ?_⟩
  simpa only [List.map_map, Finset.sum_map_toList, Function.comp_apply] using hp a b c

private theorem sumFromList (p : List (RankOneTrilinearTerm R A B C)) (a : A) (b : B) (c : C) :
    (p.map fun t ↦ t.eval a b c).sum = ∑ i : Fin p.length, (p.get i).eval a b c := by
  have he := congrArg (fun xs : List (RankOneTrilinearTerm R A B C) ↦
    (xs.map fun t ↦ t.eval a b c).sum) (List.ofFn_get p).symm
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using he

private theorem rankPower {U : A → B → C → R}
    (hr : HasTrilinearRankAtMost U r) (n : ℕ) :
    HasTrilinearRankAtMost
      (fun (a : Fin n → A) (b : Fin n → B) (c : Fin n → C) ↦ ∏ i, U (a i) (b i) (c i))
      (r ^ n) := by
  classical
  obtain ⟨p, hp, he⟩ := hr
  let terms (f : Fin n → Fin p.length) :
      RankOneTrilinearTerm R (Fin n → A) (Fin n → B) (Fin n → C) :=
    ⟨fun a ↦ ∏ i, (p.get (f i)).left (a i), fun b ↦ ∏ i, (p.get (f i)).middle (b i),
      fun c ↦ ∏ i, (p.get (f i)).right (c i)⟩
  refine (rankFromSum terms fun a b c ↦ ?_).mono ?_
  · calc
      _ = ∏ i, ∑ j : Fin p.length, (p.get j).eval (a i) (b i) (c i) :=
        Finset.prod_congr rfl fun i _ ↦ (he _ _ _).trans (sumFromList p _ _ _)
      _ = _ := by
        rw [Fintype.prod_sum]
        simp only [terms, RankOneTrilinearTerm.eval, Finset.prod_mul_distrib]
  · simpa using Nat.pow_le_pow_left hp n

private abbrev DegreeSplit (d : ℕ) :=
  Σ s : ↥(Finset.antidiagonal d), ↥(Finset.antidiagonal s.1.1)

private theorem degreeSplit_card_le (d : ℕ) :
    Fintype.card (DegreeSplit d) ≤ (d + 1) ^ 2 := by
  let f (t : DegreeSplit d) : Fin (d + 1) × Fin (d + 1) :=
    let hs := Finset.mem_antidiagonal.mp t.1.2
    let ht := Finset.mem_antidiagonal.mp t.2.2
    (⟨t.2.1.1, by omega⟩, ⟨t.2.1.2, by omega⟩)
  have hf : Function.Injective f := by
    intro s t h
    have e₁ := congrArg (fun p : Fin (d + 1) × Fin (d + 1) ↦ p.1.val) h
    have e₂ := congrArg (fun p : Fin (d + 1) × Fin (d + 1) ↦ p.2.val) h
    change s.2.1.1 = t.2.1.1 at e₁
    change s.2.1.2 = t.2.1.2 at e₂
    have hs := Finset.mem_antidiagonal.mp s.1.2
    have ht := Finset.mem_antidiagonal.mp t.1.2
    have hs' := Finset.mem_antidiagonal.mp s.2.2
    have ht' := Finset.mem_antidiagonal.mp t.2.2
    have hst : s.1 = t.1 := Subtype.ext (Prod.ext (by omega) (by omega))
    cases s with
    | mk i j =>
      cases t with
      | mk k l =>
        change i = k at hst
        subst k
        exact congrArg (Sigma.mk i) (Subtype.ext (Prod.ext e₁ e₂))
  simpa [pow_two] using Fintype.card_le_of_injective f hf

private theorem coeffRank {S : A → B → C → R[X]} (hS : HasTrilinearRankAtMost S r) (d : ℕ) :
    HasTrilinearRankAtMost (fun a b c ↦ (S a b c).coeff d) (r * (d + 1) ^ 2) := by
  classical
  obtain ⟨p, hp, he⟩ := hS
  let term (i : Fin p.length × DegreeSplit d) : RankOneTrilinearTerm R A B C :=
    ⟨fun a ↦ ((p.get i.1).left a).coeff i.2.2.1.1,
      fun b ↦ ((p.get i.1).middle b).coeff i.2.2.1.2,
      fun c ↦ ((p.get i.1).right c).coeff i.2.1.1.2⟩
  refine (rankFromSum term fun a b c ↦ ?_).mono ?_
  · rw [he, sumFromList, finsetSum_coeff, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RankOneTrilinearTerm.eval, coeff_mul, term, Fintype.sum_sigma,
      Finset.sum_mul]
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_coe_sort]
  · simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul hp (degreeSplit_card_le d)

variable {F : Type u} [Field F]

private theorem borderRankPower {U : A → B → C → F}
    (hU : Cslib.CoppersmithWinogradBorderRankWanted.HasTrilinearBorderRankAtMost U r) :
    ∃ d : ℕ, ∀ n : ℕ, HasTrilinearRankAtMost
      (fun (a : Fin n → A) (b : Fin n → B) (c : Fin n → C) ↦ ∏ i, U (a i) (b i) (c i))
      (r ^ n * (n * d + 1) ^ 2) := by
  classical
  obtain ⟨d, S, hr, hs⟩ := hU
  have hd a b c := Polynomial.X_pow_dvd_iff.2 (hs a b c).1
  choose Q hQ using hd
  refine ⟨d, fun n ↦ ?_⟩
  have h := coeffRank (rankPower hr n) (n * d)
  convert h using 1
  funext a b c
  have hprod :
      (∏ i : Fin n, S (a i) (b i) (c i)) =
        X ^ (n * d) * ∏ i : Fin n, Q (a i) (b i) (c i) := by
    simp only [hQ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, Nat.mul_comm d n]
  have hlead (a : A) (b : B) (c : C) : (Q a b c).coeff 0 = U a b c := by
    simpa only [hQ, ← coeff_X_pow_mul _ d 0, zero_add] using (hs a b c).2
  rw [hprod]
  have hc := coeff_X_pow_mul (∏ i : Fin n, Q (a i) (b i) (c i)) (n * d) 0
  rw [zero_add] at hc
  rw [hc]
  rw [← Polynomial.constantCoeff_apply, map_prod]
  simp only [Polynomial.constantCoeff_apply, hlead]

private theorem coppersmithWinogradPowerRank (F : Type u) [Field F] (q : ℕ) (hq : 0 < q) :
    ∃ d : ℕ, ∀ n : ℕ, HasTrilinearRankAtMost
      (fun (a b c : Fin n → Fin (q + 2)) ↦
        ∏ i, trilinearTensorCoefficients F _ _ _ (coppersmithWinogradTensor F q hq)
          (a i) (b i) (c i)) ((q + 2) ^ n * (n * d + 1) ^ 2) :=
  borderRankPower (Cslib.CoppersmithWinogradBorderRankWanted.coppersmith_winograd_border_rank
    F q hq).1

end BorderRank

section Batching

open Finset

variable {F : Type u} [Field F] {A B C : Type} {q t s : ℕ}

private def independent (T : A → B → C → F) (t : ℕ) :
    Fin t × A → Fin t × B → Fin t × C → F :=
  fun a b c ↦ if a.1 = b.1 ∧ b.1 = c.1 then T a.2 b.2 c.2 else 0

private theorem batchedSum {T : A → B → C → F}
    (h : HasTrilinearRankAtMost (independent T t) (s * t)) :
    ∃ p : Fin s × Fin t → RankOneTrilinearTerm F (Fin t × A) (Fin t × B) (Fin t × C),
      ∀ a b c, independent T t a b c = ∑ i, (p i).eval a b c := by
  classical
  obtain ⟨l, hl, he⟩ := h
  let zero : RankOneTrilinearTerm F (Fin t × A) (Fin t × B) (Fin t × C) :=
    ⟨0, 0, 0⟩
  let l' := l ++ List.replicate (s * t - l.length) zero
  have hl' : l'.length = s * t := by
    simp only [l', List.length_append, List.length_replicate, Nat.add_sub_of_le hl]
  let e : (Fin s × Fin t) ≃ Fin l'.length :=
    finProdFinEquiv.trans (finCongr hl'.symm)
  refine ⟨fun i ↦ l'.get (e i), fun a b c ↦ ?_⟩
  rw [e.sum_comp (fun j ↦ (l'.get j).eval a b c), ← sumFromList, he]
  simp [l', zero, RankOneTrilinearTerm.eval]

private theorem diagonalContraction {J : Type} [Fintype J] {T : A → B → C → F}
    (p : J → RankOneTrilinearTerm F (Fin t × A) (Fin t × B) (Fin t × C))
    (hp : ∀ a b c, independent T t a b c = ∑ l, (p l).eval a b c)
    (x y z : Fin t → F) (a : A) (b : B) (c : C) :
    (∑ i, x i * y i * z i) * T a b c =
      ∑ l, (∑ i, (p l).left (i, a) * x i) * (∑ j, (p l).middle (j, b) * y j) *
        (∑ k, (p l).right (k, c) * z k) := by
  calc
    _ = ∑ i, ∑ j, ∑ k, independent T t (i, a) (j, b) (k, c) * (x i * y j * z k) := by
      simp [independent, ite_and, mul_comm, mul_sum]
    _ = ∑ l, ∑ i, ∑ j, ∑ k, (p l).eval (i, a) (j, b) (k, c) * (x i * y j * z k) := by
      simp only [hp, sum_mul]
      conv_lhs =>
        enter [2, i, 2, j]
        rw [sum_comm]
      conv_lhs =>
        enter [2, i]
        rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro l _
      have he (i j k : Fin t) :
          (p l).eval (i, a) (j, b) (k, c) * (x i * y j * z k) =
            ((p l).left (i, a) * x i) *
              (((p l).middle (j, b) * y j) * ((p l).right (k, c) * z k)) := by
        unfold RankOneTrilinearTerm.eval
        ring
      simp_rw [he, ← mul_sum, ← sum_mul]
      ring

private theorem batchPower {T : A → B → C → F} (ht : 0 < t)
    (h : HasTrilinearRankAtMost (independent T t) (s * t)) (d : ℕ) :
    HasTrilinearRankAtMost
      (fun (a : Fin d → A) (b : Fin d → B) (c : Fin d → C) ↦ ∏ i, T (a i) (b i) (c i))
      (s ^ d * t) := by
  classical
  obtain ⟨p, hp⟩ := batchedSum h
  suffices ∃ v : Fin (s ^ d) × Fin t →
      RankOneTrilinearTerm F (Fin d → A) (Fin d → B) (Fin d → C),
      ∀ a b c, (∏ i, T (a i) (b i) (c i)) = ∑ k, (v k).eval a b c by
    obtain ⟨v, hv⟩ := this
    simpa using rankFromSum v hv
  induction d with
  | zero =>
    let i : Fin t := ⟨0, ht⟩
    refine ⟨fun k ↦ ⟨fun _ ↦ if k.2 = i then 1 else 0, fun _ ↦ 1, fun _ ↦ 1⟩, ?_⟩
    intro a b c
    have hi : (∑ j : Fin t, if j = i then (1 : F) else 0) = 1 := by simp
    rw [Fintype.sum_prod_type]
    simp only [Fin.prod_univ_zero, RankOneTrilinearTerm.eval, mul_one, hi, sum_const,
      card_univ, Fintype.card_fin, pow_zero, one_nsmul]
  | succ d ih =>
    obtain ⟨v, hv⟩ := ih
    let e : Fin (s ^ (d + 1)) ≃ Fin (s ^ d) × Fin s :=
      (finCongr (pow_succ s d)).trans finProdFinEquiv.symm
    let v' (g : Fin (s ^ d) × (Fin s × Fin t)) :
        RankOneTrilinearTerm F (Fin (d + 1) → A) (Fin (d + 1) → B) (Fin (d + 1) → C) :=
      ⟨fun a ↦ ∑ i, (p g.2).left (i, a 0) * (v (g.1, i)).left (a ∘ Fin.succ),
        fun b ↦ ∑ i, (p g.2).middle (i, b 0) * (v (g.1, i)).middle (b ∘ Fin.succ),
        fun c ↦ ∑ i, (p g.2).right (i, c 0) * (v (g.1, i)).right (c ∘ Fin.succ)⟩
    let e' : (Fin (s ^ (d + 1)) × Fin t) ≃ (Fin (s ^ d) × (Fin s × Fin t)) :=
      (Equiv.prodCongr e (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
    refine ⟨v' ∘ e', fun a b c ↦ ?_⟩
    simp only [Function.comp_apply]
    rw [e'.sum_comp (fun j ↦ (v' j).eval a b c), Fin.prod_univ_succ, mul_comm, hv,
      Fintype.sum_prod_type, sum_mul, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    exact diagonalContraction p hp (fun i ↦ (v (j, i)).left (a ∘ Fin.succ))
        (fun i ↦ (v (j, i)).middle (b ∘ Fin.succ))
        (fun i ↦ (v (j, i)).right (c ∘ Fin.succ)) (a 0) (b 0) (c 0)

private theorem batchedSquareRank (ht : 0 < t)
    (h : HasTrilinearRankAtMost (independent (squareMatrixMultiplicationTensor F q) t) (s * t))
    (d : ℕ) : HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F (q ^ d)) (s ^ d * t) := by
  classical
  let e : Fin (q ^ d) ≃ (Fin d → Fin q) := Fintype.equivOfCardEq (by simp)
  let f (a : MatrixCoordinate (q ^ d) (q ^ d)) : Fin d → MatrixCoordinate q q :=
    fun i ↦ (e a.1 i, e a.2 i)
  obtain ⟨l, hl, hval⟩ := batchPower ht h d
  let term (r : RankOneTrilinearTerm F _ _ _) :
      RankOneTrilinearTerm F (MatrixCoordinate (q ^ d) (q ^ d)) _ _ :=
    ⟨r.left ∘ f, r.middle ∘ f, r.right ∘ f⟩
  refine ⟨l.map term, by simpa using hl, fun a b c ↦ ?_⟩
  rw [List.map_map]
  change _ = (l.map fun r ↦ r.eval (f a) (f b) (f c)).sum
  rw [← hval (f a) (f b) (f c)]
  have hEq (i j : Fin (q ^ d)) : i = j ↔ ∀ k, e i k = e j k :=
    ⟨fun h _ ↦ congrArg (fun l ↦ e l _) h, fun h ↦ e.injective (funext h)⟩
  simp only [squareMatrixMultiplicationTensor, matrixMultiplicationTensor, f]
  split
  next h =>
    simp [(hEq _ _).mp h.1, (hEq _ _).mp h.2.1, (hEq _ _).mp h.2.2]
  next h =>
    have hk : ∃ i, ¬(e a.2 i = e b.1 i ∧ e b.2 i = e c.1 i ∧ e c.2 i = e a.1 i) := by
      by_contra! hn
      exact h ⟨(hEq _ _).mpr fun i ↦ (hn i).1, (hEq _ _).mpr fun i ↦ (hn i).2.1,
        (hEq _ _).mpr fun i ↦ (hn i).2.2⟩
    obtain ⟨i, hi⟩ := hk
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

private theorem batchExponent {w : ℝ} (hq : 2 ≤ q) (hs : q ^ 2 < s) (ht : 0 < t)
    (hw : (s : ℝ) < (q : ℝ) ^ w)
    (h : HasTrilinearRankAtMost (independent (squareMatrixMultiplicationTensor F q) t) (s * t)) :
    squareMatrixMultiplicationCircuitExponent F ≤ ENNReal.ofReal w := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hs' : 0 < s := (Nat.zero_le _).trans_lt hs
  have hlog : Real.log (s : ℝ) < w * Real.log (q : ℝ) := by
    simpa only [Real.log_rpow (zero_lt_one.trans hq'), mul_comm] using
      Real.log_lt_log (by positivity : 0 < (s : ℝ)) hw
  let gap := w * Real.log (q : ℝ) - Real.log (s : ℝ)
  have hgap : 0 < gap := sub_pos.mpr hlog
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.log (t : ℝ) / gap)
  let d := n + 1
  have hd : 0 < d := Nat.succ_pos _
  have hmargin : Real.log (t : ℝ) < (d : ℝ) * gap := by
    apply (div_lt_iff₀ hgap).mp
    exact hn.trans (by simp [d])
  have hbase : 2 ≤ q ^ d := hq.trans (Nat.le_self_pow hd.ne' q)
  have hrank : (q ^ d) ^ 2 < s ^ d * t := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact (Nat.pow_lt_pow_left hs hd.ne').trans_le (Nat.le_mul_of_pos_right _ ht)
  refine (squareMatrixMultiplicationCircuitExponent_le_logb hbase hrank
    (batchedSquareRank ht h d)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.logb,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  apply (div_le_iff₀ (mul_pos (by positivity) (Real.log_pos hq'))).mpr
  dsimp only [gap] at hmargin
  linarith

end Batching

section Matching

open Finset

variable {I K : Type} [Fintype I] [Field K] [Fintype K]

private abbrev Edge (I K : Type) := Fin 3 → I → K

private def dot (w a : I → K) : K := ∑ i, a i * w i

open scoped Classical in
private theorem tieBound (a b : I → K) (h : a ≠ b) :
    #{w : I → K | dot w a = dot w b} * Fintype.card K ≤ Fintype.card (I → K) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by
    by_contra! h'
    exact h (funext h')
  let S : Finset (I → K) := {w | dot w a = dot w b}
  let f (p : S × K) : I → K := p.1.val + Pi.single j p.2
  have hash_add (w c : I → K) (t : K) :
      dot (w + Pi.single j t) c = dot w c + c j * t := by
    simp [dot, Pi.add_apply, Pi.single_apply, mul_add, sum_add_distrib, mul_ite, eq_comm]
  have hinj : Function.Injective f := by
    intro ⟨w, t⟩ ⟨v, u⟩ hv
    have hwa : dot w.val a = dot w.val b := (mem_filter.mp w.property).2
    have hva : dot v.val a = dot v.val b := (mem_filter.mp v.property).2
    have hA := congrArg (dot · a) hv
    have hB := congrArg (dot · b) hv
    change dot (w.val + Pi.single j t) a = dot (v.val + Pi.single j u) a at hA
    change dot (w.val + Pi.single j t) b = dot (v.val + Pi.single j u) b at hB
    rw [hash_add, hash_add, hwa, hva] at hA
    rw [hash_add, hash_add] at hB
    have hc : (a j - b j) * t = (a j - b j) * u := by
      linear_combination hA - hB
    have htu := mul_left_cancel₀ (sub_ne_zero.mpr hj) hc
    subst u
    exact Prod.ext (Subtype.ext (add_right_cancel hv)) rfl
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_coe] at hc
  exact hc

open scoped Classical in
private noncomputable def competitors (E : Finset (Edge I K)) (e : Edge I K) :
    Finset (Edge I K × Fin 3) :=
  (E ×ˢ univ).filter fun p ↦ (∃ j, p.1 j = e j) ∧ p.1 p.2 ≠ e p.2

open scoped Classical in
private noncomputable def safeWeights (E : Finset (Edge I K)) (e : Edge I K) :
    Finset (I → K) :=
  (competitors E e |>.biUnion fun p ↦ {w | dot w (p.1 p.2) = dot w (e p.2)})ᶜ

private theorem safeWeights_spec {E : Finset (Edge I K)} {e e' : Edge I K} {w : I → K}
    (hw : w ∈ safeWeights E e) (he' : e' ∈ E) (h : ∃ j, e' j = e j)
    (k : Fin 3) (hk : dot w (e' k) = dot w (e k)) : e' k = e k := by
  classical
  by_contra hn
  apply mem_compl.mp hw
  refine mem_biUnion.mpr ⟨(e', k), ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨he', mem_univ _⟩, h, hn⟩
  · exact mem_filter.mpr ⟨mem_univ _, hk⟩

open scoped Classical in
private theorem safeWeights_card {E : Finset (Edge I K)} {e : Edge I K}
    (h : 2 * (competitors E e).card ≤ Fintype.card K) :
    Fintype.card (I → K) ≤ 2 * (safeWeights E e).card := by
  classical
  let U := (competitors E e).biUnion fun p ↦
    ({w | dot w (p.1 p.2) = dot w (e p.2)} : Finset (I → K))
  have hU : U.card * Fintype.card K ≤ (competitors E e).card * Fintype.card (I → K) := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    calc
      _ ≤ ∑ _ ∈ competitors E e, Fintype.card (I → K) :=
        sum_le_sum fun p hp ↦ tieBound _ _ (mem_filter.mp hp).2.2
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hU' : 2 * U.card ≤ Fintype.card (I → K) := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := K))
    calc
      (2 * U.card) * Fintype.card K ≤
          (2 * (competitors E e).card) * Fintype.card (I → K) := by
        rw [mul_assoc, mul_assoc]
        exact Nat.mul_le_mul_left _ hU
      _ ≤ _ := by rw [mul_comm (Fintype.card (I → K))]; exact Nat.mul_le_mul_right _ h
  change Fintype.card (I → K) ≤ 2 * Uᶜ.card
  rw [card_compl]
  omega

private abbrev HashKey (I K : Type) := (I → K) × K × K

private def keyFor (e : Edge I K) (w : I → K) (d : K) : HashKey I K :=
  (w, d - dot w (e 0), d - dot w (e 1))

omit [Fintype K] in
private theorem dot_pair {e : Edge I K} {s : K}
    (h : ∀ i, e 0 i + e 1 i + e 2 i = s) (w : I → K) :
    dot w (e 0) + dot w (e 1) = dot w (fun i ↦ s - e 2 i) := by
  unfold dot
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← add_mul, eq_sub_of_add_eq (h i)]

omit [Fintype K] in
private theorem same_hash {e f : Edge I K} {s d d' : K}
    {w : I → K} {u v : K}
    (he : ∀ i, e 0 i + e 1 i + e 2 i = s) (hf : ∀ i, f 0 i + f 1 i + f 2 i = s)
    (hke : keyFor e w d = (w, u, v)) (hkf : keyFor f w d' = (w, u, v)) (hdd : d = d') :
    ∀ j, dot w (e j) = dot w (f j) := by
  have h0 : dot w (e 0) = dot w (f 0) := by
    have hu := congrArg (fun k : HashKey I K ↦ k.2.1) (hke.trans hkf.symm)
    change d - dot w (e 0) = d' - dot w (f 0) at hu
    rw [hdd] at hu
    exact sub_right_inj.mp hu
  have h1 : dot w (e 1) = dot w (f 1) := by
    have hv := congrArg (fun k : HashKey I K ↦ k.2.2) (hke.trans hkf.symm)
    change d - dot w (e 1) = d' - dot w (f 1) at hv
    rw [hdd] at hv
    exact sub_right_inj.mp hv
  have h2 : dot w (e 2) = dot w (f 2) := by
    have he' := dot_pair he w
    have hf' := dot_pair hf w
    simp only [dot, sub_mul, sum_sub_distrib] at he' hf' h0 h1 ⊢
    rw [h0, h1, hf'] at he'
    exact (sub_right_inj.mp he').symm
  intro j
  fin_cases j <;> assumption

private theorem inducedMatching (E E' : Finset (Edge I K)) (D : Finset K) {s : K} {t : ℕ}
    (hEE' : E' ⊆ E) (htight : ∀ e ∈ E, ∀ i, e 0 i + e 1 i + e 2 i = s)
    (hdeg : ∀ e ∈ E', 2 * (competitors E e).card ≤ Fintype.card K)
    (hD : ThreeAPFree (D : Set K))
    (ht : 2 * (Fintype.card K) ^ 2 * t ≤ E'.card * D.card) :
    ∃ f : Fin t → Edge I K, (∀ i, f i ∈ E') ∧
      ∀ g : Fin 3 → Fin t, (fun j ↦ f (g j) j) ∈ E → ∀ j, g j = g 0 := by
  classical
  let Draw := (Σ e : ↥E', ↥(safeWeights E e.val)) × ↥D
  let key (p : Draw) := keyFor p.1.1.val p.1.2.val p.2.val
  have hdraw : E'.card * (Fintype.card (I → K) * D.card) ≤ 2 * Fintype.card Draw := by
    dsimp [Draw]
    rw [Fintype.card_prod, Fintype.card_sigma]
    simp only [Fintype.card_coe]
    rw [← mul_assoc, ← mul_assoc]
    apply Nat.mul_le_mul_right
    rw [mul_sum]
    calc
      E'.card * Fintype.card (I → K) =
          ∑ _ : ↥E', Fintype.card (I → K) := by simp
      _ ≤ _ := sum_le_sum fun e _ ↦ safeWeights_card (hdeg _ e.property)
  have havg : Fintype.card (HashKey I K) * t ≤ Fintype.card Draw := by
    have hmul := Nat.mul_le_mul_left (Fintype.card (I → K)) ht
    simp only [Fintype.card_prod]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    exact (by simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using hmul :
      2 * (Fintype.card (I → K) * (Fintype.card K * Fintype.card K) * t) ≤
        E'.card * (Fintype.card (I → K) * D.card)).trans hdraw
  obtain ⟨k, -, hcard⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := (univ : Finset Draw)) (t := (univ : Finset (HashKey I K))) (f := key)
    (fun _ _ ↦ mem_univ _) univ_nonempty (by simpa using havg)
  let S : Finset Draw := {p | key p = k}
  let er : S ≃ Fin S.card := Fintype.equivOfCardEq (by simp)
  let a : Fin t ↪ S := (Fin.castLEEmb (show t ≤ S.card from hcard)).trans er.symm.toEmbedding
  let f (i : Fin t) : Edge I K := (a i).val.1.1.val
  let d (i : Fin t) : K := (a i).val.2.val
  have hk (i : Fin t) : key (a i).val = k := (mem_filter.mp (a i).property).2
  have hw (i : Fin t) : (a i).val.1.2.val = k.1 := congrArg Prod.fst (hk i)
  have hk' (i : Fin t) : keyFor (f i) k.1 (d i) = k := by
    simpa only [key, f, d, hw] using hk i
  have hsafe (i : Fin t) : k.1 ∈ safeWeights E (f i) := hw i ▸ (a i).val.1.2.property
  have hd (i : Fin t) : d i ∈ D := (a i).val.2.property
  have hf (i : Fin t) : f i ∈ E' := (a i).val.1.1.property
  refine ⟨f, hf, fun g hg j ↦ ?_⟩
  let e : Edge I K := fun j ↦ f (g j) j
  have hleft (i : Fin t) : dot k.1 (f i 0) + k.2.1 = d i := by
    have h := congrArg (fun q : HashKey I K ↦ q.2.1) (hk' i)
    change d i - dot k.1 (f i 0) = k.2.1 at h
    linear_combination -h
  have hmiddle (i : Fin t) : dot k.1 (f i 1) + k.2.2 = d i := by
    have h := congrArg (fun q : HashKey I K ↦ q.2.2) (hk' i)
    change d i - dot k.1 (f i 1) = k.2.2 at h
    linear_combination -h
  have hright (i : Fin t) :
      dot k.1 (fun x ↦ s - f i 2 x) + k.2.1 + k.2.2 = d i + d i := by
    rw [← dot_pair (htight _ (hEE' (hf i)))]
    linear_combination hleft i + hmiddle i
  have hap : d (g 0) + d (g 1) = d (g 2) + d (g 2) := by
    have h := dot_pair (htight e hg) k.1
    change dot k.1 (f (g 0) 0) + dot k.1 (f (g 1) 1) =
      dot k.1 (fun x ↦ s - f (g 2) 2 x) at h
    linear_combination h - hleft (g 0) - hmiddle (g 1) + hright (g 2)
  have ha := hD (hd (g 0)) (hd (g 2)) (hd (g 1)) hap
  have hb : d (g 1) = d (g 0) := by linear_combination hap - 2 * ha
  have hc (i : Fin 3) : d (g i) = d (g 0) := by
    fin_cases i
    exacts [rfl, hb, ha.symm]
  have he (i : Fin 3) : e = f (g i) := by
    have hkey : keyFor e k.1 (d (g 0)) = k := by
      have h0 : d (g 0) - dot k.1 (f (g 0) 0) = k.2.1 := by
        linear_combination -hleft (g 0)
      have h1 : d (g 0) - dot k.1 (f (g 1) 1) = k.2.2 := by
        linear_combination -hmiddle (g 1) - hb
      change (k.1, d (g 0) - dot k.1 (f (g 0) 0), d (g 0) - dot k.1 (f (g 1) 1)) = k
      rw [h0, h1]
    funext l
    exact safeWeights_spec (hsafe (g i)) hg ⟨i, rfl⟩ l
      (same_hash (htight _ hg) (htight _ (hEE' (hf (g i)))) hkey (hk' (g i)) (hc i).symm l)
  apply a.injective
  apply Subtype.ext
  refine Prod.ext ?_ (Subtype.ext (hc j))
  have ef : (a (g j)).val.1.1 = (a (g 0)).val.1.1 :=
    Subtype.ext ((he j).symm.trans (he 0))
  refine Sigma.ext ef ?_
  exact (Subtype.heq_iff_coe_eq (by intro x; rw [ef])).mpr ((hw (g j)).trans (hw (g 0)).symm)

omit [Field K] [Fintype K] in
open scoped Classical in
private theorem competitorDegree {E : Finset (Edge I K)} {e : Edge I K} {d : ℕ}
    (h : ∀ j : Fin 3, #(E.filter (fun p ↦ p j = e j)) ≤ d) :
    (competitors E e).card ≤ 9 * d := by
  classical
  let U (j : Fin 3) := (E.filter fun p ↦ p j = e j) ×ˢ (univ : Finset (Fin 3))
  have hsubset : competitors E e ⊆ univ.biUnion U := by
    intro p hp
    obtain ⟨hp, ⟨j, hj⟩, -⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨j, mem_univ j, mem_product.mpr
      ⟨mem_filter.mpr ⟨(mem_product.mp hp).1, hj⟩, mem_univ _⟩⟩
  refine ((card_le_card hsubset).trans card_biUnion_le).trans ?_
  calc
    ∑ j, (U j).card ≤ ∑ _ : Fin 3, d * 3 := by
      apply sum_le_sum
      intro j _
      simpa only [U, card_product, card_univ, Fintype.card_fin] using
        Nat.mul_le_mul_right 3 (h j)
    _ = _ := by simp; omega

private theorem progressionSet {p : ℕ} :
    ∃ D : Finset (ZMod p), ThreeAPFree (D : Set (ZMod p)) ∧
      D.card = rothNumberNat (p / 2) := by
  classical
  obtain ⟨S, hS, hc, ha⟩ := addRothNumber_spec (range (p / 2))
  have hlt (i : ℕ) (hi : i ∈ S) : i < p / 2 := mem_range.mp (hS hi)
  refine ⟨S.image (fun i : ℕ ↦ (i : ZMod p)), ?_, ?_⟩
  · intro a ha' b hb' c hc' he
    obtain ⟨a', haS, haeq⟩ := mem_image.mp ha'
    subst a
    obtain ⟨b', hbS, hbeq⟩ := mem_image.mp hb'
    subst b
    obtain ⟨c', hcS, hceq⟩ := mem_image.mp hc'
    subst c
    have h₁ : a' + c' < p := by
      have := hlt a' haS
      have := hlt c' hcS
      omega
    have h₂ : b' + b' < p := by have := hlt b' hbS; omega
    have he' : ((a' + c' : ℕ) : ZMod p) = ((b' + b' : ℕ) : ZMod p) := by
      push_cast
      exact he
    have e := congrArg ZMod.val he'
    rw [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] at e
    exact congrArg (fun i : ℕ ↦ (i : ZMod p)) (ha haS hbS hcS e)
  · rw [card_image_of_injOn, hc]
    · rfl
    · intro a ha' b hb' he
      have ea := ZMod.val_natCast_of_lt ((hlt a ha').trans_le (Nat.div_le_self _ _))
      have eb := ZMod.val_natCast_of_lt ((hlt b hb').trans_le (Nat.div_le_self _ _))
      exact ea.symm.trans ((congrArg ZMod.val he).trans eb)

open scoped Classical in
private theorem matchingFromDegree {k d l : ℕ} (E E' : Finset (Edge I (Fin k)))
    (hd : 0 < d) (hsub : E' ⊆ E)
    (hs : ∀ e ∈ E, ∀ i, (e 0 i).val + (e 1 i).val + (e 2 i).val = l)
    (hfiber : ∀ e ∈ E', ∀ j, (E.filter (fun f ↦ f j = e j)).card ≤ d) :
    ∃ p : ℕ, 18 * d + k < p ∧ p ≤ 2 * (18 * d + k) ∧ ∀ t : ℕ,
      2 * p ^ 2 * t ≤ E'.card * rothNumberNat (p / 2) →
      ∃ f : Fin t → Edge I (Fin k), (∀ i, f i ∈ E') ∧
        ∀ g : Fin 3 → Fin t, (fun j ↦ f (g j) j) ∈ E → ∀ j, g j = g 0 := by
  classical
  obtain ⟨p, hp, hpl, hpu⟩ := Nat.exists_prime_lt_and_le_two_mul (18 * d + k) (by positivity)
  let primeModulus : Fact p.Prime := ⟨hp⟩
  let lift (a : Fin k) : ZMod p := (a.val : ZMod p)
  have hlift : Function.Injective lift := by
    intro a b h
    apply Fin.ext
    have ha : a.val < p := by have := a.isLt; omega
    have hb : b.val < p := by have := b.isLt; omega
    simpa only [lift, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using
      congrArg ZMod.val h
  let liftWord (a : I → Fin k) : I → ZMod p := fun i ↦ lift (a i)
  have hword : Function.Injective liftWord :=
    fun a b h ↦ funext fun i ↦ hlift (congrFun h i)
  let emb : Edge I (Fin k) ↪ Edge I (ZMod p) :=
    ⟨fun e j ↦ liftWord (e j), fun a b h ↦ funext fun j ↦ hword (congrFun h j)⟩
  obtain ⟨D, hap, hD⟩ := progressionSet (p := p)
  refine ⟨p, hpl, by omega, fun t ht ↦ ?_⟩
  have htight (e : Edge I (ZMod p)) (he : e ∈ E.map emb) (i : I) :
      e 0 i + e 1 i + e 2 i = (l : ZMod p) := by
    obtain ⟨x, hx, rfl⟩ := mem_map.mp he
    change ((x 0 i).val : ZMod p) + (x 1 i).val + (x 2 i).val = (l : ZMod p)
    rw [← Nat.cast_add, ← Nat.cast_add, hs x hx i]
  have hdeg (e : Edge I (ZMod p)) (he : e ∈ E'.map emb) :
      2 * (competitors (E.map emb) e).card ≤ Fintype.card (ZMod p) := by
    obtain ⟨x, hx, rfl⟩ := mem_map.mp he
    have hbound : (competitors (E.map emb) (emb x)).card ≤ 9 * d := by
      apply competitorDegree
      intro j
      refine (card_le_card (t := (E.filter fun e ↦ e j = x j).map emb) ?_).trans ?_
      · intro e he
        simp only [mem_filter] at he
        obtain ⟨he, ha⟩ := he
        obtain ⟨f, hf, rfl⟩ := mem_map.mp he
        exact mem_map.mpr ⟨f, mem_filter.mpr ⟨hf, hword ha⟩, rfl⟩
      · simpa only [card_map] using hfiber x hx j
    rw [ZMod.card]
    omega
  obtain ⟨f, hf, hind⟩ := inducedMatching (E.map emb) (E'.map emb) D
    (map_subset_map.mpr hsub) htight hdeg hap (by simpa only [ZMod.card, card_map, hD] using ht)
  choose g hg using fun i ↦ mem_map.mp (hf i)
  refine ⟨g, fun i ↦ (hg i).1, fun a ha j ↦ hind a ?_ j⟩
  refine mem_map.mpr ⟨fun j ↦ g (a j) j, ha, ?_⟩
  funext j
  exact congrFun (hg (a j)).2 j

end Matching

section TypedMatching

open Finset MathlibExt.InformationTheory.MethodOfTypes

variable {α : Type} [Fintype α] [DecidableEq α] {n k : ℕ}

private def wordLabels (label : α → Fin 3 → Fin k) :
    (Fin n → α) → Edge (Fin n) (Fin k) :=
  fun w j i ↦ label (w i) j

open scoped Classical in
private noncomputable def wordsWithMarginals (label : α → Fin 3 → Fin k) (u : Fin n → α) :
    Finset (Fin n → α) :=
  univ.filter fun w ↦ ∀ j, seqType (wordLabels label w j) = seqType (wordLabels label u j)

omit [DecidableEq α] in
private theorem mem_wordsWithMarginals {label : α → Fin 3 → Fin k} {u w : Fin n → α} :
    w ∈ wordsWithMarginals label u ↔
      ∀ j, seqType (wordLabels label w j) = seqType (wordLabels label u j) := by
  classical
  simp [wordsWithMarginals]

private theorem typeClass_subset_marginals (label : α → Fin 3 → Fin k) (u : Fin n → α) :
    typeClass (seqType u) ⊆ wordsWithMarginals label u := by
  intro w hw
  obtain ⟨π, hπ⟩ := exists_perm_of_seqType_eq (mem_typeClass.mp hw)
  subst w
  exact mem_wordsWithMarginals.mpr fun j ↦ seqType_comp_perm (wordLabels label u j) π

private theorem marginal_card_le {label : α → Fin 3 → Fin k} {u : Fin n → α} (hn : n ≠ 0)
    (c : ℝ) (f : Fin 3 → Fin k → ℝ)
    (hf : ∀ a, empirical (seqType u) a = c * ∏ j, f j (label a j)) :
    (wordsWithMarginals label u).card ≤
      (n + 1) ^ Fintype.card α * (typeClass (seqType u)).card := by
  let s := seqType u
  let Q := empirical s
  have hprod (w : Fin n → α) :
      (∏ i, Q (w i)) = c ^ n * ∏ j, ∏ i, f j (wordLabels label w j i) := by
    simp only [Q, s, hf, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, wordLabels]
    rw [prod_comm]
  have hsame (w : Fin n → α) (hw : w ∈ wordsWithMarginals label u) :
      (∏ i, Q (w i)) = ∏ i, Q (u i) := by
    rw [hprod, hprod]
    congr 1
    apply prod_congr rfl
    intro j _
    obtain ⟨π, hπ⟩ := exists_perm_of_seqType_eq (mem_wordsWithMarginals.mp hw j)
    rw [← hπ]
    exact Equiv.prod_comp π (fun i ↦ f j (wordLabels label u j i))
  have hupper := iidProb_mono (empirical_nonneg s) (subset_univ (wordsWithMarginals label u))
  change iidProb Q (wordsWithMarginals label u) ≤ iidProb Q univ at hupper
  rw [iidProb_univ, sum_empirical hn, one_pow] at hupper
  have hmass : iidProb Q (wordsWithMarginals label u) =
      ((wordsWithMarginals label u).card : ℝ) *
        Real.exp (-(n : ℝ) * ∑ a, Real.negMulLog (empirical s a)) := by
    unfold iidProb
    rw [sum_congr rfl hsame, sum_const, nsmul_eq_mul, prod_apply_eq_prod_pow,
      prod_empirical_pow_count hn]
  rw [hmass, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hupper
  have hlow := exp_le_pow_mul_card_typeClass hn s
  exact_mod_cast hupper.trans hlow

-- Permuting coordinates moves any fiber of a marginal projection onto every
-- other fiber in that marginal type class.
omit [DecidableEq α] in
open scoped Classical in
private theorem degree_times_marginal {label : α → Fin 3 → Fin k} (u w : Fin n → α)
    (j : Fin 3) (hw : w ∈ wordsWithMarginals label u) :
    ((wordsWithMarginals label u).filter
        (fun v ↦ wordLabels label v j = wordLabels label w j)).card *
      (typeClass (seqType (wordLabels label u j))).card ≤ (wordsWithMarginals label u).card := by
  classical
  let E := wordsWithMarginals label u
  let A := E.filter fun v ↦ wordLabels label v j = wordLabels label w j
  let B := typeClass (seqType (wordLabels label u j))
  have ht (b : B) : seqType b.val = seqType (wordLabels label w j) :=
    (mem_typeClass.mp b.property).trans (mem_wordsWithMarginals.mp hw j).symm
  choose σ hσ using fun b : B ↦ exists_perm_of_seqType_eq (ht b)
  have hm (a : A) (b : B) : a.val ∘ σ b ∈ E := by
    apply mem_wordsWithMarginals.mpr
    intro i
    exact (seqType_comp_perm (wordLabels label a.val i) (σ b)).trans
      (mem_wordsWithMarginals.mp (mem_filter.mp a.property).1 i)
  let transport (p : A × B) : E := ⟨p.1.val ∘ σ p.2, hm p.1 p.2⟩
  have hproj (a : A) (b : B) : wordLabels label (transport (a, b)).val j = b.val := by
    change wordLabels label a.val j ∘ σ b = b.val
    rw [(mem_filter.mp a.property).2, hσ]
  have hinj : Function.Injective transport := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have he := congrArg (fun e : E ↦ wordLabels label e.val j) h
    rw [hproj, hproj] at he
    have hb : b = b' := Subtype.ext he
    subst b'
    refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) rfl
    have hi := congrFun (congrArg Subtype.val h) ((σ b).symm i)
    simpa only [transport, Function.comp_apply, Equiv.apply_symm_apply] using hi
  simpa only [Fintype.card_prod, Fintype.card_coe, A, B, E] using
    Fintype.card_le_of_injective transport hinj

private theorem typedMatching {label : α → Fin 3 → Fin k} {l v : ℕ}
    (hlabel : Function.Injective label)
    (htight : ∀ a, (label a 0).val + (label a 1).val + (label a 2).val = l)
    (u : Fin n → α) (hn : n ≠ 0) (hv : 0 < v)
    (hv' : ∀ j, v ≤ (typeClass (seqType (wordLabels label u j))).card)
    (c : ℝ) (f : Fin 3 → Fin k → ℝ)
    (hf : ∀ a, empirical (seqType u) a = c * ∏ j, f j (label a j)) :
    ∃ d p : ℕ, 0 < d ∧ d ≤ Fintype.card α ^ n ∧ 18 * d + k < p ∧ p ≤ 2 * (18 * d + k) ∧
      d * v ≤ (n + 1) ^ Fintype.card α * (typeClass (seqType u)).card ∧ ∀ t : ℕ,
      2 * p ^ 2 * t ≤ (typeClass (seqType u)).card * rothNumberNat (p / 2) →
      ∃ g : Fin t → Fin n → α, (∀ i, seqType (g i) = seqType u) ∧
        ∀ (r : Fin 3 → Fin t) (w : Fin n → α),
          (∀ j, wordLabels label w j = wordLabels label (g (r j)) j) →
            ∀ j, r j = r 0 := by
  classical
  let W := wordsWithMarginals label u
  let T := typeClass (seqType u)
  let embed : (Fin n → α) ↪ Edge (Fin n) (Fin k) :=
    ⟨wordLabels label, fun a b h ↦ funext fun i ↦ hlabel
      (funext fun j ↦ congrFun (congrFun h j) i)⟩
  let d := W.card / v
  have hd (w : Fin n → α) (hw : w ∈ W) (j : Fin 3) :
      (W.filter (fun q ↦ wordLabels label q j = wordLabels label w j)).card ≤ d := by
    apply (Nat.le_div_iff_mul_le hv).mpr
    exact (Nat.mul_le_mul_left _ (hv' j)).trans (degree_times_marginal u w j hw)
  have hu : u ∈ W := mem_wordsWithMarginals.mpr fun _ ↦ rfl
  have huf : u ∈ W.filter (fun q ↦ wordLabels label q 0 = wordLabels label u 0) :=
    mem_filter.mpr ⟨hu, rfl⟩
  have hdpos : 0 < d := (card_pos.mpr ⟨u, huf⟩).trans_le (hd u hu 0)
  have hsub : T.map embed ⊆ W.map embed :=
    map_subset_map.mpr (typeClass_subset_marginals label u)
  have hfiber (e : Edge (Fin n) (Fin k)) (he : e ∈ T.map embed) (j : Fin 3) :
      ((W.map embed).filter fun q ↦ q j = e j).card ≤ d := by
    obtain ⟨w, hw, rfl⟩ := mem_map.mp he
    have hmap : ((W.map embed).filter fun q ↦ q j = embed w j) =
        (W.filter fun q ↦ wordLabels label q j = wordLabels label w j).map embed := by
      ext q
      simp only [mem_filter, mem_map]
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, he⟩
        exact ⟨z, ⟨hz, he⟩, rfl⟩
      · rintro ⟨z, ⟨hz, he⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, he⟩
    exact ((congrArg Finset.card hmap).trans (card_map _)).le.trans
      (hd w (typeClass_subset_marginals label u hw) j)
  obtain ⟨p, hp, hp', hex⟩ := matchingFromDegree _ _ hdpos hsub (l := l)
    (fun e he i ↦ by
      obtain ⟨w, _, rfl⟩ := mem_map.mp he
      exact htight (w i)) hfiber
  have hdmax : d ≤ Fintype.card α ^ n := (Nat.div_le_self _ _).trans
    (by simpa only [Fintype.card_fun, Fintype.card_fin] using W.card_le_univ)
  refine ⟨d, p, hdpos, hdmax, hp, hp',
    (Nat.div_mul_le_self _ _).trans (marginal_card_le hn c f hf), fun t ht ↦ ?_⟩
  obtain ⟨g, hg, h⟩ := hex t (by simpa only [card_map] using ht)
  choose g' hg' using fun i ↦ mem_map.mp (hg i)
  refine ⟨g', fun i ↦ mem_typeClass.mp (hg' i).1, fun r w hw j ↦ h r ?_ j⟩
  refine mem_map.mpr ⟨w, mem_wordsWithMarginals.mpr fun i ↦ ?_, funext fun i ↦ ?_⟩
  · rw [hw i]
    exact mem_wordsWithMarginals.mp (typeClass_subset_marginals label u (hg' (r i)).1) i
  · exact (hw i).trans (congrFun (hg' (r i)).2 i)

private theorem matchCount {p d v P S C : ℕ}
    (hp : 3 ≤ p) (hp' : p ≤ C * d) (h : d * v ≤ P * S) :
    ∃ t : ℕ, 2 * p ^ 2 * t ≤ S * rothNumberNat (p / 2) ∧
      (v : ℝ) * Real.exp (-4 * √(Real.log p)) ≤ (6 : ℝ) * C * P * ((t : ℝ) + 1) := by
  let r := rothNumberNat (p / 2)
  let a := S * r
  let b := 2 * p ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  let t := a / b
  refine ⟨t, Nat.mul_div_le _ _, ?_⟩
  have hNat : a < b * (t + 1) := by
    have h₁ := Nat.mod_lt a hb
    have h₂ := Nat.mod_add_div a b
    rw [Nat.mul_succ]
    dsimp only [t]
    omega
  have hpR : (0 : ℝ) < p := by positivity
  have hpc : (p : ℝ) ≤ C * d := by exact_mod_cast hp'
  have hdv : (d : ℝ) * v ≤ P * S := by exact_mod_cast h
  have hPr : (p : ℝ) * v ≤ (C : ℝ) * P * S := by
    calc
      _ ≤ ((C : ℝ) * d) * v := mul_le_mul_of_nonneg_right hpc (by positivity)
      _ = (C : ℝ) * ((d : ℝ) * v) := by ring
      _ ≤ (C : ℝ) * ((P : ℝ) * S) := mul_le_mul_of_nonneg_left hdv (by positivity)
      _ = _ := by ring
  have hhalf : 0 < p / 2 := by omega
  have hm : (p : ℝ) ≤ 3 * ((p / 2 : ℕ) : ℝ) := by exact_mod_cast (show p ≤ 3 * (p / 2) by omega)
  have hl : Real.log ((p / 2 : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self p 2)
  have he : Real.exp (-4 * √(Real.log p)) ≤
      Real.exp (-4 * √(Real.log ((p / 2 : ℕ) : ℝ))) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hl) (by norm_num))
  have hpow : (p : ℝ) * Real.exp (-4 * √(Real.log p)) ≤ 3 * (r : ℝ) := by
    calc
      _ ≤ (3 * ((p / 2 : ℕ) : ℝ)) * Real.exp (-4 * √(Real.log ((p / 2 : ℕ) : ℝ))) :=
        mul_le_mul hm he (by positivity) (by positivity)
      _ = 3 * (((p / 2 : ℕ) : ℝ) * Real.exp (-4 * √(Real.log ((p / 2 : ℕ) : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left Behrend.roth_lower_bound (by norm_num)
  have hreal : (S : ℝ) * r ≤ 2 * (p : ℝ) ^ 2 * ((t : ℝ) + 1) := by
    exact_mod_cast hNat.le
  apply le_of_mul_le_mul_right _ (pow_pos hpR 2)
  calc
    _ = ((p : ℝ) * v) * (p * Real.exp (-4 * √(Real.log p))) := by ring
    _ ≤ ((C : ℝ) * P * S) * (3 * (r : ℝ)) :=
      mul_le_mul hPr hpow (by positivity) (by positivity)
    _ = (3 * (C : ℝ) * P) * ((S : ℝ) * r) := by ring
    _ ≤ (3 * (C : ℝ) * P) * (2 * (p : ℝ) ^ 2 * ((t : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = _ := by ring

private theorem exists_histogram (h : α → ℕ) (hl : ∑ a, h a = n) :
    ∃ u : Fin n → α, ∀ a, (seqType u : Multiset α).count a = h a := by
  let s : Multiset α := ∑ a, Multiset.replicate (h a) a
  have hs : s.card = n := by
    change Multiset.cardHom s = n
    rw [map_sum]
    simpa [s] using hl
  obtain ⟨u, hu⟩ := exists_seqType_eq (⟨s, hs⟩ : Sym α n)
  refine ⟨u, fun a ↦ ?_⟩
  rw [hu]
  change (Multiset.countAddMonoidHom a) s = h a
  simp [s, Multiset.count_replicate, eq_comm]

private theorem typedMatchingGrowth {label : α → Fin 3 → Fin k} {l : ℕ}
    (hlabel : Function.Injective label)
    (htight : ∀ a, (label a 0).val + (label a 1).val + (label a 2).val = l)
    (u : Fin n → α) (hn : n ≠ 0) (H c : ℝ) (f : Fin 3 → Fin k → ℝ)
    (hH : ∀ j, H ≤ ∑ z, Real.negMulLog (empirical (seqType (wordLabels label u j)) z))
    (hf : ∀ a, empirical (seqType u) a = c * ∏ j, f j (label a j)) :
    ∃ t : ℕ, ∃ g : Fin t → Fin n → α, (∀ i, seqType (g i) = seqType u) ∧
      (∀ (r : Fin 3 → Fin t) (w : Fin n → α),
        (∀ j, wordLabels label w j = wordLabels label (g (r j)) j) → ∀ j, r j = r 0) ∧
      Real.exp ((n : ℝ) * H - 4 * √(Real.log ((36 + 2 * k) * (Fintype.card α : ℝ) ^ n))) ≤
        (6 : ℝ) * (36 + 2 * k) * ((n : ℝ) + 1) ^ (Fintype.card α + k) * ((t : ℝ) + 1) := by
  let V (j : Fin 3) := (typeClass (seqType (wordLabels label u j))).card
  let v := min (V 0) (min (V 1) (V 2))
  have hV (j : Fin 3) : 0 < V j :=
    card_pos.mpr ⟨wordLabels label u j, mem_typeClass.mpr rfl⟩
  have hv : 0 < v := lt_min (hV _) (lt_min (hV _) (hV _))
  have hv' (j : Fin 3) : v ≤ V j := by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨d, p, hd, hdmax, hp, hp', hbound, hfit⟩ :=
    typedMatching hlabel htight u hn hv hv' c f hf
  have hpC : p ≤ (36 + 2 * k) * d := by
    calc
      _ ≤ 2 * (18 * d + k) := hp'
      _ ≤ 2 * (18 * d + k * d) := by
        gcongr
        exact Nat.le_mul_of_pos_right _ hd
      _ = _ := by ring
  obtain ⟨t, ht, hlow⟩ := matchCount (by omega : 3 ≤ p) hpC hbound
  obtain ⟨g, hg, hsep⟩ := hfit t ht
  refine ⟨t, g, hg, hsep, ?_⟩
  have hVlower (j : Fin 3) : Real.exp ((n : ℝ) * H) ≤ ((n : ℝ) + 1) ^ k * V j := by
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hH j) (by positivity))).trans ?_
    simpa only [V, Fintype.card_fin] using
      exp_le_pow_mul_card_typeClass hn (seqType (wordLabels label u j))
  have hvLow : Real.exp ((n : ℝ) * H) ≤ ((n : ℝ) + 1) ^ k * v := by
    have hkpos : 0 ≤ ((n : ℝ) + 1) ^ k := by positivity
    simpa only [v, Nat.cast_min, mul_min_of_nonneg _ _ hkpos, le_min_iff] using
      And.intro (hVlower 0) (And.intro (hVlower 1) (hVlower 2))
  have hpN : (p : ℝ) ≤ (36 + 2 * k) * (Fintype.card α : ℝ) ^ n := by
    exact_mod_cast hpC.trans (Nat.mul_le_mul_left _ hdmax)
  have hlog := Real.log_le_log (by exact_mod_cast (show 0 < p by omega) : 0 < (p : ℝ)) hpN
  have herr : Real.exp (-4 * √(Real.log ((36 + 2 * k) * (Fintype.card α : ℝ) ^ n))) ≤
      Real.exp (-4 * √(Real.log (p : ℝ))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hlog) (by norm_num))
  rw [sub_eq_add_neg, ← neg_mul, Real.exp_add]
  calc
    _ ≤ (((n : ℝ) + 1) ^ k * v) * Real.exp (-4 * √(Real.log (p : ℝ))) :=
      mul_le_mul hvLow herr (by positivity) (by positivity)
    _ = ((n : ℝ) + 1) ^ k * ((v : ℝ) * Real.exp (-4 * √(Real.log (p : ℝ)))) := by ring
    _ ≤ ((n : ℝ) + 1) ^ k * ((6 : ℝ) * (36 + 2 * k) * ((n : ℝ) + 1) ^
          Fintype.card α * ((t : ℝ) + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hlow
    _ = _ := by rw [pow_add]; ring

end TypedMatching

section Constituents

variable (F : Type u) [Field F]

private abbrev CWLetter := Fin 8

private def middleLetter (i : Fin 6) : CWLetter := i.castSucc.succ

private def grade (i : CWLetter) : ℕ :=
  if i = 0 then 0 else if i = Fin.last 7 then 2 else 1

private noncomputable def cwEntry (a b c : CWLetter) : F :=
  trilinearTensorCoefficients F _ _ _ (coppersmithWinogradTensor F 6 (by decide)) a b c

private noncomputable def cwSquare (a b c : CWLetter × CWLetter) : F :=
  cwEntry F a.1 b.1 c.1 * cwEntry F a.2 b.2 c.2

private theorem grade_middle {i : CWLetter} (h₀ : 0 < i.val) (h₁ : i.val ≤ 6) :
    grade i = 1 := by
  have h : i ≠ 0 := by intro e; simp [e] at h₀
  have h' : i ≠ Fin.last 7 := by intro e; simp [e] at h₁
  rw [grade, ite_eq_right h, ite_eq_right h']

private theorem cwEntry_support (a b c : CWLetter) (h : cwEntry F a b c ≠ 0) :
    grade a + grade b + grade c = 2 := by
  by_contra h'
  apply h
  unfold cwEntry
  rw [coppersmithWinogradTensor_coefficients]
  have gz : grade 0 = 0 := rfl
  have e₁ : ¬(a = 0 ∧ b = c ∧ 0 < b.val ∧ b.val ≤ 6) := by
    rintro ⟨ha, hb, hpos, hle⟩
    exact h' (by simp only [ha, ← hb, gz, grade_middle hpos hle])
  have e₂ : ¬(b = 0 ∧ a = c ∧ 0 < a.val ∧ a.val ≤ 6) := by
    rintro ⟨hb, ha, hpos, hle⟩
    exact h' (by simp only [hb, ← ha, gz, grade_middle hpos hle])
  have e₃ : ¬(c = 0 ∧ a = b ∧ 0 < a.val ∧ a.val ≤ 6) := by
    rintro ⟨hc, ha, hpos, hle⟩
    exact h' (by simp only [hc, ← ha, gz, grade_middle hpos hle])
  have e₄ : ¬(a = 0 ∧ b = 0 ∧ c = Fin.last 7) := by
    rintro ⟨ha, hb, hc⟩
    exact h' (by rw [ha, hb, hc]; decide)
  have e₅ : ¬(a = 0 ∧ b = Fin.last 7 ∧ c = 0) := by
    rintro ⟨ha, hb, hc⟩
    exact h' (by rw [ha, hb, hc]; decide)
  have e₆ : ¬(a = Fin.last 7 ∧ b = 0 ∧ c = 0) := by
    rintro ⟨ha, hb, hc⟩
    exact h' (by rw [ha, hb, hc]; decide)
  simp only [e₁, e₂, e₃, e₄, e₅, e₆, ite_false, add_zero]

private theorem cwSquare_support (a b c : CWLetter × CWLetter) (h : cwSquare F a b c ≠ 0) :
    (grade a.1 + grade a.2) + (grade b.1 + grade b.2) + (grade c.1 + grade c.2) = 4 := by
  have h₁ := cwEntry_support F a.1 b.1 c.1 (left_ne_zero_of_mul h)
  have h₂ := cwEntry_support F a.2 b.2 c.2 (right_ne_zero_of_mul h)
  omega

-- The degree-(3,1,0) constituent is a dot product on two copies of Fin 6.
private def slot3 (a : Bool × Fin 6) : CWLetter × CWLetter :=
  if a.1 then (Fin.last 7, middleLetter a.2) else (middleLetter a.2, Fin.last 7)

private def slot1 (a : Bool × Fin 6) : CWLetter × CWLetter :=
  if a.1 then (0, middleLetter a.2) else (middleLetter a.2, 0)

private def mixedCenter (s : Fin 3) (i j : Fin 6) : CWLetter × CWLetter :=
  if s = 0 then (Fin.last 7, 0) else
    if s = 2 then (0, Fin.last 7) else (middleLetter i, middleLetter j)

private def mixedSide (b : Bool) (i : Fin 6) : CWLetter × CWLetter :=
  if b then (0, middleLetter i) else (middleLetter i, 0)

end Constituents

section NumericalBound

open Real

private noncomputable def logPartial (x : ℝ) : ℝ :=
  -(∑ i ∈ Finset.range 32, (1 - x) ^ (i + 1) / (i + 1))

private theorem logPartial_error {x : ℝ} (h₁ : 1 / 2 ≤ x) (h₂ : x ≤ 1) :
    |log x - logPartial x| ≤ 1 / 4294967296 := by
  have hn : 0 ≤ 1 - x := sub_nonneg.mpr h₂
  have ha : |1 - x| < 1 := by rw [abs_of_nonneg hn]; linarith
  have h := abs_log_sub_add_sum_range_le ha 32
  have hx : 1 - (1 - x) = x := by ring
  simp only [hx, abs_of_nonneg hn] at h
  unfold logPartial
  rw [sub_neg_eq_add, add_comm]
  refine h.trans ?_
  calc
    _ ≤ (1 / 2 : ℝ) ^ 33 / (1 / 2) := by
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hn (by linarith) _) (by norm_num) h₁
    _ = _ := by norm_num

private theorem log_upper {x u : ℝ} (hx : 1 / 2 ≤ x) (hx' : x ≤ 1)
    (h : logPartial x + 1 / 4294967296 ≤ u) : log x ≤ u := by
  have he := (abs_le.mp (logPartial_error hx hx')).2
  linarith

private theorem log_lower {x l : ℝ} (hx : 1 / 2 ≤ x) (hx' : x ≤ 1)
    (h : l ≤ logPartial x - 1 / 4294967296) : l ≤ log x := by
  have he := (abs_le.mp (logPartial_error hx hx')).1
  linarith

private theorem log_scaled (x : ℝ) (hx : 0 < x) (k : ℕ) :
    log (x * 2 ^ k) = log x + (k : ℝ) * log 2 := by
  rw [log_mul hx.ne' (by positivity), log_pow]

-- The marginal histogram has length 3000000. The three inner colors have
-- counts 13784, 972432 and 13784 per million coordinates of a mixed block.
set_option maxHeartbeats 4000000 in
-- The Taylor certificates normalize rational powers at each of nine arguments.
private theorem entropy_margin :
    6 * log 2 + 9 / 100000000 <
      -(384066 / 3000000 * log (384066 / 3000000) +
        1308304 / 3000000 * log (1308304 / 3000000) +
        1231892 / 3000000 * log (1231892 / 3000000) +
        75040 / 3000000 * log (75040 / 3000000) +
        698 / 3000000 * log (698 / 3000000)) +
      616632 / 3000000 *
        (2 * log 2 - 2 * (13784 / 1000000) * log (13784 / 1000000) -
          972432 / 1000000 * log (972432 / 1000000)) +
      (2375477 / 1000000) *
        (75040 / 3000000 * log 12 + 307630 / 3000000 * log 38 +
          616632 / 3000000 * (1 + 972432 / 1000000) * log 6) := by
  have h₀ : log (64011 / 125000) ≤ (-0.669258793 : ℝ) := by
    apply log_upper (by norm_num) (by norm_num)
    norm_num [logPartial, Finset.sum_range_succ]
  have h₀s := log_scaled (384066 / 3000000) (by norm_num) 2
  norm_num at h₀s
  have h₁ : log (81769 / 93750) ≤ (-0.136733465 : ℝ) := by
    apply log_upper (by norm_num) (by norm_num)
    norm_num [logPartial, Finset.sum_range_succ]
  have h₁s := log_scaled (1308304 / 3000000) (by norm_num) 1
  norm_num at h₁s
  have h₂ : log (307973 / 375000) ≤ (-0.196913908 : ℝ) := by
    apply log_upper (by norm_num) (by norm_num)
    norm_num [logPartial, Finset.sum_range_succ]
  have h₂s := log_scaled (1231892 / 3000000) (by norm_num) 1
  norm_num at h₂s
  have h₃ : log (7504 / 9375) ≤ (-0.222610359 : ℝ) := by
    apply log_upper (by norm_num) (by norm_num)
    norm_num [logPartial, Finset.sum_range_succ]
  have h₃s := log_scaled (75040 / 3000000) (by norm_num) 5
  norm_num at h₃s
  have h₄ : log (44672 / 46875) ≤ (-0.048137576 : ℝ) := by
    apply log_upper (by norm_num) (by norm_num)
    norm_num [logPartial, Finset.sum_range_succ]
  have h₄s := log_scaled (698 / 3000000) (by norm_num) 12
  norm_num at h₄s
  have hdiag : log (13784 / 15625) ≤ (-0.125363696 : ℝ) := by
    apply log_upper (by norm_num) (by norm_num)
    norm_num [logPartial, Finset.sum_range_succ]
  have hdiags := log_scaled (13784 / 1000000) (by norm_num) 6
  norm_num at hdiags
  have hoff : log (60777 / 62500) ≤ (-0.027955128 : ℝ) := by
    apply log_upper (by norm_num) (by norm_num)
    norm_num [logPartial, Finset.sum_range_succ]
  have h₆ : (-0.287682073 : ℝ) ≤ log (3 / 4) := by
    apply log_lower (by norm_num) (by norm_num)
    norm_num [logPartial, Finset.sum_range_succ]
  have h₆s := log_scaled (3 / 4) (by norm_num) 3
  norm_num at h₆s
  have h₁₂s := log_scaled (3 / 4) (by norm_num) 4
  norm_num at h₁₂s
  have h₃₈ : (-0.521296924 : ℝ) ≤ log (19 / 32) := by
    apply log_lower (by norm_num) (by norm_num)
    norm_num [logPartial, Finset.sum_range_succ]
  have h₃₈s := log_scaled (19 / 32) (by norm_num) 6
  norm_num at h₃₈s
  linarith only [h₀, h₁, h₂, h₃, h₄, hdiag, hoff, h₆, h₃₈,
    h₀s, h₁s, h₂s, h₃s, h₄s, hdiags, h₆s, h₁₂s, h₃₈s, log_two_gt_d9, log_two_lt_d9]

end NumericalBound

section Blocks

private abbrev OuterLetter := Fin 12 ⊕ Fin 3
private abbrev InnerLetter := Fin 3 → Fin 4
private abbrev Block := Fin 12 ⊕ (Fin 3 × Fin 4)

private def outerLabel : OuterLetter → Fin 3 → Fin 5
  | .inl a => ![![4,0,0], ![0,4,0], ![0,0,4], ![3,1,0], ![3,0,1], ![1,3,0],
      ![1,0,3], ![0,3,1], ![0,1,3], ![0,2,2], ![2,0,2], ![2,2,0]] a
  | .inr r => fun j ↦ if j = r then 2 else 1

private theorem outerLabel_inj : Function.Injective outerLabel := by decide

private theorem outerLabel_sum (a : OuterLetter) :
    (outerLabel a 0).val + (outerLabel a 1).val + (outerLabel a 2).val = 4 := by
  revert a
  decide

private theorem outerLabel_exists (a b c : Fin 5) (h : a.val + b.val + c.val = 4) :
    ∃ x : OuterLetter, outerLabel x 0 = a ∧ outerLabel x 1 = b ∧ outerLabel x 2 = c := by
  revert a b c
  decide

private def innerDigit (r : Fin 3) (a : Fin 4) (j : Fin 3) : Fin 3 :=
  if j = r then ⟨2 - a.val / 2 - a.val % 2, by omega⟩
  else if j = r + 1 then ⟨a.val / 2, by omega⟩ else ⟨a.val % 2, by omega⟩

private def innerLabel (a : InnerLetter) (j : Fin 3) : Fin 27 :=
  ⟨(innerDigit 0 (a 0) j).val + 3 * (innerDigit 1 (a 1) j).val +
    9 * (innerDigit 2 (a 2) j).val, by omega⟩

private theorem innerLabel_inj : Function.Injective innerLabel := by
  intro a b h
  have hd (j r : Fin 3) : innerDigit r (a r) j = innerDigit r (b r) j := by
    have hj := congrArg Fin.val (congrFun h j)
    change (innerDigit 0 (a 0) j).val + 3 * (innerDigit 1 (a 1) j).val +
      9 * (innerDigit 2 (a 2) j).val = (innerDigit 0 (b 0) j).val +
      3 * (innerDigit 1 (b 1) j).val + 9 * (innerDigit 2 (b 2) j).val at hj
    have h0 := (innerDigit 0 (a 0) j).isLt
    have h1 := (innerDigit 1 (a 1) j).isLt
    have h2 := (innerDigit 2 (a 2) j).isLt
    have h3 := (innerDigit 0 (b 0) j).isLt
    have h4 := (innerDigit 1 (b 1) j).isLt
    have h5 := (innerDigit 2 (b 2) j).isLt
    have e0 : (innerDigit 0 (a 0) j).val = (innerDigit 0 (b 0) j).val := by omega
    have e1 : (innerDigit 1 (a 1) j).val = (innerDigit 1 (b 1) j).val := by omega
    have e2 : (innerDigit 2 (a 2) j).val = (innerDigit 2 (b 2) j).val := by omega
    fin_cases r
    · exact Fin.ext e0
    · exact Fin.ext e1
    · exact Fin.ext e2
  have hinj (r : Fin 3) : Function.Injective (innerDigit r) := by
    revert r
    decide
  exact funext fun r ↦ hinj r (funext fun j ↦ hd j r)

private theorem innerLabel_sum (a : InnerLetter) :
    (innerLabel a 0).val + (innerLabel a 1).val + (innerLabel a 2).val = 26 := by
  have h (r : Fin 3) (b : Fin 4) :
      (innerDigit r b 0).val + (innerDigit r b 1).val + (innerDigit r b 2).val = 2 := by
    revert r b
    decide
  have h0 := h 0 (a 0)
  have h1 := h 1 (a 1)
  have h2 := h 2 (a 2)
  change
    ((innerDigit 0 (a 0) 0).val + 3 * (innerDigit 1 (a 1) 0).val +
      9 * (innerDigit 2 (a 2) 0).val) +
    ((innerDigit 0 (a 0) 1).val + 3 * (innerDigit 1 (a 1) 1).val +
      9 * (innerDigit 2 (a 2) 1).val) +
    ((innerDigit 0 (a 0) 2).val + 3 * (innerDigit 1 (a 1) 2).val +
      9 * (innerDigit 2 (a 2) 2).val) = 26
  omega

private theorem innerDigit_exists (r : Fin 3) (a b c : Fin 3)
    (h : a.val + b.val + c.val = 2)
    (hsmall : ∀ j : Fin 3, j ≠ r → (![a,b,c] j).val ≤ 1) :
    ∃ x : Fin 4, innerDigit r x 0 = a ∧ innerDigit r x 1 = b ∧ innerDigit r x 2 = c := by
  revert r a b c
  decide

private def blockDim : Block → Fin 3 → ℕ
  | .inl a => fun j ↦
      let x := (outerLabel (.inl a) j).val
      let y := (outerLabel (.inl a) (j + 1)).val
      if x = 2 ∧ y = 2 then 38
      else if (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) then 12 else 1
  | .inr (r, a) => fun j ↦ if (j = r + 1) ↔ (a = 1 ∨ a = 2) then 1 else 6

private def doubleSlot (n : ℕ) (flip : Bool) : CWLetter × CWLetter :=
  if n < 36 then (middleLetter (Fin.ofNat 6 (n / 6)), middleLetter (Fin.ofNat 6 n))
  else if (n = 36) != flip then (0, 7) else (7, 0)

private def blockSlot (a : Block) (j : Fin 3) (x : Fin (blockDim a (j - 1)))
    (y : Fin (blockDim a j)) : CWLetter × CWLetter :=
  match a with
  | .inl a =>
    let z := outerLabel (.inl a) j
    let ahead := (outerLabel (.inl a) (j + 1)).val + z.val = 4 ∧
      (outerLabel (.inl a) (j + 1)).val ≠ 0
    let i := if ahead then y.val else x.val
    if z = 4 then (7, 7) else if z = 0 then (0, 0) else
    if z = 2 then doubleSlot i (!decide ahead) else
    if z = 3 then slot3 (decide (6 ≤ i), Fin.ofNat 6 i)
    else slot1 (decide (6 ≤ i), Fin.ofNat 6 i)
  | .inr (r, a) =>
    let b := decide (a.val / 2 = 1)
    let c := decide (a.val % 2 = 1)
    if j = r then
      mixedCenter (innerDigit r a r)
        (Fin.ofNat 6 (if b then x.val else y.val))
        (Fin.ofNat 6 (if b then y.val else x.val))
    else if j = r + 1 then
      mixedSide b (Fin.ofNat 6 (if b = c then y.val else x.val))
    else mixedSide c (Fin.ofNat 6 (if b = c then x.val else y.val))

private def blockOuter : Block → OuterLetter
  | .inl a => .inl a
  | .inr (r, _) => .inr r

private theorem blockSlot_grade (a : Block) (j : Fin 3)
    (x : Fin (blockDim a (j - 1))) (y : Fin (blockDim a j)) :
    grade (blockSlot a j x y).1 + grade (blockSlot a j x y).2 =
      (outerLabel (blockOuter a) j).val := by
  revert a j x y
  decide

private theorem blockSlot_digit (r : Fin 3) (a : Fin 4) (j : Fin 3)
    (x : Fin (blockDim (.inr (r, a)) (j - 1))) (y : Fin (blockDim (.inr (r, a)) j)) :
    grade (blockSlot (.inr (r, a)) j x y).2 = (innerDigit r a j).val := by
  revert r a j x y
  decide

private def cwNat (a b c : CWLetter) : ℕ :=
  (if a = 0 ∧ b = c ∧ 0 < b.val ∧ b.val ≤ 6 then 1 else 0) +
  (if b = 0 ∧ a = c ∧ 0 < a.val ∧ a.val ≤ 6 then 1 else 0) +
  (if c = 0 ∧ a = b ∧ 0 < a.val ∧ a.val ≤ 6 then 1 else 0) +
  (if a = 0 ∧ b = 0 ∧ c = 7 then 1 else 0) +
  (if a = 0 ∧ b = 7 ∧ c = 0 then 1 else 0) +
  (if a = 7 ∧ b = 0 ∧ c = 0 then 1 else 0)

private theorem cwEntry_eq_nat (F : Type u) [Field F] (a b c : CWLetter) :
    cwEntry F a b c = (cwNat a b c : F) := by
  rw [cwEntry, coppersmithWinogradTensor_coefficients]
  have h : (Fin.last 7 : CWLetter) = 7 := rfl
  simp only [cwNat, h, Nat.cast_add]
  split_ifs <;> simp

private def cwSquareNat (a b c : CWLetter × CWLetter) : ℕ :=
  cwNat a.1 b.1 c.1 * cwNat a.2 b.2 c.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
-- The certificate checks every choice of local coordinates in the twenty-four blocks.
private theorem blockSquare_nat (a : Block)
    (x₀ : Fin (blockDim a 2)) (y₀ : Fin (blockDim a 0))
    (x₁ : Fin (blockDim a 0)) (y₁ : Fin (blockDim a 1))
    (x₂ : Fin (blockDim a 1)) (y₂ : Fin (blockDim a 2)) :
    cwSquareNat (blockSlot a 0 x₀ y₀) (blockSlot a 1 x₁ y₁) (blockSlot a 2 x₂ y₂) =
      if y₀ = x₁ ∧ y₁ = x₂ ∧ y₂ = x₀ then 1 else 0 := by
  revert a x₀ y₀ x₁ y₁ x₂ y₂
  decide

private theorem blockSquare (F : Type u) [Field F] (a : Block)
    (x₀ : Fin (blockDim a 2)) (y₀ : Fin (blockDim a 0))
    (x₁ : Fin (blockDim a 0)) (y₁ : Fin (blockDim a 1))
    (x₂ : Fin (blockDim a 1)) (y₂ : Fin (blockDim a 2)) :
    cwSquare F (blockSlot a 0 x₀ y₀) (blockSlot a 1 x₁ y₁) (blockSlot a 2 x₂ y₂) =
      if y₀ = x₁ ∧ y₁ = x₂ ∧ y₂ = x₀ then 1 else 0 := by
  unfold cwSquare
  simp only [cwEntry_eq_nat, ← Nat.cast_mul]
  change (cwSquareNat _ _ _ : F) = _
  rw [blockSquare_nat]
  split_ifs <;> norm_num

end Blocks

section Distributions

open Finset MathlibExt.InformationTheory.MethodOfTypes Real

private def encodeTrits (a b c : Fin 3) : Fin 27 :=
  ⟨a.val + 3 * b.val + 9 * c.val, by omega⟩

private def decodeTrits (z : Fin 27) : Fin 3 × Fin 3 × Fin 3 :=
  (Fin.ofNat 3 z.val, Fin.ofNat 3 (z.val / 3), Fin.ofNat 3 (z.val / 9))

private def tritEquiv : (Fin 3 × Fin 3 × Fin 3) ≃ Fin 27 where
  toFun p := encodeTrits p.1 p.2.1 p.2.2
  invFun := decodeTrits
  left_inv := by decide
  right_inv := by decide

private def trit (z : Fin 27) (r : Fin 3) : Fin 3 :=
  ![(decodeTrits z).1, (decodeTrits z).2.1, (decodeTrits z).2.2] r

private theorem trit_innerLabel (a : InnerLetter) (j r : Fin 3) :
    trit (innerLabel a j) r = innerDigit r (a r) j := by
  have e := tritEquiv.left_inv
    (innerDigit 0 (a 0) j, innerDigit 1 (a 1) j, innerDigit 2 (a 2) j)
  change decodeTrits (innerLabel a j) = _ at e
  unfold trit
  rw [e]
  fin_cases r <;> rfl

private def outerWeight : OuterLetter → ℕ
  | .inl a => if a.val < 3 then 698 else if a.val < 9 then 37520 else 307630
  | .inr _ => 616632

private def innerWeightDigit (a : Fin 4) : ℕ :=
  if a = 0 ∨ a = 3 then 13784 else 486216

private def innerWeight (a : InnerLetter) : ℕ :=
  innerWeightDigit (a 0) * innerWeightDigit (a 1) * innerWeightDigit (a 2)

private def outerMarginal (z : Fin 5) : ℕ := ![384066, 1308304, 1231892, 75040, 698] z

private def innerMarginal (r j z : Fin 3) : ℕ :=
  if r = j then if z = 1 then 972432 else 13784 else if z = 2 then 0 else 500000

private theorem outerWeight_sum : ∑ a, outerWeight a = 3000000 := by decide

set_option maxRecDepth 10000 in
private theorem innerWeight_sum : ∑ a, innerWeight a = 1000000000000000000 := by decide

private theorem outerMarginal_eq (j : Fin 3) (z : Fin 5) :
    (∑ a, if outerLabel a j = z then outerWeight a else 0) = outerMarginal z := by
  revert j z
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
-- Each marginal sums the sixty-four joint frequencies for each encoded triple.
private theorem innerMarginal_eq (j : Fin 3) (z : Fin 27) :
    (∑ a, if innerLabel a j = z then innerWeight a else 0) =
      innerMarginal 0 j (trit z 0) * innerMarginal 1 j (trit z 1) *
        innerMarginal 2 j (trit z 2) := by
  revert j z
  decide

private theorem histogram_sum {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (u : Fin n → α) (f : α → ℕ) :
    ∑ i, f (u i) = ∑ a, (seqType u : Multiset α).count a * f a := by
  rw [← Finset.sum_fiberwise univ u (fun i ↦ f (u i))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [count_seqType, Fintype.card_subtype]
  rw [sum_congr rfl (g := fun _ ↦ f a) (fun i hi ↦ by rw [(mem_filter.mp hi).2])]
  simp

private theorem empirical_histogram {α : Type} [DecidableEq α] {n D m : ℕ}
    (u : Fin n → α) (cnt : α → ℕ) (hm : 0 < m) (hn : n = D * m)
    (hu : ∀ a, (seqType u : Multiset α).count a = cnt a * m) (a : α) :
    empirical (seqType u) a = (cnt a : ℝ) / D := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [empirical, hu, hn, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hm']

private theorem count_marginal {α : Type} [Fintype α] [DecidableEq α]
    {k n m : ℕ} (label : α → Fin 3 → Fin k) (u : Fin n → α) (cnt : α → ℕ)
    (hu : ∀ a, (seqType u : Multiset α).count a = cnt a * m) (j : Fin 3) (z : Fin k) :
    (seqType (wordLabels label u j) : Multiset (Fin k)).count z =
      (∑ a, if label a j = z then cnt a else 0) * m := by
  rw [count_seqType, Fintype.card_subtype, card_eq_sum_ones, sum_filter]
  change (∑ i, if label (u i) j = z then 1 else 0) = _
  rw [histogram_sum u (fun a ↦ if label a j = z then 1 else 0), sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [hu]
  split_ifs <;> simp

private noncomputable def outerEntropy : ℝ :=
  ∑ z : Fin 5, negMulLog ((outerMarginal z : ℝ) / 3000000)

private noncomputable def innerEntropy : ℝ :=
  2 * log 2 - 2 * (13784 / 1000000) * log (13784 / 1000000) -
    972432 / 1000000 * log (972432 / 1000000)

private noncomputable def innerProb (r j z : Fin 3) : ℝ := (innerMarginal r j z : ℝ) / 1000000

private theorem innerProb_sum (r j : Fin 3) : (∑ z, innerProb r j z) = 1 := by
  fin_cases r <;> fin_cases j <;>
    norm_num [innerProb, innerMarginal, Fin.sum_univ_three]

private theorem negMulLog_product {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (q : β → ℝ) (hp : ∑ a, p a = 1) (hq : ∑ b, q b = 1) :
    (∑ x : α × β, negMulLog (p x.1 * q x.2)) = (∑ a, negMulLog (p a)) +
      (∑ b, negMulLog (q b)) := by
  simp only [Fintype.sum_prod_type, negMulLog_mul, sum_add_distrib, ← mul_sum, ← sum_mul,
    hp, hq, one_mul]

private theorem innerProb_entropy (j : Fin 3) :
    (∑ z : Fin 27, negMulLog (innerProb 0 j (trit z 0) *
      innerProb 1 j (trit z 1) * innerProb 2 j (trit z 2))) = innerEntropy := by
  rw [← tritEquiv.sum_comp]
  have h (p : Fin 3 × Fin 3 × Fin 3) :
      trit (tritEquiv p) 0 = p.1 ∧ trit (tritEquiv p) 1 = p.2.1 ∧
        trit (tritEquiv p) 2 = p.2.2 := by
    have e := tritEquiv.left_inv p
    change decodeTrits (tritEquiv p) = p at e
    unfold trit
    rw [e]
    exact ⟨rfl, rfl, rfl⟩
  simp only [(h _).1, (h _).2.1, (h _).2.2]
  simp_rw [mul_assoc]
  rw [negMulLog_product (innerProb 0 j)
    (fun x : Fin 3 × Fin 3 ↦ innerProb 1 j x.1 * innerProb 2 j x.2) (innerProb_sum 0 j)]
  · rw [negMulLog_product _ _ (innerProb_sum 1 j) (innerProb_sum 2 j)]
    fin_cases j <;>
      norm_num [innerProb, innerMarginal, Fin.sum_univ_three, innerEntropy, negMulLog_def,
        log_div] <;> ring
  · simp only [Fintype.sum_prod_type, ← mul_sum, innerProb_sum, mul_one]

private noncomputable def outerFactor (z : Fin 5) : ℝ :=
  ![1, 1, 307630 / 616632, 37520 * 307630 / 616632 ^ 2,
    698 * 307630 / 616632 ^ 2] z

private theorem outer_factor (a : OuterLetter) :
    (outerWeight a : ℝ) / 3000000 =
      (616632 ^ 2 / (307630 * 3000000)) * ∏ j, outerFactor (outerLabel a j) := by
  rcases a with a | a
  · fin_cases a <;> norm_num [outerWeight, outerLabel, outerFactor, Fin.prod_univ_three]
  · fin_cases a <;> norm_num [outerWeight, outerLabel, outerFactor, Fin.prod_univ_three]

private noncomputable def innerFactor (j : Fin 3) (z : Fin 27) : ℝ :=
  (if trit z j = 1 then 486216 else 13784) / 1000000

private theorem inner_factor (a : InnerLetter) :
    (innerWeight a : ℝ) / 1000000000000000000 = ∏ j, innerFactor j (innerLabel a j) := by
  have h (j : Fin 3) (b : Fin 4) :
      (if innerDigit j b j = 1 then 486216 else 13784) = innerWeightDigit b := by
    revert j b
    decide
  have he (j : Fin 3) : innerFactor j (innerLabel a j) =
      (innerWeightDigit (a j) : ℝ) / 1000000 := by
    rw [innerFactor, trit_innerLabel]
    simpa only [Nat.cast_ite, Nat.cast_ofNat] using
      congrArg (fun x : ℕ ↦ (x : ℝ) / 1000000) (h j (a j))
  simp only [he, innerWeight, Fin.prod_univ_three, Nat.cast_mul]
  ring

end Distributions


section MatchingFamilies

open Finset MathlibExt.InformationTheory.MethodOfTypes Real

private noncomputable def matchingLoss (A k n : ℕ) : ℝ :=
  4 * √(log ((36 + 2 * k) * (A : ℝ) ^ n)) + log (6 * (36 + 2 * k)) +
    ((A : ℝ) + k) * log ((n : ℝ) + 1)

private theorem matching_log {A k n t : ℕ} {H : ℝ}
    (h : exp ((n : ℝ) * H - 4 * √(log ((36 + 2 * k) * (A : ℝ) ^ n))) ≤
      (6 : ℝ) * (36 + 2 * k) * ((n : ℝ) + 1) ^ (A + k) * ((t : ℝ) + 1)) :
    (n : ℝ) * H - matchingLoss A k n ≤ log ((t : ℝ) + 1) := by
  have e := log_le_log (exp_pos _) h
  have hC : (6 * (36 + 2 * (k : ℝ))) ≠ 0 := by positivity
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have ht : ((t : ℝ) + 1) ≠ 0 := by positivity
  rw [log_exp, log_mul (mul_ne_zero hC (pow_ne_zero _ hn)) ht,
    log_mul hC (pow_ne_zero _ hn), log_pow, Nat.cast_add] at e
  unfold matchingLoss
  linarith

private def MatchingFamily {α : Type} [DecidableEq α] {n k t : ℕ}
    (label : α → Fin 3 → Fin k) (cnt : α → ℕ) (g : Fin t → Fin n → α) : Prop :=
  (∀ i a, (seqType (g i) : Multiset α).count a = cnt a) ∧
    ∀ (r : Fin 3 → Fin t) (w : Fin n → α),
      (∀ j, wordLabels label w j = wordLabels label (g (r j)) j) → ∀ j, r j = r 0

private theorem matching_cast {α : Type} [DecidableEq α] {n n' k t : ℕ}
    {label : α → Fin 3 → Fin k} {cnt : α → ℕ} {g : Fin t → Fin n' → α}
    (e : n = n') (h : MatchingFamily label cnt g) :
    MatchingFamily label cnt (fun i ↦ g i ∘ finCongr e) := by
  subst n'
  have he : (fun i ↦ g i ∘ finCongr (rfl : n = n)) = g := by
    funext i j
    change g i (finCongr rfl j) = g i j
    rw [finCongr_refl, Equiv.refl_apply]
  rwa [he]

private theorem outer_family {m : ℕ} (hm : 0 < m) :
    ∃ t : ℕ, ∃ g : Fin t → Fin (3000000 * m) → OuterLetter,
      MatchingFamily outerLabel (fun a ↦ outerWeight a * m) g ∧
        ((3000000 * m : ℕ) : ℝ) * outerEntropy - matchingLoss 15 5 (3000000 * m) ≤
          log ((t : ℝ) + 1) := by
  have hsum : (∑ a, outerWeight a * m) = 3000000 * m := by
    rw [← sum_mul, outerWeight_sum]
  obtain ⟨u, hu⟩ := exists_histogram _ hsum
  have hH (j : Fin 3) : outerEntropy ≤
      ∑ z, negMulLog (empirical (seqType (wordLabels outerLabel u j)) z) := by
    have hc (z : Fin 5) :
        (seqType (wordLabels outerLabel u j) : Multiset (Fin 5)).count z =
          outerMarginal z * m := (count_marginal outerLabel u outerWeight hu j z).trans
            (congrArg (· * m) (outerMarginal_eq j z))
    simp_rw [empirical_histogram _ outerMarginal hm rfl hc]
    rfl
  have hf (a : OuterLetter) := (empirical_histogram u outerWeight hm rfl hu a).trans
    (outer_factor a)
  obtain ⟨t, g, hg, hsep, h⟩ := typedMatchingGrowth outerLabel_inj outerLabel_sum u
    (by positivity) outerEntropy _ (fun _ ↦ outerFactor) hH hf
  refine ⟨t, g, ⟨fun i a ↦ ?_, hsep⟩, matching_log ?_⟩
  · rw [hg, hu]
  · simpa only [Fintype.card_sum, Fintype.card_fin] using h

private theorem inner_family {m : ℕ} (hm : 0 < m) :
    ∃ t : ℕ, ∃ g : Fin t → Fin (1000000000000000000 * m) → InnerLetter,
      MatchingFamily innerLabel (fun a ↦ innerWeight a * m) g ∧
        ((1000000000000000000 * m : ℕ) : ℝ) * innerEntropy -
          matchingLoss 64 27 (1000000000000000000 * m) ≤ log ((t : ℝ) + 1) := by
  have hsum : (∑ a, innerWeight a * m) = 1000000000000000000 * m := by
    rw [← sum_mul, innerWeight_sum]
  obtain ⟨u, hu⟩ := exists_histogram _ hsum
  have hH (j : Fin 3) : innerEntropy ≤
      ∑ z, negMulLog (empirical (seqType (wordLabels innerLabel u j)) z) := by
    let c (z : Fin 27) := innerMarginal 0 j (trit z 0) * innerMarginal 1 j (trit z 1) *
      innerMarginal 2 j (trit z 2)
    have hc (z : Fin 27) :
        (seqType (wordLabels innerLabel u j) : Multiset (Fin 27)).count z = c z * m :=
      (count_marginal innerLabel u innerWeight hu j z).trans
        (congrArg (· * m) (innerMarginal_eq j z))
    rw [← innerProb_entropy j]
    apply le_of_eq
    refine sum_congr rfl fun z _ ↦ congrArg negMulLog ?_
    rw [empirical_histogram _ c hm rfl hc]
    simp only [c, innerProb, Nat.cast_mul]
    ring
  have hf (a : InnerLetter) : empirical (seqType u) a = 1 * ∏ j, innerFactor j (innerLabel a j) :=
    (empirical_histogram u innerWeight hm rfl hu a).trans (by rw [one_mul]; exact inner_factor a)
  obtain ⟨t, g, hg, hsep, h⟩ := typedMatchingGrowth innerLabel_inj innerLabel_sum u
    (by positivity) innerEntropy 1 innerFactor hH hf
  refine ⟨t, g, ⟨fun i a ↦ ?_, hsep⟩, matching_log ?_⟩
  · rw [hg, hu]
  · have hc : Fintype.card InnerLetter = 64 := by decide
    simpa only [hc, Fintype.card_fin] using h

end MatchingFamilies

section Layout

open Finset MathlibExt.InformationTheory.MethodOfTypes

private abbrev Position (m : ℕ) := Σ a : OuterLetter, Fin (outerWeight a * m)

private noncomputable def wordLayout {α : Type} [DecidableEq α] {n : ℕ}
    (w : Fin n → α) (cnt : α → ℕ) (hw : ∀ a, (seqType w : Multiset α).count a = cnt a) :
    (Σ a, Fin (cnt a)) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun a ↦
    (Fintype.equivFinOfCardEq (by rw [← count_seqType, hw])).symm).trans
      (Equiv.sigmaFiberEquiv w)

private theorem wordLayout_label {α : Type} [DecidableEq α] {n : ℕ}
    (w : Fin n → α) (cnt : α → ℕ) (hw : ∀ a, (seqType w : Multiset α).count a = cnt a)
    (p : Σ a, Fin (cnt a)) : w (wordLayout w cnt hw p) = p.1 :=
  ((Fintype.equivFinOfCardEq (by rw [← count_seqType, hw])).symm p.2 :
    {i // w i = p.1}).property

private def layoutBlock {m : ℕ} (v : Fin (616632 * m) → InnerLetter) : Position m → Block
  | ⟨.inl a, _⟩ => .inl a
  | ⟨.inr r, i⟩ => .inr (r, v i r)

private theorem layoutBlock_outer {m : ℕ} (v : Fin (616632 * m) → InnerLetter) (i : Position m) :
    blockOuter (layoutBlock v i) = i.1 := by
  rcases i with ⟨a | r, i⟩ <;> rfl

private def normalIndex (a : Fin 12) (j : Fin 3) (q : ℕ) : ℕ :=
  if blockDim (.inl a) j = q then 1 else 0

private def innerIndex (r : Fin 3) (a : Fin 4) (j : Fin 3) : ℕ :=
  if blockDim (.inr (r, a)) j = 6 then 1 else 0

private theorem normal_dim (a : Fin 12) (j : Fin 3) :
    blockDim (.inl a) j = 12 ^ normalIndex a j 12 * 38 ^ normalIndex a j 38 := by
  revert a j
  decide

private theorem inner_dim (r : Fin 3) (a : Fin 4) (j : Fin 3) :
    blockDim (.inr (r, a)) j = 6 ^ innerIndex r a j := by
  revert r a j
  decide

private theorem normal_exp (j : Fin 3) :
    (∑ a : Fin 12, normalIndex a j 12 * outerWeight (.inl a)) = 75040 ∧
      (∑ a : Fin 12, normalIndex a j 38 * outerWeight (.inl a)) = 307630 := by
  revert j
  decide

set_option maxRecDepth 10000 in
private theorem inner_exp (j : Fin 3) :
    (∑ a : InnerLetter, innerWeight a * ∑ r, innerIndex r (a r) j) =
      1972432000000000000 := by
  revert j
  decide

private def sideLength (m l : ℕ) : ℕ :=
  12 ^ (75040 * m) * 38 ^ (307630 * m) * 6 ^ (1972432000000000000 * l)

private theorem layout_dimension {m l : ℕ} (v : Fin (616632 * m) → InnerLetter)
    (hv : ∀ a, (seqType v : Multiset InnerLetter).count a = innerWeight a * l) (j : Fin 3) :
    Fintype.card (∀ i : Position m, Fin (blockDim (layoutBlock v i) j)) = sideLength m l := by
  have hn : (∏ a : Fin 12, blockDim (.inl a) j ^ (outerWeight (.inl a) * m)) =
      12 ^ (75040 * m) * 38 ^ (307630 * m) := by
    simp_rw [normal_dim, mul_pow, ← pow_mul, ← mul_assoc]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← sum_mul, ← sum_mul,
      (normal_exp j).1, (normal_exp j).2]
  have hi : (∏ r : Fin 3, ∏ i : Fin (616632 * m), blockDim (.inr (r, v i r)) j) =
      6 ^ (1972432000000000000 * l) := by
    simp_rw [inner_dim, prod_pow_eq_pow_sum]
    rw [sum_comm, histogram_sum v (fun a ↦ ∑ r, innerIndex r (a r) j)]
    simp_rw [hv, mul_right_comm _ l]
    rw [← sum_mul, inner_exp]
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fintype.prod_sigma, Fintype.prod_sum_type]
  change (∏ a : Fin 12, ∏ _ : Fin (outerWeight (.inl a) * m), blockDim (.inl a) j) *
    (∏ r : Fin 3, ∏ i : Fin (616632 * m), blockDim (.inr (r, v i r)) j) = _
  simp only [prod_const, card_univ, Fintype.card_fin, hn, hi, sideLength]

end Layout


section Restriction

open Finset MathlibExt.InformationTheory.MethodOfTypes

private theorem rank_pullback {F : Type u} [Field F] {A B C X Y Z : Type}
    {T : A → B → C → F} {r : ℕ} (h : HasTrilinearRankAtMost T r)
    (f : X → A) (g : Y → B) (k : Z → C) :
    HasTrilinearRankAtMost (fun x y z ↦ T (f x) (g y) (k z)) r := by
  obtain ⟨l, hl, he⟩ := h
  let restrict (p : RankOneTrilinearTerm F A B C) : RankOneTrilinearTerm F X Y Z :=
    ⟨p.left ∘ f, p.middle ∘ g, p.right ∘ k⟩
  refine ⟨l.map restrict, by simpa only [List.length_map] using hl, fun x y z ↦ ?_⟩
  rw [List.map_map]
  exact he (f x) (g y) (k z)

private theorem cwSquarePowerRank (F : Type u) [Field F] :
    ∃ d : ℕ, ∀ n, HasTrilinearRankAtMost
      (fun (a b c : Fin n → CWLetter × CWLetter) ↦ ∏ i, cwSquare F (a i) (b i) (c i))
      (8 ^ (2 * n) * (2 * n * d + 1) ^ 2) := by
  obtain ⟨d, hd⟩ := coppersmithWinogradPowerRank F 6 (by decide)
  refine ⟨d, fun n ↦ ?_⟩
  let e : Fin (2 * n) ≃ Fin n × Fin 2 :=
    (finCongr (Nat.mul_comm 2 n)).trans finProdFinEquiv.symm
  let take (a : Fin n → CWLetter × CWLetter) (i : Fin n × Fin 2) : CWLetter :=
    if i.2 = 0 then (a i.1).1 else (a i.1).2
  have h := rank_pullback (hd (2 * n))
    (fun a ↦ take a ∘ e) (fun a ↦ take a ∘ e) (fun a ↦ take a ∘ e)
  convert h using 1
  funext a b c
  calc
    _ = ∏ i : Fin n × Fin 2, cwEntry F (take a i) (take b i) (take c i) := by
      simp [Fintype.prod_prod_type, Fin.prod_univ_two, cwSquare, take]
    _ = _ := (e.prod_comp _).symm

private theorem innerDigit_side (r : Fin 3) (a : Fin 4) (j : Fin 3) (h : j ≠ r) :
    (innerDigit r a j).val ≤ 1 := by
  revert r a j
  decide

private theorem layout_separated {F : Type u} [Field F] {m t₀ t₁ : ℕ}
    {g₀ : Fin t₀ → Fin (3000000 * m) → OuterLetter}
    {g₁ : Fin t₁ → Fin (616632 * m) → InnerLetter}
    (h₀ : MatchingFamily outerLabel (fun a ↦ outerWeight a * m) g₀)
    {cnt : InnerLetter → ℕ} (h₁ : MatchingFamily innerLabel cnt g₁)
    (b₀ : Fin 3 → Fin t₀) (b₁ : Fin 3 → Fin t₁)
    (w : Fin 3 → Fin (3000000 * m) → CWLetter × CWLetter)
    (hgrade : ∀ j i, grade (w j i).1 + grade (w j i).2 = (outerLabel (g₀ (b₀ j) i) j).val)
    (hdigit : ∀ j r i,
      grade (w j (wordLayout (g₀ (b₀ j)) (fun a ↦ outerWeight a * m)
        (h₀.1 (b₀ j)) ⟨.inr r, i⟩)).2 = (innerDigit r (g₁ (b₁ j) i r) j).val)
    (hnz : ∀ i, cwSquare F (w 0 i) (w 1 i) (w 2 i) ≠ 0) :
    (∀ j, b₀ j = b₀ 0) ∧ (∀ j, b₁ j = b₁ 0) := by
  have hword (i : Fin (3000000 * m)) :
      ∃ x : OuterLetter, ∀ j, outerLabel x j = outerLabel (g₀ (b₀ j) i) j := by
    have hs := cwSquare_support F _ _ _ (hnz i)
    rw [hgrade, hgrade, hgrade] at hs
    obtain ⟨x, hx, hy, hz⟩ := outerLabel_exists _ _ _ hs
    refine ⟨x, fun j ↦ ?_⟩
    fin_cases j
    · exact hx
    · exact hy
    · exact hz
  choose v hv using hword
  have hb₀ := h₀.2 b₀ v (fun j ↦ funext fun i ↦ hv i j)
  refine ⟨hb₀, ?_⟩
  let position (r : Fin 3) (i : Fin (616632 * m)) : Fin (3000000 * m) :=
    wordLayout (g₀ (b₀ 0)) (fun a ↦ outerWeight a * m) (h₀.1 (b₀ 0)) ⟨.inr r, i⟩
  have hd (i : Fin (616632 * m)) (r j : Fin 3) :
      grade (w j (position r i)).2 = (innerDigit r (g₁ (b₁ j) i r) j).val := by
    have e := hdigit j r i
    rw [hb₀ j] at e
    exact e
  have hinner (i : Fin (616632 * m)) (r : Fin 3) :
      ∃ a : Fin 4, ∀ j, innerDigit r a j = innerDigit r (g₁ (b₁ j) i r) j := by
    let z (j : Fin 3) := innerDigit r (g₁ (b₁ j) i r) j
    have hs := cwEntry_support F _ _ _ (right_ne_zero_of_mul (hnz (position r i)))
    rw [hd, hd, hd] at hs
    obtain ⟨a, ha, hb, hc⟩ := innerDigit_exists r (z 0) (z 1) (z 2) hs (by
      intro j hj
      fin_cases j
      · exact innerDigit_side r _ 0 hj
      · exact innerDigit_side r _ 1 hj
      · exact innerDigit_side r _ 2 hj)
    refine ⟨a, fun j ↦ ?_⟩
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
  choose v hv using hinner
  apply h₁.2 b₁ v
  intro j
  funext i
  apply Fin.ext
  simp only [wordLabels, innerLabel, hv]

private theorem product_indicators {F : Type u} [Field F] {I : Type} [Fintype I]
    (P : I → Prop) [DecidablePred P] [Decidable (∀ i, P i)] :
    (∏ i, if P i then (1 : F) else 0) = if ∀ i, P i then 1 else 0 := by
  split
  next h => simp only [h, ite_true, prod_const_one]
  next h =>
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private theorem batch_restriction {F : Type u} [Field F] {m l t₀ t₁ R : ℕ}
    {g₀ : Fin t₀ → Fin (3000000 * m) → OuterLetter}
    {g₁ : Fin t₁ → Fin (616632 * m) → InnerLetter}
    (h₀ : MatchingFamily outerLabel (fun a ↦ outerWeight a * m) g₀)
    (h₁ : MatchingFamily innerLabel (fun a ↦ innerWeight a * l) g₁)
    (hr : HasTrilinearRankAtMost
      (fun (a b c : Fin (3000000 * m) → CWLetter × CWLetter) ↦
        ∏ i, cwSquare F (a i) (b i) (c i)) R) :
    HasTrilinearRankAtMost
      (independent (squareMatrixMultiplicationTensor F (sideLength m l)) (t₀ * t₁)) R := by
  classical
  let q := sideLength m l
  let e : Fin (t₀ * t₁) ≃ Fin t₀ × Fin t₁ := finProdFinEquiv.symm
  let location (a : Fin t₀) : Position m ≃ Fin (3000000 * m) :=
    wordLayout (g₀ a) (fun x ↦ outerWeight x * m) (h₀.1 a)
  let side (b : Fin t₁) (j : Fin 3) :
      Fin q ≃ ((i : Position m) → Fin (blockDim (layoutBlock (g₁ b) i) j)) :=
    Fintype.equivOfCardEq ((Fintype.card_fin q).trans (layout_dimension _ (h₁.1 b) j).symm)
  let select (j : Fin 3) (b : Fin t₁) (x : MatrixCoordinate q q) (i : Position m) :=
    blockSlot (layoutBlock (g₁ b) i) j (side b (j - 1) x.1 i) (side b j x.2 i)
  let unpack (j : Fin 3) (x : Fin (t₀ * t₁) × MatrixCoordinate q q)
      (i : Fin (3000000 * m)) : CWLetter × CWLetter :=
    select j (e x.1).2 x.2 ((location (e x.1).1).symm i)
  suffices heq : (fun x y z ↦ ∏ i, cwSquare F (unpack 0 x i) (unpack 1 y i) (unpack 2 z i)) =
      independent (squareMatrixMultiplicationTensor F q) (t₀ * t₁) by
    rw [← heq]
    exact rank_pullback hr (unpack 0) (unpack 1) (unpack 2)
  funext x y z
  by_cases h : x.1 = y.1 ∧ y.1 = z.1
  · rw [independent, ite_eq_left h]
    let b := (e x.1).2
    have hy : e y.1 = e x.1 := congrArg e h.1.symm
    have hz : e z.1 = e x.1 := congrArg e (h.1.trans h.2).symm
    unfold unpack
    rw [hy, hz, ← (location (e x.1).1).prod_comp]
    simp only [Equiv.symm_apply_apply, select, blockSquare, product_indicators]
    unfold squareMatrixMultiplicationTensor matrixMultiplicationTensor
    congr 1
    exact propext ⟨fun H ↦ ⟨(side b 0).injective (funext fun i ↦ (H i).1),
      (side b 1).injective (funext fun i ↦ (H i).2.1),
      (side b 2).injective (funext fun i ↦ (H i).2.2)⟩,
      fun H i ↦ ⟨congrArg (fun z ↦ side b 0 z i) H.1,
        congrArg (fun z ↦ side b 1 z i) H.2.1,
        congrArg (fun z ↦ side b 2 z i) H.2.2⟩⟩
  · rw [independent, ite_eq_right h]
    by_contra hnz
    let r := ![x, y, z]
    let b₀ (j : Fin 3) := (e (r j).1).1
    let b₁ (j : Fin 3) := (e (r j).1).2
    let w (j : Fin 3) := unpack j (r j)
    have hprod (i : Fin (3000000 * m)) : cwSquare F (w 0 i) (w 1 i) (w 2 i) ≠ 0 :=
      fun hi ↦ hnz (prod_eq_zero (mem_univ i) hi)
    have hgrade (j : Fin 3) (i : Fin (3000000 * m)) :
        grade (w j i).1 + grade (w j i).2 = (outerLabel (g₀ (b₀ j) i) j).val := by
      let p := (location (b₀ j)).symm i
      have hl := wordLayout_label (g₀ (b₀ j)) _ (h₀.1 (b₀ j)) p
      change g₀ (b₀ j) (location (b₀ j) p) = p.1 at hl
      rw [Equiv.apply_symm_apply] at hl
      change grade (select j (b₁ j) (r j).2 p).1 + grade (select j (b₁ j) (r j).2 p).2 = _
      dsimp only [select]
      rw [blockSlot_grade, layoutBlock_outer, ← hl]
    have hdigit (j k : Fin 3) (i : Fin (616632 * m)) :
        grade (w j (location (b₀ j) ⟨.inr k, i⟩)).2 =
          (innerDigit k (g₁ (b₁ j) i k) j).val := by
      change grade (select j (b₁ j) (r j).2
        ((location (b₀ j)).symm ((location (b₀ j)) ⟨.inr k, i⟩))).2 = _
      rw [Equiv.symm_apply_apply]
      exact blockSlot_digit k (g₁ (b₁ j) i k) j _ _
    obtain ⟨hb₀, hb₁⟩ := layout_separated h₀ h₁ b₀ b₁ w hgrade hdigit hprod
    have hxy : y.1 = x.1 := e.injective (Prod.ext (hb₀ 1) (hb₁ 1))
    have hxz : z.1 = x.1 := e.injective (Prod.ext (hb₀ 2) (hb₁ 2))
    exact h ⟨hxy.symm, hxy.trans hxz.symm⟩

end Restriction


section ExponentBound

open Real

private theorem log_polynomial_le (L B : ℕ) (hB : 1 ≤ B) :
    log ((L : ℝ) * (B : ℝ) ^ 2 + 1) ≤ (log ((L : ℝ) + 1) + 2) * (B : ℝ) := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < B := zero_lt_one.trans_le hB'
  have hBs : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hB'
  have hlog : log (B : ℝ) ≤ B := (log_le_sub_one_of_pos hBpos).trans (by linarith)
  have hconst : 0 ≤ log ((L : ℝ) + 1) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) L])
  calc
    _ ≤ log (((L : ℝ) + 1) * (B : ℝ) ^ 2) := log_le_log (by positivity) (by nlinarith)
    _ = log ((L : ℝ) + 1) + 2 * log (B : ℝ) := by
      rw [log_mul (by positivity) (by positivity), log_pow]
      norm_num
    _ ≤ _ := by nlinarith [mul_nonneg hconst (sub_nonneg.mpr hB')]

private theorem matching_loss_le (A k L : ℕ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ, 1 ≤ B → matchingLoss A k (L * B ^ 2) ≤ C * B := by
  let c : ℝ := 36 + 2 * (k : ℝ)
  let s : ℝ := log c + (L : ℝ) * log (A : ℝ)
  have hc : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hs : 0 ≤ s := add_nonneg (log_nonneg hc)
    (mul_nonneg (Nat.cast_nonneg L) (log_nonneg hA'))
  let C : ℝ := 4 * √s + log (6 * c) + ((A : ℝ) + k) * (log ((L : ℝ) + 1) + 2)
  have hc' : 0 ≤ log (6 * c) := log_nonneg (by linarith)
  have hL : 0 ≤ log ((L : ℝ) + 1) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) L])
  refine ⟨C, by dsimp [C]; positivity, fun B hB ↦ ?_⟩
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < B := zero_lt_one.trans_le hB'
  have hBs : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hB'
  have hsq : log (c * (A : ℝ) ^ (L * B ^ 2)) ≤ s * (B : ℝ) ^ 2 := by
    rw [log_mul (zero_lt_one.trans_le hc).ne' (by positivity), log_pow, Nat.cast_mul, Nat.cast_pow]
    dsimp only [s]
    nlinarith [mul_nonneg (log_nonneg hc) (sub_nonneg.mpr hBs)]
  have hroot : √(log (c * (A : ℝ) ^ (L * B ^ 2))) ≤ √s * (B : ℝ) := by
    refine (sqrt_le_sqrt hsq).trans_eq ?_
    rw [sqrt_mul hs, sqrt_sq hBpos.le]
  have hp := mul_le_mul_of_nonneg_left (log_polynomial_le L B hB)
    (by positivity : 0 ≤ (A : ℝ) + k)
  have hh := mul_nonneg hc' (sub_nonneg.mpr hB')
  unfold matchingLoss
  change 4 * √(log (c * (A : ℝ) ^ (L * B ^ 2))) + log (6 * c) +
    ((A : ℝ) + k) * log (((L * B ^ 2 : ℕ) : ℝ) + 1) ≤ C * B
  rw [Nat.cast_mul, Nat.cast_pow]
  dsimp only [C]
  linarith

private theorem log_count {t : ℕ} {x : ℝ} (hx : 0 < x)
    (h : x ≤ log ((t : ℝ) + 1)) : 0 < t ∧ x - log 2 ≤ log (t : ℝ) := by
  have ht : 0 < t := by
    by_contra! hn
    interval_cases t
    exact hx.not_ge (by simpa using h)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := zero_lt_one.trans_le ht'
  have hl : log ((t : ℝ) + 1) ≤ log (t : ℝ) + log 2 := by
    rw [← log_mul htpos.ne' (by norm_num)]
    exact log_le_log (by positivity) (by linarith)
  exact ⟨ht, by linarith⟩

private def populationScale : ℕ := 1000000000000000000

private noncomputable def sideRate : ℝ :=
  75040 / 3000000 * log 12 + 307630 / 3000000 * log 38 +
    616632 / 3000000 * (1 + 972432 / 1000000) * log 6

private noncomputable def targetExponent : ℝ := 2375477 / 1000000

private theorem outerEntropy_formula :
    outerEntropy = -(384066 / 3000000 * log (384066 / 3000000) +
        1308304 / 3000000 * log (1308304 / 3000000) +
        1231892 / 3000000 * log (1231892 / 3000000) +
        75040 / 3000000 * log (75040 / 3000000) +
        698 / 3000000 * log (698 / 3000000)) := by
  simp only [outerEntropy, Fin.sum_univ_succ, Fin.sum_univ_zero, outerMarginal, negMulLog_def]
  norm_num
  ring

private theorem outerEntropy_pos : 0 < outerEntropy := by
  rw [outerEntropy_formula]
  have h₀ := log_neg (by norm_num : (0 : ℝ) < 384066 / 3000000) (by norm_num)
  have h₁ := log_neg (by norm_num : (0 : ℝ) < 1308304 / 3000000) (by norm_num)
  have h₂ := log_neg (by norm_num : (0 : ℝ) < 1231892 / 3000000) (by norm_num)
  have h₃ := log_neg (by norm_num : (0 : ℝ) < 75040 / 3000000) (by norm_num)
  have h₄ := log_neg (by norm_num : (0 : ℝ) < 698 / 3000000) (by norm_num)
  linarith only [h₀, h₁, h₂, h₃, h₄]

private theorem innerEntropy_pos : 0 < innerEntropy := by
  unfold innerEntropy
  have h₀ := log_pos (by norm_num : (1 : ℝ) < 2)
  have h₁ := log_neg (by norm_num : (0 : ℝ) < 13784 / 1000000) (by norm_num)
  have h₂ := log_neg (by norm_num : (0 : ℝ) < 972432 / 1000000) (by norm_num)
  linarith only [h₀, h₁, h₂]

private theorem sideLength_log (N : ℕ) :
    log (sideLength (populationScale * N) (616632 * N) : ℝ) =
      ((3000000 * populationScale * N : ℕ) : ℝ) * sideRate := by
  simp only [sideLength, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [log_mul (mul_ne_zero (by positivity) (by positivity)) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
  simp only [Nat.cast_mul, Nat.cast_ofNat, populationScale, sideRate]
  ring

private theorem take_batch {F : Type u} [Field F] {q t R : ℕ} (hq : 8 ≤ q) (ht : 0 < t)
    (hR : 0 < R)
    (hlog : log (R : ℝ) + log 2 < log (t : ℝ) + targetExponent * log (q : ℝ))
    (hr : HasTrilinearRankAtMost (independent (squareMatrixMultiplicationTensor F q) t) R) :
    squareMatrixMultiplicationCircuitExponent F ≤ ENNReal.ofReal targetExponent := by
  have hq' : (8 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := (by norm_num : (0 : ℝ) < 8).trans_le hq'
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  let Q : ℝ := (q : ℝ) ^ targetExponent
  have hQ : 0 < Q := rpow_pos_of_pos hqpos _
  have hLogQ : log Q = targetExponent * log (q : ℝ) := log_rpow hqpos _
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlogq : 3 * log 2 ≤ log (q : ℝ) := by
    have e := log_le_log (by norm_num : (0 : ℝ) < 8) hq'
    have ee : log (8 : ℝ) = 3 * log 2 := by
      simpa only [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num, Nat.cast_ofNat] using log_pow 2 3
    exact ee ▸ e
  have hQbig : 2 * (q : ℝ) ^ 2 < Q := by
    apply (log_lt_log_iff (by positivity) hQ).mp
    rw [log_mul (by norm_num) (by positivity), log_pow, hLogQ]
    have e := mul_lt_mul_of_pos_right (show (2 + 1 / 3 : ℝ) < targetExponent by
      norm_num [targetExponent]) (show 0 < log (q : ℝ) by linarith)
    push_cast
    linarith
  have hRq : (R : ℝ) * 2 < (t : ℝ) * Q := by
    apply (log_lt_log_iff (by positivity) (mul_pos ht' hQ)).mp
    rw [log_mul (by positivity) (by norm_num), log_mul ht'.ne' hQ.ne', hLogQ]
    exact hlog
  let s := max (q ^ 2 + 1) (R / t + 1)
  have hdiv : ((R / t : ℕ) : ℝ) ≤ (R : ℝ) / (t : ℝ) := by
    apply (le_div_iff₀ ht').mpr
    exact_mod_cast Nat.div_mul_le_self R t
  have hhalf : (R : ℝ) / (t : ℝ) < Q / 2 := by
    apply (div_lt_iff₀ ht').mpr
    linarith
  have hsq : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have hs : (s : ℝ) < Q := by
    simp only [s, Nat.cast_max, Nat.cast_add, Nat.cast_pow, Nat.cast_one, max_lt_iff]
    constructor
    · linarith
    · linarith [hdiv.trans_lt hhalf]
  have hb : R ≤ s * t := by
    have e : R < (R / t + 1) * t := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (R / t) t]
      have he := Nat.mod_add_div R t
      have hlt := Nat.mod_lt R ht
      omega
    exact e.le.trans (Nat.mul_le_mul_right t (le_max_right _ _))
  exact batchExponent (by omega) ((Nat.lt_succ_self _).trans_le (le_max_left _ _))
    ht hs (hr.mono hb)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
-- The proof combines the two entropy estimates with the coefficient extraction overhead.
private theorem upper (F : Type u) [Field F] :
    squareMatrixMultiplicationCircuitExponent F ≤ ENNReal.ofReal targetExponent := by
  obtain ⟨d, hd⟩ := cwSquarePowerRank F
  let L₀ : ℕ := 3000000 * populationScale
  let L₁ : ℕ := 616632 * populationScale
  have hL₀ : 0 < L₀ := by decide
  have hL₁ : 0 < L₁ := by decide
  obtain ⟨C₀, hC₀, hLoss₀⟩ := matching_loss_le 15 5 L₀ (by decide)
  obtain ⟨C₁, hC₁, hLoss₁⟩ := matching_loss_le 64 27 L₁ (by decide)
  let C₂ : ℝ := 2 * (log ((2 * L₀ * d : ℕ) + 1) + 2)
  let C := max 1 (max C₀ (max C₁ C₂))
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hC₀' : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁' : C₁ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC₂' : C₂ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let E₀ : ℝ := (L₀ : ℝ) * outerEntropy
  let E₁ : ℝ := (L₁ : ℝ) * innerEntropy
  let gap : ℝ := E₀ + E₁ + (L₀ : ℝ) * (targetExponent * sideRate - 6 * log 2)
  have hE₀ : 0 < E₀ := mul_pos (by exact_mod_cast hL₀) outerEntropy_pos
  have hE₁ : 0 < E₁ := mul_pos (by exact_mod_cast hL₁) innerEntropy_pos
  have hgap : 0 < gap := by
    have em := entropy_margin
    rw [← outerEntropy_formula] at em
    change 6 * log 2 + 9 / 100000000 <
      outerEntropy + 616632 / 3000000 * innerEntropy + targetExponent * sideRate at em
    have eL : (L₁ : ℝ) = (L₀ : ℝ) * (616632 / 3000000) := by
      simp only [L₀, L₁, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hpos : (0 : ℝ) < L₀ := by exact_mod_cast hL₀
    change 0 < (L₀ : ℝ) * outerEntropy + (L₁ : ℝ) * innerEntropy + _
    rw [eL]
    nlinarith [mul_pos hpos (show 0 < outerEntropy + 616632 / 3000000 * innerEntropy +
      targetExponent * sideRate - 6 * log 2 by linarith)]
  let G := min E₀ (min E₁ gap)
  have hG : 0 < G := lt_min hE₀ (lt_min hE₁ hgap)
  have hLog2 : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt ((3 * C + 3 * log 2) / G)
  let B := K + 1
  have hB : 1 ≤ B := Nat.succ_pos _
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < B := zero_lt_one.trans_le hB'
  have hbig : 3 * C + 3 * log 2 < (B : ℝ) * G := by
    apply (div_lt_iff₀ hG).mp
    exact hK.trans (by simp [B])
  have hscale (x : ℝ) (hx : G ≤ x) :
      (3 * C + 3 * log 2) * (B : ℝ) < (B : ℝ) ^ 2 * x := by
    have e := mul_lt_mul_of_pos_right hbig hBpos
    have e' := mul_le_mul_of_nonneg_left hx (sq_nonneg (B : ℝ))
    nlinarith
  have hlog2B := mul_nonneg hLog2.le (sub_nonneg.mpr hB')
  have hCB := mul_nonneg hC hBpos.le
  let m := populationScale * B ^ 2
  let l := 616632 * B ^ 2
  let n := 3000000 * m
  have hn₀ : n = L₀ * B ^ 2 := by simp only [n, m, L₀, mul_assoc]
  have hn₁ : populationScale * l = L₁ * B ^ 2 := by
    dsimp only [l, L₁]
    ac_rfl
  have hnm : 616632 * m = populationScale * l := by
    dsimp only [m, l]
    ac_rfl
  have hm : 0 < m := Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos _) _)
  have hl : 0 < l := Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos _) _)
  obtain ⟨t₀, g₀, hg₀, ht₀⟩ := outer_family hm
  obtain ⟨t₁, g₁, hg₁, ht₁⟩ := inner_family hl
  have hM₀ : matchingLoss 15 5 n ≤ C * B := by
    rw [hn₀]
    exact (hLoss₀ B hB).trans (mul_le_mul_of_nonneg_right hC₀' hBpos.le)
  have hM₁ : matchingLoss 64 27 (populationScale * l) ≤ C * B := by
    rw [hn₁]
    exact (hLoss₁ B hB).trans (mul_le_mul_of_nonneg_right hC₁' hBpos.le)
  have hlen₀ : (n : ℝ) = (L₀ : ℝ) * (B : ℝ) ^ 2 := by
    rw [hn₀, Nat.cast_mul, Nat.cast_pow]
  have hlen₁ : ((populationScale * l : ℕ) : ℝ) = (L₁ : ℝ) * (B : ℝ) ^ 2 := by
    rw [hn₁, Nat.cast_mul, Nat.cast_pow]
  have hT₀ : (B : ℝ) ^ 2 * E₀ - C * B ≤ log ((t₀ : ℝ) + 1) := by
    change (n : ℝ) * outerEntropy - matchingLoss 15 5 n ≤ _ at ht₀
    rw [hlen₀] at ht₀
    dsimp only [E₀]
    linarith only [ht₀, hM₀]
  have hT₁ : (B : ℝ) ^ 2 * E₁ - C * B ≤ log ((t₁ : ℝ) + 1) := by
    change ((populationScale * l : ℕ) : ℝ) * innerEntropy -
      matchingLoss 64 27 (populationScale * l) ≤ _ at ht₁
    rw [hlen₁] at ht₁
    dsimp only [E₁]
    linarith only [ht₁, hM₁]
  obtain ⟨ht₀pos, hT₀'⟩ := log_count (by
    have e := hscale E₀ (min_le_left _ _)
    linarith only [e, hCB, mul_pos hLog2 hBpos]) hT₀
  obtain ⟨ht₁pos, hT₁'⟩ := log_count (by
    have e := hscale E₁ ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [e, hCB, mul_pos hLog2 hBpos]) hT₁
  let g₁' (i : Fin t₁) : Fin (616632 * m) → InnerLetter :=
    g₁ i ∘ finCongr hnm
  have hg₁' : MatchingFamily innerLabel (fun a ↦ innerWeight a * l) g₁' :=
    matching_cast hnm hg₁
  let R := 8 ^ (2 * n) * (2 * n * d + 1) ^ 2
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRlog : log (R : ℝ) ≤ (n : ℝ) * (6 * log 2) + C * (B : ℝ) := by
    have he := log_polynomial_le (2 * L₀ * d) B hB
    have hh := mul_le_mul_of_nonneg_right hC₂' hBpos.le
    have hf : ((2 * n * d + 1 : ℕ) : ℝ) = ((2 * L₀ * d : ℕ) : ℝ) * (B : ℝ) ^ 2 + 1 := by
      rw [hn₀]
      push_cast
      ring
    have h8 : log (8 : ℝ) = 3 * log 2 := by
      simpa only [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num, Nat.cast_ofNat] using log_pow 2 3
    simp only [R, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, h8]
    rw [hf, Nat.cast_mul (2 : ℕ) n, Nat.cast_ofNat]
    dsimp only [C₂] at hh
    linarith only [he, hh]
  let q := sideLength m l
  have hq : 8 ≤ q := by
    have he : 0 < 75040 * m := Nat.mul_pos (by decide) hm
    change 8 ≤ 12 ^ (75040 * m) * 38 ^ (307630 * m) * 6 ^ (1972432000000000000 * l)
    calc
      _ ≤ 12 := by decide
      _ ≤ 12 ^ (75040 * m) := Nat.le_self_pow he.ne' 12
      _ ≤ 12 ^ (75040 * m) * 38 ^ (307630 * m) := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have hqlog : log (q : ℝ) = (n : ℝ) * sideRate := by
    dsimp only [q, m, l]
    rw [hn₀]
    exact sideLength_log (B ^ 2)
  have hmargin : log (R : ℝ) + log 2 <
      log ((t₀ * t₁ : ℕ) : ℝ) + targetExponent * log (q : ℝ) := by
    have e := hscale gap ((min_le_right _ _).trans (min_le_right _ _))
    have ht₀' : (0 : ℝ) < t₀ := by exact_mod_cast ht₀pos
    have ht₁' : (0 : ℝ) < t₁ := by exact_mod_cast ht₁pos
    rw [Nat.cast_mul t₀ t₁, log_mul ht₀'.ne' ht₁'.ne', hqlog, hlen₀]
    rw [hlen₀] at hRlog
    dsimp only [gap] at e
    linarith only [e, hRlog, hT₀', hT₁', hlog2B]
  exact take_batch hq (Nat.mul_pos ht₀pos ht₁pos) hR hmargin (batch_restriction hg₀ hg₁' (hd n))

end ExponentBound

/-- **Coppersmith–Winograd 1990 bound on the square exponent.** For every field $F$, the square
matrix multiplication exponent $\omega(F)$ of the arithmetic-circuit model satisfies
$\omega(F) \le 2.375477$.

Source: C15a [CW1990], Coppersmith--Winograd bound `2.375477`. -/
public theorem coppersmithWinograd1990Upper :
    ∀ (F : Type u) [Field F],
      squareMatrixMultiplicationCircuitExponent F ≤
        ENNReal.ofReal ((2375477 : ℝ) / 1000000)
    := upper

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
