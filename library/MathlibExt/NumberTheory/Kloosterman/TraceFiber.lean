/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
import MathlibExt.NumberTheory.Kloosterman.TraceJet
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# An auxiliary polynomial for a fiber of the trace of an inverse phase

Let `E = p^m` and `Q = p E` for a field of order `Q` and prime characteristic `p`.
For `a ≠ 0` the cleared trace polynomial for `a x + b / x` has degree `2 E`,
so the `E H p` auxiliary terms have distinct degrees. At a nonzero point of the
trace fiber over `t`, substitute `x + x² U` modulo `U^M` with `M ≤ Q`. Removing
the common factor `(x + x² U)^(E (p - 1))` leaves at most `M (E + H + 2 M)`
linear conditions. When this is less than `E H p`, a nonzero combination vanishes
to order at least `M` at each such point.
-/

namespace MetaMathlibExt.Kloosterman

open Finset Polynomial

noncomputable section

variable {F : Type*} [Field F] {p E H M m : ℕ}

private abbrev Idx (E H p : ℕ) := Fin E × Fin H × Fin p

private def term (f : F[X]) (i : Idx E H p) : F[X] :=
  X ^ (i.1.val + E * p * i.2.1.val + E * (p - 1 - i.2.2.val)) * f ^ i.2.2.val

private theorem degree_term {f : F[X]} (hf : f.natDegree = 2 * E) (i : Idx E H p) :
    (term f i).natDegree =
      E * (p - 1) + i.1.val + E * p * i.2.1.val + E * i.2.2.val := by
  have hf' : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hf
    have := i.1.isLt
    omega
  rw [term, natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hf'),
    natDegree_X_pow, natDegree_pow, hf]
  have h : p - 1 - i.2.2.val + i.2.2.val = p - 1 := by have := i.2.2.isLt; omega
  linear_combination E * h

private theorem degree_inj {f : F[X]} (hf : f.natDegree = 2 * E) :
    Function.Injective (fun i : Idx E H p ↦ (term f i).natDegree) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨r, hr⟩⟩ h
  simp only [degree_term hf] at h
  have h₁ : a + E * c < E * p := by nlinarith [Nat.mul_le_mul_left E hc]
  have h₂ : d + E * r < E * p := by nlinarith [Nat.mul_le_mul_left E hr]
  have hb' : b = e := by
    rcases lt_trichotomy b e with hl | hl | hl
    · nlinarith [Nat.mul_le_mul_left (E * p) hl]
    · exact hl
    · nlinarith [Nat.mul_le_mul_left (E * p) hl]
  subst e
  have hc' : c = r := by
    rcases lt_trichotomy c r with hl | hl | hl
    · nlinarith [Nat.mul_le_mul_left E hl]
    · exact hl
    · nlinarith [Nat.mul_le_mul_left E hl]
  subst r
  obtain rfl : a = d := by omega
  rfl

private theorem combination_ne_zero {f : F[X]} (hf : f.natDegree = 2 * E)
    {w : Idx E H p → F} (hw : w ≠ 0) :
    ∑ i, C (w i) * term f i ≠ 0 := by
  classical
  obtain ⟨i, hi, hmax⟩ := exists_max_image (univ.filter fun i ↦ w i ≠ 0)
    (fun i ↦ (term f i).natDegree) (by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  have hwi := (mem_filter.mp hi).2
  have hf' : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hf
    have := i.1.isLt
    omega
  have ht : term f i ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hf')
  intro h
  have hc := congrArg (fun g : F[X] ↦ g.coeff (term f i).natDegree) h
  simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at hc
  rw [sum_eq_single i, coeff_natDegree] at hc
  · exact mul_ne_zero hwi (leadingCoeff_ne_zero.mpr ht) hc
  · intro j _ hji
    by_cases hj : w j = 0
    · rw [hj, zero_mul]
    have hl := (hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)).lt_of_ne
      (fun h ↦ hji (degree_inj hf h))
    rw [coeff_eq_zero_of_natDegree_lt hl, mul_zero]
  · simp

private theorem combination_degree {f : F[X]} (hf : f.natDegree = 2 * E)
    (w : Idx E H p → F) :
    (∑ i, C (w i) * term f i).natDegree ≤ E + E * p * H + 2 * (E * p) := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [degree_term hf]
  have := Nat.mul_le_mul_left E (Nat.sub_le p 1)
  have := Nat.mul_le_mul_left E i.2.2.isLt.le
  have := Nat.mul_le_mul_left (E * p) i.2.1.isLt.le
  have := i.1.isLt
  omega

private def jetTerm (g : F[X][X]) (i : Idx E H p) : F[X][X] :=
  C (X ^ (i.1.val + i.2.1.val)) * (1 + C X * X) ^ i.1.val * g ^ i.2.2.val

private theorem exists_weights [Finite F] {d : ℕ} {I : Type*} [Fintype I] (g : I → F[X][X])
    (hd : ∀ i j, j < M → ((g i).coeff j).natDegree < d) (hc : M * d < Fintype.card I) :
    ∃ w : I → F, w ≠ 0 ∧ X ^ M ∣ ∑ i, C (C (w i)) * g i := by
  classical
  let := Fintype.ofFinite F
  let L (w : I → F) (j : Fin M) (k : Fin d) := ∑ i, w i * ((g i).coeff j.val).coeff k.val
  obtain ⟨v, w, hvw, hL⟩ := Fintype.exists_ne_map_eq_of_card_lt L (by
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    rw [mul_comm d M]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card hc)
  refine ⟨v - w, sub_ne_zero.mpr hvw, X_pow_dvd_iff.mpr ?_⟩
  intro j hj
  ext k
  simp only [finsetSum_coeff, coeff_C_mul, Pi.sub_apply]
  by_cases hk : k < d
  · simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun (congrFun hL ⟨j, hj⟩) ⟨k, hk⟩)
  · apply sum_eq_zero
    intro i _
    rw [coeff_eq_zero_of_natDegree_lt ((hd i j hj).trans_le (le_of_not_gt hk)), mul_zero]

private theorem eval_term [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] (ι : F →+* R)
    {a b t x : F} (u : R) (hu : u ^ M = 0) (hx : x ≠ 0)
    (ht : ∑ i ∈ range (m + 1), (a * x + b * x⁻¹) ^ p ^ i = t)
    (hQ : (ι x + (ι x) ^ 2 * u) ^ (p ^ m * p) = ι x) (i : Idx (p ^ m) H p) :
    eval₂ ι (ι x + (ι x) ^ 2 * u) (term (tracePoly p m a b) i) =
      (ι x + (ι x) ^ 2 * u) ^ (p ^ m * (p - 1)) *
        eval₂ (eval₂RingHom ι (ι x)) u (jetTerm (traceJet p m M a b t) i) := by
  let y := ι x + (ι x) ^ 2 * u
  have hs : y ^ i.1.val = (ι x) ^ i.1.val * (1 + ι x * u) ^ i.1.val := by
    rw [← mul_pow]
    congr 1
    dsimp [y]
    ring
  have hc : y ^ (p ^ m * (p - 1 - i.2.2.val)) * (y ^ p ^ m) ^ i.2.2.val =
      y ^ (p ^ m * (p - 1)) := by
    rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel (by have := i.2.2.isLt; omega)]
  rw [term, eval₂_mul, eval₂_X_pow, eval₂_pow, eval_traceJet ι a b t x M u hu hx ht,
    jetTerm, eval₂_mul, eval₂_mul, eval₂_C, coe_eval₂RingHom, eval₂_X_pow, eval₂_pow,
    eval₂_add, eval₂_one, eval₂_mul, eval₂_C, coe_eval₂RingHom, eval₂_X, eval₂_X, eval₂_pow]
  rw [pow_add, pow_add, pow_mul _ (p ^ m * p), hQ, hs, mul_pow, ← hc, pow_add]
  dsimp only [y]
  simp only [mul_assoc, mul_left_comm, mul_comm]

private theorem pow_dvd_combination [Fact p.Prime] [CharP F p] {a b t x : F}
    (hx : x ≠ 0) (ht : ∑ i ∈ range (m + 1), (a * x + b * x⁻¹) ^ p ^ i = t)
    (hQ : x ^ p ^ (m + 1) = x) (hM : M ≤ p ^ (m + 1)) (w : Idx (p ^ m) H p → F)
    (hw : X ^ M ∣ ∑ i, C (C (w i)) * jetTerm (traceJet p m M a b t) i) :
    (X - C x) ^ M ∣ ∑ i, C (w i) * term (tracePoly p m a b) i := by
  let I := Ideal.span ({(X - C x) ^ M} : Set F[X])
  let π := Ideal.Quotient.mk I
  let ι := π.comp C
  let u := (ι x⁻¹) ^ 2 * π (X - C x)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  rcases subsingleton_or_nontrivial (F[X] ⧸ I) with h | h
  · exact Subsingleton.elim _ _
  let := CharP.of_ringHom_of_ne_zero ι p (Fact.out : p.Prime).ne_zero
  have hu : u ^ M = 0 := by
    have hz : π ((X - C x) ^ M) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (dvd_refl _))
    rw [map_pow] at hz
    dsimp only [u]
    rw [mul_pow, hz, mul_zero]
  have hy : π X = ι x + (ι x) ^ 2 * u := by
    dsimp only [u]
    rw [← mul_assoc, ← mul_pow, ← map_mul, mul_inv_cancel₀ hx, map_one, one_pow, one_mul,
      map_sub]
    change π X = π (C x) + (π X - π (C x))
    exact (add_sub_cancel _ _).symm
  have hpow : (ι x + (ι x) ^ 2 * u) ^ (p ^ m * p) = ι x := by
    rw [← pow_succ, add_pow_char_pow, mul_pow, pow_eq_zero_of_le hM hu, mul_zero,
      add_zero, ← map_pow, hQ]
  have hz := eval₂_dvd (eval₂RingHom ι (ι x)) u hw
  rw [eval₂_X_pow, hu, zero_dvd_iff] at hz
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, coe_eval₂RingHom] at hz
  change π (∑ i, C (w i) * term (tracePoly p m a b) i) = 0
  rw [← comp_X (p := ∑ i, C (w i) * term (tracePoly p m a b) i), comp, hom_eval₂, hy]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C]
  change ∑ i, ι (w i) * eval₂ ι _ (term _ i) = 0
  simp_rw [eval_term ι u hu hx ht hpow, mul_left_comm (ι (w _)) (_ ^ _)]
  rw [← Finset.mul_sum, hz, mul_zero]

/-- Let a field of characteristic `p` prime have `p^(m+1)` elements. For `a ≠ 0` and
arbitrary `b, t`, let `s` consist of nonzero elements with trace sum `t` for
`a*x + b/x`. If `M` is at most the field size and the number of coefficient constraints
`M * (p^m + H + 2*M)` is strictly below `p^m * H * p`, then `M * #s` is at most
`p^m + p^(m+1) * (H+2)`. -/
public theorem traceFiber [Fintype F] [Fact p.Prime] [CharP F p] {a b t : F}
    (ha : a ≠ 0) (hQ : Fintype.card F = p ^ (m + 1))
    (hM : M ≤ p ^ (m + 1)) (hd : M * (p ^ m + H + M * 2) < p ^ m * H * p)
    (s : Finset F) (hs : ∀ x ∈ s, x ≠ 0 ∧ ∑ i ∈ range (m + 1), (a * x + b * x⁻¹) ^ p ^ i = t) :
    s.card * M ≤ p ^ m + p ^ (m + 1) * H + 2 * p ^ (m + 1) := by
  classical
  let g : Idx (p ^ m) H p → F[X][X] := jetTerm (traceJet p m M a b t)
  have hdeg (i : Idx (p ^ m) H p) (j : ℕ) (hj : j < M) :
      ((g i).coeff j).natDegree < p ^ m + H + M * 2 := by
    apply lt_of_le_of_lt (natDegree_traceJet_term p m M a b t i.1 i.2.1 i.2.2 j)
    have := i.1.isLt
    have := i.2.1.isLt
    omega
  obtain ⟨w, hw, hw'⟩ := exists_weights g hdeg (by
    simpa only [Idx, Fintype.card_prod, Fintype.card_fin, mul_assoc] using hd)
  let P := ∑ i, C (w i) * term (tracePoly p m a b) i
  have hf := natDegree_tracePoly (p := p) (m := m) (b := b) ha
  have hP : P ≠ 0 := combination_ne_zero hf hw
  calc
    s.card * M = ∑ _x ∈ s, M := by simp
    _ ≤ ∑ x ∈ s, P.roots.count x := by
      apply sum_le_sum
      intro x hx
      rw [count_roots, le_rootMultiplicity_iff hP]
      exact pow_dvd_combination (hs x hx).1 (hs x hx).2
        (by rw [← hQ, FiniteField.pow_card]) hM w hw'
    _ ≤ ∑ x : F, P.roots.count x := sum_le_sum_of_subset (subset_univ _)
    _ = P.roots.card := Multiset.sum_count_eq_card fun x _ ↦ mem_univ x
    _ ≤ P.natDegree := card_roots' _
    _ ≤ _ := by rw [pow_succ]; exact combination_degree hf w

end

end MetaMathlibExt.Kloosterman
