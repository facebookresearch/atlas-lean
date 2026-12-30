/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FiniteFieldLine.FiberMultiplicity

/-!
# Power fibers over growing finite fields

For a fixed index and degree bound the auxiliary polynomial gives a uniform upper
bound on each nonzero fiber. Summing the deficits from this upper bound controls
the character sum without needing an individual lower estimate.
-/

open Polynomial Finset

namespace MetaMathlibExt.FiniteFieldLine

private lemma parameters (r d Q : ℕ) (hr : 0 < r) {E : ℕ} (h : E * r + 1 = Q)
    (hQ : 2 * (4 * r ^ 2 * (1 + r * d)) ≤ Q.sqrt) :
    let B := Q.sqrt
    let M := r * B - 4 * r ^ 2 * (1 + r * d)
    M ≤ Q ∧ M * (E + B + M * d) < E * (B * r) ∧ r * B ≤ 2 * M := by
  let B := Q.sqrt
  let C := 4 * r ^ 2 * (1 + r * d)
  let M := r * B - C
  have hC : 0 < C := by unfold C; positivity
  have hb : 2 * C ≤ B := hQ
  have hbr : B ≤ r * B := Nat.le_mul_of_pos_left B hr
  have hrb : r ≤ B := by
    have hr2 : r ≤ r ^ 2 := Nat.le_pow (by decide)
    have hc : r ^ 2 ≤ C := by
      unfold C
      exact le_trans (by omega : r ^ 2 ≤ 4 * r ^ 2) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hs : B * B ≤ Q := Nat.sqrt_le Q
  have he : 0 < E := by
    by_contra! hne
    have hz : E = 0 := by omega
    have hbb := Nat.mul_le_mul (by omega : 2 ≤ B) (by omega : 2 ≤ B)
    rw [hz, zero_mul] at h
    omega
  have hm : M + C = r * B := Nat.sub_add_cancel (show C ≤ r * B by omega)
  have hmr : M ≤ r * B := Nat.sub_le _ _
  refine ⟨hmr.trans ((Nat.mul_le_mul_right B hrb).trans hs), ?_, by change r * B ≤ 2 * M; omega⟩
  have hlt : M * (B + M * d) < C * E := by
    calc
      _ ≤ r * B * (B + r * B * d) := Nat.mul_le_mul hmr
        (Nat.add_le_add_left (Nat.mul_le_mul_right d hmr) B)
      _ = r * (1 + r * d) * (B * B) := by ring
      _ < r * (1 + r * d) * (4 * (E * r)) :=
        Nat.mul_lt_mul_of_pos_left (by have := Nat.mul_pos he hr; omega) (by positivity)
      _ = C * E := by unfold C; ring
  change M * (E + B + M * d) < _
  rw [add_assoc, mul_add]
  exact (Nat.add_lt_add_left hlt (M * E)).trans_eq (by rw [← add_mul, hm]; ring)

open Classical in
private lemma fiber_estimate (r d : ℕ) (hr : 0 < r) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (F : Type) [Field F] [Fintype F] (E : ℕ),
      E * r + 1 = Fintype.card F → ∀ f : F[X], f.natDegree ≤ d → f.natTrailingDegree = 1 →
      ∀ η : F, η ≠ 0 → (#{x : F | f.eval x ^ E = η} : ℝ) ≤
        (Fintype.card F : ℝ) / r + c * Real.sqrt (Fintype.card F) := by
  let C := 4 * r ^ 2 * (1 + r * d)
  let A := C + r * (d + 1)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨↑(8 * A), by positivity, ?_⟩
  intro F _ _ E he f hd hf η hη
  let Q := Fintype.card F
  let B := Q.sqrt
  let S := univ.filter fun x : F => f.eval x ^ E = η
  have hB : 1 ≤ B := Nat.le_sqrt.mpr Fintype.card_pos
  have hbq : Q ≤ 4 * B * B := by
    have hh : Q < (B + 1) * (B + 1) := Nat.lt_succ_sqrt Q
    exact hh.le.trans ((Nat.mul_le_mul (by omega : B + 1 ≤ 2 * B)
      (by omega : B + 1 ≤ 2 * B)).trans_eq (by ring))
  suffices hn : S.card ≤ (Q : ℝ) / r + ↑(8 * A) * (B : ℝ) from
    hn.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by positivity)))
  by_cases hq : 2 * C ≤ B
  · let M := r * B - C
    have hbr : B ≤ r * B := Nat.le_mul_of_pos_left B hr
    have hsum : M + C = r * B := Nat.sub_add_cancel (by omega)
    obtain ⟨hm, hdim, hhalf⟩ := parameters r d Q hr he hq
    have hhalf' : r * B ≤ 2 * M := hhalf
    have hpos : 0 < M := by omega
    have hdim' : M * (E + B + M * f.natDegree) < E * (B * r) := by
      refine lt_of_le_of_lt ?_ hdim
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _)
    obtain ⟨g, hg, hgdeg, hmult⟩ := auxiliary (by exact hf) (show E * r < Fintype.card F by
      omega) hm hdim' η hη
    have hcount : S.card * M ≤ E + Q * B + Q * d := by
      calc
        _ = ∑ _ ∈ S, M := by simp
        _ ≤ ∑ x ∈ S, g.roots.count x := sum_le_sum fun x hx => by
          rw [count_roots]; exact hmult x (mem_filter.mp hx).2
        _ ≤ ∑ x : F, g.roots.count x := sum_le_sum_of_subset (subset_univ S)
        _ = g.roots.card := Multiset.sum_count_eq_card (fun _ _ => mem_univ _)
        _ ≤ _ := (card_roots' g).trans (hgdeg.trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _))
    have ht : Q ≤ 8 * B * M := by
      exact hbq.trans ((Nat.mul_le_mul_left (4 * B) (hbr.trans hhalf')).trans_eq (by ring))
    have hE : E ≤ Q := (Nat.le_mul_of_pos_right E hr).trans (by unfold Q; omega)
    have hn : S.card * r ≤ Q + 8 * A * B := by
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc
        S.card * r * M = S.card * M * r := by ring
        _ ≤ (Q + Q * B + Q * d) * r := Nat.mul_le_mul_right _
          (hcount.trans (Nat.add_le_add_right (Nat.add_le_add_right hE _) _))
        _ = Q * (r * B) + r * (d + 1) * Q := by ring
        _ = Q * M + A * Q := by rw [← hsum]; unfold A; ring
        _ ≤ Q * M + A * (8 * B * M) := Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _
        _ = _ := by ring
    have hr' : (0 : ℝ) < r := by positivity
    have hnat : S.card * r ≤ Q + 8 * A * B * r :=
      hn.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hr) _)
    rw [← sub_le_iff_le_add, le_div_iff₀ hr', sub_mul, sub_le_iff_le_add]
    exact_mod_cast hnat
  · have hn : S.card ≤ 8 * A * B := by
      have hN : S.card ≤ Q := (card_filter_le _ _).trans_eq card_univ
      have hb : B ≤ 2 * A := by unfold A; omega
      exact hN.trans (hbq.trans (Nat.mul_le_mul_right B (by omega)))
    exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast hn)

/-- For each degree bound and nonprincipal character of a fixed finite field `L`, the
sum on `t : F → L` is bounded by a constant times `√|F|` if its image under an embedding
is the `E`th power of a polynomial with a simple zero at zero, of degree at most the
bound, and `E (|L| - 1) = |F| - 1`. -/
public theorem power_sum_bound (d : ℕ) {L : Type} [Field L] [Fintype L] {χ : MulChar L ℂ}
    (hχ : χ ≠ 1) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (F : Type) [Field F] [Fintype F] [Algebra L F]
      (E : ℕ), E * (Fintype.card L - 1) + 1 = Fintype.card F → ∀ f : F[X], f.natDegree ≤ d →
      f.natTrailingDegree = 1 → ∀ t : F → L, (∀ x, algebraMap L F (t x) = f.eval x ^ E) →
        ‖∑ x, χ (t x)‖ ≤ c * Real.sqrt (Fintype.card F) := by
  classical
  let r := Fintype.card L - 1
  have hr : 0 < r := Nat.sub_pos_of_lt Fintype.one_lt_card
  obtain ⟨c, hc, bound⟩ := fiber_estimate r d hr
  refine ⟨r * c + d, by positivity, ?_⟩
  intro F _ _ _ E he f hd hf t ht
  let S : Finset L := univ.erase 0
  let N (y : L) := #{x : F | t x = y}
  let Q := Fintype.card F
  let b := (Q : ℝ) / r + c * Real.sqrt Q
  have hS : S.card = r := by simp [S, r]
  have hN (y : L) (hy : y ∈ S) : (N y : ℝ) ≤ b := by
    have hne := (mem_erase.mp hy).1
    have ha := bound F E he f hd hf (algebraMap L F y)
      ((_root_.map_ne_zero (algebraMap L F)).mpr hne)
    simp only [← ht, (algebraMap L F).injective.eq_iff] at ha
    exact ha
  have hf0 : f ≠ 0 := by intro hz; simp [hz] at hf
  have h0 : N 0 ≤ d := by
    refine (card_le_degree_of_subset_roots (p := f) ?_).trans hd
    intro x hx
    have hx' := (mem_filter.mp (show x ∈ univ.filter (fun x => t x = 0) from hx)).2
    have hx0 := ht x
    rw [hx', map_zero] at hx0
    exact (mem_roots hf0).mpr (by
      by_contra h
      exact pow_ne_zero E h hx0.symm)
  have hsum : (∑ y ∈ S, N y) + N 0 = Q := by
    unfold S
    rw [sum_erase_add _ _ (mem_univ (0 : L))]
    simpa [N, Q] using sum_card_fiberwise_eq_card_filter univ univ t
  have hχ0 : ∑ y ∈ S, χ y = 0 := by
    have h := sum_erase_add univ χ (mem_univ 0)
    rw [MulChar.map_zero, add_zero, MulChar.sum_eq_zero_of_ne_one hχ] at h
    exact h
  have heq : ∑ x, χ (t x) = ∑ y ∈ S, ((N y : ℂ) - b) * χ y := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hχ0, mul_zero, sub_zero]
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := t)
      (fun _ _ => mem_univ _), ← sum_erase_add _ _ (mem_univ (0 : L))]
    have hzero : ∑ x : F with t x = 0, χ (t x) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [(mem_filter.mp hx).2, MulChar.map_zero]
    rw [hzero, add_zero]
    refine sum_congr rfl fun y _ => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => congrArg χ (mem_filter.mp hx).2
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ = ∑ y ∈ S, (b - (N y : ℝ)) := by
      refine sum_congr rfl fun y hy => ?_
      have hu : ‖χ y‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by
        rw [← map_pow, FiniteField.pow_card_sub_one_eq_one _ (mem_erase.mp hy).1, map_one]) hr.ne'
      rw [norm_mul, hu, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hN y hy)), neg_sub]
    _ = r * (c * Real.sqrt Q) + N 0 := by
      rw [sum_sub_distrib, sum_const, hS, nsmul_eq_mul, ← Nat.cast_sum]
      unfold b
      rw [mul_add, mul_div_cancel₀ _ (by positivity : (r : ℝ) ≠ 0)]
      have htt : (↑(∑ y ∈ S, N y) : ℝ) + N 0 = Q := by exact_mod_cast hsum
      linarith
    _ ≤ _ := by
      rw [add_mul, mul_assoc]
      refine add_le_add le_rfl ?_
      exact le_trans (by exact_mod_cast h0 : (N 0 : ℝ) ≤ d) (le_mul_of_one_le_right
        (by positivity) (Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))))

end MetaMathlibExt.FiniteFieldLine
