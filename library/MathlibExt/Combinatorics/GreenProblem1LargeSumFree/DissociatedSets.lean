/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.GreenProblem1LargeSumFree.DualFunction
public import Mathlib.Combinatorics.Additive.Dissociation
import MathlibExt.Analysis.Fourier.AddCircle.FejerKernel

/-!
# Dissociated sets of integers

A set of integers is dissociated if its distinct finite subsets have distinct sums. Let `s` be a
nonempty finite set of integers.

* `card_le_of_addDissociated`: if `s` is closed under negation, then a dissociated subset of `s` has
  at most $8 M^2 (\log |s| + 2)$ elements, where $M \ge 1$ is an upper bound for the integral of the
  absolute value of the exponential sum of `s`.
* `exists_addDissociated_short_multiple`: `s` has a dissociated subset `B` such that, for every
  prime $q > (32|s|)^{|B|}$, some nonzero residue class modulo `q` multiplies every element of `s`
  into the class of an integer of absolute value at most $q/16$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LargeSumFreeSubsets

open AddCircle MeasureTheory Real Finset
open scoped ComplexConjugate

noncomputable section

local notation "𝕋" => AddCircle (2 * Real.pi)

attribute [local instance] factTwoPiPos

/-! ### Subset sums -/

/-- The sum of the elements of a finite set of integers. -/
private def total (S : Finset ℤ) : ℤ := ∑ s ∈ S, s

/-- A finite set `B` of integers is dissociated if and only if distinct subsets of `B` have distinct
sums. -/
private lemma addDissociated_iff (B : Finset ℤ) :
    AddDissociated (B : Set ℤ) ↔ Set.InjOn total (↑B.powerset : Set (Finset ℤ)) := by
  rw [coe_powerset]; rfl

/-- The integer `n` is not a difference of two subset sums of `B`: no subsets `S` and `T` of `B`
satisfy `total S = n + total T`. -/
private def Outside (B : Finset ℤ) (n : ℤ) : Prop :=
  ∀ S ⊆ B, ∀ T ⊆ B, total S ≠ n + total T

private lemma total_insert {S : Finset ℤ} {b : ℤ} (hb : b ∉ S) :
    total (insert b S) = b + total S := sum_insert hb

/-- For `b` not in `B`, the set `insert b B` is dissociated if and only if `B` is dissociated and
`b` is not a difference of two subset sums of `B`. -/
private lemma addDissociated_insert_iff (B : Finset ℤ) (b : ℤ) (hb : b ∉ B) :
    AddDissociated (↑(insert b B) : Set ℤ) ↔ AddDissociated (B : Set ℤ) ∧ Outside B b := by
  rw [addDissociated_iff, addDissociated_iff]
  constructor
  · intro h
    constructor
    · exact h.mono (show (↑B.powerset : Set (Finset ℤ)) ⊆ ↑(insert b B).powerset from
        fun _ hs => mem_powerset.mpr ((mem_powerset.mp hs).trans (subset_insert ..)))
    intro S hs T ht he
    rw [← total_insert (show b ∉ T from fun h => hb (ht h))] at he
    have hx := h (mem_powerset.mpr (hs.trans (subset_insert b B)))
      (mem_powerset.mpr (insert_subset_insert b ht)) he
    exact hb (hs (hx.symm ▸ mem_insert_self b T))
  · rintro ⟨hi, ho⟩ S hs T ht he
    have aux (U : Finset ℤ) (hu : U ∈ (insert b B).powerset) :
        U ⊆ B ∨ ∃ V ⊆ B, U = insert b V := by
      rw [powerset_insert] at hu
      rcases mem_union.mp hu with h | h
      · exact Or.inl (mem_powerset.mp h)
      obtain ⟨V, hV, rfl⟩ := mem_image.mp h; exact Or.inr ⟨V, mem_powerset.mp hV, rfl⟩
    rcases aux S hs with hS | ⟨V, hV, rfl⟩ <;> rcases aux T ht with hT | ⟨W, hW, rfl⟩
    · exact hi (mem_powerset.mpr hS) (mem_powerset.mpr hT) he
    · rw [total_insert (fun h => hb (hW h))] at he
      exact (ho S hS W hW he).elim
    · rw [total_insert (fun h => hb (hV h))] at he
      exact (ho T hT V hV he.symm).elim
    · rw [total_insert (fun h => hb (hV h)), total_insert (fun h => hb (hW h))] at he
      rw [hi (mem_powerset.mpr hV) (mem_powerset.mpr hW) (add_left_cancel he)]

/-- An integer that is not a difference of two subset sums of `B` is nonzero. -/
private lemma Outside.ne_zero {B : Finset ℤ} {n : ℤ} (h : Outside B n) : n ≠ 0 :=
  fun e => h ∅ (empty_subset _) ∅ (empty_subset _) (by rw [e, zero_add])

/-! ### Riesz products -/

/-- The Riesz product $x \mapsto \prod_{b \in B} (1 + v \cos(bx))$. -/
private def rieszProd (B : Finset ℤ) (v : ℝ) (x : 𝕋) : ℝ := ∏ b ∈ B, (1 + v * (fourier b x).re)

private lemma continuous_rieszProd (B : Finset ℤ) (v : ℝ) : Continuous (rieszProd B v) := by
  unfold rieszProd; fun_prop

/-- Let `B` be dissociated, and let `n` be zero or not a difference of two subset sums of `B`. Then
the integral of `rieszProd B v x` times $e^{inx}$ is one if `n = 0` and zero otherwise. -/
private lemma integral_rieszProd_mul_fourier (B : Finset ℤ) (v : ℝ)
    (hB : AddDissociated (B : Set ℤ)) (n : ℤ) (hn : n = 0 ∨ Outside B n) :
    (∫ x, (rieszProd B v x : ℂ) * fourier n x ∂haarAddCircle) = if n = 0 then 1 else 0 := by
  induction B using Finset.induction_on generalizing n with
  | empty => simpa [rieszProd] using AddCircle.integral_fourier (T := 2 * Real.pi) n
  | @insert b B hb ih =>
    obtain ⟨hi, ho⟩ := (addDissociated_insert_iff B b hb).mp hB
    have h : n = 0 ∨ Outside B n := hn.imp_right (fun g S hS T hT =>
      g S (hS.trans (subset_insert ..)) T (hT.trans (subset_insert ..)))
    have h1 : Outside B (b + n) := by
      intro S hs T ht e
      rcases hn with rfl | g
      · exact ho S hs T ht (by omega)
      apply g S (hs.trans (subset_insert ..)) (insert b T) (insert_subset_insert b ht)
      rw [total_insert (fun x => hb (ht x))]; omega
    have h2 : Outside B (-b + n) := by
      intro S hs T ht e
      rcases hn with rfl | g
      · exact ho T ht S hs (by omega)
      apply g (insert b S) (insert_subset_insert b hs) T (ht.trans (subset_insert ..))
      rw [total_insert (fun x => hb (hs x))]; omega
    let f (k : ℤ) (x : 𝕋) := (rieszProd B v x : ℂ) * fourier k x
    have hc (k : ℤ) : Continuous (f k) :=
      (Complex.continuous_ofReal.comp (continuous_rieszProd B v)).mul (fourier k).continuous
    have he (x : 𝕋) : (rieszProd (insert b B) v x : ℂ) * fourier n x =
        f n x + ((v : ℂ) / 2) * (f (b + n) x + f (-b + n) x) := by
      simp only [f, rieszProd, prod_insert hb, fourier_add, fourier_neg]
      push_cast
      rw [Complex.re_eq_add_conj]; ring
    simp_rw [he]
    have hm (k : ℤ) (hk : k = 0 ∨ Outside B k) :
        (∫ x, f k x ∂haarAddCircle) = if k = 0 then 1 else 0 := ih hi k hk
    rw [integral_add (integrable_of_cont (hc n))
        (integrable_of_cont (f := fun x => (v : ℂ) / 2 * (f (b + n) x + f (-b + n) x))
          (by fun_prop)),
      integral_const_mul, integral_add (integrable_of_cont (hc _)) (integrable_of_cont (hc _)),
      hm _ h, hm _ (Or.inr h1), hm _ (Or.inr h2), ite_eq_right (Outside.ne_zero h1),
      ite_eq_right (Outside.ne_zero h2), add_zero, mul_zero, add_zero]

/-- The integral of the Riesz product of a dissociated set is one. -/
private lemma integral_rieszProd (B : Finset ℤ) (v : ℝ) (hB : AddDissociated (B : Set ℤ)) :
    (∫ x, rieszProd B v x ∂haarAddCircle) = 1 := by
  have h := integral_rieszProd_mul_fourier B v hB 0 (.inl rfl)
  simp only [fourier_zero, mul_one, ite_true, integral_complex_ofReal] at h
  exact_mod_cast h

/-- If `|v| ≤ 1 / 2`, then `rieszProd B v x` is positive and $v \sum_{b \in B} \cos(bx)$ is at most
its logarithm plus `|B| * (2 * v ^ 2)`. -/
private lemma mul_sum_re_le_log_rieszProd (B : Finset ℤ) (x : 𝕋) (v : ℝ) (hv : |v| ≤ 1 / 2) :
    0 < rieszProd B v x ∧
      v * (∑ b ∈ B, (fourier b x).re) ≤ log (rieszProd B v x) + B.card * (2 * v ^ 2) := by
  have hab (b : ℤ) : |v * (fourier b x).re| ≤ |v| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))
  have hpos (b : ℤ) : 0 < 1 + v * (fourier b x).re := by
    linarith [(abs_le.mp (hab b)).1]
  refine ⟨prod_pos (fun b _ => hpos b), ?_⟩
  rw [rieszProd, log_prod (fun b _ => (hpos b).ne'), Finset.mul_sum,
    ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_le_sum; intro b _
  let t := v * (fourier b x).re
  have ht : 0 < 1 + t := hpos b
  have he := log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [log_inv] at he
  have he' := mul_le_mul_of_nonneg_left he ht.le
  rw [mul_sub, mul_inv_cancel₀ ht.ne'] at he'
  have hs : t ^ 2 ≤ v ^ 2 := sq_le_sq.mpr (hab b)
  have ht' : 1 / 2 ≤ 1 + t := by unfold t; linarith [(abs_le.mp (hab b)).1]
  change t ≤ log (1 + t) + 2 * v ^ 2
  apply le_of_mul_le_mul_left _ ht
  nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg v)]

/-- If `|v| ≤ 1 / 2`, `N > 0` and `0 ≤ z ≤ N`, then $z v \sum_{b \in B} \cos(bx)$ is at most
`(log N + |B| * (2 * v ^ 2)) * z + rieszProd B v x`. -/
private lemma mul_sum_re_le (B : Finset ℤ) (x : 𝕋) {N v : ℝ} (hN : 0 < N) (hv : |v| ≤ 1 / 2)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ N) :
    z * (v * (∑ b ∈ B, (fourier b x).re)) ≤
      (log N + B.card * (2 * v ^ 2)) * z + rieszProd B v x := by
  obtain ⟨h, h'⟩ := mul_sum_re_le_log_rieszProd B x v hv
  have hlog := log_le_sub_one_of_pos (div_pos h hN)
  rw [log_div h.ne' hN.ne', le_sub_iff_add_le] at hlog
  have h1 := mul_le_mul_of_nonneg_left hlog hz
  have h2 := mul_le_mul_of_nonneg_right hz' (div_pos h hN).le
  rw [mul_div_cancel₀ _ hN.ne'] at h2
  linarith [mul_le_mul_of_nonneg_left h' hz]

/-! ### The size of dissociated sets -/

/-- Let $s$ be a nonempty finite set of integers, closed under negation, whose exponential sum $S$
satisfies $\int |S| \le M$ for the normalized Haar measure of the circle, where $M \ge 1$. Then
every dissociated subset $B$ of $s$ satisfies $|B| \le 8 M^2 (\log |s| + 2)$. A set is dissociated
if its distinct finite subsets have distinct sums. -/
theorem card_le_of_addDissociated {s : Finset ℤ} (hs : ∀ n ∈ s, -n ∈ s) (hn : s.Nonempty)
    {B : Finset ℤ} (hB : B ⊆ s) (hi : AddDissociated (B : Set ℤ)) {M : ℝ} (hM : 1 ≤ M)
    (hm : (∫ x, ‖expSum s x‖ ∂haarAddCircle) ≤ M) :
    (B.card : ℝ) ≤ 8 * M ^ 2 * (log s.card + 2) := by
  let N : ℝ := s.card
  let v : ℝ := 1 / (4 * M)
  let W := log N + B.card * (2 * v ^ 2)
  let H := expSum s
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast hn.card_pos
  have hpos : 0 < M := by linarith
  have hv : |v| ≤ 1 / 2 := by
    rw [abs_of_pos (by unfold v; positivity)]; unfold v; field_simp; linarith
  let g (x : 𝕋) := (conj (H x) * expSum B x).re
  have he : (∫ x, g x ∂haarAddCircle) = (B.card : ℝ) := integral_conj_expSum_mul_expSum hB
  have hpoint (x : 𝕋) : v * g x ≤ W * ‖H x‖ + (rieszProd B v x + rieszProd B (-v) x) := by
    have hy : ‖H x‖ ≤ N := by
      dsimp only [H, N]
      rw [expSum, ContinuousMap.sum_apply]
      simpa [fourier_apply, Circle.norm_coe] using
        norm_sum_le (s := s) (f := fun n => fourier n x)
    have hf : (expSum B x).re = ∑ b ∈ B, (fourier b x).re := by
      rw [expSum, ContinuousMap.sum_apply, Complex.re_sum]
    have hsym : conj (H x) = H x := by
      dsimp only [H]
      rw [expSum, ContinuousMap.sum_apply, map_sum]
      exact sum_nbij' Neg.neg Neg.neg hs hs (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
        fun n _ => fourier_neg.symm
    have him : (H x).im = 0 := by
      have hh := congrArg Complex.im hsym; rw [Complex.conj_im] at hh; linarith
    have hab : ‖H x‖ = |(H x).re| := by
      have hh : ((H x).re : ℂ) = H x := Complex.ext rfl (by simp [him])
      exact (congrArg norm hh.symm).trans (Complex.norm_real _)
    have h1 := mul_sum_re_le B x (zero_lt_one.trans_le hN) hv (norm_nonneg _) hy
    have h2 := mul_sum_re_le B x (zero_lt_one.trans_le hN) (show |-v| ≤ 1 / 2 by simpa using hv)
      (norm_nonneg _) hy
    rw [neg_sq] at h2
    unfold g; rw [hsym, Complex.mul_re, him, zero_mul, sub_zero, hf]
    unfold W
    rcases le_total 0 (H x).re with h | h
    · rw [abs_of_nonneg h] at hab
      rw [← hab]; linarith only [h1, (mul_sum_re_le_log_rieszProd B x (-v) (by simpa using hv)).1]
    · rw [abs_of_nonpos h] at hab
      rw [show (H x).re = -‖H x‖ by linarith]
      linarith only [h2, (mul_sum_re_le_log_rieszProd B x v hv).1]
  have hg : Continuous g := by unfold g; fun_prop
  have hc : Continuous (fun x => rieszProd B v x + rieszProd B (-v) x) :=
    (continuous_rieszProd B v).add (continuous_rieszProd B (-v))
  have h := integral_mono (integrable_of_cont (f := fun x => v * g x) (by fun_prop))
    (integrable_of_cont (f := fun x => W * ‖H x‖ + (rieszProd B v x + rieszProd B (-v) x))
      ((continuous_const.mul H.continuous.norm).add hc)) hpoint
  rw [integral_const_mul, he, integral_add (integrable_of_cont (by fun_prop))
      (integrable_of_cont hc), integral_const_mul,
    integral_add (integrable_of_cont (continuous_rieszProd B v))
      (integrable_of_cont (continuous_rieszProd B (-v))),
    integral_rieszProd _ _ hi, integral_rieszProd _ _ hi] at h
  have hW : 0 ≤ W := add_nonneg (log_nonneg hN) (by positivity)
  have hmain : v * B.card ≤ W * M + (1 + 1) :=
    h.trans (add_le_add (mul_le_mul_of_nonneg_left hm hW) le_rfl)
  change (B.card : ℝ) ≤ 8 * M ^ 2 * (log N + 2)
  unfold W v at hmain
  field_simp at hmain
  nlinarith [mul_le_mul_of_nonneg_left hM hpos.le]

/-! ### Short multiples modulo a prime -/

/-- Every finite set `a` of integers has a dissociated subset `B` such that every element of `a` is
a difference of two subset sums of `B`. -/
private lemma exists_addDissociated_span (a : Finset ℤ) : ∃ B ⊆ a, AddDissociated (B : Set ℤ) ∧
    ∀ i ∈ a, ∃ S ⊆ B, ∃ T ⊆ B, total S = i + total T := by
  classical
  let D := a.powerset.filter fun B : Finset ℤ => AddDissociated (B : Set ℤ)
  have hne : D.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨B, hB, hmax⟩ := exists_max_image D Finset.card hne
  obtain ⟨hb, hi⟩ := mem_filter.mp hB
  refine ⟨B, mem_powerset.mp hb, hi, fun i h => ?_⟩
  by_cases h' : i ∈ B
  · exact ⟨{i}, singleton_subset_iff.mpr h', ∅, empty_subset _, by simp [total]⟩
  by_contra! hbad
  have hu := (addDissociated_insert_iff B i h').mpr ⟨hi, hbad⟩
  have ht := hmax (insert i B) (mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset h (mem_powerset.mp hb)), hu⟩)
  rw [card_insert_of_notMem h'] at ht; omega

/-- Let `a` be a nonempty finite set of integers, let `B ⊆ a` be such that every element of `a` is a
difference of two subset sums of `B`, and let `q` be a prime with `(32 * |a|) ^ |B| < q`. Then there
are a nonzero `m` in `ZMod q` and integers `z i` such that, for every `i` in `a`, the class of `z i`
is `m * i` and `16 * |z i| ≤ q`. -/
private lemma exists_short_multiple {a B : Finset ℤ} (hs : B ⊆ a)
    (hspan : ∀ i ∈ a, ∃ S ⊆ B, ∃ T ⊆ B, total S = i + total T)
    {q : ℕ} [Fact q.Prime] (hn : 0 < a.card) (hq : (32 * a.card) ^ B.card < q) :
    ∃ (m : ZMod q) (z : ℤ → ℤ), m ≠ 0 ∧
      ∀ i ∈ a, (z i : ZMod q) = m * i ∧ 16 * (z i).natAbs ≤ q := by
  classical
  let K := 32 * a.card
  have hK : 0 < K := by unfold K; positivity
  have hq' : 0 < q := (Fact.out : Nat.Prime q).pos
  let r (x : ZMod q) (b : ℤ) := (x * b).val
  let e (x : ZMod q) (b : B) : Fin K := ⟨K * r x b / q, by
    rw [Nat.div_lt_iff_lt_mul hq']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hK⟩
  have hcard : Fintype.card (B → Fin K) < Fintype.card (ZMod q) := by
    simpa [Fintype.card_fun, ZMod.card, K] using hq
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt e hcard
  let w (b : ℤ) : ℤ := (r x b : ℤ) - (r y b : ℤ)
  have hw (b : ℤ) : (w b : ZMod q) = (x - y) * b := by simp [w, r, sub_mul]
  have hb (b : ℤ) (h : b ∈ B) : K * (w b).natAbs ≤ q := by
    have heq : K * r x b / q = K * r y b / q := congrArg Fin.val (congrFun he ⟨b, h⟩)
    have ht := Nat.div_add_mod (K * r x b) q
    rw [heq] at ht
    have hl := Nat.div_add_mod (K * r y b) q
    have hx := Nat.mod_lt (K * r x b) hq'
    have hy := Nat.mod_lt (K * r y b) hq'
    suffices (K : ℤ) * |w b| ≤ q by
      rw [← Int.natCast_natAbs] at this; exact_mod_cast this
    unfold w
    rw [← abs_of_nonneg (Int.natCast_nonneg K), ← abs_mul, mul_sub, ← Int.natCast_mul,
      ← Int.natCast_mul, abs_le]; omega
  have hsum (S : Finset ℤ) (h : S ⊆ B) :
      K * (∑ b ∈ S, w b).natAbs ≤ a.card * q := by
    suffices (K : ℤ) * |∑ b ∈ S, w b| ≤ (a.card : ℤ) * q by
      rw [← Int.natCast_natAbs] at this; exact_mod_cast this
    calc _ ≤ (K : ℤ) * ∑ b ∈ S, |w b| := by gcongr; exact abs_sum_le_sum_abs _ _
         _ = ∑ b ∈ S, (K : ℤ) * |w b| := Finset.mul_sum ..
         _ ≤ ∑ _b ∈ S, (q : ℤ) := sum_le_sum fun b h' => by
           rw [← Int.natCast_natAbs]; exact_mod_cast hb b (h h')
         _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr; exact h.trans hs
  have hm (S : Finset ℤ) : ((∑ b ∈ S, w b : ℤ) : ZMod q) = (x - y) * (total S : ZMod q) := by
    simp [hw, total, Finset.mul_sum]
  have aux (i : ℤ) (hi : i ∈ a) : ∃ z : ℤ, (z : ZMod q) = (x - y) * i ∧ 16 * z.natAbs ≤ q := by
    obtain ⟨S, hS, T, hT, heq⟩ := hspan i hi
    refine ⟨(∑ b ∈ S, w b) - (∑ b ∈ T, w b), ?_, ?_⟩
    · rw [Int.cast_sub, hm, hm, heq, Int.cast_add]; ring
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * a.card by positivity)
      have h1 := hsum S hS
      have h2 := hsum T hT
      have hc := Nat.mul_le_mul_left K (Int.natAbs_sub_le (∑ b ∈ S, w b) (∑ b ∈ T, w b))
      unfold K at h1 h2 hc
      nlinarith
  choose! z hz using aux
  exact ⟨x - y, z, sub_ne_zero.mpr hxy, hz⟩

/-- Every nonempty finite set $a$ of integers has a dissociated subset $B$ (distinct subsets of $B$
have distinct sums) with this property: for every prime $q > (32|a|)^{|B|}$ there is a nonzero
residue class $m$ modulo $q$ such that, for every $i \in a$, the class $mi$ contains an integer of
absolute value at most $q/16$. -/
theorem exists_addDissociated_short_multiple {a : Finset ℤ} (hn : a.Nonempty) :
    ∃ B ⊆ a, AddDissociated (B : Set ℤ) ∧ ∀ (q : ℕ) [Fact q.Prime], (32 * a.card) ^ B.card < q →
      ∃ (m : ZMod q) (z : ℤ → ℤ), m ≠ 0 ∧
        ∀ i ∈ a, (z i : ZMod q) = m * i ∧ 16 * (z i).natAbs ≤ q := by
  obtain ⟨B, hB, hi, hspan⟩ := exists_addDissociated_span a
  exact ⟨B, hB, hi, fun q _ hq => exists_short_multiple hB hspan hn.card_pos hq⟩

end

end MathlibExt.Combinatorics.LargeSumFreeSubsets
