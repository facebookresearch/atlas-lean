/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.CircleSquaring.UniformBoxes

/-!
# Boundary estimates for box averages

Moving a finite sum by a generator only costs the terms at the two ends. Splitting
a dyadic box into its smaller boxes gives an estimate of successive differences.
We sum those differences directly on the finite set.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped BigOperators

namespace MathlibExt.Geometry.CircleSquaring

open Classical in
/-- Points of `U` that leave it under translation by `a`. -/
def exits (U : Finset Torus) (a : Torus) : Finset Torus :=
  U.filter fun x => x + a ∉ U

/-- The total number of directed exits from `U` along the ten generators, as a real. -/
def boundary (g : Axes) (U : Finset Torus) : ℝ :=
  ∑ i, ((exits U (g i)).card : ℝ)

/-- A directed exit count is nonnegative. -/
lemma boundary_nonneg (g : Axes) (U : Finset Torus) : 0 ≤ boundary g U := by
  unfold boundary
  positivity

/-- Combine `Finset.abs_sum_le_sum_abs` and `Finset.sum_le_card_nsmul` for a real sum. -/
private lemma sum_bound {ι : Type*} (s : Finset ι) {f : ι → ℝ} {M : ℝ}
    (hf : ∀ i ∈ s, |f i| ≤ M) : |∑ i ∈ s, f i| ≤ s.card * M := by
  simpa only [nsmul_eq_mul] using
    (abs_sum_le_sum_abs f s).trans (sum_le_card_nsmul s _ M hf)

private lemma move_one (U : Finset Torus) (a : Torus) {f : Torus → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) :
    |(∑ x ∈ U, f (x + a)) - ∑ x ∈ U, f x| ≤ 2 * M * (exits U a).card := by
  classical
  let V := U.image (· + a)
  have hi : Function.Injective (fun x : Torus => x + a) := add_left_injective a
  have he : V \ U = (exits U a).image (· + a) := by
    ext x
    rw [Finset.mem_sdiff]
    simp only [V, exits, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h⟩
      exact ⟨y, ⟨hy, h⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, h⟩
  have hv : #(V \ U) = #(exits U a) := by rw [he, card_image_of_injective _ hi]
  have hu : #(U \ V) = #(exits U a) :=
    (card_sdiff_comm (card_image_of_injective U hi).symm).trans hv
  have decomp : (∑ x ∈ U, f (x + a)) - ∑ x ∈ U, f x =
      (∑ x ∈ V \ U, f x) - ∑ x ∈ U \ V, f x := by
    have hV : ∑ x ∈ V, f x = ∑ x ∈ U, f (x + a) := sum_image hi.injOn
    rw [← hV, ← sum_inter_add_sum_sdiff V U, ← sum_inter_add_sum_sdiff U V, inter_comm U V]
    abel
  rw [decomp]
  refine (abs_sub _ _).trans ((add_le_add
    (sum_bound (V \ U) (fun i _ => hf i)) (sum_bound (U \ V) (fun i _ => hf i))).trans ?_)
  rw [hv, hu]
  exact le_of_eq (by ring)

private lemma move_many (g : Axes) (U : Finset Torus) {f : Torus → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (m : Fin 10 → ℕ) (L : ℕ) (hm : ∀ i, m i ≤ L) :
    |(∑ x ∈ U, f (x + ∑ i, m i • g i)) - ∑ x ∈ U, f x| ≤
      2 * M * L * boundary g U := by
  let F := fun a : Torus => ∑ x ∈ U, f (x + a)
  have single (i : Fin 10) (y : Torus) (k : ℕ) :
      |F (k • g i + y) - F y| ≤ 2 * M * k * (exits U (g i)).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := move_one U (g i) (f := fun x => f (x + (k • g i + y)))
        (fun _ => hf _)
      have hs : |F ((k + 1) • g i + y) - F (k • g i + y)| ≤
          2 * M * (exits U (g i)).card := by
        simpa only [F, succ_nsmul', add_assoc] using h
      refine (abs_sub_le _ _ _).trans ((add_le_add hs ih).trans ?_)
      push_cast
      exact le_of_eq (by ring)
  have aux (s : Finset (Fin 10)) :
      |F (∑ i ∈ s, m i • g i) - F 0| ≤ 2 * M * L * ∑ i ∈ s, ((exits U (g i)).card : ℝ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi, mul_add]
      have hM := (abs_nonneg _).trans (hf 0)
      apply (abs_sub_le _ _ _).trans (add_le_add ((single i _ _).trans _) ih)
      gcongr
      exact hm i
  simpa only [F, add_zero, boundary] using aux univ

/-- If each of a family of translations changes the sum over `U` by at most `K`,
then so does their mean over a nonempty box, by `Finset.abs_expect_le` and
`Finset.expect_le`. -/
private lemma mean_move {L : ℕ} (hL : 0 < L) (U : Finset Torus) (f : Torus → ℝ)
    (a : (Fin 10 → Fin L) → Torus) (K : ℝ)
    (h : ∀ u, |(∑ x ∈ U, f (x + a u)) - ∑ x ∈ U, f x| ≤ K) :
    |(∑ x ∈ U, 𝔼 u, f (x + a u)) - ∑ x ∈ U, f x| ≤ K := by
  have hn : (univ : Finset (Fin 10 → Fin L)).Nonempty := ⟨fun _ => ⟨0, hL⟩, mem_univ _⟩
  have hd := (abs_expect_le univ (fun u => (∑ x ∈ U, f (x + a u)) - ∑ x ∈ U, f x)).trans
    (expect_le hn fun u _ => h u)
  rwa [expect_sub_distrib, expect_const hn, expect_sum_comm] at hd

/-- For `|f| ≤ M` and a positive side length, averaging over a box changes its sum
on a finite set by at most twice `M` times the side length times the directed boundary. -/
lemma avg_move {L : ℕ} (hL : 0 < L) (g : Axes) (U : Finset Torus) {f : Torus → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) :
    |(∑ x ∈ U, avg L g f x) - ∑ x ∈ U, f x| ≤ 2 * M * L * boundary g U := by
  simp_rw [avg_eq_expect]
  apply mean_move hL U f (fun u => shift g (word u))
  intro u
  simpa only [shift, word, Nat.cast_smul_eq_nsmul] using
    move_many g U hf (fun i => (u i).val) L (fun i => (u i).isLt.le)


private lemma double_avg (L : ℕ) (g : Axes) (f : Torus → ℝ) (x : Torus) :
    avg (2 * L) g f x = 𝔼 b : Fin 10 → Fin 2,
      avg L g f (x + ∑ i, (L * (b i).val) • g i) := by
  let e : (Fin 10 → Fin 2) × (Fin 10 → Fin L) ≃ (Fin 10 → Fin (2 * L)) :=
    (Equiv.arrowProdEquivProdArrow _ (fun _ => Fin 2) (fun _ => Fin L)).symm.trans
      (Equiv.arrowCongr (Equiv.refl _) finProdFinEquiv)
  have eq (p : (Fin 10 → Fin 2) × (Fin 10 → Fin L)) :
      x + ∑ i, (L * (p.1 i).val) • g i + shift g (word p.2) =
        x + shift g (word (e p)) := by
    have hv (i) : (e p i).val = (p.2 i).val + L * (p.1 i).val :=
      finProdFinEquiv_apply_val _
    simp only [shift, word, hv, Nat.cast_smul_eq_nsmul, add_smul, sum_add_distrib]
    abel
  have hsum := Fintype.sum_equiv e
    (fun p => f (x + ∑ i, (L * (p.1 i).val) • g i + shift g (word p.2)))
    (fun u => f (x + shift g (word u))) (fun p => congrArg f (eq p))
  unfold avg
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul, ← hsum, Fintype.sum_prod_type, ← mul_sum,
    Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_inv, mul_assoc]

private lemma sum_step (L : ℕ) (g : Axes) (U : Finset Torus) (f : Torus → ℝ)
    {M : ℝ} (hf : ∀ x, |avg L g f x| ≤ M) :
    |(∑ x ∈ U, avg (2 * L) g f x) - ∑ x ∈ U, avg L g f x| ≤
      2 * M * L * boundary g U := by
  simp_rw [double_avg]
  apply mean_move (L := 2) (by decide) U (avg L g f)
    (fun b => ∑ i, (L * (b i).val) • g i)
  intro b
  exact move_many g U hf (fun i => L * (b i).val) L fun i =>
    mul_le_of_le_one_right (Nat.zero_le _) (by have := (b i).isLt; omega)

private lemma avg_one (g : Axes) (f : Torus → ℝ) (x : Torus) :
    avg 1 g f x = f x := by
  simp [avg, shift, word, Fin.eq_zero]

/-- A uniform dyadic discrepancy bound gives a bound for every finite set. The error
in the visit count relative to `mass` times the cardinality is at most a fixed
nonnegative multiple of the total directed boundary. -/
theorem Uniform.boundary_bound {g : Axes} {A : Set Torus} (h : Uniform g A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ U : Finset Torus,
      |(∑ x ∈ U, hit A x) - U.card * mass| ≤ K * boundary g U := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨4 * C, by positivity, fun U => ?_⟩
  let f := fun x => hit A x - mass
  let S := fun n : ℕ => ∑ x ∈ U, avg (2 ^ n) g f x
  have hb := boundary_nonneg g U
  have hbound (n : ℕ) (x) : |avg (2 ^ n) g f x| ≤ C * (1 / 4 : ℝ) ^ n := by
    unfold f
    rw [avg_sub_const (by positivity)]
    exact hc n x
  have step (n : ℕ) :
      |S (n + 1) - S n| ≤ 2 * C * boundary g U * (1 / 2 : ℝ) ^ n := by
    unfold S
    rw [pow_succ']
    refine (sum_step _ g U f (hbound n)).trans_eq ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc 2 C, mul_assoc (2 * C), ← mul_pow,
      show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
    ring
  have telescoping (n : ℕ) : |S 0 - S n| ≤ 4 * C * boundary g U * (1 - (1 / 2 : ℝ) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine (abs_sub_le _ (S n) _).trans ?_
      rw [abs_sub_comm (S n) (S (n + 1)), pow_succ]
      exact (add_le_add ih (step n)).trans_eq (by ring)
  have hs (n : ℕ) : |S 0| ≤ 4 * C * boundary g U + U.card * (C * (1 / 4 : ℝ) ^ n) := by
    have ht := (telescoping n).trans (mul_le_of_le_one_right (by positivity) (by simp))
    simpa only [sub_zero] using
      (abs_sub_le (S 0) (S n) 0).trans (add_le_add ht
        (show |S n - 0| ≤ _ by rw [sub_zero]; exact sum_bound U (fun i _ => hbound n i)))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num)).const_mul C
  have hlim := le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((ht.const_mul (U.card : ℝ)).const_add (4 * C * boundary g U)) hs
  simpa only [S, pow_zero, avg_one, f, sum_sub_distrib, sum_const, nsmul_eq_mul,
    mul_zero, add_zero] using hlim

end MathlibExt.Geometry.CircleSquaring
