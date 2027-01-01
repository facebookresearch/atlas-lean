/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.NonAveragingSetSizeQuarterExponent.Seeds
public import MathlibExt.Combinatorics.NonAveragingSetSizeQuarterExponent.IntegralLift
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Combinatorics.Additive.Dissociation
import MathlibExt.Quantum.PhaseEstimationAnalytic
import Mathlib.Algebra.Field.GeomSum

/-!
# Short words in a finite abelian group

A small signed spanning family reduces the search to a box of digits. If every nontrivial
character oscillates on one digit, the character sum on the box loses a factor of two. Taking
independent copies gives coverage by orthogonality. Otherwise a small phase is available.
-/

open Finset

noncomputable section

namespace NonAveraging

variable {G : Type} [AddCommGroup G] {g : ℕ → G} {B : Finset ℕ} {q k : ℕ}

/-- Repeating a word of length `n` an integral number `z` of times, using the opposite word
for negative `z`, gives a word of length `|z| n`. -/
public lemma Word.zsmul {n : ℕ} {v : G} (h : Word g B n v) (z : ℤ) :
    Word g B (z.natAbs * n) (z • v) := by
  have hh (m : ℕ) : Word g B (m * n) (m • v) := by
    induction m with
    | zero => simpa using (Word.zero (f := g) (B := B))
    | succ m hm => rw [Nat.succ_mul, succ_nsmul]; exact hm.add h
  cases z with
  | ofNat m => simpa using hh m
  | negSucc m =>
    change Word g B ((m + 1) * n) ((-((m + 1 : ℕ) : ℤ)) • v)
    rw [neg_smul, natCast_zsmul]
    exact (hh (m + 1)).neg

/-- Concatenating words over a finite index set adds both their lengths and their values. -/
public lemma Word.sum {ι : Type} (S : Finset ι) (v : ι → G) (n : ι → ℕ)
    (h : ∀ i ∈ S, Word g B (n i) (v i)) : Word g B (∑ i ∈ S, n i) (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Word.zero (f := g) (B := B))
  | @insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

variable [Fintype G]

private lemma covers {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → G) (y : G)
    (h : ∀ χ : AddChar G ℂ, χ ≠ 0 →
      (Fintype.card G : ℝ) * ‖∑ x, χ (f x)‖ < (Fintype.card Ω : ℝ)) :
    ∃ x, f x = y := by
  classical
  let a (χ : AddChar G ℂ) := ∑ x, χ (f x - y)
  by_contra! miss
  have ha : ∑ χ, a χ = 0 := by
    dsimp [a]
    rw [sum_comm]
    exact sum_eq_zero fun x _ ↦ by
      rw [AddChar.sum_apply_eq_ite, ite_eq_right (sub_ne_zero.mpr (miss x))]
  have hz : a 0 = (Fintype.card Ω : ℂ) := by simp [a]
  let S := (univ : Finset (AddChar G ℂ)).erase 0
  have he : ∑ χ ∈ S, a χ = -(Fintype.card Ω : ℂ) := by
    have t := add_sum_erase (univ : Finset (AddChar G ℂ)) a (mem_univ 0)
    rw [ha, hz] at t
    exact eq_neg_of_add_eq_zero_right t
  have hle : (Fintype.card G : ℝ) * ‖∑ χ ∈ S, a χ‖ ≤ ∑ _χ ∈ S, (Fintype.card Ω : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun χ hχ ↦ ?_
    have ei : a χ = (∑ x, χ (f x)) * χ (-y) := by
      simp only [a, sub_eq_add_neg, AddChar.map_add_eq_mul, sum_mul]
    rw [ei, norm_mul, AddChar.norm_apply, mul_one]
    exact (h χ (mem_erase.mp hχ).1).le
  rw [he, norm_neg, Complex.norm_natCast, sum_const, nsmul_eq_mul] at hle
  have hcard : S.card < Fintype.card G := by
    dsimp [S]
    rw [card_erase_of_mem (mem_univ _), card_univ, AddChar.card_eq]
    exact Nat.sub_lt Fintype.card_pos (by decide)
  exact (not_le.mpr (mul_lt_mul_of_pos_right
    (show (S.card : ℝ) < Fintype.card G by exact_mod_cast hcard)
    (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card Ω))) hle

omit [Fintype G] in
private lemma small_geom [Finite G] (χ : AddChar G ℂ) (x : G)
    (h : 4 ≤ (q : ℝ) * ‖χ x - 1‖) :
    2 * ‖∑ i : Fin q, χ (i.val • x)‖ ≤ q := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ χ (i • x))]
  simp_rw [AddChar.map_nsmul_eq_pow]
  have hn : 0 < ‖χ x - 1‖ := by
    by_contra! hn
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have b := norm_sub_le ((χ x) ^ q) 1
  rw [norm_pow, AddChar.norm_apply, one_pow, norm_one] at b
  apply le_of_mul_le_mul_right _ hn
  rw [mul_assoc, ← norm_mul, geom_sum_mul]
  linarith

omit [Fintype G] in
private lemma factor {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι] (χ : AddChar G ℂ)
    (f : ι → α → G) :
    ∑ z : ι → α, χ (∑ i, f i (z i)) = ∏ i, ∑ j, χ (f i j) := by
  rw [Fintype.prod_sum (fun i j ↦ χ (f i j))]
  refine sum_congr rfl fun z _ ↦ ?_
  change χ.toMonoidHom (Multiplicative.ofAdd (∑ i, f i (z i))) = _
  rw [ofAdd_sum, map_prod]
  rfl

private def digit (L : Finset G) (z : L → Fin q) : G := ∑ i, (z i).val • i.val

omit [Fintype G] in
private lemma decay [Finite G] [DecidableEq G] (χ : AddChar G ℂ) (L : Finset G)
    (h : ∃ x ∈ L, 4 ≤ (q : ℝ) * ‖χ x - 1‖) :
    2 * ‖∑ z : L → Fin q, χ (digit L z)‖ ≤ (Fintype.card (L → Fin q) : ℝ) := by
  obtain ⟨x, hx, he⟩ := h
  let u : L := ⟨x, hx⟩
  let F (i : L) (j : Fin q) := j.val • i.val
  have hb (i : L) : ‖∑ j, χ (F i j)‖ ≤ q := by
    refine (norm_sum_le _ _).trans ?_
    simp [AddChar.norm_apply]
  change 2 * ‖∑ z : L → Fin q, χ (∑ i, F i (z i))‖ ≤ _
  rw [factor χ F, norm_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hp : (q : ℝ) ^ Fintype.card L = ∏ _i : L, (q : ℝ) := by simp
  rw [hp, ← mul_prod_erase _ _ (mem_univ u),
    ← mul_prod_erase _ (fun _ : L ↦ (q : ℝ)) (mem_univ u), ← mul_assoc]
  exact mul_le_mul (small_geom χ x he) (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    (fun i _ ↦ hb i)) (prod_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg _)

private lemma walk_cover (L : Finset G) (hk : Fintype.card G < 2 ^ k)
    (hq : 0 < q)
    (h : ∀ χ : AddChar G ℂ, χ ≠ 0 → ∃ x ∈ L, 4 ≤ (q : ℝ) * ‖χ x - 1‖) (y : G) :
    ∃ z : Fin k → L → Fin q, ∑ i, digit L (z i) = y := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  apply covers (fun z : Fin k → L → Fin q ↦ ∑ i, digit L (z i)) y
  intro χ hχ
  rw [factor χ (fun (_ : Fin k) (z : L → Fin q) ↦ digit L z), prod_const, card_univ,
    Fintype.card_fin, norm_pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hk' : (Fintype.card G : ℝ) < 2 ^ k := by exact_mod_cast hk
  have hd := pow_le_pow_left₀ (by positivity) (decay χ L (h χ hχ)) k
  rw [mul_pow] at hd
  refine lt_of_le_of_ne ((mul_le_mul_of_nonneg_right hk'.le (by positivity)).trans hd) ?_
  intro he
  have hp : 0 < ‖∑ z : L → Fin q, χ (digit L z)‖ ^ k := by
    by_contra! hn
    have hh : 0 < (Fintype.card (L → Fin q) : ℝ) ^ k :=
      pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
    rw [← he] at hh
    exact hh.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)
  exact (mul_lt_mul_of_pos_right hk' hp).not_ge (hd.trans_eq he.symm)

omit [Fintype G] in
private lemma digit_word [DecidableEq G] (L : Finset G) (hL : L ⊆ B.image g)
    (z : L → Fin q) :
    ∃ n ≤ L.card * q, Word g B n (digit L z) := by
  refine ⟨∑ i, (z i).val, ?_, Word.sum univ (fun i : L ↦ (z i).val • i.val) _ ?_⟩
  · simpa using (sum_le_sum (s := univ) (fun (i : L) _ ↦ (z i).isLt.le))
  · intro i _
    obtain ⟨b, hb, he⟩ := mem_image.mp (hL i.property)
    simpa [he] using (Word.letter (f := g) hb).zsmul ((z i).val : ℤ)

private lemma small_span [DecidableEq G] (S : Finset G) (hk : Fintype.card G < 2 ^ k) :
    ∃ L ⊆ S, L.card ≤ k ∧ S ⊆ L.addSpan := by
  apply exists_subset_addSpan_card_le_of_forall_addDissociated
  intro L _ hl
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← card_powerset]
  refine le_trans ?_ hk.le
  have hi : Set.InjOn (fun U : Finset G ↦ ∑ x ∈ U, x) L.powerset := by
    intro U hU V hV
    exact hl (coe_subset.mpr (mem_powerset.mp hU)) (coe_subset.mpr (mem_powerset.mp hV))
  rw [← card_image_of_injOn hi]
  exact card_le_univ _

private lemma span_bound [DecidableEq G] (χ : AddChar G ℂ) (L : Finset G)
    (h : ∀ x ∈ L, (q : ℝ) * ‖χ x - 1‖ < 4) (y : G) (hy : y ∈ L.addSpan) :
    (q : ℝ) * ‖χ y - 1‖ ≤ 4 * (L.card : ℝ) := by
  obtain ⟨ε, he, rfl⟩ := mem_addSpan.mp hy
  have hn (x : G) : ‖χ (-x) - 1‖ = ‖χ x - 1‖ := by
    rw [show χ (-x) - 1 = χ (-x) * (1 - χ x) by
      rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one],
      norm_mul, AddChar.norm_apply, one_mul, norm_sub_rev]
  have hb (x : G) (hx : x ∈ L) : (q : ℝ) * ‖χ (ε x • x) - 1‖ ≤ 4 := by
    rcases he x with e | e | e
    · rw [e, neg_one_zsmul, hn]; exact (h x hx).le
    · simp [e, AddChar.map_zero_eq_one]
    · rw [e, one_zsmul]; exact (h x hx).le
  clear h hy
  induction L using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a S ha ih =>
    have hi := ih fun x hx ↦ hb x (mem_insert_of_mem hx)
    let v := ∑ x ∈ S, ε x • x
    have ht : ‖χ (ε a • a + v) - 1‖ ≤ ‖χ (ε a • a) - 1‖ + ‖χ v - 1‖ := by
      rw [AddChar.map_add_eq_mul, show χ (ε a • a) * χ v - 1 =
          (χ (ε a • a) - 1) * χ v + (χ v - 1) by ring]
      exact (norm_add_le _ _).trans (by rw [norm_mul, AddChar.norm_apply, mul_one])
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
    dsimp [v]
    linarith [hb a (mem_insert_self _ _)]

omit [Fintype G] in
private lemma argument [Finite G] (χ : AddChar G ℂ) (x : G) :
    ∃ u : ℝ, phase u = χ x ∧ (χ x = 1 → u = 0) ∧ 4 * |u| ≤ ‖χ x - 1‖ := by
  have he : Complex.exp (Complex.I * (χ x).arg) = χ x := by
    simpa [AddChar.norm_apply, mul_comm] using Complex.norm_mul_exp_arg_mul_I (χ x)
  refine ⟨(χ x).arg / (2 * Real.pi), ?_, fun h ↦ by simp [h], ?_⟩
  · rw [phase, Real.fourierChar_apply]
    push_cast
    refine Eq.trans ?_ he
    congr 1
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  · have hh := MathlibExt.Quantum.PhaseEstimationAnalytic.norm_one_sub_exp_ge
      (χ x).arg (Complex.abs_arg_le_pi _)
    rw [he, norm_sub_rev] at hh
    rw [abs_div, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
    refine le_trans (le_of_eq ?_) hh
    field_simp
    ring

/-- Given `|G| < 2^k` and positive `q`, either every element of the finite abelian group `G`
is a signed word on the indexed family `g` over `B` of length at most `k² q`, or a nontrivial
complex character has real phases (in turns) of absolute value at most `k/q` there. The phases
are defined on the entire group and vanish wherever the character takes the value one. -/
public theorem word_cover (g : ℕ → G) (B : Finset ℕ) (hk : Fintype.card G < 2 ^ k) (hq : 0 < q) :
    (∀ y : G, ∃ n ≤ k * (k * q), Word g B n y) ∨
    ∃ (χ : AddChar G ℂ) (u : G → ℝ), χ ≠ 0 ∧ (∀ x, phase (u x) = χ x) ∧
      (∀ x, χ x = 1 → u x = 0) ∧ ∀ b ∈ B, |u (g b)| ≤ (k : ℝ) / q := by
  classical
  obtain ⟨L, hL, hs, ht⟩ := small_span (B.image g) hk
  by_cases h : ∀ χ : AddChar G ℂ, χ ≠ 0 → ∃ x ∈ L, 4 ≤ (q : ℝ) * ‖χ x - 1‖
  · left
    intro y
    obtain ⟨z, rfl⟩ := walk_cover L hk hq h y
    choose n hn hw using fun i ↦ digit_word L hL (z i)
    refine ⟨∑ i, n i, ?_, Word.sum univ _ _ fun i _ ↦ hw i⟩
    calc
      _ ≤ ∑ _i : Fin k, k * q := sum_le_sum fun i _ ↦ (hn i).trans (Nat.mul_le_mul_right q hs)
      _ = _ := by simp
  push Not at h
  obtain ⟨χ, hχ, h⟩ := h
  choose u hu hz he using argument χ
  refine .inr ⟨χ, u, hχ, hu, hz, ?_⟩
  intro b hb
  have h₁ := span_bound χ L h (g b) (ht (mem_image_of_mem g hb))
  have h₂ : (L.card : ℝ) ≤ k := by exact_mod_cast hs
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < q)).mpr
  linarith [mul_le_mul_of_nonneg_left (he (g b)) (Nat.cast_nonneg q)]

end NonAveraging
