/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.Balls

/-!
# Interior energy estimate for harmonic functions on a Cayley graph

Test the Laplace equation against the square of a cutoff times the function. Pairing the two
orientations of each edge bounds the energy of the cutoff function times the solution. A word
then gives a path of vectors indexed by the interior ball, one for each prefix.
-/

noncomputable section

namespace MathlibExt.GroupTheory.PolynomialGrowth

variable {G : Type} [Group G] {m : ℕ} (P : Group.Generators G (Fin m))

private def cutoff (R : ℕ) (x : G) : ℝ := (min R (4 * R - P.wordLength x) : ℕ)

private lemma cut_step {x s : G} (hs : s ∈ ball P 1) (R : ℕ) :
    cutoff P R x - cutoff P R (x * s) ≤ 1 := by
  have h := P.wordLength_mul_le x s
  rw [mem_ball] at hs
  rw [sub_le_iff_le_add]
  unfold cutoff
  exact_mod_cast (show min R (4 * R - P.wordLength x) ≤ 1 + min R (4 * R - P.wordLength (x * s))
    from by omega)

private lemma cut_inner {x : G} {R : ℕ} (h : P.wordLength x ≤ 2 * R) : cutoff P R x = R := by
  unfold cutoff
  rw [min_eq_left (by omega)]

private lemma edge (a b z w : ℝ) (h : a - b ≤ 1) (h' : b - a ≤ 1) :
    0 ≤ (2 * (z - w) * (a ^ 2 * z) + z ^ 2 - (a * z - b * w) ^ 2) +
      (2 * (w - z) * (b ^ 2 * w) + w ^ 2 - (b * w - a * z) ^ 2) := by
  have hab : 0 ≤ 1 - (a - b) ^ 2 := by nlinarith
  have hz := mul_nonneg hab (sq_nonneg z)
  have hw := mul_nonneg hab (sq_nonneg w)
  linarith only [show 0 ≤ (1 - (a - b) ^ 2) * z ^ 2 + (1 - (a - b) ^ 2) * w ^ 2 +
    ((a - b) * (z - w)) ^ 2 from add_nonneg (add_nonneg hz hw) (sq_nonneg _)]

private lemma reverse_edges (R : ℕ) (F : G → G → ℝ)
    (hi : ∀ x, ∀ s ∈ ball P 1, 0 ≤ F x (x * s) + F (x * s) x)
    (ho : ∀ x, ∀ s ∈ ball P 1, x * s ∉ ball P (4 * R) → 0 ≤ F x (x * s)) :
    0 ≤ ∑ x ∈ ball P (4 * R), ∑ s ∈ ball P 1, F x (x * s) := by
  classical
  let T := ball P (4 * R) ×ˢ ball P 1
  let f (p : G × G) := F p.1 (p.1 * p.2)
  let e (p : G × G) := if p.1 * p.2 ∈ ball P (4 * R) then (p.1 * p.2, p.2⁻¹) else p
  have he (p : G × G) (hp : p ∈ T) : e p ∈ T ∧ e (e p) = p ∧ 0 ≤ f p + f (e p) := by
    obtain ⟨x, s⟩ := p
    obtain ⟨hx, hs⟩ := Finset.mem_product.mp hp
    by_cases hy : x * s ∈ ball P (4 * R)
    · have hs' : s⁻¹ ∈ ball P 1 := by simpa using hs
      simpa [T, f, e, hy, hx, hs', -mem_ball] using hi x s hs
    · have hn := ho x s hs hy
      simpa [T, f, e, hy, hx, hs, -mem_ball] using add_nonneg hn hn
  have h : (∑ p ∈ T, f (e p)) = ∑ p ∈ T, f p :=
    Finset.sum_bij' (fun p _ => e p) (fun p _ => e p) (fun p h => (he p h).1)
      (fun p h => (he p h).1) (fun p h => (he p h).2.1) (fun p h => (he p h).2.1)
      (fun _ _ => rfl)
  have hh := Finset.sum_nonneg (s := T) (f := fun p => f p + f (e p))
    fun p hp => (he p hp).2.2
  rw [Finset.sum_add_distrib, h] at hh
  rw [← Finset.sum_product']
  change 0 ≤ ∑ p ∈ T, f p
  linarith

private theorem interior (u : harmonic P) (R : ℕ) :
    (R : ℝ) ^ 2 * (∑ x ∈ ball P (2 * R), ∑ s ∈ ball P 1, (u.val (x * s) - u.val x) ^ 2) ≤
      (ball P 1).card * mass P (4 * R) u := by
  let a := cutoff P R
  let v := u.val
  let F (x y : G) := 2 * (v x - v y) * (a x ^ 2 * v x) + v x ^ 2 - (a x * v x - a y * v y) ^ 2
  have hF := reverse_edges P R F (by
    intro x s hs
    apply edge _ _ _ _ (cut_step P hs R)
    simpa [a] using cut_step P (x := x * s) (s := s⁻¹) (by simpa using hs) R) (by
    intro x s hs h
    rw [mem_ball] at hs h
    have hl := P.wordLength_mul_le x s
    have hx : a x = 0 := by
      unfold a cutoff
      rw [Nat.sub_eq_zero_of_le (by omega), min_zero, Nat.cast_zero]
    have hy : a (x * s) = 0 := by
      unfold a cutoff
      rw [Nat.sub_eq_zero_of_le (by omega), min_zero, Nat.cast_zero]
    simpa [F, hx, hy] using sq_nonneg (v x))
  let E (x : G) := ∑ s ∈ ball P 1, (a x * v x - a (x * s) * v (x * s)) ^ 2
  have hf (x : G) : (∑ s ∈ ball P 1, F x (x * s)) = (ball P 1).card * v x ^ 2 - E x := by
    have hz : ∑ s ∈ ball P 1, (v x - v (x * s)) = 0 := by
      simp_rw [← neg_sub (v (x * _) ) (v x), Finset.sum_neg_distrib]
      exact neg_eq_zero.mpr (u.property.2.1 x)
    simp only [F, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hz, mul_zero, zero_mul, zero_add, Finset.sum_const, nsmul_eq_mul, E]
  simp_rw [hf] at hF
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_nonneg] at hF
  refine le_trans ?_ hF
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (ball_mono P (by omega : 2 * R ≤ 4 * R))
    (fun x _ _ => Finset.sum_nonneg fun s _ => sq_nonneg _ ) (f := E))
  apply Finset.sum_le_sum
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  change _ ≤ (cutoff P R x * v x - cutoff P R (x * s) * v (x * s)) ^ 2
  rw [mem_ball] at hx hs
  have hl := P.wordLength_mul_le x s
  by_cases hR : R = 0
  · simp [hR, cutoff]
  have hx' := cut_inner P (x := x) (R := R) (by omega)
  have hy : cutoff P R (x * s) = R := by
    unfold cutoff
    rw [min_eq_left (by omega)]
  rw [hx', hy]
  unfold v
  exact le_of_eq (by ring)

/-- For a normalized Lipschitz harmonic function and a word of length at most `r ≤ R`, the
square mass of its right translation difference on the radius `R` ball, multiplied by `R²`,
is bounded by `r²` times the number of steps times the square mass on the radius `4 * R` ball. -/
public theorem translation_bound (u : harmonic P) {r R : ℕ} (hr : r ≤ R) {y : G}
    (hy : y ∈ ball P r) :
    (R : ℝ) ^ 2 * (∑ x ∈ ball P R, (u.val (x * y) - u.val x) ^ 2) ≤
      (r : ℝ) ^ 2 * (ball P 1).card * mass P (4 * R) u := by
  classical
  let E := ∑ x ∈ ball P (2 * R), ∑ s ∈ ball P 1, (u.val (x * s) - u.val x) ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun s _ => sq_nonneg _
  let v (g : G) : EuclideanSpace ℝ (ball P R) := WithLp.toLp 2 fun x => u.val (x.val * g)
  have hnorm (g h : G) : ‖v g - v h‖ ^ 2 =
      ∑ x ∈ ball P R, (u.val (x * g) - u.val (x * h)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact Finset.sum_coe_sort _ (fun x => (u.val (x * g) - u.val (x * h)) ^ 2)
  have step (g : G) (hg : P.wordLength g ≤ R) (s : G) (hs : s ∈ ball P 1) :
      ‖v (g * s) - v g‖ ≤ Real.sqrt E := by
    rw [Real.le_sqrt (norm_nonneg _) hE, hnorm]
    refine Finset.sum_le_sum_of_injOn (· * g) (Equiv.mulRight g).injective.injOn ?_ ?_ ?_
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rw [mem_ball] at hx ⊢
      have := P.wordLength_mul_le x g
      omega
    · intro x hx
      rw [← mul_assoc]
      exact Finset.single_le_sum (f := fun t => (u.val (x * g * t) - u.val (x * g)) ^ 2)
        (fun _ _ => sq_nonneg _) hs
    · exact fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have path (l : List (Fin m × Bool)) (g : G) (hl : P.wordLength g + l.length ≤ R) :
      ‖v (g * P.wordProd l) - v g‖ ≤ l.length * Real.sqrt E := by
    induction l generalizing g with
    | nil => simp
    | cons a l ih =>
      obtain ⟨i, b⟩ := a
      have hs := letter_mem P i b
      have hx := (mem_ball P).mp hs
      have hg := P.wordLength_mul_le g (cond b (P.val i) (P.val i)⁻¹)
      rw [List.length_cons] at hl
      rw [P.wordProd_cons, ← mul_assoc, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      rw [← sub_add_sub_cancel _ (v (g * cond b (P.val i) (P.val i)⁻¹)) (v g)]
      exact (norm_add_le _ _).trans
        (add_le_add (ih _ (by omega)) (step g (by omega) _ hs))
  obtain ⟨l, hl, rfl⟩ := (P.wordLength_le_iff y).mp ((mem_ball P).mp hy)
  have hp := path l 1 (by simp [hl.trans hr])
  rw [one_mul] at hp
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hp.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (Real.sqrt_nonneg E))) 2
  rw [hnorm, mul_pow, Real.sq_sqrt hE] at hsq
  simp only [mul_one] at hsq
  calc
    _ ≤ (R : ℝ) ^ 2 * ((r : ℝ) ^ 2 * E) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = (r : ℝ) ^ 2 * ((R : ℝ) ^ 2 * E) := mul_left_comm _ _ _
    _ ≤ (r : ℝ) ^ 2 * ((ball P 1).card * mass P (4 * R) u) :=
      mul_le_mul_of_nonneg_left (interior P u R) (sq_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

end MathlibExt.GroupTheory.PolynomialGrowth
