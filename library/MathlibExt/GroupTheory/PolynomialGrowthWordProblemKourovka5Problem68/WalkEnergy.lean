/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.Balls

/-!
# Small Laplacians on finitely supported functions

If the squared Laplacian controlled the Dirichlet energy from below, the lazy random walk
would decrease energy geometrically. But after `n` steps the function still has sum one and
is supported on the radius `n` ball. Comparison with a zero just outside this ball gives
a polynomial lower bound on the energy.
-/

noncomputable section

namespace MathlibExt.GroupTheory.PolynomialGrowth

open Filter Topology

variable {G : Type} {m : ℕ}

/-- The finite scalar product, summed on the support of the first factor. -/
@[expose] public def pairing (f g : G →₀ ℝ) : ℝ := ∑ x ∈ f.support, f x * g x

section
variable [Group G]

/-- Right translation of a finitely supported function. -/
@[expose] public def shift (s : G) (f : G →₀ ℝ) : G →₀ ℝ :=
  f.equivMapDomain (Equiv.mulRight s).symm

/-- Evaluation after right translation. -/
@[simp] public lemma shift_apply (s : G) (f : G →₀ ℝ) (x : G) : shift s f x = f (x * s) := by
  rw [shift, Finsupp.equivMapDomain_apply]; rfl

end

private lemma pairing_on (f g : G →₀ ℝ) {s : Finset G} (hs : f.support ⊆ s) :
    pairing f g = ∑ x ∈ s, f x * g x :=
  f.sum_of_support_subset hs (fun x a => a * g x) (by simp)

private lemma pairing_comm (f g : G →₀ ℝ) : pairing f g = pairing g f := by
  classical
  rw [pairing_on f g (Finset.subset_union_left (s₂ := g.support)),
    pairing_on g f (Finset.subset_union_right (s₁ := f.support))]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Subtraction in the first argument of the finite scalar product. -/
public lemma pairing_sub (f g h : G →₀ ℝ) : pairing (f - g) h = pairing f h - pairing g h := by
  exact map_sub (Finsupp.linearCombination ℝ (⇑h)) f g

private lemma pairing_sub_right (f g h : G →₀ ℝ) :
    pairing f (g - h) = pairing f g - pairing f h := by
  simp only [pairing, Finsupp.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma pairing_smul (a : ℝ) (f g : G →₀ ℝ) : pairing (a • f) g = a * pairing f g :=
  map_smul (Finsupp.linearCombination ℝ (⇑g)) a f

private lemma pairing_nonneg (f : G →₀ ℝ) : 0 ≤ pairing f f :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

variable [Group G]

private lemma adjoint_shift (s : G) (f g : G →₀ ℝ) :
    pairing (shift s f) g = pairing f (shift s⁻¹ g) := by
  change (shift s f).sum (fun x a => a * g x) = _
  rw [shift, Finsupp.sum_equivMapDomain]
  simp [Finsupp.sum, pairing]

/-- Right translation preserves the square norm. -/
public lemma shift_sq (s : G) (f : G →₀ ℝ) : pairing (shift s f) (shift s f) = pairing f f := by
  rw [adjoint_shift]
  congr 1
  ext x
  simp

omit [Group G] in
/-- Cauchy–Schwarz for the finite scalar product. -/
public lemma pairing_sq (f g : G →₀ ℝ) : pairing f g ^ 2 ≤ pairing f f * pairing g g := by
  classical
  let s := f.support ∪ g.support
  have hf : f.support ⊆ s := Finset.subset_union_left
  have hg : g.support ⊆ s := Finset.subset_union_right
  rw [pairing_on _ _ hf, pairing_on _ _ hf, pairing_on _ _ hg]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq s (⇑f) (⇑g)

variable (P : Group.Generators G (Fin m))

/-- The negative Laplacian on finitely supported functions. -/
@[expose] public def defect (f : G →₀ ℝ) := ∑ s ∈ ball P 1, (f - shift s f)

private lemma pair_defect (f g : G →₀ ℝ) :
    pairing (defect P f) g = ∑ s ∈ ball P 1, (pairing f g - pairing (shift s f) g) := by
  unfold defect
  simp_rw [← pairing_sub]
  exact map_sum (Finsupp.linearCombination ℝ (⇑g)) _ _

private lemma adjoint (f g : G →₀ ℝ) : pairing (defect P f) g = pairing f (defect P g) := by
  rw [pairing_comm f, pair_defect, pair_defect]
  refine Finset.sum_bij' (fun s _ => s⁻¹) (fun s _ => s⁻¹)
    (by simp) (by simp) (by simp) (by simp) ?_
  intro s _
  rw [adjoint_shift, pairing_comm f, pairing_comm f]

/-- The sum of squared edge increments is twice the Dirichlet energy. -/
public lemma energy (f : G →₀ ℝ) :
    ∑ s ∈ ball P 1, pairing (shift s f - f) (shift s f - f) = 2 * pairing f (defect P f) := by
  rw [pairing_comm f (defect _ _), pair_defect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [pairing_sub, pairing_sub_right, pairing_sub_right, shift_sq, pairing_comm f (shift _ _)]
  ring

private lemma energy_nonneg (f : G →₀ ℝ) : 0 ≤ pairing f (defect P f) := by
  have h : 0 ≤ ∑ s ∈ ball P 1, pairing (shift s f - f) (shift s f - f) :=
    Finset.sum_nonneg fun _ _ => pairing_nonneg _
  rw [energy] at h
  linarith

private lemma energy_le (f : G →₀ ℝ) :
    pairing f (defect P f) ≤ 2 * (ball P 1).card * pairing f f := by
  rw [pairing_comm f (defect _ _), pair_defect, mul_comm 2, mul_assoc, ← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro s _
  have h := pairing_sq (shift s f) f
  rw [shift_sq] at h
  nlinarith [pairing_nonneg f, sq_nonneg (pairing f f + pairing (shift s f) f)]

private def walk (a : ℝ) (f : G →₀ ℝ) := f - a • defect P f

private lemma walk_energy (a : ℝ) (f : G →₀ ℝ) :
    pairing (walk P a f) (defect P (walk P a f)) = pairing f (defect P f) -
      2 * a * pairing (defect P f) (defect P f) +
      a ^ 2 * pairing (defect P f) (defect P (defect P f)) := by
  rw [walk, pairing_sub, pairing_smul, ← adjoint, ← adjoint (g := f - _),
    pairing_sub_right, pairing_sub_right, pairing_comm _ (a • _), pairing_comm _ (a • _),
    pairing_smul, pairing_smul, adjoint, adjoint, pairing_comm f (defect _ (defect _ _)),
    adjoint]
  ring

private def total : (G →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun _ => 1)

private lemma total_walk (a : ℝ) (f : G →₀ ℝ) : total (walk P a f) = total f := by
  have hs (s : G) : total (shift s f) = total f := by
    simp only [total, Finsupp.linearCombination_apply, shift, Finsupp.sum_equivMapDomain]
  simp only [walk, map_sub, map_smul, defect, map_sum, hs, sub_self, Finset.sum_const_zero,
    smul_zero, sub_zero]

private lemma walk_support (a : ℝ) {f : G →₀ ℝ} {n : ℕ} (hf : f.support ⊆ ball P n) :
    (walk P a f).support ⊆ ball P (n + 1) := by
  intro x hx
  by_contra h
  rw [Finsupp.mem_support_iff] at hx
  apply hx
  rw [mem_ball] at h
  have hz (z : G) (hz : n < P.wordLength z) : f z = 0 := by
    by_contra he
    exact hz.not_ge ((mem_ball P).mp (hf (Finsupp.mem_support_iff.mpr he)))
  have hx' := hz x (by omega)
  have hd : defect P f x = 0 := by
    rw [defect, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro s hs
    rw [mem_ball] at hs
    have h' := P.wordLength_mul_le (x * s) s⁻¹
    rw [mul_inv_cancel_right, P.wordLength_inv] at h'
    rw [Finsupp.sub_apply, shift_apply, hz _ (by omega : n < P.wordLength (x * s)), hx', sub_self]
  simp only [walk, Finsupp.sub_apply, Finsupp.smul_apply, hd, smul_zero, sub_zero, hx']

private lemma outside [Infinite G] (n : ℕ) : ∃ y : G, y ∉ ball P n ∧ y ∈ ball P (n + 1) := by
  by_contra! h
  have hstep (x : G) (hx : x ∈ ball P n) (s : G) (hs : s ∈ ball P 1) : x * s ∈ ball P n := by
    by_contra hxs
    exact h _ hxs ((mem_ball P).mpr ((P.wordLength_mul_le x s).trans
      (Nat.add_le_add ((mem_ball P).mp hx) ((mem_ball P).mp hs))))
  have path (l : List (Fin m × Bool)) (x : G) (hx : x ∈ ball P n) :
      x * P.wordProd l ∈ ball P n := by
    induction l generalizing x with
    | nil => simpa using hx
    | cons a l ih =>
      obtain ⟨i, b⟩ := a
      rw [P.wordProd_cons, ← mul_assoc]
      exact ih _ (hstep _ hx _ (letter_mem P i b))
  obtain ⟨r, hr⟩ := large_ball P (ball P n).card
  apply hr.not_ge
  apply Finset.card_le_card
  intro x _
  obtain ⟨l, rfl⟩ := P.wordProd_surjective x
  simpa using path l 1 (by simp)

private lemma lower [Infinite G] {f : G →₀ ℝ} {n : ℕ} (hf : f.support ⊆ ball P n)
    (ht : total f = 1) :
    1 ≤ ((P.growth n : ℝ) * (2 * n + 1)) ^ 2 * (2 * pairing f (defect P f)) := by
  let E := 2 * pairing f (defect P f)
  have hE : 0 ≤ E := mul_nonneg (by norm_num) (energy_nonneg P f)
  have edge (x : G) (s : G) (hs : s ∈ ball P 1) : |f (x * s) - f x| ≤ Real.sqrt E := by
    rw [Real.le_sqrt (abs_nonneg _) hE, sq_abs]
    unfold E
    rw [← energy]
    refine le_trans ?_ (Finset.single_le_sum (f := fun t => pairing (shift t f - f) (shift t f - f))
      (fun _ _ => pairing_nonneg _) hs)
    let v := shift s f - f
    change _ ≤ pairing v v
    rw [← shift_apply s, ← Finsupp.sub_apply, sq]
    by_cases hx : x ∈ v.support
    · exact Finset.single_le_sum (f := fun z => v z * v z) (fun _ _ => mul_self_nonneg _) hx
    · have hz : v x = 0 := not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hx)
      change v x * v x ≤ _
      rw [hz, zero_mul]
      exact pairing_nonneg v
  obtain ⟨y, hy, hy'⟩ := outside P n
  have hy0 : f y = 0 := not_ne_iff.mp fun h => hy (hf (Finsupp.mem_support_iff.mpr h))
  have hsum : ∑ x ∈ ball P n, f x = 1 := by
    rw [← ht, total, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset f hf _ (by simp)]
    simp
  have hx (x : G) (hx : x ∈ ball P n) : f x ≤ (2 * n + 1 : ℝ) * Real.sqrt E := by
    have hxy := P.wordLength_mul_le y⁻¹ x
    rw [P.wordLength_inv] at hxy
    rw [mem_ball] at hy' hx
    have h := along_word P f edge y (y⁻¹ * x)
    rw [mul_inv_cancel_left, hy0, sub_zero] at h
    exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show P.wordLength (y⁻¹ * x) ≤ 2 * n + 1 by omega)) (Real.sqrt_nonneg _)))
  have hh := (ball P n).sum_le_card_nsmul (⇑f) _ hx
  rw [hsum, nsmul_eq_mul, card_ball, ← mul_assoc] at hh
  simpa only [one_pow, mul_pow, Real.sq_sqrt hE] using pow_le_pow_left₀ zero_le_one hh 2

/-- A finitely supported function can have arbitrarily small squared defect relative to its
Dirichlet energy on an infinite group of polynomial growth. -/
public theorem small_defect [Infinite G] (hp : P.HasPolynomialGrowth) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : G →₀ ℝ, pairing (defect P f) (defect P f) < ε * pairing f (defect P f) := by
  classical
  by_contra! h
  obtain ⟨_, C, d, hg⟩ := hp
  let M : ℝ := 2 * (ball P 1).card
  have hM : 0 < M := mul_pos (by norm_num) (Nat.cast_pos.mpr (ball_pos P 1))
  let a := M⁻¹
  let q := 1 - min (a * ε) 1
  have ha : 0 < a := inv_pos.mpr hM
  have hq : 0 ≤ q := sub_nonneg.mpr (min_le_right _ _)
  have hq' : q < 1 := sub_lt_self _ (lt_min (by positivity) zero_lt_one)
  let E (f : G →₀ ℝ) := pairing f (defect P f)
  have hd (f : G →₀ ℝ) : E (walk P a f) ≤ q * E f := by
    have hl : E (defect P f) ≤ M * pairing (defect P f) (defect P f) := energy_le P _
    have eq : a ^ 2 * M = a := by rw [sq, mul_assoc, show a * M = 1 from inv_mul_cancel₀ hM.ne',
      mul_one]
    have he := mul_le_mul_of_nonneg_left hl (sq_nonneg a)
    rw [← mul_assoc, eq] at he
    have hs := mul_le_mul_of_nonneg_right (min_le_left (a * ε) 1) (energy_nonneg P f)
    unfold E q at *
    rw [walk_energy]
    linarith only [he, hs, mul_le_mul_of_nonneg_left (h f) ha.le]
  let f := Finsupp.single (1 : G) (1 : ℝ)
  have aux (n : ℕ) : ∃ g : G →₀ ℝ, g.support ⊆ ball P n ∧ total g = 1 ∧ E g ≤ q ^ n * E f := by
    induction n with
    | zero => exact ⟨f, by simp [f], by simp [f, total], by simp⟩
    | succ n ih =>
      obtain ⟨g, hs, ht, he⟩ := ih
      refine ⟨walk P a g, walk_support P a hs, (total_walk P a g).trans ht, (hd g).trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left he hq
  let B := ((C : ℝ) * 2 ^ d * 3) ^ 2 * (2 * E f)
  have hlim : Tendsto (fun n : ℕ => B * ((n : ℝ) ^ ((d + 1) * 2) * q ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one ((d + 1) * 2) hq hq').const_mul B
  obtain ⟨n, hn, hn'⟩ := ((hlim.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨g, hs, ht, he⟩ := aux n
  have hvol : (P.growth n : ℝ) * (2 * n + 1) ≤ C * 2 ^ d * 3 * (n : ℝ) ^ (d + 1) := by
    have hb : P.growth n * (2 * n + 1) ≤ C * (2 * n) ^ d * (3 * n) := by
      refine (Nat.mul_le_mul (hg n) (by omega : 2 * n + 1 ≤ 3 * n)).trans ?_
      gcongr
      omega
    rw [mul_pow] at hb
    exact_mod_cast (hb.trans_eq (by rw [pow_succ]; ring : _ = C * 2 ^ d * 3 * n ^ (d + 1)))
  apply hn.not_ge
  refine (lower P hs ht).trans ?_
  calc
    _ ≤ ((C : ℝ) * 2 ^ d * 3 * (n : ℝ) ^ (d + 1)) ^ 2 * (2 * (q ^ n * E f)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hvol _) (mul_le_mul_of_nonneg_left he
        (by norm_num)) (mul_nonneg (by norm_num) (energy_nonneg P g)) (sq_nonneg _)
    _ = _ := by unfold B; rw [pow_mul]; ring

end MathlibExt.GroupTheory.PolynomialGrowth
