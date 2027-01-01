/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm

/-!
# Scores relative to a reference

Systems are compared on $n$ tasks with positive scores: each score is divided by the score of a
reference system and the ratios are averaged. Does the order of two systems depend on the reference,
and which averages do not depend on it?

* `meanRatio`: the arithmetic mean $\frac{1}{n} \sum_i x_i / r_i$ of the ratios of the scores $x$ to
  a reference $r$, equal to $0$ when $n = 0$.
* `geomMean`: the geometric mean $\left(\prod_i x_i\right)^{1/n}$, equal to $1$ when $n = 0$.
* `arithmetic_mean_depends_on_reference`: some positive reference puts $x$ strictly ahead of $y$ in
  the arithmetic mean of the ratios exactly when $x$ has a larger score on some task; for positive
  scores with equal products and $x \ne y$, each system is strictly behind the other when it is
  itself the reference.
* `geometric_mean_ignores_reference`: the geometric mean of the ratios is the quotient of the
  geometric means, so the order it gives is that of the products, whatever the reference.
* `symmetric_scale_free_comparison`: for $n \ge 1$ tasks, a comparison of positive score vectors
  that is transitive, makes every vector indifferent to its own permutations of the tasks, is
  preserved when one task of both vectors is multiplied by the same positive number, and is the
  usual order on constant vectors, is the comparison of the products; neither completeness nor
  continuity is assumed. For $n = 0$ no relation has these properties.
* `weighted_product_comparison`: the comparison of weighted products of nonnegative scores is
  unchanged when one task of both vectors is multiplied by the same positive number, agrees with the
  order of positive constant vectors exactly when the weights have a positive sum, and is unchanged
  by permuting the tasks of a vector when the weights are equal. With unit weights and $n \ge 1$,
  the comparison of products therefore has the four properties of the characterization.

**Reading.** A table of ratios to a baseline system, averaged arithmetically, can be turned around
by changing the baseline: of two different systems with positive scores and equal products, each is
behind the other when it is itself the baseline. The order given by the geometric mean of the ratios
does not depend on the baseline, and for $n \ge 1$ tasks the comparison of products is the only
comparison of positive score vectors that is transitive, makes every vector indifferent to its own
permutations of the tasks, is preserved when one task of both vectors is multiplied by the same
positive number, and is the usual order on constant vectors. Not claimed: that a mean of ratios,
arithmetic or geometric, is the right summary of a table of scores, and anything on scores that can
be $0$ or negative in the characterization, on weights chosen for the tasks, or on statistical noise
in the scores.

## References

* P. J. Fleming and J. J. Wallace, *How not to lie with statistics: the correct way to summarize
  benchmark results*, Communications of the ACM 29, 1986 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ScoresRelativeToAReference

open Finset

/-- **Arithmetic mean of the ratios to a reference.** For a reference $r$ and scores $x$ on $n$
tasks, the arithmetic mean of the ratios is $\frac{1}{n} \sum_{i=1}^n x_i / r_i$; it is $0$ when
$n = 0$, and a ratio with $r_i = 0$ is read as $0$.

Source: for the arithmetic mean of normalized benchmark results, see P. J. Fleming and J. J.
Wallace, *How not to lie with statistics: the correct way to summarize benchmark results*,
Communications of the ACM 29, 1986 (not read; unverified). -/
noncomputable def meanRatio {n : ℕ} (r x : Fin n → ℝ) : ℝ := (∑ i, x i / r i) / n

/-- **Geometric mean.** For scores $x$ on $n$ tasks, the geometric mean is $\left(\prod_{i=1}^n
x_i\right)^{1/n}$, a real power: it is $1$ when $n = 0$, $0$ when $n \ge 1$ and the product is $0$,
and $|P|^{1/n}\cos(\pi/n)$ when the product $P$ is negative. It is used for nonnegative scores.

Source: for the geometric mean of benchmark results, see P. J. Fleming and J. J. Wallace, *How not
to lie with statistics: the correct way to summarize benchmark results*, Communications of the ACM
29, 1986 (not read; unverified). -/
noncomputable def geomMean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∏ i, x i) ^ ((n : ℝ)⁻¹)

/-- **The order of two systems by the arithmetic mean of their ratios to a reference can depend on
the reference.** Let $x$ and $y$ be real scores on $n$ tasks, and write
$A_r(x) = \frac{1}{n} \sum_{i=1}^n x_i / r_i$ for the arithmetic mean of the ratios of $x$ to a
reference $r$.

1. Some reference $r$ with $r_i > 0$ for every task gives $A_r(y) < A_r(x)$ exactly when $y_i < x_i$
   for some task $i$. Hence, when each of $x$ and $y$ has a strictly larger score than the other on
   some task, for each of the two systems there is a reference that puts it strictly ahead of the
   other.
2. If all scores of $x$ and $y$ are positive, $\prod_i x_i = \prod_i y_i$ and $x \ne y$, then each
   system is strictly behind the other when it is itself the reference: $A_x(x) = 1 < A_x(y)$ and
   $A_y(y) = 1 < A_y(x)$.

Source: that the arithmetic mean of scores normalized by a reference system can order two systems
differently for different references is pointed out in P. J. Fleming and J. J. Wallace, *How not to
lie with statistics: the correct way to summarize benchmark results*, Communications of the ACM 29,
1986 (not read; unverified). Derived here: items 1 and 2 in this form, with their proofs. -/
theorem arithmetic_mean_depends_on_reference {n : ℕ} (x y : Fin n → ℝ) :
    ((∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧ meanRatio r y < meanRatio r x) ↔ ∃ i, y i < x i) ∧
    ((∀ i, 0 < x i) → (∀ i, 0 < y i) → ∏ i, x i = ∏ i, y i → x ≠ y →
      meanRatio x x = 1 ∧ 1 < meanRatio x y ∧ meanRatio y y = 1 ∧ 1 < meanRatio y x) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨r, hr, hlt⟩
    by_contra h
    push Not at h
    have : meanRatio r x ≤ meanRatio r y := by
      unfold meanRatio
      exact div_le_div_of_nonneg_right
        (sum_le_sum fun i _ => div_le_div_of_nonneg_right (h i) (hr i).le) (Nat.cast_nonneg n)
    linarith
  · rintro ⟨i, hi⟩
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, |x k - y k| := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := hS ▸ sum_nonneg fun k _ => abs_nonneg _
    obtain ⟨ε, hε⟩ : ∃ ε, ε = (x i - y i) / (S + 1) := ⟨_, rfl⟩
    have hε0 : 0 < ε := hε ▸ div_pos (by linarith) (by linarith)
    refine ⟨Function.update (fun _ => 1) i ε, fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · subst hk
        simpa using hε0
      · simp [hk]
    · have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
      unfold meanRatio
      rw [div_lt_div_iff_of_pos_right hn, ← sub_pos, ← sum_sub_distrib,
        ← add_sum_erase univ _ (mem_univ i)]
      simp only [Function.update_self]
      have hrest : ∀ k ∈ univ.erase i, x k / Function.update (fun _ => (1 : ℝ)) i ε k -
          y k / Function.update (fun _ => (1 : ℝ)) i ε k = x k - y k := fun k hk => by
        rw [Function.update_of_ne (ne_of_mem_erase hk)]
        simp
      rw [sum_congr rfl hrest]
      have hmain : x i / ε - y i / ε = S + 1 := by
        rw [← sub_div, hε]
        field_simp
      have h1 : |∑ k ∈ univ.erase i, (x k - y k)| ≤ ∑ k ∈ univ.erase i, |x k - y k| :=
        abs_sum_le_sum_abs _ _
      have h2 : ∑ k ∈ univ.erase i, |x k - y k| ≤ S :=
        hS ▸ sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => abs_nonneg _
      linarith [neg_abs_le (∑ k ∈ univ.erase i, (x k - y k))]
  · intro hx hy hprod hne
    have hn : 0 < n := by
      by_contra h
      push Not at h
      exact hne (funext fun i => absurd i.isLt (by omega))
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have self : ∀ v : Fin n → ℝ, (∀ i, 0 < v i) → meanRatio v v = 1 := by
      intro v hv
      unfold meanRatio
      rw [sum_congr rfl fun i _ => div_self (hv i).ne', sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, div_self hn'.ne']
    have amgm : ∀ u v : Fin n → ℝ, (∀ i, 0 < u i) → (∀ i, 0 < v i) → ∏ i, u i = ∏ i, v i →
        u ≠ v → 1 < meanRatio u v := by
      intro u v hu hv hp huv
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ u j := by
        by_contra h
        push Not at h
        exact huv (funext fun i => (h i).symm)
      unfold meanRatio
      rw [lt_div_iff₀ hn', one_mul]
      have hlog : ∑ i, Real.log (v i / u i) = 0 := by
        rw [← Real.log_prod (fun i _ => (div_pos (hv i) (hu i)).ne'), prod_div_distrib, hp,
          div_self (prod_pos fun i _ => hv i).ne', Real.log_one]
      have hlt : ∑ i, Real.log (v i / u i) < ∑ i, (v i / u i - 1) := by
        apply sum_lt_sum
        · intro i _
          exact Real.log_le_sub_one_of_pos (div_pos (hv i) (hu i))
        · refine ⟨j, mem_univ _, Real.log_lt_sub_one_of_pos (div_pos (hv j) (hu j)) ?_⟩
          rwa [ne_eq, div_eq_one_iff_eq (hu j).ne']
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlt
      linarith
    exact ⟨self x hx, amgm x y hx hy hprod hne, self y hy, amgm y x hy hx hprod.symm (Ne.symm hne)⟩

/-- **For nonnegative scores, the order of two systems by the geometric mean of their ratios to a
positive reference does not depend on that reference.** Let $x$ and $y$ be scores with $x_i \ge 0$
and $y_i \ge 0$ on $n$ tasks, let $r$ be a reference with $r_i > 0$ for every task, write $x/r$ for
the vector of the ratios $x_i / r_i$ and $G(v) = \left(\prod_{i=1}^n v_i\right)^{1/n}$ for the
geometric mean, with $G(v) = 1$ when $n = 0$.

1. $G(x/r) = G(x)/G(r)$.
2. $G(x/r) \le G(y/r)$ exactly when $\prod_i x_i \le \prod_i y_i$.
3. $G(x/r) = G(y/r)$ exactly when $\prod_i x_i = \prod_i y_i$.

Source: for positive benchmark scores on a nonempty set of tasks, the geometric mean of the ratios
is the ratio of the geometric means, giving the same order whatever the positive reference: P. J.
Fleming and J. J. Wallace, *How not to lie with statistics: the correct way to summarize benchmark
results*, Communications of the ACM 29, 1986 (not read; unverified). Derived here: the case of
nonnegative scores and of no task, with its proof. -/
theorem geometric_mean_ignores_reference {n : ℕ} {x y r : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (hr : ∀ i, 0 < r i) :
    geomMean (fun i => x i / r i) = geomMean x / geomMean r ∧
    (geomMean (fun i => x i / r i) ≤ geomMean (fun i => y i / r i) ↔ ∏ i, x i ≤ ∏ i, y i) ∧
    (geomMean (fun i => x i / r i) = geomMean (fun i => y i / r i) ↔ ∏ i, x i = ∏ i, y i) := by
  have hP : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ ∏ i, v i := fun v hv =>
    prod_nonneg fun i _ => hv i
  have hdiv : ∀ v : Fin n → ℝ, ∏ i, v i / r i = (∏ i, v i) / ∏ i, r i := fun v =>
    prod_div_distrib _ _
  have hR : 0 < ∏ i, r i := prod_pos fun i _ => hr i
  refine ⟨?_, ?_, ?_⟩
  · simp only [geomMean]
    rw [hdiv, Real.div_rpow (hP x hx) hR.le]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [geomMean]
    · simp only [geomMean]
      rw [Real.rpow_le_rpow_iff (hP _ fun i => div_nonneg (hx i) (hr i).le)
        (hP _ fun i => div_nonneg (hy i) (hr i).le) (by positivity), hdiv, hdiv,
        div_le_div_iff_of_pos_right hR]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [geomMean]
    · simp only [geomMean]
      rw [Real.rpow_left_inj (hP _ fun i => div_nonneg (hx i) (hr i).le)
        (hP _ fun i => div_nonneg (hy i) (hr i).le) (by positivity), hdiv, hdiv,
        div_left_inj₀ hR.ne']

-- Multiplying both vectors task by task by a positive vector keeps the comparison.
private theorem rel_mul {n : ℕ} {R : (Fin n → ℝ) → (Fin n → ℝ) → Prop}
    (hscale : ∀ x y, (∀ i, 0 < x i) → (∀ i, 0 < y i) → ∀ i t, 0 < t → R x y →
      R (Function.update x i (t * x i)) (Function.update y i (t * y i)))
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) (h : R x y) : R (fun k => w k * x k) (fun k => w k * y k) := by
  classical
  have key : ∀ s : Finset (Fin n), R (fun k => (if k ∈ s then w k else 1) * x k)
      (fun k => (if k ∈ s then w k else 1) * y k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h
    | insert a s ha ih =>
      have hpos : ∀ v : Fin n → ℝ, (∀ i, 0 < v i) → ∀ k,
          0 < (if k ∈ s then w k else 1) * v k := by
        intro v hv k
        split_ifs
        · exact mul_pos (hw k) (hv k)
        · simpa using hv k
      have e : ∀ v : Fin n → ℝ, (fun k => (if k ∈ insert a s then w k else 1) * v k) =
          Function.update (fun k => (if k ∈ s then w k else 1) * v k) a
            (w a * ((if a ∈ s then w a else 1) * v a)) := by
        intro v
        funext k
        by_cases hk : k = a
        · subst hk
          simp [ha]
        · simp [hk]
      rw [e x, e y]
      exact hscale _ _ (hpos x hx) (hpos y hy) a (w a) (hw a) ih
  simpa using key univ

-- Every positive vector is indifferent to a constant vector whose `n`-th power is its product.
private theorem rel_const {n : ℕ} {R : (Fin n → ℝ) → (Fin n → ℝ) → Prop}
    (htrans : ∀ x y z, (∀ i, 0 < x i) → (∀ i, 0 < y i) → (∀ i, 0 < z i) →
      R x y → R y z → R x z)
    (hperm : ∀ x, (∀ i, 0 < x i) → ∀ σ : Equiv.Perm (Fin n), R x (x ∘ σ))
    (hscale : ∀ x y, (∀ i, 0 < x i) → (∀ i, 0 < y i) → ∀ i t, 0 < t → R x y →
      R (Function.update x i (t * x i)) (Function.update y i (t * y i)))
    (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) (k₀ : Fin n) :
    ∃ a : ℝ, 0 < a ∧ a ^ n = ∏ i, z i ∧ R z (fun _ => a) ∧ R (fun _ => a) z := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (Equiv.Perm (Fin n)) := ⟨_, rfl⟩
  have hN0 : N ≠ 0 := hN ▸ Fintype.card_ne_zero
  obtain ⟨y, hydef⟩ : ∃ y : Fin n → ℝ, y = fun k => z k ^ ((N : ℝ)⁻¹) := ⟨_, rfl⟩
  have hy : ∀ k, 0 < y k := fun k => hydef ▸ Real.rpow_pos_of_pos (hz k) _
  have hyN : ∀ k, y k ^ N = z k := fun k => hydef ▸ Real.rpow_inv_natCast_pow (hz k).le hN0
  obtain ⟨W, hW⟩ : ∃ W : Finset (Equiv.Perm (Fin n)) → Fin n → ℝ,
      W = fun S k => (∏ σ ∈ S, y (σ k)) * y k ^ (N - S.card) := ⟨_, rfl⟩
  have hWpos : ∀ S k, 0 < W S k := fun S k => hW ▸
    mul_pos (prod_pos fun σ _ => hy _) (pow_pos (hy k) _)
  have hperm' : ∀ v : Fin n → ℝ, (∀ i, 0 < v i) → ∀ σ : Equiv.Perm (Fin n), R (v ∘ σ) v := by
    intro v hv σ
    have := hperm (v ∘ σ) (fun i => hv _) σ⁻¹
    simpa [Function.comp_def] using this
  have chain : ∀ S : Finset (Equiv.Perm (Fin n)), R z (W S) ∧ R (W S) z := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hW0 : W ∅ = z := by
        funext k
        simp [hW, hyN]
      have := hperm z hz 1
      simp only [Equiv.Perm.coe_one, Function.comp_id] at this
      rw [hW0]
      exact ⟨this, this⟩
    | insert τ S hτ ih =>
      have hcard : S.card + 1 ≤ N := by
        have := card_le_univ (insert τ S)
        rwa [card_insert_of_notMem hτ, ← hN] at this
      obtain ⟨w, hwdef⟩ : ∃ w : Fin n → ℝ,
          w = fun k => (∏ σ ∈ S, y (σ k)) * y k ^ (N - (S.card + 1)) := ⟨_, rfl⟩
      have hw : ∀ k, 0 < w k := fun k => hwdef ▸
        mul_pos (prod_pos fun σ _ => hy _) (pow_pos (hy k) _)
      have e1 : W S = fun k => w k * y k := by
        funext k
        simp only [hW, hwdef]
        rw [show N - S.card = N - (S.card + 1) + 1 by omega, pow_succ]
        ring
      have e2 : W (insert τ S) = fun k => w k * (y ∘ τ) k := by
        funext k
        simp only [hW, hwdef, Function.comp_apply]
        rw [prod_insert hτ, card_insert_of_notMem hτ]
        ring
      have h1 := rel_mul hscale w hw y (y ∘ τ) hy (fun i => hy _) (hperm y hy τ)
      have h2 := rel_mul hscale w hw (y ∘ τ) y (fun i => hy _) hy (hperm' y hy τ)
      rw [← e1, ← e2] at h1 h2
      exact ⟨htrans _ _ _ hz (hWpos S) (hWpos _) ih.1 h1,
        htrans _ _ _ (hWpos _) (hWpos S) hz h2 ih.2⟩
  have hconstk : ∀ k, ∏ σ : Equiv.Perm (Fin n), y (σ k) = ∏ σ : Equiv.Perm (Fin n), y (σ k₀) := by
    intro k
    rw [← Equiv.prod_comp (Equiv.mulRight (Equiv.swap k₀ k)) (fun σ => y (σ k₀))]
    refine prod_congr rfl fun σ _ => ?_
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hWu : W univ = fun _ => ∏ σ : Equiv.Perm (Fin n), y (σ k₀) := by
    funext k
    rw [hW]
    simp only [card_univ, ← hN, Nat.sub_self, pow_zero, mul_one]
    exact hconstk k
  have hpow : (∏ σ : Equiv.Perm (Fin n), y (σ k₀)) ^ n = ∏ i, z i := by
    calc (∏ σ : Equiv.Perm (Fin n), y (σ k₀)) ^ n
        = ∏ _k : Fin n, ∏ σ : Equiv.Perm (Fin n), y (σ k₀) := by
          rw [prod_const, card_univ, Fintype.card_fin]
      _ = ∏ k : Fin n, ∏ σ : Equiv.Perm (Fin n), y (σ k) :=
          prod_congr rfl fun k _ => (hconstk k).symm
      _ = ∏ σ : Equiv.Perm (Fin n), ∏ k, y (σ k) := prod_comm
      _ = ∏ _σ : Equiv.Perm (Fin n), ∏ k, y k := prod_congr rfl fun σ _ => Equiv.prod_comp σ y
      _ = (∏ k, y k) ^ N := by rw [prod_const, card_univ, ← hN]
      _ = ∏ k, z k := by
          rw [← prod_pow]
          exact prod_congr rfl fun k _ => hyN k
  refine ⟨_, prod_pos fun σ _ => hy _, hpow, ?_, ?_⟩
  · rw [← hWu]
    exact (chain univ).1
  · rw [← hWu]
    exact (chain univ).2

/-- **For $n \ge 1$ tasks, a transitive comparison of positive score vectors in which every vector
is indifferent to its own permutations of the tasks, which is preserved when one task of both
vectors is multiplied by the same positive number, and which agrees with the order of constant
vectors, is the comparison of the products of the scores.** Let $\succeq$ be a relation between
vectors of $n$ real scores such that, for all vectors $x$, $y$ and $z$ with positive coordinates:

1. if $x \succeq y$ and $y \succeq z$, then $x \succeq z$;
2. $x \succeq x \circ \sigma$ for every permutation $\sigma$ of the tasks, where
   $(x \circ \sigma)_i = x_{\sigma(i)}$;
3. if $x \succeq y$, then multiplying the score of the same task $i$ in $x$ and in $y$ by the same
   number $t > 0$ gives two vectors in the same relation;
4. for $c > 0$ and $d > 0$, the constant vector with value $c$ is in relation with the constant
   vector with value $d$ exactly when $d \le c$.

Then, for all vectors $x$ and $y$ with positive coordinates, $x \succeq y$ exactly when
$\prod_{i=1}^n y_i \le \prod_{i=1}^n x_i$. The relation is not assumed complete: it follows that any
two vectors with positive coordinates are comparable. For $n = 0$ no relation satisfies condition 4,
since the constant vectors with values $1$ and $2$ are then the same vector.

Source: derived here. -/
theorem symmetric_scale_free_comparison {n : ℕ} (R : (Fin n → ℝ) → (Fin n → ℝ) → Prop)
    (htrans : ∀ x y z, (∀ i, 0 < x i) → (∀ i, 0 < y i) → (∀ i, 0 < z i) →
      R x y → R y z → R x z)
    (hperm : ∀ x, (∀ i, 0 < x i) → ∀ σ : Equiv.Perm (Fin n), R x (x ∘ σ))
    (hscale : ∀ x y, (∀ i, 0 < x i) → (∀ i, 0 < y i) → ∀ i t, 0 < t → R x y →
      R (Function.update x i (t * x i)) (Function.update y i (t * y i)))
    (hconst : ∀ c d : ℝ, 0 < c → 0 < d → (R (fun _ => c) (fun _ => d) ↔ d ≤ c))
    (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    R x y ↔ ∏ i, y i ≤ ∏ i, x i := by
  rcases n with _ | m
  · exfalso
    have h1 := (hconst 1 1 one_pos one_pos).2 le_rfl
    have h2 := (hconst 1 2 one_pos two_pos).1
    have e : (fun _ : Fin 0 => (2 : ℝ)) = fun _ => 1 := funext fun i => i.elim0
    rw [e] at h2
    have := h2 h1
    norm_num at this
  · obtain ⟨a, ha, han, hxa, hax⟩ := rel_const htrans hperm hscale x hx 0
    obtain ⟨b, hb, hbn, hyb, hby⟩ := rel_const htrans hperm hscale y hy 0
    have hca : ∀ i : Fin (m + 1), 0 < (fun _ => a) i := fun _ => ha
    have hcb : ∀ i : Fin (m + 1), 0 < (fun _ => b) i := fun _ => hb
    rw [← han, ← hbn, pow_le_pow_iff_left₀ hb.le ha.le (Nat.succ_ne_zero m),
      ← hconst a b ha hb]
    constructor
    · intro h
      exact htrans _ _ _ hca hy hcb (htrans _ _ _ hca hx hy hax h) hyb
    · intro h
      exact htrans _ _ _ hx hcb hy (htrans _ _ _ hx hca hcb hxa h) hby

/-- **Weighted products of nonnegative scores compare two vectors in the same way after one task of
both is multiplied by the same positive number, agree with the order of positive constant vectors
exactly when the weights have a positive sum, and are unchanged by permuting the tasks of a vector
when the weights are equal.** Let $w$ be real weights on $n$ tasks and $P_w(x) = \prod_{i=1}^n
x_i^{w_i}$, where $0^0 = 1$ and $0^a = 0$ for every real $a \ne 0$, negative $a$ included.

1. For scores $x$ and $y$ with nonnegative coordinates, a task $i$ and $t > 0$, multiplying the
   score of task $i$ in $x$ and in $y$ by $t$ does not change whether $P_w(y) \le P_w(x)$.
2. The constant vectors with positive values are compared as their values, that is, for all $c > 0$
   and $d > 0$, $P_w(d, \dots, d) \le P_w(c, \dots, c)$ exactly when $d \le c$; this holds if and
   only if $\sum_i w_i > 0$.
3. If all weights are equal, then $P_w(x \circ \sigma) = P_w(x)$ for every real vector $x$ and every
   permutation $\sigma$ of the tasks, where $(x \circ \sigma)_i = x_{\sigma(i)}$; this does not
   depend on the value given to real powers of negative numbers.

Source: derived here. -/
theorem weighted_product_comparison {n : ℕ} (w : Fin n → ℝ) :
    (∀ x y : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → ∀ i t, 0 < t →
      (∏ k, Function.update y i (t * y i) k ^ w k ≤
          ∏ k, Function.update x i (t * x i) k ^ w k ↔
        ∏ k, y k ^ w k ≤ ∏ k, x k ^ w k)) ∧
    ((∀ c d : ℝ, 0 < c → 0 < d → (∏ i, d ^ w i ≤ ∏ i, c ^ w i ↔ d ≤ c)) ↔ 0 < ∑ i, w i) ∧
    ((∀ i j, w i = w j) → ∀ (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
      ∏ i, (x ∘ σ) i ^ w i = ∏ i, x i ^ w i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy i t ht
    have key : ∀ v : Fin n → ℝ, (∀ k, 0 ≤ v k) →
        ∏ k, Function.update v i (t * v i) k ^ w k = t ^ w i * ∏ k, v k ^ w k := by
      intro v hv
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun k => v k ^ w k)
        (mem_univ i), Function.update_self, Real.mul_rpow ht.le (hv i), mul_assoc]
      congr 2
      exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
    rw [key x hx, key y hy]
    exact mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos ht _)
  · constructor
    · intro h
      by_contra hw
      push Not at hw
      have h12 := (h 1 2 one_pos two_pos).1
      rw [← Real.rpow_sum_of_pos two_pos, ← Real.rpow_sum_of_pos one_pos, Real.one_rpow] at h12
      have := h12 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hw)
      norm_num at this
    · intro hw c d hc hd
      rw [← Real.rpow_sum_of_pos hd, ← Real.rpow_sum_of_pos hc]
      exact Real.rpow_le_rpow_iff hd.le hc.le hw
  · intro hconst x σ
    calc ∏ i, (x ∘ σ) i ^ w i = ∏ i, x (σ i) ^ w (σ i) :=
          prod_congr rfl fun i _ => by rw [Function.comp_apply, hconst i (σ i)]
      _ = ∏ i, x i ^ w i := Equiv.prod_comp σ (fun i => x i ^ w i)

end MathlibExt.GameTheory.SocialChoice.ScoresRelativeToAReference
