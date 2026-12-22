/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.AlignmentFilterLowerBound
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# The integer element distinctness lower bound

`exists_le_height_of_decidesIntegerDistinctness`: for every order `d ≥ 1`, algebraic decision
trees of order `d` deciding integer element distinctness on `n` coordinates have height at least
`c * n * Real.log n` for all large `n`.

For each permutation `p` of the coordinates we feed the integer inputs `x i = t ^ wₚ i` with
distinct exponents `wₚ i = (d + 2) ^ p i` and `t` large. At every test the sign is eventually
that of the coefficient of the monomial maximising the `wₚ`-weighted degree. Two permutations
reaching the same leaf with the same sum of these leading exponent vectors have the same leading
monomial at every test, so a positive combination of their weights, which repeats a value,
reaches the same yes-leaf; this is impossible. Counting exponent sums of mass at most
`d * height` gives `n! ≤ 2 ^ (n + (d + 1) * height)`, and `n ^ n ≤ eⁿ * n!` gives the bound.

## References

* A. Lubiw and A. Rácz, "A lower bound for the integer element distinctness problem",
  Information and Computation 94(1) (1991), 83–92, Theorem 1,
  <https://doi.org/10.1016/0890-5401(91)90034-Y>.
-/

namespace WantedExt.Algorithms.Lean.Geometry.IntegerElementDistinctnessWanted

open Cslib.Algorithms.Lean.Geometry Cslib.Algorithms.Lean.Geometry.AlignmentFilterLowerBound

section Helpers

open Filter Finset
open scoped Topology

variable {n d : ℕ}

private def score (w e : Fin n → ℕ) := ∑ i, w i * e i

private def weights (d : ℕ) (p : Equiv.Perm (Fin n)) (i : Fin n) := (d + 2) ^ (p i).val

private lemma radix {b : ℕ} (hb : 0 < b) (x y : Fin n → ℕ)
    (hx : ∀ i, x i < b) (hy : ∀ i, y i < b)
    (h : ∑ i, b ^ i.val * x i = ∑ i, b ^ i.val * y i) : x = y := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, one_mul,
      pow_succ', mul_assoc, ← Finset.mul_sum] at h
    have h0 := congrArg (· % b) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx 0),
      Nat.mod_eq_of_lt (hy 0)] at h0
    rw [h0, Nat.add_left_cancel_iff, Nat.mul_right_inj hb.ne'] at h
    have ht := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => hx _) (fun i => hy _) h
    exact funext (Fin.cases h0 (fun i => congrFun ht i))

private lemma mass_le {f : MvPolynomial (Fin n) ℝ} (hf : f.totalDegree ≤ d)
    {e : Fin n →₀ ℕ} (he : e ∈ f.support) : ∑ i, e i ≤ d := by
  have h := (MvPolynomial.le_totalDegree he).trans hf
  rwa [Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)] at h

private def Wins (f : MvPolynomial (Fin n) ℝ) (w : Fin n → ℕ) (m : Fin n →₀ ℕ) :=
  m ∈ f.support ∧ ∀ e ∈ f.support, e ≠ m → score w e < score w m

private lemma winner {f : MvPolynomial (Fin n) ℝ} (hf : f.totalDegree ≤ d) (hne : f ≠ 0)
    (p : Equiv.Perm (Fin n)) : ∃ m, Wins f (weights d p) m := by
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (fun e => score (weights d p) e)
    (MvPolynomial.support_nonempty.mpr hne)
  refine ⟨m, hm, fun e he hne' => lt_of_le_of_ne (hmax e he) fun h => hne' ?_⟩
  have bound (a : Fin n →₀ ℕ) (ha : a ∈ f.support) (i : Fin n) : a (p.symm i) < d + 2 :=
    lt_of_le_of_lt ((single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _)
      (mem_univ _)).trans (mass_le hf ha)) (by omega)
  have eqn := radix (b := d + 2) (by omega) _ _ (bound e he) (bound m hm) (by
    rw [← Equiv.sum_comp p, ← Equiv.sum_comp p (fun i => (d + 2) ^ i.val * m (p.symm i))]
    simpa [score, weights] using h)
  ext i
  simpa using congrFun eqn (p i)

private def mix (w v : Fin n → ℕ) (a b : ℕ) (i : Fin n) := a * w i + b * v i

private lemma score_mix (w v e : Fin n → ℕ) (a b : ℕ) :
    score (mix w v a b) e = a * score w e + b * score v e := by
  simp only [score, mix, add_mul, mul_assoc, sum_add_distrib, mul_sum]

private lemma wins_mix {w v : Fin n → ℕ} {f : MvPolynomial (Fin n) ℝ} {m : Fin n →₀ ℕ}
    (hw : Wins f w m) (hv : Wins f v m) {a b : ℕ} (ha : 0 < a) :
    Wins f (mix w v a b) m := by
  refine ⟨hw.1, fun e he h => ?_⟩
  rw [score_mix, score_mix]
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (hw.2 e he h) ha)
    (Nat.mul_le_mul_left b (hv.2 e he h).le)

private def input (w : Fin n → ℕ) (t : ℕ) (i : Fin n) : ℝ := (t : ℝ) ^ w i

private lemma leading {w : Fin n → ℕ} {f : MvPolynomial (Fin n) ℝ} {m : Fin n →₀ ℕ}
    (hw : Wins f w m) :
    Tendsto (fun t : ℕ => MvPolynomial.eval (input w t) f / (t : ℝ) ^ score w m)
      atTop (𝓝 (f.coeff m)) := by
  simp only [MvPolynomial.eval_eq', input, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finset.sum_div, mul_div_assoc]
  have hlim : (∑ e ∈ f.support, if e = m then f.coeff m else 0) = f.coeff m := by
    simp [hw.1]
  conv_rhs => rw [← hlim]
  apply tendsto_finsetSum
  intro e he
  by_cases h : e = m
  · subst e
    simp only [ite_true]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [score, show (t : ℝ) ≠ 0 by positivity]
  · rw [ite_eq_right h]
    simpa [score] using (tendsto_const_nhds (x := f.coeff e)).mul
      ((tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (hw.2 e he h)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))

private lemma collision {p q : Equiv.Perm (Fin n)} (hpq : p ≠ q) (d : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ ¬Function.Injective (mix (weights d p) (weights d q) a b) := by
  have hn : ¬StrictMono (fun i => q (p.symm i)) := by
    intro h
    exact hpq (Equiv.ext fun i => by simpa using (congrFun h.eq_id (p i)).symm)
  unfold StrictMono at hn
  push Not at hn
  obtain ⟨i, j, hij, hji⟩ := hn
  have hne := fun h => hij.ne (p.symm.injective (q.injective h))
  have h₁ : weights d p (p.symm i) < weights d p (p.symm j) := by
    simp only [weights, Equiv.apply_symm_apply]
    exact pow_lt_pow_right₀ (by omega) hij
  have h₂ : weights d q (p.symm j) < weights d q (p.symm i) :=
    pow_lt_pow_right₀ (by omega) (Fin.lt_def.mp (lt_of_le_of_ne hji (Ne.symm hne)))
  refine ⟨weights d q (p.symm i) - weights d q (p.symm j),
    weights d p (p.symm j) - weights d p (p.symm i), Nat.sub_pos_of_lt h₂, fun h => ?_⟩
  apply hij.ne
  apply p.symm.injective
  apply h
  unfold mix
  generalize weights d p (p.symm i) = x, weights d p (p.symm j) = y,
    weights d q (p.symm i) = u, weights d q (p.symm j) = v at *
  zify [h₁.le, h₂.le]
  ring

private lemma encode_bound (S : Finset (Equiv.Perm (Fin n))) (u : Equiv.Perm (Fin n) → Fin n → ℕ)
    (k : ℕ) (hu : ∀ p ∈ S, ∑ i, u p i ≤ k) (hinj : Set.InjOn u S) :
    S.card ≤ 2 ^ (n + k) := by
  let code (p : ↥S) : Sym (Fin (n + 1)) k :=
    (Sym.equivNatSumOfFintype _ _).symm
      ⟨Fin.cons (k - ∑ i, u p i) (u p), by
        simp [Fin.sum_univ_succ, Nat.sub_add_cancel (hu p p.property)]⟩
  have hcode : Function.Injective code := by
    intro p q h
    have he := congrArg Subtype.val ((Sym.equivNatSumOfFintype _ _).symm.injective h)
    apply Subtype.ext
    apply hinj p.property q.property
    exact funext fun i => by simpa using congrFun he i.succ
  have h := Fintype.card_le_of_injective code hcode
  rw [Fintype.card_coe, Sym.card_sym_eq_choose, Fintype.card_fin,
    show n + 1 + k - 1 = n + k by omega] at h
  exact h.trans (Nat.choose_le_two_pow _ _)

private lemma score_add (w x y : Fin n → ℕ) : score w (x + y) = score w x + score w y := by
  simp only [score, Pi.add_apply, mul_add, sum_add_distrib]

private lemma weights_injective (p : Equiv.Perm (Fin n)) : Function.Injective (weights d p) :=
  fun i j h => p.injective (Fin.val_injective (Nat.pow_right_injective (by omega) h))

variable [NeZero n] [NeZero d]

private def Correct (T : AlgebraicDecisionTree n d) (w : Fin n → ℕ) :=
  ∀ᶠ t in atTop, (T.run (input w t)).1 = true ↔ Function.Injective w

private lemma correct_of_decides (T : AlgebraicDecisionTree n d) (h : DecidesIntegerDistinctness T)
    (w : Fin n → ℕ) : Correct T w := by
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hi : Function.Injective (fun k : ℕ => (t : ℤ) ^ k) :=
    (pow_right_strictMono₀ (show (1 : ℤ) < t by exact_mod_cast ht)).injective
  have he := h (fun i => (t : ℤ) ^ w i)
  push_cast at he
  refine he.trans ⟨fun hin i j hij => hin (congrArg (fun k => (t : ℤ) ^ k) hij), ?_⟩
  exact fun hw => hi.comp hw

private lemma child_correct {f : MvPolynomial (Fin n) ℝ} {hf : f.totalDegree ≤ d}
    {l z r : AlgebraicDecisionTree n d} {w : Fin n → ℕ} {m : Fin n →₀ ℕ}
    (hw : Wins f w m) (h : Correct (.branch f hf l z r) w) :
    Correct (if f.coeff m < 0 then l else r) w := by
  have ht := leading hw
  unfold Correct at *
  split_ifs with hs
  · filter_upwards [h, ht.eventually (gt_mem_nhds hs), eventually_gt_atTop 0] with t he hv hp
    have hn : MvPolynomial.eval (input w t) f < 0 := by
      simpa using (div_lt_iff₀ (by positivity : 0 < (t : ℝ) ^ score w m)).mp hv
    simpa only [AlgebraicDecisionTree.run_branch, ite_eq_left hn] using he
  · have hs' := lt_of_le_of_ne (le_of_not_gt hs) (MvPolynomial.mem_support_iff.mp hw.1).symm
    filter_upwards [h, ht.eventually (lt_mem_nhds hs'), eventually_gt_atTop 0] with t he hv hp
    have hp' : 0 < MvPolynomial.eval (input w t) f :=
      (div_pos_iff_of_pos_right (by positivity : 0 < (t : ℝ) ^ score w m)).mp hv
    simpa only [AlgebraicDecisionTree.run_branch, ite_eq_right hp'.not_gt,
      ite_eq_right hp'.ne'] using he

private lemma correct_zero {hf : (0 : MvPolynomial (Fin n) ℝ).totalDegree ≤ d}
    {l z r : AlgebraicDecisionTree n d} {w : Fin n → ℕ} (h : Correct (.branch 0 hf l z r) w) :
    Correct z w := by
  unfold Correct at *
  simpa [AlgebraicDecisionTree.run_branch] using h

private def Good (T : AlgebraicDecisionTree n d) (S : Finset (Equiv.Perm (Fin n)))
    (g : Equiv.Perm (Fin n) → Fin n → ℕ) : Prop :=
  (∀ p ∈ S, Correct T (weights d p)) ∧
    (∀ p ∈ S, ∀ q ∈ S, score (weights d p) (g q) ≤ score (weights d p) (g p)) ∧
    ∀ p ∈ S, ∀ q ∈ S, score (weights d p) (g q) = score (weights d p) (g p) →
      score (weights d q) (g p) = score (weights d q) (g q) →
      ∀ a b, 0 < a → Correct T (mix (weights d p) (weights d q) a b)

private lemma good_child {f : MvPolynomial (Fin n) ℝ} {hf : f.totalDegree ≤ d}
    {l z r C : AlgebraicDecisionTree n d} {S S' : Finset (Equiv.Perm (Fin n))}
    {g : Equiv.Perm (Fin n) → Fin n → ℕ} (h : Good (.branch f hf l z r) S g)
    (M : Equiv.Perm (Fin n) → Fin n →₀ ℕ) (hM : ∀ p, Wins f (weights d p) (M p))
    (hS : S' ⊆ S) (hC : ∀ p ∈ S', (if f.coeff (M p) < 0 then l else r) = C) :
    Good C S' (fun p => g p + ⇑(M p)) := by
  have hle (p q : Equiv.Perm (Fin n)) :
      score (weights d p) (M q) ≤ score (weights d p) (M p) := by
    by_cases he : M q = M p
    · rw [he]
    · exact ((hM p).2 _ (hM q).1 he).le
  have heq (p q : Equiv.Perm (Fin n))
      (hs : score (weights d p) (M q) = score (weights d p) (M p)) : M q = M p := by
    by_contra he
    exact ((hM p).2 _ (hM q).1 he).ne hs
  refine ⟨fun p hp => hC p hp ▸ child_correct (hM p) (h.1 p (hS hp)), fun p hp q hq => ?_,
    fun p hp q hq h₁ h₂ a b ha => ?_⟩
  · simp only [score_add]
    exact Nat.add_le_add (h.2.1 p (hS hp) q (hS hq)) (hle p q)
  · simp only [score_add] at h₁ h₂
    have a₁ := h.2.1 p (hS hp) q (hS hq)
    have a₂ := h.2.1 q (hS hq) p (hS hp)
    have b₁ := hle p q
    have b₂ := hle q p
    have hm := heq p q (by omega)
    have hc := h.2.2 p (hS hp) q (hS hq) (by omega) (by omega) a b ha
    rw [← hC p hp]
    exact child_correct (wins_mix (hM p) (hm ▸ hM q) ha) hc

private lemma card_le (T : AlgebraicDecisionTree n d) :
    ∀ (S : Finset (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n) → Fin n → ℕ) (k : ℕ),
      (∀ p ∈ S, ∑ i, g p i ≤ k) → Good T S g → S.card ≤ 2 ^ (n + k + (d + 1) * T.height) := by
  induction T with
  | leaf a =>
    intro S g k hk h
    have hleaf (w : Fin n → ℕ) (hw : Correct (AlgebraicDecisionTree.leaf (N := n) (d := d) a) w) :
        a = true ↔ Function.Injective w := by
      unfold Correct at hw
      simp only [AlgebraicDecisionTree.run_leaf] at hw
      exact Filter.eventually_const.mp hw
    have hinj : Set.InjOn g S := by
      intro p hp q hq hpq
      by_contra hne
      obtain ⟨u, v, hu, hnot⟩ := collision hne d
      have ha := (hleaf _ (h.1 p hp)).mpr (weights_injective p)
      have hc := h.2.2 p hp q hq (by rw [hpq]) (by rw [hpq]) u v hu
      exact hnot ((hleaf _ hc).mp ha)
    simpa using encode_bound S g k hk hinj
  | branch f hf l z r ihl ihz ihr =>
    intro S g k hk h
    rw [AlgebraicDecisionTree.height_branch]
    by_cases hne : f = 0
    · subst hne
      refine (ihz S g k hk ⟨fun p hp => correct_zero (h.1 p hp), h.2.1,
        fun p hp q hq h₁ h₂ a b ha => correct_zero (h.2.2 p hp q hq h₁ h₂ a b ha)⟩).trans ?_
      apply Nat.pow_le_pow_right (by norm_num)
      have := le_max_left z.height r.height
      have := le_max_right l.height (max z.height r.height)
      nlinarith
    · choose M hM using fun p => winner hf hne p
      have hk' : ∀ p ∈ S, ∑ i, (g p + ⇑(M p)) i ≤ k + d := fun p hp => by
        simp only [Pi.add_apply, sum_add_distrib]
        exact Nat.add_le_add (hk p hp) (mass_le hf (hM p).1)
      have h₁ := ihl (S.filter fun p => f.coeff (M p) < 0) _ (k + d)
        (fun p hp => hk' p (mem_filter.mp hp).1)
        (good_child h M hM (filter_subset _ _) fun p hp => ite_eq_left (mem_filter.mp hp).2)
      have h₂ := ihr (S.filter fun p => ¬f.coeff (M p) < 0) _ (k + d)
        (fun p hp => hk' p (mem_filter.mp hp).1)
        (good_child h M hM (filter_subset _ _) fun p hp => ite_eq_right (mem_filter.mp hp).2)
      rw [← card_filter_add_card_filter_not (fun p => f.coeff (M p) < 0)]
      set H := max l.height (max z.height r.height)
      have e₁ : 2 ^ (n + (k + d) + (d + 1) * l.height) ≤ 2 ^ (n + k + d + (d + 1) * H) :=
        Nat.pow_le_pow_right (by norm_num) (by
          have : l.height ≤ H := le_max_left _ _
          nlinarith)
      have e₂ : 2 ^ (n + (k + d) + (d + 1) * r.height) ≤ 2 ^ (n + k + d + (d + 1) * H) :=
        Nat.pow_le_pow_right (by norm_num) (by
          have : r.height ≤ H := (le_max_right _ _).trans (le_max_right _ _)
          nlinarith)
      have e₃ : n + k + (d + 1) * (H + 1) = n + k + d + (d + 1) * H + 1 := by ring
      rw [e₃, pow_succ]
      omega

private lemma factorial_le (T : AlgebraicDecisionTree n d) (h : DecidesIntegerDistinctness T) :
    n.factorial ≤ 2 ^ (n + (d + 1) * T.height) := by
  have := card_le T Finset.univ (fun _ => 0) 0 (by simp) ⟨fun p _ => correct_of_decides T h _,
    fun _ _ _ _ => le_rfl, fun _ _ _ _ _ _ _ _ _ => correct_of_decides T h _⟩
  simpa [Fintype.card_perm] using this

end Helpers

/-- **Integer element distinctness needs `Ω(n log n)` tests.** For every order `d ≥ 1` there are
a real `c > 0` and a natural `N₀` such that for every `n ≥ N₀` with `n ≥ 1`, every algebraic
decision tree of order `d` on `n` real coordinates that decides integer element distinctness
has height at least `c * n * Real.log n`.

Source: A. Lubiw and A. Rácz, "A lower bound for the integer element distinctness problem",
Information and Computation 94(1) (1991), 83–92, Theorem 1 (p. 84),
<https://doi.org/10.1016/0890-5401(91)90034-Y>. -/
public theorem exists_le_height_of_decidesIntegerDistinctness (d : ℕ) [NeZero d] :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree n d),
      DecidesIntegerDistinctness T → c * n * Real.log n ≤ T.height := by
  refine ⟨1 / (2 * (d + 1)), by positivity, 81, fun n hn _ T hT => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hpow : (n.factorial : ℝ) ≤ 2 ^ (n + (d + 1) * T.height) := by
    exact_mod_cast factorial_le T hT
  have hlog₁ : Real.log n.factorial ≤ (n + (d + 1) * T.height) * Real.log 2 := by
    have := Real.log_le_log hfac hpow
    rw [Real.log_pow] at this
    exact_mod_cast this
  have hexp : (n : ℝ) ^ n / n.factorial ≤ Real.exp n := Real.pow_div_factorial_le_exp _ hn0.le n
  have hlog₂ : n * Real.log n ≤ n + Real.log n.factorial := by
    rw [div_le_iff₀ hfac] at hexp
    have := Real.log_le_log (by positivity) hexp
    rwa [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hfac.ne', Real.log_exp] at this
  have hl2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : 4 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have h81 : (81 : ℝ) ≤ n := by exact_mod_cast hn
    have : Real.exp 4 < 81 := by
      have := Real.exp_one_lt_three
      have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e]
      have := Real.exp_pos 1
      nlinarith [pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)]
    linarith
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hh : (0 : ℝ) ≤ T.height := by positivity
  have key : (n : ℝ) * Real.log n ≤ 2 * n + (d + 1) * T.height := by
    have : ((n : ℝ) + (d + 1) * T.height) * Real.log 2 ≤ n + (d + 1) * T.height := by
      nlinarith [mul_nonneg hd.le hh]
    linarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

end WantedExt.Algorithms.Lean.Geometry.IntegerElementDistinctnessWanted
