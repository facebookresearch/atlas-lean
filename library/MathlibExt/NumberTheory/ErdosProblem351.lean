/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.EgyptianHarmonicCutoff

/-!
# Strong completeness of polynomial values plus reciprocals

`MathlibExt.NumberTheory.ErdosProblem351Wanted.StrongCompletenessQuestion_holds` proves
that after any finite deletion, sums of distinct values of `p(n) + 1/n` represent all
sufficiently large integers when the rational polynomial has positive leading coefficient.

Start with distinct large denominators whose reciprocals sum to one. Expand the last
reciprocal by telescoping. At selected positions, splitting a unit fraction into three
preserves the reciprocal sum and increases the polynomial sum by a polynomial in the
position. Induction on degree gives arithmetic progressions of attainable increases.
A separate finite collection of denominators supplies the missing residue classes.


## Attribution
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-351`), CC BY 4.0.
-/

open scoped BigOperators

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem351Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-351`), CC BY 4.0. -/

namespace EP351

/-- **Strongly complete sets of rationals.** A set $A$ of rational numbers is strongly complete
when, for every finite set $B$ of rational numbers, there is an integer $N_0$ such that every
integer $m \ge N_0$ is the sum of the elements of some finite subset of $A \setminus B$. -/
def StronglyComplete (A : Set ℚ) : Prop :=
  ∀ B : Set ℚ, B.Finite →
    ∃ N₀ : ℤ, ∀ m : ℤ, N₀ ≤ m →
      (m : ℚ) ∈ { s : ℚ | ∃ X : Finset ℚ, (↑X : Set ℚ) ⊆ A \ B ∧ ∑ a ∈ X, a = s }

/-- **Polynomial values plus reciprocals.** For a polynomial $p$ with rational coefficients,
$A_p$ is the set of rational numbers $p(n) + 1/n$, where $n$ ranges over the positive
integers. -/
def ErdosSet351 (p : Polynomial ℚ) : Set ℚ :=
  { q : ℚ | ∃ n : ℕ, n ≠ 0 ∧ q = p.eval (n : ℚ) + 1 / (n : ℚ) }

/-- **The strong completeness statement of Erdős Problem 351.** This is the proposition that for
every polynomial $p$ with rational coefficients and positive leading coefficient, the set $A_p$
of rational numbers $p(n) + 1/n$, where $n$ ranges over the positive integers, is strongly
complete. -/
def StrongCompletenessQuestion : Prop :=
  ∀ p : Polynomial ℚ, 0 < p.leadingCoeff → StronglyComplete (ErdosSet351 p)

end EP351

end MathlibExt.NumberTheory.ErdosProblem351Wanted

end

namespace MathlibExt.NumberTheory.ErdosProblem351Wanted

open Polynomial Finset Filter

private noncomputable def v (p : ℚ[X]) (n : ℕ) : ℚ := p.eval n

private lemma grows {p : ℚ[X]} (hp : 0 < p.leadingCoeff) (hd : 0 < p.natDegree) :
    Tendsto (v p) atTop atTop := by
  apply (tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp hd) hp.le).comp (f := fun n : ℕ => (n : ℚ))
  exact tendsto_atTop.2 fun b => (eventually_ge_atTop (⌈b⌉₊)).mono fun _ h =>
    (Nat.le_ceil b).trans (Nat.cast_le.mpr h)

private lemma pos {p : ℚ[X]} (hp : 0 < p.leadingCoeff) :
    ∀ᶠ n in atTop, 0 < v p n := by
  by_cases hd : p.natDegree = 0
  · obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hd
    simpa [v] using (Eventually.of_forall (f := atTop) fun _ : ℕ => hp)
  exact (grows hp (Nat.pos_of_ne_zero hd)).eventually (eventually_gt_atTop 0)

private noncomputable def delta (p : ℚ[X]) := taylor 1 p - p

private lemma delta_val (p : ℚ[X]) (n : ℕ) :
    v (delta p) n = v p (n + 1) - v p n := by
  simp [v, delta, taylor_eval]

private lemma delta_pos {p : ℚ[X]} (hp : 0 < p.leadingCoeff) (hd : 0 < p.natDegree) :
    0 < (delta p).leadingCoeff := by
  by_contra! h
  have h' : ∀ᶠ n in atTop, v p (n + 1) ≤ v p n := by
    rcases h.eq_or_lt with he | hl
    · have hz := leadingCoeff_eq_zero.mp he
      exact Eventually.of_forall fun n => sub_nonpos.mp (by rw [← delta_val, hz]; simp [v])
    have hn := pos (p := -delta p) (by rw [leadingCoeff_neg]; linarith)
    filter_upwards [hn] with n hn
    rw [show v (-delta p) n = -v (delta p) n by simp [v], delta_val] at hn
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 h'
  obtain ⟨n, hn, hgt⟩ := ((eventually_ge_atTop N).and
    ((grows hp hd).eventually (eventually_gt_atTop (v p N)))).exists
  exact hgt.not_ge (antitoneOn_nat_Ici_of_succ_le hN (show N ≤ N from le_rfl) hn hn)

private lemma increasing {p : ℚ[X]} (hp : 0 < p.leadingCoeff) :
    ∃ N, MonotoneOn (v p) (Set.Ici N) := by
  by_cases hd : p.natDegree = 0
  · obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hd
    exact ⟨0, fun _ _ _ _ _ => by simp [v]⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (pos (delta_pos hp (Nat.pos_of_ne_zero hd)))
  exact ⟨N, monotoneOn_nat_Ici_of_le_succ fun n hn =>
    sub_nonneg.mp (by rw [← delta_val]; exact (hN n hn).le)⟩

private lemma shift_bound {p : ℚ[X]} (hp : 0 < p.leadingCoeff) (k : ℕ) :
    ∀ᶠ n in atTop, v p (n + k) ≤ 2 * v p n := by
  have h : 0 < (C 2 * p - taylor (k : ℚ) p).leadingCoeff := by
    rw [leadingCoeff_sub_of_degree_eq, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_taylor]
    · linarith
    · rw [degree_taylor, degree_mul, degree_C (by norm_num : (2 : ℚ) ≠ 0), zero_add]
    · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_taylor]
      linarith
  filter_upwards [pos h] with n hpos
  simpa [v, taylor_eval] using hpos.le

private def Picks (f : ℕ → ℚ) (N n : ℕ) (x : ℚ) :=
  ∃ s ⊆ Ico N n, s.sum f = x

private lemma approx_sum (f : ℕ → ℚ) {N n : ℕ} (hn : N ≤ n) {B : ℚ} (hb : 0 ≤ B)
    (h : ∀ i ∈ Ico N n, f i ≤ (Ico N i).sum f + B)
    (x : ℚ) (hx : 0 ≤ x) (ht : x ≤ (Ico N n).sum f) :
    ∃ y, Picks f N n y ∧ 0 ≤ x - y ∧ x - y ≤ B := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    simp at ht
    exact ⟨0, ⟨∅, empty_subset _, sum_empty⟩, by linarith, by linarith⟩
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn] at ht
    have hs : Ico N n ⊆ Ico N (n + 1) := Ico_subset_Ico_right n.le_succ
    specialize ih (fun i hi => h i (hs hi))
    by_cases he : x ≤ (Ico N n).sum f
    · obtain ⟨y, ⟨s, hsub, hy⟩, h₁, h₂⟩ := ih x hx he
      exact ⟨y, ⟨s, hsub.trans hs, hy⟩, h₁, h₂⟩
    have hmem : n ∈ Ico N (n + 1) := mem_Ico.mpr ⟨hn, n.lt_succ_self⟩
    by_cases hf : f n ≤ x
    · obtain ⟨y, ⟨s, hsub, hy⟩, h₁, h₂⟩ := ih (x - f n) (by linarith) (by linarith)
      refine ⟨f n + y, ⟨insert n s, insert_subset hmem (hsub.trans hs), ?_⟩,
        by linarith, by linarith⟩
      rw [sum_insert (fun h' => (mem_Ico.mp (hsub h')).2.false), hy]
    exact ⟨_, ⟨_, hs, rfl⟩, by linarith, by linarith [h n hmem]⟩

private lemma combine {f : ℕ → ℚ} {N n : ℕ} {x y : ℚ}
    (hx : Picks (fun i => f (3 * i)) N (n / 3) x)
    (hy : Picks (fun i => f (3 * i + 2) - f (3 * i + 1)) N (n / 3) y) :
    Picks f N n ((∑ i ∈ Ico N (n / 3), f (3 * i + 1)) + y + x) := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  let a (i : ℕ) := if i ∈ t then 3 * i + 2 else 3 * i + 1
  have ha (i : ℕ) : 3 * i < a i ∧ a i < 3 * i + 3 := by unfold a; split <;> omega
  refine ⟨(Ico N (n / 3)).image a ∪ s.image (fun i => 3 * i), ?_, ?_⟩
  · intro j hj
    rw [mem_Ico]
    rcases mem_union.mp hj with hj | hj
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      have := mem_Ico.mp hi
      specialize ha i
      omega
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      have := mem_Ico.mp (hs hi)
      omega
  have hij : Function.Injective a := fun i j h => by
    have := ha i
    have := ha j
    omega
  rw [sum_union, sum_image hij.injOn, sum_image]
  · congr 1
    rw [← inter_eq_right.mpr ht, ← sum_ite_mem, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold a
    split <;> ring
  · exact fun i _ j _ h => by omega
  · apply disjoint_left.mpr
    intro j hj h
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    obtain ⟨k, _, hk⟩ := mem_image.mp h
    specialize ha i
    omega

private lemma ample {p : ℚ[X]} (hp : 0 < p.leadingCoeff) {N : ℕ}
    (hpos : ∀ i ≥ N, 0 < v p i) (A : ℚ) :
    ∀ᶠ n : ℕ in atTop, A * v p n ≤ ∑ i ∈ Ico N (n / 3), v p (3 * i) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * A)
  obtain ⟨L, hL⟩ := increasing hp
  obtain ⟨K, hK⟩ := eventually_atTop.mp (shift_bound hp (3 * k + 2))
  filter_upwards [eventually_ge_atTop (3 * (N + L + K + k))] with n hn
  let m := n / 3
  have hm : N + L + K + k ≤ m := by unfold m; omega
  have hsub : Ico (m - k) m ⊆ Ico N m := Ico_subset_Ico_left (by omega)
  calc
    A * v p n ≤ (k : ℚ) * (v p n / 2) := by nlinarith [hpos n (by omega)]
    _ = ∑ _i ∈ Ico (m - k) m, v p n / 2 := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show m - (m - k) = k by omega]
    _ ≤ ∑ i ∈ Ico (m - k) m, v p (3 * i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi, _⟩ := mem_Ico.mp hi
      have h₁ := hL (show L ≤ n by omega) (show L ≤ 3 * i + (3 * k + 2) by omega)
        (by unfold m at *; omega)
      linarith [hK (3 * i) (by omega)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
      (hpos _ (by have := mem_Ico.mp hi; omega)).le

-- Beyond any cutoff N, a progression of step H can cross any prescribed interval
-- [b n + x, b n + x + M] with 0 ≤ x ≤ A * p(n), once n is large enough.
-- The bound on the change in b lets us pass from one endpoint n to the next.
private def Rich (p : ℚ[X]) (H : ℚ) : Prop :=
  ∀ N : ℕ, ∃ b : ℕ → ℚ,
    (∀ᶠ n in atTop, 0 ≤ b n ∧ b (n + 1) ≤ b n + v p n) ∧
    ∀ A M : ℚ, ∀ᶠ n in atTop, ∀ x : ℚ, 0 ≤ x → x ≤ A * v p n →
      ∃ y ≤ x, ∀ j : ℕ, y + j * H ≤ x + M → Picks (v p) N n (b n + y + j * H)

private lemma rich_const {a : ℚ} (ha : 0 < a) : Rich (C a) a := by
  intro N
  refine ⟨fun _ => 0, Eventually.of_forall (by simp [v, ha.le]), ?_⟩
  intro A M
  obtain ⟨k, hk⟩ := exists_nat_gt ((A * a + M) / a)
  rw [div_lt_iff₀ ha] at hk
  filter_upwards [eventually_ge_atTop (N + k)] with n hn x _ hx
  refine ⟨0, by assumption, fun j hj => ?_⟩
  simp only [v, eval_C, zero_add] at hx hj ⊢
  have hjk : j < k := by
    exact_mod_cast (lt_of_mul_lt_mul_right (show (j : ℚ) * a < k * a by linarith) ha.le)
  refine ⟨Ico N (N + j), Ico_subset_Ico_right (by omega), ?_⟩
  change (∑ i ∈ Ico N (N + j), v (C a) i) = _
  simp [v, Nat.card_Ico, nsmul_eq_mul]

private lemma gap_bound {p : ℚ[X]} {N m : ℕ} (hN : N ≤ m)
    (hp : ∀ i ≥ N, 0 < v p i) (hd : ∀ i ≥ N, 0 < v (delta p) i)
    (hmono : MonotoneOn (v (delta p)) (Set.Ici N)) :
    ∃ B : ℚ, 0 ≤ B ∧ B ≤ (v p (3 * N) / v (delta p) N + 3) * v (delta p) (3 * m + 1) ∧
      ∀ i ∈ Ico N m, v p (3 * i) ≤ (∑ j ∈ Ico N i, v p (3 * j)) + B := by
  let d := v (delta p) (3 * m + 1)
  have h₁ := hp (3 * N) (by omega)
  have h₂ := hd N le_rfl
  have h₃ : v (delta p) N ≤ d := hmono (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (by omega)) (by omega)
  refine ⟨v p (3 * N) + 3 * d, by linarith, ?_, ?_⟩
  · have : v p (3 * N) / v (delta p) N * v (delta p) N = v p (3 * N) :=
      div_mul_cancel₀ _ h₂.ne'
    change _ ≤ _ * d
    nlinarith [mul_le_mul_of_nonneg_left h₃ (div_pos h₁ h₂).le]
  intro i hi
  obtain ⟨hi, him⟩ := mem_Ico.mp hi
  rcases hi.eq_or_lt with rfl | hi
  · simp only [Ico_self, sum_empty]; linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have hs : v p (3 * j) ≤ ∑ k ∈ Ico N (j + 1), v p (3 * k) :=
    single_le_sum (f := fun k => v p (3 * k))
      (fun i hi => (hp _ (by have := mem_Ico.mp hi; omega)).le) (mem_Ico.mpr (by omega))
  have step (k : ℕ) (hk : 3 * j ≤ k) (hk' : k ≤ 3 * j + 2) :
      v p (k + 1) - v p k ≤ d := by
    rw [← delta_val]
    exact hmono (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
  rw [show 3 * (j + 1) = 3 * j + 2 + 1 by omega]
  linarith [step (3 * j) le_rfl (by omega), step (3 * j + 1) (by omega) (by omega),
    step (3 * j + 2) (by omega) le_rfl]

private lemma third {P : ℕ → Prop} (h : ∀ᶠ m in atTop, P m) :
    ∀ᶠ n : ℕ in atTop, P (n / 3) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact (eventually_ge_atTop (3 * N)).mono fun n hn => hN _ (by omega)

-- In each triple take one of the last two entries. Their difference has lower degree.
-- The first entries approximate x with an error small enough for those differences
-- to cover, by the bound on the gaps between successive first entries.
private lemma rich_step {p q : ℚ[X]} (hp : 0 < p.leadingCoeff)
    (hd : 0 < (delta p).leadingCoeff) (hq : ∀ i, v q i = v (delta p) (3 * i + 1))
    {H : ℚ} (ih : Rich q H) : Rich p H := by
  intro L
  obtain ⟨K, hk⟩ := increasing hd
  obtain ⟨J, hj⟩ := eventually_atTop.mp ((pos hp).and (pos hd))
  let R := K + L + J
  have hR : K ≤ R ∧ L ≤ R ∧ J ≤ R := by unfold R; omega
  have h₁ (i : ℕ) (hi : R ≤ i) := (hj i (by omega)).1
  have h₂ (i : ℕ) (hi : R ≤ i) := (hj i (by omega)).2
  obtain ⟨b, hb, hrich⟩ := ih R
  let a (m : ℕ) := ∑ i ∈ Ico R m, v p (3 * i + 1)
  refine ⟨fun n => a (n / 3) + b (n / 3), ?_, ?_⟩
  · filter_upwards [third hb, third (eventually_ge_atTop R)] with n hn hr
    have ha : 0 ≤ a (n / 3) := sum_nonneg fun i hi =>
      (h₁ _ (by have := mem_Ico.mp hi; omega)).le
    refine ⟨add_nonneg ha hn.1, ?_⟩
    rcases (show (n + 1) / 3 = n / 3 ∨ (n + 1) / 3 = n / 3 + 1 by omega) with he | he
    · rw [he]
      exact le_add_of_nonneg_right (h₁ n (by omega)).le
    have h := hn.2
    rw [hq, delta_val] at h
    have ha' : a (n / 3 + 1) = a (n / 3) + v p (3 * (n / 3) + 1) :=
      sum_Ico_succ_top hr _
    rw [he, ha']
    rw [show 3 * (n / 3) + 1 + 1 = n by omega] at h
    linarith
  intro A M
  filter_upwards [third (hrich (v p (3 * R) / v (delta p) R + 3) M),
    third (eventually_ge_atTop R), ample hp h₁ A] with n hn hr ht x hx hx'
  obtain ⟨B, hB, hb', hg⟩ := gap_bound hr h₁ h₂ (hk.mono (Set.Ici_subset_Ici.mpr hR.1))
  obtain ⟨z, hz, hz₁, hz₂⟩ :=
    approx_sum (fun i => v p (3 * i)) hr hB hg x hx (hx'.trans ht)
  rw [← hq] at hb'
  obtain ⟨y, hy, hy'⟩ := hn _ hz₁ (hz₂.trans hb')
  refine ⟨z + y, by linarith, fun j hj => ?_⟩
  have hyj := hy' j (by linarith)
  have eq : v q = fun i => v p (3 * i + 2) - v p (3 * i + 1) :=
    funext fun i => by rw [hq, delta_val]
  rw [eq] at hyj
  obtain ⟨s, hs, he⟩ := combine (n := n) hz hyj
  refine ⟨s, hs.trans (Ico_subset_Ico_left hR.2.1), ?_⟩
  rw [he]
  unfold a
  ring

private lemma rich {p : ℚ[X]} (hp : 0 < p.leadingCoeff) : ∃ H > 0, Rich p H := by
  by_cases hd : p.natDegree = 0
  · obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hd
    rw [leadingCoeff_C] at hp
    exact ⟨a, hp, rich_const hp⟩
  have hd' := delta_pos hp (Nat.pos_of_ne_zero hd)
  let q := (taylor 1 (delta p)).comp (C 3 * X)
  have hdeg : (C 3 * X : ℚ[X]).natDegree = 1 := natDegree_C_mul_X _ (by norm_num)
  have hq : 0 < q.leadingCoeff := by
    unfold q
    rw [leadingCoeff_comp (by omega), leadingCoeff_taylor, leadingCoeff_C_mul_X]
    positivity
  have hlt : q.natDegree < p.natDegree := by
    unfold q
    rw [natDegree_comp, hdeg, mul_one, natDegree_taylor]
    apply natDegree_lt_natDegree (leadingCoeff_eq_zero.not.mp hd'.ne')
    unfold delta
    have h := degree_sub_lt_left (degree_taylor p 1)
      (by apply leadingCoeff_eq_zero.not.mp; rw [leadingCoeff_taylor]; exact hp.ne')
      (leadingCoeff_taylor 1 p)
    rwa [degree_taylor] at h
  obtain ⟨H, hH, ih⟩ := rich hq
  exact ⟨H, hH, rich_step hp hd' (fun i => by simp [q, v, taylor_eval]) ih⟩
termination_by p.natDegree

private noncomputable def w (p : ℚ[X]) (i : ℕ) := v p i + 1 / (i : ℚ)

private lemma denominator (p : ℚ[X]) :
    ∃ D : ℤ, 0 < D ∧ ∀ n : ℕ, ∃ z : ℤ, (D : ℚ) * v p n = z := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    obtain ⟨D, hd, h⟩ := ih
    obtain ⟨E, he, g⟩ := jh
    refine ⟨D * E, by positivity, fun n => ?_⟩
    obtain ⟨z, hz⟩ := h n
    obtain ⟨t, ht⟩ := g n
    refine ⟨E * z + D * t, ?_⟩
    rw [show v (p + q) n = v p n + v q n by simp [v]]
    push_cast
    rw [← hz, ← ht]
    ring
  | monomial i a =>
    refine ⟨a.den, by exact_mod_cast a.den_pos, fun n => ⟨a.num * n ^ i, ?_⟩⟩
    have ha := (div_eq_iff (by exact_mod_cast a.den_ne_zero : (a.den : ℚ) ≠ 0)).mp
      a.num_div_den
    simp only [v, eval_monomial]
    push_cast
    rw [ha]
    ring

private lemma scaled {p : ℚ[X]} {D : ℤ} (h : ∀ n : ℕ, ∃ z : ℤ, (D : ℚ) * v p n = z)
    (s : Finset ℕ) :
    ∃ z : ℤ, (D : ℚ) * s.sum (w p) = z + D * (∑ i ∈ s, 1 / (i : ℚ)) := by
  choose z hz using h
  refine ⟨s.sum z, ?_⟩
  simp only [w, sum_add_distrib, mul_add, mul_sum, hz, Int.cast_sum]

private lemma repeat_sum (f : ℕ → ℚ) (a b : ℚ)
    (h : ∀ N : ℕ, ∃ s : Finset ℕ, (∀ i ∈ s, N < i) ∧
      ∃ z : ℤ, s.sum f = a + b * z) (N k : ℕ) :
    ∃ s : Finset ℕ, (∀ i ∈ s, N < i) ∧ ∃ z : ℤ, s.sum f = k * a + b * z := by
  induction k with
  | zero => exact ⟨∅, by simp, 0, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs, z, hz⟩ := ih
    obtain ⟨L, hl⟩ := s.finite_toSet.bddAbove
    obtain ⟨t, ht, u, hu⟩ := h (L + N)
    refine ⟨s ∪ t, ?_, z + u, ?_⟩
    · intro i hi
      exact (mem_union.mp hi).elim (hs i) fun h' => by have := ht i h'; omega
    rw [sum_union, hz, hu]
    · push_cast; ring
    exact disjoint_left.mpr fun i hi hi' => by
      have h₁ : i ≤ L := hl hi
      have := ht i hi'
      omega

-- Scale by D to make the polynomial contributions integral. Egyptian expansions
-- of 1/(D*K) give arbitrarily late blocks of scaled weight r + 1/K modulo K
-- for some fixed integer r. Taking K such blocks adds 1 modulo K.
private lemma correction {p : ℚ[X]} {D K : ℤ} (hd : 0 < D) (hk : 0 < K)
    (h : ∀ n : ℕ, ∃ z : ℤ, (D : ℚ) * v p n = z) (N : ℕ) :
    ∃ L : ℕ, ∀ z : ℤ, ∃ s ⊆ Ioc N L, ∃ t : ℤ, (D : ℚ) * s.sum (w p) = z + K * t := by
  let f (n : ℕ) := (D : ℚ) * w p n
  let P (r : ℤ) (m : ℕ) := ∃ s : Finset ℕ, (∀ i ∈ s, m < i) ∧
    ∃ t : ℤ, s.sum f = (r + 1 / (K : ℚ)) + K * t
  have hr : ∃ r : ℤ, ∀ m, P r m := by
    by_contra! hn
    have hev : ∀ᶠ m in atTop, ∀ r ∈ Ico 0 K, ¬ P r m := by
      rw [Finset.eventually_all]
      intro r _
      obtain ⟨a, ha⟩ := hn r
      filter_upwards [eventually_ge_atTop a] with m hm
      rintro ⟨s, hs, t, ht⟩
      exact ha ⟨s, fun i hi => hm.trans_lt (hs i hi), t, ht⟩
    obtain ⟨m, hm⟩ := hev.exists
    have hDK_pos : 0 < D.toNat * K.toNat :=
      Nat.mul_pos (Int.pos_iff_toNat_pos.mp hd) (Int.pos_iff_toNat_pos.mp hk)
    obtain ⟨s, hs, he⟩ := MathlibExt.NumberTheory.exists_egyptian_above
      (1 / ((D.toNat * K.toNat : ℕ) : ℚ)) (by positivity) m
    have hDK_cast : ((D.toNat * K.toNat : ℕ) : ℚ) = (D : ℚ) * (K : ℚ) := by
      have hD' : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hd.le
      have hK' : (K.toNat : ℤ) = K := Int.toNat_of_nonneg hk.le
      rw [Nat.cast_mul]
      have hDq : (D.toNat : ℚ) = (D : ℚ) := by exact_mod_cast hD'
      have hKq : (K.toNat : ℚ) = (K : ℚ) := by exact_mod_cast hK'
      rw [hDq, hKq]
    rw [hDK_cast] at he
    obtain ⟨z, hz⟩ := scaled h s
    apply hm (z % K) (mem_Ico.mpr ⟨Int.emod_nonneg _ hk.ne', Int.emod_lt_of_pos _ hk⟩)
    refine ⟨s, hs, z / K, ?_⟩
    unfold f
    rw [← mul_sum, hz, he]
    have ht : ((z % K : ℤ) : ℚ) + K * ((z / K : ℤ) : ℚ) = z := by
      exact_mod_cast Int.emod_add_mul_ediv z K
    have h₁ : (D : ℚ) * (1 / (D * (K : ℚ))) = 1 / (K : ℚ) := by field_simp
    linarith
  obtain ⟨r, hr⟩ := hr
  have hev : ∀ᶠ L in atTop, ∀ i ∈ Ico 0 K, ∃ s ⊆ Ioc N L,
      ∃ t : ℤ, (D : ℚ) * s.sum (w p) = i + K * t := by
    rw [Finset.eventually_all]
    intro i hi
    obtain ⟨s, hs, t, ht⟩ := repeat_sum f _ _ hr N (i * K).toNat
    obtain ⟨L, hl⟩ := s.finite_toSet.bddAbove
    filter_upwards [eventually_ge_atTop L] with M hm
    refine ⟨s, fun j hj => mem_Ioc.mpr ⟨hs j hj, (hl hj).trans hm⟩, i * r + t, ?_⟩
    unfold f at ht
    rw [← mul_sum, ← Int.cast_natCast, Int.toNat_of_nonneg
      (mul_nonneg (mem_Ico.mp hi).1 hk.le)] at ht
    rw [ht]
    push_cast
    field_simp
    ring
  obtain ⟨L, hL⟩ := hev.exists
  refine ⟨L, fun z => ?_⟩
  obtain ⟨s, hs, t, ht⟩ := hL (z % K)
    (mem_Ico.mpr ⟨Int.emod_nonneg _ hk.ne', Int.emod_lt_of_pos _ hk⟩)
  refine ⟨s, hs, t - z / K, ?_⟩
  rw [ht]
  exact_mod_cast (show z % K + K * t = z + K * (t - z / K) by
    linarith [Int.emod_add_mul_ediv z K])

-- The telescoping expansion uses denominators i(i+1). When i = 22j + 4, the
-- multiples by 2, 3 and 6 have residues 7, 5 and 10 modulo 11. None is a
-- product of consecutive integers. The final denominator 22n + 1 is odd.
private def u (i : ℕ) := i * (i + 1)

private def tag (i : ℕ) := 22 * i + 4

private def stop (n : ℕ) := 22 * n + 1

private lemma u_ge (i : ℕ) : i ≤ u i := by unfold u; nlinarith

private lemma u_inj : Function.Injective u :=
  StrictMono.injective (show StrictMono u from fun i j h => by unfold u; nlinarith)

private def parts (s : Finset ℕ) (i : ℕ) : Finset ℕ :=
  if i ∈ s.image tag then {2 * u i, 3 * u i, 6 * u i} else {u i}

private lemma part_cases {s : Finset ℕ} {i x : ℕ} (hx : x ∈ parts s i) :
    (x = u i ∧ x % 11 ≠ 7 ∧ x % 11 ≠ 5 ∧ x % 11 ≠ 10) ∨
    (x = 2 * u i ∧ x % 11 = 7) ∨ (x = 3 * u i ∧ x % 11 = 5) ∨
    (x = 6 * u i ∧ x % 11 = 10) := by
  have h : u i % 11 = i % 11 * (i % 11 + 1) % 11 := by
    unfold u
    simp [Nat.mul_mod, Nat.add_mod]
  unfold parts at hx
  split at hx
  next ht =>
    obtain ⟨j, _, hj⟩ := mem_image.mp ht
    have hi : i % 11 = 4 := by unfold tag at hj; omega
    rw [hi] at h
    norm_num at h
    simp only [mem_insert, mem_singleton] at hx
    omega
  next =>
    rw [mem_singleton] at hx
    left
    have : i % 11 < 11 := Nat.mod_lt _ (by decide)
    interval_cases i % 11 <;> norm_num at h <;> omega

private lemma part_bounds {s : Finset ℕ} {i x : ℕ} (hx : x ∈ parts s i) :
    i ≤ x ∧ x % 2 = 0 := by
  have he : u i % 2 = 0 := by
    unfold u
    rw [Nat.mul_mod, Nat.add_mod]
    have := Nat.mod_lt i (by decide : 0 < 2)
    interval_cases i % 2 <;> decide
  have := u_ge i
  have := part_cases hx
  omega

private lemma parts_disjoint (s : Finset ℕ) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (parts s i) (parts s j) := by
  apply disjoint_left.mpr
  intro x hx hy
  have h₁ := part_cases hx
  have h₂ := part_cases hy
  exact hne (u_inj (by omega))

private noncomputable def gain (p : ℚ[X]) : ℚ[X] :=
  let r := (C 22 * X + C 4) * (C 22 * X + C 5)
  p.comp (C 2 * r) + p.comp (C 3 * r) + p.comp (C 6 * r) - p.comp r

private lemma gain_val (p : ℚ[X]) (i : ℕ) :
    v (gain p) i = v p (2 * u (tag i)) + v p (3 * u (tag i)) +
      v p (6 * u (tag i)) - v p (u (tag i)) := by
  simp [v, gain, u, tag]
  ring_nf

private lemma part_sum (s : Finset ℕ) (f : ℕ → ℚ) {i : ℕ} (hi : 0 < i) :
    (parts s i).sum f = f (u i) + if i ∈ s.image tag then
      f (2 * u i) + f (3 * u i) + f (6 * u i) - f (u i) else 0 := by
  have := u_ge i
  unfold parts
  split
  · rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]
    ring
  simp

private lemma reciprocal_part (s : Finset ℕ) {i : ℕ} (hi : 0 < i) :
    (∑ j ∈ parts s i, 1 / (j : ℚ)) = -(1 / ((i + 1 : ℕ) : ℚ)) - -(1 / (i : ℚ)) := by
  rw [part_sum s (fun j => 1 / (j : ℚ)) hi]
  unfold u
  split <;> push_cast <;> field_simp <;> ring

private noncomputable def base (p : ℚ[X]) (a n : ℕ) :=
  v p (stop n) + ∑ i ∈ Ico a (stop n), v p (u i)

-- Replace 1/a by the sum of 1/(i(i+1)) for a ≤ i < stop n and 1/(stop n).
-- Each chosen split uses 1/d = 1/(2d) + 1/(3d) + 1/(6d).
private lemma chain {a n : ℕ} (ha : 0 < a) (hn : a ≤ n) (p : ℚ[X])
    {x : ℚ} (hx : Picks (v (gain p)) a n x) :
    ∃ t : Finset ℕ, (∀ j ∈ t, a ≤ j) ∧ (∑ j ∈ t, 1 / (j : ℚ)) = 1 / (a : ℚ) ∧
      t.sum (v p) = base p a n + x := by
  obtain ⟨s, hs, rfl⟩ := hx
  let I := Ico a (stop n)
  have hstop : a ≤ stop n := by unfold stop; omega
  have hi {i : ℕ} (h : i ∈ I) := (mem_Ico.mp h).1
  have hd : (↑I : Set ℕ).PairwiseDisjoint (parts s) :=
    fun _ _ _ _ h => parts_disjoint s h
  have hne : stop n ∉ I.biUnion (parts s) := by
    intro h
    obtain ⟨i, _, h⟩ := mem_biUnion.mp h
    have := (part_bounds h).2
    unfold stop at this
    omega
  refine ⟨insert (stop n) (I.biUnion (parts s)), ?_, ?_, ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hstop
    obtain ⟨i, h, h'⟩ := mem_biUnion.mp hj
    exact (hi h).trans (part_bounds h').1
  · rw [sum_insert hne, sum_biUnion hd, sum_congr rfl
      (fun i h => reciprocal_part s (ha.trans_le (hi h))),
      sum_Ico_sub (fun i => -(1 / (i : ℚ))) hstop]
    ring
  have hsub : s.image tag ⊆ I := by
    intro i h
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    have := mem_Ico.mp (hs hj)
    rw [mem_Ico]
    unfold tag stop
    omega
  have hinj : Function.Injective tag := fun _ _ h => by unfold tag at h; omega
  rw [sum_insert hne, sum_biUnion hd, sum_congr rfl
    (fun i h => part_sum s (v p) (ha.trans_le (hi h))), sum_add_distrib, sum_ite_mem,
    inter_eq_right.mpr hsub, sum_image hinj.injOn, ← add_assoc]
  exact congrArg (base p a n + ·) (sum_congr rfl fun i _ => (gain_val p i).symm)

private lemma gain_bound {p : ℚ[X]} {N : ℕ} (h : ∀ i ≥ N, 0 < v p i)
    (hm : MonotoneOn (v p) (Set.Ici N)) {n : ℕ} (hn : N ≤ n) :
    v p (6 * u (tag n)) ≤ v (gain p) n := by
  have h₀ := u_ge (tag n)
  have h₁ : N ≤ u (tag n) := by unfold tag at *; omega
  have h₂ := hm h₁ (show N ≤ 2 * u (tag n) by omega) (by omega)
  rw [gain_val]
  linarith [h (3 * u (tag n)) (by omega)]

private lemma gain_pos {p : ℚ[X]} (hp : 0 < p.leadingCoeff) :
    0 < (gain p).leadingCoeff := by
  obtain ⟨K, hK⟩ := increasing hp
  obtain ⟨L, hL⟩ := eventually_atTop.mp (pos hp)
  have he : ∀ᶠ n in atTop, 0 < v (gain p) n := by
    filter_upwards [eventually_ge_atTop (K + L)] with n hn
    apply lt_of_lt_of_le _ (gain_bound (N := K + L) (fun i hi => hL i (by omega))
      (hK.mono (Set.Ici_subset_Ici.mpr (by omega))) hn)
    apply hL
    have := u_ge (tag n)
    unfold tag at *
    omega
  by_contra! hn
  rcases hn.eq_or_lt with hz | hn
  · obtain ⟨n, hn⟩ := he.exists
    rw [leadingCoeff_eq_zero.mp hz] at hn
    simp [v] at hn
  obtain ⟨n, h₁, h₂⟩ := (he.and (pos (p := -gain p) (by rw [leadingCoeff_neg]; linarith))).exists
  exact h₁.not_ge (by simpa [v] using h₂.le)

private lemma base_step {p : ℚ[X]} {N a n : ℕ} (h : ∀ i ≥ N, 0 < v p i)
    (hm : MonotoneOn (v p) (Set.Ici N)) (ha : N ≤ a) (hn : a + 1 ≤ n) :
    base p a n + v p N ≤ base p a (n + 1) ∧
    base p a (n + 1) ≤ base p a n + 23 * v (gain p) n := by
  have h₁ : a ≤ stop n := by unfold stop; omega
  have h₂ : stop n < stop (n + 1) := by unfold stop; omega
  have h₃ : stop (n + 1) ≤ 2 * tag n := by unfold stop tag; omega
  have hu : u (stop (n + 1)) ≤ 6 * u (tag n) := by
    unfold u
    nlinarith
  have hv {i : ℕ} (hi : N ≤ i) (hi' : i ≤ 6 * u (tag n)) :
      v p i ≤ v (gain p) n :=
    (hm hi (hi.trans hi') hi').trans (gain_bound h hm (by omega))
  let s := Ico (stop n) (stop (n + 1))
  have hsum : (∑ i ∈ s, v p (u i)) ≤ 22 * v (gain p) n := by
    have he : s.card = 22 := by unfold s stop; rw [Nat.card_Ico]; omega
    have hs := sum_le_card_nsmul s (fun i => v p (u i)) (v (gain p) n) (by
      intro i hi
      obtain ⟨hl, hr⟩ := mem_Ico.mp hi
      apply hv (by have := u_ge i; omega)
      apply le_trans _ hu
      unfold u
      nlinarith)
    simpa [he, nsmul_eq_mul] using hs
  have hlow : v p N ≤ ∑ i ∈ s, v p (u i) := by
    have h₄ := u_ge (stop n)
    apply (hm (Set.mem_Ici.mpr le_rfl) (show N ≤ u (stop n) by omega) (by omega)).trans
    exact single_le_sum (f := fun i => v p (u i))
      (fun i hi => (h _ (by have := u_ge i; have := mem_Ico.mp hi; omega)).le)
      (mem_Ico.mpr ⟨le_rfl, h₂⟩)
  have hdiff := hm (show N ≤ stop n by omega) (show N ≤ stop (n + 1) by omega) h₂.le
  have htop := hv (show N ≤ stop (n + 1) by omega) ((u_ge _).trans hu)
  have he := sum_Ico_consecutive (fun i => v p (u i)) h₁ h₂.le
  unfold base
  unfold s at hsum hlow
  constructor <;> linarith [h (stop n) (by omega)]

private lemma cross (f b : ℕ → ℚ) {c : ℚ} (hc : 0 < c) (N : ℕ)
    (h : ∀ n ≥ N, f n + c ≤ f (n + 1) ∧ 0 ≤ b n) (x : ℚ) (hx : f N + b N ≤ x) :
    ∃ n ≥ N, f n + b n ≤ x ∧ x < f (n + 1) + b (n + 1) := by
  have he : ∃ k : ℕ, x < f (N + k) + b (N + k) := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((x - f N) / c)
    rw [div_lt_iff₀ hc] at hk
    have h₁ : f N + k * c ≤ f (N + k) := by
      clear hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc]
        push_cast
        linarith [(h (N + k) (by omega)).1]
    exact ⟨k, by linarith [(h (N + k) (by omega)).2]⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by
    intro hzero
    have := Nat.find_spec he
    rw [hzero, add_zero] at this
    linarith)
  have ht := Nat.find_spec he
  rw [hk] at ht
  exact ⟨N + k, by omega, le_of_not_gt (Nat.find_min he (by omega : k < Nat.find he)), ht⟩

private def Realizes (p : ℚ[X]) (L : ℕ) (y : ℚ) :=
  ∃ t : Finset ℕ, (∀ i ∈ t, L < i) ∧ (∑ i ∈ t, 1 / (i : ℚ)) = 1 ∧ t.sum (w p) = y

private lemma window {p : ℚ[X]} {N : ℕ} (h : ∀ i ≥ N, 0 < v p i)
    (hm : MonotoneOn (v p) (Set.Ici N)) {H : ℚ} (hr : Rich (gain p) H) (L : ℕ) (M : ℚ) :
    ∃ T : ℚ, ∀ x ≥ T, ∃ y ≤ x, ∀ j : ℕ, y + j * H ≤ x + M → Realizes p L (y + j * H) := by
  obtain ⟨s, hs, he⟩ := MathlibExt.NumberTheory.exists_egyptian_above 1 one_pos (L + N)
  have hne : s.Nonempty := nonempty_iff_ne_empty.mpr (by intro hz; simp [hz] at he)
  let a := s.max' hne
  have ha : a ∈ s := max'_mem _ _
  have h₀ := hs a ha
  let r := s.erase a
  let c := r.sum (v p) + 1
  obtain ⟨b, hb, ht⟩ := hr a
  obtain ⟨K, hk⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (a + 1)).and (hb.and (ht 24 M)))
  have hstep (n : ℕ) (hn : K ≤ n) := base_step h hm (show N ≤ a by omega) (hk n hn).1
  refine ⟨c + (base p a K + b K), fun x hx => ?_⟩
  obtain ⟨n, hn, hx₁, hx₂⟩ := cross (base p a) b (h N le_rfl) K
    (fun n hn => ⟨(hstep n hn).1, (hk n hn).2.1.1⟩) (x - c) (by linarith)
  obtain ⟨hn₁, hb', ht'⟩ := hk n hn
  obtain ⟨z, hz, hz'⟩ := ht' (x - c - (base p a n + b n)) (by linarith)
    (by linarith [hb'.2, (hstep n hn).2])
  refine ⟨c + (base p a n + b n) + z, by linarith, fun j hj => ?_⟩
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := chain (show 0 < a by omega) (show a ≤ n by omega) p
    (hz' j (by linarith))
  have hd : Disjoint r t := by
    apply disjoint_left.mpr
    intro i hi hti
    obtain ⟨hi, his⟩ := mem_erase.mp hi
    exact hi (le_antisymm (le_max' s i his) (ht₁ i hti))
  have hrec : (∑ i ∈ r ∪ t, 1 / (i : ℚ)) = 1 := by
    rw [sum_union hd, ht₂, show r = s.erase a from rfl, sum_erase_add _ _ ha, he]
  refine ⟨r ∪ t, ?_, hrec, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · have := hs i (mem_erase.mp hi).2
      omega
    have := ht₁ i hi
    omega
  unfold w
  rw [sum_add_distrib, hrec, sum_union hd, ht₃]
  unfold c
  ring

-- Leave room for any of the correction sums. Since K/D is H times the
-- denominator of H, the remaining distance is a nonnegative multiple of H.
private lemma represent {p : ℚ[X]} {N : ℕ} (h : ∀ i ≥ N, 0 < v p i)
    (hm : MonotoneOn (v p) (Set.Ici N)) {H : ℚ} (hh : 0 < H) (hr : Rich (gain p) H)
    {D : ℤ} (hd : 0 < D) (hz : ∀ n : ℕ, ∃ z : ℤ, (D : ℚ) * v p n = z) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
      ∃ s : Finset ℕ, (∀ i ∈ s, N < i) ∧ s.sum (w p) = m := by
  let K := D * H.num
  have hk : 0 < K := mul_pos hd (Rat.num_pos.mpr hh)
  obtain ⟨L, hl⟩ := correction hd hk hz N
  let M := (Ioc N L).sum (w p)
  obtain ⟨T, ht⟩ := window h hm hr (L + N) M
  refine ⟨⌈T + M⌉, fun m hm => ?_⟩
  have hm' : T + M ≤ (m : ℚ) := (Int.ceil_le).mp hm
  obtain ⟨y, hy, hy'⟩ := ht (m - M) (by linarith)
  have hw (i : ℕ) (hi : i ∈ Ioc N L) : 0 ≤ w p i :=
    add_nonneg (h i (mem_Ioc.mp hi).1.le).le (by positivity)
  have hm₀ : 0 ≤ M := sum_nonneg hw
  obtain ⟨t, _, ht₁, ht₂⟩ := hy' 0 (by push_cast; linarith)
  obtain ⟨z, hzt⟩ := scaled hz t
  rw [ht₂, ht₁] at hzt
  obtain ⟨s, hs, k, hsk⟩ := hl (D * m - z - D)
  have hs₁ := sum_nonneg (fun i hi => hw i (hs hi))
  have hs₂ : s.sum (w p) ≤ M := sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => hw i hi)
  let j : ℤ := -(H.den : ℤ) * k
  have hj : y + (j : ℚ) * H + s.sum (w p) = m := by
    have hnum := (div_eq_iff (by exact_mod_cast H.den_ne_zero : (H.den : ℚ) ≠ 0)).mp
      H.num_div_den
    unfold K at hsk
    unfold j
    push_cast at hzt hsk ⊢
    rw [hnum] at hsk
    apply mul_left_cancel₀ (show (D : ℚ) ≠ 0 by positivity)
    linarith only [hzt, hsk]
  have hj₀ : 0 ≤ j := by
    have hj₁ : 0 ≤ (j : ℚ) * H := by linarith
    exact_mod_cast nonneg_of_mul_nonneg_left hj₁ hh
  have hj' : y + (j.toNat : ℚ) * H + s.sum (w p) = m := by
    rwa [← Int.cast_natCast, Int.toNat_of_nonneg hj₀]
  obtain ⟨u, hu, _, he⟩ := hy' j.toNat (by linarith)
  refine ⟨u ∪ s, ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · have := hu i hi
      omega
    exact (mem_Ioc.mp (hs hi)).1
  rw [sum_union, he, hj']
  exact disjoint_left.mpr fun i hi hi' => by
    have := hu i hi
    have := (mem_Ioc.mp (hs hi')).2
    omega

-- For i > D, the fractional part of D * w p i is D/i and recovers i.
private lemma tail_injective {p : ℚ[X]} {D : ℤ} (hd : 0 < D)
    (hz : ∀ n : ℕ, ∃ z : ℤ, (D : ℚ) * v p n = z) :
    Set.InjOn (w p) (Set.Ioi D.toNat) := by
  have h (i : ℕ) (hi : i ∈ Set.Ioi D.toNat) :
      ∃ z : ℤ, (D : ℚ) * w p i = z + (D : ℚ) / i ∧
        0 < (D : ℚ) / i ∧ (D : ℚ) / i < 1 := by
    obtain ⟨z, he⟩ := hz i
    have hi' : D.toNat < i := hi
    have hp : 0 < i := by omega
    refine ⟨z, ?_, by positivity, (div_lt_one (by positivity)).mpr ?_⟩
    · unfold w
      rw [mul_add, he]
      ring
    exact_mod_cast (show D < (i : ℤ) by omega)
  intro i hi j hj he
  obtain ⟨a, ha, ha₁, ha₂⟩ := h i hi
  obtain ⟨b, hb, hb₁, hb₂⟩ := h j hj
  rw [he, hb] at ha
  have hab : a < b + 1 := by exact_mod_cast (show (a : ℚ) < b + 1 by linarith)
  have hba : b < a + 1 := by exact_mod_cast (show (b : ℚ) < a + 1 by linarith)
  have : a = b := by omega
  subst b
  have hdiv := add_left_cancel ha
  rw [div_eq_mul_inv, div_eq_mul_inv] at hdiv
  have hinv := mul_left_cancel₀ (show (D : ℚ) ≠ 0 by positivity) hdiv
  exact_mod_cast (inv_injective hinv).symm

/-- **Strong completeness of polynomial values plus reciprocals (Erdős Problem 351).** For every
polynomial $p$ with rational coefficients and positive leading coefficient, let $A_p$ be the set
of rational numbers $p(n) + 1/n$, where $n$ ranges over the positive integers. Then $A_p$ is
strongly complete: for every finite set $B$ of rational numbers there is an integer $N_0$ such
that every integer $m \ge N_0$ is the sum of the elements of some finite subset of
$A_p \setminus B$.

Resolved true: The maintained Erdős Problems page marks Problem 351 proved in the affirmative
and records that the positive solution follows from the positive solution of Problem 283.
Source: plby/lean-proofs, src/latest/Util/PolynomialEgyptianSums.lean (theorem
corollary_7_pos_leading, used by src/latest/ErdosProblems/Erdos351.lean), pinned revision
8822f7ddef30fadbd92e1c6ab4ed897af356af5e,
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/Util/PolynomialEgyptianSums.lean#L10266.
Moved from `OpenConjectures/NumberTheory/ErdosProblem351`.
-/
public theorem StrongCompletenessQuestion_holds : EP351.StrongCompletenessQuestion := by
  intro p hp B hB
  obtain ⟨D, hd, hz⟩ := denominator p
  have hi := tail_injective hd hz
  let bad := Set.Ioi D.toNat ∩ w p ⁻¹' B
  have hbad : bad.Finite := Set.Finite.of_finite_image
    (hB.subset (Set.image_subset_iff.mpr fun _ h => h.2)) (hi.mono Set.inter_subset_left)
  obtain ⟨J, hj⟩ := hbad.bddAbove
  obtain ⟨K, hk⟩ := increasing hp
  obtain ⟨L, hl⟩ := eventually_atTop.mp (pos hp)
  let N := D.toNat + J + K + L
  have hn : D.toNat ≤ N ∧ J ≤ N ∧ K ≤ N ∧ L ≤ N := by unfold N; omega
  obtain ⟨H, hh, hr⟩ := rich (gain_pos hp)
  obtain ⟨m₀, h⟩ := represent (N := N) (fun i hi => hl i (by omega))
    (hk.mono (Set.Ici_subset_Ici.mpr (by omega))) hh hr hd hz
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨s, hs, he⟩ := h m hm
  refine ⟨s.image (w p), ?_, (sum_image (hi.mono ?_)).trans he⟩
  · intro x hx
    obtain ⟨i, his, rfl⟩ := mem_image.mp hx
    have := hs i his
    refine ⟨⟨i, by omega, rfl⟩, fun hb => ?_⟩
    exact (show J < i by omega).not_ge (hj ⟨Set.mem_Ioi.mpr (by omega), hb⟩)
  · intro i his
    exact Set.mem_Ioi.mpr (hn.1.trans_lt (hs i his))

end MathlibExt.NumberTheory.ErdosProblem351Wanted
