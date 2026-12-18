/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Disjoint
public import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.NumberTheory.PrimeCounting.ChebyshevThetaLowerBound
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Erdős Problem #883 (2)

For every `ℓ ≥ 1` and all sufficiently large `n`, if `A ⊆ {1, …, n}` has size
strictly above the threshold (`erdosThreshold n < A.card`), then `G(A)` contains
a complete tripartite graph with part sizes `(1, ℓ, ℓ)`.
UnsolvedMath record `EP-883`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.NumberTheory.ErdosProblem883Question2Wanted

/-- Erdős threshold from EP-883: `⌊n/2⌋ + ⌊n/3⌋ - ⌊n/6⌋` via `ℕ` division. -/
def erdosThreshold (n : ℕ) : ℕ :=
  n / 2 + n / 3 - n / 6

/-- Complete tripartite containment with part sizes `(1, ℓ, ℓ)` for the coprimality graph `G(A)`
of EP-883: a center `v₀` and disjoint `ℓ`-sets `L₁, L₂`, all in `A` and distinct, with every
cross-part pair coprime. -/
def ContainsCompleteTripartite1LL (A : Finset ℕ) (ell : ℕ) : Prop :=
  ∃ v₀ : ℕ, ∃ L₁ L₂ : Finset ℕ,
    v₀ ∈ A ∧ L₁ ⊆ A ∧ L₂ ⊆ A ∧
    L₁.card = ell ∧ L₂.card = ell ∧
    v₀ ∉ L₁ ∧ v₀ ∉ L₂ ∧ Disjoint L₁ L₂ ∧
    (∀ a ∈ L₁, Nat.Coprime v₀ a) ∧
    (∀ b ∈ L₂, Nat.Coprime v₀ b) ∧
    (∀ a ∈ L₁, ∀ b ∈ L₂, Nat.Coprime a b)

/-- Second question of EP-883: for every `ℓ ≥ 1`, for all sufficiently large
`n`, every `A ⊆ {1, …, n}` above the threshold has `G(A)` containing a
complete tripartite graph with part sizes `(1, ℓ, ℓ)`. -/
def Statement : Prop :=
  ∀ (ell : ℕ), 1 ≤ ell →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 n → erdosThreshold n < A.card →
      ContainsCompleteTripartite1LL A ell

open Finset

/- The proof uses aligned blocks of eighteen. Three six-element rows form a block.
Without a coprime triangle, a block contains at most eleven members of A unless
it consists exactly of the multiples of two or three. Thus many missing multiples
force many disjoint triangles. Coloring their prime factors extracts the desired
parts. In the complementary case we build the parts from doubles and triples of primes. -/

-- The same edge works in every translate by a multiple of six: its difference
-- has no prime factor other than two and three.
private def edge (i j : ℕ) : Prop := i < j ∧ j - i ∣ 6 ^ 4 ∧ i.Coprime j

private instance (i j : ℕ) : Decidable (edge i j) := by unfold edge; infer_instance

private lemma edge_shift {i j : ℕ} (h : edge i j) (t : ℕ) :
    (6 * t + i).Coprime (6 * t + j) := by
  obtain ⟨hlt, hd, hc⟩ := h
  by_contra hn
  obtain ⟨p, hp, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hdiff : p ∣ j - i := by
    rw [show j-i = (6 * t + j)-(6 * t + i) by omega]
    exact Nat.dvd_sub hb ha
  have hp6 := hp.dvd_of_dvd_pow (hdiff.trans hd)
  have hm : p ∣ 6 * t := dvd_mul_of_dvd_left hp6 t
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc ((Nat.dvd_add_right hm).mp ha)
    ((Nat.dvd_add_right hm).mp hb))

private def triangle (s : Finset ℕ) : Prop :=
  ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, edge i j ∧ edge i k ∧ edge j k

private instance (s : Finset ℕ) : Decidable (triangle s) := by unfold triangle; infer_instance

private def row (o : ℕ) : Finset ℕ := {2, 4, 6, o}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
-- Enumerate the subsets of a six-element row.
private lemma six_table : ∀ s ∈ (Icc 1 6).powerset, 4 ≤ s.card →
    triangle s ∨ ∃ o ∈ ({1, 3, 5} : Finset ℕ), s = row o := by decide

private def join (s u : Finset ℕ) (w : ℕ) := s ∪ u.image (w + ·)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
-- Check the twenty-seven possible triples of extremal rows.
private lemma three_rows_table : ∀ a ∈ ({1, 3, 5} : Finset ℕ),
    ∀ b ∈ ({1, 3, 5} : Finset ℕ), ∀ c ∈ ({1, 3, 5} : Finset ℕ),
    a = 3 ∧ b = 3 ∧ c = 3 ∨ triangle (join (join (row a) (row b) 6) (row c) 12) := by decide

private def slice (A : Finset ℕ) (b w : ℕ) : Finset ℕ :=
  (Icc 1 w).filter fun i => b + i ∈ A

private lemma mem_slice {A : Finset ℕ} {b w i : ℕ} :
    i ∈ slice A b w ↔ 1 ≤ i ∧ i ≤ w ∧ b + i ∈ A := by simp [slice, and_assoc]

private lemma slice_add (A : Finset ℕ) (b w v : ℕ) :
    slice A b (w + v) = join (slice A b w) (slice A (b + w) v) w := by
  ext i
  simp only [mem_slice, join, mem_union, mem_image]
  constructor
  · rintro ⟨hi, hi', hA⟩
    by_cases h : i ≤ w
    · exact Or.inl ⟨hi, h, hA⟩
    · exact Or.inr ⟨i - w, ⟨by omega, by omega, by convert hA using 1; omega⟩, by omega⟩
  · rintro (⟨hi, hi', hA⟩ | ⟨j, ⟨hj, hj', hA⟩, rfl⟩)
    · exact ⟨hi, by omega, hA⟩
    · exact ⟨by omega, by omega, by simpa [add_assoc] using hA⟩

private lemma slice_card_add (A : Finset ℕ) (b w v : ℕ) :
    (slice A b (w + v)).card = (slice A b w).card + (slice A (b + w) v).card := by
  rw [slice_add, join, card_union_of_disjoint, card_image_of_injective _ (add_right_injective w)]
  refine disjoint_left.mpr ?_
  intro i hi hu
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
  obtain ⟨_, hi', _⟩ := mem_slice.mp hi
  obtain ⟨hj', _, _⟩ := mem_slice.mp hj
  omega

private lemma slice_le (A : Finset ℕ) (b w : ℕ) : (slice A b w).card ≤ w := by
  simpa [slice] using card_le_card (filter_subset (fun i => b + i ∈ A) (Icc 1 w))

private def regular : Finset ℕ := join (join (row 3) (row 3) 6) (row 3) 12

private lemma regular_mem : ∀ i ∈ Icc 1 18, i ∈ regular ↔ 2 ∣ i ∨ 3 ∣ i := by decide

private def goodBlock (A : Finset ℕ) (q : ℕ) : Prop :=
  ∃ x ∈ slice A (18 * q) 18, ∃ y ∈ slice A (18 * q) 18, ∃ z ∈ slice A (18 * q) 18,
    x < y ∧ y < z ∧ (18 * q + x).Coprime (18 * q + y) ∧ (18 * q + x).Coprime (18 * q + z) ∧
      (18 * q + y).Coprime (18 * q + z)

private instance (A : Finset ℕ) (q : ℕ) : Decidable (goodBlock A q) := by
  unfold goodBlock; infer_instance

private lemma good_of_triangle {A : Finset ℕ} {q d w : ℕ} (hd : 6 * d + w ≤ 18)
    (h : triangle (slice A (18 * q + 6 * d) w)) : goodBlock A q := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := h
  have hm {i} (hi : i ∈ slice A (18 * q + 6 * d) w) : 6 * d + i ∈ slice A (18 * q) 18 := by
    obtain ⟨h₁, h₂, h₃⟩ := mem_slice.mp hi
    exact mem_slice.mpr ⟨by omega, by omega, by simpa [add_assoc] using h₃⟩
  have he {i j} (hij : edge i j) : (18 * q + (6 * d + i)).Coprime (18 * q + (6 * d + j)) := by
    convert edge_shift hij (3 * q + d) using 1 <;> omega
  exact ⟨_, hm hx, _, hm hy, _, hm hz, Nat.add_lt_add_left hxy.1 _,
    Nat.add_lt_add_left hyz.1 _, he hxy, he hxz, he hyz⟩

private lemma block_stability {A : Finset ℕ} {q : ℕ} (h : ¬goodBlock A q) :
    (slice A (18 * q) 18).card < 12 ∨ slice A (18 * q) 18 = regular := by
  let s (d : ℕ) := slice A (18 * q + 6 * d) 6
  have cls (d : ℕ) (hd : d < 3) (hc : 4 ≤ (s d).card) :
      ∃ o ∈ ({1, 3, 5} : Finset ℕ), s d = row o := by
    apply (six_table _ (mem_powerset.mpr (filter_subset _ _)) hc).resolve_left
    exact fun ht => h (good_of_triangle (by omega) ht)
  have ub (d : ℕ) (hd : d < 3) : (s d).card ≤ 4 := by
    by_contra! hn
    obtain ⟨o, ho, he⟩ := cls d hd hn.le
    have hfour : ∀ i ∈ ({1, 3, 5} : Finset ℕ), (row i).card = 4 := by decide
    rw [he, hfour o ho] at hn
    omega
  have hj : slice A (18 * q) 18 = join (join (s 0) (s 1) 6) (s 2) 12 := by
    rw [slice_add A _ 12 6, slice_add A _ 6 6]; simp [s]
  have hc : (slice A (18 * q) 18).card = (s 0).card + (s 1).card + (s 2).card := by
    rw [slice_card_add A _ 12 6, slice_card_add A _ 6 6]; simp [s]
  by_cases hl : (slice A (18 * q) 18).card < 12
  · exact Or.inl hl
  have u := ub 0 (by decide)
  have v := ub 1 (by decide)
  have w := ub 2 (by decide)
  obtain ⟨a, ha, ea⟩ := cls 0 (by decide) (by omega)
  obtain ⟨b, hb, eb⟩ := cls 1 (by decide) (by omega)
  obtain ⟨c, hc', ec⟩ := cls 2 (by decide) (by omega)
  rw [ea, eb, ec] at hj
  rcases three_rows_table a ha b hb c hc' with ⟨rfl, rfl, rfl⟩ | ht
  · exact Or.inr hj
  · rw [← hj] at ht
    exact False.elim (h (good_of_triangle (d := 0) (w := 18) (by decide) (by simpa using ht)))

private def covered (n : ℕ) : Finset ℕ := (Icc 1 n).filter fun m => 2 ∣ m ∨ 3 ∣ m

private lemma covered_card (n : ℕ) : (covered n).card = erdosThreshold n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have he : covered (n + 1) = if 2 ∣ n + 1 ∨ 3 ∣ n + 1 then insert (n + 1) (covered n)
        else covered n := by
      split <;> rename_i hc <;> ext i <;> simp only [covered, mem_filter, mem_Icc, mem_insert]
      all_goals by_cases hi : i = n + 1
      all_goals first | subst i; simp_all | omega
    have hn : n + 1 ∉ covered n := by simp [covered]
    rw [he]; split <;> simp only [card_insert_of_notMem hn, ih, erdosThreshold]
    all_goals have h := Nat.mod_lt n (by decide : 0 < 6)
    all_goals interval_cases h' : n % 6 <;> omega

private def blocks (A : Finset ℕ) (t : ℕ) := (range t).filter (goodBlock A)

private lemma tile_budget (A : Finset ℕ) (n q : ℕ) :
    (slice (covered n \ A) (18 * q) 18).card + 18 * (slice A (18 * q) 18).card ≤
      216 + (if goodBlock A q then 126 else 0) := by
  have hm := slice_le (covered n \ A) (18 * q) 18
  have ha := slice_le A (18 * q) 18
  split <;> rename_i h
  · omega
  rcases block_stability h with hs | hs
  · omega
  have hreg : regular.card = 12 := by decide
  have hz : slice (covered n \ A) (18 * q) 18 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨h₁, h₂, h₃⟩ := mem_slice.mp hi
    obtain ⟨he, hn⟩ := mem_sdiff.mp h₃
    obtain ⟨_, hd⟩ := mem_filter.mp he
    have hi' := (regular_mem i (mem_Icc.mpr ⟨h₁, h₂⟩)).mpr (by omega)
    rw [← hs] at hi'
    exact hn (mem_slice.mp hi').2.2
  rw [hz, hs, hreg]; decide

private lemma budget (A : Finset ℕ) (n t : ℕ) :
    (slice (covered n \ A) 0 (18 * t)).card + 18 * (slice A 0 (18 * t)).card ≤
      216 * t + 126 * (blocks A t).card := by
  induction t with
  | zero => simp [slice, blocks]
  | succ t ih =>
    simp only [Nat.mul_succ, slice_card_add, zero_add]
    have hi := tile_budget A n t
    have hn : t ∉ blocks A t := by simp [blocks]
    have he : blocks A (t + 1) = if goodBlock A t then insert t (blocks A t) else blocks A t := by
      simp [blocks, range_add_one, filter_insert]
    rw [he]
    split <;> rename_i h <;>
      simp only [h, ite_true, ite_false, card_insert_of_notMem hn] at * <;> omega

private lemma missing_le {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hcard : erdosThreshold n < A.card) :
    (covered n \ A).card ≤ 216 + 126 * (blocks A (n/18 + 1)).card := by
  let t := n/18 + 1
  have enough {s : Finset ℕ} (hs : s ⊆ Icc 1 n) : slice s 0 (18 * t) = s := by
    ext i
    rw [mem_slice, zero_add]
    constructor
    · exact fun h => h.2.2
    · intro hi
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp (hs hi)
      exact ⟨h₁, by dsimp [t]; omega, hi⟩
  have h := budget A n t
  rw [enough hA, enough (s := covered n \ A) (sdiff_subset.trans (filter_subset _ _))] at h
  dsimp only [t] at h
  unfold erdosThreshold at hcard
  omega

-- A square-root lower bound for the prime count is enough here. No asymptotic
-- for primes is needed: use the elementary lower bound on Chebyshev's theta.
private lemma count_sq (n : ℕ) (hn : 9 ≤ n) : n ≤ 110 * ((n / 3).primesLE.card) ^ 2 + 3 := by
  let m := n / 3
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hr : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have ht := MetaMathlibExt.chebyshev_theta_gt_one_third m hr
  rw [Chebyshev.theta_eq_sum_primesLE_log] at ht
  have hu : (∑ p ∈ m.primesLE, Real.log p) ≤ m.primesLE.card * Real.log m := by
    calc _ ≤ ∑ _ ∈ m.primesLE, Real.log m := by
              apply sum_le_sum
              intro p hp
              exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos)
                (by exact_mod_cast (Nat.mem_primesLE.mp hp).1)
         _ = _ := by simp
  have hl := Real.log_le_rpow_div (show (0 : ℝ) ≤ m by positivity) (by norm_num : (0 : ℝ) < 1/2)
  rw [← Real.sqrt_eq_rpow] at hl
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ m by positivity)
  have hsp : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  have hp : Real.sqrt m < 6 * (m.primesLE.card : ℝ) := by
    apply (mul_lt_mul_iff_left₀ hsp).mp
    nlinarith only [ht, hu, hs, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m.primesLE.card)]
  have hm' : m ≤ 36 * m.primesLE.card ^ 2 := by
    exact_mod_cast (show (m : ℝ) ≤ 36 * (m.primesLE.card : ℝ) ^ 2 by
      nlinarith [sq_nonneg (6 * (m.primesLE.card : ℝ) - Real.sqrt m),
        mul_self_le_mul_self (Real.sqrt_nonneg _) hp.le])
  change n ≤ 110 * m.primesLE.card ^ 2 + 3
  dsimp only [m] at hm' ⊢
  omega

-- Removing the bounded primes from the product gives a uniform, elementary
-- subpower bound for three colors on the prime factors of three vertices.
private def width (n : ℕ) := (Icc 1 n).sup fun v => v.primeFactors.card

private lemma width_bound {n : ℕ} (hn : 1 ≤ n) :
    (3 ^ (3 * width n)) ^ 4 ≤ (3 ^ 12) ^ (3 ^ 12) * n := by
  let K : ℕ := 3 ^ 12
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup (s := Icc 1 n)
    (f := fun v : ℕ => v.primeFactors.card) ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hpos := (mem_Icc.mp hm).1
  let S := m.primeFactors.filter fun p => K ≤ p
  have hsmall : (m.primeFactors.filter fun p => ¬ K ≤ p).card ≤ K := by
    simpa using card_le_card (show (m.primeFactors.filter fun p => ¬ K ≤ p) ⊆ range K from
      fun p hp => mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2))
  have hcard := card_filter_add_card_filter_not (s := m.primeFactors) (K ≤ ·)
  have hlarge : K ^ S.card ≤ m := calc
    _ = ∏ _p ∈ S, K := by simp
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod fun p hp => (mem_filter.mp hp).2
    _ ≤ ∏ p ∈ m.primeFactors, p := by
      exact Finset.prod_le_prod_of_subset_of_one_le (filter_subset _ _)
        (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    _ ≤ m := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd m)
  have ha : width n ≤ K + S.card := by change (Icc 1 n).sup _ ≤ _; rw [he]; dsimp [S]; omega
  have hb : K ^ width n ≤ K ^ (K + S.card) := Nat.pow_le_pow_right (by dsimp [K]; positivity) ha
  rw [pow_add] at hb
  calc
    (3 ^ (3 * width n)) ^ 4 = K ^ width n := by simp only [K, ← pow_mul]; congr 1; omega
    _ ≤ K ^ K * m := hb.trans (Nat.mul_le_mul_left _ hlarge)
    _ ≤ _ := Nat.mul_le_mul_left _ (mem_Icc.mp hm).2

-- Color an arbitrary finite ground set with three colors. Prescribing at most R
-- coordinates per row leaves at least a proportion 3 ^ (-R) of all colorings.
private lemma color_rows {X U : Type*} [Fintype X] [Finite U]
    (keys : X → Finset U) (tag : X → U → Fin 3) {R ell : ℕ}
    (hR : ∀ i, (keys i).card ≤ R) (hell : 0 < ell)
    (hX : ell * 3 ^ R ≤ Fintype.card X) :
    ∃ c : U → Fin 3, ∃ S : Finset X, S.card = ell ∧
      ∀ i ∈ S, ∀ p ∈ keys i, c p = tag i p := by
  classical
  let : Fintype U := Fintype.ofFinite U
  let palette (i : X) (p : U) : Finset (Fin 3) := if p ∈ keys i then {tag i p} else univ
  let C (i : X) := Fintype.piFinset (palette i)
  let S (c : U → Fin 3) := univ.filter fun i => c ∈ C i
  have hc (i : X) : 3 ^ Fintype.card U ≤ (C i).card * 3 ^ R := by
    let free := univ.filter fun p => p ∉ keys i
    have htotal : free.card + (keys i).card = Fintype.card U := by
      simpa [free, add_comm] using card_filter_add_card_filter_not (s := univ) (· ∈ keys i)
    have he : (C i).card = 3 ^ free.card := by
      rw [show (C i).card = ∏ p, (palette i p).card from Fintype.card_piFinset _]
      calc
        _ = ∏ p : U, if p ∉ keys i then 3 else 1 := by
          apply prod_congr rfl
          intro p _
          by_cases h : p ∈ keys i <;> simp [palette, h]
        _ = _ := by rw [← prod_filter]; simp [free]
    rw [he, ← pow_add, ← htotal]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (hR i) _)
  have hswap : ∑ i, (C i).card = ∑ c, (S c).card := by
    calc
      _ = ∑ i, ∑ c : U → Fin 3, if c ∈ C i then 1 else 0 := by simp
      _ = _ := by rw [sum_comm]; simp [S, sum_boole]
  obtain ⟨c, hbig⟩ : ∃ c, ell ≤ (S c).card := by
    by_contra! h
    have hle : ∑ c, (S c).card ≤ Fintype.card (U → Fin 3) * (ell-1) := by
      simpa using sum_le_sum (s := univ) (g := fun _ : U → Fin 3 => ell-1)
        (fun c _ => Nat.le_sub_one_of_lt (h c))
    have hh : Fintype.card X * 3 ^ Fintype.card U ≤ (∑ c, (S c).card) * 3 ^ R := by
      rw [← hswap, sum_mul]
      simpa using sum_le_sum (s := univ) (fun i _ => hc i)
    have hnum : Fintype.card (U → Fin 3) = 3 ^ Fintype.card U := by simp
    rw [hnum] at hle
    have hchain := (Nat.mul_le_mul_right (3 ^ Fintype.card U) hX).trans
      (hh.trans (Nat.mul_le_mul_right _ hle))
    have hpos : 0 < 3 ^ R * 3 ^ Fintype.card U := by positivity
    have hp := Nat.mul_lt_mul_of_pos_right (show ell-1 < ell by omega) hpos
    exact (not_lt_of_ge (by simpa [mul_assoc, mul_comm, mul_left_comm] using hchain)) hp
  obtain ⟨T, hT, hsize⟩ := exists_subset_card_eq hbig
  refine ⟨c, T, hsize, ?_⟩
  intro i hi p hp
  have hmem := (mem_filter.mp (hT hi)).2
  have hcol := Fintype.mem_piFinset.mp hmem p
  simpa [palette, hp] using hcol

private def support (n m : ℕ) :=
  (univ : Finset (Fin (n + 1))).filter fun p => p.val ∈ m.primeFactors

private lemma support_le (n m : ℕ) : (support n m).card ≤ m.primeFactors.card :=
  card_le_card_of_injOn Fin.val (fun _ hp => (mem_filter.mp hp).2)
    (fun _ _ _ _ he => Fin.ext he)

private lemma support_disj {n a b : ℕ} (h : a.Coprime b) :
    Disjoint (support n a) (support n b) := by
  apply disjoint_left.mpr
  intro p ha hb
  have hx := (mem_filter.mp ha).2
  have hy := (mem_filter.mp hb).2
  exact (Nat.prime_of_mem_primeFactors hx).ne_one (Nat.eq_one_of_dvd_coprimes h
    (Nat.dvd_of_mem_primeFactors hx) (Nat.dvd_of_mem_primeFactors hy))

private lemma coprime_of_colors {n a b : ℕ} (ha : a ∈ Icc 1 n) (hb : b ∈ Icc 1 n)
    {c : Fin (n + 1) → Fin 3} {u v : Fin 3} (huv : u ≠ v)
    (hc : ∀ p ∈ support n a, c p = u) (hd : ∀ p ∈ support n b, c p = v) : a.Coprime b := by
  by_contra h
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨hap, han⟩ := mem_Icc.mp ha
  obtain ⟨hbp, _⟩ := mem_Icc.mp hb
  let q : Fin (n + 1) := ⟨p, by have := Nat.le_of_dvd hap hpa; omega⟩
  have h₁ := hc q (mem_filter.mpr ⟨mem_univ _, hp.mem_primeFactors hpa (by omega)⟩)
  have h₂ := hd q (mem_filter.mpr ⟨mem_univ _, hp.mem_primeFactors hpb (by omega)⟩)
  exact huv (h₁.symm.trans h₂)

-- Different eighteen-element blocks are disjoint, and each triangle is strictly ordered.
private lemma many_blocks {A : Finset ℕ} {n t ell : ℕ} (hA : A ⊆ Icc 1 n) (hell : 0 < ell)
    (hbig : ell * 3 ^ (3 * width n) ≤ (blocks A t).card) : ContainsCompleteTripartite1LL A ell := by
  classical
  let X := ↥(blocks A t)
  have hr (i : X) : ∃ a b c, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ 18 * i.val < a ∧ a < b ∧ b < c ∧
      c ≤ 18 * i.val + 18 ∧ a.Coprime b ∧ a.Coprime c ∧ b.Coprime c := by
    obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, h₁, h₂, h₃⟩ := (mem_filter.mp i.property).2
    obtain ⟨hx₁, _, hxA⟩ := mem_slice.mp hx
    obtain ⟨_, _, hyA⟩ := mem_slice.mp hy
    obtain ⟨_, hz₂, hzA⟩ := mem_slice.mp hz
    exact ⟨_, _, _, hxA, hyA, hzA, by omega, by omega, by omega, by omega, h₁, h₂, h₃⟩
  choose a b d ha hb hd hlo hab hbd hhi hcop₁ hcop₂ hcop₃ using hr
  let K (i : X) := support n (a i) ∪ support n (b i) ∪ support n (d i)
  let tag (i : X) (p : Fin (n + 1)) : Fin 3 :=
    if p ∈ support n (a i) then 0 else if p ∈ support n (b i) then 1 else 2
  have hsize {v} (hv : v ∈ A) : (support n v).card ≤ width n :=
    (support_le n v).trans (Finset.le_sup (f := fun m : ℕ => m.primeFactors.card) (hA hv))
  have hK (i : X) : (K i).card ≤ 3 * width n := by
    dsimp only [K]; have := card_union_le (support n (a i) ∪ support n (b i)) (support n (d i))
    have := card_union_le (support n (a i)) (support n (b i))
    have := hsize (ha i); have := hsize (hb i); have := hsize (hd i); omega
  obtain ⟨c, S, hS, hs⟩ := color_rows K tag hK hell (by simpa [X] using hbig)
  have hca i (hi : i ∈ S) : ∀ p ∈ support n (a i), c p = 0 := by
    intro p hp
    simpa [tag, hp] using hs i hi p (by simp [K, hp])
  have hcb i (hi : i ∈ S) : ∀ p ∈ support n (b i), c p = 1 := by
    intro p hp
    have hnp := (disjoint_left.mp (support_disj (n := n) (hcop₁ i)).symm) hp
    simpa [tag, hp, hnp] using hs i hi p (by simp [K, hp])
  have hcd i (hi : i ∈ S) : ∀ p ∈ support n (d i), c p = 2 := by
    intro p hp
    have hn₁ := (disjoint_left.mp (support_disj (n := n) (hcop₂ i)).symm) hp
    have hn₂ := (disjoint_left.mp (support_disj (n := n) (hcop₃ i)).symm) hp
    simpa [tag, hp, hn₁, hn₂] using hs i hi p (by simp [K, hp])
  obtain ⟨o, ho⟩ := card_pos.mp (show 0 < S.card by omega)
  have sep {i j : X} {x y : ℕ} (h₁ : 18 * i.val < x) (h₂ : x ≤ 18 * i.val + 18)
      (h₃ : 18 * j.val < y) (h₄ : y ≤ 18 * j.val + 18) (he : x = y) : i = j :=
    Subtype.ext (by omega)
  have loc (i : X) := And.intro (hlo i) (And.intro (hab i) (And.intro (hbd i) (hhi i)))
  have neqab (i j : X) : a i ≠ b j := by
    intro he; have := loc i; have := loc j
    obtain rfl := sep (j := j) (hlo i) (by omega) (by omega) (by omega) he
    omega
  have neqad (i j : X) : a i ≠ d j := by
    intro he; have := loc i; have := loc j
    obtain rfl := sep (hlo i) (by omega) (by omega) (hhi j) he
    omega
  have neqbd (i j : X) : b i ≠ d j := by
    intro he; have := loc i; have := loc j
    obtain rfl := sep (i := i) (by omega) (by omega) (by omega) (hhi j) he
    omega
  have injb : Function.Injective b := by
    intro i j he; have := loc i; have := loc j
    exact sep (by omega) (by omega) (by omega) (by omega) he
  have injd : Function.Injective d := by
    intro i j he; have := loc i; have := loc j
    exact sep (by omega) (hhi i) (by omega) (hhi j) he
  refine ⟨a o, S.image b, S.image d, ha o, ?_, ?_, (card_image_of_injective _ injb).trans hS,
    (card_image_of_injective _ injd).trans hS, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hb i
  · rintro _ hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hd i
  · intro h; obtain ⟨j, _, he⟩ := mem_image.mp h; exact neqab o j he.symm
  · intro h; obtain ⟨j, _, he⟩ := mem_image.mp h; exact neqad o j he.symm
  · apply disjoint_left.mpr
    intro v hv hu; obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    obtain ⟨j, _, he⟩ := mem_image.mp hu; exact neqbd i j he.symm
  · intro v hv; obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact coprime_of_colors (hA (ha o)) (hA (hb i)) (by decide : (0 : Fin 3) ≠ 1)
      (hca o ho) (hcb i hi)
  · intro v hv; obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact coprime_of_colors (hA (ha o)) (hA (hd i)) (by decide : (0 : Fin 3) ≠ 2)
      (hca o ho) (hcd i hi)
  · intro v hv w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    exact coprime_of_colors (hA (hb i)) (hA (hd j)) (by decide : (1 : Fin 3) ≠ 2)
      (hcb i hi) (hcd j hj)

-- When there are few irregular blocks, most doubles and triples of primes are present.
private lemma few_missing {n ell : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hcard : erdosThreshold n < A.card)
    (hπ : 2 * ell + 5 + width n + 2 * (covered n \ A).card ≤ (n / 3).primesLE.card) :
    ContainsCompleteTripartite1LL A ell := by
  obtain ⟨v, hv, hout⟩ := exists_mem_notMem_of_card_lt_card (by simpa [covered_card] using hcard :
    (covered n).card < A.card)
  have h₆ : ¬(2 ∣ v ∨ 3 ∣ v) := fun h => hout (mem_filter.mpr ⟨hA hv, h⟩)
  have hvp := (mem_Icc.mp (hA hv)).1
  let P := (n / 3).primesLE
  let B := covered n \ A
  let bad (d : ℕ) := P.filter fun p => d * p ∉ A
  let G := P.filter fun p => 5 ≤ p ∧ ¬ p ∣ v ∧ 2 * p ∈ A ∧ 3 * p ∈ A
  have hbad {d : ℕ} (hd : d = 2 ∨ d = 3) : (bad d).card ≤ B.card := by
    apply card_le_card_of_injOn (d * ·)
    · intro p hp
      obtain ⟨hP, hn⟩ := mem_filter.mp hp
      obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hP
      have hpos := hprime.pos
      apply mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ?_, ?_⟩, hn⟩
      · change 1 ≤ d * p ∧ d * p ≤ n
        rcases hd with rfl | rfl <;> constructor <;> omega
      · rcases hd with rfl | rfl <;> simp
    · intro p _ q _ he
      change d * p = d * q at he
      rcases hd with rfl | rfl <;> omega
  have hcover : P ⊆ G ∪ range 5 ∪ v.primeFactors ∪ bad 2 ∪ bad 3 := by
    intro p hp
    have hh := Nat.prime_of_mem_primesLE hp
    simp only [mem_union, mem_range, G, bad, mem_filter, hp, true_and]
    by_cases hl : p < 5
    · tauto
    by_cases hdiv : p ∣ v
    · have := hh.mem_primeFactors hdiv (by omega : v ≠ 0); tauto
    have h₅ := Nat.le_of_not_gt hl
    tauto
  have hG : 2 * ell ≤ G.card := by
    have h := card_le_card hcover
    have h₁ := card_union_le G (range 5)
    have h₂ := card_union_le (G ∪ range 5) v.primeFactors
    have h₃ := card_union_le (G ∪ range 5 ∪ v.primeFactors) (bad 2)
    have h₄ := card_union_le (G ∪ range 5 ∪ v.primeFactors ∪ bad 2) (bad 3)
    have hf : v.primeFactors.card ≤ width n :=
      le_sup (f := fun v : ℕ => v.primeFactors.card) (hA hv)
    have hb₂ := hbad (d := 2) (Or.inl rfl)
    have hb₃ := hbad (d := 3) (Or.inr rfl)
    change 2 * ell + 5 + width n + 2 * B.card ≤ P.card at hπ
    rw [card_range] at h₁
    omega
  obtain ⟨S, hS, hs⟩ := exists_subset_card_eq (show ell ≤ G.card by omega)
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (show ell ≤ (G \ S).card by
    rw [card_sdiff_of_subset hS, hs]; omega)
  have htg : T ⊆ G := hT.trans sdiff_subset
  have prop {p} (hp : p ∈ G) : p.Prime ∧ 5 ≤ p ∧ ¬p ∣ v ∧ 2 * p ∈ A ∧ 3 * p ∈ A :=
    ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have hcross {p q} (hp : p ∈ S) (hq : q ∈ T) : (2 * p).Coprime (3 * q) := by
    obtain ⟨hpp, hp₅, _⟩ := prop (hS hp)
    obtain ⟨hqp, hq₅, _⟩ := prop (htg hq)
    have hne : p ≠ q := fun he => (mem_sdiff.mp (hT hq)).2 (he ▸ hp)
    have h₂q := (Nat.coprime_primes Nat.prime_two hqp).mpr (by omega)
    have hp₃ := (Nat.coprime_primes hpp Nat.prime_three).mpr (by omega)
    exact ((show Nat.Coprime 2 3 by decide).mul_right h₂q).mul_left
      (hp₃.mul_right ((Nat.coprime_primes hpp hqp).mpr hne))
  refine ⟨v, S.image (2*·), T.image (3*·), hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm; obtain ⟨p, hp, rfl⟩ := mem_image.mp hm; exact (prop (hS hp)).2.2.2.1
  · intro m hm; obtain ⟨p, hp, rfl⟩ := mem_image.mp hm; exact (prop (htg hp)).2.2.2.2
  · rw [card_image_of_injective _ (by intro x y h; change 2 * x = 2 * y at h; omega), hs]
  · rw [card_image_of_injective _ (by intro x y h; change 3 * x = 3 * y at h; omega), ht]
  · intro h; obtain ⟨p, _, rfl⟩ := mem_image.mp h; exact h₆ (Or.inl (dvd_mul_right _ _))
  · intro h; obtain ⟨p, _, rfl⟩ := mem_image.mp h; exact h₆ (Or.inr (dvd_mul_right _ _))
  · apply disjoint_left.mpr
    intro m hm hn
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    obtain ⟨q, hq, he⟩ := mem_image.mp hn
    have h := hcross hp hq
    rw [he] at h
    have := Nat.eq_one_of_dvd_coprimes h dvd_rfl dvd_rfl
    omega
  · intro m hm; obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    obtain ⟨hpp, _, hnd, _⟩ := prop (hS hp)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => h₆ (Or.inl h))).symm.mul_right
      (hpp.coprime_iff_not_dvd.mpr hnd).symm
  · intro m hm; obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    obtain ⟨hpp, _, hnd, _⟩ := prop (htg hp)
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => h₆ (Or.inr h))).symm.mul_right
      (hpp.coprime_iff_not_dvd.mpr hnd).symm
  · intro m hm u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm; obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
    exact hcross hp hq

/--
Resolved true: this follows from Sárközy's Theorem 1, which is stronger: for all large `n` it gives
parts of size `⌊c log n / log log n⌋`, for an absolute `c > 0`, where this statement fixes `ℓ`.
That growing size is not proved here. Source: Gábor N. Sárközy, Complete tripartite subgraphs in
the coprime graph of integers, Discrete Mathematics 202 (1999), 227–238,
https://doi.org/10.1016/S0012-365X(98)00359-8; T. F. Bloom, Erdős Problem #883,
erdosproblems.com, https://www.erdosproblems.com/883. Moved from
`OpenConjectures/NumberTheory/ErdosProblem883Question2`.
-/
public theorem Statement_holds : Statement := by
  intro ell hell
  let L := 500 * (ell + 1)
  let C := 110 * L ^ 2 + 3
  let D : ℕ := (3 ^ 12) ^ (3 ^ 12)
  refine ⟨C ^ 2 * D + 9, ?_⟩
  intro n hn A hA hcard
  let F := 3 ^ (3 * width n)
  have hn₉ : 9 ≤ n := by omega
  have hpow : F ^ 4 ≤ D * n := width_bound (by omega)
  have hf (k : ℕ) : k + 1 ≤ 3 ^ (3 * k) := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.mul_succ, pow_add]; omega
  have hw : width n + 1 ≤ F := hf _
  have hF : 1 ≤ F := by omega
  have hπ : L * F ≤ (n / 3).primesLE.card := by
    by_contra! hl
    have hn₁ := count_sq n hn₉
    have hs := Nat.pow_le_pow_left hl.le 2
    have hf₂ : 1 ≤ F ^ 2 := by nlinarith only [Nat.mul_le_mul hF hF]
    have hbound : n ≤ C * F ^ 2 := by
      dsimp only [C]
      nlinarith only [hn₁, hs, hf₂]
    have hsq : n * n ≤ (C ^ 2 * D) * n := calc
      n * n ≤ (C * F ^ 2) * (C * F ^ 2) := Nat.mul_le_mul hbound hbound
      _ = C ^ 2 * F ^ 4 := by ring
      _ ≤ C ^ 2 * (D * n) := Nat.mul_le_mul_left _ hpow
      _ = _ := (Nat.mul_assoc _ _ _).symm
    have hlt : C ^ 2 * D < n := by omega
    exact (Nat.not_lt_of_ge hsq) (Nat.mul_lt_mul_of_pos_right hlt (by omega))
  by_cases hmany : ell * F ≤ (blocks A (n/18 + 1)).card
  · exact many_blocks hA hell hmany
  apply few_missing hA hcard
  have hmiss := missing_le hA hcard
  have hel := Nat.mul_le_mul_left ell hF
  dsimp only [L] at hπ
  nlinarith only [hπ, hw, hF, hmiss, Nat.lt_of_not_ge hmany, hel]

end MathlibExt.NumberTheory.ErdosProblem883Question2Wanted
