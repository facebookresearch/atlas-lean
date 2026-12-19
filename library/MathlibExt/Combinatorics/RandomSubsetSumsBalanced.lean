/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equidistribution of subset sums of random subsets of abelian groups (Erdős Problem 1179)

Erdős Problem 1179: for `0 < ε < 1` let `g_ε(N)` be the least `k` such that for an abelian group `G`
of size `N` and a uniformly random `k`-subset `A`, with probability `→ 1` as `N → ∞` every `g ∈ G`
has `|F_A(g) - 2^k/N| ≤ ε 2^k/N`, where `F_A(g)` counts subsets of `A` with sum `g`. Is `g_ε(N) = (1
+ o_ε(1)) log₂ N`?

## Proof

Write $F$ for the vector of subset-sum counts. Inserting a fresh $y$ replaces it by
$F_y(g)=F(g)+F(g-y)$. With $L_t(F)=\log(\mathbb E_g e^{tF(g)})$, translation invariance gives
$\mathbb E_y e^{L_t(F_y)}=e^{2 L_t(F)}$. Concavity of the logarithm therefore bounds the mean
of $L_t(F_y)$ by $2L_t(F)$. We use both signs of $t$: the nonnegative sum $L_t(F)+L_{-t}(F)$
controls every deviation from the mean, so fresh inserts can be counted directly on fixed-size
subsets. Taking $k=m+3\lceil\log_2(m+1)\rceil$ with $m=\lceil\log_2 N\rceil$ makes the
failure probability at most $5/(\varepsilon(m+1))$ for all sufficiently large $N$.

-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomSubsetSumsBalancedErdosProblem1179Wanted

/-! Source: T. F. Bloom, Erdős Problems, Problem #1179, https://www.erdosproblems.com/1179.

Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0,
record `EP-1179`), CC BY 4.0.

The target states `g_ε(N) = (1 + o(1)) log₂ N` as two bounds. Upper: sizes `k(N) = (1 + o(1)) log₂
N` for which the success probability tends to `1` along every sequence of finite abelian groups with
`|G| → ∞` (equivalently, uniformly over the groups of order `N`). Lower: every `ε`-balanced subset
`A` of a group of order `N` has `2^{|A|} ≥ N`, so no size below `log₂ N` succeeds (the source calls
this bound trivial: balance with `ε < 1` makes every `g` a subset sum). Compared with the
formal-conjectures statement `ErdosProblems/1179.lean` (the conjunction of `erdos_1179` and
`erdos_1179.variants.lower_bound`; no code imported).
-/

open Filter Finset

open scoped Classical in
/-- **Number of subsets with a given sum.** For a finite subset $A$ of an abelian group $G$ and an
element $g \in G$, $F_A(g)$ is the number of subsets $S \subseteq A$, the empty set included, whose
elements sum to $g$, that is, with $\sum_{x \in S} x = g$. -/
noncomputable def subsetSumCount {G : Type*} [AddCommGroup G] (A : Finset G) (g : G) : ℕ :=
  (A.powerset.filter fun S => ∑ x ∈ S, x = g).card

/-- **$\varepsilon$-balanced subsets of a finite abelian group.** Let $G$ be a finite abelian group
with $N = |G|$ elements and let $\varepsilon$ be a real number. A subset $A \subseteq G$ is
$\varepsilon$-balanced when, for every $g \in G$, the number $F_A(g)$ of subsets of $A$ whose
elements sum to $g$ satisfies
$\left| F_A(g) - 2^{|A|}/N \right| \le \varepsilon \cdot 2^{|A|}/N$. -/
def IsBalanced {G : Type*} [AddCommGroup G] [Fintype G] (ε : ℝ) (A : Finset G) : Prop :=
  ∀ g : G, |(subsetSumCount A g : ℝ) - 2 ^ A.card / Fintype.card G| ≤
    ε * (2 ^ A.card / Fintype.card G)

open scoped Classical in
/-- **Probability that a random subset is balanced.** For a finite abelian group $G$, a real
number $\varepsilon$ and a natural number $k$, this is the number of $\varepsilon$-balanced
$k$-element subsets of $G$ divided by the number of all $k$-element subsets of $G$, that is, the
probability that a uniformly random $k$-element subset of $G$ is $\varepsilon$-balanced. When
$k > |G|$ there are no $k$-element subsets and the value is $0$. -/
noncomputable def balancedProbability (G : Type*) [AddCommGroup G] [Fintype G] (ε : ℝ) (k : ℕ) :
    ℝ :=
  (((univ : Finset G).powersetCard k).filter (IsBalanced ε)).card /
    ((univ : Finset G).powersetCard k).card

/-- **Erdős Problem 1179 (balanced subset sums of random subsets).** The statement of Erdős
Problem 1179 is the proposition that, for every real $\varepsilon$ with $0 < \varepsilon < 1$, the
following two bounds hold. Upper bound: there is a function $k : \mathbb{N} \to \mathbb{N}$ with
$k(N) / \log_2 N \to 1$ as $N \to \infty$ such that, for every sequence $(G_i)_{i \in \mathbb{N}}$
of finite abelian groups with $|G_i| \to \infty$, the probability that a uniformly random
$k(|G_i|)$-element subset of $G_i$ is $\varepsilon$-balanced tends to $1$ as $i \to \infty$. Lower
bound: for every finite abelian group $G$, every $\varepsilon$-balanced subset $A \subseteq G$
satisfies $|G| \le 2^{|A|}$. -/
def balancedSubsetSumsThresholdLogTwo : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    (∃ k : ℕ → ℕ, Tendsto (fun N : ℕ => (k N : ℝ) / Real.logb 2 N) atTop (nhds 1) ∧
      ∀ (G : ℕ → Type) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)],
        Tendsto (fun i => Fintype.card (G i)) atTop atTop →
          Tendsto (fun i => balancedProbability (G i) ε (k (Fintype.card (G i)))) atTop (nhds 1)) ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G), IsBalanced ε A →
      Fintype.card G ≤ 2 ^ A.card

section

variable {G : Type*} [AddCommGroup G] [Fintype G]

open scoped BigOperators

private theorem size_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos

private theorem expect_pos_of_forall {f : G → ℝ} (hf : ∀ x, 0 < f x) : 0 < 𝔼 x, f x := by
  rw [Fintype.expect_eq_sum_div_card]
  exact div_pos (sum_pos (fun x _ => hf x) univ_nonempty) size_pos

private theorem expect_log_le {f : G → ℝ} (hf : ∀ x, 0 < f x) :
    (𝔼 x, Real.log (f x)) ≤ Real.log (𝔼 x, f x) := by
  have ha := expect_pos_of_forall hf
  have h (x : G) : Real.log (f x) ≤ (𝔼 y, f y)⁻¹ * f x + (Real.log (𝔼 y, f y) - 1) := by
    have e := Real.log_le_sub_one_of_pos (div_pos (hf x) ha)
    rw [Real.log_div (hf x).ne' ha.ne', div_eq_inv_mul] at e
    linarith
  have e := expect_le_expect (s := univ) fun x _ => h x
  rw [expect_add_distrib, ← mul_expect, Fintype.expect_const, inv_mul_cancel₀ ha.ne'] at e
  linarith

private noncomputable def logMoment (t : ℝ) (f : G → ℝ) : ℝ :=
  Real.log (𝔼 x, Real.exp (t * f x))

private noncomputable def spread (t : ℝ) (f : G → ℝ) : ℝ := logMoment t f + logMoment (-t) f

private theorem mean_le_moment (t : ℝ) (f : G → ℝ) : t * (𝔼 x, f x) ≤ logMoment t f := by
  have h := expect_log_le (fun x : G => Real.exp_pos (t * f x))
  simpa only [logMoment, Real.log_exp, ← mul_expect] using h

private theorem spread_nonneg (t : ℝ) (f : G → ℝ) : 0 ≤ spread t f := by
  unfold spread
  linarith [mean_le_moment t f, mean_le_moment (-t) f]

private theorem logMoment_double (t : ℝ) (f : G → ℝ) :
    (𝔼 y, logMoment t (fun g => f g + f (g - y))) ≤ 2 * logMoment t f := by
  let w := fun g => Real.exp (t * f g)
  have hw : 0 < 𝔼 g, w g := expect_pos_of_forall fun _ => Real.exp_pos _
  have shift (g : G) : (𝔼 y, w (g - y)) = 𝔼 y, w y :=
    Fintype.expect_equiv (Equiv.subLeft g) _ _ (fun _ => rfl)
  have square : (𝔼 y, 𝔼 g, w g * w (g - y)) = (𝔼 g, w g) * 𝔼 g, w g := by
    rw [expect_comm]
    simp_rw [← mul_expect, shift]
    rw [← expect_mul]
  have h (y : G) : logMoment t (fun g => f g + f (g - y)) =
      Real.log (𝔼 g, w g * w (g - y)) := by simp [logMoment, w, mul_add, Real.exp_add]
  simp_rw [h]
  have hp (y : G) : 0 < 𝔼 g, w g * w (g - y) :=
    expect_pos_of_forall fun _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  apply (expect_log_le hp).trans
  rw [square, Real.log_mul hw.ne' hw.ne']
  change Real.log (𝔼 g, w g) + Real.log (𝔼 g, w g) ≤ 2 * Real.log (𝔼 g, w g)
  linarith

private theorem spread_double (t : ℝ) (f : G → ℝ) :
    (𝔼 y, spread t (fun g => f g + f (g - y))) ≤ 2 * spread t f := by
  simp only [spread, expect_add_distrib]
  linarith [logMoment_double t f, logMoment_double (-t) f]

private noncomputable def counts (A : Finset G) (g : G) : ℝ := subsetSumCount A g

open scoped Classical in
omit [Fintype G] in
private theorem counts_eq (A : Finset G) (g : G) :
    counts A g = ∑ S ∈ A.powerset, if (∑ x ∈ S, x) = g then (1 : ℝ) else 0 := by
  classical
  simp [counts, subsetSumCount]

open scoped Classical in
omit [Fintype G] in
private theorem counts_insert {A : Finset G} {y : G} (hy : y ∉ A) (g : G) :
    counts (insert y A) g = counts A g + counts A (g - y) := by
  classical
  simp only [counts_eq, sum_powerset_insert hy]
  congr 1
  apply sum_congr rfl
  intro S hS
  simp [sum_insert (notMem_of_mem_powerset_of_notMem hS hy), eq_sub_iff_add_eq, add_comm y]

private theorem expect_counts (A : Finset G) :
    (𝔼 g, counts A g) = 2 ^ A.card / Fintype.card G := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [counts_eq]
  rw [sum_comm]
  simp

private theorem point_le_log (t : ℝ) (f : G → ℝ) (g : G) :
    t * f g ≤ logMoment t f + Real.log (Fintype.card G) := by
  have hp := size_pos (G := G)
  have hw := expect_pos_of_forall (fun x : G => Real.exp_pos (t * f x))
  rw [logMoment, ← Real.log_mul hw.ne' hp.ne', Fintype.expect_eq_sum_div_card,
    div_mul_cancel₀ _ hp.ne']
  rw [← Real.log_exp (t * f g)]
  apply Real.log_le_log (Real.exp_pos _)
  exact single_le_sum (fun i _ => (Real.exp_pos (t * f i)).le) (mem_univ g)

private theorem point_spread (t : ℝ) (f : G → ℝ) (g : G) :
    t * |f g - (𝔼 x, f x)| ≤ spread t f + Real.log (Fintype.card G) := by
  unfold spread
  rcases le_total (𝔼 x, f x) (f g) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [point_le_log t f g, mean_le_moment (-t) f]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [point_le_log (-t) f g, mean_le_moment t f]

private theorem initial_moment (t : ℝ) :
    logMoment t (counts (∅ : Finset G)) ≤ (Real.exp t - 1) / Fintype.card G := by
  classical
  have eq (g : G) : Real.exp (t * counts ∅ g) =
      (if g = 0 then Real.exp t - 1 else 0) + 1 := by
    simp only [counts_eq, powerset_empty, sum_singleton, sum_empty]
    by_cases hg : g = 0 <;> simp [hg, eq_comm]
  have hp := expect_pos_of_forall (fun g : G => Real.exp_pos (t * counts ∅ g))
  apply (Real.log_le_sub_one_of_pos hp).trans
  simp_rw [eq]
  rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card]
  simp

private theorem initial_spread (t : ℝ) :
    spread t (counts (∅ : Finset G)) ≤ (Real.exp t + Real.exp (-t) - 2) / Fintype.card G := by
  unfold spread
  have h := add_le_add (initial_moment (G := G) t) (initial_moment (G := G) (-t))
  convert h using 1
  ring

private noncomputable def layer (G : Type*) [Fintype G] (j : ℕ) := (univ : Finset G).powersetCard j

omit [AddCommGroup G] in
private theorem mem_layer {j : ℕ} {A : Finset G} : A ∈ layer G j ↔ A.card = j := by
  simp [layer]

open scoped Classical in
omit [AddCommGroup G] in
private theorem layer_succ (j : ℕ) (v : Finset G → ℝ) :
    ((j : ℝ) + 1) * (∑ B ∈ layer G (j + 1), v B) =
      ∑ A ∈ layer G j, ∑ x ∈ univ.filter (· ∉ A), v (insert x A) := by
  classical
  calc
    _ = ∑ B ∈ layer G (j + 1), ∑ _x ∈ B, v B := by
      rw [mul_sum]
      exact sum_congr rfl fun B hB => by simp [nsmul_eq_mul, mem_layer.mp hB]
    _ = _ := by
      rw [sum_sigma', sum_sigma']
      refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩)
        (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hB, hx⟩ := mem_sigma.mp hp
        simp [mem_sigma, mem_layer, card_erase_of_mem hx, mem_layer.mp hB]
      · intro p hp
        obtain ⟨hA, hx⟩ := mem_sigma.mp hp
        have hn := (mem_filter.mp hx).2
        simp [mem_sigma, mem_layer, card_insert_of_notMem hn, mem_layer.mp hA]
      · intro p hp
        simp only [insert_erase (mem_sigma.mp hp).2]
      · intro p hp
        simp [erase_insert (mem_filter.mp (mem_sigma.mp hp).2).2]
      · intro p hp
        simp only [insert_erase (mem_sigma.mp hp).2]

private theorem layer_spread (t : ℝ) (j : ℕ) :
    (j.factorial : ℝ) * (∑ A ∈ layer G j, spread t (counts A)) ≤
      (2 * (Fintype.card G : ℝ)) ^ j * spread t (counts (∅ : Finset G)) := by
  classical
  induction j with
  | zero => simp [layer]
  | succ j ih =>
    have step (A : Finset G) : (∑ y ∈ univ.filter (· ∉ A), spread t (counts (insert y A))) ≤
        (2 * Fintype.card G) * spread t (counts A) := by
      let v := fun y : G => spread t (fun g => counts A g + counts A (g - y))
      have e : (∑ y ∈ univ.filter (· ∉ A), spread t (counts (insert y A))) =
          ∑ y ∈ univ.filter (· ∉ A), v y := by
        apply sum_congr rfl
        intro y hy
        have h : counts (insert y A) = _ := funext (counts_insert (mem_filter.mp hy).2)
        rw [h]
      have b := spread_double t (counts A)
      rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ size_pos] at b
      calc
        _ = _ := e
        _ ≤ ∑ y, v y :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ => spread_nonneg _ _)
        _ ≤ _ := by dsimp [v]; linarith only [b]
    have e := sum_le_sum fun A (_ : A ∈ layer G j) => step A
    rw [← layer_succ j (fun A : Finset G => spread t (counts A)), ← mul_sum] at e
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    calc
      _ = (j.factorial : ℝ) * (((j : ℝ) + 1) * ∑ A ∈ layer G (j + 1), spread t (counts A)) := by
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e (by positivity)
      _ = (2 * Fintype.card G) * ((j.factorial : ℝ) * ∑ A ∈ layer G j, spread t (counts A)) := by
        ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 2 * (Fintype.card G : ℝ)) using 1
        ring

private theorem descending_lower (n k : ℕ) (hk : 2 * k ^ 2 ≤ n) (hn : 0 < n) :
    (n : ℝ) ^ k ≤ 2 * ((k.factorial : ℝ) * (n.choose k : ℝ)) := by
  have hkn : k ≤ n := by nlinarith [Nat.le_mul_self k]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have aux (j : ℕ) (hj : j ≤ k) : (1 - (j : ℝ) * k / n) * (n : ℝ) ^ j ≤ n.descFactorial j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ k := by omega
      have h1 := ih hj'
      have hjn : j ≤ n := hj'.trans hkn
      have hjr : (j : ℝ) ≤ k := by exact_mod_cast hj'
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hjn, Nat.cast_succ, pow_succ]
      apply le_trans _ (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (by exact_mod_cast hjn)))
      have e : (1 - ((j : ℝ) + 1) * k / n) * n ≤ (n - j) * (1 - (j : ℝ) * k / n) := by
        field_simp [hn'.ne']
        nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - j by linarith) hn'.le,
          mul_nonneg (sq_nonneg (j : ℝ)) (Nat.cast_nonneg k)]
      convert mul_le_mul_of_nonneg_right e (pow_nonneg hn'.le j) using 1 <;> ring
  have h := aux k le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at h
  have half : (1 / 2 : ℝ) ≤ 1 - (k : ℝ) * k / n := by
    have hk' : 2 * (k : ℝ) ^ 2 ≤ n := by exact_mod_cast hk
    have := (div_le_iff₀ hn').2 (show (k : ℝ) * k ≤ (1 / 2) * n by nlinarith)
    linarith
  linarith [mul_le_mul_of_nonneg_right half (pow_nonneg hn'.le k)]

private theorem finite_bound {k : ℕ} (hk : 2 * k ^ 2 ≤ Fintype.card G) {ε t : ℝ}
    (ht : 0 < t) :
    (1 - balancedProbability G ε k) * (ε * t) ≤
      2 * (Real.exp t + Real.exp (-t) - 2) +
        Real.log (Fintype.card G) / (2 ^ k / Fintype.card G) := by
  classical
  let n : ℝ := Fintype.card G
  let μ : ℝ := 2 ^ k / n
  let s := layer G k
  let v := fun A : Finset G => spread t (counts A)
  let c := Real.exp t + Real.exp (-t) - 2
  have hn : 0 < n := size_pos
  have hμ : 0 < μ := div_pos (by positivity) hn
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hc : 0 ≤ c := by dsimp [c]; linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
  have hcard : (n ^ k) ≤ 2 * ((k.factorial : ℝ) * s.card) := by
    simpa [n, s, layer] using descending_lower _ _ hk (Fintype.card_pos (α := G))
  have hs : 0 < (s.card : ℝ) := by
    by_contra! hh
    have hz : (s.card : ℝ) = 0 := le_antisymm hh (Nat.cast_nonneg _)
    rw [hz, mul_zero, mul_zero] at hcard
    exact (pow_pos hn k).not_ge hcard
  have hv : (k.factorial : ℝ) * (∑ A ∈ s, v A) ≤ (2 * n) ^ k * (c / n) :=
    (layer_spread (G := G) t k).trans (mul_le_mul_of_nonneg_left (initial_spread t) (by positivity))
  have hav : (∑ A ∈ s, v A) ≤ (s.card : ℝ) * (2 * μ * c) := by
    apply (mul_le_mul_iff_right₀ hf).mp
    calc
      _ ≤ (2 * n) ^ k * (c / n) := hv
      _ = n ^ k * (μ * c) := by dsimp [μ]; rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (mul_nonneg hμ.le hc)
      _ = _ := by ring
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by
    change (1 : ℝ) ≤ Fintype.card G
    exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos))
  have step (A : Finset G) (hA : A ∈ s) :
      (if IsBalanced ε A then 0 else ε * t * μ) ≤ v A + Real.log n := by
    split_ifs with h
    · exact add_nonneg (spread_nonneg _ _) hlog
    · obtain ⟨g, hg⟩ := not_forall.mp h
      have e := point_spread t (counts A) g
      have he : (𝔼 g, counts A g) = μ := by rw [expect_counts, mem_layer.mp hA]
      rw [he] at e
      have bad : ε * μ < |counts A g - μ| := by
        simpa [μ, n, counts, mem_layer.mp hA, not_le] using hg
      calc
        ε * t * μ = t * (ε * μ) := by ring
        _ ≤ t * |counts A g - μ| := (mul_lt_mul_of_pos_left bad ht).le
        _ ≤ _ := e
  have total := sum_le_sum step
  have heq (A : Finset G) : (if IsBalanced ε A then 0 else ε * t * μ) =
      ε * t * μ - (if IsBalanced ε A then 1 else 0) * (ε * t * μ) := by split_ifs <;> ring
  simp_rw [heq] at total
  rw [sum_sub_distrib, sum_add_distrib] at total
  rw [← sum_mul s (fun A => if IsBalanced ε A then (1 : ℝ) else 0) (ε * t * μ)] at total
  have ctr : (∑ A ∈ s, if IsBalanced ε A then (1 : ℝ) else 0) =
      ((s.filter (IsBalanced ε)).card : ℝ) := by simp
  simp only [sum_const, nsmul_eq_mul, ctr] at total
  change (1 - ((s.filter (IsBalanced ε)).card : ℝ) / s.card) * (ε * t) ≤ 2 * c + Real.log n / μ
  have h := total.trans (add_le_add_left hav _)
  apply (mul_le_mul_iff_left₀ (mul_pos hs hμ)).mp
  calc
    _ = (s.card : ℝ) * (ε * t * μ) - ((s.filter (IsBalanced ε)).card : ℝ) * (ε * t * μ) := by
      field_simp [hs.ne']
    _ ≤ (s.card : ℝ) * (2 * μ * c) + s.card * Real.log n := h
    _ = _ := by field_simp [hμ.ne']

private def bits (n : ℕ) : ℕ := Nat.clog 2 n

private def sampleSize (n : ℕ) : ℕ := bits n + 3 * bits (bits n + 1)

private theorem le_bits (n : ℕ) : Real.logb 2 n ≤ bits n := by
  simpa [bits, ← Real.natCeil_logb_natCast] using (Nat.le_ceil (Real.logb 2 n))

private theorem bits_lt {n : ℕ} (hn : 1 ≤ n) : (bits n : ℝ) < Real.logb 2 n + 1 := by
  have hl : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  simpa [bits, ← Real.natCeil_logb_natCast] using Nat.ceil_lt_add_one hl

private theorem le_pow_bits (n : ℕ) : n ≤ 2 ^ bits n :=
  (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp le_rfl

private theorem log_top : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop

private theorem bits_top : Tendsto bits atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(tendsto_atTop.mp log_top) (b : ℝ)] with n hn
  exact_mod_cast hn.trans (le_bits n)

private theorem bits_ratio :
    Tendsto (fun n : ℕ => (bits n : ℝ) / Real.logb 2 n) atTop (nhds 1) := by
  have hi := tendsto_inv_atTop_zero.comp log_top
  have hu : Tendsto (fun n : ℕ => 1 + (Real.logb 2 n)⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [log_top.eventually_gt_atTop 0] with n hn
    exact (le_div_iff₀ hn).2 (by simpa using le_bits n)
  · filter_upwards [log_top.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hn h1
    apply (div_le_iff₀ hn).2
    simpa [add_mul, hn.ne'] using (bits_lt h1).le

private theorem log_power_ratio (j : ℕ) :
    Tendsto (fun n : ℕ => (Real.logb 2 n) ^ j / n) atTop (nhds 0) := by
  simpa [Function.comp_def] using
    (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 j one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem bits_sublinear : Tendsto (fun n : ℕ => (bits n : ℝ) / n) atTop (nhds 0) := by
  have ht := bits_ratio.mul (log_power_ratio 1)
  simp only [mul_zero, pow_one] at ht
  refine ht.congr' ?_
  filter_upwards [log_top.eventually_gt_atTop 0] with n hn
  field_simp [hn.ne']

private theorem size_ratio :
    Tendsto (fun n : ℕ => (sampleSize n : ℝ) / Real.logb 2 n) atTop (nhds 1) := by
  have hi : Tendsto (fun n : ℕ => (Real.logb 2 n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp log_top
  have hm : Tendsto (fun n : ℕ => ((bits n : ℝ) + 1) / Real.logb 2 n) atTop (nhds 1) := by
    simpa [add_div, one_div] using bits_ratio.add hi
  have htop : Tendsto (fun n : ℕ => bits n + 1) atTop atTop := by
    apply tendsto_atTop_mono (fun n => Nat.le_succ (bits n)) bits_top
  have hr := (bits_sublinear.comp htop).mul hm
  have h := bits_ratio.add (hr.const_mul 3)
  simp only [zero_mul, mul_zero, add_zero] at h
  apply h.congr
  intro n
  change (bits n : ℝ) / _ + 3 * (((bits (bits n + 1) : ℝ) / (bits n + 1 : ℕ)) * _) = _
  rw [sampleSize]
  push_cast
  have hn : (bits n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn]

private theorem size_small : ∀ᶠ n : ℕ in atTop, 2 * sampleSize n ^ 2 ≤ n := by
  have h := (size_ratio.pow 2).mul (log_power_ratio 2)
  have h' : Tendsto (fun n : ℕ => (sampleSize n : ℝ) ^ 2 / n) atTop (nhds 0) := by
    simp only [one_pow, mul_zero] at h
    apply h.congr'
    filter_upwards [log_top.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have hhalf := h'.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hhalf, eventually_gt_atTop 0] with n hn hn'
  have e := (div_lt_iff₀ (by exact_mod_cast hn' : 0 < (n : ℝ))).mp hn
  exact_mod_cast (show 2 * (sampleSize n : ℝ) ^ 2 ≤ n by linarith)

private theorem size_mean {n : ℕ} (hn : 0 < n) :
    ((bits n : ℝ) + 1) ^ 3 ≤ 2 ^ sampleSize n / (n : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hn)).mpr
  have h1 := le_pow_bits n
  have h2 := Nat.pow_le_pow_left (le_pow_bits (bits n + 1)) 3
  have e := Nat.mul_le_mul h2 h1
  have h : (bits n + 1) ^ 3 * n ≤ 2 ^ sampleSize n := by
    simpa only [sampleSize, pow_add, Nat.mul_comm 3, pow_mul, Nat.mul_comm _ (2 ^ bits n)] using e
  exact_mod_cast h

private theorem prob_le_one (G : Type*) [AddCommGroup G] [Fintype G] (ε : ℝ) (k : ℕ) :
    balancedProbability G ε k ≤ 1 := by
  classical
  unfold balancedProbability
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast card_le_card (filter_subset _ _)

private theorem probability_error (G : Type*) [AddCommGroup G] [Fintype G] {ε : ℝ} (hε : 0 < ε)
    (hk : 2 * (sampleSize (Fintype.card G)) ^ 2 ≤ Fintype.card G) :
    1 - balancedProbability G ε (sampleSize (Fintype.card G)) ≤
      (5 / ε) / ((bits (Fintype.card G) : ℝ) + 1) := by
  let n := Fintype.card G
  let u : ℝ := (bits n : ℝ) + 1
  let μ : ℝ := 2 ^ sampleSize n / (n : ℝ)
  have hu : 1 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) (bits n)]
  have hp : 0 < u := by linarith
  have hμ : u ^ 3 ≤ μ := size_mean Fintype.card_pos
  have hμp : 0 < μ := (pow_pos hp 3).trans_le hμ
  have ht : 0 < u⁻¹ := inv_pos.mpr hp
  have ht1 : |u⁻¹| ≤ 1 := by rw [abs_of_pos ht]; exact inv_le_one_of_one_le₀ hu
  have ht2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht1)).2
  have htneg : |-u⁻¹| ≤ 1 := by simpa only [abs_neg] using ht1
  have ht3 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le htneg)).2
  have hc : Real.exp u⁻¹ + Real.exp (-u⁻¹) - 2 ≤ 2 * (u⁻¹) ^ 2 := by linarith only [ht2, ht3]
  have hlog : Real.log n ≤ u := by
    have e : (n : ℝ) ≤ (2 : ℝ) ^ (bits n) := by exact_mod_cast le_pow_bits n
    have b := Real.log_le_log (by exact_mod_cast (Fintype.card_pos (α := G)) : 0 < (n : ℝ)) e
    rw [Real.log_pow] at b
    dsimp [u]
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    nlinarith [Nat.cast_nonneg (α := ℝ) (bits n)]
  have hr : Real.log n / μ ≤ (u⁻¹) ^ 2 := by
    apply (div_le_iff₀ hμp).2
    calc
      _ ≤ u := hlog
      _ = (u⁻¹) ^ 2 * u ^ 3 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hμ (sq_nonneg _)
  have h := finite_bound (G := G) (ε := ε) hk ht
  change (1 - balancedProbability G ε (sampleSize n)) * (ε * u⁻¹) ≤
    2 * (Real.exp u⁻¹ + Real.exp (-u⁻¹) - 2) + Real.log n / μ at h
  have e : (1 - balancedProbability G ε (sampleSize n)) * (ε * u⁻¹) ≤ 5 * (u⁻¹) ^ 2 := by linarith
  apply (mul_le_mul_iff_left₀ (mul_pos hε ht)).mp
  change _ ≤ (5 / ε / u) * (ε * u⁻¹)
  convert e using 1
  field_simp

private theorem cardinal_lower {ε : ℝ} (hε : ε < 1) {A : Finset G} (hA : IsBalanced ε A) :
    Fintype.card G ≤ 2 ^ A.card := by
  classical
  have hs (g : G) : g ∈ A.powerset.image (fun S => ∑ x ∈ S, x) := by
    have hp : (0 : ℝ) < 2 ^ A.card / Fintype.card G := by positivity
    have h := (abs_le.mp (hA g)).1
    have hc : 0 < subsetSumCount A g := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero] at h
      nlinarith [mul_pos (sub_pos.mpr hε) hp]
    obtain ⟨S, hS⟩ := card_pos.mp hc
    exact mem_image.mpr ⟨S, (mem_filter.mp hS).1, (mem_filter.mp hS).2⟩
  have h := card_le_card (show (univ : Finset G) ⊆ _ from fun g _ => hs g)
  exact (by simpa using h.trans (card_image_le) : Fintype.card G ≤ 2 ^ A.card)

end

/--
**Erdős Problem 1179, as a statement to prove.**
The statement that for every real $\varepsilon$ with $0 < \varepsilon < 1$, the following two bounds
hold. Upper bound: there is a function $k : \mathbb{N} \to \mathbb{N}$ with $k(N) / \log_2 N \to 1$
as $N \to \infty$ such that, for every sequence $(G_i)_{i \in \mathbb{N}}$ of finite abelian groups
with $|G_i| \to \infty$, the probability that a uniformly random $k(|G_i|)$-element subset of $G_i$
is $\varepsilon$-balanced tends to $1$ as $i \to \infty$. Lower bound: for every finite abelian
group $G$, every $\varepsilon$-balanced subset $A \subseteq G$ satisfies $|G| \le 2^{|A|}$.

Write $g_\varepsilon(N)$ for the least size for which a uniformly random subset of a group of order
$N$ is $\varepsilon$-balanced with probability tending to $1$. erdosproblems.com/1179 states: "It is
trivial that $g_\epsilon(N)\geq \log_2N$ for all $0<\epsilon<1$." and "Erdős and Hall [ErHa76]
proved that, for all $0<\epsilon<1$,
$g_\epsilon(N)\leq \left(1+O_\epsilon\left(\frac{\log\log\log N}{\log\log N}\right)\right)\log_2N$."
The teorth/erdosproblems record of the problem gives its status as "proved".

Source: T. F. Bloom, Erdős Problems, Problem #1179, https://www.erdosproblems.com/1179 (page last
edited 26 January 2026; status record: teorth/erdosproblems at commit
7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 22211–22215, informal status
"proved", last update 2026-01-26); P. Erdős and R. R. Hall, Probabilistic methods in group theory.
II, Houston J. Math. 2(2) (1976), 173–180.
-/
public theorem balancedSubsetSumsThresholdLogTwo_holds : balancedSubsetSumsThresholdLogTwo := by
  intro ε hε hε'
  refine ⟨⟨sampleSize, size_ratio, ?_⟩, fun _ _ _ _ hA => cardinal_lower hε' hA⟩
  intro H _ _ hH
  let n := fun i => Fintype.card (H i)
  have htop := bits_top.comp hH
  have hz := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp htop
  have hu : Tendsto (fun i => (5/ε) / ((bits (n i) : ℝ) + 1)) atTop (nhds 0) := by
    simpa [n, Function.comp_def, div_eq_mul_inv] using hz.const_mul (5/ε)
  have hd :
      Tendsto (fun i => 1 - balancedProbability (H i) ε (sampleSize (n i))) atTop
        (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => sub_nonneg.mpr (prob_le_one ..)) ?_ hu
    filter_upwards [hH.eventually size_small] with i hi
    exact probability_error (H i) hε hi
  simpa [n] using (tendsto_const_nhds (x := (1:ℝ))).sub hd

end MathlibExt.Combinatorics.RandomSubsetSumsBalancedErdosProblem1179Wanted
