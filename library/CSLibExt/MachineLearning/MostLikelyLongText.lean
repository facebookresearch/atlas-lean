/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.PatternOccurrenceMoments
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StickyKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CSLibExt.MachineLearning.GraphicalModels.BayesianNetwork
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import MathlibExt.Probability.RoulettePathMass

/-!
# A text that goes round a loop is nearly the most likely long text

A language model decoded by looking for the most likely text often repeats itself. Is a text that
repeats itself really that likely? Here the model is the simplest one, in which each token depends
only on the one before it.

A text $x_0, \dots, x_T$ has the probability $p_0(x_0) P(x_0, x_1) \cdots P(x_{T-1}, x_T)$, with
$p_0(i)$ the probability of the first token $i$ and $P(i, j)$ that of the token $j$ after $i$. A
cycle is a sequence of distinct tokens $c_0, \dots, c_{L-1}$ followed by $c_0$ again, and $\rho$ is
the greatest geometric mean $(P(c_0, c_1) \cdots P(c_{L-1}, c_0))^{1/L}$ of the probabilities along
a cycle.

* `max_text_prob_rate`: the greatest probability of a text of $T + 1$ tokens lies between
  $(\min p_0) \rho^T$ and $\rho^{T + 1 - n}$, with $n$ the number of tokens and $T + 1 \ge n$; for
  $p_0 > 0$ its $(T + 1)$-th root tends to $\rho$. The statement holds for weights $P \ge 0$ that
  need not be probabilities, with constants in the upper bound.
* `round_best_cycle`: the text that goes round a best cycle from a well chosen token $c$ is, for
  every length, at least $p_0(c) \rho^{n - 1}$ times as likely as the most likely text, a factor
  that does not depend on the length.
* `constant_texts`: in a model with $K \ge 2$ tokens and a uniform first token, in which each token
  repeats the one before it with a probability $c \in (0, 1)$ and is otherwise drawn uniformly, the
  $K$ constant texts are the only most likely ones, for every length, while a text drawn from the
  model is constant with a probability that tends to $0$.

**Reading.** In such a model in which every token can come first and some cycle has a positive
probability, some text that goes round a loop is as likely as the most likely text of the same
length, up to a factor that does not depend on the length. This holds whatever the next-token
probabilities. It compares probabilities and does not say that a most likely text itself goes round
a loop. A likely text is also not a typical one: in the example the constant texts are the most
likely ones, and a text drawn from the model is almost never constant when it is long. If the first
token cannot reach the best cycle, the most likely texts can be much less likely than $\rho^T$.
Nothing is claimed on models with a longer memory, on texts that stop at an end token, or on beam
search.

## Implementation notes

Tokens form a finite type `S`, with `n = Fintype.card S`; the weights are real functions
`p₀ : S → ℝ` and `P : S → S → ℝ`, with the conditions on each statement that uses them. Texts of
`T + 1` tokens are functions `Fin (T + 1) → S`, and their weight is `markovProb p₀ P`, the weight
of a word for a Markov chain. A cycle is a function `c : ℕ → S` of period `L` with distinct values
below `L` (`IsCycle`), so that the text going round it from the position `r` is
`fun t => c (r + t)`; `cycleProd` is the product along its first `L` steps and `IsBestCycleRate`
says that `ρ` is the best rate. The upper bound removes cycles from a text one after the other; the
start of the loop is a position where the partial products along the best cycle, divided by the
powers of `ρ`, are least. The next-token probabilities of the example are the matrix `stickyKernel`
of the uniform law.

## References

* A. Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious Case of Neural Text
  Degeneration*, ICLR 2020 (not read; unverified)
* Karp, *A characterization of the minimum cycle mean in a digraph*, Discrete Mathematics 23 (1978)
  309–311 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.MostLikelyLongText

open Finset Filter Topology
open MathlibExt.Combinatorics.Words.PatternOccurrenceMoments (markovProb)
open ProbabilityTheory (stickyKernel stickyKernel_apply sum_stickyKernel)

variable {S : Type*} [Fintype S]

/-- **Greatest weight of a text.** For a nonempty finite set of tokens, real first-token weights
$p_0$ and real next-token weights $P$, the weight of a text $x_0, \dots, x_T$ is
$p_0(x_0) P(x_0, x_1) \cdots P(x_{T-1}, x_T)$; when $p_0$ and every row of $P$ are probability
laws, it is the probability that the model writes this text. The greatest weight is taken over the
texts of $T + 1$ tokens.

Source: introduced here. -/
def maxTextProb [Nonempty S] (p₀ : S → ℝ) (P : S → S → ℝ) (T : ℕ) : ℝ :=
  univ.sup' univ_nonempty fun x : Fin (T + 1) → S => markovProb p₀ P x

/-- **Cycle.** A cycle of $L$ steps is a sequence of tokens $c_0, c_1, c_2, \dots$ with $L \ge 1$
and period $L$, so that $c_{k + L} = c_k$ for every $k$, whose tokens $c_0, \dots, c_{L-1}$ are
distinct.

Source: introduced here. -/
def IsCycle (c : ℕ → S) (L : ℕ) : Prop :=
  0 < L ∧ (∀ k, c (k + L) = c k) ∧ ∀ i < L, ∀ j < L, c i = c j → i = j

/-- **Product of the weights along a cycle.** For next-token weights $P$ and a sequence of
tokens $c_0, c_1, \dots$, the product $P(c_0, c_1) P(c_1, c_2) \cdots P(c_{L-1}, c_L)$ of the
weights of its first $L$ steps; for a cycle of $L$ steps, $c_L = c_0$.

Source: introduced here. -/
def cycleProd (P : S → S → ℝ) (c : ℕ → S) (L : ℕ) : ℝ :=
  ∏ k ∈ range L, P (c k) (c (k + 1))

/-- **Best rate of a cycle.** For next-token weights $P$, a number $\rho \ge 0$ is the best rate of
a cycle when the product of the weights along every cycle of $L$ steps is at most $\rho^L$, with
equality for some cycle. For $P \ge 0$, $\rho$ is the greatest geometric mean of the weights
along a cycle; it is $0$ when every cycle has a step of weight $0$.

Source: introduced here. -/
def IsBestCycleRate (P : S → S → ℝ) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ (∀ c L, IsCycle c L → cycleProd P c L ≤ ρ ^ L) ∧
    ∃ c L, IsCycle c L ∧ cycleProd P c L = ρ ^ L

/-! ### Walks and cycles -/

-- A cycle has at most as many steps as there are tokens.
private theorem IsCycle.le_card {c : ℕ → S} {L : ℕ} (h : IsCycle c L) : L ≤ Fintype.card S := by
  classical
  have := Finset.card_le_card_of_injOn (s := range L) (t := (univ : Finset S)) c
    (fun _ _ => mem_univ _) (fun i hi j hj hij => h.2.2 i (mem_range.1 hi) j (mem_range.1 hj) hij)
  simpa using this

-- A product of `m` numbers in `[0, B]` is at most `B ^ m`.
private theorem prod_range_le {f : ℕ → ℝ} {B : ℝ} (h0 : ∀ k, 0 ≤ f k) (hB : ∀ k, f k ≤ B)
    (m : ℕ) : ∏ k ∈ range m, f k ≤ B ^ m := by
  calc ∏ k ∈ range m, f k ≤ ∏ _k ∈ range m, B := prod_le_prod₀ (fun k _ => h0 k) fun k _ => hB k
    _ = B ^ m := by simp

omit [Fintype S] in
-- The best rate is at most every upper bound of the weights.
private theorem IsBestCycleRate.le_of_forall_le {P : S → S → ℝ} {ρ B : ℝ}
    (hρ : IsBestCycleRate P ρ) (hP0 : ∀ i j, 0 ≤ P i j) (hPB : ∀ i j, P i j ≤ B) : ρ ≤ B := by
  obtain ⟨hρ0, -, c, L, hc, hcL⟩ := hρ
  have hB0 : 0 ≤ B := (hP0 (c 0) (c 0)).trans (hPB _ _)
  refine (pow_le_pow_iff_left₀ hρ0 hB0 hc.1.ne').1 ?_
  rw [← hcL]
  exact prod_range_le (fun k => hP0 (c k) (c (k + 1))) (fun k => hPB _ _) L

-- **Removing cycles.** With weights at most `B`, a walk of `m` steps has weight at most
-- `B ^ min m (n - 1) * ρ ^ (m + 1 - n)`.
private theorem walk_le {P : S → S → ℝ} {ρ B : ℝ} (hρ : IsBestCycleRate P ρ)
    (hP0 : ∀ i j, 0 ≤ P i j) (hPB : ∀ i j, P i j ≤ B) (m : ℕ) (x : ℕ → S) :
    ∏ k ∈ range m, P (x k) (x (k + 1)) ≤
      B ^ min m (Fintype.card S - 1) * ρ ^ (m + 1 - Fintype.card S) := by
  have hρB := hρ.le_of_forall_le hP0 hPB
  have hB0 : 0 ≤ B := hρ.1.trans hρB
  induction m using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    by_cases hm : m + 1 ≤ Fintype.card S
    · rw [tsub_eq_zero_of_le hm, pow_zero, mul_one, min_eq_left (by omega)]
      exact prod_range_le (fun k => hP0 (x k) (x (k + 1))) (fun k => hPB _ _) m
    push Not at hm
    -- a repeated token among the first `n + 1`
    have hrep : ∃ j, ∃ i < j, x i = x j := by
      classical
      obtain ⟨a, ha, b, hb, hab, hx⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := range (Fintype.card S + 1)) (t := (univ : Finset S)) (f := x)
        (by simp) (fun _ _ => mem_univ _)
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨b, a, h, hx⟩
      · exact ⟨a, b, h, hx.symm⟩
    classical
    set j := Nat.find hrep with hjdef
    obtain ⟨i, hij, hxij⟩ := Nat.find_spec hrep
    have hjn : j ≤ Fintype.card S := by
      obtain ⟨a, ha, b, hb, hab, hx⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := range (Fintype.card S + 1)) (t := (univ : Finset S)) (f := x)
        (by simp) (fun _ _ => mem_univ _)
      rcases lt_or_gt_of_ne hab with h | h
      · exact (Nat.find_min' hrep ⟨a, h, hx⟩).trans (by simpa using mem_range.1 hb)
      · exact (Nat.find_min' hrep ⟨b, h, hx.symm⟩).trans (by simpa using mem_range.1 ha)
    -- the tokens before `j` are distinct
    have hinj : ∀ a < j, ∀ b < j, x a = x b → a = b := by
      intro a ha b hb hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact Nat.find_min hrep hb ⟨a, h, hab⟩
      · exact Nat.find_min hrep ha ⟨b, h, hab.symm⟩
    set L := j - i with hL
    have hLpos : 0 < L := by omega
    -- the cycle
    have hcyc : IsCycle (fun k => x (i + k % L)) L := by
      refine ⟨hLpos, fun k => by simp, fun a ha b hb hab => ?_⟩
      simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
      have := hinj (i + a) (by omega) (i + b) (by omega) hab
      omega
    have hcprod : cycleProd P (fun k => x (i + k % L)) L =
        ∏ k ∈ range L, P (x (i + k)) (x (i + k + 1)) := by
      refine prod_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      change P (x (i + k % L)) (x (i + (k + 1) % L)) = _
      rw [Nat.mod_eq_of_lt hk']
      congr 1
      rcases Nat.lt_or_ge (k + 1) L with h | h
      · rw [Nat.mod_eq_of_lt h, add_assoc]
      · have hk1 : k + 1 = L := by omega
        rw [hk1, Nat.mod_self, add_zero, hxij]
        congr 1
        omega
    have hcyc_le := hρ.2.1 _ _ hcyc
    rw [hcprod] at hcyc_le
    -- the walk without the cycle
    set y : ℕ → S := fun k => if k < i then x k else x (k + L) with hy
    have hyle := ih (m - L) (by omega) y
    have hsplit : ∏ k ∈ range m, P (x k) (x (k + 1)) =
        (∏ k ∈ range L, P (x (i + k)) (x (i + k + 1))) *
          ∏ k ∈ range (m - L), P (y k) (y (k + 1)) := by
      have hm' : m = i + (L + (m - j)) := by omega
      have hmL : m - L = i + (m - j) := by omega
      rw [hmL, prod_range_add (fun k => P (y k) (y (k + 1)))]
      conv_lhs => rw [hm', prod_range_add, prod_range_add]
      have h1 : ∏ k ∈ range i, P (y k) (y (k + 1)) = ∏ k ∈ range i, P (x k) (x (k + 1)) := by
        refine prod_congr rfl fun k hk => ?_
        have hk' := mem_range.1 hk
        simp only [hy, hk', ↓reduceIte]
        rcases Nat.lt_or_ge (k + 1) i with h | h
        · simp [h]
        · have hki : k + 1 = i := by omega
          simp only [hki, lt_irrefl, ↓reduceIte]
          rw [show i + L = j by omega, ← hxij]
      have h2 : ∏ k ∈ range (m - j), P (y (i + k)) (y (i + k + 1)) =
          ∏ k ∈ range (m - j), P (x (i + (L + k))) (x (i + (L + k) + 1)) := by
        refine prod_congr rfl fun k _ => ?_
        simp only [hy, show ¬ i + k < i by omega, show ¬ i + k + 1 < i by omega, ↓reduceIte]
        congr 2 <;> omega
      rw [h1, h2]
      ring
    -- the exponents of the two bounds add up, and `ρ ≤ B`
    obtain ⟨e, he1, he2⟩ : ∃ e, L + (m - L + 1 - Fintype.card S) = m + 1 - Fintype.card S + e ∧
        min (m - L) (Fintype.card S - 1) + e = min m (Fintype.card S - 1) :=
      ⟨L + (m - L + 1 - Fintype.card S) - (m + 1 - Fintype.card S), by omega, by omega⟩
    rw [hsplit]
    calc (∏ k ∈ range L, P (x (i + k)) (x (i + k + 1))) * ∏ k ∈ range (m - L), P (y k) (y (k + 1))
        ≤ ρ ^ L * (B ^ min (m - L) (Fintype.card S - 1) * ρ ^ (m - L + 1 - Fintype.card S)) :=
          mul_le_mul hcyc_le hyle (prod_nonneg fun k _ => hP0 _ _) (pow_nonneg hρ.1 _)
      _ = B ^ min (m - L) (Fintype.card S - 1) * (ρ ^ (m + 1 - Fintype.card S) * ρ ^ e) := by
          rw [← pow_add ρ (m + 1 - Fintype.card S), ← he1, pow_add]
          ring
      _ ≤ B ^ min (m - L) (Fintype.card S - 1) * (ρ ^ (m + 1 - Fintype.card S) * B ^ e) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.1 hρB e)
            (pow_nonneg hρ.1 _)) (pow_nonneg hB0 _)
      _ = B ^ min m (Fintype.card S - 1) * ρ ^ (m + 1 - Fintype.card S) := by
          rw [← he2, pow_add]
          ring

/-! ### Going round a best cycle -/

omit [Fintype S] in
-- **The start of the loop.** Going round a best cycle from a well chosen position, every walk of
-- `T` steps has weight at least `ρ ^ T`.
private theorem exists_good_start {P : S → S → ℝ} (hP0 : ∀ i j, 0 ≤ P i j) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    {c : ℕ → S} {L : ℕ} (hc : IsCycle c L) (hcL : cycleProd P c L = ρ ^ L) :
    ∃ r, ∀ T, ρ ^ T ≤ ∏ k ∈ range T, P (c (r + k)) (c (r + k + 1)) := by
  rcases hρ0.eq_or_lt with h0 | hpos
  · -- a rate `0`: only the walk of no step matters
    refine ⟨0, fun T => ?_⟩
    rcases T with _ | T
    · simp
    · rw [← h0, zero_pow (Nat.succ_ne_zero T)]
      exact prod_nonneg fun k _ => hP0 _ _
  set f : ℕ → ℝ := fun k => P (c k) (c (k + 1)) with hf
  have hper : ∀ k, f (k + L) = f k := fun k => by
    simp only [hf, hc.2.1, show k + L + 1 = k + 1 + L by ring]
  have hmod : ∀ k, f k = f (k % L) := fun k => by
    conv_lhs => rw [← Nat.mod_add_div k L]
    induction k / L with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
  have hFL : ∏ k ∈ range L, f k = ρ ^ L := hcL
  have hfpos : ∀ k, 0 < f k := fun k => by
    rw [hmod]
    refine lt_of_le_of_ne (hP0 _ _) fun h => ?_
    have : ∏ k ∈ range L, f k = 0 :=
      prod_eq_zero (mem_range.2 (Nat.mod_lt k hc.1)) h.symm
    rw [hFL] at this
    exact (pow_pos hpos L).ne' this
  -- the partial products divided by the powers of the rate repeat with period `L`
  set Q : ℕ → ℝ := fun m => (∏ k ∈ range m, f k) / ρ ^ m with hQ
  have hQper : ∀ m, Q (m + L) = Q m := fun m => by
    simp only [hQ]
    rw [add_comm m L, prod_range_add, hFL, pow_add]
    have : ∏ k ∈ range m, f (L + k) = ∏ k ∈ range m, f k :=
      prod_congr rfl fun k _ => by rw [add_comm, hper]
    rw [this]
    field_simp
  have hQmod : ∀ m, Q m = Q (m % L) := fun m => by
    conv_lhs => rw [← Nat.mod_add_div m L]
    induction m / L with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hQper, ih]
  obtain ⟨r, hr, hmin⟩ := exists_min_image (range L) Q ⟨0, mem_range.2 hc.1⟩
  refine ⟨r, fun T => ?_⟩
  have hFr : 0 < ∏ k ∈ range r, f k := prod_pos fun k _ => hfpos k
  have hle : Q r ≤ Q (r + T) := by
    rw [hQmod (r + T)]
    exact hmin _ (mem_range.2 (Nat.mod_lt _ hc.1))
  simp only [hQ] at hle
  rw [prod_range_add, pow_add, div_le_div_iff₀ (pow_pos hpos r) (by positivity)] at hle
  have : (∏ k ∈ range r, f k) * ρ ^ T ≤ (∏ k ∈ range r, f k) * ∏ k ∈ range T, f (r + k) := by
    nlinarith [pow_pos hpos r]
  have h := le_of_mul_le_mul_left this hFr
  simpa [hf, add_assoc] using h

/-! ### The best rate exists -/

omit [Fintype S] in
-- A cycle is determined by its first `L` tokens.
private theorem IsCycle.apply_mod {c : ℕ → S} {L : ℕ} (hc : IsCycle c L) (k : ℕ) :
    c k = c (k % L) := by
  conv_lhs => rw [← Nat.mod_add_div k L]
  induction k / L with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, hc.2.1, ih]

omit [Fintype S] in
-- **Existence of the best rate.** The geometric means of the cycles take finitely many values, and
-- some token gives a cycle of one step.
private theorem exists_isBestCycleRate [Finite S] [Nonempty S] {P : S → S → ℝ}
    (hP0 : ∀ i j, 0 ≤ P i j) : ∃ ρ, IsBestCycleRate P ρ := by
  have := Fintype.ofFinite S
  set V : Set ℝ := {v | ∃ c L, IsCycle c L ∧ v = cycleProd P c L ^ ((L : ℝ))⁻¹} with hV
  -- the values come from the tokens of the cycle, at most `n` of them
  let G : (Σ L : Fin (Fintype.card S + 1), Fin L → S) → ℝ := fun p =>
    if h : 0 < (p.1 : ℕ) then
      (∏ k ∈ range p.1, P (p.2 ⟨k % p.1, Nat.mod_lt _ h⟩) (p.2 ⟨(k + 1) % p.1, Nat.mod_lt _ h⟩)) ^
        (((p.1 : ℕ) : ℝ))⁻¹
    else 0
  have hfin : V.Finite := by
    refine (Set.finite_range G).subset fun v hv => ?_
    obtain ⟨c, L, hc, rfl⟩ := hv
    refine ⟨⟨⟨L, Nat.lt_succ_of_le hc.le_card⟩, fun k => c k⟩, ?_⟩
    simp only [G, hc.1, dite_true]
    congr 1
    refine prod_congr rfl fun k _ => ?_
    rw [← hc.apply_mod k, ← hc.apply_mod (k + 1)]
  obtain ⟨a⟩ := ‹Nonempty S›
  have hcyc : IsCycle (fun _ => a) 1 := ⟨one_pos, fun _ => rfl, fun i hi j hj _ => by omega⟩
  have hne : V.Nonempty := ⟨_, _, _, hcyc, rfl⟩
  obtain ⟨ρ, ⟨c, L, hc, hρ⟩, hmax⟩ := Set.exists_max_image V id hfin hne
  have hprod0 : ∀ c L, 0 ≤ cycleProd P c L := fun c L => prod_nonneg fun k _ => hP0 _ _
  refine ⟨ρ, by rw [hρ]; exact Real.rpow_nonneg (hprod0 c L) _, fun c' L' hc' => ?_,
    c, L, hc, ?_⟩
  · have h := hmax _ ⟨c', L', hc', rfl⟩
    simp only [id] at h
    have := pow_le_pow_left₀ (Real.rpow_nonneg (hprod0 c' L') _) h L'
    rwa [Real.rpow_inv_natCast_pow (hprod0 c' L') hc'.1.ne'] at this
  · rw [hρ, Real.rpow_inv_natCast_pow (hprod0 c L) hc.1.ne']

/-! ### Texts and walks -/

omit [Fintype S] in
-- The weight of a text is that of its first token times that of its steps.
private theorem markovProb_eq (p₀ : S → ℝ) (P : S → S → ℝ) {T : ℕ} (x : Fin (T + 1) → S) :
    markovProb p₀ P x = p₀ (x 0) * ∏ k ∈ range T,
      P (x ⟨min k T, by omega⟩) (x ⟨min (k + 1) T, by omega⟩) := by
  simp only [markovProb]
  rw [← Fin.prod_univ_eq_prod_range (fun k => P (x ⟨min k T, by omega⟩)
    (x ⟨min (k + 1) T, by omega⟩)) T]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  congr 2 <;> ext <;> simp [t.isLt.le]

omit [Fintype S] in
-- The weight of the text that goes round a cycle.
private theorem markovProb_round (p₀ : S → ℝ) (P : S → S → ℝ) (c : ℕ → S) (r T : ℕ) :
    markovProb p₀ P (fun t : Fin (T + 1) => c (r + t)) =
      p₀ (c r) * ∏ k ∈ range T, P (c (r + k)) (c (r + k + 1)) := by
  simp only [markovProb]
  rw [← Fin.prod_univ_eq_prod_range (fun k => P (c (r + k)) (c (r + k + 1))) T]
  simp [add_assoc]

-- **The upper bound.** With first weights at most `A` and next weights at most `B`, a text of
-- `T + 1` tokens has weight at most `A * B ^ min T (n - 1) * ρ ^ (T + 1 - n)`.
private theorem markovProb_le {P : S → S → ℝ} {ρ A B : ℝ} (hρ : IsBestCycleRate P ρ)
    (hP0 : ∀ i j, 0 ≤ P i j) (hPB : ∀ i j, P i j ≤ B) {p₀ : S → ℝ} (hA : 0 ≤ A)
    (hpA : ∀ i, p₀ i ≤ A) {T : ℕ} (x : Fin (T + 1) → S) :
    markovProb p₀ P x ≤
      A * B ^ min T (Fintype.card S - 1) * ρ ^ (T + 1 - Fintype.card S) := by
  rw [markovProb_eq, mul_assoc]
  exact mul_le_mul (hpA _) (walk_le hρ hP0 hPB T fun k => x ⟨min k T, by omega⟩)
    (prod_nonneg fun k _ => hP0 _ _) hA

/-- **For next-token weights $P \ge 0$ there is exactly one best rate $\rho$ of a cycle; some text
of $T + 1$ tokens has weight at least $(\min p_0) \rho^T$; if $p_0 \le A$ and $P \le B$ with
$A \ge 0$, every text of $T + 1 \ge n$ tokens has weight at most $A B^{n - 1} \rho^{T + 1 - n}$;
and for $p_0 > 0$ the $(T + 1)$-th root of the greatest weight tends to $\rho$.** Let $S$ be a
nonempty finite set of $n$ tokens, and $P(i, j) \ge 0$ the weight of the token $j$ after the token
$i$. A text $x_0, \dots, x_T$ of $T + 1$ tokens has the weight
$p_0(x_0) P(x_0, x_1) \cdots P(x_{T-1}, x_T)$ for real first-token weights $p_0$; it is the
probability of the text when $p_0$ and the rows of $P$ are probability laws. The best rate $\rho$
of a cycle is the greatest geometric mean of the weights along a cycle. Then:

1. exactly one number $\rho$ is the best rate of a cycle;
2. for every $T$ some text of $T + 1$ tokens has weight at least $(\min_i p_0(i)) \rho^T$;
3. if $p_0 \le A$ and $P \le B$ for numbers $A \ge 0$ and $B$, every text of $T + 1$ tokens has
   weight at most $A B^{n - 1} \rho^{T + 1 - n}$ when $T + 1 \ge n$, and at most $A B^T$ when
   $T + 1 < n$; for probabilities $A = B = 1$ is allowed, and the bounds are $\rho^{T + 1 - n}$ and
   $1$;
4. if $p_0 > 0$, the $(T + 1)$-th root $M_T^{1/(T + 1)}$ of the greatest weight $M_T$ of a text of
   $T + 1$ tokens tends to $\rho$ as $T$ grows.

Source: derived here. Background: A. Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious
Case of Neural Text Degeneration*, ICLR 2020 (not read; unverified); Karp, *A characterization of
the minimum cycle mean in a digraph*, Discrete Mathematics 23 (1978) 309–311 (not read;
unverified). -/
theorem max_text_prob_rate [Nonempty S] {P : S → S → ℝ} (hP0 : ∀ i j, 0 ≤ P i j) :
    (∃! ρ, IsBestCycleRate P ρ) ∧
    ∀ {ρ}, IsBestCycleRate P ρ → ∀ {p₀ : S → ℝ},
      (∀ T, ∃ x : Fin (T + 1) → S, univ.inf' univ_nonempty p₀ * ρ ^ T ≤ markovProb p₀ P x) ∧
      (∀ {A B : ℝ}, 0 ≤ A → (∀ i, p₀ i ≤ A) → (∀ i j, P i j ≤ B) → ∀ T (x : Fin (T + 1) → S),
        markovProb p₀ P x ≤
          A * B ^ min T (Fintype.card S - 1) * ρ ^ (T + 1 - Fintype.card S)) ∧
      ((∀ i, 0 < p₀ i) →
        Tendsto (fun T : ℕ => maxTextProb p₀ P T ^ ((T : ℝ) + 1)⁻¹) atTop (𝓝 ρ)) := by
  -- the best rate exists and is unique
  have hex : ∃! ρ, IsBestCycleRate P ρ := by
    obtain ⟨ρ, hρ⟩ := exists_isBestCycleRate hP0
    refine ⟨ρ, hρ, fun ρ' hρ' => ?_⟩
    have hle : ∀ {a b : ℝ}, IsBestCycleRate P a → IsBestCycleRate P b → a ≤ b := by
      intro a b ha hb
      obtain ⟨c, L, hc, hcL⟩ := ha.2.2
      exact (pow_le_pow_iff_left₀ ha.1 hb.1 hc.1.ne').1 (hcL ▸ hb.2.1 c L hc)
    exact le_antisymm (hle hρ' hρ) (hle hρ hρ')
  refine ⟨hex, fun {ρ} hρ {p₀} => ?_⟩
  have hlow : ∀ T, ∃ x : Fin (T + 1) → S,
      univ.inf' univ_nonempty p₀ * ρ ^ T ≤ markovProb p₀ P x := fun T => by
    rcases le_or_gt 0 (univ.inf' univ_nonempty p₀) with h | h
    · -- go round a best cycle
      obtain ⟨c, L, hc, hcL⟩ := hρ.2.2
      obtain ⟨r, hr⟩ := exists_good_start hP0 hρ.1 hc hcL
      refine ⟨fun t => c (r + t), ?_⟩
      rw [markovProb_round]
      exact mul_le_mul (inf'_le _ (mem_univ _)) (hr T) (pow_nonneg hρ.1 T)
        (h.trans (inf'_le _ (mem_univ _)))
    · -- repeat a token of least first weight
      obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := S)) p₀
      refine ⟨fun _ => i, ?_⟩
      have h1 : P i i ≤ ρ := by
        have := hρ.2.1 (fun _ => i) 1 ⟨one_pos, fun _ => rfl, fun a ha b hb _ => by omega⟩
        simpa [cycleProd] using this
      have h2 : markovProb p₀ P (fun _ : Fin (T + 1) => i) = p₀ i * P i i ^ T := by
        simp [markovProb]
      rw [h2, ← hi]
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (hP0 i i) h1 T) h.le
  refine ⟨hlow, fun hA hpA hPB T x => markovProb_le hρ hP0 hPB hA hpA x, fun hpos => ?_⟩
  -- the limit
  set A := univ.sup' univ_nonempty p₀ with hAdef
  set B := univ.sup' univ_nonempty fun p : S × S => P p.1 p.2 with hBdef
  have hpA : ∀ i, p₀ i ≤ A := fun i => le_sup' p₀ (mem_univ i)
  have hPB : ∀ i j, P i j ≤ B := fun i j =>
    le_sup' (fun p : S × S => P p.1 p.2) (mem_univ (i, j))
  have hA : 0 < A := (hpos (Classical.arbitrary S)).trans_le (hpA _)
  have hM0 : ∀ T, 0 ≤ maxTextProb p₀ P T := fun T => by
    refine le_trans ?_ (le_sup' (fun x : Fin (T + 1) → S => markovProb p₀ P x)
      (mem_univ fun _ => Classical.arbitrary S))
    simp only [markovProb]
    exact mul_nonneg (hpos _).le (prod_nonneg fun t _ => hP0 _ _)
  have hMup : ∀ T, maxTextProb p₀ P T ≤
      A * B ^ min T (Fintype.card S - 1) * ρ ^ (T + 1 - Fintype.card S) := fun T =>
    sup'_le _ _ fun x _ => markovProb_le hρ hP0 hPB hA.le hpA x
  have hMlow : ∀ T, univ.inf' univ_nonempty p₀ * ρ ^ T ≤ maxTextProb p₀ P T := fun T => by
    obtain ⟨x, hx⟩ := hlow T
    exact hx.trans (le_sup' (fun x : Fin (T + 1) → S => markovProb p₀ P x) (mem_univ x))
  have hexp : ∀ T : ℕ, ((T : ℝ) + 1)⁻¹ ≠ 0 := fun T => inv_ne_zero (by positivity)
  rcases hρ.1.eq_or_lt with h0 | hρpos
  · -- a rate `0`: the long texts have weight `0`
    rw [← h0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Fintype.card S)] with T hT
    have h1 : maxTextProb p₀ P T = 0 := by
      have := hMup T
      rw [← h0, zero_pow (by omega), mul_zero] at this
      exact le_antisymm this (hM0 T)
    rw [h1, Real.zero_rpow (hexp T)]
  · -- a positive rate: both bounds are a constant times `ρ ^ (T + 1)`
    have hB : 0 < B := hρpos.trans_le (hρ.le_of_forall_le hP0 hPB)
    set a := univ.inf' univ_nonempty p₀ with ha
    have hapos : 0 < a := by
      obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := S)) p₀
      rw [ha, hi]
      exact hpos i
    have hroot : ∀ {d : ℝ}, 0 < d →
        Tendsto (fun T : ℕ => (d * ρ ^ (T + 1)) ^ ((T : ℝ) + 1)⁻¹) atTop (𝓝 ρ) := by
      intro d hd
      have h1 : Tendsto (fun T : ℕ => d ^ ((T : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
        have := ((Real.continuousAt_const_rpow hd.ne' (b := 0)).tendsto).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat)
        rw [Real.rpow_zero] at this
        refine this.congr fun T => ?_
        simp [Function.comp, one_div]
      have h2 : ∀ T : ℕ, (d * ρ ^ (T + 1)) ^ ((T : ℝ) + 1)⁻¹ = d ^ ((T : ℝ) + 1)⁻¹ * ρ := by
        intro T
        rw [Real.mul_rpow hd.le (pow_nonneg hρ.1 _)]
        congr 1
        have := Real.pow_rpow_inv_natCast hρ.1 (Nat.succ_ne_zero T)
        simpa using this
      simp only [h2]
      simpa using h1.mul_const ρ
    have hlow' : ∀ T : ℕ, (a / ρ * ρ ^ (T + 1)) ^ ((T : ℝ) + 1)⁻¹ ≤
        maxTextProb p₀ P T ^ ((T : ℝ) + 1)⁻¹ := fun T => by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [pow_succ]
      calc a / ρ * (ρ ^ T * ρ) = a * ρ ^ T := by field_simp
        _ ≤ maxTextProb p₀ P T := hMlow T
    have hup' : ∀ᶠ T : ℕ in atTop, maxTextProb p₀ P T ^ ((T : ℝ) + 1)⁻¹ ≤
        (A * B ^ (Fintype.card S - 1) / ρ ^ Fintype.card S * ρ ^ (T + 1)) ^ ((T : ℝ) + 1)⁻¹ := by
      filter_upwards [eventually_ge_atTop (Fintype.card S)] with T hT
      refine Real.rpow_le_rpow (hM0 T) ((hMup T).trans_eq ?_) (by positivity)
      rw [min_eq_right (by omega), pow_sub₀ ρ hρpos.ne' (by omega : Fintype.card S ≤ T + 1)]
      ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hroot (div_pos hapos hρpos))
      (hroot (by positivity)) (Eventually.of_forall hlow') hup'

/-- **Going round a best cycle from a well chosen token $c$ gives, for every length and every $p_0$
with $p_0(c) \ge 0$, a text of weight at least $p_0(c) \rho^T$; for probabilities it is at least
$p_0(c) \rho^{n - 1}$ times as likely as any text of the same length, and this factor does not
depend on the length.** Let $S$ be a finite set of $n$ tokens, $P(i, j) \ge 0$ the weight of the
token $j$ after the token $i$, and $\rho$ the best rate of a cycle: the product of the weights
along every cycle of $L$ steps is at most $\rho^L$, with equality for some cycle. The weight of a
text $x_0, \dots, x_T$ is $w(x) = p_0(x_0) P(x_0, x_1) \cdots P(x_{T-1}, x_T)$ for real first-token
weights $p_0$. There are a cycle $c_0, c_1, \dots$ of $L$ steps with product $\rho^L$ along it and
a position $r$ such that, for every $p_0$ with $p_0(c_r) \ge 0$ and every $T$, the text
$\bar x = (c_r, c_{r+1}, \dots, c_{r+T})$ of $T + 1$ tokens, which goes round the cycle from the
token $c_r$:

1. has weight $w(\bar x) \ge p_0(c_r) \rho^T$;
2. if $p_0 \le A$ and $P \le B$ for numbers $A$ and $B$, satisfies
   $p_0(c_r) \rho^{n - 1} w(x) \le A B^{n - 1} w(\bar x)$ for every text $x$ of $T + 1$ tokens; for
   probabilities $A = B = 1$ is allowed.

Source: derived here. Background: A. Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious
Case of Neural Text Degeneration*, ICLR 2020 (not read; unverified); Karp, *A characterization of
the minimum cycle mean in a digraph*, Discrete Mathematics 23 (1978) 309–311 (not read;
unverified). -/
theorem round_best_cycle {P : S → S → ℝ} (hP0 : ∀ i j, 0 ≤ P i j) {ρ : ℝ}
    (hρ : IsBestCycleRate P ρ) :
    ∃ c L, IsCycle c L ∧ cycleProd P c L = ρ ^ L ∧ ∃ r, ∀ {p₀ : S → ℝ}, 0 ≤ p₀ (c r) → ∀ T,
      p₀ (c r) * ρ ^ T ≤ markovProb p₀ P (fun t : Fin (T + 1) => c (r + t)) ∧
      ∀ {A B : ℝ}, (∀ i, p₀ i ≤ A) → (∀ i j, P i j ≤ B) → ∀ x : Fin (T + 1) → S,
        p₀ (c r) * ρ ^ (Fintype.card S - 1) * markovProb p₀ P x ≤
          A * B ^ (Fintype.card S - 1) * markovProb p₀ P (fun t : Fin (T + 1) => c (r + t)) := by
  obtain ⟨c, L, hc, hcL⟩ := hρ.2.2
  obtain ⟨r, hr⟩ := exists_good_start hP0 hρ.1 hc hcL
  refine ⟨c, L, hc, hcL, r, fun {p₀} hp0 T => ?_⟩
  have hround : p₀ (c r) * ρ ^ T ≤ markovProb p₀ P (fun t : Fin (T + 1) => c (r + t)) := by
    rw [markovProb_round]
    exact mul_le_mul_of_nonneg_left (hr T) hp0
  refine ⟨hround, fun {A B} hpA hPB x => ?_⟩
  have hA : 0 ≤ A := hp0.trans (hpA _)
  have hρB := hρ.le_of_forall_le hP0 hPB
  have hn : 1 ≤ Fintype.card S := Fintype.card_pos_iff.2 ⟨c 0⟩
  have hAB : 0 ≤ A * B ^ min T (Fintype.card S - 1) :=
    mul_nonneg hA (pow_nonneg (hρ.1.trans hρB) _)
  -- the exponents add up, and `ρ ≤ B`
  obtain ⟨e, he1, he2⟩ : ∃ e, Fintype.card S - 1 + (T + 1 - Fintype.card S) = T + e ∧
      min T (Fintype.card S - 1) + e = Fintype.card S - 1 :=
    ⟨Fintype.card S - 1 - T, by omega, by omega⟩
  have hpow : ρ ^ (Fintype.card S - 1) * ρ ^ (T + 1 - Fintype.card S) = ρ ^ T * ρ ^ e := by
    rw [← pow_add, he1, pow_add]
  calc p₀ (c r) * ρ ^ (Fintype.card S - 1) * markovProb p₀ P x
      ≤ p₀ (c r) * ρ ^ (Fintype.card S - 1) *
          (A * B ^ min T (Fintype.card S - 1) * ρ ^ (T + 1 - Fintype.card S)) :=
        mul_le_mul_of_nonneg_left (markovProb_le hρ hP0 hPB hA hpA x)
          (mul_nonneg hp0 (pow_nonneg hρ.1 _))
    _ = A * B ^ min T (Fintype.card S - 1) * (p₀ (c r) * ρ ^ T) * ρ ^ e := by
        linear_combination (A * B ^ min T (Fintype.card S - 1) * p₀ (c r)) * hpow
    _ ≤ A * B ^ min T (Fintype.card S - 1) *
          markovProb p₀ P (fun t : Fin (T + 1) => c (r + t)) * B ^ e :=
        mul_le_mul (mul_le_mul_of_nonneg_left hround hAB) (pow_le_pow_left₀ hρ.1 hρB e)
          (pow_nonneg hρ.1 e)
          (mul_nonneg hAB ((mul_nonneg hp0 (pow_nonneg hρ.1 T)).trans hround))
    _ = A * B ^ (Fintype.card S - 1) *
          markovProb p₀ P (fun t : Fin (T + 1) => c (r + t)) := by
        conv_rhs => rw [← he2, pow_add]
        ring

/-! ### A model that prefers to repeat -/

-- When the rows of `P` sum to `1`, the weights of the texts of `T + 1` tokens sum to the total
-- weight of the first token.
private theorem sum_markovProb (p₀ : S → ℝ) {P : S → S → ℝ} (hP : ∀ i, ∑ j, P i j = 1) (T : ℕ) :
    ∑ x : Fin (T + 1) → S, markovProb p₀ P x = ∑ i, p₀ i := by
  -- one more token multiplies the weight by that of the last step
  have hsnoc : ∀ {T : ℕ} (y : Fin (T + 1) → S) (b : S),
      markovProb p₀ P (Fin.snoc y b : Fin (T + 2) → S) =
        markovProb p₀ P y * P (y (Fin.last T)) b := fun {T} y b => by
    have h0 : (Fin.snoc y b : Fin (T + 2) → S) 0 = y 0 := by
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    have h := RussianRoulette.survivalWeight_snoc P T y b
    simp only [RussianRoulette.survivalWeight] at h
    simp only [markovProb, h0, h, mul_assoc]
  induction T with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    simp [markovProb]
  | succ T ih =>
    rw [GraphicalModels.sum_snoc, ← ih]
    refine sum_congr rfl fun y _ => ?_
    simp only [hsnoc, ← mul_sum, hP, mul_one]

-- The next-token probabilities of the example are positive and at most that of the same token.
private theorem sticky_mem {K : ℕ} (hK : 0 < K) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (i j : Fin K) : 0 < stickyKernel (fun _ => 1 / (K : ℝ)) c i j ∧
      stickyKernel (fun _ => 1 / (K : ℝ)) c i j ≤ c + (1 - c) / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : 0 < (1 - c) * (1 / (K : ℝ)) := mul_pos (by linarith) (by positivity)
  have h2 : (1 - c) / (K : ℝ) = (1 - c) * (1 / (K : ℝ)) := by ring
  rw [stickyKernel_apply, h2]
  split_ifs <;> constructor <;> linarith

/-- **If each token of a text over $K \ge 2$ tokens repeats the one before it with probability $c$,
$0 < c < 1$, and is otherwise drawn uniformly from the $K$ tokens, and the first token is uniform,
the $K$ constant texts are the only most likely ones, for every length, while a text drawn from the
model is constant with probability $(c + (1 - c)/K)^T$, which tends to $0$.** Let $K \ge 2$ and
$0 < c < 1$, let the tokens be $1, \dots, K$, let $P(i, i) = c + (1 - c)/K$ and
$P(i, j) = (1 - c)/K$ for $j \ne i$, and let every first token have probability $1/K$. The
probability of a text $x_0, \dots, x_T$ is $\frac{1}{K} P(x_0, x_1) \cdots P(x_{T-1}, x_T)$. Then:

1. the best rate of a cycle, the greatest geometric mean of the probabilities along a cycle, is
   $c + (1 - c)/K$;
2. for every $T$, every text of $T + 1$ tokens has probability at most
   $\frac{1}{K}(c + (1 - c)/K)^T$, with equality exactly for the constant texts;
3. for every $T$, the probabilities of the texts of $T + 1$ tokens sum to $1$;
4. for every $T$, the $K$ constant texts of $T + 1$ tokens have total probability
   $(c + (1 - c)/K)^T$;
5. $(c + (1 - c)/K)^T$ tends to $0$ as $T$ grows.

Source: derived here. Background: A. Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious
Case of Neural Text Degeneration*, ICLR 2020 (not read; unverified); Karp, *A characterization of
the minimum cycle mean in a digraph*, Discrete Mathematics 23 (1978) 309–311 (not read;
unverified). -/
theorem constant_texts {K : ℕ} (hK : 2 ≤ K) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    IsBestCycleRate (stickyKernel (fun _ : Fin K => 1 / (K : ℝ)) c) (c + (1 - c) / K) ∧
    (∀ T, (∀ x : Fin (T + 1) → Fin K,
        markovProb (fun _ => 1 / K) (stickyKernel (fun _ => 1 / K) c) x ≤
          1 / K * (c + (1 - c) / K) ^ T ∧
        (markovProb (fun _ => 1 / K) (stickyKernel (fun _ => 1 / K) c) x =
          1 / K * (c + (1 - c) / K) ^ T ↔ ∀ t, x t = x 0)) ∧
      ∑ x : Fin (T + 1) → Fin K,
        markovProb (fun _ => 1 / K) (stickyKernel (fun _ => 1 / K) c) x = 1 ∧
      ∑ a : Fin K, markovProb (fun _ => 1 / K) (stickyKernel (fun _ => 1 / K) c)
        (fun _ : Fin (T + 1) => a) = (c + (1 - c) / K) ^ T) ∧
    Tendsto (fun T : ℕ => (c + (1 - c) / (K : ℝ)) ^ T) atTop (𝓝 0) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  set P : Fin K → Fin K → ℝ := stickyKernel (fun _ => 1 / (K : ℝ)) c with hP
  set q : ℝ := c + (1 - c) / K with hq
  have hmem : ∀ i j, 0 < P i j ∧ P i j ≤ q := sticky_mem (by omega) hc0 hc1
  have hdiag : ∀ i, P i i = q := fun i => by
    rw [hP, stickyKernel_apply, hq]
    simp only [↓reduceIte]
    ring
  have hoff : ∀ i j, i ≠ j → P i j < q := fun i j hij => by
    rw [hP, stickyKernel_apply, hq]
    simp only [hij, ↓reduceIte, mul_zero, zero_add]
    rw [show (1 - c) * (1 / (K : ℝ)) = (1 - c) / K by ring]
    linarith
  have hq0 : 0 ≤ q := by
    have : 0 ≤ (1 - c) / (K : ℝ) := div_nonneg (by linarith) hK0.le
    linarith
  have hq1 : q < 1 := by
    have : (1 - c) / (K : ℝ) < 1 - c := by
      rw [div_lt_iff₀ hK0]
      nlinarith
    linarith
  have hrow : ∀ i, ∑ j, P i j = 1 :=
    sum_stickyKernel (by simp [hK0.ne']) c
  -- every factor of a text is at most `q`
  have hprod : ∀ {T : ℕ} (x : Fin (T + 1) → Fin K),
      ∏ t : Fin T, P (x t.castSucc) (x t.succ) ≤ q ^ T := fun {T} x => by
    calc ∏ t : Fin T, P (x t.castSucc) (x t.succ) ≤ ∏ _t : Fin T, q :=
          prod_le_prod₀ (fun t _ => (hmem _ _).1.le) fun t _ => (hmem _ _).2
      _ = q ^ T := by simp
  have hbest : IsBestCycleRate P q := by
    refine ⟨hq0, fun c L _ => prod_range_le (fun k => (hmem (c k) (c (k + 1))).1.le)
      (fun k => (hmem _ _).2) L, fun _ => ⟨0, by omega⟩, 1, ⟨one_pos, fun _ => rfl,
      fun i hi j hj _ => by omega⟩, by simp [cycleProd, hdiag]⟩
  refine ⟨hbest, fun T => ⟨fun x => ⟨?_, ?_⟩, ?_, ?_⟩,
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1⟩
  · -- the bound
    simp only [markovProb]
    exact mul_le_mul_of_nonneg_left (hprod x) (by positivity)
  · -- equality exactly for the constant texts
    constructor
    · intro heq
      by_contra hne
      have hstep : ∃ t : Fin T, x t.castSucc ≠ x t.succ := by
        by_contra hall
        push Not at hall
        refine hne fun t => ?_
        induction t using Fin.induction with
        | zero => rfl
        | succ t ih => rw [← hall t, ih]
      obtain ⟨t, ht⟩ := hstep
      have hlt : ∏ t : Fin T, P (x t.castSucc) (x t.succ) < ∏ _t : Fin T, q :=
        prod_lt_prod₀ (fun t _ => (hmem _ _).1) (fun t _ => (hmem _ _).2)
          ⟨t, mem_univ _, hoff _ _ ht⟩
      simp only [markovProb] at heq
      simp only [prod_const, card_univ, Fintype.card_fin] at hlt
      have : 1 / (K : ℝ) * ∏ t : Fin T, P (x t.castSucc) (x t.succ) < 1 / K * q ^ T :=
        mul_lt_mul_of_pos_left hlt (by positivity)
      linarith
    · intro hconst
      simp only [markovProb]
      congr 1
      have : ∀ t : Fin T, P (x t.castSucc) (x t.succ) = q := fun t => by
        rw [hconst t.castSucc, hconst t.succ, hdiag]
      simp [this]
  · -- the probabilities of the texts sum to `1`
    rw [sum_markovProb _ hrow]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · -- the constant texts
    have : ∀ a : Fin K, markovProb (fun _ => 1 / (K : ℝ)) P (fun _ : Fin (T + 1) => a) =
        1 / K * q ^ T := fun a => by
      simp [markovProb, hdiag]
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

end Cslib.MachineLearning.MostLikelyLongText
