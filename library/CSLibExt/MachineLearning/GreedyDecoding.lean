/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.TokenLevelKL

/-!
# Greedy decoding

At temperature `0` a language model returns a greedy answer: at every step a most likely next
token. This need not be a most likely answer. The set of tokens is finite, with `K ≥ 1` elements
(the last result allows any set of tokens), and the length `T` of the answers is fixed (an
end-of-text token can be one of the tokens, repeated until the length `T`). The policy is an
autoregressive policy, with the law `seqLaw π T` of its answers; a greedy answer takes a most
likely token at every step, ties being broken in any way (`IsGreedy`), and `m_t` is the probability
of its token of step `t` after the tokens before it (`stepProb`).

* `seqLaw_le_pow_mul_seqLaw`: every answer is at most `K^{T-1}` times as likely as a greedy one.
* `exists_seqLaw_eq_pow_mul` (for `K ≥ 2` and `T ≥ 1`): this factor is attained, with an answer of
  probability `1/2`, and, for every `c < K^{T-1}`, some policy with a unique greedy answer has an
  answer more than `c` times as likely as it.
* `isGreedy_and_seqLaw_le`: if every step `t` of an answer has `1 - m_t ≤ m_t ⋯ m_{T-1}`, the answer
  is greedy and a most likely one; for instance when every step has probability at least `m`, where
  `m ≥ 0` and `m^T ≥ 1 - m`.

For `K ≥ 2` the factor grows exponentially with the length. A most likely answer need not be the
best one either: nothing is said about rewards.

## Proof outline

* Every answer `y` has `π(y) ≤ π(y_0) ≤ m_0`, the first factor being at most the greedy one, and
  `K m_t ≥ 1` at every step, since the `K` probabilities of the next token have sum `1`.
* In the example, the first token is `a` or `b` with probabilities `1/2 + ε` and `1/2 - ε`; after
  `a` the next tokens are `a` with probability `1/K + (K - 1)ε` and each other token with `1/K - ε`,
  and after `b` the next token is `b`. The answer made of `a` only is greedy, unique for `ε > 0`,
  of probability `(1/2 + ε)(1/K + (K - 1)ε)^{T-1}`, and the answer made of `b` only has
  probability `1/2 - ε`; the case `ε = 0` gives the equality and small `ε > 0` give the strict
  bound, by continuity.
* If `y` leaves `g` first at step `t`, `π(y) ≤ m_0 ⋯ m_{t-1} (1 - m_t) ≤ m_0 ⋯ m_{T-1}`. The
  condition at `t` also gives `1 - m_t ≤ m_t`, so `g_t` is a most likely token.

## References

* A. Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi,
  *The Curious Case of Neural Text Degeneration*, ICLR 2020 (not read; unverified)
-/

@[expose] public section

open scoped ENNReal
open Cslib.MachineLearning.TokenLevelKL

namespace Cslib.MachineLearning.GreedyDecoding

variable {V : Type*}

/-! ### Definitions -/

/-- **Probability of a step of an answer.** Let $V$ be a set of tokens. An autoregressive policy
$\pi$ gives, for every $t \ge 0$ and every sequence $h$ of $t$ tokens, a probability law $\pi(\cdot
\mid h)$ on $V$. For an answer $g = (g_0, \dots, g_{T-1})$ of $T$ tokens and a step $t < T$, $m_t =
\pi(g_t \mid g_0 \dots g_{t-1})$, the probability of the token of step $t$ after the tokens before
it.

Source: introduced here as notation. -/
noncomputable def stepProb (π : (t : ℕ) → (Fin t → V) → PMF V) {T : ℕ} (g : Fin T → V)
    (t : Fin T) : ℝ≥0∞ :=
  π t (Fin.take t t.isLt.le g) (g t)

/-- **Greedy answer of an autoregressive policy.** Let $V$ be a set of tokens. An autoregressive
policy $\pi$ gives, for every $t \ge 0$ and every sequence $h$ of $t$ tokens, a probability law
$\pi(\cdot \mid h)$ on $V$. An answer $g = (g_0, \dots, g_{T-1})$ of $T$ tokens is greedy when
$\pi(a \mid g_0 \dots g_{t-1}) \le \pi(g_t \mid g_0 \dots g_{t-1})$ for every step $t < T$ and every
token $a$: at every step its token has the largest probability after the tokens before it, ties
being broken in any way.

Source: introduced here. -/
def IsGreedy (π : (t : ℕ) → (Fin t → V) → PMF V) {T : ℕ} (g : Fin T → V) : Prop :=
  ∀ (t : Fin T) (a : V), π t (Fin.take t t.isLt.le g) a ≤ stepProb π g t

/-! ### Lemmas on one step -/

-- Two different tokens have probabilities of sum at most `1`.
private theorem add_le_one_of_ne (p : PMF V) {a b : V} (hab : a ≠ b) : p a + p b ≤ 1 := by
  classical
  calc p a + p b = ∑ x ∈ {a, b}, p x := (Finset.sum_pair hab).symm
    _ ≤ ∑' x, p x := sum_le_tsum _
    _ = 1 := p.tsum_coe

-- A token other than `b` has probability at most `1 - p b`.
private theorem le_one_sub_of_ne (p : PMF V) {a b : V} (hab : a ≠ b) : p a ≤ 1 - p b :=
  ENNReal.le_sub_of_add_le_right (p.apply_ne_top b) (add_le_one_of_ne p hab)

-- The largest probability is at least `1 / K`: `K` times it is at least `1`.
private theorem one_le_card_mul [Fintype V] (p : PMF V) {b : V} (hb : ∀ a, p a ≤ p b) :
    1 ≤ (Fintype.card V : ℝ≥0∞) * p b := by
  have h1 : ∑ a, p a = 1 := by
    have h := p.tsum_coe
    rwa [tsum_fintype] at h
  calc (1 : ℝ≥0∞) = ∑ a, p a := h1.symm
    _ ≤ ∑ _a : V, p b := Finset.sum_le_sum fun a _ ↦ hb a
    _ = (Fintype.card V : ℝ≥0∞) * p b := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

-- A product of probabilities over a set containing `t` is at most the factor at `t`.
private theorem prod_le_of_mem {ι : Type*} {s : Finset ι} {f : ι → ℝ≥0∞} (hf : ∀ i, f i ≤ 1)
    {t : ι} (ht : t ∈ s) : ∏ i ∈ s, f i ≤ f t := by
  classical
  rw [← Finset.mul_prod_erase s f ht]
  calc f t * ∏ i ∈ s.erase t, f i ≤ f t * 1 :=
        mul_le_mul_right (Finset.prod_le_one fun i _ ↦ hf i) _
    _ = f t := mul_one _

/-- **With $K \ge 1$ tokens, a greedy answer of length $T$ is at most $K^{T-1}$ times less likely
than a most likely answer.** Let $V$ be a finite set of $K \ge 1$ tokens and $T$ a length. An
autoregressive policy $\pi$ gives, for every step $t < T$ and every sequence $h$ of the $t$ tokens
before it, a probability law $\pi(\cdot \mid h)$ on the next token; an answer $y$, a sequence of $T$
tokens $y_0, \dots, y_{T-1}$, has the probability $\pi(y) = \prod_{t < T} \pi(y_t \mid y_{<t})$,
where $y_{<t}$ are the tokens before step $t$. An answer $g$ is greedy if at every step its token
has the largest probability after the tokens before it, ties being broken in any way: $\pi(a \mid
g_{<t}) \le \pi(g_t \mid g_{<t})$ for every token $a$ and every $t$. Then for every greedy answer
$g$ and every answer $y$, $\pi(y) \le K^{T-1}\, \pi(g)$, with $K^{T-1} = 1$ for $T = 0$.

Source: derived here. The degeneration of the text produced by decoding methods that maximize the
probability, such as greedy decoding, is the subject of A. Holtzman, J. Buys, L. Du, M. Forbes and
Y. Choi, *The Curious Case of Neural Text Degeneration*, ICLR 2020 (not read; unverified). -/
theorem seqLaw_le_pow_mul_seqLaw [Fintype V] (π : (t : ℕ) → (Fin t → V) → PMF V) {T : ℕ}
    {g : Fin T → V} (hg : IsGreedy π g) (y : Fin T → V) :
    seqLaw π T y ≤ (Fintype.card V : ℝ≥0∞) ^ (T - 1) * seqLaw π T g := by
  rw [seqLaw_apply, seqLaw_apply]
  cases T with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    -- the answer `y` is at most as likely as its first token, hence as the first greedy token
    have hy : (∏ t : Fin (n + 1), π t (Fin.take t t.isLt.le y) (y t)) ≤ stepProb π g 0 := by
      refine (prod_le_of_mem (fun t ↦ PMF.coe_le_one _ _) (Finset.mem_univ 0)).trans ?_
      have h0 : Fin.take ((0 : Fin (n + 1)) : ℕ) (0 : Fin (n + 1)).isLt.le y =
          Fin.take ((0 : Fin (n + 1)) : ℕ) (0 : Fin (n + 1)).isLt.le g :=
        funext fun i ↦ absurd i.isLt (by simp)
      rw [h0]
      exact hg 0 (y 0)
    -- every later greedy token has probability at least `1 / K`
    have hrest : 1 ≤ ∏ i : Fin n, (Fintype.card V : ℝ≥0∞) * stepProb π g i.succ :=
      Finset.one_le_prod fun i _ ↦ one_le_card_mul _ fun a ↦ hg i.succ a
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hrest
    have hg' : (∏ t : Fin (n + 1), π t (Fin.take t t.isLt.le g) (g t)) =
        stepProb π g 0 * ∏ i : Fin n, stepProb π g i.succ := Fin.prod_univ_succ _
    rw [hg']
    calc (∏ t : Fin (n + 1), π t (Fin.take t t.isLt.le y) (y t))
        ≤ stepProb π g 0 * 1 := by rw [mul_one]; exact hy
      _ ≤ stepProb π g 0 * ((Fintype.card V : ℝ≥0∞) ^ n * ∏ i : Fin n, stepProb π g i.succ) :=
          mul_le_mul_right hrest _
      _ = _ := by ring

/-! ### The example -/

section Example

variable [Fintype V]

open Classical in
-- The first step of the example: the token `a` with probability `1/2 + ε` and the token `b` with
-- probability `1/2 - ε`.
private noncomputable def firstStep (a b : V) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) : PMF V :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal ((if x = a then 1 / 2 + ε else 0) +
      (if x = b then 1 / 2 - ε else 0))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ by split_ifs <;> linarith,
      Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num)

open Classical in
-- A later step of the example after `a`: the token `a` with probability `1/K + (K - 1) ε` and every
-- other token with probability `1/K - ε`.
private noncomputable def laterStep (a : V) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1 / (Fintype.card V : ℝ)) : PMF V :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (1 / (Fintype.card V : ℝ) - ε +
      if x = a then (Fintype.card V : ℝ) * ε else 0)) (by
    have hK : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ by split_ifs <;> nlinarith,
      Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [← ENNReal.ofReal_one]
    congr 1
    field_simp
    ring)

open Classical in
-- The policy of the example: the first step as above; after a first token `a`, the later step as
-- above; after another first token, the token `b` with probability `1`.
private noncomputable def examplePolicy (a b : V) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2)
    (h1' : ε ≤ 1 / (Fintype.card V : ℝ)) : (t : ℕ) → (Fin t → V) → PMF V := fun t h ↦
  if ht : t = 0 then firstStep a b h0 h1
  else if h ⟨0, Nat.pos_of_ne_zero ht⟩ = a then laterStep a h0 h1' else PMF.pure b

-- The probabilities of the two answers of the example: all `a`, and all `b`.
private theorem seqLaw_example {a b : V} (hab : a ≠ b) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2)
    (h1' : ε ≤ 1 / (Fintype.card V : ℝ)) (n : ℕ) :
    seqLaw (examplePolicy a b h0 h1 h1') (n + 1) (fun _ ↦ a) =
        ENNReal.ofReal ((1 / 2 + ε) *
          (1 / (Fintype.card V : ℝ) - ε + (Fintype.card V : ℝ) * ε) ^ n) ∧
      seqLaw (examplePolicy a b h0 h1 h1') (n + 1) (fun _ ↦ b) = ENNReal.ofReal (1 / 2 - ε) := by
  classical
  have hK : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  rw [seqLaw_apply, seqLaw_apply, Fin.prod_univ_succ, Fin.prod_univ_succ]
  refine ⟨?_, ?_⟩
  · have hrest : ∀ i : Fin n, examplePolicy a b h0 h1 h1' (i.succ : ℕ)
        (Fin.take (i.succ : ℕ) i.succ.isLt.le fun _ ↦ a) a =
          ENNReal.ofReal (1 / (Fintype.card V : ℝ) - ε + (Fintype.card V : ℝ) * ε) := by
      intro i
      simp [examplePolicy, laterStep, Fin.take_apply, PMF.ofFintype_apply]
    rw [Finset.prod_congr rfl fun i _ ↦ hrest i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.ofReal_mul (by linarith),
      ENNReal.ofReal_pow (by nlinarith [mul_nonneg hK.le h0, (by
        rw [le_div_iff₀ hK] at h1'; nlinarith : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) - ε)])]
    congr 1
    simp [examplePolicy, firstStep, PMF.ofFintype_apply, hab]
  · have hrest : ∀ i : Fin n, examplePolicy a b h0 h1 h1' (i.succ : ℕ)
        (Fin.take (i.succ : ℕ) i.succ.isLt.le fun _ ↦ b) b = 1 := by
      intro i
      simp [examplePolicy, Fin.take_apply, hab.symm]
    rw [Finset.prod_congr rfl fun i _ ↦ hrest i, Finset.prod_const_one, mul_one]
    simp [examplePolicy, firstStep, PMF.ofFintype_apply, hab.symm]

-- The answer made of `a` only is greedy for the policy of the example.
private theorem isGreedy_example {a b : V} (hab : a ≠ b) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2)
    (h1' : ε ≤ 1 / (Fintype.card V : ℝ)) (T : ℕ) :
    IsGreedy (examplePolicy a b h0 h1 h1') (fun _ : Fin T ↦ a) := by
  classical
  have hK : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  intro t x
  rw [stepProb]
  by_cases ht : (t : ℕ) = 0
  · simp only [examplePolicy, ht, dite_true, firstStep, PMF.ofFintype_apply]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [↓reduceIte, hab, add_zero]
    split_ifs with hxa hxb
    · exact absurd (hxa.symm.trans hxb) hab
    all_goals linarith
  · simp only [examplePolicy, ht, dite_false, Fin.take_apply, ↓reduceIte, laterStep,
      PMF.ofFintype_apply]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs <;> nlinarith

-- For `ε > 0`, the answer made of `a` only is the only greedy answer for the policy of the
-- example.
private theorem eq_of_isGreedy_example {a b : V} (hab : a ≠ b) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε ≤ 1 / 2) (h1' : ε ≤ 1 / (Fintype.card V : ℝ)) {T : ℕ} {g : Fin T → V}
    (hg : IsGreedy (examplePolicy a b h0.le h1 h1') g) : g = fun _ ↦ a := by
  classical
  have hK : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  -- the first token is `a`
  have hfirst : ∀ t : Fin T, (t : ℕ) = 0 → g t = a := by
    intro t ht
    by_contra hne
    have h := hg t a
    rw [stepProb] at h
    simp only [examplePolicy, ht, dite_true, firstStep, PMF.ofFintype_apply] at h
    have h' := (ENNReal.ofReal_le_ofReal_iff (by split_ifs <;> linarith)).1 h
    simp only [↓reduceIte, hab, hne, add_zero, zero_add] at h'
    split_ifs at h' <;> linarith
  funext t
  by_cases ht : (t : ℕ) = 0
  · exact hfirst t ht
  · by_contra hne
    have h := hg t a
    have h0' : Fin.take (t : ℕ) t.isLt.le g ⟨0, Nat.pos_of_ne_zero ht⟩ = a := by
      rw [Fin.take_apply]
      exact hfirst _ rfl
    rw [stepProb] at h
    simp only [examplePolicy, ht, dite_false, h0', ↓reduceIte, laterStep,
      PMF.ofFintype_apply, hne, add_zero] at h
    have h' := (ENNReal.ofReal_le_ofReal_iff (by rw [sub_nonneg]; exact h1')).1 h
    nlinarith

end Example

/-- **With $K \ge 2$ tokens and answers of length $T \ge 1$, the factor $K^{T-1}$ is attained, and
approached when the greedy answer is unique.** Let $V$ be a finite set of $K \ge 1$ tokens and $T$ a
length. An autoregressive policy $\pi$ gives, for every step $t < T$ and every sequence $h$ of the
$t$ tokens before it, a probability law $\pi(\cdot \mid h)$ on the next token; an answer $y$, a
sequence of $T$ tokens $y_0, \dots, y_{T-1}$, has the probability $\pi(y) = \prod_{t < T} \pi(y_t
\mid y_{<t})$, where $y_{<t}$ are the tokens before step $t$. An answer $g$ is greedy if at every
step its token has the largest probability after the tokens before it, ties being broken in any way:
$\pi(a \mid g_{<t}) \le \pi(g_t \mid g_{<t})$ for every token $a$ and every $t$. Let $K \ge 2$ and
$T \ge 1$. Then:

1. there are a policy, a greedy answer $g$ and an answer $y$ with $\pi(y) = 1/2$ and
   $\pi(y) = K^{T-1}\, \pi(g)$;
2. for every $c < K^{T-1}$ there are a policy with exactly one greedy answer $g$ and an answer $y$
   with $\pi(y) > c\, \pi(g)$.

Source: derived here. -/
theorem exists_seqLaw_eq_pow_mul (V : Type*) [Fintype V] (hV : 1 < Fintype.card V) {T : ℕ}
    (hT : 1 ≤ T) :
    (∃ (π : (t : ℕ) → (Fin t → V) → PMF V) (g y : Fin T → V), IsGreedy π g ∧
      seqLaw π T y = 2⁻¹ ∧ seqLaw π T y = (Fintype.card V : ℝ≥0∞) ^ (T - 1) * seqLaw π T g) ∧
    ∀ c : ℝ≥0∞, c < (Fintype.card V : ℝ≥0∞) ^ (T - 1) →
      ∃ (π : (t : ℕ) → (Fin t → V) → PMF V) (g y : Fin T → V), IsGreedy π g ∧
        (∀ g', IsGreedy π g' → g' = g) ∧ c * seqLaw π T g < seqLaw π T y := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hV
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set K : ℝ := (Fintype.card V : ℝ) with hKdef
  have hK2 : (2 : ℝ) ≤ K := by rw [hKdef]; exact_mod_cast hV
  have hK : 0 < K := by linarith
  have hKinv : 1 / K ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hK2
  have hKn : ((Fintype.card V : ℝ≥0∞) ^ n) = ENNReal.ofReal (K ^ n) := by
    rw [ENNReal.ofReal_pow hK.le, hKdef, ENNReal.ofReal_natCast]
  refine ⟨?_, fun c hc ↦ ?_⟩
  · -- with `ε = 0` the bound is attained
    have h1 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h1' : (0 : ℝ) ≤ 1 / K := by positivity
    obtain ⟨hga, hyb⟩ := seqLaw_example hab le_rfl h1 h1' n
    refine ⟨examplePolicy a b le_rfl h1 h1', fun _ ↦ a, fun _ ↦ b,
      isGreedy_example hab le_rfl h1 h1' _, ?_, ?_⟩
    · rw [hyb, sub_zero, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    · rw [hyb, hga, hKn, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [sub_zero, mul_zero, add_zero]
      rw [mul_left_comm, ← mul_pow, mul_one_div_cancel hK.ne', one_pow, mul_one]
  · -- with a small `ε > 0` the greedy answer is unique and the bound is approached
    have hctop : c ≠ ⊤ := ne_top_of_lt hc
    set r := c.toReal with hr
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    have hrK : r < K ^ n := by
      have := (ENNReal.toReal_lt_toReal hctop (by rw [hKn]; exact ENNReal.ofReal_ne_top)).2 hc
      rwa [hKn, ENNReal.toReal_ofReal (by positivity)] at this
    set F : ℝ → ℝ := fun ε ↦ (1 / 2 - ε) - r * ((1 / 2 + ε) * (1 / K - ε + K * ε) ^ n) with hF
    have hFc : Continuous F := by fun_prop
    have hF0 : 0 < F 0 := by
      have h1 : r * (1 / K) ^ n < 1 := by
        calc r * (1 / K) ^ n < K ^ n * (1 / K) ^ n :=
              mul_lt_mul_of_pos_right hrK (by positivity)
          _ = 1 := by rw [← mul_pow]; field_simp; simp
      simp only [hF, sub_zero, add_zero, mul_zero]
      nlinarith
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < F ε ∧ ε ∈ Set.Ioo 0 (1 / K) :=
      (((hFc.tendsto 0).eventually (lt_mem_nhds hF0)).filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsGT (by positivity))
    obtain ⟨ε, hFε, hε0, hε1⟩ := hev.exists
    have h1 : ε ≤ 1 / 2 := hε1.le.trans hKinv
    obtain ⟨hga, hyb⟩ := seqLaw_example hab hε0.le h1 hε1.le n
    refine ⟨examplePolicy a b hε0.le h1 hε1.le, fun _ ↦ a, fun _ ↦ b,
      isGreedy_example hab hε0.le h1 hε1.le _, fun g' hg' ↦ eq_of_isGreedy_example hab hε0 h1
        hε1.le hg', ?_⟩
    rw [hga, hyb, ← ENNReal.ofReal_toReal hctop, ← hr, ← ENNReal.ofReal_mul hr0,
      ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    simp only [hF] at hFε
    linarith

-- Two answers that agree before step `t` have the same prefix at every step `s ≤ t`.
private theorem take_eq_of_lt {T : ℕ} {y g : Fin T → V} {t : Fin T} (h : ∀ s < t, y s = g s)
    {s : Fin T} (hs : s ≤ t) : Fin.take s s.isLt.le y = Fin.take s s.isLt.le g := by
  funext i
  simp only [Fin.take_apply]
  exact h _ (lt_of_lt_of_le (Fin.mk_lt_mk.2 (lt_of_lt_of_le i.isLt (le_refl _))) hs)

/-- **If every step $t$ of an answer of length $T$ has $1 - m_t \le m_t \cdots m_{T-1}$, where $m_t$
is the probability of its token of step $t$ after the tokens before it, the answer is greedy and a
most likely one.** Let $V$ be a set of tokens, finite or not, and $T$ a length. An autoregressive
policy $\pi$ gives, for every step $t < T$ and every sequence $h$ of the $t$ tokens before it, a
probability law $\pi(\cdot \mid h)$ on the next token; an answer $y$, a sequence of $T$ tokens $y_0,
\dots, y_{T-1}$, has the probability $\pi(y) = \prod_{t < T} \pi(y_t \mid y_{<t})$, where $y_{<t}$
are the tokens before step $t$. An answer $g$ is greedy if at every step its token has the largest
probability after the tokens before it, ties being broken in any way: $\pi(a \mid g_{<t}) \le
\pi(g_t \mid g_{<t})$ for every token $a$ and every $t$. For an answer $g$, let $m_t = \pi(g_t \mid
g_{<t})$. Then:

1. if $1 - m_t \le m_t m_{t+1} \cdots m_{T-1}$ for every step $t$, then $g$ is greedy and
   $\pi(y) \le \pi(g)$ for every answer $y$;
2. if $m_t \ge m$ for every step $t$, where $m \ge 0$ and $m^T \ge 1 - m$, then the condition of
   item 1 holds.

So a greedy answer is a most likely one, for instance, when every greedy step has probability at
least $m$, where $m \ge 0$ and $m^T \ge 1 - m$.

Source: derived here. -/
theorem isGreedy_and_seqLaw_le (π : (t : ℕ) → (Fin t → V) → PMF V) {T : ℕ} (g : Fin T → V) :
    ((∀ t, 1 - stepProb π g t ≤ ∏ s ∈ Finset.Ici t, stepProb π g s) →
      IsGreedy π g ∧ ∀ y, seqLaw π T y ≤ seqLaw π T g) ∧
    ∀ m : ℝ≥0∞, (∀ t, m ≤ stepProb π g t) → 1 - m ≤ m ^ T →
      ∀ t, 1 - stepProb π g t ≤ ∏ s ∈ Finset.Ici t, stepProb π g s := by
  classical
  have hle : ∀ t, stepProb π g t ≤ 1 := fun t ↦ PMF.coe_le_one _ _
  refine ⟨fun hc ↦ ⟨fun t a ↦ ?_, fun y ↦ ?_⟩, fun m hm hmT t ↦ ?_⟩
  · -- the condition gives `1 - m_t ≤ m_t`
    by_cases ha : a = g t
    · rw [ha]
      rfl
    · have h1 := le_one_sub_of_ne (π t (Fin.take t t.isLt.le g)) ha
      have h2 := (hc t).trans (prod_le_of_mem hle (Finset.mem_Ici.2 le_rfl))
      exact h1.trans h2
  · by_cases hyg : y = g
    · rw [hyg]
    -- the first step where `y` leaves `g`
    have hne : (Finset.univ.filter fun s ↦ y s ≠ g s).Nonempty := by
      by_contra h
      apply hyg
      funext s
      by_contra hs
      exact h ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩⟩
    set t := (Finset.univ.filter fun s ↦ y s ≠ g s).min' hne with ht
    have hyt : y t ≠ g t := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    have hbefore : ∀ s < t, y s = g s := fun s hs ↦ by
      by_contra h
      exact absurd (Finset.min'_le _ s (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
        (not_le.2 hs)
    rw [seqLaw_apply, seqLaw_apply, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun s ↦ s < t), ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s ↦ s < t)
          (f := fun s : Fin T ↦ π s (Fin.take s s.isLt.le g) (g s))]
    have hIci : (Finset.univ.filter fun s : Fin T ↦ ¬s < t) = Finset.Ici t := by
      ext s
      simp
    -- before `t` the factors agree
    have hfront : ∏ s ∈ Finset.univ.filter (fun s ↦ s < t), π s (Fin.take s s.isLt.le y) (y s) =
        ∏ s ∈ Finset.univ.filter (fun s ↦ s < t), π s (Fin.take s s.isLt.le g) (g s) :=
      Finset.prod_congr rfl fun s hs ↦ by
        have hs' := (Finset.mem_filter.1 hs).2
        rw [take_eq_of_lt hbefore hs'.le, hbefore s hs']
    -- from `t` on, the factors of `y` give at most `1 - m_t`
    have hback : ∏ s ∈ Finset.univ.filter (fun s ↦ ¬s < t), π s (Fin.take s s.isLt.le y) (y s) ≤
        1 - stepProb π g t := by
      rw [hIci]
      refine (prod_le_of_mem (fun s ↦ PMF.coe_le_one _ _) (Finset.mem_Ici.2 le_rfl)).trans ?_
      rw [take_eq_of_lt hbefore le_rfl]
      exact le_one_sub_of_ne _ hyt
    rw [hfront, hIci]
    rw [hIci] at hback
    exact mul_le_mul_right (hback.trans (hc t)) _
  · -- the corollary: `1 - m_t ≤ 1 - m ≤ m^T ≤ m^{T - t} ≤ m_t ⋯ m_{T-1}`
    have hm1 : m ≤ 1 := (hm t).trans (hle t)
    calc 1 - stepProb π g t ≤ 1 - m := tsub_le_tsub_left (hm t) 1
      _ ≤ m ^ T := hmT
      _ ≤ m ^ (Finset.Ici t).card := pow_le_pow_of_le_one bot_le hm1
          ((Finset.card_le_univ _).trans (by rw [Fintype.card_fin]))
      _ ≤ ∏ s ∈ Finset.Ici t, stepProb π g s := Finset.pow_card_le_prod _ _ _ fun s _ ↦ hm s

end Cslib.MachineLearning.GreedyDecoding
