/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GumbelTopOrder

/-!
# Distinct draws cover the right answers at least as well as independent draws

A model gives nonnegative weights $w_j$ of total $W > 0$ to finitely many answers, and a set $R$ of
them is right. Drawing $k$ answers independently with probabilities $w_j/W$ misses every right
answer with probability $(1 - w(R)/W)^k$. Drawing $k$ distinct answers, each draw choosing among the
answers not drawn yet with probabilities proportional to their weights (`drawProb` of
`GumbelTopOrder`, the law of the $k$ largest scores with Gumbel noise), misses them with probability
at most $(1 - w(R)/W)^k$, and strictly less when $k \ge 2$ and $0 < w(R) < W$: removing a wrong
answer can only raise the share of the right ones.

* `sum_prod_miss`: $k$ independent draws with the weights $w$ miss $R$ with probability
  $(1 - w(R)/W)^k$.
* `sum_drawProb_miss_le`: for nonnegative weights, $k$ draws without replacement miss $R$ with
  probability at most that of $k$ independent draws with the same weights.
* `sum_drawProb_miss_lt`: for nonnegative weights, $k \ge 2$ and $0 < w(R) < W$, strictly less.

**Reading.** With a wrong answer of weight $9/10$ and a right one of weight $1/10$, two distinct
draws find the right answer with probability $1$, while two independent draws miss it with
probability $81/100$; with ten answers of weight $1/10$, one of them right, five distinct draws miss
it with probability less than $(9/10)^5$ (tests).

## References

* W. Kool, H. van Hoof and M. Welling, *Stochastic Beams and Where to Find Them: The Gumbel-Top-k
  Trick for Sampling Sequences Without Replacement*, ICML, 2019.
-/

@[expose] public section

namespace Cslib.MachineLearning.DistinctDrawsCoverage

open Finset Cslib.Crypto.Privacy Cslib.MachineLearning.GumbelTopOrder

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- **Independent draws with the weights $w$ miss $R$ with probability $(1 - w(R)/W)^k$.** For a
finite set of answers with real weights $w_j$ of total $W$, a set $R$ of answers and
$k \in \mathbb{N}$, the sum over the sequences $(s_1, \dots, s_k)$ of answers outside $R$ of
$\prod_m w_{s_m}/W$ is $((W - w(R))/W)^k$; for nonnegative weights and $W > 0$ it is the probability
that $k$ independent draws with probabilities $w_j/W$ miss $R$.

Source: derived here. -/
theorem sum_prod_miss (w : K → ℝ) (R : Finset K) (k : ℕ) :
    ∑ s ∈ univ.filter (fun s : Fin k → K => ∀ m, s m ∉ R), ∏ m, w (s m) / ∑ j, w j =
      ((∑ j, w j - ∑ j ∈ R, w j) / ∑ j, w j) ^ k := by
  have hf : univ.filter (fun s : Fin k → K => ∀ m, s m ∉ R) = Fintype.piFinset fun _ => Rᶜ := by
    ext s; simp [Fintype.mem_piFinset]
  rw [hf, ← Finset.prod_univ_sum (fun _ => Rᶜ) (fun _ j => w j / ∑ j, w j), prod_const,
    card_univ, Fintype.card_fin, ← sum_div, ← sum_compl_add_sum R w, add_sub_cancel_right]


-- the probability that `k` draws without replacement from `A` miss `R`
private noncomputable def miss (w : K → ℝ) (R A : Finset K) (k : ℕ) : ℝ :=
  ∑ s : Fin k → K, if ∀ m, s m ∉ R then orderedDrawProb w A (List.ofFn s) else 0

-- the share of the wrong answers in `A`
private noncomputable def wrongShare (w : K → ℝ) (R A : Finset K) : ℝ :=
  (∑ j ∈ A.filter (· ∉ R), w j) / ∑ j ∈ A, w j

-- one draw, then `k` more from what is left
private theorem miss_succ (w : K → ℝ) (R A : Finset K) (k : ℕ) :
    miss w R A (k + 1) =
      ∑ r ∈ A.filter (· ∉ R), w r / (∑ j ∈ A, w j) * miss w R (A.erase r) k := by
  unfold miss
  rw [← (Fin.consEquiv fun _ => K).sum_comp, Fintype.sum_prod_type, ← univ_inter (A.filter _),
    ← sum_ite_mem]
  refine sum_congr rfl fun r _ => ?_
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.forall_fin_succ, orderedDrawProb_cons]
  by_cases hA : r ∈ A <;> by_cases hR : r ∈ R <;> simp [hA, hR, mul_sum]

-- no draw misses with probability one
private theorem miss_zero (w : K → ℝ) (R A : Finset K) : miss w R A 0 = 1 := by
  simp [miss, orderedDrawProb_nil]

omit [Fintype K] in
-- the share of the wrong answers is nonnegative
private theorem wrongShare_nonneg {w : K → ℝ} (hw : ∀ j, 0 ≤ w j) (R A : Finset K) :
    0 ≤ wrongShare w R A :=
  div_nonneg (sum_nonneg fun j _ => hw j) (sum_nonneg fun j _ => hw j)

omit [Fintype K] in
-- removing a wrong answer does not raise the share of the wrong answers, and lowers it when the
-- answer has positive weight and the right answers in `A` have positive weight
private theorem wrongShare_erase {w : K → ℝ} (hw : ∀ j, 0 ≤ w j) (R A : Finset K) {r : K}
    (hr : r ∈ A.filter (· ∉ R)) :
    wrongShare w R (A.erase r) ≤ wrongShare w R A ∧
      (0 < w r → ∑ j ∈ A.filter (· ∉ R), w j < ∑ j ∈ A, w j →
        wrongShare w R (A.erase r) < wrongShare w R A) := by
  have hrA : r ∈ A := (mem_filter.1 hr).1
  have ha : ∑ j ∈ (A.erase r).filter (· ∉ R), w j = ∑ j ∈ A.filter (· ∉ R), w j - w r := by
    rw [filter_erase, sum_erase_eq_sub hr]
  have hW : ∑ j ∈ A.erase r, w j = ∑ j ∈ A, w j - w r := sum_erase_eq_sub hrA
  have hx : w r ≤ ∑ j ∈ A.filter (· ∉ R), w j := single_le_sum (fun j _ => hw j) hr
  have haW : ∑ j ∈ A.filter (· ∉ R), w j ≤ ∑ j ∈ A, w j :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => hw j
  have h0 := hw r
  unfold wrongShare
  rw [ha, hW]
  set a := ∑ j ∈ A.filter (· ∉ R), w j
  set W := ∑ j ∈ A, w j
  constructor
  · rcases eq_or_lt_of_le (show 0 ≤ W - w r by linarith) with h | h
    · rw [← h, div_zero]; exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_div_iff₀ h (by linarith)]
      nlinarith
  · intro hpos hlt
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

-- `k` draws without replacement from `A` miss `R` with probability at most the `k`-th power of
-- the share of the wrong answers in `A`
private theorem miss_le {w : K → ℝ} (hw : ∀ j, 0 ≤ w j) (R : Finset K) :
    ∀ (k : ℕ) (A : Finset K), miss w R A k ≤ wrongShare w R A ^ k
  | 0, A => by rw [miss_zero, pow_zero]
  | k + 1, A => by
    rw [miss_succ, pow_succ]
    calc ∑ r ∈ A.filter (· ∉ R), w r / (∑ j ∈ A, w j) * miss w R (A.erase r) k
        ≤ ∑ r ∈ A.filter (· ∉ R), w r / (∑ j ∈ A, w j) * wrongShare w R A ^ k :=
          sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ((miss_le hw R k _).trans
            (pow_le_pow_left₀ (wrongShare_nonneg hw R _) (wrongShare_erase hw R A hr).1 k))
            (div_nonneg (hw r) (sum_nonneg fun j _ => hw j))
      _ = wrongShare w R A ^ k * wrongShare w R A := by
          rw [← sum_mul, ← sum_div, wrongShare, mul_comm]

-- the filtered sum of `drawProb` is `miss` on all answers
private theorem sum_drawProb_eq_miss (w : K → ℝ) (R : Finset K) (k : ℕ) :
    ∑ s ∈ univ.filter (fun s : Fin k → K => ∀ m, s m ∉ R), drawProb w (List.ofFn s) =
      miss w R univ k := by
  rw [sum_filter]; rfl

-- the share of the wrong answers among all answers
private theorem wrongShare_univ (w : K → ℝ) (R : Finset K) :
    wrongShare w R univ = (∑ j, w j - ∑ j ∈ R, w j) / ∑ j, w j := by
  have : univ.filter (· ∉ R) = Rᶜ := by ext; simp
  rw [wrongShare, this, ← sum_compl_add_sum R w, add_sub_cancel_right]

/-- **For nonnegative weights, $k$ successive draws without replacement, each in proportion to the
weights not yet drawn, miss $R$ with probability at most that of $k$ independent draws with the same
weights.** For a finite set of answers with nonnegative weights $w_j$ of total $W$, a set $R$ of
right answers and $k \in \mathbb{N}$, the sum of the probabilities of the sequences of $k$
successive draws outside $R$ is at most the sum of $\prod_m w_{s_m}/W$ over the same sequences,
which is $((W - w(R))/W)^k$. Beyond the number of answers of positive weight, the formula for the
successive draws divides by a sum $0$ and gives the longer sequences weight $0$, so the bound holds
for every $k$.

Source: derived here, for the draws of W. Kool, H. van Hoof and M. Welling, *Stochastic Beams and
Where to Find Them: The Gumbel-Top-k Trick for Sampling Sequences Without Replacement*, ICML, 2019,
in substance. -/
theorem sum_drawProb_miss_le {w : K → ℝ} (hw : ∀ j, 0 ≤ w j) (R : Finset K) (k : ℕ) :
    ∑ s ∈ univ.filter (fun s : Fin k → K => ∀ m, s m ∉ R), drawProb w (List.ofFn s) ≤
      ∑ s ∈ univ.filter (fun s : Fin k → K => ∀ m, s m ∉ R), ∏ m, w (s m) / ∑ j, w j := by
  rw [sum_drawProb_eq_miss, sum_prod_miss, ← wrongShare_univ]
  exact miss_le hw R k univ

/-- **For nonnegative weights, $k \ge 2$ and $0 < w(R) < W$, $k$ successive draws without
replacement, each in proportion to the weights not yet drawn, miss $R$ with probability strictly
less than $k$ independent draws with the same weights.** For a finite set of answers with
nonnegative weights $w_j$ of total $W$, a set $R$ of right answers with $0 < w(R) < W$, so that some
wrong answer has positive weight, and $k \ge 2$, the sum of the probabilities of the sequences of
$k$ successive draws outside $R$ is less than the sum of $\prod_m w_{s_m}/W$ over the same
sequences.

Source: derived here. -/
theorem sum_drawProb_miss_lt {w : K → ℝ} (hw : ∀ j, 0 ≤ w j) (R : Finset K) {k : ℕ}
    (hk : 2 ≤ k) (hR : 0 < ∑ j ∈ R, w j) (hRW : ∑ j ∈ R, w j < ∑ j, w j) :
    ∑ s ∈ univ.filter (fun s : Fin k → K => ∀ m, s m ∉ R), drawProb w (List.ofFn s) <
      ∑ s ∈ univ.filter (fun s : Fin k → K => ∀ m, s m ∉ R), ∏ m, w (s m) / ∑ j, w j := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [sum_drawProb_eq_miss, sum_prod_miss, ← wrongShare_univ, miss_succ, pow_succ]
  have hc : univ.filter (· ∉ R) = Rᶜ := by ext; simp
  have hWpos : 0 < ∑ j, w j := hR.trans hRW
  have hlt : ∑ j ∈ univ.filter (· ∉ R), w j < ∑ j, w j := by
    rw [hc, ← sum_compl_add_sum R w]; linarith
  have hpos : (0 : ℝ) < ∑ j ∈ univ.filter (· ∉ R), w j := by
    have := sum_compl_add_sum R w
    rw [hc]; linarith
  obtain ⟨r, hr, hr0⟩ := exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (g := w)
    (s := univ.filter (· ∉ R)) (by simpa using hpos)
  have hB := wrongShare_nonneg hw R (univ : Finset K)
  calc ∑ r ∈ univ.filter (· ∉ R), w r / (∑ j ∈ univ, w j) * miss w R (univ.erase r) k
      < ∑ r ∈ univ.filter (· ∉ R), w r / (∑ j ∈ univ, w j) * wrongShare w R univ ^ k := by
        refine sum_lt_sum (fun r' hr' => mul_le_mul_of_nonneg_left ((miss_le hw R k _).trans
          (pow_le_pow_left₀ (wrongShare_nonneg hw R _) (wrongShare_erase hw R univ hr').1 k))
          (div_nonneg (hw r') (sum_nonneg fun j _ => hw j))) ⟨r, hr, ?_⟩
        refine mul_lt_mul_of_pos_left ((miss_le hw R k _).trans_lt ?_) (div_pos hr0 hWpos)
        exact pow_lt_pow_left₀ ((wrongShare_erase hw R univ hr).2 hr0 hlt)
          (wrongShare_nonneg hw R _) (by omega)
    _ = wrongShare w R univ ^ k * wrongShare w R univ := by
        rw [← sum_mul, ← sum_div, wrongShare, mul_comm]

end Cslib.MachineLearning.DistinctDrawsCoverage
