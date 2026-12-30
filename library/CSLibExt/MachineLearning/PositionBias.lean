/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Fin.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# For e ≥ 0, relevances in [m, M] and e_{k+1} M ≤ e_k m, every order is stable for the rates e_k r_i

$K$ items are shown in $K$ slots. In the position-based click model, a user examines slot $k$ with
probability $e_k$ and clicks the item $i$ shown there with probability $r_i$, so the expected
click-through rate of item $i$ at slot $k$ is $e_k r_i$. An order $\sigma$ (item $\sigma(k)$ at slot
$k$) is stable when its expected click-through rates do not increase down the slots: no item has a
strictly larger expected click-through rate than an item shown above it. The statements take real
examination weights $e_k$ and real relevances $r_i$, with the signs stated in each, and the rates
$e_k r_i$; these are the probabilities and the expected click-through rates of the model when $e_k$
and $r_i$ lie in $[0, 1]$. Everything is stated for these rates: there is no sampling, and nobody
learns or explores.

* `antitone_of_step_le`: if every relevance lies in $[m, M]$ and $e_{k+1} M \le e_k m$ for
  consecutive slots, with weights $e \ge 0$, then every order is stable.
* `two_items`: for two items with relevances $r_A \ge r_B \ge 0$ and weights $e_1 \ge e_2 \ge 0$,
  the order with $A$ first is stable, and the order with $B$ first is stable if and only if
  $e_2 r_A \le e_1 r_B$.
* `stable_div_iff`: for positive examination weights, an order is stable for the rates divided by
  $e_k$ if and only if it sorts the relevances in nonincreasing order; for distinct relevances
  exactly one order does.
* `sum_le_sum_of_antitone`: for nonincreasing examination weights, the weighted sum
  $\sum_k e_k r_{\sigma(k)}$, the expected number of clicks for probabilities, is largest for an
  order that sorts the relevances in nonincreasing order.

**Reading.** With $e_k = 1/k$ on $10$ slots and relevances in $[9/10, 1]$, all $10! = 3628800$
orders are stable, the reverse of the best one included. The order that shows an item of relevance
$1/2$ above one of relevance $9/10$ is stable exactly when $e_2 \le (5/9) e_1$; for $e = (1, 1/2)$
it has $19/20$ expected clicks against $23/20$ for the other order, and it is not stable for the
corrected rates (tests).

## References

* N. Craswell, O. Zoeter, M. Taylor and B. Ramsey, *An Experimental Comparison of Click
  Position-Bias Models*, ACM International Conference on Web Search and Data Mining (WSDM), 2008.
* T. Joachims, A. Swaminathan and T. Schnabel, *Unbiased Learning-to-Rank with Biased Feedback*, ACM
  International Conference on Web Search and Data Mining (WSDM), 2017.
* J. Cho and S. Roy, *Impact of Search Engines on Page Popularity*, International World Wide Web
  Conference (WWW), 2004.
-/

@[expose] public section

namespace Cslib.MachineLearning.PositionBias

open Finset

-- Along consecutive slots, `e_l M ≤ e_k m` for every pair of slots `k < l`.
private theorem step_le_of_lt {K : ℕ} {e : Fin K → ℝ} {m M : ℝ} (he : ∀ k, 0 ≤ e k)
    (hmM : m ≤ M) (hstep : ∀ k l : Fin K, l.val = k.val + 1 → e l * M ≤ e k * m) :
    ∀ d : ℕ, ∀ k l : Fin K, l.val = k.val + d + 1 → e l * M ≤ e k * m := by
  intro d
  induction d with
  | zero => intro k l hkl; exact hstep k l (by omega)
  | succ d ih =>
    intro k l hkl
    have hj : k.val + d + 1 < K := by omega
    set j : Fin K := ⟨k.val + d + 1, hj⟩
    have h1 := hstep j l (by simp [j]; omega)
    have h2 := ih k j rfl
    have h3 : e j * m ≤ e j * M := mul_le_mul_of_nonneg_left hmM (he j)
    linarith

/-- **If every relevance lies in $[m, M]$ and $e_{k+1} M \le e_k m$ for consecutive slots, with
examination weights $e \ge 0$, then every order is stable.** Let $K$ slots have examination weights
$e_k \ge 0$, let $K$ items have relevances $r_i$ with $m \le r_i \le M$, and suppose
$e_{k+1} M \le e_k m$ for every slot $k + 1 < K$. Then for every order $\sigma$, the rates
$e_k r_{\sigma(k)}$ do not increase with $k$.

Source: the position-based click model is that of N. Craswell, O. Zoeter, M. Taylor and B. Ramsey,
*An Experimental Comparison of Click Position-Bias Models*, ACM International Conference on Web
Search and Data Mining (WSDM), 2008; that ranking by popularity keeps the items that are already on
top is discussed in J. Cho and S. Roy, *Impact of Search Engines on Page Popularity*, International
World Wide Web Conference (WWW), 2004. Derived here: the condition on the weights. -/
theorem antitone_of_step_le {K : ℕ} {e r : Fin K → ℝ} {m M : ℝ} (he : ∀ k, 0 ≤ e k)
    (hr : ∀ j, m ≤ r j ∧ r j ≤ M)
    (hstep : ∀ k l : Fin K, l.val = k.val + 1 → e l * M ≤ e k * m) (σ : Equiv.Perm (Fin K)) :
    Antitone fun k => e k * r (σ k) := by
  intro k l hkl
  rcases hkl.lt_or_eq with hlt | rfl
  · have hmM : m ≤ M := (hr k).1.trans (hr k).2
    have h := step_le_of_lt he hmM hstep (l.val - k.val - 1) k l (by
      have : k.val < l.val := hlt
      omega)
    have h1 : e l * r (σ l) ≤ e l * M := mul_le_mul_of_nonneg_left (hr _).2 (he l)
    have h2 : e k * m ≤ e k * r (σ k) := mul_le_mul_of_nonneg_left (hr _).1 (he k)
    simp only
    linarith
  · exact le_rfl

/-- **For two items with relevances $r_A \ge r_B \ge 0$ and examination weights $e_1 \ge e_2 \ge 0$,
the order with $A$ first is stable, and the order with $B$ first is stable if and only if
$e_2 r_A \le e_1 r_B$.** Let two slots have examination weights $e_1 \ge e_2 \ge 0$ and two items
$A$ and $B$ have relevances $r_A \ge r_B \ge 0$. The rates do not increase down the slots for the
order $(A, B)$, and they do not increase for the order $(B, A)$ if and only if
$e_2 r_A \le e_1 r_B$.

Source: for the position-based click model of N. Craswell, O. Zoeter, M. Taylor and B. Ramsey, *An
Experimental Comparison of Click Position-Bias Models*, ACM International Conference on Web Search
and Data Mining (WSDM), 2008; derived here. -/
theorem two_items {e r : Fin 2 → ℝ} (he1 : 0 ≤ e 1) (he : e 1 ≤ e 0) (hr1 : 0 ≤ r 1)
    (hr : r 1 ≤ r 0) :
    Antitone (fun k => e k * r k) ∧
    (Antitone (fun k => e k * r (Equiv.swap 0 1 k)) ↔ e 1 * r 0 ≤ e 0 * r 1) := by
  refine ⟨Fin.antitone_iff_succ_le.2 fun j => ?_, ?_⟩
  · fin_cases j
    change e 1 * r 1 ≤ e 0 * r 0
    have : 0 ≤ r 0 := hr1.trans hr
    nlinarith
  · rw [Fin.antitone_iff_succ_le]
    constructor
    · intro h
      simpa using h 0
    · intro h j
      fin_cases j
      simpa using h

/-- **For positive examination weights, an order is stable for the rates divided by the examination
weights if and only if it sorts the relevances in nonincreasing order; for distinct relevances
exactly one order is.** Let $K$ slots have examination weights $e_k > 0$ and $K$ items have
relevances $r_i$. For an order $\sigma$, the corrected rates $e_k r_{\sigma(k)} / e_k$ do not
increase with $k$ if and only if $r_{\sigma(k)}$ does not increase with $k$; and if the relevances
are distinct, exactly one order $\sigma$ has $r_{\sigma(k)}$ nonincreasing in $k$.

Source: the correction by the examination probabilities is that of T. Joachims, A. Swaminathan and
T. Schnabel, *Unbiased Learning-to-Rank with Biased Feedback*, ACM International Conference on Web
Search and Data Mining (WSDM), 2017, in substance; derived here. -/
theorem stable_div_iff {K : ℕ} {e r : Fin K → ℝ} (he : ∀ k, 0 < e k) :
    (∀ σ : Equiv.Perm (Fin K),
      Antitone (fun k => e k * r (σ k) / e k) ↔ Antitone (fun k => r (σ k))) ∧
    (Function.Injective r → ∃! σ : Equiv.Perm (Fin K), Antitone (fun k => r (σ k))) := by
  refine ⟨fun σ => ?_, fun hinj => ?_⟩
  · have : (fun k => e k * r (σ k) / e k) = fun k => r (σ k) := by
      funext k
      field_simp [(he k).ne']
    rw [this]
  · -- sorting the relevances in nonincreasing order
    set f : Fin K → ℝᵒᵈ := fun j => OrderDual.toDual (r j)
    refine ⟨Tuple.sort f, ?_, fun τ hτ => ?_⟩
    · exact Tuple.monotone_sort f
    · have h1 : Monotone (f ∘ τ) := hτ
      have h2 := Tuple.unique_monotone h1 (Tuple.monotone_sort f)
      have hf : Function.Injective f := fun a b h => hinj (OrderDual.toDual.injective h)
      exact Equiv.ext fun k => hf (congrFun h2 k)

/-- **For nonincreasing examination weights, the weighted sum $\sum_k e_k r_{\sigma(k)}$ is largest
for an order that sorts the relevances in nonincreasing order.** Let $K$ slots have real examination
weights $e_k$, nonincreasing in $k$, and let $\tau$ be an order with $r_{\tau(k)}$ nonincreasing in
$k$. Then $\sum_k e_k r_{\sigma(k)} \le \sum_k e_k r_{\tau(k)}$ for every order $\sigma$. For
probabilities, this sum is the expected number of clicks.

Source: a case of the rearrangement inequality, as Mathlib states it. -/
theorem sum_le_sum_of_antitone {K : ℕ} {e r : Fin K → ℝ} (he : Antitone e)
    {τ : Equiv.Perm (Fin K)} (hτ : Antitone (fun k => r (τ k))) (σ : Equiv.Perm (Fin K)) :
    ∑ k, e k * r (σ k) ≤ ∑ k, e k * r (τ k) := by
  have h := (he.monovary hτ).sum_mul_comp_perm_le_sum_mul (σ := σ.trans τ.symm)
  simpa using h

end Cslib.MachineLearning.PositionBias
