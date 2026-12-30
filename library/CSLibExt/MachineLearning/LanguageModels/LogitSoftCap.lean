/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Discriminative.LogisticRegression
public import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds

/-!
# Logit soft-capping: bounded probabilities and a positive floor for the loss

A language model gives each of its $n$ tokens a logit $z_j$ and samples token $i$ with the softmax
probability $e^{z_i}/\sum_j e^{z_j}$. Soft-capping at $c > 0$ replaces each logit by
$c \tanh(z_j/c)$, which lies strictly between $-c$ and $c$. For $c > 0$ and $n \ge 2$ tokens, the
capped map is strictly increasing, so the order of the tokens does not change. Every softmax
probability of the capped logits lies strictly between $1/(1 + (n-1)e^{2c})$ and
$1/(1 + (n-1)e^{-2c})$, bounds approached and not attained. So the cross-entropy of every target
token stays above $\log(1 + (n-1)e^{-2c}) > 0$, its infimum over all logits. The gradient of the
capped loss is the plain gradient at the capped logits times $1 - \tanh^2(z_j/c)$ in each
coordinate.

* `cap`: the soft-capped logit $c \tanh(z/c)$.
* `strictMono_cap`: for $c > 0$ the cap is strictly increasing.
* `softmax_cap_mem`, `isLUB_softmax_cap`, `isGLB_softmax_cap`: for $c > 0$ and $n \ge 2$ tokens, the
  strict bounds on the probabilities, approached and not attained.
* `crossEntropy_cap`: for $c > 0$ and $n \ge 2$ tokens, the floor of the loss, its infimum and not
  attained.
* `hasFDerivAt_crossEntropy_cap`: for $c > 0$, the gradient of the capped loss.

**Reading.** For $n = 2$ tokens and $c = 1$ every probability lies strictly between $1/(1 + e^2)$
and $1/(1 + e^{-2})$, and the loss stays above $\log(1 + e^{-2})$ (tests).

## References

* I. Bello, H. Pham, Q. V. Le, M. Norouzi and S. Bengio, *Neural Combinatorial Optimization with
  Reinforcement Learning*, 2016.
* Gemma Team, *Gemma 2: Improving Open Language Models at a Practical Size*, 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels.LogitSoftCap

open Real Finset Cslib.MachineLearning.LogisticRegression

/-- **The soft-capped logit.** For real numbers $c$ and $z$, the value $c \tanh(z/c)$.

Source: I. Bello, H. Pham, Q. V. Le, M. Norouzi and S. Bengio, *Neural Combinatorial Optimization
with Reinforcement Learning*, 2016, and Gemma Team, *Gemma 2: Improving Open Language Models at a
Practical Size*, 2024, in substance. -/
noncomputable def cap (c z : ℝ) : ℝ := c * tanh (z / c)

/-- **For $c > 0$ the cap is strictly increasing.** For $c > 0$, the map $z \mapsto c \tanh(z/c)$ is
strictly increasing, so capping keeps the order of the logits.

Source: derived here. -/
theorem strictMono_cap {c : ℝ} (hc : 0 < c) : StrictMono (cap c) := fun _ _ hab =>
  mul_lt_mul_of_pos_left (strictMono_tanh (div_lt_div_of_pos_right hab hc)) hc

-- capped logits lie strictly between `-c` and `c`
private theorem cap_mem {c : ℝ} (hc : 0 < c) (z : ℝ) : -c < cap c z ∧ cap c z < c := by
  have h1 := neg_one_lt_tanh (z / c)
  have h2 := tanh_lt_one (z / c)
  constructor <;> unfold cap <;> nlinarith

-- the derivative of the cap
private theorem hasDerivAt_cap {c : ℝ} (hc : 0 < c) (z : ℝ) :
    HasDerivAt (cap c) (1 - tanh (z / c) ^ 2) z := by
  have h := ((hasDerivAt_tanh (z / c)).comp z ((hasDerivAt_id z).div_const c)).const_mul c
  have e : cap c = fun y => c * (tanh ∘ fun x => id x / c) y := by funext y; simp [cap]
  rw [e]
  convert h using 1
  field_simp

-- the cap tends to `c` at `+∞` and to `-c` at `-∞`
private theorem tendsto_cap {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (cap c) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun t => cap c (-t)) Filter.atTop (nhds (-c)) := by
  have h1 : Filter.Tendsto (fun t : ℝ => t / c) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const hc Filter.tendsto_id
  have h2 : Filter.Tendsto (fun t : ℝ => -t / c) Filter.atTop Filter.atBot :=
    Filter.Tendsto.atBot_div_const hc Filter.tendsto_neg_atTop_atBot
  refine ⟨?_, ?_⟩
  · have h := (tendsto_tanh_atTop.comp h1).const_mul c
    simp only [mul_one, Function.comp_def] at h
    exact h
  · have h := (tendsto_tanh_atBot.comp h2).const_mul c
    simp only [mul_neg, mul_one, Function.comp_def] at h
    exact h

variable {V : Type*} [Fintype V] [Nonempty V]


omit [Nonempty V] in
-- softmax bounds for logits strictly between `-c` and `c`
private theorem softmax_mem {c : ℝ} (hn : 2 ≤ Fintype.card V) (w : V → ℝ)
    (hw : ∀ j, -c < w j ∧ w j < c) (i : V) :
    1 / (1 + (Fintype.card V - 1) * exp (2 * c)) < softmax w i ∧
      softmax w i < 1 / (1 + (Fintype.card V - 1) * exp (-(2 * c))) := by
  let _ : DecidableEq V := (Fintype.equivFin V).decidableEq
  set S := ∑ j ∈ univ.erase i, exp (w j) with hS
  have hsplit : ∑ j, exp (w j) = exp (w i) + S := (add_sum_erase _ _ (mem_univ i)).symm
  have hcard : ((univ.erase i).card : ℝ) = Fintype.card V - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub (by omega), Nat.cast_one]
  have hne : (univ.erase i).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ i), card_univ]; omega
  have hk : (0 : ℝ) ≤ Fintype.card V - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  have hlo : (Fintype.card V - 1) * (exp (w i) * exp (-(2 * c))) < S := by
    rw [← exp_add, ← hcard, ← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty hne fun j _ => exp_lt_exp.2 (by linarith [hw i, hw j])
  have hhi : S < (Fintype.card V - 1) * (exp (w i) * exp (2 * c)) := by
    rw [← exp_add, ← hcard, ← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty hne fun j _ => exp_lt_exp.2 (by linarith [hw i, hw j])
  have he := exp_pos (w i)
  have h1 := exp_pos (2 * c)
  have h2 := exp_pos (-(2 * c))
  have hS0 : 0 ≤ S := sum_nonneg fun j _ => (exp_pos _).le
  rw [softmax, hsplit]
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

-- the softmax of logits equal to `a` at `i` and to `b` elsewhere
private theorem softmax_ite [DecidableEq V] (i : V) (a b : ℝ) :
    softmax (fun j => if j = i then a else b) i =
      exp a / (exp a + (Fintype.card V - 1) * exp b) := by
  rw [softmax, ite_eq_left rfl, ← add_sum_erase _ _ (mem_univ i), ite_eq_left rfl,
    sum_congr rfl (g := fun _ => exp b) fun j hj => by simp [ne_of_mem_erase hj], sum_const,
    card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

-- the limit of such softmax values
private theorem tendsto_softmax_ite [DecidableEq V] (hn : 2 ≤ Fintype.card V) (i : V)
    {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds a)) (hg : Filter.Tendsto g Filter.atTop (nhds b)) :
    Filter.Tendsto (fun t => softmax (fun j => if j = i then f t else g t) i) Filter.atTop
      (nhds (exp a / (exp a + (Fintype.card V - 1) * exp b))) := by
  have hk : (0 : ℝ) ≤ Fintype.card V - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  simp_rw [softmax_ite]
  have hA := (continuous_exp.tendsto a).comp hf
  have hB := (continuous_exp.tendsto b).comp hg
  exact hA.div (hA.add (hB.const_mul _)) (by positivity)

omit [Fintype V] [Nonempty V] in
-- the capped logits of `t` at `i` and `-t` elsewhere, or the reverse
private theorem cap_ite [DecidableEq V] (c : ℝ) (i : V) (t s : ℝ) :
    (fun j => cap c (if j = i then t else s)) = fun j => if j = i then cap c t else cap c s := by
  funext j; split_ifs <;> rfl

-- `e^c / (e^c + k e^{-c}) = 1 / (1 + k e^{-2c})`
private theorem exp_div_eq (c k : ℝ) (hk : 0 ≤ k) :
    exp c / (exp c + k * exp (-c)) = 1 / (1 + k * exp (-(2 * c))) := by
  have h : exp c * exp (-(2 * c)) = exp (-c) := by rw [← exp_add]; ring_nf
  have h1 := exp_pos c
  have h2 := exp_pos (-c)
  have h3 := exp_pos (-(2 * c))
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [← h]; ring

omit [Nonempty V] in
/-- **For $c > 0$ and $n \ge 2$ tokens, every probability of the capped logits lies strictly between
$1/(1 + (n-1)e^{2c})$ and $1/(1 + (n-1)e^{-2c})$.** For $c > 0$, a finite set of $n \ge 2$ tokens,
logits $z$ and a token $i$, the softmax probability of $i$ for the logits $c \tanh(z_j/c)$ lies
strictly between $1/(1 + (n-1)e^{2c})$ and $1/(1 + (n-1)e^{-2c})$.

Source: derived here. -/
theorem softmax_cap_mem {c : ℝ} (hc : 0 < c) (hn : 2 ≤ Fintype.card V) (z : V → ℝ) (i : V) :
    1 / (1 + (Fintype.card V - 1) * exp (2 * c)) < softmax (fun j => cap c (z j)) i ∧
      softmax (fun j => cap c (z j)) i < 1 / (1 + (Fintype.card V - 1) * exp (-(2 * c))) := by
  exact softmax_mem hn _ (fun j => cap_mem hc (z j)) i

/-- **For $c > 0$ and $n \ge 2$ tokens, the largest probability of a token after capping is
$1/(1 + (n-1)e^{-2c})$, approached and not attained.** For $c > 0$, a finite set of $n \ge 2$ tokens
and a token $i$, the least upper bound over all logits $z$ of the softmax probability of $i$ for the
logits $c \tanh(z_j/c)$ is $1/(1 + (n-1)e^{-2c})$; since every such probability is strictly smaller,
it is approached and not attained.

Source: derived here. -/
theorem isLUB_softmax_cap {c : ℝ} (hc : 0 < c) (hn : 2 ≤ Fintype.card V) (i : V) :
    IsLUB (Set.range fun z : V → ℝ => softmax (fun j => cap c (z j)) i)
      (1 / (1 + (Fintype.card V - 1) * exp (-(2 * c)))) := by
  let _ : DecidableEq V := (Fintype.equivFin V).decidableEq
  refine ⟨fun x ⟨z, hz⟩ => hz ▸ (softmax_cap_mem hc hn z i).2.le, fun b hb => ?_⟩
  have hlim := tendsto_softmax_ite hn i (tendsto_cap hc).1 (tendsto_cap hc).2
  have hk : (0 : ℝ) ≤ Fintype.card V - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  rw [exp_div_eq c _ hk] at hlim
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun t => hb ⟨fun j => if j = i then t
    else -t, ?_⟩)
  simp only [cap_ite]

/-- **For $c > 0$ and $n \ge 2$ tokens, the smallest probability of a token after capping is
$1/(1 + (n-1)e^{2c})$, approached and not attained.** For $c > 0$, a finite set of $n \ge 2$ tokens
and a token $i$, the greatest lower bound over all logits $z$ of the softmax probability of $i$ for
the logits $c \tanh(z_j/c)$ is $1/(1 + (n-1)e^{2c})$; since every such probability is strictly
larger, it is approached and not attained.

Source: derived here. -/
theorem isGLB_softmax_cap {c : ℝ} (hc : 0 < c) (hn : 2 ≤ Fintype.card V) (i : V) :
    IsGLB (Set.range fun z : V → ℝ => softmax (fun j => cap c (z j)) i)
      (1 / (1 + (Fintype.card V - 1) * exp (2 * c))) := by
  let _ : DecidableEq V := (Fintype.equivFin V).decidableEq
  refine ⟨fun x ⟨z, hz⟩ => hz ▸ (softmax_cap_mem hc hn z i).1.le, fun b hb => ?_⟩
  have h2 : Filter.Tendsto (fun t => cap c (-t)) Filter.atTop (nhds (-c)) := (tendsto_cap hc).2
  have hlim := tendsto_softmax_ite hn i h2 (tendsto_cap hc).1
  have hk : (0 : ℝ) ≤ Fintype.card V - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  have e := exp_div_eq (-c) _ hk
  rw [neg_neg, mul_neg, neg_neg] at e
  rw [e] at hlim
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun t => hb ⟨fun j => if j = i then -t
    else t, ?_⟩)
  simp only [cap_ite]

/-- **For $c > 0$ and $n \ge 2$ tokens, the cross-entropy of the capped logits stays above
$\log(1 + (n-1)e^{-2c})$, its infimum, which is not attained.** For $c > 0$, a finite set of
$n \ge 2$ tokens and a target token $y$, the cross-entropy $\log \sum_j e^{w_j} - w_y$ of the logits
$w_j = c \tanh(z_j/c)$ is larger than $\log(1 + (n-1)e^{-2c})$ for all logits $z$, and this value is
its greatest lower bound over all logits.

Source: derived here; the floor is a consequence of the bounded logits of Gemma Team, *Gemma 2:
Improving Open Language Models at a Practical Size*, 2024, in substance. -/
theorem crossEntropy_cap {c : ℝ} (hc : 0 < c) (hn : 2 ≤ Fintype.card V) (y : V) :
    (∀ z : V → ℝ, log (1 + (Fintype.card V - 1) * exp (-(2 * c))) <
      crossEntropy y (fun j => cap c (z j))) ∧
    IsGLB (Set.range fun z : V → ℝ => crossEntropy y (fun j => cap c (z j)))
      (log (1 + (Fintype.card V - 1) * exp (-(2 * c)))) := by
  let _ : DecidableEq V := (Fintype.equivFin V).decidableEq
  have hk : (0 : ℝ) ≤ Fintype.card V - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  have hB : 0 < 1 + (Fintype.card V - 1) * exp (-(2 * c)) := by positivity
  have hlog : -log (1 / (1 + (Fintype.card V - 1) * exp (-(2 * c)))) =
      log (1 + (Fintype.card V - 1) * exp (-(2 * c))) := by
    rw [one_div, log_inv, neg_neg]
  refine ⟨fun z => ?_, fun x ⟨z, hz⟩ => ?_, fun b hb => ?_⟩
  · rw [crossEntropy_eq_neg_log_softmax, ← hlog, neg_lt_neg_iff]
    exact log_lt_log (softmax_pos _ _) (softmax_cap_mem hc hn z y).2
  · rw [← hz]
    dsimp only
    rw [crossEntropy_eq_neg_log_softmax, ← hlog, neg_le_neg_iff]
    exact log_le_log (softmax_pos _ _) (softmax_cap_mem hc hn z y).2.le
  · have hlim := tendsto_softmax_ite hn y (tendsto_cap hc).1 (tendsto_cap hc).2
    rw [exp_div_eq c _ hk] at hlim
    have hlim' := ((continuousAt_log (one_div_pos.2 hB).ne').tendsto.comp hlim).neg
    rw [hlog] at hlim'
    refine ge_of_tendsto hlim' (Filter.Eventually.of_forall fun t => ?_)
    have := hb ⟨fun j => if j = y then t else -t, rfl⟩
    simp only [cap_ite, crossEntropy_eq_neg_log_softmax] at this
    exact this

/-- **For $c > 0$, the gradient of the cross-entropy of the capped logits is the plain gradient
times $1 - \tanh^2(z_j/c)$.** For $c > 0$, a finite set of tokens, a target token $y$ and logits
$z$, the cross-entropy of the logits $c \tanh(u_j/c)$, as a function of $u$, has at $z$ the
derivative $v \mapsto \sum_j (p_j - [j = y])(1 - \tanh^2(z_j/c)) v_j$, where $p$ is the softmax of
the capped logits.

Source: derived here. -/
theorem hasFDerivAt_crossEntropy_cap [DecidableEq V] {c : ℝ} (hc : 0 < c) (y : V) (z : V → ℝ) :
    HasFDerivAt (fun u : V → ℝ => crossEntropy y (fun j => cap c (u j)))
      (dotL ((softmax (fun j => cap c (z j)) - Pi.single y 1) * fun j => 1 - tanh (z j / c) ^ 2))
      z := by
  set d : V → ℝ := fun j => 1 - tanh (z j / c) ^ 2
  -- the derivative of the capped logits is diagonal
  have hD : HasFDerivAt (fun u : V → ℝ => fun j => cap c (u j))
      (ContinuousLinearMap.pi fun j => d j • (ContinuousLinearMap.proj j : (V → ℝ) →L[ℝ] ℝ)) z := by
    rw [hasFDerivAt_pi]
    intro j
    have h := (hasDerivAt_cap hc (z j)).comp_hasFDerivAt z
      (ContinuousLinearMap.proj j : (V → ℝ) →L[ℝ] ℝ).hasFDerivAt
    convert h using 1
    ext v
    simp
  refine ((hasFDerivAt_crossEntropy y (fun j => cap c (z j))).comp z hD).congr_fderiv ?_
  ext v
  simp only [dotL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    dotProduct, Pi.mul_apply]
  exact sum_congr rfl fun j _ => by ring

end Cslib.MachineLearning.LanguageModels.LogitSoftCap
