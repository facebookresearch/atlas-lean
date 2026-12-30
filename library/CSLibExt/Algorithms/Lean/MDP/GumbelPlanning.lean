/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GumbelLogitChoice
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Planning over sampled actions with Gumbel noise

A planner draws independent standard Gumbel variables `G a`, keeps every action with fewer than `k`
strictly higher scores `ℓ a + G a`, and chooses among them an action that maximizes `ℓ a + G a + φ
(q a)`, for logits `ℓ`, action values `q` and a nondecreasing `φ`. Almost surely, keeping one more
action never lowers the value of the chosen action (`value_le_of_topSet`), and the chosen action has
the law of the prior policy `softmax ℓ` for `k = 1` and the law of `softmax (ℓ + φ ∘ q)` when all
the actions are kept (`gumbelPlanning`). So the mean value under `q` does not decrease with `k`; it
goes from the mean value of `softmax ℓ` to that of `softmax (ℓ + φ ∘ q)`.

The comparison of the action chosen among one kept action with the action chosen among more, for the
same Gumbel draw, the lower bound by the mean value of `softmax ℓ` and the law of the action chosen
for `k = 1` are in the work of Danihelka, Guez, Schrittwieser and Silver cited below (not read;
unverified). Derived here: the comparison for every pair of numbers of kept actions, the upper
bound, and the condition that `φ` be only nondecreasing.

## Results

* `value_le_of_topSet`: the pathwise monotonicity, for any scores.
* `gumbelPlanning`: the laws at both ends and the monotonicity of the mean values.

## Implementation notes

`topSet s k` is the set of the actions with fewer than `k` actions of larger score. The chosen
actions are any almost surely well-defined random actions with the maximality property; almost
surely the scores, and the perturbed values, are pairwise distinct, which is derived from the
library's `ProbabilityTheory.logit_choice_probabilities_of_gumbel` on each pair of actions.

## References

* I. Danihelka, A. Guez, J. Schrittwieser and D. Silver, *Policy Improvement by Planning with
  Gumbel*, International Conference on Learning Representations, 2022, Section 2, Eqs. (1)–(2),
  Section 3.3, Eq. (7), and Appendix B, Eqs. (16)–(18) (not read; unverified)
* D. Acemoglu and P. D. Azar, *Endogenous production networks* (Appendix A, the proof of Lemma 4,
  which refers to the derivation of these probabilities in Lemma 1 of McFadden (1973), p. 79) (not
  read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.GumbelPlanning

open MeasureTheory ProbabilityTheory Finset Real

variable {A : Type*} [Fintype A]

/-- **Actions kept by their scores.** Let $\mathcal A$ be a finite set of actions, $s$ a real
function on $\mathcal A$, the scores, and $k$ a natural number. The set of the actions kept is
$S_k = \{a \in \mathcal A : |\{c \in \mathcal A : s(a) < s(c)\}| < k\}$, the actions with fewer than
$k$ actions of larger score. It is the set of the actions of largest score for $k = 1$, and it is
$\mathcal A$ for $k \ge |\mathcal A|$.

Source: introduced here. -/
noncomputable def topSet (s : A → ℝ) (k : ℕ) : Set A :=
  {a | (univ.filter fun c => s a < s c).card < k}

private theorem topSet_subset_succ (s : A → ℝ) (k : ℕ) : topSet s k ⊆ topSet s (k + 1) :=
  fun _ h => Nat.lt_succ_of_lt h

private theorem mem_topSet_one {s : A → ℝ} {a : A} : a ∈ topSet s 1 ↔ ∀ c, s c ≤ s a := by
  simp only [topSet, Set.mem_ofPred_eq, Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff,
    mem_univ, true_implies, not_lt]

private theorem topSet_of_card_le (s : A → ℝ) {k : ℕ} (hk : Fintype.card A ≤ k) :
    topSet s k = Set.univ := by
  refine Set.eq_univ_of_forall fun a => ?_
  exact (card_lt_card (filter_ssubset.2 ⟨a, mem_univ a, lt_irrefl (s a)⟩)).trans_le hk

-- An action not kept at `k` has a smaller score than every action kept at `k`.
private theorem lt_of_mem_topSet {s : A → ℝ} {k : ℕ} {b b' : A} (hb : b ∈ topSet s k)
    (hb' : b' ∉ topSet s k) : s b' < s b := by
  by_contra hle
  refine hb' (lt_of_le_of_lt (card_le_card fun c hc => ?_) hb)
  simp only [mem_filter, mem_univ, true_and] at hc ⊢
  exact (not_lt.1 hle).trans_lt hc

-- One more action kept never lowers the value of the chosen action.
private theorem value_le_succ {s q : A → ℝ} {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hw : Function.Injective fun a => s a + φ (q a)) {k : ℕ}
    {b b' : A} (hb : b ∈ topSet s k) (hbmax : ∀ a ∈ topSet s k, s a + φ (q a) ≤ s b + φ (q b))
    (hb'max : ∀ a ∈ topSet s (k + 1), s a + φ (q a) ≤ s b' + φ (q b')) : q b ≤ q b' := by
  have h1 := hb'max b (topSet_subset_succ s k hb)
  by_cases hb' : b' ∈ topSet s k
  · rw [hw (le_antisymm (hbmax b' hb') h1)]
  · have h2 := lt_of_mem_topSet hb hb'
    by_contra hlt
    have := hφ (not_le.1 hlt).le
    linarith

/-- **For a nondecreasing transformation $\varphi$ of the values and pairwise distinct perturbed
values, keeping more of the best-scored actions never lowers the value of the planned action.** Let
$\mathcal A$ be a finite set of actions, $s$ and $q$ real functions on $\mathcal A$ (scores and
action values) and $\varphi$ a nondecreasing real function, such that the perturbed values $s(a) +
\varphi(q(a))$ are pairwise distinct. For $k \ge 1$ let $S_k$ be the set of the actions $a$ such
that fewer than $k$ actions have a larger score than $a$, and let $b_k \in S_k$ maximize $s +
\varphi \circ q$ over $S_k$. Then $q(b_k) \le q(b_{k'})$ whenever $1 \le k \le k'$.

Source: for $k = 1$, the inequality $q(b_1) \le q(b_{k'})$ is I. Danihelka, A. Guez, J.
Schrittwieser and D. Silver, *Policy Improvement by Planning with Gumbel*, International Conference
on Learning Representations, 2022, Section 3.3, Eq. (7), and Appendix B, Eqs. (16)–(18) (not read;
unverified), there for a monotone transformation $\sigma$ of the values in place of $\varphi$.
Derived here: the inequality for every $1 \le k \le k'$ and the condition that $\varphi$ be only
nondecreasing, with their proof. -/
theorem value_le_of_topSet {s q : A → ℝ} {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hw : Function.Injective fun a => s a + φ (q a)) (b : ℕ → A)
    (hb : ∀ k, 1 ≤ k → b k ∈ topSet s k ∧
      ∀ a ∈ topSet s k, s a + φ (q a) ≤ s (b k) + φ (q (b k)))
    {k k' : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') : q (b k) ≤ q (b k') := by
  induction k', hkk' using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    exact ih.trans (value_le_succ hφ hw (hb m (hk.trans hm)).1 (hb m (hk.trans hm)).2
      (hb (m + 1) (by omega)).2)

omit [Fintype A] in
-- If `b` maximizes an injective function, then `b = a` exactly when `a` is its strict maximum.
private theorem eq_iff_forall_lt {f : A → ℝ} (hf : Function.Injective f) {b : A}
    (hb : ∀ c, f c ≤ f b) (a : A) : b = a ↔ ∀ l, l ≠ a → f l < f a := by
  constructor
  · rintro rfl l hl
    exact lt_of_le_of_ne (hb l) fun h => hl (hf h)
  · intro h
    by_contra hne
    exact absurd (hb a) (not_le.2 (h b hne))

variable [Nonempty A] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : A → Ω → ℝ}

omit [Fintype A] [Nonempty A] in
-- Almost surely, independent standard Gumbel variables shifted by `v` are pairwise distinct.
private theorem ae_injective [Finite A] (hG : ∀ a, Measurable (G a)) (hind : iIndepFun G P)
    (hcdf : ∀ a x, cdf (P.map (G a)) x = gumbelCDF 0 1 x) (v : A → ℝ) :
    ∀ᵐ ω ∂P, Function.Injective fun a => v a + G a ω := by
  classical
  have := hind.isProbabilityMeasure
  have := Fintype.ofFinite A
  have hpair : ∀ a b : A, a ≠ b → ∀ᵐ ω ∂P, v a + G a ω ≠ v b + G b ω := by
    intro a b hab
    let K := {x : A // x = a ∨ x = b}
    have : Nonempty K := ⟨⟨a, Or.inl rfl⟩⟩
    have h := (logit_choice_probabilities_of_gumbel (σ := 1) (fun i : K => v i.1) one_pos
      (fun i => G i.1) (fun i => hG i.1) (hind.precomp Subtype.val_injective)
      fun i x => hcdf i.1 x).1
    filter_upwards [h] with ω ⟨k, _, huniq⟩ heq
    have hmax : ∀ i : K, ∀ l : K, v l.1 + G l.1 ω ≤ v i.1 + G i.1 ω := by
      rintro ⟨i, rfl | rfl⟩ ⟨l, rfl | rfl⟩ <;> simp [heq]
    have h1 := huniq ⟨a, Or.inl rfl⟩ (hmax _)
    have h2 := huniq ⟨b, Or.inr rfl⟩ (hmax _)
    exact hab (congrArg Subtype.val (h1.trans h2.symm))
  have hall : ∀ᵐ ω ∂P, ∀ p : A × A, p.1 ≠ p.2 → v p.1 + G p.1 ω ≠ v p.2 + G p.2 ω := by
    rw [ae_all_iff]
    intro p
    by_cases h : p.1 = p.2
    · exact Filter.Eventually.of_forall fun ω hne => absurd h hne
    · exact (hpair p.1 p.2 h).mono fun ω h' _ => h'
  filter_upwards [hall] with ω hω a b hab
  by_contra hne
  exact hω (a, b) hne hab

/-- **For a nondecreasing transformation $\varphi$ of the values, the mean value of planning over
sampled actions with independent standard Gumbel noise does not decrease with the number of actions
kept.** Let $\mathcal A$ be a finite nonempty set of $n$ actions, $\ell$ and $q$ real functions on
$\mathcal A$ (logits and action values) and $\varphi$ a nondecreasing real function. Let $(G_a)_{a
\in \mathcal A}$ be independent standard Gumbel variables, with distribution function $x \mapsto
\exp(-e^{-x})$, and let the score of $a$ be $\ell(a) + G_a$. For $k \ge 1$ let $S_k$ be the set of
the actions $a$ such that fewer than $k$ actions have a larger score than $a$, and let $B_k$ be
random actions, each measurable up to a null set, such that almost surely, for every $k \ge 1$, $B_k
\in S_k$ and $B_k$ maximizes $\ell(a) + G_a + \varphi(q(a))$ over $a \in S_k$. Write $\pi(a) =
e^{\ell(a)} / \sum_b e^{\ell(b)}$ and $\pi^+(a) = e^{\ell(a) + \varphi(q(a))} / \sum_b e^{\ell(b) +
\varphi(q(b))}$ for the softmax policies with the logits $\ell$ and $\ell + \varphi \circ q$. Then:

1. almost surely, $q(B_k) \le q(B_{k'})$ whenever $1 \le k \le k'$;
2. $B_1$ has law $\pi$, and $B_k$ has law $\pi^+$ for every $k \ge n$;
3. $k \mapsto \mathbb E\, q(B_k)$ is nondecreasing on $k \ge 1$, with
   $\mathbb E\, q(B_1) = \sum_a \pi(a) q(a)$, $\mathbb E\, q(B_n) = \sum_a \pi^+(a) q(a)$, and
   $\sum_a \pi(a) q(a) \le \mathbb E\, q(B_k) \le \sum_a \pi^+(a) q(a)$ for every $k \ge 1$.

Source: item 1 for $k = 1$ and the lower bound of item 3 are I. Danihelka, A. Guez, J. Schrittwieser
and D. Silver, *Policy Improvement by Planning with Gumbel*, International Conference on Learning
Representations, 2022, Section 3.3, Eq. (7), and Appendix B, Eqs. (16)–(18), and the law of $B_1$ is
in Section 2, Eqs. (1)–(2), of the same work (not read; unverified), there for a monotone
transformation $\sigma$ of the values in place of $\varphi$. Item 2 is the case of scale $1$ of the
theorem of the library on logit choice probabilities, applied to the scores $\ell(a) + G_a$ and to
$\ell(a) + \varphi(q(a)) + G_a$, whose Source is: D. Acemoglu and P. D. Azar, *Endogenous production
networks* (Appendix A, the proof of Lemma 4, which refers to the derivation of these probabilities
in Lemma 1 of McFadden (1973), p. 79) (not read; unverified). Derived here: item 1 for every $1 \le
k \le k'$, the monotonicity of the means and the upper bound of item 3, and the condition that
$\varphi$ be only nondecreasing, with their proofs. -/
theorem gumbelPlanning [MeasurableSpace A] [MeasurableSingletonClass A]
    (hG : ∀ a, Measurable (G a)) (hind : iIndepFun G P)
    (hcdf : ∀ a x, cdf (P.map (G a)) x = gumbelCDF 0 1 x) (ℓ q : A → ℝ) {φ : ℝ → ℝ}
    (hφ : Monotone φ) (B : ℕ → Ω → A) (hBm : ∀ k, AEMeasurable (B k) P)
    (hB : ∀ᵐ ω ∂P, ∀ k, 1 ≤ k → B k ω ∈ topSet (fun a => ℓ a + G a ω) k ∧
      ∀ a ∈ topSet (fun a => ℓ a + G a ω) k,
        ℓ a + G a ω + φ (q a) ≤ ℓ (B k ω) + G (B k ω) ω + φ (q (B k ω))) :
    (∀ᵐ ω ∂P, ∀ k k', 1 ≤ k → k ≤ k' → q (B k ω) ≤ q (B k' ω)) ∧
    (∀ a, P.real {ω | B 1 ω = a} = exp (ℓ a) / ∑ b, exp (ℓ b) ∧
      ∀ k, Fintype.card A ≤ k →
        P.real {ω | B k ω = a} = exp (ℓ a + φ (q a)) / ∑ b, exp (ℓ b + φ (q b))) ∧
    (∀ k k', 1 ≤ k → k ≤ k' → ∫ ω, q (B k ω) ∂P ≤ ∫ ω, q (B k' ω) ∂P) ∧
    ∫ ω, q (B 1 ω) ∂P = ∑ a, (exp (ℓ a) / ∑ b, exp (ℓ b)) * q a ∧
    ∫ ω, q (B (Fintype.card A) ω) ∂P =
      ∑ a, (exp (ℓ a + φ (q a)) / ∑ b, exp (ℓ b + φ (q b))) * q a ∧
    ∀ k, 1 ≤ k → ∑ a, (exp (ℓ a) / ∑ b, exp (ℓ b)) * q a ≤ ∫ ω, q (B k ω) ∂P ∧
      ∫ ω, q (B k ω) ∂P ≤ ∑ a, (exp (ℓ a + φ (q a)) / ∑ b, exp (ℓ b + φ (q b))) * q a := by
  have := hind.isProbabilityMeasure
  have hs := ae_injective hG hind hcdf ℓ
  have hw := ae_injective hG hind hcdf fun a => ℓ a + φ (q a)
  -- the pathwise monotonicity
  have hpath : ∀ᵐ ω ∂P, ∀ k k', 1 ≤ k → k ≤ k' → q (B k ω) ≤ q (B k' ω) := by
    filter_upwards [hw, hB] with ω hwω hBω k k' hk hkk'
    have hw' : Function.Injective fun a => (ℓ a + G a ω) + φ (q a) := fun a b h =>
      hwω (by simpa only [add_right_comm] using h)
    exact value_le_of_topSet hφ hw' (fun k => B k ω) hBω hk hkk'
  -- the laws at both ends
  have hlaw1 : ∀ a, P.real {ω | B 1 ω = a} = exp (ℓ a) / ∑ b, exp (ℓ b) := fun a => by
    have h := (logit_choice_probabilities_of_gumbel (σ := 1) ℓ one_pos G hG hind hcdf).2 a
    simp only [div_one] at h
    rw [← h]
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hs, hB] with ω hsω hBω
    exact eq_iff_forall_lt hsω (mem_topSet_one.1 (hBω 1 le_rfl).1) a
  have hlawn : ∀ a k, Fintype.card A ≤ k → P.real {ω | B k ω = a} =
      exp (ℓ a + φ (q a)) / ∑ b, exp (ℓ b + φ (q b)) := fun a k hk => by
    have h := (logit_choice_probabilities_of_gumbel (σ := 1) (fun a => ℓ a + φ (q a)) one_pos G
      hG hind hcdf).2 a
    simp only [div_one] at h
    rw [← h]
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hw, hB] with ω hwω hBω
    have hn := hBω k (Fintype.card_pos.trans_le hk)
    rw [topSet_of_card_le _ hk] at hn
    have hmax : ∀ c, ℓ c + φ (q c) + G c ω ≤ ℓ (B k ω) + φ (q (B k ω)) + G (B k ω) ω :=
      fun c => by simpa only [add_right_comm] using hn.2 c (Set.mem_univ c)
    exact eq_iff_forall_lt hwω hmax a
  -- means
  have hint : ∀ k, Integrable (fun ω => q (B k ω)) P := fun k => by
    obtain ⟨C, hC⟩ := (Set.finite_range fun a => |q a|).bddAbove
    exact Integrable.of_bound
      ((measurable_of_finite q).comp_aemeasurable (hBm k)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ⟨B k ω, rfl⟩)
  have hmean : ∀ k, ∫ ω, q (B k ω) ∂P = ∑ a, P.real {ω | B k ω = a} * q a := fun k => by
    rw [← integral_map (hBm k) (measurable_of_finite q).aestronglyMeasurable,
      integral_fintype (Integrable.of_finite)]
    refine sum_congr rfl fun a _ => ?_
    rw [smul_eq_mul, measureReal_def, Measure.map_apply_of_aemeasurable (hBm k)
      (measurableSet_singleton a), ← measureReal_def]
    rfl
  have hmono : ∀ k k', 1 ≤ k → k ≤ k' → ∫ ω, q (B k ω) ∂P ≤ ∫ ω, q (B k' ω) ∂P :=
    fun k k' hk hkk' => integral_mono_ae (hint k) (hint k')
      (hpath.mono fun ω h => h k k' hk hkk')
  have h1 : ∫ ω, q (B 1 ω) ∂P = ∑ a, (exp (ℓ a) / ∑ b, exp (ℓ b)) * q a := by
    rw [hmean]
    exact sum_congr rfl fun a _ => by rw [hlaw1]
  have hn : ∀ k, Fintype.card A ≤ k → ∫ ω, q (B k ω) ∂P =
      ∑ a, (exp (ℓ a + φ (q a)) / ∑ b, exp (ℓ b + φ (q b))) * q a := fun k hk => by
    rw [hmean]
    exact sum_congr rfl fun a _ => by rw [hlawn a k hk]
  refine ⟨hpath, fun a => ⟨hlaw1 a, hlawn a⟩, hmono, h1, hn _ le_rfl, fun k hk =>
    ⟨h1 ▸ hmono 1 k le_rfl hk, ?_⟩⟩
  rw [← hn (max k (Fintype.card A)) (le_max_right _ _)]
  exact hmono k _ hk (le_max_left _ _)

end Cslib.Algorithms.Lean.MarkovDecision.GumbelPlanning
