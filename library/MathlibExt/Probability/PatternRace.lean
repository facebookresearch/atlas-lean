/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.HasLaw
import MathlibExt.Probability.Statistics.WaldInequalities
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# Racing words in independent draws

Weighted suffix–prefix overlaps give the first-winner probabilities and the mean duration of
a race between words. The finite-horizon probabilities below use the product law of the draws.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ENNReal
namespace ProbabilityTheory.PatternRace
variable {α : Type*} [DecidableEq α]

-- Internal histories and target prefixes are stored newest letter first.
private def bonus (p : α → ℝ) (h t : List α) := if t <+: h then ((t.map p).prod)⁻¹ else 0
private def capital (p : α → ℝ) (h : List α) : List α → ℝ
  | [] => 0
  | a :: t => capital p h t + bonus p h (a :: t)

/-- **Weighted overlap of two words.** For independent draws with a common letter law that gives
every letter positive probability, sum the reciprocals of the probabilities of the nonempty target
prefixes that are suffixes of the history. Both words are in chronological order; the empty overlap
contributes nothing.

Source: J. B. Miller, *Penney's Game Odds From No-Arbitrage*,
[§3, equation (3), pp. 10–11](https://arxiv.org/pdf/1904.09888v3#page=11), for the generalized
leading number with independent categorical draws. -/
@[expose] public def overlap (p : α → ℝ) (history target : List α) : ℝ :=
  (target.reverse.tails.map fun t ↦
    if t ≠ [] ∧ t <+: history.reverse then ((t.map p).prod)⁻¹ else 0).sum

private lemma overlap_eq (p : α → ℝ) (h w : List α) :
    overlap p h w = capital p h.reverse w.reverse := by
  unfold overlap; generalize w.reverse = t
  induction t with
  | nil => simp [List.tails, capital]
  | cons a t ih => simp [capital, bonus, ih, add_comm]

private abbrev view (L : ℕ) (h : List α) := (h.take L).reverse
private abbrev go (L : ℕ) (R : Finset (List α)) (h : List α) (a : α) :=
  if view L h ∈ R then h else a :: h

/-- **Stopped window in a word race.** Read a finite string of draws from left to right, keeping
the first window in the target set; if none has appeared, return the last window (shorter
than $L$ if there have been fewer than $L$ draws). Words and draws are chronological.

Source: J. B. Miller, *Penney's Game Odds From No-Arbitrage*,
[§1, p. 1](https://arxiv.org/pdf/1904.09888v3#page=2), for stopping when a target first occurs.
The finite-window operation below uses a common length $L$. -/
@[expose] public def stoppedWindow (L : ℕ) (R : Finset (List α)) (draws : List α) : List α :=
  let h := draws.foldl (fun h a ↦ if (h.take L).reverse ∈ R then h else a :: h) []
  (h.take L).reverse

variable [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
variable (μ : Measure α) [IsProbabilityMeasure μ]
private abbrev mass (a : α) := μ.real {a}
omit [DecidableEq α] in
private lemma sum_mass : ∑ a, mass μ a = 1 := by
  simp only [mass, sum_measureReal_singleton, coe_univ, probReal_univ]

private abbrev step (L : ℕ) (R : Finset (List α)) (g : List α → ℝ) (h : List α) :=
  ∑ a, mass μ a * g (go L R h a)
private def avg (L : ℕ) (R : Finset (List α)) (h : List α) : ℕ → (List α → ℝ) → ℝ
  | 0, g => g h
  | n + 1, g => avg L R h n (step μ L R g)
private abbrev live (L : ℕ) (R : Finset (List α)) (h : List α) : ℝ := if view L h ∈ R then 0 else 1
private abbrev won (L : ℕ) (w h : List α) : ℝ := if view L h = w then 1 else 0

omit [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
private lemma avg_first (L R h n g) :
    avg μ L R h (n + 1) g = ∑ a, mass μ a * avg μ L R (go L R h a) n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => exact ih (step μ L R g)

private lemma avg_const (L R h n) (c : ℝ) : avg μ L R h n (fun _ ↦ c) = c := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [avg_first, ih, ← sum_mul, sum_mass, one_mul]

omit [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
private lemma avg_add (L R h n) (f g : List α → ℝ) :
    avg μ L R h n (fun x ↦ f x + g x) = avg μ L R h n f + avg μ L R h n g := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [avg_first, ih, mul_add, sum_add_distrib]

omit [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
private lemma avg_scale (L R h n) (c : ℝ) (f : List α → ℝ) :
    avg μ L R h n (fun x ↦ f x * c) = avg μ L R h n f * c := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [avg_first, ih, ← mul_assoc, ← sum_mul]

omit [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
private lemma avg_mono (L R h n) {f g : List α → ℝ} (hle : ∀ y, f y ≤ g y) :
    avg μ L R h n f ≤ avg μ L R h n g := by
  induction n generalizing f g with
  | zero => exact hle h
  | succ n ih =>
    exact ih fun _ ↦ sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hle _) measureReal_nonneg

private lemma avg_nonneg (L R h n) {g : List α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ avg μ L R h n g := (avg_const μ L R h n 0) ▸ avg_mono μ L R h n hg

private lemma avg_sum {β : Type*} (s : Finset β) (f : β → List α → ℝ) (L R h n) :
    avg μ L R h n (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, avg μ L R h n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avg_const]
  | insert a s ha ih => simp only [sum_insert ha, avg_add, ih]

omit [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
private lemma product_avg (L R h n g) :
    (∑ w : Fin n → α, (∏ i, mass μ (w i)) * g ((List.ofFn w).foldl (go L R) h)) =
      avg μ L R h n g := by
  induction n generalizing h with
  | zero => simp [avg]
  | succ n ih =>
    rw [avg_first, ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl; intro a _; rw [← ih, mul_sum]; apply sum_congr rfl; intro w _
    change (∏ i : Fin (n + 1), mass μ ((Fin.cons a w : Fin (n + 1) → α) i)) *
      g ((List.ofFn (Fin.cons a w)).foldl (go L R) h) = _
    rw [Fin.prod_univ_succ, List.ofFn_cons]; simp [List.foldl_cons, mul_assoc]

private lemma prob (L R n) (q : List α → Prop) [DecidablePred q] :
    (Measure.pi (fun _ : Fin n ↦ μ)).real {w | q (stoppedWindow L R (List.ofFn w))} =
      avg μ L R [] n (fun h ↦ if q (view L h) then 1 else 0) := by
  classical
  let A := (univ : Finset (Fin n → α)).filter fun w ↦ q (stoppedWindow L R (List.ofFn w))
  have he : {w : Fin n → α | q (stoppedWindow L R (List.ofFn w))} = (A : Set (Fin n → α)) := by
    ext; simp [A]
  rw [he, ← sum_measureReal_singleton]; unfold A; rw [sum_filter, ← product_avg]
  apply sum_congr rfl; intro w _; simp only [stoppedWindow, view, mass, measureReal_def,
    Measure.pi_singleton, ENNReal.toReal_prod, mul_ite, mul_one, mul_zero]

private def cap (p : α → ℝ) : List α → ℝ
  | [] => 0
  | a :: t => cap p t + (((a :: t).map p).prod)⁻¹

omit [Fintype α] [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
private lemma bounds (h t : List α) :
    0 ≤ capital (mass μ) h t ∧ capital (mass μ) h t ≤ cap (mass μ) t := by
  induction t with
  | nil => simp [capital, cap]
  | cons a t ih =>
    have nn : 0 ≤ ((a :: t).map (mass μ)).prod := List.prod_nonneg (by simp [mass])
    simp only [capital, cap, bonus]
    split <;> constructor <;> linarith [inv_nonneg.2 nn, ih.1, ih.2]

omit [Fintype α] [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
private lemma take_capital (h t : List α) {L : ℕ} (ht : t.length ≤ L) :
    capital (mass μ) (h.take L) t = capital (mass μ) h t := by
  induction t with
  | nil => rfl
  | cons a t ih => simp only [capital, ih (by simp_all; omega), bonus, List.prefix_take_iff,
      and_iff_left ht]

omit [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
private lemma bonus_step (hp : ∀ a, 0 < mass μ a) (h t : List α) (a : α) :
    ∑ b, mass μ b * bonus (mass μ) (b :: h) (a :: t) = bonus (mass μ) h t := by
  simp only [bonus, List.cons_prefix_cons, List.map_cons, List.prod_cons]
  rw [Finset.sum_eq_single a]
  · by_cases ht : t <+: h <;> simp [ht, mul_inv_rev, (hp a).ne', mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

omit [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
private lemma drift (hp : ∀ a, 0 < mass μ a) (h t : List α) :
    (∑ b, mass μ b * capital (mass μ) (b :: h) t) + bonus (mass μ) h t =
      capital (mass μ) h t + 1 := by
  induction t with
  | nil => simp [capital, bonus]
  | cons a t ih => simp only [capital, mul_add, sum_add_distrib, bonus_step μ hp]; linarith

private lemma step_score (hp : ∀ a, 0 < mass μ a) (L R) {w : List α} (hw : w ∈ R)
    (hlen : w.length = L) (h : List α) :
    step μ L R (fun y ↦ capital (mass μ) y w.reverse) h =
      capital (mass μ) h w.reverse + live L R h := by
  by_cases hh : view L h ∈ R
  · simp [step, go, live, hh, ← sum_mul]
  · have hnot : ¬ w.reverse <+: h := by
      intro he; apply hh; have ht := List.prefix_iff_eq_take.1 he
      rw [List.length_reverse, hlen] at ht; simpa [view, ← ht] using hw
    have eq := drift μ hp h w.reverse
    simpa [step, go, live, hh, bonus, hnot] using eq

private lemma stopped_score (hp : ∀ a, 0 < mass μ a) (L R h) {w : List α} (hw : w ∈ R)
    (hlen : w.length = L) (n : ℕ) :
    avg μ L R h n (fun z ↦ capital (mass μ) z w.reverse) = capital (mass μ) h w.reverse +
      ∑ i ∈ range n, avg μ L R h i (live L R) := by
  induction n with
  | zero => simp [avg]
  | succ n ih =>
    rw [avg, funext (step_score μ hp L R hw hlen), avg_add, ih, sum_range_succ]; ring

private abbrev win (L R h) (w : List α) := ⨆ n : ℕ, avg μ L R h n (won L w)
private abbrev duration (L R h) := ∑' n : ℕ, avg μ L R h n (live L R)
private lemma survival (hp : ∀ a, 0 < mass μ a) (L R h) {w : List α} (hw : w ∈ R)
    (hlen : w.length = L) : Summable (fun n ↦ avg μ L R h n (live L R)) := by
  apply summable_of_sum_range_le (fun n ↦ avg_nonneg μ _ _ _ _
    (fun _ ↦ by unfold live; split <;> norm_num))
    (c := cap (mass μ) w.reverse)
  intro n
  have H := avg_mono μ L R h n (fun z ↦ (bounds μ z w.reverse).2)
  rw [stopped_score μ hp L R h hw hlen, avg_const] at H
  linarith [(bounds μ h w.reverse).1]

private lemma win_limit (L R h) {w : List α} (hw : w ∈ R) :
    Tendsto (fun n ↦ avg μ L R h n (won L w)) atTop (𝓝 (win μ L R h w)) := by
  apply tendsto_atTop_ciSup
  · apply monotone_nat_of_le_succ; intro n; apply avg_mono; intro z
    by_cases he : view L z = w
    · have hz : view L z ∈ R := he ▸ hw
      simp only [step, go, ite_eq_left hz, won, ite_eq_left he, mul_one, sum_mass, le_refl]
    · simp only [won, ite_eq_right he]
      exact sum_nonneg fun i _ ↦ mul_nonneg measureReal_nonneg (by unfold won; split <;> norm_num)
  · refine ⟨1, ?_⟩; rintro _ ⟨n, rfl⟩; rw [← avg_const μ L R h n 1]
    apply avg_mono; intro z; simp [won]; split <;> norm_num

private lemma terminal_limit (L R h) (hs : Summable (fun n ↦ avg μ L R h n (live L R)))
    (g : List α → ℝ) (K : ℝ) (hK : ∀ z, 0 ≤ g z ∧ g z ≤ K) :
    Tendsto (fun n ↦ avg μ L R h n (fun z ↦ g (view L z))) atTop
      (𝓝 (∑ w ∈ R, win μ L R h w * g w)) := by
  let f z := ∑ w ∈ R, won L w z * g w
  have id (z) : f z = if view L z ∈ R then g (view L z) else 0 := by
    simp [f, won, Finset.sum_ite_eq]
  have ef (n) : avg μ L R h n f = ∑ w ∈ R, avg μ L R h n (won L w) * g w := by
    dsimp only [f]; rw [avg_sum]; simp only [avg_scale]
  have lim : Tendsto (fun n ↦ avg μ L R h n f) atTop (𝓝 (∑ w ∈ R, win μ L R h w * g w)) := by
    simp_rw [ef]; exact tendsto_finsetSum R fun w hw ↦ (win_limit μ L R h hw).mul_const _
  have lim' := lim.add (hs.tendsto_atTop_zero.mul_const K)
  rw [zero_mul, add_zero] at lim'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lim lim'
  · intro n; apply avg_mono; intro z; rw [id]; split <;> simp_all
  · intro n; change _ ≤ avg μ L R h n f + avg μ L R h n (live L R) * K
    rw [← avg_scale, ← avg_add]; apply avg_mono; intro z; rw [id]
    by_cases hz : view L z ∈ R <;> simp [live, hz, hK]

private lemma sum_wins (L R h) (hs : Summable (fun n ↦ avg μ L R h n (live L R))) :
    ∑ z ∈ R, win μ L R h z = 1 := by
  have lim := terminal_limit μ L R h hs (fun _ ↦ 1) 1 (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
  simp only [avg_const, mul_one] at lim; exact tendsto_nhds_unique lim tendsto_const_nhds

private lemma identity (hp : ∀ a, 0 < mass μ a) (L R h) {w : List α} (hw : w ∈ R)
    (hlen : w.length = L) :
    capital (mass μ) h w.reverse + duration μ L R h =
      ∑ z ∈ R, win μ L R h z * overlap (mass μ) z w := by
  have hs := survival μ hp L R h hw hlen
  have lim := terminal_limit μ L R h hs (fun z ↦ overlap (mass μ) z w) (cap (mass μ) w.reverse)
    (fun z ↦ by rw [overlap_eq]; exact bounds μ _ _)
  have e (z : List α) : overlap (mass μ) (view L z) w = capital (mass μ) z w.reverse := by
    rw [overlap_eq, view, List.reverse_reverse, take_capital μ _ _ (by simp [hlen])]
  simp_rw [e, stopped_score μ hp L R h hw hlen] at lim
  exact tendsto_nhds_unique (hs.tendsto_sum_tsum_nat.const_add _) lim

omit [Fintype α] in
private lemma gap [Finite α] (hp : ∀ a, 0 < mass μ a) {A B : List α} (hne : B ≠ A)
    (hlen : B.length = A.length) :
    overlap (mass μ) B A < overlap (mass μ) A A := by
  let := Fintype.ofFinite α
  let R : Finset (List α) := {A}
  let L := A.length
  have ha : A ∈ R := by simp [R]
  have hs := survival μ hp L R B.reverse ha rfl
  have hv := sum_wins μ L R B.reverse hs
  simp only [R, sum_singleton] at hv
  have ht := hs.le_tsum 0 (fun i _ ↦ avg_nonneg μ _ _ _ _
    (fun _ ↦ by unfold live; split <;> norm_num))
  have hview : view L B.reverse = B := by
    rw [view, (List.take_eq_self_iff _).2 (by simpa [L] using hlen.le), List.reverse_reverse]
  have gone : view L B.reverse ∉ R := by simpa [hview, R] using hne
  change live L R B.reverse ≤ duration μ L R B.reverse at ht
  rw [live, ite_eq_right gone] at ht
  have e := identity μ hp L R B.reverse ha rfl
  simp only [R, sum_singleton, hv, one_mul] at e
  rw [overlap_eq (mass μ) B A]; linarith

/-- **Finite-horizon window probabilities for a probability measure `μ`.** On the product law of $n$
independent draws with common letter law $\mu$, return the probability that the stopped window
belongs to $S$. For a set of length-$L$ targets $R$, taking $S=R^c$ gives the probability of no hit
yet.

Source: J. Vrbik and P. Vrbik, *Playing Several Patterns Against One Another*,
[§2, Definition 2.1, p. 2](https://arxiv.org/pdf/1507.01322v1#page=2), for the first-hit
experiment for one word under biased coin flips. This finite product uses a finite alphabet
and a set of target words. -/
@[expose] public def windowProb (μ : Measure α) (L : ℕ) (R : Finset (List α)) (n : ℕ)
    (S : Set (List α)) : ℝ :=
  (Measure.pi (fun _ : Fin n ↦ μ)).real {w | stoppedWindow L R (List.ofFn w) ∈ S}

/-- **Eventual first-winner probability.** For a probability measure $\mu$ and a target $w\in R$,
take the supremum over finite horizons of the probability that the stopped window equals $w$ when
the draws are independent with common law $\mu$.

Source: J. B. Miller, *Penney's Game Odds From No-Arbitrage*,
[§3, (4)–(5), p. 11](https://arxiv.org/pdf/1904.09888v3#page=12), for the two-word win
probabilities. Here the finite-horizon definition allows any finite set of equal-length targets. -/
@[expose] public def firstChance (μ : Measure α) (L : ℕ) (R : Finset (List α)) (w : List α) : ℝ :=
  ⨆ n : ℕ, windowProb μ L R n {w}

/-- **Real tail `tsum`; the mean duration when the no-hit probabilities are summable.** Sum of the
no-hit probabilities after $n$ draws, starting at $n=0$. When they are not summable, as for an empty
target set, the value is `0` although the hitting time is infinite.

Source: J. B. Miller, *Penney's Game Odds From No-Arbitrage*,
[§4.1, (8)–(10), pp. 12–13](https://arxiv.org/pdf/1904.09888v3#page=14), for the mean duration
of two-pattern races. The tail-sum formulation here gives the mean for nonempty common-length
targets with a full-support probability law as below. -/
@[expose] public def meanWait (μ : Measure α) (L : ℕ) (R : Finset (List α)) : ℝ :=
  ∑' n : ℕ, windowProb μ L R n (↑R : Set (List α))ᶜ

private lemma chance_eq (L R w) : firstChance μ L R w = win μ L R [] w := by
  unfold firstChance win; congr 1; funext n; exact prob μ L R n (· = w)

private lemma tail_eq (L R n) :
    windowProb μ L R n (↑R : Set (List α))ᶜ = avg μ L R [] n (live L R) := by
  classical
  rw [windowProb]; simp only [Set.mem_compl_iff, Finset.mem_coe]; rw [prob μ L R n (· ∉ R)]
  congr 1; funext z; by_cases hz : view L z ∈ R <;> simp [hz, live]

omit [Fintype α] [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
private lemma cap_nil (t : List α) : capital (mass μ) [] t = 0 := by
  induction t with | nil => rfl | cons a t ih => simp [capital, bonus, ih]

omit [Fintype α] in
/-- **Overlap equations for a finite pattern race.** Let $R$ be a nonempty finite set of
length-$L$ words on a finite alphabet; all letters have positive probability and the draws
are independent with common law $\mu$. The no-hit probabilities are summable, the eventual
win probabilities sum to one, and for each target $w$ the mean duration equals the sum of
$C(z,w)$ times the probability that $z$ wins, over $z\in R$. Here $C$ denotes the weighted
overlap with a terminal suffix of $z$ matching an initial segment of $w$.

Source: J. B. Miller, *Penney's Game Odds From No-Arbitrage*,
[§3, (3)–(5) and footnote 15, pp. 10–12; §4.1, (8)–(10), p. 13](https://arxiv.org/pdf/1904.09888v3#page=12),
for two-pattern payoffs, odds and duration, and a multiple-pattern odds system. J. Vrbik and
P. Vrbik, *Playing Several Patterns Against One Another*,
[§3.4, equations (13)–(15), pp. 11–12](https://arxiv.org/pdf/1507.01322v1), for the
several-pattern system of win probabilities and mean duration. -/
public theorem race_overlap_equations [Finite α] (hp : ∀ a, 0 < μ.real {a}) {L : ℕ}
    (R : Finset (List α))
    (hR : R.Nonempty) (hL : ∀ w ∈ R, List.length w = L) :
    Summable (fun n ↦ windowProb μ L R n (↑R : Set (List α))ᶜ) ∧
      (∑ z ∈ R, firstChance μ L R z) = 1 ∧ ∀ w ∈ R, meanWait μ L R =
        ∑ z ∈ R, firstChance μ L R z * overlap (fun a ↦ μ.real {a}) z w := by
  let := Fintype.ofFinite α
  obtain ⟨w, hw⟩ := hR
  have hs := survival μ hp L R [] hw (hL w hw)
  simp only [tail_eq, chance_eq, meanWait]; refine ⟨hs, sum_wins μ _ _ _ hs, fun z hz ↦ ?_⟩
  simpa only [cap_nil, zero_add] using identity μ hp L R [] hz (hL z hz)

omit [Fintype α] in
/-- **Two-word win probability and mean duration.** Race distinct words $A,B$ of
one common length in independent draws with a common law that gives every letter positive
probability. Write $C(U,V)$ for the
weighted suffix–prefix overlap. The denominator $d=C(A,A)-C(B,A)+C(B,B)-C(A,B)$ is strictly
positive. The chance that $B$ wins is $(C(A,A)-C(A,B))/d$, and the mean waiting time is
$(C(A,A)C(B,B)-C(A,B)C(B,A))/d$.

Source: J. B. Miller, *Penney's Game Odds From No-Arbitrage*,
[§3, (3)–(5), pp. 10–11 and §4.1, (8)–(10), p. 13](https://arxiv.org/pdf/1904.09888v3#page=12),
for categorical draws and non-nested words, specialized here to distinct words of equal length.
The strict positivity of the denominator $d$ is not stated there and is proved here. -/
public theorem two_word_race [Finite α] (hp : ∀ a, 0 < μ.real {a}) (A B : List α) (hne : A ≠ B)
    (hlen : A.length = B.length) :
    let C := overlap (fun a ↦ μ.real {a})
    let d := C A A - C B A + (C B B - C A B)
    let R : Finset (List α) := {A, B}
    0 < d ∧ firstChance μ A.length R B = (C A A - C A B) / d ∧
      meanWait μ A.length R = (C A A * C B B - C A B * C B A) / d := by
  intro C d R
  have hA : A ∈ R := by simp [R]
  have hB : B ∈ R := by simp [R]
  have H := race_overlap_equations μ hp R ⟨A, hA⟩ (L := A.length) (by
    intro w hw; simp only [R, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [hlen])
  obtain ⟨_, hs, hm⟩ := H
  have ha := hm A hA; have hb := hm B hB
  simp only [R, sum_insert (by simp [hne] : A ∉ ({B} : Finset _)), sum_singleton] at hs ha hb
  let x := firstChance μ A.length R A; let y := firstChance μ A.length R B
  let m := meanWait μ A.length R
  change x + y = 1 at hs
  change m = x * C A A + y * C B A at ha
  change m = x * C A B + y * C B B at hb
  have dpos : 0 < d := by
    dsimp only [d, C]; linarith [gap μ hp hne.symm hlen.symm, gap μ hp hne hlen]
  refine ⟨dpos,(eq_div_iff dpos.ne').2 ?_,(eq_div_iff dpos.ne').2 ?_⟩
  · change y * d = _; dsimp only [d]; linear_combination ha - hb + (C A A - C A B) * hs
  · change m * d = _; dsimp only [d]
    linear_combination (C B B - C A B) * ha + (C A A - C B A) * hb
      + (C A A * C B B - C A B * C B A) * hs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → α}
private abbrev atDraw (X : ℕ → Ω → α) (L R n) (ω : Ω) :=
  stoppedWindow L R (List.ofFn (fun i : Fin n ↦ X i ω))

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace Ω] in
private lemma stays (L R n) (ω : Ω) (hw : atDraw X L R n ω ∈ R) :
    atDraw X L R (n + 1) ω = atDraw X L R n ω := by
  unfold atDraw at hw ⊢; rw [List.ofFn_succ']
  simp only [Fin.val_castSucc, Fin.val_last, List.concat_eq_append]
  unfold stoppedWindow at *; simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [ite_eq_left hw]

omit [Fintype α] [IsProbabilityMeasure μ] in
private lemma prefix_mass [Countable α] (hx : ∀ i, MeasurePreserving (X i) P μ) (hi : iIndepFun X P)
    (L R n) (S : Set (List α)) : P.real {ω | atDraw X L R n ω ∈ S} = windowProb μ L R n S := by
  have hind := iIndepFun.precomp (g := fun i : Fin n ↦ (i : ℕ)) Fin.val_injective hi
  exact (hind.hasLaw_pi (fun i : Fin n ↦ (hx i).hasLaw)).measureReal_eq
    (p := fun w ↦ stoppedWindow L R (List.ofFn w) ∈ S) (Set.to_countable _).measurableSet

omit [Fintype α] in
/-- **Waiting time and first-winner event on an infinite sequence.**
For an independent sequence of draws with common positive letter masses and a nonempty
finite set of equal-length words, the integral of the first hitting time (infinite on a
path with no hit) is the tail sum `meanWait`. For each target its probability of ever
being the stopped window is `firstChance`.

Source: J. B. Miller, *Penney's Game Odds From No-Arbitrage*,
[§3, (4)–(5), p. 11, and §4.1, (8), p. 13](https://arxiv.org/pdf/1904.09888v3#page=12),
for eventual wins and expected waiting in two-word races. The identification with the
finite-horizon quantities for a finite set of targets is proved here. -/
public theorem iid_race_law [Finite α] (hp : ∀ a, 0 < μ.real {a})
    (hx : ∀ i, MeasurePreserving (X i) P μ)
    (hi : iIndepFun X P) {L : ℕ} (R : Finset (List α)) (hR : R.Nonempty)
    (hL : ∀ w ∈ R, List.length w = L) :
    let W (n : ℕ) (ω : Ω) := stoppedWindow L R (List.ofFn (fun i : Fin n ↦ X i ω))
    (∫⁻ ω, ((show ℕ∞ from hittingAfter W (↑R : Set _) 0 ω) : ℝ≥0∞) ∂P) =
        ENNReal.ofReal (meanWait μ L R) ∧
      ∀ w ∈ R, P.real {ω | ∃ n, W n ω = w} = firstChance μ L R w := by
  classical
  let := Fintype.ofFinite α
  intro W
  have := hi.isProbabilityMeasure
  have hmono {j n : ℕ} (hle : j ≤ n) {ω} (hit : W j ω ∈ R) : W n ω = W j ω := by
    induction n, hle using Nat.le_induction with
    | base => rfl
    | succ k _ ih => exact (stays L R k ω (show W k ω ∈ R from ih ▸ hit)).trans ih
  have htail (n : ℕ) : {ω | (n : WithTop ℕ) < hittingAfter W (↑R : Set _) 0 ω} =
      {ω | W n ω ∉ R} := by
    ext ω; change (n : WithTop ℕ) < hittingAfter W (↑R : Set _) 0 ω ↔ W n ω ∉ R
    rw [← not_le]; apply not_congr
    refine (hittingAfter_le_iff (u := W) (s := (↑R : Set _)) (n := 0) (i := n) (ω := ω)).trans ?_
    simp only [Set.mem_Icc, zero_le, true_and, SetLike.mem_coe]; constructor
    · rintro ⟨j, hj, hit⟩; rw [hmono hj hit]; exact hit
    · intro hit; exact ⟨n, le_rfl, hit⟩
  have hms (n : ℕ) (s : Set (List α)) : MeasurableSet {ω | W n ω ∈ s} := by
    apply MeasurableSet.preimage (f := fun ω (i : Fin n) ↦ X i ω)
      (t := {u | stoppedWindow L R (List.ofFn u) ∈ s}) (Set.to_countable _).measurableSet
    exact measurable_pi_iff.2 fun i ↦ (hx i).measurable
  constructor
  · let S : Set (List α) := (↑R : Set _)ᶜ
    have nn (n : ℕ) : 0 ≤ windowProb μ L R n S := by unfold windowProb; exact measureReal_nonneg
    have sum := ENNReal.ofReal_tsum_of_nonneg nn (race_overlap_equations μ hp R hR hL).1
    refine (lintegral_enat_eq_tsum P (T := hittingAfter W (↑R : Set _) 0)
      (fun n ↦ by rw [htail]; exact hms n S)).trans ?_
    refine Eq.trans ?_ sum.symm
    apply tsum_congr; intro n; rw [htail, ← prefix_mass μ hx hi L R n S]
    exact (ofReal_measureReal (μ := P) (s := {ω | W n ω ∉ R})).symm
  · intro w hw
    let A (n : ℕ) := {ω | W n ω = w}
    have hm : Monotone A := fun j n hj ω hω ↦ (hmono hj (show W j ω ∈ R from hω ▸ hw)).trans hω
    have hlim := (ENNReal.continuousAt_toReal (measure_ne_top P (⋃ n, A n))).tendsto.comp
      (tendsto_measure_iUnion_atTop (μ := P) hm)
    have hlim' : Tendsto (fun n ↦ avg μ L R [] n (won L w)) atTop (𝓝 (P.real (⋃ n, A n))) := by
      apply hlim.congr; intro n
      change P.real (A n) = _
      exact (prefix_mass μ hx hi L R n {w}).trans (prob μ L R n (· = w))
    have eq : {ω | ∃ n, W n ω = w} = ⋃ n, A n := by ext; simp [A]
    rw [eq, chance_eq]; exact tendsto_nhds_unique hlim' (win_limit μ L R [] hw)

end ProbabilityTheory.PatternRace
