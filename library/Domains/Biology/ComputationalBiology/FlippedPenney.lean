/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.StringCorrelation
public import Mathlib.Topology.Instances.ENat
import Mathlib.Tactic

/-!
# Optimal first choices in the flipped Penney race

The two public choices have the same positive length and must differ. The first mover wins
when the **other** word occurs first. The probability is taken under the infinite product of
the fair binary law; the two stopping times and their Conway odds are imported, not postulated.

Source: Reed Phillips and A. J. Hildebrand, [*The Number of Optimal Strategies in the Penney-Ante Game*](https://arxiv.org/abs/2107.06952v1),
14 July 2021, Theorem 4 and §6, Lemma 6.1, *Integers* 21 (2021), A27.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.FlippedPenney

open Domains.Biology.ComputationalBiology.StringCorrelation MeasureTheory Finset

/-- **First mover's flipped win probability.**
For distinct nonempty binary words $A,B$ of equal length, the first player announces $A$ and
the second, knowing $A$, announces $B$. Toss the same independent fair coin repeatedly. The
first mover wins if the first completed copy of $B$ precedes the first completed copy of $A$.
Here $\nu$ is the probability law of one toss; the game results assume fairness.

Source: Phillips and Hildebrand, [arXiv:2107.06952v1](https://arxiv.org/abs/2107.06952v1),
14 July 2021, §6, equations (6.1)–(6.2), p. 19. -/
noncomputable def win (ν : Measure Bool) [IsProbabilityMeasure ν] (A B : List Bool) : ℝ :=
  (textLaw ν).real {ω | waitingTime B ω < waitingTime A ω}

private def hit (A : List Bool) (n : ℕ) (ω : ℕ → Bool) :=
  A.length ≤ n ∧ (List.range A.length).map (fun i => ω (n - A.length + i)) = A

private theorem measurable_hit (A : List Bool) (n : ℕ) : MeasurableSet {ω | hit A n ω} := by
  let v (ω : ℕ → Bool) (i : Fin A.length) := ω (n - A.length + i.val)
  have hm : Measurable v := Measurable.of_eval fun i => measurable_pi_apply _
  have he : {ω | hit A n ω} = v ⁻¹' {w | A.length ≤ n ∧ List.ofFn w = A} := by
    ext ω
    change (_ ∧ _ = A) ↔ (_ ∧ _ = A)
    have hw : (List.range A.length).map (fun i => ω (n - A.length + i)) = List.ofFn (v ω) := by
      apply List.ext_getElem <;> simp [v]
    rw [hw]
  rw [he]; exact hm MeasurableSet.of_discrete

local instance : BorelSpace ℕ∞ := ⟨by rw [borel_eq_top_of_countable]; rfl⟩

private theorem measurable_wait (A : List Bool) : Measurable (waitingTime A) := by
  classical
  have he (ω : ℕ → Bool) : waitingTime A ω = ⨅ n : ℕ, if hit A n ω then (n : ℕ∞) else ⊤ := by
    unfold waitingTime; congr 1; funext n; by_cases h : hit A n ω <;> simpa [hit] using
      (show (⨅ (_ : hit A n ω), (n : ℕ∞)) = (if hit A n ω then (n : ℕ∞) else ⊤) by simp [h])
  simp_rw [funext he]
  exact Measurable.iInf fun n =>
    Measurable.ite (measurable_hit A n) measurable_const measurable_const

private theorem finite_hit {A : List Bool} {ω : ℕ → Bool} (h : waitingTime A ω ≠ ⊤) :
    ∃ n : ℕ, waitingTime A ω = n ∧ hit A n ω := by
  classical
  have he : ∃ n, hit A n ω := by
    by_contra! ha; apply h
    unfold waitingTime; simp only [iInf_eq_top]; exact fun n hn => (ha n hn).elim
  refine ⟨Nat.find he, le_antisymm ?_ ?_, Nat.find_spec he⟩
  · exact iInf_le_of_le (Nat.find he) (iInf_le _ (Nat.find_spec he))
  · exact le_iInf fun n => le_iInf fun hn => by exact_mod_cast Nat.find_min' he hn

/-- **The two race outcomes exhaust probability one.**
For distinct nonempty binary words $A,B$ of the same length, their first occurrences on one
sequence of independent fair tosses with single-toss probability law $\nu$ cannot tie at a
finite time. One of the two wins almost surely, so the flipped win probabilities obtained
by exchanging the words sum to one.

Source: Phillips and Hildebrand, [arXiv:2107.06952v1](https://arxiv.org/abs/2107.06952v1),
14 July 2021, §6, equation (6.1). The normalization for the product law is proved here. -/
theorem win_add_swap (ν : Measure Bool) [IsProbabilityMeasure ν] (hν : IsUniformLetterLaw ν)
    {A B : List Bool} (hA : A ≠ []) (hlen : A.length = B.length) (hne : A ≠ B) :
    win ν A B + win ν B A = 1 := by
  let μ := textLaw ν
  let : IsProbabilityMeasure μ := by dsimp [μ, textLaw]; infer_instance
  have hm := (measurable_of_countable (fun n : ℕ∞ => (n : ENNReal))).comp (measurable_wait A)
  have hfinite := ae_lt_top (μ := μ) hm (by
    change (∫⁻ ω, ((waitingTime A ω : ℕ∞) : ENNReal) ∂μ) ≠ ⊤
    rw [show (∫⁻ ω, ((waitingTime A ω : ℕ∞) : ENNReal) ∂μ) = _ from
      lintegral_waitingTime ν hν (by decide) A hA]
    exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.pow_ne_top (by simp))
  let E := {ω | waitingTime B ω < waitingTime A ω}
  have he : Eᶜ =ᵐ[μ] {ω | waitingTime A ω < waitingTime B ω} := by
    filter_upwards [hfinite] with ω hw
    change (¬ waitingTime B ω < waitingTime A ω) ↔ _
    have hn : waitingTime A ω ≠ ⊤ := by intro h; simp [h] at hw
    have ht : waitingTime A ω ≠ waitingTime B ω := by
      intro hh
      obtain ⟨n, ha, h₁, ha'⟩ := finite_hit hn
      obtain ⟨m, hb, h₂, hb'⟩ := finite_hit (hh ▸ hn)
      have hnm : n = m := Nat.cast_injective (ha.symm.trans (hh.trans hb))
      subst m
      exact hne (ha'.symm.trans (by simpa [hlen] using hb'))
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) ht, fun h => h.not_gt⟩
  change μ.real E + μ.real _ = 1
  rw [← measureReal_congr he, measureReal_add_measureReal_compl
    (measurableSet_lt (measurable_wait B) (measurable_wait A)), probReal_univ]

private abbrev K (A B : List Bool) := corr A B 2
private abbrev W (S : Finset ℕ) : ℚ := ∑ r ∈ S, (2 : ℚ) ^ (r - 1)

private theorem wall (n : ℕ) : W (Icc 1 n) = 2 ^ n - 1 := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    rw [W, sum_Icc_succ_top (by omega)]; change W (Icc 1 n) + _ = _
    rw [ih]; simp [pow_succ]; ring

private theorem wmono {s t : Finset ℕ} (h : s ⊆ t) : W s ≤ W t :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

private theorem nonneg (A B : List Bool) : 0 ≤ K A B := sum_nonneg fun _ _ => by positivity

private theorem full_mem {A : List Bool} {n : ℕ} (hlen : A.length = n + 1) :
    n + 1 ∈ corrSet A A := by
  simp [corrSet, hlen, List.take_of_length_le (le_of_eq hlen)]

private theorem not_full {A B : List Bool} {n : ℕ} (ha : A.length = n) (hb : B.length = n)
    (hne : A ≠ B) : n ∉ corrSet A B := by
  simp [corrSet, ha, hb, List.take_of_length_le hb.le, hne]

private theorem diff_pos {A B : List Bool} {n : ℕ} (ha : A.length = n + 1) (hb : B.length = n + 1)
    (hne : A ≠ B) : 0 < K A A - K A B := by
  have h₁ := wmono (singleton_subset_iff.mpr (full_mem ha))
  have h₂ : corrSet A B ⊆ Icc 1 n := by
    intro r hr; obtain ⟨h, _⟩ := mem_filter.mp hr
    have hh := mem_Icc.mp h; have hn : r ≠ n + 1 := fun e => not_full ha hb hne (e ▸ hr)
    rw [ha, hb, min_self] at hh; exact mem_Icc.mpr ⟨hh.1, by omega⟩
  have h₃ := wmono h₂
  rw [wall] at h₃
  change _ ≤ K A A at h₁; simp [W] at h₁
  change K A B ≤ _ at h₃; linarith

private theorem odds_compare (ν : Measure Bool) [IsProbabilityMeasure ν] (hν : IsUniformLetterLaw ν)
    {A B : List Bool} {n : ℕ} (ha : A.length = n + 1) (hb : B.length = n + 1) (hne : A ≠ B) :
    (win ν A B = 1 / 2 ↔ K A A - K A B = K B B - K B A) ∧
    (1 / 2 < win ν A B ↔ K B B - K B A < K A A - K A B) := by
  have hA : A ≠ [] := by intro he; simp [he] at ha
  have hB : B ≠ [] := by intro he; simp [he] at hb
  have sum := win_add_swap ν hν hA (ha.trans hb.symm) hne
  have h := conway_odds ν hν A B hA hB (fun hh => hne (hh.eq_of_length_le (by omega)))
    (fun hh => hne.symm (hh.eq_of_length_le (by omega)))
  let x : ℝ := ((K A A - K A B : ℚ) : ℝ)
  let y : ℝ := ((K B B - K B A : ℚ) : ℝ)
  change win ν A B * y = win ν B A * x at h
  have hp : 0 < x + y := by
    exact add_pos (Rat.cast_pos.mpr (diff_pos ha hb hne))
      (Rat.cast_pos.mpr (diff_pos hb ha hne.symm))
  have he : win ν A B = x / (x + y) := (eq_div_iff hp.ne').mpr (by
    linear_combination h + x * sum)
  rw [he]; constructor
  · rw [div_eq_iff hp.ne']; constructor <;> intro e
    · have : x = y := by linarith
      exact Rat.cast_inj (α := ℝ) |>.mp this
    · have : x = y := Rat.cast_inj.mpr e
      linarith
  · rw [lt_div_iff₀ hp]; constructor <;> intro e
    · have : y < x := by linarith
      exact Rat.cast_lt (K := ℝ) |>.mp this
    · have : y < x := Rat.cast_lt.mpr e
      linarith

private abbrev run (n : ℕ) (c : Bool) := List.replicate n c
private abbrev switchEnd (m : ℕ) (c : Bool) := run m c ++ [!c]

private theorem run_drop {n r : ℕ} (h : r ≤ n) (c : Bool) :
    (run n c).drop (n - r) = run r c := by simp [run, Nat.sub_sub_self h]

private theorem run_self (c : Bool) (n : ℕ) : K (run n c) (run n c) = 2 ^ n - 1 := by
  have he : corrSet (run n c) (run n c) = Icc 1 n := by
    ext r; simp only [corrSet, List.length_replicate, min_self, mem_filter, mem_Icc]
    exact and_iff_left_of_imp fun hr => by rw [run_drop hr.2, List.take_replicate, min_eq_left hr.2]
  change W _ = _; rw [he, wall]

private theorem diff_runs (c : Bool) (n : ℕ) : K (run n c) (run n (!c)) = 0 := by
  have he : corrSet (run n c) (run n (!c)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro r hr
    obtain ⟨⟨hp, hl⟩, hw⟩ := (show 1 ≤ r ∧ r ≤ n from by
      simpa [mem_Icc] using (mem_filter.mp hr).1), (mem_filter.mp hr).2
    simp only [List.length_replicate, run_drop hl, List.take_replicate, min_eq_left hl] at hw
    cases r with
    | zero => omega
    | succ r => simp [List.replicate_succ] at hw
  simp [corr, he]

private theorem switch_take (c : Bool) {m r : ℕ} (hr : r ≤ m) :
    (switchEnd m c).take r = run r c := by
  rw [List.take_append_of_le_length (by simpa using hr), List.take_replicate, min_eq_left hr]

private theorem switch_last (c : Bool) {m r : ℕ} (hr : 0 < r) :
    ((switchEnd m c).drop (m + 1 - r)).getLast? = some (!c) := by
  rw [List.drop_append_of_le_length (by simp; omega), List.getLast?_append]; rfl

private theorem run_ne_switch (c : Bool) (m : ℕ) : run (m + 1) c ≠ switchEnd m c := by
  intro h; have he := congrArg List.getLast? h
  simp [List.getLast?_replicate, List.getLast?_append] at he

private theorem switch_scores (c : Bool) (m : ℕ) :
    K (run (m + 1) c) (switchEnd m c) = 2 ^ m - 1 ∧ K (switchEnd m c) (run (m + 1) c) = 0 ∧
    K (switchEnd m c) (switchEnd m c) = 2 ^ m := by
  let A := run (m + 1) c; let B := switchEnd m c
  have ha : A.length = m + 1 := by simp [A]
  have hb : B.length = m + 1 := by simp [B]
  have ab : corrSet A B = Icc 1 m := by
    ext r; constructor
    · intro hr
      obtain ⟨hh, _⟩ := mem_filter.mp hr
      have hn : r ≠ m + 1 := fun h => not_full ha hb (run_ne_switch c m) (h ▸ hr)
      rw [mem_Icc, ha, hb, min_self] at hh
      exact mem_Icc.mpr ⟨hh.1, by omega⟩
    · intro hr; obtain ⟨hp, hl⟩ := mem_Icc.mp hr
      apply mem_filter.mpr; refine ⟨by simp [ha, hb, hp, hl.trans (Nat.le_succ m)], ?_⟩
      rw [ha]; exact (run_drop (hl.trans (Nat.le_succ m)) c).trans (switch_take c hl).symm
  have noMatch {r : ℕ} (hp : 0 < r) : B.drop (m + 1 - r) ≠ run r c := by
    intro he; have hh := congrArg List.getLast? he
    rw [show (B.drop (m + 1 - r)).getLast? = _ from switch_last c hp,
      List.getLast?_replicate, ite_eq_right hp.ne'] at hh
    simp at hh
  have ba : corrSet B A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro r hr
    obtain ⟨hh, hw⟩ := mem_filter.mp hr
    rw [mem_Icc, hb, ha, min_self] at hh
    apply noMatch hh.1
    simpa only [hb, A, List.take_replicate, min_eq_left hh.2] using hw
  have bb : corrSet B B = {m + 1} := by
    ext r; rw [mem_singleton]; constructor
    · intro hr; obtain ⟨hh, hw⟩ := mem_filter.mp hr
      rw [mem_Icc, hb, min_self] at hh
      by_contra hn
      have hl : r ≤ m := by omega
      exact noMatch hh.1 ((hb ▸ hw).trans (switch_take c hl))
    · rintro rfl; exact full_mem hb
  change W (corrSet A B) = _ ∧ W (corrSet B A) = _ ∧ W (corrSet B B) = _
  rw [ab, ba, bb, wall]; simp [W]

private theorem constant_of_shift (c : Bool) (t : List Bool) (h : t = (c :: t).dropLast) :
    t = run t.length c := by
  induction t generalizing c with
  | nil => rfl
  | cons b t ih =>
    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t)] at h
    obtain ⟨rfl, ht⟩ := List.cons.inj h
    change b :: t = List.replicate (t.length + 1) b
    rw [List.replicate_succ]; exact congrArg (List.cons b) (ih _ ht)

private theorem penultimate_self {B : List Bool} {m : ℕ} (hb : B.length = m + 2)
    (h : m + 1 ∈ corrSet B B) : ∃ c, B = run (m + 2) c := by
  obtain ⟨_, hw⟩ := mem_filter.mp h
  have he : B.length - 1 = m + 1 := by omega
  rw [hb, show m + 2 - (m + 1) = 1 by omega, List.drop_one, ← he, ← List.dropLast_eq_take] at hw
  cases B with
  | nil => simp at hb
  | cons c t =>
    have ht := constant_of_shift c t hw
    have hl : t.length = m + 1 := by simpa using hb
    refine ⟨c, ?_⟩
    change c :: t = List.replicate ((m + 1) + 1) c
    rw [List.replicate_succ, ← hl]; exact congrArg (List.cons c) ht

private theorem penultimate_cross {B : List Bool} {m : ℕ} (c : Bool) (hb : B.length = m + 2)
    (h : m + 1 ∈ corrSet (run (m + 2) c) B) : B = run (m + 2) c ∨ B = switchEnd (m + 1) c := by
  have ht := (mem_filter.mp h).2
  rw [List.length_replicate, run_drop (Nat.le_succ (m + 1)) c] at ht
  have hn : B ≠ [] := by intro h; simp [h] at hb
  have hpre : B.dropLast = run (m + 1) c := by rw [List.dropLast_eq_take, hb]; exact ht.symm
  have hs := B.dropLast_append_getLast hn
  rw [hpre] at hs
  by_cases e : B.getLast hn = c
  · left; rw [e, ← List.replicate_succ'] at hs; exact hs.symm
  · right; exact hs.symm.trans (by rw [Bool.eq_not_of_ne e])

private theorem strict_gap {B : List Bool} {m : ℕ} (c : Bool) (hb : B.length = m + 2)
    (hn : B ≠ run (m + 2) c) (ho : B ≠ run (m + 2) (!c)) (ht : B ≠ switchEnd (m + 1) c) :
    K B B - K B (run (m + 2) c) < K (run (m + 2) c) (run (m + 2) c) - K (run (m + 2) c) B := by
  let A := run (m + 2) c
  have ha : A.length = m + 2 := by simp [A]
  have notBB : m + 1 ∉ corrSet B B := by
    intro hh; obtain ⟨d, hd⟩ := penultimate_self hb hh
    by_cases he : d = c
    · exact hn (he ▸ hd)
    · exact ho ((Bool.eq_not_of_ne he) ▸ hd)
  have notAB : m + 1 ∉ corrSet A B := fun h => (penultimate_cross c hb h).elim hn ht
  have hBB : corrSet B B ⊆ insert (m + 2) (Icc 1 m) := by
    intro r hr; obtain ⟨hh, _⟩ := mem_filter.mp hr
    rw [mem_Icc, hb, min_self] at hh
    have hne : r ≠ m + 1 := fun he => notBB (he ▸ hr)
    rw [mem_insert, mem_Icc]; omega
  have hAB : corrSet A B ⊆ Icc 1 m := by
    intro r hr; obtain ⟨hh, _⟩ := mem_filter.mp hr
    rw [mem_Icc, ha, hb, min_self] at hh
    have h₁ : r ≠ m + 1 := fun he => notAB (he ▸ hr)
    have h₂ : r ≠ m + 2 := fun he => not_full ha hb hn.symm (he ▸ hr)
    rw [mem_Icc]; omega
  have bb := wmono hBB
  have ab := wmono hAB
  have he : W (insert (m + 2) (Icc 1 m)) = 2 ^ (m + 1) + (2 ^ m - 1) := by
    rw [W, sum_insert (by simp)]; change _ + W _ = _; rw [wall]; simp
  rw [he] at bb; rw [wall] at ab
  change K B B ≤ _ at bb; change K (run (m + 2) c) B ≤ _ at ab
  rw [run_self]; simp only [pow_succ] at *; linarith [nonneg B (run (m + 2) c)]

private theorem runs_ne (m : ℕ) (c : Bool) : run (m + 1) c ≠ run (m + 1) (!c) := by
  simp [run, List.replicate_succ]

/-- **All replies to a constant opening in flipped Penney-Ante.**
Let $n\ge3$ and toss independent fair bits using the binary probability measure $\nu$.
The first mover announces $n$ copies of bit $c$; the second mover observes them and announces
any distinct length-$n$ word $B$. The first player wins when $B$ finishes first. This win
probability is at least $1/2$. It equals $1/2$ exactly for the opposite constant word and for
the word formed by changing just the last bit of the announcement. The retained prefix length
$n-1$ is nonnegative because $n\ge3$.

Source: Reed Phillips and A. J. Hildebrand, [arXiv:2107.06952v1](https://arxiv.org/abs/2107.06952v1),
14 July 2021, §6, Lemma 6.1(i)–(ii), pp. 20–21, equations (6.3)–(6.11). -/
theorem constant_replies (ν : Measure Bool) [IsProbabilityMeasure ν] (hν : IsUniformLetterLaw ν)
    {n : ℕ} (hn : 3 ≤ n) (c : Bool) {B : List Bool} (hb : B.length = n)
    (hne : B ≠ List.replicate n c) :
    1 / 2 ≤ win ν (List.replicate n c) B ∧
      (win ν (List.replicate n c) B = 1 / 2 ↔
        B = List.replicate n (!c) ∨ B = List.replicate (n - 1) c ++ [!c]) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have cmp := odds_compare ν hν (n := m + 1)
    (List.length_replicate (n := m + 2) (a := c)) hb hne.symm
  change (1 / 2 : ℝ) ≤ win ν (run (m + 2) c) B ∧
    (win ν (run (m + 2) c) B = 1 / 2 ↔ B = run (m + 2) (!c) ∨ B = switchEnd (m + 1) c)
  by_cases h : B = run (m + 2) (!c)
  · subst B
    have he := cmp.1.mpr (by rw [run_self, run_self, diff_runs,
      show K (run (m + 2) (!c)) (run (m + 2) c) = 0 by simpa using diff_runs (!c) (m + 2)])
    exact ⟨he.ge, iff_of_true he (Or.inl rfl)⟩
  by_cases h' : B = switchEnd (m + 1) c
  · subst B
    obtain ⟨ha, hba, hbb⟩ := switch_scores c (m + 1)
    have he := cmp.1.mpr (by rw [run_self, ha, hba, hbb, pow_succ (2 : ℚ) (m + 1)]; ring)
    exact ⟨he.ge, iff_of_true he (Or.inr rfl)⟩
  have hl := cmp.2.mpr (strict_gap c hb hne h h')
  exact ⟨hl.le, iff_of_false hl.ne' (not_or.mpr ⟨h, h'⟩)⟩

/-- **A constant reply defeats every nonconstant opening.**
In the flipped race on independent tosses with fair binary law $\nu$, suppose the first
player publicly announces a nonconstant word $A$ of length $n\ge3$. The second player can
name a distinct length-$n$ constant word that brings the first player's probability of winning
strictly below $1/2$. Winning for the first player means that the second word occurs earlier.

Source: Phillips and Hildebrand, [arXiv:2107.06952v1](https://arxiv.org/abs/2107.06952v1),
14 July 2021, §6, Lemma 6.1(iii) and its proof, pp. 20–21. -/
theorem constant_counter (ν : Measure Bool) [IsProbabilityMeasure ν] (hν : IsUniformLetterLaw ν)
    {A : List Bool} {n : ℕ} (ha : A.length = n) (hn : 3 ≤ n) (hnc : ∀ c, A ≠ List.replicate n c) :
    ∃ c : Bool, A ≠ List.replicate n c ∧ win ν A (List.replicate n c) < 1 / 2 := by
  have hd : switchEnd (n - 1) true ≠ switchEnd (n - 1) false := by
    intro hh; have := congrArg List.getLast? hh; simp [List.getLast?_append] at this
  obtain ⟨c, hc⟩ : ∃ c, A ≠ switchEnd (n - 1) c := by
    by_cases hh : A = switchEnd (n - 1) true
    · exact ⟨false, fun h => hd (hh.symm.trans h)⟩
    · exact ⟨true, hh⟩
  obtain ⟨hge, he⟩ := constant_replies ν hν hn c ha (hnc c)
  have hnot := mt he.mp (not_or.mpr ⟨hnc (!c), hc⟩)
  have hA : A ≠ [] := by intro hh; simp [hh] at ha; omega
  have hs := win_add_swap ν hν hA (ha.trans List.length_replicate.symm) (hnc c)
  exact ⟨c, hnc c, by linarith only [hs, lt_of_le_of_ne hge (Ne.symm hnot)]⟩

/-- **Worst-case winning probability after a public choice.**
For a binary probability law $\nu$ and a nonempty first word $A$, take the infimum of the
first player's flipped win probabilities over distinct binary replies of the same length.
The reply is chosen after observing $A$. Both waiting times use the same independent sequence
of tosses, and the earlier appearance of the reply wins for the first player.

Source: Phillips and Hildebrand, [arXiv:2107.06952v1](https://arxiv.org/abs/2107.06952v1),
14 July 2021, Theorem 4 and §6, equation (6.1). -/
noncomputable def security (ν : Measure Bool) [IsProbabilityMeasure ν] (A : List Bool) : ℝ :=
  sInf {p | ∃ B : List Bool, B.length = A.length ∧ B ≠ A ∧ win ν A B = p}

private theorem security_le (ν : Measure Bool) [IsProbabilityMeasure ν] {A B : List Bool}
    (hl : B.length = A.length) (hn : B ≠ A) : security ν A ≤ win ν A B :=
  csInf_le ⟨0, fun _ ⟨_, _, _, he⟩ => he ▸ ENNReal.toReal_nonneg⟩ ⟨B, hl, hn, rfl⟩

/-- **Exactly two optimal first words in flipped Penney-Ante.**
Fix a length $n\ge3$ and an independent sequence of flips with fair binary probability law
$\nu$. The first player publicly chooses $A$ of length $n$ and wants it to occur later than the
distinct length-$n$ reply chosen by the second player. Against optimal response the first
player's winning probability never exceeds $1/2$. It reaches $1/2$ precisely for the two
constant words, all heads and all tails.

Source: Reed Phillips and A. J. Hildebrand, [arXiv:2107.06952v1](https://arxiv.org/abs/2107.06952v1),
14 July 2021, Theorem 4, p. 8, and §6, Lemma 6.1, pp. 20–21. -/
theorem optimal_first_words (ν : Measure Bool) [IsProbabilityMeasure ν] (hν : IsUniformLetterLaw ν)
    {A : List Bool} {n : ℕ} (hn : 3 ≤ n) (ha : A.length = n) :
    security ν A ≤ 1 / 2 ∧ (security ν A = 1 / 2 ↔ ∃ c : Bool, A = List.replicate n c) := by
  by_cases hc : ∃ c : Bool, A = List.replicate n c
  · obtain ⟨c, rfl⟩ := hc
    have hd : run n (!c) ≠ run n c := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact (runs_ne m c).symm
    have he := (constant_replies ν hν hn c List.length_replicate hd).2.mpr (Or.inl rfl)
    have hub := security_le ν (A := run n c) (B := run n (!c)) (by simp) hd
    rw [he] at hub
    have hlb : 1 / 2 ≤ security ν (run n c) := by
      unfold security
      refine le_csInf ?_ ?_
      · exact ⟨win ν (run n c) (run n (!c)), run n (!c), by simp, hd, rfl⟩
      rintro _ ⟨B, hb, hne, rfl⟩
      exact (constant_replies ν hν hn c (hb.trans ha) hne).1
    exact ⟨hub, iff_of_true (le_antisymm hub hlb) ⟨c, rfl⟩⟩
  · obtain ⟨c, hd, hlt⟩ := constant_counter ν hν ha hn (fun c h => hc ⟨c, h⟩)
    have hl := (security_le ν (List.length_replicate.trans ha.symm) hd.symm).trans_lt hlt
    exact ⟨hl.le, iff_of_false hl.ne hc⟩

end Domains.Biology.ComputationalBiology.FlippedPenney
