/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.SeparationDistance
public import MathlibExt.Probability.TotalVariationDistance
import MathlibExt.InformationTheory.HockeyStickDivergence
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Finset.Sort
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Mixing and untouched cards in the random-to-top shuffle

Start from increasing order. Each uniform label request moves that card to the top,
leaving every other card in its previous relative order. A displayed deck consists of
the requested cards in decreasing order of last request, followed by the untouched cards
in increasing order. The untouched part may be strictly shorter than the deck's longest
increasing bottom suffix.

Let $M$ count the untouched cards and let $s$ be that observed suffix length. The deck's
likelihood relative to uniform is $R_t(s)=\sum_{m=0}^s m!\Pr(M=m)$. To see why, relabel
last-request orders of equal length: when $M=m$, all ordered touched prefixes have the
same number of request words. A deck accepts such a prefix exactly when its final $m$
cards are increasing. Under uniform order the latter event has probability $1/m!$.

Separation is $1-\Pr(M=0)-\Pr(M=1)$. Total variation is attained by the event
$R_t(s)<1$, a threshold in $s$. In the window $t/n-\log n\to c$ the ratio at fixed $s$
tends to $e^{-\lambda}\sum_{m=0}^s\lambda^m$ with $\lambda=e^{-c}$. Summing the bounded
deficits $(1-R_t(s))_+$ against the uniform suffix distribution gives the limiting
total variation, without bounding the surplus of very unlikely long suffixes. At $c=0$
total variation is asymptotically half the separation.

Source: David A. Levin and Yuval Peres, with contributions by Elizabeth L. Wilmer,
*Markov Chains and Mixing Times*, second edition,
[§6.5.4, pp. 82–83](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=98),
for the chain and its time reversal. Proposition 7.15 (§7.4.1, pp. 96–97) and §18.1
(p. 261) treat bounds and cutoff for top-to-random. The exact suffix likelihood and the
distance profiles here are not attributed to those results.
-/

open Finset Function Filter Topology MeasureTheory
namespace MathlibExt.Probability.RandomToTopUntouchedSuffix

/-- **A deck in display order.** Each card occurs exactly once; the head is the top.

Source: Levin–Peres with Wilmer, *Markov Chains and Mixing Times*, second edition,
[§6.5.4, pp. 82–83](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=98). -/
public abbrev Deck (n : ℕ) := {l : List (Fin n) // l.Perm (List.finRange n)}

/-- **All labeled decks.** Enumerate the permutations of the initial increasing list.

Source: the finite state space in Levin–Peres–Wilmer §6.5.4. -/
public instance deckFintype (n : ℕ) : Fintype (Deck n) :=
  Fintype.ofFinset (p := {l | l.Perm (List.finRange n)}) (List.finRange n).permutations.toFinset
      (by intro l; simp)

private lemma cardD (n : ℕ) : Fintype.card (Deck n) = n.factorial := by
  calc
    _ = (List.finRange n).permutations.toFinset.card := Fintype.card_ofFinset (p :=
        {l | l.Perm (List.finRange n)}) _ _
    _ = _ := by
      rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (List.nodup_finRange n)),
        List.length_permutations, List.length_finRange]

private lemma nodupD {n} (s : Deck n) : s.val.Nodup :=
    s.property.nodup_iff.mpr (List.nodup_finRange n)

private lemma lenD {n} (s : Deck n) : s.val.length = n :=
    s.property.length_eq.trans (List.length_finRange ..)

private lemma memD {n} (s : Deck n) (a : Fin n) : a ∈ s.val :=
    s.property.mem_iff.mpr (List.mem_finRange _)

/-- **Increasing initial deck.**

Source: defined here; the shuffle starts from the deck in increasing order. -/
public instance deckInhabited (n : ℕ) : Inhabited (Deck n) := ⟨⟨List.finRange n, .refl _⟩⟩

private def off {α} [DecidableEq α] (a : α) (l : List α) := l.filter (fun x ↦ decide (x ≠ a))

private def step {α} [DecidableEq α] (a : α) (l : List α) := a :: off a l

private lemma mem_step {α} [DecidableEq α] (a b : α) (l : List α) : b ∈ step a l ↔ b = a ∨ b ∈ l :=
    by
  simp [step, off]
  tauto

private lemma ndstep {α} [DecidableEq α] (a : α) {l : List α} (hl : l.Nodup) : (step a l).Nodup :=
    by
  simp [step, off, hl.filter]

/-- **Move the named card to the top.** Remove it from its old position, preserving the
order of all other cards.

Source: Levin–Peres–Wilmer §6.5.4. -/
@[expose] public def move {n} (a : Fin n) (s : Deck n) : Deck n :=
  ⟨a :: s.val.erase a, (List.perm_cons_erase (s.property.mem_iff.mpr (List.mem_finRange
      a))).symm.trans s.property⟩

private lemma move_val {n} (a : Fin n) (s : Deck n) : (move a s).val = step a s.val := by
  change a :: s.val.erase a = _
  rw [(nodupD s).erase_eq_filter]
  unfold step off
  congr 1

/-- **Displayed deck after the requests.** Execute the named moves in chronological order
on the increasing deck. Requests are labels, not predetermined positions.

Source: Levin–Peres–Wilmer §6.5.4. -/
@[expose] public def display {n t} (w : Fin t → Fin n) : Deck n :=
  (List.ofFn w).foldl (fun s a ↦ move a s) ⟨List.finRange n, .refl _⟩

/-- **Untouched population.** Count the labels not requested by time $t$.

Source: the uniform label-request model in Levin–Peres–Wilmer §6.5.4. -/
@[expose] public def untouched {n t} (w : Fin t → Fin n) := n - (univ.image w).card
/-! ## Last-request order and the untouched tail -/

private def recList {α} [DecidableEq α] : List α → List α
  | [] =>
    []
  | a :: w =>
    step a (recList w)

private lemma rec_mem {α} [DecidableEq α] (w : List α) (a : α) : a ∈ recList w ↔ a ∈ w := by
  induction w with
  | nil =>
    simp [recList]
  | cons b w ih =>
    simp [recList, mem_step, ih]

private lemma rec_nd {α} [DecidableEq α] (w : List α) : (recList w).Nodup := by
  induction w with
  | nil =>
    simp [recList]
  | cons b w ih =>
    exact ndstep _ ih

private def recent {t n} (w : Fin t → Fin n) := recList (List.ofFn w).reverse

private def complete {n} (l : List (Fin n)) := l ++ (List.finRange n).filter (fun a ↦
    decide (a ∉ l))

private lemma finish_step {n} (l : List (Fin n)) (a : Fin n) : step a (complete l) =
    complete (step a l) := by
  unfold complete
  change a :: (l ++ _).filter _ = (a :: l.filter _) ++ _
  rw [List.filter_append, List.cons_append]
  congr 2
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  simp only [mem_step]
  by_cases e : x = a <;> by_cases h : x ∈ l <;> simp [e, h]

private lemma output {t n} (w : Fin t → Fin n) : (display w).val = complete (recent w) := by
  have eq (l : List (Fin n)) : (l.reverse.foldl (fun (s : Deck n) a ↦ move a s) ⟨List.finRange n,
      .refl _⟩).val = complete (recList l) := by
    induction l with
    | nil =>
      simp [recList, complete]
    | cons a l ih =>
      rw [List.reverse_cons, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, move_val, ih, finish_step]
      rfl
  simpa [display, recent] using eq (List.ofFn w).reverse

private lemma recent_mem {t n} (w : Fin t → Fin n) (a : Fin n) : a ∈ recent w ↔ ∃ i, w i = a := by
  simp [recent, rec_mem, List.mem_ofFn]

private lemma recent_len {t n} (w : Fin t → Fin n) : (recent w).length = (univ.image w).card := by
  have nd : (recent w).Nodup := rec_nd _
  rw [← List.toFinset_card_of_nodup nd]
  congr 1
  ext a
  simp [recent_mem]

private lemma recent_map {t n} (e : Equiv.Perm (Fin n)) (w : Fin t → Fin n) : recent (e ∘ w) =
    (recent w).map e := by
  have eq (l : List (Fin n)) : recList (l.map e) = (recList l).map e := by
    induction l with
    | nil =>
      rfl
    | cons a l ih =>
      simp only [List.map_cons, recList, ih, step, off, List.filter_map, List.map_cons,
        Function.comp_def, e.injective.ne_iff]
  rw [recent, ← List.map_ofFn, ← List.map_reverse, eq]
  rfl

private lemma recent_bound {t n} (w : Fin t → Fin n) : (recent w).length ≤ n := by
  rw [recent_len]
  simpa using card_le_univ (univ.image w)

private abbrev good {n} (s : Deck n) (m : ℕ) := (s.val.drop (n - m)).SortedLT

/-- **Length of the longest increasing bottom suffix.** The largest $m\le n$ such that the
labels of the bottom $m$ cards of the deck increase from top to bottom.

Source: defined here for the move-to-front chain. -/
@[expose] public def suffix {n} (s : Deck n) := ((range (n + 1)).filter (fun m ↦
    (s.val.drop (n - m)).Pairwise (· < ·))).sup id

private lemma good_zero {n} (s : Deck n) : good s 0 := by
  simp [List.sortedLT_iff_pairwise, good, List.drop_eq_nil_of_le (show s.val.length ≤ n from
    (lenD s).le)]

private lemma good_iff {n} (s : Deck n) {m} (hm : m ≤ n) : good s m ↔ m ≤ suffix s := by
  classical
  let T := (range (n + 1)).filter (fun k ↦ (s.val.drop (n - k)).Pairwise (· < ·))
  have mem (k) : k ∈ T ↔ k ≤ n ∧ good s k := by
    simp [T, good, List.sortedLT_iff_pairwise]
  constructor
  · intro h
    exact le_sup (f := id) ((mem m).mpr ⟨hm, h⟩)
  · intro h
    by_cases z : m = 0
    · subst m
      exact good_zero _
    · obtain ⟨k, hk, e⟩ := (Finset.le_sup_iff (by omega : 0 < m)).mp h
      obtain ⟨fit, g⟩ := (mem k).mp hk
      change m ≤ k at e
      have eq : n - m = (n - k) + (k - m) := by
        omega
      unfold good at *
      rw [eq, ← List.drop_drop]
      exact g.pairwise.drop.sortedLT

private lemma suffix_bd {n} (s : Deck n) : suffix s ≤ n := by
  apply Finset.sup_le
  intro k hk
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)

private lemma tail_sorted {n} (l : List (Fin n)) : ((List.finRange n).filter (fun a ↦
    decide (a ∉ l))).SortedLT := ((List.sortedLT_finRange n).pairwise.filter _).sortedLT

private lemma completed {n} {l : List (Fin n)} (hl : l.Nodup) : (complete l).Perm (List.finRange n)
    := by
  let T := (List.finRange n).filter (fun a ↦ decide (a ∉ l))
  have nd : (l ++ T).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hl, (List.nodup_finRange n).filter _, ?_⟩
    rintro a ha b hb rfl
    exact (of_decide_eq_true (List.mem_filter.mp hb).2) ha
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).mpr
  intro a
  simp [T, List.mem_finRange]
  tauto

private lemma complete_take {n} (s : Deck n) {m} (ok : good s m) : complete (s.val.take (n - m)) =
    s.val := by
  let l := s.val.take (n - m)
  let u := s.val.drop (n - m)
  have split : l ++ u = s.val := List.take_append_drop ..
  have nd := List.nodup_append.mp (split ▸ nodupD s : (l ++ u).Nodup)
  have e : (List.finRange n).filter (fun a ↦ decide (a ∉ l)) = u := (tail_sorted l).eq_of_mem_iff ok
      (fun a ↦ by simp only [List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]; have mem : a ∈ l ∨ a ∈ u := List.mem_append.mp (split ▸ memD s a); exact
      ⟨fun h ↦ mem.resolve_left h, fun h ha ↦ nd.2.2 a ha a h rfl⟩)
  exact (congrArg (l ++ ·) e).trans split

private def asEmb {n k} (l : List (Fin n)) (nd : l.Nodup) (h : l.length = k) : Fin k ↪ Fin n :=
    ⟨fun i ↦ l.get (i.cast h.symm), fun _ _ e ↦ Fin.ext (congrArg (fun i : Fin l.length ↦
    i.val) (nd.get_inj_iff.mp e))⟩

private lemma asEmb_spec {n k} (l : List (Fin n)) (nd : l.Nodup) (h : l.length =
    k) : List.ofFn (asEmb l nd h) = l := by
  subst k
  simp [asEmb]

private def frontEmb {n m} (s : Deck n) : Fin (n - m) ↪ Fin n :=
    asEmb _ ((nodupD s).sublist (List.take_sublist ..)) (by rw [List.length_take, lenD, min_eq_left
    (Nat.sub_le ..)])

private lemma plen {n m} (s : Deck n) : List.ofFn (frontEmb (m := m) s) =
    s.val.take (n - m) := asEmb_spec ..

private lemma cut_drop {α} {k} (l h : List α) (e : l.length = k) : (l ++ h).drop k = h := by
  subst k
  exact List.drop_left

private lemma cut_take {α} {k} (l h : List α) (e : l.length = k) : (l ++ h).take k = l := by
  subst k
  exact List.take_left

private abbrev eligible {n} (m : ℕ) := {s : Deck n // good s m}

private def eligEquiv (n m : ℕ) : eligible (n := n) m ≃ (Fin (n - m) ↪ Fin n) where
  toFun z := frontEmb (m := m) z.val
  invFun e := ⟨⟨complete (List.ofFn e), completed (List.nodup_ofFn.mpr e.injective)⟩, by
    change ((List.ofFn e ++ _).drop (n - m)).SortedLT
    rw [cut_drop _ _ List.length_ofFn]
    exact tail_sorted _⟩
  left_inv := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    change complete (List.ofFn (frontEmb (m := m) z.val)) = _
    rw [plen, complete_take z.val z.property]
  right_inv := by
    intro e
    apply DFunLike.coe_injective
    apply List.ofFn_injective
    rw [plen]
    change (List.ofFn e ++ _).take (n - m) = _
    exact cut_take _ _ List.length_ofFn

private lemma cardGood (n m : ℕ) : (univ.filter (fun s : Deck n ↦ good s m)).card =
    n.descFactorial (n - m) := by
  have H := Fintype.card_congr (eligEquiv n m)
  simpa only [eligible, Fintype.card_subtype, Fintype.card_embedding_eq, Fintype.card_fin] using H

noncomputable section

private def index {n} (s : Deck n) : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (asEmb s.val (nodupD s) (lenD s)) (asEmb s.val (nodupD s) (lenD
    s)).injective.bijective_of_finite

private lemma index_spec {n} (s : Deck n) : List.ofFn (index s) = s.val :=
    asEmb_spec s.val (nodupD s) (lenD s)

private lemma rename {n} (s z : Deck n) : ∃ e : Equiv.Perm (Fin n), s.val.map e = z.val := by
  let e := (index s).symm.trans (index z)
  refine ⟨e, ?_⟩
  rw [← index_spec s, ← index_spec z, List.map_ofFn]
  congr 1
  funext i
  simp [e]

private lemma miss_len {n t} (w : Fin t → Fin n) : untouched w = n - (recent w).length := by
  rw [recent_len, untouched]

private lemma elig_play {n t} (w : Fin t → Fin n) : good (display w) (untouched w) := by
  unfold good
  rw [output, miss_len, Nat.sub_sub_self (recent_bound w)]
  unfold complete
  rw [List.drop_left]
  exact tail_sorted _

private lemma eq_pre {n t m} (w : Fin t → Fin n) (s : Deck n) (hu : untouched w =
    m) (ok : good s m) :
    display w = s ↔ recent w = s.val.take (n - m) := by
  have h : n - m = (recent w).length := by
    rw [← hu, miss_len, Nat.sub_sub_self (recent_bound w)]
  constructor
  · rintro rfl
    rw [output, h, complete, List.take_left]
  · intro e
    apply Subtype.ext
    rw [output, e, complete_take s ok]

private abbrev W (n t : ℕ) := Fin t → Fin n
/-! ## Relabeling the touched prefix -/

private def tally (n t m : ℕ) (s : Deck n) := (univ.filter (fun w : W n t ↦ display w = s ∧
    untouched w = m)).card

private def missingN (n t m : ℕ) := (univ.filter (fun w : W n t ↦ untouched w = m)).card

private lemma same {n t m} {s z : Deck n} (hs : good s m) (hz : good z m) : tally n t m s =
    tally n t m z := by
  obtain ⟨e, h⟩ := rename s z
  let E := Equiv.arrowCongr (Equiv.refl (Fin t)) e
  have miss (w : W n t) : untouched (E w) = untouched w := by
    change untouched (e ∘ w) = _
    rw [miss_len, miss_len, recent_map, List.length_map]
  have assoc (w : W n t) : display (E w) = z ∧ untouched (E w) = m ↔ display w = s ∧ untouched w =
      m := by
    rw [miss]
    by_cases hw : untouched w = m
    · simp only [hw, and_true]
      rw [eq_pre _ z ((miss w).trans hw) hz, eq_pre _ s hw hs]
      change recent (e ∘ w) = _ ↔ _
      rw [recent_map, ← h, ← List.map_take]
      exact (List.map_injective_iff.mpr e.injective).eq_iff
    · simp [hw]
  unfold tally
  rw [card_filter, card_filter, ← E.sum_comp (fun w ↦ if display w = z ∧ untouched w =
    m then 1 else 0)]
  apply sum_congr rfl
  intro w _
  simp [assoc]

private lemma bad {n t m} {s : Deck n} (h : ¬ good s m) : tally n t m s = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨eq, hu⟩ := (mem_filter.mp hw).2
  exact h (eq ▸ hu ▸ elig_play w)

private lemma total_tally (n t m) : (∑ s : Deck n, tally n t m s) = missingN n t m := by
  unfold tally missingN
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases h : untouched w = m <;> simp [h]

private lemma count_id {n t m} (s : Deck n) (le : m ≤ n) :
    n.factorial * tally n t m s = if m ≤ suffix s then m.factorial * missingN n t m else 0 := by
  by_cases ok : good s m
  · rw [ite_eq_left ((good_iff s le).mp ok), ← total_tally]
    have row (z : Deck n) : tally n t m z = if good z m then tally n t m s else 0 := by
      split_ifs with h
      · exact same h ok
      · exact bad h
    rw [sum_congr rfl (fun z _ ↦ row z)]
    rw [← sum_filter, sum_const, nsmul_eq_mul, cardGood n m, ← mul_assoc]
    have f := Nat.factorial_mul_descFactorial (Nat.sub_le n m)
    rw [Nat.sub_sub_self le] at f
    change _ = m.factorial * n.descFactorial (n - m) * _
    rw [f]
  · rw [ite_eq_right (fun h ↦ ok ((good_iff s le).mpr h)), bad ok, mul_zero]

/-- **Discrete deck events.** Every set of displayed decks is measurable.

Source: the finite-state chain of Levin–Peres–Wilmer §6.5.4. -/
public instance deckSpace (n) : MeasurableSpace (Deck n) := ⊤

/-- **Discrete measurability of the deck space.**

Source: the finite-state chain of Levin–Peres–Wilmer §6.5.4. -/
public instance deckDiscrete (n) : DiscreteMeasurableSpace (Deck n) := ⟨fun _ ↦ trivial⟩

private def fair (α : Type*) [Fintype α] [Nonempty α] : PMF α := PMF.ofFintype (fun _ ↦
    (Fintype.card α : ENNReal)⁻¹) (by rw [sum_const, card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel
    (by exact_mod_cast Fintype.card_ne_zero) (by simp)])

private lemma fair_mass {α} [Fintype α] [Nonempty α] (a : α) : ((fair α) a).toReal = 1 /
    (Fintype.card α : ℝ) := by
  simp [fair, one_div]

/-- **Uniform comparison deck.** Every one of the $n!$ display orders has equal mass.

Source: Levin–Peres–Wilmer §6.5.4, uniform requests. -/
public def uniformDeck (n : ℕ) : PMF (Deck n) := fair _

/-- **Uniform requests.** For $n\ge1$, draw each length-$t$ word with probability $n^{-t}$.

Source: uniform requests in Levin–Peres–Wilmer §6.5.4. -/
public def wordLaw (n t : ℕ) [NeZero n] : PMF (Fin t → Fin n) := fair _

/-- **Law of the shuffled deck.** For $n\ge1$, push the uniform law on all request words
through the actual sequence of moves; the initial order is increasing.

Source: Levin–Peres–Wilmer §6.5.4. -/
public def shuffle (n t : ℕ) [NeZero n] : PMF (Deck n) := (wordLaw n t).map display

/-- **Untouched-count law for a nonempty deck.** This is the uniform request-word mass
for exactly $m$ unrequested labels. If $n=0$ and $t>0$, no request word exists; the
formula returns zero for every $m$ and does not describe a probability law.

Source: defined here from uniform request words. -/
public def missed (n t m : ℕ) : ℝ := (missingN n t m : ℝ) / (n : ℝ) ^ t

/-- **Suffix likelihood ratio.** For a suffix length $s$,
$R_t(s)=\sum_{m=0}^{s} m!\,\Pr(M=m)$, where $\Pr(M=m)$ is `missed n t m`, the uniform
request-word mass of exactly $m$ unrequested labels.

Source: derived here by counting request words with prescribed displayed deck. -/
@[expose] public def ratio (n t s : ℕ) := ∑ m ∈ range (s + 1), (m.factorial : ℝ) * missed n t m

private lemma u_mass {n} (s : Deck n) : ((uniformDeck n) s).toReal = 1 / (n.factorial : ℝ) := by
  rw [uniformDeck, fair_mass, cardD]

private lemma push_count {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β] (f : α →
    β) (v : β) : (((fair α).map f) v).toReal = ((univ.filter (fun a ↦ f a = v)).card : ℝ) /
    (Fintype.card α : ℝ) := by
  classical
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  swap
  · intro i _
    split_ifs <;> simp [PMF.apply_ne_top]
  rw [card_filter, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro a _
  by_cases eq : f a = v
  · simp [eq, fair_mass]
  · simp [eq, Ne.symm eq]

private lemma deck_sum {n t} [NeZero n] (s : Deck n) : ((shuffle n t) s).toReal = (∑ m ∈ range (n +
    1), (tally n t m s : ℝ)) / (n : ℝ) ^ t := by
  rw [shuffle, wordLaw, push_count]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← Nat.cast_sum]
  congr 2
  unfold tally
  let B := univ.filter (fun w : W n t ↦ display w = s)
  have eq m : (univ.filter (fun w : W n t ↦ display w = s ∧ untouched w = m)) = B.filter (fun w ↦
      untouched w = m) := by
    ext w
    simp [B]
  simp_rw [eq]
  rw [sum_card_fiberwise_eq_card_filter]
  symm
  apply congrArg Finset.card
  apply filter_eq_self.mpr
  intro w _
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le ..))

private lemma jointReal {n t m} (s : Deck n) : (n.factorial : ℝ) * ((tally n t m s : ℝ) /
    (n : ℝ) ^ t) = if m ≤ suffix s then m.factorial * missed n t m else 0 := by
  by_cases fit : m ≤ n
  · rw [← mul_div_assoc, ← Nat.cast_mul, count_id s fit]
    split_ifs <;> simp [missed, mul_div_assoc]
  · have no (w : W n t) : untouched w ≠ m := by
      unfold untouched
      omega
    simp [tally, no, show ¬ m ≤ suffix s by have := suffix_bd s; omega]

/-- **Joint deck and untouched-count mass.** Let $n\ge1$, draw a request word uniformly
among the $n^t$ words of length $t$, and let $M$ be the number of labels it never names. For a
deck $\sigma$ with longest increasing bottom suffix of length $S(\sigma)$, the probability that
the displayed deck is $\sigma$ and $M=m$, divided by the uniform mass of $\sigma$, equals
$m!\Pr(M=m)$ if $m\le S(\sigma)$ and $0$ otherwise.

Source: derived here from the labeled move-to-front update. -/
public theorem joint_likelihood {n t m : ℕ} [NeZero n] (s : Deck n) :
    ((PMF.map (fun w : Fin t → Fin n ↦ (display w, untouched w)) (wordLaw n t)) (s, m)).toReal /
        ((uniformDeck n) s).toReal = if m ≤ suffix s then m.factorial * missed n t m else 0 := by
  rw [wordLaw, push_count, u_mass, one_div, div_inv_eq_mul, mul_comm]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have e : (univ.filter (fun w : W n t ↦ (display w, untouched w) = (s, m))).card = tally n t m s :=
      by
    simp [tally, Prod.mk.injEq]
  rw [e]
  exact jointReal s

/-- **Deck likelihood depends only on its increasing suffix.** Let $n\ge1$, let $P_t$ be the
law of the displayed deck after $t$ uniform requests and $U$ the uniform law on decks, and let
$M$ be the number of labels no request names. For every deck $\sigma$,
$P_t(\sigma)/U(\sigma)=R_t(S(\sigma))=\sum_{m=0}^{S(\sigma)} m!\,\Pr(M=m)$, where $S(\sigma)$ is
the length of its longest increasing bottom suffix.

Source: derived here by summing the joint masses over the untouched counts. -/
public theorem deck_likelihood {n t} [NeZero n] (s : Deck n) : ((shuffle n t) s).toReal /
    ((uniformDeck n) s).toReal = ratio n t (suffix s) := by
  rw [deck_sum, u_mass, one_div, div_inv_eq_mul, mul_comm, sum_div, mul_sum]
  simp_rw [jointReal]
  rw [← sum_filter]
  unfold ratio
  congr 1
  ext m
  simp only [mem_filter, mem_range]
  have := suffix_bd s
  omega

/-- **Conditional count from a displayed deck.** Let $n\ge1$ and start with $n$ cards labelled
$0,\dots,n-1$ in increasing order from top to bottom and, $t$ times in turn, choose a label
uniformly at random, independently of the earlier choices, and move that card to the top. Let $P_t$
be the law of the resulting deck, $M$ the number of labels never chosen, $S(\sigma)$ the largest
$m\le n$ such that the bottom $m$ cards of a deck $\sigma$ increase from top to bottom, and
$R_t(s)=\sum_{k=0}^{s}k!\Pr(M=k)$. For a deck $\sigma$, the probability that the resulting deck is
$\sigma$ and $M=m$, divided by $P_t(\sigma)$, equals $m!\Pr(M=m)/R_t(S(\sigma))$ if $m\le S(\sigma)$
and $0$ if $m>S(\sigma)$. Division by zero is read as zero.

Source: derived here by division of the finite joint and deck masses. -/
public theorem posterior {n t m : ℕ} [NeZero n] (s : Deck n) :
    ((PMF.map (fun w : Fin t → Fin n ↦ (display w, untouched w)) (wordLaw n t)) (s, m)).toReal /
        ((shuffle n t) s).toReal = (if m ≤ suffix s then m.factorial * missed n t m else 0) /
        ratio n t (suffix s) := by
  rw [← joint_likelihood, ← deck_likelihood (t := t) s, u_mass]
  field_simp

/-! ## Probability distances on the deck space -/

private lemma monoR (n t : ℕ) : Monotone (ratio n t) := by
  intro a b le
  apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ le))
  intro i _ _
  unfold missed
  positivity

private lemma nonnegR (n t s : ℕ) : 0 ≤ ratio n t s := by
  unfold ratio missed
  positivity

private lemma one_le_S {n} [NeZero n] (s : Deck n) : 1 ≤ suffix s := by
  apply (good_iff s (NeZero.pos n)).mp
  unfold good
  have h : (s.val.drop (n - 1)).length = 1 := by
    rw [List.length_drop, lenD, Nat.sub_sub_self (NeZero.pos n)]
  cases he : s.val.drop (n - 1) with
  | nil =>
    simp [he] at h
  | cons a l =>
    have z : l = [] := by
      rw [he, List.length_cons] at h
      exact List.length_eq_zero_iff.mp (by omega)
    simp [z, List.sortedLT_iff_pairwise]

private lemma tailN {n m} (le : m ≤ n) : (univ.filter (fun s : Deck n ↦ m ≤ suffix s)).card =
    n.descFactorial (n - m) := by
  simpa only [← good_iff _ le] using (cardGood n m)

private lemma tailP {n m} (le : m ≤ n) : ((univ.filter (fun s : Deck n ↦ m ≤ suffix s)).card : ℝ) /
    n.factorial = 1 / (m.factorial : ℝ) := by
  rw [tailN le]
  have h := Nat.factorial_mul_descFactorial (Nat.sub_le n m)
  rw [Nat.sub_sub_self le] at h
  rw [← h, Nat.cast_mul]
  have nz : (n.descFactorial (n - m) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.sub_le n m)).ne'
  field_simp

private def suffixWeight (n j : ℕ) := ((univ.filter (fun s : Deck n ↦ suffix s = j)).card : ℝ) /
    n.factorial

private lemma atom_diff {n j} (lt : j < n) : suffixWeight n j = 1 / (j.factorial : ℝ) - 1 / ((j +
    1).factorial : ℝ) := by
  rw [← tailP lt.le, ← tailP lt]
  unfold suffixWeight
  rw [← sub_div]
  congr 1
  have h := card_filter_add_card_filter_not (s := univ.filter (fun s : Deck n ↦ j ≤ suffix s)) (p :=
      fun s ↦ suffix s = j)
  simp_rw [filter_filter] at h
  have c (s : Deck n) : (j ≤ suffix s ∧ suffix s = j) ↔ suffix s = j := by
    omega
  have d (s : Deck n) : (j ≤ suffix s ∧ suffix s ≠ j) ↔ j + 1 ≤ suffix s := by
    omega
  simp only [c, d] at h
  exact sub_eq_of_eq_add (by exact_mod_cast h.symm) |>.symm

private lemma sw_bound (n j : ℕ) : 0 ≤ suffixWeight n j ∧ suffixWeight n j ≤ 1 /
    (j.factorial : ℝ) := by
  constructor
  · unfold suffixWeight
    positivity
  · by_cases fit : j ≤ n
    · rw [← tailP fit]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast card_le_card (show (univ.filter (fun s : Deck n ↦ suffix s = j)) ⊆ (univ.filter
          (fun s : Deck n ↦ j ≤ suffix s)) from fun s h ↦ mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp h).2.ge⟩)
    · have no (s : Deck n) : suffix s ≠ j := by
        have := suffix_bd s
        omega
      simp [suffixWeight, no]

private lemma ratio_one (n t : ℕ) : ratio n t 1 = missed n t 0 + missed n t 1 := by
  simp [ratio, sum_range_succ]

private lemma extremal {n : ℕ} [NeZero n] : ∃ s : Deck n, suffix s = 1 := by
  by_cases e : n = 1
  · refine ⟨default, ?_⟩
    have l := one_le_S (default : Deck n)
    have u := suffix_bd (default : Deck n)
    omega
  · have pos := NeZero.pos n
    have h := atom_diff (show 1 < n by omega)
    norm_num [Nat.factorial] at h
    have p : 0 < suffixWeight n 1 := by
      linarith
    unfold suffixWeight at p
    obtain ⟨s, hs⟩ := card_pos.mp (show 0 < (univ.filter (fun s : Deck n ↦ suffix s =
        1)).card by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at p)
    exact ⟨s, (mem_filter.mp hs).2⟩

-- A deck whose increasing bottom suffix has length one has the least likelihood.
/-- **Separation in terms of the untouched count.** Let $n\ge1$ and start with $n$ cards labelled
$0,\dots,n-1$ in increasing order from top to bottom and, $t$ times in turn, choose a label
uniformly at random, independently of the earlier choices, and move that card to the top. Let $P_t$
be the law of the resulting deck, $U$ the uniform law on the $n!$ orders and $M$ the number of
labels never chosen. The separation distance of $P_t$ from $U$ equals $1-\Pr(M=0)-\Pr(M=1)$.

Source: derived here from the suffix likelihood; `separationDistance` is the finite PMF distance. -/
public theorem separation {n} [NeZero n] (t : ℕ) : MetaMathlibExt.separationDistance (shuffle n t)
    (uniformDeck n) = 1 - (missed n t 0 + missed n t 1) := by
  classical
  rw [← ratio_one]
  unfold MetaMathlibExt.separationDistance
  apply le_antisymm
  · rw [max'_le_iff]
    rintro x hx
    obtain ⟨s, _, rfl⟩ := mem_image.mp hx
    rw [deck_likelihood]
    linarith [monoR n t (one_le_S s)]
  · obtain ⟨s, hs⟩ := extremal (n := n)
    apply le_max'
    apply mem_image.mpr
    refine ⟨s, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · change ((uniformDeck n) s).toReal ≠ 0
      rw [u_mass]
      positivity
    · rw [deck_likelihood, hs]

private lemma true_mass {n t} [NeZero n] (s : Deck n) : ((shuffle n t) s).toReal =
    ratio n t (suffix s) / (n.factorial : ℝ) := by
  have h := deck_likelihood (t := t) s
  rw [u_mass, one_div, div_inv_eq_mul] at h
  rw [← h]
  field_simp

private lemma tv_sum {n} [NeZero n] (t : ℕ) : TotalVariationDistance.totalVariationDist (shuffle n
    t).toMeasure (uniformDeck n).toMeasure = ∑ s : Deck n, max (1 - ratio n t (suffix s)) 0 /
    (n.factorial : ℝ) := by
  rw [TotalVariationDistance.totalVariationDist_comm,
    ← InformationTheory.HockeyStickDivergence.hockeyStick_one,
    InformationTheory.HockeyStickDivergence.hockeyStick_eq_tsum, tsum_fintype]
  apply sum_congr rfl
  intro s _
  simp only [NNReal.coe_one, one_mul, u_mass, true_mass]
  rw [← sub_div, ← max_div_div_right (by positivity)]
  simp

/-- **Exact total variation by observed suffix.** Let $n\ge1$ and start with $n$ cards labelled
$0,\dots,n-1$ in increasing order from top to bottom and, $t$ times in turn, choose a label
uniformly at random, independently of the earlier choices, and move that card to the top. Let $P_t$
be the law of the resulting deck, $U$ the uniform law on the $n!$ orders, $M$ the number of labels
never chosen and $R_t(s)=\sum_{m=0}^{s}m!\Pr(M=m)$. For a deck $\sigma$ let $S(\sigma)$ be the
largest $m\le n$ such that its bottom $m$ cards increase from top to bottom. The total variation
distance between $P_t$ and $U$ is $\sum_{j=0}^{n} U(S=j)\,\max(1-R_t(j),0)$, where $U(S=j)$ is the
number of decks $\sigma$ with $S(\sigma)=j$, divided by $n!$.

Source: derived here by grouping the positive uniform-minus-shuffled deficits. -/
public theorem total_variation {n} [NeZero n] (t : ℕ) : TotalVariationDistance.totalVariationDist
    (shuffle n t).toMeasure (uniformDeck n).toMeasure =
    ∑ j ∈ range (n + 1), ((univ.filter (fun s : Deck n ↦ suffix s = j)).card : ℝ) / n.factorial *
        max (1 - ratio n t j) 0 := by
  rw [tv_sum, ← sum_fiberwise_of_maps_to (s := univ) (t := range (n + 1)) (g :=
    @suffix n) (fun s _ ↦ mem_range.mpr (Nat.lt_succ_of_le (suffix_bd s)))]
  apply sum_congr rfl
  intro j _
  rw [sum_congr rfl (fun s hs ↦ by rw [(mem_filter.mp hs).2]), sum_const, nsmul_eq_mul]
  ring

/-- **A suffix threshold attains the distance.** Let $n\ge1$ and start with $n$ cards labelled
$0,\dots,n-1$ in increasing order from top to bottom and, $t$ times in turn, choose a label
uniformly at random, independently of the earlier choices, and move that card to the top. Let $P_t$
be the law of the resulting deck, $U$ the uniform law on the $n!$ orders, $M$ the number of labels
never chosen and $R_t(s)=\sum_{m=0}^{s}m!\Pr(M=m)$. For a deck $\sigma$ let $S(\sigma)$ be the
largest $m\le n$ such that its bottom $m$ cards increase from top to bottom, and let $B$ be the set
of decks $\sigma$ with $R_t(S(\sigma))<1$. The total variation distance between $P_t$ and $U$ equals
$U(B)-P_t(B)$.

Source: derived here by summing just the positive deficits of displayed decks. -/
public theorem optimal_event {n} [NeZero n] (t : ℕ) :
    let B := {s : Deck n | ratio n t (suffix s) < 1}
    TotalVariationDistance.totalVariationDist (shuffle n t).toMeasure (uniformDeck n).toMeasure =
        (uniformDeck n).toMeasure.real B - (shuffle n t).toMeasure.real B := by
  classical
  let B := univ.filter (fun s : Deck n ↦ ratio n t (suffix s) < 1)
  have mass (p : PMF (Deck n)) : p.toMeasure.real {s | ratio n t (suffix s) < 1} = ∑ s ∈ B,
      (p s).toReal := by
    have eq : {s : Deck n|ratio n t (suffix s) < 1} = (B : Set (Deck n)) := by
      ext s
      simp [B]
    rw [eq, ← sum_measureReal_singleton]
    apply sum_congr rfl
    intro s _
    rw [measureReal_def, PMF.toMeasure_apply_singleton p s (measurableSet_singleton _)]
  dsimp only
  rw [tv_sum, mass, mass, ← sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro s _
  rw [u_mass, true_mass, ← sub_div]
  split_ifs with h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith), zero_div]

/-! ## Coupon-count input to the mixing window

The finite binomial inversion and the dominated passage to Poisson atoms are formalized here,
in particular by `bin_transform`, `inverse_weight`, `coverExponent` and `uniform_bd`. Only the
ordinary missing-count marginal is used, not a first-repeat event or its joint correction.
-/

private def marg (n t j : ℕ) := (n.choose j : ℝ) * (((n - j : ℕ) : ℝ) / n) ^ t

private lemma avoid {n t} (s : Finset (Fin n)) : (∑ w : W n t, if ∀ i,
    w i ∉ s then (1 : ℝ) else 0) = ((n - s.card : ℕ) : ℝ) ^ t := by
  classical
  let e : {w : W n t // ∀ i, w i ∉ s} ≃ (Fin t → (sᶜ : Finset _)) := {
    toFun := fun w i ↦ ⟨w.1 i, mem_compl.mpr (w.2 i)⟩
    invFun := fun v ↦ ⟨fun i ↦ (v i).val, fun i ↦ mem_compl.mp (v i).property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_compl,
    Fintype.card_fin, card_filter] at h
  have z := congrArg (Nat.cast (R := ℝ)) h
  push_cast at z
  exact z

private lemma missing_mom (n t j : ℕ) : (∑ w : W n t, ((untouched w).choose j : ℝ)) / (n : ℝ) ^ t =
    marg n t j := by
  classical
  let T := (univ : Finset (Fin n)).powersetCard j
  have row (w : W n t) : ((untouched w).choose j : ℝ) = ∑ s ∈ T, if ∀ i, w i ∉ s then 1 else 0 := by
    let B := (univ.image w)ᶜ
    have b : B.card = untouched w := by
      change (univ.image w)ᶜ.card = _
      rw [Finset.card_compl, Fintype.card_fin]
      rfl
    have eq (s : Finset (Fin n)) : s ⊆ B ↔ ∀ i, w i ∉ s := by
      constructor
      · intro h i hi
        exact (mem_compl.mp (h hi)) (mem_image_of_mem _ (mem_univ _))
      · intro h x hx
        apply mem_compl.mpr
        rintro z
        obtain ⟨i, _, rfl⟩ := mem_image.mp z
        exact h i hx
    have sub : T.filter (fun s ↦ s ⊆ B) = B.powersetCard j := by
      ext s
      simp [T, mem_powersetCard, and_comm]
    rw [← b, ← card_powersetCard, ← sub, card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro s _
    simp only [eq]
    split_ifs <;> simp
  simp_rw [row]
  rw [sum_comm]
  simp_rw [avoid]
  have sz (s : Finset (Fin n)) (h : s ∈ T) : s.card = j := (mem_powersetCard.mp h).2
  rw [sum_congr rfl (fun s hs ↦ by rw [sz s hs]), sum_const, nsmul_eq_mul]
  simp [T, card_powersetCard, marg, div_pow, mul_div_assoc]

private lemma bin_transform (a : ℕ) (f : ℕ → ℝ) (v : ℕ) :
    (∑ i ∈ range (v + 1), (v.choose i : ℝ) * ((i.choose a : ℝ) * f (i - a))) = (v.choose a : ℝ) *
    ∑ i ∈ range (v - a + 1), ((v - a).choose i : ℝ) * f i := by
  by_cases le : a ≤ v
  · rw [show v + 1 = a + (v - a + 1) by omega, sum_range_add]
    have lo : (∑ i ∈ range a, (v.choose i : ℝ) * ((i.choose a : ℝ) * f (i - a))) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
      simp
    rw [lo, zero_add, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Nat.add_sub_cancel_left]
    have e := Nat.choose_mul (n := v) (k := a + i) (s := a) (by omega)
    rw [Nat.add_sub_cancel_left] at e
    exact_mod_cast (show (v.choose (a + i) : ℝ) * ((a + i).choose a * f i) = (v.choose a : ℝ) *
        ((v - a).choose i * f i) by rw [← mul_assoc, ← Nat.cast_mul, e, Nat.cast_mul, mul_assoc])
  · rw [Nat.choose_eq_zero_of_lt (by omega : v < a), Nat.cast_zero, zero_mul]
    apply sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (by have l := mem_range.mp hi; omega : i < a)]
    simp

private def invC (a i : ℕ) : ℝ := (i.choose a : ℝ) * (-1 : ℝ) ^ (i - a)

private lemma inversion (a v : ℕ) : (∑ i ∈ range (v + 1), (v.choose i : ℝ) * invC a i) = if v =
    a then 1 else 0 := by
  rw [show (∑ i ∈ range (v + 1), (v.choose i : ℝ) * invC a i) = _ from bin_transform a (fun i ↦
    (-1 : ℝ) ^ i) v]
  have sum (k : ℕ) : (∑ i ∈ range (k + 1), (k.choose i : ℝ) * (-1 : ℝ) ^ i) = (1 +
      (-1 : ℝ)) ^ k := by
    rw [add_comm (1 : ℝ), add_pow]
    apply sum_congr rfl
    intro i _
    simp
    ring
  rw [sum]
  by_cases eq : v = a
  · subst v
    simp
  · rw [ite_eq_right eq]
    rcases lt_or_gt_of_ne eq with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (show v - a ≠ 0 by omega)]

private def series (x : ℝ) (j : ℕ) := x ^ j / j.factorial

private lemma has_exp (x : ℝ) : HasSum (series x) (Real.exp x) := by
  change HasSum (fun j : ℕ ↦ x ^ j / j.factorial) _
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma norm_inv (a j : ℕ) : |invC a j| ≤ 2 ^ j := by
  rw [invC, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.choose_le_two_pow j a

private lemma padded (a x m : ℕ) (le : x ≤ m) :
    (∑ i ∈ range (m + 1), (x.choose i : ℝ) * invC a i) = if x = a then 1 else 0 := by
  rw [← inversion]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ le))
  intro i _ hi
  have h : x < i := by
    rw [mem_range] at hi
    omega
  simp [Nat.choose_eq_zero_of_lt h]

private def poi (u : ℝ) (a : ℕ) := Real.exp (-u) * series u a

private lemma inverse_weight (x : ℝ) (a : ℕ) :
    HasSum (fun j ↦ series x j * invC a j) (poi x a) := by
  let f (j : ℕ) := series x j * invC a j
  have zero : (∑ i ∈ range a, f i) = 0 :=
      sum_eq_zero (fun i hi ↦ by simp [f, invC, Nat.choose_eq_zero_of_lt (mem_range.mp hi)])
  have base := (has_exp (-x)).mul_left (series x a)
  have tail : HasSum (fun j ↦ f (j + a)) (series x a * Real.exp (-x)) := by
    apply base.congr_fun
    intro j
    have h := Nat.choose_mul_factorial_mul_factorial (n := j + a) (k := a) (by omega)
    rw [Nat.add_sub_cancel_right] at h
    have H : ((j + a).choose a : ℝ) * a.factorial * j.factorial = (j + a).factorial := by
      exact_mod_cast h
    unfold f series invC
    rw [Nat.add_sub_cancel_right, pow_add, neg_pow]
    field_simp
    linear_combination (x ^ a * x ^ j * (-1 : ℝ) ^ j) * H
  have v := (hasSum_nat_add_iff a).mp tail
  rw [zero, add_zero] at v
  simpa only [poi, mul_comm (series x a)] using v

private lemma desc_lim (j : ℕ) : Tendsto (fun n : ℕ ↦ (n.descFactorial j : ℝ) / (n : ℝ) ^ j) atTop
    (𝓝 1) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have v := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop (a :=
        (j : ℝ)) tendsto_natCast_atTop_atTop)
    have b := ih.mul v
    rw [sub_zero, mul_one] at b
    apply b.congr'
    filter_upwards [eventually_ge_atTop j, eventually_gt_atTop 0] with n hn np
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hn, pow_succ]
    field_simp

private def center (n t : ℕ) := (t : ℝ) / n - Real.log n

private lemma time_small {t : ℕ → ℕ} {c : ℝ} (h : Tendsto (fun n ↦ center n (t n)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (t n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have a := h.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have b := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero)
  simp only [Real.rpow_one] at b
  have v := a.add (b.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at v
  apply v.congr
  intro n
  change ((t n : ℝ) / n - Real.log n) / n + Real.log n / n = _
  ring

private lemma coverExponent {t : ℕ → ℕ} {c : ℝ} (ht : Tendsto (fun n ↦ center n (t n)) atTop (𝓝 c))
    (j : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ j * (((n - j : ℕ) : ℝ) /
        n) ^ (t n)) atTop (𝓝 ((Real.exp (-c)) ^ j)) := by
  let L (n : ℕ) := j * Real.log n + (t n : ℝ) * Real.log (1 - (j : ℝ) / n)
  have main := ht.const_mul (-(j : ℝ))
  have err := (time_small ht).const_mul (2 * (j : ℝ) ^ 2)
  rw [mul_zero] at err
  have lim : Tendsto L atTop (𝓝 (-(j : ℝ) * c)) := by
    have lo := main.sub err
    rw [sub_zero] at lo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo main _ _ <;>
      filter_upwards [eventually_gt_atTop (2 * j)] with n hn
    all_goals have p : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    all_goals have half : 2 * (j : ℝ) < n := by exact_mod_cast hn
    all_goals
      have den : 0 < 1 - (j : ℝ) / n := by
        rw [sub_pos, div_lt_one p]
        linarith [Nat.cast_nonneg (α := ℝ) j]
    · have lo := Real.one_sub_inv_le_log_of_pos den
      have b : -(j : ℝ) / n - 2 * (j : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 1 - (1 - (j : ℝ) / n)⁻¹ := by
        have q : 0 < (n : ℝ) - j := by
          linarith [Nat.cast_nonneg (α := ℝ) j]
        rw [show 1 - (j : ℝ) / n = ((n : ℝ) - j) / n by field_simp, inv_div]
        field_simp
        nlinarith only [mul_nonneg (sq_nonneg (j : ℝ)) (sub_nonneg.mpr half.le)]
      change - (j : ℝ) * center n (t n) - (2 * (j : ℝ) ^ 2) * ((t n : ℝ) / n ^ 2) ≤ L n
      unfold center L
      linear_combination mul_le_mul_of_nonneg_left (b.trans lo) (Nat.cast_nonneg (α := ℝ) (t n))
    · have z := Real.log_le_sub_one_of_pos den
      change L n ≤ -(j : ℝ) * center n (t n)
      unfold L center
      linear_combination mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) (t n))
  have v := Real.continuous_exp.continuousAt.tendsto.comp lim
  have ex : Real.exp (-(j : ℝ) * c) = (Real.exp (-c)) ^ j := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [ex] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop j] with n hn
  have p : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have pos : 0 < 1 - (j : ℝ) / n := by
    rw [sub_pos, div_lt_one p]
    exact_mod_cast hn
  change Real.exp (L n) = _
  unfold L
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log p, Real.exp_log pos,
    Nat.cast_sub hn.le, sub_div, div_self p.ne']

private lemma marg_lim {t : ℕ → ℕ} {c : ℝ} (ht : Tendsto (fun n ↦ center n (t n)) atTop (𝓝 c))
    (j : ℕ) :
    Tendsto (fun n ↦ marg n (t n) j) atTop (𝓝 (series (Real.exp (-c)) j)) := by
  have L := ((desc_lim j).mul (coverExponent ht j)).div_const (j.factorial : ℝ)
  rw [one_mul] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold marg
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

private lemma marg_bd {n t j : ℕ} (hn : 0 < n) :
    marg n t j ≤ series (Real.exp (-center n t)) j := by
  by_cases fit : j ≤ n
  · have p : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have one : ((n - j : ℕ) : ℝ) / n ≤ Real.exp (-(j : ℝ) / n) := by
      apply le_trans _ (Real.add_one_le_exp _)
      rw [Nat.cast_sub fit]
      apply le_of_eq
      field_simp
      ring
    have ch : (n.choose j : ℝ) ≤ (n : ℝ) ^ j / j.factorial := by
      rw [le_div_iff₀ (by positivity), mul_comm, ← Nat.cast_mul,
        ← Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast Nat.descFactorial_le_pow ..
    apply (mul_le_mul ch (pow_le_pow_left₀ (by positivity) one t) (by positivity)
        (by positivity)).trans_eq
    unfold series
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← show Real.exp (j * Real.log n) =
      (n : ℝ) ^ j by rw [Real.exp_nat_mul, Real.exp_log p], div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    unfold center
    ring
  · rw [marg, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge fit), Nat.cast_zero, zero_mul]
    unfold series
    positivity

private def atomTerm (n t m j : ℕ) := marg n t j * invC m j

private lemma uniform_bd {t : ℕ → ℕ} {c : ℝ} (h : Tendsto (fun n ↦ center n (t n)) atTop (𝓝 c))
    (m : ℕ) :
    ∀ᶠ n in atTop, ∀ j, ‖atomTerm n (t n) m j‖ ≤ series (2 * Real.exp (1 - c)) j := by
  filter_upwards [h.eventually_const_lt (show c - 1 < c by linarith),
      eventually_gt_atTop 0] with n hn np
  intro j
  unfold atomTerm
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by unfold marg; positivity), Real.norm_eq_abs]
  apply (mul_le_mul (marg_bd np) (norm_inv ..) (abs_nonneg _) (by unfold series; positivity)).trans
  unfold series
  rw [mul_pow, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  apply Real.exp_monotone
  linarith

private lemma mass_series (n t m : ℕ) : missed n t m = ∑' j, atomTerm n t m j := by
  classical
  rw [tsum_eq_sum (s := range (n + 1)) (fun j hj ↦ by
    have gt : n < j := by
      rw [mem_range] at hj
      omega
    simp [atomTerm, marg, Nat.choose_eq_zero_of_lt gt])]; unfold missed missingN; rw [card_filter,
      Nat.cast_sum]; have row (w : W n t) : ((if untouched w = m then 1 else 0 : ℕ) : ℝ) =
      ∑ j ∈ range (n + 1), ((untouched w).choose j : ℝ) * invC m j :=
      by rw [padded m (untouched w) n (Nat.sub_le ..)]; split_ifs <;> simp
  simp_rw [row]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul, mul_div_right_comm, missing_mom, atomTerm]

private lemma pois {t : ℕ → ℕ} {c : ℝ} (ht : Tendsto (fun n ↦
    center n (t n)) atTop (𝓝 c)) (m : ℕ) : Tendsto (fun n ↦ missed n (t n) m) atTop (𝓝 (poi
    (Real.exp (-c)) m)) := by
  simp_rw [mass_series]
  rw [←(inverse_weight (Real.exp (-c)) m).tsum_eq]
  apply tendsto_tsum_of_dominated_convergence (has_exp (2 *
      Real.exp (1 - c))).summable _ (uniform_bd ht m)
  intro j
  exact (marg_lim ht j).mul_const _

open scoped Classical in
-- Mark sets of absent labels, then invert their binomial moments; the shuffle order plays
-- no role.
/-- **Finite unseen-count law.** For all $n$, $t$ and $m$,
$\Pr(M=m)=\sum_{j=0}^{n}\binom nj\bigl(\tfrac{n-j}{n}\bigr)^t\binom jm(-1)^{j-m}$, where $\Pr(M=m)$
is `missed n t m`: for $n\ge1$, the probability that $t$ independent uniform requests among $n$
labels leave exactly $m$ labels unrequested. The quotient $(n-j)/n$ is read with division by zero
equal to zero, so at $n=0$ that quotient is $0$.

Source: derived here by inclusion–exclusion over sets of unrequested labels.
Levin–Peres–Wilmer §§2.2, 6.5 give the coupon interpretation, not this formalization. -/
public theorem missed_exact (n t m : ℕ) : missed n t m = ∑ j ∈ range (n + 1),
    (n.choose j : ℝ) * (((n - j : ℕ) : ℝ) / n) ^ t * ((j.choose m : ℝ) * (-1 : ℝ) ^ (j - m)) := by
  rw [mass_series]
  apply tsum_eq_sum
  intro j hj
  have lt : n < j := by
    rw [mem_range] at hj
    omega
  simp [atomTerm, marg, Nat.choose_eq_zero_of_lt lt]

/-- **An optimal test is a cutoff in suffix length.** Let $n\ge1$ and start with $n$ cards labelled
$0,\dots,n-1$ in increasing order from top to bottom and, $t$ times in turn, choose a label
uniformly at random, independently of the earlier choices, and move that card to the top. Let $P_t$
be the law of the resulting deck and $U$ the uniform law on the $n!$ orders. For a deck $\sigma$ let
$S(\sigma)$ be the largest $m\le n$ such that its bottom $m$ cards increase from top to bottom.
There is $k\le n$ such that the total variation distance between $P_t$ and $U$ equals
$U(S\le k)-P_t(S\le k)$.

Source: derived here from monotonicity of the finite suffix likelihood. -/
public theorem suffix_threshold {n : ℕ} [NeZero n] (t : ℕ) : ∃ k ≤ n,
    TotalVariationDistance.totalVariationDist (shuffle n t).toMeasure (uniformDeck n).toMeasure =
      (uniformDeck n).toMeasure.real {s | suffix s ≤ k} -
        (shuffle n t).toMeasure.real {s | suffix s ≤ k} := by
  classical
  let T := (range (n + 1)).filter (fun j ↦ ratio n t j < 1)
  let k := T.sup id
  have le : k ≤ n := Finset.sup_le (fun j hj ↦ Nat.le_of_lt_succ (mem_range.mp
      (mem_filter.mp hj).1))
  refine ⟨k, le, ?_⟩
  have eq : {s : Deck n | ratio n t (suffix s) < 1} = {s | suffix s ≤ k} := by
    ext s
    change ratio n t (suffix s) < 1 ↔ suffix s ≤ T.sup id
    constructor
    · intro h
      exact le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (suffix_bd s)), h⟩)
    · intro h
      obtain ⟨j, hj, ge⟩ := (Finset.le_sup_iff (one_le_S s)).mp h
      exact (monoR n t ge).trans_lt (mem_filter.mp hj).2
  rw [← eq]
  exact optimal_event t


/-- **Scalar formula for total variation.** Let $n\ge1$ and start with $n$ cards labelled
$0,\dots,n-1$ in increasing order from top to bottom and, $t$ times in turn, choose a label
uniformly at random, independently of the earlier choices, and move that card to the top. Let $P_t$
be the law of the resulting deck, $U$ the uniform law on the $n!$ orders, $M$ the number of labels
never chosen and $R_t(s)=\sum_{m=0}^{s}m!\Pr(M=m)$. The total variation distance between $P_t$ and
$U$ equals $\sum_{j=0}^{n}\bigl(1/j!-[j<n]/(j+1)!\bigr)\max(1-R_t(j),0)$.

Source: derived here by counting the uniform decks with each suffix length. -/
public theorem variation_formula {n : ℕ} [NeZero n] (t : ℕ) :
    TotalVariationDistance.totalVariationDist (shuffle n t).toMeasure (uniformDeck n).toMeasure =
      ∑ j ∈ range (n + 1), (1 / (j.factorial : ℝ) - (if j < n then 1 / ((j + 1).factorial : ℝ)
        else 0)) * max (1 - ratio n t j) 0 := by
  rw [total_variation]
  apply sum_congr rfl
  intro j hj
  congr 1
  by_cases h : j < n
  · rw [ite_eq_left h]
    exact atom_diff h
  · have eq : j = n := by
      have := mem_range.mp hj
      omega
    subst j
    rw [ite_eq_right (Nat.lt_irrefl _), sub_zero, ← tailP (le_refl n)]
    have pred (s : Deck n) : suffix s = n ↔ n ≤ suffix s := by
      have := suffix_bd s
      omega
    simp only [pred]

-- The bottom suffix is read from the deck, not from the request history.
/-- **Window likelihood on a fixed suffix.** For $n$ labels and $t$ independent uniform requests,
let $M$ be the number of labels never requested and $R_t(s)=\sum_{m=0}^{s}m!\Pr(M=m)$. Suppose
$t(n)/n-\log n\to c$ and put $\lambda=e^{-c}$. For every $s\ge0$,
$R_{t(n)}(s)\to e^{-\lambda}\sum_{m=0}^{s}\lambda^m$ as $n\to\infty$.

Source: derived here from the untouched-count law. -/
public theorem ratio_limit {t : ℕ → ℕ} {c : ℝ} (ht : Tendsto (fun n : ℕ ↦ (t n : ℝ) /
    n - Real.log n) atTop (𝓝 c)) (s : ℕ) :
    Tendsto (fun n ↦ ratio n (t n) s) atTop (𝓝 (Real.exp (-Real.exp (-c)) * ∑ m ∈ range (s + 1),
        Real.exp (-c) ^ m)) := by
  rw [mul_sum]
  apply tendsto_finsetSum
  intro j _
  have h := (pois ht j).const_mul (j.factorial : ℝ)
  convert h using 2
  unfold poi series
  field_simp
/-! ## Limit profiles -/

private def deficit (n t j : ℕ) := suffixWeight n j * max (1 - ratio n t j) 0

private def term (u : ℝ) (j : ℕ) := (1 / (j.factorial : ℝ) - 1 / ((j + 1).factorial : ℝ)) *
    max (1 - Real.exp (-u) * ∑ i ∈ range (j + 1), u ^ i) 0

private lemma deficit_bd (n t j : ℕ) : ‖deficit n t j‖ ≤ series 1 j := by
  unfold deficit series
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sw_bound ..).1 (le_max_right ..)), one_pow]
  exact (mul_le_of_le_one_right (sw_bound ..).1 (max_le
      (by linarith [nonnegR n t j]) zero_le_one)).trans (sw_bound ..).2

private lemma Dlim {t : ℕ → ℕ} {c : ℝ} (ht : Tendsto (fun n ↦
    center n (t n)) atTop (𝓝 c)) (j : ℕ) : Tendsto (fun n ↦ deficit n (t n) j) atTop (𝓝 (term
    (Real.exp (-c)) j)) := by
  have w : Tendsto (fun n ↦ suffixWeight n j) atTop (𝓝 (1 / (j.factorial : ℝ) - 1 / ((j +
      1).factorial : ℝ))) := tendsto_const_nhds.congr' ((eventually_gt_atTop j).mono (fun n lt ↦
      (atom_diff lt).symm))
  exact w.mul (((tendsto_const_nhds (x := (1 : ℝ))).sub (ratio_limit ht j)).max
      (tendsto_const_nhds (x := (0 : ℝ))))

/-- **Cutoff profiles in separation and total variation.** Suppose $t(n)/n-\log n\to c$ and
put $\lambda=e^{-c}$. For $n+1$ cards after $t(n+1)$ uniform requests, as $n\to\infty$ the
separation distance from the uniform law tends to $1-(1+\lambda)e^{-\lambda}$, and the total
variation distance tends to
$\sum_{j\ge0}\bigl(1/j!-1/(j+1)!\bigr)\max\bigl(1-e^{-\lambda}\sum_{i=0}^{j}\lambda^i,0\bigr)$.

Source: derived here by grouping the exact likelihood under the uniform deck. -/
public theorem mixing_profiles {t : ℕ → ℕ} {c : ℝ} (ht : Tendsto (fun n : ℕ ↦ (t n : ℝ) /
    n - Real.log n) atTop (𝓝 c)) :
    let u := Real.exp (-c)
    Tendsto (fun n : ℕ ↦ MetaMathlibExt.separationDistance (shuffle (n + 1) (t (n +
        1))) (uniformDeck (n + 1))) atTop (𝓝 (1 - (1 + u) * Real.exp (-u))) ∧
    Tendsto (fun n : ℕ ↦ TotalVariationDistance.totalVariationDist (shuffle (n + 1) (t (n +
        1))).toMeasure (uniformDeck (n + 1)).toMeasure) atTop
      (𝓝 (∑' j : ℕ, (1 / (j.factorial : ℝ) - 1 / ((j + 1).factorial : ℝ)) * max (1 - Real.exp (-u) *
          ∑ i ∈ range (j + 1), u ^ i) 0)) := by
  dsimp only
  constructor
  · simp_rw [separation]
    have L := ((tendsto_const_nhds (x := (1 : ℝ))).sub ((pois ht 0).add (pois ht 1))).comp
        (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def] at L
    convert L using 2
    unfold poi series
    norm_num
    ring
  · have L := tendsto_tsum_of_dominated_convergence
        (has_exp 1).summable (Dlim ht) (Eventually.of_forall (fun n j ↦ deficit_bd n (t n) j))
    apply (L.comp (tendsto_add_atTop_nat 1)).congr
    intro n
    rw [total_variation]
    change (∑' j, deficit (n + 1) (t (n + 1)) j) = _
    apply tsum_eq_sum
    intro j hj
    have top : n + 1 < j := by
      rw [mem_range] at hj
      omega
    have no (s : Deck (n + 1)) : suffix s ≠ j := by
      have := suffix_bd s
      omega
    simp [deficit, suffixWeight, no]

/-- **At the center of the window.** Suppose $t(n)/n-\log n\to 0$. For $n+1$ cards after
$t(n+1)$ uniform requests, as $n\to\infty$ the separation distance from the uniform law tends to
$1-2/e$ and the total variation distance tends to $(1-2/e)/2$.

Source: derived here. -/
public theorem center_distances {t : ℕ → ℕ} (ht : Tendsto (fun n : ℕ ↦ (t n : ℝ) /
    n - Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ MetaMathlibExt.separationDistance (shuffle (n + 1) (t (n +
        1))) (uniformDeck (n + 1))) atTop (𝓝 (1 - 2 / Real.exp 1)) ∧
    Tendsto (fun n : ℕ ↦ TotalVariationDistance.totalVariationDist (shuffle (n + 1) (t (n +
        1))).toMeasure (uniformDeck (n + 1)).toMeasure) atTop (𝓝 ((1 - 2 / Real.exp 1) / 2)) := by
  have ⟨a, b⟩ := mixing_profiles ht
  simp only [neg_zero, Real.exp_zero, one_pow] at a b
  constructor
  · convert a using 2
    rw [Real.exp_neg]
    ring
  · convert b using 2
    rw [tsum_eq_single 1]
    · simp only [Nat.factorial_one, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true,
        div_self, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, one_div, sum_const,
        card_range, nsmul_eq_mul, mul_one, Real.exp_neg]
      have nonneg : 0 ≤ 1 - (Real.exp 1)⁻¹ * 2 := by
        rw [inv_mul_eq_div, sub_nonneg, div_le_one (Real.exp_pos _)]
        exact Real.exp_one_gt_two.le
      rw [max_eq_left nonneg]
      ring
    · intro j ne
      by_cases z : j = 0
      · subst j
        simp
      · have fit : 2 ≤ j := by
          omega
        have sup : Real.exp 1 ≤ (j : ℝ) + 1 := by
          have h := Real.exp_one_lt_three
          have l : (2 : ℝ) ≤ j := by
            exact_mod_cast fit
          linarith
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_succ, Real.exp_neg]
        have q : 1 - (Real.exp 1)⁻¹ * ((j : ℝ) + 1) ≤ 0 := by
          rw [inv_mul_eq_div, sub_nonpos, one_le_div (Real.exp_pos _)]
          exact sup
        rw [max_eq_right q, mul_zero]

end

end MathlibExt.Probability.RandomToTopUntouchedSuffix
