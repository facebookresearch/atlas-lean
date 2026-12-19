/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.FOGSAA

/-!
# Fitness bounds and pruning in global alignment

Chakraborty and Bandyopadhyay, *FOGSAA: Fast Optimal Global Sequence Alignment Algorithm*,
Scientific Reports 3 (2013), 1746, equations (1)–(6), Lemmas 1–4 and Corollary 1.

We use the integer scores of the Needleman–Wunsch table. In `FOGSAA.fitness` the first
coordinate is the present score plus `x M + y G`, the second the present score plus
`x Mₛ + y G`, where `x` is the shorter remaining length and `y` the length difference.
`child_fitness` gives the exact update for a legal move without sign restrictions. A match or
a difference-shrinking gap has maximal upper fitness when `Mₛ ≤ M` and `2G ≤ M`
(`FOGSAA.preferred_maximal`). The usual positive match and negative mismatch and gap make both
inequalities strict. In that case only those moves preserve the parent's upper fitness.

`score_defects` gives the signed distance from each estimate for an individual alignment.
The lower estimate bounds the optimum from below, but bounds *every* alignment from below
only under an additional condition (`lower_le_every_score_iff`). The two pruning theorems
compare completed alignments with the Needleman–Wunsch optimum, retaining a feasible incumbent
in the equality case. `FOGSAA.align_correct` gives optimality of the best-first search itself.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Cslib.Bioinformatics.Alignment.BranchAndBoundAlignmentBounds

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Alignment.FOGSAA

variable {α : Type*}

/-- The number of columns pairing two letters, whether equal or unequal. -/
def pairedColumns : Alignment α → ℕ
  | [] => 0
  | (some _, some _) :: A => pairedColumns A + 1
  | _ :: A => pairedColumns A

/-- The number of columns pairing equal letters; no gap column counts as a match. -/
def matchingColumns [DecidableEq α] : Alignment α → ℕ
  | [] => 0
  | (some a, some b) :: A => matchingColumns A + if a = b then 1 else 0
  | _ :: A => matchingColumns A

variable (s : Scores) [DecidableEq α]

private theorem score_cons (d : Option α × Option α) (A : Alignment α) :
    score s (d :: A) = columnScore s.subst s.gap d + score s A := rfl

private theorem tally (A : Alignment α) (ok : ∀ d ∈ A, d ≠ (none, none)) :
    let c : ℤ := pairedColumns A
    let k : ℤ := matchingColumns A
    let u : ℤ := (A.filterMap Prod.fst).length
    let v : ℤ := (A.filterMap Prod.snd).length
    k ≤ c ∧ c ≤ u ∧ c ≤ v ∧
      score s A = k * s.matchScore + (c - k) * s.mismatch + (u + v - 2 * c) * s.gap := by
  induction A with
  | nil => simp [pairedColumns, matchingColumns, score, alignmentScore]
  | cons d A ih =>
    obtain ⟨hk, hu, hv, hs⟩ := ih (fun e he => ok e (List.mem_cons_of_mem _ he))
    obtain ⟨_ | a, _ | b⟩ := d
    · exact (ok _ List.mem_cons_self rfl).elim
    all_goals
      dsimp only at hk hu hv hs ⊢
      simp only [pairedColumns, matchingColumns, score_cons, columnScore, Scores.subst, hs,
        List.filterMap_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      try split_ifs
      all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> first | omega | ring

/-- Write $M$, $M_s$ and $G$ for the integer scores of a match, a mismatch and one gap column,
 respectively. For a valid alignment with $c$ paired columns and $k$ matches, $k\le c\le x$,
 where $x$ is the shorter length. Its deficit below the FOGSAA upper estimate is the lost pair
 reward $(x-c)(M-2G)$ plus the mismatch loss $(c-k)(M-M_s)$. Its excess over the lower estimate
 is $(x-c)(2G-M_s)+k(M-M_s)$. Both identities hold for all integer scores.
 Estimates: Chakraborty and Bandyopadhyay (2013), equations (3)–(6). -/
theorem score_defects {A : Alignment α} {xs ys : List α} (hA : IsAlignment A xs ys) :
    let c : ℤ := pairedColumns A
    let k : ℤ := matchingColumns A
    let x := min (xs.length : ℤ) ys.length
    k ≤ c ∧ c ≤ x ∧
      future s.matchScore s.gap xs.length ys.length - score s A =
        (x - c) * (s.matchScore - 2 * s.gap) + (c - k) * (s.matchScore - s.mismatch) ∧
      score s A - future s.mismatch s.gap xs.length ys.length =
        (x - c) * (2 * s.gap - s.mismatch) + k * (s.matchScore - s.mismatch) := by
  obtain ⟨ok, hx, hy⟩ := hA
  have ht := tally s A ok
  dsimp only at ht ⊢
  rw [hx, hy] at ht
  obtain ⟨hk, hu, hv, hs⟩ := ht
  have total : (xs.length : ℤ) + ys.length =
      2 * min (xs.length : ℤ) ys.length + |(xs.length : ℤ) - ys.length| := by
    rcases le_total (xs.length : ℤ) ys.length with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      omega
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      omega
  refine ⟨hk, le_min hu hv, ?_, ?_⟩ <;> rw [hs, future, total] <;> ring

/-- On an alphabet with two distinct letters, the FOGSAA upper estimate bounds the score of
 every valid alignment exactly when neither a mismatch nor two gaps score more than a match.
 Estimate: Chakraborty and Bandyopadhyay (2013). -/
theorem every_score_le_upper_iff [Nontrivial α] :
    (∀ (xs ys : List α) (A : Alignment α), IsAlignment A xs ys →
      score s A ≤ future s.matchScore s.gap xs.length ys.length) ↔
      s.mismatch ≤ s.matchScore ∧ 2 * s.gap ≤ s.matchScore := by
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    have hm := h [a] [b] [(some a, some b)] (by simp [IsAlignment])
    have hg := h [a] [b] [(some a, none), (none, some b)] (by simp [IsAlignment])
    constructor
    · simpa [score, alignmentScore, columnScore, Scores.subst, hab, future] using hm
    · simpa [score, alignmentScore, columnScore, future, two_mul] using hg
  · rintro ⟨hm, hg⟩ xs ys A hA
    exact score_le_upper s hm hg hA

/-- On a nonempty alphabet, the FOGSAA lower estimate bounds every valid alignment from below
exactly when a mismatch scores at most a match and at most two gaps. Necessity already holds
for two equal one-letter words. Estimate: Chakraborty and Bandyopadhyay (2013). -/
theorem lower_le_every_score_iff [Nonempty α] :
    (∀ (xs ys : List α) (A : Alignment α), IsAlignment A xs ys →
      future s.mismatch s.gap xs.length ys.length ≤ score s A) ↔
      s.mismatch ≤ s.matchScore ∧ s.mismatch ≤ 2 * s.gap := by
  constructor
  · intro h
    obtain ⟨a⟩ := ‹Nonempty α›
    have hm := h [a] [a] [(some a, some a)] (by simp [IsAlignment])
    have hg := h [a] [a] [(some a, none), (none, some a)] (by simp [IsAlignment])
    constructor
    · simpa [future, score, alignmentScore, columnScore, Scores.subst] using hm
    · simpa [future, score, alignmentScore, columnScore, two_mul] using hg
  · rintro ⟨hm, hg⟩ xs ys A hA
    obtain ⟨_, hc, _, hs⟩ := score_defects s hA
    have hk : (0 : ℤ) ≤ matchingColumns A := by positivity
    exact sub_nonneg.mp (hs ▸ add_nonneg (mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hg))
      (mul_nonneg hk (sub_nonneg.mpr hm)))

/-- Write $M$, $M_s$ and $G$ for the integer scores of a match, a mismatch and one gap column,
 respectively. For $M_s\le M$ and $2G\le M$, at a fixed prefix the zip-and-gap completion is
 feasible and reaches at least the lower fitness estimate; every completion scores at most the
 upper one. The score of a best suffix is the Needleman–Wunsch table value and its total lies
 between the estimates. Bounds: Chakraborty and Bandyopadhyay (2013); table: Needleman and
 Wunsch (1970).
-/
theorem completion_bounds {p : Alignment α} {px py : List α} (hp : IsAlignment p px py)
    (xs ys : List α) (hm : s.mismatch ≤ s.matchScore) (hg : 2 * s.gap ≤ s.matchScore) :
    let t := fitness s (score s p) xs.length ys.length
    let best := score s p + Cslib.Bioinformatics.Alignment.NeedlemanWunsch.nwTab s.subst s.gap xs ys
    IsAlignment (p ++ seed xs ys) (px ++ xs) (py ++ ys) ∧ t.2 ≤ score s (p ++ seed xs ys) ∧
      (∀ a : Alignment α, IsAlignment a xs ys → score s (p ++ a) ≤ t.1) ∧
      t.2 ≤ best ∧ best ≤ t.1 := by
  obtain ⟨lo, hi⟩ := suffix_bounds s hm hg xs ys
  dsimp only [fitness]
  rw [Cslib.Bioinformatics.Alignment.NeedlemanWunsch.nwTab_eq_nwScore]
  refine ⟨isAlignment_append hp (seed_valid xs ys), ?_, ?_, by omega, by omega⟩
  · rw [score, alignmentScore_append]
    exact add_le_add_right (lower_le_seed s hm xs ys) _
  · intro a ha
    rw [score, alignmentScore_append]
    exact add_le_add_right (score_le_upper s hm hg ha) _

omit [DecidableEq α] in
private theorem move_suffixes {x y u v : List α} {a b : Option α}
    (h : ((a, b), u, v) ∈ moves x y) : x = a.toList ++ u ∧ y = b.toList ++ v := by
  cases x <;> cases y <;> cases a <;> cases b <;> simp_all [moves]

/-- Write $M$, $M_s$ and $G$ for the integer scores of a match, a mismatch and one gap column,
respectively. The fitness pair of a legal child, relative to its parent's pair $t$. A match adds
$M-M_s$ to the lower endpoint only; a mismatch adds $M_s-M$ to the upper endpoint only. A gap
consuming the longer suffix leaves both endpoints unchanged. Any other gap adds $2G-M$ and
$2G-M_s$, respectively. No inequalities on the scores are needed.
Chakraborty and Bandyopadhyay (2013), Lemmas 1–3. -/
theorem child_fitness (n : Node α) (m : Move α) (h : m ∈ moves n.left n.right) :
    let t := fitness s (score s n.prefix) n.left.length n.right.length
    let wide := (t.1 + (2 * s.gap - s.matchScore), t.2 + (2 * s.gap - s.mismatch))
    let k := extend n m
    fitness s (score s k.prefix) k.left.length k.right.length = match m.1 with
      | (some a, some b) => if a = b then (t.1, t.2 + (s.matchScore - s.mismatch))
          else (t.1 + (s.mismatch - s.matchScore), t.2)
      | (some _, none) => if n.right.length < n.left.length then t else wide
      | (none, some _) => if n.left.length < n.right.length then t else wide
      | (none, none) => t := by
  obtain ⟨⟨a, b⟩, u, v⟩ := m
  obtain ⟨hl, hr⟩ := move_suffixes h
  dsimp only [extend]
  rw [show score s (n.prefix ++ [(a, b)]) = score s n.prefix + columnScore s.subst s.gap (a, b) by
    simp only [score, alignmentScore_append, alignmentScore_singleton], hl, hr]
  cases a with
  | none => cases b with
    | none => cases hx : n.left <;> cases hy : n.right <;> simp [hx, hy, moves] at h
    | some b => simpa [columnScore, Nat.lt_succ_iff] using
        fitness_gap_right s (score s n.prefix) u.length v.length
  | some a => cases b with
    | none => simpa [columnScore, Nat.lt_succ_iff] using
        fitness_gap_left s (score s n.prefix) u.length v.length
    | some b => exact fitness_diagonal s a b (score s n.prefix) u.length v.length

/-- When both a mismatch and two gaps score strictly less than a match, a legal move matches
or shrinks the length difference if and only if it preserves the parent's upper fitness and
has maximal upper fitness among its siblings (ties allowed). For a node with three children and
the paper’s score signs, Chakraborty and Bandyopadhyay (2013), Corollary 1, gives the forward
maximality claim. The equivalence here uses only the two stated inequalities and also covers
boundary nodes. -/
theorem preferred_iff_preserves_and_maximizes (hm : s.mismatch < s.matchScore)
    (hg : 2 * s.gap < s.matchScore) (n : Node α) (m : Move α) (h : m ∈ moves n.left n.right) :
    (match m.1 with
      | (some a, some b) => a = b
      | (some _, none) => n.right.length < n.left.length
      | (none, some _) => n.left.length < n.right.length
      | (none, none) => False) ↔
    (extend n m).upper s = n.upper s ∧ ∀ k ∈ n.children, k.upper s ≤ (extend n m).upper s := by
  refine ⟨preferred_maximal s hm.le hg.le n m h, ?_⟩
  rintro ⟨he, _⟩
  obtain ⟨⟨a, b⟩, u, v⟩ := m
  have hf := congrArg Prod.fst (child_fitness s n ((a, b), u, v) h)
  dsimp only [Node.upper] at he
  dsimp only at hf
  rw [he] at hf
  cases a with
  | none => cases b with
    | none => cases hx : n.left <;> cases hy : n.right <;> simp [hx, hy, moves] at h
    | some b =>
      by_contra hn
      change ¬ n.left.length < n.right.length at hn
      simp only [ite_eq_right hn] at hf
      omega
  | some a => cases b with
    | none =>
      by_contra hn
      change ¬ n.right.length < n.left.length at hn
      simp only [ite_eq_right hn] at hf
      omega
    | some b =>
      by_contra hn
      change a ≠ b at hn
      simp only [ite_eq_right hn] at hf
      omega

/-- Write $M$, $M_s$ and $G$ for the integer scores of a match, a mismatch and one gap column,
respectively. With equally long nonempty suffixes and unequal head letters, the two gap children
tie in upper fitness. The mismatch child is at least as good as either gap exactly when
$2G\le M_s$, and at most as good exactly when $M_s\le 2G$. Child estimates: Chakraborty and
Bandyopadhyay (2013). -/
theorem equal_length_mismatch_children (a b : α) (hab : a ≠ b) (p : ℤ) (k : ℕ) :
    let diag := (fitness s (p + s.subst a b) k k).1
    let left := (fitness s (p + s.gap) k (k + 1)).1
    let right := (fitness s (p + s.gap) (k + 1) k).1
    left = right ∧ (left ≤ diag ↔ 2 * s.gap ≤ s.mismatch) ∧
      (diag ≤ left ↔ s.mismatch ≤ 2 * s.gap) := by
  dsimp only
  simp only [fitness_diagonal s a b p k k, ite_eq_right hab, fitness_gap_left s p k (k + 1),
    fitness_gap_right s p (k + 1) k, ite_eq_right (show ¬ k + 1 ≤ k by omega)]
  refine ⟨trivial, ?_, ?_⟩ <;> constructor <;> intro h <;> omega

/-- At the same pair of consumed prefixes, a strictly better prefix path makes every extension
 of the worse path strictly suboptimal, regardless of the scoring parameters.
 Dominance rule: Chakraborty and Bandyopadhyay (2013), Lemma 4. -/
theorem dominated_completion_lt_nwScore {p q a : Alignment α} {px py xs ys : List α}
    (hp : IsAlignment p px py) (hq : IsAlignment q px py) (ha : IsAlignment a xs ys)
    (hbetter : score s p < score s q) :
    IsAlignment (p ++ a) (px ++ xs) (py ++ ys) ∧
      score s (p ++ a) < nwScore s.subst s.gap (px ++ xs) (py ++ ys) := by
  refine ⟨isAlignment_append hp ha, ?_⟩
  calc
    score s (p ++ a) < score s (q ++ a) := by
      simpa only [score, alignmentScore_append, add_lt_add_iff_right] using hbetter
    _ ≤ _ := alignmentScore_le_nwScore _ _ _ _ _ (isAlignment_append hq ha)

/-- Write $M$, $M_s$ and $G$ for the integer scores of a match, a mismatch and one gap column,
 respectively. If an upper fitness estimate is no larger than a feasible incumbent's score, each
 completion scores at most the incumbent. If that completion attains the global optimum, the
 incumbent attains it too. This uses $M_s\le M$ and $2G\le M$, not a comparison between $M_s$
 and $2G$. Upper-bound pruning: Chakraborty and Bandyopadhyay (2013), Lemma 4. -/
theorem incumbent_pruning {p a best : Alignment α} {px py xs ys : List α}
    (hm : s.mismatch ≤ s.matchScore) (hg : 2 * s.gap ≤ s.matchScore)
    (ha : IsAlignment a xs ys) (hb : IsAlignment best (px ++ xs) (py ++ ys))
    (hcut : (fitness s (score s p) xs.length ys.length).1 ≤ score s best) :
    score s (p ++ a) ≤ score s best ∧
      (score s (p ++ a) = nwScore s.subst s.gap (px ++ xs) (py ++ ys) →
        score s best = nwScore s.subst s.gap (px ++ xs) (py ++ ys)) := by
  have h : score s (p ++ a) ≤ score s best := by
    refine le_trans ?_ hcut
    rw [score, alignmentScore_append]
    exact add_le_add_right (score_le_upper s hm hg ha) _
  refine ⟨h, fun hopt => le_antisymm (alignmentScore_le_nwScore _ _ _ _ _ hb) ?_⟩
  simpa only [← hopt] using h

/-- Write $M$, $M_s$ and $G$ for positive match, negative mismatch and negative gap scores.
At every partial alignment, the FOGSAA lower fitness estimate is no larger than the score of a
feasible completion and bounds the optimum from below, while the upper estimate bounds every
completion. Each node has at most three children. Their fitness updates are the exact match,
mismatch and two gap cases; a match or a gap in the shorter suffix has maximal upper fitness.
Strict same-cell dominance and an
upper estimate no larger than a feasible incumbent safely prune the branch. The best-first search
returns a valid alignment with both the Needleman–Wunsch table score and the optimal score.

Source: A. Chakraborty and S. Bandyopadhyay, "FOGSAA: Fast Optimal Global Sequence Alignment
Algorithm", Scientific Reports 3 (2013) 1746, equations (1)–(6), Lemmas 1–4, Corollary 1, and
"Proof of Correctness of FOGSAA". -/
theorem fitness_bounds_and_safe_pruning (hM : 0 < s.matchScore) (hMs : s.mismatch < 0)
    (hG : s.gap < 0) (xs ys : List α) :
    (∀ (p : Alignment α) (px py us vs : List α), IsAlignment p px py →
      let t := fitness s (score s p) us.length vs.length
      let best := score s p +
        Cslib.Bioinformatics.Alignment.NeedlemanWunsch.nwTab s.subst s.gap us vs
      IsAlignment (p ++ seed us vs) (px ++ us) (py ++ vs) ∧
        t.2 ≤ score s (p ++ seed us vs) ∧
        (∀ a : Alignment α, IsAlignment a us vs → score s (p ++ a) ≤ t.1) ∧
        t.2 ≤ best ∧ best ≤ t.1) ∧
    (∀ n : Node α, n.children.length ≤ 3) ∧
    (∀ (n : Node α) (m : Move α), m ∈ moves n.left n.right →
      let t := fitness s (score s n.prefix) n.left.length n.right.length
      let wide := (t.1 + (2 * s.gap - s.matchScore), t.2 + (2 * s.gap - s.mismatch))
      let k := extend n m
      fitness s (score s k.prefix) k.left.length k.right.length = match m.1 with
        | (some a, some b) => if a = b then (t.1, t.2 + (s.matchScore - s.mismatch))
            else (t.1 + (s.mismatch - s.matchScore), t.2)
        | (some _, none) => if n.right.length < n.left.length then t else wide
        | (none, some _) => if n.left.length < n.right.length then t else wide
        | (none, none) => t) ∧
    (∀ (n : Node α) (m : Move α), m ∈ moves n.left n.right →
      (match m.1 with
        | (some a, some b) => a = b
        | (some _, none) => n.right.length < n.left.length
        | (none, some _) => n.left.length < n.right.length
        | (none, none) => False) →
      (extend n m).upper s = n.upper s ∧
        ∀ k ∈ n.children, k.upper s ≤ (extend n m).upper s) ∧
    (∀ (p q a : Alignment α) (px py us vs : List α), IsAlignment p px py →
      IsAlignment q px py → IsAlignment a us vs → score s p < score s q →
      IsAlignment (p ++ a) (px ++ us) (py ++ vs) ∧
        score s (p ++ a) < nwScore s.subst s.gap (px ++ us) (py ++ vs)) ∧
    (∀ (p a best : Alignment α) (px py us vs : List α), IsAlignment p px py →
      IsAlignment a us vs → IsAlignment best (px ++ us) (py ++ vs) →
      (fitness s (score s p) us.length vs.length).1 ≤ score s best →
      IsAlignment (p ++ a) (px ++ us) (py ++ vs) ∧ score s (p ++ a) ≤ score s best ∧
        (score s (p ++ a) = nwScore s.subst s.gap (px ++ us) (py ++ vs) →
          score s best = nwScore s.subst s.gap (px ++ us) (py ++ vs))) ∧
    IsAlignment (align s xs ys) xs ys ∧
      score s (align s xs ys) =
        Cslib.Bioinformatics.Alignment.NeedlemanWunsch.nwTab s.subst s.gap xs ys ∧
      score s (align s xs ys) = nwScore s.subst s.gap xs ys := by
  have hm : s.mismatch ≤ s.matchScore := by omega
  have hg : 2 * s.gap ≤ s.matchScore := by omega
  have hm' : s.mismatch < s.matchScore := by omega
  have hg' : 2 * s.gap < s.matchScore := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, align_correct s hm hg xs ys⟩
  · intro p px py us vs hp
    exact completion_bounds s hp us vs hm hg
  · rintro ⟨_, left, right⟩
    cases left <;> cases right <;> simp [Node.children, moves]
  · intro n m h
    exact child_fitness s n m h
  · intro n m h preferred
    exact (preferred_iff_preserves_and_maximizes s hm' hg' n m h).mp preferred
  · intro p q a px py us vs hp hq ha hbetter
    exact dominated_completion_lt_nwScore s hp hq ha hbetter
  · intro p a best px py us vs hp ha hb hcut
    exact ⟨isAlignment_append hp ha, incumbent_pruning s hm hg ha hb hcut⟩

end Cslib.Bioinformatics.Alignment.BranchAndBoundAlignmentBounds
