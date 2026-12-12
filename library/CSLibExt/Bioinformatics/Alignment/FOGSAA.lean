/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.NeedlemanWunschTable

/-!
# Branch-and-bound global alignment with linear gap scores

Chakraborty and Bandyopadhyay, *FOGSAA: Fast Optimal Global Sequence Alignment Algorithm*
(2013), [doi:10.1038/srep01746](https://doi.org/10.1038/srep01746), define present, future and
fitness scores in equations (1)–(6). In Methods, Lemmas 1–3 give the child fitness updates,
Lemma 4 discusses pruning, and Corollary 1 compares children.

For integer scores satisfying `mismatch ≤ matchScore` and `2 * gap ≤ matchScore`,
the upper estimate bounds every completion, the lower estimate bounds the best completion from
below, and best-first search with a feasible incumbent returns an optimal alignment. The paper's
positive match and negative mismatch and gap scores suffice; no order between mismatch and gap
is required. The search has no low-similarity cutoff and uses no affine gaps. No running-time
bound is claimed.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Alignment.FOGSAA

open Cslib.Algorithms.Lean

variable {α : Type*}

/-- The reward for equal letters, the score for unequal letters, and the score per gap column. -/
structure Scores where
  matchScore : ℤ
  mismatch : ℤ
  gap : ℤ

/-- The linear-gap model's substitution score. -/
def Scores.subst (s : Scores) [DecidableEq α] (a b : α) : ℤ :=
  if a = b then s.matchScore else s.mismatch

/-- Score estimate for suffix lengths `u,v`: pair the shorter length and gap the excess. -/
def future (pairScore gap : ℤ) (u v : ℕ) : ℤ :=
  min (u : ℤ) v * pairScore + |(u : ℤ) - v| * gap

/-- Add the present score to each future estimate. The first coordinate uses the match score for
paired letters, the second the mismatch score. The result is an ordered pair, not a set. -/
def fitness (s : Scores) (present : ℤ) (u v : ℕ) : ℤ × ℤ :=
  (present + future s.matchScore s.gap u v, present + future s.mismatch s.gap u v)

private theorem future_swap (k g : ℤ) (u v : ℕ) : future k g u v = future k g v u := by
  simp only [future, min_comm (u : ℤ), abs_sub_comm (u : ℤ)]

private theorem future_diag (k g : ℤ) (u v : ℕ) :
    future k g (u + 1) (v + 1) = future k g u v + k := by
  simp only [future, Nat.cast_add, Nat.cast_one, min_add_add_right, add_sub_add_right_eq_sub]
  ring

private theorem future_left (k g : ℤ) (u v : ℕ) :
    future k g (u + 1) v = future k g u v + (if v ≤ u then g else k - g) := by
  by_cases h : v ≤ u
  · have h₁ : (v : ℤ) ≤ u := by exact_mod_cast h
    have h₂ : (v : ℤ) ≤ u + 1 := by omega
    simp only [future, Nat.cast_add, Nat.cast_one, min_eq_right h₂, min_eq_right h₁,
      abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonneg (sub_nonneg.mpr h₁), ite_eq_left h]
    ring
  · have h₁ : (u : ℤ) ≤ v := by omega
    have h₂ : (u : ℤ) + 1 ≤ v := by omega
    simp only [future, Nat.cast_add, Nat.cast_one, min_eq_left h₂, min_eq_left h₁,
      abs_of_nonpos (sub_nonpos.mpr h₂), abs_of_nonpos (sub_nonpos.mpr h₁), ite_eq_right h]
    ring

/-- A diagonal step consumes one letter on each side. It preserves the upper estimate on a
match and the lower estimate on a mismatch. -/
theorem fitness_diagonal (s : Scores) [DecidableEq α] (a b : α) (p : ℤ) (u v : ℕ) :
    fitness s (p + s.subst a b) u v =
      let t := fitness s p (u + 1) (v + 1)
      if a = b then (t.1, t.2 + (s.matchScore - s.mismatch))
      else (t.1 + (s.mismatch - s.matchScore), t.2) := by
  by_cases h : a = b <;> simp [fitness, Scores.subst, future_diag, h] <;> omega

/-- A gap consuming a left letter preserves both fitness coordinates when the left suffix was
strictly longer. Otherwise add `2 * s.gap - s.matchScore` to the first coordinate and
`2 * s.gap - s.mismatch` to the second. -/
theorem fitness_gap_left (s : Scores) (p : ℤ) (u v : ℕ) :
    fitness s (p + s.gap) u v = let t := fitness s p (u + 1) v
      if v ≤ u then t else (t.1 + (2 * s.gap - s.matchScore), t.2 + (2 * s.gap - s.mismatch)) := by
  by_cases h : v ≤ u <;> simp [fitness, future_left, h] <;> omega

/-- A gap consuming a right letter preserves both fitness coordinates when the right suffix was
strictly longer. Otherwise add `2 * s.gap - s.matchScore` to the first coordinate and
`2 * s.gap - s.mismatch` to the second. -/
theorem fitness_gap_right (s : Scores) (p : ℤ) (u v : ℕ) :
    fitness s (p + s.gap) u v = let t := fitness s p u (v + 1)
      if u ≤ v then t else (t.1 + (2 * s.gap - s.matchScore), t.2 + (2 * s.gap - s.mismatch)) := by
  simpa only [fitness, future_swap _ _ v u, future_swap _ _ (v + 1) u] using
    fitness_gap_left s p v u

/-- A feasible seed: pair the two heads while possible, then gap the remaining letters. -/
def seed : List α → List α → Alignment α
  | [], ys => ys.map fun b => (none, some b)
  | a :: xs, [] => (a :: xs).map fun b => (some b, none)
  | a :: xs, b :: ys => (some a, some b) :: seed xs ys

/-- The seed realizes the input words (even when one of them is empty). -/
theorem seed_valid (xs ys : List α) : IsAlignment (seed xs ys) xs ys := by
  induction xs, ys using seed.induct with
  | case1 ys => simp [seed, IsAlignment, List.filterMap_map]
  | case2 a xs => simp [seed, IsAlignment, List.filterMap_map]
  | case3 a xs b ys ih => simpa [seed, IsAlignment] using ih

variable (s : Scores) [DecidableEq α]

/-- The canonical column sum with these substitution and gap scores. -/
abbrev score := alignmentScore (s.subst (α := α)) s.gap

/-- If `s.mismatch ≤ s.matchScore`, the zip-and-gap alignment `seed xs ys` scores at least
`future s.mismatch s.gap xs.length ys.length`. This need not hold for every alignment. -/
theorem lower_le_seed (h : s.mismatch ≤ s.matchScore) (xs ys : List α) :
    future s.mismatch s.gap xs.length ys.length ≤ score s (seed xs ys) := by
  induction xs, ys using seed.induct with
  | case1 ys => simp [seed, score, alignmentScore, columnScore, List.map_map, Function.comp_def,
      future]
  | case2 a xs =>
    have hz : (0 : ℤ) ≤ xs.length + 1 := by omega
    simp [seed, score, alignmentScore, columnScore, List.map_map, Function.comp_def,
      future, min_eq_right hz, abs_of_nonneg hz, add_mul, add_comm]
  | case3 a xs b ys ih =>
    have hab : s.mismatch ≤ s.subst a b := by unfold Scores.subst; split <;> omega
    simpa only [List.length_cons, future_diag, seed, score, alignmentScore, List.map_cons,
      List.sum_cons, columnScore, add_comm (future ..)] using add_le_add hab ih

/-- If `s.mismatch ≤ s.matchScore` and `2 * s.gap ≤ s.matchScore`, every valid alignment of `xs`
and `ys` scores at most `future s.matchScore s.gap xs.length ys.length`. -/
theorem score_le_upper (hm : s.mismatch ≤ s.matchScore) (hg : 2 * s.gap ≤ s.matchScore)
    {A : Alignment α} {xs ys : List α} (h : IsAlignment A xs ys) :
    score s A ≤ future s.matchScore s.gap xs.length ys.length := by
  obtain ⟨ok, rfl, rfl⟩ := h
  induction A with
  | nil => simp [future, score, alignmentScore]
  | cons c A ih =>
    have ht := ih (fun d hd => ok d (List.mem_cons_of_mem _ hd))
    obtain ⟨a|a, b|b⟩ := c
    · exact (ok _ List.mem_cons_self rfl).elim
    · change s.gap + score s A ≤ future _ _ (A.filterMap Prod.fst).length
        ((A.filterMap Prod.snd).length + 1)
      rw [future_swap _ _ _ (_ + 1), future_left,
        future_swap _ _ (List.filterMap Prod.snd A).length]
      split <;> omega
    · change s.gap + score s A ≤ future _ _ ((A.filterMap Prod.fst).length + 1)
        (A.filterMap Prod.snd).length
      rw [future_left]; split <;> omega
    · have hab : s.subst a b ≤ s.matchScore := by unfold Scores.subst; split <;> omega
      change s.subst a b + score s A ≤ future _ _ ((A.filterMap Prod.fst).length + 1)
        ((A.filterMap Prod.snd).length + 1)
      rw [future_diag]; omega

/-- If `s.mismatch ≤ s.matchScore` and `2 * s.gap ≤ s.matchScore`, the Needleman–Wunsch optimum
lies between the future estimates formed with `s.mismatch` and `s.matchScore`, respectively.
The lower comparison is with the optimum, not with every alignment. -/
theorem suffix_bounds (hm : s.mismatch ≤ s.matchScore) (hg : 2 * s.gap ≤ s.matchScore)
    (xs ys : List α) : future s.mismatch s.gap xs.length ys.length ≤ nwScore s.subst s.gap xs ys ∧
      nwScore s.subst s.gap xs ys ≤ future s.matchScore s.gap xs.length ys.length := by
  obtain ⟨t, ht, he⟩ := exists_alignmentScore_eq_nwScore s.subst s.gap xs ys
  exact ⟨(lower_le_seed s hm xs ys).trans (alignmentScore_le_nwScore _ _ _ _ _ (seed_valid xs ys)),
    he ▸ score_le_upper s hm hg ht⟩

/-- A whole prefix path and the two unconsumed suffixes. No predecessor pointer can be
invalidated by visiting the same cell again. -/
structure Node (α : Type*) where
  «prefix» : Alignment α
  left : List α
  right : List α

/-- A column and the two suffixes after taking it. -/
abbrev Move (α : Type*) := (Option α × Option α) × List α × List α

/-- Legal moves from the given suffixes. -/
def moves : List α → List α → List (Move α)
  | [], [] => []
  | a :: u, [] => [((some a, none), u, [])]
  | [], b :: v => [((none, some b), [], v)]
  | a :: u, b :: v => [((some a, some b), u, v), ((some a, none), u, b :: v),
      ((none, some b), a :: u, v)]

omit [DecidableEq α] in
private theorem mem_moves (x y u v : List α) (a b : Option α) :
    ((a, b), u, v) ∈ moves x y ↔ (a, b) ≠ (none, none) ∧
      x = a.toList ++ u ∧ y = b.toList ++ v := by
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp [moves, eq_comm, and_assoc, and_left_comm, and_comm]

/-- Append the selected column to the path. -/
def extend (n : Node α) (m : Move α) : Node α :=
  ⟨n.prefix ++ [m.1], m.2.1, m.2.2⟩

/-- All legal one-column continuations; there are no moves from a complete alignment. -/
def Node.children (n : Node α) : List (Node α) := (moves n.left n.right).map (extend n)

/-- With `s.mismatch ≤ s.matchScore` and `2 * s.gap ≤ s.matchScore`, this queue key bounds every
completion score from above. It need not be attained. -/
def Node.upper (n : Node α) : ℤ := (fitness s (score s n.prefix) n.left.length n.right.length).1

private theorem upper_extend (n : Node α) {a b : Option α} {u v : List α}
    (ha : n.left = a.toList ++ u) (hb : n.right = b.toList ++ v) :
    (extend n ((a, b), u, v)).upper s =
      (fitness s (score s n.prefix + columnScore s.subst s.gap (a, b)) u.length v.length).1 ∧
    n.upper s = (fitness s (score s n.prefix) (a.toList ++ u).length (b.toList ++ v).length).1 := by
  simp only [Node.upper, extend, score, alignmentScore_append, alignmentScore_singleton, ha, hb,
    and_self]

/-- If `s.mismatch ≤ s.matchScore` and `2 * s.gap ≤ s.matchScore`, every legal child has an
upper estimate at most its parent's upper estimate. -/
theorem child_upper_le (hm : s.mismatch ≤ s.matchScore) (hg : 2 * s.gap ≤ s.matchScore)
    {n k : Node α} (hk : k ∈ n.children) : k.upper s ≤ n.upper s := by
  obtain ⟨⟨⟨a, b⟩, u, v⟩, hmv, rfl⟩ := List.mem_map.mp hk
  obtain ⟨hne, hl, hr⟩ := (mem_moves ..).mp hmv
  obtain ⟨hc, hp⟩ := upper_extend s n hl hr
  rw [hc, hp]
  cases a with
  | none =>
    cases b with
    | none => exact (hne rfl).elim
    | some b =>
      change (fitness s (_ + s.gap) _ _).1 ≤ (fitness s _ u.length (v.length + 1)).1
      rw [fitness_gap_right]; split <;> dsimp <;> omega
  | some a =>
    cases b with
    | none =>
      change (fitness s (_ + s.gap) _ _).1 ≤ (fitness s _ (u.length + 1) v.length).1
      rw [fitness_gap_left]; split <;> dsimp <;> omega
    | some b =>
      change (fitness s (_ + s.subst a b) _ _).1 ≤ (fitness s _ (u.length + 1) (v.length + 1)).1
      rw [fitness_diagonal]; split <;> dsimp <;> omega

/-- If `s.mismatch ≤ s.matchScore` and `2 * s.gap ≤ s.matchScore`, a legal move that matches
equal letters or pairs a gap with a letter from the strictly longer suffix preserves the parent's
upper estimate. Its upper estimate is therefore maximal among the children, possibly tied. -/
theorem preferred_maximal (hm : s.mismatch ≤ s.matchScore) (hg : 2 * s.gap ≤ s.matchScore)
    (n : Node α) (m : Move α) (legal : m ∈ moves n.left n.right)
    (favored : match m.1 with
      | (some a, some b) => a = b
      | (some _, none) => n.right.length < n.left.length
      | (none, some _) => n.left.length < n.right.length
      | (none, none) => False) :
    (extend n m).upper s = n.upper s ∧ ∀ k ∈ n.children, k.upper s ≤ (extend n m).upper s := by
  suffices he : (extend n m).upper s = n.upper s from
    ⟨he, fun k hk => he ▸ child_upper_le s hm hg (k := k) hk⟩
  obtain ⟨⟨a, b⟩, u, v⟩ := m
  obtain ⟨hne, hl, hr⟩ := (mem_moves ..).mp legal
  obtain ⟨hc, hp⟩ := upper_extend s n hl hr
  rw [hc, hp]
  cases a <;> cases b
  · exact (hne rfl).elim
  · change n.left.length < n.right.length at favored
    have h : u.length ≤ v.length := by simpa [hl, hr, Nat.lt_succ_iff] using favored
    change (fitness s (_ + s.gap) _ _).1 = (fitness s _ u.length (v.length + 1)).1
    rw [fitness_gap_right, ite_eq_left h]
  · change n.right.length < n.left.length at favored
    have h : v.length ≤ u.length := by simpa [hl, hr, Nat.lt_succ_iff] using favored
    change (fitness s (_ + s.gap) _ _).1 = (fitness s _ (u.length + 1) v.length).1
    rw [fitness_gap_left, ite_eq_left h]
  · rename_i a b
    change a = b at favored
    change (fitness s (_ + s.subst a b) _ _).1 = (fitness s _ (u.length + 1) (v.length + 1)).1
    rw [fitness_diagonal, ite_eq_left favored]

private def mass (n : Node α) : ℕ := 4 ^ (n.left.length + n.right.length)

private def potential (q : List (Node α)) : ℕ := (q.map mass).sum

omit [DecidableEq α] in
private theorem children_lt (n : Node α) : potential n.children < mass n := by
  obtain ⟨p, x, y⟩ := n
  cases x with
  | nil => cases y with
    | nil => exact Nat.zero_lt_one
    | cons b v => simp [potential, Node.children, moves, extend, mass, pow_succ]
  | cons a u => cases y with
    | nil => simp [potential, Node.children, moves, extend, mass, pow_succ]
    | cons b v =>
      have hp : 0 < 4 ^ (u.length + v.length) := Nat.pow_pos (by decide)
      simp only [potential, Node.children, moves, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, mass, extend, List.length_cons, Nat.succ_add, Nat.add_succ,
      Nat.add_zero, Nat.pow_succ]
      omega

private def Reached (xs ys : List α) (n : Node α) : Prop :=
  ∃ x y, IsAlignment n.prefix x y ∧ x ++ n.left = xs ∧ y ++ n.right = ys

omit [DecidableEq α] in
private theorem reached_append {xs ys : List α} {n : Node α} (hn : Reached xs ys n)
    {t : Alignment α} (ht : IsAlignment t n.left n.right) :
    IsAlignment (n.prefix ++ t) xs ys := by
  obtain ⟨x, y, hp, rfl, rfl⟩ := hn
  exact isAlignment_append hp ht

omit [DecidableEq α] in
private theorem reached_child {xs ys : List α} {n k : Node α} (hn : Reached xs ys n)
    (hk : k ∈ n.children) : Reached xs ys k := by
  obtain ⟨⟨⟨a, b⟩, u, v⟩, hm, rfl⟩ := List.mem_map.mp hk
  obtain ⟨hne, hl, hr⟩ := (mem_moves ..).mp hm
  obtain ⟨x, y, hp, rfl, rfl⟩ := hn
  have hc : IsAlignment [(a, b)] a.toList b.toList := by
    cases a <;> cases b <;> simp_all [IsAlignment]
  exact ⟨_, _, isAlignment_append hp hc, by simp [extend, hl], by simp [extend, hr]⟩

private def Covers (z : ℤ) (n : Node α) : Prop :=
  ∃ t, IsAlignment t n.left n.right ∧ score s (n.prefix ++ t) = z

/-- The first column of any nonempty continuation determines a legal child. -/
private theorem follow {z : ℤ} {n : Node α} (h : Covers s z n) :
    (n.left = [] ∧ n.right = [] ∧ score s n.prefix = z) ∨
    ∃ k ∈ n.children, Covers s z k := by
  obtain ⟨t, ht, hs⟩ := h
  cases t with
  | nil => exact Or.inl ⟨ht.2.1.symm, ht.2.2.symm, by simpa using hs⟩
  | cons c t =>
    obtain ⟨a, b⟩ := c
    let u := t.filterMap Prod.fst
    let v := t.filterMap Prod.snd
    have h₁ : n.left = a.toList ++ u := by rw [← ht.2.1]; cases a <;> rfl
    have h₂ : n.right = b.toList ++ v := by rw [← ht.2.2]; cases b <;> rfl
    have hm := (mem_moves n.left n.right u v a b).mpr ⟨ht.1 _ List.mem_cons_self, h₁, h₂⟩
    refine Or.inr ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, t, ⟨?_, rfl, rfl⟩, ?_⟩
    · exact fun d hd => ht.1 d (List.mem_cons_of_mem _ hd)
    · simpa only [extend, List.append_assoc, List.singleton_append] using hs

/-- Strict same-cell dominance compares real prefix paths, never a default score at a missing
cell. For fixed inputs the two remaining suffixes identify the consumed positions. -/
def beats (better current : Node α) : Bool := decide
  (better.left = current.left ∧ better.right = current.right ∧
    score s current.prefix < score s better.prefix)

private theorem not_covers_of_beats {xs ys : List α} {n k : Node α} (hk : Reached xs ys k)
    (hb : beats s k n) : ¬ Covers s (nwScore s.subst s.gap xs ys) n := by
  obtain ⟨hl, hr, hp⟩ := of_decide_eq_true hb
  rintro ⟨t, ht, hs⟩
  have ht' : IsAlignment t k.left k.right := hl ▸ hr ▸ ht
  have hle := alignmentScore_le_nwScore s.subst s.gap xs ys _ (reached_append hk ht')
  simp only [score, alignmentScore_append] at hs hp hle
  omega

private theorem covers_le {z : ℤ} {n : Node α} (hm : s.mismatch ≤ s.matchScore)
    (hg : 2 * s.gap ≤ s.matchScore) (h : Covers s z n) : z ≤ n.upper s := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [score, alignmentScore_append]
  exact add_le_add_right (score_le_upper s hm hg ht) _

/-- Order the whole finite frontier by decreasing upper estimate. Ties do not suppress moves. -/
def rank (q : List (Node α)) := q.mergeSort fun a b => decide (b.upper s ≤ a.upper s)

private theorem rank_top {q rest : List (Node α)} {n : Node α} (h : rank s q = n :: rest) :
    ∀ k ∈ q, k.upper s ≤ n.upper s := by
  have hh := List.pairwise_mergeSort (le := fun (a b : Node α) => decide (b.upper s ≤ a.upper s))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ h₁ h₂ => h₂.trans h₁)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total ..) q
  change (rank s q).Pairwise _ at hh
  rw [h, List.pairwise_cons] at hh
  intro k hk
  have hmem : k ∈ rank s q := List.mem_mergeSort.mpr hk
  rw [h, List.mem_cons] at hmem
  rcases hmem with rfl | hm
  · exact le_rfl
  · exact of_decide_eq_true (hh.1 k hm)

/-- Best-first worklist loop with a structural fuel counter. With zero fuel or an empty frontier
it returns the supplied incumbent. -/
def search : ℕ → List (Node α) → List (Node α) → Alignment α → Alignment α
  | 0, _, _, best => best
  | fuel + 1, q, seen, best => match rank s q with
    | [] => best
    | n :: rest =>
      if n.upper s ≤ score s best then best
      else if seen.any (fun k => beats s k n) then search fuel rest seen best
      else search fuel (n.children ++ rest) (n :: seen)
        (if n.left = [] ∧ n.right = [] then n.prefix else best)

/-- Best-first global alignment starting from a feasible zip-and-gap incumbent. For integer scores
with `s.mismatch ≤ s.matchScore` and `2 * s.gap ≤ s.matchScore`, its score is the Needleman–Wunsch
optimum (`align_correct`). Outside these conditions the search may return a suboptimal seed. -/
def align (xs ys : List α) : Alignment α :=
  search s (4 ^ (xs.length + ys.length)) [⟨[], xs, ys⟩] [] (seed xs ys)

private theorem search_correct (hm : s.mismatch ≤ s.matchScore) (hg : 2 * s.gap ≤ s.matchScore)
    (xs ys : List α) (fuel : ℕ) (q seen : List (Node α)) (best : Alignment α)
    (hf : potential q ≤ fuel) (hq : ∀ k ∈ q, Reached xs ys k)
    (hs : ∀ k ∈ seen, Reached xs ys k) (hb : IsAlignment best xs ys)
    (hc : score s best = nwScore s.subst s.gap xs ys ∨
      ∃ k ∈ q, Covers s (nwScore s.subst s.gap xs ys) k) :
    IsAlignment (search s fuel q seen best) xs ys ∧
      score s (search s fuel q seen best) = nwScore s.subst s.gap xs ys := by
  let opt := nwScore s.subst s.gap xs ys
  have hbest : score s best ≤ opt := alignmentScore_le_nwScore _ _ _ _ _ hb
  induction fuel generalizing q seen best with
  | zero =>
    cases q with
    | nil => exact ⟨hb, hc.resolve_right (by simp)⟩
    | cons n rest =>
      have hp : 0 < mass n := Nat.pow_pos (by decide)
      change mass n + potential rest ≤ 0 at hf
      omega
  | succ fuel ih =>
    have perm : (rank s q).Perm q := List.mergeSort_perm ..
    rw [search]
    cases he : rank s q with
    | nil =>
      rw [he] at perm
      have hnil : q = [] := (List.Perm.nil_eq perm).symm
      exact ⟨hb, hc.resolve_right (by simp [hnil])⟩
    | cons n rest =>
      rw [he] at perm
      have hsum := (perm.map mass).sum_eq
      change mass n + potential rest = potential q at hsum
      have hp : 0 < mass n := Nat.pow_pos (by decide)
      have hn := hq n (perm.mem_iff.mp List.mem_cons_self)
      have hr : ∀ k ∈ rest, Reached xs ys k :=
        fun k hk => hq k (perm.mem_iff.mp (List.mem_cons_of_mem _ hk))
      dsimp only
      by_cases cut : n.upper s ≤ score s best
      · rw [ite_eq_left cut]
        refine ⟨hb, hc.elim id ?_⟩
        rintro ⟨k, hk, hc'⟩
        exact le_antisymm hbest ((covers_le s hm hg hc').trans ((rank_top s he k hk).trans cut))
      rw [ite_eq_right cut]
      have carry : score s best = opt ∨ Covers s opt n ∨ ∃ k ∈ rest, Covers s opt k := by
        rcases hc with h | ⟨k, hk, hc'⟩
        · exact Or.inl h
        rcases List.mem_cons.mp (perm.mem_iff.mpr hk) with rfl | hk'
        · exact Or.inr (Or.inl hc')
        · exact Or.inr (Or.inr ⟨k, hk', hc'⟩)
      split
      · rename_i dom
        obtain ⟨k, hk, hbeat⟩ := List.any_eq_true.mp dom
        apply ih rest seen best (by omega) hr hs hb
        · exact carry.imp_right (fun hor =>
            hor.resolve_left (not_covers_of_beats s (hs k hk) hbeat))
        · exact hbest
      · have hchild := children_lt n
        have budget : potential (n.children ++ rest) ≤ fuel := by
          simpa only [potential, List.map_append, List.sum_append] using
            (show potential n.children + potential rest ≤ fuel by omega)
        have hq' : ∀ k ∈ n.children ++ rest, Reached xs ys k := fun k hk =>
          (List.mem_append.mp hk).elim (reached_child hn) (hr k)
        have hs' : ∀ k ∈ n :: seen, Reached xs ys k := fun k hk =>
          (List.mem_cons.mp hk).elim (fun h => h ▸ hn) (hs k)
        have promote : (∃ k ∈ rest, Covers s opt k) → ∃ k ∈ n.children ++ rest, Covers s opt k :=
          fun ⟨k, hk, h⟩ => ⟨k, List.mem_append_right _ hk, h⟩
        by_cases leaf : n.left = [] ∧ n.right = []
        · rw [ite_eq_left leaf]
          have good : IsAlignment n.prefix xs ys := by
            simpa only [List.append_nil] using
              (reached_append (t := []) hn (by simp [IsAlignment, leaf.1, leaf.2]))
          have hlt : score s best < score s n.prefix := by
            simpa [Node.upper, fitness, future, leaf.1, leaf.2] using lt_of_not_ge cut
          have hle : score s n.prefix ≤ opt := alignmentScore_le_nwScore _ _ _ _ _ good
          apply ih _ _ _ budget hq' hs' good _ hle
          rcases carry with h | h | h
          · exact Or.inl (by omega)
          · rcases follow s h with ⟨_, _, h⟩ | ⟨k, hk, h⟩
            · exact Or.inl h
            · exact Or.inr ⟨k, List.mem_append_left _ hk, h⟩
          · exact Or.inr (promote h)
        · rw [ite_eq_right leaf]
          apply ih _ _ _ budget hq' hs' hb _ hbest
          rcases carry with h | h | h
          · exact Or.inl h
          · rcases follow s h with ⟨h₁, h₂, _⟩ | ⟨k, hk, h⟩
            · exact (leaf ⟨h₁, h₂⟩).elim
            · exact Or.inr ⟨k, List.mem_append_left _ hk, h⟩
          · exact Or.inr (promote h)

/-- If `s.mismatch ≤ s.matchScore` and `2 * s.gap ≤ s.matchScore`, best-first search returns a
legal global alignment whose score is both the Needleman–Wunsch table value and the optimal global
alignment score. A positive match and negative mismatch and gap imply both inequalities. -/
theorem align_correct (hm : s.mismatch ≤ s.matchScore) (hg : 2 * s.gap ≤ s.matchScore)
    (xs ys : List α) : IsAlignment (align s xs ys) xs ys ∧
      score s (align s xs ys) = NeedlemanWunsch.nwTab s.subst s.gap xs ys ∧
      score s (align s xs ys) = nwScore s.subst s.gap xs ys := by
  let root : Node α := ⟨[], xs, ys⟩
  have hr : Reached xs ys root := ⟨[], [], by simp [IsAlignment, root], rfl, rfl⟩
  obtain ⟨t, ht, he⟩ := exists_alignmentScore_eq_nwScore s.subst s.gap xs ys
  have hc : Covers s (nwScore s.subst s.gap xs ys) root := ⟨t, ht, he⟩
  obtain ⟨valid, eq⟩ := search_correct s hm hg xs ys (4 ^ (xs.length + ys.length)) [root] []
    (seed xs ys) (by simp [potential, mass, root]) (by simpa using hr) (by simp)
    (seed_valid xs ys) (Or.inr ⟨root, List.mem_cons_self, hc⟩)
  exact ⟨valid, eq.trans (NeedlemanWunsch.nwTab_eq_nwScore ..).symm, eq⟩

end Cslib.Bioinformatics.Alignment.FOGSAA
