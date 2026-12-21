/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-! # The Erdős–Szekeres avoidance game with decreasing target three -/

@[expose] public section

namespace MathlibExt.GameTheory.ErdosSzekeresGame

/-- **A monotone subsequence extendible by a new entry.**
Let $h$ be a finite list of rationals stored newest first, $x$ a rational, $k$ a natural
number and $R$ a binary relation on rationals. The predicate says one can select $k$ entries
from $h$ in chronological order, with $R$ from each selected entry to the next and from the
last to $x$. The empty selection always works. For $R$ equal to strict increase or strict
decrease, the selection followed by $x$ is a monotone subsequence of length $k+1$.

Source: Lara Pudwell, [arXiv:2411.17875v5](https://arxiv.org/html/2411.17875v5), 5 March 2026,
§§1–2 (subsequence patterns and the rational version of the game); DMTCS 27:1 (2026), article 6.
The relation argument also permits other adjacency conditions on a subsequence. -/
inductive Run (R : ℚ → ℚ → Prop) : List ℚ → ℚ → ℕ → Prop where
  | empty {h x} : Run R h x 0
  | skip {h x z k} : Run R h x k → Run R (z :: h) x k
  | take {h x z k} : R z x → Run R h z k → Run R (z :: h) x (k+1)

/-- **Safe rational move with decreasing target three.**
For a positive increasing target $a$, a finite history $h$ in reverse chronological order and
a rational $x$, a safe move appends a number not used earlier and completes neither a strictly
increasing subsequence of length $a$ nor a strictly decreasing subsequence of length three.
Only subsequences ending at $x$ are tested. The two forbidden prefix lengths are $a-1$ and
$2$; subtraction in the first is truncated if the definition is evaluated at $a=0$.

Source: Lara Pudwell, [arXiv:2411.17875v5](https://arxiv.org/html/2411.17875v5), 5 March 2026,
§§1–2, avoidance rules, specialized here to decreasing triples. -/
def Safe (a : ℕ) (h : List ℚ) (x : ℚ) : Prop :=
  x ∉ h ∧ ¬ Run (· < ·) h x (a-1) ∧ ¬ Run (· > ·) h x 2

/-- **Forced win in the rational avoidance game.**
Two players alternate appending fresh rationals to a common list. Starting from a history
without a forbidden pattern, with increasing target $a>0$ and decreasing target three, the
player who first completes either pattern loses. A winning strategy from the current history
chooses a safe entry and provides a winning continuation after every safe reply; an unsafe
reply loses immediately. Lists are stored newest first, so prepending records a later move.
The same definition uses the truncated prefix length $a-1$ at zero.

Source: Lara Pudwell, [arXiv:2411.17875v5](https://arxiv.org/html/2411.17875v5), 5 March 2026,
§1 (rational play) and §4, Theorem 2 (avoidance). Ranks record the relative order of the moves. -/
inductive Winning (a : ℕ) : List ℚ → Prop where
  | play {h} (x : ℚ) : Safe a h x →
      (∀ y, Safe a (x :: h) y → Winning a (y :: x :: h)) → Winning a h

/-- **Longest subsequence that can precede a candidate move.**
Given a finite rational history in reverse play order, a rational $x$ and a decidable relation
$R$ on rationals, compute the maximum length of a selection that can precede $x$. Successive
selected values, read in play order and followed by $x$, must satisfy $R$. The length is zero
for an empty history. At the newest entry one can skip it or, when it is related to $x$, use it
after an eligible selection from the older history.

Source: Lara Pudwell, [arXiv:2411.17875v5](https://arxiv.org/html/2411.17875v5), 5 March 2026,
§2 (ending lengths). Here the bound is queried before appending $x$, for a decidable relation. -/
def height (R : ℚ → ℚ → Prop) [DecidableRel R] : List ℚ → ℚ → ℕ
  | [], _ => 0
  | z :: h, x => max (height R h x) (if R z x then height R h z + 1 else 0)

private theorem run_iff (R : ℚ → ℚ → Prop) [DecidableRel R] (h : List ℚ) (x : ℚ) (k : ℕ) :
    Run R h x k ↔ k ≤ height R h x := by
  induction h generalizing k x with
  | nil =>
    constructor
    · intro r; cases r; rfl
    · intro hk; have : k = 0 := Nat.eq_zero_of_le_zero hk; subst k; exact .empty
  | cons z h ih =>
    rw [height, le_max_iff]
    constructor
    · intro r
      cases r with
      | empty => exact Or.inl (Nat.zero_le _)
      | skip hr => exact Or.inl ((ih _ _).1 hr)
      | take ht hr => exact Or.inr (by simp [ht, (ih _ _).1 hr])
    · rintro (hk | hk)
      · exact .skip ((ih _ _).2 hk)
      · cases k with
        | zero => exact .empty
        | succ k =>
          split_ifs at hk with e
          · exact .take e ((ih _ _).2 (by omega))
          · omega

private abbrev U := height (· < ·)
private abbrev D := height (· > ·)

/-- **Safety test by two subsequence lengths.**
Given a natural target $a$, a finite rational history $h$ stored newest first, and a candidate
$x$, let $u,d$ count the maximum numbers of previous entries in an increasing or decreasing
subsequence, respectively, to which $x$ can be appended. The move is safe for increasing target
$a$ and decreasing target three exactly when $x$ is fresh, $u<a-1$ and $d<2$. The subtraction
is truncated on natural numbers, so no move passes the test when $a=0$ or $a=1$.

Source: Lara Pudwell, [arXiv:2411.17875v5](https://arxiv.org/html/2411.17875v5), 5 March 2026,
§§1–2 (avoidance and ending lengths). This criterion tests an actual candidate rational. -/
theorem safe_iff_height (a : ℕ) (h : List ℚ) (x : ℚ) :
    Safe a h x ↔ x ∉ h ∧ height (· < ·) h x < a - 1 ∧ height (· > ·) h x < 2 := by
  simp only [Safe, run_iff, not_le]

instance instDecidableSafe (a : ℕ) (h : List ℚ) (x : ℚ) : Decidable (Safe a h x) :=
  decidable_of_iff _ (safe_iff_height a h x).symm

private theorem safe_iff (a : ℕ) (h : List ℚ) (x : ℚ) :
    Safe a h x ↔ x ∉ h ∧ U h x < a - 1 ∧ D h x < 2 := safe_iff_height a h x

-- At an opponent turn the upper row has i+1 used columns and the lower row i.
-- Express this directly in terms of actual append queries, not abstract cells.
private structure Front (h : List ℚ) (m : ℚ) (i : ℕ) : Prop where
  mem : m ∈ h
  top : ∀ z ∈ h, z ≤ m
  label : ∀ x ∉ h, D h x < 2 → U h x = if m < x then i+1 else i

private theorem down_zero {h : List ℚ} {x : ℚ} (bound : ∀ z ∈ h, z ≤ x) : D h x = 0 := by
  induction h with
  | nil => rfl
  | cons z h ih => simp [D, height, not_lt_of_ge (bound z (by simp)),
      ih (fun t ht => bound t (by simp [ht]))]

private theorem down_pos {h : List ℚ} {m x : ℚ} (hm : m ∈ h) (hlt : x < m) : 0 < D h x := by
  induction h with
  | nil => simp at hm
  | cons z h ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [D, height, hlt]
    · exact (ih hm).trans_le (le_max_left ..)

-- Insert immediately below the maximum: among finitely many old entries no value
-- strictly below m lies above the chosen rational. The only possible larger entry is m.
private theorem between {x y : ℚ} (h : x < y) : ∃ z : ℚ, x < z ∧ z < y :=
  ⟨(x + y) / 2, by linarith, by linarith⟩

private theorem sorted_cut (h : List ℚ) (hs : h.Pairwise (· < ·)) (b : ℚ)
    (hb : ∀ z ∈ h, b < z) (k : ℕ) (hk : k ≤ h.length) :
    ∃ x, b < x ∧ x ∉ h ∧ (h.filter (· < x)).length = k := by
  induction h generalizing b k with
  | nil => exact ⟨b + 1, by linarith, by simp, (Nat.eq_zero_of_le_zero hk).symm⟩
  | cons z h ih =>
    obtain ⟨hz, hs⟩ := List.pairwise_cons.mp hs
    have bz := hb z (List.mem_cons_self ..)
    cases k with
    | zero =>
      obtain ⟨x, bx, xz⟩ := between bz
      have allGt : ∀ s ∈ z :: h, x < s := fun s hm => (List.mem_cons.mp hm).elim
        (fun e => e ▸ xz) (fun e => xz.trans (hz s e))
      refine ⟨x, bx, fun mem => (allGt _ mem).false, ?_⟩
      have : ((z :: h).filter (· < x)) = [] := List.filter_eq_nil_iff.mpr
        (fun s hm => by simpa using (allGt s hm).not_gt)
      simp [this]
    | succ k =>
      obtain ⟨x, zx, fresh, count⟩ := ih hs z hz k (by simpa using hk)
      exact ⟨x, bz.trans zx, by simp [fresh, zx.ne'], by simp [zx, count]⟩

/-- **Every appended permutation rank is realizable by a rational move.**
For any finite list $h$ of distinct rationals and any natural $k$ from zero through its length,
there is a fresh rational with exactly $k$ old entries below it. Appending it therefore gives
rank $k+1$ in the extended permutation, including the smallest and largest possible ranks.

Source: Lara Pudwell, [arXiv:2411.17875v5](https://arxiv.org/html/2411.17875v5), 5 March 2026,
§1 (equivalence with play over the rationals) and §2 (entry moves). This states the rank
realization used by that formulation, irrespective of the pattern targets. -/
theorem exists_rational_at_rank (h : List ℚ) (hd : h.Nodup) (k : ℕ) (hk : k ≤ h.length) :
    ∃ x ∉ h, (h.filter (· < x)).length = k := by
  let l := h.mergeSort (fun a b => decide (a ≤ b))
  have perm : l.Perm h := List.mergeSort_perm ..
  have sort : l.SortedLT := List.sortedLE_mergeSort.sortedLT_of_nodup (perm.nodup_iff.mpr hd)
  obtain ⟨b, hb⟩ : ∃ b : ℚ, ∀ z ∈ l, b < z := by
    cases e : l with
    | nil => exact ⟨0, by simp⟩
    | cons z xs =>
      have hz := (List.pairwise_cons.mp (e ▸ sort.pairwise)).1
      refine ⟨z - 1, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · linarith
      · linarith [hz t ht]
  obtain ⟨x, _, fresh, eq⟩ := sorted_cut l sort.pairwise b hb k (perm.length_eq.symm ▸ hk)
  exact ⟨x, fun mem => fresh (perm.mem_iff.mpr mem),
    ((perm.filter (fun z => decide (z < x))).length_eq).symm.trans eq⟩

private theorem gap_below (h : List ℚ) (m : ℚ) :
    ∃ r : ℚ, r < m ∧ ∀ z ∈ h, z < m → z < r := by
  induction h with
  | nil => exact ⟨m-1, by linarith, by simp⟩
  | cons z h ih =>
    obtain ⟨r, hr, hb⟩ := ih
    by_cases hz : z < m
    · obtain ⟨s, hs, hsm⟩ := between (max_lt hr hz)
      exact ⟨s, hsm, fun t ht lt => (List.mem_cons.mp ht).elim
        (fun e => e ▸ (le_max_right r z).trans_lt hs)
        (fun mem => (hb t mem lt).trans ((le_max_left r z).trans_lt hs))⟩
    · exact ⟨r, hr, fun t ht lt => (List.mem_cons.mp ht).elim
        (fun e => (hz (e ▸ lt)).elim) (fun mem => hb t mem lt)⟩

private theorem down_gap {m r : ℚ} (h : List ℚ) (ht : ∀ z ∈ h, z ≤ m)
    (hg : ∀ z ∈ h, z < m → z < r) : D h r < 2 := by
  induction h with
  | nil => simp [D, height]
  | cons z h ih =>
    have top (t) (e : t ∈ h) := ht t (List.mem_cons_of_mem _ e)
    have gap (t) (e : t ∈ h) := hg t (List.mem_cons_of_mem _ e)
    have hz := ht z (List.mem_cons_self ..)
    have small := ih top gap
    by_cases rz : r < z
    · have zm : z = m := by
        by_contra ne
        have := hg z (List.mem_cons_self ..) (lt_of_le_of_ne hz ne)
        linarith
      subst z
      simp [D, height, rz, down_zero top, small] at *
    · simpa [D, height, rz] using small

private theorem up_cons (z : ℚ) (h : List ℚ) (x : ℚ) :
    U (z :: h) x = max (U h x) (if z < x then U h z + 1 else 0) := rfl

private theorem dn_cons (z : ℚ) (h : List ℚ) (x : ℚ) :
    D (z :: h) x = max (D h x) (if x < z then D h z + 1 else 0) := rfl

private theorem above {h m i} (f : Front h m i) {x} (e : m < x) :
    x ∉ h ∧ U h x = i+1 ∧ D h x = 0 := by
  have fresh : x ∉ h := fun hx => e.not_ge (f.top x hx)
  have d := down_zero (fun z hz => (f.top z hz).trans e.le)
  exact ⟨fresh, by simpa [e] using f.label x fresh (by omega), d⟩

private theorem below {h m i} (f : Front h m i) {x} (e : x < m) (fresh : x ∉ h) (d : D h x < 2) :
    U h x = i ∧ D h x = 1 := by
  exact ⟨by simpa [e.not_gt] using f.label x fresh d,
    by have := down_pos f.mem e; omega⟩

-- A fresh rational just below m sees at most one descending step. If there was a
-- recent low move y<m, it too can be included below the chosen cut.
private theorem near_top {h m i} (f : Front h m i) (y : ℚ) (ym : y < m) :
    ∃ l, l < m ∧ y < l ∧ l ∉ h ∧ U h l = i ∧ D h l = 1 := by
  obtain ⟨l, lm, gap⟩ := gap_below (y :: h) m
  have sub z (hz : z ∈ h) := gap z (List.mem_cons_of_mem _ hz)
  have fresh : l ∉ h := fun hl => (sub l hl lm).false
  exact ⟨l, lm, gap y (List.mem_cons_self ..) ym, fresh,
    below f lm fresh (down_gap h f.top sub)⟩

-- Adding a low entry and a new record high gives the same labels in either order.
-- Only fresh queries are needed: below the low entry a decreasing triple is unavoidable.
private theorem pair_step {h m i} (f : Front h m i) {l t : ℚ} (lm : l < m) (mt : m < t)
    (ul : U h l = i) (dl : D h l = 1) (rev : Bool) :
    Front (if rev then l :: t :: h else t :: l :: h) t (i+1) := by
  let H := if rev then l :: t :: h else t :: l :: h
  obtain ⟨_, ut, dt⟩ := above f mt
  have lt' := lm.trans mt
  have mem (x : ℚ) : x ∈ H ↔ x = l ∨ x = t ∨ x ∈ h := by
    cases rev <;> simp [H, or_left_comm]
  have up (x : ℚ) : U H x = max (U h x)
      (max (if l < x then i+1 else 0) (if t < x then i+2 else 0)) := by
    cases rev <;> simp [H, up_cons, ul, ut, lt', lt'.not_gt, max_assoc, max_left_comm, max_comm]
  have dn (x : ℚ) : D H x = max (D h x)
      (max (if x < l then 2 else 0) (if x < t then 1 else 0)) := by
    cases rev <;> simp [H, dn_cons, dl, dt, lt', lt'.not_gt, max_assoc, max_left_comm, max_comm]
  change Front H t (i+1)
  refine ⟨(mem _).2 (Or.inr (Or.inl rfl)), ?_, ?_⟩
  · intro z hz
    rcases (mem _).1 hz with rfl | rfl | hz
    · exact lt'.le
    · rfl
    · exact (f.top z hz).trans mt.le
  · intro x fresh safe
    have nx : ¬ (x = l ∨ x = t ∨ x ∈ h) := fun e => fresh ((mem x).2 e)
    simp only [not_or] at nx
    rw [dn] at safe
    have d : D h x < 2 := by omega
    have lx : l < x := by
      rcases lt_trichotomy x l with bad | eq | ok
      · simp [bad] at safe
      · exact (nx.1 eq).elim
      · exact ok
    rw [up, f.label x nx.2.2 d, ite_eq_left lx]
    split_ifs <;> omega

-- A legal entry of both maximal safe labels ends the game: any larger fresh entry
-- extends its increasing subsequence; any smaller one extends its decreasing pair.
private theorem last_move {a h r} (good : Safe a h r) (u : a - 1 ≤ U h r + 1) (d : 1 ≤ D h r) :
    Winning a h := by
  apply Winning.play r good
  intro x safe
  obtain ⟨fresh, hi, hd⟩ := (safe_iff ..).1 safe
  have ne : x ≠ r := fun e => fresh (e ▸ List.mem_cons_self ..)
  rcases lt_or_gt_of_ne ne with less | more
  · rw [dn_cons, ite_eq_left less] at hd; omega
  · rw [up_cons, ite_eq_left more] at hi; omega

-- Induct on the remaining columns. In the last round choose the high end of the
-- lower row directly, rather than trying to maintain the invariant for one more pair.
private theorem trap {a h m i} (f : Front h m i) (room : i + 3 ≤ a) :
    ∀ x, Safe a h x → Winning a (x :: h) := by
  intro x good
  obtain ⟨fresh, _, dx⟩ := (safe_iff ..).1 good
  have ne : x ≠ m := fun e => fresh (e ▸ f.mem)
  rcases lt_or_gt_of_ne ne with low | high
  · obtain ⟨ux, ex⟩ := below f low fresh dx
    by_cases final : i+3 = a
    · obtain ⟨r, rm, xr, fr, ur, dr⟩ := near_top f x low
      have u : U (x :: h) r = i+1 := by simp [up_cons, ur, ux, xr]
      have d : D (x :: h) r = 1 := by simp [dn_cons, xr.not_gt, dr]
      exact last_move ((safe_iff a (x :: h) r).2
        ⟨by simp [xr.ne', fr], by omega, by omega⟩) (by omega) (by omega)
    · let t := m + 1
      have mt : m < t := by dsimp [t]; linarith
      obtain ⟨ft, ut, dt⟩ := above f mt
      have xt := low.trans mt
      refine Winning.play t ((safe_iff a (x :: h) t).2 ⟨by simp [xt.ne', ft], ?_, ?_⟩) ?_
      · simp [up_cons, ux, ut, xt]; omega
      · simp [dn_cons, dt, xt.not_gt]
      · exact trap (a := a) (i := i+1) (pair_step f low mt ux ex false) (by omega)
  · obtain ⟨_, ux, ex⟩ := above f high
    by_cases final : i+3 = a
    · obtain ⟨r, mr, rx⟩ := between high
      obtain ⟨fr, ur, dr⟩ := above f mr
      have u : U (x :: h) r = i+1 := by simp [up_cons, ur, rx.not_gt]
      have d : D (x :: h) r = 1 := by simp [dn_cons, dr, ex, rx]
      apply last_move (r := r) ((safe_iff a (x :: h) r).2 ⟨by simp [rx.ne, fr], by omega, by omega⟩)
        (by omega) (by omega)
    · obtain ⟨r, rm, _, fr, ur, dr⟩ := near_top f (m-1) (by linarith)
      have rx := rm.trans high
      refine Winning.play r ((safe_iff a (x :: h) r).2 ⟨by simp [rx.ne, fr], ?_, ?_⟩) ?_
      · simp [up_cons, ur, rx.not_gt]; omega
      · simp [dn_cons, dr, ex, rx]
      · exact trap (a := a) (i := i+1) (pair_step f rm high ur dr true) (by omega)
termination_by a - i
decreasing_by all_goals omega

/-- **First-player win in the Erdős–Szekeres avoidance game with decreasing target three.**
Let $a\ge3$ be an integer. From the empty sequence, two players take turns appending a fresh
rational. A player loses immediately upon completing a strict rise on $a$ entries or a strict
fall on three; both subsequences respect play
order and need not be consecutive. The first player can force the opponent to lose. This is
the relative-rank game: a move specifies where the new entry lies among the old values,
without changing the comparisons between old entries.

Source: Lara Pudwell, [arXiv:2411.17875v5](https://arxiv.org/html/2411.17875v5), 5 March 2026,
§4, Theorem 2; DMTCS 27:1 (2026), article 6. This uses the equivalent rational move convention
of §1 and proves only the avoidance result for decreasing target three. -/
theorem firstPlayer_wins_three (a : ℕ) (ha : 3 ≤ a) : Winning a [] := by
  apply Winning.play 0 ((safe_iff ..).2 ⟨by simp, by change 0 < a-1; omega, by decide⟩)
  apply trap (m := 0) (i := 0) _ (by omega)
  refine ⟨by simp, by simp, ?_⟩
  intro x fresh _
  simp [height, U]

end MathlibExt.GameTheory.ErdosSzekeresGame
