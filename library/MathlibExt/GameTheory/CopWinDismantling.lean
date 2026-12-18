/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Capture by one cop and finite graph dismantling

The board is the induced graph on a finite set of vertices. Occupying the same vertex is a
capture, including at placement or between the two halves of a round. The cop commits to one
policy depending only on the current locations, not on the starting robber or the round.

Source: Florian Lehner, [*Cops, robbers, and infinite graphs*](https://arxiv.org/abs/1410.8412v4), arXiv v4, March 30, 2015, Theorem 1 and §3. Lehner attributes the finite characterization to Nowakowski–Winkler and independently to Quilliot.
-/

@[expose] public section

namespace MathlibExt.GameTheory.CopWinDismantling

open Finset

variable {V : Type*} (G : SimpleGraph V)

/-- **A player may stay or traverse one edge.** This is the closed-neighborhood move relation.

Source: Florian Lehner, [*Cops, robbers, and infinite graphs*](https://arxiv.org/abs/1410.8412v4), March 30, 2015, §§1–3 (reflexive graph convention); represented here on a simple graph. -/
def Step (x y : V) : Prop := x = y ∨ G.Adj x y

private theorem step_symm {x y : V} (h : Step G x y) : Step G y x :=
  h.elim (fun e => Or.inl e.symm) (fun a => Or.inr a.symm)

/-- **Capture in at most $n$ cop turns on a board $S$.** At $(c,r)$ the cop may choose a legal
move in $P(c,r)$. If it does not catch $r$, every legal robber reply must permit capture within
the remaining budget. At zero turns only an existing coincidence counts.

Source: Lehner, [*Cops, robbers, and infinite graphs*](https://arxiv.org/abs/1410.8412v4), March 30, 2015, §3 (alternation and capture); the bounded recursion with an allowed policy set is defined here. -/
def CaptureIn (s : Finset V) (P : V → V → Set V) : ℕ → V → V → Prop
  | 0, c, r => c = r
  | n + 1, c, r => c = r ∨ ∃ y ∈ s, Step G c y ∧ y ∈ P c r ∧
      (y = r ∨ ∀ z ∈ s, Step G r z → CaptureIn s P n y z)

/-- **One observed-position policy forces capture.** Choose a legal initial cop vertex before
the robber chooses a vertex. The same legal function $\sigma(c,r)$ must force capture from
every such placement, with a finite number of cop turns sufficient for each placement.

Source: Lehner, [*Cops, robbers, and infinite graphs*](https://arxiv.org/abs/1410.8412v4), March 30, 2015, §3, Theorem 1 (single-cop winning strategy on a finite graph). -/
def CopWin (s : Finset V) : Prop :=
  ∃ c ∈ s, ∃ σ : V → V → V, (∀ x ∈ s, ∀ r ∈ s, σ x r ∈ s ∧ Step G x (σ x r)) ∧
    ∀ r ∈ s, ∃ n, CaptureIn G s (fun x z => {σ x z}) n c r

/-- **Closed-neighborhood domination on the current board.** The vertices $d$ and $v$ are
distinct members of $S$, and $N[v]\cap S\subseteq N[d]\cap S$.

Source: Lehner, [*Cops, robbers, and infinite graphs*](https://arxiv.org/abs/1410.8412v4), March 30, 2015, §2 (domination in an induced graph). -/
def Dominates (s : Finset V) (d v : V) : Prop :=
  d ∈ s ∧ v ∈ s ∧ d ≠ v ∧ ∀ x ∈ s, Step G v x → Step G d x

/-- **A dismantling removes dominated vertices down to one vertex.** Domination is retested
on the remaining board at each deletion. Reading the same steps backwards constructs the graph.

Source: Lehner, [*Cops, robbers, and infinite graphs*](https://arxiv.org/abs/1410.8412v4), March 30, 2015, §§2–3, Theorem 1 (finite construction and its reverse deletion order). -/
inductive Dismantlable [DecidableEq V] : Finset V → Prop
  | single (v : V) : Dismantlable {v}
  | remove {s : Finset V} {d v : V} : Dominates G s d v →
      Dismantlable (s.erase v) → Dismantlable s

private abbrev free (s : Finset V) := CaptureIn G s (fun _ _ => Set.univ)

private lemma next_turn {s : Finset V} {c r : V} (hr : r ∈ s) (h : Step G c r) (n : ℕ) :
    free G s (n + 1) c r := Or.inr ⟨r, hr, h, trivial, Or.inl rfl⟩

private lemma more_time {s : Finset V} {P : V → V → Set V} {n k : ℕ} (h : n ≤ k) {c r : V}
    (w : CaptureIn G s P n c r) : CaptureIn G s P k c r := by
  have one (m : ℕ) {a b : V} (hw : CaptureIn G s P m a b) : CaptureIn G s P (m + 1) a b := by
    induction m generalizing a b with
    | zero => exact Or.inl hw
    | succ m ih =>
      rcases hw with e | ⟨y, hy, hstep, hP, e | hall⟩
      · exact Or.inl e
      · exact Or.inr ⟨y, hy, hstep, hP, Or.inl e⟩
      · exact Or.inr ⟨y, hy, hstep, hP, Or.inr (fun z hz h => ih (hall z hz h))⟩
  exact Nat.le_induction w (fun m _ => one m) k h

private lemma forget_policy {s : Finset V} {P : V → V → Set V} {n : ℕ} {c r : V}
    (h : CaptureIn G s P n c r) : free G s n c r := by
  induction n generalizing c r with
  | zero => exact h
  | succ n ih =>
    rcases h with e | ⟨y, hy, hstep, _, e | hall⟩
    · exact Or.inl e
    · exact Or.inr ⟨y, hy, hstep, trivial, Or.inl e⟩
    · exact Or.inr ⟨y, hy, hstep, trivial, Or.inr (fun z hz h => ih (hall z hz h))⟩

-- Select a single move at the least winning horizon, so the same policy works for all budgets.
private lemma policy_iff (s : Finset V) : CopWin G s ↔ ∃ c ∈ s, ∀ r ∈ s, ∃ n, free G s n c r := by
  classical
  constructor
  · rintro ⟨c, hc, σ, _, h⟩
    exact ⟨c, hc, fun r hr => (h r hr).imp fun _ hw => forget_policy G hw⟩
  · rintro ⟨c, hc, hall⟩
    have pick (x r : V) : ∃ y, (x ∈ s → y ∈ s) ∧ Step G x y ∧
        ∀ n, x ≠ r → free G s (n + 1) x r →
          y = r ∨ ∀ z ∈ s, Step G r z → free G s n y z := by
      by_cases hw : ∃ n, free G s n x r
      · generalize he : Nat.find hw = t
        have h := Nat.find_spec hw
        rw [he] at h
        cases t with
        | zero => exact ⟨x, id, Or.inl rfl, fun _ hne => (hne h).elim⟩
        | succ t =>
          rcases h with e | ⟨y, hy, hstep, _, h⟩
          · exact ⟨x, id, Or.inl rfl, fun _ hne => (hne e).elim⟩
          · refine ⟨y, fun _ => hy, hstep, fun n _ hn => ?_⟩
            have hle := Nat.find_min' hw hn
            rw [he] at hle
            exact h.imp_right (fun hh z hz hz' => more_time G (Nat.le_of_succ_le_succ hle)
              (hh z hz hz'))
      · exact ⟨x, id, Or.inl rfl, fun n _ hn => (hw ⟨n + 1, hn⟩).elim⟩
    choose σ hmem hlegal hbest using pick
    refine ⟨c, hc, σ, fun x hx r _ => ⟨hmem x r hx, hlegal x r⟩, fun r hr => ?_⟩
    obtain ⟨n, hn⟩ := hall r hr
    refine ⟨n, ?_⟩
    clear hall hr
    induction n generalizing c r with
    | zero => exact hn
    | succ n ih =>
      by_cases e : c = r
      · exact Or.inl e
      · exact Or.inr ⟨σ c r, hmem _ _ hc, hlegal _ _, rfl,
          (hbest c r n e hn).imp_right (fun h z hz hz' => ih _ (hmem _ _ hc) z (h z hz hz'))⟩

variable [DecidableEq V]

private def fold (v d x : V) : V := if x = v then d else x

private lemma fold_mem {s : Finset V} {v d x : V} (h : Dominates G s d v) (hx : x ∈ s) :
    fold v d x ∈ s.erase v := by
  by_cases he : x = v <;> simp [fold, he, hx, h.1, h.2.2.1]

private lemma fold_step {s : Finset V} {v d x y : V} (h : Dominates G s d v)
    (hx : x ∈ s) (hy : y ∈ s) (he : Step G x y) : Step G (fold v d x) (fold v d y) := by
  by_cases ex : x = v <;> by_cases ey : y = v <;> simp only [fold, ite_eq_left, ex, ey]
  · exact Or.inl rfl
  · exact h.2.2.2 y hy (ex ▸ he)
  · exact step_symm G (h.2.2.2 x hx (ey ▸ step_symm G he))
  · exact he

-- Project the cop through the fold while the robber stays on the smaller board.
private lemma project {s : Finset V} {v d : V} (h : Dominates G s d v)
    (n : ℕ) (c r : V) (hc : c ∈ s) (hr : r ∈ s.erase v) (hw : free G s n c r) :
    free G (s.erase v) n (fold v d c) r := by
  have fix : fold v d r = r := ite_eq_right (mem_erase.mp hr).1
  induction n generalizing c r with
  | zero => exact hw ▸ fix
  | succ n ih =>
    rcases hw with e | ⟨y, hy, hstep, _, e | hall⟩
    · exact Or.inl (e ▸ fix)
    · exact Or.inr ⟨_, fold_mem G h hy, fold_step G h hc hy hstep, trivial, Or.inl (e ▸ fix)⟩
    · refine Or.inr ⟨_, fold_mem G h hy, fold_step G h hc hy hstep, trivial, Or.inr ?_⟩
      intro z hz he
      exact ih y z hy hz (hall z (mem_erase.mp hz).2 he) (ite_eq_right (mem_erase.mp hz).1)

private lemma shadow_step {s : Finset V} {v d : V} (h : Dominates G s d v)
    {r y : V} (he : y = fold v d r) (x : V) (hx : x ∈ s) (hs : Step G r x) : Step G y x := by
  subst y
  by_cases e : r = v
  · simpa [fold, e] using h.2.2.2 x hx (e ▸ hs)
  · simpa [fold, e] using hs

-- Shadow a robber on the larger board. Catching just the shadow leaves one extra cop turn:
-- every escape from the folded vertex is in its dominator's closed neighborhood.
private lemma lift_win {s : Finset V} {v d : V} (h : Dominates G s d v) (n : ℕ) (c r : V)
    (hc : c ∈ s.erase v) (hr : r ∈ s) (hw : free G (s.erase v) n c (fold v d r)) :
    free G s (n + 1) c r := by
  induction n generalizing c r with
  | zero => exact next_turn G hr (shadow_step G h hw r hr (Or.inl rfl)) 0
  | succ n ih =>
    rcases hw with e | ⟨y, hy, hstep, _, e | hall⟩
    · exact next_turn G hr (shadow_step G h e r hr (Or.inl rfl)) _
    · exact Or.inr ⟨y, (mem_erase.mp hy).2, hstep, trivial, Or.inr
        (fun z hz he => next_turn G hz (shadow_step G h e z hz he) n)⟩
    · refine Or.inr ⟨y, (mem_erase.mp hy).2, hstep, trivial, Or.inr ?_⟩
      intro z hz he
      exact ih y z hy hz (hall _ (fold_mem G h hz) (fold_step G h hr hz he))

private lemma fold_iff {s : Finset V} {v d : V} (h : Dominates G s d v) :
    CopWin G s ↔ CopWin G (s.erase v) := by
  rw [policy_iff, policy_iff]
  constructor
  · rintro ⟨c, hc, hw⟩
    refine ⟨_, fold_mem G h hc, fun r hr => ?_⟩
    obtain ⟨n, hn⟩ := hw r (mem_erase.mp hr).2
    exact ⟨n, project G h n c r hc hr hn⟩
  · rintro ⟨c, hc, hw⟩
    refine ⟨c, (mem_erase.mp hc).2, fun r hr => ?_⟩
    obtain ⟨n, hn⟩ := hw _ (fold_mem G h hr)
    exact ⟨n + 1, lift_win G h n c r hc hr hn⟩

omit [DecidableEq V] in
private lemma find_corner {s : Finset V} (hs : 1 < s.card) (hw : CopWin G s) :
    ∃ d v, Dominates G s d v := by
  classical
  by_contra! hnone
  have safe (c r : V) (hc : c ∈ s) (hr : r ∈ s) (hn : c ≠ r) :
      ∃ z ∈ s, Step G r z ∧ ¬ Step G c z := by
    by_contra! bad
    exact hnone c r ⟨hc, hr, hn, bad⟩
  have evade (n : ℕ) (c r : V) (hc : c ∈ s) (hr : r ∈ s) (far : ¬ Step G c r) :
      ¬ free G s n c r := by
    induction n generalizing c r with
    | zero => exact fun h => far (Or.inl h)
    | succ n ih =>
      rintro (e | ⟨y, hy, hstep, _, h⟩)
      · exact far (Or.inl e)
      · have hn : y ≠ r := fun e => far (e ▸ hstep)
        obtain ⟨z, hz, hs', hf⟩ := safe y r hy hr hn
        exact ih y z hy hz hf (h.resolve_left hn z hz hs')
  obtain ⟨c, hc, hw⟩ := (policy_iff G s).mp hw
  obtain ⟨r, hr, hn⟩ := s.exists_mem_ne hs c
  obtain ⟨z, hz, _, hf⟩ := safe c r hc hr hn.symm
  obtain ⟨n, hn'⟩ := hw z hz
  exact evade n c z hc hz hf hn'

/-- **One cop can force capture exactly on dismantlable finite boards.** For an undirected
graph induced on a nonempty finite vertex set $S$, an observed-position winning policy exists
if and only if dominated vertices can be removed successively until a singleton remains.

Source: Florian Lehner, [*Cops, robbers, and infinite graphs*](https://arxiv.org/abs/1410.8412v4), v4, March 30, 2015, Theorem 1, §1 and proof in §3, p. 6; finite result attributed there to Nowakowski–Winkler and Quilliot. -/
theorem copWin_iff_dismantlable (s : Finset V) (hs : s.Nonempty) :
    CopWin G s ↔ Dismantlable G s := by
  constructor
  · intro hw
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases he : s.card = 1
      · obtain ⟨v, rfl⟩ := card_eq_one.mp he; exact .single v
      · obtain ⟨d, v, h⟩ := find_corner G (by have := hs.card_pos; omega) hw
        exact .remove h (ih _ (erase_ssubset h.2.1) ⟨d, mem_erase.mpr ⟨h.2.2.1, h.1⟩⟩
          ((fold_iff G h).mp hw))
  · intro h
    induction h with
    | single v => exact (policy_iff G _).mpr ⟨v, mem_singleton_self _, fun r hr =>
        ⟨0, (mem_singleton.mp hr).symm⟩⟩
    | remove h _ ih => exact (fold_iff G h).mpr (ih ⟨_, mem_erase.mpr ⟨h.2.2.1, h.1⟩⟩)

/-- **A play records both token locations before each cop turn.** The robber observes the cop's
placement and each move. Sequences can continue after a coincidence: only the first capture
matters. The cop policy is required to be legal in the winning criterion below.

Source: Florian Lehner, [*Cops, robbers, and infinite graphs*](https://arxiv.org/abs/1410.8412v4), March 30, 2015, §§1 and 3 (alternating game); the infinite sequence representation is used here. -/
def IsPlay (s : Finset V) (σ : V → V → V) (start : V) (cop robber : ℕ → V) : Prop :=
  cop 0 = start ∧ robber 0 ∈ s ∧ (∀ i, cop (i + 1) = σ (cop i) (robber i)) ∧
    ∀ i, robber (i + 1) ∈ s ∧ Step G (robber i) (robber (i + 1))

omit [DecidableEq V] in
private lemma sees_capture {s : Finset V} {σ : V → V → V} {c : V} {x y : ℕ → V}
    (p : IsPlay G s σ c x y) (n k : ℕ) (h : CaptureIn G s (fun a b => {σ a b}) n (x k) (y k)) :
    ∃ t, x t = y t ∨ x (t + 1) = y t := by
  induction n generalizing k with
  | zero => exact ⟨k, Or.inl h⟩
  | succ n ih =>
    rcases h with eq | ⟨v, _, _, hp, eq | cont⟩
    · exact ⟨k, Or.inl eq⟩
    · exact ⟨k, Or.inr ((p.2.2.1 k).trans ((Set.mem_singleton_iff.mp hp).symm.trans eq))⟩
    · have eq := (Set.mem_singleton_iff.mp hp).trans (p.2.2.1 k).symm
      exact ih (k + 1) (eq ▸ cont _ (p.2.2.2 k).1 (p.2.2.2 k).2)

-- Finite branching turns failure of every finite bound into an infinite avoiding play.
omit [DecidableEq V] in
private lemma avoiding_play {s : Finset V} (σ : V → V → V)
    (leg : ∀ x ∈ s, ∀ r ∈ s, σ x r ∈ s ∧ Step G x (σ x r)) {c r : V} (hc : c ∈ s) (hr : r ∈ s)
    (hn : ¬ ∃ n, CaptureIn G s (fun x z => {σ x z}) n c r) :
    ∃ x y, IsPlay G s σ c x y ∧ ∀ t, x t ≠ y t ∧ x (t + 1) ≠ y t := by
  classical
  let W (x z : V) := ∃ n, CaptureIn G s (fun a b => {σ a b}) n x z
  let Q := {q : V × V // q.1 ∈ s ∧ q.2 ∈ s ∧ ¬ W q.1 q.2}
  have nohit (q : Q) : σ q.1.1 q.1.2 ≠ q.1.2 := by
    intro eq
    obtain ⟨hx, hz, hn⟩ := q.property
    exact hn ⟨1, Or.inr ⟨_, (leg _ hx _ hz).1, (leg _ hx _ hz).2, rfl, Or.inl eq⟩⟩
  have reply (q : Q) : ∃ z ∈ s, Step G q.1.2 z ∧ ¬ W (σ q.1.1 q.1.2) z := by
    obtain ⟨hx, hr', hlose⟩ := q.property
    by_contra! hall
    let y := σ q.1.1 q.1.2
    let B z := if w : W y z then Nat.find w else 0
    apply hlose
    refine ⟨s.sup B + 1, Or.inr ⟨y, (leg _ hx _ hr').1, (leg _ hx _ hr').2, rfl, Or.inr ?_⟩⟩
    intro z hz hadj
    have w : W y z := hall z hz hadj
    have hb : Nat.find w ≤ s.sup B := by simpa [B, w] using (le_sup (f := B) hz)
    exact more_time G hb (Nat.find_spec w)
  let advance (q : Q) : Q := ⟨(σ q.1.1 q.1.2, (reply q).choose),
    (leg _ q.2.1 _ q.2.2.1).1, (reply q).choose_spec.1, (reply q).choose_spec.2.2⟩
  let q : ℕ → Q := Nat.rec ⟨(c, r), hc, hr, hn⟩ (fun _ => advance)
  refine ⟨fun i => (q i).1.1, fun i => (q i).1.2, ⟨rfl, hr, fun _ => rfl, ?_⟩, ?_⟩
  · exact fun i => ⟨(q (i + 1)).2.2.1, (reply (q i)).choose_spec.2.1⟩
  · exact fun t => ⟨fun e => (q t).2.2.2 ⟨0, e⟩, nohit (q t)⟩

/-- **Dismantling is equivalent to eventual capture against every play.** One first placement
and one legal positional policy must work against all robber trajectories. Capture can occur
at placement, after a cop step, or after a robber step; no time bound is assumed.

Source: Florian Lehner, [*Cops, robbers, and infinite graphs*](https://arxiv.org/abs/1410.8412v4), v4, March 30, 2015, Theorem 1, §§1 and 3 (finite graphs); agreement of the sequence and bounded-turn formulations is proved here. -/
theorem dismantlable_iff_eventual_capture (s : Finset V) (hs : s.Nonempty) :
    Dismantlable G s ↔ ∃ c ∈ s, ∃ σ : V → V → V,
      (∀ x ∈ s, ∀ r ∈ s, σ x r ∈ s ∧ Step G x (σ x r)) ∧ ∀ x y, IsPlay G s σ c x y →
        ∃ t, x t = y t ∨ x (t + 1) = y t := by
  rw [← copWin_iff_dismantlable G s hs]
  constructor
  · rintro ⟨c, hc, σ, leg, h⟩
    refine ⟨c, hc, σ, leg, fun x y p => ?_⟩
    obtain ⟨n, hn⟩ := h _ p.2.1
    exact sees_capture G p n 0 (by simpa only [p.1] using hn)
  · rintro ⟨c, hc, σ, leg, hw⟩
    refine ⟨c, hc, σ, leg, fun r hr => ?_⟩
    by_contra hn
    obtain ⟨x, y, p, h⟩ := avoiding_play G σ leg hc hr hn
    obtain ⟨t, he⟩ := hw x y p
    exact he.elim (h t).1 (h t).2

end MathlibExt.GameTheory.CopWinDismantling
