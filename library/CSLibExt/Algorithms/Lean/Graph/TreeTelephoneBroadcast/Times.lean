/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Batteries.Data.Vector.Lemmas

/-!
# Longest-subtree-first telephone broadcasting

Once a vertex has heard the message it can call one child per round. Its children may in
turn call their children in parallel. The two tables below are filled in opposite level
orders: first the remaining subtree durations, then the absolute reception times. Ranks
within a sibling set put longer durations first and break ties by vertex number.
-/

public section

namespace Cslib.Algorithms.Lean.TreeTelephoneBroadcast

open Finset

variable {n : ℕ}

/-- **Parent and level tables of a rooted tree.** The parent of each nonsource vertex
identifies the edge leading toward the source. Levels strictly increase away from it.
The source does not call itself, regardless of the value stored for its parent.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6), for
recursing into each component at the neighbor of its informed source. -/
structure Rooting (n : ℕ) where
  /-- The initially informed vertex. -/
  root : Fin n
  /-- The neighbor toward the root, unused at the root. -/
  parent : Fin n → Fin n
  /-- Levels used to order the two passes. -/
  level : Fin n → ℕ
  /-- A parent comes before its child. -/
  lower : ∀ x, x ≠ root → level (parent x) < level x

namespace Rooting

variable (T : Rooting n)

/-- **Children of a calling vertex.** These are exactly the nonsource vertices whose
parent is that vertex.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6), for the
single-neighbor components. -/
@[expose] def children (v : Fin n) : Finset (Fin n) :=
  univ.filter fun x => x ≠ T.root ∧ T.parent x = v

private theorem child_iff {x v : Fin n} : x ∈ T.children v ↔ x ≠ T.root ∧ T.parent x = v := by
  simp [children]

private def before (d : Fin n → ℕ) (a b : Fin n) : Prop := d b < d a ∨ (d a = d b ∧ a ≤ b)

private instance (d : Fin n → ℕ) (a b : Fin n) : Decidable (before d a b) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem before_trans {d : Fin n → ℕ} {a b c : Fin n}
    (ab : before d a b) (bc : before d b c) : before d a c := by
  unfold before at *; rcases ab with h | ⟨h,s⟩ <;> rcases bc with k | ⟨k,t⟩ <;> omega

private theorem before_total (d : Fin n → ℕ) (a b : Fin n) : before d a b ∨ before d b a := by
  unfold before; omega

private theorem before_antisymm {d : Fin n → ℕ} {a b : Fin n}
    (ab : before d a b) (ba : before d b a) : a = b := by
  unfold before at *; apply Fin.ext; omega

/-- **One-based call slot among the children.** A child with greater remaining time
is called sooner. Among siblings of equal remaining time the smaller label goes first.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6), for the
nonincreasing component times. The label tie rule is a deterministic choice here. -/
def slot (d : Fin n → ℕ) (v x : Fin n) : ℕ := ((T.children v).filter fun y => before d y x).card

private theorem slot_pos {d : Fin n → ℕ} {v x : Fin n} (hx : x ∈ T.children v) :
    0 < T.slot d v x := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx, Or.inr ⟨rfl,le_rfl⟩⟩⟩

private theorem slot_lt {d : Fin n → ℕ} {v x y : Fin n} (hy : y ∈ T.children v)
    (xy : before d x y) (ne : x ≠ y) : T.slot d v x < T.slot d v y := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro z hz; obtain ⟨hz,h⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,before_trans h xy⟩
  · intro eq
    have m : y ∈ (T.children v).filter (fun z => before d z y) :=
      mem_filter.mpr ⟨hy,Or.inr ⟨rfl,le_rfl⟩⟩
    rw [← eq] at m; exact ne (before_antisymm xy (mem_filter.mp m).2)

private theorem slot_inj {d : Fin n → ℕ} {v x y : Fin n} (hx : x ∈ T.children v)
    (hy : y ∈ T.children v) (eq : T.slot d v x = T.slot d v y) : x = y := by
  by_contra ne
  rcases before_total d x y with a | b
  · exact (T.slot_lt hy a ne).ne eq
  · exact (T.slot_lt hx b (Ne.symm ne)).ne eq.symm

private def longest (d : Fin n → ℕ) (v : Fin n) : ℕ :=
  (T.children v).sup fun x => T.slot d v x + d x

private theorem longest_congr {d e : Fin n → ℕ} {v : Fin n}
    (agree : ∀ x ∈ T.children v, d x = e x) : T.longest d v = T.longest e v := by
  unfold longest; apply sup_congr rfl; intro x hx
  rw [agree x hx]; congr 1; unfold slot; congr 1; apply filter_congr
  intro y hy; simp [before,agree x hx,agree y hy]

-- Each rank is processed once; unchanged vector entries survive later stages.
private def sweep (rank : Fin n → ℕ) (step : (Fin n → ℕ) → Fin n → ℕ) : ℕ → Vector ℕ n
  | 0 => Vector.replicate n 0
  | k + 1 => let old := sweep rank step k
             Vector.ofFn (fun x => if rank x = k then step (fun y => old[y]) x else old[x])

private theorem sweep_stable (rank : Fin n → ℕ) (step : (Fin n → ℕ) → Fin n → ℕ)
    (x : Fin n) {j k : ℕ} (lt : rank x < j) (le : j ≤ k) :
    (sweep rank step k)[x] = (sweep rank step j)[x] := by
  induction k,le using Nat.le_induction with
  | base => rfl
  | succ k hk ih => simpa [sweep,show rank x ≠ k by omega] using ih

private def evaluated (rank : Fin n → ℕ) (step : (Fin n → ℕ) → Fin n → ℕ) : Vector ℕ n :=
  sweep rank step (univ.sup rank + 1)

private theorem evaluated_eq (rank : Fin n → ℕ) (step : (Fin n → ℕ) → Fin n → ℕ)
    (locality : ∀ x (a b : Fin n → ℕ), (∀ y, rank y < rank x → a y = b y) → step a x = step b x)
    (x : Fin n) : (evaluated rank step)[x] = step (fun y => (evaluated rank step)[y]) x := by
  have bound : rank x ≤ univ.sup rank := le_sup (mem_univ x)
  unfold evaluated
  rw [sweep_stable rank step x (j := rank x + 1) (by omega) (by omega : _ ≤ univ.sup rank + 1)]
  conv_lhs => rw [sweep]; simp
  apply locality; intro y lt
  exact (sweep_stable rank step y lt (by omega : rank x ≤ univ.sup rank + 1)).symm

private def heightRank (x : Fin n) := univ.sup T.level - T.level x

private theorem rank_child {x v : Fin n} (hx : x ∈ T.children v) :
    T.heightRank x < T.heightRank v := by
  obtain ⟨ne,rfl⟩ := (child_iff T).mp hx; have := T.lower x ne
  have : T.level x ≤ univ.sup T.level := le_sup (mem_univ x); unfold heightRank; omega

/-- **Remaining broadcast times.** From a leaf no call is needed. At an internal vertex
take the maximum, over its children, of the child's call slot plus its remaining time.
The table is computed from the deepest level upwards.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6), for the
maximum of position plus component time, here with only ordinary single-neighbor calls. -/
def durations : Vector ℕ n := evaluated T.heightRank T.longest

/-- **Subtree recurrence.** Ordering children by nonincreasing remaining time, the
completion time at their parent is the largest of the one-based slot plus child time,
with value zero for no children.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6). -/
theorem durations_eq (v : Fin n) : T.durations[v] =
    (T.children v).sup (fun x => T.slot (fun y => T.durations[y]) v x + T.durations[x]) :=
  evaluated_eq T.heightRank T.longest (fun _ _ _ h => T.longest_congr fun y hy =>
    h y (T.rank_child hy)) v

private def receptionStep (d : Vector ℕ n) (a : Fin n → ℕ) (v : Fin n) :=
  if v = T.root then 0 else a (T.parent v) + T.slot (fun y => d[y]) (T.parent v) v

/-- **Absolute reception rounds.** Start the root at round zero and add the local call
slot to its parent's reception round at each nonsource vertex. Simultaneous calls in
different branches are retained.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6), for the
order of informing the components. The absolute-time reconstruction is given here. -/
def receptions : Vector ℕ n := let d := T.durations; evaluated T.level (T.receptionStep d)

private theorem reception_eq (v : Fin n) : T.receptions[v] =
    T.receptionStep T.durations (fun y => T.receptions[y]) v := by
  apply evaluated_eq; intro x a b eq; by_cases root : x = T.root
  · simp [receptionStep,root]
  · simp [receptionStep,root,eq _ (T.lower x root)]

/-- **Reception-time constraints.** The source is informed at round zero. Every other
vertex is informed strictly later than its parent, and no parent informs two distinct
children in the same round.

Source: Aminian et al., [§1, p. 1](https://arxiv.org/pdf/2501.12316v2#page=1), for the
one-call-per-round model. -/
@[expose] def ValidTimes (t : Fin n → ℕ) : Prop := t T.root = 0 ∧
  (∀ x, x ≠ T.root → t (T.parent x) < t x) ∧ ∀ v, Set.InjOn t (T.children v : Set (Fin n))

private theorem recv_child (x : Fin n) (ne : x ≠ T.root) : T.receptions[x] =
    T.receptions[T.parent x] + T.slot (fun y => T.durations[y]) (T.parent x) x := by
  simpa [receptionStep,ne] using T.reception_eq x

/-- **Longer subtrees are called first, with stable label ties.** For two children of
one parent, greater remaining time implies a strictly earlier reception round. Equal
remaining times are resolved in increasing order of the vertex label.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6), for the
nonincreasing time order. The deterministic tie rule is chosen here. -/
theorem calls_longest_first {v x y : Fin n} (hx : x ∈ T.children v) (hy : y ∈ T.children v)
    (priority : T.durations[y] < T.durations[x] ∨ (T.durations[x] = T.durations[y] ∧ x < y)) :
    T.receptions[x] < T.receptions[y] := by
  obtain ⟨nx,px⟩ := (child_iff T).mp hx; obtain ⟨ny,py⟩ := (child_iff T).mp hy
  have xy : x ≠ y := by rintro rfl; rcases priority with h | ⟨_,h⟩ <;> exact (lt_irrefl _ h)
  have order : before (fun z => T.durations[z]) x y :=
    priority.imp_right fun ⟨eq,h⟩ => ⟨eq,h.le⟩
  have slots := T.slot_lt hy order xy
  rw [T.recv_child x nx,T.recv_child y ny]
  simpa only [px,py,Nat.add_lt_add_iff_left] using slots

/-- **Longest-first calls give valid reception rounds.** The absolute rounds strictly
increase down each branch and separate calls made by the same parent.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6), for
ordering the single-neighbor components. Feasibility with deterministic ties is proved here. -/
theorem receptions_valid : T.ValidTimes (fun x => T.receptions[x]) := by
  refine ⟨by simpa [receptionStep] using T.reception_eq T.root,?_,?_⟩
  · intro x ne; change T.receptions[T.parent x] < T.receptions[x]; rw [T.recv_child x ne]
    have := T.slot_pos (d := fun y => T.durations[y]) ((child_iff T).mpr ⟨ne,rfl⟩); omega
  · intro v x hx y hy eq
    obtain ⟨nx,px⟩ := (child_iff T).mp hx; obtain ⟨ny,py⟩ := (child_iff T).mp hy
    change T.receptions[x] = T.receptions[y] at eq
    rw [T.recv_child x nx,T.recv_child y ny] at eq; simp only [px,py] at eq
    exact T.slot_inj hx hy (Nat.add_left_cancel eq)

/-- **Completion by the root's duration.** The absolute reception time of each vertex
plus its remaining time is at most the duration at the root.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6), for the
maximum recurrence; the all-vertices bound is proved here. -/
theorem receptions_add_le (x : Fin n) : T.receptions[x] + T.durations[x] ≤ T.durations[T.root] := by
  induction x using (measure T.level).wf.induction with
  | h x ih =>
    by_cases ne : x = T.root
    · subst x; have h : T.receptions[T.root] = 0 := T.receptions_valid.1; omega
    · have up := ih (T.parent x) (T.lower x ne); rw [T.recv_child x ne]
      have fit := le_sup (f := fun y => T.slot (fun z => T.durations[z]) (T.parent x) y +
        T.durations[y]) ((child_iff T).mpr ⟨ne,rfl⟩)
      rw [← T.durations_eq] at fit; omega

/-- **Every feasible reception schedule obeys the subtree lower bound.** If all vertices
have heard by $K$, then at each vertex its reception time plus the computed remaining
time is at most $K$. This includes competitors that idle or make a different tie choice.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6), for the
longest-first recurrence. The lower bound by counting distinct sibling calls is proved here. -/
theorem validTimes_lower {t : Fin n → ℕ} (ok : T.ValidTimes t) {K : ℕ} (doneBy : ∀ x, t x ≤ K)
    (v : Fin n) : t v + T.durations[v] ≤ K := by
  induction v using (measure T.heightRank).wf.induction with
  | h v ih =>
    suffices T.durations[v] ≤ K - t v by have := doneBy v; omega
    rw [T.durations_eq]; apply Finset.sup_le; intro x hx
    have fit := ih x (T.rank_child hx)
    let initial := (T.children v).filter (fun y => before (fun z => T.durations[z]) y x)
    have room : initial.card ≤ (Ioc (t v) (K - T.durations[x])).card := by
      apply card_le_card_of_injOn t
      · intro y hy; obtain ⟨mem,order⟩ := mem_filter.mp hy
        obtain ⟨ne,par⟩ := (child_iff T).mp mem
        have later := ok.2.1 y ne; rw [par] at later
        have sub := ih y (T.rank_child mem)
        have dur : T.durations[x] ≤ T.durations[y] := by dsimp only [before] at order; omega
        exact mem_Ioc.mpr ⟨later,by omega⟩
      · intro a ha b hb; exact ok.2.2 v (mem_filter.mp ha).1 (mem_filter.mp hb).1
    rw [Nat.card_Ioc] at room; change T.slot (fun y => T.durations[y]) v x ≤ _ at room
    obtain ⟨ne,e⟩ := (child_iff T).mp hx
    have later := ok.2.1 x ne; rw [e] at later; omega

end Rooting

end Cslib.Algorithms.Lean.TreeTelephoneBroadcast
