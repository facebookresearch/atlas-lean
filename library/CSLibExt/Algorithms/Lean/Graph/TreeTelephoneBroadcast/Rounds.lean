/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeTelephoneBroadcast.Times
public import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeDefs

/-!
# From subtree times to legal telephone calls

In the repository's original undirected broadcast model a round uses disjoint edges,
each from an informed vertex to a previously uninformed one. First reception times in any
completed schedule starting from the root alone increase along parent edges of a tree.
Conversely, suitable reception
times reconstruct all rounds, not just a bound on their number.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.TreeTelephoneBroadcast

open Finset SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime

variable {i : MinimumBroadcastTimeInstance} (T : Rooting i.1)

/-- **The parent edges describe the given graph.** Its undirected edges are precisely the
links from nonsource vertices to their parents. There are no shortcuts between branches.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6), for the
single-neighbor component case; this is the parent-map formulation for trees. -/
def Fits {n : ℕ} (T : Rooting n) (G : SimpleGraph (Fin n)) : Prop := ∀ u v,
  G.Adj u v ↔ (u ≠ T.root ∧ T.parent u = v) ∨ (v ≠ T.root ∧ T.parent v = u)

/-- **Simultaneous calls in one round.** A nonsource vertex is called on its parent edge
in the round numbered by its reception time. With valid times the resulting edges form a
matching; no calls are needed after the last reception.

Source: Aminian et al., [§1, p. 1](https://arxiv.org/pdf/2501.12316v2#page=1), for the
ordinary one-call-per-vertex model. -/
def roundEdges {n : ℕ} (T : Rooting n) (t : Fin n → ℕ) (j : ℕ) : Finset (Sym2 (Fin n)) :=
  (univ.filter (fun x => x ≠ T.root ∧ t x = j)).image fun x => s(T.parent x, x)

private theorem mem_round {n : ℕ} {T : Rooting n} {t : Fin n → ℕ} {j : ℕ} {e} :
    e ∈ roundEdges T t j ↔ ∃ x, x ≠ T.root ∧ t x = j ∧ s(T.parent x, x) = e := by
  simp only [roundEdges,mem_image,mem_filter,mem_univ,true_and]; grind

/-- **Every reconstructed round is a broadcast step.** The vertices informed through
round $j$ are exactly those with reception time at most $j$. The calls in round $j+1$
are pairwise endpoint-disjoint original edges and update this set to the next one.

Source: Aminian et al., [§1, p. 1](https://arxiv.org/pdf/2501.12316v2#page=1), for the round
model. The translation to the undirected edge-set conditions is proved here. -/
theorem roundEdges_step {t : Fin i.1 → ℕ} (fit : Fits T (Graph i)) (ok : T.ValidTimes t) (j : ℕ) :
    BroadcastStep i {v | t v ≤ j} (roundEdges T t (j + 1) : Set _) {v | t v ≤ j + 1} := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e he; obtain ⟨x,nx,_,rfl⟩ := mem_round.mp he; exact (fit _ _).mpr (.inr ⟨nx,rfl⟩)
  · intro e he; obtain ⟨x,nx,time,rfl⟩ := mem_round.mp he; have earlier := ok.2.1 x nx
    exact ⟨T.parent x,x,rfl,show t (T.parent x) ≤ j by omega,
      show ¬ t x ≤ j by omega⟩
  · intro e he f hf ne z hz hz'; obtain ⟨x,nx,tx,rfl⟩ := mem_round.mp he
    obtain ⟨y,ny,ty,rfl⟩ := mem_round.mp hf
    have lt₁ := ok.2.1 x nx; have lt₂ := ok.2.1 y ny
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> rcases Sym2.mem_iff.mp hz' with h | h
    · have mx : x ∈ T.children (T.parent x) := by simp [Rooting.children,nx]
      have my : y ∈ T.children (T.parent x) := by simp [Rooting.children,ny,h]
      exact ne (congrArg (fun a => s(T.parent a, a)) (ok.2.2 _ mx my (tx.trans ty.symm)))
    · rw [h] at lt₁; omega
    · rw [h] at tx; omega
    · exact ne (congrArg (fun a => s(T.parent a, a)) h)
  · ext x; change t x ≤ j + 1 ↔ t x ≤ j ∨ ∃ u, s(u, x) ∈ roundEdges T t (j + 1)
    constructor
    · intro le; by_cases old : t x ≤ j
      · exact Or.inl old
      · have nx : x ≠ T.root := fun e => old (by simp [e,ok.1])
        exact Or.inr ⟨T.parent x,mem_round.mpr ⟨x,nx,by omega,rfl⟩⟩
    · rintro (old | ⟨u,m⟩)
      · omega
      · obtain ⟨y,ny,ty,eq⟩ := mem_round.mp m; have := ok.2.1 y ny
        rcases Sym2.eq_iff.mp eq with ⟨_,e⟩ | ⟨e,_⟩ <;> subst x <;> omega

/-- **The computed schedule with its finishing time.** The first entry is the number
of rounds, and list entry $j$ (counting from zero) gives the actual original edges used
in round $j+1$. A single vertex needs no call.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6), for calling
in order; returning whole rounds of simultaneous edges is proved correct here. -/
def schedule {n : ℕ} (T : Rooting n) : ℕ × List (Finset (Sym2 (Fin n))) :=
  let d := T.durations[T.root]
  let t := T.receptions
  (d,(List.range d).map fun j => roundEdges T (fun x => t[x]) (j + 1))

/-- **Round witnesses of the output.** There are as many call sets as the stated time.
Each is a legal step between the sets informed by its start and end; the first informed
set is just the originator and by the stated finishing time every vertex has heard.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6), for the
longest-first single-neighbor calls. The complete round certificate is proved here. -/
theorem schedule_spec (fit : Fits T (Graph i)) :
    let z := schedule T
    let heard := fun j => {x | T.receptions[x] ≤ j}
    z.2.length = z.1 ∧ heard 0 = {T.root} ∧ heard z.1 = Set.univ ∧
      ∀ j (h : j < z.2.length), BroadcastStep i (heard j) (z.2[j] : Set _) (heard (j + 1)) := by
  dsimp only; refine ⟨by simp [schedule],?_,?_,?_⟩
  · ext x; change T.receptions[x] ≤ 0 ↔ x = T.root
    by_cases e : x = T.root
    · subst x; have h : T.receptions[T.root] = 0 := T.receptions_valid.1; simp [h]
    · have h : T.receptions[T.parent x] < T.receptions[x] := T.receptions_valid.2.1 x e; omega
  · apply Set.eq_univ_of_forall; intro x; change T.receptions[x] ≤ T.durations[T.root]
    have := T.receptions_add_le x; omega
  · intro j h; simpa [schedule] using roundEdges_step T fit T.receptions_valid j

-- The converse works from arbitrary set-valued steps, without a chosen ordering of calls.
private lemma fresh_caller {A B : Set (Fin i.1)} {E : Set (Sym2 (Fin i.1))}
    (st : BroadcastStep i A E B) {v} (new : v ∈ B) (fresh : v ∉ A) :
    ∃ u ∈ A, (Graph i).Adj u v ∧ s(u, v) ∈ E := by
  rw [st.2.2.2] at new; obtain ⟨w,hw⟩ := new.resolve_left fresh
  obtain ⟨u,x,eq,hu,_⟩ := st.2.1 _ hw
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,hu,st.1 hw,hw⟩
  · exact (fresh hu).elim

private lemma forced {A B : Set (Fin i.1)} {E : Set (Sym2 (Fin i.1))}
    (fit : Fits T (Graph i)) (closed : ∀ x ∈ A, x ≠ T.root → T.parent x ∈ A)
    (st : BroadcastStep i A E B) {v} (new : v ∈ B) (fresh : v ∉ A) :
    T.parent v ∈ A ∧ s(T.parent v, v) ∈ E := by
  obtain ⟨u,hu,adj,m⟩ := fresh_caller st new fresh
  rcases (fit u v).mp adj with ⟨nu,pu⟩ | ⟨_,pv⟩
  · exact (fresh (pu ▸ closed u hu nu)).elim
  · simpa [pv] using And.intro hu m

/-- **First reception times of any completed broadcast.** In every undirected schedule
from a singleton originator that finishes by $K$, each nonroot is first reached by its
parent. Siblings have distinct first reception times, and all first times are at most $K$.

Source: Aminian et al., [§1, p. 1](https://arxiv.org/pdf/2501.12316v2#page=1), for legal
rounds. The parent and sibling constraints for arbitrary tree schedules are proved here. -/
theorem exists_validTimes_of_steps (fit : Fits T (Graph i)) {V : ℕ → Set (Fin i.1)}
    {E : ℕ → Set (Sym2 (Fin i.1))} {K : ℕ} (initial : V 0 = {T.root}) (doneBy : V K = Set.univ)
    (steps : ∀ j < K, BroadcastStep i (V j) (E (j + 1)) (V (j + 1))) :
    ∃ t, T.ValidTimes t ∧ ∀ x, t x ≤ K := by
  classical
  have closed (j) (hj : j ≤ K) : ∀ x ∈ V j, x ≠ T.root → T.parent x ∈ V j := by
    induction j with
    | zero => simp [initial]
    | succ j ih =>
      intro x hx nx; have st := steps j (by omega); have keep : V j ⊆ V (j + 1) := by
        rw [st.2.2.2]; exact Set.subset_union_left
      apply keep; by_cases old : x ∈ V j
      · exact ih (by omega) x old nx
      · exact (forced T fit (ih (by omega)) st hx old).1
  have seen (x : Fin i.1) : ∃ j, x ∈ V j := ⟨K,by simp [doneBy]⟩
  let t (x : Fin i.1) := Nat.find (seen x)
  have hit (x) : x ∈ V (t x) := Nat.find_spec (seen x)
  have first (x) (j) (h : x ∈ V j) : t x ≤ j := Nat.find_min' (seen x) h
  have bound (x) : t x ≤ K := first x K (by simp [doneBy])
  have start : t T.root = 0 := Nat.eq_zero_of_le_zero (first _ 0 (by simp [initial]))
  have incoming (x) (ne : x ≠ T.root) : t (T.parent x) < t x ∧
      s(T.parent x, x) ∈ E (t x) := by
    have pos : 0 < t x := by
      by_contra! z; have eq := Nat.eq_zero_of_le_zero z
      have m := hit x; rw [eq,initial] at m; exact ne m
    let j := t x - 1
    have succ : j + 1 = t x := by dsimp [j]; omega
    have pre : j < t x := by omega
    have fresh : x ∉ V j := fun h => (first x j h).not_gt pre
    have st := steps j (pre.trans_le (bound x)); rw [succ] at st
    have f := forced T fit (closed j (pre.le.trans (bound x))) st (hit x) fresh
    exact ⟨(first _ j f.1).trans_lt pre,f.2⟩
  refine ⟨t,⟨start,fun x hx => (incoming x hx).1,?_⟩,bound⟩
  intro v x hx y hy eq
  obtain ⟨nx,px⟩ : x ≠ T.root ∧ T.parent x = v := by simpa [Rooting.children] using hx
  obtain ⟨ny,py⟩ : y ≠ T.root ∧ T.parent y = v := by simpa [Rooting.children] using hy
  obtain ⟨lt,m⟩ := incoming x nx; obtain ⟨_,m'⟩ := incoming y ny
  rw [px] at lt m; rw [py,← eq] at m'
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show t x ≠ 0 by omega)
  change t x = j + 1 at hj
  have st := steps j (by have := bound x; omega); rw [← hj] at st
  have same : s(v, x) = s(v, y) := by
    by_contra ne; exact st.2.2.1 _ m _ m' ne v (by simp) (by simp)
  rcases Sym2.eq_iff.mp same with ⟨_,h⟩ | ⟨h,k⟩
  · exact h
  · exact k.trans h

/-- **Decision by the optimal tree broadcast time.** For an instance whose graph is the
parent tree and whose initial set is the root alone, a schedule exists within its given
round budget exactly when that budget is at least the computed finishing time.

Source: Aminian et al., [§3.2, p. 6](https://arxiv.org/pdf/2501.12316v2#page=6), for the
single-source recurrence. Exactness for the undirected decision predicate is proved here. -/
theorem feasible_iff (fit : Fits T (Graph i)) (base : baseSet i = {T.root}) :
    MinimumBroadcastTimeFeasible i ↔ (schedule T).1 ≤ i.2.2.2 := by
  constructor
  · rintro ⟨V,E,initial,doneBy,steps⟩
    obtain ⟨t,ok,bound⟩ := exists_validTimes_of_steps T fit (initial.trans base) doneBy
      (fun j lt => by simpa using steps (j + 1) (by omega) (by omega))
    have h := T.validTimes_lower ok bound T.root; change T.durations[T.root] ≤ _; omega
  · intro le
    let t := fun (x : Fin i.1) => T.receptions[x]
    refine ⟨fun j => {x | t x ≤ j},fun j => (roundEdges T t j : Set _),?_,?_,?_⟩
    · exact (schedule_spec T fit).2.1.trans base.symm
    · apply Set.eq_univ_of_forall; intro x; have := T.receptions_add_le x
      change T.durations[T.root] ≤ _ at le; change T.receptions[x] ≤ _; omega
    · intro j pos _; obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      simpa [t] using roundEdges_step T fit T.receptions_valid k

end Cslib.Algorithms.Lean.TreeTelephoneBroadcast
