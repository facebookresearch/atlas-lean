/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Optimal lengths in the domination game

The state records the *undominated* vertices. A move may select any vertex, even one already
dominated, but must cover a new one. A Boolean turn flag is true for Staller (maximizing)
and false for Dominator (minimizing).

Source: Boštjan Brešar, Paul Dorbec, Sandi Klavžar and Gašper Košmrlj, [*Domination game: effect of edge- and vertex-removal*](https://arxiv.org/abs/1307.5378v1), arXiv v1, July 20, 2013, Theorems 1.1, 1.2 and 2.1; *Discrete Mathematics* 330 (2014), 1–10.
-/

@[expose] public section

namespace MathlibExt.GameTheory.DominationEdgeStability

open Finset SimpleGraph
open scoped Sym2

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Undominated vertices left by selecting a vertex.**
For a finite undominated set $U$ in a simple undirected graph $G$ and any vertex $x$, discard
$x$ and every neighbor of $x$ from $U$. The selected vertex need not itself belong to $U$.

Source: Brešar et al., [*Domination game: effect of edge- and vertex-removal*](https://arxiv.org/abs/1307.5378v1), July 20, 2013, §1 (move and partial domination conventions). -/
def remaining (U : Finset V) (x : V) : Finset V := U.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)

private lemma shrinks (U : Finset V) (x : V) (h : remaining G U x ≠ U) : remaining G U x ⊂ U :=
  Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset .., h⟩

private lemma rem_mono {A B : Finset V} (h : A ⊆ B) (x : V) : remaining G A x ⊆ remaining G B x :=
  filter_subset_filter _ h

variable [Fintype V]

/-- **Exactly the vertices whose closed neighborhoods newly dominate something.**
In a finite simple undirected graph, from an arbitrary finite set $U$ of undominated vertices,
either player may select any vertex for which removing its closed neighborhood changes $U$.

Source: Brešar et al., [*Domination game: effect of edge- and vertex-removal*](https://arxiv.org/abs/1307.5378v1), July 20, 2013, §1 (legal moves). -/
def legal (U : Finset V) : Finset V := univ.filter fun x => remaining G U x ≠ U

private lemma mem_legal {U : Finset V} {x : V} : x ∈ legal G U ↔ remaining G U x ≠ U := by
  simp [legal]

private lemma legal_self {U : Finset V} {x : V} (h : x ∈ U) : x ∈ legal G U :=
  (mem_legal G).mpr (fun eq => (mem_filter.mp (eq.symm ▸ h : x ∈ remaining G U x)).2.1 rfl)

private lemma legal_mono {U W : Finset V} (h : U ⊆ W) : legal G U ⊆ legal G W := by
  intro x hx
  obtain ⟨a, ha, hn⟩ := exists_of_ssubset (shrinks G _ _ ((mem_legal G).mp hx))
  apply (mem_legal G).mpr; intro eq
  have hm : a ∈ remaining G W x := eq.symm ▸ h ha
  exact hn (mem_filter.mpr ⟨ha, (mem_filter.mp hm).2⟩)

/-- **Evaluate a finite set of continuation lengths for the next move.**
Given a finite set of natural continuation lengths, add one turn to its maximum for Staller
(true) or its minimum for Dominator (false). With no options, return zero for either player.

Source: Brešar et al., [*Domination game: effect of edge- and vertex-removal*](https://arxiv.org/abs/1307.5378v1), July 20, 2013, §1 (opposed length objectives); the finite optimization is defined here. -/
def select (staller : Bool) (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then (if staller then S.max' h else S.min' h) + 1 else 0

/-- **Optimal play truncated after a given number of turns.**
For a finite simple graph, undominated set $U$, natural horizon $k$, and either next player,
count at most $k$ moves. Dominator takes the minimum over legal next moves and Staller takes
the maximum, switching turns after each selection.

Source: Brešar et al., [*Domination game: effect of edge- and vertex-removal*](https://arxiv.org/abs/1307.5378v1), July 20, 2013, §1 (optimal play); the truncated evaluator is defined here. -/
def evaluate : ℕ → Bool → Finset V → ℕ
  | 0, _, _ => 0
  | k + 1, t, U => select t ((legal G U).image (fun x => evaluate k (!t) (remaining G U x)))

/-- **Optimal remaining length of the finite domination game.**
In a finite simple graph with specified undominated vertices $U$, count moves to completion.
Staller maximizes if the turn flag is true, Dominator minimizes if false. Both subsequently
play optimally; at most $|U|$ legal moves can occur.

Source: Brešar et al., [*Domination game: effect of edge- and vertex-removal*](https://arxiv.org/abs/1307.5378v1), July 20, 2013, §1 (game domination numbers, including partially dominated boards). -/
def length (staller : Bool) (U : Finset V) : ℕ := evaluate G U.card staller U

private lemma stable (k : ℕ) (t : Bool) (U : Finset V) (h : U.card ≤ k) :
    evaluate G (k + 1) t U = evaluate G k t U := by
  induction k generalizing t U with
  | zero =>
    obtain rfl := card_eq_zero.mp (show U.card = 0 by omega)
    simp [evaluate, legal, remaining, select]
  | succ k ih =>
    change select _ _ = select _ _; congr 1
    exact image_congr fun x hx => ih _ _ (by
      have := card_lt_card (shrinks G U x ((mem_legal G).mp hx)); omega)

private abbrev scores (t : Bool) (U : Finset V) :=
  (legal G U).image (fun x => length G (!t) (remaining G U x))

private lemma bellman (t : Bool) (U : Finset V) : length G t U = select t (scores G t U) := by
  rw [length, ← stable G U.card t U le_rfl, evaluate]; congr 1
  apply image_congr; intro x hx
  have h := (card_lt_card (shrinks G U x ((mem_legal G).mp hx))).le
  let A := remaining G U x
  have eq (k) (hk : A.card ≤ k) : evaluate G k (!t) A = length G (!t) A := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (stable G k _ _ hk).trans ih
  exact eq U.card h

private lemma terminal (t : Bool) : length G t ∅ = 0 := rfl

private lemma scores_live (t : Bool) {U : Finset V} (h : U.Nonempty) : (scores G t U).Nonempty := by
  obtain ⟨x, hx⟩ := h; exact image_nonempty.mpr ⟨x, legal_self G hx⟩

/-- **Optimal play attains its move count at a legal choice.**
On any finite simple graph with nonempty undominated set $U$, for either next player there
is a legal vertex whose choice leaves the opposite starter exactly one turn less to play.

Source: Brešar et al., [*Domination game: effect of edge- and vertex-removal*](https://arxiv.org/abs/1307.5378v1), July 20, 2013, §1 (optimal choices); attainment in the finite recursion is proved here. -/
theorem optimal_move (t : Bool) {U : Finset V} (h : U.Nonempty) : ∃ x ∈ legal G U,
    length G t U = length G (!t) (remaining G U x) + 1 := by
  rw [bellman G t U]; unfold select
  have hn := scores_live G t h
  rw [dite_eq_left hn]
  have hm : (if t then (scores G t U).max' hn else (scores G t U).min' hn) ∈ scores G t U := by
    split <;> first | exact max'_mem .. | exact min'_mem ..
  obtain ⟨x, hx, e⟩ := mem_image.mp hm
  exact ⟨x, hx, congrArg (· + 1) e.symm⟩

private lemma min_le {U : Finset V} {x : V} (hx : x ∈ legal G U) :
    length G false U ≤ length G true (remaining G U x) + 1 := by
  have h : length G true (remaining G U x) ∈ scores G false U := mem_image_of_mem _ hx
  rw [bellman, select, dite_eq_left ⟨_, h⟩]; exact Nat.add_le_add_right (min'_le _ _ h) 1

private lemma le_max {U : Finset V} {x : V} (hx : x ∈ legal G U) :
    length G false (remaining G U x) + 1 ≤ length G true U := by
  have h : length G false (remaining G U x) ∈ scores G true U := mem_image_of_mem _ hx
  rw [bellman G true U, select, dite_eq_left ⟨_, h⟩]; exact Nat.add_le_add_right (le_max' _ _ h) 1

private lemma mono_remaining {B : Finset V} (A : Finset V) (h : A ⊆ B) (t : Bool) :
    length G t A ≤ length G t B := by
  induction B using Finset.strongInductionOn generalizing A t with
  | _ B ih =>
    by_cases ha : A.Nonempty
    · have hb := ha.mono h
      cases t with
      | false =>
        obtain ⟨x, hx, opt⟩ := optimal_move G false hb
        have hlt := shrinks G B x ((mem_legal G).mp hx)
        by_cases legalA : x ∈ legal G A
        · exact (min_le G legalA).trans
            (opt ▸ Nat.add_le_add_right (ih _ hlt _ (rem_mono G h x) true) 1)
        -- An optimal choice on B may cover nothing on A. Then every vertex of A has
        -- survived that imagined move, so *any* legal reply on A preserves the inclusion.
        · have eq : remaining G A x = A := not_not.mp (fun he => legalA ((mem_legal G).mpr he))
          obtain ⟨y, hy⟩ := ha
          have sub : remaining G A y ⊆ remaining G B x :=
            (filter_subset ..).trans (eq ▸ rem_mono G h x)
          exact (min_le G (legal_self G hy)).trans
            (opt ▸ Nat.add_le_add_right (ih _ hlt _ sub true) 1)
      | true =>
        obtain ⟨x, hx, opt⟩ := optimal_move G true ha
        have hx' := legal_mono G h hx
        have sub := ih _ (shrinks G _ _ ((mem_legal G).mp hx')) _ (rem_mono G h x) false
        exact opt ▸ (Nat.add_le_add_right sub 1).trans (le_max G hx')
    · obtain rfl := not_nonempty_iff_eq_empty.mp ha; exact Nat.zero_le _

/-- **Continuation principle for either next player.**
In any finite simple undirected graph, let $B\subseteq A$ be sets of initially dominated
vertices. With the same starter, whether minimizing Dominator or maximizing Staller, the
optimal remaining length from $A$ is at most that from $B$.

Source: Boštjan Brešar, Paul Dorbec, Sandi Klavžar and Gašper Košmrlj, [*Domination game: effect of edge- and vertex-removal*](https://arxiv.org/abs/1307.5378v1), v1, July 20, 2013, §1, Theorem 1.1 (credited there to Kinnersley, West and Zamani). -/
theorem continuation (A B : Finset V) (h : B ⊆ A) (t : Bool) : length G t Aᶜ ≤ length G t Bᶜ :=
  mono_remaining G _ (compl_subset_compl.mpr h) _

private lemma gap (t : Bool) (U : Finset V) : length G t U ≤ length G (!t) U + 1 := by
  by_cases hu : U.Nonempty
  · obtain ⟨x, _, h⟩ := optimal_move G t hu
    exact h ▸ Nat.add_le_add_right (mono_remaining G _ (filter_subset ..) (!t)) 1
  · obtain rfl := not_nonempty_iff_eq_empty.mp hu; simp [terminal]

/-- **Changing the starter changes optimal length by at most one.**
For any finite simple undirected graph and any set $A$ of initially dominated vertices, the
optimal remaining lengths with Dominator and Staller starting differ by at most one, including
when $A$ is empty or all vertices have already been dominated.

Source: Brešar et al., [*Domination game: effect of edge- and vertex-removal*](https://arxiv.org/abs/1307.5378v1), July 20, 2013, §1, Theorem 1.2 (empty initial set); the partial-board version is proved here. -/
theorem starter_gap (A : Finset V) : |(length G false Aᶜ : ℤ) - length G true Aᶜ| ≤ 1 := by
  have h := gap G false Aᶜ; have h' := gap G true Aᶜ
  simp only [Bool.not_false, Bool.not_true] at h h'
  rw [abs_le]; omega

private lemma erase_bound (U : Finset V) (a : V) (t : Bool) :
    length G t U ≤ length G t (U.erase a) + 2 := by
  have one (B : Finset V) : length G false B ≤ length G false (B.erase a) + 2 := by
    by_cases ha : a ∈ B
    · have sub : remaining G B a ⊆ B.erase a := fun y hy =>
        mem_erase.mpr ⟨(mem_filter.mp hy).2.1, (mem_filter.mp hy).1⟩
      have h := min_le G (legal_self G ha)
      have hm := mono_remaining G _ sub true
      have hg := gap G true (B.erase a)
      simp only [Bool.not_true] at hg; omega
    · rw [erase_eq_of_notMem ha]; omega
  cases t with
  | false => exact one U
  | true =>
    by_cases hU : U.Nonempty
    · obtain ⟨x, hx, opt⟩ := optimal_move G true hU
      simp only [Bool.not_true] at opt
      let P := remaining G U x
      by_cases ha : a ∈ P
      · have eq : remaining G (U.erase a) x = P.erase a := filter_erase ..
        have hx' : x ∈ legal G (U.erase a) := by
          apply (mem_legal G).mpr
          intro e
          have hP : P.erase a = U.erase a := eq.symm.trans e
          have hA := (filter_subset .. : P ⊆ U) ha
          exact (mem_legal G).mp hx ((insert_erase ha).symm.trans
            ((congrArg (insert a) hP).trans (insert_erase hA)))
        have h := le_max G hx'; rw [eq] at h
        have hh := one P
        change length G true U = length G false P + 1 at opt
        omega
      · have sub : P ⊆ U.erase a := subset_erase.mpr ⟨filter_subset .., ha⟩
        have hm := mono_remaining G P sub false
        have hg := gap G false (U.erase a)
        change length G true U = length G false P + 1 at opt
        simp only [Bool.not_false] at hg; omega
    · obtain rfl := not_nonempty_iff_eq_empty.mp hU; simp [terminal]

private abbrev cut (a b : V) := G.deleteEdges {s(a, b)}

-- The deleted edge is irrelevant if x is not an endpoint or both ends are already covered.
omit [Fintype V] in
private lemma rem_same (a b : V) (U : Finset V) (x : V)
    (h : (x ≠ a ∧ x ≠ b) ∨ (a ∉ U ∧ b ∉ U)) : remaining G U x = remaining (cut G a b) U x := by
  ext y
  simp only [remaining, mem_filter, cut, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  grind

/-- **An edge between already dominated endpoints cannot affect the remaining game.**
In any finite simple graph with undominated set $U$, take any two vertices $a, b$ outside $U$.
Removing their edge (if present) leaves the optimal remaining length unchanged, for either
starter. The endpoints are still available for selection if they dominate something new.

Source: Brešar et al., [*Domination game: effect of edge- and vertex-removal*](https://arxiv.org/abs/1307.5378v1), July 20, 2013, §2, proof of Theorem 2.1 (irrelevance once both endpoints are dominated). -/
theorem edge_irrelevant (a b : V) (U : Finset V) (ha : a ∉ U) (hb : b ∉ U) (t : Bool) :
    length G t U = length (G.deleteEdges {s(a, b)}) t U := by
  let H := cut G a b
  have agree (k : ℕ) (W : Finset V) (h : W ⊆ U) (p : Bool) :
      evaluate G k p W = evaluate H k p W := by
    induction k generalizing W p with
    | zero => rfl
    | succ k ih =>
      have eq (x) := rem_same G a b W x (Or.inr ⟨fun e => ha (h e), fun e => hb (h e)⟩)
      have hl : legal G W = legal H W := filter_congr fun x _ => by rw [eq]
      simp only [evaluate, hl]; congr 1
      apply image_congr; intro x _
      exact (ih _ ((filter_subset ..).trans h) _).trans (congrArg (evaluate H k (!p)) (eq x))
  exact agree _ _ Subset.rfl _

private lemma edge_effect {a b : V} (adj : G.Adj a b) (U : Finset V) (x : V) :
    remaining G U x = remaining (cut G a b) U x ∨ ∃ y,
      remaining G U x = (remaining (cut G a b) U x).erase y ∧
        ∀ t, length G t (remaining G U x) = length (cut G a b) t (remaining G U x) := by
  have endpoint (x y : V) (xy : G.Adj x y) (edge : s(x, y) = s(a, b)) :
      remaining G U x = (remaining (cut G a b) U x).erase y ∧
        ∀ t, length G t (remaining G U x) = length (cut G a b) t (remaining G U x) := by
    constructor
    · ext w
      simp only [remaining, mem_erase, mem_filter, cut, deleteEdges_adj, Set.mem_singleton_iff,
        ← edge, Sym2.congr_right]
      grind
    · have hx : x ∉ remaining G U x := fun e => (mem_filter.mp e).2.1 rfl
      have hy : y ∉ remaining G U x := fun e => (mem_filter.mp e).2.2 xy
      rcases Sym2.eq_iff.mp edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact edge_irrelevant G _ _ _ hx hy
      · exact edge_irrelevant G _ _ _ hy hx
  by_cases h : x = a
  · subst x; exact Or.inr ⟨b, endpoint _ _ adj rfl⟩
  by_cases h' : x = b
  · subst x; exact Or.inr ⟨a, endpoint _ _ adj.symm Sym2.eq_swap⟩
  exact Or.inl (rem_same G _ _ _ _ (Or.inl ⟨h, h'⟩))

-- Compare optimal moves on the two boards until a played endpoint makes a difference.
-- Then all discrepancies fit in one vertex and the edge is invisible on the smaller board.
private lemma compare_edge {a b : V} (adj : G.Adj a b) (U : Finset V) (t : Bool) :
    length G t U ≤ length (cut G a b) t U + 2 ∧ length (cut G a b) t U ≤ length G t U + 2 := by
  let H := cut G a b
  induction U using Finset.strongInductionOn generalizing t with
  | _ U ih =>
    by_cases hU : U.Nonempty
    · have sub (x) : remaining G U x ⊆ remaining H U x := by
        intro y hy
        obtain ⟨hy, hn, h⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hy, hn, fun e => h (deleteEdges_adj.mp e).1⟩
      have incl : legal H U ⊆ legal G U := by
        intro x hx
        apply (mem_legal G).mpr; intro e
        have back := sub x
        rw [e] at back
        exact (mem_legal H).mp hx (Subset.antisymm (filter_subset ..) back)
      have cmp (x) (hx : x ∈ legal G U) (p : Bool) :
          length G p (remaining G U x) ≤ length H p (remaining H U x) + 2 ∧
          length H p (remaining H U x) ≤ length G p (remaining G U x) + 2 := by
        rcases edge_effect G adj U x with eq | ⟨y, eq, invisible'⟩
        · have h := ih _ (shrinks G U x ((mem_legal G).mp hx)) p
          change remaining G U x = remaining H U x at eq
          simpa only [eq] using h
        · rw [invisible' p]
          change remaining G U x = (remaining H U x).erase y at eq
          rw [eq]
          have lo := mono_remaining H _ (erase_subset y (remaining H U x)) p
          exact ⟨lo.trans (Nat.le_add_right _ 2), erase_bound H _ _ _⟩
      have missing (x) (hx : x ∈ legal G U) (hn : x ∉ legal H U) : ∃ y ∈ U,
          remaining G U x = U.erase y ∧ ∀ p, length G p (remaining G U x) =
            length H p (remaining G U x) := by
        have no : remaining H U x = U := not_not.mp fun e => hn ((mem_legal H).mpr e)
        rcases edge_effect G adj U x with eq | ⟨y, eq, same⟩
        · exact ((mem_legal G).mp hx (eq.trans no)).elim
        · change remaining G U x = (remaining H U x).erase y at eq
          rw [no] at eq
          refine ⟨y, ?_, eq, same⟩
          by_contra h; exact (mem_legal G).mp hx (eq.trans (erase_eq_of_notMem h))
      obtain ⟨g, hg, og⟩ := optimal_move G t hU
      obtain ⟨h, hh, oh⟩ := optimal_move H t hU
      change length G t U ≤ length H t U + 2 ∧ length H t U ≤ length G t U + 2
      cases t with
      | false =>
        simp only [Bool.not_false] at og oh
        constructor
        · have h1 := min_le G (incl hh); have h2 := (cmp h (incl hh) true).1; omega
        · by_cases ok : g ∈ legal H U
          · have h1 := min_le H ok; have h2 := (cmp g hg true).2; omega
          -- If the optimal G move is lost, select the one vertex it would newly dominate.
          · obtain ⟨y, hy, eq, si⟩ := missing g hg ok
            have h1 := min_le H (legal_self H hy)
            have sub' : remaining H U y ⊆ U.erase y := fun z hz =>
              mem_erase.mpr ⟨(mem_filter.mp hz).2.1, (mem_filter.mp hz).1⟩
            rw [si true, eq] at og
            have h2 := mono_remaining H _ sub' true; omega
      | true =>
        simp only [Bool.not_true] at og oh
        constructor
        · by_cases ok : g ∈ legal H U
          · have h1 := le_max H ok; have h2 := (cmp g hg false).1; omega
          -- A missing Staller move has effectively spent one turn; the starter gap costs
          -- at most one more. The edge is now irrelevant on the smaller board.
          · obtain ⟨y, _, eq, si⟩ := missing g hg ok
            rw [si false, eq] at og
            have h1 := mono_remaining H _ (erase_subset y U) false
            have h2 := gap H false U; simp only [Bool.not_false] at h2; omega
        · have h1 := le_max G (incl hh); have h2 := (cmp h (incl hh) false).2; omega
    · obtain rfl := not_nonempty_iff_eq_empty.mp hU; simp [terminal]

/-- **Deleting one edge changes either game domination number by at most two.**
Let $a, b$ be adjacent vertices of any finite simple undirected graph $G$. Remove just their
edge, retaining all vertices, and use the same initially dominated set $A$ on both graphs.
For either starter under optimal play the two remaining lengths differ by at most two. Taking
$A$ empty gives the bound for ordinary Dominator-start and Staller-start games.

Source: Boštjan Brešar, Paul Dorbec, Sandi Klavžar and Gašper Košmrlj, [*Domination game: effect of edge- and vertex-removal*](https://arxiv.org/abs/1307.5378v1), arXiv v1, July 20, 2013, §2, Theorem 2.1 (no initial domination); extension to common partially dominated boards proved here. -/
theorem edge_stability {a b : V} (adj : G.Adj a b) (A : Finset V) (t : Bool) :
    |(length G t Aᶜ : ℤ) - length (G.deleteEdges {s(a, b)}) t Aᶜ| ≤ 2 := by
  have h := compare_edge G adj Aᶜ t
  rw [abs_le]
  unfold cut at h; omega

end MathlibExt.GameTheory.DominationEdgeStability
