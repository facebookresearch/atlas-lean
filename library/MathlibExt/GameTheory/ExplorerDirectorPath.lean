/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-!
# A nonadaptive sweep of a path

**A sweep from any starting vertex.**
On the path with $m+1$ vertices, for every natural $m$ and every specified start, a list of
$m$ positive distances fixed in advance forces a visit to each vertex precisely once. Each
request has a legal answer after every possible history, including either initial direction
when the token starts at the center of a nontrivial odd-order path.

Source: P. Devlin, E. Meger, A. Raz and Polymath REU Participants,
[*The Explorer-Director Game on Graphs*](https://arxiv.org/pdf/2104.09451v1), arXiv:2104.09451v1
(19 April 2021), §4, Theorem 4.4, pp. 9–10.
-/

public section

namespace MathlibExt.GameTheory.ExplorerDirectorPath

open SimpleGraph

/-- **Distance in a labeled path.**
For every natural number $n$ and any vertices $a,b$ of the undirected path on
$0,\ldots,\max(n-1,0)$ (with no vertices when $n=0$), the graph distance between $a$ and $b$
is the absolute difference of their labels.

Source: P. Devlin, E. Meger, A. Raz and Polymath REU Participants,
[*The Explorer-Director Game on Graphs*](https://arxiv.org/pdf/2104.09451v1), arXiv:2104.09451v1
(19 April 2021), §4, Theorem 4.4; the graph-metric identification is proved here. -/
theorem path_distance {n : ℕ} (a b : Fin n) : (pathGraph n).dist a b = Nat.dist a.val b.val := by
  have reach := preconnected_pathGraph n
  have lower {u v : Fin n} (w : (pathGraph n).Walk u v) : Nat.dist u.val v.val ≤ w.length := by
    induction w with
    | nil => simp
    | @cons u v z h w ih =>
      have := pathGraph_adj.mp h
      simp only [Walk.length_cons]
      unfold Nat.dist at *; omega
  have upper (u : Fin n) (d : ℕ) (hd : u.val + d < n) :
      (pathGraph n).dist u ⟨u.val + d, hd⟩ ≤ d := by
    induction d with
    | zero => simp
    | succ d ih =>
      let v : Fin n := ⟨u.val + d, by omega⟩
      have one : (pathGraph n).dist v ⟨u.val + (d + 1), hd⟩ = 1 :=
        dist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (.inl rfl))
      have tri := (reach u v).dist_triangle_left (⟨u.val + (d + 1), hd⟩ : Fin n)
      have prev : (pathGraph n).dist u v ≤ d := ih (by omega)
      omega
  obtain ⟨w, hw⟩ := (reach a b).exists_walk_length_eq_dist
  apply le_antisymm _ (hw ▸ lower w)
  clear hw w
  wlog h : a.val ≤ b.val generalizing a b
  · rw [SimpleGraph.dist_comm, Nat.dist_comm]; exact this b a (by omega)
  have eqv : a.val + (b.val - a.val) = b.val := by omega
  simpa only [eqv, Nat.dist_eq_sub_of_le h] using upper a (b.val - a.val) (by omega)

/-- **Legal responses to a distance list.**
For a natural $m$, vertices are $0,\ldots,m$ in the ordinary undirected path. Given a fixed
list $D$ of natural distances and a vertex sequence $p$ indexed by natural times, a prefix of
$t$ moves is legal if for each $i<t$ the list contains a positive request at index $i$ equal
to the shortest-path distance from $p(i)$ to $p(i+1)$. Either direction at that distance is
permitted; entries of $p$ after time $t$ have no bearing on legality.

Source: P. Devlin, E. Meger, A. Raz and Polymath REU Participants,
[*The Explorer-Director Game on Graphs*](https://arxiv.org/pdf/2104.09451v1), arXiv:2104.09451v1
(19 April 2021), §§1 and 4; the finite-prefix formulation is defined here. -/
@[expose] def LegalPrefix {m : ℕ} (D : List ℕ) (p : ℕ → Fin (m + 1)) (t : ℕ) : Prop :=
  ∀ i < t, ∃ d > 0, D[i]? = some d ∧ (pathGraph (m + 1)).dist (p i) (p (i + 1)) = d

-- A single oriented route. Only the first Director response may require reflecting the route;
-- in that case the start is its own reflection. Values after time m are irrelevant.
private structure Route (m : ℕ) where
  v : ℕ → ℕ
  bound : ∀ i ≤ m, v i ≤ m
  inj : ∀ i ≤ m, ∀ j ≤ m, v i = v j → i = j
  force : ∀ i < m, ∀ y ≤ m, Nat.dist (v i) y = Nat.dist (v i) (v (i + 1)) →
    y = v (i + 1) ∨ (i = 0 ∧ 2 * v 0 = m ∧ y = m - v (i + 1))

private theorem reflect_dist {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    Nat.dist (m - a) (m - b) = Nat.dist a b := by unfold Nat.dist; omega

private def Route.flip {m : ℕ} (r : Route m) : Route m where
  v i := m - r.v i
  bound := by intros; omega
  inj := by
    intro i hi j hj h
    exact r.inj i hi j hj (by have := r.bound i hi; have := r.bound j hj; omega)
  force := by
    intro i hi y hy h
    have h₀ := r.bound i hi.le
    have h₁ := r.bound (i + 1) hi
    have h₂ := r.bound 0 (Nat.zero_le m)
    have e : Nat.dist (r.v i) (m - y) = Nat.dist (r.v i) (r.v (i + 1)) := by
      rw [← reflect_dist h₀ (by omega : m - y ≤ m), ← reflect_dist h₀ h₁,
        show m - (m - y) = y by omega]; exact h
    rcases r.force i hi (m - y) (by omega) e with H | ⟨rfl, H, F⟩ <;> omega

private def evenV (k i : ℕ) := if i = 0 then 0 else if i % 2 = 1 then (i + 1) / 2 else k + i / 2

private theorem even_bound {k i : ℕ} (hi : i < 2 * k) : evenV k i < 2 * k := by
  unfold evenV; split_ifs <;> omega

private theorem even_inj {k i j : ℕ} (hi : i < 2 * k) (hj : j < 2 * k)
    (he : evenV k i = evenV k j) : i = j := by unfold evenV at he; split_ifs at he <;> omega

private def wrap (n j : ℕ) := if j < n then j else j - n

private theorem even_step {k j y : ℕ} (hj : j < 2 * k) (hy : y < 2 * k)
    (he : Nat.dist (evenV k j) y = Nat.dist (evenV k j) (evenV k (wrap (2 * k) (j + 1)))) :
    y = evenV k (wrap (2 * k) (j + 1)) := by
  unfold wrap evenV Nat.dist at *; split_ifs at * <;> omega

private def evenRoute (k s : ℕ) (hs : s < 2 * k) : Route (2 * k - 1) where
  v i := evenV k (wrap (2 * k) (s + i))
  bound := by
    intro i hi; apply Nat.le_sub_one_of_lt; apply even_bound; unfold wrap; split <;> omega
  inj := by
    intro i hi j hj he
    have aux (a : ℕ) (ha : a ≤ 2 * k - 1) : wrap (2 * k) (s + a) < 2 * k := by
      unfold wrap; split <;> omega
    have H := even_inj (aux _ hi) (aux _ hj) he
    unfold wrap at H; split_ifs at H <;> omega
  force := by
    intro i hi y hy he
    have b : wrap (2 * k) (s + i) < 2 * k := by unfold wrap; split <;> omega
    have eq : wrap (2 * k) (s + (i + 1)) = wrap (2 * k) (wrap (2 * k) (s + i) + 1) := by
      unfold wrap; split_ifs <;> omega
    left; rw [eq] at he ⊢; exact even_step b (by omega) he

-- x is in the left half, strictly short of the middle. The first block goes to the right
-- endpoint; the second block runs back to zero. Time 2k is reserved for the center.
private def oddV (k x i : ℕ) :=
  if i = 2 * k then k else if i < 2 * (k - x) then
    if i % 2 = 0 then x + i / 2 else x + k + 1 + i / 2
  else if i % 2 = 0 then 2 * k - i / 2 else k - 1 - i / 2

private theorem odd_bound {k x i : ℕ} (hx : x < k) (hi : i ≤ 2 * k) : oddV k x i ≤ 2 * k := by
  unfold oddV; split_ifs <;> omega

private theorem odd_inj {k x i j : ℕ} (hx : x < k) (hi : i ≤ 2 * k) (hj : j ≤ 2 * k)
    (he : oddV k x i = oddV k x j) : i = j := by
  unfold oddV at he; split_ifs at he <;> omega

private theorem odd_step {k x i y : ℕ} (hx : x < k) (hi : i < 2 * k) (hy : y ≤ 2 * k)
    (he : Nat.dist (oddV k x i) y = Nat.dist (oddV k x i) (oddV k x (i + 1))) :
    y = oddV k x (i + 1) := by
  unfold oddV Nat.dist at *; split_ifs at * <;> omega

private def oddRoute (k x : ℕ) (hx : x < k) : Route (2 * k) where
  v := oddV k x
  bound _ hi := odd_bound hx hi
  inj _ hi _ hj := odd_inj hx hi hj
  force _ hi _ hy he := Or.inl (odd_step hx hi hy he)

private def midRoute (k : ℕ) : Route (2 * k) where
  v i := if i = 0 then k else oddV k 0 (i - 1)
  bound := by
    intro i hi; split <;> rename_i H
    · omega
    · exact odd_bound (by omega) (by omega)
  inj := by
    intro i hi j hj he
    split_ifs at he with h₁ h₂ h₃
    · omega
    · unfold oddV at he; split_ifs at he <;> omega
    · unfold oddV at he; split_ifs at he <;> omega
    · have := odd_inj (by omega : 0 < k) (by omega : i - 1 ≤ 2 * k) (by omega : j - 1 ≤ 2 * k) he
      omega
  force := by
    intro i hi y hy he
    by_cases hz : i = 0
    · subst i; simp only [ite_true, ite_false, Nat.reduceEqDiff, Nat.reduceSub] at *
      simp [oddV, show 0 < 2 * k by omega, Nat.dist] at *
      omega
    · have H := odd_step (by omega : 0 < k) (by omega : i - 1 < 2 * k) hy
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at H
      simp only [hz, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        add_tsub_cancel_right, true_and] at he ⊢
      exact Or.inl (H he)

private def routeFor (m : ℕ) (x : Fin (m + 1)) : {r : Route m // r.v 0 = x.val} := by
  by_cases odd : m % 2 = 1
  · let k := m / 2 + 1
    have eq : m = 2 * k - 1 := by dsimp [k]; omega
    generalize he : x.val = a
    have ha : a < 2 * k := by omega
    let s := if a = 0 then 0 else if a ≤ k then 2 * a - 1 else 2 * (a - k)
    have hs : s < 2 * k := by dsimp [s]; split_ifs <;> omega
    have h0 : (evenRoute k s hs).v 0 = a := by
      change evenV k (wrap (2 * k) (s + 0)) = a
      simp only [Nat.add_zero, wrap, ite_eq_left hs]
      dsimp [evenV, s]; split_ifs <;> omega
    exact eq ▸ ⟨evenRoute k s hs, h0⟩
  · let k := m / 2
    have eq : m = 2 * k := by dsimp [k]; omega
    generalize he : x.val = a
    have ha : a ≤ 2 * k := by omega
    have first (b : ℕ) (hb : b < k) : (oddRoute k b hb).v 0 = b := by
      change oddV k b 0 = b
      simp [oddV, show 0 ≠ 2 * k by omega, show 0 < 2 * (k - b) by omega]
    rw [eq]
    by_cases h : a < k
    · exact ⟨_, first a h⟩
    by_cases h' : a = k
    · exact ⟨midRoute k, by simpa [midRoute] using h'.symm⟩
    · refine ⟨(oddRoute k (2 * k - a) (by omega)).flip, ?_⟩
      change 2 * k - (oddRoute k _ _).v 0 = a
      rw [first]; omega

private def Route.distances {m : ℕ} (r : Route m) :=
  List.ofFn (fun i : Fin m => Nat.dist (r.v i.val) (r.v (i.val + 1)))

private theorem flip_distances {m : ℕ} (r : Route m) : r.flip.distances = r.distances := by
  unfold Route.distances
  congr 1; funext i
  exact reflect_dist (r.bound _ i.isLt.le) (r.bound _ i.isLt)

private def Agrees {m : ℕ} (p : ℕ → Fin (m + 1)) (r : Route m) (t : ℕ) :=
  ∀ j ≤ t, (p j).val = r.v j

private theorem extend {m t : ℕ} {p : ℕ → Fin (m + 1)} (r : Route m) (ht : t < m)
    (play : LegalPrefix r.distances p (t + 1)) (prev : Agrees p r t) :
    Agrees p r (t + 1) ∨ Agrees p r.flip (t + 1) := by
  obtain ⟨d, _, list, edge⟩ := play t (by omega)
  have hd : Nat.dist (r.v t) (r.v (t + 1)) = d := by
    simpa only [Route.distances, List.getElem?_ofFn, dite_eq_left ht, Option.some.injEq] using list
  rw [path_distance, prev t le_rfl, ← hd] at edge
  rcases r.force t ht _ (Nat.le_of_lt_succ (p (t + 1)).isLt) edge with H | ⟨rfl, mid, H⟩
  · left; intro j hj
    by_cases h : j ≤ t
    · exact prev j h
    · simpa only [show j = t + 1 by omega] using H
  · right; intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · have h := prev 0 le_rfl
      change _ = m - r.v 0; omega
    · exact H

private theorem oriented {m t : ℕ} {p : ℕ → Fin (m + 1)} (r : Route m) (h : (p 0).val = r.v 0)
    (ht : t ≤ m) (play : LegalPrefix r.distances p t) : Agrees p r t ∨ Agrees p r.flip t := by
  induction t with
  | zero => exact Or.inl fun j hj => by simpa [show j = 0 by omega] using h
  | succ t ih =>
    rcases ih (by omega) (fun i hi => play i (by omega)) with old | old
    · exact extend r ht play old
    · rcases extend r.flip ht (by rwa [flip_distances]) old with H | H
      · exact Or.inr H
      · left; intro j hj
        have H := H j hj
        change (p j).val = m - (m - r.v j) at H
        have := r.bound j (by omega); omega

private theorem full_route {m t : ℕ} {p : ℕ → Fin (m + 1)} (r : Route m) (ht : t ≤ m)
    (h : Agrees p r t) : ∃ q : ℕ → Fin (m + 1), (∀ j ≤ t, q j = p j) ∧
    LegalPrefix r.distances q m ∧ Function.Bijective (fun i : Fin (m + 1) => q i.val) := by
  let q (j : ℕ) : Fin (m + 1) := ⟨min m (r.v j), by omega⟩
  have val (j : ℕ) (hj : j ≤ m) : (q j).val = r.v j := min_eq_right (r.bound j hj)
  refine ⟨q, fun j hj => Fin.ext ((val j (by omega)).trans (h j hj).symm), ?_, ?_⟩
  · intro i hi
    refine ⟨Nat.dist (r.v i) (r.v (i + 1)), Nat.dist_pos_of_ne (fun eq => ?_), ?_, ?_⟩
    · have := r.inj i hi.le (i + 1) hi eq; omega
    · simp [Route.distances, hi]
    · rw [path_distance, val _ hi.le, val _ hi]
  · have inj : Function.Injective fun i : Fin (m + 1) => q i.val := by
      intro i j he
      have eq : (q i.val).val = (q j.val).val := congrArg Fin.val he
      have hi := Nat.le_of_lt_succ i.isLt
      have hj := Nat.le_of_lt_succ j.isLt
      rw [val _ hi, val _ hj] at eq
      exact Fin.ext (r.inj i hi j hj eq)
    exact ⟨inj, Finite.surjective_of_injective inj⟩

/-- **The Explorer's precomputed requests.**
Given a natural number $m$ and a specified start $x$ among vertices $0,\ldots,m$ on a path,
this list records the successive graph distances of a sweep. Its entries depend only on $m$
and $x$, not on the Director's answers. When $m=0$ there are no requests.

Source: P. Devlin, E. Meger, A. Raz and Polymath REU Participants,
[*The Explorer-Director Game on Graphs*](https://arxiv.org/pdf/2104.09451v1), arXiv:2104.09451v1
(19 April 2021), §4, proof of Theorem 4.4, pp. 9–10; the indexed construction is given here. -/
def requests (m : ℕ) (x : Fin (m + 1)) : List ℕ := (routeFor m x).val.distances

/-- **A fixed distance list sweeps the path without a repeat.**
For any natural number $m$ and any start $x$ in the finite path on $0,\ldots,m$, there is one
list of $m$ distances chosen before play. For each natural $t\le m$ and every vertex sequence
$p$ starting at $x$ whose first $t$ responses are legal, there is a full legal play $q$ agreeing
with $p$ through time $t$. Its $m+1$ visited vertices have no duplicates and include every path
vertex. Thus no legal choice of direction can strand the token, and at $t=m$ the conclusion
applies to the Director's actual complete play. For $m=0$ the request list is empty.

Source: P. Devlin, E. Meger, A. Raz and Polymath REU Participants,
[*The Explorer-Director Game on Graphs*](https://arxiv.org/pdf/2104.09451v1), arXiv:2104.09451v1
(19 April 2021), §4, Theorem 4.4, pp. 9–10; the prefix-extension statement and the singleton
case are made explicit here. -/
theorem nonadaptive_sweep (m : ℕ) (x : Fin (m + 1)) :
    let D := requests m x
    D.length = m ∧ (∀ d ∈ D, 0 < d) ∧ ∀ t ≤ m, ∀ p : ℕ → Fin (m + 1),
      p 0 = x → LegalPrefix D p t →
      ∃ q : ℕ → Fin (m + 1), (∀ j ≤ t, q j = p j) ∧ LegalPrefix D q m ∧
        let seen := List.ofFn (fun i : Fin (m + 1) => q i.val)
        seen.length = m + 1 ∧ seen.Nodup ∧ ∀ v, v ∈ seen := by
  let r := (routeFor m x).val
  have hr := (routeFor m x).property
  refine ⟨List.length_ofFn, ?_, fun t ht p hp play => ?_⟩
  · intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact Nat.dist_pos_of_ne (fun eq => by
      have := r.inj i i.isLt.le (i + 1) i.isLt eq; omega)
  have O := oriented (p := p) r (by rw [hp]; exact hr.symm) ht play
  have E : ∃ q : ℕ → Fin (m + 1), (∀ j ≤ t, q j = p j) ∧ LegalPrefix r.distances q m ∧
      Function.Bijective (fun i : Fin (m + 1) => q i.val) := by
    rcases O with h | h
    · exact full_route r ht h
    · simpa only [flip_distances] using full_route r.flip ht h
  obtain ⟨q, agree, legal, inj, onto⟩ := E
  exact ⟨q, agree, legal, List.length_ofFn, List.nodup_ofFn.mpr inj, fun v =>
    List.mem_ofFn.mpr (onto v)⟩

end MathlibExt.GameTheory.ExplorerDirectorPath
