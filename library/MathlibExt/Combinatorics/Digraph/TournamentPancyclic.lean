/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.TournamentStrongConnectivityShared
public import MathlibExt.Combinatorics.Digraph.TransitiveSubtournament
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-!
# Vertex-pancyclic tournaments

Start with a directed triangle through the specified root. A vertex with both orientations to
a cycle can be inserted. Otherwise all outside vertices see the cycle uniformly. An arc from
the dominated class to the dominating class gives a detour that replaces one non-root vertex
by two new vertices.
-/

namespace Digraph

open Finset Relation
open MathlibExt.GraphTheory.TournamentStrongConnectivityShared
open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted (IsTournament)

variable {n : ℕ} {T : Fin n → Fin n → Prop} {W : Finset (Fin n)}

private lemma cross (strong : IsStronglyConnectedOn T W) (P : Fin n → Prop)
    {a b} (ha : a ∈ W) (hb : b ∈ W) (pa : P a) (pb : ¬P b) :
    ∃ u ∈ W, ∃ v ∈ W, P u ∧ ¬P v ∧ T u v := by
  classical
  by_contra! no
  apply pb
  have path := strong a ha b hb
  clear hb pb
  induction path with
  | refl => exact pa
  | tail _ step ih =>
    by_contra miss; exact no _ step.1 _ step.2.1 ih miss step.2.2

private lemma triangle (tour : IsTournament T) (strong : IsStronglyConnectedOn T W)
    {r} (hr : r ∈ W) (size : 3 ≤ W.card) :
    ∃ x ∈ W, ∃ y ∈ W, T r x ∧ T x y ∧ T y r := by
  obtain ⟨s, hs, ns⟩ := exists_mem_notMem_of_card_lt_card
    (s := {r}) (t := W) (by simp; omega)
  obtain ⟨u, _, x, hx, ur, _, rx⟩ := cross strong (· = r) hr hs rfl (by simpa using ns)
  subst u
  obtain ⟨a, ha, b, hb, ra, nrb, ab⟩ := cross strong (T r) hx hr rx (tour.1 r)
  have br : b ≠ r := by
    intro eq; subst b; exact (tour.2 r a (by rintro rfl; exact tour.1 _ ra)).mp ra ab
  exact ⟨a, ha, b, hb, ra, ab, (tour.2 b r br).mpr nrb⟩

-- A chain from a to b with interior vertices l, allowing a=b for a rooted cycle.
private def via {V : Type*} (R : V → V → Prop) (a : V) (l : List V) (b : V) :=
  (a :: (l ++ [b])).IsChain R

private lemma insert_or_flow (tour : IsTournament T) {a b z : Fin n} {l : List (Fin n)}
    (chain : via T a l b) (fresh : z ∉ b :: l) :
    (∃ l', l'.Perm (z :: l) ∧ via T a l' b) ∨ via (fun u v => T u z → T v z) a l b := by
  induction l generalizing a with
  | nil =>
    by_cases h : T a z ∧ T z b
    · exact Or.inl ⟨[z], .refl _, by simpa [via, List.isChain_pair] using h⟩
    · right; simp only [via, List.nil_append, List.isChain_pair]; intro az
      exact (tour.2 b z (fun eq => fresh (by simp [eq]))).mpr (fun zb => h ⟨az, zb⟩)
  | cons v l ih =>
    have ch : T a v ∧ via T v l b := List.isChain_cons_cons.mp chain
    by_cases h : T a z ∧ T z v
    · exact Or.inl ⟨z :: v :: l, .refl _, .cons_cons h.1 (.cons_cons h.2 ch.2)⟩
    · have flow : T a z → T v z := fun az => (tour.2 v z (by rintro rfl; simp at fresh)).mpr
          fun zv => h ⟨az, zv⟩
      obtain ⟨l', perm, ok⟩ | all := ih ch.2 (by simp_all)
      · exact Or.inl ⟨v :: l', (perm.cons v).trans (.swap ..), .cons_cons ch.1 ok⟩
      · exact Or.inr (.cons_cons flow all)

private lemma flow_ends {V : Type*} {P : V → Prop} {a b : V} {l : List V}
    (h : via (fun u v => P u → P v) a l b) :
    (∀ v ∈ a :: l, P v → P b) ∧ (P a → ∀ v ∈ a :: l, P v) := by
  induction l generalizing a with
  | nil => simpa [via, List.isChain_pair] using h
  | cons v l ih =>
    have ch := List.isChain_cons_cons.mp h
    obtain ⟨tail, head⟩ := ih ch.2
    constructor
    · intro w hw pw; rcases List.mem_cons.mp hw with rfl | hw
      · exact tail v (by simp) (ch.1 pw)
      · exact tail w hw pw
    · intro pa w hw; rcases List.mem_cons.mp hw with rfl | hw
      · exact pa
      · exact head (ch.1 pa) w hw

private def good (r : Fin n) (l : List (Fin n)) :=
  (r :: l).Nodup ∧ (∀ v ∈ r :: l, v ∈ W) ∧ via T r l r

private lemma extend (tour : IsTournament T) (strong : IsStronglyConnectedOn T W) {r l}
    (valid : good (T := T) (W := W) r l) (length : 2 ≤ l.length)
    (room : (r :: l).length < W.card) :
    ∃ l', good (T := T) (W := W) r l' ∧ l'.length = l.length + 1 := by
  classical
  obtain ⟨nd, sub, ch⟩ := valid
  by_cases done : ∃ z ∈ W, z ∉ r :: l ∧ ∃ l', l'.Perm (z :: l) ∧ via T r l' r
  · obtain ⟨z, hz, fresh, l', perm, path⟩ := done
    have all := (perm.cons r).trans (List.Perm.swap ..)
    refine ⟨l', ⟨all.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh, nd⟩), ?_, path⟩, ?_⟩
    · intro v hv; rcases List.mem_cons.mp (all.mem_iff.mp hv) with rfl | mem
      · exact hz
      · exact sub _ mem
    · simpa only [List.length_cons] using perm.length_eq
  -- Without an insertion, the orientation toward an outside vertex propagates around
  -- the entire cycle. X is the class dominated by the cycle.
  let X (z) := z ∉ r :: l ∧ T r z
  have uniform (z) (hz : z ∈ W) (fresh : z ∉ r :: l) :
      ∀ v ∈ r :: l, T v z ↔ T r z := by
    obtain ins | flow := insert_or_flow tour ch fresh
    · exact False.elim (done ⟨z, hz, fresh, ins⟩)
    · obtain ⟨toEnd, fromStart⟩ := flow_ends flow
      exact fun v hv => ⟨toEnd v hv, fun h => fromStart h v hv⟩
  obtain ⟨w, hw, out⟩ := exists_mem_notMem_of_card_lt_card
    (s := (r :: l).toFinset) (t := W) (by rwa [List.toFinset_card_of_nodup nd])
  have hr : r ∈ W := sub r (by simp)
  obtain ⟨a, _, x, hx, ha, nx, ax⟩ :=
    cross strong (· ∈ r :: l) hr hw (by simp) (by simpa using out)
  have xx : X x := ⟨nx, (uniform x hx nx a ha).mp ax⟩
  obtain ⟨u, hu, v, hv, xu, nv, uv⟩ := cross strong X hx hr xx (by simp [X])
  have vf : v ∉ r :: l := by
    intro mem
    have vu := (uniform u hu xu.1 v mem).mpr xu.2
    exact (tour.2 v u (by rintro rfl; exact tour.1 _ uv)).mp vu uv
  have v_all (b) (hb : b ∈ r :: l) : T v b :=
    (tour.2 v b (fun eq => vf (eq ▸ hb))).mpr (fun bv => nv ⟨vf, (uniform v hv vf b hb).mp bv⟩)
  cases l with
  | nil => simp at length
  | cons a l =>
    cases l with
    | nil => simp at length
    | cons b tail =>
      have rest : via T b tail r := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp ch).2).2
      refine ⟨u :: v :: b :: tail, ⟨?_, ?_, .cons_cons xu.2 (.cons_cons uv
        (.cons_cons (v_all b (by simp)) rest))⟩, by simp⟩
      · simp only [List.nodup_cons, List.mem_cons] at nd vf xu ⊢
        grind [tour.1]
      · intro t ht; simp only [List.mem_cons] at ht; rcases ht with rfl | rfl | rfl | ht
        · exact hr
        · exact hu
        · exact hv
        · exact sub _ (by simp_all)

private lemma lists (tour : IsTournament T) (strong : IsStronglyConnectedOn T W) {r}
    (hr : r ∈ W) {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ W.card) :
    ∃ l, good (T := T) (W := W) r l ∧ (r :: l).length = k := by
  induction k, lo using Nat.le_induction with
  | base =>
    obtain ⟨x, hx, y, hy, rx, xy, yr⟩ := triangle tour strong hr hi
    have ne {x y} (h : T x y) : x ≠ y := fun e => tour.1 _ (e ▸ h)
    refine ⟨[x, y], ⟨?_, ?_, ?_⟩, rfl⟩
    · simp [ne rx, ne xy, Ne.symm (ne yr)]
    · simpa using And.intro hr (And.intro hx hy)
    · exact .cons_cons rx (.cons_cons xy (.cons_cons yr (.singleton _)))
  | succ k lo ih =>
    obtain ⟨l, ok, len⟩ := ih (by omega)
    obtain ⟨l', ok', len'⟩ := extend tour strong ok
      (by simp only [List.length_cons] at len; omega) (by omega)
    exact ⟨l', ok', by simp only [List.length_cons] at len ⊢; omega⟩

private lemma cyclic_get {r l} (ok : good (T := T) (W := W) r l) :
    ∀ i : Fin (r :: l).length,
      T ((r :: l).get i) ((r :: l).get (finRotate (r :: l).length i)) := by
  intro ⟨i, hi⟩
  have path : ((r :: l) ++ [r]).IsChain T := ok.2.2
  have step := List.isChain_iff_getElem.mp path i (by simp; omega)
  rw [List.getElem_append_left hi] at step
  by_cases hl : i < l.length
  · rw [List.getElem_append_left (by simp; omega)] at step
    simpa only [List.length_cons, finRotate_of_lt hl, List.get_eq_getElem] using step
  · have last : i = l.length := by simp only [List.length_cons] at hi; omega
    subst i; rw [List.getElem_append_right (by simp)] at step
    simp only [List.length_cons, Nat.sub_self, List.getElem_cons_zero] at step
    simpa only [List.length_cons, finRotate_last', List.get_eq_getElem, List.getElem_cons_zero]
      using step

/-- **Moon's vertex-pancyclicity theorem.** In a finite strongly connected tournament, every
vertex lies on a directed cycle of each length from three to the order of the tournament.
For a strongly connected induced vertex set $W$, the cycle can be taken entirely in $W$:
its cyclic ordering starts at the specified vertex and has no repeated vertices.

Source: J. W. Moon's theorem as stated in N. Alon, J. Bang-Jensen and S. Bessy,
[*Out-colourings of Digraphs*, §4, Theorem 4.1, p. 4](https://web.math.princeton.edu/~nalon/PDFS/outcol8.pdf#page=4).
Here the theorem is applied to the tournament induced on $W$. -/
public theorem moon_vertex_pancyclic (tour : IsTournament T) (strong : IsStronglyConnectedOn T W)
    {r : Fin n} (hr : r ∈ W) {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ W.card) :
    ∃ c : Fin k ↪ Fin n, c ⟨0, by omega⟩ = r ∧ (∀ i, c i ∈ W) ∧
      ∀ i, T (c i) (c (finRotate k i)) := by
  obtain ⟨l, ok, rfl⟩ := lists tour strong hr lo hi
  exact ⟨⟨_, List.nodup_iff_injective_get.mp ok.1⟩, rfl, fun i => ok.2.1 _ (List.get_mem ..),
    cyclic_get ok⟩

/-- **Camion's Hamilton cycle theorem.** Every strongly connected tournament on at least
three vertices admits a cyclic ordering of all its vertices, with each vertex sending
an arc to the next, including the last to the first.

Source: P. Camion's theorem as stated in J. Yang, *Vertex-Pancyclicity of Hypertournaments*,
[§1, Theorem 2, p. 2 of the author's PDF](https://mathcs.bethel.edu/yang/papers/pancyclic.pdf#page=2),
for ordinary tournaments. -/
public theorem camion_hamiltonCycle (tour : IsTournament T) (strong : IsStronglyConnectedOn T univ)
    (hn : 3 ≤ n) : ∃ c : Equiv.Perm (Fin n), ∀ i, T (c i) (c (finRotate n i)) := by
  obtain ⟨c, _, _, ok⟩ := moon_vertex_pancyclic tour strong (mem_univ (⟨0, by omega⟩ : Fin n))
    hn (by simp)
  exact ⟨Equiv.ofBijective c ⟨c.injective, Finite.surjective_of_injective c.injective⟩, ok⟩

end Digraph
