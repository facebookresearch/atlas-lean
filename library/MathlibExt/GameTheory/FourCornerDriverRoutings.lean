/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic

/-!
# Opposite-corner trips on a four-road circuit

A driver chooses an entire route before learning the other driver's route. Road sharing is
undirected, even when the drivers traverse a road in opposite directions. The entries of the
normal form below are ordered pairs of costs to minimize, not rewards to maximize.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 4.17 and its unnumbered diagram, p. 97 (network, road labels and question). The path enumeration, matrix, equilibrium classification and extension to repeated traversals are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.CornerRouting

open SimpleGraph
open scoped Sym2

private abbrev G := cycleGraph 4
private abbrev AC := G.Walk 0 2
private abbrev BD := G.Walk 1 3

/-- **Travel cost with a fixed opposing route on the four-corner network.**
Label the corners $A,B,C,D$ in cyclic order by $0,1,2,3$. For two finite walks along its sides,
charge the first walk per traversal. On $AB,BC,CD,DA$ the respective charges are $3,1,2,1$
when the other walk does not use the road, or $6,2,4,5$ when it uses it in either direction.
Only the presence, not the number of traversals, of the other driver matters.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 4.17, p. 97, for the diagram's solo and shared costs. The per-traversal convention for walks with repetitions is defined here; its equivalence to using simple routes at equilibrium is proved here. -/
def travel {u v x y : Fin 4} (p : (cycleGraph 4).Walk u v) (q : (cycleGraph 4).Walk x y) : ℕ :=
  (p.edges.map fun e => if e = s(0, 1) then (if e ∈ q.edges then 6 else 3)
    else if e = s(1, 2) then (if e ∈ q.edges then 2 else 1)
    else if e = s(2, 3) then (if e ∈ q.edges then 4 else 2)
    else (if e ∈ q.edges then 5 else 1)).sum

private def via {a b c : Fin 4} (ab : G.Adj a b) (bc : G.Adj b c) : G.Walk a c :=
  .cons ab (.cons bc .nil)

private def row : Bool → AC
  | false => via (b := 1) (by decide) (by decide)
  | true => via (b := 3) (by decide) (by decide)

private def col : Bool → BD
  | false => via (b := 0) (by decide) (by decide)
  | true => via (b := 2) (by decide) (by decide)

-- A simple path has fewer than four edges. Opposite corners can be joined neither by an
-- edge nor by three edges, leaving only two edges and a uniquely identifiable midpoint.
private lemma opposite_length {a c : Fin 4} (hc : c = a + 2) {w : G.Walk a c} (hw : w.IsPath) :
    w.length = 2 := by
  subst c
  have bound := hw.length_lt
  rw [Fintype.card_fin] at bound
  have zero : w.length ≠ 0 := by
    intro h; have e := w.eq_of_length_eq_zero h
    exact (by decide : ∀ i : Fin 4, i ≠ i + 2) a e
  have one : w.length ≠ 1 := by
    intro h; have e := w.adj_getVert_succ (i := 0) (by omega)
    rw [w.getVert_zero, show 0 + 1 = w.length by omega, w.getVert_length] at e
    exact (by decide : ∀ i : Fin 4, ¬ G.Adj i (i + 2)) a e
  have three : w.length ≠ 3 := by
    intro h
    have e₁ := w.adj_getVert_succ (i := 0) (by omega)
    have e₂ := w.adj_getVert_succ (i := 1) (by omega)
    have e₃ := w.adj_getVert_succ (i := 2) (by omega)
    rw [w.getVert_zero] at e₁
    rw [show 2 + 1 = w.length by omega, w.getVert_length] at e₃
    exact (by decide : ∀ i j k : Fin 4, G.Adj i j → G.Adj j k → ¬ G.Adj k (i + 2))
      _ _ _ e₁ e₂ e₃
  omega

private lemma via_eq {a b c : Fin 4} (ab : G.Adj a b) (bc : G.Adj b c) (p : G.Walk a c)
    (hp : p.length = 2) (mid : p.getVert 1 = b) : p = via ab bc := by
  apply Walk.ext_getVert; intro i
  rcases i with _ | _ | i
  · simp
  · exact mid
  · rw [p.getVert_of_length_le (by omega),
      (via ab bc).getVert_of_length_le (by change 2 ≤ i + 2; omega)]

private lemma rows {p : AC} (hp : p.IsPath) : ∃ i, p = row i := by
  have len := opposite_length (by decide : (2 : Fin 4) = 0 + 2) hp
  have e := p.adj_getVert_succ (i := 0) (by omega)
  rw [p.getVert_zero] at e
  rcases (by decide : ∀ j : Fin 4, G.Adj 0 j → j = 1 ∨ j = 3) _ e with h | h
  · exact ⟨false, via_eq (by decide) (by decide) p len h⟩
  · exact ⟨true, via_eq (by decide) (by decide) p len h⟩

private lemma cols {p : BD} (hp : p.IsPath) : ∃ j, p = col j := by
  have len := opposite_length (by decide : (3 : Fin 4) = 1 + 2) hp
  have e := p.adj_getVert_succ (i := 0) (by omega)
  rw [p.getVert_zero] at e
  rcases (by decide : ∀ j : Fin 4, G.Adj 1 j → j = 0 ∨ j = 2) _ e with h | h
  · exact ⟨false, via_eq (by decide) (by decide) p len h⟩
  · exact ⟨true, via_eq (by decide) (by decide) p len h⟩

/-- **All simple routes available to each driver.**
On the four-cycle with corners numbered $A=0,B=1,C=2,D=3$, the vertex lists of the simple
$A$–$C$ paths are precisely $ABC$ and $ADC$. For $B$–$D$ they are precisely $BAD$ and $BCD$.
The list records the route in travel order, including both endpoints.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 4.17, p. 97, supplies the endpoints and undirected square. The exhaustive characterization by vertex lists is proved here. -/
theorem simple_routes :
    Set.range (fun p : (cycleGraph 4).Path 0 2 => p.val.support) = {[0, 1, 2], [0, 3, 2]} ∧
    Set.range (fun q : (cycleGraph 4).Path 1 3 => q.val.support) = {[1, 0, 3], [1, 2, 3]} := by
  constructor
  · ext l; constructor
    · rintro ⟨p, rfl⟩; obtain ⟨i, hi⟩ := rows p.property; dsimp only; rw [hi]; cases i <;> decide
    · rintro (rfl | rfl)
      · exact ⟨⟨row false, by rw [Walk.isPath_def]; decide⟩, rfl⟩
      · exact ⟨⟨row true, by rw [Walk.isPath_def]; decide⟩, rfl⟩
  · ext l; constructor
    · rintro ⟨q, rfl⟩; obtain ⟨j, hj⟩ := cols q.property; dsimp only; rw [hj]; cases j <;> decide
    · rintro (rfl | rfl)
      · exact ⟨⟨col false, by rw [Walk.isPath_def]; decide⟩, rfl⟩
      · exact ⟨⟨col true, by rw [Walk.isPath_def]; decide⟩, rfl⟩

/-- **Normal-form cost matrix of the two-driver square.**
Take the opposite-corner trips $A$–$C$ and $B$–$D$ around the square, with solo/shared costs
$AB:(3,6)$, $BC:(1,2)$, $CD:(2,4)$ and $DA:(1,5)$. Order the first driver's simple paths by
midpoint $B,D$ and the second driver's by $A,C$. The two rows of ordered cost pairs are
$((7,7),(5,4))$ and $((7,8),(5,5))$, with the first driver's cost first. Both minimize cost.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 4.17 and diagram, p. 97 (matrix question and edge labels). The numerical cost matrix on the exhaustive simple path spaces is derived and proved here. -/
theorem cost_matrix (p : (cycleGraph 4).Path 0 2) (q : (cycleGraph 4).Path 1 3) :
    (travel p.val q.val, travel q.val p.val) =
      if p.val.getVert 1 = 1 then (if q.val.getVert 1 = 0 then (7, 7) else (5, 4))
      else (if q.val.getVert 1 = 0 then (7, 8) else (5, 5)) := by
  obtain ⟨i, hi⟩ := rows p.property; obtain ⟨j, hj⟩ := cols q.property
  rw [hi, hj]; cases i <;> cases j <;> decide

private lemma erase_sum {a b : Fin 4} (p : G.Walk a b) (fee : Sym2 (Fin 4) → ℕ)
    (pos : ∀ e, 1 ≤ fee e) : (p.bypass.edges.map fee).sum ≤ (p.edges.map fee).sum ∧
      (¬p.IsPath → (p.bypass.edges.map fee).sum < (p.edges.map fee).sum) := by
  have bill (l : List (Sym2 (Fin 4))) :
      (l.map fee).sum = l.length + (l.map (fun e => fee e - 1)).sum := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]; have := pos e; omega
  have le := (p.edges_bypass_sublist_edges.map (fun e => fee e - 1)).sum_le_sum
    (fun _ _ => Nat.zero_le _)
  rw [bill, bill, Walk.length_edges, Walk.length_edges]
  refine ⟨by have := p.length_bypass_le_length; omega, ?_⟩
  intro bad
  have shorter : p.bypass.length < p.length := lt_of_not_ge fun h =>
    bad (Walk.bypass_eq_self_iff_isPath.mp (p.length_le_bypass_length_iff.mp h))
  omega

private lemma erase_cost {a b c d : Fin 4} (p : G.Walk a b) (q : G.Walk c d) :
    travel p.bypass q ≤ travel p q ∧ (¬p.IsPath → travel p.bypass q < travel p q) := by
  unfold travel; apply erase_sum; intro e; split_ifs <;> decide

/-- **All pure Nash routings on the four-corner network, including arbitrary-walk deviations.**
The two drivers simultaneously choose finite walks from $A$ to $C$ and from $B$ to $D$ on
the undirected square. The solo/shared charges per traversal are $AB:(3,6)$, $BC:(1,2)$,
$CD:(2,4)$ and $DA:(1,5)$; an edge is shared if both routes use it. Neither can reduce cost by any
unilateral reroute exactly when the second driver uses $BCD$ and the first uses either $ABC$
or $ADC$. These profiles are also exactly the pure equilibria when only simple paths are legal.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 4.17, p. 97 (pure equilibrium question on the labelled square). The equilibrium list and the result allowing arbitrary finite walks with per-traversal charges are proved here. -/
theorem pure_routings (p : (cycleGraph 4).Walk 0 2) (q : (cycleGraph 4).Walk 1 3) :
    ((∀ p' : (cycleGraph 4).Walk 0 2, travel p q ≤ travel p' q) ∧
      (∀ q' : (cycleGraph 4).Walk 1 3, travel q p ≤ travel q' p)) ↔
    (p.support = [0, 1, 2] ∨ p.support = [0, 3, 2]) ∧ q.support = [1, 2, 3] := by
  constructor
  · rintro ⟨hp, hq⟩
    obtain ⟨i, rfl⟩ := rows (of_not_not (fun h => (erase_cost p q).2 h |>.not_ge (hp _)))
    obtain ⟨j, rfl⟩ := cols (of_not_not (fun h => (erase_cost q (row i)).2 h |>.not_ge (hq _)))
    cases j
    · have h := hq (col true); cases i <;> contradiction
    · cases i <;> decide
  · rintro ⟨hp, hq⟩
    obtain ⟨i, rfl⟩ : ∃ i, p = row i := hp.elim (fun h => ⟨false, Walk.ext_support h⟩)
      (fun h => ⟨true, Walk.ext_support h⟩)
    have eq : q = col true := Walk.ext_support hq
    subst q; constructor
    · intro r; obtain ⟨j, hj⟩ := rows r.bypass_isPath
      refine le_trans ?_ (erase_cost r (col true)).1
      rw [hj]; cases i <;> cases j <;> decide
    · intro r; obtain ⟨j, hj⟩ := cols r.bypass_isPath
      refine le_trans ?_ (erase_cost r (row i)).1
      rw [hj]; cases i <;> cases j <;> decide

/-- **Simple-path deviations give exactly the same two equilibria.**
Two drivers simultaneously select simple paths across opposite corners of the square, $A$–$C$
and $B$–$D$. Solo/shared charges are $AB:(3,6)$, $BC:(1,2)$, $CD:(2,4)$ and $DA:(1,5)$.
Neither benefits from switching to another simple path precisely when the second goes via $C$
and the first goes via $B$ or $D$. Their costs are respectively $(5,4)$ and $(5,5)$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 4.17, p. 97 (pure-equilibrium question for the given edge labels). The complete simple-path equilibrium classification and the cost of each equilibrium are proved here. -/
theorem simple_equilibria (p : (cycleGraph 4).Path 0 2) (q : (cycleGraph 4).Path 1 3) :
    ((∀ a : (cycleGraph 4).Path 0 2, travel p.val q.val ≤ travel a.val q.val) ∧
      (∀ b : (cycleGraph 4).Path 1 3, travel q.val p.val ≤ travel b.val p.val)) ↔
    (p.val.support = [0, 1, 2] ∧ q.val.support = [1, 2, 3] ∧
      (travel p.val q.val, travel q.val p.val) = (5, 4)) ∨
    (p.val.support = [0, 3, 2] ∧ q.val.support = [1, 2, 3] ∧
      (travel p.val q.val, travel q.val p.val) = (5, 5)) := by
  have promote {a b c d : Fin 4} {s : G.Walk a b} {t : G.Walk c d}
      (h : ∀ x : G.Path a b, travel s t ≤ travel x.val t) (w : G.Walk a b) :
      travel s t ≤ travel w t := (h ⟨_, w.bypass_isPath⟩).trans (erase_cost w t).1
  constructor
  · rintro ⟨hp, hq⟩
    obtain ⟨hs, eq⟩ := (pure_routings p.val q.val).mp ⟨promote hp, promote hq⟩
    have colEq : q.val = col true := Walk.ext_support eq
    rcases hs with ha | hb
    · exact Or.inl ⟨ha, eq, by rw [colEq, (Walk.ext_support ha : p.val = row false)]; decide⟩
    · exact Or.inr ⟨hb, eq, by rw [colEq, (Walk.ext_support hb : p.val = row true)]; decide⟩
  · intro h
    have routes : (p.val.support = [0, 1, 2] ∨ p.val.support = [0, 3, 2]) ∧
        q.val.support = [1, 2, 3] :=
      h.elim (fun ⟨a, b, _⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b, _⟩ => ⟨Or.inr a, b⟩)
    obtain ⟨hp, hq⟩ := (pure_routings p.val q.val).mpr routes
    exact ⟨fun a => hp a.val, fun b => hq b.val⟩

end MathlibExt.GameTheory.CornerRouting
