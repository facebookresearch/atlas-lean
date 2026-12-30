/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CollapseToOneComplexDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Order.Prod.Lex.Basic

/-!
# SAT reduces to COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX

The reduction starts from monotone 3-SAT and builds a complex from four kinds of pieces.

* **Switch.** A variable is represented by the three tetrahedra `0123`, `0124` and `0134`
  around the edge `01`. Its literals own the edges `14` (true) and `04` (false). The edges `23`,
  `24` and `34` also lie in triangles outside the switch. While these triangles remain, every
  collapse leaves a set of triangles of the switch whose boundary modulo two is the cycle `234`.
  Such a set has a triangle at `24`, which is `024` or `124`. So at most one of the two edges
  `04` and `14` can be cleared of all triangles of the switch.
* **Valve.** All other pieces are made of triangles. A valve has 21 of them. Its inlet is the only
  edge that lies in just one of them, and once the inlet lies in no other triangle, all of them
  can be removed by collapses at edges other than its two outlets. Lines of valves carry a signal
  in one direction. Each literal has a line, which starts at its edge of the switch and has an
  outlet for each place of the formula.
* **Clause.** The two triangles of a clause form a square. One side is the edge `hub`, which all
  clauses share. The other sides are the outlets that belong to the three literals.
* **Last line.** The line that starts at `hub` has the edges `23`, `24` and `34` of all switches as
  outlets. It can be removed after all clauses.

If some assignment satisfies the clauses, then the first part of each switch, the lines of the true
literals, the clauses, the last line, the rest of the switches and the other lines can be removed
in this order (`collapses_of_satisfiable`). If no assignment does, then along every sequence of
elementary collapses some clause has only literals whose edges are still covered. This clause
protects the last line, and the last line protects the discs in the switches (`Blocked.step`).

NP-hardness of the problem is a theorem of Malgouyres and Francés, formalized here with the pieces
above. This formalisation makes no claim of independence or priority.

Source:
R. Malgouyres and A. R. Francés, "Determining whether a simplicial 3-complex collapses to a
1-complex is NP-complete", Discrete Geometry for Computer Imagery (DGCI 2008), Lecture Notes in
Computer Science 4992, Springer (2008), 177-188, doi:10.1007/978-3-540-79126-3_17;
M. Tancer, "Recognition of collapsible complexes is NP-complete", Discrete & Computational
Geometry 55 (2016), 21-38, doi:10.1007/s00454-015-9747-1.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CollapseToOneComplex

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open MonotoneThreeSat (MonotoneThreeSatInstance monotoneThreeSatDec MonotoneThreeSatFeasible)

private abbrev Face := Finset ℕ
private abbrev Family := Finset Face

/-! ### Elementary collapses -/

private theorem exists_facet {K : Family} {u : Face} (h : u ∈ K) : ∃ v, IsFacet K v ∧ u ⊆ v := by
  obtain ⟨v, hv, hm⟩ := (K.filter (u ⊆ ·)).exists_max_image Finset.card
    ⟨u, Finset.mem_filter.mpr ⟨h, subset_rfl⟩⟩
  obtain ⟨hvK, huv⟩ := Finset.mem_filter.mp hv
  exact ⟨v, ⟨hvK, fun w hw hvw => (Finset.eq_of_subset_of_card_le hvw
    (hm w (Finset.mem_filter.mpr ⟨hw, huv.trans hvw⟩))).symm⟩, huv⟩

/-- An elementary collapse removes the faces that contain some nonempty face `s`, where all of
these lie in one face `t` larger than `s`. -/
private theorem collapse_iff {K L : Family} : ElementaryCollapse K L ↔
    ∃ s t, s.Nonempty ∧ s ∈ K ∧ t ∈ K ∧ s ⊂ t ∧ (∀ u ∈ K, s ⊆ u → u ⊆ t) ∧
      L = K.filter fun u => ¬ s ⊆ u := by
  constructor
  · rintro ⟨s, ⟨hne, hs, hn, t, ht, hft, hst, hu⟩, rfl⟩
    refine ⟨s, t, hne, hs, ht, hst.ssubset_of_ne (fun h => hn (h ▸ hft)), fun u hu' hsu => ?_, rfl⟩
    obtain ⟨v, hv, huv⟩ := exists_facet hu'
    exact hu v hv.1 hv (hsu.trans huv) ▸ huv
  · rintro ⟨s, t, hne, hs, ht, hst, hu, rfl⟩
    refine ⟨s, ⟨hne, hs, fun h => hst.ne (h.2 t ht hst.1).symm, t, ht,
      ⟨ht, fun u hu' htu => (hu u hu' (hst.1.trans htu)).antisymm htu⟩, hst.1, ?_⟩, rfl⟩
    exact fun v hv hfv hsv => (hfv.2 t ht (hu v hv hsv)).symm

/-- Let `s i ⊂ t i` be pairs of sets, where each `s i` has at least two elements. Suppose that a
set with at least three elements is a face of the complex `K` if and only if it belongs to a pair
with `i ∈ A`. Suppose also that `R j < R i` whenever `s i ⊆ t j` for distinct `i, j ∈ A`. Then `K`
collapses to dimension at most one: remove the pairs in the order of their ranks `R i`. -/
private theorem collapses_of_pairs {C : Type} (R : C → ℕ ×ₗ ℕ) (s t : C → Face)
    (hst : ∀ i, s i ⊂ t i) (hs : ∀ i, 2 ≤ (s i).card) (K : Family) :
    ∀ A : Set C, (∀ i ∈ A, ∀ j ∈ A, s i ⊆ t j → j = i ∨ R j < R i) →
      IsSimplicialComplex K →
      (∀ u : Face, 3 ≤ u.card → (u ∈ K ↔ ∃ i ∈ A, u = t i ∨ u = s i)) →
      ∃ L, Collapses K L ∧ topCard L ≤ 2 := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    intro A h hK hA
    by_cases hne : A.Nonempty
    · obtain ⟨i, hi, hmin⟩ := (InvImage.wf R wellFounded_lt).has_min A hne
      have only : ∀ j ∈ A, s i ⊆ t j → j = i :=
        fun j hj hsub => (h i hi j hj hsub).resolve_right (hmin j hj)
      have ht : t i ∈ K := by
        have := Finset.card_lt_card (hst i)
        have := hs i
        exact (hA _ (by omega)).mpr ⟨i, hi, .inl rfl⟩
      have hsK := hK _ ht _ (hst i).1
      have step : ElementaryCollapse K (K.filter fun u => ¬ s i ⊆ u) := by
        refine collapse_iff.mpr ⟨s i, t i, Finset.card_pos.mp (by have := hs i; omega), hsK, ht,
          hst i, fun u hu hsu => ?_, rfl⟩
        by_cases hc : 3 ≤ u.card
        · obtain ⟨j, hj, rfl | rfl⟩ := (hA u hc).mp hu
          · exact only j hj hsu ▸ subset_rfl
          · exact only j hj (hsu.trans (hst j).1) ▸ (hst j).1
        · rw [← Finset.eq_of_subset_of_card_le hsu (by have := hs i; omega)]
          exact (hst i).1
      have closed : IsSimplicialComplex (K.filter fun u => ¬ s i ⊆ u) := fun u hu v hv =>
        Finset.mem_filter.mpr ⟨hK u (Finset.mem_filter.mp hu).1 v hv,
          fun hsv => (Finset.mem_filter.mp hu).2 (Finset.Subset.trans hsv hv)⟩
      have rest : ∀ u : Face, 3 ≤ u.card → (u ∈ K.filter (fun u => ¬ s i ⊆ u) ↔
          ∃ j ∈ A \ {i}, u = t j ∨ u = s j) := by
        intro u hu
        rw [Finset.mem_filter, hA u hu]
        constructor
        · rintro ⟨⟨j, hj, he⟩, hsu⟩
          refine ⟨j, ⟨hj, ?_⟩, he⟩
          rintro rfl
          rcases he with rfl | rfl
          exacts [hsu (hst j).1, hsu subset_rfl]
        · rintro ⟨j, ⟨hj, hne⟩, he⟩
          refine ⟨⟨j, hj, he⟩, fun hsu => hne (only j hj ?_)⟩
          rcases he with rfl | rfl
          exacts [hsu, hsu.trans (hst j).1]
      obtain ⟨L, hL, hc⟩ := ih _ (Finset.filter_ssubset.mpr ⟨s i, hsK, not_not.mpr subset_rfl⟩)
        (A \ {i}) (fun a ha b hb => h a ha.1 b hb.1) closed rest
      exact ⟨L, .head step hL, hc⟩
    · refine ⟨K, .refl, Finset.sup_le fun u hu => ?_⟩
      by_contra hc
      obtain ⟨i, hi, -⟩ := (hA u (by omega)).mp hu
      exact hne ⟨i, hi⟩

/-! ### The switch -/

private def tets : List (List (Fin 5)) := [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 3, 4]]

/-- The sets of triangles of the switch whose boundary modulo two is the cycle `234`. -/
private def discs : List (List (Finset (Fin 5))) :=
  [[{0, 2, 3}, {0, 2, 4}, {0, 3, 4}],
   [{0, 1, 2}, {0, 1, 3}, {1, 2, 3}, {0, 2, 4}, {0, 3, 4}],
   [{0, 2, 3}, {0, 3, 4}, {0, 1, 2}, {0, 1, 4}, {1, 2, 4}],
   [{0, 2, 3}, {0, 2, 4}, {0, 1, 3}, {0, 1, 4}, {1, 3, 4}],
   [{0, 1, 3}, {1, 2, 3}, {0, 1, 4}, {1, 2, 4}, {0, 3, 4}],
   [{0, 1, 2}, {1, 2, 3}, {0, 1, 4}, {1, 3, 4}, {0, 2, 4}],
   [{0, 2, 3}, {0, 1, 2}, {1, 2, 4}, {0, 1, 3}, {1, 3, 4}],
   [{1, 2, 3}, {1, 2, 4}, {1, 3, 4}]]

/-- The subsets of the edges `23`, `24` and `34`. No collapse starts at such a face while the last
line remains. -/
private abbrev Locked (s : Finset (Fin 5)) : Prop := s ⊆ {2, 3} ∨ s ⊆ {2, 4} ∨ s ⊆ {3, 4}

/-- Let `s` be a proper face of a tetrahedron of the switch that is not locked, that is, not
contained in one of the edges `23`, `24` and `34`. If all triangles of a disc that contain `s` lie
in this tetrahedron, then there is a disc without triangles containing `s`, made of triangles of
the first disc and of the tetrahedron. -/
private theorem disc_step : ∀ D ∈ discs, ∀ T ∈ tets, ∀ s ∈ T.toFinset.powerset, ¬ Locked s →
    s ≠ T.toFinset → (∀ d ∈ D, s ⊆ d → d ⊆ T.toFinset) →
    ∃ E ∈ discs, ∀ d ∈ E, ¬ s ⊆ d ∧ (d ∈ D ∨ d ⊆ T.toFinset) := by
  decide +kernel

private theorem disc_guard : ∀ D ∈ discs, ∀ d ∈ D, ∀ s ∈ d.powerset, ¬ Locked s → s ≠ d →
    ∃ e ∈ D, s ⊆ e ∧ e ≠ d := by
  decide +kernel

private theorem disc_size : ∀ D ∈ discs, ∀ d ∈ D, d.card = 3 ∧ ∃ T ∈ tets, d ⊆ T.toFinset := by
  decide +kernel

private theorem disc_blocks : ∀ D ∈ discs, (∃ d ∈ D, {0, 4} ⊆ d) ∨ ∃ d ∈ D, {1, 4} ⊆ d := by
  decide +kernel

/-! ### The valve -/

/-- The triangles of a valve with the inlet `01` and the outlets `78` and `9 10`, each with an
edge that lies in no later triangle. -/
private def valve : Fin 21 → List (Fin 11) × List (Fin 11) := ![
  ([0, 1, 2], [0, 1]), ([0, 2, 4], [0, 2]), ([1, 2, 6], [1, 2]), ([1, 4, 6], [1, 6]),
  ([2, 4, 7], [2, 4]), ([2, 6, 9], [2, 6]), ([2, 7, 8], [2, 7]), ([2, 3, 8], [2, 8]),
  ([2, 3, 5], [2, 3]), ([2, 5, 10], [2, 5]), ([2, 9, 10], [2, 9]), ([1, 3, 5], [3, 5]),
  ([1, 3, 4], [1, 3]), ([1, 4, 5], [1, 4]), ([3, 4, 7], [3, 4]), ([3, 7, 8], [3, 7]),
  ([0, 4, 5], [4, 5]), ([0, 4, 6], [0, 4]), ([0, 5, 6], [0, 5]), ([5, 6, 9], [5, 6]),
  ([5, 9, 10], [5, 9])]

private def tri (k : Fin 21) : Finset (Fin 11) := (valve k).1.toFinset

private def edge (k : Fin 21) : Finset (Fin 11) := (valve k).2.toFinset

/-- The vertices `2, …, 6`, which belong to no other piece. -/
private def inner (p : Fin 5) : Fin 11 := ⟨p + 2, by omega⟩

private theorem valve_shape : ∀ k, (valve k).1.Nodup ∧ (valve k).1.length = 3 ∧
    (edge k).card = 2 ∧ edge k ⊂ tri k ∧ (tri k).card = 3 := by decide +kernel

private theorem edge_order : ∀ k j, edge k ⊆ tri j → j ≤ k := by decide +kernel

private theorem valve_inner : ∀ k, ∃ p, inner p ∈ tri k := by decide +kernel

private theorem edge_inner : ∀ k ≠ 0, ∃ p, inner p ∈ edge k := by decide +kernel

private theorem valve_guard : ∀ k, ∀ v ∈ tri k, (tri k).erase v = {0, 1} ∨
    ∃ j, (tri k).erase v ⊆ tri j ∧ ¬ tri j ⊆ tri k := by decide +kernel

private theorem valve_outlets : (∃ k, {7, 8} ⊆ tri k) ∧ ∃ k, {9, 10} ⊆ tri k := by decide +kernel

/-! ### Vertices -/

/-- A line of valves starts at the edge of a literal or, for `none`, at the edge `hub`. -/
private abbrev Signal := Option (ℕ × Bool)

private inductive Vertex
  /-- The ends of the edge that all clauses share. -/
  | hub (v : Fin 2)
  /-- The two other vertices of the clause `j`. -/
  | cls (j : ℕ) (v : Fin 2)
  /-- The vertices of the switch of the variable `x`. -/
  | sw (x : ℕ) (v : Fin 5)
  /-- The inner vertices of the valve in place `q` of a line. -/
  | mid (c : Signal) (q : ℕ) (p : Fin 5)
  /-- The inlet of this valve, for `q > 0`, and an outlet that is not used. -/
  | gate (c : Signal) (q : ℕ) (v : Fin 4)
  deriving DecidableEq

open Vertex

/-- The number of a line. -/
private def name : Signal → ℕ
  | none => 0
  | some (x, b) => 2 * x + if b then 2 else 1

/-- The number of a vertex. -/
private def code : Vertex → ℕ
  | hub v => (Nat.pair 0 0).pair v
  | cls j v => (Nat.pair j 0).pair (2 + v)
  | sw x v => (Nat.pair x 0).pair (4 + v)
  | mid c q p => ((name c).pair q).pair (9 + p)
  | gate c q v => ((name c).pair q).pair (14 + v)

private theorem name_injective : Function.Injective name := by
  rintro (_ | ⟨x, _ | _⟩) (_ | ⟨y, _ | _⟩) h <;> simp only [name] at h <;> grind

private theorem code_injective : Function.Injective code := by
  intro u v h
  cases u <;> cases v <;> simp only [code, Nat.pair_eq_pair] at h <;>
    grind [name_injective.eq_iff]

/-- The end of the edge `01` that lies on the edge of a literal. -/
private def bit (b : Bool) : Fin 5 := if b then 1 else 0

/-- The edge at which the valve in place `q` of a line can be opened. -/
private def inlet : Signal → ℕ → Fin 2 → Vertex
  | none, 0 => ![hub 0, hub 1]
  | some (x, b), 0 => ![sw x (bit b), sw x 4]
  | c, q + 1 => ![gate c (q + 1) 0, gate c (q + 1) 1]

/-- The side of the clause `q / 3` that belongs to the literal in place `q`. -/
private def side (q : ℕ) : Fin 2 → Vertex :=
  if q % 3 = 0 then ![hub 1, cls (q / 3) 0]
  else if q % 3 = 1 then ![cls (q / 3) 0, cls (q / 3) 1] else ![hub 0, cls (q / 3) 1]

/-- The edges `23`, `24` and `34` of a switch. -/
private def lock (x q : ℕ) : Fin 2 → Vertex :=
  if q % 3 = 0 then ![sw x 2, sw x 3] else if q % 3 = 1 then ![sw x 2, sw x 4] else
    ![sw x 3, sw x 4]

/-- The second outlet of a valve; the first one is the inlet of the next valve. Here `lit q` is
the literal in place `q` of the formula. -/
private def outlet (lit : ℕ → ℕ × Bool) (c : Signal) (q : ℕ) : Fin 2 → Vertex :=
  match c with
  | none => lock (lit (q / 3)).1 q
  | some l => if lit q = l then side q else ![gate c q 2, gate c q 3]

/-- The vertices of a valve, in the numbering of `valve`. -/
private def lab (lit : ℕ → ℕ × Bool) (c : Signal) (q : ℕ) : Fin 11 → Vertex :=
  ![inlet c q 0, inlet c q 1, mid c q 0, mid c q 1, mid c q 2, mid c q 3, mid c q 4,
    inlet c (q + 1) 0, inlet c (q + 1) 1, outlet lit c q 0, outlet lit c q 1]

/-! The next lemmas say in which valves a given vertex occurs. -/

section Vertices

variable {lit : ℕ → ℕ × Bool} {c c' : Signal} {q q' : ℕ} {u : Fin 11}

private theorem lab_inner (p : Fin 5) : lab lit c q (inner p) = mid c q p := by
  fin_cases p <;> rfl

private theorem mid_mem {p : Fin 5} {k : Fin 21} (h : inner p ∈ tri k) :
    mid c q p ∈ (tri k).image (lab lit c q) :=
  Finset.mem_image.mpr ⟨_, h, lab_inner p⟩

private theorem mid_eq_lab {p : Fin 5} (h : mid c q p = lab lit c' q' u) : c' = c ∧ q' = q := by
  rcases c' with _ | ⟨x, b⟩ <;> rcases q' with _ | q' <;> fin_cases u <;>
    dsimp [lab, inlet, outlet, lock, side] at h <;> (try split_ifs at h) <;> simp_all

private theorem gate_eq_lab (h : inlet c (q + 1) 0 = lab lit c' q' u) :
    c' = c ∧ (q' = q ∨ q' = q + 1) := by
  rcases c' with _ | ⟨x, b⟩ <;> rcases q' with _ | q' <;> fin_cases u <;>
    dsimp [lab, inlet, outlet, lock, side] at h <;> (try split_ifs at h) <;> simp_all

private theorem sw_eq_lab {x : ℕ} {v : Fin 5} (h : sw x v = lab lit c' q' u) :
    (∃ b, c' = some (x, b) ∧ q' = 0 ∧ (v = bit b ∨ v = 4)) ∨ c' = none ∧ v ≠ 0 ∧ v ≠ 1 := by
  rcases c' with _ | ⟨x, b⟩ <;> rcases q' with _ | q' <;> fin_cases u <;>
    dsimp [lab, inlet, outlet, lock, side] at h <;> (try split_ifs at h) <;> simp_all

private theorem hub_eq_lab {v : Fin 2} (h : hub v = lab lit c' q' u) :
    c' = none ∧ q' = 0 ∨ ∃ l, c' = some l ∧ lit q' = l ∧ q' % 3 = if v = 0 then 2 else 0 := by
  rcases c' with _ | ⟨x, b⟩ <;> rcases q' with _ | q' <;> fin_cases u <;>
    dsimp [lab, inlet, outlet, lock, side] at h <;> (try split_ifs at h) <;> simp_all; omega

private theorem cls_eq_lab {j : ℕ} {v : Fin 2} (h : cls j v = lab lit c' q' u) :
    ∃ l, c' = some l ∧ lit q' = l ∧ q' / 3 = j ∧ q' % 3 ≠ if v = 0 then 2 else 0 := by
  rcases c' with _ | ⟨x, b⟩ <;> rcases q' with _ | q' <;> fin_cases u <;>
    dsimp [lab, inlet, outlet, lock, side] at h <;> (try split_ifs at h) <;> simp_all

private theorem lab_injective : Function.Injective (lab lit c q) := by
  rw [← List.nodup_ofFn]
  rcases c with _ | ⟨x, _ | _⟩ <;> rcases q with _ | q <;>
    simp [lab, List.ofFn_succ, inlet, outlet, lock, side, bit] <;> split_ifs <;> simp

end Vertices

/-! ### The complex -/

/-- The facets of the complex for the clauses `j < m` with the literals `lit (3 * j + r)`,
`r < 3`: the switches of their variables, the two triangles of each clause, the lines of both
literals of each variable, and the last line. -/
private def facets (m : ℕ) (lit : ℕ → ℕ × Bool) : List (List Vertex) :=
  (List.range (3 * m)).flatMap (fun p => tets.map fun t => t.map (sw (lit p).1)) ++
  (List.range m).flatMap (fun j => [[hub 0, hub 1, cls j 0], [hub 0, cls j 0, cls j 1]]) ++
  (List.range (3 * m)).flatMap (fun p => [false, true].flatMap fun b =>
    (List.range (3 * m)).flatMap fun q => (List.finRange 21).map fun k =>
      (valve k).1.map (lab lit (some ((lit p).1, b)) q)) ++
  (List.range (9 * m)).flatMap fun q => (List.finRange 21).map fun k =>
    (valve k).1.map (lab lit none q)

/-- The complex, with numbers for its vertices. -/
private def output (m : ℕ) (lit : ℕ → ℕ × Bool) : List (List ℕ) :=
  (facets m lit).map (List.map code)

/-- The pairs of faces that are removed together: nine in a switch and one for each triangle of
the other pieces. -/
private inductive Cell
  | switch (x : ℕ) (k : Fin 9)
  | clause (j : ℕ) (k : Fin 2)
  | valve (c : Signal) (q : ℕ) (k : Fin 21)

/-- The pairs that occur in the complex. -/
private def Cell.present (m : ℕ) (lit : ℕ → ℕ × Bool) : Cell → Prop
  | .switch x _ => ∃ p < 3 * m, (lit p).1 = x
  | .clause j _ => j < m
  | .valve none q _ => q < 9 * m
  | .valve (some l) q _ => (∃ p < 3 * m, (lit p).1 = l.1) ∧ q < 3 * m

/-- The pairs of a switch when the triangles at the vertex `bit b` are removed first. -/
private def swPair (b : Bool) : Fin 9 → Finset (Fin 5) × Finset (Fin 5) := ![
  ({bit b, 2, 3}, {0, 1, 2, 3}), ({bit b, 2, 4}, {0, 1, 2, 4}), ({bit b, 3, 4}, {0, 1, 3, 4}),
  ({bit b, 2}, {0, 1, 2}), ({bit b, 3}, {0, 1, 3}), ({0, 1}, {0, 1, 4}),
  ({2, 3}, {bit !b, 2, 3}), ({2, 4}, {bit !b, 2, 4}), ({3, 4}, {bit !b, 3, 4})]

/-- The two triangles of the clause `j`. -/
private def clauseTri (j : ℕ) : Fin 2 → Finset Vertex :=
  ![{hub 0, hub 1, cls j 0}, {hub 0, cls j 0, cls j 1}]

/-- The larger face of a pair, where `a x` is the value of the variable `x`. -/
private def Cell.top (lit : ℕ → ℕ × Bool) (a : ℕ → Bool) : Cell → Finset Vertex
  | .switch x k => (swPair (a x) k).2.image (sw x)
  | .clause j k => clauseTri j k
  | .valve c q k => (tri k).image (lab lit c q)

private theorem swPair_covers : ∀ b, ∀ T ∈ tets, ∃ k, T.toFinset = (swPair b k).2 := by
  decide +kernel

private theorem swPair_top : ∀ b k, ∃ T ∈ tets, (swPair b k).2 ⊆ T.toFinset := by decide +kernel

private theorem clauseTri_card (j : ℕ) (k : Fin 2) : (clauseTri j k).card = 3 := by
  fin_cases k <;> simp [clauseTri]

private theorem cls_mem (j : ℕ) (k : Fin 2) : cls j 0 ∈ clauseTri j k := by
  fin_cases k <;> simp [clauseTri]

private theorem eq_of_cls_mem {j j' : ℕ} {v k : Fin 2} (h : cls j v ∈ clauseTri j' k) :
    j = j' := by
  revert h
  fin_cases k <;> simp +contextual [clauseTri, or_imp]

private theorem toFinset_map {A B : Type} [DecidableEq A] [DecidableEq B] (f : A → B)
    (l : List A) : (l.map f).toFinset = l.toFinset.image f := by
  ext; simp

/-- The faces of the complex are the sets contained in the larger face of a pair that occurs in
the complex. -/
private theorem mem_facets {m : ℕ} {lit : ℕ → ℕ × Bool} (a : ℕ → Bool) {u : Finset Vertex} :
    (∃ f ∈ facets m lit, u ⊆ f.toFinset) ↔ ∃ i : Cell, i.present m lit ∧ u ⊆ i.top lit a := by
  simp only [facets, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨f, ((⟨p, hp, t, ht, rfl⟩ | ⟨j, hj, hf⟩) | ⟨p, hp, b, -, q, hq, k, rfl⟩) |
      ⟨q, hq, k, rfl⟩, hu⟩
    · obtain ⟨k, hk⟩ := swPair_covers (a (lit p).1) t ht
      refine ⟨.switch (lit p).1 k, ⟨p, hp, rfl⟩, ?_⟩
      rwa [Cell.top, ← hk, ← toFinset_map]
    · rcases List.mem_pair.mp hf with rfl | rfl
      · exact ⟨.clause j 0, hj, by simpa [Cell.top, clauseTri] using hu⟩
      · exact ⟨.clause j 1, hj, by simpa [Cell.top, clauseTri] using hu⟩
    · refine ⟨.valve (some ((lit p).1, b)) q k, ⟨⟨p, hp, rfl⟩, hq⟩, ?_⟩
      rwa [Cell.top, tri, ← toFinset_map]
    · refine ⟨.valve none q k, hq, ?_⟩
      rwa [Cell.top, tri, ← toFinset_map]
  · rintro ⟨x | ⟨j, k⟩ | ⟨_ | ⟨x, b⟩, q, k⟩, hi, hu⟩
    · obtain ⟨p, hp, rfl⟩ := hi
      obtain ⟨T, hT, hk⟩ := swPair_top (a (lit p).1) ‹_›
      refine ⟨_, .inl (.inl (.inl ⟨p, hp, T, hT, rfl⟩)), hu.trans ?_⟩
      rw [toFinset_map]
      exact Finset.image_subset_image hk
    · match k with
      | 0 => exact ⟨[hub 0, hub 1, cls j 0], .inl (.inl (.inr ⟨j, hi, by simp⟩)),
          by simpa [Cell.top, clauseTri] using hu⟩
      | 1 => exact ⟨[hub 0, cls j 0, cls j 1], .inl (.inl (.inr ⟨j, hi, by simp⟩)),
          by simpa [Cell.top, clauseTri] using hu⟩
    · refine ⟨_, .inr ⟨q, hi, k, rfl⟩, ?_⟩
      rwa [toFinset_map]
    · obtain ⟨⟨p, hp, rfl⟩, hq⟩ := hi
      refine ⟨_, .inl (.inr ⟨p, hp, b, by cases b <;> simp, q, hq, k, rfl⟩), ?_⟩
      rwa [toFinset_map]

/-- `K` contains the face with the vertices `u`. -/
private def Has (K : Family) (u : Finset Vertex) : Prop := u.image code ∈ K

private theorem has_complex {m : ℕ} {lit : ℕ → ℕ × Bool} {u : Finset Vertex} :
    Has (complex (output m lit)) u ↔ ∃ f ∈ facets m lit, u ⊆ f.toFinset := by
  simp only [Has, complex, output, Finset.mem_biUnion, List.mem_toFinset, List.map_map,
    Finset.mem_powerset, Function.comp_apply, exists_exists_and_eq_and, toFinset_map,
    Finset.mem_image, Finset.image_subset_image_iff code_injective]

private theorem output_vertices {m : ℕ} {lit : ℕ → ℕ × Bool} {u : Face}
    (hu : u ∈ complex (output m lit)) : ∃ w : Finset Vertex, w.image code = u := by
  simp only [complex, output, Finset.mem_biUnion, List.mem_toFinset, List.map_map,
    Finset.mem_powerset, List.mem_map, Function.comp_apply, exists_exists_and_eq_and] at hu
  obtain ⟨f, -, hu⟩ := hu
  obtain ⟨w, -, h⟩ := Finset.subset_image_iff.mp (toFinset_map code f ▸ hu)
  exact ⟨w, h⟩

/-! ### Without a satisfying assignment some triangles always remain -/

private theorem collapse_vertices {K L : Family}
    (hK : ∀ u ∈ K, ∃ w : Finset Vertex, w.image code = u) (h : ElementaryCollapse K L) :
    ∃ s t, s ⊂ t ∧ Has K t ∧ (∀ u, Has K u → s ⊆ u → u ⊆ t) ∧
      ∀ u, Has L u ↔ Has K u ∧ ¬ s ⊆ u := by
  obtain ⟨s, t, -, hs, ht, hst, hu, rfl⟩ := collapse_iff.mp h
  obtain ⟨s, rfl⟩ := hK s hs
  obtain ⟨t, rfl⟩ := hK t ht
  have sub : ∀ u w : Finset Vertex, u.image code ⊆ w.image code ↔ u ⊆ w := fun _ _ =>
    Finset.image_subset_image_iff code_injective
  refine ⟨s, t, ⟨(sub _ _).mp hst.1, fun h => hst.2 ((sub _ _).mpr h)⟩, ht,
    fun u hK hsu => (sub _ _).mp (hu _ hK ((sub _ _).mpr hsu)), fun u => ?_⟩
  simp only [Has, Finset.mem_filter, sub]

/-- Some triangle of the switch still contains the edge of the literal. -/
private def Held (K : Family) (l : ℕ × Bool) : Prop :=
  ∃ d : Finset (Fin 5), d.card = 3 ∧ {bit l.2, 4} ⊆ d ∧ Has K (d.image (sw l.1))

/-- The invariant of a collapse. `K` is a subcomplex of the constructed complex. Every switch still
has a disc bounded by the cycle `234`. The last line remains, and so do the lines of held literals
and the clauses with only held literals. -/
private structure Blocked (m : ℕ) (lit : ℕ → ℕ × Bool) (K : Family) : Prop where
  sub : ∀ u ∈ K, ∃ w : Finset Vertex, w.image code = u ∧ ∃ f ∈ facets m lit, w ⊆ f.toFinset
  closed : ∀ u w, Has K u → w ⊆ u → Has K w
  disc : ∀ p < 3 * m, ∃ D ∈ discs, ∀ d ∈ D, Has K (d.image (sw (lit p).1))
  clause : ∀ j < m, (∀ r < 3, Held K (lit (3 * j + r))) → ∀ k, Has K (clauseTri j k)
  valve : ∀ c q k, Cell.present m lit (.valve c q k) → (∀ l, c = some l → Held K l) →
    Has K ((tri k).image (lab lit c q))

namespace Blocked

variable {m : ℕ} {lit : ℕ → ℕ × Bool} {K L : Family}

/-- The discs keep at least one literal of each variable held, so an unsatisfiable formula has a
clause with only held literals. -/
private theorem alive (I : Blocked m lit K)
    (hn : ∀ a : ℕ → Bool, ∃ j < m, ∀ r < 3, a (lit (3 * j + r)).1 ≠ (lit (3 * j + r)).2) :
    ∃ j < m, ∀ r < 3, Held K (lit (3 * j + r)) := by
  classical
  obtain ⟨j, hj, h⟩ := hn fun x => decide ¬ Held K (x, true)
  refine ⟨j, hj, fun r hr => ?_⟩
  have := h r hr
  generalize hl : lit (3 * j + r) = l at this
  obtain ⟨x, _ | _⟩ := l
  · have hx : ¬ Held K (x, true) := by simpa using this
    obtain ⟨D, hD, hK⟩ := I.disc (3 * j + r) (by omega)
    rw [hl] at hK
    rcases disc_blocks D hD with ⟨d, hd, hs⟩ | ⟨d, hd, hs⟩
    · exact ⟨d, (disc_size D hD d hd).1, hs, hK d hd⟩
    · exact absurd ⟨d, (disc_size D hD d hd).1, hs, hK d hd⟩ hx
  · simpa using this

/-- A triangle with a vertex outside the switches lies in no larger face. -/
private theorem maximal (I : Blocked m lit K) {T u : Finset Vertex} (hT : T.card = 3) {w : Vertex}
    (hw : w ∈ T) (hs : ∀ x v, w ≠ sw x v) (hu : Has K u) (hTu : T ⊆ u) : u ⊆ T := by
  obtain ⟨u', he, hf⟩ := I.sub _ hu
  obtain rfl := Finset.image_injective code_injective he
  obtain ⟨i, -, hi⟩ := (mem_facets fun _ => false).mp hf
  have hc : (i.top lit fun _ => false).card ≤ 3 := by
    rcases i with ⟨x, k⟩ | ⟨j, k⟩ | ⟨c, q, k⟩
    · obtain ⟨v, -, h⟩ := Finset.mem_image.mp (hi (hTu hw))
      exact absurd h.symm (hs x v)
    · exact (clauseTri_card j k).le
    · exact Finset.card_image_le.trans (valve_shape k).2.2.2.2.le
  exact hi.trans (Finset.eq_of_subset_of_card_le (hTu.trans hi) (hT ▸ hc)).symm.subset

/-- A remaining face with at least three vertices of a switch lies in one of its tetrahedra. -/
private theorem switch_top (I : Blocked m lit K) {x : ℕ} {d : Finset (Fin 5)} (hd : d.card = 3)
    {t : Finset Vertex} (ht : Has K t) (h : d.image (sw x) ⊆ t) :
    ∃ T ∈ tets, t ⊆ T.toFinset.image (sw x) := by
  obtain ⟨t', he, hf⟩ := I.sub _ ht
  obtain rfl := Finset.image_injective code_injective he
  obtain ⟨i, -, hi⟩ := (mem_facets fun _ => false).mp hf
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (hd ▸ three_pos)
  have hvi := hi (h (Finset.mem_image_of_mem _ hv))
  rcases i with ⟨y, k⟩ | ⟨j, k⟩ | ⟨c, q, k⟩
  · obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hvi
    obtain ⟨rfl, -⟩ := Vertex.sw.inj hw
    obtain ⟨T, hT, hs⟩ := swPair_top false k
    exact ⟨T, hT, hi.trans (Finset.image_subset_image hs)⟩
  · fin_cases k <;> simp [Cell.top, clauseTri] at hvi
  · obtain ⟨p, hp⟩ := valve_inner k
    have hc : (d.image (sw x)).card = 3 := by
      rw [Finset.card_image_of_injective _ fun _ _ h => (Vertex.sw.inj h).2, hd]
    have he := Finset.eq_of_subset_of_card_le (h.trans hi)
      (Finset.card_image_le.trans ((valve_shape k).2.2.2.2.trans hc.symm).le)
    have hm : mid c q p ∈ d.image (sw x) := he ▸ mid_mem hp
    simp at hm

/-- Suppose that some clause has only held literals. Let `T` be a triangle of a valve on the last
line or on the line of a held literal. Then each edge of `T` lies in a remaining face that is not
contained in `T`. -/
private theorem valve_edges (I : Blocked m lit K)
    (hj : ∃ j < m, ∀ r < 3, Held K (lit (3 * j + r))) {c : Signal} {q : ℕ} {k : Fin 21}
    (hp : Cell.present m lit (.valve c q k)) (hc : ∀ l, c = some l → Held K l) {v : Vertex}
    (hv : v ∈ (tri k).image (lab lit c q)) : ∃ u, Has K u ∧
      ((tri k).image (lab lit c q)).erase v ⊆ u ∧ ¬ u ⊆ (tri k).image (lab lit c q) := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  rw [← Finset.image_erase lab_injective]
  rcases valve_guard k w hw with h | ⟨k', hs, hn⟩
  · suffices ∃ u, Has K u ∧ inlet c q 0 ∈ u ∧ inlet c q 1 ∈ u ∧ ∃ w ∈ u, ∀ v, w ≠ lab lit c q v by
      obtain ⟨u, hu, h0, h1, w, hw, hn⟩ := this
      refine ⟨u, hu, ?_, fun hsub => ?_⟩
      · rw [h]
        simpa [Finset.insert_subset_iff, lab] using ⟨h0, h1⟩
      · obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (hsub hw)
        exact hn v hv.symm
    rcases q with _ | q
    · rcases c with _ | ⟨x, b⟩
      · obtain ⟨j, hjm, hl⟩ := hj
        refine ⟨_, I.clause j hjm hl 0, by simp [clauseTri, inlet], by simp [clauseTri, inlet],
          cls j 0, cls_mem j 0, fun v hv => ?_⟩
        obtain ⟨l, hl, -⟩ := cls_eq_lab hv
        cases hl
      · obtain ⟨d, hd, hs, hK⟩ := hc _ rfl
        obtain ⟨z, hz, hzn⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show ({bit b, 4} : Finset (Fin 5)).card < d.card from
            Finset.card_le_two.trans_lt (by omega))
        have hs' := Finset.insert_subset_iff.mp hs
        refine ⟨_, hK, Finset.mem_image_of_mem _ hs'.1,
          Finset.mem_image_of_mem _ (Finset.singleton_subset_iff.mp hs'.2),
          _, Finset.mem_image_of_mem _ hz, fun v hv => hzn ?_⟩
        rcases sw_eq_lab hv with ⟨b', he, -, h⟩ | ⟨he, -⟩ <;> cases he
        simpa using h
    · obtain ⟨k', hk'⟩ := valve_outlets.1
      obtain ⟨h7, h8⟩ := Finset.insert_subset_iff.mp hk'
      obtain ⟨p, hpk⟩ := valve_inner k'
      have hp' : Cell.present m lit (.valve c q k') := by
        rcases c with _ | ⟨x, b⟩
        · exact Nat.lt_of_succ_lt hp
        · exact ⟨hp.1, Nat.lt_of_succ_lt hp.2⟩
      refine ⟨_, I.valve c q k' hp' hc, Finset.mem_image_of_mem (lab lit c q) h7,
        Finset.mem_image_of_mem (lab lit c q) (Finset.singleton_subset_iff.mp h8),
        _, mid_mem hpk, fun v hv => ?_⟩
      have := (mid_eq_lab hv).2
      omega
  · refine ⟨_, I.valve c q k' ?_ hc, Finset.image_subset_image hs,
      fun h => hn ((Finset.image_subset_image_iff lab_injective).mp h)⟩
    rcases c with _ | ⟨x, b⟩ <;> exact hp

/-- The side of a clause that belongs to a held literal lies in a remaining face with an inner
vertex of a valve. -/
private theorem side_face (I : Blocked m lit K) {q : ℕ} (hq : q < 3 * m) (hl : Held K (lit q)) :
    ∃ u, Has K u ∧ side q 0 ∈ u ∧ side q 1 ∈ u ∧ ∃ c q' p, mid c q' p ∈ u := by
  obtain ⟨k, hk⟩ := valve_outlets.2
  obtain ⟨p, hp⟩ := valve_inner k
  have hk := Finset.insert_subset_iff.mp hk
  have he : outlet lit (some (lit q)) q = side q := ite_eq_left rfl
  exact ⟨_, I.valve (some (lit q)) q k ⟨⟨q, hq, rfl⟩, hq⟩ (by rintro l ⟨⟩; exact hl),
    he ▸ Finset.mem_image_of_mem (lab lit _ q) hk.1,
    he ▸ Finset.mem_image_of_mem (lab lit _ q) (Finset.singleton_subset_iff.mp hk.2),
    _, _, p, mid_mem hp⟩

private theorem side_three (j : ℕ) : side (3 * j + 0) = ![hub 1, cls j 0] ∧
    side (3 * j + 1) = ![cls j 0, cls j 1] ∧ side (3 * j + 2) = ![hub 0, cls j 1] := by
  refine ⟨?_, ?_, ?_⟩
  · simp [side]
  · simp [side, Nat.add_mod, show (3 * j + 1) / 3 = j by omega]
  · simp [side, Nat.add_mod, show (3 * j + 2) / 3 = j by omega]

/-- Suppose that all three literals of a clause are held, and let `T` be one of its two triangles.
Then each edge of `T` lies in a remaining face that is not contained in `T`. -/
private theorem clause_edges (I : Blocked m lit K) {j : ℕ} (hj : j < m)
    (hl : ∀ r < 3, Held K (lit (3 * j + r))) (k : Fin 2) {v : Vertex} (hv : v ∈ clauseTri j k) :
    ∃ u, Has K u ∧ (clauseTri j k).erase v ⊆ u ∧ ¬ u ⊆ clauseTri j k := by
  have side_edge : ∀ r < 3, ∃ u, Has K u ∧ side (3 * j + r) 0 ∈ u ∧ side (3 * j + r) 1 ∈ u ∧
      ¬ u ⊆ clauseTri j k := by
    intro r hr
    obtain ⟨u, hu, h0, h1, c, q, p, hm⟩ := I.side_face (show 3 * j + r < 3 * m by omega) (hl r hr)
    refine ⟨u, hu, h0, h1, fun h => ?_⟩
    have := h hm
    fin_cases k <;> simp [clauseTri] at this
  obtain ⟨e0, e1, e2⟩ := side_three j
  simp only [← Finset.subset_insert_iff]
  match k with
  | 0 =>
    obtain rfl | rfl | rfl : v = hub 0 ∨ v = hub 1 ∨ v = cls j 0 := by simpa [clauseTri] using hv
    · obtain ⟨u, hu, h0, h1, hn⟩ := side_edge 0 (by omega)
      rw [e0] at h0 h1
      exact ⟨u, hu, by simp_all [clauseTri, Finset.insert_subset_iff], hn⟩
    · exact ⟨_, I.clause j hj hl 1, by simp [clauseTri, Finset.insert_subset_iff],
        by simp [clauseTri, Finset.insert_subset_iff]⟩
    · refine ⟨_, I.valve none 0 0 (show 0 < 9 * m by omega) (by simp), ?_, fun h => ?_⟩
      · have h0 := Finset.mem_image_of_mem (lab lit none 0) (show 0 ∈ tri 0 by decide)
        have h1 := Finset.mem_image_of_mem (lab lit none 0) (show 1 ∈ tri 0 by decide)
        exact Finset.insert_subset (Finset.mem_insert_of_mem h0)
          (Finset.insert_subset (Finset.mem_insert_of_mem h1) (by simp))
      · simpa [clauseTri] using h (mid_mem (show inner 0 ∈ tri 0 by decide))
  | 1 =>
    obtain rfl | rfl | rfl : v = hub 0 ∨ v = cls j 0 ∨ v = cls j 1 := by
      simpa [clauseTri] using hv
    · obtain ⟨u, hu, h0, h1, hn⟩ := side_edge 1 (by omega)
      rw [e1] at h0 h1
      exact ⟨u, hu, by simp_all [clauseTri, Finset.insert_subset_iff], hn⟩
    · obtain ⟨u, hu, h0, h1, hn⟩ := side_edge 2 (by omega)
      rw [e2] at h0 h1
      exact ⟨u, hu, by simp_all [clauseTri, Finset.insert_subset_iff], hn⟩
    · exact ⟨_, I.clause j hj hl 0, by simp [clauseTri, Finset.insert_subset_iff],
        by simp [clauseTri, Finset.insert_subset_iff]⟩

/-- Let `T` be a remaining triangle with a vertex outside the switches, so that `T` is a maximal
face. If each edge of `T` lies in a remaining face that is not contained in `T`, then no collapse
starts at a face contained in `T`. -/
private theorem avoids (I : Blocked m lit K) {s t : Finset Vertex} (hst : s ⊂ t) (ht : Has K t)
    (hu : ∀ u, Has K u → s ⊆ u → u ⊆ t) {T : Finset Vertex} (hT : T.card = 3) (hK : Has K T)
    {w : Vertex} (hw : w ∈ T) (hs : ∀ x v, w ≠ sw x v)
    (he : ∀ v ∈ T, ∃ u, Has K u ∧ T.erase v ⊆ u ∧ ¬ u ⊆ T) : ¬ s ⊆ T := by
  intro hsT
  have h := I.maximal hT hw hs ht (hu T hK hsT)
  obtain ⟨v, hv, hvs⟩ := Finset.exists_of_ssubset (hst.trans_subset h)
  obtain ⟨u, huK, hsub, hn⟩ := he v hv
  exact hn ((hu u huK ((Finset.subset_erase.mpr ⟨hsT, hvs⟩).trans hsub)).trans h)

/-- If a disc remains in a switch, then a disc still remains in it after a collapse that does not
start at one of the edges `23`, `24`, `34` of this switch or at one of their ends. -/
private theorem disc_remains (I : Blocked m lit K) {s t : Finset Vertex} (hst : s ⊂ t)
    (ht : Has K t) (hu : ∀ u, Has K u → s ⊆ u → u ⊆ t) {x : ℕ}
    (hs : ∀ q, ¬ s ⊆ {lock x q 0, lock x q 1}) {D : List (Finset (Fin 5))} (hD : D ∈ discs)
    (hK : ∀ d ∈ D, Has K (d.image (sw x))) :
    ∃ E ∈ discs, ∀ d ∈ E, Has K (d.image (sw x)) ∧ ¬ s ⊆ d.image (sw x) := by
  have sub : ∀ u w : Finset (Fin 5), u.image (sw x) ⊆ w.image (sw x) ↔ u ⊆ w := fun _ _ =>
    Finset.image_subset_image_iff fun _ _ h => (Vertex.sw.inj h).2
  by_cases hd : ∃ d ∈ D, s ⊆ d.image (sw x)
  · obtain ⟨d, hdD, hsd⟩ := hd
    have hd3 := (disc_size D hD d hdD).1
    obtain ⟨T, hT, htT⟩ := I.switch_top hd3 ht (hu _ (hK d hdD) hsd)
    obtain ⟨s, hs', rfl⟩ := Finset.subset_image_iff.mp hsd
    obtain ⟨t, ht', rfl⟩ := Finset.subset_image_iff.mp htT
    have hst' : s ⊂ t := ⟨(sub _ _).mp hst.1, fun h => hst.2 ((sub _ _).mpr h)⟩
    have hu' : ∀ d ∈ D, s ⊆ d → d ⊆ t :=
      fun d hd h => (sub _ _).mp (hu _ (hK d hd) ((sub _ _).mpr h))
    have hl : ¬ Locked s := by
      rintro (h | h | h)
      · exact hs 0 (by simpa [lock] using (sub _ _).mpr h)
      · exact hs 1 (by simpa [lock] using (sub _ _).mpr h)
      · exact hs 2 (by simpa [lock] using (sub _ _).mpr h)
    have hdt : d ⊂ t := by
      refine (hu' d hdD hs').ssubset_of_ne ?_
      rintro rfl
      obtain ⟨e, he, hse, hne⟩ := disc_guard D hD d hdD s (Finset.mem_powerset.mpr hs') hl hst'.ne
      exact hne (Finset.eq_of_subset_of_card_le (hu' e he hse)
        (hd3.trans (disc_size D hD e he).1.symm).le)
    obtain rfl : t = T.toFinset := by
      refine Finset.eq_of_subset_of_card_le ht' ?_
      have := Finset.card_lt_card hdt
      have := (show ∀ T ∈ tets, T.toFinset.card ≤ 4 by decide) T hT
      omega
    obtain ⟨E, hE, h⟩ := disc_step D hD T hT s (Finset.mem_powerset.mpr hst'.1) hl hst'.ne hu'
    refine ⟨E, hE, fun d hd => ⟨?_, fun h' => (h d hd).1 ((sub _ _).mp h')⟩⟩
    rcases (h d hd).2 with h | h
    · exact hK d h
    · exact I.closed _ _ ht ((sub _ _).mpr h)
  · exact ⟨D, hD, fun d hd' => ⟨hK d hd', fun h => hd ⟨d, hd', h⟩⟩⟩

/-- For an unsatisfiable formula every elementary collapse keeps the invariant. -/
private theorem step (I : Blocked m lit K)
    (hn : ∀ a : ℕ → Bool, ∃ j < m, ∀ r < 3, a (lit (3 * j + r)).1 ≠ (lit (3 * j + r)).2)
    (h : ElementaryCollapse K L) : Blocked m lit L := by
  obtain ⟨s, t, hst, ht, hu, hL⟩ :=
    collapse_vertices (fun u hu => (I.sub u hu).imp fun _ h => h.1) h
  have alive := I.alive hn
  have held : ∀ l, Held L l → Held K l := fun l ⟨d, h1, h2, h3⟩ => ⟨d, h1, h2, ((hL _).mp h3).1⟩
  have valves : ∀ c q k, Cell.present m lit (.valve c q k) → (∀ l, c = some l → Held K l) →
      ¬ s ⊆ (tri k).image (lab lit c q) := by
    intro c q k hp hc
    obtain ⟨p, hpk⟩ := valve_inner k
    refine I.avoids hst ht hu ?_ (I.valve c q k hp hc) (mid_mem hpk) (by simp)
      fun v hv => I.valve_edges alive hp hc hv
    rw [Finset.card_image_of_injective _ lab_injective, (valve_shape k).2.2.2.2]
  refine ⟨?_, fun u w hu' hw => ?_, fun p hp => ?_, fun j hj hl k => ?_, fun c q k hp hc => ?_⟩
  · obtain ⟨_, _, rfl⟩ := h
    exact fun u hu => I.sub u (Finset.mem_filter.mp hu).1
  · obtain ⟨huK, hsu⟩ := (hL u).mp hu'
    exact (hL w).mpr ⟨I.closed u w huK hw, fun h => hsu (h.trans hw)⟩
  · obtain ⟨D, hD, hK⟩ := I.disc p hp
    have hs : ∀ q, ¬ s ⊆ {lock (lit p).1 q 0, lock (lit p).1 q 1} := by
      intro q h
      obtain ⟨k, hk⟩ := valve_outlets.2
      have hk := Finset.insert_subset_iff.mp hk
      have he : outlet lit none (3 * p + q % 3) = lock (lit p).1 q := by
        simp [outlet, lock, show (3 * p + q % 3) / 3 = p by omega]
      refine valves none (3 * p + q % 3) k (show _ < 9 * m by omega) (by simp)
        (h.trans (Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)))
      · exact he ▸ Finset.mem_image_of_mem (lab lit none _) hk.1
      · exact he ▸ Finset.mem_image_of_mem (lab lit none _) (Finset.singleton_subset_iff.mp hk.2)
    obtain ⟨E, hE, h⟩ := I.disc_remains hst ht hu hs hD hK
    exact ⟨E, hE, fun d hd => (hL _).mpr (h d hd)⟩
  · have hl' := fun r hr => held _ (hl r hr)
    exact (hL _).mpr ⟨I.clause j hj hl' k, I.avoids hst ht hu (clauseTri_card j k)
      (I.clause j hj hl' k) (cls_mem j k) (by simp) fun v hv => I.clause_edges hj hl' k hv⟩
  · have hc' := fun l h => held l (hc l h)
    exact (hL _).mpr ⟨I.valve c q k hp hc', valves c q k hp hc'⟩

end Blocked

private theorem satisfiable_of_collapses {m : ℕ} {lit : ℕ → ℕ × Bool} {L : Family}
    (hL : Collapses (complex (output m lit)) L) (ht : topCard L ≤ 2) :
    ∃ a : ℕ → Bool, ∀ j < m, ∃ r < 3, a (lit (3 * j + r)).1 = (lit (3 * j + r)).2 := by
  by_contra! hn
  have start : Blocked m lit (complex (output m lit)) := by
    have cell : ∀ i : Cell, i.present m lit → ∀ u ⊆ i.top lit fun _ => false,
        Has (complex (output m lit)) u :=
      fun i h u hu => has_complex.mpr ((mem_facets _).mpr ⟨i, h, hu⟩)
    refine ⟨fun u hu => ?_, fun u w hu hw => ?_,
      fun p hp => ⟨_, List.mem_cons_self, fun d hd => ?_⟩,
      fun j hj _ k => cell (.clause j k) hj _ subset_rfl,
      fun c q k hp _ => cell (.valve c q k) hp _ subset_rfl⟩
    · obtain ⟨w, rfl⟩ := output_vertices hu
      exact ⟨w, rfl, has_complex.mp hu⟩
    · obtain ⟨f, hf, h⟩ := has_complex.mp hu
      exact has_complex.mpr ⟨f, hf, hw.trans h⟩
    · obtain ⟨T, hT, hd⟩ := (disc_size _ List.mem_cons_self d hd).2
      obtain ⟨k, hk⟩ := swPair_covers false T hT
      exact cell (.switch _ k) ⟨p, hp, rfl⟩ _ (Finset.image_subset_image (hk ▸ hd))
  have I : Blocked m lit L := by
    clear ht
    induction hL with
    | refl => exact start
    | tail _ h ih => exact ih.step hn h
  obtain ⟨j, hj, hl⟩ := I.alive hn
  have := (Finset.le_sup (f := Finset.card) (I.clause j hj hl 0)).trans ht
  rw [Finset.card_image_of_injective _ code_injective, clauseTri_card] at this
  omega

/-! ### A satisfying assignment gives a collapse -/

/-- The edges at which the triangles of a clause are removed when its literal `r` is true. -/
private def clauseEdge (j : ℕ) : Fin 3 → Fin 2 → Finset Vertex := ![
  ![{hub 1, cls j 0}, {hub 0, cls j 0}],
  ![{hub 0, cls j 0}, {cls j 0, cls j 1}],
  ![{hub 0, cls j 0}, {hub 0, cls j 1}]]

namespace Cell

variable {m : ℕ} {lit : ℕ → ℕ × Bool} {a : ℕ → Bool} {r : ℕ → Fin 3}

/-- The smaller face of a pair, where the literal `r j` of the clause `j` is true. -/
private def low (lit : ℕ → ℕ × Bool) (a : ℕ → Bool) (r : ℕ → Fin 3) : Cell → Finset Vertex
  | .switch x k => (swPair (a x) k).1.image (sw x)
  | .clause j k => clauseEdge j (r j) k
  | .valve c q k => (edge k).image (lab lit c q)

/-- The order of removal: the first part of each switch, the lines of the true literals, the
clauses, the last line, the rest of the switches, the lines of the false literals. -/
private def rank (a : ℕ → Bool) (r : ℕ → Fin 3) : Cell → ℕ ×ₗ ℕ
  | .switch _ k => toLex (if k < 6 then 0 else 4, k)
  | .clause j k => toLex (2, if r j = 0 then k else 1 - k)
  | .valve none q k => toLex (3, 21 * q + k)
  | .valve (some (x, b)) q k => toLex (if a x = b then 1 else 5, 21 * q + k)

private theorem swPair_shape :
    ∀ b k, (swPair b k).1 ⊂ (swPair b k).2 ∧ 2 ≤ (swPair b k).1.card := by decide +kernel

private theorem swPair_order : ∀ b k k', (swPair b k).1 ⊆ (swPair b k').2 → k' ≤ k := by
  decide +kernel

private theorem swPair_first : ∀ b k, bit b ∈ (swPair b k).2 → k < 6 := by decide +kernel

private theorem swPair_literal : ∀ b k b', ¬ (swPair b k).1 ⊆ {bit b', 4} := by decide +kernel

private theorem swPair_last : ∀ b k, (∀ v ∈ (swPair b k).1, v ≠ 0 ∧ v ≠ 1) → ¬ k < 6 := by
  decide +kernel

private theorem swPair_all : ∀ b, ∀ T ∈ tets, ∀ u ∈ T.toFinset.powerset, 3 ≤ u.card →
    ∃ k, u = (swPair b k).2 ∨ u = (swPair b k).1 := by decide +kernel

private theorem low_top (i : Cell) : i.low lit a r ⊂ i.top lit a ∧ 2 ≤ (i.low lit a r).card := by
  have image {A : Type} [DecidableEq A] {f : A → Vertex} (hf : Function.Injective f)
      {s t : Finset A} (h : s ⊂ t) (hs : 2 ≤ s.card) :
      s.image f ⊂ t.image f ∧ 2 ≤ (s.image f).card :=
    ⟨(Finset.image_ssubset_image hf).mpr h, by rwa [Finset.card_image_of_injective _ hf]⟩
  rcases i with ⟨x, k⟩ | ⟨j, k⟩ | ⟨c, q, k⟩
  · exact image (fun _ _ h => (Vertex.sw.inj h).2) (swPair_shape _ _).1 (swPair_shape _ _).2
  · simp only [low, clauseEdge, top, clauseTri]
    generalize r j = s
    fin_cases s <;> fin_cases k <;> simp [Finset.ssubset_def, Finset.insert_subset_iff]
  · exact image lab_injective (valve_shape k).2.2.2.1 (valve_shape k).2.2.1.ge

/-- A set with at least three vertices is a face of the complex if and only if it belongs to a pair
that occurs in the complex. -/
private theorem large {u : Finset Vertex} (hu : 3 ≤ u.card) :
    (∃ f ∈ facets m lit, u ⊆ f.toFinset) ↔
      ∃ i : Cell, i.present m lit ∧ (u = i.top lit a ∨ u = i.low lit a r) := by
  rw [mem_facets a]
  constructor
  · rintro ⟨i, hi, hs⟩
    have full : (i.top lit a).card ≤ 3 → ∃ i : Cell, i.present m lit ∧
        (u = i.top lit a ∨ u = i.low lit a r) :=
      fun h => ⟨i, hi, .inl (Finset.eq_of_subset_of_card_le hs (h.trans hu))⟩
    rcases i with ⟨x, k⟩ | ⟨j, k⟩ | ⟨c, q, k⟩
    · obtain ⟨T, hT, hk⟩ := swPair_top (a x) k
      obtain ⟨u, hu', rfl⟩ := Finset.subset_image_iff.mp hs
      obtain ⟨k', h⟩ := swPair_all (a x) T hT u (Finset.mem_powerset.mpr (hu'.trans hk))
        (hu.trans Finset.card_image_le)
      exact ⟨.switch x k', hi, h.imp (congrArg _) (congrArg _)⟩
    · exact full (clauseTri_card j k).le
    · exact full (Finset.card_image_le.trans (valve_shape k).2.2.2.2.le)
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact ⟨i, hi, subset_rfl⟩
    · exact ⟨i, hi, (low_top i).1.1⟩

private theorem switch_order {x : ℕ} {k : Fin 9} {i : Cell}
    (h : (Cell.switch x k).low lit a r ⊆ i.top lit a) :
    i = .switch x k ∨ i.rank a r < (Cell.switch x k).rank a r := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (two_pos.trans_le (swPair_shape (a x) k).2)
  have hm := h (Finset.mem_image_of_mem _ hv)
  rcases i with ⟨y, k'⟩ | ⟨j, k'⟩ | ⟨c, q, k'⟩
  · obtain ⟨w, -, he⟩ := Finset.mem_image.mp hm
    obtain ⟨rfl, -⟩ := Vertex.sw.inj he
    have hk := swPair_order (a y) k k' ((Finset.image_subset_image_iff
      fun _ _ h => (Vertex.sw.inj h).2).mp h)
    rcases hk.eq_or_lt with rfl | hk
    · exact .inl rfl
    · refine .inr ?_
      simp only [rank, Prod.Lex.toLex_lt_toLex]
      split_ifs <;> omega
  · fin_cases k' <;> simp [top, clauseTri] at hm
  · have hl : ∀ v ∈ (swPair (a x) k).1, ∃ u, sw x v = lab lit c q u := fun v hv => by
      obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hv))
      exact ⟨u, hu.symm⟩
    obtain ⟨u, hu⟩ := hl v hv
    rcases sw_eq_lab hu with ⟨b, rfl, rfl, -⟩ | ⟨rfl, -⟩
    · refine absurd (fun w hw => ?_) (swPair_literal (a x) k b)
      obtain ⟨u, hu⟩ := hl w hw
      rcases sw_eq_lab hu with ⟨b', he, -, h⟩ | ⟨he, -⟩ <;> cases he
      simpa using h
    · have := swPair_last (a x) k fun w hw => by
        obtain ⟨u, hu⟩ := hl w hw
        rcases sw_eq_lab hu with ⟨b', he, -⟩ | ⟨-, h⟩
        · cases he
        · exact h
      exact .inr (by simp [rank, Prod.Lex.toLex_lt_toLex, this])

private theorem clause_order {j : ℕ} {k : Fin 2} {i : Cell}
    (hr : a (lit (3 * j + r j)).1 = (lit (3 * j + r j)).2)
    (h : (Cell.clause j k).low lit a r ⊆ i.top lit a) :
    i = .clause j k ∨ i.rank a r < (Cell.clause j k).rank a r := by
  have hv : ∃ v, cls j v ∈ (Cell.clause j k).low lit a r := by
    simp only [low, clauseEdge]
    generalize r j = s
    fin_cases s <;> fin_cases k <;> simp
  obtain ⟨v, hv⟩ := hv
  rcases i with ⟨x, k'⟩ | ⟨j', k'⟩ | ⟨c, q, k'⟩
  · simpa [top] using h hv
  · obtain rfl := eq_of_cls_mem (h hv)
    simp only [low, clauseEdge, top, clauseTri, rank, Prod.Lex.toLex_lt_toLex] at h ⊢
    generalize r j = s at h ⊢
    fin_cases s <;> fin_cases k <;> fin_cases k' <;> simp [Finset.insert_subset_iff] at h ⊢
  · have on : ∀ w ∈ (Cell.clause j k).low lit a r, ∃ u, w = lab lit c q u := fun w hw => by
      obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (h hw)
      exact ⟨u, hu.symm⟩
    obtain ⟨u, hu⟩ := on _ hv
    obtain ⟨l, rfl, rfl, hq, -⟩ := cls_eq_lab hu
    have hubs : ∀ v : Fin 2, hub v ∈ (Cell.clause j k).low lit a r →
        q % 3 = if v = 0 then 2 else 0 := by
      intro v hv
      obtain ⟨u, hu⟩ := on _ hv
      rcases hub_eq_lab hu with ⟨h, -⟩ | ⟨-, -, -, h⟩
      · cases h
      · exact h
    have clss : ∀ v : Fin 2, cls j v ∈ (Cell.clause j k).low lit a r →
        q % 3 ≠ if v = 0 then 2 else 0 := by
      intro v hv
      obtain ⟨u, hu⟩ := on _ hv
      obtain ⟨-, -, -, -, h⟩ := cls_eq_lab hu
      exact h
    obtain rfl : q = 3 * j + r j := by
      have h0 := hubs 0
      have h1 := hubs 1
      have h2 := clss 0
      have h3 := clss 1
      simp only [low, clauseEdge] at h0 h1 h2 h3
      generalize r j = s at h0 h1 h2 h3 ⊢
      fin_cases s <;> fin_cases k <;> simp at h0 h1 h2 h3 ⊢ <;> omega
    exact .inr (by simp [rank, Prod.Lex.toLex_lt_toLex, hr])

private theorem valve_order {c : Signal} {q : ℕ} {k : Fin 21} {i : Cell}
    (h : (Cell.valve c q k).low lit a r ⊆ i.top lit a) :
    i = .valve c q k ∨ i.rank a r < (Cell.valve c q k).rank a r := by
  have same : ∀ k', i = .valve c q k' →
      i = .valve c q k ∨ i.rank a r < (Cell.valve c q k).rank a r := by
    rintro k' rfl
    have hk := edge_order k k' ((Finset.image_subset_image_iff lab_injective).mp h)
    rcases hk.eq_or_lt with rfl | hk
    · exact .inl rfl
    · refine .inr ?_
      rcases c with _ | ⟨x, b⟩ <;> simp only [rank, Prod.Lex.toLex_lt_toLex, lt_irrefl, true_and,
        false_or] <;> omega
  by_cases hk : k = 0
  · subst hk
    have h0 : inlet c q 0 ∈ i.top lit a :=
      h (Finset.mem_image_of_mem (lab lit c q) (show 0 ∈ edge 0 by decide))
    have h1 : inlet c q 1 ∈ i.top lit a :=
      h (Finset.mem_image_of_mem (lab lit c q) (show 1 ∈ edge 0 by decide))
    rcases q with _ | q
    · rcases c with _ | ⟨x, b⟩
      · rcases i with ⟨x, k⟩ | ⟨j, k⟩ | ⟨c', q', k⟩
        · simp [top, inlet] at h0
        · exact .inr (by simp [rank, Prod.Lex.toLex_lt_toLex])
        · obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h0
          obtain ⟨w, -, hw⟩ := Finset.mem_image.mp h1
          rcases hub_eq_lab hu.symm with ⟨rfl, rfl⟩ | ⟨l, rfl, -, h2⟩
          · exact same k rfl
          · rcases hub_eq_lab hw.symm with ⟨h, -⟩ | ⟨-, -, -, h0⟩
            · cases h
            · simp_all
      · rcases i with ⟨y, k⟩ | ⟨j, k⟩ | ⟨c', q', k⟩
        · obtain ⟨v, hv, he⟩ := Finset.mem_image.mp h0
          obtain ⟨rfl, rfl⟩ := Vertex.sw.inj he
          refine .inr ?_
          by_cases hb : a y = b
          · subst hb
            simp [rank, Prod.Lex.toLex_lt_toLex, swPair_first _ _ hv]
          · simp only [rank, Prod.Lex.toLex_lt_toLex, hb, ↓reduceIte]
            left; split_ifs <;> omega
        · fin_cases k <;> simp [top, clauseTri, inlet] at h0
        · obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h0
          rcases sw_eq_lab hu.symm with ⟨b', rfl, rfl, hb⟩ | ⟨-, hb⟩
          · obtain rfl : b' = b := by revert hb; cases b <;> cases b' <;> decide
            exact same k rfl
          · exact absurd hb (by cases b <;> decide)
    · rcases i with ⟨x, k⟩ | ⟨j, k⟩ | ⟨c', q', k⟩
      · simp [top, inlet] at h0
      · fin_cases k <;> simp [top, clauseTri, inlet] at h0
      · obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h0
        obtain ⟨rfl, rfl | rfl⟩ := gate_eq_lab hu.symm
        · refine .inr ?_
          rcases c' with _ | ⟨x, b⟩ <;> simp only [rank, Prod.Lex.toLex_lt_toLex, lt_irrefl,
            true_and, false_or] <;> omega
        · exact same k rfl
  · obtain ⟨p, hp⟩ := edge_inner k hk
    have hm : mid c q p ∈ i.top lit a := h (Finset.mem_image.mpr ⟨_, hp, lab_inner p⟩)
    rcases i with ⟨x, k'⟩ | ⟨j, k'⟩ | ⟨c', q', k'⟩
    · simp [top] at hm
    · fin_cases k' <;> simp [top, clauseTri] at hm
    · obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hm
      obtain ⟨rfl, rfl⟩ := mid_eq_lab hu.symm
      exact same k' rfl

end Cell

private theorem collapses_of_satisfiable {m : ℕ} {lit : ℕ → ℕ × Bool}
    (h : ∃ a : ℕ → Bool, ∀ j < m, ∃ r < 3, a (lit (3 * j + r)).1 = (lit (3 * j + r)).2) :
    ∃ L, Collapses (complex (output m lit)) L ∧ topCard L ≤ 2 := by
  obtain ⟨a, ha⟩ := h
  have : ∀ j, ∃ r : Fin 3, j < m → a (lit (3 * j + r)).1 = (lit (3 * j + r)).2 := by
    intro j
    by_cases hj : j < m
    · obtain ⟨r, hr, h⟩ := ha j hj
      exact ⟨⟨r, hr⟩, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose r hr using this
  have sub : ∀ u w : Finset Vertex, u.image code ⊆ w.image code ↔ u ⊆ w := fun _ _ =>
    Finset.image_subset_image_iff code_injective
  refine collapses_of_pairs (Cell.rank a r) (fun i => (i.low lit a r).image code)
    (fun i => (i.top lit a).image code) (fun i => ?_) (fun i => ?_) _ {i | i.present m lit}
    (fun i hi j _ hij => ?_) (fun u hu w hw => ?_) (fun u hu => ?_)
  · have h := (Cell.low_top (lit := lit) (a := a) (r := r) i).1
    exact ⟨(sub _ _).mpr h.1, fun h' => h.2 ((sub _ _).mp h')⟩
  · rw [Finset.card_image_of_injective _ code_injective]
    exact (Cell.low_top i).2
  · have h := (sub _ _).mp hij
    rcases i with ⟨x, k⟩ | ⟨j', k⟩ | ⟨c, q, k⟩
    · exact Cell.switch_order h
    · exact Cell.clause_order (hr j' hi) h
    · exact Cell.valve_order h
  · simp only [complex, Finset.mem_biUnion, Finset.mem_powerset] at hu ⊢
    exact hu.imp fun _ h => ⟨h.1, hw.trans h.2⟩
  · constructor
    · intro h
      obtain ⟨w, rfl⟩ := output_vertices h
      rw [Finset.card_image_of_injective _ code_injective] at hu
      obtain ⟨i, hi, h⟩ := (Cell.large (a := a) (r := r) hu).mp (has_complex.mp h)
      exact ⟨i, hi, h.imp (congrArg _) (congrArg _)⟩
    · rintro ⟨i, hi, rfl | rfl⟩ <;> rw [Finset.card_image_of_injective _ code_injective] at hu
      · exact has_complex.mpr ((Cell.large (r := r) hu).mpr ⟨i, hi, .inl rfl⟩)
      · exact has_complex.mpr ((Cell.large hu).mpr ⟨i, hi, .inr rfl⟩)

/-! ### The reduction from monotone 3-SAT -/

private abbrev Clauses := List (List (ℕ × Bool))

/-- The literals in the order in which they are written, for clauses with three literals. -/
private def literal (φ : Clauses) (q : ℕ) : ℕ × Bool := (φ.getD (q / 3) []).getD (q % 3) (0, false)

private theorem literal_spec {φ : Clauses} (h3 : ∀ c ∈ φ, c.length = 3) (a : ℕ → Bool) :
    (∀ j < φ.length, ∃ r < 3, a (literal φ (3 * j + r)).1 = (literal φ (3 * j + r)).2) ↔
      ∀ c ∈ φ, ∃ l ∈ c, a l.1 = l.2 := by
  have get : ∀ j (hj : j < φ.length) r (hr : r < φ[j].length),
      literal φ (3 * j + r) = φ[j][r] := by
    intro j hj r hr
    have := h3 _ (List.getElem_mem hj)
    rw [literal, show (3 * j + r) / 3 = j by omega, show (3 * j + r) % 3 = r by omega,
      List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hr]
  constructor
  · intro h c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨r, hr, he⟩ := h j hj
    rw [get j hj r (by rwa [h3 _ hc])] at he
    exact ⟨_, List.getElem_mem _, he⟩
  · intro h j hj
    obtain ⟨l, hl, he⟩ := h _ (List.getElem_mem hj)
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
    exact ⟨r, by rwa [h3 _ (List.getElem_mem hj)] at hr, by rw [get j hj r hr]; exact he⟩

/-- A clause that is always true is added, so that the complex has a face with four vertices. -/
private def padded (i : MonotoneThreeSatInstance) : Clauses :=
  [(0, true), (0, false), (0, false)] :: i.2

/-- The test for well-formed instances of monotone 3-SAT. -/
private def wellFormedB (i : MonotoneThreeSatInstance) : Bool :=
  i.2.all fun c => decide (c.length = 3) && c.all (fun l => decide (l.1 < i.1)) &&
    (c.all (fun l => l.2) || c.all fun l => !l.2)

/-- Malformed instances go to the empty list, which is not a 3-dimensional complex. -/
private def reduce (i : MonotoneThreeSatInstance) : CollapseToOneComplexInstance :=
  if wellFormedB i then output (padded i).length (literal (padded i)) else []

private theorem wellFormedB_iff (i : MonotoneThreeSatInstance) :
    wellFormedB i = true ↔ MonotoneThreeSat.WellFormed i := by
  simp [wellFormedB, MonotoneThreeSat.WellFormed, and_assoc]

private theorem wellFormed_output {m : ℕ} {lit : ℕ → ℕ × Bool} (hm : 0 < m) :
    WellFormed (output m lit) := by
  have tet : ∀ t ∈ tets, t.Nodup ∧ t.length = 4 := by decide
  constructor
  · simp only [output, facets, List.mem_map, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_finRange, true_and]
    rintro _ ⟨f, ((⟨p, hp, t, ht, rfl⟩ | ⟨j, hj, hf⟩) | ⟨p, hp, b, -, q, hq, k, rfl⟩) |
      ⟨q, hq, k, rfl⟩, rfl⟩
    · rw [List.nodup_map_iff code_injective, List.nodup_map_iff fun _ _ h => (Vertex.sw.inj h).2]
      simp [tet t ht]
    · rw [List.nodup_map_iff code_injective]
      rcases List.mem_pair.mp hf with rfl | rfl <;> simp
    all_goals
      rw [List.nodup_map_iff code_injective, List.nodup_map_iff lab_injective]
      simp [(valve_shape k).1, (valve_shape k).2.1]
  · refine ⟨_, List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega),
        List.mem_map_of_mem (List.mem_cons_self)⟩)))), by simp⟩

private theorem reduce_correct (i : MonotoneThreeSatInstance) :
    (WellFormed (reduce i) ∧ CollapseToOneComplexFeasible (reduce i)) ↔
      MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSatFeasible i := by
  unfold reduce
  by_cases hw : wellFormedB i = true
  · have hw' := (wellFormedB_iff i).mp hw
    have h3 : ∀ c ∈ padded i, c.length = 3 := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      exacts [rfl, (hw' c hc).1]
    have h : CollapseToOneComplexFeasible (output (padded i).length (literal (padded i))) ↔
        ∃ a : ℕ → Bool, ∀ c ∈ padded i, ∃ l ∈ c, a l.1 = l.2 := by
      simp only [← literal_spec h3]
      exact ⟨fun ⟨L, hL, ht⟩ => satisfiable_of_collapses hL ht, collapses_of_satisfiable⟩
    simp only [hw, ↓reduceIte, hw', true_and, h,
      wellFormed_output (show 0 < (padded i).length from Nat.succ_pos _)]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨(List.range i.1).map a, by simp, fun c hc => ?_⟩
      obtain ⟨l, hl, h⟩ := ha c (List.mem_cons_of_mem _ hc)
      refine ⟨l, hl, ?_⟩
      have := (hw' c hc).2.1 l hl
      simpa [Cslib.Logic.LegacyPL.CNFLiteral.Satisfies, List.getD_eq_getElem?_getD, this] using h
    · rintro ⟨as, -, h⟩
      refine ⟨fun x => as.getD x false, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · cases h0 : as.getD 0 false <;> simp
      · exact h c hc
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => by simpa [WellFormed] using h.1,
      fun h => absurd ((wellFormedB_iff i).mpr h.1) hw⟩

/-! ### Polynomial time -/

section Raw

variable {α : Type} [BitstringEncoding α]

@[fun_prop]
private theorem raw_pair {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => (f a).pair (g a) := by
  unfold Nat.pair
  fun_prop

@[fun_prop]
private theorem raw_mod {f : α → ℕ} (hf : PolyRaw f) (n : ℕ) : PolyRaw fun a => f a % n := by
  simp only [Nat.mod_def]
  fun_prop

@[fun_prop]
private theorem raw_literal {φ : α → Clauses} {q : α → ℕ} (hφ : PolyRaw φ) (hq : PolyRaw q) :
    PolyRaw fun a => literal (φ a) (q a) := by
  unfold literal
  fun_prop

private theorem raw_lab {φ : α → Clauses} {x q : α → ℕ} (hφ : PolyRaw φ) (hx : PolyRaw x)
    (hq : PolyRaw q) (b : Bool) (v : Fin 11) :
    PolyRaw fun a => code (lab (literal (φ a)) (some (x a, b)) (q a) v) := by
  have first : ∀ a, inlet (some (x a, b)) (q a) = if q a = 0 then ![sw (x a) (bit b), sw (x a) 4]
      else ![gate (some (x a, b)) (q a) 0, gate (some (x a, b)) (q a) 1] := by
    intro a
    cases q a <;> rfl
  have next : ∀ a, inlet (some (x a, b)) (q a + 1) =
      ![gate (some (x a, b)) (q a + 1) 0, gate (some (x a, b)) (q a + 1) 1] := fun _ => rfl
  fin_cases v <;> simp only [lab, first, next, outlet, side, ite_apply, Matrix.cons_val,
    Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, apply_ite code] <;>
    simp only [code, name] <;> fun_prop

private theorem raw_lab_none {φ : α → Clauses} {q : α → ℕ} (hφ : PolyRaw φ) (hq : PolyRaw q)
    (v : Fin 11) : PolyRaw fun a => code (lab (literal (φ a)) none (q a) v) := by
  have first : ∀ a, inlet none (q a) =
      if q a = 0 then ![hub 0, hub 1] else ![gate none (q a) 0, gate none (q a) 1] := by
    intro a
    cases q a <;> rfl
  have next : ∀ a, inlet none (q a + 1) = ![gate none (q a + 1) 0, gate none (q a + 1) 1] :=
    fun _ => rfl
  fin_cases v <;> simp only [lab, first, next, outlet, lock, ite_apply, Matrix.cons_val,
    Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, apply_ite code] <;>
    simp only [code, name] <;> fun_prop

end Raw

private theorem raw_output : PolyRaw fun φ : Clauses => output φ.length (literal φ) := by
  have range (n : ℕ) : PolyRaw fun φ : Clauses => List.range (n * φ.length) := by
    refine PolyRaw.range (by fun_prop) (Polynomial.C n * Polynomial.X) fun φ => ?_
    simpa using Nat.mul_le_mul_left n (PolyRaw.length_le_encode_list φ)
  have switches : PolyRaw fun φ : Clauses => (List.range (3 * φ.length)).flatMap fun p =>
      tets.map fun t => t.map fun v => code (sw (literal φ p).1 v) := by
    refine PolyRaw.listFlatMap (range 3) <| PolyRaw.map_const _ fun t _ =>
      PolyRaw.map_const t fun v _ => ?_
    simp only [code]
    fun_prop
  have clauses : PolyRaw fun φ : Clauses => (List.range φ.length).flatMap fun j =>
      [[code (hub 0), code (hub 1), code (cls j 0)],
        [code (hub 0), code (cls j 0), code (cls j 1)]] := by
    simp only [code]
    fun_prop
  have lines : PolyRaw fun φ : Clauses => (List.range (3 * φ.length)).flatMap fun p =>
      [false, true].flatMap fun b => (List.range (3 * φ.length)).flatMap fun q =>
        (List.finRange 21).map fun k => (valve k).1.map fun v =>
          code (lab (literal φ) (some ((literal φ p).1, b)) q v) :=
    PolyRaw.listFlatMap (range 3) <| PolyRaw.flatMap_const _ fun b _ =>
      PolyRaw.listFlatMap (PolyRaw.fst.comp (range 3)) <| PolyRaw.map_const _ fun k _ =>
        PolyRaw.map_const _ fun v _ => raw_lab (φ := fun p : (Clauses × ℕ) × ℕ => p.1.1)
          (x := fun p => (literal p.1.1 p.1.2).1) (q := fun p => p.2) (by fun_prop)
          (by fun_prop) (by fun_prop) b v
  have last : PolyRaw fun φ : Clauses => (List.range (9 * φ.length)).flatMap fun q =>
      (List.finRange 21).map fun k => (valve k).1.map fun v => code (lab (literal φ) none q v) :=
    PolyRaw.listFlatMap (range 9) <| PolyRaw.map_const _ fun k _ => PolyRaw.map_const _ fun v _ =>
      raw_lab_none (φ := fun p : Clauses × ℕ => p.1) (q := fun p => p.2) (by fun_prop)
        (by fun_prop) v
  refine (((switches.append clauses).append lines).append last).congr fun φ => ?_
  simp [output, facets, List.map_flatMap, Function.comp_def]

private theorem raw_reduce : PolyRaw reduce := by
  have h1 : PolyRaw wellFormedB := by
    unfold wellFormedB
    fun_prop
  have h2 : PolyRaw padded := by
    unfold padded
    fun_prop
  exact (h1.ite (h2.comp raw_output) (PolyRaw.const [])).congr fun _ => rfl

private theorem dec_bitEncode (i : CollapseToOneComplexInstance) :
    collapseToOneComplexDec (bitEncode i) = true ↔
      WellFormed i ∧ CollapseToOneComplexFeasible i := by
  classical
  simp [collapseToOneComplexDec, bitDecode_bitEncode]

/-- **SAT reduces to COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Malgouyres and Francés (2008); Tancer (2016). -/
public theorem satDec_polyManyOneRed_collapseToOneComplex :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec collapseToOneComplexDec := by
  classical
  refine Cslib.Complexity.PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim [] reduce),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
            FrameLoop.polyDecodable_bool))))
        raw_reduce []).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
      fun x => ?_⟩
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none =>
    have h := (dec_bitEncode []).not.mpr fun h => by simpa [WellFormed] using h.1
    simp only [monotoneThreeSatDec, hx, Option.elim_none, Bool.not_eq_true] at h ⊢
    exact h.symm
  | some i =>
    simp only [monotoneThreeSatDec, hx, Option.elim_some]
    exact Bool.eq_iff_iff.mpr
      (decide_eq_true_iff.trans ((reduce_correct i).symm.trans (dec_bitEncode _).symm))

end MetaMathlibExt.Complexity.NPComplete.CollapseToOneComplex
