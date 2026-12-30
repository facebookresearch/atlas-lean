/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuitDefs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian.Perm

/-!
# SAT reduces to HAMILTONIAN CIRCUIT on circle graphs

This module proves `satDec_polyManyOneRed_circleGraphHamiltonianCircuit`. The formal proof is
written here. For the underlying NP-hardness result: Garey and Johnson (1979), [GT37]; Damaschke
(1989).

Start from the directed Hamiltonian path instance that `Karp.reduceHam` writes for a formula: a
digraph on `0, …, n - 1` with a source `s` and a target `t`. It has a Hamiltonian path from `s` to
`t` exactly when the digraph in which all arcs into `s` are replaced by the one from `t` has a
Hamiltonian circuit (`follows`, `path_iff`; on one vertex the circuit is a loop). The second
digraph becomes a chord model with `2 n (n + 1)` chords (`chord`). Every vertex has an entry block
and an exit block of consecutive points of the circle.

* The *cap* of `v` encloses all other endpoints in the entry block of `v`.
* The `n` nested *walls* of `u` cut off the inner part of the exit block of `u`.
* The *link* of `v` joins its two blocks. It crosses the cap of `v` and the outermost wall of `v`,
  and no other cap or wall.
* The *strand* of an ordered pair `(u, v)` starts inside all walls of `u`. It ends under the cap
  of `v` if there is an arc from `u` to `v`, and just outside the walls of `u` otherwise.

Caps and walls do not cross one another, and they are half of the chords. So a Hamiltonian circuit
alternates between them and the links and strands, and the crossings of links and strands with one
another are never used. Read in one of its two directions, the circuit enters each vertex `v` at
its cap, goes through the link to the walls of `v`, and stays there until it leaves along the
strand of an arc from `v` to `w`, which leads to the cap of `w`. Conversely, a circuit of the
digraph expands to a circuit of the circle graph, because `v` has as many walls as strands.

For the running time, replacing each bit of the input by a fixed word turns its unary fields into
the encoding of a list of unary words, and `PolyRaw` computes the list of chords from it.

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT (not read;
  unverified).
* P. Damaschke, "The Hamiltonian circuit problem for circle graphs is NP-complete", Information
  Processing Letters 32 (1989), 1-2, doi:10.1016/0020-0190(89)90059-8 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuit

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open DominatingSetCircleGraph (circleGraph)
open SimpleGraph Equiv.Perm

/-! ### Hamiltonian circuits as permutations -/

section FullCycles

variable {V : Type}

-- Any two points lie on one cycle of `σ`.
private def Full (σ : Equiv.Perm V) : Prop := ∀ a b, SameCycle σ a b

private theorem Full.isCycleOn [Fintype V] {σ : Equiv.Perm V} (h : Full σ) :
    σ.IsCycleOn ((Finset.univ : Finset V) : Set V) :=
  ⟨by simp, fun a _ b _ => h a b⟩

private theorem full_rotate {m : ℕ} (e : Fin (m + 1) ≃ V) :
    Full (e.permCongr (finRotate (m + 1))) := by
  have h (i : Fin (m + 1)) : SameCycle (e.permCongr (finRotate (m + 1))) (e 0) (e i) := by
    induction i using Fin.induction with
    | zero => exact .refl ..
    | succ i ih =>
      have he : e.permCongr (finRotate (m + 1)) (e i.castSucc) = e i.succ := by
        simp [finRotate_apply]
      exact he ▸ sameCycle_apply_right.mpr ih
  intro a b
  obtain ⟨i, rfl⟩ := e.surjective a
  obtain ⟨j, rfl⟩ := e.surjective b
  exact (h i).symm.trans (h j)

private theorem hamiltonian_iff_full [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hc : 3 ≤ Fintype.card V) :
    G.IsHamiltonian ↔ ∃ σ : Equiv.Perm V, Full σ ∧ ∀ v, G.Adj v (σ v) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 2 := ⟨Fintype.card V - 2, by omega⟩
  rw [isHamiltonian_iff_cycleGraph_isContained hc, hm]
  constructor
  · rintro ⟨f⟩
    let e : Fin (m + 2) ≃ V := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨f.injective, by simp [hm]⟩)
    refine ⟨_, full_rotate e, fun v => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective v
    have hi : (cycleGraph (m + 2)).Adj i (i + 1) := by simp [cycleGraph_adj]
    rw [show e.permCongr (finRotate (m + 2)) (e i) = e (i + 1) by simp [finRotate_apply]]
    exact f.toHom.map_adj hi
  · rintro ⟨σ, hσ, ha⟩
    have h := cycleGraph_isContained_of_isCycleOn hσ.isCycleOn ha
    rwa [Finset.card_univ, hm] at h

end FullCycles

/-! ### The chord model of a digraph -/

-- Point `i` of block `b`, for `i ≤ 5 * n`. Block `u < n` is the exit of the vertex `u`, and
-- block `n + v` is the entry of the vertex `v`.
private def pos (n b i : ℕ) : ℕ := (5 * n + 1) * b + i

private def cap (n v : ℕ) : ℕ × ℕ := (pos n (n + v) 0, pos n (n + v) (n + 2))

private def link (n v : ℕ) : ℕ × ℕ := (pos n v (n + 1), pos n (n + v) (n + 1))

-- Wall `0` is the outermost one.
private def wall (n u j : ℕ) : ℕ × ℕ := (pos n u (n + 2 * j), pos n u (5 * n - j))

private def strand (arc : ℕ → ℕ → Bool) (n u v : ℕ) : ℕ × ℕ :=
  if arc u v then (pos n u (3 * n + v), pos n (n + v) (u + 1))
  else (pos n u v, pos n u (3 * n + v))

private def chords (arc : ℕ → ℕ → Bool) (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun u => cap n u :: link n u ::
    (List.range n).flatMap fun v => [wall n u v, strand arc n u v]

-- The flag is `false` on caps and walls, and `true` on links and strands.
private abbrev Name (n : ℕ) := Fin n × Option (Fin n) × Bool

variable {n : ℕ} {arc : ℕ → ℕ → Bool}

private def chord (arc : ℕ → ℕ → Bool) : Name n → ℕ × ℕ
  | (v, none, false) => cap n v
  | (v, none, true) => link n v
  | (u, some j, false) => wall n u j
  | (u, some v, true) => strand arc n u v

private def Cross (c d : ℕ × ℕ) : Prop :=
  (c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) ∨ (d.1 < c.1 ∧ c.1 < d.2 ∧ d.2 < c.2)

private theorem Cross.symm {c d : ℕ × ℕ} (h : Cross c d) : Cross d c := Or.symm h

private theorem pos_lt {b c i j : ℕ} (hi : i ≤ 5 * n) (hj : j ≤ 5 * n) :
    pos n b i < pos n c j ↔ b < c ∨ b = c ∧ i < j := by
  have key {b c i : ℕ} (j : ℕ) (hi : i ≤ 5 * n) (h : b < c) : pos n b i < pos n c j :=
    calc (5 * n + 1) * b + i < (5 * n + 1) * (b + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ (5 * n + 1) * c := Nat.mul_le_mul_left _ h
      _ ≤ (5 * n + 1) * c + j := Nat.le_add_right _ _
  rcases lt_trichotomy b c with h | rfl | h
  · simp [h, key j hi h]
  · simp [pos]
  · have := key i hj h
    omega

private theorem pos_inj {b c i j : ℕ} (hi : i ≤ 5 * n) (hj : j ≤ 5 * n) :
    pos n b i = pos n c j ↔ b = c ∧ i = j := by
  have h₁ := pos_lt (b := b) (c := c) hi hj
  have h₂ := pos_lt (b := c) (c := b) hj hi
  omega

private theorem chord_lt (c : Name n) : (chord arc c).1 < (chord arc c).2 := by
  have hn := c.1.isLt
  obtain ⟨u, _ | j, _ | _⟩ := c <;> simp only [chord, cap, link, wall, strand] at hn ⊢ <;>
    (try split_ifs) <;> simp (disch := omega) only [pos_lt, true_and] <;> omega

private theorem chord_disjoint {c d : Name n} (h : c ≠ d) :
    List.Disjoint [(chord arc c).1, (chord arc c).2] [(chord arc d).1, (chord arc d).2] := by
  have hn := c.1.isLt
  obtain ⟨u, _ | j, _ | _⟩ := c <;> obtain ⟨w, _ | k, _ | _⟩ := d <;>
    simp only [chord, cap, link, wall, strand, ne_eq, Prod.mk.injEq, Option.some.injEq,
      reduceCtorEq, and_true, and_false, Fin.ext_iff, not_false_eq_true] at h hn ⊢ <;>
    (try split_ifs) <;>
    simp (disch := omega) only [List.disjoint_cons_left, List.disjoint_nil_left, List.mem_cons,
      List.not_mem_nil, or_false, and_true, pos_inj] <;> omega

private theorem not_cross (u w : Fin n) (o o' : Option (Fin n)) :
    ¬ Cross (chord arc (u, o, false)) (chord arc (w, o', false)) := by
  have hn := u.isLt
  rcases o with _ | j <;> rcases o' with _ | k <;>
    simp (disch := omega) only [Cross, chord, cap, wall, pos_lt] <;> omega

private theorem cross_iff (u w : Fin n) (o o' : Option (Fin n)) :
    Cross (chord arc (u, o, true)) (chord arc (w, o', false)) ↔
      match o, o' with
      | none, none => w = u
      | none, some j => w = u ∧ j.val = 0
      | some v, none => arc u v = true ∧ w = v
      | some _, some _ => w = u := by
  have hn := u.isLt
  rcases o with _ | v <;> rcases o' with _ | j
  · simp (disch := omega) only [Cross, chord, cap, link, pos_lt, Fin.ext_iff]
    omega
  · simp (disch := omega) only [Cross, chord, link, wall, pos_lt, Fin.ext_iff]
    omega
  · simp only [Cross, chord, cap, strand]
    split_ifs with h
    · simp (disch := omega) only [pos_lt, Fin.ext_iff, h, true_and]
      omega
    · simp (disch := omega) only [pos_lt, h, Bool.false_eq_true, false_and, iff_false]
      omega
  · simp only [Cross, chord, wall, strand]
    split_ifs <;> simp (disch := omega) only [pos_lt, Fin.ext_iff] <;> omega

private def names (n : ℕ) : List (Name n) :=
  List.finRange n ×ˢ (none :: (List.finRange n).map some) ×ˢ [false, true]

private theorem names_nodup (n : ℕ) : (names n).Nodup :=
  (List.nodup_finRange n).product (List.Nodup.product (List.nodup_cons.mpr
    ⟨by simp, (List.nodup_finRange n).map (Option.some_injective _)⟩) (by decide))

private theorem mem_names (c : Name n) : c ∈ names n := by
  obtain ⟨u, _ | j, _ | _⟩ := c <;> simp [names]

private theorem chords_eq (arc : ℕ → ℕ → Bool) (n : ℕ) :
    chords arc n = (names n).map (chord arc) := by
  simp [chords, names, ← List.map_coe_finRange_eq_range, SProd.sprod, List.product,
    List.flatMap_map, List.map_flatMap, chord]

private theorem wellFormed_chords (arc : ℕ → ℕ → Bool) (n : ℕ) : WellFormed (chords arc n) := by
  rw [chords_eq]
  refine ⟨List.forall_mem_map.mpr fun c _ => chord_lt c, ?_⟩
  rw [List.flatMap_map, List.nodup_flatMap]
  exact ⟨fun c _ => by simp [(chord_lt c).ne],
    (names_nodup n).pairwise_of_forall_ne fun c _ d _ => chord_disjoint⟩

private noncomputable def nameEquiv (arc : ℕ → ℕ → Bool) (n : ℕ) :
    Fin (chords arc n).length ≃ Name n :=
  (finCongr (by rw [chords_eq, List.length_map])).trans
    ((names_nodup n).getEquivOfForallMemList _ mem_names)

private theorem get_chords (i : Fin (chords arc n).length) :
    (chords arc n)[i] = chord arc (nameEquiv arc n i) := by
  change (chords arc n)[i.val] = _
  rw [List.getElem_of_eq (chords_eq arc n), List.getElem_map]
  rfl

-- For `0 < n`, a Hamiltonian circuit of the circle graph, given by the successor of each chord.
private structure Tour (arc : ℕ → ℕ → Bool) (σ : Equiv.Perm (Name n)) : Prop where
  full : Full σ
  cross : ∀ c, Cross (chord arc c) (chord arc (σ c))

private theorem feasible_iff (hn : 0 < n) :
    CircleGraphHamiltonianCircuitFeasible (chords arc n) ↔
      ∃ σ : Equiv.Perm (Name n), Tour arc σ := by
  let G : SimpleGraph (Name n) :=
    { Adj := fun c d => Cross (chord arc c) (chord arc d)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun c h => by simp [Cross] at h⟩ }
  let e : circleGraph (chords arc n) ≃g G := ⟨nameEquiv arc n, fun {i j} => by
    change Cross _ _ ↔ _
    rw [← get_chords, ← get_chords, circleGraph, fromRel_adj]
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    rintro rfl
    simp [Cross] at h⟩
  have hl : (chords arc n).length = Fintype.card (Name n) := by
    simpa using Fintype.card_congr (nameEquiv arc n)
  have hc : 3 ≤ Fintype.card (Name n) := by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    nlinarith
  rw [CircleGraphHamiltonianCircuitFeasible, isHamiltonian_iff_cycleGraph_isContained
    (by rw [Fintype.card_fin, hl]; exact hc), Fintype.card_fin, isContained_congr_right e, hl,
    ← isHamiltonian_iff_cycleGraph_isContained hc, hamiltonian_iff_full hc, and_iff_right hc]
  exact exists_congr fun σ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.full, h.cross⟩⟩

/-! ### Expanding a circuit of the digraph -/

private theorem tour_of_circuit {τ : Equiv.Perm (Fin n)} (hτ : Full τ)
    (ha : ∀ u : Fin n, arc u (τ u) = true) : ∃ σ : Equiv.Perm (Name n), Tour arc σ := by
  obtain _ | m := n
  · exact ⟨1, fun a => a.1.elim0, fun a => a.1.elim0⟩
  -- Alternate walls and strands of `u`, ending with the strand `(u, τ u)` to the next cap.
  let next : Name (m + 1) → Name (m + 1)
    | (u, none, false) => (u, none, true)
    | (u, none, true) => (u, some 0, false)
    | (u, some j, false) => (u, some (τ u + 1 + j), true)
    | (u, some v, true) => if v = τ u then (τ u, none, false) else (u, some (v - τ u), false)
  have inj : Function.Injective next := by
    rintro ⟨u, _ | j, _ | _⟩ ⟨w, _ | k, _ | _⟩ h <;> simp only [next] at h <;>
      (try split_ifs at h) <;> simp only [Prod.mk.injEq, Option.some.injEq, reduceCtorEq, and_true,
        and_false, EmbeddingLike.apply_eq_iff_eq] at h ⊢ <;> grind
  let σ := Equiv.ofBijective next (Finite.injective_iff_bijective.mp inj)
  have step (c) : SameCycle σ c (next c) := sameCycle_apply_right.mpr (.refl ..)
  refine ⟨σ, ?_, fun c => show Cross (chord arc c) (chord arc (next c)) from ?_⟩
  · have wall (u j : Fin (m + 1)) : SameCycle σ (u, none, false) (u, some j, false) := by
      induction j using Fin.induction with
      | zero => exact (step (u, none, false)).trans (step (u, none, true))
      | succ j ih =>
        have hj : τ u + 1 + j.castSucc = τ u + j.succ := by
          rw [add_assoc, add_comm 1, Fin.coeSucc_eq_succ]
        simpa [next, hj, Fin.succ_ne_zero] using (ih.trans (step _)).trans (step _)
    have strand (u v : Fin (m + 1)) : SameCycle σ (u, none, false) (u, some v, true) := by
      simpa [next] using (wall u (v - τ u - 1)).trans (step _)
    have cap (u : Fin (m + 1)) (i : ℕ) :
        SameCycle σ (u, none, false) ((τ ^ i) u, none, false) := by
      induction i with
      | zero => exact .refl ..
      | succ i ih =>
        simpa [next, pow_succ'] using (ih.trans (strand _ (τ ((τ ^ i) u)))).trans (step _)
    have all (c : Name (m + 1)) : SameCycle σ (c.1, none, false) c := by
      obtain ⟨u, _ | j, _ | _⟩ := c
      exacts [.refl .., step _, wall u j, strand u j]
    intro a b
    obtain ⟨i, _, hi⟩ := hτ.isCycleOn.exists_pow_eq (Finset.mem_univ a.1) (Finset.mem_univ b.1)
    exact (all a).symm.trans ((hi ▸ cap a.1 i).trans (all b))
  · obtain ⟨u, _ | j, _ | _⟩ := c <;> simp only [next]
    · exact Cross.symm ((cross_iff _ _ _ _).mpr rfl)
    · exact (cross_iff _ _ _ _).mpr ⟨rfl, rfl⟩
    · exact Cross.symm ((cross_iff _ _ _ _).mpr rfl)
    · split_ifs with h
      · exact (cross_iff _ _ _ _).mpr ⟨h ▸ ha u, h.symm⟩
      · exact (cross_iff _ _ _ _).mpr rfl

/-! ### Contracting a circuit of the circle graph -/

section Contract

variable {σ : Equiv.Perm (Name n)}

private theorem Tour.inv (h : Tour arc σ) : Tour arc σ⁻¹ :=
  ⟨fun a b => sameCycle_inv.mpr (h.full a b), fun c => .symm (by simpa using h.cross (σ⁻¹ c))⟩

private theorem Tour.apply_apply_ne (h : Tour arc σ) (c : Name n) : σ (σ c) ≠ c := by
  intro e
  have hd := (h.full.isCycleOn.pow_apply_eq (Finset.mem_univ c) (n := 2)).mp
    (by simpa [pow_two] using e)
  have hn : 0 < n := c.1.pos
  have := Nat.le_of_dvd (by norm_num) hd
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_bool] at this
  nlinarith

-- On a tour, the successors of the caps and walls are distinct links and strands. There are
-- equally many of both, so every link and strand is one of these successors, and no two of them are
-- consecutive.
private theorem Tour.next_of_true (h : Tour arc σ) (u : Fin n) (o : Option (Fin n)) :
    ∃ w o', σ (u, o, true) = (w, o', false) := by
  have next (x : Fin n × Option (Fin n)) :
      ∃ y : Fin n × Option (Fin n), σ (x.1, x.2, false) = (y.1, y.2, true) := by
    have hc := h.cross (x.1, x.2, false)
    rcases hx : σ (x.1, x.2, false) with ⟨w, o', _ | _⟩
    · exact (not_cross _ _ _ _ (hx ▸ hc)).elim
    · exact ⟨(w, o'), rfl⟩
  choose f hf using next
  have inj : Function.Injective f := fun x y e => by
    have := σ.injective ((hf x).trans (e ▸ (hf y).symm))
    simp only [Prod.mk.injEq, and_true] at this
    exact Prod.ext this.1 this.2
  rcases e : σ (u, o, true) with ⟨w, o', _ | _⟩
  · exact ⟨w, o', rfl⟩
  · obtain ⟨x, hx⟩ := Finite.surjective_of_injective inj (w, o')
    have := σ.injective ((hf x).trans (by rw [hx, e]) : σ (x.1, x.2, false) = σ (u, o, true))
    simp at this

-- On a tour, a link stands between two caps or walls. It crosses only one cap and one wall, so it
-- stands between these.
private theorem Tour.link (h : Tour arc σ) (u : Fin n) :
    σ (u, none, false) = (u, none, true) ∨ σ (u, none, true) = (u, none, false) := by
  obtain ⟨w, o, he⟩ := h.next_of_true u none
  obtain ⟨w', o', he'⟩ := h.inv.next_of_true u none
  have a := (cross_iff (arc := arc) u w none o).mp (he ▸ h.cross _)
  have a' := (cross_iff (arc := arc) u w' none o').mp (he' ▸ h.inv.cross _)
  have e : σ (w', o', false) = (u, none, true) := by rw [← he']; simp
  rcases o with _ | j
  · obtain rfl : w = u := a
    exact .inr he
  rcases o' with _ | j'
  · obtain rfl : w' = u := a'
    exact .inl e
  · obtain ⟨rfl, hj⟩ := a
    obtain ⟨rfl, hj'⟩ := a'
    obtain rfl : j = j' := Fin.ext (hj.trans hj'.symm)
    exact (h.apply_apply_ne _ (by rw [e, he])).elim

-- If the cap of a vertex directly precedes its link, the tour stays at this vertex until it follows
-- an arc to the cap of the next vertex, and that cap directly precedes its link as well.
private theorem Tour.move (h : Tour arc σ) (c : Name n)
    (hc : σ (c.1, none, false) = (c.1, none, true)) :
    ((σ c).2 ≠ (none, false) ∧ (σ c).1 = c.1) ∨
      ∃ v, σ c = (v, none, false) ∧ arc c.1 v = true ∧ σ (v, none, false) = (v, none, true) := by
  obtain ⟨u, o, _ | _⟩ := c
  · rcases o with _ | j
    · exact .inl (by rw [hc]; simp)
    · have a := h.cross (u, some j, false)
      rcases he : σ (u, some j, false) with ⟨w, o', _ | _⟩ <;> rw [he] at a
      · exact (not_cross _ _ _ _ a).elim
      · refine .inl ⟨by simp, ?_⟩
        rcases o' with _ | v
        · exact ((cross_iff _ _ _ _).mp a.symm).1.symm
        · exact ((cross_iff _ _ _ _).mp a.symm : u = w).symm
  · obtain ⟨w, o', he⟩ := h.next_of_true u o
    have a := (cross_iff (arc := arc) u w o o').mp (he ▸ h.cross _)
    rw [he]
    rcases o with _ | v <;> rcases o' with _ | j
    · obtain rfl : w = u := a
      exact (h.apply_apply_ne _ (by rw [he, hc])).elim
    · exact .inl ⟨by simp, a.1⟩
    · obtain ⟨ha, rfl⟩ := a
      refine .inr ⟨w, rfl, ha, (h.link w).resolve_right fun e => ?_⟩
      simpa using σ.injective (he.trans e.symm)
    · exact .inl ⟨by simp, a⟩

private theorem circuit_of_tour (h : Tour arc σ) :
    ∃ τ : Equiv.Perm (Fin n), Full τ ∧ ∀ u : Fin n, arc u (τ u) = true := by
  obtain _ | m := n
  · exact ⟨1, fun a => a.elim0, fun a => a.elim0⟩
  -- Choose the direction in which the cap of the vertex `0` directly precedes its link.
  wlog h₀ : σ (0, none, false) = (0, none, true) generalizing σ
  · exact this h.inv (by rw [← (h.link 0).resolve_left h₀]; simp)
  have enter (u) : σ (u, none, false) = (u, none, true) := by
    have hi (i : ℕ) : σ (((σ ^ i) (0, none, false)).1, none, false) =
        (((σ ^ i) (0, none, false)).1, none, true) := by
      induction i with
      | zero => exact h₀
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        obtain ⟨-, e⟩ | ⟨v, e, -, hv⟩ := h.move _ ih <;> rwa [e]
    obtain ⟨i, -, he⟩ := h.full.isCycleOn.exists_pow_eq (Finset.mem_univ (0, none, false))
      (Finset.mem_univ (u, none, false))
    simpa [he] using hi i
  -- The vertex from which the tour enters `v`.
  let pred (v : Fin (m + 1)) := (σ⁻¹ (v, none, false)).1
  have hp (v) : arc (pred v) v = true := by
    obtain ⟨e, -⟩ | ⟨w, e, ha, -⟩ := h.move (σ⁻¹ (v, none, false)) (enter _)
    · simp at e
    · obtain rfl : v = w := by simpa using e
      exact ha
  have reach (a b) : ∃ i, pred^[i] a = b := by
    have hi (i : ℕ) : ∃ k, pred^[k] a = ((σ⁻¹ ^ i) (a, none, false)).1 := by
      induction i with
      | zero => exact ⟨0, rfl⟩
      | succ i ih =>
        obtain ⟨k, hk⟩ := ih
        rw [pow_succ', Equiv.Perm.mul_apply]
        generalize (σ⁻¹ ^ i) (a, none, false) = c at hk ⊢
        obtain ⟨-, e⟩ | ⟨w, e, -, -⟩ := h.move (σ⁻¹ c) (enter _)
        · exact ⟨k, by rw [hk, ← e]; simp⟩
        · obtain rfl : c = (w, none, false) := by simpa using e
          exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk]⟩
    obtain ⟨i, -, he⟩ := h.inv.full.isCycleOn.exists_pow_eq (Finset.mem_univ (a, none, false))
      (Finset.mem_univ (b, none, false))
    exact (hi i).imp fun k hk => by rw [hk, he]
  have surj : Function.Surjective pred := fun b => by
    obtain ⟨i, hi⟩ := reach (pred b) b
    exact ⟨pred^[i] b, by
      rw [← Function.iterate_succ_apply' pred, Function.iterate_succ_apply, hi]⟩
  let ρ := Equiv.ofBijective pred (Finite.surjective_iff_bijective.mp surj)
  refine ⟨ρ⁻¹, fun a b => ?_, fun u => ?_⟩
  · obtain ⟨i, hi⟩ := reach a b
    exact sameCycle_inv.mpr ⟨i, by rw [zpow_natCast, ← iterate_eq_pow]; exact hi⟩
  · have := hp (ρ⁻¹ u)
    rwa [show pred (ρ⁻¹ u) = u from ρ.apply_symm_apply u] at this

end Contract

/-! ### Closing a directed path -/

-- On the circuit that closes a path from `s` to `t`, only `t` may precede `s`.
private def follows (s t : ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  if v = s then decide (u = t) else decide ((u, v) ∈ es)

private theorem path_iff {s t : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) :
    (∃ p, IsHamPath n es s t p) ↔
      ∃ τ : Equiv.Perm (Fin n), Full τ ∧ ∀ u : Fin n, follows s t es u (τ u) = true := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · rintro ⟨p, hd, hl, hb, hh, ht, hc⟩
    let f (i : Fin (m + 1)) : Fin (m + 1) := ⟨p[i.val], hb _ (List.getElem_mem _)⟩
    have hf : Function.Injective f := fun i j h =>
      Fin.ext (hd.getElem_inj_iff.mp (congrArg Fin.val h))
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    have he (i : Fin (m + 1)) : (e i).val = p[i.val] := rfl
    have first : (e 0).val = s := by simpa [List.head?_eq_getElem?, hl, he] using hh
    have last : (e (Fin.last m)).val = t := by simpa [List.getLast?_eq_getElem?, hl, he] using ht
    refine ⟨_, full_rotate e, fun u => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective u
    rw [show e.permCongr (finRotate (m + 1)) (e i) = e (i + 1) by simp [finRotate_apply]]
    induction i using Fin.lastCases with
    | last => simp [follows, first, last]
    | cast i =>
      have hne : p[i.val + 1] ≠ s := fun h =>
        Fin.succ_ne_zero i (e.injective (Fin.ext (h.trans first.symm)))
      rw [Fin.coeSucc_eq_succ]
      simpa [follows, hne, he] using (List.isChain_iff_getElem.mp hc i.val (by omega)).1
  · rintro ⟨τ, hτ, ha⟩
    have hon := hτ.isCycleOn
    let v (i : ℕ) : Fin (m + 1) := (τ ^ i) ⟨s, hs⟩
    have step (i : ℕ) : follows s t es (v i) (v (i + 1)) = true := by
      rw [show v (i + 1) = τ (v i) by simp [v, pow_succ']]
      exact ha (v i)
    have inj {i j : ℕ} (hi : i < m + 1) (hj : j < m + 1) (h : (v i).val = (v j).val) : i = j :=
      hon.injOn_pow_apply (Finset.mem_univ _) (by simpa using hi) (by simpa using hj) (Fin.ext h)
    refine ⟨(List.range (m + 1)).map fun i => (v i).val, ?_, by simp,
      List.forall_mem_map.mpr fun i _ => (v i).isLt, ?_, ?_, ?_⟩
    · exact List.nodup_range.map_on fun i hi j hj =>
        inj (List.mem_range.mp hi) (List.mem_range.mp hj)
    · simp [List.range_succ_eq_map, v]
    · have ret : v (m + 1) = ⟨s, hs⟩ := by simpa using hon.pow_card_apply (Finset.mem_univ _)
      simpa [List.range_succ, follows, ret] using step m
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hi ⊢
      have hne : (v (i + 1)).val ≠ s := fun h => Nat.succ_ne_zero i (inj hi (Nat.succ_pos m) h)
      exact ⟨by simpa [follows, hne] using step i, (v i).isLt, (v (i + 1)).isLt⟩

private theorem dec_chords {s : ℕ} (hs : s < n) (t : ℕ) (es : List (ℕ × ℕ)) :
    hamPathDec (Path.encodeP s t n es) =
      circleGraphHamiltonianCircuitDec (bitEncode (chords (follows s t es) n)) := by
  rw [Bool.eq_iff_iff, hamPathDec_encodeP, circleGraphHamiltonianCircuitDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, wellFormed_chords, true_and]
  rw [feasible_iff (by omega), path_iff hs]
  exact ⟨fun ⟨τ, h, ha⟩ => tour_of_circuit h ha, fun ⟨σ, h⟩ => circuit_of_tour h⟩

/-! ### Reading the unary PATH stream -/

private abbrev Word := List Bool

-- The three header fields, then the coordinates of all listed pairs in one flat list.
private abbrev Input := Word × Word × Word × List Word

private def ones (m : ℕ) : Word := List.replicate m true

private def flat (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

private theorem encodeP_eq (s t n : ℕ) (es : List (ℕ × ℕ)) :
    Path.encodeP s t n es = (s :: t :: n :: flat es).flatMap fun m => ones m ++ [false] := by
  simp [Path.encodeP, encodeE, flat, ones, List.flatMap_assoc]

-- Replacing the bits of a unary field and of the zero after it by these words gives one entry of
-- the encoding of a list of words.
private def entry (b : Bool) : Word := if b then [true, true, true, true, true, false] else [false]

private theorem flatMap_entry (ms : List ℕ) :
    (ms.flatMap fun m => ones m ++ [false]).flatMap entry = bitEncode (ms.map ones) := by
  have field (m : ℕ) : (ones m ++ [false]).flatMap entry = delimit (bitEncode (ones m)) := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (entry true ++ ·) ih
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons, List.flatMap_append, field, ih]
    rfl

private def oddPair (p : (Word × Word) × ℕ) : List (ℕ × ℕ) :=
  if p.2 % 2 = 1 then [(p.1.1.length, p.1.2.length)] else []

-- Cut a flat list into pairs: with `a` in front, they are the neighbours at odd positions.
private def pairs (a : Word) (l : List Word) : List (ℕ × ℕ) :=
  ((a :: l).zip l).zipIdx.flatMap oddPair

private theorem pairs_flat (a : Word) (es : List (ℕ × ℕ)) :
    pairs a ((flat es).map ones) = es := by
  suffices h : ∀ i, (((a :: (flat es).map ones).zip ((flat es).map ones)).zipIdx (2 * i)).flatMap
      oddPair = es from h 0
  induction es generalizing a with
  | nil => exact fun _ => rfl
  | cons e es ih =>
    intro i
    have := ih (ones e.2) (i + 1)
    simp_all [flat, ones, oddPair, Nat.mul_succ, Nat.add_assoc]

/-! ### Computing the chords in polynomial time -/

section Computation

variable {α : Type} [BitstringEncoding α]

private theorem polyPos {m b i : α → ℕ} (hm : PolyRaw m) (hb : PolyRaw b) (hi : PolyRaw i) :
    PolyRaw fun a => pos (m a) (b a) (i a) :=
  ((((PolyRaw.const 5).natMul hm).natAdd (.const 1)).natMul hb).natAdd hi

private theorem polyFollows {s t u v : α → ℕ} {l : α → List (ℕ × ℕ)} (hs : PolyRaw s)
    (ht : PolyRaw t) (hl : PolyRaw l) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw fun a => follows (s a) (t a) (l a) (u a) (v a) :=
  ((hv.decide_eq hs).ite (hu.decide_eq ht) ((hu.pair hv).decide_mem hl)).congr fun a => by
    simp only [follows, decide_eq_true_eq]

private theorem polyPairs {a : α → Word} {l : α → List Word} (ha : PolyRaw a) (hl : PolyRaw l) :
    PolyRaw fun x => pairs (a x) (l x) := by
  have hp : PolyRaw fun q : α × ((Word × Word) × ℕ) => q.2.1 := PolyRaw.snd.comp .fst
  have odd : PolyRaw fun q : α × ((Word × Word) × ℕ) => decide (q.2.2 % 2 = 1) :=
    (((PolyRaw.snd.comp .snd).pair (.const 2)).comp BinaryNatArith.natMod_raw).decide_eq (.const 1)
  have h := odd.ite (((hp.comp .fst).comp PolyRaw.length).pair
    ((hp.comp .snd).comp PolyRaw.length)).singleton .nil
  exact PolyRaw.listFlatMapIdx (f := fun _ => oddPair) (((ha.cons hl).pair hl).comp PolyRaw.zip)
    (h.congr fun q => by simp [oddPair])

private def build (i : Input) : List (ℕ × ℕ) :=
  chords (follows i.1.length i.2.1.length (pairs i.2.2.1 i.2.2.2)) i.2.2.1.length

private theorem polyBuild : PolyRaw build := by
  have hs : PolyRaw fun i : Input => i.1.length := PolyRaw.fst.comp PolyRaw.length
  have ht : PolyRaw fun i : Input => i.2.1.length := (PolyRaw.snd.comp .fst).comp PolyRaw.length
  have hw : PolyRaw fun i : Input => i.2.2.1 := (PolyRaw.snd.comp .snd).comp .fst
  have hl := polyPairs hw (PolyRaw.snd.comp (PolyRaw.snd.comp .snd))
  have hr := hw.comp PolyRaw.rangeLength
  -- The vertex count and the vertex `u`, then these two and the vertex `v`.
  have n₁ : PolyRaw fun p : Input × ℕ => p.1.2.2.1.length := PolyRaw.fst.comp (hw.comp .length)
  have u₁ : PolyRaw fun p : Input × ℕ => p.2 := .snd
  have n₂ : PolyRaw fun q : (Input × ℕ) × ℕ => q.1.1.2.2.1.length := PolyRaw.fst.comp n₁
  have u₂ : PolyRaw fun q : (Input × ℕ) × ℕ => q.1.2 := PolyRaw.fst.comp u₁
  have v₂ : PolyRaw fun q : (Input × ℕ) × ℕ => q.2 := .snd
  have old {f : Input → ℕ} (hf : PolyRaw f) : PolyRaw fun q : (Input × ℕ) × ℕ => f q.1.1 :=
    PolyRaw.fst.comp (PolyRaw.fst.comp hf)
  have arc := polyFollows (old hs) (old ht) (PolyRaw.fst.comp (PolyRaw.fst.comp hl)) u₂ v₂
  have hcap := (polyPos n₁ (n₁.natAdd u₁) (.const 0)).pair
    (polyPos n₁ (n₁.natAdd u₁) (n₁.natAdd (.const 2)))
  have hlink := (polyPos n₁ u₁ (n₁.natAdd (.const 1))).pair
    (polyPos n₁ (n₁.natAdd u₁) (n₁.natAdd (.const 1)))
  have hwall := (polyPos n₂ u₂ (n₂.natAdd ((PolyRaw.const 2).natMul v₂))).pair
    (polyPos n₂ u₂ (((PolyRaw.const 5).natMul n₂).natSub v₂))
  have inner := polyPos n₂ u₂ (((PolyRaw.const 3).natMul n₂).natAdd v₂)
  have hstrand := arc.ite (inner.pair (polyPos n₂ (n₂.natAdd v₂) (u₂.natAdd (.const 1))))
    ((polyPos n₂ u₂ v₂).pair inner)
  exact PolyRaw.listFlatMap hr (hcap.cons (hlink.cons
    (PolyRaw.listFlatMap (PolyRaw.fst.comp hr) (hwall.cons hstrand.singleton))))

end Computation

private theorem poly_chords : ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ s t n es,
    f (Path.encodeP s t n es) = bitEncode (chords (follows s t es) n) := by
  obtain ⟨f, hf, he⟩ := polyBuild
  have hg : PolyRaw fun x : Word => x.flatMap entry := PolyRaw.listFlatMap .id
    (PolyRaw.snd.ite (.const [true, true, true, true, true, false]) (.const [false]))
  refine ⟨fun x => f (x.flatMap entry), IsPolyTime.comp hg.isPolyTime hf, fun s t n es => ?_⟩
  change f ((Path.encodeP s t n es).flatMap entry) = _
  rw [encodeP_eq, flatMap_entry]
  refine (he (ones s, ones t, ones n, (flat es).map ones)).trans ?_
  simp [build, pairs_flat, ones]

/-- **SAT reduces to HAMILTONIAN CIRCUIT on circle graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37]; Damaschke (1989). -/
public theorem satDec_polyManyOneRed_circleGraphHamiltonianCircuit :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec circleGraphHamiltonianCircuitDec := by
  obtain ⟨f, hf, he⟩ := poly_chords
  refine ⟨f ∘ reduceHam, isPolyTime_reduceHam.comp hf, fun x => ?_⟩
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, reduceHam]
  split
  · rw [toHam, he]
    exact dec_chords (Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _))) _ _
  · rw [noHam, he]
    exact dec_chords (by decide) _ _

end MetaMathlibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuit
