/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarDefs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cubic expansion of a subcubic graph

An edge has one center shared by its two ports. A spare port gets a center of its own.
A cap is a copy of the complete graph on four vertices with one edge subdivided.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness

variable {V : Type} {G : SimpleGraph V} {c b d : ℕ}

/-- The port-to-center and cap-to-center maps. A shared center corresponds to exactly
one original edge, and each center has three incident ports and caps in total. -/
structure Wiring (G : SimpleGraph V) (c b : ℕ) where
  hub : V × Fin 3 → Fin c
  owner : Fin b → Fin c
  distinct : ∀ v, Function.Injective (fun i => hub (v, i))
  used : Function.Surjective hub
  edge : ∀ v w, G.Adj v w ↔ v ≠ w ∧ ∃ i j, hub (v, i) = hub (w, j)
  unique : ∀ v w i j k l, v ≠ w → hub (v, i) = hub (w, j) → hub (v, k) = hub (w, l) → i = k
  arity : ∀ a, Nat.card {p // hub p = a} + Nat.card {i // owner i = a} = 3
  capped : Function.Surjective owner

/-- The vertices before attaching caps: three ports per vertex and `c` centers. -/
abbrev Core (V : Type) (c : ℕ) := (V × Fin 3) ⊕ Fin c

/-- Each triple of ports spans a triangle and each port meets its assigned center. -/
def core (a : Wiring G c b) : SimpleGraph (Core V c) :=
  SimpleGraph.fromRel fun x y => match x, y with
    | .inl p, .inl q => p.1 = q.1
    | .inl p, .inr z => a.hub p = z
    | _, _ => False

/-- Vertices of the completed graph with `b` caps and `d` separate four-cliques. -/
abbrev Full (V : Type) (c b d : ℕ) := Core V c ⊕ (Fin b × Fin 5) ⊕ (Fin d × Fin 4)

/-- The cap with subdivision vertex `0` and subdivided edge `12`. -/
def cap : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun i j =>
  (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (0 < i.val ∧ 3 ≤ j.val)

/-- The core with each cap joined to its owner by the subdivision vertex, and `d`
disjoint copies of the complete graph on four vertices. -/
def full (a : Wiring G c b) (d : ℕ) : SimpleGraph (Full V c b d) :=
  SimpleGraph.fromRel fun x y => match x, y with
    | .inl u, .inl v => (core a).Adj u v
    | .inl (.inr z), .inr (.inl p) => p.2 = 0 ∧ a.owner p.1 = z
    | .inr (.inl p), .inr (.inl q) => p.1 = q.1 ∧ cap.Adj p.2 q.2
    | .inr (.inr p), .inr (.inr q) => p.1 = q.1
    | _, _ => False

open Classical in
/-- For any wiring of a finite graph and any number of extra four-cliques,
the completed graph is cubic. -/
theorem cubic [Fintype V] (a : Wiring G c b) (d : ℕ) : (full a d).IsRegularOfDegree 3 := by
  classical
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases v with (⟨v, i⟩ | z) | (⟨j, i⟩ | ⟨j, i⟩)
  · let tri (k : Fin 3) : Full V c b d := .inl (.inl (v, k))
    have hn : (full a d).neighborFinset (tri i) =
        insert (.inl (.inr (a.hub (v, i)))) ((Finset.univ.erase i).image tri) := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      rcases w with (⟨u, l⟩ | z) | (q | q) <;>
        simp [full, core, SimpleGraph.fromRel_adj, tri] <;> grind
    rw [hn, Finset.card_insert_of_notMem (by simp [tri]),
      Finset.card_image_of_injective _ (by intro r s; simp [tri]),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  · let l (p : V × Fin 3) : Full V c b d := .inl (.inl p)
    let r (j : Fin b) : Full V c b d := .inr (.inl (j, 0))
    let ps := Finset.univ.filter (fun p => a.hub p = z)
    let js := Finset.univ.filter (fun j => a.owner j = z)
    have hn : (full a d).neighborFinset (.inl (.inr z)) = ps.image l ∪ js.image r := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      rcases w with (p | y) | (⟨k, u⟩ | q) <;>
        simp [full, core, SimpleGraph.fromRel_adj, l, r, ps, js]
      grind
    have hd : Disjoint (ps.image l) (js.image r) := by
      simp [Finset.disjoint_left, l, r]
    rw [hn, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _
      (show Function.Injective l by intro u w; simp [l]), Finset.card_image_of_injective _
      (show Function.Injective r by intro u w; simp [r])]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using a.arity z
  · let localV (u : Fin 5) : Full V c b d := .inr (.inl (j, u))
    let center : Full V c b d := .inl (.inr (a.owner j))
    let ns := Finset.univ.filter (fun u => cap.Adj i u)
    have hn : (full a d).neighborFinset (localV i) =
        (if i = 0 then insert center (ns.image localV) else ns.image localV) := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      rcases w with (p | y) | (⟨k, u⟩ | q) <;> split_ifs <;>
        simp [full, SimpleGraph.fromRel_adj, localV, center, ns] <;>
        grind [SimpleGraph.Adj.symm]
    rw [hn]
    have hinj : Function.Injective localV := by intro u v; simp [localV]
    have hns : ns.card = if i = 0 then 2 else 3 := by
      let test (u v : Fin 5) := decide ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (0 < u.val ∧ 3 ≤ v.val))
      let nb (i : Fin 5) := Finset.univ.filter fun v => i ≠ v ∧ (test i v || test v i)
      have he : ns = nb i := by ext v; simp [ns, nb, cap, test, SimpleGraph.fromRel_adj]
      rw [he]; dsimp only [nb, test]; generalize i = t; revert t; decide
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [localV, center]),
        Finset.card_image_of_injective _ hinj, hns, ite_eq_left h]
    · rw [Finset.card_image_of_injective _ hinj, hns, ite_eq_right h]
  · let extra (u : Fin 4) : Full V c b d := .inr (.inr (j, u))
    have hn : (full a d).neighborFinset (extra i) = (Finset.univ.erase i).image extra := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      rcases w with (p | y) | (q | ⟨k, u⟩) <;>
        simp [full, SimpleGraph.fromRel_adj, extra]
      grind
    rw [hn, Finset.card_image_of_injective _ (by intro u v; simp [extra]),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness
