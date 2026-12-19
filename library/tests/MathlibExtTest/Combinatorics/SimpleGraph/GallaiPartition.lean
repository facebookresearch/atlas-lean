/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.GallaiPartition
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import MathlibExt.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open SimpleGraph SimpleGraph.EdgeLabeling Finset

-- Replace one vertex of a red/blue pentagon by two twins joined in green. The
-- red and blue graphs are both connected, but green is used only inside the twin block.
private def part (x : Fin 6) : Fin 5 := ⟨x.val % 5, Nat.mod_lt _ (by decide)⟩
private def paint (x y : Fin 6) : Fin 3 :=
  if part x = part y then 2 else if (cycleGraph 5).Adj (part x) (part y) then 0 else 1
private def blown : TopEdgeLabeling (Fin 6) (Fin 3) := EdgeLabeling.mk (fun x y _ => paint x y)
  (fun x y _ => (by decide +kernel : ∀ i j, paint i j = paint j i) y x)

private lemma safe : blown.NoRainbowTriangle := by
  intro x y z _ _ _; exact (by decide +kernel : ∀ x y z : Fin 6,
    paint x y = paint y z ∨ paint y z = paint z x ∨ paint z x = paint x y) x y z

private def twinRep (x : Fin 6) : Fin 6 := if x = 5 then 0 else x

example : (univ.image twinRep).card = 5 ∧ (Set.range blown).ncard = 3 ∧
    ∀ x y : Fin 6, twinRep x ≠ twinRep y → paint x y = paint (twinRep x) (twinRep y) ∧
      (paint x y = 0 ∨ paint x y = 1) := by
  have full : Set.range blown = Set.univ := by
    apply Set.eq_univ_of_forall; intro k
    obtain ⟨x, y, ne, eq⟩ := (by decide +kernel :
      ∀ k : Fin 3, ∃ x y : Fin 6, x ≠ y ∧ paint x y = k) k
    exact ⟨⟨s(x, y), ne⟩, eq⟩
  rw [full, Set.ncard_univ, Nat.card_fin]; decide +kernel

-- Every genuine bipartition cuts a red edge and a blue edge. Gallai's partition need
-- not have just two parts; its *inter-part palette* is what is bounded by two.
private lemma crosses (k : Fin 3) (hk : k < 2) (S : Finset (Fin 6)) (non : S.Nonempty)
    (out : S ≠ univ) : ∃ x ∈ S, ∃ y ∉ S, paint x y = k :=
  (by decide +kernel : ∀ k : Fin 3, k < 2 → ∀ S : Finset (Fin 6), S.Nonempty → S ≠ univ →
    ∃ x ∈ S, ∃ y ∉ S, paint x y = k) k hk S non out

example : blown.HasGallaiPartitionOn univ ∧ ∀ S : Finset (Fin 6), S.Nonempty → S ≠ univ →
    (∃ x ∈ S, ∃ y ∉ S, paint x y = 0) ∧ ∃ x ∈ S, ∃ y ∉ S, paint x y = 1 :=
  ⟨safe.gallai_partition univ (by decide), fun S non out =>
    ⟨crosses 0 (by decide) S non out, crosses 1 (by decide) S non out⟩⟩

private lemma connected (k : Fin 3) (hk : k < 2) : (blown.labelGraph k).Connected := by
  classical
  constructor; intro u v; by_contra miss
  let S := univ.filter fun z => (blown.labelGraph k).Reachable u z
  have mem (z) : z ∈ S ↔ (blown.labelGraph k).Reachable u z := by simp [S]
  have out : S ≠ univ := fun eq => miss ((mem v).mp (eq ▸ mem_univ v))
  obtain ⟨x, hx, y, hy, col⟩ := crosses k hk S ⟨u, (mem u).mpr .rfl⟩ out
  have adj : (blown.labelGraph k).Adj x y := (labelGraph_adj ..).mpr
    ⟨show x ≠ y from fun eq => hy (eq ▸ hx), col⟩
  exact hy ((mem y).mpr (((mem x).mp hx).trans adj.reachable))

example : ∀ k : Fin 3, (blown.labelGraph k).Connected ↔ k = 0 ∨ k = 1 := by
  obtain ⟨a, b, bound⟩ := safe.spanning_colors.2
  have red := bound 0 (connected 0 (by decide)); have blue := bound 1 (connected 1 (by decide))
  intro k; constructor
  · intro h; have hk := bound k h; grind
  · rintro (rfl | rfl) <;> apply connected <;> decide

-- A two-block partition can hide a rainbow triangle. Vertices 0,1,2 use all three
-- colors internally, and every edge to vertex 3 is red.
private def innerColor (x y : Fin 4) : Fin 3 := if x = 3 ∨ y = 3 then 0 else
  if min x y = 1 then 1 else if max x y = 2 then 2 else 0
private def bad : TopEdgeLabeling (Fin 4) (Fin 3) := EdgeLabeling.mk (fun x y _ => innerColor x y)
  (fun x y _ => (by decide +kernel : ∀ i j, innerColor i j = innerColor j i) y x)

example : bad.HasGallaiPartitionOn univ ∧ ¬bad.NoRainbowTriangle ∧
    (∃ S : Finset (Fin 4), 2 ≤ S.card ∧ ¬bad.HasGallaiPartitionOn S) := by
  let p (x : Fin 4) : Fin 4 := if x = 3 then 3 else 0
  have rainbow : ¬bad.NoRainbowTriangle := fun h =>
    (by decide : ¬(innerColor 0 1 = innerColor 1 2 ∨ innerColor 1 2 = innerColor 2 0 ∨
        innerColor 2 0 = innerColor 0 1))
      (h 0 1 2 (by decide) (by decide) (by decide))
  refine ⟨⟨p, 0, 0, ?_, ⟨0, mem_univ _, 3, mem_univ _, by decide⟩, ?_⟩, rainbow, ?_⟩
  · intro x _; exact ⟨mem_univ _, (by decide : ∀ x, p (p x) = p x) x⟩
  · intro x _ y _ ne; exact (by decide +kernel : ∀ x y, p x ≠ p y →
      innerColor x y = innerColor (p x) (p y) ∧ (innerColor x y = 0 ∨ innerColor x y = 0)) x y ne
  · by_contra! partitions; exact rainbow ((noRainbowTriangle_iff_partitions bad).mpr partitions)

example : ∃ C : TopEdgeLabeling (Fin 7) (Fin 7), C.NoRainbowTriangle ∧ (Set.range C).ncard = 6 :=
  exists_noRainbowTriangle_ncard_range 6

private abbrev triangleEdge (i j : Fin 3) (h : i ≠ j) : (⊤ : SimpleGraph (Fin 3)).edgeSet :=
  ⟨s(i, j), h⟩

-- Restricting to an injective triangle copy uses exactly the three off-diagonal labels.
private lemma triangle_copy_rainbow_iff {V K : Type*} (C : TopEdgeLabeling V K)
    (f : (⊤ : SimpleGraph (Fin 3)).Copy (⊤ : SimpleGraph V)) :
    IsRainbow f.toHom C ↔
    let a := C.get (f 0) (f 1) (f.injective.ne (by decide))
    let b := C.get (f 1) (f 2) (f.injective.ne (by decide))
    let c := C.get (f 2) (f 0) (f.injective.ne (by decide))
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  let A := triangleEdge 0 1 (by decide)
  let B := triangleEdge 1 2 (by decide)
  let D := triangleEdge 2 0 (by decide)
  let F := EdgeLabeling.pullback C f.toHom
  change Function.Injective F ↔ F A ≠ F B ∧ F B ≠ F D ∧ F D ≠ F A
  constructor
  · intro h; exact ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide)⟩
  · rintro ⟨ab, bd, da⟩
    have cover : ∀ x : (⊤ : SimpleGraph (Fin 3)).edgeSet, x = A ∨ x = B ∨ x = D := by decide
    intro x y eq
    rcases cover x with rfl | rfl | rfl <;> rcases cover y with rfl | rfl | rfl <;> grind

private lemma noRainbowTriangle_iff_no_rainbow_copy {V K : Type*} (C : TopEdgeLabeling V K) :
    C.NoRainbowTriangle ↔
    ∀ f : (⊤ : SimpleGraph (Fin 3)).Copy (⊤ : SimpleGraph V), ¬ IsRainbow f.toHom C := by
  classical
  constructor
  · intro h f hf
    have abc := (triangle_copy_rainbow_iff C f).mp hf
    have t := h (f 0) (f 1) (f 2) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.injective.ne (by decide))
    exact t.elim abc.1 (fun z ↦ z.elim abc.2.1 abc.2.2)
  · intro h x y z xy yz zx
    let g : Fin 3 → V := ![x, y, z]
    have inj : Function.Injective g := by
      intro i j eq; fin_cases i <;> fin_cases j <;> simp_all [g]
    let f : (⊤ : SimpleGraph (Fin 3)).Copy (⊤ : SimpleGraph V) := ⟨⟨g, fun h ↦ inj.ne h⟩, inj⟩
    have miss := mt (triangle_copy_rainbow_iff C f).mpr (h f)
    change ¬ (C.get x y xy ≠ C.get y z yz ∧ C.get y z yz ≠ C.get z x zx ∧
      C.get z x zx ≠ C.get x y xy) at miss
    tauto

-- Check the extremal statement against the project's anti-Ramsey number (which requires
-- a surjective coloring into exactly Fin n). Relabel the actually-used colors.
example (n : ℕ) : antiRamseyNum (⊤ : SimpleGraph (Fin 3)) (n + 1) = n := by
  classical
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨C, safe, size⟩ := exists_noRainbowTriangle_ncard_range n
    let e : Set.range C ≃ Fin n := Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, size])
    let D : TopEdgeLabeling (Fin (n + 1)) (Fin n) := e ∘ Set.rangeFactorization C
    have onto : Function.Surjective D := e.surjective.comp Set.rangeFactorization_surjective
    refine ⟨D, onto, (noRainbowTriangle_iff_no_rainbow_copy D).mp ?_⟩
    intro x y z xy yz zx
    have same {a b : (⊤ : SimpleGraph (Fin (n + 1))).edgeSet} (eq : C a = C b) : D a = D b :=
      congrArg e (Subtype.ext eq)
    exact (safe x y z xy yz zx).imp same (fun h ↦ h.imp same same)
  · rintro k ⟨C, onto, notRainbow⟩
    have bound := ((noRainbowTriangle_iff_no_rainbow_copy C).mpr notRainbow).ncard_range_le
    simpa only [onto.range_eq, Set.ncard_univ, Nat.card_fin, Fintype.card_fin,
      Nat.add_sub_cancel] using bound
