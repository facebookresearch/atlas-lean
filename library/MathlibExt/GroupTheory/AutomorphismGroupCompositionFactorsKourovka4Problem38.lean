/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
public import MathlibExt.GroupTheory.UpperCompositionFactorsKourovka11Problem57

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.Ring

/-!
# Automorphism groups of class-two groups of prime exponent

`everySimpleGroupCompositionFactorOfAutClassTwo_holds` realizes each finite simple
group as a composition factor of an automorphism group of a finite group of class two
and exponent three. The directed, labeled Cayley graph is encoded by an ordinary graph
whose automorphism group maps onto the original group. A class-two group constructed
from this graph has centralizers that recover its vertices and commutation relations
that recover its edges. Relabeling coordinates lifts each graph automorphism.
-/

namespace MathlibExt.GroupTheory.AutomorphismGroupCompositionFactorsKourovka4Problem38Wanted

@[expose] public section

open MathlibExt.GroupTheory.UpperCompositionFactorsKourovka11Problem57Wanted

/-- The affirmative answer to Kourovka Problem 4.38 (V. D. Mazurov). Every finite simple group
`S` is a composition factor of `Aut(G)` for some finite group `G` of prime exponent `p` and
nilpotency class exactly `2` (`γ₃(G) = 1 ≠ γ₂(G)`). -/
def everySimpleGroupCompositionFactorOfAutClassTwo : Prop :=
  ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S →
    ∃ (p : ℕ) (G : Type) (_ : Group G) (_ : Finite G), p.Prime ∧ (∀ g : G, g ^ p = 1) ∧
      (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ ∧ (⊤ : Subgroup G).lowerCentralSeries 1 ≠ ⊥ ∧
      IsCompositionFactor S (MulAut G)

end

section Helpers

open scoped commutatorElement

variable {V : Type} {Γ : SimpleGraph V}

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- A graph group with two auxiliary coordinates per vertex. Its last two fields are central. -/
private structure GraphGroup (Γ : SimpleGraph V) where
  vertex : V → ZMod 3
  leaf : V → Fin 2 → ZMod 3
  edge : V → V → ZMod 3
  tag : V → Fin 2 → ZMod 3

private lemma GraphGroup.ext {a b : GraphGroup Γ}
    (hv : a.vertex = b.vertex) (hl : a.leaf = b.leaf)
    (he : a.edge = b.edge) (ht : a.tag = b.tag) : a = b := by
  cases a
  cases b
  congr

private instance [Finite V] : Finite (GraphGroup Γ) :=
  Finite.of_injective (fun a => (a.vertex, a.leaf, a.edge, a.tag))
    (fun _ _ h => GraphGroup.ext (congrArg Prod.fst h) (congrArg (fun t => t.2.1) h)
      (congrArg (fun t => t.2.2.1) h) (congrArg (fun t => t.2.2.2) h))

open Classical in
private noncomputable def weight (Γ : SimpleGraph V) (i j : V) : ZMod 3 :=
  if Γ.Adj i j then 1 else 0

/-- Multiplication by the graph's bilinear cocycle. -/
private noncomputable def graphMul (a b : GraphGroup Γ) : GraphGroup Γ :=
  ⟨a.vertex + b.vertex, a.leaf + b.leaf,
    fun i j => a.edge i j + b.edge i j + weight Γ i j * a.vertex i * b.vertex j,
    fun i k => a.tag i k + b.tag i k + a.vertex i * b.leaf i k⟩

/-- Inversion for the graph group. -/
private noncomputable def graphInv (a : GraphGroup Γ) : GraphGroup Γ :=
  ⟨-a.vertex, -a.leaf,
    fun i j => -a.edge i j + weight Γ i j * a.vertex i * a.vertex j,
    fun i k => -a.tag i k + a.vertex i * a.leaf i k⟩

private noncomputable instance : Group (GraphGroup Γ) where
  one := ⟨0, 0, 0, 0⟩
  mul := graphMul
  inv := graphInv
  mul_assoc a b c := by
    change graphMul (graphMul a b) c = graphMul a (graphMul b c)
    apply GraphGroup.ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · funext i j
      simp only [graphMul, Pi.add_apply]
      ring
    · funext i k
      simp only [graphMul, Pi.add_apply]
      ring
  one_mul a := by
    change graphMul ⟨0, 0, 0, 0⟩ a = a
    apply GraphGroup.ext <;> simp [graphMul]
  mul_one a := by
    change graphMul a ⟨0, 0, 0, 0⟩ = a
    apply GraphGroup.ext <;> simp [graphMul]
  inv_mul_cancel a := by
    change graphMul (graphInv a) a = ⟨0, 0, 0, 0⟩
    apply GraphGroup.ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · funext i j
      simp only [graphMul, graphInv, Pi.neg_apply, Pi.zero_apply]
      ring
    · funext i k
      simp only [graphMul, graphInv, Pi.neg_apply, Pi.zero_apply]
      ring

@[simp] private lemma one_tag (i : V) (k : Fin 2) :
    (1 : GraphGroup Γ).tag i k = 0 := rfl

@[simp] private lemma mul_tag (a b : GraphGroup Γ) (i : V) (k : Fin 2) :
    (a * b).tag i k = a.tag i k + b.tag i k + a.vertex i * b.leaf i k := rfl

private lemma pow_three (a : GraphGroup Γ) : a ^ (3 : ℕ) = 1 := by
  have h (x : ZMod 3) : x + x + x = 0 := by
    rw [← two_mul, ← add_one_mul]
    exact zero_mul x
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]
  apply GraphGroup.ext
  · funext i
    exact h _
  · funext i k
    exact h _
  · funext i j
    change a.edge i j + a.edge i j + weight Γ i j * a.vertex i * a.vertex j +
      a.edge i j + weight Γ i j * (a.vertex i + a.vertex i) * a.vertex j = 0
    rw [show a.edge i j + a.edge i j + weight Γ i j * a.vertex i * a.vertex j +
      a.edge i j + weight Γ i j * (a.vertex i + a.vertex i) * a.vertex j =
      (a.edge i j + weight Γ i j * a.vertex i * a.vertex j) +
      (a.edge i j + weight Γ i j * a.vertex i * a.vertex j) +
      (a.edge i j + weight Γ i j * a.vertex i * a.vertex j) by ring]
    exact h _
  · funext i k
    change a.tag i k + a.tag i k + a.vertex i * a.leaf i k +
      a.tag i k + (a.vertex i + a.vertex i) * a.leaf i k = 0
    rw [show a.tag i k + a.tag i k + a.vertex i * a.leaf i k +
      a.tag i k + (a.vertex i + a.vertex i) * a.leaf i k =
      (a.tag i k + a.vertex i * a.leaf i k) + (a.tag i k + a.vertex i * a.leaf i k) +
      (a.tag i k + a.vertex i * a.leaf i k) by ring]
    exact h _

private lemma comm_formula (a b : GraphGroup Γ) :
    ⁅a, b⁆ = ⟨0, 0,
      fun i j => weight Γ i j * (a.vertex i * b.vertex j - b.vertex i * a.vertex j),
      fun i k => a.vertex i * b.leaf i k - b.vertex i * a.leaf i k⟩ := by
  rw [commutatorElement_def]
  change graphMul (graphMul (graphMul a b) (graphInv a)) (graphInv b) = _
  apply GraphGroup.ext <;> (funext i; try funext j) <;>
    simp only [graphMul, graphInv, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] <;> ring

@[simp] private lemma comm_vertex (a b : GraphGroup Γ) (i : V) :
    (⁅a, b⁆ : GraphGroup Γ).vertex i = 0 := by rw [comm_formula]; rfl

@[simp] private lemma comm_leaf (a b : GraphGroup Γ) (i : V) (k : Fin 2) :
    (⁅a, b⁆ : GraphGroup Γ).leaf i k = 0 := by rw [comm_formula]; rfl

@[simp] private lemma comm_tag (a b : GraphGroup Γ) (i : V) (k : Fin 2) :
    (⁅a, b⁆ : GraphGroup Γ).tag i k = a.vertex i * b.leaf i k - b.vertex i * a.leaf i k := by
  rw [comm_formula]

private lemma comm_eq_one_iff (a b : GraphGroup Γ) :
    ⁅a, b⁆ = 1 ↔
      (∀ i j, weight Γ i j * (a.vertex i * b.vertex j - b.vertex i * a.vertex j) = 0) ∧
      (∀ i k, a.vertex i * b.leaf i k - b.vertex i * a.leaf i k = 0) := by
  rw [comm_formula]
  constructor
  · intro h
    exact ⟨fun i j => congrArg (fun g : GraphGroup Γ => g.edge i j) h,
      fun i k => congrArg (fun g : GraphGroup Γ => g.tag i k) h⟩
  · rintro ⟨he, ht⟩
    exact GraphGroup.ext rfl rfl (funext fun i => funext (he i))
      (funext fun i => funext (ht i))

private lemma class_le_two :
    (⊤ : Subgroup (GraphGroup Γ)).lowerCentralSeries 2 = ⊥ := by
  let K : Subgroup (GraphGroup Γ) :=
    { carrier := {a | a.vertex = 0 ∧ a.leaf = 0}
      one_mem' := ⟨rfl, rfl⟩
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        change a.vertex + b.vertex = 0 ∧ a.leaf + b.leaf = 0
        simp [ha, ha', hb, hb']
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        change -a.vertex = 0 ∧ -a.leaf = 0
        simp [ha, ha'] }
  have hK : (⊤ : Subgroup (GraphGroup Γ)).lowerCentralSeries 1 ≤ K := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero,
      Subgroup.commutator_le]
    intro a _ b _
    exact ⟨funext (comm_vertex a b), funext fun i => funext (comm_leaf a b i)⟩
  rw [eq_bot_iff, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
  intro a ha b _
  rw [Subgroup.mem_bot, comm_eq_one_iff]
  have hc : a.vertex = 0 ∧ a.leaf = 0 := hK ha
  simp [hc.1, hc.2]

/-- The vector supported at a single vertex with coefficient one. -/
private noncomputable def delta (i j : V) : ZMod 3 :=
  open Classical in if j = i then 1 else 0

/-- The group element with a single nonzero vertex coordinate. -/
private noncomputable def vertexElt (i : V) : GraphGroup Γ := ⟨delta i, 0, 0, 0⟩

/-- The group element with a single nonzero leaf coordinate. -/
private noncomputable def leafElt (i : V) (k : Fin 2) : GraphGroup Γ :=
  open Classical in ⟨0, fun j l => if j = i ∧ l = k then 1 else 0, 0, 0⟩

private lemma class_not_le_one (i : V) :
    (⊤ : Subgroup (GraphGroup Γ)).lowerCentralSeries 1 ≠ ⊥ := by
  intro h
  have hm : ⁅vertexElt (Γ := Γ) i, leafElt i 0⁆ ∈
      (⊤ : Subgroup (GraphGroup Γ)).lowerCentralSeries 1 := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [h, Subgroup.mem_bot] at hm
  have := congrArg (fun a : GraphGroup Γ => a.tag i 0) hm
  simp [vertexElt, leafElt, delta] at this


/-- The commutators of a small element have at most two nonidentity values, inverse to each
other. This condition is invariant under automorphisms. -/
private def Small (a : GraphGroup Γ) : Prop :=
  ∀ b c : GraphGroup Γ, ⁅a, b⁆ = 1 ∨ ⁅a, c⁆ = 1 ∨
    ⁅a, b⁆ = ⁅a, c⁆ ∨ ⁅a, b⁆ * ⁅a, c⁆ = 1

private lemma comm_map (f : MulAut (GraphGroup Γ)) (a b : GraphGroup Γ) :
    f ⁅a, b⁆ = ⁅f a, f b⁆ := map_commutatorElement f.toMonoidHom a b

private lemma small_map {a : GraphGroup Γ} (ha : Small a) (f : MulAut (GraphGroup Γ)) :
    Small (f a) := by
  intro b c
  obtain ⟨b, rfl⟩ := f.surjective b
  obtain ⟨c, rfl⟩ := f.surjective c
  have map_comm (d : GraphGroup Γ) :
      f ⁅a, d⁆ = ⁅f a, f d⁆ := map_commutatorElement f.toMonoidHom a d
  rcases ha b c with h | h | h | h
  · exact Or.inl (by rw [← map_comm, h, map_one])
  · exact Or.inr (Or.inl (by rw [← map_comm, h, map_one]))
  · exact Or.inr (Or.inr (Or.inl (by rw [← map_comm, ← map_comm, h])))
  · exact Or.inr (Or.inr (Or.inr (by rw [← map_comm, ← map_comm, ← map_mul, h, map_one])))

private lemma not_small_of_separation {a b c : GraphGroup Γ} {i : V} {k : Fin 2}
    (hb : (⁅a, b⁆ : GraphGroup Γ).tag i k ≠ 0)
    (hc : (⁅a, c⁆ : GraphGroup Γ).tag i k = 0) (hc' : ⁅a, c⁆ ≠ 1) : ¬ Small a := by
  intro ha
  rcases ha b c with h | h | h | h
  · exact hb (h ▸ rfl)
  · exact hc' h
  · exact hb (h ▸ hc)
  · have ht := congrArg (fun g : GraphGroup Γ => g.tag i k) h
    exact hb (by simpa only [mul_tag, hc, comm_vertex, comm_leaf, mul_zero, add_zero,
      one_tag] using ht)

private lemma small_vertex_zero {a : GraphGroup Γ} (ha : Small a) (i : V) :
    a.vertex i = 0 := by
  by_contra hi
  apply not_small_of_separation (b := leafElt i 0) (c := leafElt i 1) (i := i) (k := 0) _ _ _ ha
  · simpa [leafElt] using hi
  · simp [leafElt]
  · intro h
    have ht := congrArg (fun g : GraphGroup Γ => g.tag i 1) h
    exact hi (by simpa [leafElt] using ht)

private lemma small_leaf_unique {a : GraphGroup Γ} (ha : Small a) {i j : V}
    (hij : i ≠ j) {k : Fin 2} (hi : a.leaf i k ≠ 0) (l : Fin 2) :
    a.leaf j l = 0 := by
  by_contra hj
  apply not_small_of_separation (b := vertexElt i) (c := vertexElt j) (i := i) (k := k) _ _ _ ha
  · simpa [vertexElt, delta] using hi
  · simp [vertexElt, delta, hij]
  · intro h
    have ht := congrArg (fun g : GraphGroup Γ => g.tag j l) h
    exact hj (by simpa [vertexElt, delta] using ht)

private lemma leaf_small (i : V) (k : Fin 2) : Small (leafElt (Γ := Γ) i k) := by
  classical
  intro b c
  have h (b : GraphGroup Γ) : ⁅leafElt (Γ := Γ) i k, b⁆ =
      ⟨0, 0, 0, fun j l => if j = i ∧ l = k then -b.vertex i else 0⟩ := by
    rw [comm_formula]
    apply GraphGroup.ext
    · rfl
    · rfl
    · funext j l
      simp [leafElt]
    · funext j l
      by_cases he : j = i ∧ l = k
      · obtain ⟨rfl, rfl⟩ := he
        simp [leafElt]
      · simp [leafElt, he]
  rw [h b, h c]
  have hthree : ∀ s t : ZMod 3, s = 0 ∨ t = 0 ∨ s = t ∨ s + t = 0 := by decide
  rcases hthree (-b.vertex i) (-c.vertex i) with hb | hc | he | ha
  · exact Or.inl (GraphGroup.ext rfl rfl rfl (by funext j l; simp [hb]))
  · exact Or.inr (Or.inl (GraphGroup.ext rfl rfl rfl (by funext j l; simp [hc])))
  · exact Or.inr (Or.inr (Or.inl (by rw [he])))
  · refine Or.inr (Or.inr (Or.inr (GraphGroup.ext rfl rfl ?_ ?_)))
    · funext j l
      change (0 : ZMod 3) + 0 + weight Γ j l * 0 * 0 = 0
      simp
    · funext j l
      rw [mul_tag]
      change (if j = i ∧ l = k then -b.vertex i else 0) +
        (if j = i ∧ l = k then -c.vertex i else 0) + 0 * 0 = 0
      split_ifs <;> simp [ha]

/-- The centralizer of a noncentral small element is a vertex coordinate hyperplane. -/
private lemma small_centralizer {a : GraphGroup Γ} (ha : Small a)
    (hn : ∃ b : GraphGroup Γ, ⁅a, b⁆ ≠ 1) :
    ∃ i : V, ∀ b : GraphGroup Γ, ⁅a, b⁆ = 1 ↔ b.vertex i = 0 := by
  classical
  have hv : a.vertex = 0 := funext (small_vertex_zero ha)
  obtain ⟨i, k, hik⟩ : ∃ (i : V) (k : Fin 2), a.leaf i k ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨b, hb⟩ := hn
    exact hb ((comm_eq_one_iff a b).2 (by simp [hv, h]))
  refine ⟨i, fun b => ?_⟩
  rw [comm_eq_one_iff]
  constructor
  · intro h
    have ht := h.2 i k
    simpa [hv, hik] using ht
  · intro h
    refine ⟨by simp [hv], fun j l => ?_⟩
    by_cases hji : j = i
    · subst j
      simp [hv, h]
    · simp [hv, small_leaf_unique ha (Ne.symm hji) hik l]

private lemma leaf_centralizer (i : V) (k : Fin 2) (b : GraphGroup Γ) :
    ⁅leafElt (Γ := Γ) i k, b⁆ = 1 ↔ b.vertex i = 0 := by
  rw [comm_eq_one_iff]
  constructor
  · intro h
    simpa [leafElt] using h.2 i k
  · intro h
    refine ⟨by simp [leafElt], fun j l => ?_⟩
    by_cases hj : j = i
    · subst j
      simp [leafElt, h]
    · simp [leafElt, hj]

private lemma vertex_unique {i j : V}
    (h : ∀ a : GraphGroup Γ, a.vertex i = 0 ↔ a.vertex j = 0) : i = j := by
  by_contra hij
  simpa [vertexElt, delta, Ne.symm hij] using h (vertexElt i)

private lemma imageVertex_exists (f : MulAut (GraphGroup Γ)) (i : V) :
    ∃ j : V, ∀ b : GraphGroup Γ, ⁅f (leafElt i 0), b⁆ = 1 ↔ b.vertex j = 0 := by
  apply small_centralizer (small_map (leaf_small i 0) f)
  refine ⟨f (vertexElt i), fun h => ?_⟩
  rw [← comm_map f, ← map_one f] at h
  have hz := (leaf_centralizer i 0 (vertexElt i)).1 (f.injective h)
  simp [vertexElt, delta] at hz

/-- The image vertex is read off from the centralizer of the image of its leaf element. -/
private noncomputable def imageVertex (f : MulAut (GraphGroup Γ)) (i : V) : V :=
  (imageVertex_exists f i).choose

private lemma imageVertex_spec (f : MulAut (GraphGroup Γ)) (i : V) (a : GraphGroup Γ) :
    (f a).vertex (imageVertex f i) = 0 ↔ a.vertex i = 0 := by
  unfold imageVertex
  rw [← (imageVertex_exists f i).choose_spec (f a),
    ← comm_map f, ← map_one f, f.injective.eq_iff, leaf_centralizer]

private lemma imageVertex_unique (f : MulAut (GraphGroup Γ)) (i j : V)
    (h : ∀ a : GraphGroup Γ, (f a).vertex j = 0 ↔ a.vertex i = 0) : imageVertex f i = j := by
  apply vertex_unique (Γ := Γ)
  intro b
  obtain ⟨a, rfl⟩ := f.surjective b
  exact (imageVertex_spec f i a).trans (h a).symm

private lemma imageVertex_one (i : V) : imageVertex (1 : MulAut (GraphGroup Γ)) i = i :=
  imageVertex_unique 1 i i (fun _ => Iff.rfl)

private lemma imageVertex_mul (f g : MulAut (GraphGroup Γ)) (i : V) :
    imageVertex (f * g) i = imageVertex f (imageVertex g i) :=
  imageVertex_unique (f * g) i _ fun a =>
    (imageVertex_spec f _ (g a)).trans (imageVertex_spec g i a)

/-- The induced permutation of the coordinate hyperplanes. -/
private noncomputable def vertexPerm (f : MulAut (GraphGroup Γ)) : V ≃ V where
  toFun := imageVertex f
  invFun := imageVertex f⁻¹
  left_inv i := by rw [← imageVertex_mul, inv_mul_cancel, imageVertex_one]
  right_inv i := by rw [← imageVertex_mul, mul_inv_cancel, imageVertex_one]


/-- An element whose vertex coordinates are supported exactly at one vertex. -/
private def OnAxis (a : GraphGroup Γ) (i : V) : Prop :=
  a.vertex i ≠ 0 ∧ ∀ j, j ≠ i → a.vertex j = 0

private lemma vertexElt_onAxis (i : V) : OnAxis (vertexElt (Γ := Γ) i) i := by
  refine ⟨by simp [vertexElt, delta], fun j hj => ?_⟩
  simp [vertexElt, delta, hj]

private lemma onAxis_map (f : MulAut (GraphGroup Γ)) (a : GraphGroup Γ) (i : V) :
    OnAxis (f a) (vertexPerm f i) ↔ OnAxis a i := by
  have hz (j : V) : (f a).vertex (vertexPerm f j) = 0 ↔ a.vertex j = 0 :=
    imageVertex_spec f j a
  constructor
  · intro h
    exact ⟨(hz i).not.mp h.1,
      fun j hj => (hz j).mp (h.2 _ (fun he => hj ((vertexPerm f).injective he)))⟩
  · intro h
    refine ⟨(hz i).not.mpr h.1, fun j hj => ?_⟩
    obtain ⟨k, rfl⟩ := (vertexPerm f).surjective j
    exact (hz k).mpr (h.2 k (fun he => hj (congrArg (vertexPerm f) he)))

/-- Nonadjacent axes have commuting representatives. -/
private lemma not_adj_iff (i j : V) :
    ¬ Γ.Adj i j ↔ ∃ a b : GraphGroup Γ, OnAxis a i ∧ OnAxis b j ∧ ⁅a, b⁆ = 1 := by
  constructor
  · intro h
    refine ⟨vertexElt i, vertexElt j, vertexElt_onAxis i, vertexElt_onAxis j,
      (comm_eq_one_iff _ _).2 ⟨fun u v => ?_, by simp [vertexElt]⟩⟩
    have hz (a b : V) (hab : ¬ Γ.Adj a b) : weight Γ u v * (delta a u * delta b v) = 0 := by
      by_cases hu : u = a
      · subst u
        by_cases hv : v = b
        · subst v
          simp [weight, hab]
        · simp [delta, hv]
      · simp [delta, hu]
    have hs : ¬ Γ.Adj j i := fun hj => h hj.symm
    change weight Γ u v * (delta i u * delta j v - delta j u * delta i v) = 0
    simp only [mul_sub, hz i j h, hz j i hs, sub_zero]
  · rintro ⟨a, b, ha, hb, hc⟩ hij
    have hn : i ≠ j := hij.ne
    have he := (comm_eq_one_iff a b).1 hc |>.1 i j
    have hzero : a.vertex i * b.vertex j = 0 := by
      simpa [weight, hij, hb.2 i hn, ha.2 j hn.symm] using he
    exact (mul_ne_zero ha.1 hb.1) hzero

/-- The subgroup of vertex permutations that preserve adjacency. -/
private def graphPerm (Γ : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {e | ∀ i j, Γ.Adj (e i) (e j) ↔ Γ.Adj i j}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {e f} he hf i j => (he (f i) (f j)).trans (hf i j)
  inv_mem' := by
    intro e he i j
    simpa using (he (e.symm i) (e.symm j)).symm

private lemma graphPerm_adj (e : graphPerm Γ) (i j : V) :
    Γ.Adj (e.val i) (e.val j) ↔ Γ.Adj i j := e.property i j

/-- Every automorphism of the group induces an automorphism of the graph. -/
private noncomputable def graphAction : MulAut (GraphGroup Γ) →* graphPerm Γ where
  toFun f :=
    ⟨vertexPerm f, by
        intro i j
        rw [← not_iff_not, not_adj_iff, not_adj_iff]
        constructor
        · rintro ⟨a, b, ha, hb, hc⟩
          obtain ⟨a, rfl⟩ := f.surjective a
          obtain ⟨b, rfl⟩ := f.surjective b
          refine ⟨a, b, (onAxis_map f a i).1 ha, (onAxis_map f b j).1 hb, ?_⟩
          rw [← comm_map f, ← map_one f] at hc
          exact f.injective hc
        · rintro ⟨a, b, ha, hb, hc⟩
          refine ⟨f a, f b, (onAxis_map f a i).2 ha, (onAxis_map f b j).2 hb, ?_⟩
          rw [← comm_map f, hc, map_one]⟩
  map_one' := Subtype.ext (Equiv.ext imageVertex_one)
  map_mul' f g := Subtype.ext (Equiv.ext (imageVertex_mul f g))

private lemma weight_relabel (e : graphPerm Γ) (i j : V) :
    weight Γ (e.val i) (e.val j) = weight Γ i j := by
  have h : Γ.Adj (e.val i) (e.val j) ↔ Γ.Adj i j := graphPerm_adj e i j
  unfold weight
  split_ifs <;> simp_all

/-- Coordinate relabeling lifts a graph automorphism to a group automorphism. -/
private noncomputable def liftGraphAut (e : graphPerm Γ) : MulAut (GraphGroup Γ) where
  toFun a := ⟨fun i => a.vertex (e.val.symm i), fun i => a.leaf (e.val.symm i),
    fun i j => a.edge (e.val.symm i) (e.val.symm j), fun i => a.tag (e.val.symm i)⟩
  invFun a := ⟨fun i => a.vertex (e.val i), fun i => a.leaf (e.val i),
    fun i j => a.edge (e.val i) (e.val j), fun i => a.tag (e.val i)⟩
  left_inv a := by
    apply GraphGroup.ext <;> (funext i; try funext j) <;> simp
  right_inv a := by
    apply GraphGroup.ext <;> (funext i; try funext j) <;> simp
  map_mul' a b := by
    apply GraphGroup.ext
    · rfl
    · rfl
    · funext i j
      change a.edge (e.val.symm i) (e.val.symm j) + b.edge (e.val.symm i) (e.val.symm j) +
        weight Γ (e.val.symm i) (e.val.symm j) * a.vertex (e.val.symm i) * b.vertex (e.val.symm j) =
        a.edge (e.val.symm i) (e.val.symm j) + b.edge (e.val.symm i) (e.val.symm j) +
        weight Γ i j * a.vertex (e.val.symm i) * b.vertex (e.val.symm j)
      exact congrArg (fun w => _ + w * _ * _) (weight_relabel e⁻¹ i j)
    · rfl

private lemma graphAction_surjective : Function.Surjective (graphAction (Γ := Γ)) := by
  intro e
  refine ⟨liftGraphAut e, Subtype.ext (Equiv.ext fun i => ?_)⟩
  change imageVertex (liftGraphAut e) i = e.val i
  apply imageVertex_unique
  intro a
  change a.vertex (e.val.symm (e.val i)) = 0 ↔ a.vertex i = 0
  rw [Equiv.symm_apply_apply]

section CayleyGraph

variable {S : Type} [Group S]

/-- The original vertices and the two interior vertices of each directed Cayley edge. -/
private inductive CayleyNode (S : Type)
  | vertex (x : S)
  | tail (x g : S)
  | head (x g : S)

private instance [Finite S] : Finite (CayleyNode S) :=
  Finite.of_injective
    (fun b => match b with
      | .vertex x => (Sum.inl x : S ⊕ ((S × S) ⊕ (S × S)))
      | .tail x g => Sum.inr (Sum.inl (x, g))
      | .head x g => Sum.inr (Sum.inr (x, g)))
    (by intro a b h; cases a <;> cases b <;> simp_all)

/-- Each directed edge has differently colored interior vertices. The tail records its label. -/
private def cayleyColor (code : S ↪ ℕ) : CayleyNode S → ℕ
  | .vertex _ => 0
  | .tail _ g => code g + 2
  | .head _ _ => 1

/-- A colored graph with two or more pendant vertices at each original vertex. -/
private abbrev CayleyVertex (code : S ↪ ℕ) :=
  CayleyNode S ⊕ (Σ b : CayleyNode S, Fin (cayleyColor code b + 2))

/-- Replace the arrow from `x` to `x * g` by a path through its tail and head. -/
private def cayleyAdj : CayleyNode S → CayleyNode S → Prop
  | .vertex x, .tail y _ => x = y
  | .tail x _, .vertex y => y = x
  | .vertex x, .head y g => x = y * g
  | .head x g, .vertex y => y = x * g
  | .tail x g, .head y h => x = y ∧ g = h
  | .head x g, .tail y h => y = x ∧ h = g
  | _, _ => False

/-- The ordinary graph formed by attaching pendant vertices to encode the colors. -/
private def cayleyGraph (code : S ↪ ℕ) : SimpleGraph (CayleyVertex code) where
  Adj x y := match x, y with
    | .inl a, .inl b => cayleyAdj a b
    | .inl a, .inr b => a = b.1
    | .inr a, .inl b => b = a.1
    | .inr _, .inr _ => False
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · rename_i a b
      cases a <;> cases b <;> exact h
    all_goals exact h
  loopless := by
    constructor
    intro x h
    cases x with
    | inl b => cases b <;> exact h
    | inr _ => exact h

variable {code : S ↪ ℕ}

/-- The nonpendant vertices are exactly those with two distinct neighbors. -/
private lemma cayley_base_iff (v : CayleyVertex code) :
    (∃ b, v = Sum.inl b) ↔ ∃ u w, (cayleyGraph code).Adj v u ∧
      (cayleyGraph code).Adj v w ∧ u ≠ w := by
  cases v with
  | inl b =>
    constructor
    · intro _
      let k : Fin (cayleyColor code b + 2) := ⟨0, by omega⟩
      let l : Fin (cayleyColor code b + 2) := ⟨1, by omega⟩
      refine ⟨Sum.inr ⟨b, k⟩, Sum.inr ⟨b, l⟩, rfl, rfl, fun h => ?_⟩
      have he := congrArg (fun t => t.2.val) (Sum.inr.inj h)
      exact Nat.zero_ne_one he
    · intro _
      exact ⟨b, rfl⟩
  | inr b =>
    constructor
    · rintro ⟨a, ha⟩
      cases ha
    · rintro ⟨u, w, hu, hw, hn⟩
      cases u with
      | inl a =>
        cases w with
        | inl c =>
          change a = b.1 at hu
          change c = b.1 at hw
          exact (hn (congrArg Sum.inl (hu.trans hw.symm))).elim
        | inr _ => exact hw.elim
      | inr _ => exact hu.elim

private lemma cayley_base_map (e : graphPerm (cayleyGraph code)) (v : CayleyVertex code) :
    (∃ b, e.val v = Sum.inl b) ↔ ∃ b, v = Sum.inl b := by
  rw [cayley_base_iff, cayley_base_iff]
  constructor
  · rintro ⟨u, w, hu, hw, hn⟩
    obtain ⟨u, rfl⟩ := e.val.surjective u
    obtain ⟨w, rfl⟩ := e.val.surjective w
    exact ⟨u, w, (graphPerm_adj e _ _).1 hu, (graphPerm_adj e _ _).1 hw,
      fun h => hn (congrArg e.val h)⟩
  · rintro ⟨u, w, hu, hw, hn⟩
    exact ⟨e.val u, e.val w, (graphPerm_adj e _ _).2 hu, (graphPerm_adj e _ _).2 hw,
      fun h => hn (e.val.injective h)⟩

/-- The pendant neighbors of a base vertex, indexed by that vertex's color plus two. -/
private def cayleyPendants (b : CayleyNode S) :=
  {v : CayleyVertex code // (cayleyGraph code).Adj (Sum.inl b) v ∧ ¬ ∃ a, v = Sum.inl a}

private lemma cayley_pendant_card (b : CayleyNode S) :
    Nat.card (cayleyPendants (code := code) b) = cayleyColor code b + 2 := by
  let f : Fin (cayleyColor code b + 2) → cayleyPendants (code := code) b :=
    fun k => ⟨Sum.inr ⟨b, k⟩, rfl, by simp⟩
  have hf : Function.Bijective f := by
    constructor
    · intro k l h
      exact Fin.ext (congrArg (fun t => t.2.val) (Sum.inr.inj (congrArg Subtype.val h)))
    · rintro ⟨v, hv, hp⟩
      cases v with
      | inl a => exact (hp ⟨a, rfl⟩).elim
      | inr v =>
        obtain ⟨a, k⟩ := v
        change b = a at hv
        subst a
        exact ⟨k, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

private lemma cayley_color_map (e : graphPerm (cayleyGraph code)) {a b : CayleyNode S}
    (h : e.val (Sum.inl a) = Sum.inl b) : cayleyColor code b = cayleyColor code a := by
  have hm (v : CayleyVertex code) :
      ((cayleyGraph code).Adj (Sum.inl b) (e.val v) ∧ ¬ ∃ c, e.val v = Sum.inl c) ↔
      ((cayleyGraph code).Adj (Sum.inl a) v ∧ ¬ ∃ c, v = Sum.inl c) := by
    rw [← h, graphPerm_adj e, cayley_base_map e]
  let f : cayleyPendants (code := code) a → cayleyPendants (code := code) b :=
    fun v => ⟨e.val v.val, (hm v.val).2 v.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v huv
      exact Subtype.ext (e.val.injective (congrArg Subtype.val huv))
    · rintro ⟨v, hv⟩
      obtain ⟨u, rfl⟩ := e.val.surjective v
      exact ⟨⟨u, (hm u).1 hv⟩, rfl⟩
  have hc := Nat.card_congr (Equiv.ofBijective f hf)
  rw [cayley_pendant_card, cayley_pendant_card] at hc
  omega

private lemma cayley_image_exists (e : graphPerm (cayleyGraph code)) (x : S) :
    ∃ y, e.val (Sum.inl (.vertex x)) = Sum.inl (.vertex y) := by
  obtain ⟨b, hb⟩ := (cayley_base_map e _).2 ⟨.vertex x, rfl⟩
  have hc := cayley_color_map e hb
  cases b with
  | vertex y => exact ⟨y, hb⟩
  | tail y g => simp [cayleyColor] at hc
  | head y g => simp [cayleyColor] at hc

/-- The permutation of the original Cayley vertices. -/
private noncomputable def cayleyImage (e : graphPerm (cayleyGraph code)) (x : S) : S :=
  (cayley_image_exists e x).choose

private lemma cayley_image_spec (e : graphPerm (cayleyGraph code)) (x : S) :
    e.val (Sum.inl (.vertex x)) = Sum.inl (.vertex (cayleyImage e x)) :=
  (cayley_image_exists e x).choose_spec

private lemma cayley_image_mul (e : graphPerm (cayleyGraph code)) (x g : S) :
    cayleyImage e (x * g) = cayleyImage e x * g := by
  obtain ⟨t, ht⟩ := (cayley_base_map e _).2 ⟨.tail x g, rfl⟩
  obtain ⟨h, hh⟩ := (cayley_base_map e _).2 ⟨.head x g, rfl⟩
  have hct := cayley_color_map e ht
  have hch := cayley_color_map e hh
  have hxt := (graphPerm_adj e (Sum.inl (.vertex x)) (Sum.inl (.tail x g))).2 rfl
  have hth := (graphPerm_adj e (Sum.inl (.tail x g)) (Sum.inl (.head x g))).2 ⟨rfl, rfl⟩
  have hhx := (graphPerm_adj e (Sum.inl (.head x g)) (Sum.inl (.vertex (x * g)))).2 rfl
  rw [cayley_image_spec e x, ht] at hxt
  rw [ht, hh] at hth
  rw [hh, cayley_image_spec e (x * g)] at hhx
  cases t with
  | vertex y => simp [cayleyColor] at hct
  | head y k =>
    change 1 = code g + 2 at hct
    omega
  | tail y k =>
    cases h with
    | vertex z => simp [cayleyColor] at hch
    | tail z l =>
      change code l + 2 = 1 at hch
      omega
    | head z l =>
      change code k + 2 = code g + 2 at hct
      have hk : k = g := code.injective (by omega)
      change cayleyImage e x = y at hxt
      change y = z ∧ k = l at hth
      change cayleyImage e (x * g) = z * l at hhx
      rw [hhx, hxt, hth.1, ← hth.2, hk]

/-- The action on Cayley vertices gives a homomorphism by evaluation at the identity. -/
private noncomputable def cayleyAut : graphPerm (cayleyGraph code) →* S where
  toFun e := cayleyImage e 1
  map_one' := by
    have h := cayley_image_spec (1 : graphPerm (cayleyGraph code)) 1
    exact (CayleyNode.vertex.inj (Sum.inl.inj h)).symm
  map_mul' e f := by
    have h := cayley_image_spec (e * f) 1
    change e.val (f.val (Sum.inl (.vertex 1))) = _ at h
    rw [cayley_image_spec f, cayley_image_spec e] at h
    have he := CayleyNode.vertex.inj (Sum.inl.inj h)
    exact he.symm.trans (by simpa only [one_mul] using cayley_image_mul e 1 (cayleyImage f 1))

/-- Left translation extends to the interior nodes of the directed Cayley edges. -/
private def translateNode (s : S) : CayleyNode S ≃ CayleyNode S where
  toFun
    | .vertex x => .vertex (s * x)
    | .tail x g => .tail (s * x) g
    | .head x g => .head (s * x) g
  invFun
    | .vertex x => .vertex (s⁻¹ * x)
    | .tail x g => .tail (s⁻¹ * x) g
    | .head x g => .head (s⁻¹ * x) g
  left_inv b := by cases b <;> simp [← mul_assoc]
  right_inv b := by cases b <;> simp [← mul_assoc]

private lemma translate_color (s : S) (b : CayleyNode S) :
    cayleyColor code (translateNode s b) = cayleyColor code b := by cases b <;> rfl

private lemma translate_adj (s : S) (a b : CayleyNode S) :
    cayleyAdj (translateNode s a) (translateNode s b) ↔ cayleyAdj a b := by
  cases a <;> cases b <;> simp [translateNode, cayleyAdj, mul_assoc]

/-- Left translation lifts to the entire graph, carrying pendant indices along unchanged. -/
private def translateGraph (s : S) : graphPerm (cayleyGraph code) := by
  let e := translateNode s
  let f (b : CayleyNode S) :
      Fin (cayleyColor code b + 2) ≃ Fin (cayleyColor code (e b) + 2) :=
    finCongr (congrArg (· + 2) (translate_color s b).symm)
  refine ⟨Equiv.sumCongr e (Equiv.sigmaCongr e f), ?_⟩
  rintro (a | a) (b | b)
  · exact translate_adj s a b
  · exact e.injective.eq_iff
  · exact e.injective.eq_iff
  · exact Iff.rfl

private lemma cayleyAut_surjective : Function.Surjective (cayleyAut (code := code)) := by
  intro s
  refine ⟨translateGraph s, ?_⟩
  have h := cayley_image_spec (translateGraph (code := code) s) 1
  change (Sum.inl (CayleyNode.vertex (s * 1)) : CayleyVertex code) =
    Sum.inl (CayleyNode.vertex (cayleyImage (translateGraph s) 1)) at h
  exact (CayleyNode.vertex.inj (Sum.inl.inj h)).symm.trans (mul_one s)

end CayleyGraph

end Helpers

@[expose] public section

/--
Resolved true: Beletskiĭ shows that every finite simple group is a composition factor of the
automorphism group of some finite nilpotent group of class `2` and prime exponent; the Kourovka
Archive answers 4.38 "Any finite simple group can be such a composition factor". Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.38 (V. D. Mazurov) (not read; unverified);
resolution: P. M. Beletskiĭ, The automorphism groups of finite class-two nilpotent groups with prime
exponent, Russian Math. Surveys 35 (1980), no. 6, 85-86, Kourovka Archive of Solved Problems,
Problem 4.38: Any finite simple group can be such a composition factor,
https://doi.org/10.1070/RM1980v035n06ABEH001977 (not read; unverified).
-/
public theorem everySimpleGroupCompositionFactorOfAutClassTwo_holds :
    everySimpleGroupCompositionFactorOfAutClassTwo := by
  intro S _ _ _
  let code : S ↪ ℕ := (Finite.equivFin S).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  let Γ := cayleyGraph code
  refine ⟨3, GraphGroup Γ, inferInstance, inferInstance, by decide, pow_three,
    class_le_two, class_not_le_one (Γ := Γ) (Sum.inl (CayleyNode.vertex (1 : S))), ?_⟩
  let φ : (⊤ : Subgroup (MulAut (GraphGroup Γ))) →* S :=
    (cayleyAut (code := code)).comp (graphAction.comp Subgroup.topEquiv.toMonoidHom)
  refine ⟨⊤, Subgroup.IsSubnormal.top, φ, ?_⟩
  change Function.Surjective (cayleyAut (code := code) ∘ graphAction ∘ Subgroup.topEquiv)
  exact cayleyAut_surjective.comp (graphAction_surjective.comp Subgroup.topEquiv.surjective)

end

end MathlibExt.GroupTheory.AutomorphismGroupCompositionFactorsKourovka4Problem38Wanted
