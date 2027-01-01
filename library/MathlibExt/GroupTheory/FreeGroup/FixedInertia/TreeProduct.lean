/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.FixedInertia.FlagChains
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset

/-!
# Ordered flags in products of Cayley trees

In each coordinate one may stay put or follow a positive edge. A flag is a list
of distinct tuples in which each earlier tuple can reach each later one in such
a step. For finitely many coordinates, removing the last letter at maximal depth
in two stages according to its sign contracts any finite set of tuples.
-/

noncomputable section

namespace FreeGroup.FixedInertia

variable {G J I : Type} [Group G] (a : FreeGroupBasis J G)

/-- Equality or a positive edge in the Cayley graph of a free basis. -/
@[expose] public def step (x y : G) : Prop := x = y ∨ ∃ j, y = x * a j

/-- The coordinatewise relation of equality or one positive edge for a free basis. -/
@[expose] public def boxStep (x y : I → G) : Prop := ∀ i, step a (x i) (y i)

/-- In a triangle of positive steps for a free basis, at least one of the two
successive steps is stationary. -/
public theorem step_triangle {x y z : G} (h : step a x y) (k : step a y z)
    (l : step a x z) : x = y ∨ y = z := by
  let f := a.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))
  have he (u v : G) (hu : step a u v) :
      u = v ∨ (f v).toAdd = (f u).toAdd + 1 := by
    rcases hu with rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (by simp [f])
  rcases he _ _ h with e | e
  · exact Or.inl e
  rcases he _ _ k with d | d
  · exact Or.inr d
  rcases he _ _ l with rfl | _ <;> omega

/-- The positive step relation of a free basis is antisymmetric. -/
public theorem step_antisymm (x y : G) (h : step a x y) (k : step a y x) : x = y :=
  (step_triangle a h k (Or.inl rfl)).elim id Eq.symm

/-- The coordinatewise positive step relation of a free basis is antisymmetric. -/
public theorem boxStep_antisymm (x y : I → G) (h : boxStep a x y) (k : boxStep a y x) :
    x = y := funext fun i => step_antisymm a _ _ (h i) (k i)

/-- In a product over finitely many coordinates a flag for the positive step relation
has at most as many entries as there are subsets of the coordinate set. -/
public theorem flag_length [Fintype I] {n : ℕ}
    (t : Flag (boxStep a (I := I)) n) : n ≤ Fintype.card (Finset I) := by
  classical
  obtain ⟨l, rfl, hr, hd⟩ := t
  cases l with
  | nil => exact Nat.zero_le _
  | cons x l =>
    let u (y : I → G) := Finset.univ.filter fun i => x i = y i
    have hx (y) (hy : y ∈ x :: l) : boxStep a x y := by
      rcases List.mem_cons.mp hy with rfl | h
      · exact fun _ => Or.inl rfl
      · exact (List.pairwise_cons.mp hr).1 y h
    have hu : ((x :: l).map u).Nodup := by
      apply List.pairwise_map.mpr
      have hh := hr.imp₂ (fun y z h e => And.intro h e) hd
      refine hh.imp_of_mem ?_
      intro y z hy hz he e
      apply he.2
      funext i
      rcases step_triangle a (hx _ hy i) (he.1 i) (hx _ hz i) with h | h
      · have h' : i ∈ u z := e ▸ (show i ∈ u y by simp [u, h])
        exact h.symm.trans (Finset.mem_filter.mp h').2
      · exact h
    simpa only [List.toFinset_card_of_nodup hu, List.length_map] using
      Finset.card_le_univ ((x :: l).map u).toFinset

section Truncation

variable [DecidableEq J]

private def depth (x : G) := (a.repr x).toWord.length

private def lower (n : ℕ) (x : G) : G :=
  if depth a x ≤ n then x else a.repr.symm (FreeGroup.mk (a.repr x).toWord.dropLast)

private theorem lower_depth {x : G} {n : ℕ} (h : depth a x ≤ n + 1) :
    depth a (lower a n x) ≤ n := by
  unfold lower
  split
  · assumption
  · simp only [depth, MulEquiv.apply_symm_apply, FreeGroup.toWord_mk]
    refine FreeGroup.reduce.red.length_le.trans ?_
    rw [List.length_dropLast]
    unfold depth at h
    omega

private theorem lower_step (n : ℕ) (x : G) :
    step a (lower a n x) x ∨ step a x (lower a n x) := by
  unfold lower
  split
  · exact Or.inl (Or.inl rfl)
  next h =>
    have hx : (a.repr x).toWord ≠ [] := by
      intro e
      simp [depth, e] at h
    obtain ⟨j, b, he⟩ : ∃ j b, (a.repr x).toWord =
        (a.repr x).toWord.dropLast ++ [(j, b)] := by
      exact ⟨_, _, (List.dropLast_append_getLast hx).symm⟩
    have hm := congrArg FreeGroup.mk he
    rw [FreeGroup.mk_toWord, ← FreeGroup.mul_mk] at hm
    cases b with
    | true =>
      left
      right
      refine ⟨j, a.repr.injective ?_⟩
      rw [_root_.map_mul, MulEquiv.apply_symm_apply, a.repr_apply_coe]
      exact hm
    | false =>
      right
      right
      refine ⟨j, a.repr.injective ?_⟩
      rw [MulEquiv.apply_symm_apply, _root_.map_mul, a.repr_apply_coe]
      change a.repr x = _ * (FreeGroup.of j)⁻¹ at hm
      exact (eq_mul_inv_iff_mul_eq.mp hm).symm

private theorem lower_edge {n : ℕ} {x y : G} (hx : depth a x ≤ n + 1)
    (hy : depth a y ≤ n + 1) (h : step a x y) (hne : x ≠ y) :
    (lower a n x = x ∧ lower a n y = y) ∨
    (lower a n x = y ∧ lower a n y = y) ∨ (lower a n x = x ∧ lower a n y = x) := by
  obtain ⟨j, he⟩ := h.resolve_left hne
  have hw : (a.repr y).toWord = if (a.repr x).toWord.getLast? = some (j, false)
      then (a.repr x).toWord.dropLast else (a.repr x).toWord ++ [(j, true)] := by
    rw [he, _root_.map_mul, a.repr_apply_coe, FreeGroup.of, FreeGroup.toWord_mul_mk_eq,
      List.concat_eq_append]
    rfl
  by_cases h' : depth a x ≤ n ∧ depth a y ≤ n
  · exact Or.inl ⟨ite_eq_left h'.1, ite_eq_left h'.2⟩
  right
  split at hw
  · have hh : depth a y = depth a x - 1 := by rw [depth, hw, List.length_dropLast]; rfl
    have h₁ : ¬depth a x ≤ n := by omega
    have h₂ : depth a y ≤ n := by omega
    left
    refine ⟨?_, ite_eq_left h₂⟩
    rw [lower, ite_eq_right h₁, ← hw, FreeGroup.mk_toWord, MulEquiv.symm_apply_apply]
  · have hh : depth a y = depth a x + 1 := by simp [depth, hw]
    have h₁ : depth a x ≤ n := by omega
    have h₂ : ¬depth a y ≤ n := by omega
    right
    refine ⟨ite_eq_left h₁, ?_⟩
    rw [lower, ite_eq_right h₂, hw, List.dropLast_concat, FreeGroup.mk_toWord,
      MulEquiv.symm_apply_apply]

private theorem truncate (n : ℕ) :
    ∃ m : G → G, (∀ x, step a x (m x) ∧ step a (lower a n x) (m x)) ∧
      ∀ x y, depth a x ≤ n + 1 → depth a y ≤ n + 1 → step a x y →
        step a (lower a n x) (lower a n y) ∧ step a (m x) (m y) ∧ step a x (m y) ∧
        step a (lower a n x) (m y) := by
  classical
  let m (x : G) := if step a (lower a n x) x then x else lower a n x
  have hr (x : G) : step a x x := Or.inl rfl
  have hm (x : G) : step a x (m x) ∧ step a (lower a n x) (m x) := by
    unfold m
    split
    · exact ⟨hr _, by assumption⟩
    next h => exact ⟨(lower_step a n x).resolve_left h, hr _⟩
  refine ⟨m, hm, ?_⟩
  intro x y hx hy h
  by_cases e : x = y
  · subst y
    exact ⟨hr _, hr _, hm x⟩
  have h' : ¬step a y x := fun h' => e (step_antisymm a x y h h')
  rcases lower_edge a hx hy h e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
    simp only [m, e₁, e₂, hr, h, h', ↓reduceIte, and_self]

private theorem contract_to_one (S : Set (I → G)) (n : ℕ) (f : (I → G) → I → G)
    (hf : ∀ x ∈ S, ∀ i, depth a (f x i) ≤ n)
    (he : ∀ x ∈ S, ∀ y ∈ S, boxStep a x y → boxStep a (f x) (f y)) :
    Relation.EqvGen (Flag.Comparable (boxStep a) S) f (fun _ _ => 1) := by
  induction n generalizing f with
  | zero =>
    have h (x) (hx : x ∈ S) (i : I) : f x i = 1 := by
      have h' := hf x hx i
      simpa [depth, FreeGroup.toWord_eq_nil_iff] using h'
    apply Relation.EqvGen.rel
    exact ⟨fun x hx i => Or.inl (h x hx i), fun x hx y hy hxy =>
      ⟨he x hx y hy hxy, fun i => Or.inl (h x hx i), fun _ => Or.inl rfl⟩⟩
  | succ n ih =>
    obtain ⟨m, hm, h⟩ := truncate a n
    let g (x : I → G) (i : I) := lower a n (f x i)
    let u (x : I → G) (i : I) := m (f x i)
    have hs (x) (hx : x ∈ S) (y) (hy : y ∈ S) (e : boxStep a x y) (i : I) :=
      h _ _ (hf x hx i) (hf y hy i) (he x hx y hy e i)
    have hg (x) (hx : x ∈ S) (y) (hy : y ∈ S) (e : boxStep a x y) :
        boxStep a (g x) (g y) := fun i => (hs x hx y hy e i).1
    have hu (x) (hx : x ∈ S) (y) (hy : y ∈ S) (e : boxStep a x y) :
        boxStep a (u x) (u y) := fun i => (hs x hx y hy e i).2.1
    have hfu : Flag.Comparable (boxStep a) S f u :=
      ⟨fun _ _ _ => (hm _).1, fun x hx y hy e =>
        ⟨he x hx y hy e, fun i => (hs x hx y hy e i).2.2.1, hu x hx y hy e⟩⟩
    have hgu : Flag.Comparable (boxStep a) S g u :=
      ⟨fun _ _ _ => (hm _).2, fun x hx y hy e =>
        ⟨hg x hx y hy e, fun i => (hs x hx y hy e i).2.2.2, hu x hx y hy e⟩⟩
    exact .trans _ _ _ (.rel _ _ hfu) (.trans _ _ _ (.symm _ _ (.rel _ _ hgu))
      (ih g (fun x hx i => lower_depth a (hf x hx i)) hg))

end Truncation

/-- For the coordinatewise positive step relation of a free basis on a product
indexed by a finite type, every flag cycle of length at least two over a field
bounds. -/
public theorem box_exact [Finite I] (k : Type) [Field k] (n : ℕ)
    (z : Flag.Chains k (boxStep a (I := I)) (n + 2))
    (hz : Flag.boundary k (boxStep a) (n + 1) z = 0) :
    ∃ y, Flag.boundary k (boxStep a) (n + 2) y = z := by
  classical
  let := Fintype.ofFinite I
  apply Flag.exact_of_contraction k _ (boxStep_antisymm a) _ n z hz
  intro S
  let d (x : I → G) := Finset.univ.sup fun i => depth a (x i)
  refine ⟨fun _ => 1, contract_to_one a (I := I) (S : Set (I → G)) (S.sup d) id
    ?_ (fun _ _ _ _ h => h)⟩
  intro x hx i
  exact le_trans (Finset.le_sup (f := fun i => depth a (x i)) (Finset.mem_univ i))
    (Finset.le_sup (f := d) hx)

/-- A function on a product of Cayley trees with finitely many coordinates which is
unchanged on every positive coordinate step is constant. -/
public theorem box_constant [Finite I] {V : Type} (f : (I → G) → V)
    (hf : ∀ x y, boxStep a x y → f x = f y) (x : I → G) : f x = f 1 := by
  classical
  let := Fintype.ofFinite I
  let n := Finset.univ.sup fun i => depth a (x i)
  have h : Relation.EqvGen (Flag.Comparable (boxStep a) ({x} : Set (I → G))) id
      (fun _ _ => 1) := by
    apply contract_to_one a _ n id _ (fun _ _ _ _ he => he)
    rintro y (rfl : y = x) i
    exact Finset.le_sup (f := fun i => depth a (y i)) (Finset.mem_univ i)
  suffices ∀ u v, Relation.EqvGen (Flag.Comparable (boxStep a) ({x} : Set (I → G))) u v →
      f (u x) = f (v x) from this _ _ h
  intro u v huv
  induction huv with
  | rel u v he => exact hf _ _ (he.1 x rfl)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end FreeGroup.FixedInertia
