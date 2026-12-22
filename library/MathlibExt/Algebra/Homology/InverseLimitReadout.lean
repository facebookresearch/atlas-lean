/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Tactic

/-!
# Coherent inverse families and compatible readout images

An additive inverse tower has its actual group of coherent families. Evaluation
maps and the universal additive lift retain the original transitions. A family
of compatible readouts gives an additive map from those coherent families.
Its range lies in the intersection of the finite ranges; equality requires
coherent lifting of every element of that intersection.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace AdditiveInverseTower

variable {A : ℕ → Type u} [∀ n, AddCommGroup (A n)]
  (step : ∀ n, A (n + 1) →+ A n)

/-- The actual additive subgroup of coherent inverse families. -/
def coherentSubgroup : AddSubgroup (∀ n, A n) where
  carrier := {x | ∀ n, step n (x (n + 1)) = x n}
  zero_mem' := by
    intro n
    exact map_zero (step n)
  add_mem' := by
    intro x y hx hy n
    change step n (x (n + 1) + y (n + 1)) = x n + y n
    rw [map_add, hx n, hy n]
  neg_mem' := by
    intro x hx n
    change step n (-x (n + 1)) = -x n
    rw [map_neg, hx n]

/-- The actual inverse-family group, with the subgroup's inherited operations. -/
abbrev Coherent : Type u := ↥(coherentSubgroup step)

/-- Evaluation at an original stage is an additive map. -/
def evaluation (n : ℕ) : Coherent step →+ A n where
  toFun x := x.1 n
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Every actual family retains the original transition equation. -/
lemma evaluation_step (n : ℕ) (x : Coherent step) :
    step n (evaluation step (n + 1) x) = evaluation step n x := x.2 n

/-- Evaluation maps retain the original tower transition as additive maps. -/
lemma evaluation_comp_step (n : ℕ) :
    (step n).comp (evaluation step (n + 1)) = evaluation step n := by
  ext x
  exact x.2 n

variable {X : Type v} [AddCommGroup X]

/-- Compatible original additive maps have their actual universal family lift. -/
def lift (f : ∀ n, X →+ A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n) : X →+ Coherent step where
  toFun x := ⟨fun n => f n x, fun n =>
    congrArg (fun q : X →+ A n => q x) (hf n)⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    exact map_zero (f n)
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add (f n) x y

/-- Each evaluation of the universal lift is the original additive map. -/
lemma evaluation_lift (f : ∀ n, X →+ A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n) (n : ℕ) :
    (evaluation step n).comp (lift step f hf) = f n := by
  ext x
  rfl

/-- The original evaluations determine the universal additive lift uniquely. -/
lemma lift_unique (f : ∀ n, X →+ A n)
    (hf : ∀ n, (step n).comp (f (n + 1)) = f n)
    (g : X →+ Coherent step)
    (hg : ∀ n, (evaluation step n).comp g = f n) :
    g = lift step f hf := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  funext n
  exact congrArg (fun q : X →+ A n => q x) (hg n)

variable {A' : ℕ → Type w} [∀ n, AddCommGroup (A' n)]

/-- Original commuting tower maps give an additive map of actual coherent families. -/
def map (step' : ∀ n, A' (n + 1) →+ A' n) (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) :
    Coherent step →+ Coherent step' where
  toFun x := ⟨fun n => f n (x.1 n), by
    intro n
    calc
      step' n (f (n + 1) (x.1 (n + 1))) = f n (step n (x.1 (n + 1))) :=
        congrArg (fun q : A (n + 1) →+ A' n => q (x.1 (n + 1))) (hf n)
      _ = f n (x.1 n) := congrArg (f n) (x.2 n)⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    exact map_zero (f n)
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add (f n) (x.1 n) (y.1 n)

/-- Each mapped-family component is the original tower-map component. -/
lemma evaluation_map (step' : ∀ n, A' (n + 1) →+ A' n)
    (f : ∀ n, A n →+ A' n)
    (hf : ∀ n, (step' n).comp (f (n + 1)) = (f n).comp (step n)) (n : ℕ) :
    (evaluation step' n).comp (map step step' f hf) =
      (f n).comp (evaluation step n) := by
  ext x
  rfl

/-- Compatible original additive readouts to one fixed group. -/
structure CompatibleReadout (B : Type v) [AddCommGroup B] where
  component : ∀ n, A n →+ B
  compatible : ∀ n, (component n).comp (step n) = component (n + 1)

namespace CompatibleReadout

variable {step} {B : Type v} [AddCommGroup B]

/-- The actual coherent-family readout is its original degree-zero readout. -/
def map (r : CompatibleReadout step B) : Coherent step →+ B :=
  (r.component 0).comp (evaluation step 0)

/-- Coherence identifies the actual readout with every original finite readout. -/
lemma map_eq_component (r : CompatibleReadout step B) (x : Coherent step) (n : ℕ) :
    r.map x = r.component n (evaluation step n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      r.map x = r.component n (evaluation step n x) := ih
      _ = r.component n (step n (evaluation step (n + 1) x)) :=
        congrArg (r.component n) (evaluation_step step n x).symm
      _ = r.component (n + 1) (evaluation step (n + 1) x) :=
        congrArg (fun q : A (n + 1) →+ B => q (evaluation step (n + 1) x))
          (r.compatible n)

/-- The intersection of all original finite readout images. -/
def finiteImageIntersection (r : CompatibleReadout step B) : AddSubgroup B where
  carrier := {b | ∀ n, b ∈ (r.component n).range}
  zero_mem' := by intro n; exact (r.component n).range.zero_mem
  add_mem' := by
    intro b c hb hc n
    exact (r.component n).range.add_mem (hb n) (hc n)
  neg_mem' := by intro b hb n; exact (r.component n).range.neg_mem (hb n)

/-- The displayed intersection is the actual lattice infimum of the finite images. -/
lemma finiteImageIntersection_eq_iInf (r : CompatibleReadout step B) :
    r.finiteImageIntersection = ⨅ n, (r.component n).range := by
  apply le_antisymm
  · apply le_iInf
    intro n b hb
    exact hb n
  · intro b hb
    change ∀ n, b ∈ (r.component n).range
    intro n
    exact (iInf_le (fun m : ℕ => (r.component m).range) n) hb

/-- Every actual coherent readout value belongs to every finite readout image. -/
lemma range_le_finiteImageIntersection (r : CompatibleReadout step B) :
    r.map.range ≤ r.finiteImageIntersection := by
  intro b hb
  rcases hb with ⟨x, hx⟩
  change ∀ n, b ∈ (r.component n).range
  intro n
  exact ⟨evaluation step n x, (r.map_eq_component x n).symm.trans hx⟩

/-- Actual image membership is exactly the existence of one coherent lift. -/
lemma mem_range_iff_coherent_lift (r : CompatibleReadout step B) (b : B) :
    b ∈ r.map.range ↔
      ∃ x : Coherent step, ∀ n, r.component n (evaluation step n x) = b := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun n => (r.map_eq_component x n).symm.trans hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, hx 0⟩

/-- Equality with the finite-image infimum requires coherent lifting, not stagewise lifts. -/
lemma range_eq_finiteImageIntersection_iff (r : CompatibleReadout step B) :
    r.map.range = r.finiteImageIntersection ↔
      ∀ b, (∀ n, b ∈ (r.component n).range) →
        ∃ x : Coherent step, ∀ n, r.component n (evaluation step n x) = b := by
  constructor
  · intro h b hb
    apply (r.mem_range_iff_coherent_lift b).1
    rw [h]
    exact hb
  · intro h
    apply le_antisymm
    · exact r.range_le_finiteImageIntersection
    · intro b hb
      exact (r.mem_range_iff_coherent_lift b).2 (h b hb)

/-- A compatible family of genuine sections lifts each readout value coherently. -/
lemma map_surjective_of_compatible_sections (r : CompatibleReadout step B)
    (f : ∀ n, B →+ A n) (hf : ∀ n, (step n).comp (f (n + 1)) = f n)
    (hzero : (r.component 0).comp (f 0) = AddMonoidHom.id B) :
    Function.Surjective r.map := by
  intro b
  refine ⟨lift step f hf b, ?_⟩
  exact congrArg (fun q : B →+ B => q b) hzero

end CompatibleReadout
end AdditiveInverseTower
