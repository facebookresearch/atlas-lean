/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Ideal
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Data.Set.BoolIndicator
import Mathlib.Tactic

/-!
# Compact blocks of a supported Boolean cube

The support of a Boolean function `x` is `x ⁻¹' {true}`, the set of coordinates at which `x` is
true.
-/

public noncomputable section

open Set Function Filter Topology Order
open scoped Topology
namespace Topology.SupportIdealCube

variable {A : Type*}
local notation "B" => A → Bool
local notation "X(" J ")" => {x : B // x ⁻¹' singleton true ∈ J}

abbrev AdmitsFinite (J : Ideal (Set A)) := ∀ S : Set A, S.Finite → S ∈ J
abbrev AdmitsCountable (J : Ideal (Set A)) := ∀ S : Set A, S.Countable → S ∈ J
abbrev ClosedUnderUnions (J : Ideal (Set A)) := ∀ s : ℕ → Set A, (∀ n, s n ∈ J) → (⋃ n, s n) ∈ J

variable {J : Ideal (Set A)}

abbrev block (D : Set A) : Set B := {x | x ⁻¹' {true} ⊆ D}

lemma compact_block (D : Set A) : IsCompact (block D) := by
  have eq : block D = ⋂ i ∈ Dᶜ, {x : B | x i = false} := by
    ext x; simp only [block, mem_ofPred_eq, mem_iInter, mem_compl_iff]; constructor
    · intro h i hi; cases e : x i <;> first | rfl | exact (hi (h e)).elim
    · intro h i hi; by_contra ne; have e := h i ne; change x i = true at hi; simp [e] at hi
  rw [eq]
  exact (isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const).isCompact

@[expose]
def cut (D : Set A) (x : B) (i : A) : Bool := by classical exact if i ∈ D then x i else false

lemma support_cut (D : Set A) (x : B) : cut D x ⁻¹' {true} = x ⁻¹' {true} ∩ D := by
  classical ext i; by_cases h : i ∈ D <;> simp [cut, h]

lemma cut_cont (D : Set A) : Continuous (cut D) := by
  classical apply continuous_pi; intro i; by_cases hi : i ∈ D
  · simpa only [cut, hi, ite_true] using (continuous_apply (A := fun _ : A => Bool) i)
  · simpa only [cut, hi, ite_false] using (continuous_const (X := B) (y := false))

abbrev fill (D : Set A) (h : D ∈ J) (x : B) : X(J) :=
  ⟨cut D x, J.lower (by rw [support_cut]; exact inter_subset_right) h⟩

lemma fill_cont (D : Set A) (h : D ∈ J) : Continuous (fill D h) := (cut_cont D).subtype_mk _

lemma cuts_converge (x : B) : Tendsto (fun F : Finset A => cut F x) atTop (𝓝 x) := by
  classical apply tendsto_pi_nhds.mpr; intro i; apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_finset_mem_atTop i] with F h; simp [cut, h]

lemma dense_core (fin : AdmitsFinite J) : DenseRange (Subtype.val : X(J) → B) := by
  intro x; apply mem_closure_of_tendsto (cuts_converge x)
  exact Eventually.of_forall fun F => ⟨fill F (fin F F.finite_toSet) x, rfl⟩

lemma compact_block_in (D : Set A) (h : D ∈ J) : IsCompact {x : X(J) | x.val ⁻¹' {true} ⊆ D} := by
  apply Subtype.isCompact_iff.mpr
  convert compact_block D using 1; ext x; constructor
  · rintro ⟨p, hp, rfl⟩; exact hp
  · intro hx; exact ⟨⟨x, J.lower hx h⟩, hx, rfl⟩

/-- **An ideal-supported Boolean cube is compact exactly when it is the entire cube.**
Suppose the support ideal contains all finite subsets. Its supported points are dense in the
full Boolean cube in the product topology. Their subspace is compact if and only if the whole
index set belongs to the ideal.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20′4, 20.G–H and 20.15, printed p. 109, for context on binary product topologies only.
The ideal-level statement here is derived. -/
theorem compact_criterion (fin : AdmitsFinite J) : DenseRange (Subtype.val : X(J) → B) ∧
    (CompactSpace X(J) ↔ (Set.univ : Set A) ∈ J) := by
  refine ⟨dense_core fin, ⟨?_, ?_⟩⟩
  · intro h
    have cl : IsClosed (range (Subtype.val : X(J) → B)) :=
      (isCompact_range continuous_subtype_val).isClosed
    obtain ⟨x, eq⟩ := cl.closure_eq ▸ dense_core fin (fun _ => true)
    have m := x.property; rw [eq] at m; simpa using m
  · intro h; apply (isCompact_iff_compactSpace (s := {x : B | x ⁻¹' {true} ∈ J})).mp
    have e : {x : B | x ⁻¹' {true} ∈ J} = Set.univ :=
      eq_univ_of_forall fun x => J.lower (subset_univ _) h
    rw [e]; exact isCompact_univ

end Topology.SupportIdealCube
