/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Heyting.Regular
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.Sets.Opens
import Mathlib.Tactic

/-! # Regular open algebras under irreducible surjections -/

public noncomputable section

open Set Function Topology TopologicalSpace

namespace RegularOpenMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
local notation "RO(" X ")" => Heyting.Regular (Opens X)
local notation "reg(" U ")" => interior (closure U)
local notation "carrier(" U ")" => SetLike.coe (Heyting.Regular.val U)

private lemma regularize (V : Opens X) :
    carrier(Heyting.Regular.toRegular V) = reg((V : Set X)) := by
  change ((Vᶜᶜ : Opens X) : Set X) = _
  rw [Opens.coe_compl_eq_interior_compl,Opens.coe_compl_eq_interior_compl,
    ← closure_eq_compl_interior_compl]

private lemma fixed (V : RO(X)) : reg(carrier(V)) = carrier(V) := by
  rw [← regularize,Heyting.Regular.toRegular_coe]

/-- **Regularized inverse image of a regular open set.**

For a continuous map $f:X\to Y$, first take the inverse image of a regular open subset of
$Y$, then the interior of its closure in $X$. This is an order-preserving map between the
regular open algebras. Regular open means equal to the interior of one's closure.

Source: Marked operation derived here. For the classical compact Hausdorff regular-open
context see J. H. van der Walt, [*Category measures, the dual of $C(K)^\delta$ and hyper-Stonean
spaces*](https://arxiv.org/pdf/2102.12917v1), §3.1, p. 5, following Theorem 3.4. -/
@[expose]
def pull (f : C(X, Y)) : RO(Y) →o RO(X) where
  toFun V := Heyting.Regular.toRegular
    ⟨f ⁻¹' carrier(V), (V : Opens Y).isOpen.preimage f.continuous⟩
  monotone' V W h := Heyting.Regular.toRegular.monotone
    (show f ⁻¹' carrier(V) ⊆ f ⁻¹' carrier(W) from preimage_mono h)

private lemma pull_set (f : C(X, Y)) (V : RO(Y)) : carrier(pull f V) = reg(f ⁻¹' carrier(V)) :=
  regularize _

variable (f : C(X, Y)) (hc : IsClosedMap f) (onto : Surjective f)
variable (irr : ∀ F : Set X, F ≠ univ → IsClosed F → f '' F ≠ univ)

include irr in
private lemma fiber_open {U : Set X} (hu : IsOpen U) (hn : U.Nonempty) :
    (kernImage f U).Nonempty := by
  rw [kernImage_eq_compl]; exact nonempty_compl.mpr (irr _ (compl_ne_univ.mpr hn) hu.isClosed_compl)

include irr onto in
private lemma lift_dense {U : Set X} (hu : IsOpen U) : U ⊆ closure (f ⁻¹' kernImage f U) := by
  intro x hx; apply mem_closure_iff.mpr; intro W hw hW
  obtain ⟨y,hy⟩ := fiber_open f irr (hw.inter hu) ⟨x,hW,hx⟩; obtain ⟨z,rfl⟩ := onto y
  exact ⟨z,(hy rfl).1,kernImage_mono inter_subset_right hy⟩

include irr onto hc in
private lemma lift_regular (V : Set Y) : f ⁻¹' reg(V) ⊆ reg(f ⁻¹' V) := by
  apply interior_maximal _ (isOpen_interior.preimage f.continuous)
  intro x hx; apply mem_closure_iff.mpr; intro W hw hW
  let O := W ∩ f ⁻¹' reg(V)
  have op : IsOpen O := hw.inter (isOpen_interior.preimage f.continuous)
  obtain ⟨y,hy⟩ := fiber_open f irr op ⟨x,hW,hx⟩
  obtain ⟨z,rfl⟩ := onto y
  have inCl : f z ∈ closure V := interior_subset (hy (rfl : f z = f z)).2
  obtain ⟨y,hm,hV⟩ := mem_closure_iff.mp inCl (kernImage f O)
    (isClosedMap_iff_kernImage.mp hc op) hy
  obtain ⟨z,rfl⟩ := onto y; exact ⟨z,(hm rfl).1,hV⟩

include hc onto in
private lemma kernel_bound {V : Set Y} : kernImage f (reg(f ⁻¹' V)) ⊆ reg(V) := by
  apply interior_maximal _ (isClosedMap_iff_kernImage.mp hc isOpen_interior)
  rintro y hy; obtain ⟨z,rfl⟩ := onto y
  exact (closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage f.continuous))
    (interior_subset (hy (rfl : f z = f z)))

include hc onto irr in
/-- **The marked regular-open correspondence of a closed irreducible surjection.**

A continuous closed surjection for which no proper closed part of the source still maps onto
the target induces an order isomorphism of regular open algebras. From target to source it
is regularized inverse image. From source to target it sends $U$ to the set of $y$ whose
entire fiber is in $U$, with no further regularization. No compactness or separation axiom
is required.

Source: The marked formulas are derived here. For classical compact Hausdorff Gleason theory
see J. H. van der Walt, [*Category measures, the dual of $C(K)^\delta$ and hyper-Stonean
spaces*](https://arxiv.org/pdf/2102.12917v1), §3.1, Theorem 3.1 and the discussion after
Theorem 3.4, p. 5; that passage does not state these formulas. -/
theorem correspondence : ∃ e : RO(Y) ≃o RO(X), (∀ V, e V = pull f V) ∧
    ∀ U, carrier(e.symm U) = kernImage f carrier(U) := by
  let k (U : RO(X)) : Opens Y :=
    ⟨kernImage f carrier(U),isClosedMap_iff_kernImage.mp hc U.val.isOpen⟩
  have recover (U : RO(X)) : reg(f ⁻¹' (k U : Set Y)) = carrier(U) := by
    apply subset_antisymm
    · exact (interior_mono (closure_mono (subset_kernImage_iff.mp Subset.rfl))).trans_eq (fixed U)
    · exact interior_maximal (lift_dense f onto irr U.val.isOpen) U.val.isOpen
  have kk (U : RO(X)) : reg((k U : Set Y)) = (k U : Set Y) := by
    apply subset_antisymm _ (k U).isOpen.subset_interior_closure
    apply subset_kernImage_iff.mpr; rw [← recover U]; exact lift_regular f hc onto irr (k U : Set Y)
  let back (U : RO(X)) : RO(Y) := ⟨k U,Opens.ext <| (regularize (k U)).trans (kk U)⟩
  have left (V : RO(Y)) : back (pull f V) = V := by
    apply Heyting.Regular.coe_injective; apply Opens.ext
    change kernImage f carrier(pull f V) = carrier(V); rw [pull_set]
    refine ((kernel_bound f hc onto).trans_eq (fixed V)).antisymm ?_
    exact subset_kernImage_iff.mpr ((V.val.isOpen.preimage f.continuous).subset_interior_closure)
  have right (U : RO(X)) : pull f (back U) = U := by
    apply Heyting.Regular.coe_injective; apply Opens.ext; exact (pull_set ..).trans (recover U)
  let e : RO(Y) ≃o RO(X) :=
    { toFun := pull f, invFun := back, left_inv := left, right_inv := right
      map_rel_iff' := by
        intro V W; constructor
        · intro h; rw [← left V,← left W]
          exact kernImage_mono (show carrier(pull f V) ⊆ carrier(pull f W) from h)
        · exact fun h ↦ (pull f).monotone h }
  exact ⟨e,fun _ ↦ rfl,fun _ ↦ rfl⟩

include hc onto in
/-- **Recognition of irreducibility by surjectivity of regularized pullback.**

Assume each nonempty open in the source contains a nonempty regular open. A continuous closed
surjection is irreducible exactly when every regular open of the source is the regularized
inverse image of a regular open of the target. It is the specified pullback, not an arbitrary
abstract isomorphism of Boolean algebras, that is tested.

Source: Converse test derived here. J. H. van der Walt, [*Category measures, the dual of
$C(K)^\delta$ and hyper-Stonean spaces*](https://arxiv.org/pdf/2102.12917v1), §3.1, p. 5, gives
the classical compact Hausdorff irreducibility convention, not this recognition test. -/
theorem recognize (base : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ V : RO(X),
    (carrier(V)).Nonempty ∧ carrier(V) ⊆ U) :
    (∀ F : Set X, F ≠ univ → IsClosed F → f '' F ≠ univ) ↔ Surjective (pull f) := by
  constructor
  · intro h; obtain ⟨e,he,_⟩ := correspondence f hc onto h
    exact (show ⇑e = pull f from funext he) ▸ e.surjective
  · intro sur F hn cl eq; obtain ⟨V,non,sub⟩ := base Fᶜ cl.isOpen_compl (nonempty_compl.mpr hn)
    obtain ⟨W,rfl⟩ := sur V
    have ne : (carrier(W)).Nonempty := by
      by_contra! empty; rw [pull_set,empty] at non; simp at non
    obtain ⟨y,hy⟩ := ne
    obtain ⟨z,hz,rfl⟩ := (eq_univ_iff_forall.mp eq y)
    rw [pull_set] at sub
    exact (sub ((W.val.isOpen.preimage f.continuous).subset_interior_closure hy)) hz

end RegularOpenMap
