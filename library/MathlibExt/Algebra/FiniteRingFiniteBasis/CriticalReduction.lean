/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.VarietyIdentitiesSharedDefs
public import Mathlib.RingTheory.NonUnitalSubring.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import MathlibExt.Algebra.FiniteRingFiniteBasis.BoundedVariables
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Reduction to critical finite rings

A finite ring is critical if some identity of all its proper sections fails in the ring itself.
The subring in a section is not required to contain a multiplicative identity. Induction on
cardinality transfers identities from the critical members of a class to its finite members.
-/

namespace MathlibExt.Algebra.FiniteRingFiniteBasis

open MathlibExt.Algebra.VarietyIdentitiesShared

/-- **Critical ring for polynomial identities.** A finite associative ring $R$ is critical if
there is an integer polynomial without constant term that fails to vanish identically on $R$ but
vanishes identically on every proper section of $R$. A proper section is a homomorphic image of a
subring of $R$ with strictly fewer elements than $R$; neither rings nor maps are required to be
unital.

Source: [S. Oates Macdonald and M. R. Vaughan-Lee, *Varieties that make one Cross*
(§1, p. 368)][oates1978cross]. -/
@[expose] public def IsIdentityCritical (R : Type) [NonUnitalRing R] : Prop :=
  Finite R ∧ ∃ f : RingWord, ¬IsRingIdentity R f ∧ ∀ (H : NonUnitalSubring R) (S : Type)
    [NonUnitalRing S] [Finite S] (p : H →ₙ+* S), Function.Surjective p →
      Nat.card S < Nat.card R → IsRingIdentity S f

private noncomputable abbrev value {R : Type} [NonUnitalRing R] (x : ℕ → R) :=
  MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift x)

private theorem value_single {R : Type} [NonUnitalRing R] (x : ℕ → R)
    (m : FreeSemigroup ℕ) (a : ℤ) :
    value x (MonoidAlgebra.single m a) = a • FreeSemigroup.lift x m := by
  simp [value, MonoidAlgebra.liftMagma_apply_apply]

private theorem map_value {R S : Type} [NonUnitalRing R] [NonUnitalRing S]
    (p : R →ₙ+* S) (x : ℕ → R) (f : RingWord) : p (value x f) = value (p ∘ x) f := by
  have hm : p.toMulHom.comp (FreeSemigroup.lift x) = FreeSemigroup.lift (p ∘ x) :=
    FreeSemigroup.hom_ext rfl
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | single m a =>
    rw [value_single, value_single, map_zsmul]
    exact congrArg (a • ·) (DFunLike.congr_fun hm m)

private theorem identity_subring {R : Type} [NonUnitalRing R] (H : NonUnitalSubring R)
    {f : RingWord} (hf : IsRingIdentity R f) : IsRingIdentity H f := by
  intro x
  apply NonUnitalSubringClass.subtype_injective H
  exact (map_value _ _ _).trans ((hf _).trans (map_zero _).symm)

private theorem identity_image {R S : Type} [NonUnitalRing R] [NonUnitalRing S] (p : R →ₙ+* S)
    (hp : Function.Surjective p) {f : RingWord} (hf : IsRingIdentity R f) : IsRingIdentity S f := by
  intro y
  let x (i : ℕ) := Function.surjInv hp (y i)
  have hxy : p ∘ x = y := funext fun i => Function.rightInverse_surjInv hp (y i)
  rw [← hxy]
  exact (map_value p x f).symm.trans ((congrArg p (hf x)).trans (map_zero p))

private def FiniteSupport {R : Type} (e : (ℕ → R) → R) : Prop :=
  ∃ s : Finset ℕ, ∀ x y : ℕ → R, (∀ i ∈ s, x i = y i) → e x = e y

private theorem support_binary {R : Type} {e f : (ℕ → R) → R} (he : FiniteSupport e)
    (hf : FiniteSupport f) (op : R → R → R) : FiniteSupport (fun x => op (e x) (f x)) := by
  obtain ⟨s, hs⟩ := he
  obtain ⟨t, ht⟩ := hf
  refine ⟨s ∪ t, ?_⟩
  intro x y h
  exact congrArg₂ op (hs x y fun i hi => h i (Finset.mem_union_left _ hi))
    (ht x y fun i hi => h i (Finset.mem_union_right _ hi))

private theorem support_product {R : Type} [NonUnitalRing R] (m : FreeSemigroup ℕ) :
    FiniteSupport (fun x : ℕ → R => FreeSemigroup.lift x m) := by
  induction m using FreeSemigroup.recOnMul with
  | ih1 i => exact ⟨{i}, fun x y h => h i (Finset.mem_singleton_self i)⟩
  | ih2 i m hi hm => simpa only [map_mul] using support_binary hi hm (· * ·)

private theorem support_value {R : Type} [NonUnitalRing R] (f : RingWord) :
    FiniteSupport (fun x : ℕ → R => value x f) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => exact ⟨∅, fun x y _ => (map_zero _).trans (map_zero _).symm⟩
  | add f g hf hg => simpa only [map_add] using support_binary hf hg (· + ·)
  | single m a =>
    obtain ⟨s, hs⟩ := support_product (R := R) m
    refine ⟨s, fun x y h => ?_⟩
    simp only [value_single, hs x y h]

private theorem identity_of_finite_subrings {R : Type} [NonUnitalRing R] (f : RingWord)
    (hloc : ∀ s : Finset R, Finite (NonUnitalSubring.closure (s : Set R)))
    (hfin : ∀ H : NonUnitalSubring R, Finite H → IsRingIdentity H f) : IsRingIdentity R f := by
  classical
  intro x
  obtain ⟨s, hs⟩ := support_value (R := R) f
  let H := NonUnitalSubring.closure ((s.image x : Finset R) : Set R)
  have hx (i : ℕ) (hi : i ∈ s) : x i ∈ H :=
    NonUnitalSubring.subset_closure (Finset.mem_image_of_mem x hi)
  let y (i : ℕ) : H := if hi : i ∈ s then ⟨x i, hx i hi⟩ else 0
  let p := NonUnitalSubringClass.subtype H
  have hag (i : ℕ) (hi : i ∈ s) : x i = (p ∘ y) i := by simp [p, y, hi]
  exact (hs x (p ∘ y) hag).trans ((map_value p y f).symm.trans
    ((congrArg p (hfin H (hloc _) y)).trans (map_zero p)))

private theorem critical_induction (B : Finset RingWord) (f : RingWord)
    (step : ∀ (S : Type) [NonUnitalRing S] [Finite S], (∀ w ∈ B, IsRingIdentity S w) →
      IsIdentityCritical S → IsRingIdentity S f) (R : Type) [NonUnitalRing R] [Finite R]
    (hR : ∀ w ∈ B, IsRingIdentity R w) : IsRingIdentity R f := by
  suffices h : ∀ k (T : Type) [NonUnitalRing T] [Finite T], Nat.card T = k →
      (∀ w ∈ B, IsRingIdentity T w) → IsRingIdentity T f from h _ R rfl hR
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T instT finT hk ok
    by_contra hfail
    apply hfail (step T ok ⟨finT, f, hfail, ?_⟩)
    intro H S instS finS p hp lt
    apply ih (Nat.card S) (lt.trans_eq hk) S rfl
    intro w hw
    exact identity_image p hp (identity_subring H (ok w hw))

/-- **Finite basis from bounded generation of critical rings.** Let $A$ be a finite associative
ring and let $B_0$ be a finite set of its polynomial identities. Suppose every ring satisfying
$B_0$ has finite finitely generated subrings. Suppose also that there is a natural number $n$
such that each finite critical ring satisfying $B_0$ is generated by $n$ elements. Then $A$ has
a finite basis of identities among all associative rings, with no unit assumed. A finite ring is
critical if it fails an identity valid on every strictly smaller quotient of any of its subrings.

Source: [S. Oates Macdonald and M. R. Vaughan-Lee, *Varieties that make one Cross*
(§1; proof of Theorem 2.1, pp. 369–370)][oates1978cross] for criticality and generation by
critical algebras in a locally finite variety. The finite-basis deduction here uses the rank bound
to add finitely many tests for identities in $n$ variables. -/
public theorem finitelyBased_of_locallyFinite_of_criticalRank (A : Type) [NonUnitalRing A]
    [Finite A] (B₀ : Finset RingWord) (hA : ∀ w ∈ B₀, IsRingIdentity A w)
    (hloc : ∀ (R : Type) [NonUnitalRing R], (∀ w ∈ B₀, IsRingIdentity R w) →
      ∀ s : Finset R, Finite (NonUnitalSubring.closure (s : Set R)))
    (n : ℕ) (hrank : ∀ (R : Type) [NonUnitalRing R] [Finite R],
      (∀ w ∈ B₀, IsRingIdentity R w) → IsIdentityCritical R →
        ∃ y : Fin n → R, Function.Surjective (MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift y))) :
    RingIdentitiesFinitelyBased A := by
  classical
  obtain ⟨B, hB, tests⟩ := exists_finite_tests_for_generated_rings A n
  refine ⟨B₀ ∪ B, fun w hw => (Finset.mem_union.mp hw).elim (hA w) (hB w), ?_⟩
  intro C instC ok f hf
  apply identity_of_finite_subrings f (hloc C fun w hw => ok w (Finset.mem_union_left _ hw))
  intro H finH
  apply critical_induction (B₀ ∪ B) f _ H (fun w hw => identity_subring H (ok w hw))
  intro S instS finS hS crit
  obtain ⟨y, hy⟩ := hrank S (fun w hw => hS w (Finset.mem_union_left _ hw)) crit
  exact (tests S (fun w hw => hS w (Finset.mem_union_right _ hw)) y hy).2 f hf

end MathlibExt.Algebra.FiniteRingFiniteBasis
