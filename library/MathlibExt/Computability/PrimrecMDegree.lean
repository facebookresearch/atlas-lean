/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.RE
public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic
import MathlibExt.Computability.RE

/-!
# Primitive recursive m-reducibility and the primitive recursive m-degrees

For sets `A, B ⊆ ℕ`, `A ≤^pr_m B` holds when a primitive recursive function `f` has
`x ∈ A ↔ f x ∈ B` for every `x`. This relation is a preorder; its equivalence
classes are the primitive recursive m-degrees, partially ordered by reducibility. The degrees of
the computable sets other than `∅` and `ℕ` form an upper semilattice `C^pr_m`, in which the join
of the degrees of `A` and `B` is the degree of `A ⊕ B = {2x : x ∈ A} ∪ {2x + 1 : x ∈ B}`. Its
least element is the degree of the primitive recursive sets other than `∅` and `ℕ`.

## Main definitions

* `MetaMathlibExt.PrimrecMReducible`: primitive recursive m-reducibility.
* `MetaMathlibExt.PrimrecMDegree`: the primitive recursive m-degrees, with `PrimrecMDegree.of A`
  the degree of `A`, partially ordered, with the join `⊔` given by `MetaMathlibExt.primrecJoin`.
* `MetaMathlibExt.ComputablePrimrecMDegree`: the upper semilattice `C^pr_m`, with its least element.
* `MetaMathlibExt.ComputablePrimrecMDegree.MeetIsZero`: the condition `b ∧ c = 0`.

## Main results

* `PrimrecMReducible.refl`, `PrimrecMReducible.trans`: the relation is a preorder.
* `PrimrecMDegree.of_sup_of`: the join of the degrees of `A` and `B` is the degree of `A ⊕ B`.
* `ComputablePrimrecMDegree.coe_bot_eq_of_iff`: the least element of `C^pr_m` is the degree of
  exactly the primitive recursive sets other than `∅` and `ℕ`.

## References

* B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree structure of
  primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025), exae074
  (not read; unverified); read in arXiv:2311.15253v1, titled there *A note on the degree
  structure of primitive recursive m-reducibility*: Section 1 (p. 1), Lemma 3.5 (p. 5),
  Proposition 3.6 (p. 6) and the proof of Lemma 3.5 (pp. 6–7).
-/

public section

namespace MetaMathlibExt

/-- **Primitive recursive m-reducibility.** For sets `A, B ⊆ ℕ`, the relation `A ≤^pr_m B` holds
when some primitive recursive function `f : ℕ → ℕ` has `x ∈ A ↔ f x ∈ B` for every `x`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*; B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree
structure of primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025),
exae074 (not read; unverified); read in arXiv:2311.15253v1, titled there *A note on the degree
structure of primitive recursive m-reducibility*: Section 1 (p. 1). -/
def PrimrecMReducible (A B : Set ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x, x ∈ A ↔ f x ∈ B

/-- **Primitive recursive m-reducibility unfolded.** For sets `A, B ⊆ ℕ`, `A ≤^pr_m B` exactly when
some primitive recursive `f : ℕ → ℕ` has `x ∈ A ↔ f x ∈ B` for every `x`.

Source: derived here, from the definition. -/
theorem primrecMReducible_iff {A B : Set ℕ} :
    PrimrecMReducible A B ↔ ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x, x ∈ A ↔ f x ∈ B := by
  rfl

namespace PrimrecMReducible

/-- **Primitive recursive m-reducibility is reflexive.** Every set `A ⊆ ℕ` has `A ≤^pr_m A`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*, which states that the relation is a preorder; derived here. -/
theorem refl (A : Set ℕ) : PrimrecMReducible A A :=
  ⟨id, Primrec.id, fun _ ↦ Iff.rfl⟩

/-- **Primitive recursive m-reducibility is transitive.** If `A ≤^pr_m B` and `B ≤^pr_m C` for sets
`A, B, C ⊆ ℕ`, then `A ≤^pr_m C`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*, which states that the relation is a preorder; derived here. -/
theorem trans {A B C : Set ℕ} (hAB : PrimrecMReducible A B) (hBC : PrimrecMReducible B C) :
    PrimrecMReducible A C := by
  obtain ⟨f, hf, hfA⟩ := hAB
  obtain ⟨g, hg, hgB⟩ := hBC
  exact ⟨fun x ↦ g (f x), hg.comp hf, fun x ↦ (hfA x).trans (hgB (f x))⟩

end PrimrecMReducible

/-- **Primitive recursive m-equivalence.** Sets `A, B ⊆ ℕ` are primitively recursively
m-equivalent when both `A ≤^pr_m B` and `B ≤^pr_m A`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*, whose degrees are the equivalence classes of the preorder; derived here. -/
def PrimrecMEquiv (A B : Set ℕ) : Prop :=
  PrimrecMReducible A B ∧ PrimrecMReducible B A

/-- **The setoid of primitive recursive m-equivalence.** Primitive recursive m-equivalence is an
equivalence relation on the subsets of `ℕ`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*; derived here. -/
def primrecMSetoid : Setoid (Set ℕ) where
  r := PrimrecMEquiv
  iseqv :=
    ⟨fun A ↦ ⟨.refl A, .refl A⟩, fun h ↦ ⟨h.2, h.1⟩,
      fun hAB hBC ↦ ⟨hAB.1.trans hBC.1, hBC.2.trans hAB.2⟩⟩

/-- **The primitive recursive m-degrees.** The primitive recursive m-degrees are the classes of the
subsets of `ℕ` under primitive recursive m-equivalence, the equivalence classes of the preorder
`≤^pr_m`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*; B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree
structure of primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025),
exae074 (not read; unverified); read in arXiv:2311.15253v1: Section 1 (p. 1). -/
def PrimrecMDegree : Type :=
  Quotient primrecMSetoid

/-- **The join of two sets.** For sets `A, B ⊆ ℕ`, `A ⊕ B = {2x : x ∈ A} ∪ {2x + 1 : x ∈ B}`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*; B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree
structure of primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025),
exae074 (not read; unverified); read in arXiv:2311.15253v1: Proposition 3.6 and its proof
(p. 6). -/
def primrecJoin (A B : Set ℕ) : Set ℕ :=
  (fun x ↦ 2 * x) '' A ∪ (fun x ↦ 2 * x + 1) '' B

/-- **The even elements of a join.** For sets `A, B ⊆ ℕ`, `2x ∈ A ⊕ B` exactly when `x ∈ A`.

Source: derived here, from the definition of the join. -/
theorem two_mul_mem_primrecJoin {A B : Set ℕ} {x : ℕ} : 2 * x ∈ primrecJoin A B ↔ x ∈ A := by
  constructor
  · rintro (⟨y, hy, hyx⟩ | ⟨y, -, hyx⟩)
    · have : y = x := by simp only at hyx; omega
      exact this ▸ hy
    · simp only at hyx; omega
  · exact fun hx ↦ Or.inl ⟨x, hx, rfl⟩

/-- **The odd elements of a join.** For sets `A, B ⊆ ℕ`, `2x + 1 ∈ A ⊕ B` exactly when `x ∈ B`.

Source: derived here, from the definition of the join. -/
theorem two_mul_add_one_mem_primrecJoin {A B : Set ℕ} {x : ℕ} :
    2 * x + 1 ∈ primrecJoin A B ↔ x ∈ B := by
  constructor
  · rintro (⟨y, -, hyx⟩ | ⟨y, hy, hyx⟩)
    · simp only at hyx; omega
    · have : y = x := by simp only at hyx; omega
      exact this ▸ hy
  · exact fun hx ↦ Or.inr ⟨x, hx, rfl⟩

/-- **Membership in a join.** For sets `A, B ⊆ ℕ`, a number `n` lies in `A ⊕ B` exactly when `n` is
odd and `⌊n / 2⌋ ∈ B`, or `n` is even and `⌊n / 2⌋ ∈ A`.

Source: derived here, from the definition of the join. -/
theorem mem_primrecJoin_iff {A B : Set ℕ} (n : ℕ) :
    n ∈ primrecJoin A B ↔ (n.bodd = true ∧ n.div2 ∈ B) ∨ (n.bodd = false ∧ n.div2 ∈ A) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hb : (2 * k).bodd = false := by simp [Nat.bodd_mul]
    have hd : (2 * k).div2 = k := by rw [Nat.div2_val]; omega
    rw [hb, hd, two_mul_mem_primrecJoin]
    simp
  · have hb : (2 * k + 1).bodd = true := by simp [Nat.bodd_mul]
    have hd : (2 * k + 1).div2 = k := by rw [Nat.div2_val]; omega
    rw [hb, hd, two_mul_add_one_mem_primrecJoin]
    simp

namespace PrimrecMReducible

/-- **A set reduces to its join with another.** For sets `A, B ⊆ ℕ`, `A ≤^pr_m A ⊕ B`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*, which states that the degree of `A ⊕ B` is the least upper bound; derived here. -/
theorem left_primrecJoin (A B : Set ℕ) : PrimrecMReducible A (primrecJoin A B) :=
  ⟨fun x ↦ 2 * x, Primrec.nat_double, fun _ ↦ two_mul_mem_primrecJoin.symm⟩

/-- **A set reduces to the join of another with it.** For sets `A, B ⊆ ℕ`, `B ≤^pr_m A ⊕ B`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*, which states that the degree of `A ⊕ B` is the least upper bound; derived here. -/
theorem right_primrecJoin (A B : Set ℕ) : PrimrecMReducible B (primrecJoin A B) :=
  ⟨fun x ↦ 2 * x + 1, Primrec.nat_double_succ, fun _ ↦ two_mul_add_one_mem_primrecJoin.symm⟩

/-- **The join reduces to every common upper bound.** For sets `A, B, C ⊆ ℕ` with `A ≤^pr_m C` and
`B ≤^pr_m C`, also `A ⊕ B ≤^pr_m C`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*, which states that the degree of `A ⊕ B` is the least upper bound; derived here. -/
theorem primrecJoin_le {A B C : Set ℕ} (hA : PrimrecMReducible A C)
    (hB : PrimrecMReducible B C) : PrimrecMReducible (primrecJoin A B) C := by
  obtain ⟨f, hf, hfA⟩ := hA
  obtain ⟨g, hg, hgB⟩ := hB
  refine ⟨fun n ↦ bif n.bodd then g n.div2 else f n.div2,
    Primrec.cond Primrec.nat_bodd (hg.comp Primrec.nat_div2) (hf.comp Primrec.nat_div2),
    fun n ↦ ?_⟩
  rw [mem_primrecJoin_iff]
  rcases hb : n.bodd with _ | _ <;> simp [hb, hfA, hgB]

end PrimrecMReducible

/-- **Reducibility respects equivalence.** If `A₁` is primitively recursively m-equivalent to `A₂`
and `B₁` to `B₂`, then `A₁ ≤^pr_m B₁` exactly when `A₂ ≤^pr_m B₂`. The hypotheses are stated for
the setoid `MetaMathlibExt.primrecMSetoid`.

Source: derived here. -/
theorem primrecMReducible_congr (A₁ B₁ A₂ B₂ : Set ℕ)
    (hA : @HasEquiv.Equiv (Set ℕ) (@instHasEquivOfSetoid _ primrecMSetoid) A₁ A₂)
    (hB : @HasEquiv.Equiv (Set ℕ) (@instHasEquivOfSetoid _ primrecMSetoid) B₁ B₂) :
    PrimrecMReducible A₁ B₁ = PrimrecMReducible A₂ B₂ := by
  change PrimrecMEquiv A₁ A₂ at hA
  change PrimrecMEquiv B₁ B₂ at hB
  exact propext ⟨fun h ↦ hA.2.trans (h.trans hB.1), fun h ↦ hA.1.trans (h.trans hB.2)⟩

/-- **The join respects equivalence.** If `A₁` is primitively recursively m-equivalent to `A₂` and
`B₁` to `B₂`, then `A₁ ⊕ B₁` is primitively recursively m-equivalent to `A₂ ⊕ B₂`. The hypotheses
are stated for the setoid `MetaMathlibExt.primrecMSetoid`.

Source: derived here. -/
theorem primrecJoin_congr (A₁ B₁ A₂ B₂ : Set ℕ)
    (hA : @HasEquiv.Equiv (Set ℕ) (@instHasEquivOfSetoid _ primrecMSetoid) A₁ A₂)
    (hB : @HasEquiv.Equiv (Set ℕ) (@instHasEquivOfSetoid _ primrecMSetoid) B₁ B₂) :
    Quotient.mk primrecMSetoid (primrecJoin A₁ B₁) =
      Quotient.mk primrecMSetoid (primrecJoin A₂ B₂) := by
  change PrimrecMEquiv A₁ A₂ at hA
  change PrimrecMEquiv B₁ B₂ at hB
  exact Quotient.sound
    ⟨.primrecJoin_le (hA.1.trans (.left_primrecJoin _ _)) (hB.1.trans (.right_primrecJoin _ _)),
      .primrecJoin_le (hA.2.trans (.left_primrecJoin _ _)) (hB.2.trans (.right_primrecJoin _ _))⟩

namespace PrimrecMDegree

/-- **The degree of a set.** The primitive recursive m-degree `deg^pr_m(A)` of a set `A ⊆ ℕ` is its
class under primitive recursive m-equivalence.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*; B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree
structure of primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025),
exae074 (not read; unverified); read in arXiv:2311.15253v1: Section 1 (p. 1). -/
def of (A : Set ℕ) : PrimrecMDegree :=
  Quotient.mk primrecMSetoid A

/-- **Every degree is the degree of a set.** Each primitive recursive m-degree is `deg^pr_m(A)` for
some set `A ⊆ ℕ`.

Source: derived here, from the definition of the degrees. -/
theorem exists_eq_of (d : PrimrecMDegree) : ∃ A, of A = d :=
  Quotient.exists_rep d

/-- **Equal degrees.** Two sets `A, B ⊆ ℕ` have the same primitive recursive m-degree exactly when
they are primitively recursively m-equivalent.

Source: derived here, from the definition of the degrees. -/
theorem of_eq_of {A B : Set ℕ} : of A = of B ↔ PrimrecMEquiv A B :=
  Quotient.eq (r := primrecMSetoid)

/-- **The order of the degrees.** For primitive recursive m-degrees `d₁` and `d₂`, `d₁ ≤ d₂` when
`A ≤^pr_m B` for sets `A` in `d₁` and `B` in `d₂`, which does not depend on the sets chosen.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*; derived here. -/
protected def le (d₁ d₂ : PrimrecMDegree) : Prop :=
  Quotient.lift₂ (s₁ := primrecMSetoid) (s₂ := primrecMSetoid) PrimrecMReducible
    primrecMReducible_congr d₁ d₂

/-- **The order of the degrees as an instance.** The order of the primitive recursive m-degrees is
`MetaMathlibExt.PrimrecMDegree.le`.

Source: derived here. -/
instance instLE : LE PrimrecMDegree :=
  ⟨PrimrecMDegree.le⟩

/-- **Comparing degrees.** For sets `A, B ⊆ ℕ`, `deg^pr_m(A) ≤ deg^pr_m(B)` exactly when
`A ≤^pr_m B`.

Source: derived here, from the definition of the order. -/
theorem of_le_of {A B : Set ℕ} : of A ≤ of B ↔ PrimrecMReducible A B := by
  rfl

/-- **Induction on degrees.** A property of primitive recursive m-degrees holds for every degree
when it holds for the degree of every set `A ⊆ ℕ`.

Source: derived here, from the definition of the degrees. -/
@[elab_as_elim]
protected theorem ind {motive : PrimrecMDegree → Prop} (h : ∀ A, motive (of A))
    (d : PrimrecMDegree) : motive d := by
  obtain ⟨A, rfl⟩ := exists_eq_of d
  exact h A

/-- **The order of the degrees is reflexive.** Every primitive recursive m-degree lies below itself.

Source: derived here. -/
protected theorem le_refl (d : PrimrecMDegree) : d ≤ d := by
  induction d using PrimrecMDegree.ind with
  | h A => exact of_le_of.2 (.refl A)

/-- **The order of the degrees is transitive.** For primitive recursive m-degrees with `d₁ ≤ d₂` and
`d₂ ≤ d₃`, also `d₁ ≤ d₃`.

Source: derived here. -/
protected theorem le_trans {d₁ d₂ d₃ : PrimrecMDegree} (h₁ : d₁ ≤ d₂) (h₂ : d₂ ≤ d₃) :
    d₁ ≤ d₃ := by
  induction d₁ using PrimrecMDegree.ind with | h A => ?_
  induction d₂ using PrimrecMDegree.ind with | h B => ?_
  induction d₃ using PrimrecMDegree.ind with | h C => ?_
  exact of_le_of.2 ((of_le_of.1 h₁).trans (of_le_of.1 h₂))

/-- **The order of the degrees is antisymmetric.** Primitive recursive m-degrees with `d₁ ≤ d₂` and
`d₂ ≤ d₁` are equal.

Source: derived here. -/
protected theorem le_antisymm {d₁ d₂ : PrimrecMDegree} (h₁ : d₁ ≤ d₂) (h₂ : d₂ ≤ d₁) :
    d₁ = d₂ := by
  induction d₁ using PrimrecMDegree.ind with | h A => ?_
  induction d₂ using PrimrecMDegree.ind with | h B => ?_
  exact of_eq_of.2 ⟨of_le_of.1 h₁, of_le_of.1 h₂⟩

/-- **The degrees are partially ordered.** The order of the primitive recursive m-degrees induced by
primitive recursive m-reducibility is a partial order.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*; derived here. -/
instance instPartialOrder : PartialOrder PrimrecMDegree where
  le_refl := PrimrecMDegree.le_refl
  le_trans _ _ _ := PrimrecMDegree.le_trans
  le_antisymm _ _ := PrimrecMDegree.le_antisymm

/-- **The join of degrees.** The join of two primitive recursive m-degrees is the degree of the join
`A ⊕ B` of sets `A` and `B` in them, which does not depend on the sets chosen.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*; derived here. -/
protected def sup (d₁ d₂ : PrimrecMDegree) : PrimrecMDegree :=
  Quotient.lift₂ (s₁ := primrecMSetoid) (s₂ := primrecMSetoid)
    (fun A B ↦ Quotient.mk primrecMSetoid (primrecJoin A B)) primrecJoin_congr d₁ d₂

/-- **The join of degrees as an instance.** The join `⊔` of primitive recursive m-degrees is
`MetaMathlibExt.PrimrecMDegree.sup`.

Source: derived here. -/
instance instMax : Max PrimrecMDegree :=
  ⟨PrimrecMDegree.sup⟩

/-- **The join of the degrees of two sets.** For sets `A, B ⊆ ℕ`,
`deg^pr_m(A) ⊔ deg^pr_m(B) = deg^pr_m(A ⊕ B)`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*; B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree
structure of primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025),
exae074 (not read; unverified); read in arXiv:2311.15253v1: the proof of Lemma 3.5 (p. 6),
which uses this join. -/
theorem of_sup_of (A B : Set ℕ) : of A ⊔ of B = of (primrecJoin A B) := by
  rfl

/-- **A degree lies below its join with another.** For primitive recursive m-degrees `d₁` and `d₂`,
`d₁ ≤ d₁ ⊔ d₂`.

Source: derived here. -/
protected theorem le_sup_left (d₁ d₂ : PrimrecMDegree) : d₁ ≤ d₁ ⊔ d₂ := by
  induction d₁ using PrimrecMDegree.ind with | h A => ?_
  induction d₂ using PrimrecMDegree.ind with | h B => ?_
  rw [of_sup_of]
  exact of_le_of.2 (.left_primrecJoin A B)

/-- **A degree lies below the join of another with it.** For primitive recursive m-degrees `d₁` and
`d₂`, `d₂ ≤ d₁ ⊔ d₂`.

Source: derived here. -/
protected theorem le_sup_right (d₁ d₂ : PrimrecMDegree) : d₂ ≤ d₁ ⊔ d₂ := by
  induction d₁ using PrimrecMDegree.ind with | h A => ?_
  induction d₂ using PrimrecMDegree.ind with | h B => ?_
  rw [of_sup_of]
  exact of_le_of.2 (.right_primrecJoin A B)

/-- **The join lies below every common upper bound.** For primitive recursive m-degrees with
`d₁ ≤ d₃` and `d₂ ≤ d₃`, also `d₁ ⊔ d₂ ≤ d₃`.

Source: derived here. -/
protected theorem sup_le {d₁ d₂ d₃ : PrimrecMDegree} (h₁ : d₁ ≤ d₃) (h₂ : d₂ ≤ d₃) :
    d₁ ⊔ d₂ ≤ d₃ := by
  induction d₁ using PrimrecMDegree.ind with | h A => ?_
  induction d₂ using PrimrecMDegree.ind with | h B => ?_
  induction d₃ using PrimrecMDegree.ind with | h C => ?_
  rw [of_sup_of]
  exact of_le_of.2 (.primrecJoin_le (of_le_of.1 h₁) (of_le_of.1 h₂))

/-- **The degrees form an upper semilattice.** The primitive recursive m-degrees, with the join of
`MetaMathlibExt.PrimrecMDegree.of_sup_of`, form an upper semilattice: `deg^pr_m(A ⊕ B)` is the
least upper bound of `deg^pr_m(A)` and `deg^pr_m(B)`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*; derived here. -/
instance instSemilatticeSup : SemilatticeSup PrimrecMDegree where
  sup := max
  le_sup_left := PrimrecMDegree.le_sup_left
  le_sup_right := PrimrecMDegree.le_sup_right
  sup_le _ _ _ := PrimrecMDegree.sup_le

end PrimrecMDegree

/-- **Joins of nontrivial computable sets.** For computable sets `A, B ⊆ ℕ` other than `∅` and `ℕ`,
the join `A ⊕ B` is computable and other than `∅` and `ℕ`.

Source: derived here. -/
theorem primrecJoin_nontrivial {A B : Set ℕ}
    (hA : ComputablePred (· ∈ A) ∧ A ≠ ∅ ∧ A ≠ Set.univ)
    (hB : ComputablePred (· ∈ B) ∧ B ≠ ∅ ∧ B ≠ Set.univ) :
    ComputablePred (· ∈ primrecJoin A B) ∧ primrecJoin A B ≠ ∅ ∧ primrecJoin A B ≠ Set.univ := by
  obtain ⟨⟨_, hAc⟩, hA0, hA1⟩ := hA
  obtain ⟨⟨_, hBc⟩, -, -⟩ := hB
  refine ⟨?_, ?_, ?_⟩
  · have hodd : ComputablePred fun n : ℕ ↦ n.bodd = true :=
      Computable.computablePred (Computable.nat_bodd.of_eq fun n ↦ by simp)
    have heven : ComputablePred fun n : ℕ ↦ n.bodd = false :=
      Computable.computablePred
        ((Primrec.not.to_comp.comp Computable.nat_bodd).of_eq fun n ↦ by simp)
    have hB2 : ComputablePred fun n : ℕ ↦ n.div2 ∈ B :=
      Computable.computablePred (hBc.comp Computable.nat_div2)
    have hA2 : ComputablePred fun n : ℕ ↦ n.div2 ∈ A :=
      Computable.computablePred (hAc.comp Computable.nat_div2)
    exact (ComputablePred.or (ComputablePred.and hodd hB2) (ComputablePred.and heven hA2)).of_eq
      fun n ↦ (mem_primrecJoin_iff n).symm
  · obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 hA0
    exact Set.nonempty_iff_ne_empty.1 ⟨2 * a, two_mul_mem_primrecJoin.2 ha⟩
  · intro h
    refine hA1 (Set.eq_univ_of_forall fun a ↦ ?_)
    have : 2 * a ∈ primrecJoin A B := h ▸ Set.mem_univ _
    exact two_mul_mem_primrecJoin.1 this

/-- **Primitive recursive sets reduce to every nontrivial set.** A primitive recursive set `P ⊆ ℕ`
has `P ≤^pr_m A` for every set `A ⊆ ℕ` other than `∅` and `ℕ`.

Source: derived here. -/
theorem PrimrecMReducible.of_primrecPred {P A : Set ℕ} (hP : PrimrecPred (· ∈ P)) (hA0 : A ≠ ∅)
    (hA1 : A ≠ Set.univ) : PrimrecMReducible P A := by
  classical
  obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 hA0
  obtain ⟨b, hb⟩ : ∃ b, b ∉ A := by
    by_contra h
    exact hA1 (Set.eq_univ_of_forall fun b ↦ not_not.1 fun hb ↦ h ⟨b, hb⟩)
  refine ⟨fun x ↦ if x ∈ P then a else b, Primrec.ite hP (Primrec.const a) (Primrec.const b),
    fun x ↦ ?_⟩
  by_cases hx : x ∈ P <;> simp [hx, ha, hb]

-- The argument of the private `pp_eq` of
-- `MathlibExt.GroupTheory.IntegrableFiniteGroupDecidableKourovka21Problem32`, specialized to the
-- identity and the constant `0`.
/-- **The set `{0}` is primitive recursive.** Corollary of `PrimrecRel.comp` and `Primrec.eq`.

Source: derived here. -/
theorem primrecPred_mem_singleton_zero : PrimrecPred (· ∈ ({0} : Set ℕ)) :=
  (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const 0)).of_eq fun _ ↦ by simp

/-- **The upper semilattice `C^pr_m`.** `C^pr_m` is the set of the primitive recursive m-degrees of
the computable sets `A ⊆ ℕ` other than `∅` and `ℕ`, ordered as degrees.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*; B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree
structure of primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025),
exae074 (not read; unverified); read in arXiv:2311.15253v1: Section 1 (p. 1). -/
abbrev ComputablePrimrecMDegree : Type :=
  {d : PrimrecMDegree //
    ∃ A : Set ℕ, PrimrecMDegree.of A = d ∧ ComputablePred (· ∈ A) ∧ A ≠ ∅ ∧ A ≠ Set.univ}

namespace ComputablePrimrecMDegree

/-- **`C^pr_m` is closed under joins.** If the primitive recursive m-degrees `d₁` and `d₂` each
contain a computable set other than `∅` and `ℕ`, so does `d₁ ⊔ d₂`.

Source: derived here. -/
theorem sup_mem ⦃d₁ d₂ : PrimrecMDegree⦄
    (h₁ : ∃ A : Set ℕ, PrimrecMDegree.of A = d₁ ∧ ComputablePred (· ∈ A) ∧ A ≠ ∅ ∧ A ≠ Set.univ)
    (h₂ : ∃ A : Set ℕ, PrimrecMDegree.of A = d₂ ∧ ComputablePred (· ∈ A) ∧ A ≠ ∅ ∧ A ≠ Set.univ) :
    ∃ A : Set ℕ, PrimrecMDegree.of A = d₁ ⊔ d₂ ∧ ComputablePred (· ∈ A) ∧ A ≠ ∅ ∧
      A ≠ Set.univ := by
  obtain ⟨A, rfl, hA⟩ := h₁
  obtain ⟨B, rfl, hB⟩ := h₂
  exact ⟨primrecJoin A B, (PrimrecMDegree.of_sup_of A B).symm, primrecJoin_nontrivial hA hB⟩

/-- **`C^pr_m` is an upper semilattice.** `C^pr_m` is closed under the join of degrees, and with
that join it is an upper semilattice in which the join of `deg^pr_m(A)` and `deg^pr_m(B)` is
`deg^pr_m(A ⊕ B)`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*; B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree
structure of primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025),
exae074 (not read; unverified); read in arXiv:2311.15253v1: Section 1 (p. 1), which calls
`C^pr_m` an upper semilattice, and the proof of Lemma 3.5 (p. 6), which uses this join; the
proof is derived here. -/
instance instSemilatticeSup : SemilatticeSup ComputablePrimrecMDegree :=
  Subtype.semilatticeSup sup_mem

/-- **The join in `C^pr_m`.** The join of two elements of `C^pr_m` is their join as degrees.
Corollary of `Subtype.coe_sup`.

Source: derived here. -/
theorem coe_sup (b c : ComputablePrimrecMDegree) :
    ((b ⊔ c : ComputablePrimrecMDegree) : PrimrecMDegree) = (b : PrimrecMDegree) ⊔ c :=
  Subtype.coe_sup sup_mem b c

/-- **`C^pr_m` has a least element.** The degree `0` of the set `{0}` lies in `C^pr_m` and lies
below every element of `C^pr_m`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*; derived here. -/
instance instOrderBot : OrderBot ComputablePrimrecMDegree where
  bot := ⟨PrimrecMDegree.of {0}, {0}, rfl, primrecPred_mem_singleton_zero.computablePred,
    Set.singleton_ne_empty 0, fun h ↦ by
      have : (1 : ℕ) ∈ ({0} : Set ℕ) := h ▸ Set.mem_univ 1
      simp at this⟩
  bot_le d := by
    obtain ⟨_, A, rfl, -, hA0, hA1⟩ := d
    exact PrimrecMDegree.of_le_of.2
      (PrimrecMReducible.of_primrecPred primrecPred_mem_singleton_zero hA0 hA1)

/-- **The least element of `C^pr_m`.** For a set `A ⊆ ℕ`, `deg^pr_m(A)` is the least element `0` of
`C^pr_m` exactly when `A` is primitive recursive and other than `∅` and `ℕ`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*; derived here. -/
theorem coe_bot_eq_of_iff (A : Set ℕ) :
    ((⊥ : ComputablePrimrecMDegree) : PrimrecMDegree) = PrimrecMDegree.of A ↔
      PrimrecPred (· ∈ A) ∧ A ≠ ∅ ∧ A ≠ Set.univ := by
  change PrimrecMDegree.of {0} = PrimrecMDegree.of A ↔ _
  rw [PrimrecMDegree.of_eq_of]
  constructor
  · rintro ⟨⟨g, -, hg⟩, ⟨f, hf, hfA⟩⟩
    refine ⟨(PrimrecRel.comp Primrec.eq hf (Primrec.const 0)).of_eq fun x ↦ ?_, ?_, ?_⟩
    · rw [hfA x, Set.mem_singleton_iff]
    · intro h
      have := (hg 0).1 rfl
      rw [h] at this
      exact this
    · intro h
      have := (hg 1).2 (h ▸ Set.mem_univ _)
      simp at this
  · rintro ⟨hA, hA0, hA1⟩
    refine ⟨PrimrecMReducible.of_primrecPred primrecPred_mem_singleton_zero hA0 hA1, ?_⟩
    exact PrimrecMReducible.of_primrecPred hA (Set.singleton_ne_empty 0) fun h ↦ by
      have : (1 : ℕ) ∈ ({0} : Set ℕ) := h ▸ Set.mem_univ 1
      simp at this

/-- **The condition `b ∧ c = 0`.** For elements `b` and `c` of `C^pr_m`, the condition `b ∧ c = 0`
says that the least element `0` is the only common lower bound of `b` and `c`.

Source: the ATLAS roadmap page *Primitive recursive m-reducibility and the primitive recursive
m-degrees*; B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, *Undecidability of the degree
structure of primitive recursive m-reducibility*, Journal of Logic and Computation 35(4) (2025),
exae074 (not read; unverified); read in arXiv:2311.15253v1: Lemma 3.5 (p. 5) and its proof
(pp. 6–7). -/
def MeetIsZero (b c : ComputablePrimrecMDegree) : Prop :=
  ∀ d : ComputablePrimrecMDegree, d ≤ b → d ≤ c → d = ⊥

/-- **The condition `b ∧ c = 0` unfolded.** For elements `b` and `c` of `C^pr_m`, `b ∧ c = 0`
holds exactly when every common lower bound of `b` and `c` is the least element `0`.

Source: derived here, from the definition. -/
theorem meetIsZero_iff {b c : ComputablePrimrecMDegree} :
    MeetIsZero b c ↔ ∀ d : ComputablePrimrecMDegree, d ≤ b → d ≤ c → d = ⊥ := by
  rfl

/-- **The condition `b ∧ c = 0` as disjointness.** For elements `b` and `c` of `C^pr_m`,
`b ∧ c = 0` holds exactly when `b` and `c` are disjoint in the sense of Mathlib's `Disjoint`: every
common lower bound lies below the least element `0`.

Source: derived here. -/
theorem meetIsZero_iff_disjoint {b c : ComputablePrimrecMDegree} :
    MeetIsZero b c ↔ Disjoint b c := by
  rw [meetIsZero_iff]
  exact ⟨fun h d hb hc ↦ (h d hb hc).le, fun h d hb hc ↦ h.out d hb hc⟩

end ComputablePrimrecMDegree

end MetaMathlibExt
