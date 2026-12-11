/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Compactness.Compact

/-!
# Fundamental groups of directed unions

## References

* Allen Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.B,
  Example 2B.2, pp. 170–172, especially the compactness argument on p. 172.
  Page numbers refer to that edition.
-/

public noncomputable section

open Set CategoryTheory

namespace FundamentalGroup.DirectedUnion

variable {X ι : Type*} [TopologicalSpace X] [Preorder ι]
variable (U : ι → Set X) (hU : Monotone U) (x : X) (hx : ∀ i, x ∈ U i)

abbrev At (i : ι) := FundamentalGroup (U i) (⟨x, hx i⟩ : U i)

abbrev step (i j : ι) (h : i ≤ j) : At U x hx i →* At U x hx j :=
  FundamentalGroup.map ⟨Set.inclusion (hU h), continuous_inclusion _⟩ ⟨x, hx i⟩

abbrev ambient (i : ι) : At U x hx i →* FundamentalGroup X x :=
  FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x, hx i⟩

private lemma rep {Y : Type*} [TopologicalSpace Y] {y : Y} (g : FundamentalGroup Y y) :
    ∃ p : Path y y, g = .fromPath (.mk p) := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  exact ⟨p, congrArg FundamentalGroup.fromPath hp.symm⟩

instance system : DirectedSystem (At U x hx) (fun _ _ h => ⇑(step U hU x hx _ _ h)) where
  map_self _ g := by obtain ⟨p, rfl⟩ := rep g; rfl
  map_map _ _ _ _ _ g := by obtain ⟨p, rfl⟩ := rep g; rfl

lemma ambient_step {i j : ι} (h : i ≤ j) (g : At U x hx i) :
    ambient U x hx j (step U hU x hx i j h g) = ambient U x hx i g := by
  obtain ⟨p, rfl⟩ := rep g; rfl

variable [Nonempty ι] [IsDirectedOrder ι]

omit [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] in
/-- **Loops occur in one stage of a compact-capturing union.** If every compact subset of a
space lies in one member of a family of subspaces containing a common basepoint, every
fundamental group element is induced from one of the subspaces. No injectivity of the
inclusions on fundamental groups is required.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Example 2B.2, p. 172, uses compactness of loops in an increasing
union. The compact-capture statement for arbitrary families is derived here. -/
theorem exists_lift (capture : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ U i) (g : FundamentalGroup X x) :
    ∃ i, ∃ a : At U x hx i, ambient U x hx i a = g := by
  obtain ⟨p, rfl⟩ := rep g
  obtain ⟨i, hi⟩ := capture (range p) (isCompact_range p.continuous)
  let q : Path (⟨x, hx i⟩ : U i) ⟨x, hx i⟩ :=
    { toFun := fun t => ⟨p t, hi ⟨t, rfl⟩⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  exact ⟨i, .fromPath (.mk q), rfl⟩

omit [Nonempty ι] in
/-- **Equality of loop classes is witnessed at a common stage.** Let a directed
increasing family of subspaces contain a common basepoint and capture every compact subset
of the ambient space. Classes from two stages have equal images in the ambient fundamental
group exactly when their images agree in the fundamental group of some common later stage.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Example 2B.2, p. 172, for the compactness argument for homotopies of
loops. The criterion without injective transition maps is derived here. -/
theorem eq_iff_eventually (capture : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ U i)
    {i j : ι} (a : At U x hx i) (b : At U x hx j) :
    ambient U x hx i a = ambient U x hx j b ↔ ∃ k, ∃ hi : i ≤ k, ∃ hj : j ≤ k,
      step U hU x hx i k hi a = step U hU x hx j k hj b := by
  constructor
  · obtain ⟨p, rfl⟩ := rep a
    obtain ⟨q, rfl⟩ := rep b
    intro h
    have e := congrArg FundamentalGroup.toPath h
    change Path.Homotopic.Quotient.mk (p.map (continuous_subtype_val (p := (· ∈ U i)))) =
      Path.Homotopic.Quotient.mk (q.map (continuous_subtype_val (p := (· ∈ U j)))) at e
    obtain ⟨H⟩ := Path.Homotopic.Quotient.exact e
    obtain ⟨l, hl⟩ := capture (range H) (isCompact_range H.continuous)
    obtain ⟨k, hi, hj, hk⟩ := directed_of₃ (· ≤ ·) i j l
    refine ⟨k, hi, hj, ?_⟩
    apply congrArg FundamentalGroup.fromPath
    apply Path.Homotopic.Quotient.eq.mpr
    refine ⟨{ toFun := fun t => ⟨H t, hU hk (hl ⟨t, rfl⟩)⟩
              continuous_toFun := H.continuous.subtype_mk _
              map_zero_left := fun t => Subtype.ext (H.map_zero_left t)
              map_one_left := fun t => Subtype.ext (H.map_one_left t)
              prop' := fun t z hz => Subtype.ext (H.prop' t z hz) }⟩
  · rintro ⟨k, hi, hj, e⟩
    rw [← ambient_step U hU x hx hi, ← ambient_step U hU x hx hj, e]

private def comparison : DirectLimit (At U x hx) (step U hU x hx) →* FundamentalGroup X x where
  toFun := DirectLimit.lift _ (fun i => ambient U x hx i)
    (fun _ _ h g => (ambient_step _ _ _ _ h g).symm)
  map_one' := by
    let i := Classical.arbitrary ι
    rw [DirectLimit.one_def i]; exact map_one _
  map_mul' := DirectLimit.induction₂ _ fun i a b => by rw [DirectLimit.mul_def]; exact map_mul _ _ _

/-- **The fundamental group of a directed union is the direct limit.** For an increasing
family of subspaces over a nonempty directed preorder, all containing the basepoint,
if each compact subset is contained in a stage, the direct limit of the stage fundamental
groups maps isomorphically onto the ambient fundamental group by the actual inclusions.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Example 2B.2, pp. 171–172, for the increasing open sequence computing
a complement group. The general compact-capturing directed union is derived here. -/
def limitIso (capture : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ U i) :
    DirectLimit (At U x hx) (step U hU x hx) ≃* FundamentalGroup X x :=
  MulEquiv.ofBijective (comparison U hU x hx) ⟨by
    intro a b h
    obtain ⟨i, a, rfl⟩ := DirectLimit.exists_eq_mk _ a
    obtain ⟨j, b, rfl⟩ := DirectLimit.exists_eq_mk _ b
    exact Quotient.sound ((eq_iff_eventually U hU x hx capture a b).mp h), by
    intro g; obtain ⟨i, a, ha⟩ := exists_lift U x hx capture g
    exact ⟨⟦⟨i, a⟩⟧, ha⟩⟩

lemma limitIso_apply (capture) (i : ι) (a : At U x hx i) :
    limitIso U hU x hx capture ⟦⟨i, a⟩⟧ = ambient U x hx i a := by
  unfold limitIso comparison; rfl

/-- **The fundamental group of a directed open cover.** Suppose a nonempty directed
increasing family of open subsets covers a space and each contains the chosen basepoint.
The inclusion-induced map from the direct limit of the stage fundamental groups to the
fundamental group of the space is an isomorphism. The stages need not be path connected.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Example 2B.2, p. 172, for the open sequence. The general directed
open-cover comparison is derived here. -/
def openLimitIso (ho : ∀ i, IsOpen (U i)) (hu : ⋃ i, U i = univ) :
    DirectLimit (At U x hx) (step U hU x hx) ≃* FundamentalGroup X x :=
  limitIso U hU x hx fun K hc => hc.elim_directed_cover U ho (by simp [hu]) hU.directed_le

lemma openLimitIso_apply (ho hu) (i : ι) (a : At U x hx i) :
    openLimitIso U hU x hx ho hu ⟦⟨i, a⟩⟧ = ambient U x hx i a := by
  unfold openLimitIso; exact limitIso_apply ..

end FundamentalGroup.DirectedUnion
