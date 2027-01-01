/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.CWComplex.TreeContraction
public import MathlibExt.Topology.Category.TopCat.ZerothHomotopy

/-!
# Extending maps from subgraphs of CW graphs

No local finiteness or simple incidence hypothesis is used. The missing edges require
paths, not contractions of loops. Thus the extension test only sees path components.
-/

noncomputable section
open Set Function Topology
namespace Topology.CWComplex.Subgraph

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {C : Set X} [CWComplex C] (A : Subcomplex C) (hd : ∀ n, IsEmpty (cell C (n + 2)))

include hd

/-- **A map from a CW subgraph extends exactly when ambient paths respect target components.**
Let $A$ be any subcomplex of a Hausdorff CW graph $C$, and let $Y$ be nonempty. A continuous
map $f:A\to Y$ extends with its given values exactly when any two points of $A$ that can
be joined in $C$ have images joined in $Y$. Paths in the test are allowed to leave $A$.
Neither the graph nor its subgraph has to be connected or locally finite.

Source: Derived from the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 2, p. 86; the exercise itself asks for a retraction. -/
public theorem extension_iff [Nonempty Y] (f : C(↥A, Y)) :
    (∃ F : C(↥C, Y), ∀ a : A, F (inclusion A.subset_complex a) = f a) ↔
      ∀ a b : A, Joined (inclusion A.subset_complex a) (inclusion A.subset_complex b) →
        Joined (f a) (f b) := by
  constructor
  · rintro ⟨F, hF⟩ a b hj; rw [← hF a, ← hF b]; exact hj.map F.continuous
  · intro h
    let u (a : A) := ZerothHomotopy.mk (inclusion A.subset_complex a)
    let v (a : A) := ZerothHomotopy.mk (f a)
    have hv : v.FactorsThrough u := fun a b hab ↦
      ZerothHomotopy.sound (h a b (Quotient.exact hab)).somePath
    let g := extend u v (fun _ ↦ ZerothHomotopy.mk (Classical.arbitrary Y))
    obtain ⟨F, he, _⟩ := realize A hd f g (hv.extend_apply _)
    exact ⟨F, he⟩

/-- **A nonempty CW subgraph is a retract iff inclusion is injective on path components.**
The map on path components induced by including a nonempty subcomplex $A$ in a Hausdorff
CW graph $C$ detects exactly whether $C$ retracts onto $A$. Two components of $A$ merging
in $C$ obstruct a retraction, whereas components of $C$ disjoint from $A$ do not. A
retraction fixes every point of $A$; it need not be a deformation retraction.

Source: The connected case is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 2, p. 86. The component criterion is derived here. -/
public theorem retract_iff [Nonempty A] :
    (∃ r : C(↥C, ↥A), LeftInverse r (inclusion A.subset_complex)) ↔
      Injective (TopCat.zerothHomotopyMap
        (TopCat.ofHom (ContinuousMap.inclusion A.subset_complex))) := by
  refine (extension_iff A hd (ContinuousMap.id A)).trans ?_
  constructor
  · intro h a b; induction a using ZerothHomotopy.rec with | mk a =>
      induction b using ZerothHomotopy.rec with | mk b =>
        intro hab; exact ZerothHomotopy.sound (h a b (Quotient.exact hab)).somePath
  · intro h a b hj; apply Quotient.exact (s := pathSetoid A)
    exact h (ZerothHomotopy.sound hj.somePath)

-- The two labels distinguish actual path components. No local finiteness is assumed.
private theorem detect (x : C) : ∃ F : C(↥C, Bool), ∀ z, F z = true ↔ Joined z x := by
  classical
  let B := skeletonLT C 0
  have empty (b : B) : False := by
    have h : b.val ∈ (skeletonLT C 0 : Set X) := b.property
    rw [CWComplex.skeletonLT_zero_eq_empty] at h; exact h
  let label (c : ZerothHomotopy C) : Bool := decide (c = .mk x)
  let k (c : ZerothHomotopy C) : ZerothHomotopy Bool := .mk (label c)
  obtain ⟨F, _, hF⟩ := realize B hd (.const _ true) k fun b ↦ (empty b).elim
  refine ⟨F, fun z ↦ ?_⟩
  obtain ⟨p⟩ := (Quotient.exact (hF z) : Joined (F z) (label (.mk z)))
  rw [p.source.symm.trans ((p.continuous.isConst_of_preconnectedSpace 0 1).trans p.target)]
  exact (decide_eq_true_iff).trans (Quotient.eq (r := pathSetoid C))

private theorem subdim (n : ℕ) : IsEmpty (cell (A : Set X) (n + 2)) := ⟨fun e ↦ (hd n).false e.val⟩

/-- **Extensions to the two-point discrete space detect retractions onto nonempty CW subgraphs.**
For a nonempty subcomplex $A$ of a Hausdorff CW graph $C$, every continuous two-coloring of
$A$ extends to $C$ exactly when $A$ is a retract. Thus a partition into two clopen sets can
already witness the failure of retraction; one does not have to test maps to every space.

Source: Derived from the connected retraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 2, p. 86. -/
public theorem colors_iff [Nonempty A] :
    (∀ f : C(↥A, Bool), ∃ F : C(↥C, Bool), ∀ a : A, F (inclusion A.subset_complex a) = f a) ↔
      ∃ r : C(↥C, ↥A), LeftInverse r (inclusion A.subset_complex) := by
  constructor
  · intro ext
    apply (extension_iff A hd (ContinuousMap.id A)).mpr
    intro a b j
    obtain ⟨f, hf⟩ := detect (subdim A hd) b
    obtain ⟨F, hF⟩ := ext f
    obtain ⟨p⟩ := j.map F.continuous
    apply (hf a).mp
    rw [← hF a, ← p.source, p.continuous.isConst_of_preconnectedSpace 0 1, p.target, hF]
    exact (hf b).mpr (.refl b)
  · rintro ⟨r, hr⟩ f; exact ⟨f.comp r, fun a ↦ congrArg f (hr a)⟩

/-- **A Hausdorff CW graph retracts onto each connected subgraph.**
Let $A$ be a nonempty connected subcomplex of a graph with its CW topology. There is a
continuous map from the whole graph to $A$ whose restriction to $A$ is the identity.
The ambient graph may even be disconnected, and the subgraph need not contain all vertices.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 2, p. 86, for a connected ambient graph; the version without that
assumption is derived here. -/
public theorem retract_of_connected (hA : IsConnected (A : Set X)) :
    ∃ r : C(↥C, ↥A), LeftInverse r (inclusion A.subset_complex) := by
  let _ : ConnectedSpace A := isConnected_iff_connectedSpace.mp hA
  apply (extension_iff A hd (ContinuousMap.id A)).mpr
  intro a b _
  obtain ⟨f, hf⟩ := detect (subdim A hd) b
  exact (hf a).mp ((f.continuous.isConst_of_preconnectedSpace a b).trans ((hf b).mpr (.refl b)))

end Topology.CWComplex.Subgraph
end
