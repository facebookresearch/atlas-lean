/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Heteroclinic connection schemes in neural microcircuits

The allowed perturbations are determined by affine invariant subspaces, not by a particular
formula for a neural vector field. The minimal carrier is computed separately for each orbit.
Inside a carrier the index test counts complex eigenvalues of the restricted linearization with
algebraic multiplicity. In one common carrier the test forces a strict drop of index around a
nonempty cycle, which is impossible. This dimension obstruction does not assume transversality.

Sources: P. Ashwin, Ö. Karabacak and T. Nowotny, *Criteria for robustness of heteroclinic cycles
in neural microcircuits*, J. Math. Neurosci. 1, 13 (2011), §§2–2.1,
<https://doi.org/10.1186/2190-8567-1-13>.
-/

@[expose] public section

namespace NeuralHeteroclinic

open Filter Set Topology

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)

variable {n p : ℕ}

/-- A finite family of nonempty affine subspaces of real `n`-space which contains the whole
space and contains the intersection of each pair of members whenever that intersection is nonempty.
Sources: Ashwin, Karabacak & Nowotny (2011), §2.1, Eq. (4). -/
structure AffineConstraints (n : ℕ) where
  /-- The finite set of prescribed carriers.
  Sources: Ashwin, Karabacak & Nowotny (2011), Eq. (4). -/
  spaces : Finset (AffineSubspace ℝ E(n))
  /-- The ambient space is prescribed.
  Sources: Ashwin, Karabacak & Nowotny (2011), §2.1, after Eq. (4). -/
  top_mem : ⊤ ∈ spaces
  /-- No prescribed space is empty.
  Sources: Ashwin, Karabacak & Nowotny (2011), §2.1, Eq. (4). -/
  inhabited_space : ∀ P ∈ spaces, (P : Set E(n)).Nonempty
  /-- Two members with a common point have their intersection in the family.
  Sources: Ashwin, Karabacak & Nowotny (2011), §2.1, after Eq. (4). -/
  inter_mem : ∀ P ∈ spaces, ∀ Q ∈ spaces, (↑(P ⊓ Q) : Set E(n)).Nonempty → P ⊓ Q ∈ spaces

/-- The unconstrained family consists only of the whole phase space.
Sources: Ashwin, Karabacak & Nowotny (2011), §2, Proposition 1 and §2.1, Eq. (4). -/
noncomputable def unconstrained (n : ℕ) : AffineConstraints n where
  spaces := {⊤}
  top_mem := Finset.mem_singleton_self _
  inhabited_space := by simp
  inter_mem := by simp

/-- For a finite affine constraint family and a set `s`, intersect all family members containing
`s`, including the whole space. For nonempty `s` the intersection belongs to the family.
Sources: Ashwin, Karabacak & Nowotny (2011), §2.1, Eq. (6). -/
noncomputable def AffineConstraints.carrier (I : AffineConstraints n) (s : Set E(n)) :
    AffineSubspace ℝ E(n) := by
  classical
  exact (I.spaces.filter fun P : AffineSubspace ℝ E(n) ↦ s ⊆ (P : Set E(n))).inf id

/-- For a nonempty set in real `n`-space and a finite family containing the whole space and
closed under nonempty binary intersections, the carrier is the least family member containing it.
Sources: Ashwin, Karabacak & Nowotny (2011), §2.1, Eq. (6) and the sentence following it. -/
theorem AffineConstraints.isLeast_carrier (I : AffineConstraints n) {s : Set E(n)}
    (hs : s.Nonempty) : IsLeast {P ∈ I.spaces | s ⊆ (P : Set E(n))} (I.carrier s) := by
  classical
  let F := I.spaces.filter fun P : AffineSubspace ℝ E(n) ↦ s ⊆ (P : Set E(n))
  change IsLeast _ (F.inf id)
  constructor
  · change F.inf id ∈ I.spaces ∧ s ⊆ ↑(F.inf id)
    apply Finset.inf_induction (s := F) (f := id)
      (p := fun P : AffineSubspace ℝ E(n) ↦ P ∈ I.spaces ∧ s ⊆ P)
    · exact ⟨I.top_mem, Set.subset_univ _⟩
    · intro P hP Q hQ
      have hsub : s ⊆ (↑(P ⊓ Q) : Set E(n)) := fun x hx ↦ ⟨hP.2 hx, hQ.2 hx⟩
      exact ⟨I.inter_mem _ hP.1 _ hQ.1 (hs.mono hsub), hsub⟩
    · intro P hP
      exact Finset.mem_filter.mp hP
  · intro P hP
    have hmem : P ∈ F := Finset.mem_filter.mpr ⟨hP.1, hP.2⟩
    exact Finset.inf_le (f := id) hmem

/-- With only the ambient constraint, every set has the whole space as its carrier.
Sources: Ashwin, Karabacak & Nowotny (2011), §§2–2.1, Eqs. (2), (6). -/
@[simp] theorem unconstrained_carrier (s : Set E(n)) : (unconstrained n).carrier s = ⊤ := by
  classical
  unfold AffineConstraints.carrier
  apply top_unique
  apply Finset.le_inf
  intro P hP
  have hm : P ∈ (unconstrained n).spaces := (Finset.mem_filter.mp hP).1
  have htop : P = ⊤ := Finset.mem_singleton.mp hm
  exact htop.ge

/-- The admissible fields are `C¹` and tangent to every prescribed affine space at each of its
points. They have a global forward solution from every point and a nonempty compact global
attractor `A`: each forward time map sends `A` onto itself and sends each bounded set eventually
inside every positive-radius neighborhood of `A`, uniformly over that set. No backward
completeness outside the attractor is imposed.
Sources: Ashwin, Karabacak & Nowotny (2011), §§2–2.1, Eqs. (1), (4)–(5); affine tangency uses
the direction of the affine space. -/
def AffineConstraints.Admits (I : AffineConstraints n) (f : E(n) → E(n)) : Prop :=
  ContDiff ℝ 1 f ∧ (∀ P ∈ I.spaces, ∀ x ∈ P, f x ∈ P.direction) ∧
    ∃ (φ : ℝ → E(n) → E(n)) (A : Set E(n)),
      (∀ x, φ 0 x = x ∧ IsIntegralCurveOn (fun t ↦ φ t x) (fun _ ↦ f) (Ici 0)) ∧
      A.Nonempty ∧ IsCompact A ∧ (∀ t ≥ 0, φ t '' A = A) ∧
      ∀ B : Set E(n), Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ t in atTop, ∀ x ∈ B, ∃ a ∈ A, dist (φ t x) a < ε

/-- For an affine space `P`, compress `Df(x)` to its direction by inclusion followed by
orthogonal projection. If `f` is differentiable at `x ∈ P` and tangent along `P`, this is the
restriction of the linearization. Outside differentiability Lean's `fderiv` is zero.
Sources: Ashwin, Karabacak & Nowotny (2011), §2.1, proof of Theorem 1 (restricted Morse index). -/
noncomputable def restrictedJacobian (P : AffineSubspace ℝ E(n)) (f : E(n) → E(n)) (x : E(n)) :
    Module.End ℝ P.direction :=
  P.direction.orthogonalProjectionOnto.toLinearMap.comp
    ((fderiv ℝ f x).toLinearMap.comp P.direction.subtype)

/-- At a point of a prescribed affine space, if a field is differentiable there and takes
values in the direction everywhere on that space, its compressed Jacobian acts on every tangent
vector exactly as its ambient derivative does.
Sources: Ashwin, Karabacak & Nowotny (2011), §2.1, Eqs. (5), (8); identity derived here. -/
theorem restrictedJacobian_apply {P : AffineSubspace ℝ E(n)} {f : E(n) → E(n)} {x : E(n)}
    (hx : x ∈ P) (hf : DifferentiableAt ℝ f x) (ht : ∀ y ∈ P, f y ∈ P.direction)
    (v : P.direction) : (restrictedJacobian P f x v : E(n)) = fderiv ℝ f x v := by
  let c (t : ℝ) := t • (v : E(n)) + x
  have hc : HasDerivAt c (v : E(n)) 0 := by
    simpa [c] using (((hasDerivAt_id' (0 : ℝ)).smul_const (v : E(n))).add_const x)
  have hc₀ : c 0 = x := by simp [c]
  have hf' : HasFDerivAt f (fderiv ℝ f x) (c 0) := by
    rw [hc₀]
    exact hf.hasFDerivAt
  have hd := hf'.comp_hasDerivAt 0 hc
  have hm (t : ℝ) : f (c t) ∈ P.direction :=
    ht _ (AffineSubspace.vadd_mem_of_mem_direction (P.direction.smul_mem t v.property) hx)
  have hv : fderiv ℝ f x v ∈ P.direction := by
    apply P.direction.isClosed_of_finiteDimensional.mem_of_tendsto
      (hasDerivAt_iff_tendsto_slope.mp hd)
    exact .of_forall fun t ↦ P.direction.smul_mem _ (P.direction.sub_mem (hm t) (hm 0))
  exact congrArg Subtype.val (P.direction.orthogonalProjectionOnto_mem_subspace_eq_self
    (⟨_, hv⟩ : P.direction))

/-- An ordered list of `p + 1` vertices and orbit images, indexed cyclically (so length one is
allowed). These are geometric sets, not parametrizations; `IsCycleFor` imposes the ODE.
Sources: Ashwin, Karabacak & Nowotny (2011), §2, Eq. (1), footnote 2 and §2.1, Eq. (7). -/
structure CycleData (n p : ℕ) where
  /-- The cyclically ordered equilibrium locations.
  Sources: Ashwin, Karabacak & Nowotny (2011), §2, definition of a cycle. -/
  vertex : Fin (p + 1) → E(n)
  /-- The image of each connecting orbit, without its asymptotic endpoints.
  Sources: Ashwin, Karabacak & Nowotny (2011), §2, definition of a cycle. -/
  edge : Fin (p + 1) → Set E(n)

/-- Each listed vertex is a zero of the field whose derivative has no complex characteristic
root on the imaginary axis. Each edge is the range of a nonconstant complete solution, tending
to its vertex at `−∞` and to the cyclic successor at `+∞`. A one-vertex orbit must still be
nonconstant. In the robustness criterion the field is `C¹`.
Sources: Ashwin, Karabacak & Nowotny (2011), §2, Eq. (1) and footnotes 1–2. -/
def CycleData.IsCycleFor (C : CycleData n p) (f : E(n) → E(n)) : Prop :=
  ∀ i, (f (C.vertex i) = 0 ∧
      ∀ z ∈ (fderiv ℝ f (C.vertex i)).toLinearMap.charpoly.aroots ℂ, z.re ≠ 0) ∧
    ∃ γ : ℝ → E(n), IsIntegralCurve γ (fun _ ↦ f) ∧ range γ = C.edge i ∧
      (∃ t, γ t ≠ γ 0) ∧ Tendsto γ atBot (𝓝 (C.vertex i)) ∧
      Tendsto γ atTop (𝓝 (C.vertex (i + 1)))

/-- If the data form a cycle of `f`, both endpoints of each connection belong to its minimal
carrier in any finite affine constraint family: both are limits of points on that orbit.
Sources: Ashwin, Karabacak & Nowotny (2011), §2.1, Eqs. (6)–(7); endpoint inclusion derived here. -/
theorem CycleData.endpoints_mem_carrier {C : CycleData n p} {f : E(n) → E(n)}
    (hC : C.IsCycleFor f) (I : AffineConstraints n) (i : Fin (p + 1)) :
    C.vertex i ∈ I.carrier (C.edge i) ∧ C.vertex (i + 1) ∈ I.carrier (C.edge i) := by
  obtain ⟨γ, _, he, _, hback, hfwd⟩ := (hC i).2
  rw [← he]
  have h := (I.isLeast_carrier (Set.range_nonempty γ)).1.2
  have hc := (I.carrier (range γ)).isClosed_of_finiteDimensional
  exact ⟨hc.mem_of_tendsto hback (.of_forall fun t ↦ h (mem_range_self t)),
    hc.mem_of_tendsto hfwd (.of_forall fun t ↦ h (mem_range_self t))⟩

/-- The restricted unstable index of the source plus the restricted stable index of the target
is at least one more than the carrier dimension, on every cyclic edge. Indices count complex
roots of the compressed Jacobians with strictly positive or strictly negative real part, with
algebraic multiplicities. If both endpoints lie in the edge's carrier and are hyperbolic equilibria
of a `C¹` field tangent to that carrier, the counts give the dimensions of the source's unstable
manifold and the target's stable manifold for the restricted field. The test does not assert
transversality.
Sources: Ashwin, Karabacak & Nowotny (2011), §2.1, Eq. (8) and proof of Theorem 1. -/
noncomputable def CycleData.MeetsIndexBound (C : CycleData n p) (I : AffineConstraints n)
    (f : E(n) → E(n)) : Prop :=
  ∀ i, let P := I.carrier (C.edge i)
       let roots := fun x ↦ (restrictedJacobian P f x).charpoly.aroots ℂ
       Module.finrank ℝ P.direction + 1 ≤
         (roots (C.vertex i)).countP (fun z ↦ 0 < z.re) +
         (roots (C.vertex (i + 1))).countP (fun z ↦ z.re < 0)

private theorem sign_count_le (s : Multiset ℂ) :
    s.countP (fun z ↦ 0 < z.re) + s.countP (fun z ↦ z.re < 0) ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rcases lt_trichotomy z.re 0 with h | h | h
    · simp [h, not_lt_of_gt h]
      omega
    · simp [h]
      omega
    · simp [h, not_lt_of_gt h]
      omega

/-- On a nonempty cyclic list whose edges all have the same minimal affine carrier, the
restricted-index inequalities cannot all hold, for any field. At a vertex of minimum unstable
index its successor has at least that index; the two half-plane root counts there cannot exceed
the carrier dimension. In particular, the obstruction applies to unconstrained perturbations.
Sources: Ashwin, Karabacak & Nowotny (2011), §2, Eqs. (2)–(3), Proposition 1; common-carrier
form derived here. -/
theorem CycleData.not_meetsIndexBound_of_common_carrier (C : CycleData n p)
    (I : AffineConstraints n) (f : E(n) → E(n)) (P : AffineSubspace ℝ E(n))
    (hP : ∀ i, I.carrier (C.edge i) = P) : ¬ C.MeetsIndexBound I f := by
  let roots (i : Fin (p + 1)) := (restrictedJacobian P f (C.vertex i)).charpoly.aroots ℂ
  let u (i : Fin (p + 1)) := (roots i).countP (fun z ↦ 0 < z.re)
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image u Finset.univ_nonempty
  have hmin := hi (i + 1) (Finset.mem_univ _)
  have hcard : (roots (i + 1)).card ≤ Module.finrank ℝ P.direction := by
    simpa only [LinearMap.charpoly_natDegree] using
      (restrictedJacobian P f (C.vertex (i + 1))).charpoly.card_roots_map_le_natDegree
        (f := algebraMap ℝ ℂ)
  have hsign := sign_count_le (roots (i + 1))
  intro h
  let test (Q : AffineSubspace ℝ E(n)) := Module.finrank ℝ Q.direction + 1 ≤
    ((restrictedJacobian Q f (C.vertex i)).charpoly.aroots ℂ).countP (fun z ↦ 0 < z.re) +
    ((restrictedJacobian Q f (C.vertex (i + 1))).charpoly.aroots ℂ).countP (fun z ↦ z.re < 0)
  have he : test (I.carrier (C.edge i)) := h i
  have hedge : test P := (hP i) ▸ he
  change Module.finrank ℝ P.direction + 1 ≤ u i +
    (roots (i + 1)).countP (fun z ↦ z.re < 0) at hedge
  change u (i + 1) + _ ≤ _ at hsign
  omega

/-- On a compact test set `K`, the values and first derivatives of two fields must each differ
by strictly less than `δ` at every point (operator norm for derivatives). With `δ > 0` these
are basic compact-open `C¹` closeness tests on `C¹` fields.
Sources: Ashwin, Karabacak & Nowotny (2011), §2, robustness (compact-open `C¹` convention). -/
def C1CloseOn (K : Set E(n)) (δ : ℝ) (f g : E(n) → E(n)) : Prop :=
  ∀ x ∈ K, dist (g x) (f x) < δ ∧ dist (fderiv ℝ g x) (fderiv ℝ f x) < δ

/-- The reference field is admissible and has the given cycle. For each positive geometric
tolerance there is a compact-open `C¹` neighborhood in which every admissible field has a cycle
with the same ordered minimal carriers, vertices within that tolerance and corresponding orbit
images within that Hausdorff distance. Orbit images of a cycle are nonempty and bounded, and
taking their closures does not change the Hausdorff distance.
Sources: Ashwin, Karabacak & Nowotny (2011), §§2–2.1, definition of robustness, Eq. (7) and
remarks 1–2 after Theorem 1. -/
def CycleData.Robust (C : CycleData n p) (I : AffineConstraints n) (f : E(n) → E(n)) : Prop :=
  I.Admits f ∧ C.IsCycleFor f ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K : Set E(n), IsCompact K ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ g, I.Admits g → C1CloseOn K δ f g →
      ∃ D : CycleData n p, D.IsCycleFor g ∧ ∀ i,
        I.carrier (D.edge i) = I.carrier (C.edge i) ∧ dist (D.vertex i) (C.vertex i) < ε ∧
        Metric.hausdorffDist (D.edge i) (C.edge i) < ε

end NeuralHeteroclinic
