/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Topology/HilbertSmith3D.lean` (leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e), manifest
`manifests/problems/hilbert_smith_padic_dimension_three.toml` (revision 1).
Authors: Jack McCarthy (benchmark submitter).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

The adapted portion is the statement of `hilbert_smith_padic_dimension_three`.
lean-eval ships no `NOTICE` file.
-/
module

public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Order.Group.End
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic.ENatToNat
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Covering.Deck
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Separation.CompletelyRegular
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.SimplyConnectedProd
import MathlibExt.AlgebraicTopology.SingularHomology.FinitePunctures
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import MathlibExt.Topology.Covering.UniversalCover
import MathlibExt.Topology.Homotopy.SphereSimplyConnected

/-!
# No continuous faithful `ℤ_p` action on a connected 3-manifold

This module proves that the additive group of `p`-adic integers cannot act continuously and
faithfully on a connected, Hausdorff, second-countable space with charts in `ℝ³`.

## Main results

* `MathlibExt.Topology.HilbertSmith3DWanted.Topology.hilbert_smith_padic_dimension_three`:
  Pardon's theorem, the `p`-adic case of the Hilbert–Smith conjecture in dimension three.

## Proof

The invariant set is built as in section 4.3 of the paper; the rest of the argument uses no
surfaces in 3-manifolds.

1. A homeomorphism of prime order that fixes a round ball pointwise is the identity near every
   boundary point of the ball (a degree argument modulo `p`). So a faithful action is nontrivial
   near some point under every subgroup `p ^ k ℤ_p`, and a rescaled chart gives an action on an open
   subset of `ℝ³` that moves points very little.
2. In this open set there is an invariant region `U = N \ I`. Here `I` is compact and, up to a small
   error, a solid torus with small handles, and some class in `H¹(N; ℤ/p)` is moved by the action
   already on `I`. The classes in `H¹(U; ℤ)` given by the core and the axis of the torus are
   invariant and have product one on a surface round `I`.
3. Let `Γ` be the quotient of the fundamental group of `U` by its largest subgroup without
   homomorphisms onto `ℤ/p`. The cover of `U` with group `Γ`, computed on finer and finer lattices,
   has the homology of a point modulo `p`. Indeed a second homology class would give a finite cut of
   a graph of lattice cubes with two big sides. The translates of a suitable minimal cut are nested,
   and counting them contradicts the product of the two integral classes or `H¹(ℝ³) = 0`.
4. So `Γ` acts freely on a finite-dimensional acyclic poset. Smith theory for the action of a finite
   cyclic `p`-group on the chains of a coinduced poset then shows that the action is trivial on the
   class of step 2, a contradiction.

## References

* John Pardon, 'The Hilbert-Smith conjecture for three-manifolds', Journal of the American
  Mathematical Society 26 (2013), no. 3, 879-899, Theorem 1.5.
  https://doi.org/10.1090/S0894-0347-2013-00766-3
-/

namespace HilbertSmith3D

/-! # Reduction to a small action on an open subset of `ℝ³` -/

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section

open Set Metric Filter Topology Function

section LocalDegree

open CategoryTheory Limits AlgebraicTopology

private noncomputable abbrev S2 := sphere (0 : E3) 1

private theorem norm_S2 (r : ℝ) (u : S2) : ‖r • u.1‖ = |r| := by simp [norm_smul]

private theorem add_smul_S2 (u : S2) (x : E3) {t R : ℝ} (h0 : 0 < t) (h : t ≤ R) :
    x + t • u.1 ∈ closedBall x R ∧ x + t • u.1 ≠ x := by
  have := norm_S2 t u
  rw [abs_of_pos h0] at this
  exact ⟨by simpa [this], fun e => h0.ne' (by simpa [add_eq_left.1 e] using this.symm)⟩

variable {p : ℕ} {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Reduced second homology with coefficients modulo `p`. -/
private noncomputable abbrev HF (p : ℕ) : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  reducedSingularHomologyFunctor AddCommGrpCat.{0} (.of (ZMod p)) 2

private noncomputable abbrev HM (p : ℕ) (X : Type) [TopologicalSpace X] : AddCommGrpCat.{0} :=
  (HF p).obj (.of X)

private noncomputable def push (f : C(X, Y)) : HM p X →+ HM p Y := ((HF p).map (TopCat.ofHom f)).hom

private theorem push_comp (f : C(X, Y)) (g : C(Y, Z)) (c : HM p X) :
    push g (push f c) = push (g.comp f) c := by
  unfold push
  rw [TopCat.ofHom_comp, Functor.map_comp]
  rfl

private theorem push_id (c : HM p X) : push (.id X) c = c :=
  congrArg (fun f => f.hom c) ((HF p).map_id (.of X))

private theorem push_const (y : Y) (c : HM p X) : push (.const X y) c = 0 := by
  rw [show ContinuousMap.const X y = (.const Unit y : C(Unit, Y)).comp (.const X ()) from rfl,
    ← push_comp, show push (.const X ()) c = 0 from congrArg (fun f => f.hom c)
      ((isZero_reducedSingularHomology_of_contractible AddCommGrpCat.{0} (.of (ZMod p)) 2
        Unit).eq_of_tgt ((HF p).map (TopCat.ofHom (.const X ()))) 0), map_zero]

open Classical in
/-- The image of the class `c` under a map of the sphere into `A`. -/
private noncomputable def cl (c : HM p S2) (A : Set E3) (g : S2 → E3) : HM p A :=
  if h : Continuous g ∧ ∀ u, g u ∈ A then push ⟨fun u => ⟨g u, h.2 u⟩, h.1.subtype_mk _⟩ c else 0

variable (c : HM p S2) {A B : Set E3} {g : S2 → E3}

private theorem cl_eq (h1 : Continuous g) (h2 : ∀ u, g u ∈ A) :
    cl c A g = push ⟨fun u => ⟨g u, h2 u⟩, h1.subtype_mk _⟩ c := dite_eq_left ⟨h1, h2⟩

private theorem push_cl (k : C(A, B)) {g' : S2 → E3} (hg : Continuous g) (hA : ∀ u, g u ∈ A)
    (h : ∀ u, k ⟨g u, hA u⟩ = g' u) : push k (cl c A g) = cl c B g' := by
  obtain rfl : (fun u => (k ⟨g u, hA u⟩ : E3)) = g' := funext h
  rw [cl_eq c hg hA, cl_eq c (by fun_prop) fun u => (k ⟨g u, hA u⟩).2, push_comp]
  rfl

private theorem cl_const {a : E3} (ha : a ∈ A) : cl c A (fun _ => a) = 0 :=
  (cl_eq c continuous_const fun _ => ha).trans (push_const (⟨a, ha⟩ : A) c)

private theorem cl_homotopy (G : ℝ → S2 → E3)
    (hG : ContinuousOn (fun q : ℝ × S2 => G q.1 q.2) (Icc 0 1 ×ˢ univ))
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, G s u ∈ A) : cl c A (G 0) = cl c A (G 1) := by
  have h1 : Continuous fun q : unitInterval × S2 => G q.1 q.2 :=
    hG.comp_continuous (f := fun q : unitInterval × S2 => ((q.1 : ℝ), q.2)) (by fun_prop)
      fun q => ⟨q.1.2, trivial⟩
  have h2 (s : unitInterval) : Continuous (G s) := h1.comp (.prodMk_right s)
  rw [cl_eq c (g := G 0) (h2 0) (hA 0 (by simp)), cl_eq c (g := G 1) (h2 1) (hA 1 (by simp)),
    push, push,
    reducedSingularHomology_map_eq_of_homotopy (C := AddCommGrpCat.{0})]
  exact { toFun := fun q => ⟨G q.1 q.2, hA _ q.1.2 _⟩
          continuous_toFun := h1.subtype_mk _
          map_zero_left := fun _ => rfl
          map_one_left := fun _ => rfl }

private theorem cl_linear {a b : S2 → E3} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, (1 - s) • a u + s • b u ∈ A) : cl c A a = cl c A b := by
  simpa using cl_homotopy c (fun s u => (1 - s) • a u + s • b u) (by fun_prop) h

/-- A class of the sphere which has degree one round the origin. -/
private theorem exists_class (p : ℕ) : ∃ (c : HM p S2) (φ : HM p ({0}ᶜ : Set E3) →+ ZMod p),
    ∀ r > (0 : ℝ), φ (cl c {0}ᶜ fun u => r • u.1) = 1 := by
  let e : HM p (ULift.{0} S2) ≅ .of (ZMod p) :=
    reducedSphereHomologyIso (AddCommGrpCat.of (ZMod p)) 2
  let k : C(({0}ᶜ : Set E3), ULift.{0} S2) := ⟨fun v => ⟨‖v.1‖⁻¹ • v.1, by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 v.2)]⟩, by
    refine continuous_uliftUp.comp (.subtype_mk (.smul (.inv₀ ?_ fun v => norm_ne_zero_iff.2 v.2)
      ?_) _) <;> fun_prop⟩
  refine ⟨push ⟨ULift.down, continuous_uliftDown⟩ (e.inv.hom (1 : ZMod p)),
    e.hom.hom.comp (push k), fun r hr => ?_⟩
  rw [cl_eq _ (by fun_prop) fun u => (add_smul_S2 u 0 hr le_rfl).2 ∘ (by simpa using ·), push_comp,
    AddMonoidHom.comp_apply, push_comp]
  refine .trans ?_ (congrArg (fun f => f.hom (1 : ZMod p)) e.inv_hom_id)
  refine congrArg e.hom.hom (.trans (congrArg (fun f => push f _) (ContinuousMap.ext
    fun u => ?_ : _ = .id _)) (push_id _))
  refine ULift.down_injective (Subtype.ext ?_)
  change ‖r • u.down.1‖⁻¹ • r • u.down.1 = u.down.1
  rw [norm_S2, abs_of_pos hr, inv_smul_smul₀ hr.ne']

/-- Classes of the complement of a finite set are detected at the single punctures. -/
private theorem eq_zero_of_punctures {F : Set E3} [Finite F] (z : HM p (Fᶜ : Set E3))
    (h : ∀ x (hx : F ⊇ {x}), push (.inclusion (compl_subset_compl.2 hx)) z = 0) : z = 0 := by
  let G := AddCommGrpCat.of (ZMod p)
  let P (A : Set E3) : TopPair.{0} := .ofSubset (X := .of E3) A
  have : ∀ A, ContractibleSpace (P A).fst := fun _ => inferInstanceAs (ContractibleSpace E3)
  let a (A) := relativeSingularHomologyReducedIsoOfContractibleAmbient AddCommGrpCat.{0} G (P A) 2
  let ζ : AddCommGrpCat.of ℤ ⟶ (HF p).obj (P Fᶜ).snd :=
    AddCommGrpCat.ofHom (zmultiplesHom (HM p (Fᶜ : Set E3)) z)
  have h0 : ζ ≫ (a Fᶜ).inv = 0 := by
    rw [← cancel_mono (finitePunctureIso (X := .of E3) F G 3).hom]
    refine biproduct.hom_ext _ _ fun x => ?_
    rw [Category.assoc, Category.assoc, finitePunctureIso_hom_π, zero_comp, zero_comp,
      ← cancel_mono (a {x.1}ᶜ).hom, Category.assoc, Category.assoc,
      relativeSingularHomologyReducedIsoOfContractibleAmbient_hom_naturality,
      Iso.inv_hom_id_assoc, zero_comp]
    ext
    exact (congrArg (push _) (one_zsmul z)).trans (h x (singleton_subset_iff.2 x.2))
  rw [Iso.comp_inv_eq, zero_comp] at h0
  exact (one_zsmul z).symm.trans (congrArg (fun f => f.hom (1 : ℤ)) h0)

private theorem comb_pos {s a b : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - s) * a + s * b := by
  rcases hs.1.eq_or_lt with rfl | h
  · simpa
  · nlinarith [mul_pos h hb, mul_nonneg (sub_nonneg.2 hs.2) ha.le]

/-- The class of `f - y` on the sphere of radius `ρ` round `x`. -/
private noncomputable def loc (f : E3 → E3) (y x : E3) (ρ : ℝ) : HM p ({0}ᶜ : Set E3) :=
  cl c {0}ᶜ fun u => f (x + ρ • u.1) - y

/-- The ball of radius `ρ` round `x` lies in `B` and meets the fibre of `f` over `y` only in `x`. -/
private def IsoR (B : Set E3) (f : E3 → E3) (y x : E3) (ρ : ℝ) : Prop :=
  0 < ρ ∧ closedBall x ρ ⊆ B ∧ ∀ z ∈ closedBall x ρ, f z = y → z = x

variable {f : E3 → E3} {x y q : E3} {r R : ℝ}

private theorem loc_radius (hf : ContinuousOn f B) (h : IsoR B f y x R) {ρ : ℝ} (hρ : 0 < ρ)
    (hR : ρ ≤ R) : loc c f y x ρ = loc c f y x R := by
  have key {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (u : S2) := add_smul_S2 u x (comb_pos hs hρ h.1)
    (show (1 - s) * ρ + s * R ≤ R by nlinarith [hs.2])
  have := cl_homotopy c (A := {0}ᶜ) (fun s u => f (x + ((1 - s) * ρ + s * R) • u.1) - y) ?_
    fun s hs u e => (key hs u).2 (h.2.2 _ (key hs u).1 (sub_eq_zero.1 e))
  · simpa [loc] using this
  · exact .sub (hf.comp (f := fun a : ℝ × S2 => x + ((1 - a.1) * ρ + a.1 * R) • a.2.1)
      (by fun_prop) fun a ha => h.2.1 (key ha.1 a.2).1) continuousOn_const

private theorem exists_ret (q : E3) (hr : 0 < r) : ∃ π : E3 → E3, Continuous π ∧
    (∀ v ∈ closedBall q r, π v = v) ∧ ∀ v ∉ closedBall q r, dist (π v) q = r := by
  have (v : E3) : max r ‖v - q‖ ≠ 0 := (hr.trans_le (le_max_left _ _)).ne'
  refine ⟨fun v => q + (r / max r ‖v - q‖) • (v - q), by fun_prop (disch := assumption),
    fun v hv => by simp [max_eq_left (mem_closedBall_iff_norm.1 hv), hr.ne'], fun v hv => ?_⟩
  have h1 : r < ‖v - q‖ := by simpa [dist_eq_norm] using hv
  simp [max_eq_right h1.le, norm_smul, abs_of_pos hr, (hr.trans h1).ne']

/-- The local degrees over `y` add up to the degree on the large sphere. -/
private theorem sum_loc {φ : HM p ({0}ᶜ : Set E3) →+ ZMod p}
    (hφ : ∀ r > (0 : ℝ), φ (cl c {0}ᶜ fun u => r • u.1) = 1) (hr : 0 < r)
    (fc : ContinuousOn f (closedBall q r)) (hstd : loc c f y q r = cl c {0}ᶜ fun u => r • u.1)
    {Φ : Finset E3} (hΦ : ∀ x, x ∈ Φ ↔ x ∈ closedBall q r ∧ f x = y)
    (hb : ∀ x ∈ Φ, dist x q < r) {ρ : E3 → ℝ}
    (hρ : ∀ x ∈ Φ, IsoR (closedBall q r) f y x (ρ x)) :
    ∑ x ∈ Φ, φ (loc c f y x (ρ x)) = 1 := by
  let F : Set E3 := Φ
  have m1 (u : S2) : q + r • u.1 ∈ Fᶜ := fun h => by
    simpa [norm_S2, abs_of_pos hr] using hb _ h
  have m2 {x} (hx : x ∈ Φ) (u : S2) : x + ρ x • u.1 ∈ Fᶜ := fun h =>
    have h1 := add_smul_S2 u x (hρ x hx).1 le_rfl
    h1.2 ((hρ x hx).2.2 _ h1.1 ((hΦ _).1 h).2)
  have key : cl c Fᶜ (fun u => q + r • u.1) = ∑ x ∈ Φ, cl c Fᶜ fun u => x + ρ x • u.1 := by
    rw [← sub_eq_zero]
    refine eq_zero_of_punctures _ fun x' hx' => ?_
    replace hx' : x' ∈ Φ := by simpa [F] using hx'
    rw [map_sub, map_sum, push_cl c _ (g' := fun u => q + r • u.1) (by fun_prop) m1 fun _ => rfl,
      sub_eq_zero, Finset.sum_eq_single x' (fun x hx hn => ?_) (absurd hx' ·),
      push_cl c _ (g' := fun u => x' + ρ x' • u.1) (by fun_prop) (m2 hx') fun _ => rfl]
    · refine cl_linear c (by fun_prop) (by fun_prop) fun s hs u e => ?_
      have h1 : ((1 - s) * r + s * ρ x') • u.1 = (1 - s) • (x' - q) := by
        linear_combination (norm := module) mem_singleton_iff.1 e
      have h2 := congrArg norm h1
      rw [norm_S2, abs_of_pos (comb_pos hs hr (hρ x' hx').1), norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 hs.2), ← dist_eq_norm] at h2
      linarith [comb_pos hs (sub_pos.2 (hb x' hx')) (hρ x' hx').1]
    · rw [push_cl c _ (g' := fun u => x + ρ x • u.1) (by fun_prop) (m2 hx) fun _ => rfl]
      refine (cl_linear c (b := fun _ => x) (by fun_prop) continuous_const
        fun s hs u e => ?_).trans (cl_const c hn)
      have h1 : x' - x = ((1 - s) * ρ x) • u.1 := by
        linear_combination (norm := module) -mem_singleton_iff.1 e
      have h2 : ‖x' - x‖ ≤ ρ x := by
        rw [h1, norm_S2, abs_of_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (hρ x hx).1.le)]
        nlinarith [hs.1, (hρ x hx).1]
      exact hn ((hρ x hx).2.2 _ (mem_closedBall_iff_norm.2 h2) ((hΦ _).1 hx').2).symm
  obtain ⟨π, hπ, π1, π2⟩ := exists_ret q hr
  have π3 (v) : π v ∈ closedBall q r := by
    by_cases hv : v ∈ closedBall q r
    exacts [(π1 v hv).symm ▸ hv, (π2 v hv).le]
  have hk : ContinuousOn (fun v => f (π v) - y) Fᶜ :=
    ((fc.comp_continuous hπ π3).sub continuous_const).continuousOn
  have := congrArg (fun z => φ (push ⟨_, hk.mapsToRestrict (t := {0}ᶜ) fun v hv e => by
    have h1 := (hΦ _).2 ⟨π3 v, sub_eq_zero.1 e⟩
    by_cases hv' : v ∈ closedBall q r
    exacts [hv (π1 v hv' ▸ h1), (hb _ h1).ne (π2 v hv')]⟩ z)) key
  simp only [map_sum] at this
  rw [push_cl c _ (g' := fun u => f (q + r • u.1) - y) (by fun_prop) m1 fun u =>
    congrArg (f · - y) (π1 _ (add_smul_S2 u q hr le_rfl).1), ← loc, hstd, hφ r hr] at this
  refine .trans (Finset.sum_congr rfl fun x hx => ?_) this.symm
  rw [push_cl c _ (g' := fun u => f (x + ρ x • u.1) - y) (by fun_prop) (m2 hx) fun u =>
    congrArg (f · - y) (π1 _ ((hρ x hx).2.1 (add_smul_S2 u x (hρ x hx).1 le_rfl).1)), ← loc]

end LocalDegree

variable {p : ℕ} {h f : E3 → E3} {V : Set E3}

/-- `h` is a self-map of period `p` of the open set `V`. -/
private structure PerO (p : ℕ) (h : E3 → E3) (V : Set E3) : Prop where
  o : IsOpen V
  c : ContinuousOn h V
  m : MapsTo h V V
  per : ∀ x ∈ V, h^[p] x = x

private theorem PerO.at (H : PerO p h V) {x : E3} (hx : x ∈ V) (i : ℕ) : ContinuousAt h^[i] x :=
  (H.c.iterate H.m i).continuousAt (H.o.mem_nhds hx)

private theorem sum_iterate {M : Type*} [AddCommGroup M] (F : E3 → M) {x : E3} (hx : h^[p] x = x) :
    ∑ i ∈ Finset.range p, F (h^[i] (h x)) = ∑ i ∈ Finset.range p, F (h^[i] x) := by
  have := (Finset.sum_range_succ' (fun i => F (h^[i] x)) p).symm.trans (Finset.sum_range_succ ..)
  simpa [hx] using this

/-- `f` is continuous on `V` and invariant under `h`. -/
private def Inv (h : E3 → E3) (V : Set E3) (f : E3 → E3) : Prop :=
  ContinuousOn f V ∧ ∀ x ∈ V, f (h x) = f x

/-- The map `f` avoids the value `y` on a punctured neighbourhood of `z` (when `f z = y`, `z` is
isolated in the fibre over `y`). -/
private def Isol (f : E3 → E3) (y z : E3) : Prop := ∀ᶠ x in 𝓝[≠] z, f x ≠ y

variable [Fact p.Prime]

private theorem PerO.inv (H : PerO p h V) {x : E3} (hx : x ∈ V) :
    h^[p - 1] (h x) = x ∧ h (h^[p - 1] x) = x := by
  rw [← iterate_succ_apply h, ← iterate_succ_apply' h,
    show (p - 1).succ = p from Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  exact ⟨H.per x hx, H.per x hx⟩

private theorem Isol.map (H : PerO p h V) (hf : Inv h V f) {y z : E3} (hz : z ∈ V)
    (hI : Isol f y z) :
    Isol f y (h z) := by
  have ht := (H.at (H.m hz) (p - 1)).tendsto
  rw [(H.inv hz).1] at ht
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.1 hI), H.o.mem_nhds (H.m hz)]
    with w h1 hw hne hy
  have h2 := (H.inv hw).2
  exact h1 (fun e => hne (e ▸ h2.symm)) (by rw [← hf.2 _ (H.m.iterate _ hw), h2, hy])

private theorem exists_approx {D : Set E3} (hD : IsClosed D) (gc : ContinuousOn f D) (y : E3)
    {ε : ℝ}
    (hε : 0 < ε) : ∃ s : E3 → E3, Continuous s ∧ (∀ x ∈ D, ‖s x - f x‖ < ε) ∧ ∀ z, Isol s y z := by
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hD ⟨D.domRestrict f, gc.domRestrict⟩
  obtain ⟨t, ht, ht', -⟩ := G.continuous.exists_contDiff_approx 1
    (ε := fun _ => ε / 2) continuous_const fun _ => half_pos hε
  have hd (x) := (ht.differentiable one_ne_zero x).hasFDerivAt
  obtain ⟨v, hv, hvS⟩ : ∃ v ∈ ball y (ε / 2), v ∉ t '' {x | (fderiv ℝ t x).det = 0} := by
    by_contra! hn
    exact (measure_ball_pos MeasureTheory.volume y (half_pos hε)).not_ge
      ((MeasureTheory.measure_mono hn).trans_eq
        (MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
          (fun x _ => (hd x).hasFDerivWithinAt) fun _ hx => hx))
  refine ⟨fun x => t x - (v - y), ht.continuous.sub continuous_const, fun x hx => ?_, fun z => ?_⟩
  · have h1 := ht' x
    rw [show G x = f x from DFunLike.congr_fun hG ⟨x, hx⟩, dist_eq_norm] at h1
    rw [sub_right_comm]
    linarith [norm_sub_le (t x - f x) (v - y), mem_ball_iff_norm.1 hv]
  · have h1 : ∀ᶠ x in 𝓝[≠] z, t x ≠ v := by
      by_cases hz : t z = v
      · exact (hd z).eventually_ne ⟨_, ((fderiv ℝ t z).toContinuousLinearEquivOfDetNeZero
          fun e => hvS ⟨z, e, hz⟩).antilipschitzWith⟩
      · exact nhdsWithin_le_nhds (ht.continuous.continuousAt.eventually_ne hz)
    filter_upwards [h1] with x hx e
    exact hx (by linear_combination (norm := module) e)

/-- Invariant maps can be approximated by ones whose fibre over `y` is discrete along `S`,
keeping this property along a compact set `A`. -/
private def Pert (h : E3 → E3) (V : Set E3) (y : E3) (S : Set E3) : Prop :=
  ∀ f A ε, Inv h V f → IsCompact A → A ⊆ V → (∀ z ∈ A, Isol f y z) → 0 < ε →
    ∃ g, Inv h V g ∧ (∀ x ∈ V, ‖g x - f x‖ ≤ ε) ∧ ∀ z ∈ A ∪ S, Isol g y z

private theorem pert_point (H : PerO p h V) (y : E3) {x₀ : E3} (hx₀ : x₀ ∈ V) (hne : h x₀ ≠ x₀)
    {O : Set E3} (hO : O ∈ 𝓝 x₀) : ∃ S ∈ 𝓝 x₀, IsCompact S ∧ S ⊆ O ∧ Pert h V y S := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hN (i) (hi : i ∈ Finset.Ioo 0 p) : ∃ N ∈ 𝓝 x₀, ∀ q ∈ N, h^[i] q ∉ N := by
    obtain ⟨hi0, hip⟩ := Finset.mem_Ioo.1 hi
    have h1 : h^[i] x₀ ≠ x₀ := fun e => Nat.not_dvd_of_pos_of_lt hi0 hip
      (minimalPeriod_eq_prime (H.per x₀ hx₀) hne ▸ IsPeriodicPt.minimalPeriod_dvd e)
    obtain ⟨U, hU, N, hN, hd⟩ := Filter.disjoint_iff.1 (disjoint_nhds_nhds.2 h1)
    exact ⟨N ∩ h^[i] ⁻¹' U, inter_mem hN (H.at hx₀ i hU), fun q hq h2 => hd.le_bot ⟨hq.2, h2.1⟩⟩
  choose! N hN hNd using hN
  obtain ⟨R, hR, hRN⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hO (H.o.mem_nhds hx₀)) ((biInter_finset_mem _).2 hN))
  have hRV : closedBall x₀ R ⊆ V := fun x hx => (hRN hx).1.2
  have hRR : closedBall x₀ (R / 2) ⊆ closedBall x₀ R := closedBall_subset_closedBall (by linarith)
  refine ⟨closedBall x₀ (R / 3), closedBall_mem_nhds _ (by positivity), isCompact_closedBall _ _,
    fun x hx => (hRN (closedBall_subset_closedBall (by linarith) hx)).1.1,
    fun f A ε hf hA hAV hI hε => ?_⟩
  -- the saturation of `A`
  let A' := ⋃ i ∈ Finset.range p, h^[i] '' A
  have hA' : IsCompact A' := (Finset.range p).isCompact_biUnion fun i _ =>
    hA.image_of_continuousOn ((H.c.iterate H.m i).mono hAV)
  have hAA {z} (hz : z ∈ A) {i} (hi : i ∈ Finset.range p) : h^[i] z ∈ A' :=
    mem_iUnion₂.2 ⟨i, hi, z, hz, rfl⟩
  have hI' : ∀ z ∈ A', Isol f y z := by
    intro z hz
    obtain ⟨i, -, z, h1, rfl⟩ := mem_iUnion₂.1 hz
    clear hz
    induction i with
    | zero => exact hI z h1
    | succ i ih => exact iterate_succ_apply' h i z ▸ Isol.map H hf (H.m.iterate i (hAV h1)) ih
  have hAN : A' ⊆ interior {x | f x = y → x ∈ A'} := fun z hz => mem_interior_iff_mem_nhds.2 (by
    filter_upwards [eventually_nhdsWithin_iff.1 (hI' z hz)] with x hx e
    by_contra h1
    exact hx (fun e' => h1 (e' ▸ hz)) e)
  obtain ⟨N₂, hN₂, hAN₂, hN₂'⟩ := normal_exists_closure_subset hA'.isClosed isOpen_interior hAN
  -- the cut-off function
  obtain ⟨l, hl, hl1, hl'⟩ := exists_tsupport_one_of_isOpen_isClosed
    (s := ball x₀ R \ A') (t := closedBall x₀ (R / 2) \ N₂) (isOpen_ball.sdiff hA'.isClosed)
    ((isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure
      (closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall))
    (isClosed_closedBall.sdiff hN₂) fun x hx =>
      ⟨closedBall_subset_ball (by linarith) hx.1, fun h1 => hx.2 (hAN₂ h1)⟩
  have hl0 {x} (hx : x ∉ tsupport l) : l x = 0 := image_eq_zero_of_notMem_tsupport hx
  obtain ⟨δ, hδ, hδ'⟩ := (((isCompact_closedBall x₀ (R / 2)).inter_right
    (isClosed_tsupport l)).inter_right isClosed_closure).exists_forall_le' (s := _ ∩ closure N₂)
      (f := fun x => ‖f x - y‖) ((hf.1.mono ((inter_subset_left.trans inter_subset_left).trans
        (hRR.trans hRV))).sub continuousOn_const).norm (a := 0)
      fun x hx => norm_pos_iff.2 (sub_ne_zero.2 fun e =>
        (hl hx.1.2).2 (interior_subset (hN₂' hx.2) e))
  obtain ⟨s, hs, hsf, hsy⟩ := exists_approx isClosed_closedBall (hf.1.mono hRV) y
    (lt_min hδ (show 0 < ε / p by positivity))
  let e (x : E3) := l x • (s x - f x)
  have he0 {x} (hx : x ∉ tsupport l) : e x = 0 := by simp [e, hl0 hx]
  have hle {x} (hx : x ∈ closedBall x₀ R) : ‖e x‖ < min δ (ε / p) := by
    refine lt_of_le_of_lt ?_ (hsf x hx)
    rw [norm_smul, Real.norm_of_nonneg (hl' x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hl' x).2
  have hec : ContinuousOn e V := l.continuous.continuousOn.smul (hs.continuousOn.sub hf.1)
  let g (x : E3) := f x + ∑ i ∈ Finset.range p, e (h^[i] x)
  refine ⟨g, ⟨hf.1.add (continuousOn_finsetSum _ fun i _ =>
    hec.comp (H.c.iterate H.m i) (H.m.iterate i)), fun x hx => ?_⟩, fun x _ => ?_, ?_⟩
  · simp only [g, sum_iterate e (H.per x hx), hf.2 x hx]
  · calc ‖g x - f x‖ = ‖∑ i ∈ Finset.range p, e (h^[i] x)‖ := by simp [g]
      _ ≤ ∑ i ∈ Finset.range p, ε / p := norm_sum_le_of_le _ fun i _ => by
        by_cases hx : h^[i] x ∈ tsupport l
        · exact ((hle (ball_subset_closedBall (hl hx).1)).trans_le (min_le_right _ _)).le
        · rw [he0 hx, norm_zero]; positivity
      _ = ε := by simp; field_simp
  · rintro z (hz | hz)
    · have h1 : ∀ᶠ x in 𝓝 z, ∀ i ∈ Finset.range p, h^[i] x ∉ tsupport l :=
        (eventually_all_finset _).2 fun i hi => H.at (hAV hz) i
          ((isClosed_tsupport l).isOpen_compl.mem_nhds fun h1 => (hl h1).2 (hAA hz hi))
      filter_upwards [nhdsWithin_le_nhds h1, hI z hz] with x h2 h3
      simpa [g, Finset.sum_eq_zero fun i hi => he0 (h2 i hi)]
    · have h1 : ∀ᶠ x in 𝓝[≠] z, ¬ (x ∈ A' ∧ f x = y) := by
        by_cases h1 : z ∈ A'
        · exact (hI' z h1).mono fun x h2 h3 => h2 h3.2
        · exact nhdsWithin_le_nhds (mem_of_superset (hA'.isClosed.isOpen_compl.mem_nhds h1)
            fun x h2 h3 => h2 h3.1)
      filter_upwards [h1, hsy z, nhdsWithin_le_nhds (isOpen_ball.mem_nhds
        (closedBall_subset_ball (show R / 3 < R / 2 by linarith) hz))] with x h2 h3 h4 h5
      replace h4 := ball_subset_closedBall h4
      have h6 := hRR h4
      have h7 : f x + e x = y := by
        rw [← h5]
        refine congrArg (f x + ·) (Finset.sum_eq_single (f := fun i => e (h^[i] x)) 0
          (fun i hi hi0 => he0 fun h7 => ?_) (absurd (Finset.mem_range.2 hp) ·)).symm
        have h8 := Finset.mem_Ioo.2 ⟨Nat.pos_of_ne_zero hi0, Finset.mem_range.1 hi⟩
        exact hNd i h8 x (mem_iInter₂.1 (hRN h6).2 i h8)
          (mem_iInter₂.1 (hRN (ball_subset_closedBall (hl h7).1)).2 i h8)
      by_cases hx : x ∈ tsupport l
      · by_cases hx' : x ∈ closure N₂
        · have h8 := hδ' x ⟨⟨h4, hx⟩, hx'⟩
          rw [← h7, sub_add_cancel_left, norm_neg] at h8
          exact absurd ((hle h6).trans_le (min_le_left _ _)) h8.not_gt
        · have h8 : l x = 1 := hl1 ⟨h4, fun h9 => hx' (subset_closure h9)⟩
          exact h3 (by simpa [e, h8] using h7)
      · have h8 : f x = y := by simpa [he0 hx] using h7
        have h9 : x ∈ N₂ := by_contra fun h9 =>
          one_ne_zero ((hl1 ⟨h4, h9⟩).symm.trans (hl0 hx))
        exact h2 ⟨interior_subset (hN₂' (subset_closure h9)) h8, h8⟩

private theorem pert_compact (H : PerO p h V) (y : E3) {O K : Set E3} (hO : IsOpen O) (hOV : O ⊆ V)
    (hK : IsCompact K) (hKO : K ⊆ O) (hne : ∀ x ∈ O, h x ≠ x) :
    ∃ S, IsCompact S ∧ K ⊆ interior S ∧ S ⊆ O ∧ Pert h V y S := by
  refine hK.induction_on (p := fun K => ∃ S, IsCompact S ∧ K ⊆ interior S ∧ S ⊆ O ∧ Pert h V y S)
    ⟨∅, isCompact_empty, empty_subset _, empty_subset _,
      fun f A ε hf _ _ hI hε => ⟨f, hf, by simp [hε.le], by simpa using hI⟩⟩
    (fun s t hst ⟨S, h1, h2, h3⟩ => ⟨S, h1, hst.trans h2, h3⟩) ?_ fun x hx => ?_
  · rintro s t ⟨S, h1, h2, h3, h4⟩ ⟨T, k1, k2, k3, k4⟩
    refine ⟨S ∪ T, h1.union k1, union_subset (h2.trans (interior_mono subset_union_left))
      (k2.trans (interior_mono subset_union_right)), union_subset h3 k3,
      fun f A ε hf hA hAV hI hε => ?_⟩
    obtain ⟨g, hg, hgf, hgI⟩ := h4 f A (ε / 2) hf hA hAV hI (half_pos hε)
    obtain ⟨g', hg', hgg, hgI'⟩ := k4 g (A ∪ S) (ε / 2) hg (hA.union h1)
      (union_subset hAV (h3.trans hOV)) hgI (half_pos hε)
    refine ⟨g', hg', fun x hx => ?_, by rwa [← union_assoc]⟩
    linarith [norm_sub_le_norm_sub_add_norm_sub (g' x) (g x) (f x), hgf x hx, hgg x hx]
  · obtain ⟨S, hS, h1, h2, h3⟩ := pert_point H y (hOV (hKO hx)) (hne x (hKO hx))
      (hO.mem_nhds (hKO hx))
    exact ⟨interior S, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hS), S, h1, subset_rfl,
      h2, h3⟩

private theorem sum_eq_zero_of_free {Φ : Finset E3} {F : E3 → ZMod p} (hm : ∀ x ∈ Φ, h x ∈ Φ)
    (hper : ∀ x ∈ Φ, h^[p] x = x) (hne : ∀ x ∈ Φ, h x ≠ x) (hF : ∀ x ∈ Φ, F (h x) = F x) :
    ∑ x ∈ Φ, F x = 0 := by
  classical
  refine (Finset.sum_comp id F).trans (Finset.sum_eq_zero fun b _ => ?_)
  let Ψ := Φ.filter (F · = b)
  have hΨ {x} (hx : x ∈ Ψ) : x ∈ Φ ∧ F x = b := Finset.mem_filter.1 hx
  let g (x : Ψ) : Ψ := ⟨h x, Finset.mem_filter.2
    ⟨hm x (hΨ x.2).1, (hF x (hΨ x.2).1).trans (hΨ x.2).2⟩⟩
  have hg : g^[p ^ 1] = id := funext fun x => Subtype.ext (by
    rw [pow_one, (show Semiconj Subtype.val g h from fun _ => rfl).iterate_right p x]
    exact hper x (hΨ x.2).1)
  have : IsEmpty (fixedPoints g) := ⟨fun x => hne x.1 (hΨ x.1.2).1 (congrArg Subtype.val x.2)⟩
  have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Equiv.Perm.card_fixedPoints_modEq hg)
  rw [Fintype.card_eq_zero (α := fixedPoints g), Fintype.card_coe, Nat.cast_zero] at h1
  rw [nsmul_eq_mul, h1, zero_mul]

/-- Local degrees are invariant under `h`, if `h` is the identity on some ball. -/
private theorem loc_map (c : HM p S2) (H : PerO p h V) (hf : Inv h V f) {q q₀ x y : E3} {r τ : ℝ}
    (hr : 0 < r) (hB : closedBall q (2 * r) ⊆ V) (hq₀ : q₀ ∈ closedBall q r) (hτ : 0 < τ)
    (hid : ∀ z ∈ closedBall q₀ τ, h z = z) (hx : x ∈ closedBall q r) {R R' : ℝ}
    (hR : IsoR (closedBall q r) f y x R) (hR' : IsoR (closedBall q r) f y (h x) R') :
    loc c f y (h x) R' = loc c f y x R := by
  have hrV : closedBall q r ⊆ V := (closedBall_subset_closedBall (by linarith)).trans hB
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall q (2 * r)).uniformContinuousOn_of_continuous (H.c.mono hB)) R' hR'.1
  obtain ⟨t, ht, h1⟩ := exists_between (lt_min hδ (lt_min hr (lt_min hτ (lt_min hR.1 hR'.1))))
  simp only [lt_min_iff] at h1
  obtain ⟨h1, h2, h3, h4, h5⟩ := h1
  rw [← loc_radius c (hf.1.mono hrV) hR ht h4.le, ← loc_radius c (hf.1.mono hrV) hR' ht h5.le]
  let z (s : ℝ) := (1 - s) • q₀ + s • x
  have m1 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : z s ∈ closedBall q r :=
    convex_closedBall q r hq₀ hx (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
  have m1' {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : z s ∈ closedBall q (2 * r) :=
    closedBall_subset_closedBall (by linarith) (m1 hs)
  have m2 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (u : S2) : z s + t • u.1 ∈ closedBall q (2 * r) :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.1 (m1 hs)])
      (add_smul_S2 u (z s) ht h2.le).1
  have m3 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (u : S2) :
      h x + (h (z s + t • u.1) - h (z s)) ∈ closedBall (h x) R' := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, ← dist_eq_norm]
    refine (hu _ (m2 hs u) _ (m1' hs) ?_).le
    rwa [dist_eq_norm, add_sub_cancel_left, norm_S2, abs_of_pos ht]
  have := cl_homotopy c (A := {0}ᶜ) (fun s u => f (h x + (h (z s + t • u.1) - h (z s))) - y) ?_
    fun s hs u e => (add_smul_S2 u (z s) ht le_rfl).2 ?_
  · refine .trans (congrArg (cl c _) (funext fun u => ?_)) (this.trans
      (congrArg (cl c _) (funext fun u => ?_)))
    · simp [z, hid _ (add_smul_S2 u q₀ ht h3.le).1, hid _ (mem_closedBall_self hτ.le)]
    · simp only [z, sub_self, zero_smul, zero_add, one_smul, add_sub_cancel]
      rw [hf.2 _ (hrV (hR.2.1 (add_smul_S2 u x ht h4.le).1))]
  · refine .sub (hf.1.comp (f := fun a : ℝ × S2 => h x + (h (z a.1 + t • a.2.1) - h (z a.1)))
      (continuousOn_const.add (.sub
        (H.c.comp (f := fun a : ℝ × S2 => z a.1 + t • a.2.1) (by fun_prop) ?_)
        (H.c.comp (f := fun a : ℝ × S2 => z a.1) (by fun_prop) ?_))) ?_) continuousOn_const
    exacts [fun a ha => hB (m2 ha.1 a.2), fun a ha => hrV (m1 ha.1),
      fun a ha => hrV (hR'.2.1 (m3 ha.1 a.2))]
  · have h6 := sub_eq_zero.1 (add_eq_left.1 (hR'.2.2 _ (m3 hs u) (sub_eq_zero.1 e)))
    have h7 := congrArg h^[p - 1] h6
    rwa [(H.inv (hB (m2 hs u))).1, (H.inv (hrV (m1 hs))).1] at h7

/-- Newman's theorem at a boundary point of a fixed round ball. -/
private theorem newman_ball (H : PerO p h V) {a q : E3} (hq : q ∈ V) (haq : a ≠ q)
    (hfix : ∀ x ∈ V, dist x a ≤ dist q a → h x = x) : ∀ᶠ x in 𝓝 q, h x = x := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hhq : h q = q := hfix q hq le_rfl
  let n := q - a
  have hn : 0 < ‖n‖ := norm_pos_iff.2 (sub_ne_zero.2 haq.symm)
  -- coordinates which straighten the ball
  let θ (x : E3) := x - q + (‖x - q‖ ^ 2 / (2 * ‖n‖ ^ 2)) • n
  have hθ0 : θ q = 0 := by simp [θ]
  have hθc : Continuous θ := by fun_prop
  have hθn (x) (hx : ¬ dist x a ≤ dist q a) : 0 < inner ℝ (θ x) n := by
    have h1 : dist x a ^ 2 = ‖x - q‖ ^ 2 + 2 * inner ℝ (x - q) n + ‖n‖ ^ 2 := by
      rw [dist_eq_norm, ← norm_add_sq_real]; simp [n]
    have h2 : inner ℝ (θ x) n = inner ℝ (x - q) n + ‖x - q‖ ^ 2 / 2 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
    have h3 : ‖n‖ ^ 2 < dist x a ^ 2 := by rw [← dist_eq_norm]; gcongr; exact not_le.1 hx
    linarith
  obtain ⟨r, hr, hrV⟩ : ∃ r > 0, r < ‖n‖ ∧ closedBall q (2 * r) ⊆ V := by
    obtain ⟨e, he, h1⟩ := nhds_basis_closedBall.mem_iff.1 (H.o.mem_nhds hq)
    obtain ⟨r, h2, h3⟩ := exists_between (lt_min hn (half_pos he))
    exact ⟨r, h2, (lt_min_iff.1 h3).1, (closedBall_subset_closedBall (by
      linarith [(lt_min_iff.1 h3).2])).trans h1⟩
  obtain ⟨hrn, hrV⟩ := hrV
  have hBV : closedBall q r ⊆ V := (closedBall_subset_closedBall (by linarith)).trans hrV
  have hθi : InjOn θ (closedBall q r) := by
    intro x hx x' hx' e
    rw [mem_closedBall_iff_norm] at hx hx'
    by_contra hne
    have h1 : x - x' = ((‖x' - q‖ ^ 2 - ‖x - q‖ ^ 2) / (2 * ‖n‖ ^ 2)) • n := by
      linear_combination (norm := module) e
    have h2 := congrArg norm h1
    have h3 : 0 < ‖x - x'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h4 : |‖x' - q‖ - ‖x - q‖| ≤ ‖x - x'‖ := by
      simpa [norm_sub_rev] using abs_norm_sub_norm_le (x' - q) (x - q)
    rw [norm_smul, Real.norm_eq_abs, abs_div, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity),
      abs_of_pos (by positivity : 0 < 2 * ‖n‖ ^ 2)] at h2
    have h5 : ‖x - x'‖ * (2 * ‖n‖) = (‖x' - q‖ + ‖x - q‖) * |‖x' - q‖ - ‖x - q‖| := by
      rw [h2]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ‖x' - q‖ + ‖x - q‖)]
  -- the invariant map
  let f (x : E3) := ∑ i ∈ Finset.range p, θ (h^[i] x)
  have hf : Inv h V f := ⟨continuousOn_finsetSum _ fun i _ =>
    hθc.comp_continuousOn (H.c.iterate H.m i), fun x hx => sum_iterate θ (H.per x hx)⟩
  have hfx {x} (hx : h x = x) : f x = (p : ℝ) • θ x := by
    simp [f, iterate_fixed hx, Nat.cast_smul_eq_nsmul]
  have hfn {x} (hx : x ∈ V) (hxa : ¬ dist x a ≤ dist q a) : 0 < inner ℝ (f x) n := by
    rw [sum_inner]
    refine Finset.sum_pos (fun i hi => hθn _ fun h1 => hxa ?_) ⟨0, Finset.mem_range.2 hp⟩
    have h2 := H.per x hx
    rw [← Nat.sub_add_cancel (Finset.mem_range.1 hi).le, iterate_add_apply,
      iterate_fixed (hfix _ (H.m.iterate i hx) h1)] at h2
    rwa [h2] at h1
  have hne {x} (hx : x ∈ closedBall q r) (hxq : x ≠ q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      (1 - s) • θ x + s • f x ≠ 0 := by
    by_cases hxa : dist x a ≤ dist q a
    · rw [hfx (hfix x (hBV hx) hxa), smul_smul, ← add_smul]
      exact smul_ne_zero (by simpa using (comb_pos hs one_pos hp').ne')
        fun e => hxq (hθi hx (mem_closedBall_self hr.le) (e.trans hθ0.symm))
    · intro e
      have h1 := congrArg (inner ℝ · n) e
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h1
      exact (comb_pos hs (hθn x hxa) (hfn (hBV hx) hxa)).ne' h1
  have hf0 {x} (hx : x ∈ closedBall q r) (hxq : x ≠ q) : f x ≠ 0 := by
    simpa using hne hx hxq (s := 1) (by simp)
  let U := ball q r ∩ (V ∩ h ⁻¹' ball q r)
  have hU : IsOpen U := isOpen_ball.inter (H.c.isOpen_inter_preimage H.o isOpen_ball)
  have hqU : q ∈ U := ⟨mem_ball_self hr, hq, by simpa [hhq] using hr⟩
  obtain ⟨d, hd, hdU⟩ := ((isCompact_closedBall q r).diff hU).exists_forall_le'
    (f := fun x => ‖f x‖) (hf.1.mono (sdiff_subset.trans hBV)).norm (a := 0)
    fun x hx => norm_pos_iff.2 (hf0 hx.1 fun e => hx.2 (e ▸ hqU))
  have hev : ∀ᶠ x in 𝓝 q, ‖(p : ℝ) • θ x‖ < d / 2 :=
    (by fun_prop : Continuous fun x => ‖(p : ℝ) • θ x‖).continuousAt.eventually_lt
      continuousAt_const (by simpa [hθ0] using hd)
  filter_upwards [hev, closedBall_mem_nhds q hr] with x₁ hy hx₁
  by_contra hn₁
  set y := (p : ℝ) • θ x₁
  obtain ⟨S, hS, hKS, hSO, hP⟩ := pert_compact H y (O := V ∩ (fun x => h x - x) ⁻¹' {0}ᶜ)
    (K := closedBall q r ∩ f ⁻¹' {y})
    ((H.c.sub continuousOn_id).isOpen_inter_preimage H.o isOpen_compl_singleton) inter_subset_left
    ((isCompact_closedBall q r).of_isClosed_subset ((hf.1.mono hBV).preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_singleton) inter_subset_left)
    (fun x hx => ⟨hBV hx.1, fun e => hn₁ (by
      have h1 := hfx (sub_eq_zero.1 e)
      rw [hx.2, (smul_right_injective _ hp'.ne').eq_iff, hθi.eq_iff hx₁ hx.1] at h1
      exact h1 ▸ sub_eq_zero.1 e)⟩)
    fun x hx => sub_ne_zero.1 hx.2
  obtain ⟨d', hd', hdS⟩ := ((isCompact_closedBall q r).diff (isOpen_interior (s := S)))
    |>.exists_forall_le' (f := fun x => ‖f x - y‖)
      ((hf.1.mono (sdiff_subset.trans hBV)).sub continuousOn_const).norm (a := 0)
      fun x hx => norm_pos_iff.2 (sub_ne_zero.2 fun e => hx.2 (hKS ⟨hx.1, e⟩))
  obtain ⟨g, hg, hgf, hgI⟩ := hP f ∅ (min (d / 2) (d' / 2)) hf isCompact_empty (empty_subset _)
    (by simp) (by positivity)
  have hgy {x} (hx : x ∈ closedBall q r) (e : g x = y) : x ∈ S ∧ x ∈ U := by
    have h1 := hgf x (hBV hx)
    rw [e, norm_sub_rev] at h1
    constructor <;> by_contra h2
    · linarith [min_le_right (d / 2) (d' / 2), hdS x ⟨hx, fun h3 => h2 (interior_subset h3)⟩]
    · linarith [min_le_left (d / 2) (d' / 2), hdU x ⟨hx, h2⟩, norm_le_norm_sub_add (f x) y]
  have hfin : (closedBall q r ∩ g ⁻¹' {y}).Finite := by
    by_contra hinf
    obtain ⟨z, hz, h1⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hS
      fun x hx => (hgy hx.1 hx.2).1
    obtain ⟨w, h2, h3⟩ := ((accPt_iff_frequently_nhdsNE.1 h1).and_eventually
      (hgI z (.inr hz))).exists
    exact h3 h2.2
  have hΦ (x) : x ∈ hfin.toFinset ↔ x ∈ closedBall q r ∧ g x = y := hfin.mem_toFinset
  have hΦU {x} (hx : x ∈ hfin.toFinset) := hgy ((hΦ x).1 hx).1 ((hΦ x).1 hx).2
  have hρ (x) (hx : x ∈ hfin.toFinset) : ∃ ρ, IsoR (closedBall q r) g y x ρ := by
    obtain ⟨ρ, h1, h2⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
      (isOpen_ball.mem_nhds (hΦU hx).2.1)
      (eventually_nhdsWithin_iff.1 (hgI x (.inr (hΦU hx).1))))
    exact ⟨ρ, h1, fun z hz => ball_subset_closedBall (h2 hz).1,
      fun z hz e => by_contra fun h3 => (h2 hz).2 h3 e⟩
  choose! ρ hρ using hρ
  obtain ⟨c, φ, hφ⟩ := exists_class p
  obtain ⟨q₀, hq₀, hqq⟩ := Metric.mem_closure_iff.1 (closure_ball a (dist_ne_zero.2 haq.symm) ▸
    mem_closedBall.2 le_rfl : q ∈ closure (ball a (dist q a))) r hr
  have hq₁ : q₀ ∈ closedBall q r := by rw [mem_closedBall, dist_comm]; exact hqq.le
  obtain ⟨τ, hτ, hid⟩ := nhds_basis_closedBall.mem_iff.1
    ((isOpen_ball.inter H.o).mem_nhds ⟨hq₀, hBV hq₁⟩)
  have h1 := sum_loc c hφ hr (hg.1.mono hBV) ?_ hΦ (fun x hx => (hΦU hx).2.1) hρ
  · refine one_ne_zero (h1.symm.trans (sum_eq_zero_of_free (h := h) (fun x hx => ?_)
      (fun x hx => H.per x (hΦU hx).2.2.1) (fun x hx => sub_ne_zero.1 (hSO (hΦU hx).1).2)
      fun x hx => ?_))
    · exact (hΦ _).2 ⟨ball_subset_closedBall (hΦU hx).2.2.2, (hg.2 x (hΦU hx).2.2.1).trans
        ((hΦ x).1 hx).2⟩
    · refine congrArg φ (loc_map c H hg hr hrV hq₁ hτ (fun z hz => hfix z (hid hz).2 (hid hz).1.le)
        ((hΦ x).1 hx).1 (hρ x hx) (hρ _ ?_))
      exact (hΦ _).2 ⟨ball_subset_closedBall (hΦU hx).2.2.2, (hg.2 x (hΦU hx).2.2.1).trans
        ((hΦ x).1 hx).2⟩
  · have m1 (u : S2) := add_smul_S2 u q hr le_rfl
    have m2 (u : S2) : q + r • u.1 ∉ U := fun h1 => by
      simpa [norm_S2, abs_of_pos hr] using h1.1
    have hc {k : E3 → E3} (hk : ContinuousOn k V) : Continuous fun u : S2 => k (q + r • u.1) :=
      hk.comp_continuous (by fun_prop) fun u => hBV (m1 u).1
    refine ((cl_linear c (by fun_prop) (hc hθc.continuousOn) fun s hs u e => ?_).trans
      ((cl_linear c (hc hθc.continuousOn) (hc hf.1) fun s hs u => hne (m1 u).1 (m1 u).2 hs).trans
        (cl_linear c (b := fun u => g (q + r • u.1) - y) (hc hf.1)
          ((hc hg.1).sub continuous_const) fun s hs u e => ?_))).symm
    · have h3 := norm_S2 r u
      rw [abs_of_pos hr] at h3
      have h2 : r • u.1 = -(s * (r ^ 2 / (2 * ‖n‖ ^ 2))) • n := by
        have := mem_singleton_iff.1 e
        simp only [θ, add_sub_cancel_left, h3] at this
        linear_combination (norm := module) this
      rw [h2, norm_smul, norm_neg, Real.norm_of_nonneg (mul_nonneg hs.1 (by positivity))] at h3
      field_simp at h3
      nlinarith [hs.2]
    · have h2 : f (q + r • u.1) = s • (y - (g (q + r • u.1) - f (q + r • u.1))) := by
        linear_combination (norm := module) mem_singleton_iff.1 e
      have h3 := mul_le_of_le_one_left (norm_nonneg (y - (g (q + r • u.1) - f (q + r • u.1)))) hs.2
      rw [← Real.norm_of_nonneg hs.1, ← norm_smul, ← h2] at h3
      linarith [min_le_left (d / 2) (d' / 2), hdU _ ⟨(m1 u).1, m2 u⟩, hgf _ (hBV (m1 u).1),
        norm_sub_le y (g (q + r • u.1) - f (q + r • u.1))]

/-- The interior of the fixed set is relatively closed, Euclidean version. -/
private theorem fixed_closed_euclid (H : PerO p h V) {q : E3} (hq : q ∈ V)
    (hcl : q ∈ closure (interior {x | x ∈ V ∧ h x = x})) : ∀ᶠ x in 𝓝 q, h x = x := by
  let F := interior {x | x ∈ V ∧ h x = x}
  by_contra hqF
  replace hqF : q ∈ Fᶜ := fun h1 => hqF (mem_of_superset (mem_interior_iff_mem_nhds.1 h1)
    fun x hx => hx.2)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 H.o q hq
  obtain ⟨c, hcF, hcd⟩ := Metric.mem_closure_iff.1 hcl (ε / 2) (by positivity)
  obtain ⟨q', hq', hd⟩ := (isOpen_interior.isClosed_compl : IsClosed Fᶜ).exists_infDist_eq_dist
    ⟨q, hqF⟩ c
  have hle : dist c q' ≤ dist c q := hd ▸ infDist_le_dist_of_mem hqF
  have hcq : c ≠ q' := fun e => hq' (e ▸ hcF)
  have hq'V : q' ∈ V := hεV (by
    rw [mem_ball]; linarith [dist_triangle_left q' q c, dist_comm c q])
  refine hq' (mem_interior_iff_mem_nhds.2 (inter_mem (H.o.mem_nhds hq'V)
    (newman_ball H hq'V hcq fun x hxV hx => ?_)))
  have hball : EqOn h id (ball c (dist q' c)) := fun x hx => by
    by_contra hxF
    have h1 := infDist_le_dist_of_mem (x := c) (s := Fᶜ) fun h2 => hxF (interior_subset h2).2
    rw [hd, dist_comm c, dist_comm c] at h1
    exact h1.not_gt hx
  rw [← mem_closedBall, ← closure_ball c (dist_ne_zero.2 hcq.symm)] at hx
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact tendsto_nhds_unique ((H.c.continuousAt (H.o.mem_nhds hxV)).continuousWithinAt.tendsto)
    ((continuousWithinAt_id.tendsto).congr' (hball.symm.eventuallyEq_nhdsWithin))

/-- The interior of the fixed set is relatively closed, manifold version. -/
private theorem fixed_closed_manifold {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E3 M]
    {g : M → M} (hg : Continuous g) {W : Set M} (hW : IsOpen W) (hper : ∀ x ∈ W, g^[p] x = x)
    {q : M} (hq : q ∈ W) (hcl : q ∈ closure (interior {x | g x = x})) :
    q ∈ interior {x | g x = x} := by
  have hgq : g q = q := (isClosed_eq hg continuous_id).closure_subset_iff.2 interior_subset hcl
  let e := chartAt E3 q
  let V : Set M := ⋂ s ∈ Finset.range p, g^[s] ⁻¹' (W ∩ e.source)
  have hVo : IsOpen V := isOpen_biInter_finset fun s _ =>
    (hW.inter e.open_source).preimage (hg.iterate s)
  have hqs : q ∈ e.source := mem_chart_source _ q
  have hqV : q ∈ V := mem_iInter₂.2 fun s _ => by
    rw [mem_preimage, iterate_fixed hgq]; exact ⟨hq, hqs⟩
  have hsub : V ⊆ W ∩ e.source := fun x hx =>
    mem_iInter₂.1 hx 0 (Finset.mem_range.2 (Fact.out : p.Prime).pos)
  have hmap : MapsTo g V V := fun x hx => mem_iInter₂.2 fun s hs => by
    rw [mem_preimage, ← iterate_succ_apply]
    rcases (Nat.succ_le_of_lt (Finset.mem_range.1 hs)).lt_or_eq with h1 | h1
    · exact mem_iInter₂.1 hx _ (Finset.mem_range.2 h1)
    · rw [h1, hper x (hsub hx).1]; exact hsub hx
  let h (y : E3) := e (g (e.symm y))
  have hh {x} (hx : x ∈ V) : h (e x) = e (g x) := by simp only [h, e.left_inv (hsub hx).2]
  have hit (n) {x} (hx : x ∈ V) : h^[n] (e x) = e (g^[n] x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply, iterate_succ_apply, hh hx, ih (hmap hx)]
  have heV {x} (hx : x ∈ V) : e x ∈ e.target ∩ e.symm ⁻¹' V :=
    ⟨e.map_source (hsub hx).2, by rwa [mem_preimage, e.left_inv (hsub hx).2]⟩
  have H : PerO p h (e.target ∩ e.symm ⁻¹' V) := by
    refine ⟨e.isOpen_inter_preimage_symm hVo, ?_, fun y hy => heV (hmap hy.2), fun y hy => ?_⟩
    · exact e.continuousOn.comp (hg.comp_continuousOn (e.continuousOn_symm.mono inter_subset_left))
        fun y hy => (hsub (hmap hy.2)).2
    · have := hit p hy.2
      rwa [e.right_inv hy.1, hper _ (hsub hy.2).1, e.right_inv hy.1] at this
  have key := fixed_closed_euclid H (heV hqV) (mem_closure_iff.2 fun O hO hqO => by
    obtain ⟨x, hx, hxF⟩ := mem_closure_iff.1 hcl _ (hVo.inter (e.isOpen_inter_preimage hO))
      ⟨hqV, hqs, hqO⟩
    refine ⟨e x, hx.2.2, mem_interior.2 ⟨e.target ∩ e.symm ⁻¹' (V ∩ interior {x | g x = x}),
      fun y hy => ⟨⟨hy.1, hy.2.1⟩, ?_⟩,
      e.isOpen_inter_preimage_symm (hVo.inter isOpen_interior),
      (heV hx.1).1, (heV hx.1).2, by rwa [e.left_inv hx.2.1]⟩⟩
    simp only [h, show g (e.symm y) = e.symm y from interior_subset hy.2.2, e.right_inv hy.1])
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hVo.mem_nhds hqV, (e.continuousAt hqs).eventually key] with x hx hx2
  exact e.injOn (hsub (hmap hx)).2 (hsub hx).2 (hh hx ▸ hx2)

end

/-- A continuous action of `ℤ_p` on an open set `V` with `B(1) ⊆ V ⊆ B(1 + η)`, moving points by at
most `η`, and nontrivial arbitrarily close to the origin. -/
private structure SmallAction (p : ℕ) [Fact p.Prime] (η : ℝ) where
  V : Set E3
  isOpen : IsOpen V
  ball_sub : Metric.ball 0 1 ⊆ V
  sub_ball : V ⊆ Metric.ball 0 (1 + η)
  act : ℤ_[p] → E3 → E3
  maps : ∀ α, Set.MapsTo (act α) V V
  act_zero : ∀ x ∈ V, act 0 x = x
  act_add : ∀ α β, ∀ x ∈ V, act (α + β) x = act α (act β x)
  cont : ContinuousOn (fun q : ℤ_[p] × E3 => act q.1 q.2) (Set.univ ×ˢ V)
  small : ∀ α, ∀ x ∈ V, dist (act α x) x ≤ η
  moves : ∀ r > 0, ∃ x ∈ Metric.ball (0 : E3) r, ∃ α, act α x ≠ x

section

open Set Metric Filter Topology Function

variable (p : ℕ) [Fact p.Prime] (M : Type*) [TopologicalSpace M] [AddAction (PadicInt p) M]

/-- Points near which `p ^ k ℤ_p` acts trivially. -/
private def fixInt (k : ℕ) : Set M := interior {x | ∀ α : ℤ_[p], ((p : ℤ_[p]) ^ k * α) +ᵥ x = x}

private theorem fixInt_mono : Monotone (fixInt p M) :=
  monotone_nat_of_le_succ fun k => interior_mono fun x hx α => by
    simpa [pow_succ, mul_assoc] using hx (p * α)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ContinuousVAdd (PadicInt p) M]

/-- The small action from a point with no uniformly trivial neighbourhood. -/
private theorem smallAction_of_point {η : ℝ} (hη : 0 < η) {m : M} (hm : ∀ k, m ∉ fixInt p M k) :
    Nonempty (SmallAction p η) := by
  obtain ⟨e, hme, he0, hB⟩ : ∃ e : OpenPartialHomeomorph M E3, m ∈ e.source ∧ e m = 0 ∧
      closedBall 0 2 ⊆ e.target := by
    let e := chartAt E3 m
    have hms : m ∈ e.source := mem_chart_source _ m
    obtain ⟨ε, hε, hεt⟩ := nhds_basis_closedBall.mem_iff.1
      (e.open_target.mem_nhds (e.map_source hms))
    have hs : 2 / ε ≠ 0 := by positivity
    refine ⟨e.transHomeomorph ((Homeomorph.subRight (e m)).trans (.smulOfNeZero (2 / ε) hs)), hms,
      show (2 / ε) • (e m - e m) = 0 by simp, fun y hy => ?_⟩
    change (2 / ε)⁻¹ • y + e m ∈ e.target
    refine hεt ?_
    rw [mem_closedBall_zero_iff] at hy
    rw [mem_closedBall_iff_norm, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (by positivity), inv_div]
    calc ε / 2 * ‖y‖ ≤ ε / 2 * 2 := by gcongr
      _ = ε := by ring
  let δ : ℝ := min η (1 / 2)
  have hδ : 0 < δ := by positivity
  have hδη : δ ≤ η := min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have hev : ∀ᶠ α : ℤ_[p] in 𝓝 0, ∀ y ∈ closedBall (0 : E3) 2,
      α +ᵥ e.symm y ∈ e.source ∧ dist (e (α +ᵥ e.symm y)) y < δ := by
    refine (isCompact_closedBall (0 : E3) 2).eventually_forall_of_forall_eventually fun y hy => ?_
    have hyt := hB hy
    have hv : (0 : ℤ_[p]) +ᵥ e.symm y = e.symm y := zero_vadd _ _
    have hys := e.map_target hyt
    have c1 : ContinuousAt (fun z : ℤ_[p] × E3 => z.1 +ᵥ e.symm z.2) (0, y) :=
      continuousAt_fst.vadd ((e.continuousAt_symm hyt).comp (f := Prod.snd) continuousAt_snd)
    have c2 : ContinuousAt (fun z : ℤ_[p] × E3 => e (z.1 +ᵥ e.symm z.2)) (0, y) :=
      ContinuousAt.comp (g := e) (by rw [hv]; exact e.continuousAt hys) c1
    exact (c1.eventually (e.open_source.mem_nhds (by simpa))).and
      ((c2.dist continuousAt_snd).eventually_lt continuousAt_const
        (by simpa [e.right_inv hyt]))
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  have hP (α : ℤ_[p]) : ∀ y ∈ closedBall (0 : E3) 2, ((p : ℤ_[p]) ^ k * α) +ᵥ e.symm y ∈ e.source ∧
      dist (e (((p : ℤ_[p]) ^ k * α) +ᵥ e.symm y)) y < δ := by
    refine hεP (lt_of_le_of_lt ?_ hk)
    rw [dist_zero_right, norm_mul, PadicInt.norm_p_pow]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one α)
  let act (α : ℤ_[p]) (y : E3) : E3 := e (((p : ℤ_[p]) ^ k * α) +ᵥ e.symm y)
  have hact0 {x} (hx : x ∈ closedBall (0 : E3) 2) : act 0 x = x := by
    simp only [act, mul_zero, zero_vadd, e.right_inv (hB hx)]
  have hadd (α β) {x} (hx : x ∈ closedBall (0 : E3) 2) : act (α + β) x = act α (act β x) := by
    simp only [act, e.left_inv (hP β x hx).1, vadd_vadd, mul_add]
  have hcont : ContinuousOn (fun q : ℤ_[p] × E3 => act q.1 q.2) (univ ×ˢ closedBall (0 : E3) 2) :=
    e.continuousOn.comp (t := e.source) (.vadd (by fun_prop) (e.continuousOn_symm.comp
      continuousOn_snd fun z hz => hB hz.2)) fun z hz => (hP z.1 z.2 hz.2).1
  have hcb : ball (0 : E3) 2 ⊆ closedBall 0 2 := ball_subset_closedBall
  have hb : ball (0 : E3) 1 ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  refine ⟨{
    V := {z | z ∈ ball (0 : E3) 2 ∧ ∃ α, act α z ∈ ball (0 : E3) 1}
    act := act
    isOpen := isOpen_iff_mem_nhds.2 ?_
    ball_sub := fun x hx => ⟨hb hx, 0, by rwa [hact0 (hcb (hb hx))]⟩
    sub_ball := ?_
    maps := ?_
    act_zero := fun x hx => hact0 (hcb hx.1)
    act_add := fun α β x hx => hadd α β (hcb hx.1)
    cont := hcont.mono (prod_mono le_rfl fun x hx => hcb hx.1)
    small := fun α x hx => ((hP α x (hcb hx.1)).2.trans_le hδη).le
    moves := ?_ }⟩
  · rintro z ⟨hz, α, hα⟩
    have h1 : ContinuousOn (act α) (ball (0 : E3) 2) :=
      hcont.comp (f := fun x : E3 => (α, x)) (by fun_prop) fun x hx => ⟨trivial, hcb hx⟩
    filter_upwards [isOpen_ball.mem_nhds hz, (h1.continuousAt (isOpen_ball.mem_nhds hz))
      (isOpen_ball.mem_nhds hα)] with x hx hx2 using ⟨hx, α, hx2⟩
  · rintro z ⟨hz, α, hα⟩
    rw [mem_ball] at hα ⊢
    linarith [dist_triangle_left z 0 (act α z), (hP α z (hcb hz)).2]
  · rintro α z ⟨hz, β, hβ⟩
    have h1 := (hP (α - β) _ (hcb (hb hβ))).2
    change dist (act _ (act β z)) _ < δ at h1
    rw [← hadd _ _ (hcb hz), sub_add_cancel] at h1
    refine ⟨?_, β - α, by rwa [← hadd _ _ (hcb hz), sub_add_cancel]⟩
    rw [mem_ball] at hβ ⊢
    linarith [dist_triangle (act α z) (act β z) 0]
  · intro r hr
    by_contra! hcon
    refine hm k (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [e.continuousAt hme (he0.symm ▸ ball_mem_nhds 0 (lt_min hr two_pos)),
      e.open_source.mem_nhds hme] with x hx hxs α
    rw [mem_preimage, he0] at hx
    have h2 := hcon (e x) (ball_subset_ball (min_le_left _ _) hx) α
    have h3 := (hP α (e x) (hcb (ball_subset_ball (min_le_right _ _) hx))).1
    simp only [act] at h2
    rw [e.left_inv hxs] at h2 h3
    exact e.injOn h3 hxs h2

variable [T2Space M]

private theorem fixInt_step (i : ℕ) {q : M} (hq : q ∈ fixInt p M (i + 1))
    (hcl : q ∈ closure (fixInt p M i)) : q ∈ fixInt p M i := by
  have hiter (n : ℕ) (x : M) : (((p : ℤ_[p]) ^ i) +ᵥ ·)^[n] x = ((p : ℤ_[p]) ^ i * n) +ᵥ x := by
    rw [vadd_iterate, nsmul_eq_mul, mul_comm]
  have h1 := fixed_closed_manifold (p := p) (continuous_const_vadd ((p : ℤ_[p]) ^ i))
    (W := fixInt p M (i + 1)) isOpen_interior (fun x hx => by
      simpa [hiter, pow_succ] using interior_subset hx 1) hq
    (closure_mono (interior_mono fun x hx => by simpa using hx 1) hcl)
  refine interior_maximal ?_ (isOpen_interior.inter isOpen_interior) ⟨h1, hq⟩
  rintro x ⟨hx1, hx2⟩ α
  have h3 := (PadicInt.zmodRepr_spec α).2
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h3
  obtain ⟨β, hβ⟩ := h3
  rw [show (p : ℤ_[p]) ^ i * α = p ^ i * (α.zmodRepr : ℕ) + p ^ (i + 1) * β by
    linear_combination (p : ℤ_[p]) ^ i * hβ, ← vadd_vadd, interior_subset hx2 β, ← hiter]
  exact iterate_fixed (interior_subset hx1) _

private theorem exists_not_fixInt [ConnectedSpace M] [FaithfulVAdd (PadicInt p) M] :
    ∃ m : M, ∀ k, m ∉ fixInt p M k := by
  by_contra! hcon
  obtain ⟨m₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨k, hk⟩ := hcon m₀
  have hdown (n) {q} (hq : q ∈ fixInt p M (k + n)) (hcl : q ∈ closure (fixInt p M k)) :
      q ∈ fixInt p M k := by
    induction n with
    | zero => exact hq
    | succ n ih =>
      exact ih (fixInt_step p M (k + n) hq
        (closure_mono (fixInt_mono p M (Nat.le_add_right k n)) hcl))
  have huniv : fixInt p M k = univ := IsClopen.eq_univ ⟨isClosed_of_closure_subset fun q hq => by
    obtain ⟨j, hj⟩ := hcon q
    exact hdown j (fixInt_mono p M (Nat.le_add_left j k) hj) hq, isOpen_interior⟩ ⟨m₀, hk⟩
  refine pow_ne_zero k (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℤ_[p]) ≠ 0)
    (FaithfulVAdd.eq_of_vadd_eq_vadd (P := M) fun x => ?_)
  simpa using interior_subset (huniv ▸ mem_univ x : x ∈ fixInt p M k) 1

end

/-- A faithful action on a connected 3-manifold gives, near some point, a small action on an open
subset of `ℝ³` that is nontrivial arbitrarily close to the origin. -/
private theorem exists_smallAction (p : ℕ) [Fact p.Prime]
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [AddAction (PadicInt p) M] [ContinuousVAdd (PadicInt p) M]
    [FaithfulVAdd (PadicInt p) M] (η : ℝ) (hη : 0 < η) : Nonempty (SmallAction p η) := by
  obtain ⟨m, hm⟩ := exists_not_fixInt p M
  exact smallAction_of_point p M hη hm

section

open Set Topology Metric

/-- Two real lifts of a circle-valued map on a preconnected set differ by a constant. -/
private theorem lift_sub {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {a b : X → ℝ}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) (h : ∀ x ∈ S, (a x : UnitAddCircle) = b x)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : a x - b x = a y - b y :=
  hS.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ)) ⟨Int.isClosedEmbedding_coe_real.isEmbedding
    |>.toHomeomorph.symm.isEmbedding.discreteTopology⟩ (ha.sub hb) (fun z hz ↦ by
      have := h z hz
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at this
      simpa using this) hx hy

/-- Circle-valued maps lift on simply connected open sets. -/
private theorem exists_lift {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {U : Set X}
    (hU : IsOpen U) (h : IsSimplyConnected U) {f : X → UnitAddCircle} (hf : ContinuousOn f U) :
    ∃ θ : X → ℝ, ContinuousOn θ U ∧ ∀ x ∈ U, (θ x : UnitAddCircle) = f x := by
  classical
  have := h.simplyConnectedSpace
  have := hU.locallyPathConnectedSpace
  obtain ⟨x₀, hx⟩ := h.nonempty
  obtain ⟨e, he⟩ : ∃ e : ℝ, (e : UnitAddCircle) = f x₀ := QuotientAddGroup.mk_surjective _
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe 1).existsUnique_continuousMap_lifts
    ⟨U.domRestrict f, hf.domRestrict⟩ ⟨x₀, hx⟩ e he
  obtain ⟨g, hg⟩ : ∃ g : X → ℝ, ∀ z : U, g z = F z :=
    ⟨fun z ↦ if hz : z ∈ U then F ⟨z, hz⟩ else 0, by simp⟩
  refine ⟨g, ?_, fun x hx ↦ by simpa [← hg] using congr($hF ⟨x, hx⟩)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  convert F.continuous
  ext z
  exact hg z

/-- **Janiszewski's theorem** in an open set `W` in which circle-valued maps lift on compact
sets: if closed sets `C` and `D` are separated on `W` by a continuous real function and neither
separates `p` from `q` in `W`, then `C ∪ D` does not. -/
private theorem joinedIn_sdiff_union {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {W C D : Set X} (hW : IsOpen W) (hC : IsClosed C) (hD : IsClosed D) {u : X → ℝ}
    (hu : ContinuousOn u W) (h0 : ∀ x ∈ W, x ∈ C → u x = 0) (h1 : ∀ x ∈ W, x ∈ D → u x = 1)
    (hX : ∀ f : X → UnitAddCircle, ContinuousOn f W → ∀ K ⊆ W, IsCompact K →
      ∃ θ : X → ℝ, ContinuousOn θ K ∧ ∀ x ∈ K, (θ x : UnitAddCircle) = f x)
    {p q : X} (hp : JoinedIn (W \ C) p q) (hq : JoinedIn (W \ D) p q) :
    JoinedIn (W \ (C ∪ D)) p q := by
  classical
  by_contra hqA
  have hU := hW.sdiff (hC.union hD)
  let A := pathComponentIn (W \ (C ∪ D)) p
  have hpA : p ∈ A := mem_pathComponentIn_self ⟨hp.source_mem.1, by
    simpa using ⟨hp.source_mem.2, hq.source_mem.2⟩⟩
  have hfr : ∀ x ∈ W, x ∈ frontier A → x ∈ C ∪ D := by
    intro x hW hx
    by_contra hxU
    obtain ⟨y, hy, hyA⟩ := mem_closure_iff.1 (frontier_subset_closure hx) _ (hU.pathComponentIn x)
      (mem_pathComponentIn_self ⟨hW, hxU⟩)
    exact ((hU.pathComponentIn p).frontier_eq ▸ hx).2 (JoinedIn.trans hyA (JoinedIn.symm hy))
  let a := A.piecewise (fun x ↦ 1 - u x) 0
  let b := A.piecewise (fun x ↦ -u x) 0
  have ha : ContinuousOn a (W \ C) := ContinuousOn.piecewise
    (fun x hx ↦ by simp [h1 x hx.1.1 ((hfr x hx.1.1 hx.2).resolve_left hx.1.2)])
    ((continuousOn_const.sub hu).mono fun x hx ↦ hx.1.1) continuousOn_const
  have hb : ContinuousOn b (W \ D) := ContinuousOn.piecewise
    (fun x hx ↦ by simp [h0 x hx.1.1 ((hfr x hx.1.1 hx.2).resolve_right hx.1.2)])
    (hu.neg.mono fun x hx ↦ hx.1.1) continuousOn_const
  have hab : ∀ x, (a x : UnitAddCircle) = b x := fun x ↦ by
    by_cases hx : x ∈ A <;> simp [a, b, hx, AddCircle.coe_period]
  have hc := AddCircle.continuous_mk' (1 : ℝ)
  obtain ⟨γ, hγ⟩ := hp
  obtain ⟨δ, hδ⟩ := hq
  obtain ⟨θ, hθ, hf⟩ := hX (fun x ↦ a x) (continuousOn_of_locally_continuousOn fun x hx ↦ by
      by_cases hxC : x ∈ C
      · exact ⟨Dᶜ, hD.isOpen_compl, fun hxD ↦ by simpa [h0 x hx hxC] using h1 x hx hxD,
          (hc.comp_continuousOn hb).congr fun y _ ↦ hab y⟩
      · exact ⟨Cᶜ, hC.isOpen_compl, hxC, hc.comp_continuousOn ha⟩) (range γ ∪ range δ)
    (union_subset (range_subset_iff.2 fun t ↦ (hγ t).1) (range_subset_iff.2 fun t ↦ (hδ t).1))
    ((isCompact_range γ.continuous).union (isCompact_range δ.continuous))
  have e₁ := lift_sub (isPreconnected_range γ.continuous) (hθ.mono subset_union_left)
    (ha.mono (range_subset_iff.2 hγ)) (fun x hx ↦ hf x (.inl hx)) ⟨0, γ.source⟩ ⟨1, γ.target⟩
  have e₂ := lift_sub (isPreconnected_range δ.continuous) (hθ.mono subset_union_right)
    (hb.mono (range_subset_iff.2 hδ)) (fun x hx ↦ (hf x (.inr hx)).trans (hab x)) ⟨0, δ.source⟩
    ⟨1, δ.target⟩
  simp [a, b, hpA, show q ∉ A from hqA] at e₁ e₂
  linarith

/-- Janiszewski's theorem for disjoint closed sets in a simply connected space: if neither of two
disjoint closed sets separates `p` from `q`, then their union does not. -/
private theorem joinedIn_compl_union {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {C₁ C₂ : Set X} (h₁ : IsClosed C₁)
    (h₂ : IsClosed C₂) (hd : Disjoint C₁ C₂) {p q : X} (hp₁ : JoinedIn C₁ᶜ p q)
    (hp₂ : JoinedIn C₂ᶜ p q) : JoinedIn (C₁ ∪ C₂)ᶜ p q := by
  obtain ⟨u, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed h₁ h₂ hd
  rw [compl_eq_univ_sdiff] at *
  exact joinedIn_sdiff_union isOpen_univ h₁ h₂ u.continuous.continuousOn (fun x _ h ↦ h0 h)
    (fun x _ h ↦ h1 h) (fun f hf K hK _ ↦ (exists_lift isOpen_univ
      (Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace hf).imp
        fun θ h ↦ ⟨h.1.mono hK, fun x hx ↦ h.2 x (hK hx)⟩) hp₁ hp₂

/-- Induction over the small clopen pieces of a compact totally disconnected set. -/
private theorem clopen_induction {X : Type*} [MetricSpace X] {E : Set X} (hE : IsCompact E)
    (hd : IsTotallyDisconnected E) {P : Set X → Prop} (h0 : P ∅)
    (hu : ∀ C D, IsCompact C → IsCompact D → Disjoint C D → P C → P D → P (C ∪ D))
    (hl : ∀ x ∈ E, ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ C ⊆ V, IsCompact C → P C) : P E := by
  have : CompactSpace E := isCompact_iff_compactSpace.1 hE
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_subtype_iff.2 hd
  have hc : ∀ S : Set E, IsClopen S → IsCompact (Subtype.val '' S) := fun S h ↦
    h.1.isCompact.image continuous_subtype_val
  obtain ⟨S, hS, h, hP⟩ := isCompact_univ.induction_on (p := fun s ↦ ∃ S : Set E, s ⊆ S ∧
    IsClopen S ∧ ∀ T ⊆ S, IsClopen T → P (Subtype.val '' T))
    ⟨∅, subset_rfl, isClopen_empty, fun T h _ ↦ by simpa [subset_empty_iff.1 h]⟩
    (fun s t h ⟨S, h1, h2⟩ ↦ ⟨S, h.trans h1, h2⟩) (fun s t ⟨S, h1, h2, h3⟩ ⟨S', h4, h5, h6⟩ ↦
      ⟨S ∪ S', union_subset_union h1 h4, h2.union h5, fun T h hT ↦ by
        rw [← inter_union_sdiff T S, image_union]
        exact hu _ _ (hc _ (hT.inter h2)) (hc _ (hT.diff h2))
          ((disjoint_image_iff Subtype.val_injective).2 disjoint_inf_sdiff)
          (h3 _ inter_subset_right (hT.inter h2)) (h6 _ (sdiff_subset_iff.2 h) (hT.diff h2))⟩)
    fun x _ ↦ by
      obtain ⟨V, h1, h2, h3⟩ := hl x x.2
      obtain ⟨S, h4, h5, h6⟩ :=
        exists_isClopen_mem_of_isOpen (h1.preimage continuous_subtype_val) h2
      exact ⟨S, mem_nhdsWithin_of_mem_nhds (h4.2.mem_nhds h5), S, subset_rfl, h4,
        fun T h hT ↦ h3 _ (image_subset_iff.2 (h.trans h6)) (hc T hT)⟩
  simpa using hP _ hS isClopen_univ

private theorem one_lt_rank : 1 < Module.rank ℝ E3 := by
  rw [← Module.finrank_eq_rank]; simp

/-- A compact totally disconnected set does not separate an open ball of `ℝ³`. -/
private theorem ball_diff_isPathConnected (K : Set E3) (hK : IsCompact K)
    (hd : IsTotallyDisconnected K)
    (c : E3) (r : ℝ) (hr : 0 < r) : IsPathConnected (ball c r \ K) := by
  have hc := mem_ball_self (x := c) hr
  have hW := isPathConnected_ball (x := c) hr
  refine isPathConnected_iff.2 ⟨?_, fun p hp q hq ↦ ?_⟩
  · by_contra hne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
    exact not_isOpen_singleton c
      ((hd _ hne isPreconnected_ball).eq_singleton_of_mem hc ▸ isOpen_ball (ε := r))
  have hs := hW.joinedIn p hp.1 q hq.1
  refine (clopen_induction hK hd (P := fun C ↦ p ∉ C → q ∉ C → JoinedIn (ball c r \ C) p q)
    (fun _ _ ↦ by simpa) (fun C D hC hD hCD h1 h2 h3 h4 ↦ ?_)
    fun x hx ↦ ?_) hp.2 hq.2
  · obtain ⟨u, hu, hu', -⟩ := exists_continuous_zero_one_of_isClosed hC.isClosed hD.isClosed hCD
    have := contractibleSpace_ball (x := c) hr
    exact joinedIn_sdiff_union isOpen_ball hC.isClosed hD.isClosed u.continuous.continuousOn
      (fun x _ h ↦ hu h) (fun x _ h ↦ hu' h) (fun f hf K hK _ ↦ (exists_lift isOpen_ball
        (inferInstanceAs (SimplyConnectedSpace (ball c r))) hf).imp fun θ h ↦
          ⟨h.1.mono hK, fun x hx ↦ h.2 x (hK hx)⟩) (h1 (by grind) (by grind))
      (h2 (by grind) (by grind))
  · obtain ⟨γ, hγ⟩ : JoinedIn (ball c r \ {x}) p q := by
      by_cases hxW : x ∈ ball c r
      · let e := OpenPartialHomeomorph.univBall c r
        have ht : e.target = ball c r := OpenPartialHomeomorph.univBall_target c hr
        rw [← ht] at hp hq hxW ⊢
        have h := ((isPathConnected_compl_singleton_of_one_lt_rank one_lt_rank (e.symm x)).joinedIn
          (e.symm p) (fun h ↦ hp.2 (e.symm.injOn hp.1 hxW h ▸ hx)) (e.symm q)
          fun h ↦ hq.2 (e.symm.injOn hq.1 hxW h ▸ hx)).map
            (OpenPartialHomeomorph.continuous_univBall c r).continuousOn
        rw [e.right_inv hp.1, e.right_inv hq.1] at h
        refine h.mono (image_subset_iff.2 fun z hz ↦ ?_)
        have hz' : z ∈ e.source := by simp [e]
        exact ⟨e.map_source hz', fun h ↦ hz ((e.left_inv hz').symm.trans (congrArg e.symm h))⟩
      · rwa [sdiff_singleton_eq_self hxW]
    exact ⟨(range γ)ᶜ, (isCompact_range γ.continuous).isClosed.isOpen_compl,
      fun ⟨t, h⟩ ↦ (hγ t).2 h, fun C hC _ _ _ ↦ ⟨γ, fun t ↦ ⟨(hγ t).1, fun h ↦ hC h ⟨t, rfl⟩⟩⟩⟩

end

section

/-- Lattice points. -/
private abbrev Pt := Fin 3 → ℤ

/-- The unit vector. -/
private def ev (i : Fin 3) : Pt := Pi.single i 1

private theorem exists_sum {A : Type} [AddCommGroup A] (g : ℤ → A) :
    ∃ G : ℤ → A, ∀ n, g n = G (n + 1) - G n :=
  ⟨fun | .ofNat n => ∑ i ∈ Finset.range n, g i
       | .negSucc n => -∑ i ∈ Finset.range (n + 1), g (.negSucc i), fun
    | .ofNat n => eq_sub_of_add_eq' (Finset.sum_range_succ (fun i : ℕ => g i) n).symm
    | .negSucc 0 => by simp
    | .negSucc (n + 1) => by
      simp [show Int.negSucc (n + 1) + 1 = Int.negSucc n from rfl, Finset.sum_range_succ _ (n + 1)]⟩

private theorem exists_dir {A : Type} [AddCommGroup A] (i : Fin 3) (D : Pt → A) :
    ∃ M : Pt → A, (∀ v, D v = M (v + ev i) - M v) ∧
      ∀ j, j ≠ i → (∀ v, D (v + ev j) = D v) → ∀ v, M (v + ev j) = M v := by
  choose G hG using exists_sum (A := A)
  have e1 v n : Function.update (v + ev i) i n = Function.update v i n := by
    ext l; obtain rfl | h := eq_or_ne l i <;> simp [*, ev]
  refine ⟨fun v => G (fun n => D (Function.update v i n)) (v i), fun v => ?_, fun j hj hD v => ?_⟩
  · simp only [e1]
    simpa [ev] using hG (fun n => D (Function.update v i n)) (v i)
  · have e2 n : Function.update (v + ev j) i n = Function.update v i n + ev j := by
      ext l; obtain rfl | h := eq_or_ne l i <;> simp [*, ev, hj.symm]
    simp only [e2, hD]
    simp [ev, hj.symm]

/-- Closed edge cochains on the lattice `ℤ³` are exact. -/
private theorem lat_H1 {A : Type} [AddCommGroup A] (d : Fin 3 → Pt → A)
    (hd : ∀ i j v, d i v + d j (v + ev i) = d j v + d i (v + ev j)) :
    ∃ M : Pt → A, ∀ i v, d i v = M (v + ev i) - M v := by
  obtain ⟨M0, h0, -⟩ := exists_dir 0 (d 0)
  obtain ⟨M1, h1, h1'⟩ := exists_dir 1 (fun v => d 1 v - (M0 (v + ev 1) - M0 v))
  have i1 := h1' 0 (by decide) (fun v => by
    have h := hd 0 1 v
    rw [h0, h0, add_right_comm v (ev 1)] at h
    linear_combination (norm := module) h)
  obtain ⟨M2, h2, h2'⟩ := exists_dir 2
    (fun v => d 2 v - (M0 (v + ev 2) - M0 v) - (M1 (v + ev 2) - M1 v))
  have j0 := h2' 0 (by decide) (fun v => by
    have h := hd 0 2 v
    have q := i1 (v + ev 2)
    rw [h0, h0, add_right_comm v (ev 2)] at h
    rw [add_right_comm v (ev 2)] at q
    linear_combination (norm := module) h - q + i1 v)
  have j1 := h2' 1 (by decide) (fun v => by
    have a := h1 v
    have b := h1 (v + ev 2)
    simp only [add_right_comm v (ev 2)] at a b
    linear_combination (norm := module) hd 1 2 v - a + b)
  refine ⟨fun v => M0 v + M1 v + M2 v, fun i v => ?_⟩
  fin_cases i <;> dsimp
  · linear_combination (norm := module) h0 v - i1 v - j0 v
  · linear_combination (norm := module) h1 v - j1 v
  · linear_combination (norm := module) h2 v

open Set Topology Metric

variable {C D S : Set E3} {g : E3 → UnitAddCircle}

private theorem glue_continuousOn {i : Fin 3} {t : ℝ} {a b : E3 → UnitAddCircle}
    (ha : ContinuousOn a (S ∩ {y | y i ≤ t})) (hb : ContinuousOn b (S ∩ {y | t ≤ y i}))
    (h : ∀ y ∈ S, y i = t → a y = b y) :
    ContinuousOn (fun y ↦ if y i ≤ t then a y else b y) S := by
  have hi : Continuous fun y : E3 ↦ y i := by fun_prop
  refine ContinuousOn.if (fun y hy ↦ h y hy.1 (frontier_le_subset_eq hi continuous_const hy.2))
    (ha.mono ?_) (hb.mono (inter_subset_inter_right _ ?_))
  · rw [(isClosed_le hi continuous_const).closure_eq]
  · simpa only [not_le] using closure_lt_subset_le continuous_const hi

/-- On `S` the map `g` is a sum of a map off `C` and a map off `D`. -/
private def Splits (g : E3 → UnitAddCircle) (C D S : Set E3) : Prop :=
  ∃ a b : E3 → UnitAddCircle, ContinuousOn a (S \ C) ∧ ContinuousOn b (S \ D) ∧
    ∀ y ∈ S, y ∉ C → y ∉ D → g y = a y + b y

private theorem Splits.mono {S' : Set E3} (h : Splits g C D S) (hS : S' ⊆ S) : Splits g C D S' := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  exact ⟨a, b, ha.mono (by grind), hb.mono (by grind), fun y hy ↦ h y (hS hy)⟩

/-- Splittings on both sides of a wall `y i = t` glue. -/
private theorem Splits.glue (hC : IsClosed C) (hD : IsClosed D) (hCD : Disjoint C D) (i : Fin 3)
    (t : ℝ)
    (hS : ∀ y ∈ S, WithLp.toLp 2 (Function.update y.ofLp i t) ∈ S)
    (h : Splits g C D (S ∩ {y | y i ≤ t})) (h' : Splits g C D (S ∩ {y | t ≤ y i})) :
    Splits g C D S := by
  classical
  obtain ⟨a, b, ha, hb, h⟩ := h
  obtain ⟨a', b', ha', hb', h'⟩ := h'
  let φ : E3 → UnitAddCircle := fun y ↦ if y ∈ C then b' y - b y else a y - a' y
  have hφD : ∀ y ∈ S, y i = t → y ∉ D → φ y = b' y - b y := fun y hy hi hyD ↦ by
    by_cases hyC : y ∈ C
    · simp [φ, hyC]
    · have := (h y ⟨hy, hi.le⟩ hyC hyD).symm.trans (h' y ⟨hy, hi.ge⟩ hyC hyD)
      simp only [φ, hyC, ite_false]
      rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
  have hφ : ContinuousOn φ (S ∩ {y | y i = t}) := by
    refine continuousOn_of_locally_continuousOn fun y hy ↦ ?_
    by_cases hy' : y ∈ C
    · exact ⟨Dᶜ, hD.isOpen_compl, disjoint_left.1 hCD hy',
        ((hb'.mono (by grind)).sub (hb.mono (by grind))).congr fun z hz ↦ hφD z hz.1.1 hz.1.2 hz.2⟩
    · exact ⟨Cᶜ, hC.isOpen_compl, hy', ((ha.mono (by grind)).sub (ha'.mono (by grind))).congr
        fun z hz ↦ ite_eq_right hz.2⟩
  let π : E3 → E3 := fun y ↦ WithLp.toLp 2 (Function.update y.ofLp i t)
  have hψ : ContinuousOn (fun y ↦ φ (π y)) S := hφ.comp (Continuous.continuousOn (by fun_prop))
    fun y hy ↦ ⟨hS y hy, by simp [π]⟩
  have hπ : ∀ y : E3, y i = t → π y = y := fun y hy ↦ by
    simp only [π, ← hy, Function.update_eq_self]
  refine ⟨fun y ↦ if y i ≤ t then a y else a' y + φ (π y),
    fun y ↦ if y i ≤ t then b y else b' y - φ (π y),
    glue_continuousOn (ha.mono (by grind)) ((ha'.mono (by grind)).add (hψ.mono (by grind)))
      fun y hy hi ↦ by simp only [hπ y hi, φ, ite_eq_right hy.2, add_sub_cancel],
    glue_continuousOn (hb.mono (by grind)) ((hb'.mono (by grind)).sub (hψ.mono (by grind)))
      fun y hy hi ↦ by simp [hπ y hi, hφD y hy.1 hi hy.2], fun y hy hyC hyD ↦ ?_⟩
  dsimp only
  split_ifs with hi
  · exact h y ⟨hy, hi⟩ hyC hyD
  · rw [h' y ⟨hy, (not_le.1 hi).le⟩ hyC hyD]; abel

private theorem splits_box (hC : IsCompact C) (hD : IsClosed D) (hCD : Disjoint C D)
    (hg : ContinuousOn g (C ∪ D)ᶜ) {u v : Fin 3 → ℝ} (huv : ∀ i, u i ≤ v i) :
    Splits g C D {y | ∀ i, u i ≤ y i ∧ y i ≤ v i} := by
  obtain ⟨r, hr, hrCD⟩ := exists_pos_forall_lt_edist hC hD hCD
  have hr : (0 : ℝ) < r := hr
  have hsm : ∀ u v : Fin 3 → ℝ, (∀ i, v i - u i ≤ r / 2) →
      Splits g C D {y | ∀ i, u i ≤ y i ∧ y i ≤ v i} := by
    intro u v huv
    by_cases h : ∃ x ∈ C, ∀ i, u i ≤ x i ∧ x i ≤ v i
    · obtain ⟨x, hx, hx'⟩ := h
      have hyD : ∀ y : E3, (∀ i, u i ≤ y i ∧ y i ≤ v i) → y ∉ D := fun y hy hyD ↦ by
        have h1 := hrCD x hx y hyD
        rw [edist_nndist, ENNReal.coe_lt_coe] at h1
        have h1 : (r : ℝ) < dist x y := h1
        have h2 : ∀ i, dist (x i) (y i) ^ 2 ≤ (r / 2) ^ 2 := fun i ↦ by
          have := huv i; have := hx' i; have := hy i
          rw [Real.dist_eq, sq_abs]
          exact sq_le_sq' (by linarith) (by linarith)
        rw [EuclideanSpace.dist_eq, Real.lt_sqrt hr.le, Fin.sum_univ_three] at h1
        nlinarith [h2 0, h2 1, h2 2]
      exact ⟨g, 0, hg.mono (by grind), continuousOn_const, by simp⟩
    · exact ⟨0, g, continuousOn_const, hg.mono (by grind), by simp⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((∑ i, (v i - u i)) / (r / 4))
  rw [div_lt_iff₀ (by positivity)] at hm
  induction m generalizing u v with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hm
    exact absurd hm (not_lt.2 (Finset.sum_nonneg fun i _ ↦ sub_nonneg.2 (huv i)))
  | succ m ih =>
    by_cases h : ∀ i, v i - u i ≤ r / 2
    · exact hsm u v h
    push Not at h
    obtain ⟨i, hi⟩ := h
    refine Splits.glue hC.isClosed hD hCD i ((u i + v i) / 2) (fun y hy j ↦ ?_)
      ((ih (u := u) (v := Function.update v i ((u i + v i) / 2)) (fun j ↦ ?_) ?_).mono
        fun y hy j ↦ ?_)
      ((ih (u := Function.update u i ((u i + v i) / 2)) (v := v) (fun j ↦ ?_) ?_).mono
        fun y hy j ↦ ?_)
    all_goals first
      | simp only [mem_inter_iff, mem_ofPred_eq] at *; grind [Function.update_apply]
      | simp only [Fin.sum_univ_three] at hm ⊢; fin_cases i <;> simp at hi hm ⊢ <;> linarith

/-- The complement of a closed ball of `ℝ³` is simply connected. -/
private theorem isSimplyConnected_compl_closedBall (x : E3) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (closedBall x r)ᶜ := by
  have := simplyConnectedSpace_sphere_of_three_le_finrank (E := E3) (by simp)
  have := (convex_Ioi r).contractibleSpace nonempty_Ioi
  have h0 : ∀ y : ((closedBall x r)ᶜ : Set E3), r < ‖y - x‖ := fun y ↦ by
    have := y.2; simpa [-Subtype.coe_prop, dist_eq_norm] using this
  have h1 : ∀ y : ((closedBall x r)ᶜ : Set E3), ‖(y : E3) - x‖ ≠ 0 := fun y ↦ (hr.trans (h0 y)).ne'
  let e : ((closedBall x r)ᶜ : Set E3) ≃ₜ sphere (0 : E3) 1 × Ioi r :=
    { toFun y := (⟨‖(y : E3) - x‖⁻¹ • (y - x), by simp [norm_smul, h1 y]⟩, ⟨_, h0 y⟩)
      invFun q := ⟨x + (q.2 : ℝ) • q.1, by
        have h : r < q.2 := q.2.2
        simp [norm_smul, abs_of_pos (hr.trans h), h, -Subtype.coe_prop]⟩
      left_inv y := Subtype.ext (by simp [smul_smul, h1 y])
      right_inv q := by
        have := hr.trans q.2.2
        ext1 <;> ext1 <;> simp [norm_smul, abs_of_pos this, smul_smul, this.ne']
      continuous_toFun := by fun_prop (disch := assumption)
      continuous_invFun := by fun_prop }
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- Circle-valued maps off a compact totally disconnected set lift on compact sets. -/
private theorem lift_off_totDisc {E K : Set E3} (hE : IsCompact E) (hd : IsTotallyDisconnected E)
    (hK : IsCompact K) (hKE : Disjoint K E) (hg : ContinuousOn g Eᶜ) :
    ∃ θ : E3 → ℝ, ContinuousOn θ K ∧ ∀ y ∈ K, (θ y : UnitAddCircle) = g y := by
  refine clopen_induction hE hd (P := fun C ↦ Disjoint K C → ∀ g : E3 → UnitAddCircle,
    ContinuousOn g Cᶜ → ∃ θ : E3 → ℝ, ContinuousOn θ K ∧ ∀ y ∈ K, (θ y : UnitAddCircle) = g y)
    (fun _ g hg ↦ ?_) (fun C D hC hD hCD h1 h2 hK' g hg ↦ ?_) (fun x hx ↦ ?_) hKE g hg
  · obtain ⟨θ, h, h'⟩ := exists_lift isOpen_univ
      (Homeomorph.Set.univ E3).toHomotopyEquiv.simplyConnectedSpace (by simpa using hg)
    exact ⟨θ, h.mono (subset_univ _), fun y _ ↦ h' y trivial⟩
  · rw [disjoint_union_right] at hK'
    obtain ⟨R, h0, hR⟩ := (hC.union (hD.union hK)).isBounded.subset_ball_lt 0 0
    obtain ⟨a, b, ha, hb, hab⟩ := splits_box hC hD.isClosed hCD hg (u := fun _ ↦ -R)
      (v := fun _ ↦ R) fun _ ↦ by linarith
    -- the retraction to the box
    let κ : E3 → E3 := fun y ↦ WithLp.toLp 2 fun i ↦ max (-R) (min R (y i))
    have hκ : ∀ y, y ∈ ball 0 R ∨ κ y ∈ ball 0 R → κ y = y := fun y hy ↦ by
      ext i
      have h1 := PiLp.norm_apply_le y i
      have h2 := PiLp.norm_apply_le (κ y) i
      simp only [mem_ball_zero_iff, Real.norm_eq_abs, κ] at *
      grind
    have hκB : ∀ y i, -R ≤ κ y i ∧ κ y i ≤ R := fun y i ↦ by simp only [κ]; grind
    have hκc : Continuous κ := by fun_prop
    obtain ⟨θ, h3, h4⟩ := h1 hK'.1 (a ∘ κ) (ha.comp hκc.continuousOn fun y hy ↦
      ⟨hκB y, fun h ↦ hy (by rwa [hκ y (.inr (hR (.inl h)))] at h)⟩)
    obtain ⟨θ', h5, h6⟩ := h2 hK'.2 (b ∘ κ) (hb.comp hκc.continuousOn fun y hy ↦
      ⟨hκB y, fun h ↦ hy (by rwa [hκ y (.inr (hR (.inr (.inl h))))] at h)⟩)
    refine ⟨θ + θ', h3.add h5, fun y hy ↦ ?_⟩
    have := hκ y (.inl (hR (.inr (.inr hy))))
    rw [Pi.add_apply, AddCircle.coe_add, h4 y hy, h6 y hy, hab y (this ▸ hκB y)
      (disjoint_left.1 hK'.1 hy) (disjoint_left.1 hK'.2 hy), a.comp_apply, b.comp_apply, this]
  · obtain ⟨r, hr, hr'⟩ := isOpen_iff.1 hK.isClosed.isOpen_compl x (disjoint_right.1 hKE hx)
    refine ⟨ball x (r / 2), isOpen_ball, mem_ball_self (half_pos hr), fun C hC _ _ g hg ↦ ?_⟩
    obtain ⟨θ, h, h'⟩ := exists_lift isClosed_closedBall.isOpen_compl
      (isSimplyConnected_compl_closedBall x (half_pos hr))
      (hg.mono (compl_subset_compl.2 (hC.trans ball_subset_closedBall)))
    have hK' : K ⊆ (closedBall x (r / 2))ᶜ := fun y hy h ↦
      hr' (closedBall_subset_ball (half_lt_self hr) h) hy
    exact ⟨θ, h.mono hK', fun y hy ↦ h' y (hK' hy)⟩

/-- Two compact sets that do not separate `ℝ³` and meet in a totally disconnected set have a union
that does not separate. -/
private theorem compl_union_isConnected (A B : Set E3) (hA : IsCompact A) (hB : IsCompact B)
    (hA' : IsConnected Aᶜ) (hB' : IsConnected Bᶜ) (hAB : IsTotallyDisconnected (A ∩ B)) :
    IsConnected (A ∪ B)ᶜ := by
  rcases A.eq_empty_or_nonempty with rfl | hA0
  · simpa using hB'
  rcases B.eq_empty_or_nonempty with rfl | hB0
  · simpa using hA'
  have hE := (hA.inter hB).isClosed.isOpen_compl
  refine (isPathConnected_iff.2
    ⟨nonempty_compl.2 (hA.union hB).ne_univ, fun p hp q hq ↦ ?_⟩).isConnected
  have key : ∀ C, A ∩ B ⊆ C → IsClosed C → IsConnected Cᶜ → p ∉ C → q ∉ C →
      JoinedIn ((A ∩ B)ᶜ \ C) p q := fun C h hC h' hp hq ↦
    ((hC.isOpen_compl.isConnected_iff_isPathConnected.1 h').joinedIn p hp q hq).mono (by grind)
  have hd : ∀ x ∈ (A ∩ B)ᶜ, infDist x A + infDist x B ≠ 0 := fun x hx h ↦ by
    have := infDist_nonneg (x := x) (s := A)
    have := infDist_nonneg (x := x) (s := B)
    exact hx ⟨(hA.isClosed.mem_iff_infDist_zero hA0).2 (by linarith),
      (hB.isClosed.mem_iff_infDist_zero hB0).2 (by linarith)⟩
  refine (joinedIn_sdiff_union hE hA.isClosed hB.isClosed
    (u := fun x ↦ infDist x A / (infDist x A + infDist x B))
    (ContinuousOn.div (by fun_prop) (by fun_prop) hd) (fun x _ h ↦ by simp [infDist_zero_of_mem h])
    (fun x hx h ↦ ?_)
    (fun f hf K hK hKc ↦ lift_off_totDisc (hA.inter hB) hAB hKc (disjoint_left.2 hK) hf)
    (key A inter_subset_left hA.isClosed hA' (by grind) (by grind))
    (key B inter_subset_right hB.isClosed hB' (by grind) (by grind))).mono (by grind)
  have := hd x hx
  simp_all [infDist_zero_of_mem h]

end

section

open Set Metric Topology

/-- Distance of `v` from the vertical axis through `o`, in the maximum norm. -/
private noncomputable def hdist (o v : E3) : ℝ := max |v 0 - o 0| |v 1 - o 1|

/-- Invariant compact sets `K ⊆ K'` and `L` contained in `closedBall 0 (89 / 100)` satisfying
the connectedness, separation, annular-core, hole, and base-ball conditions, with `K' ∩ L = R ∪ Q`
disjoint and linked in `K` and in `L`. -/
private structure Skeleton (p : ℕ) [Fact p.Prime] (A : SmallAction p (1 / 1024)) where
  K : Set E3
  K' : Set E3
  L : Set E3
  R : Set E3
  Q : Set E3
  o : E3
  u₀ : E3
  compact : IsCompact K ∧ IsCompact K' ∧ IsCompact L ∧ IsCompact R ∧ IsCompact Q
  sub : K ⊆ K' ∧ K' ∪ L ⊆ closedBall 0 (89 / 100)
  inv : ∀ α, MapsTo (A.act α) K K ∧ MapsTo (A.act α) K' K' ∧ MapsTo (A.act α) L L
  compl : IsConnected (K ∪ L)ᶜ ∧ IsConnected (K' ∪ L)ᶜ
  conn : IsConnected K ∧ IsConnected (K ∪ L) ∧ IsConnected (K' ∪ L)
  inter : K' ∩ L = R ∪ Q
  disj : Disjoint R Q
  link : ∃ x₁ ∈ K ∩ R, ∃ x₂ ∈ K ∩ Q, A.act 1 x₁ ∈ Q ∧ A.act 1 x₂ ∈ Q ∧
    ∃ D ⊆ L, IsPreconnected D ∧ x₁ ∈ D ∧ x₂ ∈ D
  core : ∀ v : E3, |hdist o v - 1 / 4| < 1 / 16 → |v 2 - o 2| < 1 / 32 → v ∈ K
  hole : ∀ v ∈ K' ∪ L, 1 / 8 < hdist o v
  base : closedBall u₀ (1 / 128) ⊆ K' \ (K ∪ L)

/-- `c` is an Alexander-Spanier one-cocycle on `U`: additive on triples of nearby points. -/
private def IsAS {A : Type} [AddCommGroup A] (U : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → A) : Prop :=
  ∀ u ∈ U, ∃ r > 0, ∀ v₁ ∈ ball u r ∩ U, ∀ v₂ ∈ ball u r ∩ U, ∀ v₃ ∈ ball u r ∩ U,
    c v₁ v₂ + c v₂ v₃ = c v₁ v₃

/-- An invariant region `N \ I` in `ℝ³` with connected complementary pieces `I` and `Nᶜ`, thick
round a square torus, and a cocycle `x` on `N` whose class is moved by the action already on `I`. -/
private structure Region (p : ℕ) [Fact p.Prime] where
  N : Set E3
  I : Set E3
  N_open : IsOpen N
  N_sub : N ⊆ ball 0 2
  I_compact : IsCompact I
  I_sub : I ⊆ N
  I_connected : IsConnected I
  N_compl : IsConnected Nᶜ
  U_connected : IsConnected (N \ I)
  act : ℤ_[p] → E3 → E3
  maps : ∀ α, MapsTo (act α) N N
  maps_I : ∀ α, MapsTo (act α) I I
  act_zero : ∀ x ∈ N, act 0 x = x
  act_add : ∀ α β, ∀ x ∈ N, act (α + β) x = act α (act β x)
  cont : ContinuousOn (fun q : ℤ_[p] × E3 => act q.1 q.2) (univ ×ˢ N)
  o : E3
  δ : ℝ
  δ_pos : 0 < δ
  core_sub : ∀ v : E3, hdist o v = 1 / 4 → v 2 = o 2 → ball v δ ⊆ I
  axis_sub : ∀ v : E3, hdist o v = 0 → ball v δ ⊆ Nᶜ
  seg : ∀ α, ∀ u ∈ N \ I, ∀ s ∈ segment ℝ u (act α u),
    hdist o s ≠ 0 ∧ ¬ (hdist o s = 1 / 4 ∧ s 2 = o 2)
  u₀ : E3
  r : ℝ
  r_pos : 0 < r
  base_sub : ball u₀ r ⊆ N \ I
  base_act : ∀ α, ∀ v ∈ ball u₀ (r / 2), act α v ∈ ball u₀ r
  base_pt : ∀ α, act α u₀ ∈ ball u₀ (r / 2)
  x : E3 → E3 → ZMod p
  x_as : IsAS N x
  x_moved : ¬ ∃ h : E3 → ZMod p, ∀ u ∈ I, ∃ ε > 0, ∀ v ∈ ball u ε ∩ I, ∀ w ∈ ball u ε ∩ I,
    x (act 1 v) (act 1 w) - x v w = h w - h v

/-! ### Coordinates and connected sets -/

private theorem coord (v w : E3) (i : Fin 3) : |v i - w i| ≤ dist v w := by
  simpa [dist_eq_norm] using PiLp.norm_apply_le (v - w) i

private theorem hdist_sub (o v w : E3) : |hdist o v - hdist o w| ≤ hdist w v := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max ?_ ?_) <;>
  exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_sub_cancel_right])

private theorem hdist_le (o v w : E3) : |hdist o v - hdist o w| ≤ dist v w :=
  (hdist_sub o v w).trans (max_le (coord v w 0) (coord v w 1))

@[fun_prop]
private theorem hdist_cont (o : E3) : Continuous (hdist o) := by unfold hdist; fun_prop

/-- Straight up from `x`. -/
private noncomputable def upw (x : E3) (s : ℝ) : E3 := x + s • EuclideanSpace.single 2 1

@[simp] private theorem upw_0 (x : E3) (s : ℝ) : upw x s 0 = x 0 := by simp [upw]
@[simp] private theorem upw_1 (x : E3) (s : ℝ) : upw x s 1 = x 1 := by simp [upw]
@[simp] private theorem upw_2 (x : E3) (s : ℝ) : upw x s 2 = x 2 + s := by simp [upw]
@[simp] private theorem upw_zero (x : E3) : upw x 0 = x := by simp [upw]
private theorem upw_dist (x : E3) (s : ℝ) : dist (upw x s) x = |s| := by simp [upw, norm_smul]
@[fun_prop]
private theorem upw_cont (x : E3) : Continuous (upw x) := by unfold upw; fun_prop

private theorem cvx (o : E3) (a b : ℝ) : Convex ℝ {v : E3 | hdist o v < a * v 2 + b} := by
  refine convex_iff_forall_pos.2 fun v hv w hw s t hs ht hst => ?_
  obtain rfl : t = 1 - s := by linarith
  simp only [mem_ofPred_eq, hdist, max_lt_iff, abs_lt, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

private theorem norm_conn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 1 < Module.rank ℝ E)
    {T : Set ℝ} (hT : IsConnected T) (h0 : ∀ t ∈ T, 0 < t) : IsConnected {v : E | ‖v‖ ∈ T} := by
  convert (hT.prod (isConnected_sphere hE 0 zero_le_one)).image (fun q : ℝ × E => q.1 • q.2)
    (by fun_prop) using 1
  refine Subset.antisymm (fun v hv => ?_) ?_
  · have := (h0 _ hv).ne'
    exact ⟨(‖v‖, ‖v‖⁻¹ • v), ⟨hv, by simp [norm_smul, this]⟩, by simp [smul_smul, this]⟩
  · rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    simp only [mem_sphere_iff_norm, sub_zero] at hx
    simpa [norm_smul, hx, abs_of_pos (h0 t ht)] using ht

private theorem compl_ball_conn (c : E3) {r : ℝ} (hr : 0 ≤ r) : IsConnected (closedBall c r)ᶜ := by
  convert (norm_conn (E := E3) (by simp [← Module.finrank_eq_rank]) (T := Ioi r) isConnected_Ioi
    fun t ht => hr.trans_lt ht).image (· + c) (by fun_prop)
  ext v
  simp [dist_eq_norm, sub_eq_add_neg]

/-- Connected sets meeting a connected set `Y`. -/
private theorem star_conn {X : Type*} [TopologicalSpace X] {S Y : Set X} (hY : IsConnected Y)
    (hYS : Y ⊆ S)
    (h : ∀ v ∈ S, v ∉ Y → ∃ T ⊆ S, IsPreconnected T ∧ v ∈ T ∧ (T ∩ Y).Nonempty) :
    IsConnected S := by
  obtain ⟨y, hy⟩ := hY.1
  refine ⟨⟨y, hYS hy⟩, isPreconnected_of_forall y fun v hv => ?_⟩
  by_cases hvY : v ∈ Y
  · exact ⟨Y, hYS, hy, hvY, hY.2⟩
  obtain ⟨T, h1, h2, h3, h4⟩ := h v hv hvY
  exact ⟨T ∪ Y, union_subset h1 hYS, .inr hy, .inl h3, h2.union' h4 hY.2⟩

/-! ### The action -/

section Action

variable {p : ℕ} [Fact p.Prime] (A : SmallAction p (1 / 1024))

private theorem sa_V {r : ℝ} (hr : r < 1) : closedBall 0 r ⊆ A.V :=
  (closedBall_subset_ball hr).trans A.ball_sub

private theorem sa_cont (α : ℤ_[p]) : ContinuousOn (A.act α) A.V :=
  A.cont.comp (f := fun v => (α, v)) (by fun_prop) fun _ hv => ⟨mem_univ _, hv⟩

private theorem sa_cont' {x : E3} (hx : x ∈ A.V) : Continuous fun α => A.act α x :=
  A.cont.comp_continuous (f := fun α => (α, x)) (by fun_prop) fun _ => ⟨mem_univ _, hx⟩

private theorem sa_neg (α : ℤ_[p]) {x : E3} (hx : x ∈ A.V) : A.act (-α) (A.act α x) = x := by
  rw [← A.act_add _ _ _ hx, neg_add_cancel, A.act_zero _ hx]

private theorem sa_open (α : ℤ_[p]) {U : Set E3} (hU : IsOpen U) (hUV : U ⊆ A.V) :
    IsOpen (A.act α '' U) := by
  convert (sa_cont A (-α)).isOpen_inter_preimage A.isOpen hU
  refine Subset.antisymm ?_ fun v h => ⟨_, h.2, by simpa using sa_neg A (-α) h.1⟩
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨A.maps α (hUV hu), by rwa [mem_preimage, sa_neg A α (hUV hu)]⟩

private theorem sa_stab {x : E3} (hx : x ∈ A.V) {β : ℤ_[p]} (h : A.act β x = x) (γ : ℤ_[p]) :
    A.act (γ * β) x = x := by
  refine PadicInt.denseRange_natCast.induction_on (p := fun γ => A.act (γ * β) x = x) γ
    (isClosed_eq ((sa_cont' A hx).comp (by fun_prop)) continuous_const) fun n => ?_
  induction n with
  | zero => simpa using A.act_zero x hx
  | succ n ih => rw [Nat.cast_succ, add_one_mul, A.act_add _ _ _ hx, h, ih]

private theorem sa_norm {x : E3} (hx : x ∈ A.V) (h1 : A.act 1 x ≠ x) {β : ℤ_[p]}
    (h : A.act β x = x) :
    ‖β‖ < 1 := by
  by_contra hb
  obtain ⟨u, rfl⟩ := PadicInt.isUnit_iff.2 (β.norm_le_one.antisymm (not_lt.1 hb))
  exact h1 (by simpa using sa_stab A hx h (↑u⁻¹ : ℤ_[p]))

/-- The orbit of a set. -/
private def orb (M : Set E3) : Set E3 := image2 A.act univ M

variable {M : Set E3} (hM : M ⊆ A.V)

include hM

private theorem orb_sub : M ⊆ orb A M := fun m hm => ⟨0, trivial, m, hm, A.act_zero _ (hM hm)⟩

private theorem orb_compact (hc : IsCompact M) : IsCompact (orb A M) := by
  rw [orb, ← image_prod]
  exact (isCompact_univ.prod hc).image_of_continuousOn (A.cont.mono (prod_mono_right hM))

private theorem orb_inv (α : ℤ_[p]) : MapsTo (A.act α) (orb A M) (orb A M) := by
  rintro _ ⟨β, -, m, hm, rfl⟩
  exact ⟨α + β, trivial, m, hm, A.act_add _ _ _ (hM hm)⟩

private theorem orb_ball {c : E3} {r : ℝ} (h : M ⊆ closedBall c r) :
    orb A M ⊆ closedBall c (r + 1 / 1024) := by
  rintro _ ⟨β, -, m, hm, rfl⟩
  have := (dist_triangle (A.act β m) m c).trans (add_le_add (A.small β m (hM hm)) (h hm))
  rwa [mem_closedBall, add_comm]

private theorem int_inv (hi : ∀ α, MapsTo (A.act α) M M) (α : ℤ_[p]) :
    MapsTo (A.act α) (interior M) (interior M) := fun v hv =>
  interior_maximal (((hi α).mono_left interior_subset).image_subset)
    (sa_open A α isOpen_interior (interior_subset.trans hM)) ⟨v, hv, rfl⟩

omit hM

omit A in
private theorem padic_dvd {β δ : ℤ_[p]} (h0 : β ≠ 0) (h : ‖δ‖ ≤ ‖β‖) : β ∣ δ :=
  ⟨⟨(δ : ℚ_[p]) / β, by change ‖_‖ ≤ 1; rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)⟩,
    Subtype.ext (mul_div_cancel₀ _ (by simpa using h0)).symm⟩

/-- One orbit is totally disconnected. -/
private theorem orb_disc {x : E3} (hx : x ∈ A.V) : IsTotallyDisconnected (orb A {x}) := by
  have hr : orb A {x} = range fun α => A.act α x := by simp [orb]
  rw [hr]
  by_cases hi : Function.Injective fun α => A.act α x
  · exact ((sa_cont' A hx).isClosedEmbedding hi).isEmbedding.isTotallyDisconnected_range.2
      inferInstance
  simp only [Function.Injective, not_forall] at hi
  obtain ⟨a, b, hab, hne⟩ := hi
  have h0 : -b + a ≠ 0 := fun h => hne (by linear_combination h)
  have hb : A.act (-b + a) x = x := by rw [A.act_add _ _ _ hx, hab, sa_neg A b hx]
  refine (IsLocallyConstant.range_finite ((IsLocallyConstant.iff_eventually_eq _).2 fun α => ?_)
    ).countable.isTotallyDisconnected
  filter_upwards [closedBall_mem_nhds α (norm_pos_iff.2 h0)] with y hy
  obtain ⟨γ, hγ⟩ := padic_dvd h0 (mem_closedBall_iff_norm.1 hy)
  rw [show y = α + γ * (-b + a) by linear_combination hγ, A.act_add _ _ _ hx, sa_stab A hx hb]

end Action

/-! ### Hulls -/

section Hull

private noncomputable def w0 : E3 := EuclideanSpace.single 0 (19 / 20)

private theorem w0_norm : ‖w0‖ = 19 / 20 := by simp [w0]

/-- Complement of the connected component of `Mᶜ` containing `w0` (adds the components of `Mᶜ`
not containing `w0`, or equals `Set.univ` when `w0 ∈ M`). -/
private noncomputable def hull (M : Set E3) : Set E3 := (connectedComponentIn Mᶜ w0)ᶜ

variable {M : Set E3}

private theorem sub_hull : M ⊆ hull M := subset_compl_comm.1 (connectedComponentIn_subset _ _)

private theorem hull_mono {N : Set E3} (h : M ⊆ N) : hull M ⊆ hull N :=
  compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 h))

private theorem hull_closed (hM : IsClosed M) : IsClosed (hull M) :=
  hM.isOpen_compl.connectedComponentIn.isClosed_compl

private theorem hull_ball {c : E3} {r : ℝ} (hr : 0 ≤ r) (hw : w0 ∉ closedBall c r)
    (h : M ⊆ closedBall c r) : hull M ⊆ closedBall c r :=
  compl_subset_comm.1 <| (compl_ball_conn c hr).2.subset_connectedComponentIn hw
    (compl_subset_compl.2 h)

/-- A connected set that misses `M` and meets the hull lies in the hull. -/
private theorem hull_pre {S : Set E3} (hS : IsPreconnected S) (hSM : S ⊆ Mᶜ) {v : E3} (hv : v ∈ S)
    (hvM : v ∈ hull M) : S ⊆ hull M := fun w hw h => hvM <| by
  rw [connectedComponentIn_eq h]
  exact hS.subset_connectedComponentIn hw hSM hv

private theorem hull_open (hM : IsClosed M) : IsOpen
    (hull M \ M) := isOpen_iff_mem_nhds.2 fun _ hv =>
  Filter.mem_of_superset (hM.isOpen_compl.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn hv.2)) (subset_sdiff.2 ⟨hull_pre isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn hv.2) hv.1,
    disjoint_left.2 fun _ h => connectedComponentIn_subset _ _ h⟩)

variable (hb : M ⊆ closedBall 0 (9 / 10))

include hb

private theorem hull_ball' : hull M ⊆ closedBall 0 (9 / 10) :=
  hull_ball (by norm_num) (by simp [w0_norm]; norm_num) hb

private theorem w0_hull : w0 ∉ hull M := fun h => by
  have := hull_ball' hb h
  rw [mem_closedBall_zero_iff, w0_norm] at this
  norm_num at this

private theorem hull_compl : IsConnected (hull M)ᶜ :=
  by
  rw [hull, compl_compl, isConnected_connectedComponentIn_iff]
  exact fun h => w0_hull hb (sub_hull h)

/-- An unbounded convex set that misses `M` misses the hull. -/
private theorem hull_far {S : Set E3} (hS : Convex ℝ S) {z : E3} (hz : z ∈ S) (hz' : 9 / 10 < ‖z‖)
    (hSM : M ⊆ Sᶜ) : hull M ⊆ Sᶜ := fun v hv h => by
  have hw : w0 ∈ (closedBall (0 : E3) (9 / 10))ᶜ := fun h => w0_hull subset_rfl (sub_hull h)
  exact hv ((hS.isPreconnected.union z hz (by simpa using hz')
    (compl_ball_conn 0 (by norm_num)).2).subset_connectedComponentIn (.inr hw)
    (union_subset (subset_compl_comm.1 hSM) (compl_subset_compl.2 hb)) (.inl h))

/-- Points of the hull are connected to the set, off a totally disconnected set `Z`. -/
private theorem hull_conn {Z P : Set E3} (hM : IsClosed M) (hZ : IsCompact Z)
    (hZd : IsTotallyDisconnected
    Z) (hZb : Z ⊆ closedBall 0 (9 / 10)) (hZM : Disjoint Z (hull M \ M))
    (hP : IsConnected P) (hMP : M \ Z ⊆ P) : IsConnected (P ∪ hull M \ M) := by
  have hU := hull_open hM
  refine star_conn hP subset_union_left fun v hv' hvP => ?_
  have hv := hv'.resolve_left hvP
  set C := connectedComponentIn (hull M \ M) v
  have hCU : C ⊆ hull M \ M := connectedComponentIn_subset _ _
  have hvC : v ∈ C := mem_connectedComponentIn hv
  obtain ⟨m, hm, hm'⟩ : (closure C ∩ (M \ Z)).Nonempty := by
    by_contra h
    have hB : ∀ z ∈ closedBall (0 : E3) (19 / 20), z ∈ ball (0 : E3) 1 := fun z hz =>
      closedBall_subset_ball (by norm_num) hz
    refine w0_hull hb (hCU ((ball_diff_isPathConnected Z hZ hZd 0 1 one_pos).isConnected.2
      |>.subset_of_closure_inter_subset hU.connectedComponentIn ⟨v, ⟨hB v ?_, fun h => ?_⟩, hvC⟩ ?_
      ⟨hB _ (by simp [w0_norm]), fun h => w0_hull subset_rfl (sub_hull (hZb h))⟩)).1
    · exact closedBall_subset_closedBall (by norm_num) (hull_ball' hb hv.1)
    · exact disjoint_left.1 hZM h hv
    · rintro z ⟨hz, -, hzZ⟩
      have hzU : z ∈ hull M \ M := ⟨closure_minimal (hCU.trans sdiff_subset) (hull_closed hM) hz,
        fun h' => h ⟨z, hz, h', hzZ⟩⟩
      obtain ⟨c, hc, hc'⟩ := mem_closure_iff.1 hz _ hU.connectedComponentIn
        (mem_connectedComponentIn hzU)
      change z ∈ connectedComponentIn _ v
      rw [connectedComponentIn_eq hc', ← connectedComponentIn_eq hc]
      exact mem_connectedComponentIn hzU
  exact ⟨insert m C, insert_subset (.inl (hMP hm')) (hCU.trans subset_union_right),
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hm subset_closure), .inr hvC, m, .inl rfl, hMP hm'⟩

private theorem hull_inv {p : ℕ} [Fact p.Prime] (A : SmallAction p (1 / 1024)) (hM : IsClosed M)
    (hi : ∀ α, MapsTo (A.act α) M M) (α : ℤ_[p]) : MapsTo (A.act α) (hull M) (hull M) := by
  intro v hv h
  have hB := hull_ball' hb
  have hV : hull M ⊆ A.V := hB.trans (sa_V A (by norm_num))
  have hc : IsCompact (hull M) := (isCompact_closedBall _ _).of_isClosed_subset (hull_closed hM) hB
  have key : ∀ u ∈ hull M, A.act α u ∈ connectedComponentIn Mᶜ w0 → u ∈ hull M \ M :=
    fun u hu h => ⟨hu, fun hm => connectedComponentIn_subset _ _ h (hi α hm)⟩
  obtain ⟨u, hu, hw⟩ := isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
    (sa_open A α (hull_open hM) (sdiff_subset.trans hV)) ⟨_, h, v, key v hv h, rfl⟩ (by
      rintro z ⟨hz, hzD⟩
      obtain ⟨u, hu, rfl⟩ := closure_minimal (image_mono sdiff_subset)
        (hc.image_of_continuousOn ((sa_cont A α).mono hV)).isClosed hz
      exact ⟨u, key u hu hzD, rfl⟩) (not_not.1 (w0_hull hb))
  have h1 := A.small α u (hV hu.1)
  have h2 := mem_closedBall_zero_iff.1 (hB hu.1)
  rw [hw, dist_eq_norm] at h1
  have h3 := norm_sub_norm_le w0 u
  rw [w0_norm] at h3
  linarith

end Hull

/-! ### The solid tori -/

section Body

/-- The centre of the torus with the tip of its spike at `x`. -/
private noncomputable def ctr (x : E3) : E3 := !₂[x 0 + 1 / 4, x 1, x 2 + 7 / 32]

/-- Open region below height `x 2 + t` combining a cone above `x` and a square-annulus layer
above `x 2 + 3 / 16` (empty when `t ≤ 0`). -/
private def bod (x : E3) (t : ℝ) : Set E3 := {v | v 2 < x 2 + t ∧
    (hdist x v < 1 / 8 * v 2 + -(x 2 / 8) ∨
  |hdist (ctr x) v - 1 / 4| < 1 / 16 ∧ x 2 + 3 / 16 < v 2)}

variable (x : E3) {t : ℝ}

private theorem bod_open (t : ℝ) : IsOpen (bod x t) := by
  simp only [bod, ofPred_and, ofPred_or]
  refine (isOpen_lt ?_ ?_).inter ((isOpen_lt ?_ ?_).union ((isOpen_lt ?_ ?_).inter
    (isOpen_lt ?_ ?_))) <;> fun_prop

@[simp] private theorem ctr_2 : ctr x 2 = x 2 + 7 / 32 := by simp [ctr]

private theorem hdist_ctr (v : E3) : |hdist (ctr x) v - 1 / 4| ≤ hdist x v := by
  convert hdist_sub (ctr x) v x; simp [hdist, ctr]

private theorem hdist_up (s : ℝ) : hdist (ctr x) (upw x s) = 1 / 4 ∧ hdist x (upw x s) = 0 := by
  simp [hdist, ctr]

private theorem bod_room {s : ℝ} (h1 : 25 / 128 < s) (h2 : s + 1 / 128 < t) :
    closedBall (upw x s) (1 / 128) ⊆ bod x t := fun v hv => by
  have h3 := (hdist_le (ctr x) v _).trans hv
  have h4 := abs_le.1 ((coord v _ 2).trans hv)
  rw [(hdist_up x s).1] at h3
  rw [upw_2] at h4
  exact ⟨by linarith, .inr ⟨by linarith, by linarith⟩⟩

private theorem bod_conn (ht : 29 / 128 < t) : IsConnected (bod x t) := by
  have h1 : IsConnected {v : E3 | |hdist (ctr x) v - 1 / 4| < 1 / 16 ∧ v 2 ∈ Ioo (x 2 + 3 / 16)
      (x 2 + t)} := by
    convert ((norm_conn (E := ℝ × ℝ) (T := Ioo (3 / 16) (5 / 16)) (by simp; norm_num)
      (isConnected_Ioo (by norm_num)) fun t ht => by linarith [ht.1]).prod (isConnected_Ioo
      (by linarith : x 2 + 3 / 16 < x 2 + t))).image
      (fun q => (!₂[ctr x 0 + q.1.1, ctr x 1 + q.1.2, q.2] : E3)) (by fun_prop) using 1
    refine Subset.antisymm (fun v hv => ⟨((v 0 - ctr x 0, v 1 - ctr x 1), v 2), ⟨?_, hv.2⟩, ?_⟩) ?_
    · have := abs_lt.1 hv.1
      have : hdist (ctr x) v ∈ Ioo (3 / 16) (5 / 16) := ⟨by linarith, by linarith⟩
      exact this
    · ext i; fin_cases i <;> simp
    · rintro _ ⟨q, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      have : hdist (ctr x) !₂[ctr x 0 + q.1.1, ctr x 1 + q.1.2, q.2] = ‖q.1‖ := by
        simp [hdist, Prod.norm_def]
      exact ⟨by rw [this, abs_lt]; constructor <;> linarith, h3⟩
  have h2 := ((cvx x (1 / 8) (-(x 2 / 8))).inter ((convex_Iio (x 2 + t)).is_linear_preimage
    (f := fun v : E3 => v 2) ⟨by simp, by simp⟩)).isPreconnected
  have hu := hdist_up x (7 / 32)
  have h3 : upw x (7 / 32) ∈ {v : E3 | hdist x v < 1 / 8 * v 2 + -(x 2 / 8)} ∩
      (fun v : E3 => v 2) ⁻¹' Iio (x 2 + t) := by
    constructor <;> simp [hu] <;> linarith
  convert IsConnected.union ⟨upw x (7 / 32), ?_, h3⟩ h1 ⟨⟨_, h3⟩, h2⟩ using 1
  · ext v
    simp only [bod, mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_Ioo, mem_Iio]
    tauto
  · simp only [mem_ofPred_eq, hu.1, upw_2]
    exact ⟨by norm_num, by linarith, by linarith⟩

private theorem bod_cl (ht : t ≤ 5 / 16) : closure (bod x t) ⊆ {v | v 2 ≤ x 2 + t ∧ x 2 ≤ v 2 ∧
    3 / 16 ≤ hdist (ctr x) v ∧ hdist (ctr x) v ≤ 5 / 16 ∧
    (x 2 + 3 / 16 ≤ v 2 ∨ hdist x v ≤ (v 2 - x 2) / 8)} := by
  refine closure_minimal ?_ ?_
  swap
  · simp only [ofPred_and, ofPred_or]
    refine (isClosed_le ?_ ?_).inter <| (isClosed_le ?_ ?_).inter <| (isClosed_le ?_ ?_).inter <|
      (isClosed_le ?_ ?_).inter <| (isClosed_le ?_ ?_).union (isClosed_le ?_ ?_) <;> fun_prop
  rintro v ⟨h1, h2 | h2⟩
  · have h3 := abs_le.1 (hdist_ctr x v)
    have h4 : 0 ≤ hdist x v := le_max_of_le_left (abs_nonneg _)
    exact ⟨h1.le, by linarith, by linarith, by linarith, .inr (by linarith)⟩
  · have := abs_lt.1 h2.1
    exact ⟨h1.le, by linarith, by linarith, by linarith, .inl h2.2.le⟩

variable {x}

private theorem bod_norm (hx : ‖x‖ < 1 / 1024) (ht : t ≤ 5 / 16) :
    closure (bod x t) ⊆ closedBall 0 (17 / 20) := fun v hv => by
  obtain ⟨h1, h2, -, h3, -⟩ := bod_cl x ht hv
  have h : ∀ i, |x i| ≤ 1 / 1024 := fun i => (PiLp.norm_apply_le x i).trans hx.le
  have a := h 0
  have b := h 1
  have c := h 2
  simp only [hdist, max_le_iff, abs_le, ctr] at h3 a b c
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  dsimp at h3
  linarith [sq_le_sq' (b := (3 / 5 : ℝ)) (a := v 0) (by linarith) (by linarith),
    sq_le_sq' (b := (2 / 5 : ℝ)) (a := v 1) (by linarith) (by linarith),
    sq_le_sq' (b := (2 / 5 : ℝ)) (a := v 2) (by linarith) (by linarith)]

variable {p : ℕ} [Fact p.Prime] (A : SmallAction p (1 / 1024))

/-- The filled orbit of the solid torus. -/
private theorem tor (hx : ‖x‖ < 1 / 1024) (h1 : 29 / 128 < t) (h2 : t ≤ 5 / 16) :
    let M := orb A (closure (bod x t))
    let K := hull M
    closure (bod x t) ⊆ A.V ∧ IsCompact K ∧ K ⊆ closedBall 0 (22 / 25) ∧ IsConnected Kᶜ ∧
    (∀ α, MapsTo (A.act α) K K) ∧ bod x t ⊆ interior K ∧ K \ interior K ⊆ M ∧
    M ⊆ closure (interior K) ∧ (∀ v ∈ K, 1 / 8 < hdist (ctr x) v ∧ v 2 ≤ x 2 + t + 1 / 1024) ∧
    IsConnected K ∧ ∀ Z, IsCompact Z → IsTotallyDisconnected Z → Z ⊆ closedBall 0 (9 / 10) →
      Disjoint Z (interior K) → IsConnected (K \ Z) := by
  intro M K
  have hC := bod_norm hx h2
  have hV := hC.trans (sa_V A (by norm_num))
  have hb : M ⊆ closedBall 0 (22 / 25) :=
    (orb_ball A hV hC).trans (closedBall_subset_closedBall (by norm_num))
  have hb' : M ⊆ closedBall 0 (9 / 10) := hb.trans (closedBall_subset_closedBall (by norm_num))
  have hKb : K ⊆ closedBall 0 (22 / 25) :=
    hull_ball (by norm_num) (by simp [w0_norm]; norm_num) hb
  have hM : IsClosed M := (orb_compact A hV
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hC)).isClosed
  have hO : ∀ α, A.act α '' bod x t ⊆ M := fun α => by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨α, trivial, v, subset_closure hv, rfl⟩
  have hOK : ∀ α, A.act α '' bod x t ⊆ interior K := fun α => interior_maximal
    ((hO α).trans sub_hull) (sa_open A α (bod_open x t) (subset_closure.trans hV))
  have hOK0 : bod x t ⊆ interior K := fun v hv =>
    hOK 0 ⟨v, hv, A.act_zero _ (hV (subset_closure hv))⟩
  have hMK : hull M \ M ⊆ interior K := interior_maximal sdiff_subset (hull_open hM)
  have hn : ∀ Z, IsCompact Z → IsTotallyDisconnected Z → Z ⊆ closedBall 0 (9 / 10) →
      Disjoint Z (interior K) → IsConnected (K \ Z) := by
    intro Z hZ hZd hZb hZi
    have hBZ : ∀ {v}, v ∈ interior K → v ∉ Z := fun h h' => disjoint_left.1 hZi h' h
    have hg := bod_room x (t := t) (s := 7 / 32) (by norm_num) (by linarith)
    have hP : IsConnected (M \ Z ∪ bod x t) := by
      refine star_conn (bod_conn x h1) subset_union_right fun v hv' hvO => ?_
      obtain ⟨⟨α, -, c, hc, rfl⟩, hv⟩ := hv'.resolve_right hvO
      have hcO := insert_subset hc (subset_closure (s := bod x t))
      have hg0 := hg (mem_closedBall_self (by norm_num))
      refine ⟨A.act α '' insert c (bod x t), ?_, ((bod_conn x h1).2.subset_closure
        (subset_insert _ _) hcO).image _ ((sa_cont A α).mono (hcO.trans hV)), ⟨c, .inl rfl, rfl⟩,
        _, ⟨_, .inr hg0, rfl⟩, hg ((A.small α _ (hV (subset_closure hg0))).trans (by norm_num))⟩
      rw [image_insert_eq]
      exact insert_subset (.inl ⟨⟨α, trivial, c, hc, rfl⟩, hv⟩)
        fun v hv => .inl ⟨hO α hv, hBZ (hOK α hv)⟩
    convert hull_conn hb' hM hZ hZd hZb (hZi.mono_right hMK) hP subset_union_left using 1
    refine Subset.antisymm (fun v hv => ?_) ?_
    · by_cases h : v ∈ M
      exacts [.inl (.inl ⟨h, hv.2⟩), .inr ⟨hv.1, h⟩]
    · rintro v ((hv | hv) | hv)
      exacts [⟨sub_hull hv.1, hv.2⟩, ⟨interior_subset (hOK0 hv), hBZ (hOK0 hv)⟩,
        ⟨hv.1, hBZ (hMK hv)⟩]
  have hz : 9 / 10 < ‖upw (ctr x) 3‖ := by
    have h3 := (abs_le.1 (PiLp.norm_apply_le (upw (ctr x) 3) 2 : |_| ≤ _)).2
    have h4 := (abs_le.1 (PiLp.norm_apply_le x 2 : |_| ≤ _)).1
    rw [upw_2, ctr_2] at h3
    linarith
  refine ⟨hV, (isCompact_closedBall _ _).of_isClosed_subset (hull_closed hM) hKb, hKb,
    hull_compl hb', hull_inv hb' A hM (orb_inv A hV), hOK0, fun v hv => ?_, ?_,
    fun v hv => ⟨?_, ?_⟩, ?_, hn⟩
  · by_contra h
    exact hv.2 (hMK ⟨hv.1, h⟩)
  · rintro _ ⟨α, -, c, hc, rfl⟩
    exact closure_mono (hOK α) (((sa_cont A α).mono hV).image_closure ⟨c, hc, rfl⟩)
  · refine lt_of_lt_of_le (by norm_num) (not_lt.1
      (hull_far hb' (cvx (ctr x) 0 (3 / 20)) ?_ hz ?_ hv))
    · simp [hdist]
    · rintro _ ⟨α, -, c, hc, rfl⟩ h
      have h3 := (bod_cl x h2 hc).2.2.1
      have h4 := abs_le.1 ((hdist_le (ctr x) _ c).trans (A.small α c (hV hc)))
      change _ < _ at h
      linarith
  · refine not_lt.1 (hull_far hb' ((convex_Ioi (x 2 + t + 1 / 1024)).is_linear_preimage
      (f := fun v : E3 => v 2) ⟨by simp, by simp⟩) ?_ hz ?_ hv)
    · simp [ctr]; linarith
    · rintro _ ⟨α, -, c, hc, rfl⟩ h
      have h3 := (bod_cl x h2 hc).1
      have h4 := abs_le.1 ((coord _ c 2).trans (A.small α c (hV hc)))
      change _ < _ at h
      linarith
  · simpa using hn ∅ isCompact_empty isTotallyDisconnected_empty (empty_subset _)
      (empty_disjoint _)

end Body

/-! ### The skeleton -/

/-- A compact preconnected set `D ⊆ ball x₁ (1 / 1024)` joining `x₁` to a point
`x₂ ∈ K \ (interior K ∪ Z)` and meeting `K` only in `{x₁, x₂}`. -/
private theorem arc {K Z : Set E3} (hK : IsClosed K) {x₁ : E3} (hx₁ : x₁ ∈ closure (interior K))
    (hmin : ∀ v ∈ K, x₁ 2 ≤ v 2) (hZ : IsCompact Z) (hZd : IsTotallyDisconnected Z) (hZK : Z ⊆ K)
    (hZi : Disjoint Z (interior K)) : ∃ D ⊆ ball x₁ (1 / 1024), ∃ x₂ ∈ K, IsCompact D ∧
      IsPreconnected D ∧ x₁ ∈ D ∧ x₂ ∈ D ∧ (∀ v ∈ D, v ∈ K → v = x₁ ∨ v = x₂) ∧
      x₂ ∉ interior K ∧ x₂ ∉ Z := by
  have hd : ∀ s < 0, upw x₁ s ∉ K := fun s hs h => by
    have := hmin _ h
    rw [upw_2] at this
    linarith
  have hb : ∀ s ∈ Icc (-(1 / 2048) : ℝ) 0, upw x₁ s ∈ ball x₁ (1 / 1024) := fun s hs => by
    rw [mem_ball, upw_dist, abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have h0 := hd (-(1 / 2048)) (by norm_num)
  obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 hx₁ (1 / 1024) (by norm_num)
  obtain ⟨γ, hγ⟩ := (ball_diff_isPathConnected Z hZ hZd x₁ (1 / 1024) (by norm_num)).joinedIn
    _ ⟨hb (-(1 / 2048)) (by norm_num), fun h => h0 (hZK h)⟩ y
    ⟨mem_ball'.2 hyd, fun h => disjoint_left.1 hZi h hy⟩
  obtain ⟨s, hs, hle⟩ := (hK.preimage γ.continuous).isCompact.exists_isLeast
    ⟨1, by simpa using interior_subset hy⟩
  have hS := isPreconnected_Iic.image (γ : unitInterval → E3) (s := Iic s) γ.continuous.continuousOn
  have h0S : upw x₁ (-(1 / 2048)) ∈ γ '' Iic s := ⟨0, unitInterval.nonneg', γ.source⟩
  refine ⟨upw x₁ '' Icc (-(1 / 2048)) 0 ∪ γ '' Iic s, ?_, γ s, hs, (isCompact_Icc.image
    (upw_cont _)).union (isClosed_Iic.isCompact.image γ.continuous), (isPreconnected_Icc.image _
    (upw_cont _).continuousOn).union _ ⟨_, by norm_num, rfl⟩ h0S hS, .inl ⟨0, by norm_num,
    upw_zero _⟩, .inr ⟨s, le_rfl, rfl⟩, ?_, fun h => ?_, (hγ s).2⟩
  · rintro _ (⟨t, ht, rfl⟩ | ⟨t, -, rfl⟩)
    exacts [hb t ht, (hγ t).1]
  · rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) h
    · rcases ht.2.eq_or_lt with rfl | h'
      exacts [.inl (upw_zero _), (hd t h' h).elim]
    · exact .inr (congrArg γ (le_antisymm ht (hle h)))
  · refine hS.subset_left_of_subset_union hK.isOpen_compl isOpen_interior
      (disjoint_compl_left_iff_subset.2 interior_subset) ?_ ⟨_, h0S, h0⟩ ⟨s, le_rfl, rfl⟩ hs
    rintro _ ⟨t, ht, rfl⟩
    by_cases h' : γ t ∈ K
    · exact .inr ((le_antisymm ht (hle h') : t = s) ▸ h)
    · exact .inl h'

private theorem disc_union {S T : Set E3} (hS : IsClosed S) (hT : IsClosed T) (hST : Disjoint S T)
    (h1 : IsTotallyDisconnected S) (h2 : IsTotallyDisconnected T) :
    IsTotallyDisconnected (S ∪ T) := fun t ht hc =>
  (isPreconnected_iff_subset_of_disjoint_closed.1 hc S T hS hT ht
    (by rw [hST.inter_eq, inter_empty])).elim (h1 t · hc) (h2 t · hc)

/-- Every local action `A : SmallAction p (1 / 1024)` admits a `Skeleton`. -/
private theorem exists_skeleton {p : ℕ} [Fact p.Prime] (A : SmallAction p (1 / 1024)) :
    Nonempty (Skeleton p A) := by
  obtain ⟨x, hxb, β, hβ⟩ := A.moves (1 / 1024) (by norm_num)
  have hx : ‖x‖ < 1 / 1024 := by simpa using hxb
  obtain ⟨hV', hKc', hKb', hKo', hKi', hO', hfr', hcl', hh', hK1', hn'⟩ :=
    tor A hx (t := 5 / 16) (by norm_num) le_rfl
  obtain ⟨-, hKc, -, hKo, hKi, hO, -, -, hh, hK1, -⟩ :=
    tor A hx (t := 1 / 4) (by norm_num) (by norm_num)
  set K := hull (orb A (closure (bod x (1 / 4))))
  set K' := hull (orb A (closure (bod x (5 / 16))))
  have hKK : K ⊆ K' :=
    hull_mono (image2_subset_left (closure_mono fun v hv => ⟨hv.1.trans (by linarith), hv.2⟩))
  have low : ∀ v ∈ orb A (closure (bod x (5 / 16))), v 2 ≤ x 2 + 1 / 1024 →
      v ∈ K ∧ hdist x v ≤ 2 / 1024 := by
    rintro _ ⟨α, -, c, hc, rfl⟩ h
    have h1 := A.small α c (hV' hc)
    have h2 := abs_le.1 ((coord _ c 2).trans h1)
    have h3 := abs_le.1 ((hdist_le x _ c).trans h1)
    refine ⟨sub_hull ⟨α, trivial, c, closure_mono ?_ ((isOpen_lt (g := fun _ => x 2 + 1 / 4)
      (f := fun v : E3 => v 2) (by fun_prop) (by fun_prop)).closure_inter
      ⟨hc, show c 2 < _ by linarith⟩), rfl⟩, ?_⟩
    · exact fun v hv => ⟨hv.2, hv.1.2⟩
    · rcases (bod_cl x le_rfl hc).2.2.2.2 with h | h <;> linarith
  have hxc : x ∈ closure (bod x (5 / 16)) := by
    refine closure_mono ?_ (image_closure_subset_closure_image (upw_cont x) (s := Ioo 0 (5 / 16))
      ⟨0, by rw [closure_Ioo (by norm_num)]; norm_num, upw_zero x⟩)
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨by rw [upw_2]; linarith [hs.2], .inl ?_⟩
    rw [(hdist_up x s).2, upw_2]
    linarith [hs.1]
  have hxK := sub_hull (orb_sub A hV' hxc)
  have hKV' : K' ⊆ A.V := hKb'.trans (sa_V A (by norm_num))
  -- the lowest point
  obtain ⟨x₁, hx₁', hmin⟩ := hKc'.exists_isMinOn ⟨x, hxK⟩ (f := fun v : E3 => v 2) (by fun_prop)
  replace hmin : ∀ v ∈ K', x₁ 2 ≤ v 2 := fun v hv => hmin hv
  have hx₁i : x₁ ∉ interior K' := fun h => by
    obtain ⟨s, h1, h2⟩ := Filter.nonempty_of_mem (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds
      ((upw_cont x₁).continuousAt.preimage_mem_nhds (x := 0) (isOpen_interior.mem_nhds
      (by simpa using h)))) (self_mem_nhdsWithin (s := Iio 0)))
    have := hmin _ (interior_subset h1)
    rw [upw_2] at this
    exact absurd h2 (by simpa using this)
  have hx₁V := hKV' hx₁'
  have hx₁M := hfr' ⟨hx₁', hx₁i⟩
  have hx₁l := hmin x hxK
  obtain ⟨hx₁, hx₁h⟩ := low x₁ hx₁M (by linarith)
  have hx₁1 : A.act 1 x₁ ≠ x₁ := fun h => by
    obtain ⟨α, -, c, hc, hcx⟩ := hx₁M
    have h1 := sa_stab A hx₁V h (-α)
    rw [mul_one, ← hcx, sa_neg A α (hV' hc), hcx] at h1
    obtain ⟨-, h2, -, -, h3⟩ := bod_cl x le_rfl hc
    rw [h1] at h2 h3
    have h4 := h3.resolve_left (by linarith)
    simp only [hdist, max_le_iff, abs_le] at h4
    have : x₁ = x := by ext i; fin_cases i <;> dsimp <;> linarith
    rw [this] at h
    exact hβ (by simpa using sa_stab A (hV' hxc) h β)
  -- orbits of frontier points
  have orbs : ∀ z ∈ K, z ∉ interior K' → IsCompact (orb A {z}) ∧
      IsTotallyDisconnected (orb A {z}) ∧ orb A {z} ⊆ K ∧ Disjoint (orb A {z}) (interior K') := by
    refine fun z hz hzi => ⟨orb_compact A (singleton_subset_iff.2 (hKV' (hKK hz)))
      isCompact_singleton, orb_disc A (hKV' (hKK hz)), ?_, disjoint_left.2 ?_⟩
    · rintro _ ⟨α, -, _, rfl, rfl⟩
      exact hKi α hz
    · rintro _ ⟨α, -, _, rfl, rfl⟩ h
      exact hzi (by simpa [sa_neg A α (hKV' (hKK hz))] using int_inv A hKV' hKi' (-α) h)
  obtain ⟨hZ₁, hZ₁d, hZ₁K, hZ₁i⟩ := orbs x₁ hx₁ hx₁i
  obtain ⟨D, hDb, x₂, hx₂', hDc, hDp, hx₁D, hx₂D, hDK, hx₂i, hx₂Z⟩ :=
    arc hKc'.isClosed (hcl' hx₁M) hmin hZ₁ hZ₁d (hZ₁K.trans hKK) hZ₁i
  obtain ⟨hx₂, -⟩ := low x₂ (hfr' ⟨hx₂', hx₂i⟩) (by
    linarith [(abs_le.1 ((coord x₂ x₁ 2).trans (mem_ball.1 (hDb hx₂D)).le)).2])
  obtain ⟨hZ₂, hZ₂d, hZ₂K, hZ₂i⟩ := orbs x₂ hx₂ hx₂i
  have hdisj : Disjoint (orb A {x₁}) (orb A {x₂}) := by
    rw [disjoint_left]
    rintro _ ⟨α, -, _, rfl, rfl⟩ ⟨γ, -, _, rfl, h⟩
    exact hx₂Z ⟨-γ + α, trivial, _, rfl, by rw [A.act_add _ _ _ hx₁V, ← h, sa_neg A γ (hKV' hx₂')]⟩
  have hZd := disc_union hZ₁.isClosed hZ₂.isClosed hdisj hZ₁d hZ₂d
  -- the set `L`
  have hx₁n := mem_closedBall_zero_iff.1 (hKb' hx₁')
  have hDV : D ⊆ A.V := hDb.trans (ball_subset_closedBall.trans ((closedBall_subset_closedBall'
    (by rw [dist_zero_right]; linarith)).trans (sa_V A (r := 9 / 10) (by norm_num))))
  have hNb := orb_ball A hDV (hDb.trans ball_subset_closedBall)
  have hNb' : orb A D ⊆ closedBall 0 (9 / 10) :=
    hNb.trans (closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith))
  have hNc := (orb_compact A hDV hDc).isClosed
  have hLb : hull (orb A D) ⊆ closedBall x₁ (1 / 1024 + 1 / 1024) := hull_ball (by norm_num)
    (fun h => by
      have := norm_sub_norm_le w0 x₁
      rw [mem_closedBall, dist_eq_norm] at h
      rw [w0_norm] at this
      linarith) hNb
  have hLl : ∀ v ∈ hull (orb A D), v 2 ≤ x 2 + 2 / 1024 ∧ 1 / 8 < hdist (ctr x) v := fun v hv => by
    have h1 := abs_le.1 ((coord v x₁ 2).trans (hLb hv))
    have h2 := abs_le.1 ((hdist_le x v x₁).trans (hLb hv))
    have h3 := abs_le.1 (hdist_ctr x v)
    exact ⟨by linarith, by linarith⟩
  have hLc := (isCompact_closedBall _ _).of_isClosed_subset (hull_closed hNc) hLb
  have hDN := orb_sub A hDV
  have hinter : K' ∩ hull (orb A D) = orb A {x₁} ∪ orb A {x₂} := by
    refine Subset.antisymm (fun v ⟨hv, hvL⟩ => ?_) (subset_inter
      ((union_subset hZ₁K hZ₂K).trans hKK) (Subset.trans (union_subset ?_ ?_) sub_hull))
    · by_contra hvZ
      have hg := hO' (bod_room x (s := 9 / 32) (by norm_num) (by norm_num)
        (mem_closedBall_self (by norm_num)))
      have hd := disjoint_union_left.2 ⟨hZ₁i, hZ₂i⟩
      have := (hLl _ (hull_pre (hn' _ (hZ₁.union hZ₂) hZd ((union_subset hZ₁K hZ₂K).trans
        (hKK.trans (hKb'.trans (closedBall_subset_closedBall (by norm_num))))) hd).2 (by
          rintro _ ⟨hw, hwZ⟩ ⟨α, -, l, hl, rfl⟩
          have h1 := hKi' (-α) hw
          rw [sa_neg A α (hDV hl)] at h1
          rcases hDK l hl h1 with rfl | rfl
          exacts [hwZ (.inl ⟨α, trivial, _, rfl, rfl⟩), hwZ (.inr ⟨α, trivial, _, rfl, rfl⟩)])
        ⟨hv, hvZ⟩ hvL ⟨interior_subset hg, fun h => disjoint_left.1 hd h hg⟩)).1
      rw [upw_2] at this
      linarith
    all_goals exact image2_subset_left (singleton_subset_iff.2 ‹_›)
  have hU : ∀ K₀, IsConnected K₀ → x₁ ∈ K₀ → (∀ α, MapsTo (A.act α) K₀ K₀) →
      IsConnected (K₀ ∪ hull (orb A D)) := fun K₀ h1 h2 h3 => by
    rw [← union_sdiff_cancel (sub_hull (M := orb A D)), ← union_assoc]
    refine hull_conn hNb' hNc isCompact_empty isTotallyDisconnected_empty (empty_subset _)
      (empty_disjoint _) (star_conn h1 subset_union_left fun v hv' hv => ?_)
      (sdiff_subset.trans subset_union_right)
    obtain ⟨α, -, l, hl, rfl⟩ := hv'.resolve_left hv
    exact ⟨A.act α '' D, image_subset_iff.2 fun l hl => .inr ⟨α, trivial, l, hl, rfl⟩,
      hDp.image _ ((sa_cont A α).mono hDV), ⟨l, hl, rfl⟩, _, ⟨x₁, hx₁D, rfl⟩, h3 α h2⟩
  have hcu : ∀ K₀ ⊆ K', IsCompact K₀ → IsConnected K₀ᶜ → IsConnected (K₀ ∪ hull (orb A D))ᶜ :=
    fun K₀ h1 h2 h3 => compl_union_isConnected _ _ h2 hLc h3 (hull_compl hNb') fun t ht =>
      hZd t (hinter ▸ ht.trans (inter_subset_inter_left _ h1))
  have hB := IsUltrametricDist.isClopen_ball (0 : ℤ_[p]) 1
  have hc1 := sa_cont' A hx₁V
  exact ⟨{
    K, K', L := hull (orb A D)
    R := (fun α => A.act α x₁) '' ball 0 1
    Q := (fun α => A.act α x₁) '' (ball 0 1)ᶜ ∪ orb A {x₂}
    o := ctr x
    u₀ := upw x (9 / 32)
    compact := ⟨hKc, hKc', hLc, hB.1.isCompact.image hc1,
      (hB.compl.1.isCompact.image hc1).union hZ₂⟩
    sub := ⟨hKK, union_subset (hKb'.trans (closedBall_subset_closedBall (by norm_num)))
      (hLb.trans (closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)))⟩
    inv := fun α => ⟨hKi α, hKi' α, hull_inv hNb' A hNc (orb_inv A hDV) α⟩
    compl := ⟨hcu K hKK hKc hKo, hcu K' subset_rfl hKc' hKo'⟩
    conn := ⟨hK1, hU K hK1 hx₁ hKi, hU K' hK1' hx₁' hKi'⟩
    inter := by
      rw [hinter, ← union_assoc, ← image_union, union_compl_self, image_univ]; simp [orb]
    disj := by
      rw [disjoint_left]
      rintro _ ⟨α, hα, rfl⟩ (⟨γ, hγ, h⟩ | h)
      · have h1 := sa_norm A hx₁V hx₁1 (β := -α + γ) (by
          rw [A.act_add _ _ _ hx₁V, show A.act γ x₁ = A.act α x₁ from h, sa_neg A α hx₁V])
        refine hγ (mem_ball_zero_iff.2 ?_)
        rw [show γ = α + (-α + γ) by ring]
        exact (PadicInt.nonarchimedean _ _).trans_lt (max_lt (mem_ball_zero_iff.1 hα) h1)
      · exact disjoint_left.1 hdisj ⟨α, trivial, _, rfl, rfl⟩ h
    link := ⟨x₁, ⟨hx₁, 0, by simp, A.act_zero _ hx₁V⟩, x₂, ⟨hx₂, .inr (orb_sub A
      (singleton_subset_iff.2 (hKV' hx₂')) rfl)⟩, .inl ⟨1, by simp, rfl⟩,
      .inr ⟨1, trivial, _, rfl, rfl⟩, D, hDN.trans sub_hull, hDp, hx₁D, hx₂D⟩
    core := fun v h1 h2 => interior_subset (hO (by
      rw [ctr_2, abs_lt] at h2
      exact ⟨by linarith, .inr ⟨h1, by linarith⟩⟩))
    hole := fun v hv => hv.elim (fun h => (hh' v h).1) fun h => (hLl v h).2
    base := fun v hv => ⟨interior_subset (hO' (bod_room x (by norm_num) (by norm_num) hv)), by
      have h1 := abs_le.1 ((coord v _ 2).trans hv)
      rw [upw_2] at h1
      rintro (h | h)
      · linarith [(hh v h).2]
      · linarith [(hLl v h).1]⟩ }⟩

end

section

open Set Metric Topology

/-- The complement of a component of the complement of a closed connected set is connected. -/
private theorem compl_comp {F : Set E3} (hF : IsClosed F) (hFc : IsConnected F) (x : E3) :
    IsConnected (connectedComponentIn Fᶜ x)ᶜ := by
  have hFN : F ⊆ (connectedComponentIn Fᶜ x)ᶜ :=
    subset_compl_comm.1 (connectedComponentIn_subset _ _)
  refine star_conn hFc hFN fun v hv hvF => ?_
  have hvC : v ∈ connectedComponentIn Fᶜ v := mem_connectedComponentIn hvF
  have hC := hF.isOpen_compl.connectedComponentIn (x := v)
  refine ⟨closure (connectedComponentIn Fᶜ v), closure_minimal (fun w hw hw' => hv ?_)
    hF.isOpen_compl.connectedComponentIn.isClosed_compl,
    isPreconnected_connectedComponentIn.closure, subset_closure hvC, ?_⟩
  · rwa [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
  · by_contra h
    have h1 := isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (F := Fᶜ)
      (subset_closure hvC) fun w hw hwF => h ⟨w, hw, hwF⟩
    obtain ⟨f, hf⟩ := hFc.1
    have h2 : f ∈ connectedComponentIn Fᶜ v :=
      (IsClopen.eq_univ ⟨closure_subset_iff_isClosed.1 h1, hC⟩ ⟨v, hvC⟩) ▸ mem_univ f
    exact connectedComponentIn_subset _ _ h2 hf

/-- Removing a closed set that does not separate space from an open connected set with connected
complement. -/
private theorem diff_conn {N I : Set E3} (hN : IsOpen N) (hNc : IsConnected N) (hI : IsClosed I)
    (hIN : I ⊆ N) (hIc : IsConnected Iᶜ) (hne : (N \ I).Nonempty) : IsPathConnected (N \ I) := by
  obtain ⟨a, ha⟩ := hne
  refine ⟨a, ha, fun {b} hb => ?_⟩
  rw [show N \ I = (I ∪ Nᶜ)ᶜ by ext v; simp [and_comm]]
  refine joinedIn_compl_union hI hN.isClosed_compl (disjoint_compl_right_iff_subset.2 hIN)
    ((hI.isOpen_compl.isConnected_iff_isPathConnected.1 hIc).joinedIn a ha.2 b hb.2) ?_
  rw [compl_compl]
  exact (hN.isConnected_iff_isPathConnected.1 hNc).joinedIn a ha.1 b hb.1

/-- An invariant connected set that does not separate has small invariant open neighbourhoods with
the same properties. -/
private theorem exists_nhd {p : ℕ} [Fact p.Prime] (A : SmallAction p (1 / 1024)) {Z W : Set E3}
    (hZ : IsCompact Z) (hZb : Z ⊆ closedBall 0 (89 / 100)) (hc : IsConnected Z)
    (hcc : IsConnected Zᶜ) (hi : ∀ α, MapsTo (A.act α) Z Z) (hW : IsOpen W) (hZW : Z ⊆ W) :
    ∃ N, IsOpen N ∧ IsConnected N ∧ (∀ α, MapsTo (A.act α) N N) ∧ Z ⊆ N ∧ N ⊆ W ∧
      N ⊆ closedBall 0 (9 / 10) ∧ IsConnected Nᶜ := by
  have h9 := sa_V A (r := 9 / 10) (by norm_num)
  have hT : ∀ ε ∈ Ioc (0 : ℝ) (1 / 200), cthickening ε Z ⊆ A.V ∧
      orb A (cthickening ε Z) ⊆ closedBall 0 (9 / 10) ∧ IsClosed (orb A (cthickening ε Z)) := by
    intro ε hε
    have h1 : cthickening ε Z ⊆ closedBall 0 (179 / 200) := by
      refine (cthickening_subset_of_subset ε hZb).trans ?_
      rw [cthickening_closedBall hε.1.le (by norm_num)]
      exact closedBall_subset_closedBall (by linarith [hε.2])
    have h2 := h1.trans (sa_V A (by norm_num))
    exact ⟨h2, (orb_ball A h2 h1).trans (closedBall_subset_closedBall (by norm_num)),
      (orb_compact A h2 hZ.cthickening).isClosed⟩
  -- the filled neighbourhoods shrink to `Z`
  obtain ⟨ε, hε, hεW⟩ : ∃ ε ∈ Ioc (0 : ℝ) (1 / 200), closedBall 0 (9 / 10) \ W ⊆
      (hull (orb A (cthickening ε Z)))ᶜ := by
    refine ((isCompact_closedBall (0 : E3) (9 / 10)).diff hW).induction_on
      (p := fun s => ∃ ε ∈ Ioc (0 : ℝ) (1 / 200), s ⊆ (hull (orb A (cthickening ε Z)))ᶜ)
      ⟨1 / 200, by norm_num, empty_subset _⟩ (fun s t h ⟨ε, h1, h2⟩ => ⟨ε, h1, h.trans h2⟩) ?_ ?_
    · rintro s t ⟨ε, h1, h2⟩ ⟨ε', h1', h2'⟩
      refine ⟨min ε ε', ⟨lt_min h1.1 h1'.1, (min_le_left _ _).trans h1.2⟩, union_subset
        (h2.trans ?_) (h2'.trans ?_)⟩ <;> refine compl_subset_compl.2 (hull_mono
        (image2_subset_left (cthickening_mono ?_ _)))
      exacts [min_le_left _ _, min_le_right _ _]
    · rintro v ⟨hv, hvW⟩
      have hB : ∀ r < 1, closedBall (0 : E3) r ⊆ ball 0 1 := fun r => closedBall_subset_ball
      have hw : w0 ∈ ball (0 : E3) 1 \ Z :=
        ⟨by simp [w0_norm]; norm_num, fun h => w0_hull (hZb.trans
          (closedBall_subset_closedBall (by norm_num))) (sub_hull h)⟩
      obtain ⟨γ, hγ⟩ := (diff_conn isOpen_ball (isConnected_ball one_pos) hZ.isClosed
        (hZb.trans (hB _ (by norm_num))) hcc ⟨_, hw⟩).joinedIn v
        ⟨hB _ (by norm_num) hv, fun h => hvW (hZW h)⟩ w0 hw
      have hγV : range γ ⊆ A.V := range_subset_iff.2 fun t => A.ball_sub (hγ t).1
      obtain ⟨δ, hδ, hd⟩ := hZ.exists_cthickening_subset_open (orb_compact A hγV
        (isCompact_range γ.continuous)).isClosed.isOpen_compl (by
          rintro _ hz ⟨α, -, _, ⟨t, rfl⟩, rfl⟩
          exact (hγ t).2 (by simpa [sa_neg A α (A.ball_sub (hγ t).1)] using hi (-α) hz))
      have hε : min δ (1 / 200) ∈ Ioc (0 : ℝ) (1 / 200) :=
        ⟨lt_min hδ (by norm_num), min_le_right _ _⟩
      obtain ⟨h1, -, h2⟩ := hT _ hε
      refine ⟨_, mem_nhdsWithin_of_mem_nhds ((hull_closed h2).isOpen_compl.mem_nhds ?_), _, hε,
        subset_rfl⟩
      rw [hull, compl_compl]
      refine (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨1, γ.target⟩ ?_
        ⟨0, γ.source⟩
      rintro _ ht ⟨α, -, m, hm, h⟩
      exact hd (cthickening_mono (min_le_left _ _) _ hm)
        ⟨-α, trivial, _, ht, by rw [← h, sa_neg A α (h1 hm)]⟩
  obtain ⟨hV, hb, hcl⟩ := hT ε hε
  set H := hull (orb A (cthickening ε Z))
  have hHb : H ⊆ closedBall 0 (9 / 10) := hull_ball' hb
  have hZH : Z ⊆ interior H := (self_subset_thickening hε.1 Z).trans (interior_maximal
    ((thickening_subset_cthickening ε Z).trans ((orb_sub A hV).trans sub_hull)) isOpen_thickening)
  have hHi := int_inv A (hHb.trans h9) (hull_inv hb A hcl (orb_inv A hV))
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  have hZN := hc.2.subset_connectedComponentIn hx₀ hZH
  have hNH := connectedComponentIn_subset (interior H) x₀
  have hNb := (hNH.trans interior_subset).trans hHb
  refine ⟨connectedComponentIn (interior H) x₀, isOpen_interior.connectedComponentIn,
    isConnected_connectedComponentIn_iff.2 (hZH hx₀), fun α => ?_, hZN, fun v hv => ?_, hNb, ?_⟩
  · have h1 := (isPreconnected_connectedComponentIn (F := interior H) (x := x₀)).image _
      ((sa_cont A α).mono (hNb.trans h9))
    have h2 := h1.subset_connectedComponentIn ⟨x₀, hZN hx₀, rfl⟩
      ((hHi α).mono_left hNH).image_subset
    rw [← connectedComponentIn_eq (hZN (hi α hx₀))] at h2
    exact fun v hv => h2 ⟨v, hv, rfl⟩
  · by_contra h
    exact hεW ⟨hNb hv, h⟩ (interior_subset (hNH hv))
  · have := compl_comp isClosed_closure (hull_compl hb).closure x₀
    rwa [closure_compl, compl_compl] at this

/-- The connecting cocycle of the function that is one on `R` and zero on `Q`. -/
private theorem exists_cocycle {p : ℕ} [Fact p.Prime] {A : SmallAction p (1 / 1024)}
    (S : Skeleton p A) :
    ∃ W : Set E3, IsOpen W ∧ S.K' ∪ S.L ⊆ W ∧ ∃ x : E3 → E3 → ZMod p, IsAS W x ∧
      ¬ ∃ h : E3 → ZMod p, ∀ u ∈ S.K ∪ S.L, ∃ ε > 0, ∀ v ∈ ball u ε ∩ (S.K ∪ S.L),
        ∀ w ∈ ball u ε ∩ (S.K ∪ S.L), x (A.act 1 v) (A.act 1 w) - x v w = h w - h v := by
  classical
  obtain ⟨-, hK', hL, hR, hQ⟩ := S.compact
  obtain ⟨G₁, G₀, hG₁, hG₀, hRG, hQG, hG⟩ := SeparatedNhds.of_isCompact_isCompact hR hQ S.disj
  obtain ⟨δ, hδ, hd⟩ := hK'.exists_cthickening_subset_open
    (hL.isClosed.sdiff (hG₁.union hG₀)).isOpen_compl fun v hv hv' => hv'.2
      (union_subset_union hRG hQG (S.inter ▸ ⟨hv, hv'.1⟩))
  set C := cthickening δ S.K'
  have hC : IsClosed C := isClosed_cthickening
  have hK'C : S.K' ⊆ C := self_subset_cthickening _
  have hKC := S.sub.1.trans hK'C
  let ψ : E3 → ZMod p := fun v => if v ∈ C ∧ v ∈ G₁ then 1 else 0
  let x : E3 → E3 → ZMod p := fun v w => if v ∈ C ∧ w ∈ C then 0 else ψ w - ψ v
  have hxC : ∀ v ∈ C, ∀ w ∈ C, x v w = 0 := fun v hv w hw => ite_eq_left ⟨hv, hw⟩
  have h0 : ∀ v ∈ G₀, ψ v = 0 := fun v hv => ite_eq_right fun h => disjoint_left.1 hG h.2 hv
  have hxL : ∀ u ∈ (C \ (G₁ ∪ G₀))ᶜ, ∃ O, IsOpen O ∧ u ∈ O ∧ ∀ v ∈ O, ∀ w ∈ O,
      x v w = ψ w - ψ v := by
    intro u hu
    by_cases huC : u ∈ C
    · rcases not_not.1 fun h => hu ⟨huC, h⟩ with h | h
      · refine ⟨G₁, hG₁, h, fun v hv w hw => ?_⟩
        by_cases h' : v ∈ C ∧ w ∈ C <;> simp [x, ψ, h', hv, hw]
      · exact ⟨G₀, hG₀, h, fun v hv w hw => by simp [x, h0 v hv, h0 w hw]⟩
    · exact ⟨Cᶜ, hC.isOpen_compl, huC, fun v hv w _ => ite_eq_right fun h => hv h.1⟩
  have hLC : S.L ⊆ (C \ (G₁ ∪ G₀))ᶜ := fun v hv h => hd h.1 ⟨hv, h.2⟩
  refine ⟨thickening δ S.K' ∪ (C \ (G₁ ∪ G₀))ᶜ, isOpen_thickening.union
    (hC.sdiff (hG₁.union hG₀)).isOpen_compl, union_subset_union (self_subset_thickening hδ _) hLC,
    x, fun u hu => ?_, ?_⟩
  · obtain ⟨O, φ, hO, huO, H⟩ : ∃ O, ∃ φ : E3 → ZMod p, IsOpen O ∧ u ∈ O ∧
        ∀ v ∈ O, ∀ w ∈ O, x v w = φ w - φ v := by
      rcases hu with h | h
      · have := thickening_subset_cthickening δ S.K'
        exact ⟨_, 0, isOpen_thickening, h, fun v hv w hw => by simp [hxC v (this hv) w (this hw)]⟩
      · obtain ⟨O, h1, h2, h3⟩ := hxL u h
        exact ⟨O, ψ, h1, h2, h3⟩
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hO u huO
    refine ⟨ε, hε, fun v₁ h₁ v₂ h₂ v₃ h₃ => ?_⟩
    rw [H _ (h h₁.1) _ (h h₂.1), H _ (h h₂.1) _ (h h₃.1), H _ (h h₁.1) _ (h h₃.1)]
    ring
  · rintro ⟨h, hh⟩
    obtain ⟨x₁, ⟨h1K, h1R⟩, x₂, ⟨h2K, h2Q⟩, hA1, hA2, D, hDL, hD, h1D, h2D⟩ := S.link
    have hLV := subset_union_right.trans (S.sub.2.trans (sa_V A (by norm_num)))
    -- on a connected set, a function that is constant near each point is constant
    have cst : ∀ (g : E3 → ZMod p) (F : Set E3), IsPreconnected F → (∀ u ∈ F, ∀ᶠ v in 𝓝[F] u,
        g u = g v) → x₁ ∈ F → x₂ ∈ F → g x₁ = g x₂ := fun g F hF hg h1 h2 =>
      hF.induction₂ (g · = g ·) hg (fun _ _ _ _ _ _ => .trans) (fun _ _ _ _ => .symm) h1 h2
    have loc : ∀ u ∈ S.K ∪ S.L, ∀ᶠ v in 𝓝[S.K ∪ S.L] u,
        x (A.act 1 u) (A.act 1 v) - x u v = h v - h u := fun u hu => by
      obtain ⟨ε, hε, H⟩ := hh u hu
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hε), self_mem_nhdsWithin]
        with v h1 h2
      exact H u ⟨mem_ball_self hε, hu⟩ v ⟨h1, h2⟩
    have e1 := cst h S.K S.conn.1.2 (fun u hu => by
      filter_upwards [nhdsWithin_mono _ subset_union_left (loc u (.inl hu)), self_mem_nhdsWithin]
        with v H hv
      rw [hxC _ (hKC ((S.inv 1).1 hu)) _ (hKC ((S.inv 1).1 hv)), hxC _ (hKC hu) _ (hKC hv)] at H
      linear_combination H) h1K h2K
    have e2 := cst (fun v => h v - ψ (A.act 1 v) + ψ v) D hD (fun u hu => by
      obtain ⟨O, hO, huO, H1⟩ := hxL u (hLC (hDL hu))
      obtain ⟨O', hO', huO', H2⟩ := hxL _ (hLC ((S.inv 1).2.2 (hDL hu)))
      filter_upwards [nhdsWithin_mono _ (hDL.trans subset_union_right) (loc u (.inr (hDL hu))),
        mem_nhdsWithin_of_mem_nhds (hO.mem_nhds huO), (((sa_cont A 1).mono (hDL.trans hLV)) u hu)
        (hO'.mem_nhds huO')] with v H h1 h2
      rw [H1 u huO v h1, H2 _ huO' _ h2] at H
      linear_combination H) h1D h2D
    have p1 : ψ x₁ = 1 := ite_eq_left ⟨hKC h1K, hRG h1R⟩
    simp only [p1, h0 _ (hQG h2Q), h0 _ (hQG hA1), h0 _ (hQG hA2), e1] at e2
    exact one_ne_zero (by linear_combination e2 : (1 : ZMod p) = 0)

/-- The skeleton has an invariant neighbourhood that gives a region. -/
private theorem exists_region {p : ℕ} [Fact p.Prime] (A : SmallAction p (1 / 1024))
    (S : Skeleton p A) :
    Nonempty (Region p) := by
  obtain ⟨W, hW, hKW, x, hx, hxm⟩ := exists_cocycle S
  obtain ⟨hK, hK', hL, -⟩ := S.compact
  obtain ⟨N, hN, hNc, hNi, hKN, hNW, hNb, hNcc⟩ := exists_nhd A (hK'.union hL) S.sub.2 S.conn.2.2
    S.compl.2 (fun α => (S.inv α).2.1.union_union (S.inv α).2.2)
    (hW.inter (isOpen_lt continuous_const (hdist_cont S.o)))
    fun v hv => ⟨hKW hv, show 1 / 16 < _ by linarith [S.hole v hv]⟩
  have hNV := hNb.trans (sa_V A (by norm_num))
  have hNh : ∀ v ∈ N, 1 / 16 < hdist S.o v := fun v hv => (hNW hv).2
  have hIN : S.K ∪ S.L ⊆ N := (union_subset_union_left _ S.sub.1).trans hKN
  have hu : closedBall S.u₀ (1 / 128) ⊆ N \ (S.K ∪ S.L) :=
    fun v hv => ⟨hKN (.inl (S.base hv).1), (S.base hv).2⟩
  have hu₀ := hu (mem_closedBall_self (by norm_num))
  exact ⟨{
    N, act := A.act, o := S.o, u₀ := S.u₀, x
    I := S.K ∪ S.L
    N_open := hN
    N_sub := hNb.trans (closedBall_subset_ball (by norm_num))
    I_compact := hK.union hL
    I_sub := hIN
    I_connected := S.conn.2.1
    N_compl := hNcc
    U_connected :=
      (diff_conn hN hNc (hK.union hL).isClosed hIN S.compl.1 ⟨_, hu₀⟩).isConnected
    maps := hNi
    maps_I := fun α => (S.inv α).1.union_union (S.inv α).2.2
    act_zero := fun v hv => A.act_zero v (hNV hv)
    act_add := fun α β v hv => A.act_add α β v (hNV hv)
    cont := A.cont.mono (prod_mono_right hNV)
    δ := 1 / 64
    δ_pos := by norm_num
    core_sub := fun v h1 h2 z hz => .inl (S.core z
      (h1 ▸ ((hdist_le S.o z v).trans_lt hz).trans (by norm_num))
      (h2 ▸ ((coord z v 2).trans_lt hz).trans (by norm_num)))
    axis_sub := fun v h1 z hz hzN => by
      have h3 := (abs_lt.1 ((hdist_le S.o z v).trans_lt hz)).2
      linarith [hNh z hzN]
    seg := fun α u hu s hs => by
      have h1 : dist s u ≤ 1 / 1024 := (convex_closedBall u (1 / 1024)).segment_subset
        (mem_closedBall_self (by norm_num)) (A.small α u (hNV hu.1)) hs
      have h2 := (hdist_le S.o s u).trans h1
      have h3 := (coord s u 2).trans h1
      refine ⟨fun h => ?_, fun ⟨h4, h5⟩ => hu.2 (.inl (S.core u ?_ ?_))⟩
      · linarith [hNh u hu.1, abs_le.1 (h ▸ h2)]
      · rw [h4, abs_sub_comm] at h2
        linarith
      · rw [h5, abs_sub_comm] at h3
        linarith
    r := 1 / 128
    r_pos := by norm_num
    base_sub := ball_subset_closedBall.trans hu
    base_act := fun α v hv => by
      have h1 := A.small α v (hNV (hu (ball_subset_closedBall
        (ball_subset_ball (by norm_num) hv))).1)
      rw [mem_ball] at hv ⊢
      linarith [dist_triangle (A.act α v) v S.u₀]
    base_pt := fun α => (A.small α _ (hNV hu₀.1)).trans_lt (by norm_num)
    x_as := fun u hu => by
      obtain ⟨r, hr, H⟩ := hx u (hNW hu).1
      have hs := inter_subset_inter_right (ball u r) fun v hv => (hNW hv).1
      exact ⟨r, hr, fun v₁ h₁ v₂ h₂ v₃ h₃ => H _ (hs h₁) _ (hs h₂) _ (hs h₃)⟩
    x_moved := hxm }⟩

end

section

/-! # Mod `p` asphericity of covers of lattice regions -/

/-- A regular cover, with group `Γ`, of the dual complex of a set `S` of unit cubes: its squares
are the `2 × 2` blocks in `S`, and `N i x y` says that `y` is the `+eᵢ`-neighbour of `x`. -/
private structure LCov (S : Set Pt) (Γ : Type) [Group Γ] where
  X : Type
  pr : X → Pt
  pr_mem : ∀ x, pr x ∈ S
  pr_surj : ∀ v ∈ S, ∃ x, pr x = v
  ρ : Γ →* Equiv.Perm X
  pr_ρ : ∀ g x, pr (ρ g x) = pr x
  free : ∀ g x, ρ g x = x → g = 1
  trans : ∀ x x', pr x = pr x' → ∃ g, ρ g x = x'
  N : Fin 3 → X → X → Prop
  N_pr : ∀ i x y, N i x y → pr y = pr x + ev i
  N_ex : ∀ i x, pr x + ev i ∈ S → ∃! y, N i x y
  N_ex' : ∀ i y, pr y - ev i ∈ S → ∃! x, N i x y
  N_ρ : ∀ i g x y, N i x y → N i (ρ g x) (ρ g y)
  sq : ∀ i j x y z w, i ≠ j → N i x y → N j x z → N j y w → pr z + ev i ∈ S → N i z w

section

variable {V : Type}

/-- Edges of `G` with exactly one end in `A`. -/
private def cutEdges (G : SimpleGraph V) (A : Set V) : Set (Sym2 V) :=
  {e | ∃ a b, a ∈ A ∧ b ∉ A ∧ G.Adj a b ∧ e = s(a, b)}

section Cuts

variable {G : SimpleGraph V} {Big : Set V → Prop} {k : ℕ} {A B C : Set V}

/-- Two sets are nested when one of the four corners is empty. -/
private def Nested (A B : Set V) : Prop := A ⊆ B ∨ A ⊆ Bᶜ ∨ Aᶜ ⊆ B ∨ Aᶜ ⊆ Bᶜ

private theorem mem_cut {a b : V} :
    s(a, b) ∈ cutEdges G A ↔ G.Adj a b ∧ ((a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A)) := by
  simp only [cutEdges, Set.mem_ofPred_eq, Sym2.eq_iff]
  grind [G.adj_comm a b]

private theorem cut_compl (G : SimpleGraph V) (A : Set V) : cutEdges G Aᶜ = cutEdges G A := by
  ext ⟨a, b⟩; simp only [mem_cut, Set.mem_compl_iff]; tauto

/-- `A` is connected: a nonempty part of `A` closed under adjacency is all of `A`. -/
private def Conn (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ S ⊆ A, S.Nonempty → (∀ a ∈ S, ∀ b ∈ A, G.Adj a b → b ∈ S) → A ⊆ S

/-- Finitely many `n`-edge cuts with connected sides separate two given vertices. -/
private theorem finite_cuts (x y : V) (n : ℕ) (G : SimpleGraph V) :
    {C | Conn G C ∧ Conn G Cᶜ ∧ (cutEdges G C).encard = n ∧ x ∈ C ∧ y ∉ C}.Finite := by
  induction n using Nat.strong_induction_on generalizing G with | _ n ih
  by_cases hr : G.Reachable x y
  · obtain ⟨p⟩ := hr
    have hp : ∀ C, x ∈ C → y ∉ C → ∃ d ∈ p.darts, s(d.fst, d.snd) ∈ cutEdges G C := fun C hx hy =>
      let ⟨d, hd, h, h'⟩ := p.exists_boundary_dart C hx hy
      ⟨d, hd, _, _, h, h', d.adj, rfl⟩
    obtain _ | n := n
    · refine Set.finite_empty.subset fun C ⟨_, _, h, hx, hy⟩ => ?_
      obtain ⟨d, -, h'⟩ := hp C hx hy
      simp_all
    refine ((List.finite_toSet p.darts).biUnion fun d _ =>
      ih n n.lt_succ_self (G.deleteEdges {s(d.fst, d.snd)})).subset ?_
    rintro C ⟨h1, h2, h3, hx, hy⟩
    obtain ⟨d, hd, h⟩ := hp C hx hy
    have conn : ∀ D, s(d.fst, d.snd) ∈ cutEdges G D → Conn G D →
        Conn (G.deleteEdges {s(d.fst, d.snd)}) D := fun D h h' S hS hn hc =>
      h' S hS hn fun a ha b hb hab => hc a ha b hb (SimpleGraph.deleteEdges_adj.2 ⟨hab, fun e => by
        rw [← Set.mem_singleton_iff.1 e, mem_cut] at h
        grind⟩)
    refine Set.mem_biUnion hd ⟨conn C h h1, conn _ (by rwa [cut_compl]) h2, ?_, hx, hy⟩
    have : cutEdges (G.deleteEdges {s(d.fst, d.snd)}) C = cutEdges G C \ {s(d.fst, d.snd)} := by
      ext ⟨a, b⟩
      simp only [Set.mem_sdiff, mem_cut, SimpleGraph.deleteEdges_adj]
      tauto
    rw [← Set.encard_sdiff_singleton_add_one h, ← this] at h3
    exact WithTop.add_right_cancel ENat.one_ne_top (by exact_mod_cast h3)
  · refine (Set.finite_singleton {z | G.Reachable x z}).subset ?_
    rintro C ⟨h1, h2, -, hx, hy⟩
    have key : ∀ (D : Set V) (c : V), c ∈ D → Conn G D → ∀ z ∈ D, G.Reachable c z :=
      fun D c hc hD z hz => (hD {z ∈ D | G.Reachable c z} (fun _ h => h.1) ⟨c, hc, .refl _⟩
        (fun a ha b hb hab => ⟨hb, ha.2.trans hab.reachable⟩) hz).2
    exact subset_antisymm (key C x hx h1) fun z hz => by_contra fun hn =>
      hr (hz.trans (key Cᶜ y hy h2 z hn).symm)

/-- A cut with exactly `k` edges and two big sides. -/
private def MinCut (G : SimpleGraph V) (Big : Set V → Prop) (k : ℕ) (A : Set V) : Prop :=
  (cutEdges G A).encard = k ∧ Big A ∧ Big Aᶜ

private theorem MinCut.compl (h : MinCut G Big k A) : MinCut G Big k Aᶜ :=
  ⟨by rw [cut_compl, h.1], h.2.2, by rw [compl_compl]; exact h.2.1⟩

private theorem nested_symm (h : Nested A B) : Nested B A := by
  simp only [Nested, Set.subset_def, Set.mem_compl_iff] at *; grind

private theorem nested_compl_iff : Nested Aᶜ B ↔ Nested A B := by
  grind [Nested, compl_compl]

private theorem nested_inter (hn : ¬ Nested A B) (h1 : Nested A C) (h2 : Nested B C) :
    Nested (A ∩ B) C := by
  simp only [Nested, Set.subset_def, Set.mem_compl_iff, Set.mem_inter_iff] at *
  grind

private theorem nested_or (h : Nested A C ∨ Nested B C) : Nested (A ∩ B) C ∨ Nested (A ∪ B) C := by
  simp only [Nested, Set.subset_def, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at *
  grind

private theorem encard_add_le {α : Type*} {X Y P Q : Set α} (h1 : X ∪ Y ⊆ P ∪ Q)
    (h2 : X ∩ Y ⊆ P ∩ Q) :
    X.encard + Y.encard ≤ P.encard + Q.encard := by
  rw [← Set.encard_union_add_encard_inter X, ← Set.encard_union_add_encard_inter P]
  gcongr

/-- The sides of a smallest cut are connected. -/
private theorem MinCut.conn (hG : G.Connected) (hmono : ∀ A B, A ⊆ B → Big A → Big B)
    (hunion : ∀ A B, Big (A ∪ B) → Big A ∨ Big B) (hempty : ¬ Big ∅)
    (hk : ∀ A, Big A → Big Aᶜ → k ≤ (cutEdges G A).encard) (hA : MinCut G Big k A) :
    Conn G A := by
  have key : ∀ T ⊆ A, (A \ T).Nonempty → (∀ a ∈ T, ∀ b ∈ A, G.Adj a b → b ∈ T) → ¬ Big T := by
    rintro T hT ⟨y, hy⟩ hc hB
    obtain ⟨z, hz⟩ : (Aᶜ).Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hempty (h ▸ hA.2.2)
    obtain ⟨p⟩ := hG.preconnected y z
    obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart (A \ T) hy fun h => hz h.1
    have h3 := fun h => hc d.snd h _ h1.1 d.adj.symm
    have hs : cutEdges G T ⊆ cutEdges G A := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨a, b, hT ha, fun h => hb (hc a ha b h hab), hab, rfl⟩
    refine (hk T hB (hmono _ _ (Set.compl_subset_compl.2 hT) hA.2.2)).not_gt (hA.1 ▸
      ((Set.finite_of_encard_eq_coe hA.1).subset hs).encard_lt_encard
        ((Set.ssubset_iff_of_subset hs).2 ⟨s(d.fst, d.snd), ?_⟩))
    grind [mem_cut, d.adj]
  intro S hS hn hc
  by_contra h
  have h' := Set.sdiff_nonempty.2 h
  rcases hunion S (A \ S) (by rw [Set.union_sdiff_cancel hS]; exact hA.2.1) with h1 | h1
  · exact key S hS h' hc h1
  · exact key _ Set.sdiff_subset (by rwa [Set.sdiff_sdiff_cancel_left hS])
      (fun a ha b hb hab => ⟨hb, fun h => ha.2 (hc b h a ha.1 hab.symm)⟩) h1

/-- The `k`-edge cuts not nested with `A`. -/
private def Bad (G : SimpleGraph V) (Big : Set V → Prop) (k : ℕ) (A : Set V) : Set (Set V) :=
  {C | MinCut G Big k C ∧ ¬ Nested A C}

private theorem bad_finite (hconn : ∀ A, MinCut G Big k A → Conn G A)
    (hA : MinCut G Big k A) : (Bad G Big k A).Finite := by
  have hf := Set.finite_of_encard_eq_coe hA.1
  have key : ∀ D, Conn G D → ¬ Nested A D → ∃ e ∈ cutEdges G A, e.out.1 ∈ D := by
    intro D hD hn
    by_contra! h
    refine hn (.inr (.inr (.inr (Set.compl_subset_compl.2 fun x hx => (hD (A ∩ D)
      Set.inter_subset_right ?_ (fun a ha b hb hab => ⟨?_, hb⟩) hx).1))))
    · by_contra h0
      exact hn (.inr (.inl fun a ha hb => h0 ⟨a, ha, hb⟩))
    · by_contra hbA
      have := h _ ⟨a, b, ha.1, hbA, hab, rfl⟩
      grind [Sym2.out_fst_mem s(a, b)]
  refine (hf.biUnion fun e _ => hf.biUnion fun e' _ => finite_cuts e.out.1 e'.out.1 k G).subset ?_
  rintro C ⟨hC, hn⟩
  obtain ⟨e, he, h⟩ := key C (hconn C hC) hn
  obtain ⟨e', he', h'⟩ := key Cᶜ (hconn _ hC.compl) fun h =>
    hn (nested_symm (nested_compl_iff.1 (nested_symm h)))
  exact Set.mem_biUnion he (Set.mem_biUnion he' ⟨hconn C hC, hconn _ hC.compl, hC.1, h, h'⟩)

/-- Uncrossing two smallest cuts gives two smallest cuts with fewer bad partners. -/
private theorem corner_bad (hmono : ∀ A B, A ⊆ B → Big A → Big B)
    (hk : ∀ A, Big A → Big Aᶜ → k ≤ (cutEdges G A).encard)
    (hA : MinCut G Big k A) (hB : MinCut G Big k B) (hn : ¬ Nested A B)
    (h1 : Big (A ∩ B)) (h2 : Big (Aᶜ ∩ Bᶜ)) :
    MinCut G Big k (A ∩ B) ∧ MinCut G Big k (A ∪ B) ∧
    (Bad G Big k (A ∩ B)).encard + (Bad G Big k (A ∪ B)).encard + 1 ≤
      (Bad G Big k A).encard + (Bad G Big k B).encard := by
  rw [← Set.compl_union] at h2
  have hs : A ∩ B ⊆ A ∪ B := Set.inter_subset_left.trans Set.subset_union_left
  have b1 := hmono _ _ (Set.compl_subset_compl.2 hs) h2
  have b2 := hmono _ _ hs h1
  have k1 := hk _ h1 b1
  have k2 := hk _ b2 h2
  have k3 : (cutEdges G (A ∩ B)).encard + (cutEdges G (A ∪ B)).encard ≤ k + k := by
    rw [← hA.1]; nth_rw 2 [hA.1]; rw [← hB.1]
    apply encard_add_le <;> rintro ⟨a, b⟩ <;>
      simp only [Set.mem_union, mem_cut, Set.mem_inter_iff] <;> tauto
  have k4 : (cutEdges G (A ∩ B)).encard = k ∧ (cutEdges G (A ∪ B)).encard = k := by
    generalize (cutEdges G (A ∩ B)).encard = x at *
    generalize (cutEdges G (A ∪ B)).encard = y at *
    enat_to_nat <;> first | omega | simp at k3
  refine ⟨⟨k4.1, h1, b1⟩, ⟨k4.2, b2, h2⟩, ?_⟩
  have hA' : A ∉ Bad G Big k (A ∪ B) := fun h =>
    h.2 (.inr (.inr (.inr (Set.compl_subset_compl.2 Set.subset_union_left))))
  have t : ∀ C, Nested A C → Nested B C → Nested (A ∪ B) C := fun C h h' =>
    nested_compl_iff.1 (by
      rw [Set.compl_union]
      refine nested_inter (fun h => hn ?_) (nested_compl_iff.2 h) (nested_compl_iff.2 h')
      exact nested_symm (nested_compl_iff.1 (nested_symm (nested_compl_iff.1 h))))
  rw [add_assoc, ← Set.encard_insert_of_notMem hA']
  apply encard_add_le
  · rintro C (⟨h, h'⟩ | rfl | ⟨h, h'⟩)
    · by_contra hc
      exact h' (nested_inter hn (by_contra fun h1 => hc (.inl ⟨h, h1⟩))
        (by_contra fun h1 => hc (.inr ⟨h, h1⟩)))
    · exact .inr ⟨hA, fun h => hn (nested_symm h)⟩
    · by_contra hc
      exact h' (t C (by_contra fun h1 => hc (.inl ⟨h, h1⟩))
        (by_contra fun h1 => hc (.inr ⟨h, h1⟩)))
  · rintro C ⟨⟨h, h'⟩, rfl | ⟨-, h''⟩⟩
    · exact absurd (.inl Set.inter_subset_left) h'
    · have := mt (nested_or (A := A) (B := B) (C := C))
      exact ⟨⟨h, by tauto⟩, h, by tauto⟩

/-- **Nested minimal cuts.** If a graph has a finite cut with two big sides, it has one that is
nested with all its translates under automorphisms that preserve bigness. -/
private theorem exists_nested_cut (G : SimpleGraph V) (hG : G.Connected) (Big : Set V → Prop)
    (hmono : ∀ A B, A ⊆ B → Big A → Big B) (hunion : ∀ A B, Big (A ∪ B) → Big A ∨ Big B)
    (hempty : ¬ Big ∅)
    (hcut : ∃ A, (cutEdges G A).Finite ∧ Big A ∧ Big Aᶜ) :
    ∃ A, (cutEdges G A).Finite ∧ Big A ∧ Big Aᶜ ∧
      ∀ g : G ≃g G, (∀ B, Big (g '' B) ↔ Big B) → Nested A (g '' A) := by
  obtain ⟨A₀, h₀⟩ := exists_minimalFor_of_wellFoundedLT (fun A => Big A ∧ Big Aᶜ)
    (fun A => (cutEdges G A).encard) (hcut.imp fun _ h => h.2)
  obtain ⟨A₁, h1, h2⟩ := hcut
  obtain ⟨k, hk'⟩ := ENat.ne_top_iff_exists.1 ((h₀.le h2).trans_lt h1.encard_lt_top).ne
  have hk : ∀ A, Big A → Big Aᶜ → k ≤ (cutEdges G A).encard := fun A h h' =>
    hk' ▸ h₀.le ⟨h, h'⟩
  obtain ⟨A, h⟩ := exists_minimalFor_of_wellFoundedLT (MinCut G Big k)
    (fun A => (Bad G Big k A).encard) ⟨A₀, hk'.symm, h₀.1⟩
  have hA := h.1
  refine ⟨A, Set.finite_of_encard_eq_coe hA.1, hA.2.1, hA.2.2, fun g hg => by_contra fun hn => ?_⟩
  have hi : ∀ B, MinCut G Big k (g '' B) ↔ MinCut G Big k B := fun B => by
    have : cutEdges G (g '' B) = Sym2.map g '' cutEdges G B := by
      ext ⟨a, b⟩
      obtain ⟨a, rfl⟩ := g.surjective a
      obtain ⟨b, rfl⟩ := g.surjective b
      refine .trans ?_ ((Sym2.map.injective g.injective).mem_set_image (a := s(a, b))).symm
      change s(g a, g b) ∈ _ ↔ _
      simp only [mem_cut, g.injective.mem_set_image, g.map_adj_iff]
    rw [MinCut, this, (Sym2.map.injective g.injective).encard_image,
      ← Set.image_compl_eq g.bijective, hg, hg, MinCut]
  have hfin := bad_finite (fun B hB => hB.conn hG hmono hunion hempty hk) hA
  have hb : (Bad G Big k (g '' A)).encard ≤ (Bad G Big k A).encard := by
    rw [← g.injective.image_injective.encard_image (Bad G Big k A)]
    refine Set.encard_le_encard fun C ⟨h1, h2⟩ => ?_
    obtain ⟨C, rfl⟩ := g.surjective.image_surjective C
    refine ⟨C, ⟨(hi C).1 h1, fun h => h2 ?_⟩, rfl⟩
    simpa only [Nested, ← Set.image_compl_eq g.bijective, Set.image_subset_image_iff g.injective]
  have key : ∀ B, MinCut G Big k B → ¬ Nested A B →
      (Bad G Big k B).encard ≤ (Bad G Big k A).encard → ¬ (Big (A ∩ B) ∧ Big (Aᶜ ∩ Bᶜ)) := by
    rintro B hB hn hb ⟨h1, h2⟩
    obtain ⟨m1, m2, h3⟩ := corner_bad hmono hk hA hB hn h1 h2
    have h4 := h.le m1
    have h5 := h.le m2
    have h6 := hfin.encard_lt_top
    generalize (Bad G Big k A).encard = x at *
    generalize (Bad G Big k B).encard = y at *
    generalize (Bad G Big k (A ∩ B)).encard = z at *
    generalize (Bad G Big k (A ∪ B)).encard = w at *
    clear * - h3 h4 h5 h6 hb
    enat_to_nat <;> first | omega | simp at h3
  have hB := (hi A).2 hA
  generalize g '' A = B at *
  have h1 := key B hB hn hb
  have h2 := key Bᶜ hB.compl (fun h => hn (nested_symm (nested_compl_iff.1 (nested_symm h)))) (by
    simpa only [Bad, nested_compl_iff] using hb)
  rw [compl_compl] at h2
  have hs := fun S T (h : Big S) => hunion (S ∩ T) (S ∩ Tᶜ) (by rwa [Set.inter_union_compl])
  have a1 := hs A B hA.2.1
  have a2 := hs Aᶜ B hA.2.2
  have a3 := hs B A hB.2.1
  have a4 := hs Bᶜ A hB.2.2
  rw [Set.inter_comm, Set.inter_comm B] at a3
  rw [Set.inter_comm, Set.inter_comm Bᶜ] at a4
  tauto

end Cuts
section PStep

variable {p : ℕ} [Fact p.Prime] {R : Type*} [Group R]

/-- In a finite `p`-group, a proper subgroup is killed by a nontrivial map to `Z/p`. -/
private theorem exists_hom_of_ne_top [Finite R] (hR : IsPGroup p R) {H : Subgroup R} (hH : H ≠ ⊤) :
    ∃ χ : R →* Multiplicative (ZMod p), H ≤ χ.ker ∧ χ ≠ 1 := by
  obtain ⟨M, hM, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  have := hR.isNilpotent
  have := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  let e : R ⧸ M ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq (M.index_eq_card ▸ hR.isCoatom_iff_index_eq_prime.1 hM) (by simp)
  have hk : (e.toMonoidHom.comp (QuotientGroup.mk' M)).ker = M := by ext; simp
  exact ⟨_, hk.symm ▸ hHM, fun h => hM.1 (by rw [← hk, h, MonoidHom.ker_one])⟩

/-- **The p-group step**, for groups that need not be finitely generated. -/
private theorem eq_top_of_hom_trivial (Q : Subgroup R) [Finite Q]
    (hsub : ∀ J : Subgroup R, J ≠ ⊥ → ∃ χ : J →* Multiplicative (ZMod p), χ ≠ 1)
    (hQ : ∀ χ : R →* Multiplicative (ZMod p), Q ≤ χ.ker → χ = 1) : Q = ⊤ := by
  let good (J : Subgroup R) := J.Normal ∧ J.FiniteIndex ∧ ∀ y : R, ∃ n, y ^ p ^ n ∈ J
  by_cases hb : good ⊥
  · have : Finite R := Nat.finite_of_card_ne_zero (Subgroup.index_bot (G := R) ▸ hb.2.1.1)
    by_contra hne
    obtain ⟨χ, h1, h2⟩ := exists_hom_of_ne_top (p := p) (fun y => (hb.2.2 y).imp fun _ => id) hne
    exact h2 (hQ χ h1)
  have key : ∀ n, ∃ J, good J ∧ n < J.index := by
    intro n
    induction n with
    | zero => exact ⟨⊤, ⟨inferInstance, inferInstance, fun _ => ⟨0, trivial⟩⟩, by simp⟩
    | succ n ih =>
      obtain ⟨J, ⟨hN, hf, hP⟩, hn⟩ := ih
      obtain ⟨χ, hχ⟩ := hsub J (by rintro rfl; exact hb ⟨hN, hf, hP⟩)
      have : (χ.ker.map J.subtype).FiniteIndex := ⟨by
        rw [Subgroup.index_map_subtype]
        exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero hf.1⟩
      refine ⟨_, ⟨(χ.ker.map J.subtype).normalCore_normal, inferInstance, fun y => ?_⟩,
        lt_of_le_of_lt hn (Subgroup.index_strictAnti (lt_of_le_of_ne
          ((Subgroup.normalCore_le _).trans (Subgroup.map_subtype_le _)) fun h => hχ ?_))⟩
      · obtain ⟨n, hy⟩ := hP y
        refine ⟨n + 1, fun g => ⟨⟨g * y ^ p ^ n * g⁻¹, hN.conj_mem _ hy g⟩ ^ p, ?_, ?_⟩⟩
        · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, ← toAdd_eq_zero, toAdd_pow]; simp
        · simp [conj_pow, pow_succ, pow_mul]
      · ext x
        obtain ⟨y, hy, hyx⟩ := Subgroup.normalCore_le _ (h.ge x.2)
        rw [← Subtype.ext hyx, hy]; rfl
  obtain ⟨J, ⟨_, _, hP⟩, hn⟩ := key (Nat.card Q)
  refine absurd hn (not_lt.2 ?_)
  have h : Q.map (QuotientGroup.mk' J) = ⊤ := by
    by_contra hne
    obtain ⟨χ, h1, h2⟩ := exists_hom_of_ne_top (p := p) (fun x => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      exact (hP y).imp fun n hn => (QuotientGroup.eq_one_iff _).2 hn) hne
    exact h2 ((MonoidHom.cancel_right (QuotientGroup.mk'_surjective J)).1
      (hQ (χ.comp (QuotientGroup.mk' J)) fun x hx => h1 (Subgroup.mem_map_of_mem _ hx)))
  rw [Subgroup.index_eq_card, ← Subgroup.card_top, ← h]
  exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_map_dvd _ _)

end PStep

section Tree

/-- A nested family of half-spaces, closed under complements. -/
private structure Fam (H : Set (Set V)) : Prop where
  compl : ∀ K ∈ H, Kᶜ ∈ H
  ne : ∀ K ∈ H, K.Nonempty
  nest : ∀ K ∈ H, ∀ L ∈ H, K ⊆ L ∨ K ⊆ Lᶜ ∨ Kᶜ ⊆ L ∨ Kᶜ ⊆ Lᶜ
  fin : ∀ u v : V, {K | K ∈ H ∧ u ∈ K ∧ v ∉ K}.Finite

/-- A vertex of the tree dual to `H`: a coherent choice of one half-space of each pair. -/
private structure Ori (H O : Set (Set V)) : Prop where
  sub : O ⊆ H
  iff : ∀ K ∈ H, (K ∈ O ↔ Kᶜ ∉ O)
  up : ∀ K ∈ O, ∀ L ∈ H, K ⊆ L → L ∈ O
  fin : ∀ v : V, {K | K ∈ O ∧ v ∉ K}.Finite

/-- The half-spaces containing `v`. -/
private def Sv (H : Set (Set V)) (v : V) : Set (Set V) := {K | K ∈ H ∧ v ∈ K}

/-- The end of the edge `K` on the side of `K`. -/
private def En (H : Set (Set V)) (K : Set V) : Set (Set V) :=
  {L | L ∈ H ∧ (K ⊆ L ∨ (Kᶜ ⊆ L ∧ L ≠ Kᶜ))}

variable {H O O' : Set (Set V)} {K : Set V}

private theorem ori_Sv (hF : Fam H) (v : V) : Ori H (Sv H v) where
  sub _ h := h.1
  iff K hK := by have := hF.compl K hK; simp_all [Sv]
  up _ h _ hL hKL := ⟨hL, hKL h.2⟩
  fin u := (hF.fin v u).subset fun _ h => ⟨h.1.1, h.1.2, h.2⟩

private theorem self_notMem_En (hF : Fam H) (hK : K ∈ H) : K ∉ En H Kᶜ := by
  obtain ⟨x, hx⟩ := hF.ne _ (hF.compl K hK)
  rintro ⟨-, h | ⟨-, h⟩⟩
  exacts [hx (h hx), h (compl_compl K).symm]

private theorem ori_En (hF : Fam H) (hK : K ∈ H) : Ori H (En H K) := by
  obtain ⟨x, hx⟩ := hF.ne K hK
  obtain ⟨y, hy⟩ := hF.ne _ (hF.compl K hK)
  refine ⟨fun _ h => h.1, fun L hL => ?_, fun L h M hM hLM => ⟨hM, ?_⟩, fun v =>
    ((hF.fin y x).union (hF.fin x v)).subset ?_⟩
  · have := hF.nest K hK L hL
    have := hF.compl L hL
    simp only [En, Set.mem_ofPred_eq, *, true_and]
    grind [compl_compl]
  · rcases h.2 with h' | ⟨h', h''⟩
    · exact .inl (h'.trans hLM)
    · exact .inr ⟨h'.trans hLM, by rintro rfl; exact h'' (subset_antisymm hLM h')⟩
  · rintro L ⟨⟨hL, h⟩, hv⟩
    by_cases hxL : x ∈ L
    · exact .inr ⟨hL, hxL, hv⟩
    · exact .inl ⟨hL, h.elim (fun h => absurd (h hx) hxL) fun h => h.1 hy, hxL⟩

private theorem ori_eq (h : Ori H O) (h' : Ori H O') (hs : O ⊆ O') : O = O' :=
  subset_antisymm hs fun K hK => by
    grind [h.iff K (h'.sub hK), h'.iff K (h'.sub hK)]

private theorem diff_fin (hF : Fam H) (h : Ori H O) (h' : Ori H O') : (O \ O').Finite := by
  obtain h0 | ⟨K, hK, -⟩ := (O \ O').eq_empty_or_nonempty
  · simp [h0]
  obtain ⟨v, -⟩ := hF.ne K (h.sub hK)
  refine ((h.fin v).union ((h'.fin v).image compl)).subset fun K ⟨h1, h2⟩ => ?_
  by_cases hv : v ∈ K
  · exact .inr ⟨Kᶜ, ⟨by_contra fun h3 => h2 ((h'.iff K (h.sub h1)).2 h3), fun h => h hv⟩,
      compl_compl K⟩
  · exact .inl ⟨h1, hv⟩

/-- The edge at `O` leading to `O'`. -/
private theorem near (hF : Fam H) (h : Ori H O) (h' : Ori H O') (hne : O ≠ O') :
    ∃ K ∈ O, K ∉ O' ∧ O = En H K := by
  obtain ⟨K, hK⟩ := (diff_fin hF h h').exists_minimal
    (Set.sdiff_nonempty.2 fun hs => hne (ori_eq h h' hs))
  have hKH := h.sub hK.1.1
  refine ⟨K, hK.1.1, hK.1.2, ori_eq h (ori_En hF hKH) fun L hL => ⟨h.sub hL, ?_⟩⟩
  have hLH := h.sub hL
  rcases hF.nest K hKH L hLH with h2 | h2 | h2 | h2
  · exact .inl h2
  · exact absurd (h.up K hK.1.1 _ (hF.compl L hLH) h2) ((h.iff L hLH).1 hL)
  · exact .inr ⟨h2, by rintro rfl; exact (h.iff K hKH).1 hK.1.1 hL⟩
  · have h3 : L ⊆ K := Set.compl_subset_compl.1 h2
    exact .inl (hK.2 (y := L) ⟨hL, fun h4 => hK.1.2 (h'.up L h4 K hKH h3)⟩ h3)

/-- A function of the vertices that does not change along edges is constant. -/
private theorem pot_const (hF : Fam H) {B : Type} {P : Set (Set V) → B}
    (hP : ∀ K ∈ H, P (En H Kᶜ) = P (En H K)) (h : Ori H O) (h' : Ori H O') : P O = P O' := by
  induction hn : (O \ O').ncard using Nat.strong_induction_on generalizing O with | _ n ih
  by_cases hne : O = O'
  · rw [hne]
  obtain ⟨K, hK, hK', rfl⟩ := near hF h h' hne
  have hKH := h.sub hK
  rw [← hP K hKH]
  refine ih _ (hn ▸ Set.ncard_lt_ncard ⟨fun L hL => ⟨⟨hL.1.1, ?_⟩, hL.2⟩, fun hs => ?_⟩
    (diff_fin hF h h')) (ori_En hF (hF.compl K hKH)) rfl
  · rcases hL.1.2 with h1 | h1
    · refine .inr ⟨h1, ?_⟩
      rintro rfl
      exact hK' ((h'.iff K hKH).2 hL.2)
    · exact .inl (by simpa using h1.1)
  · exact self_notMem_En hF hKH (hs ⟨hK, hK'⟩).1

/-- Every odd function on the edges is the difference of a function on the vertices. -/
private theorem exists_pot (hF : Fam H) {B : Type} [AddCommGroup B] {f : Set V → B}
    (hf : ∀ K, f Kᶜ = -f K) :
    ∃ P : Set (Set V) → B, ∀ K ∈ H, P (En H Kᶜ) = P (En H K) + f K := by
  obtain h | ⟨⟨v⟩⟩ := isEmpty_or_nonempty V
  · exact ⟨0, fun K hK => (h.false (hF.ne K hK).some).elim⟩
  have key : ∀ K ∈ H, v ∈ K → ∑ᶠ L ∈ Sv H v \ En H Kᶜ, f L =
      ∑ᶠ L ∈ Sv H v \ En H K, f L + f K := fun K hK hv => by
    have e : Sv H v \ En H Kᶜ = insert K (Sv H v \ En H K) := by
      have := self_notMem_En hF hK
      ext L
      simp only [Sv, En, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_ofPred_eq, compl_compl] at *
      grind
    rw [e, finsum_mem_insert _ (show K ∉ Sv H v \ En H K from fun h => h.2 ⟨hK, .inl subset_rfl⟩)
      (diff_fin hF (ori_Sv hF v) (ori_En hF hK)), add_comm]
  refine ⟨fun O => ∑ᶠ L ∈ Sv H v \ O, f L, fun K hK => ?_⟩
  by_cases hv : v ∈ K
  · exact key K hK hv
  · have := key Kᶜ (hF.compl K hK) hv
    rw [compl_compl, hf] at this
    dsimp only; rw [this, neg_add_cancel_right]

end Tree

section Act

open scoped Pointwise

variable {Γ : Type} [Group Γ] [MulAction Γ V]

private def Hs (Γ : Type) [Group Γ] [MulAction Γ V] (A : Set V) : Set (Set V) :=
  {K | ∃ g : Γ, K = g • A ∨ K = g • Aᶜ}

variable {A : Set V} {B : Type} [AddCommGroup B] {O O' : Set (Set V)}

local notation "S" => Sv (Hs Γ A)
local notation "E" => En (Hs Γ A)

private theorem smul_Hs (g : Γ) (K : Set V) : g • K ∈ Hs Γ A ↔ K ∈ Hs Γ A :=
  ⟨fun ⟨h, e⟩ => ⟨g⁻¹ * h, by simpa only [mul_smul, eq_inv_smul_iff] using e⟩,
    fun ⟨h, e⟩ => ⟨g * h, by simpa only [mul_smul, smul_left_cancel_iff] using e⟩⟩

private theorem mem_Hs (Γ : Type) [Group Γ] [MulAction Γ V] (A : Set V) : A ∈ Hs Γ A :=
  ⟨1, .inl (one_smul _ _).symm⟩

private theorem smul_Sv (g : Γ) (v : V) : g • S v = S (g • v) := by
  ext K
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [Sv, Set.mem_ofPred_eq, smul_Hs, Set.mem_inv_smul_set_iff]

private theorem smul_En (g : Γ) (K : Set V) : g • E K = E (g • K) := by
  ext L
  simp only [Set.mem_smul_set_iff_inv_smul_mem, En, Set.mem_ofPred_eq, smul_Hs,
    ← Set.smul_set_compl, Set.subset_smul_set_iff, inv_inv, Ne, inv_smul_eq_iff]

/-- Equivariant functions on boundary vertices depend only on the type. -/
private def Split (Γ : Type) [Group Γ] [MulAction Γ V] (bdy : Set V) (out : V → Prop) : Prop :=
  ∀ (B : Type) [AddCommGroup B] (χ : Γ → B) (t : V → B),
    (∀ g h, χ (g * h) = χ g + χ h) → (∀ g : Γ, ∀ v ∈ bdy, t (g • v) = χ g + t v) →
      ∀ v ∈ bdy, ∀ w ∈ bdy, (out v ↔ out w) → t v = t w

variable (hF : Fam (Hs Γ A)) {P : Set (Set V) → B} {α : Γ → B}
include hF

/-- A function `P` with increments `α` along the edges, from an odd function. -/
private theorem exists_pot_smul (hinv : ∀ g : Γ, g • A ≠ Aᶜ) (α : Γ → B)
    (hα : ∀ g g' : Γ, g • A = g' • A → α g = α g') :
    ∃ P : Set (Set V) → B, ∀ k : Γ, P (k • E Aᶜ) = P (k • E A) + α k := by
  let f := Function.extend (fun g : Γ => g • A) α 0
  obtain ⟨P, hP⟩ := exists_pot hF (f := fun K => f K - f Kᶜ) (fun K => by simp)
  refine ⟨P, fun k => ?_⟩
  have h1 : f (k • A) = α k := Function.FactorsThrough.extend_apply (fun g g' h => hα g g' h) 0 k
  have h2 : f (k • A)ᶜ = 0 := Function.extend_apply' _ _ _ fun ⟨g, h⟩ => hinv (k⁻¹ * g) (by
    rw [mul_smul, inv_smul_eq_iff, Set.smul_set_compl]; exact h)
  rw [smul_En, smul_En, Set.smul_set_compl, hP _ ⟨k, .inl rfl⟩, h1, h2, sub_zero]

/-- How `P` changes under a group element, up to a correction `F`. -/
private theorem pot_diff (hP : ∀ k : Γ, P (k • E Aᶜ) = P (k • E A) + α k) (g : Γ)
    {F : Set (Set V) → B}
    (h : ∀ k : Γ, α (g * k) - α k + F (k • E Aᶜ) = F (k • E A))
    (hO : Ori (Hs Γ A) O) (hO' : Ori (Hs Γ A) O') :
    P (g • O) - P O + F O = P (g • O') - P O' + F O' := by
  have key : ∀ k : Γ, P (g • E (k • A)ᶜ) - P (E (k • A)ᶜ) + F (E (k • A)ᶜ) =
      P (g • E (k • A)) - P (E (k • A)) + F (E (k • A)) := fun k => by
    rw [← Set.smul_set_compl, ← smul_En, ← smul_En, ← h k, ← mul_smul, ← mul_smul, hP, hP]
    abel
  refine pot_const hF (P := fun O => P (g • O) - P O + F O) ?_ hO hO'
  rintro K ⟨k, rfl | rfl⟩
  · exact key k
  · rw [Set.smul_set_compl, compl_compl]; exact (key k).symm

variable {bdy : Set V} {out : V → Prop} (hbdy : ∀ g : Γ, ∀ v ∈ bdy, g • v ∈ bdy)
  (hout : ∀ g : Γ, ∀ v ∈ bdy, (out (g • v) ↔ out v)) (hsplit : Split Γ bdy out)
include hbdy hout hsplit

/-- By `Split`, `P` is invariant up to `F` if `F` vanishes on the boundary. -/
private theorem pot_inv (hP : ∀ k : Γ, P (k • E Aᶜ) = P (k • E A) + α k) {b : V} (hb : b ∈ bdy)
    (F : Γ → Set (Set V) → B)
    (hF₀ : ∀ g, ∀ v ∈ bdy, F g (S v) = 0)
    (h : ∀ g k : Γ, α (g * k) - α k + F g (k • E Aᶜ) = F g (k • E A)) :
    (∀ g O, Ori (Hs Γ A) O → P (g • O) + F g O = P O) ∧
      ∀ v ∈ bdy, ∀ w ∈ bdy, (out v ↔ out w) → P (S v) = P (S w) := by
  have hd := fun g v (hv : v ∈ bdy) w (hw : w ∈ bdy) => by
    simpa only [hF₀ g v hv, hF₀ g w hw, add_zero, smul_Sv] using
      pot_diff hF hP g (h g) (ori_Sv hF v) (ori_Sv hF w)
  have h1 := hsplit B (fun g => P (S (g • b)) - P (S b)) (fun v => P (S v))
    (fun g k => by rw [← hd g _ (hbdy k b hb) b hb, mul_smul]; abel)
    (fun g v hv => by rw [← hd g v hv b hb]; abel)
  refine ⟨fun g O hO => ?_, h1⟩
  have h2 := pot_diff hF hP g (h g) hO (ori_Sv hF b)
  rw [hF₀ g b hb, smul_Sv, h1 _ (hbdy g b hb) b hb (hout g b hb), sub_self, add_zero] at h2
  rwa [sub_add_eq_add_sub, sub_eq_zero] at h2

/-- No translate of `A` is its complement. -/
private theorem no_inversion {b : V} (hb : b ∈ bdy) (g : Γ) : g • A ≠ Aᶜ := by
  intro hg
  obtain ⟨P, hP⟩ := exists_pot hF (f := fun _ => (1 : ZMod 2)) (fun _ => by decide)
  have h := (pot_inv (α := fun _ : Γ => 1) hF hbdy hout hsplit (P := P)
    (fun k => by rw [smul_En, smul_En, Set.smul_set_compl, hP _ ⟨k, .inl rfl⟩]) hb
    (fun _ _ => 0) (by simp) (by simp)).1 g _ (ori_En hF (mem_Hs Γ A))
  rw [smul_En, hg, hP _ (mem_Hs Γ A)] at h
  simp at h

omit hF hbdy hout hsplit [AddCommGroup B] in
/-- Case (i): the invariant count `N` takes the same value on both types of boundary vertices. -/
private theorem case_one (hF : Fam (Hs Γ A)) (hQ : Finite (MulAction.stabilizer Γ A))
    (hinv : ∀ g : Γ, g • A ≠ Aᶜ) (a : Γ → ℤ) (ha : ∀ g h, a (g * h) = a g + a h)
    (hirr : ¬ ∃ a₁ a₂ : Γ → ℤ, (∀ g h, a₁ (g * h) = a₁ g + a₁ h) ∧
      (∀ g h, a₂ (g * h) = a₂ g + a₂ h) ∧ (∀ g, a g = a₁ g + a₂ g) ∧
      (∀ g : Γ, ∀ v ∈ bdy, g • v = v → out v → a₁ g = 0) ∧
      (∀ g : Γ, ∀ v ∈ bdy, g • v = v → ¬ out v → a₂ g = 0))
    {N : Set (Set V) → ℤ} (hN : ∀ k : Γ, N (k • E Aᶜ) = N (k • E A) + 1)
    (h1 : ∀ (g : Γ) O, Ori (Hs Γ A) O → N (g • O) = N O)
    (h2 : ∀ v ∈ bdy, ∀ w ∈ bdy, (out v ↔ out w) → N (S v) = N (S w))
    {v₀ v₁ : V} (hv₀ : v₀ ∈ bdy) (hv₁ : v₁ ∈ bdy) (o₀ : out v₀) (o₁ : ¬ out v₁) :
    N (S v₀) = N (S v₁) := by
  by_contra hne
  have hA := mem_Hs Γ A
  have hval : ∀ v, N (S v) = N (E A) ∨ N (S v) = N (E A) + 1 := fun v => by
    by_cases hv : S v = E A
    · exact .inl (by rw [hv])
    obtain ⟨K, ⟨⟨g, rfl | rfl⟩, -⟩, -, h⟩ := near hF (ori_Sv hF v) (ori_En hF hA) hv
    · rw [h, ← smul_En, h1 g _ (ori_En hF hA)]; exact .inl rfl
    · rw [h, ← smul_En, hN, h1 g _ (ori_En hF hA)]; exact .inr rfl
  obtain ⟨s, hs⟩ : ∃ s, s = N (S v₀) - N (S v₁) := ⟨_, rfl⟩
  have hss : s * s = 1 := by
    have : s = 1 ∨ s = -1 := by grind
    rcases this with rfl | rfl <;> rfl
  have hq : ∀ q : Γ, q • A = A → a q = 0 := fun q hq => by
    let φ : Γ →* Multiplicative ℤ := MonoidHom.mk' (fun g => .ofAdd (a g)) fun g h => by
      rw [ha]; rfl
    exact IsOfFinOrder.eq_one' ((φ.comp (MulAction.stabilizer Γ A).subtype).isOfFinOrder
      (isOfFinOrder_of_finite ⟨q, hq⟩))
  obtain ⟨P, hP⟩ := exists_pot_smul hF hinv a fun g g' h => by
    have h6 := ha g (g⁻¹ * g')
    rw [mul_inv_cancel_left, hq (g⁻¹ * g') (by rw [mul_smul, ← h, inv_smul_smul])] at h6
    omega
  let T (v : V) (g : Γ) := P (g • S v) - P (S v)
  have hT : ∀ g v w, T v g - T w g = a g * (N (S v) - N (S w)) := fun g v w => by
    linear_combination pot_diff hF hP g (F := fun O => -(a g * N O))
      (fun k => by rw [ha, hN]; ring) (ori_Sv hF v) (ori_Sv hF w)
  have hom : ∀ v g h, T v (g * h) = T v g + T v h := fun v g h => by
    have h3 := hT g (h • v) v
    rw [← smul_Sv, h1 h _ (ori_Sv hF v)] at h3
    simp only [T, mul_smul, ← smul_Sv] at h3 ⊢
    linear_combination h3
  have fix : ∀ v ∈ bdy, ∀ w ∈ bdy, (out v ↔ out w) → ∀ g : Γ, g • v = v → T w g = 0 := by
    intro v hv w hw ho g hg
    have h3 := hT g v w
    rw [h2 v hv w hw ho] at h3
    simp only [T, smul_Sv, hg] at h3 ⊢
    linear_combination -h3
  refine hirr ⟨fun g => s * T v₀ g, fun g => -(s * T v₁ g), fun g h => ?_, fun g h => ?_,
    fun g => ?_, fun g v hv hg ho => ?_, fun g v hv hg ho => ?_⟩
  · simp only [hom]; ring
  · simp only [hom]; ring
  · linear_combination (-s) * hT g v₀ v₁ - a g * hss + s * a g * hs
  · simp [fix v hv v₀ hv₀ (by tauto) g hg]
  · simp [fix v hv v₁ hv₁ (by tauto) g hg]

/-- Case (ii): the end `E A` is far from the boundary; then `A` is small. -/
private theorem case_two {p : ℕ} [Fact p.Prime] (hQ : Finite (MulAction.stabilizer Γ A))
    (hfin : ∃ F : Set V, F.Finite ∧ ∀ v ∉ bdy, ∃ g : Γ, g • v ∈ F)
    (hsub : ∀ J : Subgroup Γ, J ≠ ⊥ → ∃ χ : J →* Multiplicative (ZMod p), χ ≠ 1)
    {b : V} (hb : b ∈ bdy) (hw : ∀ g g' : Γ, g • E A ≠ g' • E Aᶜ)
    (hbw : ∀ v ∈ bdy, ∀ g : Γ, S v ≠ g • E A) : ¬ (A.Infinite ∨ (A ∩ bdy).Nonempty) := by
  have hA := mem_Hs Γ A
  let R := MulAction.stabilizer Γ (E A)
  let Q := (MulAction.stabilizer Γ A).subgroupOf R
  have hE : ∀ {g g' : Γ}, g • E A = g' • E A → g⁻¹ * g' ∈ R := fun h => by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul]
  have htop : Q = ⊤ := by
    have : Finite Q := ((Set.toFinite (MulAction.stabilizer Γ A : Set Γ)).preimage
      R.subtype_injective.injOn).to_subtype
    refine eq_top_of_hom_trivial (p := p) Q (fun J hJ => ?_) fun χ hχ => ?_
    · have hi := R.subtype_injective
      obtain ⟨χ, hχ⟩ := hsub (J.map R.subtype)
        fun h => hJ ((Subgroup.map_eq_bot_iff_of_injective _ hi).1 h)
      exact ⟨χ.comp (J.equivMapOfInjective _ hi).toMonoidHom, fun h => hχ
        ((MonoidHom.cancel_right (J.equivMapOfInjective _ hi).surjective).1 h)⟩
    obtain ⟨α, hα⟩ : ∃ α : Γ → ZMod p, ∀ (g : Γ) (r : R), α (g * r) = α g + (χ r).toAdd := by
      refine ⟨fun g => (χ ⟨(g : Γ ⧸ R).out⁻¹ * g, QuotientGroup.eq.1 (Quotient.out_eq _)⟩).toAdd,
        fun g r => ?_⟩
      rw [← toAdd_mul, ← map_mul]
      refine congrArg (fun x => (χ x).toAdd) (Subtype.ext ?_)
      simp only [QuotientGroup.mk_mul_of_mem g r.2, Subgroup.coe_mul, mul_assoc]
    have hα' : ∀ {g g' : Γ} (h : g⁻¹ * g' ∈ R), α g' = α g + (χ ⟨_, h⟩).toAdd := fun h => by
      rw [← hα, mul_inv_cancel_left]
    obtain ⟨P, hP⟩ := exists_pot_smul hF (no_inversion hF hbdy hout hsplit hb) α fun g g' h => by
      have h6 : g⁻¹ * g' ∈ MulAction.stabilizer Γ A := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul]
      have h7 : g⁻¹ * g' ∈ R := by rw [MulAction.mem_stabilizer_iff, smul_En, h6]
      rw [hα' h7, show χ ⟨_, h7⟩ = 1 from hχ h6, toAdd_one, add_zero]
    let F (g : Γ) := Function.extend (fun k : Γ => k • E A) (fun k => α (g * k) - α k) 0
    have hF1 : ∀ g k : Γ, F g (k • E A) = α (g * k) - α k := fun g => by
      refine Function.FactorsThrough.extend_apply (fun k k' h => ?_) _
      rw [hα' (hE h), show g * k' = g * k * (k⁻¹ * k') by group, hα _ ⟨_, hE h⟩]
      abel
    have hF0 : ∀ g O, (∀ k : Γ, O ≠ k • E A) → F g O = 0 := fun g O h =>
      Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => h k hk.symm
    have key := (pot_inv hF hbdy hout hsplit hP hb F (fun g v hv => hF0 g _ (hbw v hv))
      fun g k => by rw [hF1, hF0 g _ fun k' => (hw k' k).symm, add_zero]).1
    ext r
    have h1 := key r _ (ori_En hF hA)
    have h2 := hF1 r 1
    rw [show (r : Γ) • E A = E A from r.2, add_eq_left] at h1
    rw [one_smul, h1, mul_one, ← one_mul (r : Γ), hα, add_sub_cancel_left] at h2
    exact h2.symm
  have hR : ∀ g : Γ, g • E A = E A → g • A = A := fun g hg =>
    (htop.ge (Subgroup.mem_top (⟨g, hg⟩ : R)) : _)
  have key : ∀ v ∈ A, S v = E A := fun v hv => by
    by_contra hne
    obtain ⟨K, ⟨⟨g, rfl | rfl⟩, -⟩, hKv, h⟩ := near hF (ori_En hF hA) (ori_Sv hF v) (Ne.symm hne)
    · rw [← smul_En] at h
      rw [hR g h.symm] at hKv
      exact hKv ⟨hA, hv⟩
    · rw [← smul_En] at h
      exact hw 1 g (by rw [one_smul]; exact h)
  have hdis : ∀ v ∈ A, v ∉ bdy := fun v hv h => hbw v h 1 (by rw [one_smul, key v hv])
  rintro (h | ⟨v, hv, hv'⟩)
  · obtain ⟨F, hFf, hFo⟩ := hfin
    choose! c hc using hFo
    refine h (Set.Finite.of_finite_fibers (fun v => c v • v) (hFf.subset ?_) ?_)
    · rintro _ ⟨v, hv, rfl⟩
      exact hc v (hdis v hv)
    · rintro _ ⟨v, hv, rfl⟩
      refine (Set.finite_range fun q : MulAction.stabilizer Γ A => (q : Γ) • v).subset ?_
      rintro w ⟨hw, h⟩
      have h2 : ((c w)⁻¹ * c v) • v = w := by
        rw [mul_smul, ← show c w • w = c v • v from h, inv_smul_smul]
      exact ⟨⟨_, hR _ (by rw [← key v hv, smul_Sv, h2, key w hw, key v hv])⟩, h2⟩
  · exact hdis v hv hv'

end Act

section Final

open scoped Pointwise

variable {Γ : Type} [Group Γ] [MulAction Γ V] {A bdy : Set V} {out : V → Prop}

/-- A finite cut with nested translates, finite stabiliser and two big sides cannot exist when
equivariant functions on boundary vertices depend only on the type and `a` does not split. -/
private theorem tree_absurd {p : ℕ} [Fact p.Prime] (hF : Fam (Hs Γ A))
    (hQ : Finite (MulAction.stabilizer Γ A)) (hne : bdy.Nonempty)
    (hbdy : ∀ g : Γ, ∀ v ∈ bdy, g • v ∈ bdy)
    (hfin : ∃ F : Set V, F.Finite ∧ ∀ v ∉ bdy, ∃ g : Γ, g • v ∈ F)
    (hout : ∀ g : Γ, ∀ v ∈ bdy, (out (g • v) ↔ out v)) (hsplit : Split Γ bdy out)
    (hsub : ∀ J : Subgroup Γ, J ≠ ⊥ → ∃ χ : J →* Multiplicative (ZMod p), χ ≠ 1)
    (a : Γ → ℤ) (ha : ∀ g h, a (g * h) = a g + a h)
    (hirr : ¬ ∃ a₁ a₂ : Γ → ℤ, (∀ g h, a₁ (g * h) = a₁ g + a₁ h) ∧
      (∀ g h, a₂ (g * h) = a₂ g + a₂ h) ∧ (∀ g, a g = a₁ g + a₂ g) ∧
      (∀ g : Γ, ∀ v ∈ bdy, g • v = v → out v → a₁ g = 0) ∧
      (∀ g : Γ, ∀ v ∈ bdy, g • v = v → ¬ out v → a₂ g = 0))
    (h1 : A.Infinite ∨ (A ∩ bdy).Nonempty) (h2 : Aᶜ.Infinite ∨ (Aᶜ ∩ bdy).Nonempty) : False := by
  obtain ⟨b, hb⟩ := hne
  have hA := mem_Hs Γ A
  have hinv := no_inversion hF hbdy hout hsplit hb
  obtain ⟨N, hN⟩ := exists_pot_smul hF hinv (fun _ => (1 : ℤ)) fun _ _ _ => rfl
  obtain ⟨n1, n2⟩ := pot_inv hF hbdy hout hsplit hN hb (fun _ _ => 0) (by simp) (by simp)
  simp only [add_zero] at n1
  have n3 : ∀ v ∈ bdy, N (Sv (Hs Γ A) v) = N (Sv (Hs Γ A) b) := fun v hv => by
    have := @case_one _ _ _ _ A bdy out hF hQ hinv a ha hirr N hN n1 n2
    by_cases o : out v <;> by_cases o' : out b
    · exact n2 v hv b hb (by tauto)
    · exact this hv hb o o'
    · exact (this hb hv o' o).symm
    · exact n2 v hv b hb (by tauto)
  have oA := ori_En hF hA
  have oA' := ori_En hF (hF.compl A hA)
  have hw : ∀ g g' : Γ, g • En (Hs Γ A) A ≠ g' • En (Hs Γ A) Aᶜ := fun g g' h => by
    have := congrArg N h
    rw [hN, n1 g _ oA, n1 g' _ oA] at this
    omega
  by_cases h : N (En (Hs Γ A) A) = N (Sv (Hs Γ A) b)
  · have e : Hs Γ Aᶜ = Hs Γ A := by ext; simp only [Hs, compl_compl, or_comm]
    refine case_two (A := Aᶜ) (p := p) (e ▸ hF) hbdy hout hsplit ?_ hfin hsub hb ?_ ?_ h2
    · rwa [show MulAction.stabilizer Γ Aᶜ = MulAction.stabilizer Γ A by
        ext; simp only [MulAction.mem_stabilizer_iff, Set.smul_set_compl, compl_inj_iff]]
    · rw [e, compl_compl]; exact fun g g' h => hw g' g h.symm
    · rw [e]
      intro v hv g h'
      have := congrArg N h'
      rw [n3 v hv, hN, n1 g _ oA] at this
      omega
  · exact case_two (p := p) hF hbdy hout hsplit hQ hfin hsub hb hw
      (fun v hv g h' => h (by rw [← n3 v hv, h', n1 g _ oA])) h1

variable {G : SimpleGraph V} (hadj : ∀ (g : Γ) u v, G.Adj u v → G.Adj (g • u) (g • v))
  (hfree : ∀ g : Γ, ∀ v ∉ bdy, g • v = v → g = 1) (hedge : ∀ u v, G.Adj u v → u ∉ bdy ∨ v ∉ bdy)

include hadj hfree hedge

/-- Only finitely many translates of a finite cut contain a given edge. -/
private theorem finite_translates (hA : (cutEdges G A).Finite) {x y : V} (hxy : G.Adj x y) :
    {g : Γ | (x ∈ g • A ∧ y ∉ g • A) ∨ (y ∈ g • A ∧ x ∉ g • A)}.Finite := by
  classical
  have hs : ∀ g : Γ, (x ∈ g • A ∧ y ∉ g • A) ∨ (y ∈ g • A ∧ x ∉ g • A) →
      s(g⁻¹ • x, g⁻¹ • y) ∈ cutEdges G A := fun g h => mem_cut.2
    ⟨hadj _ _ _ hxy, by simpa only [Set.mem_smul_set_iff_inv_smul_mem] using h⟩
  have hT : {v | ∃ e ∈ cutEdges G A, v ∈ e}.Finite :=
    (hA.biUnion fun e _ => e.toFinset.finite_toSet).subset <| by
      rintro v ⟨e, h, h'⟩; exact Set.mem_biUnion h (by simpa using h')
  have hf : ∀ z ∉ bdy, {g : Γ | ∃ e ∈ cutEdges G A, g⁻¹ • z ∈ e}.Finite := fun z hz =>
    hT.preimage fun g _ g' _ (h : g⁻¹ • z = g'⁻¹ • z) =>
      mul_inv_eq_one.1 (hfree _ z hz (by rw [mul_smul, ← h, smul_inv_smul]))
  rcases hedge x y hxy with h | h
  · exact (hf x h).subset fun g hg => ⟨_, hs g hg, Sym2.mem_mk_left _ _⟩
  · exact (hf y h).subset fun g hg => ⟨_, hs g hg, Sym2.mem_mk_right _ _⟩

/-- A finite cut with both sides big gives one with nested translates and finite stabilizer. -/
private theorem exists_fam (hG : G.Connected) (hbdy : ∀ g : Γ, ∀ v ∈ bdy, g • v ∈ bdy)
    (hA : (cutEdges G A).Finite) (h1 : A.Infinite ∨ (A ∩ bdy).Nonempty)
    (h2 : Aᶜ.Infinite ∨ (Aᶜ ∩ bdy).Nonempty) :
    ∃ A : Set V, Fam (Hs Γ A) ∧ Finite (MulAction.stabilizer Γ A) ∧
      (A.Infinite ∨ (A ∩ bdy).Nonempty) ∧ (Aᶜ.Infinite ∨ (Aᶜ ∩ bdy).Nonempty) := by
  obtain ⟨A, hA, h1, h2, hN⟩ := exists_nested_cut G hG (fun B => B.Infinite ∨ (B ∩ bdy).Nonempty)
    (fun B C hBC h => h.imp (·.mono hBC) (·.mono (Set.inter_subset_inter_left _ hBC)))
    (fun B C h => by
      rw [Set.infinite_union, Set.union_inter_distrib_right, Set.union_nonempty] at h
      tauto) (by simp) ⟨A, hA, h1, h2⟩
  have hne : ∀ B : Set V, B.Infinite ∨ (B ∩ bdy).Nonempty → B.Nonempty := fun B h =>
    h.elim (·.nonempty) (·.mono Set.inter_subset_left)
  replace hN : ∀ g : Γ, Nested A (g • A) := fun g =>
    hN ⟨MulAction.toPerm g, ⟨fun h => by simpa using hadj g⁻¹ _ _ h, hadj g _ _⟩⟩ fun B =>
      or_congr (Set.infinite_image_iff (MulAction.injective g).injOn)
        ⟨fun ⟨_, ⟨v, hv, e⟩, h⟩ => ⟨v, hv, by simpa [← e] using hbdy g⁻¹ _ h⟩,
          fun ⟨v, hv, h⟩ => ⟨_, ⟨v, hv, rfl⟩, hbdy g v h⟩⟩
  have hN' : ∀ g g' : Γ, Nested (g • A) (g' • A) := fun g g' => by
    rw [← mul_inv_cancel_left g g', mul_smul]
    simpa only [Nested, ← Set.smul_set_compl, Set.smul_set_subset_smul_set_iff] using hN (g⁻¹ * g')
  have hfl := fun x y => finite_translates (x := x) (y := y) hadj hfree hedge hA
  refine ⟨A, ⟨?_, ?_, ?_, fun u v => ?_⟩, ?_, h1, h2⟩
  · rintro K ⟨g, rfl | rfl⟩
    exacts [⟨g, .inr Set.smul_set_compl.symm⟩, ⟨g, .inl (by simp [Set.smul_set_compl])⟩]
  · rintro K ⟨g, rfl | rfl⟩
    exacts [(hne _ h1).smul_set, (hne _ h2).smul_set]
  · rintro K ⟨g, rfl | rfl⟩ L ⟨g', rfl | rfl⟩ <;> rcases hN' g g' with h | h | h | h <;>
      simp only [Set.smul_set_compl, compl_compl, h, true_or, or_true]
  · obtain ⟨w⟩ := hG.preconnected u v
    refine ((show {d | d ∈ w.darts}.Finite from List.finite_toSet _).biUnion fun d _ =>
      ((hfl _ _ d.adj).image (· • A)).union ((hfl _ _ d.adj).image (· • Aᶜ))).subset ?_
    rintro K ⟨⟨g, hK⟩, hu, hv⟩
    obtain ⟨d, hd, h3, h4⟩ := w.exists_boundary_dart K hu hv
    refine Set.mem_biUnion (x := d) hd ?_
    rcases hK with rfl | rfl
    · exact .inl ⟨g, .inl ⟨h3, h4⟩, rfl⟩
    · rw [Set.smul_set_compl] at h3 h4
      exact .inr ⟨g, .inr ⟨by simpa using h4, h3⟩, rfl⟩
  · obtain ⟨u, hu⟩ := hne _ h1
    obtain ⟨v, hv⟩ := hne _ h2
    obtain ⟨w⟩ := hG.preconnected u v
    obtain ⟨d, -, h3, h4⟩ := w.exists_boundary_dart A hu hv
    refine ((hfl _ _ d.adj).subset ?_).to_subtype
    rintro g (hg : g • A = A)
    exact .inl (by rw [hg]; exact ⟨h3, h4⟩)

end Final

end

namespace LCov

variable {S : Set Pt} {Γ : Type} [Group Γ] (C : LCov S Γ)

/-- Adjacent vertices of the cover. -/
private def Adj (x y : C.X) : Prop := ∃ i, C.N i x y ∨ C.N i y x

/-- `w` is a corner of the cube `v`. -/
private def Corner (v w : Pt) : Prop := ∀ i, w i = v i ∨ w i = v i + 1

/-- A lattice point in the closed complement: it is a corner of a cube not in `S`. -/
private def Bdry (S : Set Pt) (w : Pt) : Prop := ∃ v, Corner v w ∧ v ∉ S

/-- The lattice edge from `w` to `w + eₖ` lies in the closed complement. -/
private def BdryEdge (S : Set Pt) (w : Pt) (k : Fin 3) : Prop :=
  ∃ v, Corner v w ∧ Corner v (w + ev k) ∧ v ∉ S

/-- One step along a boundary component of the cover; a flag is a cube upstairs with a corner. -/
private def BStep (a b : C.X × Pt) : Prop :=
  (a.2 = b.2 ∧ C.Adj a.1 b.1) ∨ (a.1 = b.1 ∧
    ∃ k, (b.2 = a.2 + ev k ∧ BdryEdge S a.2 k) ∨ (a.2 = b.2 + ev k ∧ BdryEdge S b.2 k))

/-- Flags in the same boundary component of the cover. -/
private def SameB (a b : C.X × Pt) : Prop :=
  Relation.ReflTransGen (fun a b => C.BStep a b ∧ Corner (C.pr a.1) a.2 ∧ Bdry S a.2 ∧
    Corner (C.pr b.1) b.2 ∧ Bdry S b.2) a b

/-- The four cubes upstairs around a lattice edge in direction `k`: `x` is the least one. -/
private def Around (k : Fin 3) (x : C.X) (q : Fin 2 → Fin 2 → C.X) : Prop :=
  q 0 0 = x ∧ C.N (k + 1) (q 0 0) (q 1 0) ∧ C.N (k + 2) (q 0 0) (q 0 1) ∧
    C.N (k + 1) (q 0 1) (q 1 1) ∧ C.N (k + 2) (q 1 0) (q 1 1)

/-- Two-chains of the dual complex: `z k x` belongs to the square at `x` orthogonal to `eₖ`. -/
private def IsChain₂ {p : ℕ} (z : Fin 3 → C.X → ZMod p) : Prop :=
  (∀ k, {x | z k x ≠ 0}.Finite) ∧ ∀ k x, z k x ≠ 0 → ∃ q, C.Around k x q

open Classical in
/-- Value at the predecessor in direction `i`, or zero. -/
private noncomputable def prev {p : ℕ} (i : Fin 3) (f : C.X → ZMod p) (y : C.X) : ZMod p :=
  if h : ∃ x, C.N i x y then f h.choose else 0

/-- The boundary of a two-chain vanishes at every edge `x — x + eᵢ`. -/
private def Closed₂ {p : ℕ} (z : Fin 3 → C.X → ZMod p) : Prop := ∀ i x y, C.N i x y →
  (z (i + 2) x - C.prev (i + 1) (z (i + 2)) x) - (z (i + 1) x - C.prev (i + 2) (z (i + 1)) x) = 0

/-- `z` is the boundary of a three-chain `c`; `c x` belongs to the `2 × 2 × 2` block at `x`. -/
private def Bounds {p : ℕ} (z : Fin 3 → C.X → ZMod p) : Prop :=
  ∃ c : C.X → ZMod p, {x | c x ≠ 0}.Finite ∧ (∀ x, c x ≠ 0 → ∀ v, Corner (C.pr x) v → v ∈ S) ∧
    ∀ k x, z k x = C.prev k c x - c x

/-- `f x w`, for corners `w` of the cubes `x`, does not depend on the cube and is constant along
boundary edges. -/
private def IsPot {A : Type} (f : C.X → Pt → A) : Prop :=
  (∀ x y w, C.Adj x y → Corner (C.pr x) w → Corner (C.pr y) w → f x w = f y w) ∧
    ∀ x w k, Corner (C.pr x) w → Corner (C.pr x) (w + ev k) → BdryEdge S w k →
      f x w = f x (w + ev k)

/-- The coboundary of `f` is `z`. -/
private def Cobounds {p : ℕ} (f : C.X → Pt → ZMod p) (z : Fin 3 → C.X → ZMod p) : Prop :=
  ∀ k x q, C.Around k x q →
    z k x = f x (C.pr x + ev (k + 1) + ev (k + 2) + ev k) - f x (C.pr x + ev (k + 1) + ev (k + 2))

alias lat_H1 := HilbertSmith3D.lat_H1

private theorem ev_ne {k j : Fin 3} (h : j ≠ k) : ev k j = 0 := by simp [ev, h]

private theorem corner_self (v : Pt) : Corner v v := fun _ => .inl rfl

private theorem bdry_of_edge {w : Pt} {k : Fin 3} (h : BdryEdge S w k)
    : Bdry S w ∧ Bdry S (w + ev k) :=
  let ⟨v, h1, h2, h3⟩ := h
  ⟨⟨v, h1, h3⟩, v, h2, h3⟩

private theorem ev_ite (k i : Fin 3) : ev k i = if i = k then 1 else 0 := Pi.single_apply k 1 i

private theorem add_one_app (a : Pt) (i : Fin 3) : (a + 1) i = a i + 1 := rfl

/-- Decides statements on corners, coordinate by coordinate. -/
local macro "corner" : tactic =>
  `(tactic| grind -ring -linarith [Corner, ev_ite, add_one_app, Pi.add_apply, Pi.sub_apply])

private theorem top_eq (a : Pt) (k : Fin 3) : a + ev (k + 1) + ev (k + 2) + ev k = a + 1 := by
  ext i; corner

private theorem top_eq' (a : Pt) : a + ev 0 + ev 1 + ev 2 = a + 1 := top_eq a 2

/-- `F w = F c` when `R` allows unit steps from `w` up to `c` and these do not change `F`. -/
private theorem climb {B : Type*} {c : Pt} {R : Pt → Prop} {F : Pt → B}
    (hR : ∀ w, R w → ∀ i, w i = c i ∨ w i + 1 = c i ∧ R (w + ev i))
    (hF : ∀ w i, R w → R (w + ev i) → F w = F (w + ev i)) {w : Pt} (hw : R w) : F w = F c := by
  by_cases h : w = c
  · rw [h]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h' := ((hR w hw i).resolve_left hi).2
  exact (hF w i hw h').trans (climb hR hF h')
termination_by (∑ i, (c i - w i)).toNat
decreasing_by
  have := hR w hw 0; have := hR w hw 1; have := hR w hw 2
  rw [Fin.sum_univ_three, Fin.sum_univ_three]; fin_cases i <;> simp [ev_ite] at * <;> omega

/-- `f` is constant on the corners of `v` when it is constant along its edges. -/
private theorem climb_top {B : Type*} {v : Pt} {F : Pt → B}
    (hF : ∀ w i, Corner v w → Corner v (w + ev i) → F w = F (w + ev i)) {w : Pt}
    (hw : Corner v w) : F w = F (v + 1) := climb (by corner) hF hw

private theorem corner_ev (v : Pt) (k : Fin 3) : Corner v (v + ev k) := by corner

private theorem adj_corner {x y : C.X} (h : C.Adj x y)
    : ∃ w, Corner (C.pr x) w ∧ Corner (C.pr y) w := by
  obtain ⟨i, h | h⟩ := h <;> have := C.N_pr _ _ _ h
  exacts [⟨_, this ▸ corner_ev _ i, corner_self _⟩,
    ⟨_, corner_self _, this ▸ corner_ev _ i⟩]

private theorem N_inj {i : Fin 3} {x y y' : C.X} (h : C.N i x y) (h' : C.N i x y') : y = y' :=
  (C.N_ex i x (by rw [← C.N_pr _ _ _ h]; exact C.pr_mem y)).unique h h'

private theorem N_inj' {i : Fin 3} {x x' y : C.X} (h : C.N i x y) (h' : C.N i x' y) : x = x' :=
  (C.N_ex' i y (by rw [C.N_pr _ _ _ h, add_sub_cancel_right]; exact C.pr_mem x)).unique h h'

private theorem exists_around (k : Fin 3) (x : C.X) (h1 : C.pr x + ev (k + 1) ∈ S)
    (h2 : C.pr x + ev (k + 2) ∈ S) (h3 : C.pr x + ev (k + 1) + ev (k + 2) ∈ S) :
    ∃ q, C.Around k x q := by
  obtain ⟨y, hy, -⟩ := C.N_ex _ x h1
  obtain ⟨u, hu, -⟩ := C.N_ex _ x h2
  obtain ⟨w, hw, -⟩ := C.N_ex (k + 2) y (by rwa [C.N_pr _ _ _ hy])
  exact ⟨![![x, u], ![y, w]], rfl, hy, hu, C.sq (k + 1) (k + 2) x y u w (by simp) hy hu hw
    (by rwa [C.N_pr _ _ _ hu, add_right_comm]), hw⟩

/-- A function on the cover that transforms by `χ`. -/
private theorem exists_equivariant {A : Type} [AddCommGroup A] (χ : Γ → A)
    (hχm : ∀ g h, χ (g * h) = χ g + χ h) : ∃ φ : C.X → A, ∀ g x, φ (C.ρ g x) = χ g + φ x := by
  choose r hr using C.pr_surj
  choose γ hγ using fun x => C.trans (r _ (C.pr_mem x)) x (hr _ _)
  refine ⟨fun x => χ (γ x), fun g x => ?_⟩
  have h := hγ (C.ρ g x)
  simp only [C.pr_ρ] at h
  dsimp only
  rw [← hχm, ← inv_mul_eq_one.1 (C.free ((g * γ x)⁻¹ * γ (C.ρ g x)) (r _ (C.pr_mem x)) ?_)]
  simp [h, Equiv.symm_apply_eq, hγ]

/-- `t` is the sum of a function of the cube, constant along adjacent cubes, and a function of the
lattice point, constant along boundary edges. -/
private theorem flag_split {A : Type} [AddCommGroup A] (χ : Γ → A)
    (hχm : ∀ g h, χ (g * h) = χ g + χ h)
    (t : C.X → Pt → A) (ht : C.IsPot t)
    (hχ : ∀ g x w, Corner (C.pr x) w → Bdry S w → t (C.ρ g x) w = χ g + t x w) :
    ∃ (ψ : C.X → A) (n : Pt → A), (∀ w k, BdryEdge S w k → n w = n (w + ev k)) ∧
      (∀ x w, Corner (C.pr x) w → Bdry S w → t x w = ψ x + n w) ∧
        ∀ i x y, C.N i x y → ψ x = ψ y := by
  obtain ⟨φ, hφ⟩ := C.exists_equivariant χ hχm
  -- `u v w = t x w - φ x` for `x` over `v`
  have hu : ∀ v, ∃ u : Pt → A,
      (∀ x w, C.pr x = v → Corner v w → Bdry S w → u w = t x w - φ x) ∧ (v ∉ S → u = 0) ∧
        ∀ w k, Corner v w → Corner v (w + ev k) → BdryEdge S w k → u w = u (w + ev k) := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨x, rfl⟩ := C.pr_surj v hv
      refine ⟨fun w => t x w - φ x, fun y w hy h1 h2 => ?_, fun h => (h hv).elim,
        fun w k h1 h2 h => congrArg (· - φ x) (ht.2 _ _ _ h1 h2 h)⟩
      obtain ⟨g, rfl⟩ := C.trans _ _ hy.symm
      rw [hχ g x w h1 h2, hφ]; abel_nf
    · exact ⟨0, fun x _ hx => (hv (hx ▸ C.pr_mem x)).elim, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
  choose u hu1 hu0 hue using hu
  -- the cochain `d` lifts to the coboundary of `φ`, and is that of `-u` around boundary points
  have hd : ∀ i v, ∃ a, (∀ x y, C.pr x = v → C.N i x y → a = φ y - φ x) ∧
      ∀ w, Corner v w → Corner (v + ev i) w → Bdry S w → a = u v w - u (v + ev i) w := by
    intro i v
    by_cases h : v ∈ S ∧ v + ev i ∈ S
    · obtain ⟨x, rfl⟩ := C.pr_surj v h.1
      obtain ⟨y, hy, -⟩ := C.N_ex i x h.2
      refine ⟨φ y - φ x, fun x' y' h1 h2 => ?_, fun w h1 h2 hb => ?_⟩
      · obtain ⟨g, rfl⟩ := C.trans _ _ h1.symm
        rw [C.N_inj h2 (C.N_ρ i g x y hy), hφ, hφ]; abel
      · rw [← C.N_pr _ _ _ hy] at h2 ⊢
        rw [hu1 _ x w rfl h1 hb, hu1 _ y w rfl h2 hb, ht.1 x y w ⟨i, .inl hy⟩ h1 h2]; abel
    · refine ⟨u v (v + 1) - u (v + ev i) (v + 1), fun x y h1 h2 => (h ⟨h1 ▸ C.pr_mem x, ?_⟩).elim,
        fun w h1 h2 _ => (climb (R := fun w => Corner v w ∧ Corner (v + ev i) w)
          (F := fun w => u v w - u (v + ev i) w) (by corner) (fun w k a b => ?_) ⟨h1, h2⟩).symm⟩
      · rw [← h1, ← C.N_pr _ _ _ h2]; exact C.pr_mem y
      have hE : BdryEdge S w k := by
        by_cases hv : v ∈ S
        exacts [⟨_, a.2, b.2, fun h' => h ⟨hv, h'⟩⟩, ⟨_, a.1, b.1, hv⟩]
      simp only [hue v w k a.1 b.1 hE, hue _ w k a.2 b.2 hE]
  choose d hd1 hd2 using hd
  obtain ⟨H, hH⟩ := HilbertSmith3D.lat_H1 d fun i j v => by
    by_cases hij : i = j
    · rw [hij]
    have t0 : Corner v (v + 1) := fun _ => .inr rfl
    have t1 : ∀ i, Corner (v + ev i) (v + 1) := by corner
    have tij : Corner (v + ev i + ev j) (v + 1) := by corner
    have tji := add_right_comm v (ev i) (ev j) ▸ tij
    by_cases hb : Bdry S (v + 1)
    · rw [hd2 i v _ t0 (t1 i) hb, hd2 j v _ t0 (t1 j) hb, hd2 j _ _ (t1 i) tij hb,
        hd2 i _ _ (t1 j) tji hb, add_right_comm v (ev j) (ev i)]
      abel
    have hm : ∀ v', Corner v' (v + 1) → v' ∈ S := fun v' h => by_contra fun h' => hb ⟨v', h, h'⟩
    obtain ⟨x, rfl⟩ := C.pr_surj v (hm _ t0)
    obtain ⟨y, hy, -⟩ := C.N_ex i x (hm _ (t1 i))
    obtain ⟨z, hz, -⟩ := C.N_ex j x (hm _ (t1 j))
    have ey := C.N_pr _ _ _ hy
    have ez := C.N_pr _ _ _ hz
    obtain ⟨w, hw, -⟩ := C.N_ex j y (ey ▸ hm _ tij)
    rw [hd1 _ _ x y rfl hy, hd1 _ _ x z rfl hz, hd1 _ _ y w ey hw,
      hd1 _ _ z w ez (C.sq i j x y z w hij hy hz hw (ez ▸ hm _ tji))]
    abel
  -- the value at a boundary point
  have hn : ∀ v w, Corner v w → Bdry S w → u v w + H v = u w w + H w := fun v w h hb =>
    climb (R := fun v => Corner v w) (F := fun v => u v w + H v) (by corner) (fun v i h1 h2 => by
      have e := hd2 i v w h1 h2 hb
      rw [hH] at e
      linear_combination (norm := module) -e) h
  refine ⟨fun x => φ x - H (C.pr x), fun w => u w w + H w, ?_, fun x w h1 hb => ?_,
    fun i x y h => ?_⟩
  · rintro w k ⟨v, h1, h2, h3⟩
    simp only [← hn v _ h1 ⟨v, h1, h3⟩, ← hn v _ h2 ⟨v, h2, h3⟩, hu0 _ h3, Pi.zero_apply]
  · simp only [← hn _ w h1 hb, hu1 _ x w rfl h1 hb]; abel
  · have e := hd1 i _ x y rfl h
    rw [hH, ← C.N_pr _ _ _ h] at e
    linear_combination (norm := module) e

private theorem corner_ρ (g : Γ) {x : C.X} {w : Pt} (h : Corner (C.pr x) w)
    : Corner (C.pr (C.ρ g x)) w :=
  (C.pr_ρ g x).symm ▸ h

private theorem adj_ρ (g : Γ) {x y : C.X} (h : C.Adj x y) : C.Adj (C.ρ g x) (C.ρ g y) :=
  h.imp fun _ => .imp (C.N_ρ _ g _ _) (C.N_ρ _ g _ _)

/-- The coboundary formula holds at every cube. -/
private theorem cob_all {p : ℕ} {z : Fin 3 → C.X → ZMod p} (hz : C.IsChain₂ z)
    {f : C.X → Pt → ZMod p}
    (hf : C.IsPot f) (hfz : C.Cobounds f z) (k : Fin 3) (x : C.X) :
    z k x = f x (C.pr x + 1) - f x (C.pr x + ev (k + 1) + ev (k + 2)) := by
  by_cases h : ∃ q, C.Around k x q
  · rw [hfz k x _ h.choose_spec, top_eq]
  rw [by_contra fun h' => h (hz.2 k x h'), eq_comm, sub_eq_zero, eq_comm, ← top_eq _ k]
  refine hf.2 _ _ _ (by corner) (by corner) (by_contra fun hb => ?_)
  have hm : ∀ v, Corner v (C.pr x + ev (k + 1) + ev (k + 2)) →
      Corner v (C.pr x + ev (k + 1) + ev (k + 2) + ev k) → v ∈ S :=
    fun v h1 h2 => by_contra fun hv => hb ⟨v, h1, h2, hv⟩
  exact h (C.exists_around k x (hm _ (by corner) (by corner)) (hm _ (by corner) (by corner))
    (hm _ (by corner) (by corner)))

private theorem adj_finite {s : Set C.X} (hs : s.Finite)
    : {x | ∃ y ∈ s, x = y ∨ C.Adj x y}.Finite := by
  refine (hs.biUnion fun y _ => (Set.finite_singleton y).union (Set.finite_iUnion fun i =>
    (Set.Subsingleton.finite (s := {x | C.N i x y}) fun a ha b hb => C.N_inj' ha hb).union
    (Set.Subsingleton.finite (s := {x | C.N i y x}) fun a ha b hb => C.N_inj ha hb))).subset ?_
  rintro x ⟨y, hy, h⟩
  exact Set.mem_biUnion hy (by simpa [Adj] using h)

/-- Only finitely many cubes have an edge along which `f` changes. -/
private theorem nonconst_finite {p : ℕ} {z : Fin 3 → C.X → ZMod p} (hz : C.IsChain₂ z)
    {f : C.X → Pt → ZMod p} (hf : C.IsPot f) (hfz : C.Cobounds f z) :
    {x | ∃ w k, Corner (C.pr x) w ∧ Corner (C.pr x) (w + ev k) ∧
      f x w ≠ f x (w + ev k)}.Finite := by
  have down : ∀ x w k j, j ≠ k → Corner (C.pr x) w → Corner (C.pr x) (w + ev k) →
      f x w ≠ f x (w + ev k) → ∃ y, (x = y ∨ C.Adj x y) ∧ Corner (C.pr y) w ∧
        Corner (C.pr y) (w + ev k) ∧ f y w ≠ f y (w + ev k) ∧ w j = C.pr y j + 1 ∧
          ∀ l ≠ j, C.pr y l = C.pr x l := by
    intro x w k j hj h1 h2 hn
    by_cases h : w j = C.pr x j + 1
    · exact ⟨x, .inl rfl, h1, h2, hn, h, fun _ _ => rfl⟩
    obtain ⟨y, hy, -⟩ := C.N_ex' j x (by_contra fun h =>
      hn (hf.2 _ _ _ h1 h2 ⟨C.pr x - ev j, by corner, by corner, h⟩))
    have e := congrFun (C.N_pr _ _ _ hy)
    have ha : C.Adj x y := ⟨j, .inr hy⟩
    have g1 : Corner (C.pr y) w := by corner
    have g2 : Corner (C.pr y) (w + ev k) := by corner
    rw [hf.1 _ _ _ ha h1 g1, hf.1 _ _ _ ha h2 g2] at hn
    exact ⟨y, .inr ha, g1, g2, hn, by corner, by corner⟩
  refine (C.adj_finite (C.adj_finite (Set.finite_iUnion hz.1))).subset ?_
  rintro x ⟨w, k, h1, h2, hn⟩
  obtain ⟨y, a1, a2, a3, a4, a5, -⟩ := down x w k (k + 1) (by simp) h1 h2 hn
  obtain ⟨u, b1, b2, b3, b4, b5, b6⟩ := down y w k (k + 2) (by simp) a2 a3 a4
  have e : w = C.pr u + ev (k + 1) + ev (k + 2) := by
    replace b6 := b6 (k + 1) (by simp)
    clear * - a5 b2 b3 b5 b6
    ext j; corner
  refine ⟨y, ⟨u, Set.mem_iUnion.2 ⟨k, show z k u ≠ 0 from ?_⟩, b1⟩, a1⟩
  rwa [C.cob_all hz hf hfz, ← top_eq _ k, ← e, sub_ne_zero, ne_comm]

section

variable (E : C.X × Pt → C.X × Pt → Prop)

/-- Cubes upstairs and `E`-classes of boundary flags. -/
private abbrev GV := C.X ⊕ Quot fun a b : {a : C.X × Pt // Corner (C.pr a.1) a.2 ∧ Bdry S a.2} =>
    E a.1 b.1

variable {E}

/-- The class of a boundary flag. -/
private abbrev fl {x : C.X} {w : Pt} (h : Corner (C.pr x) w ∧ Bdry S w) : C.GV E :=
  .inr (Quot.mk _ ⟨(x, w), h⟩)

private theorem fl_eq {x y : C.X} {w w' : Pt} (h : Corner (C.pr x) w ∧ Bdry S w)
    (h' : Corner (C.pr y) w' ∧ Bdry S w') (e : E (x, w) (y, w')) : (C.fl h : C.GV E) = C.fl h' :=
  congrArg Sum.inr (Quot.sound e)

variable (E) in
/-- Adjacent cubes are joined, and every cube is joined to its boundary flags. -/
private def GG : SimpleGraph (C.GV E) where
  Adj
    | .inl x, .inl y => C.Adj x y
    | .inl x, .inr q | .inr q, .inl x => ∃ w, ∃ h : Corner (C.pr x) w ∧ Bdry S w, .inr q = C.fl h
    | _, _ => False
  symm := ⟨fun
    | .inl _, .inl _, h => h.imp fun _ => .symm
    | .inl _, .inr _, h | .inr _, .inl _, h => h⟩
  loopless := ⟨fun
    | .inl _, ⟨i, h⟩ => by simpa [ev] using congrFun (C.N_pr _ _ _ (or_self_iff.1 h)) i⟩

private theorem gg_finite (x : C.X) : {v | (C.GG E).Adj v (.inl x)}.Finite := by
  have : Finite {w // Corner (C.pr x) w} := (Set.Finite.pi' fun i =>
    Set.toFinite {C.pr x i, C.pr x i + 1}).to_subtype
  have : Finite {w // Corner (C.pr x) w ∧ Bdry S w} :=
    .of_injective _ (Subtype.impEmbedding _ _ fun _ h => h.1).2
  refine (((C.adj_finite (Set.finite_singleton x)).image .inl).union (Set.finite_range
    fun w : {w // Corner (C.pr x) w ∧ Bdry S w} => C.fl w.2)).subset ?_
  rintro (y | q) h
  · exact .inl ⟨y, ⟨x, rfl, .inr h⟩, rfl⟩
  · obtain ⟨w, h, e⟩ := h
    exact .inr ⟨⟨w, h⟩, e.symm⟩

/-- The action on the graph. -/
@[instance_reducible]
private def gact (hE : ∀ g a b, E a b → E (C.ρ g a.1, a.2) (C.ρ g b.1, b.2))
    : MulAction Γ (C.GV E) where
  smul g := Sum.map (C.ρ g) (Quot.map (fun a => ⟨(C.ρ g a.1.1, a.1.2), C.corner_ρ g a.2.1, a.2.2⟩)
    fun _ _ => hE g _ _)
  one_smul := by rintro (x | ⟨⟨a⟩⟩) <;> simp [HSMul.hSMul, Quot.map]
  mul_smul g h := by rintro (x | ⟨⟨a⟩⟩) <;> simp [HSMul.hSMul, Quot.map]

end

/-- For a relation `E` on flags coarser than `SameB`: no cut has two big sides, so a function with
finite coboundary is constant up to finitely many blocks. -/
private theorem pot_const_gen {p : ℕ} [Fact p.Prime] (hS : S.Finite)
    (E : C.X × Pt → C.X × Pt → Prop) (_hE : Equivalence E)
    (hE_step : ∀ a b, C.BStep a b → Corner (C.pr a.1) a.2 → Bdry S a.2 → Corner (C.pr b.1) b.2 →
      Bdry S b.2 → E a b)
    (hEρ : ∀ g a b, E a b → E (C.ρ g a.1, a.2) (C.ρ g b.1, b.2))
    (hconn : ∀ x y : C.X, Relation.ReflTransGen (fun x y => C.Adj x y ∨ ∃ w w',
      Corner (C.pr x) w ∧ Bdry S w ∧ Corner (C.pr y) w' ∧ Bdry S w' ∧ E (x, w) (y, w')) x y)
    (hsub : ∀ J : Subgroup Γ, J ≠ ⊥ → ∃ χ : J →* Multiplicative (ZMod p), χ ≠ 1)
    (out : Pt → Prop) (_hout : ∀ w k, BdryEdge S w k → (out w ↔ out (w + ev k)))
    (htwo : ∀ f : Pt → ℤ, (∀ w k, BdryEdge S w k → f w = f (w + ev k)) →
      ∀ w w', Bdry S w → Bdry S w' → (out w ↔ out w') → f w = f w')
    (hE_out : ∀ a b, Bdry S a.2 → Bdry S b.2 → E a b → (out a.2 ↔ out b.2))
    (a : Γ → ℤ) (ha : ∀ g h, a (g * h) = a g + a h)
    (hirr : ¬ ∃ a₁ a₂ : Γ → ℤ, (∀ g h, a₁ (g * h) = a₁ g + a₁ h) ∧
      (∀ g h, a₂ (g * h) = a₂ g + a₂ h) ∧ (∀ g, a g = a₁ g + a₂ g) ∧
      (∀ g x w, Bdry S w → Corner (C.pr x) w → E (x, w) (C.ρ g x, w) → out w → a₁ g = 0) ∧
      (∀ g x w, Bdry S w → Corner (C.pr x) w → E (x, w) (C.ρ g x, w) → ¬ out w → a₂ g = 0))
    (z : Fin 3 → C.X → ZMod p) (hz : C.IsChain₂ z) (f : C.X → Pt → ZMod p) (hf : C.IsPot f)
    (hfE : ∀ a b, Corner (C.pr a.1) a.2 → Bdry S a.2 → Corner (C.pr b.1) b.2 → Bdry S b.2 → E a b →
      f a.1 a.2 = f b.1 b.2) (hfz : C.Cobounds f z) :
    ∃ K : ZMod p, {x | (∀ v, Corner (C.pr x) v → v ∈ S) ∧
        f x (C.pr x + ev 0 + ev 1 + ev 2) ≠ K}.Finite ∧
      ∀ x w, Corner (C.pr x) w → Bdry S w → f x w = K := by
  classical
  rcases isEmpty_or_nonempty C.X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, Set.toFinite _, fun x => hX.elim x⟩
  -- a boundary flag
  obtain ⟨x₁, w₁, h₁⟩ : ∃ x w, Corner (C.pr x) w ∧ Bdry S w := by
    obtain ⟨v, hv, hm⟩ := hS.exists_maximalFor (fun v => v 0) S ⟨_, C.pr_mem x₀⟩
    obtain ⟨x, rfl⟩ := C.pr_surj v hv
    exact ⟨x, C.pr x + ev 0, corner_ev _ _, _, corner_self _, fun h => by
      simpa [ev_ite] using hm h (by simp [ev_ite])⟩
  let _ := C.gact hEρ
  let A : Set (C.GV E) := {v | v.elim (fun x => ∀ w, Corner (C.pr x) w → f x w = f x₁ w₁)
    (Quot.lift (fun a => f a.1.1 a.1.2 = f x₁ w₁) fun a b h => by
      rw [hfE _ _ a.2.1 a.2.2 b.2.1 b.2.2 h])}
  have hcut : (cutEdges (C.GG E) A).Finite := by
    refine ((C.nonconst_finite hz hf hfz).biUnion fun x _ =>
      (C.gg_finite x).image fun v => s(v, .inl x)).subset ?_
    rintro _ ⟨u, v, hu, hv, h, rfl⟩
    obtain ⟨y, rfl, w, hw, e⟩ : ∃ y, v = .inl y ∧ ∃ w, Corner (C.pr y) w ∧ f y w = f x₁ w₁ := by
      rcases u, v with ⟨x | q, y | q'⟩
      · obtain ⟨w, h1, h2⟩ := C.adj_corner h
        exact ⟨y, rfl, w, h2, (hf.1 _ _ _ h h1 h2).symm.trans (hu w h1)⟩
      · obtain ⟨w, h', e⟩ := h
        cases e
        exact (hv (hu w h'.1)).elim
      · obtain ⟨w, h', e⟩ := h
        cases e
        exact ⟨y, rfl, w, h'.1, hu⟩
      · exact h.elim
    refine Set.mem_biUnion (x := y) (by_contra fun hn => hv fun w' hw' => ?_) ⟨u, h, rfl⟩
    have key := fun w i h h' => by_contra fun h'' => hn ⟨w, i, h, h', h''⟩
    rw [climb_top key hw', ← climb_top key hw, e]
  by_contra hK
  let b : C.GV E := C.fl h₁
  let bdy : Set (C.GV E) := Set.range .inr
  have key := exists_fam (Γ := Γ) (bdy := bdy)
    ?_ ?_ ?_ ?_ ?_ hcut (.inr ⟨b, rfl, _, rfl⟩) ?_
  · obtain ⟨A', hF, hQ, k1, k2⟩ := key
    refine tree_absurd (bdy := bdy) (out := Sum.elim (fun _ => False)
      (Quot.lift (fun a => out a.1.2) fun a b h => propext (hE_out _ _ a.2.2 b.2.2 h)))
      hF hQ ⟨b, _, rfl⟩ ?_ ?_ ?_ ?_ hsub a ha ?_ k1 k2
    · rintro g _ ⟨q, rfl⟩
      exact ⟨_, rfl⟩
    · choose s hs using C.pr_surj
      have := hS.to_subtype
      refine ⟨Set.range fun v : S => .inl (s v.1 v.2), Set.finite_range _, ?_⟩
      rintro (x | q) hv
      · obtain ⟨g, hg⟩ := C.trans x (s _ (C.pr_mem x)) (hs _ _).symm
        exact ⟨g, ⟨_, C.pr_mem x⟩, congrArg Sum.inl hg.symm⟩
      · exact (hv ⟨_, rfl⟩).elim
    · rintro g _ ⟨⟨a⟩, rfl⟩
      rfl
    · intro B _ χ t hχ ht
      let t' : C.X → Pt → B := fun x w =>
        if h : Corner (C.pr x) w ∧ Bdry S w then t (C.fl h) else 0
      have ht' : ∀ x w h, t' x w = t (C.fl h) := fun x w h => dite_eq_left h
      have hE : ∀ x y w w', Corner (C.pr x) w ∧ Bdry S w → Corner (C.pr y) w' ∧ Bdry S w' →
          E (x, w) (y, w') → t' x w = t' y w' := fun x y w w' h h' e => by
        rw [ht' _ _ h, ht' _ _ h', C.fl_eq h h' e]
      have hP : C.IsPot t' := by
        refine ⟨fun x y w h h1 h2 => ?_, fun x w k h1 h2 h => ?_⟩
        · by_cases hb : Bdry S w
          · exact hE _ _ _ _ ⟨h1, hb⟩ ⟨h2, hb⟩ (hE_step _ _ (.inl ⟨rfl, h⟩) h1 hb h2 hb)
          · simp [t', hb]
        · obtain ⟨a, b⟩ := bdry_of_edge h
          exact hE _ _ _ _ ⟨h1, a⟩ ⟨h2, b⟩ (hE_step _ _ (.inr ⟨rfl, k, .inl ⟨rfl, h⟩⟩) h1 a h2 b)
      obtain ⟨ψ, n, h1, h2, h3⟩ := C.flag_split χ hχ t' hP fun g x w h hb => by
        rw [ht' _ _ ⟨h, hb⟩, ht' _ _ ⟨C.corner_ρ g h, hb⟩]
        exact ht g (C.fl _) ⟨_, rfl⟩
      have hn : ∀ w w', Bdry S w → Bdry S w' → (out w ↔ out w') → n w' = n w := by
        intro w w' hw hw' h
        have := htwo (fun v => if n v = n w then 1 else 0) (fun v k hv => by simp only [h1 v k hv])
          w w' hw hw' h
        by_contra h'; simp [h'] at this
      have hψ : ∀ x y, ψ x = ψ y := fun x y => by
        induction hconn x y with
        | refl => rfl
        | tail _ h ih =>
          rw [ih]
          obtain ⟨i, h | h⟩ | ⟨w, w', a1, a2, b1, b2, e⟩ := h
          · exact h3 i _ _ h
          · exact (h3 i _ _ h).symm
          · have := hE _ _ _ _ ⟨a1, a2⟩ ⟨b1, b2⟩ e
            rw [h2 _ _ a1 a2, h2 _ _ b1 b2, hn w w' a2 b2 (hE_out _ _ a2 b2 e)] at this
            exact add_right_cancel this
      rintro _ ⟨⟨⟨x, w⟩, hx⟩, rfl⟩ _ ⟨⟨⟨y, w'⟩, hy⟩, rfl⟩ h
      change t (C.fl hx) = t (C.fl hy)
      rw [← ht', ← ht', h2 x w hx.1 hx.2, h2 y w' hy.1 hy.2, hψ x y, hn w w' hx.2 hy.2 h]
    · rintro ⟨a₁, a₂, h1, h2, h3, h4, h5⟩
      exact hirr ⟨a₁, a₂, h1, h2, h3,
        fun g x w hw hx e => h4 g (C.fl ⟨hx, hw⟩) ⟨_, rfl⟩ (C.fl_eq _ _ e).symm,
        fun g x w hw hx e => h5 g (C.fl ⟨hx, hw⟩) ⟨_, rfl⟩ (C.fl_eq _ _ e).symm⟩
  · rintro g (x | q) (y | q') h
    exacts [C.adj_ρ g h, h.imp fun _ ⟨_, e⟩ => ⟨_, congrArg (g • ·) e⟩,
      h.imp fun _ ⟨_, e⟩ => ⟨_, congrArg (g • ·) e⟩, h]
  · rintro g (x | q) hv h
    exacts [C.free g x (Sum.inl.inj h), (hv ⟨_, rfl⟩).elim]
  · rintro (x | q) (y | q') h
    exacts [.inl nofun, .inl nofun, .inr nofun, h.elim]
  · refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨.inl x₀, ?_⟩
    have hq : ∀ {x w} (h : Corner (C.pr x) w ∧ Bdry S w), (C.GG E).Reachable (.inl x) (C.fl h) :=
      fun {x w} h => SimpleGraph.Adj.reachable (G := C.GG E) ⟨w, h, rfl⟩
    have h : ∀ y, (C.GG E).Reachable (.inl x₀) (.inl y) := fun y => by
      induction hconn x₀ y with
      | refl => rfl
      | tail _ h ih =>
        obtain h | ⟨w, w', a1, a2, b1, b2, e⟩ := h
        · exact ih.trans (SimpleGraph.Adj.reachable (G := C.GG E) h)
        · exact ih.trans ((C.fl_eq ⟨a1, a2⟩ ⟨b1, b2⟩ e ▸ hq _).trans (hq _).symm)
    rintro (y | ⟨⟨a⟩⟩)
    exacts [h y, (h _).trans (hq a.2)]
  · rintro g _ ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  · by_contra key
    rw [not_or, Set.not_infinite] at key
    refine hK ⟨f x₁ w₁, (key.1.preimage Sum.inl_injective.injOn).subset fun x hx h => hx.2 ?_,
      fun x w hx hw => by_contra fun hne => key.2 ⟨C.fl ⟨hx, hw⟩, hne, _, rfl⟩⟩
    rw [top_eq']
    exact h _ fun _ => .inr rfl

/-! #### The relation `SameB` -/

private theorem sameB_symm {a b : C.X × Pt} (h : C.SameB a b) : C.SameB b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨h, h1, h2, h3, h4⟩ := h
    exact .head ⟨h.imp (fun ⟨e, i, h⟩ => ⟨e.symm, i, h.symm⟩) fun ⟨e, k, h⟩ => ⟨e.symm, k, h.symm⟩,
      h3, h4, h1, h2⟩ ih

private theorem sameB_ρ (g : Γ) (a b : C.X × Pt) (h : C.SameB a b) :
    C.SameB (C.ρ g a.1, a.2) (C.ρ g b.1, b.2) := by
  refine Relation.ReflTransGen.lift (fun a : C.X × Pt => (C.ρ g a.1, a.2)) ?_ _ _ h
  rintro a b ⟨h, h1, h2, h3, h4⟩
  exact ⟨h.imp (.imp_right (C.adj_ρ g)) (.imp_left (congrArg (C.ρ g))), C.corner_ρ g h1, h2,
    C.corner_ρ g h3, h4⟩

/-- A potential that is constant up to finitely many blocks gives a bounding three-chain. -/
private theorem bounds_of_pot {p : ℕ} (z : Fin 3 → C.X → ZMod p) (hz : C.IsChain₂ z)
    (f : C.X → Pt → ZMod p) (hf : C.IsPot f) (hfz : C.Cobounds f z) (K : ZMod p)
    (hfin : {x | (∀ v, Corner (C.pr x) v → v ∈ S) ∧
      f x (C.pr x + ev 0 + ev 1 + ev 2) ≠ K}.Finite)
    (hK : ∀ x w, Corner (C.pr x) w → Bdry S w → f x w = K) : C.Bounds z := by
  simp only [top_eq'] at hfin
  have ht : ∀ v : Pt, Corner v (v + 1) := fun _ _ => .inr rfl
  have hc : ∀ x, K - f x (C.pr x + 1) ≠ 0 → ∀ v, Corner (C.pr x) v → v ∈ S := fun x hx v hv => by
    by_contra h
    exact hx (sub_eq_zero.2 (hK x _ (ht _) ⟨v, by corner, h⟩).symm)
  refine ⟨fun x => K - f x (C.pr x + 1), hfin.subset fun x hx =>
    ⟨hc x hx, fun e => hx (sub_eq_zero.2 e.symm)⟩, hc, fun k x => ?_⟩
  have hw : Corner (C.pr x) (C.pr x + ev (k + 1) + ev (k + 2)) := by corner
  have e : ∀ v, C.pr x = v + ev k → C.pr x + ev (k + 1) + ev (k + 2) = v + 1 := fun v h => by
    rw [h, ← top_eq v k]; abel
  rw [C.cob_all hz hf hfz, prev]
  split_ifs with h
  · have e := e _ (C.N_pr _ _ _ h.choose_spec)
    rw [← hf.1 _ x _ ⟨k, .inl h.choose_spec⟩ (e ▸ ht _) hw, e]; ring
  · rw [hK x _ hw ⟨C.pr x - ev k, e _ (sub_add_cancel _ _).symm ▸ ht _, fun hS =>
      h (C.N_ex' k x hS).exists⟩]
    ring

end LCov

end

section

section

/-! ## Smith theory for a semisimplicial set with an automorphism of order `p` -/

variable {k E V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- A linear map is known on the basis. -/
private theorem supp_map {S : Set E} {W : Submodule k V} (L : (E →₀ k) →ₗ[k] V)
    (h : ∀ e ∈ S, L (.single e 1) ∈ W) {x} (hx : x ∈ Finsupp.supported k k S) : L x ∈ W := by
  rw [Finsupp.supported_eq_span_single] at hx
  exact (Submodule.span_le (p := W.comap L)).2 (by rintro _ ⟨e, he, rfl⟩; exact h e he) hx

private theorem single_mem (k) [CommRing k] {S : Set E} {e : E} {c : k} (h : e ∈ S) :
    .single e c ∈ Finsupp.supported k k S := Finsupp.single_mem_supported k c h

/-- Linear maps that agree on the basis are equal. -/
private theorem lin_ext {f g : (E →₀ k) →ₗ[k] V} (h : ∀ e, f (.single e 1) = g (.single e 1)) (x) :
    f x = g x := LinearMap.congr_fun (Finsupp.lhom_ext' fun e => LinearMap.ext_ring (h e)) x

/-- The action of a permutation on chains. -/
private noncomputable def act (k : Type*) [CommRing k] {E : Type*} (t : Equiv.Perm E) :
    (E →₀ k) →ₗ[k] (E →₀ k) := Finsupp.lmapDomain k k t

private theorem act_single (t : Equiv.Perm E) (e : E) (c : k)
    : act k t (.single e c) = .single (t e) c :=
  Finsupp.mapDomain_single

private theorem act_mul (s t : Equiv.Perm E) (x : E →₀ k) : act k (s * t) x = act k s (act k t x) :=
  Finsupp.mapDomain_comp (f := t)

private theorem act_pow (t : Equiv.Perm E) (j : ℕ) : act k (t ^ j) = act k t ^ j :=
  map_pow (⟨⟨act k, Finsupp.lmapDomain_id k k⟩, fun s t => LinearMap.ext (act_mul s t)⟩ :
    Equiv.Perm E →* Module.End k (E →₀ k)) t j

/-- Chains on the fixed points of a permutation. -/
private abbrev Fx (k : Type*) [CommRing k] (t : Equiv.Perm E) : Submodule k (E →₀ k) :=
  Finsupp.supported k k {e | t e = e}

private theorem act_Fx {s t : Equiv.Perm E} (h : Commute t s) {x} (hx : x ∈ Fx k t) :
    act k s x ∈ Fx k t := by
  refine supp_map _ (fun e he => ?_) hx
  rw [act_single]
  exact single_mem k ((DFunLike.congr_fun h.eq e).trans (congrArg s he))

private theorem act_fix {t : Equiv.Perm E} {x} (hx : x ∈ Fx k t) : act k t x = x :=
  (Finsupp.mapDomain_congr fun _ he => hx he).trans Finsupp.mapDomain_id

/-- The norm operator. -/
private noncomputable def nrm (p : ℕ) (k : Type*) [CommRing k] {E : Type*} (t : Equiv.Perm E) :
    Module.End k (E →₀ k) := ∑ i ∈ Finset.range p, act k t ^ i

variable {p : ℕ} [Fact p.Prime] (t : Equiv.Perm E)

/-- Up to fixed chains, `ker (t - 1) ⊆ im N` and `ker N ⊆ im (t - 1)`. -/
private theorem exact_moved {x : E →₀ k} (hx : x ∈ Fx k (t ^ p)) :
    (act k t x = x → ∃ y ∈ Fx k (t ^ p), x - nrm p k t y ∈ Fx k t) ∧
      (nrm p k t x = 0 → ∃ y ∈ Fx k (t ^ p), x - (act k t y - y) ∈ Fx k t) := by
  classical
  have hp := (Fact.out : p.Prime).pos
  let r : E → E := fun e => (Quotient.mk (Equiv.Perm.SameCycle.setoid t) e).out
  let q : Module.End k (E →₀ k) := Finsupp.linearCombination k fun e =>
    if r e = e then .single e 1 else 0
  have hq {x} (hx : x ∈ Fx k (t ^ p)) : q x ∈ Fx k (t ^ p) := supp_map q (fun e he => by
    simp only [q, Finsupp.linearCombination_single, one_smul]
    split_ifs
    exacts [single_mem k he, zero_mem _]) hx
  have ha (j) {x} (hx : x ∈ Fx k (t ^ p)) : (act k t ^ j) x ∈ Fx k (t ^ p) :=
    act_pow (k := k) t j ▸ act_Fx ((Commute.refl t).pow_pow p j) hx
  have key : x - ∑ j ∈ Finset.range p, (act k t ^ (j + 1)) (q ((act k t ^ (p - 1 - j)) x)) ∈
      Fx k t := by
    have := supp_map (W := Fx k t) (1 - ∑ j ∈ Finset.range p,
      act k t ^ (j + 1) * q * act k t ^ (p - 1 - j)) (fun e he => ?_) hx
    · simpa using this
    have h1 : ∀ j ∈ Finset.range p, (act k t ^ (j + 1) * q * act k t ^ (p - 1 - j)) (.single e 1) =
        if r e = (t ^ (p - 1 - j)) e then .single e 1 else 0 := fun j hj => by
      have h2 : r ((t ^ (p - 1 - j)) e) = r e :=
        congrArg Quotient.out (Quotient.sound (s := Equiv.Perm.SameCycle.setoid t)
          (Equiv.Perm.sameCycle_pow_left.2 (.refl t e)))
      simp only [mul_apply_eq_comp, ← act_pow, act_single, q, Finsupp.linearCombination_single,
        one_smul, h2]
      split_ifs
      · rw [act_single, ← Equiv.Perm.mul_apply, ← pow_add, show j + 1 + (p - 1 - j) = p by
          have := Finset.mem_range.1 hj; omega, he]
      · exact map_zero _
    rw [LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_congr rfl h1]
    by_cases hf : t e = e
    · refine sub_mem (single_mem k hf) (sum_mem fun j _ => ?_)
      split_ifs
      exacts [single_mem k hf, zero_mem _]
    obtain ⟨z, hz⟩ : t.SameCycle e (r e) :=
      (Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid t) e).symm
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (Nat.cast_ne_zero.2 hp.ne'))
    have hi' : i < p := by have := Int.emod_lt_of_pos z (Nat.cast_pos.2 hp); omega
    replace hz : r e = (t ^ i) e := by
      rw [← hz, ← Int.emod_add_mul_ediv z p, hi, zpow_add, zpow_mul, zpow_natCast, zpow_natCast,
        Equiv.Perm.mul_apply, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self he]
    have hm : Function.minimalPeriod t e = p :=
      Function.minimalPeriod_eq_prime (by rwa [Function.IsPeriodicPt, Equiv.Perm.iterate_eq_pow]) hf
    rw [Finset.sum_eq_single (p - 1 - i), hz, ite_eq_left (by congr; omega)]
    · simp
    · refine fun j hj hji => ite_eq_right fun h => hji ?_
      have := Finset.mem_range.1 hj
      have := Function.iterate_injOn_Iio_minimalPeriod (f := t) (x := e) (hm ▸ hi' :)
        (by rw [hm]; exact (by omega : p - 1 - j < p))
        (by simpa [Equiv.Perm.iterate_eq_pow, hz] using h)
      omega
    · exact fun h => absurd (Finset.mem_range.2 (by omega)) h
  refine ⟨fun h => ⟨act k t (q x), by simpa using ha 1 (hq hx), ?_⟩, fun h => ⟨∑ j ∈ Finset.range p,
    ∑ i ∈ Finset.range (j + 1), (act k t ^ i) (q ((act k t ^ (p - 1 - j)) x)),
    sum_mem fun j _ => sum_mem fun i _ => ha _ (hq (ha _ hx)), ?_⟩⟩
  · have h1 (j) : (act k t ^ j) x = x := by
      rw [pow_apply_eq_iterate]; exact Function.iterate_fixed h j
    simpa [h1, nrm, pow_succ] using key
  · convert key using 2
    have h1 (j z) : act k t (∑ i ∈ Finset.range j, (act k t ^ i) z) -
        ∑ i ∈ Finset.range j, (act k t ^ i) z = (act k t ^ j) z - z := by
      simpa [LinearMap.sum_apply] using LinearMap.congr_fun (mul_geom_sum (act k t) j) z
    rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => h1 _ _,
      Finset.sum_sub_distrib, ← map_sum,
      Finset.sum_range_reflect (fun j => (act k t ^ j) x), ← LinearMap.sum_apply]
    simp [show (∑ i ∈ Finset.range p, act k t ^ i) x = 0 from h]

end

/-- A semisimplicial set. -/
private structure Delta where
  E : ℕ → Type*
  face : ∀ n, Fin (n + 2) → E (n + 1) → E n
  face_face : ∀ n (i : Fin (n + 2)) (j : Fin (n + 2)) (s : E (n + 2)), i ≤ j →
    face n i (face (n + 1) j.succ s) = face n j (face (n + 1) i.castSucc s)

namespace Delta

/-- A map of semisimplicial sets. -/
private structure Hom (F K : Delta) where
  f : ∀ n, F.E n → K.E n
  f_face : ∀ n i s, f n (F.face n i s) = K.face n i (f (n + 1) s)

/-- An automorphism of a semisimplicial set. -/
private structure Aut' (K : Delta) where
  u : ∀ n, Equiv.Perm (K.E n)
  u_face : ∀ n i s, u n (K.face n i s) = K.face n i (u (n + 1) s)

section

variable (K : Delta) (k : Type*) [CommRing k]

/-- The simplicial boundary. -/
private noncomputable def bdry (n : ℕ) : (K.E (n + 1) →₀ k) →ₗ[k] (K.E n →₀ k) :=
  ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) • Finsupp.lmapDomain k k (K.face n i)

private theorem bdry_single (n : ℕ) (s : K.E (n + 1)) : K.bdry k n (Finsupp.single s 1) =
    ∑ i : Fin (n + 2), Finsupp.single (K.face n i s) ((-1 : k) ^ (i : ℕ)) := by
  simp [bdry, LinearMap.sum_apply, Finsupp.mapDomain_single]

private theorem bdry_bdry (n : ℕ) (x : K.E (n + 2) →₀ k) : K.bdry k n (K.bdry k (n + 1) x) = 0 := by
  refine lin_ext (f := K.bdry k n ∘ₗ K.bdry k (n + 1)) (g := 0) (fun s => ?_) x
  have h1 (i : Fin (n + 3)) : K.bdry k n (.single (K.face (n + 1) i s) ((-1 : k) ^ (i : ℕ))) =
      ∑ j, .single (K.face n j (K.face (n + 1) i s)) ((-1 : k) ^ ((i : ℕ) + (j : ℕ))) := by
    rw [← mul_one (_ ^ _), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, bdry_single,
      Finset.smul_sum]
    simp [pow_add]
  rw [LinearMap.comp_apply, bdry_single, map_sum, Finset.sum_congr rfl fun i _ => h1 i,
    ← Finset.sum_product', LinearMap.zero_apply]
  -- pair `(j.succ, i)` with `(i.castSucc, j)` for `i ≤ j`
  refine Finset.sum_involution (fun a _ => if h : (a.2 : ℕ) < a.1 then
    (a.2.castSucc, ⟨a.1 - 1, by omega⟩) else (a.2.succ, ⟨a.1, by omega⟩)) ?_ ?_ (by simp) ?_
  · rintro ⟨i, j⟩ _
    dsimp only
    split_ifs with h
    · have := K.face_face n j ⟨i - 1, by omega⟩ s (by rw [Fin.le_def]; dsimp only; omega)
      rw [show Fin.succ ⟨i - 1, by omega⟩ = i from Fin.ext (by simp; omega)] at this
      rw [this, ← Finsupp.single_add, Finsupp.single_eq_zero]
      obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) = m + 1 := ⟨i - 1, by omega⟩
      simp [hm]; ring
    · have := K.face_face n ⟨i, by omega⟩ j s (by rw [Fin.le_def]; dsimp only; omega)
      rw [show Fin.castSucc ⟨i, by omega⟩ = i from rfl] at this
      rw [this, ← Finsupp.single_add, Finsupp.single_eq_zero, Fin.val_succ]
      ring
  · grind
  · grind

end

section

variable {F K : Delta} (k : Type*) [CommRing k] {p : ℕ} [Fact p.Prime]

/-- The induced map on chains. -/
private noncomputable def Hom.ch (g : Hom F K) (n : ℕ) : (F.E n →₀ k) →ₗ[k] (K.E n →₀ k) :=
  Finsupp.lmapDomain k k (g.f n)

private theorem Hom.ch_single (g : Hom F K) (n : ℕ) (s : F.E n) (c : k) :
    g.ch k n (Finsupp.single s c) = Finsupp.single (g.f n s) c := Finsupp.mapDomain_single

private theorem Hom.bdry_ch (g : Hom F K) (n : ℕ) (x : F.E (n + 1) →₀ k) :
    K.bdry k n (g.ch k (n + 1) x) = g.ch k n (F.bdry k n x) :=
  lin_ext (f := K.bdry k n ∘ₗ g.ch k (n + 1)) (g := g.ch k n ∘ₗ F.bdry k n)
    (fun s => by simp [ch_single, bdry_single, g.f_face]) x

private theorem Hom.ch_injective (g : Hom F K) (n : ℕ) (hg : Function.Injective (g.f n)) :
    Function.Injective (g.ch k n) := Finsupp.mapDomain_injective hg

private theorem Hom.exists_ch_eq (g : Hom F K) (n : ℕ) (S : Set (K.E n))
    (hS : S ⊆ Set.range (g.f n)) (x : K.E n →₀ k) (hx : x ∈ Finsupp.supported k k S) :
    ∃ y, g.ch k n y = x :=
  supp_map (W := (g.ch k n).range) .id
    (fun _ he => (hS he).elim fun r hr => ⟨.single r 1, hr ▸ g.ch_single k n r 1⟩) hx

variable (U : Aut' K)

private theorem Aut'.pow_face (n : ℕ) (j : Fin (n + 2)) (i : ℕ) (s : K.E (n + 1)) :
    (U.u n ^ i) (K.face n j s) = K.face n j ((U.u (n + 1) ^ i) s) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih, U.u_face]; rfl

/-- The fixed set of the `i`-th power of an automorphism. -/
private def Aut'.fix (U : Aut' K) (i : ℕ) : Delta where
  E n := {e : K.E n // (U.u n ^ i) e = e}
  face n j s := ⟨K.face n j s.1, by rw [U.pow_face, s.2]⟩
  face_face n i j s hij := Subtype.ext (K.face_face n i j s.1 hij)

private theorem Aut'.bdry_Fx (j n : ℕ) {x} (hx : x ∈ Fx k (U.u (n + 1) ^ j)) :
    K.bdry k n x ∈ Fx k (U.u n ^ j) :=
  supp_map _ (fun e he => by
    rw [bdry_single]
    exact sum_mem fun i _ => single_mem k ((U.pow_face n i j e).trans
      (congrArg _ he))) hx

private theorem Aut'.bdry_act (j n : ℕ) (x : K.E (n + 1) →₀ k) :
    K.bdry k n (act k (U.u (n + 1) ^ j) x) = act k (U.u n ^ j) (K.bdry k n x) :=
  Hom.bdry_ch k (F := K) ⟨fun n => U.u n ^ j, fun n i => U.pow_face n i j⟩ n x

variable {k}

/-- The formal properties of the pairs `(t - 1, N)` and `(N, t - 1)`. -/
private structure Ex (W F : ∀ n, Submodule k (K.E n →₀ k)) (A B : ∀ n, Module.End k (K.E n →₀ k)) :
    Prop where
  comm n x : K.bdry k n (A (n + 1) x) = A n (K.bdry k n x)
  mem n x : x ∈ W n → A n x ∈ W n
  zero n x : x ∈ W n → A n (B n x) = 0
  ker n x : x ∈ W n → A n x = 0 → ∃ y ∈ W n, x - B n y ∈ F n
  inter n y : A n y ∈ F n → A n y = 0

variable {W F : ∀ n, Submodule k (K.E n →₀ k)} {D : ℕ} (hD : ∀ n, D < n → IsEmpty (K.E n))
  (hW : ∀ n, ∀ x ∈ W (n + 1), K.bdry k n x ∈ W n) (hF : ∀ n, ∀ x ∈ F (n + 1), K.bdry k n x ∈ F n)
  (hac : ∀ n, ∀ x ∈ W (n + 3), K.bdry k (n + 2) x = 0 → ∃ y ∈ W (n + 4), K.bdry k (n + 3) y = x)
include hD hW hF hac

/-- The descending induction. -/
private theorem climb (m : ℕ) : ∀ n A B, D < n + 2 + m → Ex W F A B → Ex W F B A →
    ∀ c ∈ W (n + 2), ∀ c' ∈ W (n + 3), A (n + 2) c = K.bdry k (n + 2) c' →
      ∃ e ∈ W (n + 3), ∃ y ∈ W (n + 2), c - K.bdry k (n + 2) e - B (n + 2) y ∈ F (n + 2) := by
  induction m with
  | zero =>
    intro n A B hn _ _ c _ _ _ _
    have := hD _ hn
    exact ⟨0, zero_mem _, 0, zero_mem _, by simp [Subsingleton.elim c 0]⟩
  | succ m ih =>
    intro n A B hn h h' c hc c' hc' h0
    obtain ⟨c'', h1, h2⟩ := hac n _ (h'.mem _ _ hc') (by rw [h'.comm, ← h0, h'.zero _ _ hc])
    obtain ⟨e', -, y', hy, h3⟩ := ih (n + 1) B A (by omega) h' h c' hc' c'' h1 h2.symm
    replace h3 := hF _ _ h3
    rw [map_sub, map_sub, bdry_bdry, sub_zero, ← h0, h.comm, ← map_sub] at h3
    obtain ⟨y, hy', h4⟩ := h.ker _ _ (sub_mem hc (hW _ _ hy)) (h.inter _ _ h3)
    exact ⟨y', hy, y, hy', h4⟩

/-- One step of the Smith argument: a cycle with invariant class is a fixed cycle with invariant
class plus a boundary and a norm. -/
private theorem smith_step {A B u : ∀ n, Module.End k (K.E n →₀ k)} (h : Ex W F A B)
    (h' : Ex W F B A)
    (hu : ∀ n x, K.bdry k n (u (n + 1) x) = u n (K.bdry k n x)) (huW : ∀ n, ∀ x ∈ W n, u n x ∈ W n)
    (huF : ∀ n, ∀ x ∈ F n, u n x ∈ F n) (huB : ∀ n x, u n (B n x) = B n (u n x))
    (hA : ∀ n, ∀ x ∈ F n, A n x = 0) {c} (hc : c ∈ W 2) (hc0 : K.bdry k 1 c = 0)
    {c₁} (h1 : c₁ ∈ W 3) (h1' : A 2 c = K.bdry k 2 c₁)
    {c₂} (h2 : c₂ ∈ W 3) (h2' : u 2 c - c = K.bdry k 2 c₂) :
    ∃ f ∈ F 2, ∃ f' ∈ F 3, K.bdry k 1 f = 0 ∧ u 2 f - f = K.bdry k 2 f' ∧
      ∃ e y, c = K.bdry k 2 e + B 2 y + f := by
  obtain ⟨e, he, y, hy, hf⟩ := climb hD hW hF hac (D + 1) 0 A B (by omega) h h' c hc c₁ h1 h1'
  have h3 := hF _ _ hf
  rw [map_sub, map_sub, bdry_bdry, hc0, sub_self, zero_sub, h'.comm, ← map_neg] at h3
  set f := c - K.bdry k 2 e - B 2 y with hf'
  set w := c₂ - (u 3 e - e)
  have hw : K.bdry k 2 w = B 2 (u 2 y - y) + (u 2 f - f) := by
    simp only [w, hf', map_sub, hu, huB, ← h2']; abel
  have hw' : w ∈ W 3 := sub_mem h2 (sub_mem (huW _ _ he) he)
  have hy' := sub_mem (huW _ _ hy) hy
  have hff := sub_mem (huF _ _ hf) hf
  obtain ⟨w', h4, h5⟩ := hac 0 _ (h.mem _ _ hw') (by
    rw [h.comm, hw, map_add, h.zero _ _ hy', hA _ _ hff, add_zero])
  obtain ⟨e', -, y', -, hg⟩ :=
    climb hD hW hF hac (D + 1) 1 A B (by omega) h h' w hw' w' h4 h5.symm
  refine ⟨f, hf, _, hg, ?_, ?_, e, y, by rw [hf']; abel⟩
  · rw [hf', map_sub, map_sub, bdry_bdry, hc0, sub_self, zero_sub, h'.comm, ← map_neg,
      h'.inter _ _ h3]
  · have h6 := hF _ _ hg
    have h7 : K.bdry k 2 (w - K.bdry k 3 e' - B 3 y') =
        B 2 (u 2 y - y - K.bdry k 2 y') + (u 2 f - f) := by
      rw [map_sub, map_sub, bdry_bdry, hw, h'.comm, map_sub (B 2) _ (K.bdry k 2 y')]; abel
    rw [h7] at h6 ⊢
    rw [h'.inter _ _ ((Submodule.add_mem_iff_left _ hff).1 h6), zero_add]

omit hD hW hF hac in
private theorem ex_pair [CharP k p] (U : Aut' K) (q : ℕ) :
    let W n := Fx k (U.u n ^ (q * p))
    let F n := Fx k (U.u n ^ q)
    Ex W F (fun n => act k (U.u n ^ q) - 1) (fun n => nrm p k (U.u n ^ q)) ∧
      Ex W F (fun n => nrm p k (U.u n ^ q)) (fun n => act k (U.u n ^ q) - 1) := by
  intro W F
  have h0 {n x} (l : ℕ) (hx : x ∈ W n) : (act k (U.u n ^ q) ^ l) x ∈ W n := by
    rw [← act_pow, ← pow_mul]; exact act_Fx ((Commute.refl _).pow_pow _ _) hx
  have h1 {n x} (hx : x ∈ W n) : (act k (U.u n ^ q) ^ p) x = x := by
    rw [← act_pow, ← pow_mul]; exact act_fix hx
  have h2 {n x} (hx : x ∈ F n) (h : ∀ e, (U.u n ^ q) e = e → x e = 0) : x = 0 := by
    ext e
    by_cases he : (U.u n ^ q) e = e
    exacts [h e he, (Finsupp.mem_supported' _ _).1 hx e he]
  have h3 {n e} (he : (U.u n ^ q) e = e) (l : ℕ) (y : K.E n →₀ k) :
      (act k (U.u n ^ q) ^ l) y e = y e := by
    rw [← act_pow]
    conv_lhs => rw [← Equiv.Perm.pow_apply_eq_self_of_apply_eq_self he l]
    exact Finsupp.mapDomain_apply_of_injective (Equiv.injective _) y e
  have h4 n x (hx : x ∈ W n) := exact_moved (p := p) (k := k) (U.u n ^ q) (x := x)
    (by rwa [← pow_mul])
  simp only [← pow_mul] at h4
  refine ⟨⟨fun n x => ?_, fun n x hx => sub_mem (by simpa using h0 1 hx) hx, fun n x hx => ?_,
    fun n x hx h => (h4 n x hx).1 (sub_eq_zero.1 h), fun n y h => h2 h fun e he => ?_⟩,
    ⟨fun n x => ?_, fun n x hx => ?_, fun n x hx => ?_,
    fun n x hx h => (h4 n x hx).2 h, fun n y h => h2 h fun e he => ?_⟩⟩
  · simp [U.bdry_act k]
  · simpa [nrm, h1 hx] using LinearMap.congr_fun (mul_geom_sum (act k (U.u n ^ q)) p) x
  · simpa [sub_eq_zero] using h3 he 1 y
  · simp [nrm, LinearMap.sum_apply, ← act_pow, ← pow_mul, U.bdry_act k]
  · rw [nrm, LinearMap.sum_apply]; exact sum_mem fun l _ => h0 l hx
  · simpa [nrm, h1 hx] using LinearMap.congr_fun (geom_sum_mul (act k (U.u n ^ q)) p) x
  · simp [nrm, LinearMap.sum_apply, Finsupp.finsetSum_apply, h3 he]

omit hD hW hF hac in
/-- **Iterated Smith theory** for an automorphism of order `p ^ m`: a cycle in degree two with
invariant class has the same value under an invariant cocycle as some cycle on the fixed set. -/
private theorem smith_iterate (k : Type*) [CommRing k] [CharP k p] (U : Aut' K) (m : ℕ)
    (hm : ∀ n, U.u n ^ p ^ m = 1) (D : ℕ) (hD : ∀ n, D < n → IsEmpty (K.E n))
    (hac : ∀ i ≤ m, ∀ n (x : (U.fix (p ^ i)).E (n + 3) →₀ k),
      (U.fix (p ^ i)).bdry k (n + 2) x = 0 → ∃ y, (U.fix (p ^ i)).bdry k (n + 3) y = x)
    (φ : (K.E 2 →₀ k) →ₗ[k] k) (hφ : ∀ x, φ (K.bdry k 2 x) = 0)
    (hφU : ∀ x, φ (act k (U.u 2) x) = φ x) (c : K.E 2 →₀ k) (hc : K.bdry k 1 c = 0)
    (hU : ∃ c', act k (U.u 2) c - c = K.bdry k 2 c') :
    ∃ f : K.E 2 →₀ k, K.bdry k 1 f = 0 ∧ φ f = φ c ∧ ∀ e, f e ≠ 0 → U.u 2 e = e := by
  have hW (i) (hi : i ≤ m) (n) (x) (hx : x ∈ Fx k (U.u (n + 3) ^ p ^ i))
      (h0 : K.bdry k (n + 2) x = 0) :
      ∃ y ∈ Fx k (U.u (n + 4) ^ p ^ i), K.bdry k (n + 3) y = x := by
    let g : Hom (U.fix (p ^ i)) K := ⟨fun _ s => s.1, fun _ _ _ => rfl⟩
    obtain ⟨x, rfl⟩ := g.exists_ch_eq k _ _ (fun e he => ⟨⟨e, he⟩, rfl⟩) x hx
    obtain ⟨y, rfl⟩ := hac i hi n x (g.ch_injective k _ (fun _ _ => Subtype.ext)
      (by rw [← g.bdry_ch k, h0, map_zero]))
    exact ⟨g.ch k _ y, supp_map (S := Set.univ) _ (fun e _ => by
      rw [g.ch_single k]; exact single_mem k e.2) (by simp), g.bdry_ch k _ y⟩
  have hφ' (l : ℕ) (x) : φ (act k (U.u 2 ^ l) x) = φ x := by
    induction l with
    | zero => exact congrArg φ Finsupp.mapDomain_id
    | succ l ih => rw [pow_succ', act_mul, hφU, ih]
  have key : ∀ j i, i + j = m → ∃ g ∈ Fx k (U.u 2 ^ p ^ i), ∃ g' ∈ Fx k (U.u 3 ^ p ^ i),
      K.bdry k 1 g = 0 ∧ act k (U.u 2) g - g = K.bdry k 2 g' ∧ φ g = φ c := by
    intro j
    induction j with
    | zero =>
      rintro i rfl
      obtain ⟨c', hc'⟩ := hU
      have h1 n (e : K.E n) : (U.u n ^ p ^ i) e = e := by rw [← add_zero i, hm]; rfl
      exact ⟨c, fun e _ => h1 2 e, c', fun e _ => h1 3 e, hc, hc', rfl⟩
    | succ j ih =>
      intro i hi
      obtain ⟨g, hg, g', hg', h0, h1, h2⟩ := ih (i + 1) (by omega)
      obtain ⟨h3, h4⟩ := ex_pair (p := p) (k := k) U (p ^ i)
      have h5 (r) {n x} (hx : x ∈ Fx k (U.u n ^ r)) (l) : act k (U.u n ^ l) x ∈ Fx k (U.u n ^ r) :=
        act_Fx ((Commute.refl _).pow_pow _ _) hx
      obtain ⟨f, hf, f', hf', h6, h7, e, y, h8⟩ := smith_step hD (fun n _ => U.bdry_Fx k _ n)
        (fun n _ => U.bdry_Fx k _ n) (hW (i + 1) (by omega)) h3 h4 (u := fun n => act k (U.u n))
        (by simpa using U.bdry_act k 1) (fun n x hx => by simpa using h5 _ hx 1)
        (fun n x hx => by simpa using h5 _ hx 1) (fun n x => by simp only [nrm,
          LinearMap.sum_apply, map_sum, ← act_pow, ← pow_mul, ← act_mul, pow_mul_comm'])
        (fun n x hx => sub_eq_zero.2 (act_fix hx)) hg h0
        (c₁ := ∑ l ∈ Finset.range (p ^ i), act k (U.u 3 ^ l) g')
        (sum_mem fun l _ => h5 _ hg' l) (by
          simp only [map_sum, U.bdry_act k, ← h1]
          simpa [LinearMap.sum_apply, act_pow] using
            (LinearMap.congr_fun (geom_sum_mul (act k (U.u 2)) (p ^ i)) g).symm) hg' h1
      refine ⟨f, hf, f', hf', h6, h7, ?_⟩
      rw [← h2, h8, map_add, map_add, hφ, nrm, LinearMap.sum_apply, map_sum]
      simp [← act_pow, ← pow_mul, hφ']
  obtain ⟨g, hg, -, -, h0, -, h1⟩ := key m 0 (zero_add m)
  exact ⟨g, h0, h1, fun e he => by simpa using hg (Finsupp.mem_support_iff.2 he)⟩

end

end Delta

/-! ## Chains of posets as chains on lists -/

section

/-- Chains of the order complex of a poset: strictly increasing `(n+1)`-tuples. -/
private abbrev OCh (k : Type*) [CommRing k] (Q : Type*) [PartialOrder Q] (n : ℕ) :=
  (Fin (n + 1) ↪o Q) →₀ k

/-- The simplicial boundary. -/
private noncomputable def bd (k : Type*) [CommRing k] (Q : Type*) [PartialOrder Q] (n : ℕ) :
    OCh k Q (n + 1) →ₗ[k] OCh k Q n :=
  ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) •
    Finsupp.lmapDomain k k fun s => (Fin.succAboveOrderEmb i).trans s

/-- The order complex has the homology of a point with coefficients in `k`. -/
private def Acyc (k : Type*) [CommRing k] (Q : Type*) [PartialOrder Q] : Prop :=
  Nonempty Q ∧ (∀ x : OCh k Q 0, (x.sum fun _ c => c) = 0 → ∃ y, bd k Q 0 y = x) ∧
    ∀ n (x : OCh k Q (n + 1)), bd k Q n x = 0 → ∃ y, bd k Q (n + 1) y = x

section Abstract

variable {k V X : Type*} [CommRing k] [AddCommGroup V] [Module k V]

private def AC (C : Set X → Submodule k V) (D : V →ₗ[k] V) (N : Set X) : Prop :=
  ∀ x ∈ C N, D x = 0 → ∃ y ∈ C N, D y = x

private def ChRel (C : Set X → Submodule k V) (D : V →ₗ[k] V) (M U : Set X) : Prop :=
  ∀ x ∈ C M, D x ∈ C U → ∃ z ∈ C M, x - D z ∈ C U

variable {C : Set X → Submodule k V} {D : V →ₗ[k] V}

private theorem ac_of_rel (dd : ∀ x, D (D x) = 0) {M U : Set X} (h : ChRel C D M U)
    (hUM : C U ≤ C M) (hU : AC C D U) : AC C D M := by
  intro x hx hdx
  obtain ⟨z, hz, hxz⟩ := h x hx (by rw [hdx]; exact zero_mem _)
  obtain ⟨w, hw, hw'⟩ := hU _ hxz (by rw [map_sub, dd, hdx, sub_zero])
  exact ⟨w + z, add_mem (hUM hw) hz, by rw [map_add, hw', sub_add_cancel]⟩

private theorem ac_of_rel' (dd : ∀ x, D (D x) = 0) {M U : Set X} (h : ChRel C D M U)
    (hUM : C U ≤ C M) (hM : AC C D M) : AC C D U := by
  intro x hx hdx
  obtain ⟨y, hy, hyx⟩ := hM x (hUM hx) hdx
  obtain ⟨z, _, hz'⟩ := h y hy (by rwa [hyx])
  exact ⟨y - D z, hz', by rw [map_sub, dd, hyx, sub_zero]⟩

/-- Attaching a set of points with acyclic links, one point at a time. -/
private theorem rel_full [PartialOrder X] (dd : ∀ x, D (D x) = 0)
    (mono : ∀ A B : Set X, A ⊆ B → C A ≤ C B)
    (fin : ∀ (M : Set X), ∀ x ∈ C M, ∃ T : Finset X, (T : Set X) ⊆ M ∧ x ∈ C T)
    (att : ∀ (s : X) (N : Set X), s ∉ N → (∀ n ∈ N, ¬ n < s) → AC C D (N ∩ Set.Ioi s) →
      ChRel C D (insert s N) N) (M U : Set X) (hUM : U ⊆ M)
    (h2 : ∀ t ∈ M, t ∉ U → ∀ u ∈ U, ¬ u < t)
    (h3 : ∀ t ∈ M, t ∉ U → AC C D (U ∩ Set.Ioi t)) : ChRel C D M U := by
  classical
  suffices H : ∀ (T : Finset X) (U : Set X), (∀ t ∈ T, t ∉ U ∧ (∀ u ∈ U, ¬ u < t) ∧
      AC C D (U ∩ Set.Ioi t)) → ChRel C D (U ∪ T) U by
    intro x hx hdx
    obtain ⟨T, hT, hxT⟩ := fin M x hx
    obtain ⟨z, hz, h⟩ := H (T.filter (· ∉ U)) U (fun t ht => by
      obtain ⟨h, h'⟩ := Finset.mem_filter.1 ht
      exact ⟨h', h2 t (hT h) h', h3 t (hT h) h'⟩) x (mono _ _ (fun t ht => by
        by_cases h : t ∈ U <;> simp_all) hxT) hdx
    exact ⟨z, mono _ _ (Set.union_subset hUM fun t ht => hT (by simp_all)) hz, h⟩
  intro T
  induction T using Finset.strongInduction with | H T ih =>
  intro U h x hx hdx
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact ⟨0, zero_mem _, by simpa using hx⟩
  obtain ⟨s, hs, hmax⟩ := T.exists_maximal hT
  obtain ⟨h1, h2, h3⟩ := h s hs
  have e : insert s U ∪ (T.erase s : Finset X) = U ∪ T := by
    ext t; by_cases ht : t = s <;> simp_all
  have hs' := mono _ _ (Set.subset_insert s U)
  obtain ⟨z, hz, h4⟩ := ih _ (Finset.erase_ssubset hs) (insert s U) (fun t ht => by
    obtain ⟨hts, ht⟩ := Finset.mem_erase.1 ht
    obtain ⟨h5, h6, h7⟩ := h t ht
    refine ⟨by simp [hts, h5], ?_, ?_⟩
    · rintro u (hu | hu) hut
      exacts [(hu ▸ hut).not_ge (hmax ht (hu ▸ hut).le), h6 u hu hut]
    by_cases hst : t < s
    · rw [Set.insert_inter_of_mem hst]
      refine ac_of_rel dd (att s _ (fun h => h1 h.1) (fun n hn => h2 n hn.1) ?_)
        (mono _ _ (Set.subset_insert _ _)) h7
      rwa [Set.inter_assoc, Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hst.le)]
    · rwa [Set.insert_inter_of_notMem hst]) x (e ▸ hx) (hs' hdx)
  obtain ⟨z', hz', h5⟩ := att s U h1 h2 h3 _ h4 (by rwa [map_sub, dd, sub_zero])
  refine ⟨z + z', add_mem (e ▸ hz) (mono _ _ ?_ hz'), by rwa [map_add, ← sub_sub]⟩
  exact e ▸ Set.subset_union_left

end Abstract

section Lists

variable {k X : Type*} [CommRing k]

private noncomputable def dl (k : Type*) [CommRing k] {X : Type*} : List X → (List X →₀ k)
  | [] => 0
  | a :: l => Finsupp.single l 1 - Finsupp.lmapDomain k k (List.cons a) (dl k l)

private noncomputable def dd (k : Type*) [CommRing k] (X : Type*) :
    (List X →₀ k) →ₗ[k] (List X →₀ k) := Finsupp.linearCombination k (dl k)

private def CC (k : Type*) [CommRing k] {X : Type*} [PartialOrder X] (N : Set X) :
    Submodule k (List X →₀ k) :=
  Finsupp.supported k k {l : List X | l.Pairwise (· < ·) ∧ ∀ a ∈ l, a ∈ N}

private theorem dd_single (l : List X) (c : k) : dd k X (Finsupp.single l c) = c • dl k l := by
  simp [dd]

private theorem dd_cons (s : X) (u : List X →₀ k)
    : dd k X (Finsupp.lmapDomain k k (List.cons s) u) =
    u - Finsupp.lmapDomain k k (List.cons s) (dd k X u) :=
  lin_ext (f := dd k X ∘ₗ Finsupp.lmapDomain k k (List.cons s))
    (g := .id - Finsupp.lmapDomain k k (List.cons s) ∘ₗ dd k X) (fun l => by simp [dd, dl]) u

private theorem dd_dd (u : List X →₀ k) : dd k X (dd k X u) = 0 := by
  refine lin_ext (f := dd k X ∘ₗ dd k X) (g := 0) (fun l => ?_) u
  rw [LinearMap.comp_apply, dd_single, one_smul]
  induction l with
  | nil => simp [dl]
  | cons a l ih => rw [dl, map_sub, dd_single, dd_cons, show dd k X (dl k l) = 0 from ih]; simp

private theorem dl_snoc (s : X) (l : List X) : dl k (l ++ [s]) =
    Finsupp.lmapDomain k k (· ++ [s]) (dl k l) + Finsupp.single l ((-1 : k) ^ l.length) := by
  induction l with
  | nil => simp [dl]
  | cons a l ih =>
    have e (v : List X →₀ k) : Finsupp.mapDomain (List.cons a) (v.mapDomain (· ++ [s])) =
        (v.mapDomain (List.cons a)).mapDomain (· ++ [s]) := by
      simp only [← Finsupp.mapDomain_comp]; rfl
    simp only [List.cons_append, dl, ih, map_add, map_sub, Finsupp.lmapDomain_apply, e,
      Finsupp.mapDomain_single, List.length_cons, pow_succ, mul_neg_one, Finsupp.single_neg]
    abel

private theorem dl_mem (l : List X) :
    dl k l ∈ Finsupp.supported k k {l' | l'.Sublist l ∧ l'.length + 1 = l.length} := by
  induction l with
  | nil => exact zero_mem _
  | cons a l ih =>
    refine sub_mem (single_mem k (by simp)) (supp_map _ (fun l' h => ?_) ih)
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact single_mem k ⟨h.1.cons_cons a, by simpa using h.2⟩

private theorem dl_sub (l : List X) : dl k l ∈ Finsupp.supported k k {l' | l'.Sublist l} :=
  Finsupp.supported_mono (fun _ => And.left) (dl_mem l)

private theorem dl_len (l : List X) :
    dl k l ∈ Finsupp.supported k k {l' | l'.length + 1 = l.length} :=
  Finsupp.supported_mono (fun _ => And.right) (dl_mem l)

variable [PartialOrder X]

private theorem dd_mem (N : Set X) : ∀ u ∈ CC k N, dd k X u ∈ CC k N := fun _ =>
    supp_map _ fun l hl => by
  rw [dd_single, one_smul]
  refine Finsupp.supported_mono ?_ (dl_sub l)
  exact fun l' h => ⟨hl.1.sublist h, fun a ha => hl.2 a (h.subset ha)⟩

private theorem CC_mono (A B : Set X) (h : A ⊆ B) : CC k A ≤ CC k B :=
  Finsupp.supported_mono fun _ hl => ⟨hl.1, fun a ha => h (hl.2 a ha)⟩

private theorem CC_fin (M : Set X) (x : List X →₀ k) (hx : x ∈ CC k M) :
    ∃ T : Finset X, (T : Set X) ⊆ M ∧ x ∈ CC k (T : Set X) := by
  classical
  refine ⟨x.support.biUnion List.toFinset, fun a ha => ?_, fun l hl => ⟨(hx hl).1, fun a ha => ?_⟩⟩
  · obtain ⟨l, hl, hal⟩ := Finset.mem_biUnion.1 ha
    exact (hx hl).2 a (List.mem_toFinset.1 hal)
  · exact Finset.mem_biUnion.2 ⟨l, hl, List.mem_toFinset.2 ha⟩

/-- Attaching a point `s` at an end of the lists; `L` is its link. -/
private theorem att {s : X} {N L : Set X} (hs : s ∉ N) (hLN : L ⊆ N) (g : List X → List X)
    (hg : Function.Injective g) (hgs : ∀ l, s ∈ g l) (e : k) (he : e * e = 1) (ε : List X → k)
    (hJ : ∀ l, dl k (g l) = e • Finsupp.lmapDomain k k g (dl k l) + .single l (ε l))
    (hgl : ∀ l : List X, l.Pairwise (· < ·) ∧ (∀ a ∈ l, a ∈ L) →
      (g l).Pairwise (· < ·) ∧ ∀ a ∈ g l, a ∈ insert s N)
    (hlg : ∀ l : List X, l.Pairwise (· < ·) → (∀ a ∈ l, a ∈ insert s N) → s ∈ l →
      ∃ l', (l'.Pairwise (· < ·) ∧ ∀ a ∈ l', a ∈ L) ∧ g l' = l)
    (hL : AC (CC k) (dd k X) L) : ChRel (CC k) (dd k X) (insert s N) N := by
  intro x hx hdx
  set J := Finsupp.lmapDomain k k g
  replace hJ : ∀ u ∈ CC k L, dd k X (J u) - e • J (dd k X u) ∈ CC k N := fun u hu => by
    refine supp_map (dd k X ∘ₗ J - e • J ∘ₗ dd k X) (fun l hl => ?_) hu
    simp only [J, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, dd_single, hJ,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, one_smul, add_sub_cancel_left]
    exact single_mem k ⟨hl.1, fun a ha => hLN (hl.2 a ha)⟩
  obtain ⟨x1, h1, x0, h0, rfl⟩ : ∃ x1 ∈ CC k L, ∃ x0 ∈ CC k N, J x1 + x0 = x := by
    have := supp_map (W := (CC k L).map J ⊔ CC k N) .id (fun l hl => ?_) hx
    · simpa [Submodule.mem_sup] using this
    by_cases h : s ∈ l
    · obtain ⟨l', h', rfl⟩ := hlg l hl.1 hl.2 h
      exact Submodule.mem_sup_left
        ⟨.single l' 1, single_mem k h', Finsupp.mapDomain_single⟩
    · exact Submodule.mem_sup_right (single_mem k
        ⟨hl.1, fun a ha => (hl.2 a ha).resolve_left (by rintro rfl; exact h ha)⟩)
  have a1 : J (dd k X x1) ∈ CC k N := by
    have := (CC k N).smul_mem e (sub_mem (sub_mem hdx (dd_mem _ _ h0)) (hJ x1 h1))
    rwa [map_add, add_sub_cancel_right, sub_sub_cancel, smul_smul, he, one_smul] at this
  have a2 : dd k X x1 = 0 := by
    ext l
    exact (Finsupp.mapDomain_apply_of_injective hg _ l).symm.trans
      ((Finsupp.mem_supported' _ _).1 a1 (g l) fun h => hs (h.2 s (hgs l)))
  obtain ⟨w, hw, rfl⟩ := hL x1 h1 a2
  refine ⟨e • J w, (CC k _).smul_mem _ (supp_map J (fun l hl => ?_) hw), ?_⟩
  · rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact single_mem k (hgl l hl)
  · convert sub_mem h0 ((CC k N).smul_mem e (hJ w hw)) using 1
    rw [map_smul, smul_sub, smul_smul, he, one_smul]; abel

private theorem rel_up (M U : Set X) (hUM : U ⊆ M) (h2 : ∀ t ∈ M, t ∉ U → ∀ u ∈ U, ¬ u < t)
    (h3 : ∀ t ∈ M, t ∉ U → AC (CC k) (dd k X) (U ∩ Set.Ioi t)) : ChRel (CC k) (dd k X) M U := by
  refine rel_full dd_dd CC_mono CC_fin (fun s N hs hN => att hs Set.inter_subset_left (List.cons s)
    List.cons_injective (by simp) (-1) (by simp) 1 (fun l => ?_) (fun l hl => ?_)
    fun l h1 h2 h3 => ?_) M U hUM h2 h3
  · simp [dl, sub_eq_neg_add]
  · simp only [List.pairwise_cons]
    grind
  · cases l with grind [List.pairwise_cons]

private theorem rel_down (M U : Set X) (hUM : U ⊆ M) (h2 : ∀ t ∈ M, t ∉ U → ∀ u ∈ U, ¬ t < u)
    (h3 : ∀ t ∈ M, t ∉ U → AC (CC k) (dd k X) (U ∩ Set.Iio t)) : ChRel (CC k) (dd k X) M U := by
  have h (s : X) (N : Set X) (hs : s ∉ N) (hN : ∀ n ∈ N, ¬ s < n) :=
    att (k := k) (L := N ∩ Set.Iio s) hs Set.inter_subset_left (· ++ [s])
      (List.append_left_injective _) (by simp) 1 (by simp) _ (fun l => by simpa using dl_snoc s l)
      (fun l hl => ?_) fun l h1 h2 h3 => ?_
  · exact rel_full (X := Xᵒᵈ) (C := CC (X := X) k) (D := dd k X) (dd_dd (X := X)) (CC_mono (X := X))
      (CC_fin (X := X)) h M U hUM h2 h3
  · simp only [List.pairwise_append]
    grind
  · rcases l.eq_nil_or_concat with rfl | ⟨l, a, rfl⟩
    · simp at h3
    · rw [List.concat_eq_append] at *
      rw [List.pairwise_append] at h1
      obtain rfl : a = s := (h2 a (by simp)).resolve_right fun h =>
        hN a h (h1.2.2 s (by grind) a (by simp))
      exact ⟨l, by grind, rfl⟩

private theorem ac_cone (N : Set X) (m : X) (hm : m ∈ N) (h : ∀ n ∈ N, m ≤ n) :
    AC (CC k) (dd k X) N := by
  have h1 : AC (CC k) (dd k X) {m} := fun x hx h0 => by
    let c := Finsupp.linearCombination k fun l : List X =>
      (if l = [] then .single [m] 1 else 0 : List X →₀ k)
    have hl (l : List X) (h : l.Pairwise (· < ·) ∧ ∀ a ∈ l, a ∈ ({m} : Set X)) : l = [] ∨ l = [m] :=
      by rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp_all; grind
    refine ⟨c x, supp_map c (fun l _ => ?_) hx, ?_⟩
    · simp only [c, Finsupp.linearCombination_single, one_smul]
      split_ifs
      exacts [single_mem k (by simp), zero_mem _]
    · have := supp_map (W := ⊥) (dd k X ∘ₗ c + c ∘ₗ dd k X - .id) (fun l h => ?_) hx
      · simpa [h0, sub_eq_zero] using this
      · obtain rfl | rfl := hl l h <;> simp [c, dd_single, dl]
  refine ac_of_rel dd_dd (rel_down N {m} (by simpa) (fun t ht _ u hu => ?_) fun t ht htm => ?_)
    (CC_mono _ _ (by simpa)) h1
  · rw [hu]; exact (h t ht).not_gt
  · rwa [Set.inter_eq_left.2 (by simpa using lt_of_le_of_ne (h t ht) (Ne.symm htm))]

end Lists

section Transfer

variable {k X Y : Type*} [CommRing k]

private noncomputable def pr (k : Type*) [CommRing k] (X : Type*) (n : ℕ) :
    (List X →₀ k) →ₗ[k] (List X →₀ k) :=
  Finsupp.linearCombination k fun l => if l.length = n then Finsupp.single l 1 else 0

private theorem pr_single (n : ℕ) (l : List X) :
    pr k X n (Finsupp.single l 1) = if l.length = n then Finsupp.single l 1 else 0 := by
  simp [pr]

private theorem dd_pr (n : ℕ) (x : List X →₀ k)
    : dd k X (pr k X (n + 1) x) = pr k X n (dd k X x) := by
  refine lin_ext (f := dd k X ∘ₗ pr k X (n + 1)) (g := pr k X n ∘ₗ dd k X) (fun l => ?_) x
  have h := supp_map (W := ⊥) (pr k X n - if l.length = n + 1 then .id else 0) (fun l' h => ?_)
    (dl_len (k := k) l)
  · rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pr_single, dd_single, one_smul, h]
    split_ifs <;> simp [dd_single]
  · simp only [← show l'.length + 1 = l.length from h, add_left_inj]
    split_ifs with h <;> simp [pr_single, h]

private theorem sum_pr (x : List X →₀ k) : ∃ K, ∑ n ∈ Finset.range K, pr k X n x = x := by
  refine ⟨x.support.sup List.length + 1, ?_⟩
  conv_rhs => rw [← x.sum_single]
  simp only [pr, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp [Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hl)]

private theorem dl_ofFn (n : ℕ) (v : Fin (n + 1) → X) : dl k (List.ofFn v) = ∑ i : Fin (n + 1),
    (-1 : k) ^ (i : ℕ) • Finsupp.single (List.ofFn fun j => v (i.succAbove j)) (1 : k) := by
  induction n with
  | zero => simp [List.ofFn_succ, dl]
  | succ n ih =>
    rw [List.ofFn_succ, dl, ih, Fin.sum_univ_succ (n := n + 1), map_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [List.ofFn_succ, pow_succ]

variable [PartialOrder X] [PartialOrder Y] (f : Y ↪o X)

private noncomputable def Ph (k : Type*) [CommRing k] (f : Y ↪o X) (n : ℕ) :
    OCh k Y n →ₗ[k] (List X →₀ k) :=
  Finsupp.lmapDomain k k fun s => List.ofFn fun i => f (s i)

private theorem Ph_single (n : ℕ) (s : Fin (n + 1) ↪o Y) (c : k) :
    Ph k f n (Finsupp.single s c) = Finsupp.single (List.ofFn fun i => f (s i)) c :=
  Finsupp.mapDomain_single

private theorem Ph_inj (n : ℕ) : Function.Injective (Ph k f n) :=
  Finsupp.mapDomain_injective fun _ _ h =>
    DFunLike.ext _ _ fun i => f.injective (congrFun (List.ofFn_injective h) i)

private theorem Ph_mem (n : ℕ) (x : OCh k Y n) : Ph k f n x ∈ CC k (Set.range f) := by
  refine supp_map (S := .univ) _ (fun s _ => ?_) (by simp)
  rw [Ph_single]
  refine single_mem k ⟨List.pairwise_ofFn.2 fun i j h => f.lt_iff_lt.2 (s.lt_iff_lt.2 h), ?_⟩
  simp

private theorem dd_Ph (n : ℕ) (x : OCh k Y (n + 1)) :
    dd k X (Ph k f (n + 1) x) = Ph k f n (bd k Y n x) :=
  lin_ext (f := dd k X ∘ₗ Ph k f (n + 1)) (g := Ph k f n ∘ₗ bd k Y n)
    (fun s => by simp [Ph_single, dd_single, dl_ofFn, bd, -List.ofFn_succ]) x

private theorem dd_Ph0 (x : OCh k Y 0) :
    dd k X (Ph k f 0 x) = Finsupp.single [] (x.sum fun _ c => c) := by
  have := lin_ext (f := dd k X ∘ₗ Ph k f 0) (g := Finsupp.lsingle [] ∘ₗ
    Finsupp.linearCombination k fun _ => 1) (fun s => by simp [Ph_single, dd_single, dl]) x
  simpa [Finsupp.linearCombination_apply] using this

private theorem Ph_surj (n : ℕ) :
    ∀ x ∈ CC k (Set.range f), ∃ x', Ph k f n x' = pr k X (n + 1) x := fun x hx => by
  refine supp_map (W := (Ph k f n).range) (pr k X (n + 1)) ?_ hx
  rintro l ⟨h1, h2⟩
  rw [pr_single]
  split_ifs with h
  · obtain ⟨v, rfl⟩ : ∃ v : Fin (n + 1) → X, List.ofFn v = l :=
      ⟨fun i => l.get (i.cast h.symm), List.ext_getElem (by simp [h])
        (by intros; rw [List.getElem_ofFn]; rfl)⟩
    choose g hg using fun i => h2 (v i) ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)
    obtain rfl : f ∘ g = v := funext hg
    exact ⟨.single (.ofStrictMono g fun i j h => f.lt_iff_lt.1 (List.pairwise_ofFn.1 h1 h)) 1,
      Ph_single f _ _ _⟩
  · exact zero_mem _

private theorem pr_Ph (n : ℕ) (x : OCh k Y n) : pr k X (n + 1) (Ph k f n x) = Ph k f n x :=
  lin_ext (f := pr k X (n + 1) ∘ₗ Ph k f n) (fun s => by simp [Ph_single, pr_single]) x

private theorem ac_range_of_acyc (h : Acyc k Y) : AC (CC k) (dd k X) (Set.range f) := by
  obtain ⟨⟨q⟩, h0, hn⟩ := h
  intro x hx hdx
  suffices key : ∀ n, pr k X n x ∈ (CC k (Set.range f)).map (dd k X) by
    obtain ⟨K, hK⟩ := sum_pr x
    exact hK ▸ sum_mem fun n _ => key n
  have h1 n := dd_pr n x
  rw [hdx] at h1
  rintro (_ | _ | n)
  · refine supp_map (pr k X 0) (fun l _ => ?_) hx
    rw [pr_single]
    split_ifs with h
    · obtain rfl := List.length_eq_zero_iff.1 h
      exact ⟨.single [f q] 1, single_mem k (by simp), by simp [dd_single, dl]⟩
    · exact zero_mem _
  · obtain ⟨x', hx'⟩ := Ph_surj f 0 x hx
    specialize h1 0
    rw [← hx', dd_Ph0, map_zero, Finsupp.single_eq_zero] at h1
    obtain ⟨y, rfl⟩ := h0 x' h1
    exact ⟨_, Ph_mem f 1 y, by rw [dd_Ph]; exact hx'⟩
  · obtain ⟨x', hx'⟩ := Ph_surj f (n + 1) x hx
    specialize h1 (n + 1)
    rw [← hx', dd_Ph] at h1
    obtain ⟨y, rfl⟩ := hn n x' (Ph_inj f n (by simpa using h1))
    exact ⟨_, Ph_mem f _ y, by rw [dd_Ph]; exact hx'⟩

private theorem acyc_of_ac_range [Nontrivial k] (h : AC (CC k) (dd k X) (Set.range f))
    : Acyc k Y := by
  have key n (x : OCh k Y n) (hx : dd k X (Ph k f n x) = 0) : ∃ y, bd k Y n y = x := by
    obtain ⟨y, hy, hy'⟩ := h _ (Ph_mem f n x) hx
    obtain ⟨y', h'⟩ := Ph_surj f (n + 1) y hy
    exact ⟨y', Ph_inj f n (by rw [← dd_Ph, h', dd_pr, hy', pr_Ph])⟩
  refine ⟨?_, fun x hx => key 0 x (by simp [dd_Ph0, hx]),
    fun n x hx => key _ x (by rw [dd_Ph, hx, map_zero])⟩
  by_contra hne
  obtain ⟨y, hy, hy'⟩ := h (.single [] 1) (single_mem k (by simp)) (by simp [dd_single, dl])
  have := supp_map (W := ⊥) (dd k X) (fun l hl => ?_) hy
  · rw [Submodule.mem_bot, hy'] at this
    exact one_ne_zero (Finsupp.single_eq_zero.1 this)
  · cases l with
    | nil => simp [dd_single, dl]
    | cons a l => exact ((hl.2 a (by simp)).elim fun y _ => hne ⟨y⟩).elim

end Transfer

private theorem acyc_prod (k : Type*) [Field k] (P Q : Type*) [PartialOrder P] [PartialOrder Q]
    (hP : Acyc k P) (hQ : Acyc k Q) : Acyc k (P × Q) := by
  let R := P × WithTop Q
  let fP : P ↪o R := .ofMapLEIff (fun p => (p, ⊤)) (by simp [R])
  let fPQ : P × Q ↪o R := .ofMapLEIff (fun p => (p.1, (p.2 : WithTop Q))) (by simp [R, Prod.le_def])
  let fQ (p : P) : Q ↪o R := .ofMapLEIff (fun q => (p, (q : WithTop Q))) (by simp [R])
  have mk {a b : R} (h1 : a.1 ≤ b.1) (h2 : a.2 ≤ b.2) (h : b ≠ a) : a < b :=
    lt_of_le_of_ne ⟨h1, h2⟩ h.symm
  -- the cylinder is acyclic
  have h1 : AC (CC k) (dd k R) Set.univ := by
    refine ac_of_rel dd_dd (rel_up _ (Set.range fP) (Set.subset_univ _) ?_ fun t _ ht => ?_)
      (CC_mono _ _ (Set.subset_univ _)) (ac_range_of_acyc fP hP)
    · rintro t - ht _ ⟨p, rfl⟩ h
      exact ht ⟨t.1, Prod.ext rfl (top_le_iff.1 h.le.2).symm⟩
    · refine ac_cone _ (t.1, ⊤) ⟨⟨t.1, rfl⟩, mk le_rfl le_top fun h => ht ⟨t.1, h⟩⟩ ?_
      rintro _ ⟨⟨p, rfl⟩, (h : t < _)⟩
      exact ⟨h.le.1, le_rfl⟩
  -- the lower links are acyclic
  have h2 (p : P) : AC (CC k) (dd k R) (Set.range fPQ ∩ Set.Iio (p, ⊤)) := by
    have hsub : Set.range (fQ p) ⊆ Set.range fPQ ∩ Set.Iio (p, ⊤) := by
      rintro _ ⟨q, rfl⟩
      exact ⟨⟨(p, q), rfl⟩, mk le_rfl le_top fun h => WithTop.top_ne_coe (Prod.ext_iff.1 h).2⟩
    refine ac_of_rel dd_dd (rel_up _ _ hsub ?_ ?_) (CC_mono _ _ hsub) (ac_range_of_acyc (fQ p) hQ)
    · rintro _ ⟨⟨a, rfl⟩, (h : fPQ a < _)⟩ ht _ ⟨q, rfl⟩ h'
      exact ht ⟨a.2, Prod.ext (le_antisymm h'.le.1 h.le.1) rfl⟩
    · rintro _ ⟨⟨a, rfl⟩, (h : fPQ a < _)⟩ ht
      refine ac_cone _ (p, (a.2 : WithTop Q))
        ⟨⟨a.2, rfl⟩, mk h.le.1 le_rfl fun h => ht ⟨a.2, h⟩⟩ ?_
      rintro _ ⟨⟨q, rfl⟩, (h' : fPQ a < _)⟩
      exact ⟨le_rfl, h'.le.2⟩
  refine acyc_of_ac_range fPQ (ac_of_rel' dd_dd (rel_down .univ _ (Set.subset_univ _) ?_ ?_)
    (CC_mono _ _ (Set.subset_univ _)) h1)
  · rintro ⟨p, _ | q⟩ - ht _ ⟨a, rfl⟩ h
    exacts [WithTop.coe_ne_top (top_le_iff.1 h.le.2), ht ⟨(p, q), rfl⟩]
  · rintro ⟨p, _ | q⟩ - ht
    exacts [h2 p, absurd ⟨(p, q), rfl⟩ ht]

end

/-- An order automorphism acts on chains of the order complex. -/
private noncomputable def moveCh (k : Type*) [CommRing k] {Q : Type*} [PartialOrder Q] (g : Q ≃o Q)
    (n : ℕ) : OCh k Q n →ₗ[k] OCh k Q n :=
  Finsupp.lmapDomain k k fun s => s.trans g.toOrderEmbedding

/-- The kernel of the projection to `B`-coinvariants. -/
private noncomputable def coKer (k : Type*) [CommRing k] {Γ Q : Type*} [Group Γ] [PartialOrder Q]
    (ρ : Γ →* (Q ≃o Q)) (B : Subgroup Γ) (n : ℕ) : Submodule k (OCh k Q n) :=
  Submodule.span k {z | ∃ g ∈ B, ∃ s, z = moveCh k (ρ g) n s - s}

namespace Delta

section Equivariant

/-- A group acting on a semisimplicial set. -/
private structure GA (G : Type*) [Group G] (K : Delta) where
  r : ∀ n, G →* Equiv.Perm (K.E n)
  r_face : ∀ g n i s, r n g (K.face n i s) = K.face n i (r (n + 1) g s)

private def GA.Free {G : Type*} [Group G] {K : Delta} (R : GA G K) : Prop :=
  ∀ n g s, R.r n g s = s → g = 1

/-- The augmentation. -/
private noncomputable def aug (k : Type*) [CommRing k] (E : Type*) : (E →₀ k) →ₗ[k] k :=
  Finsupp.linearCombination k fun _ => 1

private theorem aug_single {k : Type*} [CommRing k] {E : Type*} (s : E) (c : k) :
    aug k E (Finsupp.single s c) = c := by simp [aug]

/-- The homology of a point. -/
private def KAcyc (k : Type*) [CommRing k] (K : Delta) : Prop :=
  Nonempty (K.E 0) ∧ (∀ x : K.E 0 →₀ k, aug k _ x = 0 → ∃ y, K.bdry k 0 y = x) ∧
    ∀ n (x : K.E (n + 1) →₀ k), K.bdry k n x = 0 → ∃ y, K.bdry k (n + 1) y = x

variable {k : Type*} [CommRing k] {G : Type*} [Group G] {K L : Delta}

private theorem aug_bdry (x : K.E 1 →₀ k) : aug k _ (K.bdry k 0 x) = 0 :=
  lin_ext (f := aug k _ ∘ₗ K.bdry k 0) (g := 0)
    (fun s => by simp [bdry_single, aug_single, Fin.sum_univ_two]) x

private theorem aug_act {E : Type*} (t : Equiv.Perm E) (x : E →₀ k)
    : aug k _ (act k t x) = aug k _ x :=
  lin_ext (f := aug k _ ∘ₗ act k t) (fun s => by simp [act_single, aug_single]) x

private theorem GA.bdry_act (R : GA G K) (g : G) (n : ℕ) (x : K.E (n + 1) →₀ k) :
    K.bdry k n (act k (R.r (n + 1) g) x) = act k (R.r n g) (K.bdry k n x) :=
  Hom.bdry_ch k (F := K) ⟨fun n => R.r n g, R.r_face g⟩ n x

/-- An equivariant map from a free set to the group. -/
private theorem exists_equivariant {E : Type*} (r : G →* Equiv.Perm E)
    (hr : ∀ g s, r g s = s → g = 1) : ∃ γ : E → G, ∀ g s, γ (r g s) = g * γ s := by
  let _ : MulAction G E := .compHom E r
  let o (s : E) : E := (Quotient.mk (MulAction.orbitRel G E) s).out
  have ho (s) : ∃ g, r g (o s) = s := Quotient.exact
    (s := MulAction.orbitRel G E) (Quotient.out_eq (Quotient.mk _ s)).symm
  choose γ hγ using ho
  refine ⟨γ, fun g s => (inv_mul_eq_one.1 (hr _ (o s) ?_)).symm⟩
  have h : o (r g s) = o s := congrArg Quotient.out (Quotient.sound
    (s := MulAction.orbitRel G E) ⟨g, rfl⟩)
  have h2 := hγ (r g s)
  rw [h] at h2
  rw [map_mul, Equiv.Perm.mul_apply, h2, map_inv, map_mul, Equiv.Perm.inv_eq_iff_eq,
    Equiv.Perm.mul_apply, hγ]

/-- Linear maps that agree on the basis are equal. -/
private theorem lext {E M : Type*} [AddCommGroup M] [Module k M] {f g : (E →₀ k) →ₗ[k] M}
    (h : ∀ s, f (Finsupp.single s 1) = g (Finsupp.single s 1)) (x : E →₀ k) : f x = g x :=
  LinearMap.congr_fun (Finsupp.lhom_ext' fun s => LinearMap.ext_ring (h s)) x

/-- Equivariance of a map on chains. -/
private def Eqv {E E' : Type*} (r : G →* Equiv.Perm E) (r' : G →* Equiv.Perm E')
    (f : (E →₀ k) →ₗ[k] (E' →₀ k)) : Prop := ∀ g x, f (act k (r g) x) = act k (r' g) (f x)

private theorem equivariant_lift {E E' N : Type*} [AddCommGroup N] [Module k N]
    {r : G →* Equiv.Perm E}
    (hr : ∀ g s, r g s = s → g = 1) (r' : G →* Equiv.Perm E') (σ : G → N →ₗ[k] N)
    {d : (E' →₀ k) →ₗ[k] N} (hd : ∀ g x, d (act k (r' g) x) = σ g (d x)) {φ : (E →₀ k) →ₗ[k] N}
    (hφ : ∀ g x, φ (act k (r g) x) = σ g (φ x)) (h : ∀ x, ∃ m, d m = φ x) :
    ∃ ψ : (E →₀ k) →ₗ[k] (E' →₀ k), Eqv r r' ψ ∧ ∀ x, d (ψ x) = φ x := by
  obtain ⟨γ, hγ⟩ := exists_equivariant r hr
  choose m hm using h
  let ψ := Finsupp.linearCombination k fun s => act k (r' (γ s)) (m (.single (r (γ s)⁻¹ s) 1))
  refine ⟨ψ, fun g => lext (f := ψ ∘ₗ act k (r g)) (g := act k (r' g) ∘ₗ ψ) fun s => ?_,
    lext (f := d ∘ₗ ψ) fun s => ?_⟩
  · simp only [ψ, LinearMap.comp_apply, act_single, Finsupp.linearCombination_single, one_smul, hγ,
      map_mul r', act_mul]
    congr 4; simp
  · simp [ψ, hd, hm, ← hφ, act_single]

/-- Equivariant solution of `D ∘ f = u - f ∘ ∂` on a free complex. -/
private theorem lift_all (R : GA G K) (hR : R.Free) {E : ℕ → Type*} (r : ∀ n, G →* Equiv.Perm (E n))
    (D : ∀ n, (E (n + 1) →₀ k) →ₗ[k] (E n →₀ k))
    (hD : ∀ n g x, D n (act k (r (n + 1) g) x) = act k (r n g) (D n x))
    (ex : ∀ n x, D n x = 0 → ∃ y, D (n + 1) y = x)
    (u : ∀ n, (K.E (n + 1) →₀ k) →ₗ[k] (E n →₀ k)) (hu : ∀ n, Eqv (R.r (n + 1)) (r n) (u n))
    (hub : ∀ n x, D n (u (n + 1) x) = u n (K.bdry k (n + 1) x))
    (f₀ : (K.E 0 →₀ k) →ₗ[k] (E 0 →₀ k)) (h₀ : Eqv (R.r 0) (r 0) f₀)
    (h₁ : ∀ x, ∃ y, D 0 y = u 0 x - f₀ (K.bdry k 0 x)) :
    ∃ f : ∀ n, (K.E n →₀ k) →ₗ[k] (E n →₀ k), f 0 = f₀ ∧ (∀ n, Eqv (R.r n) (r n) (f n)) ∧
      ∀ n x, D n (f (n + 1) x) = u n x - f n (K.bdry k n x) := by
  have step : ∀ n (f : {f : (K.E n →₀ k) →ₗ[k] (E n →₀ k) // Eqv (R.r n) (r n) f ∧
      ∀ x, ∃ y, D n y = u n x - f (K.bdry k n x)}),
      ∃ f' : {f : (K.E (n + 1) →₀ k) →ₗ[k] (E (n + 1) →₀ k) // Eqv (R.r (n + 1)) (r (n + 1)) f ∧
        ∀ x, ∃ y, D (n + 1) y = u (n + 1) x - f (K.bdry k (n + 1) x)},
        ∀ x, D n (f'.1 x) = u n x - f.1 (K.bdry k n x) := fun n f => by
    obtain ⟨ψ, h, h'⟩ := equivariant_lift (hR (n + 1)) (r (n + 1)) (fun g => act k (r n g)) (hD n)
      (φ := u n - f.1 ∘ₗ K.bdry k n)
      (fun g x => by simp [R.bdry_act, hu n g x, f.2.1 g]) f.2.2
    exact ⟨⟨ψ, h, fun x => ex n _ (by simp [h', hub, bdry_bdry])⟩, h'⟩
  choose s hs using step
  let F := fun n => Nat.rec (motive := fun n => {f : (K.E n →₀ k) →ₗ[k] (E n →₀ k) //
    Eqv (R.r n) (r n) f ∧ ∀ x, ∃ y, D n y = u n x - f (K.bdry k n x)}) ⟨f₀, h₀, h₁⟩ s n
  exact ⟨fun n => (F n).1, rfl, fun n => (F n).2.1, fun n => hs n (F n)⟩

/-- Equivariant chain maps over the augmentation. -/
private structure EMap (k : Type*) [CommRing k] (R : GA G K) (S : GA G L) where
  f : ∀ n, (K.E n →₀ k) →ₗ[k] (L.E n →₀ k)
  eqv : ∀ n, Eqv (R.r n) (S.r n) (f n)
  f_aug : ∀ x, aug k _ (f 0 x) = aug k _ x
  f_bd : ∀ n x, L.bdry k n (f (n + 1) x) = f n (K.bdry k n x)

variable {R : GA G K} {S : GA G L}

private theorem exists_EMap (hR : R.Free) (S : GA G L) (hL : KAcyc k L)
    : Nonempty (EMap k R S) := by
  obtain ⟨⟨q⟩, h0, h1⟩ := hL
  obtain ⟨f₀, hf, hf'⟩ := equivariant_lift (hR 0) (S.r 0) (fun _ => LinearMap.id)
    (fun g x => aug_act _ _) (fun g x => aug_act _ _)
    (fun x => ⟨.single q (aug k _ x), aug_single _ _⟩)
  obtain ⟨f, rfl, h, h'⟩ := lift_all R hR S.r (fun n => -L.bdry k n) (fun n g x => by
    simp [S.bdry_act]) (fun n x hx => by
      obtain ⟨y, hy⟩ := h1 n x (neg_eq_zero.1 hx)
      exact ⟨-y, by simp [hy]⟩) (fun _ => 0) (fun n g x => by simp) (by simp) f₀ hf (fun x => by
      obtain ⟨y, hy⟩ := h0 (f₀ (K.bdry k 0 x)) (by rw [hf', aug_bdry])
      exact ⟨y, by simp [hy]⟩)
  exact ⟨f, h, hf', fun n x => by simpa using h' n x⟩

private noncomputable def EMap.comp {M : Delta} {S' : GA G M} (g : EMap k S S') (f : EMap k R S) :
    EMap k R S' :=
  ⟨fun n => g.f n ∘ₗ f.f n, fun n a x => by simp [f.eqv n a, g.eqv n a],
    fun x => by simp [f.f_aug, g.f_aug], fun n x => by simp [f.f_bd, g.f_bd]⟩

/-- The kernel of the projection to coinvariants. -/
private noncomputable def GA.coK (k : Type*) [CommRing k] (R : GA G K) (n : ℕ) :
    Submodule k (K.E n →₀ k) :=
  Submodule.span k {z | ∃ g s, z = act k (R.r n g) s - s}

private theorem GA.act_sub_mem (R : GA G K) (n : ℕ) (g : G) (x : K.E n →₀ k) :
    act k (R.r n g) x - x ∈ R.coK k n := Submodule.subset_span ⟨g, x, rfl⟩

private theorem coK_le {n : ℕ} {P : Submodule k (K.E n →₀ k)} (h : ∀ g s, act k (R.r n g) s - s ∈ P)
    {x : K.E n →₀ k} (hx : x ∈ R.coK k n) : x ∈ P :=
  Submodule.span_le.2 (by rintro _ ⟨g, s, rfl⟩; exact h g s) hx

private theorem coK_ker {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ} (F : (K.E n →₀ k) →ₗ[k] M)
    (hF : ∀ g s, F (.single (R.r n g s) 1) = F (.single s 1)) {x : K.E n →₀ k}
    (hx : x ∈ R.coK k n) : F x = 0 :=
  coK_le (P := LinearMap.ker F) (fun g s => LinearMap.sub_mem_ker_iff.2 <|
    lext (f := F ∘ₗ act k (R.r n g)) (g := F) (fun s => by simp [act_single, hF]) s) hx

private theorem Eqv.coK {n m : ℕ} {f : (K.E n →₀ k) →ₗ[k] (L.E m →₀ k)} (hf : Eqv (R.r n) (S.r m) f)
    {x : K.E n →₀ k} (hx : x ∈ R.coK k n) : f x ∈ S.coK k m :=
  coK_le (P := (S.coK k m).comap f)
    (fun g s => by simpa [hf g s] using S.act_sub_mem m g (f s)) hx

/-- Equivariant chain maps to an acyclic complex agree on cycles modulo the group. -/
private theorem EMap.close (hR : R.Free) (hL : KAcyc k L) (f g : EMap k R S) (n : ℕ)
    {x : K.E (n + 1) →₀ k} (hx : K.bdry k n x ∈ R.coK k n) :
    ∃ y, f.f (n + 1) x - g.f (n + 1) x - L.bdry k (n + 1) y ∈ S.coK k (n + 1) := by
  obtain ⟨-, h0, h1⟩ := hL
  have hu : ∀ n, Eqv (R.r n) (S.r n) (f.f n - g.f n) := fun n a x => by
    simp [f.eqv n a x, g.eqv n a x]
  obtain ⟨h₀, hh, hh'⟩ := equivariant_lift (hR 0) (S.r 1) _ (fun a => S.bdry_act a 0) (hu 0)
    (fun x => h0 _ (by simp [f.f_aug, g.f_aug]))
  obtain ⟨h, rfl, hh, hb⟩ := lift_all R hR (fun n => S.r (n + 1)) (fun n => L.bdry k (n + 1))
    (fun n a => S.bdry_act a (n + 1)) (fun n => h1 (n + 1)) (fun n => f.f (n + 1) - g.f (n + 1))
    (fun n => hu (n + 1)) (fun n x => by simp [f.f_bd, g.f_bd]) h₀ hh
    (fun x => h1 0 _ (by simp [hh', f.f_bd, g.f_bd]))
  refine ⟨h (n + 1) x, ?_⟩
  simpa [hb] using (hh n).coK hx

/-- Vanishing of coinvariant homology in degree `n + 1` transfers between free acyclic complexes
for the same group. -/
private theorem coK_exact_of (hR : R.Free) (hK : KAcyc k K) (hS : S.Free) (hL : KAcyc k L) (n : ℕ)
    (h3 : ∀ x : L.E (n + 1) →₀ k, L.bdry k n x ∈ S.coK k n →
      ∃ y, x - L.bdry k (n + 1) y ∈ S.coK k (n + 1))
    (x : K.E (n + 1) →₀ k) (hx : K.bdry k n x ∈ R.coK k n) :
    ∃ y, x - K.bdry k (n + 1) y ∈ R.coK k (n + 1) := by
  obtain ⟨f⟩ := exists_EMap hR S hL
  obtain ⟨g⟩ := exists_EMap hS R hK
  obtain ⟨y, hy⟩ := h3 (f.f (n + 1) x) (by rw [f.f_bd]; exact (f.eqv n).coK hx)
  obtain ⟨z, hz⟩ := EMap.close hR hK ⟨fun n => LinearMap.id, fun _ _ _ => rfl, fun _ => rfl,
    fun _ _ => rfl⟩ (g.comp f) n hx
  refine ⟨g.f (n + 1 + 1) y + z, ?_⟩
  convert add_mem ((g.eqv _).coK hy) hz using 1
  simp only [map_sub, g.f_bd, map_add, EMap.comp, LinearMap.comp_apply, LinearMap.id_apply]
  abel

/-- A map of complexes whose fibres are the orbits is the projection to the coinvariants. -/
private theorem ker_ch (R : GA G K) (j : Hom K L) (n : ℕ)
    (h : ∀ s t, j.f n s = j.f n t ↔ ∃ g, R.r n g s = t) (x : K.E n →₀ k) :
    j.ch k n x = 0 ↔ x ∈ R.coK k n := by
  classical
  refine ⟨fun hx => ?_, coK_ker (j.ch k n) fun g s => by
    rw [Hom.ch_single, Hom.ch_single, (h s _).2 ⟨g, rfl⟩]⟩
  let F : (L.E n →₀ k) →ₗ[k] _ := Finsupp.linearCombination k fun e =>
    if h : ∃ s, j.f n s = e then (R.coK k n).mkQ (.single h.choose 1) else 0
  have hF : F (j.ch k n x) = (R.coK k n).mkQ x := lext (f := F ∘ₗ j.ch k n) (fun s => by
    have hs : ∃ t, j.f n t = j.f n s := ⟨s, rfl⟩
    obtain ⟨g, hg⟩ := (h _ _).1 hs.choose_spec
    have := R.act_sub_mem n g (.single hs.choose (1 : k))
    rw [act_single, hg] at this
    simpa [F, Hom.ch_single, hs] using ((Submodule.Quotient.eq _).2 this).symm) x
  rw [hx, map_zero] at hF
  exact (Submodule.Quotient.mk_eq_zero _).1 hF.symm

private def GA.rel (R : GA G K) (n : ℕ) : Setoid (K.E n) where
  r s t := ∃ g, R.r n g s = t
  iseqv := ⟨fun s => ⟨1, by simp⟩, fun ⟨g, h⟩ => ⟨g⁻¹, by simp [← h]⟩,
    fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by simp [← h', ← h]⟩⟩

/-- The quotient by a group action. -/
private def GA.quot (R : GA G K) : Delta where
  E n := Quotient (R.rel n)
  face n i := Quotient.map (K.face n i) fun s t ⟨g, h⟩ => ⟨g, by rw [R.r_face, h]⟩
  face_face n i j s hij := Quotient.inductionOn s fun s =>
    congrArg (Quotient.mk _) (K.face_face n i j s hij)

private def GA.pr (R : GA G K) : Hom K R.quot :=
    ⟨fun n s => Quotient.mk (R.rel n) s, fun _ _ _ => rfl⟩

private theorem GA.pr_surj (R : GA G K) (n : ℕ) : Function.Surjective (R.pr.ch k n) :=
  Finsupp.mapDomain_surjective (f := R.pr.f n) Quotient.mk_surjective

private theorem GA.pr_eq_zero (R : GA G K) (n : ℕ) (x : K.E n →₀ k) :
    R.pr.ch k n x = 0 ↔ x ∈ R.coK k n := ker_ch R R.pr n (fun _ _ => Quotient.eq) x

private theorem GA.desc (R : GA G K) {n : ℕ} {F : (K.E n →₀ k) →ₗ[k] k}
    (hF : ∀ x ∈ R.coK k n, F x = 0) :
    ∃ F' : (R.quot.E n →₀ k) →ₗ[k] k, ∀ x, F' (R.pr.ch k n x) = F x :=
  ⟨(LinearMap.ker (R.pr.ch k n)).liftQ F (fun x hx => hF x ((R.pr_eq_zero n x).1 hx)) ∘ₗ
    ((R.pr.ch k n).quotKerEquivOfSurjective (R.pr_surj n)).symm, fun x => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl⟩

end Equivariant

section Cup

variable {k : Type*} [CommRing k] {G : Type*} [Group G] {K L : Delta}

private theorem succAbove_comm (n : ℕ) (i j : Fin (n + 2)) (hij : i ≤ j) (x : Fin (n + 1)) :
    j.succ.succAbove (i.succAbove x) = i.castSucc.succAbove (j.succAbove x) := by
  rw [Fin.le_def] at hij
  ext
  simp only [Fin.succAbove]
  split_ifs <;> simp_all [Fin.lt_def] <;> omega

/-- All tuples of elements of `V`. -/
private abbrev full (V : Type*) : Delta where
  E n := Fin (n + 1) → V
  face _ i s := fun x => s (i.succAbove x)
  face_face n i j s hij := funext fun x => congrArg s (succAbove_comm n i j hij x)

/-- The order complex. -/
private abbrev ordD (Q : Type*) [PartialOrder Q] : Delta where
  E n := Fin (n + 1) ↪o Q
  face _ i s := (Fin.succAboveOrderEmb i).trans s
  face_face n i j s hij := by ext x; exact congrArg s (succAbove_comm n i j hij x)

private theorem full_acyc (V : Type*) [Nonempty V] : KAcyc k (full V) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  let co : ∀ n, ((full V).E n →₀ k) →ₗ[k] ((full V).E (n + 1) →₀ k) := fun n =>
    Finsupp.lmapDomain k k fun s => (Fin.cons v s : Fin (n + 2) → V)
  have hco : ∀ n (s : (full V).E n) (c : k), co n (.single s c) =
      .single (Fin.cons v s : Fin (n + 2) → V) c := fun n s c => Finsupp.mapDomain_single
  have e0 : ∀ n (s : (full V).E n), (full V).face n 0 (Fin.cons v s : Fin (n + 2) → V) = s :=
    fun n s => rfl
  have h0 := lext (f := (full V).bdry k 0 ∘ₗ co 0)
    (g := LinearMap.id - Finsupp.lsingle (fun _ => v) ∘ₗ aug k _) fun s => by
      have e1 : (full V).face 0 1 (Fin.cons v s : Fin 2 → V) = fun _ => v :=
        funext fun x => Fin.cases rfl (fun y => y.elim0) x
      rw [LinearMap.comp_apply, hco, bdry_single, Fin.sum_univ_two, e0, e1]
      simp [aug_single, sub_eq_add_neg]
  have h1 := fun n => lext (f := (full V).bdry k (n + 1) ∘ₗ co (n + 1))
    (g := LinearMap.id - co n ∘ₗ (full V).bdry k n) fun s => by
      have e1 : ∀ i : Fin (n + 2), (full V).face (n + 1) i.succ (Fin.cons v s : Fin (n + 3) → V) =
          (Fin.cons v ((full V).face n i s) : Fin (n + 2) → V) := fun i =>
        funext fun x => Fin.cases rfl (fun x => by simp [Fin.succ_succAbove_succ]) x
      rw [LinearMap.comp_apply, hco, bdry_single, Fin.sum_univ_succ, e0, LinearMap.sub_apply,
        LinearMap.comp_apply, bdry_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ => ?_)
      rw [e1, hco, Fin.val_succ, pow_succ, mul_neg_one, Finsupp.single_neg]
  exact ⟨⟨fun _ => v⟩, fun x hx => ⟨co 0 x, by simpa [hx] using h0 x⟩,
    fun n x hx => ⟨co (n + 1) x, by simpa [hx] using h1 n x⟩⟩

private theorem ordD_acyc {Q : Type*} [PartialOrder Q] (hQ : Acyc k Q) : KAcyc k (ordD Q) := by
  obtain ⟨⟨q⟩, h0, h1⟩ := hQ
  refine ⟨⟨OrderEmbedding.ofMapLEIff (fun _ => q) fun a b => by simp [show a = b by omega]⟩,
    fun x hx => h0 x ?_, h1⟩
  simpa [aug, Finsupp.linearCombination_apply] using hx

/-- The product of the differentials of the coordinates. -/
private noncomputable def cup₀ : ((full (k × k)).E 2 →₀ k) →ₗ[k] k :=
  Finsupp.linearCombination k fun s : Fin 3 → k × k => ((s 1).1 - (s 0).1) * ((s 2).2 - (s 1).2)

private theorem cup₀_bdry (x : (full (k × k)).E 3 →₀ k) : cup₀ ((full (k × k)).bdry k 2 x) = 0 :=
  lext (f := cup₀ ∘ₗ (full (k × k)).bdry k 2) (g := 0) (fun s => by
    rw [LinearMap.comp_apply, bdry_single, Fin.sum_univ_four]
    simp only [cup₀, map_add, Finsupp.linearCombination_single]
    change _ • (((s 2).1 - (s 1).1) * ((s 3).2 - (s 2).2)) +
      _ • (((s 2).1 - (s 0).1) * ((s 3).2 - (s 2).2)) +
      _ • (((s 1).1 - (s 0).1) * ((s 3).2 - (s 1).2)) +
      _ • (((s 1).1 - (s 0).1) * ((s 2).2 - (s 1).2)) = 0
    simp only [smul_eq_mul]
    norm_num [pow_succ]
    ring) x

/-- The action by translations. -/
private def trGA {V : Type*} [AddCommGroup V] (χ : G → V) (hχ : ∀ g h, χ (g * h) = χ g + χ h) :
    GA G (full V) where
  r n :=
    { toFun := fun g => Equiv.addLeft fun _ => χ g
      map_one' := by ext s x; simpa using hχ 1 1
      map_mul' := fun g h => by ext s x; simp [hχ, add_assoc] }
  r_face _ _ _ _ := rfl

variable {Y Q : Type*} [PartialOrder Y] [PartialOrder Q]

/-- Order automorphisms act on the order complex. -/
private def oAct (Y : Type*) [PartialOrder Y] (n : ℕ) : (Y ≃o Y) →* Equiv.Perm ((ordD Y).E n) where
  toFun τ := ⟨fun s : Fin (n + 1) ↪o Y => s.trans τ.toOrderEmbedding,
    fun s : Fin (n + 1) ↪o Y => s.trans τ.symm.toOrderEmbedding,
    fun s => by ext x; simp, fun s => by ext x; simp⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private def ordGA (θ : G →* (Y ≃o Y)) : GA G (ordD Y) :=
    ⟨fun n => (oAct Y n).comp θ, fun _ _ _ _ => rfl⟩

private theorem ordGA_free {θ : G →* (Y ≃o Y)} (hθ : ∀ g y, θ g y = y → g = 1) : (ordGA θ).Free :=
  fun n g (s : Fin (n + 1) ↪o Y) h => hθ g (s 0) (DFunLike.congr_fun (F := Fin (n + 1) ↪o Y) h 0)

/-- The chain map of an equivariant map. -/
private noncomputable def EMap.ofHom {R : GA G K} {S : GA G L} (j : Hom K L)
    (h : ∀ n g s, j.f n (R.r n g s) = S.r n g (j.f n s)) : EMap k R S where
  f := j.ch k
  eqv n g := lext (f := j.ch k n ∘ₗ act k (R.r n g)) (g := act k (S.r n g) ∘ₗ j.ch k n) fun s => by
    simp [act_single, Hom.ch_single, h]
  f_aug := lext (f := aug k _ ∘ₗ j.ch k 0) fun s => by simp [aug_single, Hom.ch_single]
  f_bd := j.bdry_ch k

/-- A map of vertices as a map of complexes. -/
private def vert {V : Type*} (w : Y → V) : Hom (ordD Y) (full V) :=
  ⟨fun n (s : Fin (n + 1) ↪o Y) x => w (s x), fun _ _ _ => rfl⟩

/-- The product of the coboundaries of the coordinates of `w`. -/
private noncomputable def cup (w : Y → k × k)
    : ((ordD Y).E 2 →₀ k) →ₗ[k] k := cup₀ ∘ₗ (vert w).ch k 2

private theorem cup_single (w : Y → k × k) (s : Fin 3 ↪o Y) (c : k) : cup w (.single s c) =
    c * (((w (s 1)).1 - (w (s 0)).1) * ((w (s 2)).2 - (w (s 1)).2)) := by
  rw [cup, LinearMap.comp_apply, Hom.ch_single, cup₀, Finsupp.linearCombination_single]; rfl

private theorem cup_bdry (w : Y → k × k) (x : (ordD Y).E 3 →₀ k)
    : cup w ((ordD Y).bdry k 2 x) = 0 := by
  rw [cup, LinearMap.comp_apply, ← Hom.bdry_ch, cup₀_bdry]

variable {θ : G →* (Y ≃o Y)} {ρ : G →* (Q ≃o Q)} {χ : G → k × k} {w : Y → k × k} {v : Q → k × k}

private theorem cup_coK (hw : ∀ g y, w (θ g y) = χ g + w y) {x : (ordD Y).E 2 →₀ k}
    (hx : x ∈ (ordGA θ).coK k 2) : cup w x = 0 := by
  refine coK_ker (cup w) (fun g (s : Fin 3 ↪o Y) => ?_) hx
  have : ∀ i, w ((ordGA θ).r 2 g s i) = χ g + w (s i) := fun i => hw g (s i)
  rw [cup_single, cup_single, this, this, this]
  simp

private theorem cup_null (hw : ∀ g y, w (θ g y) = χ g + w y) {x y z} {c : k}
    (h : x - c • y - (ordD Y).bdry k 2 z ∈ (ordGA θ).coK k 2) : cup w x = c * cup w y := by
  have := cup_coK hw h
  rwa [map_sub, map_sub, cup_bdry, map_smul, sub_zero, sub_eq_zero] at this

private theorem coK_comp {H : Type*} [Group H] (ψ : H →* G) {n : ℕ} {x : (ordD Y).E n →₀ k}
    (hx : x ∈ (ordGA (θ.comp ψ)).coK k n) : x ∈ (ordGA θ).coK k n :=
  coK_le (R := ordGA (θ.comp ψ)) (P := (ordGA θ).coK k n)
    (fun g s => (ordGA θ).act_sub_mem n (ψ g) s) hx

/-- Equivariant chain maps preserve the products on cycles modulo the group. -/
private theorem cup_map (hχ : ∀ g h, χ (g * h) = χ g + χ h) (hρ : ∀ g q, ρ g q = q → g = 1)
    (F : EMap k (ordGA ρ) (ordGA θ)) (hw : ∀ g y, w (θ g y) = χ g + w y)
    (hv : ∀ g q, v (ρ g q) = χ g + v q) {x : (ordD Q).E 2 →₀ k}
    (hx : (ordD Q).bdry k 1 x ∈ (ordGA ρ).coK k 1) : cup w (F.f 2 x) = cup v x := by
  let W : EMap k (ordGA θ) (trGA χ hχ) := .ofHom (vert w) fun n g s => funext fun i => hw g _
  let V : EMap k (ordGA ρ) (trGA χ hχ) := .ofHom (vert v) fun n g s => funext fun i => hv g _
  obtain ⟨y, hy⟩ := EMap.close (ordGA_free hρ) (full_acyc (k × k))
    (W.comp F) V 1 hx
  have := coK_ker cup₀ (fun g s => by simp [cup₀, trGA]) hy
  rw [map_sub, cup₀_bdry, sub_zero, map_sub, sub_eq_zero] at this
  exact this

end Cup

section Fixed

variable {k : Type*} [CommRing k] {A Y L : Type*} [Group A] [PartialOrder Y] [PartialOrder L]
  {θ : A →* (Y ≃o Y)} {T : MulAut A} {τ : Y ≃o Y}

/-- The automorphism of the orbit complex induced by a twisted-equivariant order automorphism. -/
private def quotAut (hτ : ∀ g, SemiconjBy τ (θ g) (θ (T g))) : Aut' (ordGA θ).quot where
  u n := Quotient.congr (oAct Y n τ) fun s t => by
    have h : ∀ g, oAct Y n (θ (T g)) (oAct Y n τ s) = oAct Y n τ (oAct Y n (θ g) s) := fun g => by
      rw [← Equiv.Perm.mul_apply, ← map_mul, ← (hτ g).eq, map_mul, Equiv.Perm.mul_apply]
    exact ⟨fun ⟨g, hg⟩ => ⟨T g, (h g).trans (congrArg _ hg)⟩, fun ⟨g, hg⟩ => ⟨T.symm g,
      (oAct Y n τ).injective ((h _).symm.trans (by rw [T.apply_symm_apply]; exact hg))⟩⟩
  u_face n i q := Quotient.inductionOn q fun _ => rfl

private theorem quotAut_pow (hτ : ∀ g, SemiconjBy τ (θ g) (θ (T g))) (n i : ℕ) (s : (ordD Y).E n) :
    ((quotAut hτ).u n ^ i) (Quotient.mk ((ordGA θ).rel n) s) =
      Quotient.mk ((ordGA θ).rel n) (oAct Y n (τ ^ i) s) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', map_mul]; exact congrArg ((quotAut hτ).u n) ih

/-- An integral cocycle has an invariant primitive. -/
private theorem exists_height (hθ : ∀ g y, θ g y = y → g = 1)
    (hτ : ∀ g, SemiconjBy τ (θ g) (θ (T g)))
    {N : ℕ} (hN : N ≠ 0) (hτN : τ ^ N = 1) {a : A → ℤ} (ha : ∀ g h, a (g * h) = a g + a h)
    (haT : ∀ g, a (T g) = a g) :
    ∃ h : Y → ℤ, (∀ g y, h (θ g y) = a g + h y) ∧ ∀ y, h (τ y) = h y := by
  obtain ⟨γ, hγ⟩ := exists_equivariant
    (MonoidHom.mk' (fun g => (θ g).toEquiv) fun g h => by ext; simp) hθ
  have hi : ∀ i g y, a (γ ((τ ^ i) (θ g y))) = a g + a (γ ((τ ^ i) y)) := by
    intro i
    induction i with
    | zero => exact fun g y => (congrArg a (hγ g y)).trans (ha _ _)
    | succ i ih =>
      intro g y
      rw [pow_succ, RelIso.mul_apply, ← RelIso.mul_apply τ, (hτ g).eq, RelIso.mul_apply, ih, haT]
      rfl
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  refine ⟨fun y => (∑ i ∈ Finset.range N, a (γ ((τ ^ i) y))) / N, fun g y => ?_, fun y => ?_⟩
  · simp [hi, Finset.sum_add_distrib, Int.mul_add_ediv_left _ _ hN']
  · have h := Finset.sum_range_succ' (fun i => a (γ ((τ ^ i) y))) N
    rw [Finset.sum_range_succ, hτN, pow_zero] at h
    exact congrArg (· / (N : ℤ)) (add_right_cancel h).symm

/-- A complex that is the disjoint union of exact ones is exact. -/
private theorem exact_of_classes {F : Delta} {I : Type*} (cl : ∀ n, F.E n → I)
    (hcl : ∀ n i s, cl n (F.face n i s) = cl (n + 1) s) (n : ℕ)
    (h : ∀ c, ∀ x : F.E (n + 1) →₀ k, (∀ e, x e ≠ 0 → cl _ e = c) → F.bdry k n x = 0 →
      ∃ y, F.bdry k (n + 1) y = x)
    (x : F.E (n + 1) →₀ k) (hx : F.bdry k n x = 0) : ∃ y, F.bdry k (n + 1) y = x := by
  classical
  let P : ∀ n, I → (F.E n →₀ k) →ₗ[k] (F.E n →₀ k) := fun n c =>
    ⟨⟨Finsupp.filter (cl n · = c), fun _ _ => Finsupp.filter_add⟩, fun _ _ => Finsupp.filter_smul⟩
  have hP : ∀ n c x e, P n c x e = if cl n e = c then x e else 0 := fun n c x e =>
    Finsupp.filter_apply _ _ _
  have hs : ∀ n c e (r : k), P n c (.single e r) = if cl n e = c then .single e r else 0 :=
    fun n c e r => by
      split_ifs with h
      · exact Finsupp.filter_single_of_pos _ h
      · exact Finsupp.filter_single_of_neg _ h
  have hb : ∀ c x, F.bdry k n (P (n + 1) c x) = P n c (F.bdry k n x) := fun c =>
    lext (f := F.bdry k n ∘ₗ P (n + 1) c) (g := P n c ∘ₗ F.bdry k n) fun s => by
      by_cases h : cl (n + 1) s = c <;> simp [hs, bdry_single, hcl, h]
  choose y hy using fun c => h c (P (n + 1) c x) (fun e he => by
    by_contra h
    exact he (by simp [hP, h])) (by rw [hb, hx, map_zero])
  refine ⟨∑ c ∈ x.support.image (cl (n + 1)), y c, ?_⟩
  ext e
  simp only [map_sum, hy, Finsupp.finsetSum_apply, hP, Finset.sum_ite_eq, ite_eq_left_iff]
  exact fun he => by_contra fun h =>
    he (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 (Ne.symm h)))

/-- The part of a poset on which two automorphisms agree. -/
private abbrev Agree (f g : Y ≃o Y) := {y : Y // f y = g y}

/-- Exactness on the fixed set of a power of the induced automorphism of the orbit complex. -/
private theorem fix_exact (hθ : ∀ g y, θ g y = y → g = 1) (hτ : ∀ g, SemiconjBy τ (θ g) (θ (T g)))
    (q : ℕ)
    (hZ : ∀ g, Nonempty (Agree (τ ^ q) (θ g)) → Acyc k (Agree (τ ^ q) (θ g)))
    {ρ : A →* (L ≃o L)} (hρ : ∀ g y, ρ g y = y → g = 1) (hL : Acyc k L) (n : ℕ)
    (h3 : ∀ (B : Subgroup A) (x : (ordD L).E (n + 1) →₀ k),
      (ordD L).bdry k n x ∈ (ordGA (ρ.comp B.subtype)).coK k n →
        ∃ y, x - (ordD L).bdry k (n + 1) y ∈ (ordGA (ρ.comp B.subtype)).coK k (n + 1))
    (x : ((quotAut hτ).fix q).E (n + 1) →₀ k) (hx : ((quotAut hτ).fix q).bdry k n x = 0) :
    ∃ y, ((quotAut hτ).fix q).bdry k (n + 1) y = x := by
  let S := ordGA θ
  have hτq : ∀ a, SemiconjBy (τ ^ q) (θ a) (θ ((T ^ q) a)) := by
    clear hx x hZ
    induction q with
    | zero => exact fun a => SemiconjBy.one_left _
    | succ q ih => intro a; rw [pow_succ', pow_succ']; exact (hτ _).mul_left (ih a)
  have huniq : ∀ {l g g' s}, S.r l g s = S.r l g' s → g = g' := fun {l g g' s} h =>
    (inv_mul_eq_one.1 (ordGA_free hθ l (g'⁻¹ * g) s (by
      rw [map_mul, Equiv.Perm.mul_apply, map_inv, Equiv.Perm.inv_eq_iff_eq]; exact h))).symm
  have hmove : ∀ {l g s} a, oAct Y l (τ ^ q) s = S.r l g s → oAct Y l (τ ^ q) (S.r l a s) =
      S.r l ((T ^ q) a * g * a⁻¹) (S.r l a s) := fun {l g s} a h => by
    change (oAct Y l (τ ^ q) * oAct Y l (θ a)) s = _
    rw [← map_mul, (hτq a).eq, map_mul, Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply,
      ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul]
    rfl
  let cl : ∀ l, ((quotAut hτ).fix q).E l → Set A := fun l e =>
    {g | ∃ s, Quotient.mk (S.rel l) s = e.1 ∧ oAct Y l (τ ^ q) s = S.r l g s}
  have hcl : ∀ {l s g e}, Quotient.mk (S.rel l) s = e.1 → oAct Y l (τ ^ q) s = S.r l g s →
      cl l e = {g' | ∃ a, (T ^ q) a * g * a⁻¹ = g'} := fun {l s g e} h1 h2 => Set.ext fun g' => by
    constructor
    · rintro ⟨s', h3, h4⟩
      obtain ⟨a, rfl⟩ := Quotient.exact (h1.trans h3.symm)
      exact ⟨a, huniq ((hmove a h2).symm.trans h4)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, (Quotient.sound ⟨a, rfl⟩ : Quotient.mk (S.rel l) s = _).symm.trans h1, hmove a h2⟩
  have hne : ∀ l (e : ((quotAut hτ).fix q).E l), (cl l e).Nonempty := by
    rintro l ⟨e, he⟩
    induction e using Quotient.inductionOn with | h s =>
    rw [quotAut_pow] at he
    obtain ⟨g, hg⟩ := Quotient.exact he
    exact ⟨g⁻¹, s, rfl, by rw [map_inv, Equiv.Perm.eq_inv_iff_eq]; exact hg⟩
  refine exact_of_classes cl (fun l i e => ?_) n (fun c x hc hx => ?_) x hx
  · obtain ⟨g, s, h1, h2⟩ := hne _ e
    rw [hcl h1 h2]
    exact hcl (s := (ordD Y).face l i s) (congrArg (S.quot.face l i) h1)
      (congrArg ((ordD Y).face l i) h2)
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [map_zero, hx0]⟩
  obtain ⟨e₀, he₀⟩ := Finsupp.ne_iff.1 hx0
  obtain ⟨g, s₀, h₀, hs₀⟩ := hne _ e₀
  have hgc : g ∈ c := hc e₀ he₀ ▸ ⟨s₀, h₀, hs₀⟩
  let B := (T ^ q).toMonoidHom.eqLocus (MulAut.conj g).toMonoidHom
  let Z := Agree (τ ^ q) (θ g)
  have hB : ∀ (a : B) y, (τ ^ q) (θ a y) = θ g (θ a y) ↔ (τ ^ q) y = θ g y := fun a y => by
    have h : (T ^ q) a = g * a * g⁻¹ := a.2
    rw [← RelIso.mul_apply, (hτq a).eq, h]
    simp only [map_mul, RelIso.mul_apply, map_inv, EmbeddingLike.apply_eq_iff_eq]
    exact (θ g).symm_apply_eq
  let θB : B →* (Z ≃o Z) :=
    { toFun := fun a => ⟨Equiv.Perm.subtypePerm (θ a).toEquiv (hB a), (θ a).le_iff_le⟩
      map_one' := by ext y; exact DFunLike.congr_fun (map_one θ) y.1
      map_mul' := fun a b => by ext y; exact DFunLike.congr_fun (map_mul θ a.1 b.1) y.1 }
  let j : Hom (ordD Z) ((quotAut hτ).fix q) :=
    ⟨fun l (s : Fin (l + 1) ↪o Z) => ⟨Quotient.mk (S.rel l) (s.trans (OrderEmbedding.subtype _)),
      by rw [quotAut_pow]; exact Eq.symm (Quotient.sound ⟨g, by ext x; exact (s x).2.symm⟩)⟩,
      fun _ _ _ => rfl⟩
  have hj := fun l => ker_ch (k := k) (ordGA θB) j l fun (s t : Fin (l + 1) ↪o Z) => by
    constructor
    · intro h
      obtain ⟨a, ha⟩ := Quotient.exact (congrArg Subtype.val h)
      have h1 := hmove a (by ext x; exact (s x).2 :
        oAct Y l _ (s.trans (OrderEmbedding.subtype _)) = S.r l g _)
      have h2 := huniq (h1.symm.trans (by rw [ha]; ext x; exact (t x).2))
      exact ⟨⟨a, eq_mul_inv_of_mul_eq (mul_inv_eq_iff_eq_mul.1 h2)⟩, by
        ext x; exact DFunLike.congr_fun (F := Fin (l + 1) ↪o Y) ha x⟩
    · rintro ⟨a, rfl⟩
      exact Subtype.ext (Quotient.sound ⟨a, rfl⟩)
  obtain ⟨z, rfl⟩ := j.exists_ch_eq (k := k) (n + 1) {e | cl _ e = c} (fun e he => by
    obtain ⟨s, h2, h3⟩ : g ∈ cl _ e := he ▸ hgc
    exact ⟨OrderEmbedding.ofMapLEIff (fun i => (⟨s i, DFunLike.congr_fun h3 i⟩ : Z))
      fun a b => s.le_iff_le, Subtype.ext h2⟩) x fun e he => hc e (Finsupp.mem_support_iff.1 he)
  rw [Hom.bdry_ch] at hx
  obtain ⟨y, hy⟩ := coK_exact_of
    (ordGA_free fun a y h => Subtype.ext (hθ _ _ (congrArg Subtype.val h)))
    (ordD_acyc (hZ g ⟨⟨s₀ 0, DFunLike.congr_fun hs₀ 0⟩⟩))
    (ordGA_free (θ := ρ.comp B.subtype) fun a y h => Subtype.ext (hρ _ _ h))
    (ordD_acyc hL) n (h3 B) z ((hj _ _).1 hx)
  exact ⟨j.ch k (n + 1 + 1) y, by
    rw [Hom.bdry_ch, eq_comm, ← sub_eq_zero, ← map_sub]; exact (hj _ _).2 hy⟩

/-- Smith theory on the orbit complex, read on `Y`: a cycle modulo `A` with invariant class can be
replaced by one on simplices whose orbits are fixed. -/
private theorem exists_fixed {p : ℕ} [Fact p.Prime] [CharP k p]
    (hτ : ∀ g, SemiconjBy τ (θ g) (θ (T g)))
    {m D : ℕ} (hτN : τ ^ p ^ m = 1) (hD : ∀ n, D < n → IsEmpty (Fin (n + 1) ↪o Y))
    (hac : ∀ i ≤ m, ∀ n (x : ((quotAut hτ).fix (p ^ i)).E (n + 3) →₀ k),
      ((quotAut hτ).fix (p ^ i)).bdry k (n + 2) x = 0 →
        ∃ y, ((quotAut hτ).fix (p ^ i)).bdry k (n + 3) y = x)
    {χ : A → k × k} {w : Y → k × k} (hw : ∀ g y, w (θ g y) = χ g + w y) (hwτ : ∀ y, w (τ y) = w y)
    {z : (ordD Y).E 2 →₀ k} (hz : (ordD Y).bdry k 1 z ∈ (ordGA θ).coK k 1)
    (hU : ∃ d, act k (oAct Y 2 τ) z - z - (ordD Y).bdry k 2 d ∈ (ordGA θ).coK k 2) :
    ∃ x, (ordD Y).bdry k 1 x ∈ (ordGA θ).coK k 1 ∧ cup w x = cup w z ∧
      ∀ s : Fin 3 ↪o Y, x s ≠ 0 → ∃ g, ∀ i, θ g (τ (s i)) = s i := by
  let S := ordGA θ
  have hpr : ∀ x, act k ((quotAut hτ).u 2) (S.pr.ch k 2 x) = S.pr.ch k 2 (act k (oAct Y 2 τ) x) :=
    lext (f := act k ((quotAut hτ).u 2) ∘ₗ S.pr.ch k 2) (g := S.pr.ch k 2 ∘ₗ act k _) fun s => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Hom.ch_single, act_single, act_single,
        Hom.ch_single]; rfl
  obtain ⟨φ, hφ⟩ := S.desc fun x => cup_coK hw
  obtain ⟨f, hf, hφf, hfix⟩ := smith_iterate k (quotAut hτ) m (fun n => by
      ext q
      induction q using Quotient.inductionOn with | h s =>
      exact (quotAut_pow hτ n _ s).trans (by rw [hτN, map_one]; rfl)) D
    (fun n hn => ⟨fun q => (hD n hn).false q.out⟩) hac φ
    (fun x => by
      obtain ⟨x, rfl⟩ := S.pr_surj 3 x
      rw [Hom.bdry_ch, hφ, cup_bdry])
    (fun x => by
      obtain ⟨x, rfl⟩ := S.pr_surj 2 x
      rw [hpr, hφ, hφ]
      refine lext (f := cup w ∘ₗ act k (oAct Y 2 τ)) (g := cup w) (fun s => ?_) x
      have : ∀ i, w (oAct Y 2 τ s i) = w (s i) := fun i => hwτ _
      rw [LinearMap.comp_apply, act_single, cup_single, cup_single, this, this, this])
    (S.pr.ch k 2 z) (by rw [Hom.bdry_ch, S.pr_eq_zero]; exact hz) (by
      obtain ⟨d, hd⟩ := hU
      refine ⟨S.pr.ch k 3 d, ?_⟩
      rwa [hpr, ← map_sub, Hom.bdry_ch, ← sub_eq_zero, ← map_sub, S.pr_eq_zero])
  have hX : S.pr.ch k 2 (f.mapDomain Quotient.out) = f :=
    Finsupp.mapDomain_comp.symm.trans ((congrArg (Finsupp.mapDomain · f)
      (funext Quotient.out_eq)).trans Finsupp.mapDomain_id)
  refine ⟨f.mapDomain Quotient.out, ?_, by rw [← hφ, hX, hφf, hφ], fun s hs => ?_⟩
  · rw [← S.pr_eq_zero, ← Hom.bdry_ch, hX, hf]
  · classical
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hs))
    have h := hfix e (Finsupp.mem_support_iff.1 he)
    conv_lhs at h => rw [← Quotient.out_eq e]
    obtain ⟨g, hg⟩ := Quotient.exact (h.trans (Quotient.out_eq e).symm)
    exact ⟨g, DFunLike.congr_fun (F := Fin 3 ↪o Y) hg⟩

end Fixed

section Coinduced

private theorem acyc_congr {k P Q : Type*} [Field k] [PartialOrder P] [PartialOrder Q] (e : P ≃o Q)
    (hP : Acyc k P) : Acyc k Q := by
  have h := ac_range_of_acyc e.toOrderEmbedding hP
  rw [show Set.range e.toOrderEmbedding = Set.range (OrderIso.refl Q).toOrderEmbedding from
    e.surjective.range_eq.trans Function.surjective_id.range_eq.symm] at h
  exact acyc_of_ac_range _ h

private theorem acyc_pi {k Q : Type*} [Field k] [PartialOrder Q] (hQ : Acyc k Q) (n : ℕ) :
    Acyc k (Fin (n + 1) → Q) := by
  induction n with
  | zero => exact acyc_congr (OrderIso.funUnique (Fin 1) Q).symm hQ
  | succ n ih => exact acyc_congr (Fin.consOrderIso fun _ => Q) (acyc_prod k _ _ hQ ih)

private theorem findim_pi {Q : Type*} [PartialOrder Q] (N : ℕ)
    (hdim : ∃ D, ∀ n, D < n → IsEmpty (Fin (n + 1) ↪o Q)) :
    ∃ D, ∀ n, D < n → IsEmpty (Fin (n + 1) ↪o (Fin N → Q)) := by
  obtain ⟨D, hD⟩ := hdim
  have hh : ∀ q : Q, Order.height q ≤ D := fun q => Order.height_le fun s _ => by
    by_contra h
    exact (hD s.length (by exact_mod_cast not_le.1 h)).false (.ofStrictMono s s.strictMono)
  have ht : ∀ q : Q, Order.height q ≠ ⊤ := fun q => ((hh q).trans_lt (ENat.natCast_lt_top D)).ne
  have hr : StrictMono fun q : Q => (Order.height q).toNat := fun a b h => by
    have := Order.height_strictMono h (ht a).lt_top
    rwa [← ENat.natCast_toNat (ht a), ← ENat.natCast_toNat (ht b), Nat.cast_lt] at this
  refine ⟨N * D, fun n hn => ⟨fun s => ?_⟩⟩
  let R : Fin (n + 1) → Fin (N * D + 1) := fun i => ⟨∑ j, (Order.height (s i j)).toNat,
    Nat.lt_succ_of_le ((Finset.sum_le_card_nsmul _ _ D fun j _ =>
      ENat.toNat_le_of_le_natCast (hh _)).trans (by simp))⟩
  have hR : StrictMono R := fun a b h => by
    obtain ⟨h1, i, h2⟩ := Pi.lt_def.1 (s.strictMono h)
    exact Finset.sum_lt_sum (fun i _ => hr.monotone (h1 i)) ⟨i, Finset.mem_univ _, hr h2⟩
  have := Fintype.card_le_of_injective R hR.injective
  simp only [Fintype.card_fin] at this
  omega

variable {Γ Q : Type} [Group Γ] [PartialOrder Q]

/-- The subgroup fixed by a power of an automorphism. -/
private def fixSub (T : MulAut Γ) (N : ℕ) : Subgroup Γ := (T ^ N).toMonoidHom.eqLocus
    (MonoidHom.id Γ)

/-- The restriction of the automorphism. -/
private def fixT (T : MulAut Γ) (N : ℕ) : MulAut (fixSub T N) :=
  have h (S : MulAut Γ) (hS : Commute (T ^ N) S) (g : fixSub T N) : S g ∈ fixSub T N :=
    (DFunLike.congr_fun hS.eq g.1).trans (congrArg S g.2)
  { toFun g := ⟨T g, h T (.pow_self T N) g⟩
    invFun g := ⟨T⁻¹ g, h _ (Commute.pow_self T N).inv_right g⟩
    left_inv _ := Subtype.ext (T.symm_apply_apply _)
    right_inv _ := Subtype.ext (T.apply_symm_apply _)
    map_mul' _ _ := Subtype.ext (map_mul T _ _) }

/-- Periodic sequences in `Q`. -/
private abbrev Per (Q : Type) (N : ℕ) := {y : ℕ → Q // ∀ i, y (i + N) = y i}

/-- The coinduced action. -/
private def coθ (ρ : Γ →* (Q ≃o Q)) (T : MulAut Γ) (N : ℕ) : fixSub T N →* (Per Q N ≃o Per Q N) :=
  let f (g : fixSub T N) (y : Per Q N) : Per Q N := ⟨fun i => ρ ((T ^ i) g) (y.1 i), fun i => by
    have h : (T ^ N) (g : Γ) = g := g.2
    simp only [y.2 i, pow_add, MulAut.mul_apply, h]⟩
  { toFun g :=
      { toFun := f g
        invFun := f g⁻¹
        left_inv := fun y => by ext i; simp [f]
        right_inv := fun y => by ext i; simp [f]
        map_rel_iff' := fun {y z} => forall_congr' fun i => (ρ _).le_iff_le }
    map_one' := by ext y i; simp [f]
    map_mul' := fun g h => by ext y i; simp [f] }

/-- The shift. -/
private def coτ (Q : Type) [PartialOrder Q] (N : ℕ) [NeZero N] : Per Q N ≃o Per Q N :=
  have h (y : Per Q N) (i : ℕ) : y.1 (i + (N - 1) + 1) = y.1 i := by
    rw [add_assoc, Nat.sub_add_cancel NeZero.one_le, y.2]
  let f (l : ℕ) (y : Per Q N) : Per Q N := ⟨fun i => y.1 (i + l), fun i =>
    (congrArg y.1 (add_right_comm _ _ _)).trans (y.2 _)⟩
  { toFun := f 1
    invFun := f (N - 1)
    left_inv y := Subtype.ext (funext (h y))
    right_inv y := Subtype.ext (funext fun i =>
      (congrArg y.1 (add_right_comm _ _ _)).trans (h y i))
    map_rel_iff' {y z} := ⟨fun h' i => by rw [← h y, ← h z]; exact h' _, fun h i => h (i + 1)⟩ }

private theorem coτ_pow (N : ℕ) [NeZero N] (l : ℕ) (y : Per Q N) (i : ℕ) :
    ((coτ Q N ^ l) y).1 i = y.1 (i + l) := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [pow_succ, RelIso.mul_apply, ih]; rfl

private theorem coτ_coθ (ρ : Γ →* (Q ≃o Q)) (T : MulAut Γ) (N : ℕ) [NeZero N] (g : fixSub T N) :
    SemiconjBy (coτ Q N) (coθ ρ T N g) (coθ ρ T N (fixT T N g)) := by
  ext y i
  exact congrArg (fun a => ρ (a g.1) (y.1 (i + 1))) (pow_succ T i)

/-- The coinduced poset is a power of `Q` where a power of the shift is a group element. -/
private theorem agree_iso {ρ : Γ →* (Q ≃o Q)} (hfree : ∀ g q, ρ g q = q → g = 1) (T : MulAut Γ)
    {N q : ℕ}
    [NeZero N] (hq : 0 < q) (hqN : q ∣ N) (g : fixSub T N)
    (y₀ : Agree (coτ Q N ^ q) (coθ ρ T N g)) :
    Nonempty (Agree (coτ Q N ^ q) (coθ ρ T N g) ≃o (Fin q → Q)) := by
  have hZ : ∀ y : Per Q N, (coτ Q N ^ q) y = coθ ρ T N g y ↔
      ∀ i, y.1 (i + q) = ρ ((T ^ i) g) (y.1 i) := fun y => by
    simp only [Subtype.ext_iff, funext_iff, coτ_pow]; rfl
  have key : ∀ i, ∃ h : Γ, ∀ y : Agree (coτ Q N ^ q) (coθ ρ T N g),
      y.1.1 i = ρ h (y.1.1 (i % q)) := fun i => by
    induction i using Nat.strong_induction_on with | ind i ih =>
    by_cases hi : i < q
    · exact ⟨1, fun y => by simp [Nat.mod_eq_of_lt hi]⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hi)
    obtain ⟨h, hh⟩ := ih j (by omega)
    exact ⟨(T ^ j) g * h, fun y => by
      rw [(hZ _).1 y.2, hh, Nat.add_mod_right, map_mul, RelIso.mul_apply]⟩
  choose h hh using key
  have inj : ∀ {a b : Γ} {x}, ρ a x = ρ b x → a = b := fun {a b x} e =>
    (inv_mul_eq_one.1 (hfree (b⁻¹ * a) x (by
      rw [map_mul, RelIso.mul_apply, e, ← RelIso.mul_apply, ← map_mul]; simp))).symm
  have h1 : ∀ i, h (i + q) = (T ^ i) g * h i := fun i => inj (x := y₀.1.1 (i % q)) (by
    rw [map_mul, RelIso.mul_apply, ← hh, ← (hZ _).1 y₀.2, hh (i + q), Nat.add_mod_right])
  have h2 : ∀ i, (i + N) % q = i % q := fun i => by
    obtain ⟨r, rfl⟩ := hqN; exact Nat.add_mul_mod_self_left _ _ _
  have h3 : ∀ i, h (i + N) = h i := fun i => inj (x := y₀.1.1 (i % q)) (by
    rw [← hh i, ← y₀.1.2 i, hh (i + N), h2])
  have h4 : ∀ b < q, h b = 1 := fun b hb => hfree _ (y₀.1.1 b) (by
    conv_rhs => rw [hh b, Nat.mod_eq_of_lt hb])
  exact ⟨{
    toFun := fun y b => y.1.1 b
    invFun := fun z => ⟨⟨fun i => ρ (h i) (z ⟨i % q, Nat.mod_lt _ hq⟩), fun i => by
      simp only [h2, h3]⟩, (hZ _).2 fun i => by simp [h1]⟩
    left_inv := fun y => Subtype.ext (Subtype.ext (funext fun i => (hh i y).symm))
    right_inv := fun z => funext fun b => by simp [h4 b b.2, Nat.mod_eq_of_lt b.2]
    map_rel_iff' := fun {y z} => ⟨fun h' i => by
      rw [hh i y, hh i z]; exact (ρ _).le_iff_le.2 (h' ⟨i % q, Nat.mod_lt _ hq⟩), fun h b => h b⟩ }⟩

private theorem coKer_eq {k H : Type*} [CommRing k] [Group H] (ρ : Γ →* (Q ≃o Q)) (ψ : H →* Γ)
    (n : ℕ) :
    coKer k ρ ψ.range n = (ordGA (ρ.comp ψ)).coK k n :=
  congrArg (Submodule.span k) (Set.ext fun _ => ⟨fun ⟨_, ⟨g, rfl⟩, s, h⟩ => ⟨g, s, h⟩,
    fun ⟨g, s, h⟩ => ⟨ψ g, ⟨g, rfl⟩, s, h⟩⟩)

/-- The kernel of the coinvariants is the union of those of the subgroups fixed by powers of `T`. -/
private theorem exists_fix {k : Type*} [CommRing k] {ρ : Γ →* (Q ≃o Q)} {T : MulAut Γ} {p : ℕ}
    (hT : ∀ g, ∃ m : ℕ, (T ^ p ^ m) g = g) {n : ℕ} {x : (ordD Q).E n →₀ k}
    (hx : x ∈ (ordGA ρ).coK k n) :
    ∃ M, ∀ m ≥ M, x ∈ (ordGA (ρ.comp (fixSub T (p ^ m)).subtype)).coK k n := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨g, s, rfl⟩ := h
    obtain ⟨M, hM⟩ := hT g
    refine ⟨M, fun m hm => GA.act_sub_mem _ n (⟨g, ?_⟩ : fixSub T (p ^ m)) s⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h := pow_mem (S := MulAction.stabilizer (MulAut Γ) g) (x := T ^ p ^ M) hM (p ^ d)
    rwa [← pow_mul, ← pow_add] at h
  | zero => exact ⟨0, fun _ _ => zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨M', hM'⟩ := hy
    exact ⟨M + M', fun m hm => add_mem (hM m (by omega)) (hM' m (by omega))⟩
  | smul c x _ hx =>
    obtain ⟨M, hM⟩ := hx
    exact ⟨M, fun m hm => Submodule.smul_mem _ _ (hM m hm)⟩

end Coinduced

end Delta

/-- The value of the product of the coboundaries of `f` and `g` on a two-chain. -/
private noncomputable def cupEv {k : Type} [CommRing k] {Q : Type} [PartialOrder Q] (f g : Q → k)
    (x : OCh k Q 2) : k :=
  x.sum fun s c => c * ((f (s 1) - f (s 0)) * (g (s 2) - g (s 1)))

open Delta in
/-- **The algebraic end on the poset.** The second homology of the quotient by `Γ` is spanned by
the class of `σ`, on which `a ∪ b` (integral, invariant under `T`) and `y ∪ (T x - x)` do not
vanish: impossible. -/
private theorem alg_end_poset {p : ℕ} [Fact p.Prime] {Γ Q : Type} [Group Γ] [PartialOrder Q]
    (ρ : Γ →* (Q ≃o Q)) (hfree : ∀ g q, ρ g q = q → g = 1)
    (hdim : ∃ D, ∀ n, D < n → IsEmpty (Fin (n + 1) ↪o Q)) (hQ : Acyc (ZMod p) Q)
    (h3 : ∀ (B : Subgroup Γ) (n : ℕ) (x : OCh (ZMod p) Q (n + 3)),
      bd (ZMod p) Q (n + 2) x ∈ coKer (ZMod p) ρ B (n + 2) →
        ∃ y, x - bd (ZMod p) Q (n + 3) y ∈ coKer (ZMod p) ρ B (n + 3))
    (T : MulAut Γ) (hT : ∀ g, ∃ m : ℕ, (T ^ p ^ m) g = g)
    (a b : Γ → ℤ) (ha : ∀ g h, a (g * h) = a g + a h) (hb : ∀ g h, b (g * h) = b g + b h)
    (haT : ∀ g, a (T g) = a g) (hbT : ∀ g, b (T g) = b g)
    (x y : Γ → ZMod p) (hx : ∀ g h, x (g * h) = x g + x h) (hy : ∀ g h, y (g * h) = y g + y h)
    (σ : OCh (ZMod p) Q 2) (hσ : bd (ZMod p) Q 1 σ ∈ coKer (ZMod p) ρ ⊤ 1)
    (hone : ∀ u : OCh (ZMod p) Q 2, bd (ZMod p) Q 1 u ∈ coKer (ZMod p) ρ ⊤ 1 →
      ∃ (c : ZMod p) (v : OCh (ZMod p) Q 3), u - c • σ - bd (ZMod p) Q 2 v ∈ coKer (ZMod p) ρ ⊤ 2)
    (fa fb fy fz : Q → ZMod p) (hfa : ∀ g q, fa (ρ g q) = (a g : ZMod p) + fa q)
    (hfb : ∀ g q, fb (ρ g q) = (b g : ZMod p) + fb q)
    (hfy : ∀ g q, fy (ρ g q) = y g + fy q) (hfz : ∀ g q, fz (ρ g q) = (x (T g) - x g) + fz q)
    (hab : cupEv fa fb σ ≠ 0) (hyz : cupEv fy fz σ ≠ 0) : False := by
  have hev : ∀ f g : Q → ZMod p, cupEv f g σ = cup (fun q => (f q, g q)) σ := fun f g => by
    conv_rhs => rw [← Finsupp.sum_single σ, map_finsuppSum]
    exact Finset.sum_congr rfl fun s _ => (cup_single (fun q => (f q, g q)) s _).symm
  rw [hev] at hab hyz
  have hQ' := ordD_acyc hQ
  have top : ∀ n, coKer (ZMod p) ρ ⊤ n = (ordGA ρ).coK (ZMod p) n := fun n => by
    have h := coKer_eq (k := ZMod p) ρ (MonoidHom.id Γ) n
    rwa [MonoidHom.range_eq_top.2 Function.surjective_id] at h
  simp only [top] at hσ hone
  let χ : Γ → ZMod p × ZMod p := fun g => (a g, b g)
  let χ' : Γ → ZMod p × ZMod p := fun g => (y g, x (T g) - x g)
  have hχ : ∀ g h, χ (g * h) = χ g + χ h := fun g h => by simp [χ, ha, hb]
  have hχ' : ∀ g h, χ' (g * h) = χ' g + χ' h := fun g h => by
    simp only [χ', hx, hy, map_mul, Prod.mk_add_mk]; congr 1; ring
  set v := fun q => (fa q, fb q)
  set v' := fun q => (fy q, fz q)
  have hv : ∀ g q, v (ρ g q) = χ g + v q := fun g q => by simp [v, χ, hfa, hfb]
  have hv' : ∀ g q, v' (ρ g q) = χ' g + v' q := fun g q => by simp [v', χ', hfy, hfz]
  -- the class of `σ` is invariant under `T`
  obtain ⟨t⟩ := exists_EMap (k := ZMod p) (ordGA_free hfree) (ordGA (ρ.comp T.toMonoidHom)) hQ'
  obtain ⟨c, w, hw⟩ := hone (t.f 2 σ) (coK_comp _ ((t.f_bd 1 σ).symm ▸ (t.eqv 1).coK hσ))
  have hc := cup_null hv hw
  rw [cup_map hχ hfree t (fun g q => by
    rw [show χ g = χ (T g) by simp [χ, haT, hbT]]; exact hv _ q) hv hσ, eq_comm] at hc
  obtain rfl := (mul_eq_right₀ hab).1 hc
  -- all this holds for the subgroup `A` fixed by some power of `T`
  obtain ⟨M, hM⟩ := exists_fix hT hσ
  obtain ⟨M', hM'⟩ := exists_fix hT hw
  let m := M + M'
  replace hM := hM m (by omega)
  replace hM' := hM' m (by omega)
  have hp : ∀ i, 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos
  have : NeZero (p ^ m) := ⟨(hp m).ne'⟩
  let A := fixSub T (p ^ m)
  have hA : ∀ (g : A) q, (ρ.comp A.subtype) g q = q → g = 1 := fun g q h =>
    Subtype.ext (hfree _ q h)
  let θ := coθ ρ T (p ^ m)
  let τ := coτ Q (p ^ m)
  have hτ : ∀ g, SemiconjBy τ (θ g) (θ (fixT T (p ^ m) g)) := coτ_coθ ρ T (p ^ m)
  have hθ : ∀ g y, θ g y = y → g = 1 := fun g y h =>
    Subtype.ext (hfree _ (y.1 0) (congrFun (congrArg Subtype.val h) 0))
  have hτN : τ ^ p ^ m = 1 := by ext y i; rw [coτ_pow]; exact y.2 i
  have hq : ∀ i ≤ m, ∀ g, Nonempty (Agree (τ ^ p ^ i) (θ g)) →
      Nonempty (Agree (τ ^ p ^ i) (θ g) ≃o (Fin (p ^ i) → Q)) :=
    fun i hi g ⟨y⟩ => agree_iso hfree T (hp i) (pow_dvd_pow p hi) g y
  have hpow : ∀ i, Acyc (ZMod p) (Fin (p ^ i) → Q) := fun i => by
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (hp i).ne'
    rw [hl]; exact acyc_pi hQ l
  have hτ1 : ∀ y, (τ ^ p ^ m) y = θ 1 y := fun y => by rw [hτN, map_one]
  obtain ⟨q₀⟩ := hQ.1
  obtain ⟨e⟩ := hq m le_rfl 1 ⟨⟨⟨fun _ => q₀, fun _ => rfl⟩, hτ1 _⟩⟩
  let e' : Per Q (p ^ m) ≃o (Fin (p ^ m) → Q) :=
    OrderIso.trans ⟨(Equiv.subtypeUnivEquiv hτ1).symm, Iff.rfl⟩ e
  have hY := ordD_acyc (acyc_congr e'.symm (hpow m))
  obtain ⟨D, hD⟩ := findim_pi (p ^ m) hdim
  have hac : ∀ i ≤ m, ∀ n (x : ((quotAut hτ).fix (p ^ i)).E (n + 3) →₀ ZMod p),
      ((quotAut hτ).fix (p ^ i)).bdry (ZMod p) (n + 2) x = 0 →
        ∃ y, ((quotAut hτ).fix (p ^ i)).bdry (ZMod p) (n + 3) y = x := fun i hi n =>
    fix_exact hθ hτ (p ^ i) (fun g hg => acyc_congr (hq i hi g hg).some.symm (hpow i)) hA hQ (n + 2)
      fun B x hx => by
        have h := h3 (A.subtype.comp B.subtype).range n x
        simp only [coKer_eq] at h
        exact h hx
  clear_value θ τ
  obtain ⟨F⟩ := exists_EMap (ordGA_free hA) (ordGA θ) hY
  obtain ⟨G⟩ := exists_EMap (ordGA_free hθ) (ordGA (ρ.comp A.subtype)) hQ'
  obtain ⟨ua, ha1, ha2⟩ := exists_height hθ hτ (hp m).ne' hτN (a := fun g => a g)
    (fun g h => ha g h) fun g => haT g
  obtain ⟨ub, hb1, hb2⟩ := exists_height hθ hτ (hp m).ne' hτN (a := fun g => b g)
    (fun g h => hb g h) fun g => hbT g
  let u : Per Q (p ^ m) → ZMod p × ZMod p := fun y => (ua y, ub y)
  have hu : ∀ g y, u (θ g y) = χ g + u y := fun g y => by simp [u, χ, ha1, hb1]
  let tA : EMap (ZMod p) (ordGA (ρ.comp A.subtype))
      (ordGA ((ρ.comp A.subtype).comp (fixT T (p ^ m)).toMonoidHom)) :=
    ⟨t.f, fun n g => t.eqv n g.1, t.f_aug, t.f_bd⟩
  let FT : EMap (ZMod p) (ordGA ((ρ.comp A.subtype).comp (fixT T (p ^ m)).toMonoidHom))
      (ordGA (θ.comp (fixT T (p ^ m)).toMonoidHom)) :=
    ⟨F.f, fun n g => F.eqv n (fixT T (p ^ m) g), F.f_aug, F.f_bd⟩
  let tw : EMap (ZMod p) (ordGA θ) (ordGA (θ.comp (fixT T (p ^ m)).toMonoidHom)) :=
    .ofHom ⟨fun n => oAct _ n τ, fun _ _ _ => rfl⟩ fun n g s =>
      DFunLike.congr_fun (congrArg (oAct _ n) (hτ g).eq) s
  obtain ⟨X, hX, hXσ, hXf⟩ := exists_fixed hτ hτN
    (fun n hn => ⟨fun s => (hD n hn).false (s.trans e'.toOrderEmbedding)⟩) hac hu
    (fun z => by simp only [u, ha2, hb2]) (z := F.f 2 σ)
    ((F.f_bd 1 σ).symm ▸ (F.eqv 1).coK hM) (by
      obtain ⟨w', hw'⟩ := EMap.close (ordGA_free hA) hY (tw.comp F) (FT.comp tA) 1 hM
      have h1 := coK_comp _ hw'
      have h2 := (F.eqv 2).coK hM'
      change act _ (oAct _ 2 τ) (F.f 2 σ) - F.f 2 (t.f 2 σ) - _ ∈ _ at h1
      rw [map_sub, map_sub, one_smul, show F.f 2 (bd _ Q 2 w) = _ from (F.f_bd 2 w).symm] at h2
      refine ⟨w' + F.f 3 w, ?_⟩
      convert add_mem h1 h2 using 1
      rw [map_add]
      abel)
  -- compare with `σ`
  obtain ⟨c, w', h⟩ := hone (G.f 2 X) (coK_comp _ ((G.f_bd 1 X).symm ▸ (G.eqv 1).coK hX))
  have e1 := cup_null hv h
  have e2 := cup_null hv' h
  obtain ⟨γ, hγ⟩ := exists_equivariant
    (MonoidHom.mk' (fun g => (θ g).toEquiv) fun g h => by ext; simp) hθ
  replace hγ : ∀ g y, γ (θ g y) = g * γ y := hγ
  let ω : Per Q (p ^ m) → ZMod p × ZMod p := fun z => (y (γ z), x (γ (τ z)) - x (γ z))
  have hω : ∀ g z, ω (θ g z) = χ' g + ω z := fun g z => by
    have h : τ (θ g z) = θ (fixT T (p ^ m) g) (τ z) := DFunLike.congr_fun (hτ g).eq z
    have h' : ((fixT T (p ^ m) g : A) : Γ) = T g := rfl
    simp only [ω, χ', h, hγ, Subgroup.coe_mul, hx, hy, h', Prod.mk_add_mk]; congr 1; ring
  rw [cup_map (χ := fun g : A => χ g) (fun g h => hχ g h) hθ G (fun g => hv g) hu hX, hXσ,
    cup_map (χ := fun g : A => χ g) (fun g h => hχ g h) hA F hu (fun g => hv g) hM] at e1
  rw [cup_map (χ := fun g : A => χ' g) (fun g h => hχ' g h) hθ G (fun g => hv' g) hω hX] at e2
  have e3 : cup ω X = 0 := by
    rw [← Finsupp.sum_single X, map_finsuppSum]
    refine Finset.sum_eq_zero fun s hs => ?_
    obtain ⟨g, hg⟩ := hXf s (Finsupp.mem_support_iff.1 hs)
    have h1 : ∀ i, (ω (s i)).2 = - x g := fun i => by
      have h3 := congrArg (fun z => x (γ z)) (hg i)
      simp only [hγ, Subgroup.coe_mul, hx] at h3
      simp only [ω]; linear_combination h3
    exact (cup_single ω s _).trans (by rw [h1, h1, sub_self, mul_zero, mul_zero])
  obtain rfl := (mul_eq_zero.1 (e2.symm.trans e3)).resolve_right hyz
  exact hab (e1.trans (zero_mul _))

end

private theorem map_mem {k V X : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (S : Set (List X))
    (L : (List X →₀ k) →ₗ[k] V) (W : Submodule k V) (h : ∀ l ∈ S, L (Finsupp.single l 1) ∈ W) :
    ∀ x ∈ Finsupp.supported k k S, L x ∈ W := by
  rw [Finsupp.supported_eq_span_single]
  exact Submodule.span_le (p := W.comap L).2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)

section Coinvariants

variable {k Γ V W X Y : Type*} [CommRing k] [Group Γ] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [PartialOrder X] [PartialOrder Y]

/-- The kernel of the projection to the coinvariants. -/
private def KH (a : Γ → V →ₗ[k] V) (H : Subgroup Γ) : Submodule k V :=
  Submodule.span k {z | ∃ g ∈ H, ∃ v, z = a g v - v}

private theorem KH_map {a : Γ → V →ₗ[k] V} {b : Γ → W →ₗ[k] W} {H : Subgroup Γ} (L : V →ₗ[k] W)
    (h : ∀ g v, L (a g v) = b g (L v)) {v : V} (hv : v ∈ KH a H) : L v ∈ KH b H := by
  have : KH a H ≤ (KH b H).comap L := Submodule.span_le.2 (by
    rintro _ ⟨g, hg, v, rfl⟩
    exact Submodule.subset_span ⟨g, hg, L v, by rw [map_sub, h]⟩)
  exact this hv

/-- The action on lists. -/
private noncomputable def mv (k : Type*) [CommRing k] (τ : Γ →* (X ≃o X)) (g : Γ) :
    (List X →₀ k) →ₗ[k] (List X →₀ k) := Finsupp.lmapDomain k k (List.map (τ g))

variable (τ : Γ →* (X ≃o X)) (ρ : Γ →* (Y ≃o Y))

private theorem mv_single (g : Γ) (l : List X) (c : k) :
    mv k τ g (Finsupp.single l c) = Finsupp.single (l.map (τ g)) c := by simp [mv]

private theorem mv_mul (g h : Γ) (v : List X →₀ k) : mv k τ (g * h) v = mv k τ g (mv k τ h v) := by
  simp only [mv, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1; ext1 l; simp

private theorem mv_inv (g : Γ) (v : List X →₀ k) : mv k τ g (mv k τ g⁻¹ v) = v := by
  rw [← mv_mul]; simp [mv]

private theorem dd_mv (g : Γ) (v : List X →₀ k) : dd k X (mv k τ g v) = mv k τ g (dd k X v) := by
  have (l : List X) : dl k (l.map (τ g)) = mv k τ g (dl k l) := by
    induction l with
    | nil => simp [dl]
    | cons a l ih =>
      simp only [List.map_cons, dl, ih, map_sub, mv, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp]
      rfl
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single l c => rw [mv_single, dd_single, dd_single, map_smul, this]

private theorem pr_mv (n : ℕ) (g : Γ) (v : List X →₀ k) :
    pr k X n (mv k τ g v) = mv k τ g (pr k X n v) := by
  have : pr k X n ∘ₗ mv k τ g = mv k τ g ∘ₗ pr k X n := by
    refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_
    by_cases h : l.length = n <;> simp [mv_single, pr, h]
  exact LinearMap.congr_fun this v

variable {τ} in
private theorem mv_mem {N : Set X} (hN : ∀ g x, τ g x ∈ N ↔ x ∈ N) (g : Γ) :
    ∀ v ∈ CC k N, mv k τ g v ∈ CC k N := map_mem _ _ _ fun l hl => by
  rw [mv_single]
  exact Finsupp.single_mem_supported k _
    ⟨List.pairwise_map.2 (hl.1.imp fun h => (τ g).strictMono h), by simpa [hN] using hl.2⟩

private theorem code_inj (f : Y ↪o X) (n : ℕ) :
    Function.Injective fun s : Fin (n + 1) ↪o Y => List.ofFn fun i => f (s i) := fun _ _ h =>
  DFunLike.ext _ _ fun i => f.injective (congrFun (List.ofFn_injective h) i)

/-- The map induced on chains by an order embedding. -/
private noncomputable def Jm (k : Type*) [CommRing k] (f : Y ↪o X) (n : ℕ) :
    OCh k Y n →ₗ[k] OCh k X n := Finsupp.lmapDomain k k fun s => s.trans f

private theorem bd_Jm (f : Y ↪o X) (n : ℕ) (x : OCh k Y (n + 1)) :
    bd k X n (Jm k f (n + 1) x) = Jm k f n (bd k Y n x) := by
  simp only [bd, Jm, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  rfl

private theorem bd_bd (n : ℕ) (x : OCh k X (n + 2)) : bd k X n (bd k X (n + 1) x) = 0 :=
  Ph_inj (RelEmbedding.refl _) n (by rw [← dd_Ph, ← dd_Ph, dd_dd, map_zero])

/-- The chains of `X` as lists. -/
private noncomputable abbrev Px (k : Type*) [CommRing k] (X : Type*) [PartialOrder X] (n : ℕ) :=
  Ph k (RelEmbedding.refl (· ≤ ·) : X ↪o X) n

private theorem Px_Jm (f : Y ↪o X) (n : ℕ) (x : OCh k Y n)
    : Px k X n (Jm k f n x) = Ph k f n x := by
  simp only [Px, Ph, Jm, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  rfl

private theorem coKer_bot {n : ℕ} {x : OCh k X n} (hx : x ∈ coKer k τ ⊥ n) : x = 0 := by
  rw [coKer, Submodule.span_eq_bot.2] at hx
  · exact hx
  · rintro _ ⟨g, rfl, s, rfl⟩
    rw [map_one, sub_eq_zero]; exact Finsupp.mapDomain_id

variable {τ ρ} {f : Y ↪o X} (hf : ∀ g y, f (ρ g y) = τ g (f y))

include hf

private theorem Ph_coKer (H : Subgroup Γ) (n : ℕ) (x : OCh k Y n) :
    Ph k f n x ∈ KH (mv k τ) H ↔ x ∈ coKer k ρ H n := by
  let I : (List X →₀ k) →ₗ[k] OCh k Y n := Finsupp.lcomapDomain _ (code_inj f n)
  refine ⟨fun h => ?_, KH_map (a := fun g => moveCh k (ρ g) n) _ fun g v => ?_⟩
  · have : I (Ph k f n x) = x :=
      Finsupp.leftInverse_lcomapDomain_mapDomain (R := k) _ (code_inj f n) x
    rw [← this]
    refine KH_map (b := fun g => moveCh k (ρ g) n) I (fun g v => Finsupp.ext fun s => ?_) h
    obtain ⟨t, rfl⟩ : ∃ t : Fin (n + 1) ↪o Y, t.trans (ρ g).toOrderEmbedding = s :=
      ⟨s.trans (ρ g).symm.toOrderEmbedding, by ext; simp⟩
    refine .trans ?_ (Finsupp.mapDomain_apply_of_injective (fun _ _ h => by
      ext i; simpa using DFunLike.congr_fun h i) _ t).symm
    refine .trans (congrArg (mv k τ g v) ?_) (Finsupp.mapDomain_apply_of_injective
      (List.map_injective_iff.2 (τ g).injective) v _)
    simp [List.map_ofFn, Function.comp_def, hf]
  · simp only [Ph, moveCh, mv, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    congr 1; funext s; simp [List.map_ofFn, Function.comp_def, hf]

private theorem Jm_coKer {H : Subgroup Γ} {n : ℕ} {x : OCh k Y n} :
    Jm k f n x ∈ coKer k τ H n ↔ x ∈ coKer k ρ H n := by
  rw [← Ph_coKer hf, ← Px_Jm]
  exact (Ph_coKer (f := RelEmbedding.refl _) (fun _ _ => rfl) H n _).symm

omit hf

variable {M U : Set X} (hτ : ∀ g x, τ g x = x → g = 1) (hM : ∀ g x, τ g x ∈ M ↔ x ∈ M)
  (hU : ∀ g x, τ g x ∈ U ↔ x ∈ U) (hrel : ChRel (CC k) (dd k X) M U)

include hτ hM hU hrel

/-- A relatively acyclic pair with free action has an equivariant contraction. -/
private theorem contraction (n : ℕ) : ∃ S : (List X →₀ k) →ₗ[k] (List X →₀ k),
    (∀ g v, S (mv k τ g v) = mv k τ g (S v)) ∧ (∀ v ∈ CC k M, S v ∈ CC k M) ∧
      (∀ v ∈ CC k U, S v = 0) ∧ ∀ v ∈ CC k M ⊓ Finsupp.supported k k {l | l.length < n},
        dd k X (S v) + S (dd k X v) - v ∈ CC k U := by
  classical
  induction n with
  | zero => exact ⟨0, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨S, h1, h2, h3, h4⟩ := ih
    choose! h hh hh' using hrel
    obtain ⟨γ, hγ⟩ := Delta.exists_equivariant
      (⟨⟨fun g => (τ g).toEquiv, by simp; rfl⟩, fun a b => by simp; rfl⟩ : Γ →* Equiv.Perm X) hτ
    let e : List X → Γ := fun l => (l.head?.map γ).getD 1
    let w l := Finsupp.single l (1 : k) - S (dd k X (Finsupp.single l 1))
    let F l := mv k τ (e l) (h (mv k τ (e l)⁻¹ (w l)))
    let T : Set (List X) := {l | l.length = n ∧ ∃ a ∈ l, a ∉ U}
    let S' := Finsupp.linearCombination k fun l => if l ∈ T then F l else S (Finsupp.single l 1)
    have hS l : S' (Finsupp.single l 1) = if l ∈ T then F l else S (Finsupp.single l 1) := by
      simp [S']
    have hl {N : Set X} {l : List X} (h : l.Pairwise (· < ·) ∧ ∀ a ∈ l, a ∈ N) :
        Finsupp.single l (1 : k) ∈ CC k N := Finsupp.single_mem_supported k _ h
    have hlen (l : List X) {m} (h : l.length ≤ m) :
        dd k X (Finsupp.single l 1) ∈ Finsupp.supported k k {l' : List X | l'.length < m} := by
      rw [dd_single, one_smul]
      exact Finsupp.supported_mono (fun l' h' => by have := Set.mem_ofPred.1 h'; simp; omega)
        (dl_len l)
    have hF l (hM' : l.Pairwise (· < ·) ∧ ∀ a ∈ l, a ∈ M) (hT : l ∈ T) :
        F l ∈ CC k M ∧ w l - dd k X (F l) ∈ CC k U := by
      have h5 : dd k X (w l) ∈ CC k U := by
        simpa [w, dd_dd] using neg_mem (h4 _ ⟨dd_mem M _ (hl hM'), hlen l hT.1.le⟩)
      have h6 := mv_mem hM (e l)⁻¹ _ (sub_mem (hl hM') (h2 _ (dd_mem M _ (hl hM'))))
      have h7 := dd_mv τ (e l)⁻¹ (w l) ▸ mv_mem hU (e l)⁻¹ _ h5
      refine ⟨mv_mem hM _ _ (hh _ h6 h7), ?_⟩
      have := mv_mem hU (e l) _ (hh' _ h6 h7)
      rwa [map_sub, mv_inv, ← dd_mv] at this
    refine ⟨S', fun g v => ?_, map_mem _ _ _ fun l h => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · have : S' ∘ₗ mv k τ g = mv k τ g ∘ₗ S' := by
        refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mv_single, hS]
        have hT : l.map (τ g) ∈ T ↔ l ∈ T := by simp [T, hU]
        by_cases h : l ∈ T
        · have h8 : e (l.map (τ g)) = g * e l := by
            cases l with
            | nil => simp [T] at h
            | cons a l => simp [e, ← hγ]
          have h9 : w (l.map (τ g)) = mv k τ g (w l) := by
            simp only [w, map_sub, ← h1, ← dd_mv, mv_single]
          simp only [hT, h, ite_true, F, h8, h9, mul_inv_rev, mv_mul]
          rw [← mv_mul τ g⁻¹, inv_mul_cancel]
          simp [mv]
        · rw [ite_eq_right h, ite_eq_right (hT.not.2 h), ← h1, mv_single]
      exact LinearMap.congr_fun this v
    · rw [hS]; split_ifs with h'
      exacts [(hF l h h').1, h2 _ (hl h)]
    · refine (Submodule.mem_bot k).1 (map_mem _ S' ⊥ (fun l h => ?_) v hv)
      rw [hS, ite_eq_right fun h' => h'.2.elim fun a ha => ha.2 (h.2 a ha.1), h3 _ (hl h)]
      exact zero_mem _
    · rw [CC, ← Finsupp.supported_inter] at hv
      refine map_mem _ (dd k X ∘ₗ S' + S' ∘ₗ dd k X - LinearMap.id) _ ?_ v hv
      rintro l ⟨h, h'⟩
      have h' : l.length ≤ n := Nat.lt_succ_iff.1 h'
      have h8 : S' (dd k X (Finsupp.single l 1)) = S (dd k X (Finsupp.single l 1)) := by
        have := map_mem _ (S' - S) ⊥ (fun l' h' => ?_) _ (hlen l h')
        · simpa [sub_eq_zero] using this
        · simp [hS, T, (Set.mem_ofPred.1 h').ne]
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, h8, hS]
      split_ifs with h9
      · convert neg_mem (hF l h h9).2 using 1
        simp [w]; abel
      · by_cases h0 : ∃ a ∈ l, a ∉ U
        · exact h4 _ ⟨hl h, Finsupp.single_mem_supported k _
            (lt_of_le_of_ne h' fun e => h9 ⟨e, h0⟩)⟩
        · have := hl (N := U) ⟨h.1, by simpa using h0⟩
          simpa [h3 _ this, h3 _ (dd_mem U _ this)] using this

omit hU hrel in
/-- Relative exactness modulo a subgroup. -/
private theorem stage (hf : ∀ g y, f (ρ g y) = τ g (f y))
    (hrel : ChRel (CC k) (dd k X) M (Set.range f)) (H : Subgroup Γ) (n : ℕ) (x : OCh k X (n + 1))
    (hx : x ∈ Finsupp.supported k k {s | ∀ i, s i ∈ M})
    (hdx : bd k X n x ∈ LinearMap.range (Jm k f n) ⊔ coKer k τ H n) :
    ∃ y ∈ Finsupp.supported k k {s | ∀ i, s i ∈ M}, ∃ x',
      x - Jm k f (n + 1) x' - bd k X (n + 1) y ∈ coKer k τ H (n + 1) := by
  have hU g x : τ g x ∈ Set.range f ↔ x ∈ Set.range f := ⟨fun ⟨y, h⟩ => ⟨ρ g⁻¹ y, by
    rw [hf, h, ← RelIso.mul_apply, ← map_mul]; simp⟩, fun ⟨y, h⟩ => ⟨ρ g y, by rw [hf, h]⟩⟩
  obtain ⟨S, h1, h2, h3, h4⟩ := contraction hτ hM hU hrel (n + 3)
  have he {n} (x : OCh k X n) : Px k X n x ∈ KH (mv k τ) H ↔ x ∈ coKer k τ H n :=
    Ph_coKer (f := RelEmbedding.refl _) (fun _ _ => rfl) H n x
  have hX : Px k X _ x ∈ CC k M ⊓ Finsupp.supported k k {l | l.length < n + 3} := by
    rw [CC, ← Finsupp.supported_inter]
    refine Finsupp.supported_mono ?_
      ((Finsupp.lmapDomain_supported _ _ _ _).le (Submodule.mem_map_of_mem hx))
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨⟨List.pairwise_ofFn.2 fun _ _ h => s.strictMono h, fun _ h => ?_⟩, by simp⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h; exact hs i
  obtain ⟨_, ⟨u, rfl⟩, κ, hκ, e⟩ := Submodule.mem_sup.1 hdx
  have h5 : S (dd k X (Px k X _ x)) ∈ KH (mv k τ) H := by
    rw [dd_Ph, ← e, map_add, Px_Jm, map_add, h3 _ (Ph_mem f n u), zero_add]
    exact KH_map S h1 ((he κ).2 hκ)
  obtain ⟨x', hx'⟩ := Ph_surj f (n + 1) _ (h4 _ hX)
  obtain ⟨y, hy⟩ := Ph_surj (k := k) (RelEmbedding.refl (· ≤ ·) : X ↪o X) (n + 2)
    (S (Px k X _ x)) (CC_mono M _ (fun q _ => Set.mem_range.2 ⟨q, rfl⟩) (h2 _ hX.1))
  refine ⟨y, fun s hs => ?_, -x', ?_⟩
  · have h6 : Px k X _ y ∈ CC k M := hy ▸ map_mem _ _ _ (fun l hl => by
      rw [pr_single]; split_ifs
      exacts [Finsupp.single_mem_supported k _ hl, zero_mem _]) _ (h2 _ hX.1)
    have h7 := (h6 (Finsupp.mem_support_iff.2 ((Finsupp.mapDomain_apply_of_injective
      (code_inj _ _) y s).trans_ne (Finsupp.mem_support_iff.1 hs)))).2
    exact fun i => h7 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  · rw [← he, map_sub, map_sub, Px_Jm, map_neg, hx', ← dd_Ph, hy, dd_pr]
    convert KH_map (pr k X (n + 2)) (pr_mv τ _) h5 using 1
    rw [map_sub, map_add, pr_Ph]; abel

end Coinvariants

section Telescope

variable {A : ℕ → Type} [∀ n, PartialOrder (A n)] {P : ∀ n, A (n + 1) → Prop}

/-- The telescope of the correspondences `A n ← {e : A (n + 1) // P n e} → A (n + 1)`. -/
private inductive TQ (r : ∀ n, {e // P n e} →o A n) : Type
  | a (n : ℕ) (x : A n) : TQ r
  | b (n : ℕ) (x : {e // P n e}) : TQ r

variable {r : ∀ n, {e // P n e} →o A n}

private inductive TLe : TQ r → TQ r → Prop
  | aa (n x y) : x ≤ y → TLe (.a n x) (.a n y)
  | bb (n x y) : x ≤ y → TLe (.b n x) (.b n y)
  | br (n x y) : r n x ≤ y → TLe (.b n x) (.a n y)
  | bi (n x y) : x.1 ≤ y → TLe (.b n x) (.a (n + 1) y)

private instance : PartialOrder (TQ r) where
  le := TLe
  le_refl q := by cases q <;> constructor <;> rfl
  le_trans _ _ _ h1 h2 := by
    cases h1 <;> cases h2 <;> constructor <;>
      first | exact le_trans ‹_› ‹_› | exact ((r _).monotone ‹_›).trans ‹_›
  le_antisymm _ _ h1 h2 := by cases h1 <;> cases h2 <;> congr <;> exact le_antisymm ‹_› ‹_›

/-- The stage `A n`. -/
private def fA (r : ∀ n, {e // P n e} →o A n) (n : ℕ) : A n ↪o TQ r :=
  .ofMapLEIff (.a n) fun _ _ => ⟨fun h => by cases h; assumption, .aa _ _ _⟩

private def lv : TQ r → ℕ
  | .a n _ => 2 * n
  | .b n _ => 2 * n + 1

private theorem TLe.lt {p q : TQ r} (h : TLe p q) (h' : lv p ≠ lv q) : p < q :=
  lt_of_le_of_ne h (ne_of_apply_ne lv h')

/-- The finite telescope is acyclic relative to its last stage. -/
private theorem rel_lv {k : Type*} [CommRing k] (hcell : ∀ n a, Acyc k {e // r n e ≤ a}) (m : ℕ) :
    ChRel (CC k) (dd k (TQ r)) {q | lv q ≤ 2 * m} (Set.range (fA r m)) := by
  let L t : Set (TQ r) := {q | t ≤ lv q ∧ lv q ≤ 2 * m}
  have hr {t} (ht : t ≤ 2 * m) : Set.range (fA r m) ⊆ L t := by
    rintro _ ⟨x, rfl⟩; exact ⟨ht, le_rfl⟩
  suffices h : ChRel (CC k) (dd k (TQ r)) (L 0) (Set.range (fA r m)) by simpa [L] using h
  refine Nat.decreasingInduction (motive := fun t _ => ChRel (CC k) (dd k (TQ r)) (L t)
    (Set.range (fA r m))) (fun t ht ih x hx hdx => ?_) (fun x hx _ => ⟨0, zero_mem _, ?_⟩)
    (Nat.zero_le (2 * m))
  · have hs : L (t + 1) ⊆ L t := fun q h => ⟨Nat.le_of_succ_le h.1, h.2⟩
    have hlv q (h : q ∈ L t) (h' : q ∉ L (t + 1)) : lv q = t := by
      by_contra hq; exact h' ⟨lt_of_le_of_ne h.1 (Ne.symm hq), h.2⟩
    have step : ChRel (CC k) (dd k (TQ r)) (L t) (L (t + 1)) := by
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' t
      · refine rel_down _ _ hs (fun q h h' u hu hlt => ?_) fun q h h' => ?_ <;>
          have hq := hlv q h h'
        · have := hu.1
          cases hlt.le <;> simp only [lv] at * <;> omega
        · obtain ⟨n, x⟩ | ⟨n, x⟩ := q <;> simp only [lv] at hq
          · obtain rfl : n = j := by omega
            convert ac_range_of_acyc (.ofMapLEIff (fun e : {e // r n e ≤ x} => TQ.b n e.1)
              fun _ _ => ⟨fun h => by cases h; assumption, TLe.bb _ _ _⟩) (hcell n x) using 1
            ext q
            refine ⟨fun ⟨hu, hlt⟩ => ?_, ?_⟩
            · have := hu.1
              cases (Set.mem_Iio.1 hlt).le <;> simp only [lv] at this
              · omega
              · exact ⟨⟨_, ‹_›⟩, rfl⟩
              · omega
            · rintro ⟨e, rfl⟩
              exact ⟨⟨le_rfl, ht⟩, (TLe.br _ _ _ e.2).lt (by simp [lv])⟩
          · omega
      · refine rel_up _ _ hs (fun q h h' u hu hlt => ?_) fun q h h' => ?_ <;>
          have hq := hlv q h h'
        · have := hu.1
          cases hlt.le <;> simp only [lv] at * <;> omega
        · obtain ⟨n, x⟩ | ⟨n, x⟩ := q <;> simp only [lv] at hq
          · omega
          · obtain rfl : n = j := by omega
            refine ac_cone _ (.a (n + 1) x.1) ⟨⟨le_rfl, ht⟩,
              (TLe.bi _ _ _ le_rfl).lt (by simp [lv, mul_add])⟩ ?_
            rintro q ⟨hu, hlt⟩
            have := hu.1
            cases (Set.mem_Ioi.1 hlt).le <;> simp only [lv] at this
            · omega
            · omega
            · exact TLe.aa _ _ _ ‹_›
    obtain ⟨z, hz, h⟩ := step x hx (CC_mono _ _ (hr ht) hdx)
    obtain ⟨z', hz', h'⟩ := ih _ h (by rwa [map_sub, dd_dd, sub_zero])
    exact ⟨z + z', add_mem hz (CC_mono _ _ hs hz'), by rwa [map_add, ← sub_sub]⟩
  · rw [map_zero, sub_zero]
    refine CC_mono _ _ ?_ hx
    rintro (⟨n, x⟩ | ⟨n, x⟩) ⟨h, h'⟩ <;> simp only [lv] at h h'
    · obtain rfl : n = m := by omega
      exact ⟨x, rfl⟩
    · omega

end Telescope
section Duality

variable {k Q : Type*} [Field k] [PartialOrder Q]

private def pt (q : Q) : Fin (0 + 1) ↪o Q :=
  .ofMapLEIff (fun _ => q) fun a b => by simp [Subsingleton.elim (α := Fin 1) a b]

private theorem bd_single (n : ℕ) (s : Fin (n + 1 + 1) ↪o Q) (c : k) :
    bd k Q n (Finsupp.single s c) = ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) •
      Finsupp.single ((Fin.succAboveOrderEmb i).trans s) c := by simp [bd]

private theorem pt_eta (s : Fin (0 + 1) ↪o Q) : s = pt (s 0) :=
  DFunLike.ext _ _ fun j => by rw [Subsingleton.elim (α := Fin 1) j 0]; rfl

private theorem bd_ed (s : Fin (0 + 1 + 1) ↪o Q) (c : k) : bd k Q 0 (Finsupp.single s c) =
    Finsupp.single (pt (s 1)) c - Finsupp.single (pt (s 0)) c := by
  rw [bd_single, Fin.sum_univ_two, pt_eta (.trans _ s), pt_eta ((Fin.succAboveOrderEmb 1).trans s)]
  simp [sub_eq_add_neg]

/-- Exactness in degree zero from connectedness. -/
private theorem exact_zero (hc : ∀ f : Q → k, (∀ a a', a ≤ a' → f a = f a') → ∀ a a', f a = f a')
    (q : Q) (x : OCh k Q 0) (hx : (x.sum fun _ c => c) = 0) : ∃ y, bd k Q 0 y = x := by
  by_contra hne
  obtain ⟨φ, h2, h3⟩ := Submodule.exists_le_ker_of_notMem (p := LinearMap.range (bd k Q 0)) hne
  have h4 := hc (fun q => φ (Finsupp.single (pt q) 1)) (fun a a' h => by
    rcases h.eq_or_lt with rfl | h
    · rfl
    · have := h3 ⟨Finsupp.single (.ofStrictMono ![a, a'] (by simpa [StrictMono])) 1, rfl⟩
      rw [LinearMap.mem_ker, bd_ed, map_sub, sub_eq_zero] at this
      exact this.symm)
  have h5 : φ = Finsupp.linearCombination k fun _ => φ (Finsupp.single (pt q) 1) :=
    Finsupp.lhom_ext' fun s => LinearMap.ext_ring (by simpa [← pt_eta] using h4 (s 0) q)
  refine h2 ?_
  rw [h5, Finsupp.linearCombination_apply]; simp [← Finsupp.sum_mul, hx]

/-- Exactness in degree one from the vanishing of closed functions modulo exact ones. -/
private theorem exact_one
    (hc : ∀ c : Q → Q → k, (∀ a a' a'', a ≤ a' → a' ≤ a'' → c a a' + c a' a'' = c a a'') →
      ∃ h : Q → k, ∀ a a', a ≤ a' → c a a' = h a' - h a)
    (x : OCh k Q 1) (hx : bd k Q 0 x = 0) : ∃ y, bd k Q 1 y = x := by
  classical
  by_contra hne
  obtain ⟨φ, h2, h3⟩ := Submodule.exists_le_ker_of_notMem (p := LinearMap.range (bd k Q 1)) hne
  let ed (p q : Q) (h : p < q) : Fin (0 + 1 + 1) ↪o Q :=
    .ofStrictMono ![p, q] (by simpa [StrictMono])
  let c p q := if h : p < q then φ (Finsupp.single (ed p q h) 1) else 0
  have c1 (s : Fin (1 + 1) ↪o Q) : φ (Finsupp.single s 1) = c (s 0) (s 1) := by
    simp only [c, dite_eq_left (s.strictMono (by decide : (0 : Fin 2) < 1))]
    congr 2; ext j; fin_cases j <;> rfl
  have c0 p : c p p = 0 := by simp [c]
  obtain ⟨h, hh⟩ := hc c (fun a a' a'' h h' => by
    rcases h.eq_or_lt with rfl | h
    · rw [c0, zero_add]
    rcases h'.eq_or_lt with rfl | h'
    · rw [c0, add_zero]
    have := h3 ⟨Finsupp.single (.ofStrictMono ![a, a', a''] (by
      simp [StrictMono, Fin.forall_fin_succ, h, h', h.trans h'])) 1, rfl⟩
    rw [LinearMap.mem_ker, bd_single, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul,
      map_smul, c1, c1, c1] at this
    have : (-1 : k) ^ 0 • c a' a'' + (-1 : k) ^ 1 • c a a'' + (-1 : k) ^ 2 • c a a' = 0 := this
    simp only [smul_eq_mul] at this
    linear_combination this)
  have h5 : φ = (Finsupp.linearCombination k fun s : Fin (0 + 1) ↪o Q => h (s 0)) ∘ₗ bd k Q 0 :=
    Finsupp.lhom_ext' fun s => LinearMap.ext_ring (by
      have := hh _ _ (s.monotone (by decide : (0 : Fin 2) ≤ 1))
      simpa [bd_ed, c1, pt] using this)
  exact h2 (by rw [h5, LinearMap.comp_apply, hx, map_zero])

end Duality

section

open Finsupp

namespace LCov

variable {S : Set Pt} {Γ : Type} [Group Γ] (C : LCov S Γ)

/-- The lattice points of the block with least corner `a` spanned by the directions in `J`. -/
private def box (a : Pt) (J : Finset (Fin 3))
    : Set Pt := {w | ∀ i, w i = a i ∨ (i ∈ J ∧ w i = a i + 1)}

/-- A set of vertices of the cover that is a lift of a block contained in `S`. -/
private def IsCell (A : Set C.X) : Prop :=
  Set.InjOn C.pr A ∧ (∃ a J, C.pr '' A = box a J) ∧
    ∀ i, ∀ x ∈ A, ∀ y ∈ A, C.pr y = C.pr x + ev i → C.N i x y

/-- The cell poset, ordered by inclusion of vertex sets. -/
private abbrev Cell := {A : Set C.X // C.IsCell A}

private theorem isCell_image (g : Γ) {A : Set C.X} (h : C.IsCell A) : C.IsCell (C.ρ g '' A) := by
  obtain ⟨h1, ⟨a, J, h2⟩, h3⟩ := h
  refine ⟨?_, ⟨a, J, by simp only [← h2, Set.image_image, C.pr_ρ]⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [h1 hx hy (by simpa only [C.pr_ρ] using hxy)]
  · rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact C.N_ρ i g x y (h3 i x hx y hy (by simpa only [C.pr_ρ] using hxy))

/-- The action on cells. -/
private def actHom : Γ →* (C.Cell ≃o C.Cell) where
  toFun g :=
    { toFun A := ⟨C.ρ g '' A.1, C.isCell_image g A.2⟩
      invFun A := ⟨C.ρ g⁻¹ '' A.1, C.isCell_image g⁻¹ A.2⟩
      left_inv A := Subtype.ext (by simp [Set.image_image])
      right_inv A := Subtype.ext (by simp [Set.image_image])
      map_rel_iff' := Set.image_subset_image_iff (C.ρ g).injective }
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [Set.image_image]

private theorem mem_box (a : Pt) (J : Finset (Fin 3)) : a ∈ box a J := fun _ => Or.inl rfl

private theorem actHom_free (g : Γ) (A : C.Cell) (h : C.actHom g A = A) : g = 1 := by
  obtain ⟨A, h1, ⟨a, J, h2⟩, h3⟩ := A
  obtain ⟨x, hx, -⟩ : a ∈ C.pr '' A := h2 ▸ mem_box a J
  have h' : C.ρ g '' A = A := congrArg Subtype.val h
  have hgx : C.ρ g x ∈ A := h' ▸ Set.mem_image_of_mem _ hx
  exact C.free g x (h1 hgx hx (C.pr_ρ g x))

private theorem add_ev_mem_box {a : Pt} {J : Finset (Fin 3)} {i : Fin 3} (hi : i ∈ J) :
    a + ev i ∈ box a J := fun j => by by_cases hj : j = i <;> simp_all [ev]

private theorem box_dirs {a b : Pt} {J K : Finset (Fin 3)} (h : box a J ⊆ box b K)
    : J ⊆ K := fun i hi => by
  have h1 := h (mem_box a J) i
  have h3 := h (add_ev_mem_box hi) i
  simp only [ev, Pi.add_apply, Pi.single_eq_same] at h3
  grind

private theorem box_eq {a b : Pt} {J : Finset (Fin 3)} (h : box a J ⊆ box b J)
    : a = b := funext fun i => by
  have h1 := h (mem_box a J) i
  by_cases hi : i ∈ J
  · have h3 := h (add_ev_mem_box hi) i
    simp only [ev, Pi.add_apply, Pi.single_eq_same] at h3
    omega
  · simpa [hi] using h1

/-- The least corner of a cell. -/
private noncomputable def bas (A : C.Cell) : Pt := A.2.2.1.choose

/-- The directions of a cell. -/
private noncomputable def dirs (A : C.Cell) : Finset (Fin 3) := A.2.2.1.choose_spec.choose

private theorem image_box (A : C.Cell) : C.pr '' A.1 = box (C.bas A) (C.dirs A) :=
  A.2.2.1.choose_spec.choose_spec

/-- A cell is determined by its image and one of its vertices. -/
private theorem cell_sub {A B : C.Cell} {x : C.X} (hA : x ∈ A.1) (hB : x ∈ B.1)
    (h : C.pr '' A.1 = C.pr '' B.1) : A.1 ⊆ B.1 := by
  have key (T : Finset (Fin 3)) : ∀ y ∈ A.1, (∀ i ∉ T, C.pr y i = C.pr x i) → y ∈ B.1 := by
    induction T using Finset.induction_on with
    | empty => exact fun y hy hT => A.2.1 hy hA (funext fun i => hT i (by simp)) ▸ hB
    | insert i T _ ih =>
      intro y hy hT
      have hy1 : C.pr y ∈ C.pr '' A.1 := Set.mem_image_of_mem _ hy
      have hx1 : C.pr x ∈ C.pr '' A.1 := Set.mem_image_of_mem _ hA
      obtain ⟨z, hz, hzy⟩ : C.pr y ∈ C.pr '' B.1 := h ▸ hy1
      rw [image_box] at hy1 hx1
      obtain ⟨w, hw, e⟩ : Function.update (C.pr y) i (C.pr x i) ∈ C.pr '' A.1 := by
        rw [image_box]
        intro j; have := hy1 j; have := hx1 j; grind [Function.update_apply]
      have hB' := ih w hw fun j hj => by
        rw [e, Function.update_apply]
        split_ifs with hi
        exacts [hi ▸ rfl, hT j (by simp [hi, hj])]
      have h3 : C.pr y = C.pr w ∨ C.pr y = C.pr w + ev i ∨ C.pr w = C.pr y + ev i := by
        have := hy1 i; have := hx1 i
        simp only [e, funext_iff, ev, Pi.add_apply, Pi.single_apply, Function.update_apply]
        grind
      rcases h3 with h3 | h3 | h3
      · exact A.2.1 hy hw h3 ▸ hB'
      · exact (C.N_ex i w (h3 ▸ C.pr_mem y)).unique (B.2.2.2 i w hB' z hz (hzy.trans h3))
          (A.2.2.2 i w hw y hy h3) ▸ hz
      · exact (C.N_ex' i w (by rw [h3, add_sub_cancel_right]; exact C.pr_mem y)).unique
          (B.2.2.2 i z hz w hB' (hzy.symm ▸ h3)) (A.2.2.2 i y hy w hw h3) ▸ hz
  exact fun y hy => key Finset.univ y hy (by simp)

/-- Twice the centre of a cell. -/
private noncomputable def pos (A : C.Cell) (i : Fin 3)
    : ℤ := 2 * C.bas A i + if i ∈ C.dirs A then 1 else 0

/-- The centres of comparable cells. -/
private theorem pos_of_le {A B : C.Cell} (h : A ≤ B) (i : Fin 3) :
    (i ∈ C.dirs A → i ∈ C.dirs B) ∧ if i ∈ C.dirs B ∧ i ∉ C.dirs A then
      C.pos A i = C.pos B i + 1 ∨ C.pos A i = C.pos B i - 1 else C.pos A i = C.pos B i := by
  have h1 : C.pr '' A.1 ⊆ C.pr '' B.1 := Set.image_mono h
  rw [image_box, image_box] at h1
  have h2 := h1 (mem_box _ _) i
  have h3 := fun hi => h1 (add_ev_mem_box (i := i) hi) i
  simp only [ev, Pi.add_apply, Pi.single_eq_same] at h3
  have h4 := @box_dirs _ _ _ _ h1 i
  unfold pos
  grind

private theorem eq_of_pos {A A' B : C.Cell} (h : A ≤ B ∧ A' ≤ B ∨ B ≤ A ∧ B ≤ A')
    (hp : ∀ i, C.pos A i = C.pos A' i) : A = A' := by
  have h1 : ∀ i, (i ∈ C.dirs A ↔ i ∈ C.dirs A') ∧ C.bas A i = C.bas A' i := fun i => by
    have := hp i; unfold pos at this; grind
  have e : C.pr '' A.1 = C.pr '' A'.1 := by
    rw [image_box, image_box, funext fun i => (h1 i).2, Finset.ext fun i => (h1 i).1]
  have hne (A : C.Cell) : ∃ x, x ∈ A.1 :=
    ((C.image_box A).symm.subset (mem_box _ _)).imp fun _ h => h.1
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ A.1, x ∈ A'.1 := by
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain ⟨x, hx⟩ := hne A
      obtain ⟨y, hy, hxy⟩ : C.pr x ∈ C.pr '' A'.1 := e ▸ Set.mem_image_of_mem _ hx
      exact ⟨x, hx, B.2.1 (h' hy) (h hx) hxy ▸ hy⟩
    · exact (hne B).imp fun x hx => ⟨h hx, h' hx⟩
  exact Subtype.ext ((C.cell_sub hx hx' e).antisymm (C.cell_sub hx' hx e.symm))

private theorem dirs_lt {A B : C.Cell} (h : A < B) : C.dirs A ⊂ C.dirs B := by
  have hs : C.dirs A ⊆ C.dirs B := fun i => (C.pos_of_le h.le i).1
  refine hs.ssubset_of_ne fun e => h.ne (C.eq_of_pos (.inl ⟨h.le, le_rfl⟩) fun i => ?_)
  grind [C.pos_of_le h.le i]

private theorem card_lt {A B : C.Cell} (h : A < B) : (C.dirs A).card < (C.dirs B).card :=
  Finset.card_lt_card (C.dirs_lt h)

private theorem card_le (A : C.Cell) : (C.dirs A).card ≤ 3 := by
  simpa using Finset.card_le_univ (C.dirs A)

/-- One more direction. -/
private theorem dirs_succ {A B : C.Cell} (h : A < B) (hc : (C.dirs B).card = (C.dirs A).card + 1) :
    ∃ k, k ∉ C.dirs A ∧ insert k (C.dirs A) = C.dirs B :=
  Finset.exists_eq_insert_iff.2 ⟨(C.dirs_lt h).1, hc.symm⟩

/-- The centre of a cell, evaluated at a generic functional. -/
private noncomputable def val (A : C.Cell) : ℤ := C.pos A 0 + 3 * C.pos A 1 + 9 * C.pos A 2

private theorem val_add {A B X Y : C.Cell} (h
    : ∀ i, C.pos A i + C.pos B i = C.pos X i + C.pos Y i) :
    C.val A + C.val B = C.val X + C.val Y := by
  unfold val; linarith [h 0, h 1, h 2]

private theorem val_ne {A B : C.Cell} (h : A < B) (hc : (C.dirs B).card = (C.dirs A).card + 1) :
    C.val A ≠ C.val B := by
  obtain ⟨k, hk, e⟩ := C.dirs_succ h hc
  have p (i) := (C.pos_of_le h.le i).2
  have q (i) : (i ∈ C.dirs B ∧ i ∉ C.dirs A) ↔ i = k := by grind
  simp only [q] at p
  have p0 := p 0; have p1 := p 1; have p2 := p 2
  unfold val
  fin_cases k <;> simp at p0 p1 p2 <;> omega

/-- The two ends of an edge and the two cubes at a square. -/
private theorem val_end {A A' B : C.Cell} (hne : A ≠ A')
    (h : A < B ∧ A' < B ∧ (C.dirs B).card = 1 ∨ B < A ∧ B < A' ∧ (C.dirs B).card = 2) :
    C.val A + C.val A' = C.val B + C.val B := C.val_add fun i => by
  obtain ⟨m, hm⟩ : ∃ i, C.pos A i ≠ C.pos A' i := by
    by_contra! hp
    exact hne (C.eq_of_pos (h.imp (fun h => ⟨h.1.le, h.2.1.le⟩) fun h => ⟨h.1.le, h.2.1.le⟩) hp)
  rcases h with ⟨h, h', hc⟩ | ⟨h, h', hc⟩ <;> have c := C.card_lt h <;> have c' := C.card_lt h'
  · have e : C.dirs A = ∅ := Finset.card_eq_zero.1 (by omega)
    have e' : C.dirs A' = ∅ := Finset.card_eq_zero.1 (by omega)
    obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hc
    grind [C.pos_of_le h.le i, C.pos_of_le h'.le i, C.pos_of_le h.le m, C.pos_of_le h'.le m]
  · have a := C.card_le A
    have a' := C.card_le A'
    obtain ⟨k, hk, e⟩ := C.dirs_succ h (by omega)
    have e' : C.dirs A' = C.dirs A := by
      rw [(Finset.card_eq_iff_eq_univ _).1 (by rw [Fintype.card_fin]; omega : (C.dirs A).card = _),
        (Finset.card_eq_iff_eq_univ _).1 (by rw [Fintype.card_fin]; omega : (C.dirs A').card = _)]
    grind [C.pos_of_le h.le i, C.pos_of_le h'.le i, C.pos_of_le h.le m, C.pos_of_le h'.le m]

/-- The two cells strictly between cells whose dimensions differ by two. -/
private theorem val_between {A B B' D : C.Cell} (h : A < B) (h' : A < B') (g : B < D) (g' : B' < D)
    (hne : B ≠ B') (hD : (C.dirs D).card = (C.dirs A).card + 2) :
    C.val B + C.val B' = C.val A + C.val D := C.val_add fun i => by
  obtain ⟨m, hm⟩ : ∃ i, C.pos B i ≠ C.pos B' i := by
    by_contra! hp
    exact hne (C.eq_of_pos (.inl ⟨g.le, g'.le⟩) hp)
  have := C.card_lt h; have := C.card_lt h'; have := C.card_lt g; have := C.card_lt g'
  obtain ⟨k, hk, e⟩ := C.dirs_succ h (by omega)
  obtain ⟨k', hk', e'⟩ := C.dirs_succ h' (by omega)
  obtain ⟨l, hl, f⟩ := C.dirs_succ g (by omega)
  obtain ⟨l', hl', f'⟩ := C.dirs_succ g' (by omega)
  grind [C.pos_of_le h.le i, C.pos_of_le h'.le i, C.pos_of_le h.le m, C.pos_of_le h'.le m,
    C.pos_of_le g.le i, C.pos_of_le g'.le i, C.pos_of_le g.le m, C.pos_of_le g'.le m]

/-- The dimension grows along a flag. -/
private theorem le_card {n : ℕ} (s : Fin (n + 1) ↪o C.Cell) (j : Fin (n + 1)) :
    (j : ℕ) ≤ (C.dirs (s j)).card := by
  induction j using Fin.induction with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    exact ih.trans_lt (C.card_lt (s.strictMono j.castSucc_lt_succ))

private theorem chain_empty (n : ℕ) (hn : 3 < n) : IsEmpty (Fin (n + 1) ↪o C.Cell) :=
  ⟨fun s => by simpa using hn.trans_le ((C.le_card s (Fin.last n)).trans (C.card_le _))⟩

private theorem flag_dim (u : Fin 4 ↪o C.Cell) (j : Fin 4) : (C.dirs (u j)).card = j := by
  have h {i j : Fin 4} (hij : i < j) := C.card_lt (u.strictMono hij)
  have h0 := h (i := 0) (j := 1) (by decide)
  have h1 := h (i := 1) (j := 2) (by decide)
  have h2 := h (i := 2) (j := 3) (by decide)
  have h3 := C.card_le (u 3)
  fin_cases j <;> dsimp <;> omega

/-- The orbit relation on simplices. -/
private def orel (B : Subgroup Γ) (n : ℕ) : Setoid (Fin (n + 1) ↪o C.Cell) where
  r s t := ∃ g ∈ B, t = s.trans (C.actHom g).toOrderEmbedding
  iseqv :=
    { refl s := ⟨1, B.one_mem, by rw [map_one]; rfl⟩
      symm := by
        rintro s _ ⟨g, hg, rfl⟩
        exact ⟨g⁻¹, B.inv_mem hg, by ext; simp [actHom, Set.image_image]⟩
      trans := by
        rintro s _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨h * g, B.mul_mem hh hg, by rw [map_mul]; rfl⟩ }

/-- The orbit of a simplex. -/
private abbrev q (B : Subgroup Γ) (n : ℕ) := Quotient.mk (C.orel B n)

/-- The coinvariants are the chains on the orbits. -/
private theorem mem_coKer {p : ℕ} (B : Subgroup Γ) {n : ℕ} (x : OCh (ZMod p) C.Cell n) :
    x ∈ coKer (ZMod p) C.actHom B n ↔ x.mapDomain (C.q B n) = 0 := by
  constructor
  · refine fun h => (Submodule.span_le (p := LinearMap.ker (lmapDomain _ _ _))).2 ?_ h
    rintro _ ⟨g, hg, s, rfl⟩
    have e : C.q B n ∘ (fun s => s.trans (C.actHom g).toOrderEmbedding) = C.q B n :=
      funext fun s => (Quotient.sound (s := C.orel B n) ⟨g, hg, rfl⟩).symm
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, moveCh, lmapDomain_apply, lmapDomain_apply,
      lmapDomain_apply, ← mapDomain_comp, e, sub_self]
  · intro h
    have h' : (x.mapDomain (C.q B n)).mapDomain Quotient.out - x ∈ coKer (ZMod p) C.actHom B n := by
      clear h
      induction x using induction_linear with
      | zero => simp
      | add x y hx hy => simpa only [mapDomain_add, add_sub_add_comm] using add_mem hx hy
      | single s c =>
        obtain ⟨g, hg, e⟩ := (C.orel B n).symm (Quotient.mk_out (s := C.orel B n) s)
        exact Submodule.subset_span ⟨g, hg, single s c, by simp [moveCh, e]⟩
    simpa [h] using h'

/-- A top-dimensional chain of the quotient by `B` with zero boundary vanishes. -/
private theorem top_cell {p : ℕ} [Fact p.Prime] (hS : S.Finite) (B : Subgroup Γ)
    (x : OCh (ZMod p) C.Cell 3)
    (hx : bd (ZMod p) C.Cell 2 x ∈ coKer (ZMod p) C.actHom B 2) :
    x ∈ coKer (ZMod p) C.actHom B 3 := by
  classical
  rw [mem_coKer] at hx ⊢
  set y := x.mapDomain (C.q B 3) with hy
  -- a flag in the support has a neighbour in the support across each face
  have nb (s : Fin 4 ↪o C.Cell) (hs : y (C.q B 3 s) ≠ 0) (i : Fin 4) :
      ∃ t : Fin 4 ↪o C.Cell, y (C.q B 3 t) ≠ 0 ∧ t ≠ s ∧ ∀ j ≠ i, t j = s j := by
    by_contra! hcon
    let d (j : Fin 4) : Quotient (C.orel B 3) → Quotient (C.orel B 2) :=
      Quotient.map (fun s => (Fin.succAboveOrderEmb j).trans s) (by
        rintro s _ ⟨g, hg, rfl⟩; exact ⟨g, hg, rfl⟩)
    have h1 : ∑ j : Fin 4, (-1 : ZMod p) ^ (j : ℕ) • y.mapDomain (d j) = 0 := by
      rw [← hx, bd]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, lmapDomain_apply, mapDomain_finsetSum,
        mapDomain_smul, hy, ← mapDomain_comp]
      rfl
    have h2 (j u) (hu : y u ≠ 0) (e : d j u = d i (C.q B 3 s)) : j = i ∧ u = C.q B 3 s := by
      induction u using Quotient.ind with | _ v
      obtain ⟨g, hg, e⟩ := Quotient.exact e
      rw [show Quotient.mk (C.orel B 3) v = _ from
        Quotient.sound (b := v.trans (C.actHom g).toOrderEmbedding) ⟨g, hg, rfl⟩] at hu ⊢
      have e' (m) : v.trans (C.actHom g).toOrderEmbedding (j.succAbove m) = s (i.succAbove m) :=
        (DFunLike.congr_fun e m).symm
      obtain rfl : j = i := Fin.succAbove_left_injective <| funext fun m => Fin.ext <| by
        rw [← C.flag_dim (v.trans (C.actHom g).toOrderEmbedding), e', C.flag_dim]
      by_contra h
      obtain ⟨m, hm, h⟩ := hcon _ hu fun h' => h ⟨rfl, congrArg _ h'⟩
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hm
      exact h (e' m)
    have h3 := DFunLike.congr_fun h1 (d i (C.q B 3 s))
    simp only [finsetSum_apply, Finsupp.smul_apply, mapDomain, Finsupp.single_apply, sum] at h3
    rw [Finset.sum_eq_single i, Finset.sum_eq_single (C.q B 3 s)] at h3
    · exact hs (by simpa using h3)
    · exact fun u hu hne => ite_eq_right fun e => hne (h2 i u (by simpa using hu) e).2
    · simp
    · exact fun j _ hj => by
        rw [Finset.sum_eq_zero, smul_zero]
        exact fun u hu => ite_eq_right fun e => hj (h2 j u (by simpa using hu) e).1
    · simp
  by_contra h0
  obtain ⟨u, hu⟩ := ne_iff.1 h0
  induction u using Quotient.ind with | _ s₀
  obtain ⟨M, hM⟩ := (hS.image fun v => 2 * v 0 + 6 * v 1 + 18 * v 2).bddAbove
  have hM (A : C.Cell) : C.val A ≤ M + 13 := by
    obtain ⟨v, -, hv⟩ := (C.image_box A).ge (mem_box _ _)
    have := hM ⟨_, C.pr_mem v, rfl⟩
    simp only [hv] at this
    unfold val pos
    split_ifs <;> omega
  obtain ⟨m, ⟨s, hs, rfl⟩, hm⟩ := Int.exists_greatest_of_bdd
    (P := fun m => ∃ s : Fin 4 ↪o C.Cell, y (C.q B 3 s) ≠ 0 ∧ ∑ i, C.val (s i) = m)
    ⟨4 * (M + 13), by
      rintro _ ⟨s, -, rfl⟩
      exact (Finset.sum_le_card_nsmul _ _ _ fun i _ => hM (s i)).trans (by simp)⟩ ⟨_, s₀, hu, rfl⟩
  have F (j) : ∃ c, s j ≠ c ∧ C.val c ≤ C.val (s j) ∧ (∀ i < j, s i < c) ∧ ∀ i > j, c < s i := by
    obtain ⟨t, ht, hne, e⟩ := nb s hs j
    refine ⟨t j, fun h => hne (RelEmbedding.ext fun i => ?_), ?_,
      fun i hi => e i hi.ne ▸ t.strictMono hi, fun i hi => e i hi.ne' ▸ t.strictMono hi⟩
    · by_cases hi : i = j
      exacts [hi ▸ h.symm, e i hi]
    · have := hm _ ⟨t, ht, rfl⟩
      rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _
        (Finset.mem_univ j), Finset.sum_congr rfl fun i hi => by
          rw [e i (Finset.ne_of_mem_erase hi)], add_le_add_iff_right] at this
  obtain ⟨c0, n0, v0, -, h0⟩ := F 0
  obtain ⟨c1, n1, v1, l1, h1⟩ := F 1
  obtain ⟨c2, n2, v2, l2, h2⟩ := F 2
  obtain ⟨c3, n3, v3, l3, -⟩ := F 3
  have lt {i j : Fin 4} (h : i < j) : s i < s j := s.strictMono h
  have hd := C.flag_dim s
  have g0 := C.val_end n0 (.inl ⟨lt (by decide), h0 1 (by decide), hd 1⟩)
  have g1 := C.val_between (lt (by decide)) (l1 0 (by decide)) (lt (by decide)) (h1 2 (by decide))
    n1 (by rw [hd, hd]; rfl)
  have g2 := C.val_between (lt (by decide)) (l2 1 (by decide)) (lt (by decide)) (h2 3 (by decide))
    n2 (by rw [hd, hd]; rfl)
  have g3 := C.val_end n3 (.inr ⟨lt (by decide), l3 2 (by decide), hd 2⟩)
  exact C.val_ne (lt (i := 0) (j := 1) (by decide)) (by rw [hd, hd]; rfl) (by omega)

end LCov

end

section

open Finsupp

local notation "δ " b:max => single b 1

section Compare

variable {k β V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

local notation "Sp" => supported k k

private theorem ca_map {S : Set β} {x : β →₀ k} (hx : x ∈ Sp S) (L : (β →₀ k) →ₗ[k] V)
    (W : Submodule k V) (h : ∀ l ∈ S, L (δ l) ∈ W) : L x ∈ W := by
  rw [supported_eq_span_single] at hx
  exact (Submodule.span_le (p := W.comap L)).2 (Set.forall_mem_image.2 h) hx

private theorem ca_map_mem (S : Set β) (L : (β →₀ k) →ₗ[k] V) (W : Submodule k V)
    (h : ∀ l ∈ S, L (δ l) ∈ W) : ∀ x ∈ Sp S, L x ∈ W := fun _ hx => ca_map hx L W h

private theorem ca_eq {S : Set β} {x : β →₀ k} (hx : x ∈ Sp S) (L M : (β →₀ k) →ₗ[k] V)
    (h : ∀ l ∈ S, L (δ l) = M (δ l)) : L x = M x := by
  rw [supported_eq_span_single] at hx
  exact LinearMap.eqOn_span (Set.forall_mem_image.2 h) hx

private theorem ca_eqOn (S : Set β) (L M : (β →₀ k) →ₗ[k] V) (h : ∀ l ∈ S, L (δ l) = M (δ l)) :
    ∀ x ∈ Sp S, L x = M x := fun _ hx => ca_eq hx L M h

private theorem ca_mono {S T : Set β} {x : β →₀ k} (hx : x ∈ Sp S) (h : S ⊆ T) : x ∈ Sp T :=
  supported_mono h hx

private theorem ca_single {S : Set β} {b : β} (h : b ∈ S) : δ b ∈ Sp S := single_mem_supported k _ h

/-- Acyclic carriers: a linear map `φ` with `D' φ = ε φ D + G` and `φ b ∈ car b`. -/
private theorem ca_carrier (D : (β →₀ k) →ₗ[k] (β →₀ k)) (D' : V →ₗ[k] V) (G : (β →₀ k) →ₗ[k] V)
    (ε : k)
    (P : Set β) (r : β → ℕ) (car carz : β → Submodule k V) (b0 : β) (v0 : V)
    (hD : ∀ b ∈ P, D (δ b) ∈ Sp {b' | b' ∈ P ∧ r b' < r b ∧ car b' ≤ carz b})
    (hDD : ∀ b ∈ P, D (D (δ b)) = 0) (hG : ∀ b ∈ P, ε • G (D (δ b)) + D' (G (δ b)) = 0)
    (hGc : ∀ b ∈ P, b ≠ b0 → G (δ b) ∈ carz b)
    (hac : ∀ b ∈ P, b ≠ b0 → ∀ x ∈ carz b, D' x = 0 → ∃ y ∈ car b, D' y = x)
    (h0 : D (δ b0) = 0) (h0G : G (δ b0) = D' v0) (h0c : v0 ∈ car b0) (N : ℕ) :
    ∃ φ : (β →₀ k) →ₗ[k] V, φ (δ b0) = v0 ∧ ∀ b ∈ P, r b < N →
      φ (δ b) ∈ car b ∧ D' (φ (δ b)) = ε • φ (D (δ b)) + G (δ b) := by
  induction N with
  | zero => exact ⟨linearCombination k fun _ => v0, by simp, fun b _ h => absurd h (by omega)⟩
  | succ N ih =>
    obtain ⟨φ, hφ0, hφ⟩ := ih
    have hF (b) : ∃ y, (r b < N ∨ b = b0 → y = φ (δ b)) ∧ (b ∈ P → r b < N + 1 →
        y ∈ car b ∧ D' y = ε • φ (D (δ b)) + G (δ b)) := by
      by_cases hb : r b < N ∨ b = b0
      · refine ⟨_, fun _ => rfl, fun hP _ => hb.elim (hφ b hP) ?_⟩
        rintro rfl
        simpa [hφ0, h0, h0G] using h0c
      by_cases hP : b ∈ P ∧ r b < N + 1
      · have hb' : b ≠ b0 := fun h => hb (.inr h)
        have hlow (b') (h : b' ∈ P ∧ r b' < r b ∧ car b' ≤ carz b) := hφ b' h.1 (by omega)
        have hc := ca_map (hD b hP.1) φ (carz b) fun b' h => h.2.2 (hlow b' h).1
        have e := ca_eq (hD b hP.1) (D' ∘ₗ φ) (ε • (φ ∘ₗ D) + G) fun b' h => (hlow b' h).2
        obtain ⟨y, hy⟩ := hac b hP.1 hb' _ (add_mem ((carz b).smul_mem ε hc) (hGc b hP.1 hb'))
          (by simpa [show D' (φ (D (δ b))) = _ from e, hDD b hP.1] using hG b hP.1)
        exact ⟨y, fun h => absurd h hb, fun _ _ => hy⟩
      · exact ⟨0, fun h => absurd h hb, fun h h' => absurd ⟨h, h'⟩ hP⟩
    choose F hF hF' using hF
    refine ⟨linearCombination k F, by simp [hF b0 (.inr rfl), hφ0], fun b hb hr => ?_⟩
    rw [ca_eq (hD b hb) (linearCombination k F) φ fun b' h => by
      simp [hF b' (.inl (by have := h.2.1; omega))]]
    simpa using hF' b hb hr

variable {Q : Type*} [PartialOrder Q]

private theorem single_CC {l : List Q} {N : Set Q} (h : l.Pairwise (· < ·)) (h' : ∀ a ∈ l, a ∈ N) :
    δ l ∈ CC k N := ca_single ⟨h, h'⟩

private theorem ca_cc {M N : Set Q} {x : List Q →₀ k} (hx : x ∈ CC k M) (h : M ⊆ N) : x ∈ CC k N :=
  CC_mono M N h hx

private theorem ca_ac_Iic (T : Q) : AC (CC k) (dd k Q) (Set.Iic T) := by
  refine ac_of_rel dd_dd (rel_up _ {T} (by simp) ?_ ?_) (CC_mono _ _ (by simp))
    (ac_cone _ T rfl fun n hn => hn.ge)
  · rintro t ht _ _ rfl hut
    exact absurd (hut.trans_le ht) (lt_irrefl _)
  · exact fun t ht htU => ac_cone _ T ⟨rfl, lt_of_le_of_ne ht htU⟩ fun n hn => hn.1.ge

/-- A chain of lists bounding a chain of simplices can be replaced by a chain of simplices. -/
private theorem ca_lift {n : ℕ} {z : OCh k Q n} {y : List Q →₀ k} (hy : y ∈ CC k Set.univ)
    (h : dd k Q y = Ph k (.refl _) n z) : ∃ y', bd k Q n y' = z := by
  obtain ⟨y', h'⟩ := Ph_surj (.refl _) (n + 1) y (ca_cc hy fun q _ => ⟨q, rfl⟩)
  exact ⟨y', Ph_inj (.refl _) n (by rw [← dd_Ph, h', dd_pr, h, pr_Ph])⟩

end Compare

namespace LCov

variable {S : Set Pt} {Γ : Type} [Group Γ] (C : LCov S Γ) {p : ℕ} {v a w : Pt}
  {J K : Finset (Fin 3)} {m : Fin 3}

private theorem ev_same (i : Fin 3) : ev i i = 1 := by simp [ev]

private theorem ev_mem_box (hm : m ∈ J) : a + ev m ∈ box a J := add_ev_mem_box hm

private theorem box_mono (h : J ⊆ K) : box a J ⊆ box a K :=
  fun _ hw i => (hw i).imp_right fun h' => ⟨h h'.1, h'.2⟩

/-- Blocks in a block. -/
private theorem box_sub : box v K ⊆ box a J ↔ v ∈ box a J ∧ ∀ j ∈ K, j ∈ J ∧ v j = a j := by
  refine ⟨fun h => ⟨h (mem_box _ _), fun j hj => ?_⟩, fun h w hw j => ?_⟩
  · have h1 := h (mem_box _ _) j
    have h2 := h (ev_mem_box hj) j
    rw [Pi.add_apply, ev_same] at h2
    grind
  · grind [h.1 j, h.2 j, hw j]

private theorem box_add (h : v ∈ box a J) (hm : m ∈ J) (e : v m = a m) : v + ev m ∈ box a J :=
  box_sub.2 ⟨h, fun j hj => by simp_all⟩ (ev_mem_box (Finset.mem_singleton_self m))

private theorem box_up (hJ : J ⊆ K) (hm : m ∈ K) (hmJ : m ∉ J) : box (a + ev m) J ⊆ box a K :=
  box_sub.2 ⟨ev_mem_box hm, fun j hj => ⟨hJ hj, by
    rw [Pi.add_apply, ev_ne (by rintro rfl; exact hmJ hj), add_zero]⟩⟩

private theorem box_insert (hw : w ∈ box a (insert m J)) :
    w m = a m ∧ w ∈ box a J ∨ w m ≠ a m ∧ w - ev m ∈ box a J := by
  by_cases e : w m = a m
  · exact .inl ⟨e, fun j => by grind [hw j]⟩
  · refine .inr ⟨e, fun j => ?_⟩
    rw [Pi.sub_apply]
    grind [hw j, hw m, ev_same m, @ev_ne m j]

private theorem box_empty (a : Pt) : box a ∅ = {a} := by
  ext w; simp [box, funext_iff]

variable {i j k : Fin 3} {x y s t : C.X} {A B : Set C.X}

open Classical in
/-- The `+eᵢ`-neighbour (junk value `x`). -/
private noncomputable def up (i : Fin 3) (x : C.X) : C.X := if h
    : ∃ y, C.N i x y then h.choose else x

open Classical in
/-- The `-eᵢ`-neighbour (junk value `y`). -/
private noncomputable def dn (i : Fin 3) (y : C.X) : C.X := if h
    : ∃ x, C.N i x y then h.choose else y

private theorem up_eq (h : C.N i x y) : C.up i x = y := by
  have h' : ∃ y, C.N i x y := ⟨y, h⟩
  rw [up, dite_eq_left h']
  exact (C.N_ex i x (C.N_pr i x y h ▸ C.pr_mem y)).unique h'.choose_spec h

private theorem dn_eq (h : C.N i x y) : C.dn i y = x := by
  have h' : ∃ x, C.N i x y := ⟨x, h⟩
  rw [dn, dite_eq_left h']
  refine (C.N_ex' i y ?_).unique h'.choose_spec h
  rw [C.N_pr i x y h, add_sub_cancel_right]; exact C.pr_mem x

private theorem N_up (h : C.pr x + ev i ∈ S) : C.N i x (C.up i x) := by
  obtain ⟨y, hy, -⟩ := C.N_ex i x h
  rwa [C.up_eq hy]

private theorem pr_up (h : C.pr x + ev i ∈ S) : C.pr (C.up i x) = C.pr x + ev i :=
  C.N_pr _ _ _ (C.N_up h)

private theorem N_up_up (hij : i ≠ j) (hi : C.pr x + ev i ∈ S)
    (hj : C.pr x + ev j ∈ S) (h : C.pr x + ev i + ev j ∈ S) :
    C.N i (C.up j x) (C.up j (C.up i x)) :=
  C.sq i j x _ _ _ hij (C.N_up hi) (C.N_up hj) (C.N_up (by rwa [C.pr_up hi]))
    (by rwa [C.pr_up hj, add_right_comm])

private theorem up_comm (hij : i ≠ j) (hi : C.pr x + ev i ∈ S)
    (hj : C.pr x + ev j ∈ S) (h : C.pr x + ev i + ev j ∈ S) :
    C.up i (C.up j x) = C.up j (C.up i x) := C.up_eq (C.N_up_up hij hi hj h)

private theorem cell_up (hA : C.IsCell A) (hx : x ∈ A) (h : C.pr x + ev i ∈ C.pr '' A) :
    C.up i x ∈ A ∧ C.pr (C.up i x) = C.pr x + ev i := by
  obtain ⟨y, hy, hxy⟩ := h
  rw [C.up_eq (hA.2.2 i x hx y hy hxy)]
  exact ⟨hy, hxy⟩

private theorem cell_sub_S : C.pr '' A ⊆ S := by
  rintro _ ⟨x, -, rfl⟩; exact C.pr_mem x

/-- Existence of the lift of a block through a given vertex. -/
private theorem cell_ex (x : C.X) (J : Finset (Fin 3)) (h : box (C.pr x) J ⊆ S) :
    ∃ A, C.IsCell A ∧ x ∈ A ∧ C.pr '' A = box (C.pr x) J := by
  classical
  obtain ⟨s, h0, h1, h2⟩ : ∃ s : Pt → C.X, s (C.pr x) = x ∧ (∀ w ∈ box (C.pr x) J, C.pr (s w) = w) ∧
      ∀ i, ∀ w ∈ box (C.pr x) J, w + ev i ∈ box (C.pr x) J → C.N i (s w) (s (w + ev i)) := by
    induction J using Finset.induction_on with
    | empty => exact ⟨fun _ => x, by simp [box_empty, ev]⟩
    | insert i J hi ih =>
      obtain ⟨s, h0, h1, h2⟩ := ih ((box_mono (Finset.subset_insert _ _)).trans h)
      have hN (w) (hw : w ∈ box (C.pr x) J) (hw' : w + ev i ∈ box (C.pr x) (insert i J)) :
          C.N i (s w) (C.up i (s w)) := C.N_up (by rw [h1 w hw]; exact h hw')
      refine ⟨fun w => if w i = C.pr x i then s w else C.up i (s (w - ev i)), by simp [h0],
        fun w hw => ?_, fun j w hw hw' => ?_⟩
      · rcases box_insert hw with ⟨e, hw'⟩ | ⟨e, hw'⟩
        · simp [e, h1 w hw']
        · simp [e, C.N_pr _ _ _ (hN _ hw' (by simpa using hw)), h1 _ hw']
      · rcases eq_or_ne j i with rfl | hj
        · have a := (box_insert hw).resolve_right fun a => by
            have := hw j; have := hw' j; rw [Pi.add_apply, ev_same] at this; grind
          have a' : (w + ev j) j ≠ C.pr x j := by rw [Pi.add_apply, ev_same, a.1]; omega
          simpa only [a.1, a', ite_true, ite_false, add_sub_cancel_right] using hN w a.2 hw'
        · have e : (w + ev j) i = w i := by rw [Pi.add_apply, ev_ne hj.symm, add_zero]
          have k := box_insert hw'
          rw [e, add_sub_right_comm] at k
          simp only [e, add_sub_right_comm]
          rcases box_insert hw with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [a, true_and, not_true, false_and,
            or_false, ne_eq, not_false_eq_true, false_or, ite_true, ite_false] at k ⊢
          · exact h2 j w b k
          · refine C.sq j i _ _ _ _ hj (h2 j _ b k) (hN _ b (by simpa using hw)) (hN _ k (by
              rwa [← add_sub_right_comm, sub_add_cancel])) ?_
            rw [C.N_pr _ _ _ (hN _ b (by simpa using hw)), h1 _ b, sub_add_cancel]
            exact h hw'
  have hb : C.pr '' (s '' box (C.pr x) J) = box (C.pr x) J := by
    rw [Set.image_image, Set.image_congr h1, Set.image_id']
  refine ⟨s '' box (C.pr x) J, ⟨?_, ⟨_, _, hb⟩, ?_⟩, ⟨_, mem_box _ _, h0⟩, hb⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [h1 v hv, h1 w hw] at e; rw [e]
  · rintro i _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [h1 v hv, h1 w hw] at e; subst e; exact h2 i v hv hw

/-- A cell is contained in every cell through one of its vertices that covers its block. -/
private theorem cell_least (hA : C.IsCell A) (hB : C.IsCell B) (hxA : x ∈ A) (hxB : x ∈ B)
    (h : C.pr '' A ⊆ C.pr '' B) : A ⊆ B := by
  have e : C.pr '' {y ∈ B | C.pr y ∈ C.pr '' A} = C.pr '' A := by
    refine Set.Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact hy.2) fun w hw => ?_
    obtain ⟨y, hy, rfl⟩ := h hw
    exact ⟨y, ⟨hy, hw⟩, rfl⟩
  exact (C.cell_sub (A := ⟨A, hA⟩) (B := ⟨_, hB.1.mono (Set.sep_subset _ _), e.symm ▸ hA.2.1,
    fun i x hx y hy => hB.2.2 i x hx.1 y hy.1⟩) hxA ⟨hxB, Set.mem_image_of_mem _ hxA⟩ e.symm).trans
      (Set.sep_subset _ _)

/-- Basis of the augmented cubical complex: the augmentation, vertices, edges, squares (named by the
orthogonal direction) and cubes, each with its least vertex. -/
private inductive CB (X : Type)
  | o : CB X
  | v : X → CB X
  | e : Fin 3 → X → CB X
  | f : Fin 3 → X → CB X
  | c : X → CB X

/-- Degree in the augmented complex. -/
private def rk {X : Type} : CB X → ℕ
  | .o => 0
  | .v _ => 1
  | .e _ _ => 2
  | .f _ _ => 3
  | .c _ => 4

/-- The face lies in the cell `A`. -/
private def In (A : Set C.X) : CB C.X → Prop
  | .o => True
  | .v x => x ∈ A
  | .e i x => x ∈ A ∧ box (C.pr x) {i} ⊆ C.pr '' A
  | .f k x => x ∈ A ∧ box (C.pr x) {k + 1, k + 2} ⊆ C.pr '' A
  | .c x => x ∈ A ∧ box (C.pr x) Finset.univ ⊆ C.pr '' A

/-- The basis elements that are present. -/
private def Good : CB C.X → Prop
  | .o => True
  | .v _ => True
  | .e i x => box (C.pr x) {i} ⊆ S
  | .f k x => box (C.pr x) {k + 1, k + 2} ⊆ S
  | .c x => box (C.pr x) Finset.univ ⊆ S

private theorem good_of_in {b : CB C.X} (h : C.In A b) : C.Good b := by
  cases b <;> first | trivial | exact h.2.trans C.cell_sub_S

private theorem in_mono (hAB : A ⊆ B) {b : CB C.X} (h : C.In A b) : C.In B b := by
  cases b <;> first | trivial | exact hAB h | exact ⟨hAB h.1, h.2.trans (Set.image_mono hAB)⟩

/-- The least cell containing a basis element. -/
private theorem cl_ex (b : CB C.X) (hb : C.Good b) (hb0 : b ≠ .o) :
    ∃ A : C.Cell, C.In A.1 b ∧ ∀ B : C.Cell, C.In B.1 b → A ≤ B := by
  have key (x J) (h : box (C.pr x) J ⊆ S) : ∃ A : C.Cell, (x ∈ A.1 ∧ box (C.pr x) J ⊆ C.pr '' A.1) ∧
      ∀ B : C.Cell, x ∈ B.1 ∧ box (C.pr x) J ⊆ C.pr '' B.1 → A ≤ B := by
    obtain ⟨A, hA, hx, hp⟩ := C.cell_ex x J h
    exact ⟨⟨A, hA⟩, ⟨hx, hp.ge⟩, fun B hB => C.cell_least hA B.2 hx hB.1 (hp.trans_le hB.2)⟩
  cases b with
  | o => exact absurd rfl hb0
  | v x =>
    obtain ⟨A, hA, h⟩ := key x ∅ (by simp [box_empty, C.pr_mem])
    exact ⟨A, hA.1, fun B hB => h B ⟨hB, by simpa [box_empty] using ⟨x, hB, rfl⟩⟩⟩
  | _ => exact key _ _ hb

private theorem fin3 (i m : Fin 3) : m = i ∨ m = i + 1 ∨ m = i + 2 := by decide +revert

private theorem f11 (i : Fin 3) : i + 1 + 1 = i + 2 := by decide +revert

private theorem f12 (i : Fin 3) : i + 1 + 2 = i := by decide +revert

private theorem f21 (i : Fin 3) : i + 2 + 1 = i := by decide +revert

private theorem f22 (i : Fin 3) : i + 2 + 2 = i + 1 := by decide +revert

private theorem n1 (i : Fin 3) : i + 1 ≠ i := by decide +revert

private theorem n2 (i : Fin 3) : i + 2 ≠ i := by decide +revert

private theorem n12 (i : Fin 3) : i + 1 ≠ i + 2 := by decide +revert

attribute [local simp] f11 f12 f21 f22

private theorem sum3 {M : Type*} [AddCommMonoid M] (i : Fin 3) (g : Fin 3 → M) :
    ∑ m, g m = g i + g (i + 1) + g (i + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp <;> abel

section Cubical

variable (k : Type*) [CommRing k]

local notation "Sp" => supported k k

/-- The boundary of a basis element. -/
private noncomputable def cbd : CB C.X → (CB C.X →₀ k)
  | .o => 0
  | .v _ => δ .o
  | .e i x => δ (.v (C.up i x)) - δ (.v x)
  | .f m x => δ (.e (m + 1) x) - δ (.e (m + 1) (C.up (m + 2) x)) -
      δ (.e (m + 2) x) + δ (.e (m + 2) (C.up (m + 1) x))
  | .c x => ∑ m : Fin 3, (δ (.f m (C.up m x)) - δ (.f m x))

/-- The boundary of the augmented cubical complex. -/
private noncomputable def del : (CB C.X →₀ k) →ₗ[k] (CB C.X →₀ k) := linearCombination k (C.cbd k)

private theorem del_single (b : CB C.X) : C.del k (δ b) = C.cbd k b := by simp [del]

private theorem in_up (hA : C.IsCell A) (h : x ∈ A ∧ box (C.pr x) K ⊆ C.pr '' A) (hm : m ∈ K)
    (hJ : J ⊆ K)
    (hmJ : m ∉ J) :
    C.up m x ∈ A ∧ box (C.pr (C.up m x)) J ⊆ C.pr '' A := by
  obtain ⟨h1, h2⟩ := C.cell_up hA h.1 (h.2 (ev_mem_box hm))
  exact ⟨h1, h2 ▸ (box_up hJ hm hmJ).trans h.2⟩

/-- The faces of a face of `A` lie in `A`. -/
private theorem cbd_mem (hA : C.IsCell A) {b : CB C.X} (hb : C.In A b) :
    C.cbd k b ∈ Sp {b' | rk b' + 1 = rk b ∧ C.In A b'} := by
  cases b with
  | o => exact zero_mem _
  | v x => exact ca_single ⟨rfl, trivial⟩
  | e i x =>
    exact sub_mem (ca_single ⟨rfl, (C.in_up hA hb (J := ∅) (by simp) (by simp) (by simp)).1⟩)
      (ca_single ⟨rfl, hb.1⟩)
  | f m x =>
    exact add_mem (sub_mem (sub_mem (ca_single ⟨rfl, hb.1, (box_mono (by simp)).trans hb.2⟩)
      (ca_single ⟨rfl, C.in_up hA hb (by simp) (by simp) (by simp [(n12 m).symm])⟩))
      (ca_single ⟨rfl, hb.1, (box_mono (by simp)).trans hb.2⟩))
      (ca_single ⟨rfl, C.in_up hA hb (by simp) (by simp) (by simp [n12 m])⟩)
  | c x =>
    exact sum_mem fun m _ => sub_mem (ca_single ⟨rfl, C.in_up hA hb (Finset.mem_univ _)
      (Finset.subset_univ _) (by simp [(n1 m).symm, (n2 m).symm])⟩)
      (ca_single ⟨rfl, hb.1, (box_mono (Finset.subset_univ _)).trans hb.2⟩)

/-- The corners of a block. -/
private theorem box_ends {T : Set Pt} (h : box v J ⊆ T) (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j) :
    v + ev i ∈ T ∧ v + ev j ∈ T ∧ v + ev i + ev j ∈ T :=
  ⟨h (ev_mem_box hi), h (ev_mem_box hj), h (box_up (J := {j}) (by simpa) hi (by simpa)
    (ev_mem_box (by simp)))⟩

private theorem del_del (b : CB C.X) (hb : C.Good b) : C.del k (C.del k (δ b)) = 0 := by
  rw [del_single]
  cases b with
  | o => exact map_zero _
  | v x => exact C.del_single k _
  | e i x => simp [cbd, del_single]
  | f m x =>
    obtain ⟨h1, h2, h3⟩ := box_ends hb (i := m + 1) (j := m + 2) (by simp) (by simp) (n12 m)
    simp only [cbd, map_sub, map_add, del_single, C.up_comm (n12 m) h1 h2 h3]
    abel
  | c x =>
    have h (i j) (hij : i ≠ j) : C.up i (C.up j x) = C.up j (C.up i x) := by
      obtain ⟨h1, h2, h3⟩ := box_ends hb (Finset.mem_univ i) (Finset.mem_univ j) hij
      exact C.up_comm hij h1 h2 h3
    simp only [cbd, Fin.sum_univ_three, map_sub, map_add, del_single, zero_add, Fin.isValue,
      Fin.reduceAdd, h 1 0 (by decide), h 2 0 (by decide), h 2 1 (by decide)]
    abel

/-- Move the least vertex. -/
private def CB.map {X : Type} (g : X → X) : CB X → CB X
  | .o => .o
  | .v x => .v (g x)
  | .e i x => .e i (g x)
  | .f i x => .f i (g x)
  | .c x => .c (g x)

private theorem rk_map {X : Type} (g : X → X) (b : CB X) : rk (b.map g) = rk b := by cases b <;> rfl

/-- The product with the edge in direction `i`. -/
private noncomputable def thk (i : Fin 3) : CB C.X → (CB C.X →₀ k)
  | .v x => δ (.e i x)
  | .e m x => if m = i + 1 then δ (.f (i + 2) x) else -δ (.f (i + 1) x)
  | .f _ x => δ (.c x)
  | _ => 0

/-- The set of the least vertex. -/
private def CB.base {X : Type} : CB X → Set X
  | .o => ∅
  | .v x | .e _ x | .f _ x | .c x => {x}

open Classical in
/-- The prism operator collapsing direction `i` onto the lower face `xᵢ = t`. -/
private noncomputable def prism (i : Fin 3) (t : ℤ) (b : CB C.X) : CB C.X →₀ k :=
  if ∀ x ∈ b.base, C.pr x i = t then 0 else C.thk k i (b.map (C.dn i))

/-- The lower face of a cell in direction `i`. -/
private def lower (A : Set C.X) (i : Fin 3) (t : ℤ) : Set C.X := {x ∈ A | C.pr x i = t}

section Lower

local notation "A₀" => C.lower A i (a i)

variable (hi : i ∉ J) (hp : C.pr '' A = box a (insert i J))

include hp in
private theorem mem_im (hx : x ∈ A) : C.pr x ∈ box a (insert i J) := hp ▸ Set.mem_image_of_mem _ hx

include hi hp

private theorem lower_im : C.pr '' A₀ = box a J := by
  refine Set.Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨y, ⟨hy, h⟩, rfl⟩
    exact ((box_insert (C.mem_im hp hy)).resolve_right fun h' => h'.1 h).2
  · obtain ⟨y, hy, rfl⟩ : w ∈ C.pr '' A := hp ▸ box_mono (Finset.subset_insert _ _) hw
    exact ⟨y, ⟨hy, (hw i).resolve_right fun h => hi h.1⟩, rfl⟩

private theorem lower_cell (hA : C.IsCell A) : C.IsCell A₀ :=
  ⟨hA.1.mono (Set.sep_subset _ _), ⟨a, J, C.lower_im hi hp⟩,
    fun j y hy z hz => hA.2.2 j y hy.1 z hz.1⟩

/-- The prism identities over a face of the lower face. -/
private theorem prism_id {b : CB C.X} (hb : C.In A₀ b) :
    C.prism k i (a i) b = 0 ∧ C.prism k i (a i) (b.map (C.up i)) = C.thk k i b ∧
      linearCombination k (C.prism k i (a i)) (C.thk k i b) = 0 ∧
      C.cbd k (b.map (C.up i)) = linearCombination k (fun b => δ (b.map (C.up i))) (C.cbd k b) ∧
      C.del k (C.thk k i b) =
        δ (b.map (C.up i)) - δ b - linearCombination k (C.thk k i) (C.cbd k b) ∧
      C.thk k i b ∈ Sp {b' | C.In A b' ∧ rk b' = rk b + 1} := by
  have hS : box a (insert i J) ⊆ S := hp ▸ C.cell_sub_S
  have hiJ := Finset.mem_insert_self i J
  have hd (x) (hx : x ∈ A₀) : C.dn i (C.up i x) = x ∧ C.pr (C.up i x) i ≠ a i := by
    have h : C.pr x + ev i ∈ S := hS (box_add (C.mem_im hp hx.1) hiJ hx.2)
    exact ⟨C.dn_eq (C.N_up h), by rw [C.pr_up h, Pi.add_apply, ev_same, hx.2]; omega⟩
  have hc (x) (hx : x ∈ A₀) (m) (hm : m ∈ J ∧ C.pr x m = a m) :
      C.up m (C.up i x) = C.up i (C.up m x) := by
    have hmi : m ≠ i := by rintro rfl; exact hi hm.1
    have h0 := C.mem_im hp hx.1
    have h1 := box_add h0 (Finset.mem_insert_of_mem hm.1) hm.2
    refine C.up_comm hmi (hS h1) (hS (box_add h0 hiJ hx.2)) (hS (box_add h1 hiJ ?_))
    rw [Pi.add_apply, ev_ne hmi.symm, add_zero, hx.2]
  have hin (K) (x) (hx : x ∈ A₀) (hK : ∀ j ∈ K, j = i ∨ j ∈ J ∧ C.pr x j = a j) :
      box (C.pr x) K ⊆ C.pr '' A := hp ▸ box_sub.2 ⟨C.mem_im hp hx.1, fun j hj => by
    rcases hK j hj with rfl | h
    exacts [⟨hiJ, hx.2⟩, ⟨Finset.mem_insert_of_mem h.1, h.2⟩]⟩
  cases b with
  | o => simp [prism, thk, CB.map, CB.base, cbd]
  | v x =>
    obtain ⟨d1, d2⟩ := hd x hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ca_single ⟨⟨hb.1, hin _ x hb (by simp)⟩, rfl⟩⟩ <;>
      simp [prism, thk, CB.map, CB.base, cbd, del_single, hb.2, d1, d2]
  | c x =>
    simp only [In, C.lower_im hi hp, box_sub] at hb
    exact absurd (hb.2.2 i (Finset.mem_univ _)).1 hi
  | e m x =>
    simp only [In, C.lower_im hi hp, box_sub, Finset.mem_singleton, forall_eq] at hb
    obtain ⟨hx, -, hm⟩ := hb
    obtain ⟨d1, d2⟩ := hd x hx
    have c := hc x hx m hm
    rcases fin3 i m with rfl | rfl | rfl
    · exact absurd hm.1 hi
    · refine ⟨?_, ?_, ?_, ?_, ?_, by
        rw [thk, ite_eq_left rfl]
        exact ca_single ⟨⟨hx.1, hin _ x hx (by simp [hm])⟩, rfl⟩⟩ <;>
        simp [prism, thk, CB.map, CB.base, cbd, del_single, hx.2, d1, d2, c]
      abel
    · refine ⟨?_, ?_, ?_, ?_, ?_, by
        rw [thk, ite_eq_right (by simp)]
        exact neg_mem (ca_single ⟨⟨hx.1, hin _ x hx (by simp [hm])⟩, rfl⟩)⟩ <;>
        simp [prism, thk, CB.map, CB.base, cbd, del_single, hx.2, d1, d2, c]
      abel
  | f m x =>
    simp only [In, C.lower_im hi hp, box_sub, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq] at hb
    obtain ⟨hx, -, hm, hm'⟩ := hb
    obtain ⟨d1, d2⟩ := hd x hx
    have c := hc x hx _ hm
    have c' := hc x hx _ hm'
    rcases fin3 i m with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ca_single ⟨⟨hx.1, hin _ x hx fun j _ => by
          rcases fin3 m j with rfl | rfl | rfl <;> simp [hm, hm']⟩, rfl⟩⟩ <;>
        simp [prism, thk, CB.map, CB.base, cbd, del_single, sum3 m, hx.2, d1, d2, c, c']
      abel
    · exact absurd (f12 i ▸ hm'.1) hi
    · exact absurd (f21 i ▸ hm.1) hi

/-- Every face of `A` lies in the lower face, or in the upper face, or is a product. -/
private theorem in_cases (hA : C.IsCell A) {b : CB C.X} (hb : C.In A b) :
    C.In A₀ b ∨ ∃ b', C.In A₀ b' ∧
      (b = b'.map (C.up i) ∨ δ b = C.thk k i b' ∨ δ b = -C.thk k i b') := by
  have hl (x) (hx : x ∈ A₀) (K) (hK : ∀ j ∈ K, j ∈ J ∧ C.pr x j = a j) :
      x ∈ A₀ ∧ box (C.pr x) K ⊆ C.pr '' A₀ := by
    have h := Set.mem_image_of_mem C.pr hx
    rw [C.lower_im hi hp] at h ⊢
    exact ⟨hx, box_sub.2 ⟨h, hK⟩⟩
  have key (x) (hx : x ∈ A) (K) (hK : ∀ j ∈ K, j ∈ J ∧ C.pr x j = a j) :
      (x ∈ A₀ ∧ box (C.pr x) K ⊆ C.pr '' A₀) ∨
        ∃ y, C.up i y = x ∧ y ∈ A₀ ∧ box (C.pr y) K ⊆ C.pr '' A₀ := by
    rcases box_insert (C.mem_im hp hx) with ⟨h, -⟩ | ⟨-, h⟩
    · exact .inl (hl x ⟨hx, h⟩ K hK)
    · obtain ⟨y, hy, e⟩ : C.pr x - ev i ∈ C.pr '' A₀ := C.lower_im hi hp ▸ h
      refine .inr ⟨y, C.up_eq (hA.2.2 i y hy.1 x hx (by rw [e, sub_add_cancel])),
        hl y hy K fun j hj => ⟨(hK j hj).1, ?_⟩⟩
      rw [e, Pi.sub_apply, ev_ne, sub_zero, (hK j hj).2]
      rintro rfl; exact hi (hK j hj).1
  cases b with
  | o => exact .inl trivial
  | v x =>
    rcases key x hb ∅ (by simp) with h | ⟨y, rfl, h⟩
    exacts [.inl h.1, .inr ⟨.v y, h.1, .inl rfl⟩]
  | e m x =>
    simp only [In, hp, box_sub, Finset.mem_singleton, forall_eq, Finset.mem_insert] at hb
    obtain ⟨hx, -, rfl | hm, hm'⟩ := hb
    · exact .inr ⟨.v x, ⟨hx, hm'⟩, .inr (.inl rfl)⟩
    · rcases key x hx {m} (by simp [hm, hm']) with h | ⟨y, rfl, h⟩
      exacts [.inl h, .inr ⟨.e m y, h, .inl rfl⟩]
  | f m x =>
    simp only [In, hp, box_sub, Finset.mem_singleton, Finset.mem_insert, forall_eq_or_imp,
      forall_eq] at hb
    obtain ⟨hx, -, hm, hm'⟩ := hb
    rcases fin3 i m with rfl | rfl | rfl
    · rcases key x hx {m + 1, m + 2} (by simp_all) with h | ⟨y, rfl, h⟩
      exacts [.inl h, .inr ⟨.f m y, h, .inl rfl⟩]
    · rw [f11, f12] at *
      exact .inr ⟨.e (i + 2) x, hl x ⟨hx, hm'.2⟩ _ (by simp_all), .inr (.inr (by simp [thk]))⟩
    · rw [f21, f22] at *
      exact .inr ⟨.e (i + 1) x, hl x ⟨hx, hm.2⟩ _ (by simp_all), .inr (.inl (by simp [thk]))⟩
  | c x =>
    simp only [In, hp, box_sub, Finset.mem_univ, true_imp_iff] at hb
    refine .inr ⟨.f i x, hl x ⟨hb.1, (hb.2.2 i).2⟩ _ fun j hj => ⟨?_, (hb.2.2 j).2⟩,
      .inr (.inl rfl)⟩
    refine (Finset.mem_insert.1 (hb.2.2 j).1).resolve_left ?_
    rintro rfl; simp [(n1 j).symm, (n2 j).symm] at hj

end Lower

/-- The cubical complex of a closed cell is acyclic. -/
private theorem cell_ac (J : Finset (Fin 3)) : ∀ (A : Set C.X)
    (a : Pt), C.IsCell A → C.pr '' A = box a J →
    ∀ n, ∀ x ∈ Sp {b | C.In A b ∧ rk b = n}, C.del k x = 0 →
      ∃ y ∈ Sp {b | C.In A b ∧ rk b = n + 1}, C.del k y = x := by
  induction J using Finset.induction_on with
  | empty =>
    intro A a hA hp n x hx hdx
    obtain ⟨x0, h0, hx0⟩ : a ∈ C.pr '' A := hp ▸ mem_box a ∅
    cases n with
    | zero =>
      have h := ca_mono hx (T := {.o}) fun b ⟨_, h⟩ => by cases b <;> simp_all [rk]
      rw [supported_eq_span_single, Set.image_singleton, Submodule.mem_span_singleton] at h
      obtain ⟨α, rfl⟩ := h
      have h : δ (.v x0) ∈ Sp {b | C.In A b ∧ rk b = 1} := ca_single ⟨h0, rfl⟩
      exact ⟨α • δ (.v x0), Submodule.smul_mem _ _ h, by simp [del, cbd]⟩
    | succ n =>
      have h := ca_mono hx (T := {.v x0}) fun b ⟨hb, h⟩ => by
        cases b with
        | v y =>
          exact congrArg _ (hA.1 hb h0 (by
            simpa [hp, box_empty, hx0] using Set.mem_image_of_mem C.pr hb))
        | f m y =>
          exact absurd ((box_sub.1 (hp ▸ hb.2)).2 (m + 1) (by simp)).1 (Finset.notMem_empty _)
        | _ => simp_all [In, box_sub, rk]
      rw [supported_eq_span_single, Set.image_singleton, Submodule.mem_span_singleton] at h
      obtain ⟨β, rfl⟩ := h
      have hβ : β = 0 := by simpa [del, cbd] using hdx
      exact ⟨0, zero_mem _, by simp [hβ]⟩
  | insert i J hi ih =>
    intro A a hA hp n x hx hdx
    have hA' := C.lower_cell hi hp hA
    let h := linearCombination k (C.prism k i (a i))
    let E := linearCombination k (C.thk k i)
    let T := linearCombination k fun b : CB C.X => single (b.map (C.up i)) (1 : k)
    have P {b} (hb) := C.prism_id k (b := b) hi hp hb
    have H {z} (hz : z ∈ Sp {b | C.In (C.lower A i (a i)) b}) :
        h z = 0 ∧ h (T z) = E z ∧ h (E z) = 0 :=
      ⟨ca_eq hz h 0 fun b hb => by simpa [h] using (P hb).1,
        ca_eq hz (h ∘ₗ T) E fun b hb => by simpa [h, T, E] using (P hb).2.1,
        ca_eq hz (h ∘ₗ E) 0 fun b hb => by simpa [h, E] using (P hb).2.2.1⟩
    have hD {b} (hb) := H (ca_mono (C.cbd_mem k hA' (b := b) hb) fun _ h => h.2)
    have key (b) (hb : C.In A b) : h (δ b) ∈ Sp {b' | C.In A b' ∧ rk b' = rk b + 1} ∧
        δ b - C.del k (h (δ b)) - h (C.cbd k b) ∈
          Sp {b' | C.In (C.lower A i (a i)) b' ∧ rk b' = rk b} := by
      have hs (b) : h (δ b) = C.prism k i (a i) b := by simp [h]
      have h0 {b} (hb : C.In (C.lower A i (a i)) b) :
          h (C.thk k i b) = 0 ∧ h (C.del k (C.thk k i b)) = C.thk k i b := by
        obtain ⟨p1, p2, p3, -, p5, -⟩ := P hb
        exact ⟨p3, by rw [p5, map_sub, map_sub, hs, hs, p1, p2, (hD hb).2.2, sub_zero, sub_zero]⟩
      rcases C.in_cases k hi hp hA hb with hb | ⟨b', hb', rfl | e | e⟩
      · rw [hs, (P hb).1, (hD hb).1, map_zero, sub_zero, sub_zero]
        exact ⟨zero_mem _, ca_single ⟨hb, rfl⟩⟩
      · obtain ⟨-, p2, -, p4, p5, p6⟩ := P hb'
        rw [hs, p2, p4, p5, show h _ = linearCombination k (C.thk k i) _ from (hD hb').2.1, sub_sub,
          sub_add_cancel, sub_sub_cancel, rk_map]
        exact ⟨p6, ca_single ⟨hb', rfl⟩⟩
      · rw [← del_single, e, (h0 hb').1, (h0 hb').2]; simp
      · simp only [← del_single, e, map_neg, (h0 hb').1, (h0 hb').2]; simp
    have h4 := ca_map hx h (Sp {b | C.In A b ∧ rk b = n + 1}) fun b hb => hb.2 ▸ (key b hb.1).1
    have h5 := ca_map hx (LinearMap.id - C.del k ∘ₗ h - h ∘ₗ C.del k)
      (Sp {b | C.In (C.lower A i (a i)) b ∧ rk b = n}) fun b hb => by
        simpa [del_single, hb.2] using (key b hb.1).2
    have h6 : C.del k (C.del k (h x)) = 0 :=
      ca_eq h4 (C.del k ∘ₗ C.del k) 0 fun b hb => C.del_del k b (C.good_of_in hb.1)
    obtain ⟨y, hy, hyx⟩ := ih _ a hA' (C.lower_im hi hp) n _ (by simpa [hdx] using h5)
      (by rw [map_sub, hdx, h6, sub_zero])
    exact ⟨y + h x, add_mem (ca_mono hy fun b hb => ⟨C.in_mono (Set.sep_subset _ _) hb.1, hb.2⟩) h4,
      by rw [map_add, hyx, sub_add_cancel]⟩

end Cubical

local notation "F" => ZMod p

local notation "Sp" => supported F F

open Classical in
private theorem prev_single (m : Fin 3) (x w : C.X) (hw : C.pr w + ev m ∈ S) :
    C.prev m (fun u => if w = u then (1 : F) else 0) x = if C.up m w = x then 1 else 0 := by
  unfold prev
  by_cases h : ∃ u, C.N m u x
  · rw [dite_eq_left h]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro rfl; exact C.up_eq h.choose_spec
    · rintro rfl; exact (C.dn_eq (C.N_up hw)).symm.trans (C.dn_eq h.choose_spec)
  · rw [dite_eq_right h, ite_eq_right]
    rintro rfl; exact h ⟨w, C.N_up hw⟩

/-- `prev` as a linear functional on chains. -/
private noncomputable def pvf (m : Fin 3) (g : C.X → CB C.X) (x : C.X) :
    (CB C.X →₀ F) →ₗ[F] F where
  toFun Y := C.prev m (fun w => Y (g w)) x
  map_add' Y Z := by unfold prev; split_ifs <;> simp
  map_smul' c Y := by unfold prev; split_ifs <;> simp

private theorem coef_e (Y : CB C.X →₀ F) (hY : Y ∈ Sp {b | C.Good b ∧ rk b = 3}) (i : Fin 3)
    (x : C.X) :
    C.del F Y (.e i x) = (Y (.f (i + 2) x) - C.prev (i + 1) (fun w => Y (.f (i + 2) w)) x) -
      (Y (.f (i + 1) x) - C.prev (i + 2) (fun w => Y (.f (i + 1) w)) x) := by
  classical
  refine ca_eq hY (lapply (.e i x) ∘ₗ C.del F)
    ((lapply (.f (i + 2) x) - C.pvf (i + 1) (.f (i + 2)) x) -
      (lapply (.f (i + 1) x) - C.pvf (i + 2) (.f (i + 1)) x)) ?_
  rintro b ⟨hb, hr⟩
  have h0 (m) : C.prev m (fun _ => (0 : F)) x = 0 := by simp [prev]
  cases b with
  | f m w =>
    have h1 := C.prev_single (p := p) (m + 1) x w (hb (ev_mem_box (by simp)))
    have h2 := C.prev_single (p := p) (m + 2) x w (hb (ev_mem_box (by simp)))
    rcases fin3 i m with rfl | rfl | rfl <;> try simp only [f11, f12, f21, f22] at h1 h2
    all_goals
      simp [pvf, del_single, cbd, Finsupp.single_apply, h0, h1, h2,
        (n1 _).symm, (n2 _).symm, (n12 _).symm]
    ring
  | _ => simp [rk] at hr

private theorem coef_f (Y : CB C.X →₀ F) (hY : Y ∈ Sp {b | C.Good b ∧ rk b = 4}) (m : Fin 3)
    (x : C.X) :
    C.del F Y (.f m x) = C.prev m (fun w => Y (.c w)) x - Y (.c x) := by
  classical
  refine ca_eq hY (lapply (.f m x) ∘ₗ C.del F) (C.pvf m .c x - lapply (.c x)) ?_
  rintro b ⟨hb, hr⟩
  cases b with
  | c w =>
    have h1 := C.prev_single (p := p) m x w (hb (ev_mem_box (by simp)))
    simp [pvf, del_single, cbd, sum3 m, Finsupp.single_apply, h1]
  | _ => simp [rk] at hr

private theorem good_around (hb : C.Good (.f k x)) : ∃ q, C.Around k x q := by
  obtain ⟨h1, h2, h3⟩ := box_ends hb (i := k + 1) (j := k + 2) (by simp) (by simp) (n12 k)
  exact ⟨![![x, C.up (k + 2) x], ![C.up (k + 1) x, C.up (k + 2) (C.up (k + 1) x)]], rfl,
    C.N_up h1, C.N_up h2, C.N_up_up (n12 k) h1 h2 h3, C.N_up ((C.pr_up h1).symm ▸ h3)⟩

/-- A chain of squares as a lattice two-chain. -/
private theorem chain_two {w : CB C.X →₀ F} (hw : w ∈ Sp {b | C.Good b ∧ rk b = 3}) :
    C.IsChain₂ fun k x => w (.f k x) :=
  ⟨fun _ => (w.support.finite_toSet.preimage fun _ _ _ _ h => (CB.f.inj h).2).subset fun _ hx =>
    mem_support_iff.2 hx, fun _ _ hx => C.good_around (hw (mem_support_iff.2 hx)).1⟩

/-- The boundary lowers the degree by one. -/
private theorem del_rk (b : CB C.X) (hb : C.Good b) :
    C.del F (δ b) ∈ Sp {b' | rk b' + 1 = rk b} := by
  rw [del_single]
  by_cases hb0 : b = .o
  · subst hb0; exact zero_mem _
  · obtain ⟨A, hA, -⟩ := C.cl_ex b hb hb0
    exact ca_mono (C.cbd_mem _ A.2 hA) fun b' h => h.1

/-- Exactness of the cubical complex in dimensions at least two. -/
private theorem glob_ge (hH2 : ∀ z : Fin 3 → C.X → F, C.IsChain₂ z → C.Closed₂ z → C.Bounds z)
    (n : ℕ)
    (Y : CB C.X →₀ F) (hY : Y ∈ Sp {b | C.Good b ∧ rk b = n + 3}) (hd : C.del F Y = 0) :
    ∃ W ∈ Sp {b | C.Good b}, C.del F W = Y := by
  have hY' (b) (hb : Y b ≠ 0) : C.Good b ∧ rk b = n + 3 := hY (mem_support_iff.2 hb)
  match n with
  | 0 =>
    obtain ⟨c, hc1, hc2, hc3⟩ := hH2 _ (C.chain_two hY) fun i x y _ => by
      rw [← C.coef_e Y hY i x, hd]; rfl
    let W : CB C.X →₀ F := mapDomain CB.c (ofSupportFinite c hc1)
    have hWc (x) : W (.c x) = c x := mapDomain_apply_of_injective (fun a b h => CB.c.inj h) _ x
    have hW : W ∈ Sp {b | C.Good b ∧ rk b = 4} := fun b hb => by
      classical
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (mapDomain_support (Finset.mem_coe.1 hb))
      exact ⟨fun v hv => hc2 x (mem_support_iff.1 hx) v fun i => (hv i).imp_right (·.2), rfl⟩
    have hdW : C.del F W ∈ Sp {b : CB C.X | rk b = 3} :=
      ca_map hW _ _ fun b hb => ca_mono (C.del_rk b hb.1) fun b' h => by simp_all
    refine ⟨W, ca_mono hW fun b h => h.1, ext fun b => ?_⟩
    by_cases hr : rk b = 3
    · cases b with
      | f m x => simp only [C.coef_f W hW, hWc]; exact (hc3 m x).symm
      | _ => simp [rk] at hr
    · rw [(mem_supported' _ _).1 hdW b hr]
      by_contra h
      exact hr (hY' b (Ne.symm h)).2
  | n + 1 =>
    have hr (b) (hb : Y b ≠ 0) : ∃ x, b = .c x ∧ n = 0 := by
      have := (hY' b hb).2
      cases b <;> simp_all [rk]
    suffices h : Y = 0 from ⟨0, zero_mem _, by rw [map_zero, h]⟩
    by_contra hne
    obtain ⟨b, hb, hmin⟩ := Y.support.exists_min_image
      (fun b => match b with | .c x => C.pr x 0 | _ => 0) (support_nonempty_iff.2 hne)
    have hb := mem_support_iff.1 hb
    obtain ⟨x, rfl, rfl⟩ := hr b hb
    have h := C.coef_f Y hY 0 x
    rw [hd, Finsupp.zero_apply, eq_comm, sub_eq_zero, prev] at h
    split_ifs at h with hex
    · have h1 := hmin (.c hex.choose) (mem_support_iff.2 (h ▸ hb))
      have h2 := congrFun (C.N_pr _ _ _ hex.choose_spec) 0
      rw [Pi.add_apply, ev_same] at h2
      dsimp only at h1
      omega
    · exact hb h.symm

/-! ### Explicit subdivision in degree two -/

private theorem box_one_cases (hw : w ∈ box a {i}) : w = a ∨ w = a + ev i := by
  simpa [box_empty, sub_eq_iff_eq_add] using (box_insert (J := ∅) hw).imp And.right And.right

private theorem box_two_cases (hw : w ∈ box a {i, j}) :
    w = a ∨ w = a + ev i ∨ w = a + ev j ∨ w = a + ev i + ev j := by
  rcases box_insert hw with ⟨-, h⟩ | ⟨-, h⟩
  · exact (box_one_cases h).elim .inl fun h => .inr (.inr (.inl h))
  · rcases box_one_cases h with h | h <;>
      simp [eq_add_of_sub_eq h, add_right_comm a (ev j) (ev i)]

/-- A set is a cell when it lies in the lift of a block and covers it. -/
private theorem isCell_of {T : Set C.X} (hb : box (C.pr x) J ⊆ C.pr '' T)
    (hT : ∀ A, C.IsCell A → x ∈ A → C.pr '' A = box (C.pr x) J → T ⊆ A) : C.IsCell T := by
  obtain ⟨A, hA, hx, hp⟩ := C.cell_ex x J (hb.trans C.cell_sub_S)
  have h := hT A hA hx hp
  exact h.antisymm ((hA.1.image_subset_image_iff subset_rfl h).1 (hp.trans_subset hb)) ▸ hA

private theorem isCell_v (x : C.X) : C.IsCell {x} :=
  C.isCell_of (x := x) (J := ∅) (by simp [box_empty]) fun _ _ h _ => Set.singleton_subset_iff.2 h

private theorem isCell_e (h : C.N i s t) : C.IsCell {s, t} := by
  have ht := C.N_pr i s t h
  refine C.isCell_of (x := s) (J := {i}) (fun w hw => ?_) fun A hA hs hp => ?_
  · rcases box_one_cases hw with rfl | rfl
    exacts [⟨s, by simp, rfl⟩, ⟨t, by simp, ht⟩]
  · have hu := (C.cell_up hA hs (i := i) (hp ▸ ev_mem_box (by simp))).1
    exact Set.insert_subset hs (Set.singleton_subset_iff.2 (C.up_eq h ▸ hu))

variable {q : Fin 2 → Fin 2 → C.X}

section Around

variable (h : C.Around k x q)

include h

private theorem around_pr : C.pr (q 0 0) = C.pr x ∧ C.pr (q 1 0) = C.pr x + ev (k + 1) ∧
    C.pr (q 0 1) = C.pr x + ev (k + 2) ∧ C.pr (q 1 1) = C.pr x + ev (k + 1) + ev (k + 2) := by
  obtain ⟨rfl, h1, h2, h3, h4⟩ := h
  exact ⟨rfl, C.N_pr _ _ _ h1, C.N_pr _ _ _ h2, by rw [C.N_pr _ _ _ h4, C.N_pr _ _ _ h1]⟩

private theorem around_im : box (C.pr x) {k + 1, k + 2} ⊆ C.pr '' {q 0 0, q 1 0, q 0 1, q 1 1} := by
  obtain ⟨h0, h1, h2, h3⟩ := C.around_pr h
  intro w hw
  rcases box_two_cases hw with rfl | rfl | rfl | rfl
  exacts [⟨_, by simp, h0⟩, ⟨_, by simp, h1⟩, ⟨_, by simp, h2⟩, ⟨_, by simp, h3⟩]

private theorem around_box : box (C.pr x) {k + 1, k + 2} ⊆ S := (C.around_im h).trans C.cell_sub_S

/-- The vertices of a square lie in every cell containing the square. -/
private theorem around_mem (hA : C.IsCell A) (hx : x ∈ A)
    (hb : box (C.pr x) {k + 1, k + 2} ⊆ C.pr '' A) :
    q 0 0 ∈ A ∧ q 1 0 ∈ A ∧ q 0 1 ∈ A ∧ q 1 1 ∈ A := by
  obtain ⟨rfl, h1, h2, h3, h4⟩ := h
  obtain ⟨c1, c2, c3⟩ := box_ends hb (i := k + 1) (j := k + 2) (by simp) (by simp) (n12 k)
  have u1 := C.cell_up hA hx c1
  have u3 := (C.cell_up hA u1.1 (u1.2 ▸ c3)).1
  rw [C.up_eq h1] at u1 u3
  exact ⟨hx, u1.1, C.up_eq h2 ▸ (C.cell_up hA hx c2).1, C.up_eq h4 ▸ u3⟩

private theorem isCell_f : C.IsCell {q 0 0, q 1 0, q 0 1, q 1 1} :=
  C.isCell_of (C.around_im h) fun A hA hx hp => by
    obtain ⟨m0, m1, m2, m3⟩ := C.around_mem h hA hx hp.ge
    rintro y (rfl | rfl | rfl | rfl) <;> assumption

private theorem around_eq :
    q = ![![x, C.up (k + 2) x], ![C.up (k + 1) x, C.up (k + 2) (C.up (k + 1) x)]] := by
  obtain ⟨rfl, h1, h2, -, h4⟩ := h
  funext a b
  fin_cases a <;> fin_cases b <;> simp [C.up_eq h1, C.up_eq h2, C.up_eq h4]

private theorem around_ne : q 0 0 ≠ q 1 1 ∧ q 1 0 ≠ q 0 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := C.around_pr h
  constructor <;> intro e
  · rw [← e, h0] at h3
    simpa [ev, n12] using congrFun h3 (k + 1)
  · rw [← e, h1] at h2
    simpa [ev, n12] using congrFun h2 (k + 1)

end Around

/-- The vertex cell. -/
private def vc (x : C.X) : C.Cell := ⟨{x}, C.isCell_v x⟩

/-- The edge cell with vertices `s`, `t`. -/
private def ec (h : C.N i s t) : C.Cell := ⟨{s, t}, C.isCell_e h⟩

/-- The square cell with vertices `q 0 0`, `q 1 0`, `q 0 1`, `q 1 1`. -/
private def sc (h : C.Around k x q) : C.Cell := ⟨{q 0 0, q 1 0, q 0 1, q 1 1}, C.isCell_f h⟩

private theorem N_ne (h : C.N i s t) : s ≠ t := by
  rintro rfl
  simpa [ev] using congrFun (C.N_pr _ _ _ h) i

private theorem vc_lt (h : C.N i s t) : C.vc s < C.ec h ∧ C.vc t < C.ec h := by
  have := C.N_ne h
  constructor <;> refine lt_of_le_of_ne (by simp [vc, ec, ← Subtype.coe_le_coe]) fun e => ?_ <;>
    simpa [vc, ec, Set.ext_iff, this, this.symm] using congrArg Subtype.val e

private theorem ec_lt (h : C.Around k x q) :
    C.ec h.2.1 < C.sc h ∧ C.ec h.2.2.1 < C.sc h ∧ C.ec h.2.2.2.1 < C.sc h ∧
      C.ec h.2.2.2.2 < C.sc h := by
  have := C.N_ne h.2.1
  have := C.N_ne h.2.2.1
  have := C.around_ne h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    refine lt_of_le_of_ne (by rintro y (rfl | rfl) <;> simp [sc]) fun e => ?_ <;>
    have e := Set.ext_iff.1 (congrArg Subtype.val e) <;>
    have e0 := (e (q 0 0)).2 (by simp [sc]) <;> have e1 := (e (q 1 0)).2 (by simp [sc]) <;>
    have e2 := (e (q 0 1)).2 (by simp [sc]) <;>
    simp only [ec, Set.mem_insert_iff, Set.mem_singleton_iff] at e0 e1 e2 <;> grind

/-- The flag `A < B < D`. -/
private def flag3 {A B D : C.Cell} (h1 : A < B) (h2 : B < D) : Fin (2 + 1) ↪o C.Cell :=
  OrderEmbedding.ofStrictMono ![A, B, D] (by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    exacts [h1, h2])

/-- The two flags of a square cell `D` through the edge `s → t`, with sign `+` at `s` and `-` at
`t`. -/
private noncomputable def edFl (h : C.N i s t) {D : C.Cell} (hD : C.ec h < D) : OCh F C.Cell 2 :=
  δ (C.flag3 (C.vc_lt h).1 hD) - δ (C.flag3 (C.vc_lt h).2 hD)

/-- The eight flags of a square, with signs. -/
private noncomputable def sqFl (h : C.Around k x q) : OCh F C.Cell 2 :=
  C.edFl h.2.1 (C.ec_lt h).1 - C.edFl h.2.2.2.1 (C.ec_lt h).2.2.1 -
    C.edFl h.2.2.1 (C.ec_lt h).2.1 + C.edFl h.2.2.2.2 (C.ec_lt h).2.2.2

open Classical in
/-- The subdivided square with least vertex `x` orthogonal to `eₖ`, or zero if there is none. -/
private noncomputable def sqd (k : Fin 3) (x : C.X) : OCh F C.Cell 2 :=
  if h : ∃ q, C.Around k x q then C.sqFl h.choose_spec else 0

private theorem sqd_eq (h : C.Around k x q) : C.sqd (p := p) k x = C.sqFl h := by
  have h' : ∃ q, C.Around k x q := ⟨q, h⟩
  obtain rfl := (C.around_eq h).trans (C.around_eq h'.choose_spec).symm
  exact dite_eq_left h'

/-- The subdivided chain of a lattice two-chain. -/
private noncomputable def sqCh (z : Fin 3 → C.X → F) (hz : C.IsChain₂ z) : OCh F C.Cell 2 :=
  ∑ k, ∑ x ∈ (hz.1 k).toFinset, z k x • C.sqd k x

private theorem sqCh_eq_sum (z : Fin 3 → C.X → F) (hz : C.IsChain₂ z) (T : Fin 3 → Finset C.X)
    (hT : ∀ k x, z k x ≠ 0 → x ∈ T k) :
    C.sqCh z hz = ∑ k, ∑ x ∈ T k, z k x • C.sqd k x :=
  Finset.sum_congr rfl fun k _ => Finset.sum_subset (fun x hx => hT k x (by simpa using hx))
    fun x _ hx => by simp_all

private theorem sqCh_add {z z' : Fin 3 → C.X → F} (hz : C.IsChain₂ z) (hz' : C.IsChain₂ z')
    (h : C.IsChain₂ (z + z')) : C.sqCh (z + z') h = C.sqCh z hz + C.sqCh z' hz' := by
  classical
  let T (k) : Finset C.X := (hz.1 k).toFinset ∪ (hz'.1 k).toFinset
  rw [C.sqCh_eq_sum z hz T (by simp +contextual [T]), C.sqCh_eq_sum z' hz' T (by
    simp +contextual [T]), C.sqCh_eq_sum _ h T fun k x hx => by
      by_contra hc; simp_all [T]]
  simp [add_smul, Finset.sum_add_distrib]

private theorem sqCh_smul (c : F) {z : Fin 3 → C.X → F} (hz : C.IsChain₂ z)
    (h : C.IsChain₂ (c • z)) : C.sqCh (c • z) h = c • C.sqCh z hz := by
  rw [C.sqCh_eq_sum _ h (fun k => (hz.1 k).toFinset) fun k x hx => by
    simp only [Set.Finite.mem_toFinset]; rintro h'; simp_all, sqCh]
  simp [Finset.smul_sum, mul_smul]

open Classical in
/-- The subdivision of a basis element of dimension at most two, as a chain of lists. -/
private noncomputable def sdb : CB C.X → (List C.Cell →₀ F)
  | .o => δ []
  | .v x => δ [C.vc x]
  | .e i x => if h : C.N i x (C.up i x) then
      δ [C.vc x, C.ec h] - δ [C.vc (C.up i x), C.ec h] else 0
  | .f k x => Ph F (.refl _) 2 (C.sqd k x)
  | .c _ => 0

private theorem sdb_e (h : C.N i s t) :
    C.sdb (p := p) (.e i s) = δ [C.vc s, C.ec h] - δ [C.vc t, C.ec h] := by
  obtain rfl := C.up_eq h
  exact dite_eq_left h

private theorem Ph_edFl (h : C.N i s t) {D : C.Cell} (hD : C.ec h < D) :
    Ph F (.refl _) 2 (C.edFl h hD) = δ [C.vc s, C.ec h, D] - δ [C.vc t, C.ec h, D] := by
  rw [edFl, map_sub, Ph_single, Ph_single]; rfl

private noncomputable def sdL : (CB C.X →₀ F) →ₗ[F] (List C.Cell →₀ F) := linearCombination F C.sdb

private theorem sdL_single (b : CB C.X) : C.sdL (p := p) (δ b) = C.sdb b := by simp [sdL]

private theorem dl_three {Y : Type*} (A B D : Y)
    : dl F [A, B, D] = δ [B, D] - δ [A, D] + δ [A, B] := by
  simp only [dl, map_zero, sub_zero, map_sub]
  simp [sub_add]

private theorem sdL_del (b : CB C.X) (hb : C.Good b) (hr : rk b ≤ 3) :
    dd F C.Cell (C.sdL (δ b)) = C.sdL (C.del F (δ b)) := by
  rw [sdL_single, del_single]
  cases b with
  | o => simp [sdb, cbd, dd_single, dl]
  | v x => simp [sdb, cbd, dd_single, sdL_single, dl]
  | e i x =>
    have h := C.N_up (hb (ev_mem_box (m := i) (by simp)))
    rw [C.sdb_e h]
    simp [cbd, dd_single, sdL_single, dl, sdb]
  | f k x =>
    obtain ⟨q, h⟩ := C.good_around hb
    have e : C.sdb (p := p) (.f k x) = Ph F (.refl _) 2 (C.sqFl h) := by rw [sdb, C.sqd_eq h]
    obtain ⟨rfl, h1, h2, h3, h4⟩ := h
    simp only [e, cbd, sqFl, map_sub, map_add, C.Ph_edFl, sdL_single, C.up_eq h1, C.up_eq h2,
      C.sdb_e h1, C.sdb_e h2, C.sdb_e h3, C.sdb_e h4, dd_single, dl_three, one_smul]
    abel
  | c x => simp [rk] at hr

private theorem sdL_mem (b : CB C.X) (hb : C.Good b) (hr : rk b ≤ 3) (hb0 : b ≠ .o) (A : C.Cell)
    (hA : C.In A.1 b) : C.sdL (δ b) ∈ CC F {B | B ≤ A} := by
  have hv (y) (hy : y ∈ A.1) : C.vc y ≤ A := Set.singleton_subset_iff.2 hy
  have he {i s t} (h : C.N i s t) (h1 : s ∈ A.1) (h2 : t ∈ A.1) : C.ec h ≤ A :=
    Set.insert_subset h1 (Set.singleton_subset_iff.2 h2)
  rw [sdL_single]
  cases b with
  | o => exact absurd rfl hb0
  | v x => exact single_CC (by simp) (by simpa using hv x hA)
  | e i x =>
    have h := C.N_up (hb (ev_mem_box (m := i) (by simp)))
    have hu := (C.cell_up A.2 hA.1 (hA.2 (ev_mem_box (m := i) (by simp)))).1
    rw [C.sdb_e h]
    exact sub_mem (single_CC (by simpa using (C.vc_lt h).1) (by simp [hv _ hA.1, he h hA.1 hu]))
      (single_CC (by simpa using (C.vc_lt h).2) (by simp [hv _ hu, he h hA.1 hu]))
  | f k x =>
    obtain ⟨q, h⟩ := C.good_around hb
    obtain ⟨m0, m1, m2, m3⟩ := C.around_mem h A.2 hA.1 hA.2
    have hs : C.sc h ≤ A := by rintro y (rfl | rfl | rfl | rfl) <;> assumption
    have key {i s t} (h' : C.N i s t) (hD : C.ec h' < C.sc h) (h1 : s ∈ A.1) (h2 : t ∈ A.1) :
        Ph F (.refl _) 2 (C.edFl h' hD) ∈ CC F {B | B ≤ A} := by
      obtain ⟨l1, l2⟩ := C.vc_lt h'
      rw [Ph_edFl]
      exact sub_mem (single_CC (by simp [l1, l1.trans hD, hD]) (by simp [hv s h1, he h' h1 h2, hs]))
        (single_CC (by simp [l2, l2.trans hD, hD]) (by simp [hv t h2, he h' h1 h2, hs]))
    simp only [sdb, C.sqd_eq h, sqFl, map_sub, map_add]
    exact add_mem (sub_mem (sub_mem (key _ _ m0 m1) (key _ _ m2 m3)) (key _ _ m0 m2))
      (key _ _ m1 m3)
  | c x => simp [rk] at hr

/-- A cellular two-chain as a lattice two-chain. -/
private theorem sdL_eq (w : CB C.X →₀ F) (hw : w ∈ Sp {b | C.Good b ∧ rk b = 3}) :
    ∃ hz : C.IsChain₂ (fun k x => w (.f k x)),
      C.sdL w = Ph F (.refl _) 2 (C.sqCh (fun k x => w (.f k x)) hz) := by
  refine ⟨C.chain_two hw, ?_⟩
  rw [sdL, linearCombination_apply, Finsupp.sum, sqCh]
  simp only [map_sum, map_smul]
  rw [Finset.sum_sigma']
  refine (Finset.sum_bij (fun y _ => CB.f y.1 y.2) (by simp) ?_ (fun b hb => ?_) ?_).symm
  · rintro ⟨i, x⟩ _ ⟨j, y⟩ _ h
    cases h; rfl
  · have := (hw hb).2
    cases b with
    | f k x => exact ⟨⟨k, x⟩, by simpa using hb, rfl⟩
    | _ => simp [rk] at this
  · exact fun _ _ => rfl

local notation "∂" => dd F C.Cell

/-- The cells contained in every cell containing `b`. -/
private def low (b : CB C.X) : Set C.Cell := {a | b ≠ .o ∧ ∀ B : C.Cell, C.In B.1 b → a ≤ B}

private theorem low_eq {b : CB C.X} (hb : C.Good b) (hb0 : b ≠ .o) :
    ∃ A : C.Cell, C.In A.1 b ∧ C.low b = Set.Iic A := by
  obtain ⟨A, hA, h⟩ := C.cl_ex b hb hb0
  exact ⟨A, hA, Set.ext fun a =>
    ⟨fun ha => ha.2 A hA, fun ha => ⟨hb0, fun B hB => le_trans ha (h B hB)⟩⟩⟩

/-- A cycle of the order complex of the cells is homologous to a subdivided cellular cycle. -/
private theorem compare (n : ℕ) (sd : (CB C.X →₀ F) →ₗ[F] (List C.Cell →₀ F))
    (h0 : sd (δ .o) = δ [])
    (hsd : ∀ b, C.Good b → rk b ≤ n + 2 →
      sd (δ b) ∈ CC F (C.low b) ∧ ∂ (sd (δ b)) = sd (C.del F (δ b)))
    (x : OCh F C.Cell (n + 1)) (hx : bd F C.Cell n x = 0) :
    ∃ w ∈ Sp {b | C.Good b ∧ rk b = n + 2}, C.del F w = 0 ∧
      ∃ y ∈ CC F Set.univ, ∂ y = Ph F (.refl _) (n + 1) x - sd w := by
  -- the upper bounds of a list
  let U (l : List C.Cell) : Set C.Cell := {T | ∀ A ∈ l, A ≤ T}
  have hsub (l) : ∂ (δ l) ∈ Sp {l' | l'.Sublist l ∧ l'.length + 1 = l.length} := by
    rw [dd_single, one_smul]
    exact (supported_inter _ _).ge ⟨dl_sub l, dl_len l⟩
  have hU {l l'} (h : l'.Sublist l) : U l ⊆ U l' := fun T hT A hA => hT A (h.subset hA)
  have htop (l : List C.Cell) (hl : l.Pairwise (· < ·)) (h : l ≠ []) :
      ∃ T ∈ U l, ∀ T' ∈ U l, T ≤ T' := by
    obtain rfl | ⟨l', T, rfl⟩ := l.eq_nil_or_concat
    · exact absurd rfl h
    · simp only [List.concat_eq_append, List.pairwise_append] at hl ⊢
      exact ⟨T, fun A hA => by grind, fun T' h => h T (by simp)⟩
  let V (l : List C.Cell) := CC F {A | ∀ T ∈ U l, A ≤ T}
  -- the map back
  obtain ⟨ph, hph0, hph⟩ := ca_carrier ∂ (C.del F) 0 1 {l | l.Pairwise (· < ·)} List.length
    (fun l => Sp {b | C.Good b ∧ rk b = l.length ∧ ∀ T ∈ U l, C.In T.1 b})
    (fun l => Sp {b | C.Good b ∧ rk b + 1 = l.length ∧ ∀ T ∈ U l, C.In T.1 b}) [] (δ .o)
    (fun l hl => ca_mono (hsub l) fun l' ⟨h, h'⟩ => ⟨hl.sublist h, by omega,
      supported_mono fun b ⟨a, a', a''⟩ => ⟨a, by omega, fun T hT => a'' T (hU h hT)⟩⟩)
    (fun l _ => dd_dd _) (by simp) (fun _ _ _ => zero_mem _)
    (fun l hl hl0 => by
      obtain ⟨T, hT, hT'⟩ := htop l hl hl0
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (n := l.length) (by simpa using hl0)
      have e (m) : {b | C.Good b ∧ rk b = m ∧ ∀ T ∈ U l, C.In T.1 b} =
        {b | C.In T.1 b ∧ rk b = m} := Set.ext fun b => ⟨fun h => ⟨h.2.2 T hT, h.2.1⟩,
          fun h => ⟨C.good_of_in h.1, h.2, fun T' h' => C.in_mono (hT' T' h') h.1⟩⟩
      simp only [hj, Nat.succ_eq_add_one, Nat.add_right_cancel_iff, e]
      obtain ⟨a, J, hp⟩ := T.2.2.1
      exact C.cell_ac F J T.1 a T.2 hp j)
    (by simp [dd_single, dl]) (by simp [del_single, cbd])
    (ca_single ⟨trivial, rfl, fun T _ => trivial⟩) (n + 3)
  -- the homotopy
  obtain ⟨ho, hho0, hho⟩ := ca_carrier ∂ ∂ (.id - sd ∘ₗ ph) (-1)
    {l | l.Pairwise (· < ·) ∧ l.length < n + 3} List.length V V [] 0
    (fun l ⟨hl, hl'⟩ => ca_mono (hsub l) fun l' ⟨h, h'⟩ => ⟨⟨hl.sublist h, by omega⟩, by omega,
      CC_mono _ _ fun A hA T hT => hA T (hU h hT)⟩)
    (fun l _ => dd_dd _)
    (fun l ⟨hl, hl'⟩ => by
      have h1 := ca_eq (hph l hl hl').1 (∂ ∘ₗ sd) (sd ∘ₗ C.del F) fun b ⟨a, a', _⟩ =>
        (hsd b a (by omega)).2
      have h2 := (hph l hl hl').2
      simp_all)
    (fun l ⟨hl, hl'⟩ _ => sub_mem (single_CC hl fun A hA T hT => hT A hA)
      (ca_map (hph l hl hl').1 sd _ fun b ⟨a, a', a''⟩ =>
        ca_cc (hsd b a (by omega)).1 fun A hA T hT => hA.2 T (a'' T hT)))
    (fun l ⟨hl, _⟩ hl0 => by
      obtain ⟨T, hT, hT'⟩ := htop l hl hl0
      have e : {A | ∀ T ∈ U l, A ≤ T} = Set.Iic T :=
        Set.ext fun A => ⟨fun h => h T hT, fun h T' h' => h.trans (hT' T' h')⟩
      simp only [V, e]
      exact ca_ac_Iic T)
    (by simp [dd_single, dl]) (by simp [hph0, h0]) (zero_mem _) (n + 3)
  have hxP : Ph F (.refl _) (n + 1) x ∈
      Sp {l : List C.Cell | l.Pairwise (· < ·) ∧ l.length = n + 2} :=
    fun l hl => ⟨(Ph_mem _ _ x hl).1, by
      classical
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hl)
      simp⟩
  have hdx : ∂ (Ph F (.refl _) (n + 1) x) = 0 := by rw [dd_Ph, hx, map_zero]
  have e1 := ca_eq hxP (C.del F ∘ₗ ph) (ph ∘ₗ ∂) fun l ⟨h, h'⟩ => by
    simpa using (hph l h (by omega)).2
  have e2 := ca_eq hxP (∂ ∘ₗ ho) (-(ho ∘ₗ ∂) + (.id - sd ∘ₗ ph)) fun l h => by
    obtain ⟨h, h'⟩ := h
    simpa using (hho l ⟨h, by omega⟩ (by omega)).2
  refine ⟨ph _, ca_map hxP ph _ fun l ⟨h, h'⟩ => ?_, by simpa [hdx] using e1, ho _,
    ca_map hxP ho _ fun l ⟨h, h'⟩ => ?_, by simpa [hdx] using e2⟩
  · exact ca_mono (hph l h (by omega)).1 fun b hb => ⟨hb.1, hb.2.1.trans h'⟩
  · exact ca_cc (hho l ⟨h, by omega⟩ (by omega)).1 (Set.subset_univ _)

/-- The order complex of the cell poset is exact in degrees at least two. -/
private theorem cell_exact_ge_two [Fact p.Prime] (_hS : S.Finite)
    (hH2 : ∀ z : Fin 3 → C.X → F, C.IsChain₂ z → C.Closed₂ z → C.Bounds z) (m : ℕ)
    (x : OCh F C.Cell (m + 2)) (hx : bd F C.Cell (m + 1) x = 0) :
    ∃ y, bd F C.Cell (m + 2) y = x := by
  let car (b : CB C.X) := CC F (C.low b)
  obtain ⟨sd, h0, hsd⟩ := ca_carrier (C.del F) ∂ 0 1 {b | C.Good b} rk car car .o (δ [])
    (fun b hb => by
      rw [del_single]
      by_cases hb0 : b = .o
      · rw [hb0]; exact zero_mem _
      · obtain ⟨A, hA, h⟩ := C.low_eq hb hb0
        exact ca_mono (C.cbd_mem _ A.2 hA) fun b' ⟨e, h'⟩ => ⟨C.good_of_in h', by omega,
          CC_mono _ _ fun a ha => h ▸ ha.2 A h'⟩)
    (fun b hb => C.del_del _ b hb) (by simp) (fun _ _ _ => zero_mem _) (fun b hb hb0 => by
      obtain ⟨A, -, h⟩ := C.low_eq hb hb0
      simp only [car, h]
      exact ca_ac_Iic A)
    (by rw [del_single]; rfl) (by simp [dd_single, dl]) (single_CC .nil (by simp)) 5
  have hsd (b) (hb : C.Good b) := hsd b hb (by cases b <;> simp [rk])
  obtain ⟨w, hw, hdw, y, hy, hyx⟩ :=
    C.compare (m + 1) sd h0 (fun b hb _ => by simpa using hsd b hb) x hx
  obtain ⟨c, hc, rfl⟩ := C.glob_ge hH2 m _ hw hdw
  have e := ca_eq hc (∂ ∘ₗ sd) (sd ∘ₗ C.del F) fun b hb => by simpa using (hsd b hb).2
  refine ca_lift (y := y + sd c) (add_mem hy (ca_map hc sd _ fun b hb => ?_)) ?_
  · exact ca_cc (hsd b hb).1 (Set.subset_univ _)
  · rw [map_add, hyx, show ∂ (sd c) = _ from e]; exact sub_add_cancel _ _

/-- Every two-cycle of the order complex is homologous to a subdivided lattice two-cycle. -/
private theorem cell_two_rep (x : OCh F C.Cell 2) (hx : bd F C.Cell 1 x = 0) :
    ∃ z, ∃ hz : C.IsChain₂ z, C.Closed₂ z ∧ ∃ y, bd F C.Cell 2 y = x - C.sqCh z hz := by
  have h0 : C.sdL (p := p) (δ .o) = δ [] := by rw [sdL_single]; rfl
  obtain ⟨w, hw, hdw, y, hy, hyx⟩ := C.compare 1 C.sdL h0 (fun b hb hr => ⟨by
    by_cases hb0 : b = .o
    · rw [hb0, h0]; exact single_CC .nil (by simp)
    · obtain ⟨A, hA, h⟩ := C.low_eq hb hb0
      rw [h]; exact C.sdL_mem b hb hr hb0 A hA, C.sdL_del b hb hr⟩) x hx
  obtain ⟨hz, hzw⟩ := C.sdL_eq w hw
  refine ⟨_, hz, fun i x y _ => ?_, ca_lift hy (by rw [hyx, hzw, map_sub])⟩
  rw [← C.coef_e w hw i x, hdw]; rfl

end LCov

end

section

/-- The subdivided line: `v` stands for the interval from `v / 2` to `(v + 1) / 2`. -/
private structure Kh where
  v : ℤ

private instance : PartialOrder Kh := PartialOrder.lift
  (fun x => (OrderDual.toDual (x.v / 2), (x.v + 1) / 2)) fun ⟨a⟩ ⟨b⟩ h => by
    simp only [Prod.mk.injEq, OrderDual.toDual_inj] at h; congr; omega

private theorem Kh.le_iff {a b : Kh} : a ≤ b ↔ b.v / 2 ≤ a.v / 2 ∧ (a.v + 1) / 2 ≤ (b.v + 1) / 2 :=
    Iff.rfl

private theorem kh_ac (k : Type*) [CommRing k] (a : ℤ) {m : ℤ} (h : 2 * a ≤ m) :
    AC (CC k) (dd k Kh) {x | 2 * a ≤ x.v ∧ x.v ≤ m} := by
  obtain ⟨n, rfl⟩ := Int.le.dest h
  clear h
  induction n with
  | zero =>
    refine ac_cone _ ⟨2 * a⟩ (by simp) fun x hx => ?_
    simp only [Set.mem_ofPred_eq, Kh.le_iff] at *; omega
  | succ n ih =>
    have hs : {x : Kh | 2 * a ≤ x.v ∧ x.v ≤ 2 * a + n} ⊆
        {x | 2 * a ≤ x.v ∧ x.v ≤ 2 * a + (n + 1 : ℕ)} := fun x hx => ⟨hx.1, by grind⟩
    refine ac_of_rel dd_dd ?_ (CC_mono _ _ hs) ih
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
    · refine rel_down _ _ hs (fun t h1 h2 u hu => ?_) fun t h1 h2 =>
        ac_cone _ ⟨2 * a + 2 * j⟩ ⟨⟨?_, ?_⟩, ?_⟩ fun u hu => ?_ <;>
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iio, lt_iff_le_not_ge,
        Kh.le_iff] at * <;> omega
    · refine rel_up _ _ hs (fun t h1 h2 u hu => ?_) fun t h1 h2 =>
        ac_cone _ ⟨2 * a + 2 * j + 1⟩ ⟨⟨?_, ?_⟩, ?_⟩ fun u hu => ?_ <;>
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioi, lt_iff_le_not_ge,
        Kh.le_iff] at * <;> omega

private abbrev KI (a b : ℤ) := {x : Kh // 2 * (2 * a) ≤ x.v ∧ x.v ≤ 4 * b}

private theorem ev_app (i j : Fin 3) : ev i j = if j = i then 1 else 0 := Pi.single_apply _ _ _

attribute [local grind =] Set.mem_Icc Pi.le_def ev_app Pi.add_apply Pi.sub_apply

private theorem le_ev (v : Pt) (i : Fin 3) : v ≤ v + ev i := by grind

/-- Induction over the lattice points above `lo`. -/
private theorem pt_ind {lo : Pt} {P : Pt → Prop} (h0 : P lo)
    (hs : ∀ v i, lo ≤ v → P v → P (v + ev i)) {v : Pt} (hv : lo ≤ v) : P v := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v 0 - lo 0 + (v 1 - lo 1) + (v 2 - lo 2) = n :=
    Int.eq_ofNat_of_zero_le (by grind)
  induction n generalizing v with
  | zero =>
    have : v = lo := by ext j; fin_cases j <;> grind
    exact this ▸ h0
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, lo i < v i := by by_contra! h; grind
    have hv' : lo ≤ v - ev i := by grind
    exact sub_add_cancel v (ev i) ▸ hs _ i hv' (ih hv' (by fin_cases i <;> grind))

/-- A property that spreads along the edges of a lattice box holds everywhere or nowhere. -/
private theorem box_conn {a b : Pt} {P : Pt → Prop}
    (hs : ∀ i, ∀ w ∈ Set.Icc a b, w + ev i ∈ Set.Icc a b →
    (P w ↔ P (w + ev i))) {u v : Pt} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (h : P u) :
    P v := by
  have key {u} (hu : u ∈ Set.Icc a b) : P u ↔ P a :=
    pt_ind (P := fun u => u ≤ b → (P u ↔ P a)) (fun _ => Iff.rfl) (fun v i h ih h' =>
      have hv := (le_ev v i).trans h'
      (hs i v ⟨h, hv⟩ ⟨h.trans (le_ev v i), h'⟩).symm.trans (ih hv)) hu.1 hu.2
  exact (key hv).2 ((key hu).1 h)

private theorem Icc_succ {lo hi w : Pt} {k : Fin 3} (h : lo ≤ hi)
    (hw : w ∈ Set.Icc lo (hi + ev k)) :
    w k ≤ hi k ∧ w ∈ Set.Icc lo hi ∨ w k = hi k + 1 ∧ w - ev k ∈ Set.Icc lo hi := by grind

namespace LCov

variable {S : Set Pt} {Γ : Type} [Group Γ] (C : LCov S Γ)

/-- A section of the cover over the lattice box `[lo, hi]`. -/
private structure Sheet (lo hi : Pt) (φ : Pt → C.X) : Prop where
  pr : ∀ w ∈ Set.Icc lo hi, C.pr (φ w) = w
  N : ∀ i, ∀ w ∈ Set.Icc lo hi, w + ev i ∈ Set.Icc lo hi → C.N i (φ w) (φ (w + ev i))

variable {C} {lo hi lo' hi' : Pt} {φ ψ : Pt → C.X}

private theorem Sheet.mono (h : C.Sheet lo hi φ) (h1 : lo ≤ lo') (h2 : hi' ≤ hi)
    : C.Sheet lo' hi' φ :=
  have hs := Set.Icc_subset_Icc h1 h2
  ⟨fun w hw => h.pr w (hs hw), fun i w hw hw' => h.N i w (hs hw) (hs hw')⟩

private theorem Sheet.uniq (h : C.Sheet lo hi φ) (h' : C.Sheet lo hi ψ) {u w : Pt}
    (hu : u ∈ Set.Icc lo hi) (e : φ u = ψ u) (hw : w ∈ Set.Icc lo hi) : φ w = ψ w :=
  box_conn (P := fun w => φ w = ψ w) (fun i w h1 h2 =>
    ⟨fun e => by rw [← C.up_eq (h.N i w h1 h2), e, C.up_eq (h'.N i w h1 h2)],
      fun e => by rw [← C.dn_eq (h.N i w h1 h2), e, C.dn_eq (h'.N i w h1 h2)]⟩) hu hw e

private theorem exists_sheet (x : C.X) (h : C.pr x ≤ hi) (hS : Set.Icc (C.pr x) hi ⊆ S) :
    ∃ φ, C.Sheet (C.pr x) hi φ ∧ φ (C.pr x) = x := by
  classical
  refine pt_ind (P := fun hi => Set.Icc (C.pr x) hi ⊆ S →
    ∃ φ, C.Sheet (C.pr x) hi φ ∧ φ (C.pr x) = x) ?_ (fun hi k hle ih hS => ?_) h hS
  · refine fun _ => ⟨fun _ => x, ⟨by simp, fun i w h h' => ?_⟩, rfl⟩
    have := (h'.2 i).trans (h.1 i)
    simp [ev_app] at this
  · obtain ⟨φ, h1, h2⟩ := ih ((Set.Icc_subset_Icc_right (le_ev hi k)).trans hS)
    have up {w} (hw : w ∈ Set.Icc (C.pr x) (hi + ev k)) (h : w - ev k ∈ Set.Icc (C.pr x) hi) :
        C.N k (φ (w - ev k)) (C.up k (φ (w - ev k))) ∧ C.pr (C.up k (φ (w - ev k))) = w := by
      have := C.N_up (i := k) (x := φ (w - ev k))
        (by rw [h1.pr _ h, sub_add_cancel]; exact hS hw)
      exact ⟨this, by rw [C.N_pr _ _ _ this, h1.pr _ h, sub_add_cancel]⟩
    refine ⟨fun w => if w k ≤ hi k then φ w else C.up k (φ (w - ev k)),
      ⟨fun w hw => ?_, fun i w hw hw' => ?_⟩, by simp [hle k, h2]⟩
    · obtain ⟨h, h'⟩ | ⟨h, h'⟩ := Icc_succ hle hw <;> simp only [h]
      exacts [by simpa using h1.pr w h', by simpa using (up hw h').2]
    · have h5 : (w + ev i) k = w k + if k = i then 1 else 0 := by rw [Pi.add_apply, ev_app]
      have e : w + ev i - ev k = w - ev k + ev i := by abel
      obtain ⟨h, h'⟩ | ⟨h, h'⟩ := Icc_succ hle hw <;>
        obtain ⟨h3, h4⟩ | ⟨h3, h4⟩ := Icc_succ hle hw' <;> split_ifs at h5 with hk <;>
        first | omega | simp only [h, h3]
      · simpa using h1.N i w h' h4
      · simpa using h1.N i w h' h4
      · subst hk
        simpa using (up hw' h4).1
      · rw [e] at h4 ⊢
        have := C.sq i k _ _ _ _ (Ne.symm hk) (h1.N i _ h' h4) (up hw h').1
          (e ▸ (up hw' (e ▸ h4)).1) (by rw [(up hw h').2]; exact hS hw')
        simpa using this

/-- The greatest corner of a cell. -/
private noncomputable def top (A : C.Cell) : Pt := fun i => C.bas A i +
    if i ∈ C.dirs A then 1 else 0

private theorem bas_le_top (A : C.Cell) : C.bas A ≤ C.top A ∧ ∀ i, C.top A i ≤ C.bas A i + 1 := by
  grind [top]

private theorem box_Icc {a b : Pt} {J : Finset (Fin 3)}
    (h : ∀ i, b i = a i + if i ∈ J then 1 else 0) :
    box a J = Set.Icc a b := by
  ext w; simp only [box, Set.mem_Icc, Pi.le_def, ← forall_and, h]
  exact forall_congr' fun i => by split_ifs with h <;> simp [h] <;> omega

private theorem img (A : C.Cell) : C.pr '' A.1 = Set.Icc (C.bas A) (C.top A) :=
  (C.image_box A).trans (box_Icc fun _ => rfl)

private theorem mem_img {A : C.Cell} {x : C.X} (hx : x ∈ A.1) :
    C.pr x ∈ Set.Icc (C.bas A) (C.top A) := C.img A ▸ Set.mem_image_of_mem _ hx

private theorem cell_ne (A : C.Cell) : ∃ x, x ∈ A.1 := by
  obtain ⟨x, hx, -⟩ := C.img A ▸ Set.left_mem_Icc.2 (C.bas_le_top A).1
  exact ⟨x, hx⟩

private theorem Icc_inj {a b c d : Pt} (h : a ≤ b) (h' : c ≤ d) (e : Set.Icc a b = Set.Icc c d) :
    a = c ∧ b = d := by
  have h1 := (Set.Icc_subset_Icc_iff h).1 e.le
  have h2 := (Set.Icc_subset_Icc_iff h').1 e.ge
  exact ⟨h2.1.antisymm h1.1, h1.2.antisymm h2.2⟩

private theorem Sheet.cell (h : C.Sheet lo hi φ) (hle : lo ≤ hi) (h1 : ∀ i, hi i ≤ lo i + 1) :
    ∃ A : C.Cell, A.1 = φ '' Set.Icc lo hi ∧ C.bas A = lo ∧ C.top A = hi := by
  have e : C.pr '' (φ '' Set.Icc lo hi) = Set.Icc lo hi := by
    rw [Set.image_image, Set.image_congr h.pr, Set.image_id']
  let A : C.Cell := ⟨φ '' Set.Icc lo hi, by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ e; rw [← h.pr v hv, e, h.pr w hw],
    ⟨lo, Finset.univ.filter fun i => hi i = lo i + 1, by
      rw [e, box_Icc fun i => ?_]
      have := h1 i; have := Pi.le_def.1 hle i; simp; split_ifs <;> omega⟩, by
    rintro i _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [h.pr v hv, h.pr w hw] at e
    exact e ▸ h.N i v hv (e ▸ hw)⟩
  exact ⟨A, rfl, Icc_inj (C.bas_le_top A).1 hle ((C.img A).symm.trans e)⟩

private theorem Sheet.at (h : C.Sheet lo hi φ) {x : C.X} (hx : x ∈ φ '' Set.Icc lo hi) :
    C.pr x ∈ Set.Icc lo hi ∧ φ (C.pr x) = x := by
  obtain ⟨w, hw, rfl⟩ := hx; rw [h.pr w hw]; exact ⟨hw, rfl⟩

private theorem Sheet.up (h : C.Sheet lo hi φ) {i : Fin 3} {s t : C.X} (hs : s ∈ φ '' Set.Icc lo hi)
    (hN : C.N i s t) (ht : C.pr t ∈ Set.Icc lo hi) : t ∈ φ '' Set.Icc lo hi := by
  have e := C.N_pr _ _ _ hN
  refine ⟨_, ht, ?_⟩
  rw [e, ← C.up_eq (h.N i _ (h.at hs).1 (e ▸ ht)), (h.at hs).2, C.up_eq hN]

/-- Two sheets with a common point agree over the smaller box. -/
private theorem Sheet.incl (h : C.Sheet lo hi φ) (h' : C.Sheet lo' hi' ψ) (h1 : lo' ≤ lo)
    (h2 : hi ≤ hi')
    {x y : C.X} (hx : x ∈ φ '' Set.Icc lo hi) (hx' : x ∈ ψ '' Set.Icc lo' hi') :
    y ∈ φ '' Set.Icc lo hi ↔ y ∈ ψ '' Set.Icc lo' hi' ∧ C.pr y ∈ Set.Icc lo hi := by
  have key {v} (hv : v ∈ Set.Icc lo hi) : φ v = ψ v :=
    h.uniq (h'.mono h1 h2) (h.at hx).1 ((h.at hx).2.trans (h'.at hx').2.symm) hv
  exact ⟨fun hy => ⟨⟨_, Set.Icc_subset_Icc h1 h2 (h.at hy).1, (key (h.at hy).1).symm.trans
    (h.at hy).2⟩, (h.at hy).1⟩, fun hy => ⟨_, hy.2, (key hy.2).trans (h'.at hy.1).2⟩⟩

/-- A cell inside a sheet. -/
private theorem Sheet.sub (h : C.Sheet lo hi φ) {A : C.Cell} (hA : A.1 ⊆ φ '' Set.Icc lo hi) :
    A.1 = φ '' Set.Icc (C.bas A) (C.top A) ∧ lo ≤ C.bas A ∧ C.top A ≤ hi := by
  have h1 : Set.Icc (C.bas A) (C.top A) ⊆ Set.Icc lo hi := by
    rw [← C.img]; rintro _ ⟨x, hx, rfl⟩; exact (h.at (hA hx)).1
  refine ⟨Set.ext fun x => ⟨fun hx => ⟨_, mem_img hx, (h.at (hA hx)).2⟩, ?_⟩,
    (Set.Icc_subset_Icc_iff (C.bas_le_top A).1).1 h1⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ : w ∈ C.pr '' A.1 := by rwa [C.img]
    rwa [(h.at (hA hx)).2]

private theorem cell_sheet (A : C.Cell) : ∃ φ, C.Sheet (C.bas A) (C.top A) φ ∧
    A.1 = φ '' Set.Icc (C.bas A) (C.top A) := by
  have : Nonempty C.X := (C.cell_ne A).nonempty
  have h w (hw : w ∈ Set.Icc (C.bas A) (C.top A)) : ∃ x ∈ A.1, C.pr x = w := by
    rwa [← C.img] at hw
  choose! φ h1 h2 using h
  refine ⟨φ, ⟨h2, fun i w hw hw' => A.2.2.2 i _ (h1 w hw) _ (h1 _ hw') (by rw [h2 w hw, h2 _ hw'])⟩,
    Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have hw := mem_img hx
    exact ⟨_, hw, A.2.1 (h1 _ hw) hx (h2 _ hw)⟩
  · rintro ⟨w, hw, rfl⟩; exact h1 w hw

private theorem le_box {A B : C.Cell} (h : A ≤ B) : C.bas B ≤ C.bas A ∧ C.top A ≤ C.top B :=
  (Set.Icc_subset_Icc_iff (C.bas_le_top A).1).1 (by
    rw [← C.img, ← C.img]; exact Set.image_mono h)

private theorem box_act (g : Γ) (A : C.Cell) :
    C.bas (C.actHom g A) = C.bas A ∧ C.top (C.actHom g A) = C.top A := by
  refine Icc_inj (C.bas_le_top _).1 (C.bas_le_top A).1 ?_
  rw [← C.img, ← C.img]
  exact (Set.image_image _ _ _).trans (Set.image_congr fun x _ => C.pr_ρ g x)

end LCov

/-- Twice a lattice point. -/
private def dbl (v : Pt) : Pt := fun i => 2 * v i

/-- A tower of covers with one group of finer and finer lattice regions, whose limit is connected
and has no first cohomology and whose stages have no second homology. -/
private structure Tower (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] where
  S : ℕ → Set Pt
  fin : ∀ n, (S n).Finite
  C : ∀ n, LCov (S n) Γ
  ne : Nonempty (C 0).X
  d : ∀ n, (C n).X → (C (n + 1)).X
  d_pr : ∀ n x, (C (n + 1)).pr (d n x) = dbl ((C n).pr x)
  d_ρ : ∀ n g x, d n ((C n).ρ g x) = (C (n + 1)).ρ g (d n x)
  d_N : ∀ n i x y, (C n).N i x y → ∃ m, (C (n + 1)).N i (d n x) m ∧ (C (n + 1)).N i m (d n y)
  S_sub : ∀ n (a : Pt) (J : Set (Fin 3)),
    (∀ v : Pt, (∀ i, v i = a i ∨ i ∈ J ∧ v i = a i + 1) → v ∈ S n) →
    ∀ w : Pt, (∀ i, w i = 2 * a i ∨ i ∈ J ∧ (w i = 2 * a i + 1 ∨ w i = 2 * a i + 2)) → w ∈ S (n + 1)
  conn : ∀ f : ∀ n, (C n).X → ZMod p, (∀ n i x y, (C n).N i x y → f n x = f n y) →
    (∀ n x, f (n + 1) (d n x) = f n x) → ∀ n m x y, f n x = f m y
  H1 : ∀ (c : ∀ n, Fin 3 → (C n).X → (C n).X → ZMod p) (u : ∀ n, (C n).X → ZMod p),
    (∀ n i j x y z w, i ≠ j → (C n).N i x y → (C n).N j x z → (C n).N j y w → (C n).N i z w →
      c n i x y + c n j y w = c n j x z + c n i z w) →
    (∀ n i x y m, (C n).N i x y → (C (n + 1)).N i (d n x) m → (C (n + 1)).N i m (d n y) →
      c (n + 1) i (d n x) m + c (n + 1) i m (d n y) - c n i x y = u n y - u n x) →
    ∃ h : ∀ n, (C n).X → ZMod p, (∀ n i x y, (C n).N i x y → c n i x y = h n y - h n x) ∧
      ∀ n x, u n x = h (n + 1) (d n x) - h n x
  H2 : ∀ n (z : Fin 3 → (C n).X → ZMod p), (C n).IsChain₂ z → (C n).Closed₂ z → (C n).Bounds z

private theorem dbl_le {a b : Pt} : dbl a ≤ b ↔ a ≤ fun i => b i / 2 :=
  forall_congr' fun i => by simp only [dbl]; omega

private theorem le_dbl {a b : Pt} : b ≤ dbl a ↔ (fun i => (b i + 1) / 2) ≤ a :=
  forall_congr' fun i => by simp only [dbl]; omega

private theorem dbl_mono {a b : Pt} : dbl a ≤ dbl b ↔ a ≤ b :=
  forall_congr' fun i => by simp only [dbl]; omega

namespace Tower

open LCov

variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] (W : Tower p Γ) {n : ℕ}

private theorem exists_sub (A : (W.C n).Cell) : ∃ φ,
    (W.C (n + 1)).Sheet (dbl ((W.C n).bas A)) (dbl ((W.C n).top A)) φ ∧
      ∀ x ∈ A.1, φ (dbl ((W.C n).pr x)) = W.d n x := by
  obtain ⟨φ, hφ, hA⟩ := (W.C n).cell_sheet A
  have hb := ((W.C n).bas_le_top A).1
  have h0 := Set.left_mem_Icc.2 hb
  have e0 := W.d_pr n (φ ((W.C n).bas A))
  rw [hφ.pr _ h0] at e0
  obtain ⟨ψ, h1, h2⟩ := exists_sheet (W.d n (φ ((W.C n).bas A))) (hi := dbl ((W.C n).top A))
    (e0 ▸ dbl_mono.2 hb) (e0 ▸ fun w hw => W.S_sub n ((W.C n).bas A) ((W.C n).dirs A)
      (fun v hv => (W.C n).cell_sub_S (((W.C n).image_box A).ge hv)) w fun i => by
        have := Pi.le_def.1 hw.1 i; have := Pi.le_def.1 hw.2 i
        simp only [dbl, top] at *; split_ifs at * with h <;> simp [h] <;> omega)
  rw [e0] at h1 h2
  refine ⟨ψ, h1, ?_⟩
  rw [hA]; rintro _ ⟨w, hw, rfl⟩; rw [hφ.pr w hw]
  refine box_conn (P := fun w => ψ (dbl w) = W.d n (φ w)) (fun i w hw hw' => ?_) h0 hw h2
  obtain ⟨m, m1, m2⟩ := W.d_N n i _ _ (hφ.N i w hw hw')
  have e : dbl (w + ev i) = dbl w + ev i + ev i := by ext j; simp only [dbl, Pi.add_apply]; ring
  have a1 : dbl w ∈ Set.Icc (dbl ((W.C n).bas A)) (dbl ((W.C n).top A)) :=
    ⟨dbl_mono.2 hw.1, dbl_mono.2 hw.2⟩
  have a2 : dbl w + ev i + ev i ∈ Set.Icc (dbl ((W.C n).bas A)) (dbl ((W.C n).top A)) :=
    e ▸ ⟨dbl_mono.2 hw'.1, dbl_mono.2 hw'.2⟩
  have a3 := (⟨a1.1.trans (le_ev _ i), (le_ev _ i).trans a2.2⟩ : _ ∈ Set.Icc _ _)
  have k1 := h1.N i _ a1 a3
  have k2 := h1.N i _ a3 a2
  rw [e]
  exact ⟨fun h => by rw [← up_eq _ k2, ← up_eq _ k1, h, up_eq _ m1, up_eq _ m2],
    fun h => by rw [← dn_eq _ k1, ← dn_eq _ k2, h, dn_eq _ m2, dn_eq _ m1]⟩

/-- The section over the subdivision of a cell. -/
private noncomputable def sh (A : (W.C n).Cell) : Pt → (W.C (n + 1)).X := (W.exists_sub A).choose

/-- The subdivision of a cell. -/
private noncomputable def sub (A : (W.C n).Cell) : Set (W.C (n + 1)).X :=
  W.sh A '' Set.Icc (dbl ((W.C n).bas A)) (dbl ((W.C n).top A))

private theorem sheet (A : (W.C n).Cell) :
    (W.C (n + 1)).Sheet (dbl ((W.C n).bas A)) (dbl ((W.C n).top A)) (W.sh A) :=
  (W.exists_sub A).choose_spec.1

variable {W} {A B : (W.C n).Cell} {E : (W.C (n + 1)).Cell}

private theorem sh_d {x : (W.C n).X} (hx : x ∈ A.1) : W.sh A (dbl ((W.C n).pr x)) = W.d n x :=
  (W.exists_sub A).choose_spec.2 x hx

private theorem d_mem {x : (W.C n).X} (hx : x ∈ A.1) : W.d n x ∈ W.sub A :=
  ⟨_, ⟨dbl_mono.2 (mem_img hx).1, dbl_mono.2 (mem_img hx).2⟩, sh_d hx⟩

private theorem sub_le (h1 : (W.C n).bas B ≤ (W.C n).bas A) (h2 : (W.C n).top A ≤ (W.C n).top B)
    {y : (W.C (n + 1)).X} (hA : y ∈ W.sub A) (hB : y ∈ W.sub B) : A ≤ B := by
  intro x hx
  have hx' := mem_img hx
  obtain ⟨z, hz, e⟩ : (W.C n).pr x ∈ (W.C n).pr '' B.1 := by
    rw [img]; exact ⟨h1.trans hx'.1, hx'.2.trans h2⟩
  have h := ((W.sheet B).at (((W.sheet A).incl (W.sheet B) (dbl_mono.2 h1) (dbl_mono.2 h2)
    hA hB).1 (d_mem hx)).1).2
  rw [W.d_pr, ← e, sh_d hz] at h
  obtain ⟨g, rfl⟩ := (W.C n).trans z x e
  rw [W.d_ρ] at h
  rwa [(W.C (n + 1)).free g _ h.symm, map_one]

private theorem mem_sub (h : A ≤ B) {y : (W.C (n + 1)).X} : y ∈ W.sub A ↔ y ∈ W.sub B ∧
    (W.C (n + 1)).pr y ∈ Set.Icc (dbl ((W.C n).bas A)) (dbl ((W.C n).top A)) := by
  obtain ⟨x, hx⟩ := (W.C n).cell_ne A
  exact (W.sheet A).incl (W.sheet B) (dbl_mono.2 (le_box h).1) (dbl_mono.2 (le_box h).2) (d_mem hx)
    (d_mem (h hx))

/-- The least cell whose subdivision contains a given cell. -/
private theorem exists_car (h : ∃ A, E.1 ⊆ W.sub A) : ∃ A, ∀ B, A ≤ B ↔ E.1 ⊆ W.sub B := by
  obtain ⟨B, hB⟩ := h
  have hb {B} (hB : E.1 ⊆ W.sub B) := ((W.sheet B).sub hB).2
  simp only [dbl_le, le_dbl] at hb
  obtain ⟨φ, hφ, hA⟩ := (W.C n).cell_sheet B
  have hE := (W.C (n + 1)).bas_le_top E
  obtain ⟨A, h1, h2, h3⟩ := (hφ.mono (hb hB).1 (hb hB).2).cell
    (fun i => by have := Pi.le_def.1 hE.1 i; dsimp only; omega)
    (fun i => by have := hE.2 i; omega)
  have hAB : A ≤ B := by
    change A.1 ⊆ B.1
    rw [h1, hA]; exact Set.image_mono (Set.Icc_subset_Icc (hb hB).1 (hb hB).2)
  have hEA : E.1 ⊆ W.sub A := fun y hy => (mem_sub hAB).2 ⟨hB hy,
    (dbl_le.2 h2.le).trans (mem_img hy).1, (mem_img hy).2.trans (le_dbl.2 h3.ge)⟩
  refine ⟨A, fun B' => ⟨fun h y hy => ((mem_sub h).1 (hEA hy)).1, fun h => ?_⟩⟩
  obtain ⟨y, hy⟩ := (W.C (n + 1)).cell_ne E
  exact sub_le (h2 ▸ (hb h).1) (h3 ▸ (hb h).2) (hEA hy) (h hy)

/-- The cells of the next stage inside some subdivided cell. -/
private def P (W : Tower p Γ) (n : ℕ) (E : (W.C (n + 1)).Cell) : Prop := ∃ A
    : (W.C n).Cell, E.1 ⊆ W.sub A

private noncomputable def car (e : {E // W.P n E}) : (W.C n).Cell := (exists_car e.2).choose

private theorem car_le {e : {E // W.P n E}} : car e ≤ A ↔ e.1.1 ⊆ W.sub A :=
    (exists_car e.2).choose_spec A

private theorem sub_act (g : Γ) (h : E.1 ⊆ W.sub A) :
    ((W.C (n + 1)).actHom g E).1 ⊆ W.sub ((W.C n).actHom g A) := by
  obtain ⟨h1, h2⟩ := (W.C n).box_act g A
  obtain ⟨x, hx⟩ := (W.C n).cell_ne A
  have hs : (W.C (n + 1)).Sheet (dbl ((W.C n).bas A)) (dbl ((W.C n).top A))
      fun w => (W.C (n + 1)).ρ g (W.sh A w) :=
    ⟨fun w hw => ((W.C (n + 1)).pr_ρ g _).trans ((W.sheet A).pr w hw),
      fun i w hw hw' => (W.C (n + 1)).N_ρ _ _ _ _ ((W.sheet A).N i w hw hw')⟩
  rintro _ ⟨y, hy, rfl⟩
  refine ((hs.incl (W.sheet ((W.C n).actHom g A)) (by rw [h1]) (by rw [h2]) (x := W.d n
    ((W.C n).ρ g x)) ?_ (d_mem ⟨x, hx, rfl⟩)).1 ?_).1
  · obtain ⟨w, hw, h⟩ := d_mem hx
    exact ⟨w, hw, by rw [W.d_ρ, ← h]⟩
  · obtain ⟨w, hw, h⟩ := h hy
    exact ⟨w, hw, congrArg _ h⟩

private theorem P_act (g : Γ) (h : W.P n E) : W.P n ((W.C (n + 1)).actHom g E) :=
  h.imp' _ fun _ => sub_act g

private theorem car_act (g : Γ) (e : {E // W.P n E}) :
    car ⟨_, P_act g e.2⟩ = (W.C n).actHom g (car e) := by
  refine eq_of_forall_ge_iff fun B => ?_
  obtain ⟨B, rfl⟩ := ((W.C n).actHom g).surjective B
  rw [car_le, map_le_map_iff, car_le]
  refine ⟨fun h => ?_, sub_act g⟩
  simpa [← map_inv, ← RelIso.mul_apply, ← map_mul] using sub_act g⁻¹ h

end Tower
namespace Tower

open LCov

variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] {W : Tower p Γ} {n : ℕ}

/-- The part of the subdivision in a closed cell is acyclic. -/
private theorem cell_acyc (k : Type) [Field k] (A : (W.C n).Cell) :
    Acyc k {e : {E // W.P n E} // car e ≤ A} := by
  have hb := (W.C n).bas_le_top A
  have hI i : Acyc k (KI ((W.C n).bas A i) ((W.C n).top A i)) := by
    refine acyc_of_ac_range (.subtype _) ?_
    convert kh_ac k (2 * (W.C n).bas A i) (m := 4 * (W.C n).top A i)
      (by have := Pi.le_def.1 hb.1 i; omega) using 1
    exact Subtype.range_coe_subtype
  let q (E : (W.C (n + 1)).Cell) i : Kh := ⟨(W.C (n + 1)).bas E i + (W.C (n + 1)).top E i⟩
  have hq (e : {e : {E // W.P n E} // car e ≤ A}) i :
      2 * (2 * (W.C n).bas A i) ≤ (q e.1.1 i).v ∧ (q e.1.1 i).v ≤ 4 * (W.C n).top A i := by
    have h := ((W.sheet A).sub (car_le.1 e.2)).2
    have := Pi.le_def.1 h.1 i; have := Pi.le_def.1 h.2 i
    have := Pi.le_def.1 ((W.C (n + 1)).bas_le_top e.1.1).1 i
    simp only [dbl, q] at *; omega
  let c (e : {e : {E // W.P n E} // car e ≤ A}) i : KI _ _ := ⟨q e.1.1 i, hq e i⟩
  let f : {e : {E // W.P n E} // car e ≤ A} ↪o _ × _ × _ :=
    .ofMapLEIff (fun e => (c e 0, c e 1, c e 2)) fun e e' => by
      have h := (W.sheet A).sub (car_le.1 e.2)
      have h' := (W.sheet A).sub (car_le.1 e'.2)
      have h1 : e ≤ e' ↔ (W.C (n + 1)).bas e'.1.1 ≤ (W.C (n + 1)).bas e.1.1 ∧
          (W.C (n + 1)).top e.1.1 ≤ (W.C (n + 1)).top e'.1.1 := by
        refine ⟨fun h => le_box (show e.1.1 ≤ e'.1.1 from h), fun h2 => ?_⟩
        change e.1.1.1 ⊆ e'.1.1.1
        rw [h.1, h'.1]; exact Set.image_mono (Set.Icc_subset_Icc h2.1 h2.2)
      have h2 : (∀ i, q e.1.1 i ≤ q e'.1.1 i) ↔ e ≤ e' := by
        rw [h1, Pi.le_def, Pi.le_def, ← forall_and]
        refine forall_congr' fun i => ?_
        have h3 := (W.C (n + 1)).bas_le_top e.1.1; have := Pi.le_def.1 h3.1 i; have := h3.2 i
        have h4 := (W.C (n + 1)).bas_le_top e'.1.1; have := Pi.le_def.1 h4.1 i; have := h4.2 i
        simp only [Kh.le_iff, q]; omega
      rw [← h2, Fin.forall_fin_succ, Fin.forall_fin_two]; exact Iff.rfl
  refine acyc_of_ac_range f ?_
  convert ac_range_of_acyc (RelEmbedding.refl _) (acyc_prod k _ _ (hI 0) (acyc_prod k _ _ (hI 1)
    (hI 2))) using 1
  refine Set.ext fun ⟨⟨⟨x⟩, hx⟩, ⟨⟨y⟩, hy⟩, ⟨⟨z⟩, hz⟩⟩ => ⟨fun _ => ⟨_, rfl⟩, fun _ => ?_⟩
  let M : Pt := ![x, y, z]
  have hM : ∀ i, 2 * (2 * (W.C n).bas A i) ≤ M i ∧ M i ≤ 4 * (W.C n).top A i := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]; exact ⟨hx, hy, hz⟩
  have l1 : dbl ((W.C n).bas A) ≤ fun i => M i / 2 := fun i => by
    have := hM i; simp only [dbl]; omega
  have l2 : (fun i => (M i + 1) / 2) ≤ dbl ((W.C n).top A) := fun i => by
    have := hM i; simp only [dbl]; omega
  obtain ⟨E, h1, h2, h3⟩ := ((W.sheet A).mono l1 l2).cell (fun i => by dsimp only; omega)
    (fun i => by omega)
  have hE : E.1 ⊆ W.sub A := h1 ▸ Set.image_mono (Set.Icc_subset_Icc l1 l2)
  refine ⟨⟨⟨E, A, hE⟩, car_le.2 hE⟩, ?_⟩
  have h i : q E i = ⟨M i⟩ := by simp only [q, h2, h3]; congr 1; omega
  exact Prod.ext (Subtype.ext (h 0)) (Prod.ext (Subtype.ext (h 1)) (Subtype.ext (h 2)))

/-- The projection of the telescope of cells. -/
private noncomputable def r (W : Tower p Γ) (n : ℕ) : {E // W.P n E} →o (W.C n).Cell :=
  ⟨car, fun _ _ h => car_le.2 (Set.Subset.trans h (car_le.1 le_rfl))⟩

private abbrev Q (W : Tower p Γ) : Type := TQ (A := fun n => (W.C n).Cell) W.r

/-- The telescope has no first cohomology. -/
private theorem coh (c : W.Q → W.Q → ZMod p)
    (hc : ∀ a a' a'', a ≤ a' → a' ≤ a'' → c a a' + c a' a'' = c a a'') :
    ∃ h : W.Q → ZMod p, ∀ a a', a ≤ a' → c a a' = h a' - h a := by
  classical
  let γ n (x : (W.C n).X) A := c (.a n ((W.C n).vc x)) (.a n A)
  have haa {n} {A B : (W.C n).Cell} (h : A ≤ B) : (.a n A : W.Q) ≤ .a n B := TLe.aa _ _ _ h
  have hba {n A} {e : {E // W.P n E}} (h : e.1.1 ⊆ W.sub A) : (.b n e : W.Q) ≤ .a n A :=
    TLe.br _ _ _ (car_le.2 h)
  have hbi {n} (e : {E // W.P n E}) : (.b n e : W.Q) ≤ .a (n + 1) e.1 := TLe.bi _ _ _ le_rfl
  have hvc {n} {x : (W.C n).X} {A : (W.C n).Cell} (h : x ∈ A.1) : (W.C n).vc x ≤ A :=
    Set.singleton_subset_iff.2 h
  have hE n i x y : ∃ z : ZMod p, (W.C n).N i x y → ∀ A : (W.C n).Cell, x ∈ A.1 → y ∈ A.1 →
      z = γ n x A - γ n y A := by
    by_cases hN : (W.C n).N i x y
    · refine ⟨γ n x ((W.C n).ec hN) - γ n y ((W.C n).ec hN), fun _ A hx hy => ?_⟩
      have hA : (W.C n).ec hN ≤ A := Set.insert_subset hx (Set.singleton_subset_iff.2 hy)
      have h1 := hc _ _ _ (haa (hvc (Set.mem_insert x {y}))) (haa hA)
      have h2 := hc _ _ _ (haa (hvc (Set.mem_insert_of_mem x rfl))) (haa hA)
      linear_combination h1 - h2
    · exact ⟨0, fun h => absurd h hN⟩
  choose c' hc' using hE
  let V n A (e : {E // W.P n E}) := c (.b n e) (.a (n + 1) e.1) - c (.b n e) (.a n A)
  have hV {n A} {e e' : {E // W.P n E}} (h : e ≤ e') (h' : e'.1.1 ⊆ W.sub A) :
      c (.a (n + 1) e.1) (.a (n + 1) e'.1) = V n A e' - V n A e := by
    have hb : (.b n e : W.Q) ≤ .b n e' := TLe.bb _ _ _ h
    linear_combination hc _ _ _ (hbi e) (haa h) - hc _ _ _ hb (hbi e') + hc _ _ _ hb (hba h')
  have hs {n A} {s : (W.C (n + 1)).X} (h : s ∈ W.sub A) : ((W.C (n + 1)).vc s).1 ⊆ W.sub A :=
    Set.singleton_subset_iff.2 h
  have hVe {n A i s t} (hN : (W.C (n + 1)).N i s t) (h1 : s ∈ W.sub A) (h2 : t ∈ W.sub A) :
      c' (n + 1) i s t = V n A ⟨_, A, hs h2⟩ - V n A ⟨_, A, hs h1⟩ := by
    have hA : ((W.C (n + 1)).ec hN).1 ⊆ W.sub A :=
      Set.insert_subset h1 (Set.singleton_subset_iff.2 h2)
    have m1 := Set.mem_insert s {t}
    have m2 := Set.mem_insert_of_mem s (Set.mem_singleton t)
    have e1 := hV (e := ⟨_, A, hs h1⟩) (e' := ⟨_, A, hA⟩) (hvc m1) hA
    have e2 := hV (e := ⟨_, A, hs h2⟩) (e' := ⟨_, A, hA⟩) (hvc m2) hA
    rw [hc' _ _ _ _ hN ((W.C (n + 1)).ec hN) m1 m2]
    linear_combination e1 - e2
  have hd {n} (x : (W.C n).X) : W.d n x ∈ W.sub ((W.C n).vc x) := d_mem (Set.mem_singleton x)
  let u n x := V n ((W.C n).vc x) ⟨_, _, hs (hd x)⟩
  have hu {n} {A : (W.C n).Cell} {x} (hx : x ∈ A.1) :
      V n A ⟨_, A, hs (d_mem hx)⟩ = u n x - γ n x A := by
    linear_combination hc _ _ _ (hba (e := ⟨_, _, hs (hd x)⟩) (hs (hd x))) (haa (hvc hx))
  obtain ⟨h, h1, h2⟩ := W.H1 c' u (fun n i j x y z w hij hy hz hw hw' => by
    obtain ⟨A, mx, my, mz, mw⟩ : ∃ A : (W.C n).Cell, x ∈ A.1 ∧ y ∈ A.1 ∧ z ∈ A.1 ∧ w ∈ A.1 := by
      obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :
          ∃ k, i = k + 1 ∧ j = k + 2 ∨ j = k + 1 ∧ i = k + 2 := by
        clear * - hij; decide +revert
      · exact ⟨(W.C n).sc (q := ![![x, z], ![y, w]]) ⟨rfl, hy, hz, hw', hw⟩, by simp [sc]⟩
      · exact ⟨(W.C n).sc (q := ![![x, y], ![z, w]]) ⟨rfl, hz, hy, hw, hw'⟩, by simp [sc]⟩
    rw [hc' n i x y hy A mx my, hc' n j y w hw A my mw, hc' n j x z hz A mx mz,
      hc' n i z w hw' A mz mw]
    ring) (fun n i x y m h0 h1 h2 => by
    have hx := Set.mem_insert x {y}
    have hy := Set.mem_insert_of_mem x (Set.mem_singleton y)
    have dx := (W.sheet ((W.C n).ec h0)).at (d_mem hx)
    have dy := (W.sheet ((W.C n).ec h0)).at (d_mem hy)
    have dm := (W.sheet ((W.C n).ec h0)).up (d_mem hx) h1 ⟨dx.1.1.trans
      ((le_ev _ i).trans ((W.C (n + 1)).N_pr _ _ _ h1).ge),
      ((le_ev _ i).trans ((W.C (n + 1)).N_pr _ _ _ h2).ge).trans dy.1.2⟩
    rw [hVe h1 (d_mem hx) dm, hVe h2 dm (d_mem hy), hc' n i x y h0 ((W.C n).ec h0) hx hy,
      hu hx, hu hy]
    ring)
  choose X hX using fun n => (W.C n).cell_ne
  let H n A := h n (X n A) + γ n (X n A) A
  have hH {n A x} (hx : x ∈ A.1) : H n A = h n x + γ n x A := by
    obtain ⟨φ, hφ, hA⟩ := (W.C n).cell_sheet A
    have hs := hφ.at (hA ▸ hx)
    have hs' := hφ.at (hA ▸ hX n A)
    rw [← hs.2]
    refine box_conn (P := fun w => H n A = h n (φ w) + γ n (φ w) A) (fun i w hw hw' => ?_)
      hs'.1 hs.1 (by rw [hs'.2])
    have hN := hφ.N i w hw hw'
    have := h1 n i _ _ hN
    rw [hc' n i _ _ hN A (hA ▸ ⟨w, hw, rfl⟩) (hA ▸ ⟨_, hw', rfl⟩)] at this
    exact ⟨fun e => by linear_combination e + this, fun e => by linear_combination e - this⟩
  have hHA {n} {A B : (W.C n).Cell} (hAB : A ≤ B) : c (.a n A) (.a n B) = H n B - H n A := by
    rw [hH (hX n A), hH (hAB (hX n A))]
    linear_combination hc _ _ _ (haa (hvc (hX n A))) (haa hAB)
  have hK {n A} {y : (W.C (n + 1)).X} (hy : y ∈ W.sub A) :
      V n A ⟨_, A, hs hy⟩ = h (n + 1) y - H n A := by
    obtain ⟨w, hw, rfl⟩ := hy
    have h0 := d_mem (hX n A)
    refine box_conn (P := fun w => ∀ hw : W.sh A w ∈ W.sub A, V n A ⟨_, A, hs hw⟩ =
      h (n + 1) (W.sh A w) - H n A) (fun i w hw hw' => ?_) ((W.sheet A).at h0).1 hw ?_ ⟨w, hw, rfl⟩
    · have hN := (W.sheet A).N i w hw hw'
      have h3 : W.sh A w ∈ W.sub A := ⟨w, hw, rfl⟩
      have h4 : W.sh A (w + ev i) ∈ W.sub A := ⟨_, hw', rfl⟩
      have := (hVe hN h3 h4).symm.trans (h1 _ i _ _ hN)
      exact ⟨fun e _ => by linear_combination e h3 + this,
        fun e _ => by linear_combination e h4 - this⟩
    · rw [((W.sheet A).at h0).2]
      intro _
      rw [hu (hX n A), h2, hH (hX n A)]; ring
  refine ⟨fun
    | .a n A => H n A
    | .b n e => H (n + 1) e.1 - c (.b n e) (.a (n + 1) e.1), ?_⟩
  rintro _ _ (⟨n, A, B, hAB⟩ | ⟨n, e, e', he⟩ | ⟨n, e, A, he⟩ | ⟨n, e, A, he⟩)
  · exact hHA hAB
  · dsimp only
    linear_combination hc _ _ _ (TLe.bb _ _ _ he) (hbi e') - hc _ _ _ (hbi e) (haa he) + hHA he
  · have he := car_le.1 he
    have hy := hX _ e.1
    have := hV (e := ⟨_, A, hs (he hy)⟩) (e' := e) (hvc hy) he
    rw [hK (he hy)] at this
    dsimp only
    rw [hH hy]
    linear_combination this
  · dsimp only
    linear_combination hHA he - hc _ _ _ (hbi e) (haa he)

/-- The telescope is connected. -/
private theorem conn' (f : W.Q → ZMod p) (hf : ∀ a a', a ≤ a' → f a = f a') (a a' : W.Q)
    : f a = f a' := by
  have hvc {n} {x : (W.C n).X} {A : (W.C n).Cell} (h : x ∈ A.1) :
      f (.a n ((W.C n).vc x)) = f (.a n A) :=
    hf _ _ (TLe.aa _ _ _ (Set.singleton_subset_iff.2 h))
  have key := W.conn (fun n x => f (.a n ((W.C n).vc x))) (fun n i x y hN => by
    rw [hvc (A := (W.C n).ec hN) (Set.mem_insert x _),
      hvc (A := (W.C n).ec hN) (Set.mem_insert_of_mem x rfl)]) fun n x => by
    have h : ((W.C (n + 1)).vc (W.d n x)).1 ⊆ W.sub ((W.C n).vc x) :=
      Set.singleton_subset_iff.2 (d_mem (Set.mem_singleton x))
    exact (hf (.b n ⟨_, _, h⟩) _ (TLe.bi _ _ _ le_rfl)).symm.trans
      (hf _ _ (TLe.br _ _ _ (car_le.2 h)))
  have h (q : W.Q) : ∃ n x, f q = f (.a n ((W.C n).vc x)) := by
    have h n (A : (W.C n).Cell) : ∃ x, f (.a n A) = f (.a n ((W.C n).vc x)) := by
      exact ((W.C n).cell_ne A).imp fun x hx => (hvc hx).symm
    obtain ⟨n, A⟩ | ⟨n, e⟩ := q
    · exact ⟨n, h n A⟩
    · obtain ⟨x, hx⟩ := h _ e.1
      exact ⟨_, x, (hf _ _ (TLe.bi _ _ _ le_rfl)).trans hx⟩
  obtain ⟨n, x, h1⟩ := h a
  obtain ⟨m, y, h2⟩ := h a'
  rw [h1, h2]; exact key n m x y

/-- The action on the telescope. -/
private noncomputable def act (W : Tower p Γ) : Γ →* (W.Q ≃o W.Q) :=
  let f (g : Γ) : W.Q → W.Q := fun
    | .a n A => .a n ((W.C n).actHom g A)
    | .b n e => .b n ⟨(W.C (n + 1)).actHom g e.1, P_act g e.2⟩
  have h1 q : f 1 q = q := by cases q <;> simp [f]
  have hm g h q : f (g * h) q = f g (f h q) := by cases q <;> simp [f]
  have mono g : Monotone (f g) := by
    rintro _ _ (⟨n, _, _, h⟩ | ⟨n, _, _, h⟩ | ⟨n, _, _, h⟩ | ⟨n, _, _, h⟩)
    · exact .aa _ _ _ (((W.C n).actHom g).monotone h)
    · exact .bb _ _ _ (((W.C (n + 1)).actHom g).monotone h)
    · exact .br _ _ _ ((car_act g _).trans_le (((W.C n).actHom g).monotone h))
    · exact .bi _ _ _ (((W.C (n + 1)).actHom g).monotone h)
  { toFun g := (Equiv.mk (f g) (f g⁻¹) (fun q => by rw [← hm, inv_mul_cancel, h1])
      fun q => by rw [← hm, mul_inv_cancel, h1]).toOrderIso (mono g) (mono g⁻¹)
    map_one' := by ext q; exact h1 q
    map_mul' g h := by ext q; exact hm g h q }

end Tower
/-- **The poset of a tower**: a finite-dimensional free acyclic poset without quotient homology in
degrees at least three, containing the cell posets of all stages; every positive-degree coinvariant
homology class comes from some stage; it is exhausted by an increasing family of subsets `F m`. -/
private theorem Tower.exists_poset' {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] (W : Tower p Γ) :
    ∃ (Q : Type) (_ : PartialOrder Q) (τ : Γ →* (Q ≃o Q)), (∀ g q, τ g q = q → g = 1) ∧
      (∃ D, ∀ n, D < n → IsEmpty (Fin (n + 1) ↪o Q)) ∧ Acyc (ZMod p) Q ∧
      (∀ (H : Subgroup Γ) (n : ℕ) (x : OCh (ZMod p) Q (n + 3)),
        bd (ZMod p) Q (n + 2) x ∈ coKer (ZMod p) τ H (n + 2) →
          ∃ y, x - bd (ZMod p) Q (n + 3) y ∈ coKer (ZMod p) τ H (n + 3)) ∧
      ∃ j : ∀ n, (W.C n).Cell ↪o Q, (∀ n g a, j n ((W.C n).actHom g a) = τ g (j n a)) ∧
        (∀ (H : Subgroup Γ) (m : ℕ) (x : OCh (ZMod p) Q (m + 1)),
          bd (ZMod p) Q m x ∈ coKer (ZMod p) τ H m →
          ∃ n, ∃ x' : OCh (ZMod p) (W.C n).Cell (m + 1),
            bd (ZMod p) (W.C n).Cell m x' ∈ coKer (ZMod p) (W.C n).actHom H m ∧
            ∃ y, x - Finsupp.lmapDomain (ZMod p) (ZMod p) (fun s => s.trans (j n)) x' -
              bd (ZMod p) Q (m + 1) y ∈ coKer (ZMod p) τ H (m + 1)) ∧
        ∃ F : ℕ → Set Q, Monotone F ∧ (∀ q, ∃ m, q ∈ F m) ∧ (∀ n m a, n ≤ m → j n a ∈ F m) ∧
          ∀ (H : Subgroup Γ) (m d : ℕ) (x : OCh (ZMod p) Q (d + 1)),
            x ∈ Finsupp.supported (ZMod p) (ZMod p) {s | ∀ i, s i ∈ F m} →
            bd (ZMod p) Q d x ∈ LinearMap.range (Finsupp.lmapDomain (ZMod p) (ZMod p)
              (fun s : Fin (d + 1) ↪o (W.C m).Cell => s.trans (j m))) ⊔ coKer (ZMod p) τ H d →
            ∃ y ∈ Finsupp.supported (ZMod p) (ZMod p) {s | ∀ i, s i ∈ F m},
              x - bd (ZMod p) Q (d + 1) y ∈ LinearMap.range (Finsupp.lmapDomain (ZMod p) (ZMod p)
                (fun s : Fin (d + 1 + 1) ↪o (W.C m).Cell => s.trans (j m))) ⊔
                  coKer (ZMod p) τ H (d + 1) := by
  classical
  let j n : (W.C n).Cell ↪o W.Q := fA (A := fun n => (W.C n).Cell) W.r n
  have hj n g a : j n ((W.C n).actHom g a) = W.act g (j n a) := rfl
  have hτ g q (h : W.act g q = q) : g = 1 := by
    obtain ⟨n, A⟩ | ⟨n, e⟩ := q
    · exact (W.C n).actHom_free g A (TQ.a.inj h).2.eq
    · exact (W.C (n + 1)).actHom_free g e.1 (congrArg Subtype.val (TQ.b.inj h).2.eq)
  have st m := stage hτ (M := {q | lv q ≤ 2 * m}) (by rintro g (_ | _) <;> rfl) (hj m)
    (rel_lv (A := fun n => (W.C n).Cell) (r := W.r) (fun _ => cell_acyc (ZMod p)) m)
  have push (H : Subgroup Γ) m (x : OCh (ZMod p) W.Q (m + 1))
      (hx : bd (ZMod p) W.Q m x ∈ coKer (ZMod p) W.act H m) :
      ∃ n, ∃ x' : OCh (ZMod p) (W.C n).Cell (m + 1),
        bd (ZMod p) (W.C n).Cell m x' ∈ coKer (ZMod p) (W.C n).actHom H m ∧
        ∃ y, x - Jm (ZMod p) (j n) (m + 1) x' - bd (ZMod p) W.Q (m + 1) y ∈
          coKer (ZMod p) W.act H (m + 1) := by
    let n := x.support.sup fun s => Finset.univ.sup fun i => lv (s i)
    obtain ⟨y, -, x', h⟩ := st n H m x (fun s hs i => by
      have h1 : lv (s i) ≤ n := (Finset.le_sup (f := fun i => lv (s i)) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun s : _ ↪o W.Q => Finset.univ.sup fun i => lv (s i)) hs)
      exact h1.trans (by omega)) (Submodule.mem_sup_right hx)
    refine ⟨n, x', (Jm_coKer (hj n)).1 ?_, y, h⟩
    have h1 := KH_map (b := fun g => moveCh (ZMod p) (W.act g) m) (bd (ZMod p) W.Q m)
      (fun g v => bd_Jm (W.act g).toOrderEmbedding m v) h
    rw [map_sub, map_sub, bd_bd, sub_zero, bd_Jm] at h1
    simpa using sub_mem hx h1
  have ex (H : Subgroup Γ) d (hd : ∀ n (x : OCh (ZMod p) (W.C n).Cell (d + 1)),
      bd (ZMod p) (W.C n).Cell d x ∈ coKer (ZMod p) (W.C n).actHom H d →
        ∃ y, x - bd (ZMod p) (W.C n).Cell (d + 1) y ∈ coKer (ZMod p) (W.C n).actHom H (d + 1))
      (x : OCh (ZMod p) W.Q (d + 1)) (hx : bd (ZMod p) W.Q d x ∈ coKer (ZMod p) W.act H d) :
      ∃ y, x - bd (ZMod p) W.Q (d + 1) y ∈ coKer (ZMod p) W.act H (d + 1) := by
    obtain ⟨n, x', h1, y, h2⟩ := push H d x hx
    obtain ⟨y', h3⟩ := hd n x' h1
    refine ⟨y + Jm (ZMod p) (j n) (d + 1 + 1) y', ?_⟩
    convert add_mem h2 ((Jm_coKer (hj n)).2 h3) using 1
    rw [map_sub, ← bd_Jm, map_add]; abel
  obtain ⟨x0⟩ := W.ne
  refine ⟨W.Q, inferInstance, W.act, hτ, ⟨7, fun n hn => ⟨fun s => ?_⟩⟩,
    ⟨⟨.a 0 ((W.C 0).vc x0)⟩, exact_zero conn' (.a 0 ((W.C 0).vc x0)), fun n x hx => ?_⟩,
    fun H n => ex H (n + 2) fun m x hx => ⟨0, ?_⟩, j, hj, push, fun m => {q | lv q ≤ 2 * m},
    fun m m' h q (hq : lv q ≤ _) => hq.trans (by omega), fun q => ⟨lv q, ?_⟩,
    fun n m a h => Nat.mul_le_mul_left 2 h, fun H m d x hx hdx => ?_⟩
  · let ht : W.Q → ℕ := fun
      | .a n A => 4 + ((W.C n).dirs A).card
      | .b n e => ((W.C (n + 1)).dirs e.1).card
    have h1 q : ht q < 8 := by
      obtain ⟨n, A⟩ | ⟨n, e⟩ := q
      · have := card_finset_fin_le ((W.C n).dirs A); simp only [ht]; omega
      · have := card_finset_fin_le ((W.C (n + 1)).dirs e.1); simp only [ht]; omega
    have hm : StrictMono ht := by
      intro q q' h
      have hne := h.ne
      obtain ⟨n, A, B, h'⟩ | ⟨n, e, e', h'⟩ | ⟨n, e, A, -⟩ | ⟨n, e, A, -⟩ := h.le
      · exact Nat.add_lt_add_left (Finset.card_lt_card ((W.C n).dirs_lt
          (h'.lt_of_ne fun h => hne (h ▸ rfl)))) 4
      · exact Finset.card_lt_card ((W.C (n + 1)).dirs_lt
          (lt_of_le_of_ne h' fun h => hne (congrArg _ (Subtype.ext h))))
      all_goals have := card_finset_fin_le ((W.C (n + 1)).dirs e.1); simp only [ht]; omega
    have := Fintype.card_le_of_injective (fun i => (⟨ht (s i), h1 _⟩ : Fin 8)) fun i j h =>
      (hm.comp s.strictMono).injective (Fin.mk.inj h)
    simp at this; omega
  · cases n with
    | zero => exact exact_one coh x hx
    | succ n =>
      obtain ⟨y, hy⟩ := ex ⊥ (n + 1) (fun m x hx => by
        obtain ⟨y, hy⟩ := (W.C m).cell_exact_ge_two (W.fin m) (W.H2 m) n x (coKer_bot _ hx)
        exact ⟨y, by rw [hy, sub_self]; exact zero_mem _⟩) x (by rw [hx]; exact zero_mem _)
      exact ⟨y, (sub_eq_zero.1 (coKer_bot _ hy)).symm⟩
  · rw [map_zero, sub_zero]
    cases n with
    | zero => exact (W.C m).top_cell (W.fin m) H x hx
    | succ n =>
      have := (W.C m).chain_empty (n + 1 + 3) (by omega)
      rw [Subsingleton.elim x 0]; exact zero_mem _
  · change lv q ≤ _; omega
  · obtain ⟨y, hy, x', h⟩ := st m H d x hx hdx
    exact ⟨y, hy, Submodule.mem_sup.2 ⟨_, ⟨x', rfl⟩, _, h, by
      change Jm (ZMod p) (j m) (d + 1) x' + _ = _; abel⟩⟩

end

section

/-- The path system (universal cover) of an open set `U`: `P` is the set of points of the cover,
`tr q u` the transport of `q` along the straight segment from `pt q` to `u`. -/
private structure PathSys (U : Set E3) where
  Γ : Type
  [grp : Group Γ]
  P : Type
  pt : P → E3
  pt_mem : ∀ q, pt q ∈ U
  pt_surj : ∀ u ∈ U, ∃ q, pt q = u
  ρ : Γ →* Equiv.Perm P
  pt_ρ : ∀ g q, pt (ρ g q) = pt q
  free : ∀ g q, ρ g q = q → g = 1
  trans : ∀ q q', pt q = pt q' → ∃ g, ρ g q = q'
  tr : P → E3 → P
  pt_tr : ∀ q u, segment ℝ (pt q) u ⊆ U → pt (tr q u) = u
  tr_ρ : ∀ g q u, segment ℝ (pt q) u ⊆ U → tr (ρ g q) u = ρ g (tr q u)
  tr_self : ∀ q, tr q (pt q) = q
  tr_tr : ∀ q u v, convexHull ℝ {pt q, u, v} ⊆ U → tr (tr q u) v = tr q v
  -- locally constant functions on the cover are constant
  conn : ∀ (A : Type) (f : P → A), (∀ q, ∃ ε > 0, ∀ u ∈ Metric.ball (pt q) ε, f (tr q u) = f q) →
    ∀ q q', f q = f q'
  -- the cover has no first cohomology
  H1 : ∀ (A : Type) [AddCommGroup A] (c : P → P → A), (∀ q, ∃ ε > 0, Metric.ball (pt q) ε ⊆ U ∧
      ∀ u ∈ Metric.ball (pt q) ε, ∀ v ∈ Metric.ball (pt q) ε, ∀ w ∈ Metric.ball (pt q) ε,
      c (tr q u) (tr q v) + c (tr q v) (tr q w) = c (tr q u) (tr q w)) →
    ∃ h : P → A, ∀ q, ∃ ε > 0, ∀ u ∈ Metric.ball (pt q) ε, ∀ v ∈ Metric.ball (pt q) ε,
      c (tr q u) (tr q v) = h (tr q v) - h (tr q u)

attribute [instance] PathSys.grp

open Set Topology Filter Metric

section Primitive

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A] {c : X → X → A}

/-- The covering `X × A → X` whose sheets are the local primitives of `c`. -/
private structure Twist (c : X → X → A) where
  fst : X
  snd : A

private instance : TopologicalSpace (Twist c) where
  IsOpen W := ∀ q ∈ W, ∀ᶠ y in 𝓝 q.1, ⟨y, q.2 + c q.1 y⟩ ∈ W
  isOpen_univ _ _ := .of_forall fun _ ↦ trivial
  isOpen_inter _ _ h h' q hq := (h q hq.1).and (h' q hq.2)
  isOpen_sUnion _ h q := fun ⟨W, hW, hq⟩ ↦ (h W hW q hq).mono fun _ hy ↦ ⟨W, hW, hy⟩

private instance : AddAction A (Twist c) where
  vadd a q := ⟨q.1, a + q.2⟩
  zero_vadd q := congrArg (Twist.mk q.1) (zero_add q.2)
  add_vadd a b q := congrArg (Twist.mk q.1) (add_assoc a b q.2)

/-- A locally additive `c` on a simply connected space has a primitive. -/
private theorem exists_prim [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hc : ∀ x, ∃ O ∈ 𝓝 x, ∀ u ∈ O, ∀ v ∈ O, ∀ w ∈ O, c u v + c v w = c u w) :
    ∃ h : X → A, ∀ x, ∃ O ∈ 𝓝 x, ∀ v ∈ O, ∀ w ∈ O, c v w = h w - h v := by
  have hs (q : Twist c) : ∀ᶠ r in 𝓝 q, r.2 = q.2 + c q.1 r.1 := by
    obtain ⟨O, hO, h⟩ := hc q.1
    obtain ⟨V, hVO, hV, hq⟩ := mem_nhds_iff.1 hO
    refine mem_nhds_iff.2 ⟨{r | r.1 ∈ V ∧ r.2 = q.2 + c q.1 r.1}, fun r hr ↦ hr.2, fun r hr ↦ ?_,
      hq, by simpa using h _ (hVO hq) _ (hVO hq) _ (hVO hq)⟩
    filter_upwards [hV.mem_nhds hr.1] with y hy
    exact ⟨hy, by rw [hr.2, add_assoc, h _ (hVO hq) _ (hVO hr.1) _ (hVO hy)]⟩
  have hf : Continuous (Twist.fst (c := c)) := continuous_def.2 fun O hO q hq ↦ hO.mem_nhds hq
  have ho : IsOpenMap (Twist.fst (c := c)) := fun W hW ↦ isOpen_iff_mem_nhds.2 fun _ ⟨q, hq, h⟩ ↦
    h ▸ (hW q hq).mono fun y hy ↦ ⟨_, hy, rfl⟩
  have cov : IsAddQuotientCoveringMap (Twist.fst (c := c)) A :=
    { ho.isQuotientMap hf fun x ↦ ⟨⟨x, 0⟩, rfl⟩ with
      continuous_const_vadd := fun a ↦ continuous_def.2 fun W hW q hq ↦
        (hW _ hq).mono fun y hy ↦ cast (congrArg (⟨y, ·⟩ ∈ W) (add_assoc a q.2 _)) hy
      apply_eq_iff_mem_orbit := fun {q r} ↦
        ⟨fun h ↦ ⟨q.2 - r.2, by cases q; cases r; cases h; exact congrArg _ (sub_add_cancel _ _)⟩,
          by rintro ⟨a, rfl⟩; rfl⟩
      disjoint := fun q ↦ ⟨_, hs q, fun a ⟨_, ⟨r, hr, h⟩, hr'⟩ ↦ by
        subst h
        exact add_eq_right.1 (hr'.trans hr.symm)⟩ }
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨σ, ⟨-, hσ⟩, -⟩ :=
    cov.isCoveringMap.existsUnique_continuousMap_lifts (.id X) x₀ ⟨x₀, 0⟩ rfl
  have hσ : ∀ x, (σ x).1 = x := congrFun hσ
  refine ⟨fun x ↦ (σ x).2, fun x ↦ ?_⟩
  obtain ⟨O, hO, h⟩ := hc x
  refine ⟨_, inter_mem hO (σ.continuous.continuousAt.eventually (hs (σ x))),
    fun v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ ↦ ?_⟩
  change c v w = (σ w).2 - (σ v).2
  simp only [mem_ofPred_eq, hσ] at hv' hw'
  rw [hv', hw', ← h x (mem_of_mem_nhds hO) v hv w hw]
  abel

end Primitive

section Cover

variable {U : Set E3} {C : Type} [TopologicalSpace C] {p : C → U} (cov : IsCoveringMap p)

/-- `σ` is a continuous section over the open convex set `V`. -/
private def IsSec (p : C → U) (V : Set E3) (σ : E3 → C) : Prop :=
  IsOpen V ∧ Convex ℝ V ∧ ContinuousOn σ V ∧ ∀ u ∈ V, (p (σ u) : E3) = u

include cov in
/-- Lifts of the same map that agree at a point agree. -/
private theorem lift_unique {V : Set E3} (hV : IsPreconnected V) {f g : E3 → C}
    (hf : ContinuousOn f V)
    (hg : ContinuousOn g V) (h : ∀ u ∈ V, (p (f u) : E3) = p (g u)) {x u : E3} (hx : x ∈ V)
    (hu : u ∈ V) (hxu : f x = g x) : f u = g u :=
  cov.eqOn_of_comp_eqOn hV hf hg (fun u hu ↦ Subtype.ext (h u hu)) hx hxu hu

open Classical in
/-- Transport along a straight segment. -/
private noncomputable def trp (p : C → U) (q : C) (u : E3) : C :=
  if h : ∃ V σ, IsSec p V σ ∧ (p q : E3) ∈ V ∧ u ∈ V ∧ σ (p q) = q then h.choose_spec.choose u
  else q

include cov in
private theorem trp_eq {V : Set E3} {σ : E3 → C} (h : IsSec p V σ) {q : C} {u : E3}
    (hq : (p q : E3) ∈ V)
    (hu : u ∈ V) (hσ : σ (p q) = q) : trp p q u = σ u := by
  have H : ∃ V σ, IsSec p V σ ∧ (p q : E3) ∈ V ∧ u ∈ V ∧ σ (p q) = q := ⟨V, σ, h, hq, hu, hσ⟩
  rw [trp, dite_eq_left H]
  obtain ⟨h1, h2, h3, h4⟩ := H.choose_spec.choose_spec
  exact lift_unique cov (h1.2.1.inter h.2.1).isPreconnected (h1.2.2.1.mono inter_subset_left)
    (h.2.2.1.mono inter_subset_right) (fun u hu ↦ (h1.2.2.2 u hu.1).trans (h.2.2.2 u hu.2).symm)
    ⟨h2, hq⟩ ⟨h3, hu⟩ (h4.trans hσ.symm)

variable (hU : IsOpen U)

include cov in
private theorem isSec_trp (q : C) {V : Set E3} (ho : IsOpen V) (hc : Convex ℝ V) (hV : V ⊆ U)
    (hq : (p q : E3) ∈ V) : IsSec p V (trp p q) ∧ trp p q (p q) = q := by
  classical
  have := hc.contractibleSpace ⟨_, hq⟩
  have := ho.locallyPathConnectedSpace
  obtain ⟨σ, ⟨h1, h2⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    ⟨inclusion hV, continuous_inclusion hV⟩ ⟨_, hq⟩ q rfl
  obtain ⟨g, hg⟩ : ∃ g : E3 → C, ∀ z : V, g z = σ z :=
    ⟨fun z ↦ if hz : z ∈ V then σ ⟨z, hz⟩ else q, by simp⟩
  have hgq := (hg ⟨_, hq⟩).trans h1
  have h : IsSec p V g := by
    refine ⟨ho, hc, ?_, fun u hu ↦ ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      convert σ.continuous
      ext z
      exact hg z
    · rw [hg ⟨u, hu⟩]
      exact congrArg Subtype.val (congrFun h2 ⟨u, hu⟩)
  have e : ∀ u ∈ V, trp p q u = g u := fun u hu ↦ trp_eq cov h hq hu hgq
  exact ⟨⟨ho, hc, h.2.2.1.congr e, fun u hu ↦ by rw [e u hu, h.2.2.2 u hu]⟩, (e _ hq).trans hgq⟩

include cov hU in
private theorem exists_sec (q : C) {F : Set E3} (hF : F.Finite) (hq : (p q : E3) ∈ F)
    (h : convexHull ℝ F ⊆ U) : ∃ V, IsSec p V (trp p q) ∧ F ⊆ V ∧ trp p q (p q) = q := by
  obtain ⟨δ, hδ, hV⟩ := (hF.isCompact_convexHull ℝ).exists_thickening_subset_open hU h
  have hFV := (subset_convexHull ℝ F).trans (self_subset_thickening hδ _)
  have := isSec_trp cov q isOpen_thickening ((convex_convexHull ℝ F).thickening δ) hV (hFV hq)
  exact ⟨_, this.1, hFV, this.2⟩

include cov hU in
/-- Transport from `q` is a local inverse of `p` near `q`. -/
private theorem exists_sheet (q : C) : ContinuousAt (trp p q) (p q) ∧ trp p q (p q) = q ∧
    ∀ δ > 0, ∀ᶠ r in 𝓝 q, trp p q (p r) = r ∧ (p r : E3) ∈ ball (p q : E3) δ := by
  obtain ⟨V, h, hV, hq⟩ := exists_sec cov hU q (finite_singleton (p q : E3)) rfl (by simp)
  have hc : ContinuousAt (fun r ↦ (p r : E3)) q :=
    (continuous_subtype_val.comp cov.continuous).continuousAt
  have hs := h.2.2.1.continuousAt (h.1.mem_nhds (hV rfl))
  obtain ⟨N, hN, hqN, hi⟩ := cov.isLocalHomeomorph.isLocallyInjective q
  refine ⟨hs, hq, fun δ hδ ↦ ?_⟩
  filter_upwards [(hs.comp (f := fun r ↦ (p r : E3)) hc).eventually (hN.mem_nhds (by simpa [hq])),
    hN.mem_nhds hqN, hc.eventually (h.1.mem_nhds (hV rfl)), hc.eventually (ball_mem_nhds _ hδ)]
    with r h1 h2 h3 h4
  exact ⟨hi h1 h2 (Subtype.ext (h.2.2.2 _ h3)), h4⟩

include cov in
/-- A lift `F` of `b` that agrees with `b` at one point of a sheet agrees on the sheet. -/
private theorem lift_move {F : C → C} (hF : Continuous F) {b : E3 → E3}
    (hb : ∀ q, (p (F q) : E3) = b (p q))
    {V W B : Set E3} {σ τ : E3 → C} (hσ : IsSec p V σ) (hτ : IsSec p W τ) (hB : IsPreconnected B)
    (hBV : B ⊆ V) (hc : ContinuousOn b B) (hBW : MapsTo b B W) {x u : E3} (hx : x ∈ B) (hu : u ∈ B)
    (h : F (σ x) = τ (b x)) : F (σ u) = τ (b u) :=
  lift_unique cov hB (hF.comp_continuousOn (hσ.2.2.1.mono hBV)) (hτ.2.2.1.comp hc hBW)
    (fun u hu ↦ ((hb _).trans (congrArg b (hσ.2.2.2 u (hBV hu)))).trans
      (hτ.2.2.2 _ (hBW hu)).symm) hx hu h

variable [SimplyConnectedSpace C] [LocallyPathConnectedSpace C]

include cov in
private theorem exists_lift_homeo (B : U ≃ₜ U) {q q' : C} (h : p q' = B (p q)) :
    ∃ F : C ≃ₜ C, F q = q' ∧ ∀ x, p (F x) = B (p x) := by
  have L (B : U ≃ₜ U) {q q'} (h : p q' = B (p q)) :
      ∃ F : C(C, C), F q = q' ∧ ∀ x, p (F x) = B (p x) :=
    have ⟨F, h, _⟩ := cov.existsUnique_continuousMap_lifts
      ⟨B ∘ p, B.continuous.comp cov.continuous⟩ q q' h
    ⟨F, h.1, congrFun h.2⟩
  have e {K : C → C} {x} (hK : Continuous K) (h : ∀ y, p (K y) = p y) (hx : K x = x) y : K y = y :=
    congrFun (cov.eq_of_comp_eq hK continuous_id (funext h) x hx) y
  obtain ⟨F, h1, h2⟩ := L B h
  obtain ⟨G, h3, h4⟩ := L B.symm (B.symm_apply_eq.2 h).symm
  exact ⟨⟨⟨F, G, e (x := q) (by fun_prop) (by simp [h2, h4]) (by simp [h1, h3]),
    e (x := q') (by fun_prop) (by simp [h2, h4]) (by simp [h1, h3])⟩, F.continuous, G.continuous⟩,
    h1, h2⟩

/-- The path system of a simply connected cover. -/
private noncomputable def covSys (hp : Function.Surjective p) : PathSys U where
  Γ := deck p
  P := C
  pt q := p q
  pt_mem q := (p q).2
  pt_surj u hu := (hp ⟨u, hu⟩).imp fun q h ↦ congrArg _ h
  ρ := MulAction.toPermHom _ _
  pt_ρ g q := congrArg _ (deck.proj_smul g q)
  free g q h := Subtype.ext (Homeomorph.ext
    (congrFun (cov.eq_of_comp_eq g.1.continuous continuous_id g.2 q h)))
  trans q q' h :=
    have ⟨F, h1, h2⟩ := exists_lift_homeo cov (.refl U) (q := q) (q' := q') (Subtype.ext h.symm)
    ⟨⟨F, funext h2⟩, h1⟩
  tr := trp p
  pt_tr q u h := by
    obtain ⟨V, h1, h2, -⟩ := exists_sec cov hU q (F := {(p q : E3), u}) (by simp) (.inl rfl)
      (by rwa [convexHull_pair])
    exact h1.2.2.2 u (h2 (.inr rfl))
  tr_ρ g q u h := by
    obtain ⟨V, h1, h2, h3⟩ := exists_sec cov hU q (F := {(p q : E3), u}) (by simp) (.inl rfl)
      (by rwa [convexHull_pair])
    have hg : ∀ x, (p (g • x) : E3) = p x := fun x ↦ congrArg _ (deck.proj_smul g x)
    exact trp_eq cov (σ := fun x ↦ g • trp p q x) ⟨h1.1, h1.2.1, h1.2.2.1.const_smul g, fun x hx ↦
      (hg _).trans (h1.2.2.2 x hx)⟩ (hg q ▸ h2 (.inl rfl)) (h2 (.inr rfl)) (by
        change g • trp p q (p (g • q)) = g • q
        rw [hg, h3])
  tr_self q := (exists_sheet cov hU q).2.1
  tr_tr q u v h := by
    obtain ⟨V, h1, h2, -⟩ := exists_sec cov hU q (F := {(p q : E3), u, v}) (by simp) (.inl rfl) h
    have hu := h2 (.inr (.inl rfl))
    have := h1.2.2.2 u hu
    exact trp_eq cov h1 (this.symm ▸ hu) (h2 (.inr (.inr rfl))) (by rw [this])
  conn A f h q q' := by
    refine IsLocallyConstant.apply_eq_of_preconnectedSpace
      ((IsLocallyConstant.iff_eventually_eq f).2 fun q ↦ ?_) q q'
    obtain ⟨ε, hε, h⟩ := h q
    obtain ⟨-, -, h1⟩ := exists_sheet cov hU q
    exact (h1 ε hε).mono fun r hr ↦ hr.1 ▸ h _ hr.2
  H1 A _ c h := by
    obtain ⟨f, hf⟩ := exists_prim (c := c) fun q ↦ by
      obtain ⟨ε, hε, -, h⟩ := h q
      obtain ⟨-, -, h1⟩ := exists_sheet cov hU q
      refine ⟨_, h1 ε hε, fun u hu v hv w hw ↦ ?_⟩
      have := h _ hu.2 _ hv.2 _ hw.2
      rwa [hu.1, hv.1, hw.1] at this
    refine ⟨f, fun q ↦ ?_⟩
    obtain ⟨O, hO, h⟩ := hf q
    obtain ⟨hc, hq, -⟩ := exists_sheet cov hU q
    obtain ⟨ε, hε, h'⟩ := eventually_nhds_iff_ball.1 (hc.eventually (by rwa [hq]))
    exact ⟨ε, hε, fun u hu v hv ↦ h _ (h' u hu) _ (h' v hv)⟩

end Cover

/-- **The path system of a region**, with a lift of the action of `1 : ℤ_p` whose orbits on the
group are finite of `p`-power order. -/
private theorem exists_pathSys {p : ℕ} [Fact p.Prime] (R : Region p) :
    ∃ (S : PathSys (R.N \ R.I)) (T : MulAut S.Γ) (Φ : S.P → S.P),
      (∀ q, S.pt (Φ q) = R.act 1 (S.pt q)) ∧ (∀ g q, Φ (S.ρ g q) = S.ρ (T g) (Φ q)) ∧
      (∀ q, ∃ ε > 0, ∀ u ∈ Metric.ball (S.pt q) ε, Φ (S.tr q u) = S.tr (Φ q) (R.act 1 u)) ∧
      ∀ g, ∃ m : ℕ, (T ^ p ^ m) g = g := by
  have hU : IsOpen (R.N \ R.I) := R.N_open.sdiff R.I_compact.isClosed
  have := hU.locallyPathConnectedSpace
  have : PathConnectedSpace ↥(R.N \ R.I) :=
    isPathConnected_iff_pathConnectedSpace.1 (hU.isConnected_iff_isPathConnected.1 R.U_connected)
  have : SemilocallySimplyConnectedSpace ↥(R.N \ R.I) :=
    ChartedSpace.semilocallySimplyConnectedSpace E3 (⟨_, hU⟩ : TopologicalSpace.Opens E3)
  let b : ↥(R.N \ R.I) := ⟨R.u₀, R.base_sub (mem_ball_self R.r_pos)⟩
  let P : UniversalCover b → ↥(R.N \ R.I) := UniversalCover.proj
  have cov : IsCoveringMap P := UniversalCover.isCoveringMap_proj
  let S := covSys cov hU UniversalCover.proj_surjective
  let q₀ := UniversalCover.basepoint b
  -- the action on the region
  have hact : ∀ α, ∀ u ∈ R.N \ R.I, R.act α u ∈ R.N \ R.I := fun α u hu ↦
    ⟨R.maps α hu.1, fun h ↦ hu.2 (by
      simpa [← R.act_add _ _ _ hu.1, R.act_zero _ hu.1] using R.maps_I (-α) h)⟩
  have hc : ∀ α, ∀ u ∈ R.N \ R.I, ContinuousAt (fun q : ℤ_[p] × E3 ↦ R.act q.1 q.2) (α, u) :=
    fun α u hu ↦ R.cont.continuousAt ((isOpen_univ.prod R.N_open).mem_nhds ⟨trivial, hu.1⟩)
  have hc' : ∀ α, ContinuousOn (R.act α) (R.N \ R.I) := fun α u hu ↦
    ((hc α u hu).comp (f := fun u ↦ (α, u)) (by fun_prop)).continuousWithinAt
  let B : ℤ_[p] → ↥(R.N \ R.I) ≃ₜ ↥(R.N \ R.I) := fun α ↦
    { toFun := fun u ↦ ⟨R.act α u, hact α u u.2⟩
      invFun := fun u ↦ ⟨R.act (-α) u, hact (-α) u u.2⟩
      left_inv := fun u ↦ by simp [← R.act_add _ _ _ u.2.1, R.act_zero _ u.2.1]
      right_inv := fun u ↦ by simp [← R.act_add _ _ _ u.2.1, R.act_zero _ u.2.1]
      continuous_toFun := (hc' α).domRestrict.subtype_mk _
      continuous_invFun := (hc' (-α)).domRestrict.subtype_mk _ }
  have hr : ball R.u₀ (R.r / 2) ⊆ ball R.u₀ R.r := ball_subset_ball (half_le_self R.r_pos.le)
  obtain ⟨hs, hs'⟩ := isSec_trp cov q₀ isOpen_ball (convex_ball R.u₀ R.r) R.base_sub
    (mem_ball_self R.r_pos)
  choose Φ hΦ₀ hΦ using fun α ↦ exists_lift_homeo cov (B α) (q := q₀)
    (q' := trp P q₀ (R.act α R.u₀)) (Subtype.ext (hs.2.2.2 _ (hr (R.base_pt α))))
  have hΦ' : ∀ α q, (P (Φ α q) : E3) = R.act α (P q) := fun α q ↦ congrArg _ (hΦ α q)
  have hadd : ∀ α β, Φ (α + β) = Φ α * Φ β := fun α β ↦ Homeomorph.ext (congrFun
    (cov.eq_of_comp_eq (Φ _).continuous (Φ α * Φ β).continuous (funext fun q ↦ Subtype.ext (by
      change (P (Φ _ q) : E3) = P (Φ α (Φ β q))
      rw [hΦ', hΦ', hΦ', R.act_add _ _ _ (P q).2.1])) q₀ (by
        change _ = Φ α (Φ β q₀)
        rw [hΦ₀, hΦ₀, R.act_add _ _ _ b.2.1]
        exact (lift_move cov (Φ α).continuous (hΦ' α) hs hs isPreconnected_ball hr
          ((hc' α).mono (hr.trans R.base_sub)) (R.base_act α)
          (mem_ball_self (half_pos R.r_pos)) (R.base_pt β) ((congrArg _ hs').trans (hΦ₀ α))).symm)))
  have h0 : Φ 0 = 1 := by simpa using hadd 0 0
  have hinv : ∀ α, Φ (-α) = (Φ α)⁻¹ := fun α ↦ eq_inv_of_mul_eq_one_left (by
    rw [← hadd, neg_add_cancel, h0])
  have self : ∀ q, trp P q (P q) = q := S.tr_self
  -- both sides of `Φ α ∘ tr q = tr (Φ α₀ q) ∘ act α` are defined on a ball, for `α` near `α₀`
  have key : ∀ α₀ q, ∃ ε > 0, IsSec P (ball (P q : E3) ε) (trp P q) ∧
      ∃ W, IsSec P W (trp P (Φ α₀ q)) ∧ ∀ᶠ α in 𝓝 α₀, MapsTo (R.act α) (ball (P q : E3) ε) W := by
    intro α₀ q
    obtain ⟨W, hW, hqW, -⟩ := exists_sec cov hU (Φ α₀ q) (finite_singleton _) rfl (by simp)
    obtain ⟨N, hN, V, hV, h⟩ := mem_nhds_prod_iff.1 ((hc α₀ _ (P q).2).preimage_mem_nhds
      (hW.1.mem_nhds (hΦ' α₀ q ▸ hqW rfl)))
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (hU.mem_nhds (P q).2))
    exact ⟨ε, hε, (isSec_trp cov q isOpen_ball (convex_ball _ _) (hb.trans inter_subset_right)
      (mem_ball_self hε)).1, W, hW, mem_of_superset hN fun α hα u hu ↦
        show (α, u) ∈ _ from h ⟨hα, (hb hu).1⟩⟩
  have move : ∀ {α q ε W} {τ : E3 → UniversalCover b}, IsSec P (ball (P q : E3) ε) (trp P q) →
      IsSec P W τ → MapsTo (R.act α) (ball (P q : E3) ε) W → ∀ {x u}, x ∈ ball (P q : E3) ε →
      u ∈ ball (P q : E3) ε → Φ α (trp P q x) = τ (R.act α x) → Φ α (trp P q u) = τ (R.act α u) :=
    fun h1 h2 h3 _ _ hx hu ↦ lift_move cov (Φ _).continuous (hΦ' _) h1 h2 isPreconnected_ball
      subset_rfl ((hc' _).mono fun u hu ↦ h1.2.2.2 u hu ▸ (P _).2) h3 hx hu
  have near : ∀ q, ∀ᶠ α in 𝓝 (0 : ℤ_[p]), Φ α q = trp P q (R.act α (P q)) := fun q ↦ by
    refine (S.conn Prop (fun q ↦ ∀ᶠ α in 𝓝 (0 : ℤ_[p]), Φ α q = trp P q (R.act α (P q)))
      (fun (q : UniversalCover b) ↦ ?_) q₀ q).mp (.of_forall hΦ₀)
    obtain ⟨ε, hε, h1, W, h2, h3⟩ := key 0 q
    replace h2 : IsSec P W (trp P q) := by rwa [h0] at h2
    refine ⟨ε, hε, fun u hu ↦ propext (eventually_congr (h3.mono fun α hα ↦ ?_))⟩
    have hu' : (P (trp P q u) : E3) = u := h1.2.2.2 u hu
    have huW : u ∈ W := by
      simpa [R.act_zero u (hu' ▸ (P _).2.1)] using h3.self_of_nhds hu
    change Φ α (trp P q u) = trp P (trp P q u) (R.act α (P (trp P q u))) ↔ _
    rw [hu', trp_eq cov (q := trp P q u) h2 (hu'.symm ▸ huW) (hα hu) (congrArg _ hu')]
    have hq := mem_ball_self (x := (P q : E3)) hε
    exact ⟨fun h ↦ by simpa [self] using move h1 h2 hα hu hq h,
      fun h ↦ move h1 h2 hα hq hu (by rwa [self])⟩
  have hg : ∀ (g : deck P) q, P (g • q) = P q := deck.proj_smul
  have hd : ∀ α (g : deck P), Φ α * g * (Φ α)⁻¹ ∈ deck P := fun α g ↦ funext fun q ↦ by
    refine Subtype.ext ((hΦ' α _).trans ?_)
    change R.act α (P (g • (Φ α)⁻¹ q)) = P q
    rw [hg, ← hΦ']
    exact congrArg (fun q ↦ (P q : E3)) ((Φ α).apply_symm_apply q)
  let T : MulAut (deck P) :=
    { toFun := fun g ↦ ⟨Φ 1 * g * (Φ 1)⁻¹, hd 1 g⟩
      invFun := fun g ↦ ⟨(Φ 1)⁻¹ * g * Φ 1, by simpa [hinv] using hd (-1) g⟩
      left_inv := fun g ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun g ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun g h ↦ Subtype.ext (by simp [mul_assoc]) }
  have hT : ∀ (n : ℕ) g, ((T ^ n) g).1 = Φ n * g * (Φ n)⁻¹ := fun n g ↦ by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, Nat.cast_succ, add_comm, hadd, mul_inv_rev]
      change Φ 1 * ((T ^ n) g).1 * (Φ 1)⁻¹ = _
      rw [ih]; simp only [mul_assoc]
  refine ⟨S, T, Φ 1, hΦ' 1, fun g q ↦ ?_, fun (q : UniversalCover b) ↦ ?_,
    fun (g : deck P) ↦ ?_⟩
  · exact congrArg (fun q ↦ Φ 1 (g.1 q)) ((Φ 1).symm_apply_apply q).symm
  · obtain ⟨ε, hε, h1, W, h2, h3⟩ := key 1 q
    exact ⟨ε, hε, fun u hu ↦ move h1 h2 h3.self_of_nhds (mem_ball_self hε) hu (by
      rw [self, ← hΦ', self])⟩
  · have h : Tendsto (fun m : ℕ ↦ (p : ℤ_[p]) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicInt.norm_natCast_lt_one_iff.2 dvd_rfl)
    obtain ⟨m, hm⟩ := (h.eventually (near (g • q₀))).exists
    refine ⟨m, Subtype.ext ((hT _ g).trans ?_)⟩
    rw [Nat.cast_pow, mul_inv_eq_iff_eq_mul]
    refine Homeomorph.ext (congrFun (cov.eq_of_comp_eq (Φ _ * g.1).continuous
      (g.1 * Φ _).continuous (funext fun q ↦ Subtype.ext ?_) q₀ ?_))
    · change (P (Φ _ (g • q)) : E3) = P (g • Φ _ q)
      rw [hΦ', hg, hg, hΦ']
    · refine hm.trans ?_
      rw [hg]
      refine (S.tr_ρ g q₀ _ (((convex_ball _ _).segment_subset (mem_ball_self R.r_pos)
        (hr (R.base_pt _))).trans R.base_sub)).trans ?_
      exact congrArg g.1 (hΦ₀ _).symm

end

section

open LCov (Corner Bdry BdryEdge)

/-- The indicator of the inner boundary points, as an element of `k`. -/
private noncomputable def indI (k : Type) [CommRing k] (S : Set Pt) (inn : Pt → Prop) (w : Pt)
    : k := by
  classical exact if Bdry S w ∧ inn w then 1 else 0

/-- `⟨β ∪ α, z₀⟩`, where `z₀` is the closed surface round the inner component: the sum over all
squares (orthogonal to `eₖ`, least vertex `v`) of the jump of the indicator along the dual primal
edge times the cup product on the square. -/
private noncomputable def omega (k : Type) [CommRing k] (S : Set Pt) (inn : Pt → Prop)
    (β α : Fin 3 → Pt → k) : k :=
  ∑ᶠ q : Fin 3 × Pt,
    (indI k S inn (q.2 + ev (q.1 + 1) + ev (q.1 + 2) + ev q.1) -
      indI k S inn (q.2 + ev (q.1 + 1) + ev (q.1 + 2))) *
      (β (q.1 + 1) q.2 * α (q.1 + 2) (q.2 + ev (q.1 + 1)) -
        β (q.1 + 2) q.2 * α (q.1 + 1) (q.2 + ev (q.1 + 2)))

/-- The edge cochain `α` on `S` represents the homomorphism `χ` of the group of the cover. -/
private def IsBase {S : Set Pt} {Γ : Type} [Group Γ] (C : LCov S Γ) {k : Type} [CommRing k]
    (χ : Γ → k)
    (α : Fin 3 → Pt → k) : Prop :=
  ∃ h : C.X → k, (∀ g x, h (C.ρ g x) = χ g + h x) ∧ ∀ i x y, C.N i x y → α i (C.pr x) = h y - h x

/-- A closed edge cochain on the region `S`. -/
private def ClosedB (S : Set Pt) {k : Type} [CommRing k] (η : Fin 3 → Pt → k) : Prop :=
  ∀ i j v, i ≠ j → v ∈ S → v + ev i ∈ S → v + ev j ∈ S → v + ev i + ev j ∈ S →
    η i v + η j (v + ev i) = η j v + η i (v + ev j)

attribute [instance] PathSys.grp

/-- The lattice point `v` at scale `2⁻ⁿ`. -/
private noncomputable def pos (n : ℕ) (v : Pt) : E3 := WithLp.toLp 2 fun i => (v i : ℝ) / 2 ^ n

/-- The lattice points at scale `2⁻ⁿ` well inside `U`. -/
private def Sn (U : Set E3) (n : ℕ) : Set Pt := {v | Metric.ball (pos n v) (3 / 2 ^ n) ⊆ U}

/-- `Sn` with radius `r` in place of `3`. -/
private def Sk (U : Set E3) (r : ℝ) (n : ℕ) : Set Pt := {v | Metric.ball (pos n v) (r / 2 ^ n) ⊆ U}

/-! ### Elementary geometry of the scaled lattice -/

/-- The closed cube of radius `r` round `u`. -/
private def Cb (u : E3) (r : ℝ) : Set E3 := {w | ∀ i, |w i - u i| ≤ r}

variable {U : Set E3} {n : ℕ} {u : E3} {r : ℝ} {v w : Pt}

private lemma pos_apply (n : ℕ) (v : Pt) (i : Fin 3) : pos n v i = (v i : ℝ) / 2 ^ n := rfl

private lemma pos_inj (h : pos n v = pos n w) : v = w := by
  funext i
  simpa [pos_apply, div_left_inj₀] using congrArg (fun x : E3 => x i) h

private lemma pos_two (n : ℕ) (v : Pt) : pos (n + 1) (fun i => 2 * v i) = pos n v := by
  ext i; simp only [pos_apply, pow_succ]; push_cast; field_simp

private lemma cb_dist {w : E3} (h : w ∈ Cb u r) : dist w u ≤ 7 / 4 * r := by
  have hr := (abs_nonneg _).trans (h 0)
  have h1 := fun i => pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff, Fin.sum_univ_three]
  simp only [Real.dist_eq]
  exact ⟨by positivity, by nlinarith [h1 0, h1 1, h1 2]⟩

private lemma cb_of_dist {w : E3} (h : dist w u ≤ r) : w ∈ Cb u r := fun i => by
  simpa [dist_eq_norm] using (PiLp.norm_apply_le (w - u) i).trans (dist_eq_norm w u ▸ h)

private lemma cb_convex (u : E3) (r : ℝ) : Convex ℝ (Cb u r) := by
  intro x hx y hy a b ha hb hab i
  obtain rfl : b = 1 - a := by linarith
  have h1 := abs_le.1 (hx i)
  have h2 := abs_le.1 (hy i)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [abs_le]; constructor <;> nlinarith

private lemma cb_div {w : E3} : w ∈ Cb u (r / 2 ^ n) ↔ ∀ i, |w i * 2 ^ n - u i * 2 ^ n| ≤ r := by
  have h : (0 : ℝ) < 2 ^ n := by positivity
  simp only [← sub_mul, abs_mul, abs_of_pos h, ← le_div_iff₀ h]; rfl

private lemma pos_mul (v : Pt) (i : Fin 3) : pos n v i * 2 ^ n = v i := div_mul_cancel₀ _
    (by positivity)

private lemma pos_cb {k : ℤ} (h : ∀ i, |w i - v i| ≤ k) : pos n w ∈ Cb (pos n v) (k / 2 ^ n) :=
  cb_div.2 fun i => by simp only [pos_mul]; exact_mod_cast h i

private lemma pos_near₂ (h : ∀ i, |w i - 2 * v i| ≤ 2) :
    pos (n + 1) w ∈ Metric.ball (pos n v) (3 / 2 ^ n) := by
  have := cb_dist (pos_cb (n := n + 1) (v := fun i => 2 * v i) h)
  have h0 : (0 : ℝ) < 1 / 2 ^ n := by positivity
  rw [pos_two] at this
  refine this.trans_lt ?_
  rw [show (3 : ℝ) / 2 ^ n = 3 * (1 / 2 ^ n) by ring,
    show ((2 : ℤ) : ℝ) / 2 ^ (n + 1) = 1 / 2 ^ n by push_cast; ring]
  linarith

private lemma pos_near (h : ∀ i, |w i - v i| ≤ 1) : pos n w ∈ Metric.ball (pos n v) (3 / 2 ^ n) :=
  pos_two n w ▸ pos_near₂ fun i => by have := h i; rw [abs_le] at *; omega

private lemma ev_near (v : Pt) (i j : Fin 3) : |(v + ev i) j - v j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp [ev]

private lemma ev_near' (v : Pt) (i j : Fin 3) : |(v - ev i) j - v j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp [ev]

private lemma ev_near₂ (v : Pt) {i k : Fin 3} (hik : i ≠ k) (j : Fin 3) :
    |(v + ev i + ev k) j - v j| ≤ 1 := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [ev] at hik ⊢

private lemma sk_near {r' : ℝ} (hv : v ∈ Sk U r n) (h : ∀ i, |w i - 2 * v i| ≤ 1)
    (hr : r' ≤ 2 * r - 2) :
    w ∈ Sk U r' (n + 1) := by
  refine (Metric.ball_subset_ball' ?_).trans hv
  have := cb_dist (pos_cb (n := n + 1) (v := fun i => 2 * v i) h)
  have h0 : (0 : ℝ) < 1 / 2 ^ (n + 1) := by positivity
  rw [pos_two, Int.cast_one] at this
  rw [show r / 2 ^ n = 2 * r * (1 / 2 ^ (n + 1)) by ring, ← mul_one_div]
  nlinarith

private lemma sn_near (hv : v ∈ Sn U n) (h : ∀ i, |w i - 2 * v i| ≤ 1) : w ∈ Sn U (n + 1) :=
  sk_near (r := 3) hv h (by norm_num)

private theorem PathSys.sn_finite (hU : U ⊆ Metric.ball 0 2) (n : ℕ) : (Sn U n).Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin 3 => Set.Icc (-(2 * 2 ^ n) : ℤ) (2 * 2 ^ n))
    fun _ => Set.finite_Icc _ _).subset ?_
  intro v hv i _
  have h2 := cb_of_dist (hU (hv (Metric.mem_ball_self (by positivity)))).le i
  have h3 : (0 : ℝ) < 2 ^ n := by positivity
  rw [pos_apply, PiLp.zero_apply, sub_zero, abs_div, abs_of_pos h3, div_le_iff₀ h3] at h2
  exact abs_le.1 (by exact_mod_cast h2)

private theorem PathSys.sn_sub (n : ℕ) (a : Pt) (J : Set (Fin 3))
    (hv : ∀ v : Pt, (∀ i, v i = a i ∨ i ∈ J ∧ v i = a i + 1) → v ∈ Sn U n) :
    ∀ w : Pt, (∀ i, w i = 2 * a i ∨ i ∈ J ∧ (w i = 2 * a i + 1 ∨ w i = 2 * a i + 2)) →
      w ∈ Sn U (n + 1) := by
  intro w hw
  refine sn_near (hv (fun i => if w i = 2 * a i + 2 then a i + 1 else a i)
    fun i => ?_) fun i => ?_ <;> have := hw i <;> split_ifs <;> grind

/-! ### Cochains on the lattice points of a box -/

private lemma ev_apply (i j : Fin 3) : ev i j = if j = i then 1 else 0 := by simp
    [ev, Pi.single_apply]

/-- `v` lies in the box spanned by `w` and `w'`. -/
private def Btw (w w' v : Pt) : Prop := ∀ j, min (w j) (w' j) ≤ v j ∧ v j ≤ max (w j) (w' j)

/-- A function constant along the edges in the box spanned by `w` and `w'` is equal at `w`, `w'`. -/
private lemma lat_const {A : Type} (d : Pt → A) {w w' : Pt}
    (h : ∀ i v, Btw w w' v → Btw w w' (v + ev i) → d (v + ev i) = d v) : d w = d w' := by
  induction e : ∑ i, (w i - w' i).natAbs using Nat.strong_induction_on generalizing w with | _ n ih
  by_cases hw : w = w'
  · rw [hw]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  have key : ∀ x, d x = d w → (∀ j, x j = w j ∨ j = i ∧ min (w i) (w' i) ≤ x i ∧
      (x i - w' i).natAbs < (w i - w' i).natAbs ∧ x i ≤ max (w i) (w' i)) → x i ≠ w i →
      d w = d w' := fun x hx h1 _ => by
    have h2 : ∀ v, Btw x w' v → Btw w w' v := fun v hv j => by have := hv j; grind
    rw [← hx]
    refine ih _ (e ▸ Finset.sum_lt_sum (fun j _ => ?_) ⟨i, by simp, ?_⟩)
      (fun k v hv hv' => h k v (h2 _ hv) (h2 _ hv')) rfl <;> grind
  rcases lt_or_gt_of_ne hi with hi | hi
  · refine key _ (h i w (fun j => by grind) fun j => ?_) (fun j => ?_) ?_ <;>
      simp only [Pi.add_apply, ev_apply] <;> grind
  · have := h i (w - ev i) (fun j => by simp only [Pi.sub_apply, ev_apply]; grind)
      (by rw [sub_add_cancel]; exact fun j => by grind)
    rw [sub_add_cancel] at this
    refine key _ this.symm (fun j => ?_) ?_ <;> simp only [Pi.sub_apply, ev_apply] <;> grind

/-- A closed edge cochain on the lattice points of a box is exact. -/
private lemma lat_pot {A : Type} [AddCommGroup A] {lo hi : Pt} (hl : lo ≤ hi) (c : Fin 3 → Pt → A)
    (hc : ∀ i j v, i ≠ j → v ∈ Set.Icc lo hi → v + ev i ∈ Set.Icc lo hi → v + ev j ∈ Set.Icc lo hi →
      v + ev i + ev j ∈ Set.Icc lo hi → c i v + c j (v + ev i) = c j v + c i (v + ev j)) :
    ∃ H : Pt → A, ∀ i v, v ∈ Set.Icc lo hi → v + ev i ∈ Set.Icc lo hi →
      c i v = H (v + ev i) - H v := by
  classical
  let r : Pt → Pt := fun v => lo ⊔ v ⊓ hi
  let P : Fin 3 → Pt → Prop := fun i v => lo i ≤ v i ∧ v i < hi i
  have h1 : ∀ i v, r (v + ev i) = if P i v then r v + ev i else r v := fun i v => by
    split_ifs with h <;> funext k <;> have := hl k <;>
      simp only [r, P, Pi.add_apply, Pi.sup_apply, Pi.inf_apply, ev_apply] at h ⊢ <;> grind
  have h2 : ∀ v, r v ∈ Set.Icc lo hi := fun v => ⟨le_sup_left, sup_le hl inf_le_right⟩
  have h3 : ∀ i j v, i ≠ j → (P i (v + ev j) ↔ P i v) := fun i j v h => by simp [P, ev_apply, h]
  obtain ⟨H, hH⟩ := lat_H1 (fun i v => if P i v then c i (r v) else 0) fun i j v => by
    by_cases hij : i = j
    · rw [hij]
    have a := h2 (v + ev i)
    have b := h2 (v + ev j)
    have d := h2 (v + ev i + ev j)
    simp only [h3 i j v hij, h3 j i v (Ne.symm hij), h1] at a b d ⊢
    split_ifs at a b d ⊢ with hi hj
    · exact hc i j _ hij (h2 v) a b d
    all_goals simp
  refine ⟨H, fun i v h h' => ?_⟩
  have hr : r v = v := by simp only [r, inf_eq_left.2 h.2, sup_eq_right.2 h.1]
  have := h'.2 i
  simp only [Pi.add_apply, ev_apply] at this
  rw [← hH, hr, ite_eq_left ⟨h.1 i, by grind⟩]

private lemma two_ev (v : Pt) (i : Fin 3) :
    (fun j => 2 * (v + ev i) j : Pt) = (fun j => 2 * v j : Pt) + ev i + ev i := by
  funext j; simp only [Pi.add_apply]; ring

private lemma btw_mid (v : Pt) (i : Fin 3) : Btw v (v + ev i + ev i) (v + ev i) := fun j => by
  simp only [Pi.add_apply, ev_apply]; grind

/-- Containing the boxes spanned by its lattice points. -/
private def Box (B : Set E3) : Prop := ∀ {n v w t}, pos n v ∈ B → pos n w ∈ B → Btw v w t →
    pos n t ∈ B

private lemma cb_iff : pos n v ∈ Cb u r ↔
    v ∈ Set.Icc (fun i => ⌈(u i - r) * 2 ^ n⌉) fun i => ⌊(u i + r) * 2 ^ n⌋ := by
  have h : (0 : ℝ) < 2 ^ n := by positivity
  simp only [Cb, Set.mem_ofPred_eq, pos_apply, abs_le, Set.mem_Icc, Pi.le_def, ← forall_and,
    Int.ceil_le, Int.le_floor, ← le_div_iff₀ h, ← div_le_iff₀ h]
  exact forall_congr' fun i => by constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

private lemma cb_box : Box (Cb u r) := fun h h' ht => by
  rw [cb_iff] at *
  exact ⟨fun i => (le_min (h.1 i) (h'.1 i)).trans (ht i).1,
    fun i => (ht i).2.trans (max_le (h.2 i) (h'.2 i))⟩

/-- Constant along edges and compatible with refinement in a box, at all levels above `L`. -/
private lemma box_const {A : Type} {B : Set E3} (hB : Box B) (n₀ L : ℕ) (d : ℕ → Pt → A)
    (h1 : ∀ m ≥ L, ∀ i v, pos (n₀ + m) v ∈ B → pos (n₀ + m) (v + ev i) ∈ B → d m (v + ev i) = d m v)
    (h2 : ∀ m ≥ L, ∀ v, pos (n₀ + m) v ∈ B → d (m + 1) (fun i => 2 * v i) = d m v)
    {m m' : ℕ} {v v' : Pt} (hm : L ≤ m) (hm' : L ≤ m') (hv : pos (n₀ + m) v ∈ B)
    (hv' : pos (n₀ + m') v' ∈ B) : d m v = d m' v' := by
  wlog hl : m ≤ m' generalizing m m' v v'
  · exact (this hm' hm hv' hv (le_of_not_ge hl)).symm
  obtain ⟨w, hw, e⟩ : ∃ w, pos (n₀ + m') w ∈ B ∧ d m' w = d m v := by
    clear hv' hm'
    induction m', hl using Nat.le_induction with
    | base => exact ⟨v, hv, rfl⟩
    | succ k hk ih =>
      obtain ⟨w, hw, e⟩ := ih
      exact ⟨_, by rwa [← add_assoc, pos_two], (h2 k (hm.trans hk) w hw).trans e⟩
  rw [← e]
  exact lat_const _ fun i t h h' => h1 m' hm' i t (hB hw hv' h) (hB hw hv' h')

/-- The ball round a lattice point used in `Sn`. -/
private noncomputable abbrev Bl (n : ℕ) (v : Pt) : Set E3 := Metric.ball (pos n v) (3 / 2 ^ n)

/-- A convex set inside `U`. -/
private def Cx (U C : Set E3) : Prop := Convex ℝ C ∧ C ⊆ U

private lemma bl_cx (hv : v ∈ Sn U n) : Cx U (Bl n v) := ⟨convex_ball _ _, hv⟩

private lemma bl_self (n : ℕ) (v : Pt) : pos n v ∈ Bl n v := Metric.mem_ball_self (by positivity)

/-! ### Sizes of the charts -/

section

variable (U) (n₀ : ℕ)

/-- The first level at which `u` is well inside `U`. -/
private noncomputable def lev (u : E3) : ℕ := sInf {m | Metric.ball u (6 / 2 ^ (n₀ + m)) ⊆ U}

/-- The mesh at this level. -/
private noncomputable def sz (u : E3) : ℝ := 1 / 2 ^ (n₀ + lev U n₀ u)

/-- The part of `U` covered by the chart at `u`. -/
private noncomputable def Ch (u : E3) : Set E3 := Cb u (3 / 2 * sz U n₀ u)

/-- The lattice points of level at least `lev` in this part. -/
private def Nb (u : E3) (m : ℕ) (v : Pt) : Prop := lev U n₀ u ≤ m ∧ pos (n₀ + m) v ∈ Ch U n₀ u

/-- A lattice point close to `u`. -/
private noncomputable def nu (u : E3) : Pt := fun i => ⌊u i * 2 ^ (n₀ + (lev U n₀ u + 3))⌋

variable {U n₀} {p : E3}

private lemma sz_pos : 0 < sz U n₀ u := by unfold sz; positivity

private lemma floor_cb (n : ℕ) (u : E3) : pos n (fun i => ⌊u i * 2 ^ n⌋) ∈ Cb u (1 / 2 ^ n) :=
  cb_div.2 fun i => by
    rw [pos_mul, abs_le]
    constructor <;> linarith [Int.lt_floor_add_one (u i * 2 ^ n), Int.floor_le (u i * 2 ^ n)]

private lemma cb_self (h : 0 ≤ r) : u ∈ Cb u r := fun i => by simpa

private lemma cb_mono {s : ℝ} (h : r ≤ s) : Cb u r ⊆ Cb u s := fun _ hw i => (hw i).trans h

private lemma cb_ch : Cb u (sz U n₀ u) ⊆ Ch U n₀ u :=
  cb_mono (by linarith [sz_pos (U := U) (n₀ := n₀) (u := u)])

private lemma ch_self : u ∈ Ch U n₀ u := cb_ch (cb_self sz_pos.le)

private lemma exists_nb {m : ℕ} (hm : lev U n₀ u ≤ m) : ∃ v, Nb U n₀ u m v :=
  ⟨_, hm, cb_ch (cb_mono (one_div_pow_le_one_div_pow_of_le one_le_two (Nat.add_le_add_left hm _))
    (floor_cb _ u))⟩

private lemma lev_le {m : ℕ} (h : Metric.ball u r ⊆ U)
    (h' : 6 * (1 / 2 ^ (n₀ + m)) + dist p u ≤ r) :
    lev U n₀ p ≤ m := Nat.sInf_le ((Metric.ball_subset_ball' (by rwa [← mul_one_div])).trans h)

variable (n₀) (hU : IsOpen U) (hu : u ∈ U)
include hU hu

private lemma lev_ball : Metric.ball u (6 * sz U n₀ u) ⊆ U := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hU u hu
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (6 / ρ) (one_lt_two (α := ℝ))
  rw [sz, mul_one_div]
  refine Nat.sInf_mem (s := {m | Metric.ball u (6 / 2 ^ (n₀ + m)) ⊆ U})
    ⟨k, (Metric.ball_subset_ball ?_).trans hb⟩
  rw [div_lt_iff₀ hρ, mul_comm] at hk
  rw [div_le_iff₀ (by positivity)]
  exact hk.le.trans (by gcongr <;> [exact one_le_two; omega])

private lemma ch_cx : Cx U (Ch U n₀ u) := ⟨cb_convex _ _, fun w hw => lev_ball n₀ hU hu
  ((cb_dist hw).trans_lt (by linarith [sz_pos (U := U) (n₀ := n₀) (u := u)]))⟩

variable {n₀}

private lemma nb_sn {m : ℕ} (h : Nb U n₀ u m v) : v ∈ Sn U (n₀ + m) := by
  refine (Metric.ball_subset_ball' ?_).trans (lev_ball n₀ hU hu)
  have : 1 / 2 ^ (n₀ + m) ≤ sz U n₀ u :=
    one_div_pow_le_one_div_pow_of_le one_le_two (Nat.add_le_add_left h.1 _)
  linarith [cb_dist h.2, mul_one_div (3 : ℝ) (2 ^ (n₀ + m)), sz_pos (U := U) (n₀ := n₀) (u := u)]

private lemma lev_near (h : p ∈ Cb u (sz U n₀ u)) :
    p ∈ U ∧ sz U n₀ u ≤ 2 * sz U n₀ p ∧ lev U n₀ p ≤ lev U n₀ u + 1 ∧
      lev U n₀ u ≤ lev U n₀ p + 2 := by
  have h0 := sz_pos (U := U) (n₀ := n₀) (u := u)
  have hd := cb_dist h
  have hp := lev_ball n₀ hU hu (hd.trans_lt (by linarith))
  have e : ∀ u k, 1 / 2 ^ (n₀ + (lev U n₀ u + k)) = sz U n₀ u / 2 ^ k := fun u k => by
    unfold sz; ring
  have h1 : lev U n₀ p ≤ lev U n₀ u + 1 := lev_le (lev_ball n₀ hU hu) (by rw [e]; linarith)
  have h2 : sz U n₀ u / 2 ^ 1 ≤ sz U n₀ p :=
    e u 1 ▸ one_div_pow_le_one_div_pow_of_le one_le_two (by omega)
  refine ⟨hp, by linarith, h1, lev_le (lev_ball n₀ hU hp) ?_⟩
  rw [e, dist_comm]; linarith

private lemma nu_nb (h : p ∈ Cb u (sz U n₀ u)) : Nb U n₀ u (lev U n₀ p + 3) (nu U n₀ p) := by
  have hl := (lev_near hU hu h).2.2.2
  refine ⟨by omega, fun i => ?_⟩
  have h1 : |pos _ (nu U n₀ p) i - p i| ≤ _ := floor_cb (n₀ + (lev U n₀ p + 3)) p i
  have h2 : (1 : ℝ) / 2 ^ (n₀ + (lev U n₀ p + 3)) ≤ 1 / 2 ^ (n₀ + lev U n₀ u + 1) :=
    one_div_pow_le_one_div_pow_of_le one_le_two (by omega)
  have h3 : (1 : ℝ) / 2 ^ (n₀ + lev U n₀ u + 1) = sz U n₀ u / 2 := by unfold sz; ring
  exact (abs_sub_le _ (p i) _).trans (by linarith [h i, h1.trans (h2.trans_eq h3)])

end
/-! ### The cover -/

namespace PathSys

section

variable {S : PathSys U} {C : Set E3} {q : S.P} {a b : E3}
  (hC : Cx U C) (h : S.pt q ∈ C) (ha : a ∈ C)
include hC h ha

private lemma pt_t : S.pt (S.tr q a) = a := S.pt_tr _ _ ((hC.1.segment_subset h ha).trans hC.2)

private lemma ρ_t (g : S.Γ) : S.tr (S.ρ g q) a = S.ρ g (S.tr q a) :=
  S.tr_ρ _ _ _ ((hC.1.segment_subset h ha).trans hC.2)

private lemma t_t (hb : b ∈ C) : S.tr (S.tr q a) b = S.tr q b :=
  S.tr_tr _ _ _ ((convexHull_min (by rintro y (rfl | rfl | rfl) <;> assumption) hC.1).trans hC.2)

end

variable (S : PathSys U) (K : Subgroup S.Γ) (n : ℕ)

/-- Points of the cover over lattice points of `Sn U n`. -/
private def Vx : Type := {q : S.P // ∃ v ∈ Sn U n, S.pt q = pos n v}

/-- The lattice point under a point of the cover. -/
private noncomputable def vert (q : S.Vx n) : Pt := q.2.choose

/-- Two points in the same orbit of `K`. -/
private def relK : Setoid (S.Vx n) where
  r q q' := ∃ g ∈ K, S.ρ g q.1 = q'.1
  iseqv := ⟨fun _ => ⟨1, K.one_mem, by simp⟩, fun ⟨g, hg, h⟩ => ⟨g⁻¹, K.inv_mem hg, by simp [← h]⟩,
    fun ⟨g, hg, h⟩ ⟨g', hg', h'⟩ => ⟨g' * g, K.mul_mem hg' hg, by simp [h, h']⟩⟩

variable {n S K}

private lemma vert_mem (q : S.Vx n) : S.vert n q ∈ Sn U n := q.2.choose_spec.1

private lemma pt_vert (q : S.Vx n) : S.pt q.1 = pos n (S.vert n q) := q.2.choose_spec.2

private lemma vert_eq {q : S.Vx n} (h : S.pt q.1 = pos n v) : S.vert n q = v :=
  pos_inj ((pt_vert q).symm.trans h)

private lemma vert_rel {q q' : S.Vx n} (h : (S.relK K n).r q q') : S.vert n q = S.vert n q' := by
  obtain ⟨g, -, h⟩ := h
  exact vert_eq (by rw [← S.pt_ρ g, h, pt_vert])

private lemma pt_bl (q : S.Vx n) : S.pt q.1 ∈ Bl n (S.vert n q) := pt_vert q ▸ bl_self _ _

/-- The action of `Γ` on points over the lattice. -/
private def actV (g : S.Γ) : S.Vx n ≃ S.Vx n := (S.ρ g).subtypeEquiv fun q => by rw [S.pt_ρ]

@[simp] private lemma actV_val (g : S.Γ) (q : S.Vx n) : (actV g q).1 = S.ρ g q.1 := rfl

private lemma vert_actV (g : S.Γ) (q : S.Vx n) : S.vert n (actV g q) = S.vert n q :=
  vert_eq ((S.pt_ρ g _).trans (pt_vert q))

/-- The neighbour of `q` over `w`; its class only depends on the class of `q`. -/
private lemma exists_step (q : S.Vx n) (hw : w ∈ Sn U n) (h : ∀ i, |w i - S.vert n q i| ≤ 1) :
    ∃ q' : S.Vx n, S.vert n q' = w ∧ q'.1 = S.tr q.1 (pos n w) ∧ ∀ q₁ q₁', (S.relK K n).r q₁ q →
      S.vert n q₁' = w → q₁'.1 = S.tr q₁.1 (S.pt q₁'.1) → Quotient.mk (S.relK K n) q₁' = ⟦q'⟧ := by
  have e := pt_t (bl_cx (vert_mem q)) (pt_bl q) (pos_near h)
  refine ⟨⟨S.tr q.1 (pos n w), w, hw, e⟩, vert_eq e, rfl, fun q₁ q₁' ⟨g, hg, h1⟩ h2 h3 =>
    Quotient.sound ⟨g, hg, ?_⟩⟩
  rw [← vert_rel ⟨g, hg, h1⟩] at h
  rw [h3, ← ρ_t (bl_cx (vert_mem q₁)) (pt_bl q₁) (by rw [pt_vert, h2]; exact pos_near h), h1,
    pt_vert, h2]

private lemma step_symm {q q' : S.Vx n} (hj : ∀ i, |S.vert n q' i - S.vert n q i| ≤ 1)
    (ht : q'.1 = S.tr q.1 (S.pt q'.1)) : q.1 = S.tr q'.1 (S.pt q.1) := by
  rw [ht, pt_vert q', t_t (bl_cx (vert_mem q)) (pt_bl q) (pos_near hj) (pt_bl q), S.tr_self]

variable (S K n) [K.Normal]

/-- **The lattice cover of a path system**: the part over `Sn U n`, with group `Γ / K`. -/
private noncomputable def covOf : LCov (Sn U n) (S.Γ ⧸ K) where
  X := Quotient (S.relK K n)
  pr := Quotient.lift (S.vert n) fun _ _ => vert_rel
  pr_mem := by rintro ⟨q⟩; exact vert_mem q
  pr_surj v hv := by
    obtain ⟨q, hq⟩ := S.pt_surj _ (hv (bl_self n v))
    exact ⟨Quotient.mk _ ⟨q, v, hv, hq⟩, vert_eq hq⟩
  ρ := QuotientGroup.lift K
    { toFun g := Quotient.congr (actV g) fun q q' =>
        ⟨fun ⟨k, hk, h⟩ => ⟨g * k * g⁻¹, ‹K.Normal›.conj_mem k hk g, by simp [← h]⟩,
          fun ⟨k, hk, h⟩ => ⟨g⁻¹ * k * g, by simpa using ‹K.Normal›.conj_mem k hk g⁻¹, by simp_all⟩⟩
      map_one' := by ext ⟨q⟩; exact congrArg (Quotient.mk _) (Subtype.ext (by simp))
      map_mul' g g' := by ext ⟨q⟩; exact congrArg (Quotient.mk _) (Subtype.ext (by simp)) }
    fun g hg => by ext ⟨q⟩; exact Quotient.sound ⟨g⁻¹, K.inv_mem hg, by simp⟩
  pr_ρ := by rintro ⟨g⟩ ⟨q⟩; exact vert_actV g q
  free := by
    rintro ⟨g⟩ ⟨q⟩ h
    obtain ⟨k, hk, h⟩ := Quotient.exact h
    have h1 : k * g = 1 := S.free _ q.1 (by rw [map_mul]; exact h)
    exact (QuotientGroup.eq_one_iff g).2 (inv_eq_of_mul_eq_one_right h1 ▸ K.inv_mem hk)
  trans := by
    rintro ⟨q⟩ ⟨q'⟩ h
    obtain ⟨g, hg⟩ := S.trans q.1 q'.1 (by rw [pt_vert, pt_vert]; exact congrArg (pos n) h)
    exact ⟨g, congrArg (Quotient.mk _) (Subtype.ext hg)⟩
  N i x y := ∃ q q' : S.Vx n, x = Quotient.mk _ q ∧ y = Quotient.mk _ q' ∧
    S.vert n q' = S.vert n q + ev i ∧ q'.1 = S.tr q.1 (S.pt q'.1)
  N_pr := by rintro i _ _ ⟨q, q', rfl, rfl, h, -⟩; exact h
  N_ex := by
    rintro i ⟨q⟩ h
    obtain ⟨q', h1, h2, h3⟩ := exists_step q h (ev_near _ i)
    refine ⟨⟦q'⟧, ⟨q, q', rfl, rfl, h1, by rw [pt_vert, h1, h2]⟩, ?_⟩
    rintro _ ⟨q₁, q₁', e, rfl, e1, e2⟩
    have e := Quotient.exact e.symm
    exact h3 q₁ q₁' e (by rw [e1, vert_rel e]) e2
  N_ex' := by
    rintro i ⟨q⟩ h
    obtain ⟨q', h1, h2, h3⟩ := exists_step q h (ev_near' _ i)
    refine ⟨⟦q'⟧, ⟨q', q, rfl, rfl, by rw [h1]; exact (sub_add_cancel _ _).symm,
      step_symm (h1 ▸ ev_near' _ i) (by rw [pt_vert, h1, h2])⟩, ?_⟩
    rintro _ ⟨q₁', q₁, rfl, e, e1, e2⟩
    have e := Quotient.exact e.symm
    exact h3 q₁ q₁' e (by rw [eq_sub_of_add_eq e1.symm, vert_rel e])
      (step_symm (e1 ▸ ev_near _ i) e2)
  N_ρ := by
    rintro i ⟨g⟩ _ _ ⟨q, q', rfl, rfl, h, h'⟩
    refine ⟨actV g q, actV g q', rfl, rfl, by rw [vert_actV, vert_actV, h], ?_⟩
    rw [actV_val, actV_val, S.pt_ρ, pt_vert q', ρ_t (bl_cx (vert_mem q)) (pt_bl q)
      (pos_near (h ▸ ev_near _ i)), ← pt_vert q', ← h']
  sq := by
    rintro i j ⟨q⟩ _ _ _ hij ⟨a, y, a1, rfl, a2, a3⟩ ⟨b, z, b1, rfl, b2, b3⟩
      ⟨c, w, c1, rfl, c2, c3⟩ -
    have ha := Quotient.exact a1.symm
    have hb := Quotient.exact b1.symm
    rw [vert_rel ha] at a2
    rw [vert_rel hb] at b2
    obtain ⟨y', y1, y2, y3⟩ := exists_step q (a2 ▸ vert_mem y) (ev_near _ i)
    obtain ⟨z', z1, z2, z3⟩ := exists_step q (b2 ▸ vert_mem z) (ev_near _ j)
    have hc := Quotient.exact (c1.symm.trans (y3 a y ha a2 a3))
    rw [vert_rel hc] at c2
    obtain ⟨w', w1, w2, w3⟩ := exists_step y' (c2 ▸ vert_mem w) (ev_near _ j)
    refine ⟨z', w', z3 b z hb b2 b3, w3 c w hc c2 c3, by rw [w1, z1, y1, add_right_comm], ?_⟩
    have hq := bl_cx (vert_mem q)
    have hw := pos_near (n := n) (ev_near₂ (S.vert n q) hij)
    rw [pt_vert w', w1, w2, y1, y2, z2, t_t hq (pt_bl q) (pos_near (ev_near _ i)) hw,
      t_t hq (pt_bl q) (pos_near (ev_near _ j)) hw]
/-! ### Refinement -/

local notation "Cv" => S.covOf K

/-- A lattice point seen at the next level. -/
private def dbl {n : ℕ} (q : S.Vx n) : S.Vx (n + 1) :=
  ⟨q.1, fun i => 2 * S.vert n q i, sn_near (vert_mem q) (by simp), by rw [pos_two, pt_vert]⟩

variable {S} in
private lemma vert_dbl {n : ℕ} (q : S.Vx n) : S.vert (n + 1)
    (S.dbl q) = fun i => 2 * S.vert n q i :=
  vert_eq ((pt_vert q).trans (pos_two _ _).symm)

/-- The refinement map from level `n` to level `n + 1`, induced by the identity of the cover. -/
private def covD (n : ℕ) : (Cv n).X → (Cv (n + 1)).X :=
  Quotient.map (sa := S.relK K n) (sb := S.relK K (n + 1)) S.dbl fun _ _ h => h

private theorem covD_pr (n : ℕ) (x : (Cv n).X) :
    (Cv (n + 1)).pr (S.covD K n x) = fun i => 2 * (Cv n).pr x i := by
  obtain ⟨q⟩ := x; exact vert_dbl q

private theorem covD_ρ (n : ℕ) (g : S.Γ ⧸ K) (x : (Cv n).X) :
    S.covD K n ((Cv n).ρ g x) = (Cv (n + 1)).ρ g (S.covD K n x) := by
  obtain ⟨g⟩ := g; obtain ⟨q⟩ := x; rfl

/-- An edge is subdivided into two edges at the next level. -/
private theorem covD_N (n : ℕ) (i : Fin 3) (x y : (Cv n).X) (h : (Cv n).N i x y) :
    ∃ m, (Cv (n + 1)).N i (S.covD K n x) m ∧ (Cv (n + 1)).N i m (S.covD K n y) := by
  obtain ⟨q, q', rfl, rfl, hv, ht⟩ := h
  have hn := ev_near (fun j => 2 * S.vert n q j) i
  obtain ⟨m, h1, h2, -⟩ := exists_step (K := K) (S.dbl q) (sn_near (vert_mem q) hn)
    (by rw [vert_dbl]; exact hn)
  refine ⟨⟦m⟧, ⟨S.dbl q, m, rfl, rfl, by rw [h1, vert_dbl], by rw [pt_vert, h1, h2]⟩, m, S.dbl q',
    rfl, rfl, by rw [h1, vert_dbl, hv, two_ev], ?_⟩
  rw [h2]
  change q'.1 = S.tr (S.tr q.1 _) (S.pt q'.1)
  rw [t_t (bl_cx (vert_mem q)) (pt_bl q) (pos_near₂ fun j => (hn j).trans one_le_two) (by
    rw [pt_vert, hv]; exact pos_near (ev_near _ i)), ← ht]

/-! ### Charts of the cover -/

variable {S n}

/-- `x` is the vertex over `v` in the chart at `q`. -/
private def At (q : S.P) (v : Pt) (x : (Cv n).X) : Prop :=
  ∃ q' : S.Vx n, x = Quotient.mk _ q' ∧ S.vert n q' = v ∧ q'.1 = S.tr q (pos n v)

/-- A point of the path system representing `x`. -/
private noncomputable def rp (x : (Cv n).X) : S.P := (Quotient.out (s := S.relK K n) x).1

variable {K} {q : S.P} {x y : (S.covOf K n).X} {C : Set E3} {t : E3}

private lemma at_pr (h : S.At K q v x) : (Cv n).pr x = v := by
  obtain ⟨q', rfl, h, -⟩ := h; exact h

private lemma at_inj (h : S.At K q v x) (h' : S.At K q v y) : x = y := by
  obtain ⟨q', rfl, -, h⟩ := h
  obtain ⟨q'', rfl, -, h'⟩ := h'
  rw [Subtype.ext (h.trans h'.symm)]

private lemma at_dbl (h : S.At K q v x) : S.At K q (fun i => 2 * v i) (S.covD K n x) := by
  obtain ⟨q', rfl, h, h'⟩ := h
  exact ⟨S.dbl q', rfl, by rw [vert_dbl, h], by rw [pos_two]; exact h'⟩

section

variable (hC : Cx U C) (h : S.pt q ∈ C) (hv : pos n v ∈ C)
include hC h hv

variable (K) in
private lemma at_ex (hs : v ∈ Sn U n) : ∃ x : (Cv n).X, S.At K q v x :=
  have e := pt_t hC h hv
  ⟨_, ⟨_, v, hs, e⟩, rfl, vert_eq e, rfl⟩

private lemma at_move (ht : t ∈ C) {g : S.Γ} (hg : g ∈ K) (hx : S.At K q v x) :
    S.At K (S.ρ g (S.tr q t)) v x := by
  obtain ⟨q', rfl, h1, h2⟩ := hx
  exact ⟨actV g q', Quotient.sound ⟨g, hg, rfl⟩, by rw [vert_actV, h1], by
    rw [actV_val, h2, ρ_t hC (by rwa [pt_t hC h ht]) hv, t_t hC h ht hv]⟩

private lemma at_N {i : Fin 3} (hv' : pos n (v + ev i) ∈ C) (hx : S.At K q v x)
    (hy : S.At K q (v + ev i) y) : (Cv n).N i x y := by
  obtain ⟨q₁, rfl, h1, h2⟩ := hx
  obtain ⟨q₂, rfl, h3, h4⟩ := hy
  exact ⟨q₁, q₂, rfl, rfl, by rw [h1, h3], by rw [pt_vert, h3, h4, h2, t_t hC h hv hv']⟩

end

private lemma pr_rp (x : (Cv n).X) : S.vert n (Quotient.out (s := S.relK K n) x) = (Cv n).pr x :=
  congrArg (Cv n).pr (Quotient.out_eq (s := S.relK K n) x)

private lemma pt_rp (x : (Cv n).X) : S.pt (S.rp K x) = pos n ((Cv n).pr x) := by
  rw [← pr_rp]; exact pt_vert _

private lemma at_rp (x : (Cv n).X) : S.At K (S.rp K x) ((Cv n).pr x) x :=
  ⟨_, (Quotient.out_eq (s := S.relK K n) x).symm, pr_rp x, by rw [← pt_rp, S.tr_self]; rfl⟩

private lemma rp_eq (h : S.At K q v x) : ∃ g ∈ K, S.rp K x = S.ρ g (S.tr q (pos n v)) := by
  obtain ⟨q', rfl, -, h⟩ := h
  obtain ⟨g, hg, e⟩ := Quotient.exact (Quotient.out_eq (s := S.relK K n) ⟦q'⟧).symm
  exact ⟨g, hg, by rw [← h, e]; rfl⟩

private lemma at_rp_N {i : Fin 3} (h : (Cv n).N i x y) : S.At K (S.rp K x) ((Cv n).pr y) y := by
  have e := (Cv n).N_pr _ _ _ h
  have hx := bl_cx ((Cv n).pr_mem x)
  have h0 : S.pt (S.rp K x) ∈ Bl n ((Cv n).pr x) := pt_rp x ▸ bl_self _ _
  have h1 := pos_near (n := n) (ev_near ((Cv n).pr x) i)
  have hs := e ▸ (Cv n).pr_mem y
  obtain ⟨z, hz⟩ := at_ex K hx h0 h1 hs
  rw [((Cv n).N_ex i x hs).unique h (at_N hx h0 (bl_self _ _) h1 (at_rp x) hz)] at e ⊢
  exact e ▸ hz

/-! ### The tower is connected -/

variable {n₀ m : ℕ}

private lemma rp_nb {x : (Cv (n₀ + m)).X} (hx : (Cv (n₀ + m)).pr x ∈ Sk U 6 (n₀ + m)) :
    Nb U n₀ (S.pt (S.rp K x)) m ((Cv (n₀ + m)).pr x) := by
  rw [pt_rp]; exact ⟨Nat.sInf_le hx, ch_self⟩

variable (K) in
private lemma nb_ex (hU : IsOpen U) (h : Nb U n₀ (S.pt q) m v) : ∃ x
    : (Cv (n₀ + m)).X, S.At K q v x :=
  at_ex K (ch_cx n₀ hU (S.pt_mem q)) ch_self h.2 (nb_sn hU (S.pt_mem q) h)

private lemma sk_covD {n : ℕ} {r' : ℝ} {x : (Cv n).X} (h : (Cv n).pr x ∈ Sk U r n)
    (hr : r' ≤ 2 * r - 2) : (Cv (n + 1)).pr (S.covD K n x) ∈ Sk U r' (n + 1) :=
  sk_near h (by simp [covD_pr]) hr

variable (S K)

/-- A function on all levels, constant along edges and compatible with refinement, is constant. -/
private theorem cov_conn (hU : IsOpen U) (A : Type) (n₀ : ℕ) (f : ∀ n, (Cv (n₀ + n)).X → A)
    (h1 : ∀ n i x y, (Cv (n₀ + n)).N i x y → f n x = f n y)
    (h2 : ∀ n x, f (n + 1) (S.covD K (n₀ + n) x) = f n x) : ∀ n m x y, f n x = f m y := by
  -- the value at a vertex of the chart at `q`
  let d : S.P → ℕ → Pt → Set A := fun q m v => {a | ∃ x, S.At K q v x ∧ f m x = a}
  have hd : ∀ {q m v x}, S.At K q v x → d q m v = {f m x} := fun {q m v x} h => by
    ext a; exact ⟨fun ⟨y, hy, e⟩ => by rw [← e, at_inj hy h]; rfl, fun e => ⟨x, h, e.symm⟩⟩
  have hl : ∀ q {m m' v v'}, Nb U n₀ (S.pt q) m v → Nb U n₀ (S.pt q) m' v' →
      d q m v = d q m' v' := by
    intro q m m' v v' h h'
    refine box_const cb_box n₀ _ (d q) (fun m hm i v a b => ?_) (fun m hm v a => ?_) h.1 h'.1 h.2
      h'.2 <;> obtain ⟨x, hx⟩ := nb_ex K hU ⟨hm, a⟩
    · obtain ⟨y, hy⟩ := nb_ex K hU ⟨hm, b⟩
      rw [hd hx, hd hy, h1 m i x y (at_N (ch_cx n₀ hU (S.pt_mem q)) ch_self a b hx hy)]
    · rw [hd hx, ← h2 m x]; exact hd (m := m + 1) (at_dbl hx)
  have hc := S.conn (Set A) (fun q => d q (lev U n₀ (S.pt q) + 3) (nu U n₀ (S.pt q))) fun q => by
    refine ⟨sz U n₀ (S.pt q), sz_pos, fun u hu => ?_⟩
    have hC := ch_cx n₀ hU (S.pt_mem q)
    replace hu := cb_of_dist (Metric.mem_ball.1 hu).le
    have ha := nu_nb hU (S.pt_mem q) hu
    obtain ⟨x, hx⟩ := nb_ex K hU ha
    rw [pt_t hC ch_self (cb_ch hu), ← hl q ha (nu_nb hU (S.pt_mem q) (cb_self sz_pos.le)), hd hx]
    exact hd (m := lev U n₀ u + 3) (by
      simpa using at_move hC ch_self ha.2 (cb_ch hu) K.one_mem hx)
  have key : ∀ n x, (Cv (n₀ + n)).pr x ∈ Sk U 6 (n₀ + n) →
      {f n x} = d (S.rp K x) (lev U n₀ (S.pt (S.rp K x)) + 3) (nu U n₀ (S.pt (S.rp K x))) := by
    intro n x hx
    rw [← hd (at_rp x)]
    exact hl _ (rp_nb hx) (nu_nb hU (S.pt_mem _) (cb_self sz_pos.le))
  have hs : ∀ n x, ∃ y, f n x = f (n + 2) y ∧ (Cv (n₀ + (n + 2))).pr y ∈ Sk U 6 _ := fun n x =>
    ⟨_, (h2 n x).symm.trans (h2 (n + 1) _).symm, sk_covD (r := 4) (sk_covD (r := 3)
      ((Cv (n₀ + n)).pr_mem x) (by norm_num)) (by norm_num)⟩
  intro n m x y
  obtain ⟨x', hx, h⟩ := hs n x
  obtain ⟨y', hy, h'⟩ := hs m y
  rw [hx, hy, ← Set.singleton_eq_singleton_iff, key (n + 2) x' h,
    key (m + 2) y' h']
  exact hc (S.rp K x') (S.rp K y')

/-! ### First cohomology of the tower -/

section

omit [K.Normal]

variable {S K} {A : Type} [AddCommGroup A] {Φ : S.P → E3 → A} {H : S.P → A}

/-- Functions `Φ q` with the same increments near `q`, up to `K`, come from one function. -/
private lemma exists_glue (hU : IsOpen U) (hK : ∀ χ : K →* Multiplicative A, χ = 1)
    (hΦ : ∀ q, ∃ ε > 0, ∀ g ∈ K, ∀ t ∈ Metric.ball (S.pt q) ε, ∀ a ∈ Metric.ball (S.pt q) ε,
      ∀ b ∈ Metric.ball (S.pt q) ε,
        Φ (S.ρ g (S.tr q t)) b - Φ (S.ρ g (S.tr q t)) a = Φ q b - Φ q a) :
    ∃ H : S.P → A, (∀ g ∈ K, ∀ q, H (S.ρ g q) = H q) ∧
      ∀ q, ∃ ε > 0, ∀ a ∈ Metric.ball (S.pt q) ε, H (S.tr q a) - H q = Φ q a - Φ q (S.pt q) := by
  have hb : ∀ q, ∀ ε > 0, ∃ δ > 0, δ ≤ ε ∧ Cx U (Metric.ball (S.pt q) δ) := fun q ε h0 => by
    obtain ⟨δ, h, hb⟩ := Metric.isOpen_iff.1 hU _ (S.pt_mem q)
    exact ⟨min ε δ, lt_min h0 h, min_le_left _ _, convex_ball _ _,
      (Metric.ball_subset_ball (min_le_right _ _)).trans hb⟩
  obtain ⟨H, hH⟩ := S.H1 A (fun q q' => Φ q (S.pt q') - Φ q (S.pt q)) fun q => by
    obtain ⟨ε, h0, h⟩ := hΦ q
    replace h := h 1 K.one_mem
    simp only [map_one, Equiv.Perm.one_apply] at h
    obtain ⟨δ, h0', hl, hC⟩ := hb q ε h0
    have hl := Metric.ball_subset_ball (x := S.pt q) hl
    refine ⟨δ, h0', hC.2, fun a ha b hb c hc => ?_⟩
    simp only [pt_t hC (Metric.mem_ball_self h0') ha, pt_t hC (Metric.mem_ball_self h0') hb,
      pt_t hC (Metric.mem_ball_self h0') hc, h _ (hl ha) _ (hl ha) _ (hl hb),
      h _ (hl hb) _ (hl hb) _ (hl hc), h _ (hl ha) _ (hl ha) _ (hl hc)]
    abel
  have hL : ∀ q, ∃ ε > 0, Cx U (Metric.ball (S.pt q) ε) ∧
      ∀ a ∈ Metric.ball (S.pt q) ε, H (S.tr q a) - H q = Φ q a - Φ q (S.pt q) := fun q => by
    obtain ⟨ε, h0, h⟩ := hH q
    obtain ⟨δ, h0', hl, hC⟩ := hb q ε h0
    refine ⟨δ, h0', hC, fun a ha => ?_⟩
    have := h _ (Metric.mem_ball_self h0) a (Metric.ball_subset_ball hl ha)
    rwa [S.tr_self, pt_t hC (Metric.mem_ball_self h0') ha, eq_comm] at this
  have hc : ∀ g ∈ K, ∀ q q', H (S.ρ g q) - H q = H (S.ρ g q') - H q' := fun g hg =>
    S.conn A (fun q => H (S.ρ g q) - H q) fun q => by
      obtain ⟨ε, h0, hC, h⟩ := hL q
      obtain ⟨ε', h0', -, h'⟩ := hL (S.ρ g q)
      obtain ⟨δ, h0'', h''⟩ := hΦ q
      replace h'' := h'' g hg _ (Metric.mem_ball_self h0'') _ (Metric.mem_ball_self h0'')
      rw [S.tr_self] at h''
      refine ⟨min ε (min ε' δ), by simp [*], fun u hu => ?_⟩
      simp only [Metric.mem_ball, lt_min_iff] at hu
      have a := h u hu.1
      have b := h' u (by rw [S.pt_ρ]; exact hu.2.1)
      rw [S.pt_ρ, h'' u hu.2.2, ← a, ρ_t hC (Metric.mem_ball_self h0) hu.1] at b
      rwa [sub_eq_sub_iff_sub_eq_sub] at b
  refine ⟨H, fun g hg q => sub_eq_zero.1 ?_, fun q => ?_⟩
  · refine Multiplicative.ofAdd.injective (DFunLike.congr_fun (hK (MonoidHom.mk'
      (fun k => Multiplicative.ofAdd (H (S.ρ k q) - H q)) fun k k' => ?_)) ⟨g, hg⟩)
    rw [← ofAdd_add, ← hc k k.2 (S.ρ k' q) q]
    simp
  · obtain ⟨ε, h0, -, h⟩ := hL q
    exact ⟨ε, h0, h⟩

/-- Integration of the increments over a convex set. -/
private lemma glue_int
    (hH : ∀ q, ∃ ε > 0, ∀ a ∈ Metric.ball (S.pt q) ε, H (S.tr q a) - H q = Φ q a - Φ q (S.pt q))
    {D : Set E3} (hD : Cx U D) {q : S.P} (hq : S.pt q ∈ D) (G : E3 → A)
    (hG : ∀ t ∈ D, ∃ ε > 0, ∀ s ∈ D, s ∈ Metric.ball t ε →
      Φ (S.tr q t) s - Φ (S.tr q t) t = G s - G t) {s : E3} (hs : s ∈ D) :
    H (S.tr q s) - H q = G s - G (S.pt q) := by
  have := hD.1.isPreconnected.induction₂ (fun a b => H (S.tr q a) - G a = H (S.tr q b) - G b)
    (fun t ht => ?_) (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hs hq
  · rwa [S.tr_self, sub_eq_sub_iff_sub_eq_sub] at this
  obtain ⟨ε, h0, h⟩ := hG t ht
  obtain ⟨δ, h0', h'⟩ := hH (S.tr q t)
  rw [pt_t hD hq ht] at h'
  refine Metric.mem_nhdsWithin_iff.2 ⟨min ε δ, lt_min h0 h0', fun a ha => ?_⟩
  have h1 := h a ha.2 (Metric.ball_subset_ball (min_le_left _ _) ha.1)
  rw [← h' a (Metric.ball_subset_ball (min_le_right _ _) ha.1), t_t hD hq ht ha.2] at h1
  exact (sub_eq_sub_iff_sub_eq_sub.1 h1).symm

end

section

variable {S K} {A : Type} [AddCommGroup A]

/-- The value of `F` at the vertex over `v` in the chart at `q`, or zero. -/
private noncomputable def pb {n : ℕ} (F : (Cv n).X → A) (q : S.P) (v : Pt) : A := by
  classical exact if h : ∃ x, S.At K q v x then F h.choose else 0

private lemma pb_eq {n : ℕ} (F : (Cv n).X → A) {q : S.P} {x} (h : S.At K q v x)
    : pb F q v = F x := by
  have e : ∃ x, S.At K q v x := ⟨x, h⟩
  rw [pb, dite_eq_left e, at_inj e.choose_spec h]

variable {n₀ : ℕ} (c : ∀ n, Fin 3 → (S.covOf K (n₀ + n)).X → (S.covOf K (n₀ + n)).X → A)
  (u : ∀ n, (S.covOf K (n₀ + n)).X → A)

/-- Compatible potentials of `c` in the chart at `q`. -/
private def Pot (q : S.P) (φ : ℕ → Pt → A) : Prop :=
  (∀ {m i v x y}, Nb U n₀ (S.pt q) m v → Nb U n₀ (S.pt q) m (v + ev i) → S.At K q v x →
    S.At K q (v + ev i) y → c m i x y = φ m (v + ev i) - φ m v) ∧
  ∀ {m v x}, Nb U n₀ (S.pt q) m v → S.At K q v x → φ (m + 1) (fun i => 2 * v i) = φ m v + u m x

variable {c u} in
/-- Potentials in overlapping charts, up to `K`, differ by a constant. -/
private lemma pot_cmp (hU : IsOpen U) {q : S.P} {t : E3} {g : S.Γ} (hg : g ∈ K)
    (ht : t ∈ Ch U n₀ (S.pt q))
    {φ φ' : ℕ → Pt → A} (h : S.Pot c u q φ) (h' : S.Pot c u (S.ρ g (S.tr q t)) φ') {m m' : ℕ}
    {v v' : Pt} (hv : Nb U n₀ (S.pt q) m v) (hvt : Nb U n₀ t m v) (hv' : Nb U n₀ (S.pt q) m' v')
    (hvt' : Nb U n₀ t m' v') : φ' m' v' - φ' m v = φ m' v' - φ m v := by
  have hC := ch_cx n₀ hU (S.pt_mem q)
  simp only [Pot, S.pt_ρ, pt_t hC ch_self ht] at h'
  refine sub_eq_sub_iff_sub_eq_sub.1 (box_const (B := Ch U n₀ (S.pt q) ∩ Ch U n₀ t)
    (fun a b c => ⟨cb_box a.1 b.1 c, cb_box a.2 b.2 c⟩) n₀ (max (lev U n₀ (S.pt q)) (lev U n₀ t))
    (fun m v => φ' m v - φ m v) (fun m hm i v a b => ?_) (fun m hm v a => ?_) (max_le hv'.1 hvt'.1)
    (max_le hv.1 hvt.1) ⟨hv'.2, hvt'.2⟩ ⟨hv.2, hvt.2⟩) <;> rw [ge_iff_le, max_le_iff] at hm <;>
    obtain ⟨x, hx⟩ := nb_ex K hU ⟨hm.1, a.1⟩ <;> have hx' := at_move hC ch_self a.1 ht hg hx
  · obtain ⟨y, hy⟩ := nb_ex K hU ⟨hm.1, b.1⟩
    exact sub_eq_sub_iff_sub_eq_sub.1 ((h'.1 ⟨hm.2, a.2⟩ ⟨hm.2, b.2⟩ hx'
      (at_move hC ch_self b.1 ht hg hy)).symm.trans (h.1 ⟨hm.1, a.1⟩ ⟨hm.1, b.1⟩ hx hy))
  · change φ' (m + 1) _ - φ (m + 1) _ = _
    rw [h.2 ⟨hm.1, a.1⟩ hx, h'.2 ⟨hm.2, a.2⟩ hx', add_sub_add_right_eq_sub]

end

/-- A cocycle on the tower, compatible with refinement up to a coboundary, is a coboundary. -/
private theorem cov_H1 {p : ℕ} [Fact p.Prime] (hU : IsOpen U)
    (hK : ∀ χ : K →* Multiplicative (ZMod p), χ = 1) (n₀ : ℕ)
    (c : ∀ n, Fin 3 → (Cv (n₀ + n)).X → (Cv (n₀ + n)).X → ZMod p)
    (u : ∀ n, (Cv (n₀ + n)).X → ZMod p)
    (h1 : ∀ n i j x y z w, i ≠ j → (Cv (n₀ + n)).N i x y → (Cv (n₀ + n)).N j x z →
      (Cv (n₀ + n)).N j y w → (Cv (n₀ + n)).N i z w →
      c n i x y + c n j y w = c n j x z + c n i z w)
    (h2 : ∀ n i x y m, (Cv (n₀ + n)).N i x y →
      (Cv (n₀ + (n + 1))).N i (S.covD K (n₀ + n) x) m →
      (Cv (n₀ + (n + 1))).N i m (S.covD K (n₀ + n) y) →
      c (n + 1) i (S.covD K (n₀ + n) x) m + c (n + 1) i m (S.covD K (n₀ + n) y) - c n i x y =
        u n y - u n x) :
    ∃ h : ∀ n, (Cv (n₀ + n)).X → ZMod p,
      (∀ n i x y, (Cv (n₀ + n)).N i x y → c n i x y = h n y - h n x) ∧
      ∀ n x, u n x = h (n + 1) (S.covD K (n₀ + n) x) - h n x := by
  -- the claim over the points with a ball of radius `r / 2 ^ n` in `U`
  let Q : ℝ → Prop := fun r => ∃ h : ∀ n, (Cv (n₀ + n)).X → ZMod p,
    (∀ n i x y, (Cv (n₀ + n)).N i x y → (Cv (n₀ + n)).pr x ∈ Sk U r (n₀ + n) →
      (Cv (n₀ + n)).pr y ∈ Sk U r (n₀ + n) → c n i x y = h n y - h n x) ∧
    ∀ n x, (Cv (n₀ + n)).pr x ∈ Sk U r (n₀ + n) →
      u n x = h (n + 1) (S.covD K (n₀ + n) x) - h n x
  have down : ∀ r r', r' ≤ 2 * r - 2 → Q r' → Q r := by
    rintro r r' hr ⟨h, a, b⟩
    refine ⟨fun n x => h (n + 1) (S.covD K (n₀ + n) x) - u n x, fun n i x y hN hx hy => ?_,
      fun n x hx => ?_⟩
    · obtain ⟨m, m1, m2⟩ := S.covD_N K (n₀ + n) i x y hN
      have hm : (Cv (n₀ + n + 1)).pr m ∈ Sk U r' (n₀ + n + 1) := sk_near hx (fun j => by
        rw [(Cv (n₀ + n + 1)).N_pr _ _ _ m1, covD_pr]; exact ev_near _ i j) hr
      linear_combination a (n + 1) i _ _ m1 (sk_covD hx hr) hm +
        a (n + 1) i _ _ m2 hm (sk_covD hy hr) - h2 n i x y m hN m1 m2
    · linear_combination b (n + 1) _ (sk_covD hx hr)
  suffices h : Q 6 by
    obtain ⟨h, a, b⟩ := down 3 4 (by norm_num) (down 4 6 (by norm_num) h)
    exact ⟨h, fun n i x y hN => a n i x y hN ((Cv _).pr_mem x) ((Cv _).pr_mem y),
      fun n x => b n x ((Cv _).pr_mem x)⟩
  -- potentials in the charts
  have hφ : ∀ q, ∃ φ, S.Pot c u q φ := fun q => by
    have hC := ch_cx n₀ hU (S.pt_mem q)
    have hg : ∀ m, lev U n₀ (S.pt q) ≤ m → ∃ g : Pt → ZMod p, ∀ {i v x y}, Nb U n₀ (S.pt q) m v →
        Nb U n₀ (S.pt q) m (v + ev i) → S.At K q v x → S.At K q (v + ev i) y →
        c m i x y = g (v + ev i) - g v := fun m hm => by
      obtain ⟨o, ho⟩ := exists_nb hm
      have ho := cb_iff.1 ho.2
      obtain ⟨g, hg⟩ := lat_pot (ho.1.trans ho.2) (fun i v =>
        pb (fun x => pb (c m i x) q (v + ev i)) q v) fun i j v hij a₁ a₂ a₃ a₄ => by
          rw [← cb_iff] at a₁ a₂ a₃ a₄
          obtain ⟨x, hx⟩ := nb_ex K hU ⟨hm, a₁⟩
          obtain ⟨y, hy⟩ := nb_ex K hU ⟨hm, a₂⟩
          obtain ⟨z, hz⟩ := nb_ex K hU ⟨hm, a₃⟩
          obtain ⟨w, hw⟩ := nb_ex K hU ⟨hm, a₄⟩
          have N1 := at_N hC ch_self a₂ a₄ hy hw
          simp only [pb_eq _ hx, pb_eq _ hy, pb_eq _ hw]
          rw [add_right_comm] at a₄ hw
          simp only [pb_eq _ hz, pb_eq _ hw]
          exact h1 m i j x y z w hij (at_N hC ch_self a₁ a₂ hx hy) (at_N hC ch_self a₁ a₃ hx hz) N1
            (at_N hC ch_self a₃ a₄ hz hw)
      exact ⟨g, fun a b hx hy => by
        rw [← hg _ _ (cb_iff.1 a.2) (cb_iff.1 b.2), pb_eq _ hx, pb_eq _ hy]⟩
    choose! g hg using hg
    have ha : ∀ m, lev U n₀ (S.pt q) ≤ m → ∃ a, ∀ {v x}, Nb U n₀ (S.pt q) m v → S.At K q v x →
        g (m + 1) (fun j => 2 * v j) = g m v + u m x + a := fun m hm => by
      obtain ⟨o, ho⟩ := exists_nb hm
      let d : Pt → ZMod p := fun v => g (m + 1) (fun j => 2 * v j) - (g m v + pb (u m) q v)
      refine ⟨d o, fun {v x} hv hx => ?_⟩
      rw [← lat_const d (w := v) fun i t a b => ?_]
      · simp only [d, pb_eq _ hx]; ring
      replace a := cb_box hv.2 ho.2 a
      replace b := cb_box hv.2 ho.2 b
      obtain ⟨x, hx⟩ := nb_ex K hU ⟨hm, a⟩
      obtain ⟨y, hy⟩ := nb_ex K hU ⟨hm, b⟩
      have a' := pos_two (n₀ + m) t ▸ a
      have b' := pos_two (n₀ + m) (t + ev i) ▸ b
      have hx' := at_dbl hx
      have hy' := at_dbl hy
      rw [two_ev] at b' hy'
      have o' := cb_box a' b' (btw_mid _ i)
      have hm' := hm.trans m.le_succ
      obtain ⟨z, hz⟩ := nb_ex (m := m + 1) K hU ⟨hm', o'⟩
      have := h2 m i x y z (at_N hC ch_self a b hx hy) (at_N hC ch_self a' o' hx' hz)
        (at_N hC ch_self o' b' hz hy')
      rw [hg (m + 1) hm' ⟨hm', a'⟩ ⟨hm', o'⟩ hx' hz, hg (m + 1) hm' ⟨hm', o'⟩ ⟨hm', b'⟩ hz hy',
        hg m hm ⟨hm, a⟩ ⟨hm, b⟩ hx hy, ← two_ev] at this
      simp only [d, pb_eq _ hx, pb_eq _ hy]
      linear_combination this
    choose! a ha using ha
    exact ⟨fun m v => g m v - ∑ l ∈ Finset.Ico (lev U n₀ (S.pt q)) m, a l,
      fun hv hv' hx hy => by rw [hg _ hv.1 hv hv' hx hy, sub_sub_sub_cancel_right],
      fun hv hx => by simp only [Finset.sum_Ico_succ_top hv.1, ha _ hv.1 hv hx]; ring⟩
  choose φ hφ using hφ
  let Φ : S.P → E3 → ZMod p := fun q a => φ q (lev U n₀ a + 3) (nu U n₀ a)
  let D : S.P → Set E3 := fun q => Cb (S.pt q) (sz U n₀ (S.pt q))
  have hD : ∀ q, Cx U (D q) := fun q => ⟨cb_convex _ _, cb_ch.trans (ch_cx n₀ hU (S.pt_mem _)).2⟩
  have hs : ∀ a, a ∈ Cb a (sz U n₀ a) := fun a => cb_self sz_pos.le
  -- potentials in nearby charts have the same increments
  have hΦ : ∀ {q t g a m v}, t ∈ D q → g ∈ K → a ∈ D q → a ∈ Cb t (sz U n₀ t) →
      Nb U n₀ (S.pt q) m v → Nb U n₀ t m v →
        φ (S.ρ g (S.tr q t)) m v - Φ (S.ρ g (S.tr q t)) a = φ q m v - Φ q a :=
    fun {q t g a m v} ht hg ha ha' => pot_cmp hU hg (cb_ch ht) (hφ q) (hφ _)
      (nu_nb hU (S.pt_mem q) ha) (nu_nb hU ((hD q).2 ht) ha')
  obtain ⟨H, hHK, hH⟩ := exists_glue (Φ := Φ) hU hK fun q => by
    have h0 := sz_pos (U := U) (n₀ := n₀) (u := S.pt q)
    refine ⟨sz U n₀ (S.pt q) / 4, by linarith, fun g hg t ht a ha b hb => ?_⟩
    have hq : ∀ s ∈ Metric.ball (S.pt q) (sz U n₀ (S.pt q) / 4), s ∈ D q := fun s hs =>
      cb_of_dist (hs.le.trans (by linarith))
    have hn : ∀ s ∈ Metric.ball (S.pt q) (sz U n₀ (S.pt q) / 4), s ∈ Cb t (sz U n₀ t) := fun s hs =>
      cb_of_dist ((dist_triangle_right s t (S.pt q)).trans ((add_le_add hs.le ht.le).trans (by
        linarith [(lev_near hU (S.pt_mem q) (hq t ht)).2.1])))
    exact hΦ (hq t ht) hg (hq a ha) (hn a ha) (nu_nb hU (S.pt_mem q) (hq b hb))
      (nu_nb hU ((hD q).2 (hq t ht)) (hn b hb))
  let h : ∀ n, (Cv (n₀ + n)).X → ZMod p := fun n x => H (S.rp K x) +
    φ (S.rp K x) n ((Cv (n₀ + n)).pr x) - Φ (S.rp K x) (S.pt (S.rp K x))
  have key : ∀ n x n' v' y, S.At K (S.rp K x) v' y → pos (n₀ + n') v' ∈ D (S.rp K x) →
      lev U n₀ (S.pt (S.rp K x)) ≤ n' → lev U n₀ (pos (n₀ + n') v') ≤ n' →
      h n' y - h n x = φ (S.rp K x) n' v' - φ (S.rp K x) n ((Cv (n₀ + n)).pr x) := by
    intro n x n' v' y hy ht hl hl'
    obtain ⟨g, hg, e⟩ := rp_eq hy
    have e1 := glue_int hH (hD _) (hs _) (Φ (S.rp K x)) (fun t ht => ⟨_, sz_pos (U := U) (n₀ := n₀),
      fun s hs' hst => by
        have hst := cb_of_dist (Metric.mem_ball.1 hst).le
        simpa using hΦ ht K.one_mem ht (hs t) (nu_nb hU (S.pt_mem _) hs')
          (nu_nb hU ((hD _).2 ht) hst)⟩) ht
    have e2 := hΦ ht hg ht (hs _) ⟨hl, cb_ch ht⟩ ⟨hl', ch_self⟩
    simp only [h, at_pr hy, e, hHK g hg, S.pt_ρ, pt_t (hD _) (hs _) ht]
    linear_combination e1 + e2
  refine ⟨h, fun n i x y hN hx hy => ?_, fun n x hx => ?_⟩ <;> have hl := rp_nb hx
  · have hv := (Cv (n₀ + n)).N_pr _ _ _ hN
    have hy' := at_rp_N hN
    have ht : pos (n₀ + n) ((Cv (n₀ + n)).pr y) ∈ D (S.rp K x) := by
      simp only [D, pt_rp]
      refine cb_mono ?_ (pos_cb (k := 1) (hv ▸ ev_near _ i))
      push_cast; rw [← pt_rp]
      exact one_div_pow_le_one_div_pow_of_le one_le_two (Nat.add_le_add_left hl.1 _)
    rw [key n x n _ y hy' ht hl.1 (Nat.sInf_le hy)]
    rw [hv] at hy' ht ⊢
    exact (hφ _).1 hl ⟨hl.1, cb_ch ht⟩ (at_rp x) hy'
  · have e := pos_two (n₀ + n) ((Cv (n₀ + n)).pr x)
    rw [← pt_rp] at e
    have := key n x (n + 1) _ (S.covD K (n₀ + n) x) (at_dbl (at_rp x))
      (by rw [← add_assoc, e]; exact hs _) (hl.1.trans n.le_succ)
      (by rw [← add_assoc, e]; exact hl.1.trans n.le_succ)
    linear_combination -this - (hφ _).2 hl (at_rp x)
end PathSys
end

open LCov (Corner Bdry BdryEdge)

/-! ### Homomorphisms to an abelian group -/

/-- No nontrivial homomorphism to `M`. -/
private def NoHom (M : Type) [CommGroup M] {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∀ χ : H →* M, χ = 1

private theorem noHom_map {M G G' : Type} [CommGroup M] [Group G] [Group G'] {H : Subgroup G}
    (h : NoHom M H) (φ : G →* G') : NoHom M (H.map φ) := fun χ => by
  ext x
  obtain ⟨y, rfl⟩ := φ.subgroupMap_surjective H x
  exact DFunLike.congr_fun (h (χ.comp (φ.subgroupMap H))) y

private theorem noHom_comap {M G : Type} [CommGroup M] [Group G] {K : Subgroup G} [K.Normal]
    (hK : NoHom M K) {J : Subgroup (G ⧸ K)} (hJ : NoHom M J) :
    NoHom M (J.comap (QuotientGroup.mk' K)) := fun χ => by
  have hs := (QuotientGroup.mk' K).subgroupComap_surjective J (QuotientGroup.mk'_surjective K)
  have hk : ((QuotientGroup.mk' K).subgroupComap J).ker ≤ χ.ker := fun x h => by
    have hKJ := (QuotientGroup.ker_mk' K).ge.trans (MonoidHom.ker_le_comap _ J)
    exact DFunLike.congr_fun (hK (χ.comp (Subgroup.inclusion hKJ)))
      ⟨x, (QuotientGroup.eq_one_iff x.1).1 (congrArg Subtype.val h)⟩
  have h := (MonoidHom.liftOfSurjective _ hs).symm_apply_apply ⟨χ, hk⟩
  rw [hJ (MonoidHom.liftOfSurjective _ hs ⟨χ, hk⟩)] at h
  exact (congrArg Subtype.val h).symm

private theorem noHom_int {p : ℕ} [Fact p.Prime] {H : Type} [Group H]
    (h : ∀ χ : H →* Multiplicative (ZMod p), χ = 1) (n : ℕ) :
    ∀ (χ : H →* Multiplicative ℤ) (x : H), (p : ℤ) ^ n ∣ (χ x).toAdd := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro χ x
    have hd x : (p : ℤ) ∣ (χ x).toAdd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrArg
      Multiplicative.toAdd (DFunLike.congr_fun
        (h ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod p))).comp χ)) x))
    rw [pow_succ', ← Int.dvd_div_iff_mul_dvd (hd x)]
    exact ih { toFun := fun x => .ofAdd ((χ x).toAdd / p)
               map_one' := by simp
               map_mul' := fun x y => by
                rw [map_mul, toAdd_mul, Int.add_ediv_of_dvd_left (hd x), ofAdd_add] } x

/-- The largest subgroup without homomorphisms onto `Z/p`. -/
private theorem exists_radical (p : ℕ) [Fact p.Prime] (G : Type) [Group G] :
    ∃ (K : Subgroup G) (_ : K.Normal), (∀ φ : MulAut G, K.map φ.toMonoidHom = K) ∧
      (∀ χ : K →* Multiplicative (ZMod p), χ = 1) ∧ (∀ χ : K →* Multiplicative ℤ, χ = 1) ∧
      ∀ J : Subgroup (G ⧸ K), J ≠ ⊥ → ∃ χ : J →* Multiplicative (ZMod p), χ ≠ 1 := by
  let K : Subgroup G := sSup {H | NoHom (Multiplicative (ZMod p)) H}
  have hle {H : Subgroup G} (hH : NoHom (Multiplicative (ZMod p)) H) : H ≤ K := le_sSup hH
  have hK : NoHom (Multiplicative (ZMod p)) K := fun χ => by
    have h : K ≤ χ.ker.map K.subtype := sSup_le fun H hH x hx => ⟨⟨x, hle hH hx⟩,
      by exact DFunLike.congr_fun (hH (χ.comp (Subgroup.inclusion (hle hH)))) ⟨x, hx⟩, rfl⟩
    ext ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ := h hx
    exact hy
  have hφ (φ : MulAut G) {x : G} (hx : x ∈ K) : φ x ∈ K :=
    hle (noHom_map hK φ.toMonoidHom) ⟨x, hx, rfl⟩
  have hn : K.Normal := ⟨fun x hx g => hφ (MulAut.conj g) hx⟩
  refine ⟨K, hn, fun φ => (hle (noHom_map hK _)).antisymm fun x hx =>
    ⟨φ⁻¹ x, hφ _ hx, MulAut.apply_inv_self G φ x⟩, hK, fun χ => ?_, fun J hJ => ?_⟩
  · ext x
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (noHom_int hK (χ x).toAdd.natAbs χ x) ?_
    simpa [Int.natAbs_pow] using Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  · by_contra! hc
    refine hJ ((Subgroup.eq_bot_iff_forall _).2 fun y hy => ?_)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K y
    exact (QuotientGroup.eq_one_iff x).2 (hle (noHom_comap hK hc) hy)

/-! ### Lattice points -/

private theorem add_ev (v : Pt) (k i : Fin 3) : (v + ev k) i = if i = k then v i + 1 else v i := by
  by_cases h : i = k <;> simp [ev, h]

private theorem sub_ev (v : Pt) (k i : Fin 3) : (v - ev k) i = if i = k then v i - 1 else v i := by
  by_cases h : i = k <;> simp [ev, h]

/-- A function constant along the edges between `v` and `w` has equal values there. -/
private theorem edge_const {A : Type} (F : Pt → A) (v w : Pt)
    (hF : ∀ u k, (∀ i, u i ∈ Set.uIcc (v i) (w i)) → (∀ i, (u + ev k) i ∈ Set.uIcc (v i) (w i)) →
      F u = F (u + ev k)) : F v = F w := by
  suffices ∀ (m : ℕ) (u : Pt), (∀ i, u i ∈ Set.uIcc (v i) (w i)) →
      ∑ i, (u i - w i).natAbs = m → F u = F w from this _ v (fun i => Set.left_mem_uIcc) rfl
  simp only [Set.mem_uIcc] at hF ⊢
  intro m
  induction m with
  | zero => exact fun u _ h => congrArg F (funext fun i => by
      have := Finset.sum_eq_zero_iff.1 h i (Finset.mem_univ i); omega)
  | succ m ih =>
    intro u hu h
    obtain ⟨k, hk⟩ : ∃ k, u k ≠ w k := by by_contra! hc; simp [hc] at h
    have key (u' : Pt) (h' : ∀ i, u' i = if i = k then (if u k < w k then u k + 1 else u k - 1)
        else u i) : (∀ i, v i ≤ u' i ∧ u' i ≤ w i ∨ w i ≤ u' i ∧ u' i ≤ v i) ∧
        ∑ i, (u' i - w i).natAbs = m := by
      refine ⟨fun i => by grind, ?_⟩
      rw [Fin.sum_univ_three] at h ⊢
      simp only [h']
      fin_cases k <;> grind
    rcases hk.lt_or_gt with hk | hk
    · obtain ⟨a, b⟩ := key (u + ev k) (by grind [add_ev])
      exact (hF u k hu a).trans (ih _ a b)
    · obtain ⟨a, b⟩ := key (u - ev k) (by grind [sub_ev])
      have := hF (u - ev k) k a (by simpa)
      rw [sub_add_cancel] at this
      exact this.symm.trans (ih _ a b)

/-- An edge cochain closed on the squares of the unit cube round `w` is exact there. -/
private theorem cube_pot {A : Type} [AddCommGroup A] (ζ : Fin 3 → Pt → A) (w : Pt)
    (hζ : ∀ i j v, i ≠ j → Corner v w → Corner (v + ev i) w → Corner (v + ev j) w →
      Corner (v + ev i + ev j) w → ζ i v + ζ j (v + ev i) = ζ j v + ζ i (v + ev j)) :
    ∃ h : Pt → A, ∀ i v, Corner v w → Corner (v + ev i) w → ζ i v = h (v + ev i) - h v := by
  let r (v : Pt) : Pt := fun l => max (w l - 1) (min (w l) (v l))
  have hr (i v) : r (v + ev i) = if w i = v i + 1 then r v + ev i else r v := by
    funext l
    split_ifs <;> simp only [r, add_ev] <;> grind
  obtain ⟨h, hh⟩ := LCov.lat_H1 (fun i v => if w i = v i + 1 then ζ i (r v) else 0) fun i j v => by
    obtain rfl | hij := eq_or_ne i j
    · rfl
    simp only [add_ev, hij, hij.symm, hr]
    by_cases hi : w i = v i + 1 <;> by_cases hj : w j = v j + 1 <;> simp only [hi, hj, ite_true,
      ite_false, add_zero, zero_add]
    refine hζ i j _ hij ?_ ?_ ?_ ?_ <;> intro l <;> simp only [add_ev, r] <;> grind
  refine ⟨h, fun i v h1 h2 => ?_⟩
  have h4 : r v = v := funext fun l => by have := h1 l; simp only [r]; omega
  rw [← hh, h4, ite_eq_left (by have := h1 i; have := h2 i; grind [add_ev])]

/-! ### Distances -/

/-- The lattice point at scale `2⁻ⁿ` nearest to `e`. -/
private noncomputable def rnd (n : ℕ) (e : E3) : Pt := fun i => round (e i * 2 ^ n)

/-- Lattice points at scale `2⁻ⁿ` that are corners of a cube close to the inner piece `I`. -/
private def innR (I : Set E3) (n : ℕ) (w : Pt) : Prop :=
  ∃ v, LCov.Corner v w ∧ (Metric.ball (pos n v) (3 / 2 ^ n) ∩ I).Nonempty

private theorem coord_dist_le (x y : E3) (i : Fin 3) : |x i - y i| ≤ dist x y := by
  simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) i

private theorem dist_le_coord {x y : E3} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |x i - y i| ≤ c) :
    dist x y ≤ 2 * c := by
  have h i := sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [h 0, h 1, h 2]⟩

private theorem pos_sub_abs (n : ℕ) (v : Pt) (e : E3) (i : Fin 3) :
    |pos n v i - e i| = |v i - e i * 2 ^ n| / 2 ^ n := by
  have h : (0 : ℝ) < 2 ^ n := by positivity
  rw [← abs_of_pos h, ← abs_div, abs_of_pos h, sub_div, mul_div_cancel_right₀ _ h.ne']; rfl

private theorem pos_dist_le {n : ℕ} {v : Pt} {e : E3} {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ i, |v i - e i * 2 ^ n| ≤ m) : dist (pos n v) e ≤ 2 * m / 2 ^ n :=
  mul_div_assoc 2 m _ ▸ dist_le_coord (by positivity) fun i => by
    rw [pos_sub_abs]; gcongr; exact h i

private theorem pos_dist_pos (n : ℕ) {v w : Pt} (h : ∀ i, |v i - w i| ≤ 1) :
    dist (pos n v) (pos n w) ≤ 2 / 2 ^ n := by
  simpa using pos_dist_le (n := n) (v := v) (e := pos n w) zero_le_one fun i => by
    simpa [pos] using mod_cast h i

private theorem dist_pos_rnd (n : ℕ) (e : E3) : dist (pos n (rnd n e)) e ≤ 1 / 2 ^ n := by
  simpa using pos_dist_le (n := n) (v := rnd n e) (e := e) (m := 1 / 2) (by norm_num) fun i => by
    rw [abs_sub_comm]; exact abs_sub_round _

private theorem exists_scale (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, c / 2 ^ n < ρ :=
  Filter.eventually_atTop.1 (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop
    c).eventually_lt_const hρ)

/-! ### Functions constant along boundary edges -/

section

variable {U E : Set E3} {n : ℕ} {f : Pt → ℤ}

private theorem eq_corner {S : Set Pt} (hf : ∀ w k, BdryEdge S w k → f w = f (w + ev k)) {v w : Pt}
    (hv : v ∉ S) (hw : Corner v w) : f v = f w := by
  refine edge_const f v w fun u k h h' => hf u k ⟨v, fun i => ?_, fun i => ?_, hv⟩ <;>
    [have := h i; have := h' i] <;> rw [Set.mem_uIcc] at this <;> have := hw i <;> omega

/-- The value at a cube near `e ∉ U` is the value at the cube nearest to `e`. -/
private theorem eq_rnd (hf : ∀ w k, BdryEdge (Sn U n) w k → f w = f (w + ev k)) {e : E3}
    (he : e ∉ U)
    {v : Pt} (h : dist (pos n v) e < 3 / 2 ^ n) : f v = f (rnd n e) := by
  refine edge_const f _ _ fun u k hu _ =>
    hf u k ⟨u, LCov.corner_self u, fun i => by grind [add_ev], fun hS => ?_⟩
  refine he (hS (Metric.mem_ball'.2 (lt_of_le_of_lt ?_ h)))
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  simp only [Real.dist_eq, pos_sub_abs]
  refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ (by positivity)) 2
  obtain h2 | h2 := eq_or_ne (u i) (v i)
  · rw [h2]
  have h1 := abs_le.1 (abs_sub_round (e i * 2 ^ n))
  have a := neg_abs_le (v i - e i * 2 ^ n)
  have b := le_abs_self (v i - e i * 2 ^ n)
  rcases Set.mem_uIcc.1 (hu i) with ⟨h3, h4⟩ | ⟨h4, h3⟩
  · have h5 : (v i : ℝ) + 1 ≤ u i := mod_cast h3.lt_of_ne' h2
    have : (u i : ℝ) ≤ round (e i * 2 ^ n) := Int.cast_le.2 h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h5 : (u i : ℝ) + 1 ≤ v i := mod_cast h3.lt_of_ne h2
    have : (round (e i * 2 ^ n) : ℝ) ≤ u i := Int.cast_le.2 h4
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Two corners of cubes near the same connected set outside `U` have the same value. -/
private theorem eq_of_near (hf : ∀ w k, BdryEdge (Sn U n) w k → f w = f (w + ev k))
    (hE : IsPreconnected E) (hEU : ∀ e ∈ E, e ∉ U) {v v' w w' : Pt} (hw : Corner v w)
    (hw' : Corner v' w') (h : (Metric.ball (pos n v) (3 / 2 ^ n) ∩ E).Nonempty)
    (h' : (Metric.ball (pos n v') (3 / 2 ^ n) ∩ E).Nonempty) : f w = f w' := by
  have key {v w e} (hw : Corner v w) (he : e ∈ Metric.ball (pos n v) (3 / 2 ^ n)) (heE : e ∈ E) :
      f w = f (rnd n e) := by
    rw [← eq_corner hf (fun h => hEU e heE (h he)) hw]
    exact eq_rnd hf (hEU e heE) (Metric.mem_ball'.1 he)
  obtain ⟨e, he, heE⟩ := h
  obtain ⟨e', he', heE'⟩ := h'
  rw [key hw he heE, key hw' he' heE']
  refine hE.constant (f := fun e => f (rnd n e)) (fun a ha => ?_) heE heE'
  refine (continuousWithinAt_const (b := f (rnd n a))).congr_of_eventuallyEq ?_ rfl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds a (by positivity : (0 : ℝ) < 1 / 2 ^ n))] with b hb hab
  refine (eq_rnd hf (hEU b hb) ?_).symm
  have := (dist_triangle (pos n (rnd n a)) a b).trans_lt
    (add_lt_add_of_le_of_lt (dist_pos_rnd n a) (Metric.mem_ball'.1 hab))
  exact this.trans_le (by rw [← add_div]; gcongr; norm_num)

end

variable {p : ℕ} [Fact p.Prime]

/-- Cubes with a common corner with a cube near `I` lie in `N` with their neighbourhood. -/
private theorem innR_sub (R : Region p) : ∃ n₀, ∀ n ≥ n₀, ∀ v w, Corner v w → innR R.I n w →
    v ∈ Sn R.N n := by
  obtain ⟨d, hd, hN⟩ := R.I_compact.exists_thickening_subset_open R.N_open R.I_sub
  obtain ⟨n₀, h₀⟩ := exists_scale 8 hd
  refine ⟨n₀, fun n hn v w hv ⟨v', hv', e, he, heI⟩ c hc =>
    hN (Metric.mem_thickening_iff.2 ⟨e, heI, ?_⟩)⟩
  have := pos_dist_pos n (v := v) (w := v') fun i => by
    have := hv i; have := hv' i; rw [abs_le]; omega
  have := dist_triangle4 c (pos n v) (pos n v') e
  have := Metric.mem_ball.1 hc
  have := Metric.mem_ball'.1 he
  have := h₀ n hn
  have : (8 : ℝ) / 2 ^ n = 3 / 2 ^ n + 2 / 2 ^ n + 3 / 2 ^ n := by ring
  linarith

/-- At fine scales the closed complement of the lattice region has exactly two components. -/
private theorem two_components {p : ℕ} [Fact p.Prime] (R : Region p) : ∃ n₀, ∀ n ≥ n₀,
    (∀ w k, LCov.BdryEdge (Sn (R.N \ R.I) n) w k → (innR R.I n w ↔ innR R.I n (w + ev k))) ∧
    (∀ f : Pt → ℤ, (∀ w k, LCov.BdryEdge (Sn (R.N \ R.I) n) w k → f w = f (w + ev k)) →
      ∀ w w', LCov.Bdry (Sn (R.N \ R.I) n) w → LCov.Bdry (Sn (R.N \ R.I) n) w' →
        (innR R.I n w ↔ innR R.I n w') → f w = f w') ∧
    {w | LCov.Bdry (Sn (R.N \ R.I) n) w ∧ innR R.I n w}.Finite := by
  obtain ⟨n₀, h₀⟩ := innR_sub R
  refine ⟨n₀, fun n hn => ?_⟩
  have hI {v} (hv : v ∉ Sn (R.N \ R.I) n) (h : v ∈ Sn R.N n) :
      (Metric.ball (pos n v) (3 / 2 ^ n) ∩ R.I).Nonempty := by
    by_contra hc
    exact hv fun e he => ⟨h he, fun h' => hc ⟨e, he, h'⟩⟩
  refine ⟨?_, ?_, (PathSys.sn_finite R.N_sub n).subset fun w hw =>
    h₀ n hn w w (LCov.corner_self w) hw.2⟩
  · rintro w k ⟨v, h, h', hS⟩
    exact ⟨fun hw => ⟨v, h', hI hS (h₀ n hn v w h hw)⟩, fun hw => ⟨v, h, hI hS (h₀ n hn v _ h' hw)⟩⟩
  · rintro f hf w w' ⟨v, hv, hS⟩ ⟨v', hv', hS'⟩ hww
    by_cases h : innR R.I n w
    · exact eq_of_near hf R.I_connected.isPreconnected (fun e he h => h.2 he) hv hv'
        (hI hS (h₀ n hn v w hv h)) (hI hS' (h₀ n hn v' w' hv' (hww.1 h)))
    · have hN {v w} (hv : Corner v w) (hS : v ∉ Sn (R.N \ R.I) n) (h : ¬ innR R.I n w) :
          (Metric.ball (pos n v) (3 / 2 ^ n) ∩ R.Nᶜ).Nonempty :=
        Set.not_subset.1 fun h' => h ⟨v, hv, hI hS h'⟩
      exact eq_of_near hf R.N_compl.isPreconnected (fun e he h => he h.1) hv hv' (hN hv hS h)
        (hN hv' hS' (hww.not.1 h))

/-- `χ` is the homomorphism of the group of the cover given by integrating the cocycle `c`. -/
private def Rep {U : Set E3} (S : PathSys U) (K : Subgroup S.Γ) [K.Normal] {A : Type}
    [AddCommGroup A]
    (c : E3 → E3 → A) (χ : S.Γ ⧸ K → A) : Prop :=
  (∀ g h, χ (g * h) = χ g + χ h) ∧
    ∃ f : S.P → A, (∀ g q, f (S.ρ g q) = χ (QuotientGroup.mk g) + f q) ∧
    ∀ q, ∃ ε > 0, ∀ u ∈ Metric.ball (S.pt q) ε, f (S.tr q u) - f q = c (S.pt q) u

/-- Crossing number with the part inside `P` of the boundary of `X`. -/
private noncomputable def cross (A : Type) [CommRing A] (P X : E3 → Prop) (u v : E3) : A := by
  classical exact if P u ∧ P v then (if X v then 1 else 0) - (if X u then 1 else 0) else 0

/-- Crossing number with the flat square bounded by the core. -/
private noncomputable def cocA (A : Type) [CommRing A] (o : E3) : E3 → E3 → A :=
  cross A (fun u => hdist o u < 1 / 4) fun u => o 2 ≤ u 2

/-- Crossing number with a half plane bounded by the axis. -/
private noncomputable def cocB (A : Type) [CommRing A] (o : E3) : E3 → E3 → A :=
  cross A (fun u => o 0 < u 0) fun u => o 1 ≤ u 1

open LCov (Corner Bdry BdryEdge)

/-! ### The crossing cocycles -/

private theorem hdist_lip (o u v : E3) : |hdist o v - hdist o u| ≤ dist v u := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_) <;>
    refine (abs_abs_sub_abs_le _ _).trans ?_ <;> rw [sub_sub_sub_cancel_right] <;>
    exact coord_dist_le v u _

/-- A Lipschitz function stays on one side of `c` in a small ball. -/
private theorem lip_side {g : E3 → ℝ} (hg : ∀ u v, |g v - g u| ≤ dist v u) {u : E3} {r c : ℝ}
    (h : r ≤ |g u - c|) :
    (∀ v ∈ Metric.ball u r, c < g v) ∨ ∀ v ∈ Metric.ball u r, g v < c := by
  rcases le_total 0 (g u - c) with h0 | h0
  · rw [abs_of_nonneg h0] at h
    exact .inl fun v hv => by have := abs_le.1 (hg u v); have := Metric.mem_ball.1 hv; linarith
  · rw [abs_of_nonpos h0] at h
    exact .inr fun v hv => by have := abs_le.1 (hg u v); have := Metric.mem_ball.1 hv; linarith

private theorem cross_add (A : Type) [CommRing A] {P X : E3 → Prop} {B : Set E3}
    (h : (∀ v ∈ B, ∀ w ∈ B, P v → P w) ∨ ∀ v ∈ B, ∀ w ∈ B, X v → X w) :
    ∀ v₁ ∈ B, ∀ v₂ ∈ B, ∀ v₃ ∈ B, cross A P X v₁ v₂ + cross A P X v₂ v₃ = cross A P X v₁ v₃ := by
  intro v₁ h₁ v₂ h₂ v₃ h₃
  unfold cross
  grind

private theorem cocA_add (A : Type) [CommRing A] {o u : E3} {r : ℝ}
    (h : r ≤ max |hdist o u - 1 / 4| |u 2 - o 2|) : ∀ v₁ ∈ Metric.ball u r, ∀ v₂ ∈ Metric.ball u r,
    ∀ v₃ ∈ Metric.ball u r, cocA A o v₁ v₂ + cocA A o v₂ v₃ = cocA A o v₁ v₃ := by
  refine cross_add A ((le_max_iff.1 h).imp (fun h v hv w hw h' => ?_) fun h v hv w hw h' => ?_)
  · rcases lip_side (hdist_lip o) h with h | h <;> grind
  · rcases lip_side (g := fun v => v 2) (fun u v => coord_dist_le v u 2) h with h | h <;> grind

private theorem cocB_add (A : Type) [CommRing A] {o u : E3} {r : ℝ} (h : r ≤ hdist o u) :
    ∀ v₁ ∈ Metric.ball u r, ∀ v₂ ∈ Metric.ball u r, ∀ v₃ ∈ Metric.ball u r,
      cocB A o v₁ v₂ + cocB A o v₂ v₃ = cocB A o v₁ v₃ := by
  refine cross_add A ((le_max_iff.1 h).imp (fun h v hv w hw h' => ?_) fun h v hv w hw h' => ?_)
  · rcases lip_side (g := fun v => v 0) (fun u v => coord_dist_le v u 0) h with h | h <;> grind
  · rcases lip_side (g := fun v => v 1) (fun u v => coord_dist_le v u 1) h with h | h <;> grind

/-- Points near both the square cylinder and the plane are near the core. -/
private theorem core_near (o u : E3) : ∃ c : E3, hdist o c = 1 / 4 ∧ c 2 = o 2 ∧
    dist u c ≤ 2 * max |hdist o u - 1 / 4| |u 2 - o 2| := by
  obtain ⟨s, t, h, h0, h1⟩ : ∃ s t : ℝ, max |s| |t| = 1 / 4 ∧
      |u 0 - o 0 - s| ≤ |hdist o u - 1 / 4| ∧ |u 1 - o 1 - t| ≤ |hdist o u - 1 / 4| := by
    have h0 : |u 0 - o 0| ≤ hdist o u := le_max_left _ _
    have h1 : |u 1 - o 1| ≤ hdist o u := le_max_right _ _
    obtain h | h := (abs_nonneg _).trans h0 |>.eq_or_lt
    · rw [← h, abs_nonpos_iff] at h0 h1
      exact ⟨1 / 4, 0, by norm_num, by rw [h0, ← h], by rw [h1, ← h]; norm_num⟩
    · have key (x : ℝ) (hx : |x| ≤ hdist o u) :
          |x - x * (1 / 4 / hdist o u)| ≤ |hdist o u - 1 / 4| := by
        rw [show hdist o u - 1 / 4 = hdist o u * (1 - 1 / 4 / hdist o u) by field_simp,
          ← mul_one_sub, abs_mul, abs_mul, abs_of_pos h]
        gcongr
      refine ⟨_, _, ?_, key _ h0, key _ h1⟩
      rw [abs_mul, abs_mul, ← max_mul_of_nonneg _ _ (abs_nonneg _),
        abs_of_pos (div_pos (by norm_num) h)]
      exact mul_div_cancel₀ _ h.ne'
  refine ⟨WithLp.toLp 2 ![o 0 + s, o 1 + t, o 2], by simpa [hdist] using h, rfl,
    dist_le_coord (le_max_of_le_left (abs_nonneg _)) fun i => ?_⟩
  fin_cases i
  · exact le_max_of_le_left (by simpa [sub_sub] using h0)
  · exact le_max_of_le_left (by simpa [sub_sub] using h1)
  · exact le_max_right _ _

/-- The two crossing cocycles, with a uniform radius of additivity on the region. -/
private theorem coc_as {p : ℕ} [Fact p.Prime] (R : Region p) (A : Type) [CommRing A] :
    IsAS {v | ¬ (hdist R.o v = 1 / 4 ∧ v 2 = R.o 2)} (cocA A R.o) ∧
    IsAS {v | hdist R.o v ≠ 0} (cocB A R.o) ∧
    ∃ ε > 0, ∀ u ∈ R.N \ R.I, ∀ v₁ ∈ Metric.ball u ε, ∀ v₂ ∈ Metric.ball u ε,
      ∀ v₃ ∈ Metric.ball u ε, (¬ (hdist R.o v₁ = 1 / 4 ∧ v₁ 2 = R.o 2) ∧ hdist R.o v₁ ≠ 0) ∧
      cocA A R.o v₁ v₂ + cocA A R.o v₂ v₃ = cocA A R.o v₁ v₃ ∧
      cocB A R.o v₁ v₂ + cocB A R.o v₂ v₃ = cocB A R.o v₁ v₃ := by
  have hδ := R.δ_pos
  have h0 u : 0 ≤ hdist R.o u := le_max_of_le_left (abs_nonneg _)
  refine ⟨fun u hu => ⟨_, ?_, fun v₁ h₁ v₂ h₂ v₃ h₃ => cocA_add A le_rfl v₁ h₁.1 v₂ h₂.1 v₃ h₃.1⟩,
    fun u hu => ⟨_, (h0 u).lt_of_ne' hu, fun v₁ h₁ v₂ h₂ v₃ h₃ =>
      cocB_add A le_rfl v₁ h₁.1 v₂ h₂.1 v₃ h₃.1⟩,
    R.δ / 2, half_pos hδ, fun u hu v₁ h₁ v₂ h₂ v₃ h₃ => ⟨?_, ?_, ?_⟩⟩
  · by_contra! h
    exact hu ((max_le_iff.1 h).imp (fun h => sub_eq_zero.1 (abs_nonpos_iff.1 h))
      fun h => sub_eq_zero.1 (abs_nonpos_iff.1 h))
  · have h₁' : u ∈ Metric.ball v₁ R.δ :=
      Metric.ball_subset_ball (by linarith) (Metric.mem_ball_comm.1 h₁)
    exact ⟨fun h => hu.2 (R.core_sub v₁ h.1 h.2 h₁'), fun h => R.axis_sub v₁ h h₁' hu.1⟩
  · refine cocA_add A (not_lt.1 fun hc => ?_) v₁ h₁ v₂ h₂ v₃ h₃
    obtain ⟨c, a, b, d⟩ := core_near R.o u
    exact hu.2 (R.core_sub c a b (Metric.mem_ball.2 (by linarith)))
  · refine cocB_add A (not_lt.1 fun hc => R.axis_sub (WithLp.toLp 2 ![R.o 0, R.o 1, u 2])
      (by simp [hdist]) (Metric.mem_ball.2 ((dist_le_coord (h0 u) fun i => ?_).trans_lt
        (by linarith : 2 * hdist R.o u < R.δ))) hu.1) v₁ h₁ v₂ h₂ v₃ h₃
    fin_cases i
    exacts [le_max_left _ _, le_max_right _ _, by simpa using h0 u]

/-! ### The product of the crossing cocycles -/

/-- The four cubes round a primal edge that is not a boundary edge lie in `S`. -/
private theorem mem_of_not_edge {S : Set Pt} (j : Fin 3) (v : Pt)
    (h : ¬ BdryEdge S (v + ev (j + 1) + ev (j + 2)) j) :
    v ∈ S ∧ v + ev (j + 1) ∈ S ∧ v + ev (j + 2) ∈ S ∧ v + ev (j + 1) + ev (j + 2) ∈ S := by
  have key v' (h1 : Corner v' (v + ev (j + 1) + ev (j + 2)))
      (h2 : Corner v' (v + ev (j + 1) + ev (j + 2) + ev j)) : v' ∈ S := by
    by_contra h3; exact h ⟨v', h1, h2, h3⟩
  refine ⟨key _ ?_ ?_, key _ ?_ ?_, key _ ?_ ?_, key _ ?_ ?_⟩ <;> intro l <;> simp only [add_ev] <;>
    fin_cases j <;> fin_cases l <;> simp

private theorem indI_edge {k : Type} [CommRing k] {S : Set Pt} {inn : Pt → Prop}
    (hinn : ∀ w j, BdryEdge S w j → (inn w ↔ inn (w + ev j))) {w : Pt} {j : Fin 3}
    (h : BdryEdge S w j) : indI k S inn (w + ev j) = indI k S inn w := by
  classical simp [indI, LCov.bdry_of_edge h, hinn _ _ h]

section

variable (x : ℝ) (n : ℕ) (v : Pt) (i : Fin 3)

private theorem le_pos : x ≤ pos n v i ↔ ⌈x * 2 ^ n⌉ ≤ v i := by
  rw [Int.ceil_le, ← le_div_iff₀ (by positivity)]; rfl

private theorem lt_pos : x < pos n v i ↔ ⌊x * 2 ^ n⌋ < v i := by
  rw [Int.floor_lt, ← lt_div_iff₀ (by positivity)]; rfl

private theorem pos_lt : pos n v i < x ↔ v i < ⌈x * 2 ^ n⌉ := by
  rw [Int.lt_ceil, ← div_lt_iff₀ (by positivity)]; rfl

end

/-- The cup product `β ∪ α` on the square orthogonal to `eₖ` with least vertex `v`. -/
private def cupB {k : Type} [CommRing k] (β α : Fin 3 → Pt → k) (q : Fin 3 × Pt) : k :=
  β (q.1 + 1) q.2 * α (q.1 + 2) (q.2 + ev (q.1 + 1)) -
    β (q.1 + 2) q.2 * α (q.1 + 1) (q.2 + ev (q.1 + 2))

/-- The jump of `I` along the primal edge dual to the square orthogonal to `eₖ` with least vertex
`v`. -/
private def jumpB {A : Type} [Sub A] (I : Pt → A) (q : Fin 3 × Pt) : A :=
  I (q.2 + ev (q.1 + 1) + ev (q.1 + 2) + ev q.1) - I (q.2 + ev (q.1 + 1) + ev (q.1 + 2))

private theorem cupB_pos (A : Type) [CommRing A] (o : E3) {n : ℕ} (hn : (1 : ℝ) / 2 ^ n < 1 / 4)
    (q : Fin 3 × Pt) : cupB (fun i v => cocB A o (pos n v) (pos n (v + ev i)))
      (fun i v => cocA A o (pos n v) (pos n (v + ev i))) q =
      if q.1 = 0 ∧ (⌊o 0 * 2 ^ n⌋ + 1 ≤ q.2 0 ∧ q.2 0 < ⌈(o 0 + 1 / 4) * 2 ^ n⌉) ∧
        q.2 1 = ⌈o 1 * 2 ^ n⌉ - 1 ∧ q.2 2 = ⌈o 2 * 2 ^ n⌉ - 1 then 1 else 0 := by
  have ht : (0 : ℝ) < 2 ^ n := by positivity
  have m1 : ⌊(o 0 - 1 / 4) * 2 ^ n⌋ ≤ ⌊o 0 * 2 ^ n⌋ := by gcongr; linarith
  have m2 : ⌊(o 1 - 1 / 4) * 2 ^ n⌋ < ⌈o 1 * 2 ^ n⌉ :=
    Int.floor_lt_ceil_of_lt (by gcongr; linarith)
  have m3 : ⌈o 1 * 2 ^ n⌉ < ⌈(o 1 + 1 / 4) * 2 ^ n⌉ := by
    rw [Int.lt_ceil]
    have := Int.ceil_lt_add_one (o 1 * 2 ^ n)
    rw [div_lt_iff₀ ht] at hn; linarith
  have eB i v : cocB A o (pos n v) (pos n (v + ev i)) =
      if i = 1 ∧ ⌊o 0 * 2 ^ n⌋ + 1 ≤ v 0 ∧ v 1 = ⌈o 1 * 2 ^ n⌉ - 1 then 1 else 0 := by
    simp only [cocB, cross, lt_pos, le_pos, add_ev]
    fin_cases i <;> grind
  have eA i v : cocA A o (pos n v) (pos n (v + ev i)) =
      if i = 2 ∧ hdist o (pos n v) < 1 / 4 ∧ v 2 = ⌈o 2 * 2 ^ n⌉ - 1 then 1 else 0 := by
    have : hdist o (pos n (v + ev 2)) = hdist o (pos n v) := by simp [hdist, pos, ev]
    simp only [cocA, cross, le_pos, add_ev]
    fin_cases i <;> grind
  have eH v : hdist o (pos n v) < 1 / 4 ↔ (⌊(o 0 - 1 / 4) * 2 ^ n⌋ < v 0 ∧
      v 0 < ⌈(o 0 + 1 / 4) * 2 ^ n⌉) ∧
        ⌊(o 1 - 1 / 4) * 2 ^ n⌋ < v 1 ∧ v 1 < ⌈(o 1 + 1 / 4) * 2 ^ n⌉ := by
    simp only [hdist, ← lt_pos, ← pos_lt, max_lt_iff, abs_lt]
    grind
  obtain ⟨k, v⟩ := q
  simp only [cupB, eA, eB, eH, add_ev]
  fin_cases k <;> grind

/-- The two crossing cochains have product one on the surface round the inner component. -/
private theorem omega_ab {p : ℕ} [Fact p.Prime] (R : Region p) : ∃ n₀, ∀ n ≥ n₀,
    ∀ (A : Type) [CommRing A] (α β : Fin 3 → Pt → A),
    (∀ i v, v ∈ Sn (R.N \ R.I) n → α i v = cocA A R.o (pos n v) (pos n (v + ev i))) →
    (∀ i v, v ∈ Sn (R.N \ R.I) n → β i v = cocB A R.o (pos n v) (pos n (v + ev i))) →
      omega A (Sn (R.N \ R.I) n) (innR R.I n) β α = 1 := by
  obtain ⟨n₁, h₁⟩ := two_components R
  obtain ⟨n₂, h₂⟩ := exists_scale 7 R.δ_pos
  obtain ⟨n₃, h₃⟩ := exists_scale 1 (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨n₁ + n₂ + n₃, fun n hn A _ α β hα hβ => ?_⟩
  have h1 := (h₁ n (by omega)).1
  have h2 := h₂ n (by omega)
  have h3 := h₃ n (by omega)
  clear h₁ h₂ h₃
  set S := Sn (R.N \ R.I) n
  set I := indI A S (innR R.I n)
  set o := R.o
  have hF q : jumpB I q * cupB β α q = jumpB I q *
      cupB (fun i v => cocB A o (pos n v) (pos n (v + ev i)))
        (fun i v => cocA A o (pos n v) (pos n (v + ev i))) q := by
    by_cases h : BdryEdge S (q.2 + ev (q.1 + 1) + ev (q.1 + 2)) q.1
    · simp only [jumpB, I, indI_edge h1 h, sub_self, zero_mul]
    · obtain ⟨m0, m1, m2, -⟩ := mem_of_not_edge q.1 q.2 h
      rw [cupB, hβ _ _ m0, hβ _ _ m0, hα _ _ m1, hα _ _ m2]; rfl
  refine (finsum_congr fun q => (hF q).trans (congrArg _ (cupB_pos A o h3 q))).trans ?_
  set a := ⌊o 0 * 2 ^ n⌋ + 1
  set b := ⌈(o 0 + 1 / 4) * 2 ^ n⌉
  set K₁ := ⌈o 1 * 2 ^ n⌉
  set K₂ := ⌈o 2 * 2 ^ n⌉
  have hab : a ≤ b := Int.floor_lt_ceil_of_lt (by gcongr; linarith)
  -- the end points
  have e1 (w : Pt) (c : E3) (h : ∀ i, |w i - c i * 2 ^ n| ≤ 1) : dist (pos n w) c ≤ 2 / 2 ^ n := by
    simpa using pos_dist_le zero_le_one h
  have c1 (x : ℝ) : |⌈x * 2 ^ n⌉ - x * 2 ^ n| ≤ 1 := by
    have := Int.ceil_lt_add_one (x * 2 ^ n)
    have := Int.le_ceil (x * 2 ^ n)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have r1 : I ![b, K₁, K₂] = 1 := by
    have hI : pos n ![b, K₁, K₂] ∈ R.I := by
      refine R.core_sub (WithLp.toLp 2 ![o 0 + 1 / 4, o 1, o 2]) (by simp [hdist, o]) rfl ?_
      refine Metric.mem_ball.2 (lt_of_le_of_lt ((e1 _ _ fun i => ?_).trans ?_) h2)
      swap; · gcongr; norm_num
      fin_cases i <;> exact c1 _
    have hb := Metric.mem_ball_self (x := pos n ![b, K₁, K₂]) (show 0 < 3 / 2 ^ n by positivity)
    have hc := LCov.corner_self ![b, K₁, K₂]
    exact ite_eq_left ⟨⟨_, hc, fun h => (h hb).2 hI⟩, _, hc, _, hb, hI⟩
  have r2 : I ![a, K₁, K₂] = 0 := by
    refine ite_eq_right ?_
    rintro ⟨-, v, hv, z, hz, hzI⟩
    refine R.axis_sub o (by simp [hdist, o]) ?_ (R.I_sub hzI)
    have h4 : dist (pos n ![a, K₁, K₂]) o ≤ 2 / 2 ^ n := e1 _ _ fun i => by
      fin_cases i
      · have := Int.lt_floor_add_one (o 0 * 2 ^ n)
        have := Int.floor_le (o 0 * 2 ^ n)
        exact abs_le.2 ⟨by simp [a]; linarith, by simp [a]; linarith⟩
      · exact c1 _
      · exact c1 _
    have h5 := pos_dist_pos n (v := v) (w := ![a, K₁, K₂]) fun i => by
      have := hv i; rw [abs_le]; omega
    have := dist_triangle4 z (pos n v) (pos n ![a, K₁, K₂]) o
    have := Metric.mem_ball.1 hz
    have : (7 : ℝ) / 2 ^ n = 3 / 2 ^ n + 2 / 2 ^ n + 2 / 2 ^ n := by ring
    exact Metric.mem_ball.2 (by linarith)
  -- the sum over the row
  obtain ⟨N, hN⟩ := Int.le.dest hab
  let ι (m : ℕ) : Fin 3 × Pt := (0, ![a + m, K₁ - 1, K₂ - 1])
  have hι : Function.Injective ι := fun x y h => by
    simpa [ι] using congrFun (congrArg Prod.snd h) 0
  rw [finsum_eq_sum_of_support_subset (s := (Finset.range N).image ι) _ fun q hq => ?_,
    Finset.sum_image hι.injOn]
  · refine Eq.trans (Finset.sum_congr rfl fun m hm => ?_)
      ((Finset.sum_range_sub (fun m : ℕ => I ![a + m, K₁, K₂]) N).trans (by simp [hN, r1, r2]))
    have := Finset.mem_range.1 hm
    have e1 : (ι m).2 + ev ((ι m).1 + 1) + ev ((ι m).1 + 2) = ![a + m, K₁, K₂] := by
      funext i; rw [add_ev, add_ev]; fin_cases i <;> simp [ι]
    have e2 : ![a + m, K₁, K₂] + ev (ι m).1 = ![a + (m + 1 : ℕ), K₁, K₂] := by
      funext i; rw [add_ev]; fin_cases i <;> simp [ι, add_assoc]
    rw [ite_eq_left ⟨rfl, ⟨by simp [ι], by simp [ι]; omega⟩, rfl, rfl⟩, mul_one]
    simp only [jumpB, e1, e2]
  · have hq := right_ne_zero_of_mul (Function.mem_support.1 hq)
    obtain ⟨h1, h2, h3, h4⟩ := by_contra fun hc => hq (ite_eq_right hc)
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(q.2 0 - a).toNat, by simp; omega, ?_⟩)
    refine Prod.ext h1.symm (funext fun i => ?_)
    fin_cases i <;> simp [ι] <;> omega

open LCov (Corner Bdry BdryEdge)

/-- The change of a cocycle under a map. -/
private theorem IsAS.twist {A : Type} [AddCommGroup A] {N : Set E3} {c : E3 → E3 → A}
    (hc : IsAS N c)
    {φ : E3 → E3} (hφ : ContinuousOn φ N) (hm : Set.MapsTo φ N N) :
    IsAS N fun u v => c (φ u) (φ v) - c u v := fun u hu => by
  obtain ⟨r, hr, h⟩ := hc u hu
  obtain ⟨r', hr', h'⟩ := hc _ (hm hu)
  obtain ⟨d, hd, h3⟩ := Metric.continuousWithinAt_iff.1 (hφ u hu) r' hr'
  refine ⟨min r d, lt_min hr hd, fun v₁ h₁ v₂ h₂ v₃ h₃ => ?_⟩
  have g1 {v} (hv : v ∈ Metric.ball u (min r d) ∩ N) : v ∈ Metric.ball u r ∩ N :=
    ⟨Metric.ball_subset_ball (min_le_left _ _) hv.1, hv.2⟩
  have g2 {v} (hv : v ∈ Metric.ball u (min r d) ∩ N) : φ v ∈ Metric.ball (φ u) r' ∩ N :=
    ⟨h3 hv.2 (Metric.ball_subset_ball (min_le_right _ _) hv.1), hm hv.2⟩
  dsimp only
  rw [sub_add_sub_comm, h' _ (g2 h₁) _ (g2 h₂) _ (g2 h₃), h _ (g1 h₁) _ (g1 h₂) _ (g1 h₃)]

/-- A uniform radius of additivity on a compact set. -/
private theorem IsAS.uniform {A : Type} [AddCommGroup A] {N I : Set E3} {c : E3 → E3 → A}
    (hc : IsAS N c)
    (hN : IsOpen N) (hI : IsCompact I) (hIN : I ⊆ N) : ∃ ρ > 0, ∀ e ∈ I, Metric.ball e ρ ⊆ N ∧
      ∀ v₁ ∈ Metric.ball e ρ, ∀ v₂ ∈ Metric.ball e ρ, ∀ v₃ ∈ Metric.ball e ρ,
        c v₁ v₂ + c v₂ v₃ = c v₁ v₃ := by
  choose! r hr h using hc
  obtain ⟨ρ, hρ, h'⟩ := lebesgue_number_lemma_of_metric hI
    (c := fun u : I => Metric.ball u.1 (r u) ∩ N) (fun u => Metric.isOpen_ball.inter hN) fun u hu =>
      Set.mem_iUnion.2 ⟨⟨u, hu⟩, Metric.mem_ball_self (hr u (hIN hu)), hIN hu⟩
  refine ⟨ρ, hρ, fun e he => ?_⟩
  obtain ⟨u, hu⟩ := h' e he
  exact ⟨fun v hv => (hu hv).2, fun v₁ h₁ v₂ h₂ v₃ h₃ =>
    h u (hIN u.2) v₁ (hu h₁) v₂ (hu h₂) v₃ (hu h₃)⟩

private theorem Region.act₁ {p : ℕ} [Fact p.Prime] (R : Region p) : ContinuousOn (R.act 1) R.N :=
  R.cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hu => ⟨trivial, hu⟩

/-- The class of `x ∘ act 1 - x` is not exact round the inner component at fine scales. -/
private theorem not_exact {p : ℕ} [Fact p.Prime] (R : Region p) : ∃ n₀, ∀ n ≥ n₀,
    ∀ ζ : Fin 3 → Pt → ZMod p, (∀ i v (O : Set E3), Convex ℝ O → O ⊆ R.N →
        (∀ v₁ ∈ O, ∀ v₂ ∈ O, ∀ v₃ ∈ O,
          (R.x (R.act 1 v₁) (R.act 1 v₂) - R.x v₁ v₂) +
            (R.x (R.act 1 v₂) (R.act 1 v₃) - R.x v₂ v₃) =
          R.x (R.act 1 v₁) (R.act 1 v₃) - R.x v₁ v₃) → pos n v ∈ O → pos n (v + ev i) ∈ O →
        ζ i v = R.x (R.act 1 (pos n v)) (R.act 1 (pos n (v + ev i))) -
          R.x (pos n v) (pos n (v + ev i))) →
    ¬ ∃ h : Pt → Pt → ZMod p,
      (∀ i v w, Bdry (Sn (R.N \ R.I) n) w → innR R.I n w → Corner v w → Corner (v + ev i) w →
        ζ i v = h (v + ev i) w - h v w) ∧
      ∀ v w j, BdryEdge (Sn (R.N \ R.I) n) w j → innR R.I n w → Corner v w →
        Corner v (w + ev j) → h v w = h v (w + ev j) := by
  obtain ⟨ρ, hρ, hball⟩ :=
    (R.x_as.twist R.act₁ (R.maps 1)).uniform R.N_open R.I_compact R.I_sub
  obtain ⟨n₀, hn₀⟩ := exists_scale 2 hρ
  refine ⟨n₀, fun n hn ζ hζ ⟨h, h1, h2⟩ => R.x_moved ?_⟩
  set z : E3 → E3 → ZMod p := fun a b => R.x (R.act 1 a) (R.act 1 b) - R.x a b
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨fun e => h (rnd n e) (rnd n e) + z (pos n (rnd n e)) e, fun u hu =>
    ⟨1 / 4 / 2 ^ n, by positivity, fun e he e' he' => ?_⟩⟩
  obtain ⟨hbN, hbz⟩ := hball u hu
  -- the common corner
  let w : Pt := fun i => max (rnd n e i) (rnd n e' i)
  have hw (v : Pt) (hv : ∀ i, v i ∈ Set.uIcc (rnd n e i) (rnd n e' i)) :
      Corner v w ∧ pos n v ∈ Metric.ball u ρ := by
    have key {e} (he : e ∈ Metric.ball u (1 / 4 / 2 ^ n) ∩ R.I) (i) :
        |rnd n e i - u i * 2 ^ n| ≤ 3 / 4 := by
      have a := abs_sub_round (e i * 2 ^ n)
      have b := (coord_dist_le e u i).trans (Metric.mem_ball.1 he.1).le
      rw [le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, sub_mul] at b
      rw [abs_le] at *
      simp only [rnd]
      constructor <;> linarith
    refine ⟨fun i => ?_, Metric.mem_ball.2 ((pos_dist_le (m := 3 / 4) (by norm_num)
      fun i => ?_).trans_lt (lt_of_le_of_lt (by gcongr; norm_num) (hn₀ n hn)))⟩ <;>
      have a := abs_le.1 (key he i) <;> have b := abs_le.1 (key he' i)
    · have c : (rnd n e i : ℝ) < rnd n e' i + 2 := by linarith
      have d : (rnd n e' i : ℝ) < rnd n e i + 2 := by linarith
      norm_cast at c d
      have := Set.mem_uIcc.1 (hv i)
      simp only [w]; omega
    · rcases Set.mem_uIcc.1 (hv i) with ⟨c, d⟩ | ⟨c, d⟩ <;> rw [← Int.cast_le (R := ℝ)] at c d <;>
        exact abs_le.2 ⟨by linarith, by linarith⟩
  have hin {e} (he : e ∈ R.I) : e ∈ Metric.ball (pos n (rnd n e)) (3 / 2 ^ n) := by
    refine Metric.mem_ball'.2 ((dist_pos_rnd n e).trans_lt (by gcongr; norm_num))
  have hS {e} (he : e ∈ R.I) : rnd n e ∉ Sn (R.N \ R.I) n := fun hS => (hS (hin he)).2 he
  have hinn {e} (he : e ∈ R.I) {w} (hw : Corner (rnd n e) w) : innR R.I n w :=
    ⟨_, hw, e, hin he, he⟩
  -- the value does not depend on the corner
  have hcor {e} (he : e ∈ R.I) {w} (hw : Corner (rnd n e) w) :
      h (rnd n e) (rnd n e) = h (rnd n e) w := by
    have hc {u : Pt} (hu : ∀ i, u i ∈ Set.uIcc (rnd n e i) (w i)) : Corner (rnd n e) u :=
      fun i => by have := Set.mem_uIcc.1 (hu i); have := hw i; omega
    exact edge_const _ _ _ fun u k h h' =>
      h2 _ u k ⟨_, hc h, hc h', hS he⟩ (hinn he (hc h)) (hc h) (hc h')
  have a := hw _ fun i => Set.left_mem_uIcc
  have a' := hw _ fun i => Set.right_mem_uIcc
  have key := edge_const (fun v => h v w - z u (pos n v)) (rnd n e) (rnd n e') fun v i hv hv' => by
    have b := hw _ hv
    have b' := hw _ hv'
    have := hbz _ (Metric.mem_ball_self hρ) _ b.2 _ b'.2
    have c := h1 i v w ⟨_, a.1, hS he.2⟩ (hinn he.2 a.1) b.1 b'.1
    rw [hζ i v _ (convex_ball u ρ) hbN hbz b.2 b'.2] at c
    linear_combination c - this
  have hu {e} (he : e ∈ Metric.ball u (1 / 4 / 2 ^ n) ∩ R.I) : e ∈ Metric.ball u ρ :=
    Metric.ball_subset_ball (le_of_lt (lt_of_le_of_lt (by gcongr; norm_num) (hn₀ n hn))) he.1
  have b := hbz _ (Metric.mem_ball_self hρ) _ a.2 _ (hu he)
  have b' := hbz _ (Metric.mem_ball_self hρ) _ a'.2 _ (hu he')
  have c := hbz _ (Metric.mem_ball_self hρ) _ (hu he) _ (hu he')
  dsimp only
  rw [hcor he.2 a.1, hcor he'.2 a'.1]
  linear_combination c - b' + b + key

section

open Set Filter Topology Metric

variable {A : Type} [AddCommGroup A] {U W C : Set E3} {c : E3 → E3 → A} {g g' : E3 → A}

/-- `g` is a primitive of `c` on `C`. -/
private def IsPrimOn (c : E3 → E3 → A) (C : Set E3) (g : E3 → A) : Prop :=
  ∀ u ∈ C, ∃ O ∈ 𝓝[C] u, ∀ v ∈ O, ∀ w ∈ O, c v w = g w - g v

/-- A cocycle has a primitive on each convex set. -/
private theorem exists_primOn (hc : IsAS W c) (hC : Convex ℝ C) (hCW : C ⊆ W)
    : ∃ g, IsPrimOn c C g := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun u hu ↦ hu.elim⟩
  have := hC.contractibleSpace hne
  have := hC.locallyPathConnectedSpace
  obtain ⟨f, hf⟩ := exists_prim (X := C) (c := fun u v ↦ c u v) fun x ↦ by
    obtain ⟨r, hr, h⟩ := hc x (hCW x.2)
    exact ⟨_, continuous_subtype_val.continuousAt (ball_mem_nhds _ hr), fun u hu v hv w hw ↦
      h _ ⟨hu, hCW u.2⟩ _ ⟨hv, hCW v.2⟩ _ ⟨hw, hCW w.2⟩⟩
  refine ⟨fun v ↦ if h : v ∈ C then f ⟨v, h⟩ else 0, fun u hu ↦ ?_⟩
  obtain ⟨O, hO, h⟩ := hf ⟨u, hu⟩
  refine ⟨Subtype.val '' O, nhdsWithin_eq_map_subtype_coe hu ▸ image_mem_map hO, ?_⟩
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
  simpa using h v hv w hw

private theorem IsPrimOn.unique (hC : Convex ℝ C) (h : IsPrimOn c C g) (h' : IsPrimOn c C g')
    {u v : E3}
    (hu : u ∈ C) (hv : v ∈ C) : g v - g u = g' v - g' u := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  rw [sub_eq_sub_iff_sub_eq_sub]
  refine hC.isPreconnected.constant (f := fun x ↦ g x - g' x) (fun x hx ↦ ?_) hv hu
  obtain ⟨O, hO, h⟩ := h x hx
  obtain ⟨O', hO', h'⟩ := h' x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hO, hO'] with y hy hy'
  rw [← sub_eq_sub_iff_sub_eq_sub, ← neg_sub, ← neg_sub (g' y),
    ← h x (mem_of_mem_nhdsWithin hx hO) y hy, ← h' x (mem_of_mem_nhdsWithin hx hO') y hy']

/-- The integral along straight segments, computed by any primitive on a convex set. -/
private theorem exists_segJ (hc : IsAS W c) : ∃ J : E3 → E3 → A, ∀ C : Set E3, Convex ℝ C → C ⊆ W →
    ∀ g, IsPrimOn c C g → ∀ u ∈ C, ∀ v ∈ C, J u v = g v - g u := by
  classical
  choose G hG using fun u v (h : segment ℝ u v ⊆ W) ↦ exists_primOn hc (convex_segment u v) h
  refine ⟨fun u v ↦ if h : segment ℝ u v ⊆ W then G u v h v - G u v h u else 0,
    fun C hC hCW g hg u hu v hv ↦ ?_⟩
  have hs := hC.segment_subset hu hv
  exact (dite_eq_left (hs.trans hCW)).trans ((hG u v _).unique (convex_segment u v)
    (fun x hx ↦ (hg x (hs hx)).imp fun O h ↦ ⟨nhdsWithin_mono _ hs h.1, h.2⟩)
    (left_mem_segment ℝ u v) (right_mem_segment ℝ u v))

/-- Transport to points of a ball inside `U`. -/
private theorem pt_tr_ball (S : PathSys U) {q : S.P} {ε : ℝ} (h : ball (S.pt q) ε ⊆ U) {u : E3}
    (hu : u ∈ ball (S.pt q) ε) : segment ℝ (S.pt q) u ⊆ U :=
  ((convex_ball _ _).segment_subset (mem_ball_self (pos_of_mem_ball hu)) hu).trans h

/-- `c` has a primitive on the cover; its increments along segments are the integrals of `c`, and
its increments under the group are given by a homomorphism. -/
private theorem exists_cover_prim (S : PathSys U) (hU : IsOpen U) (hUW : U ⊆ W) (hc : IsAS W c)
    {J : E3 → E3 → A} (hJ : ∀ C : Set E3, Convex ℝ C → C ⊆ W → ∀ g, IsPrimOn c C g →
      ∀ u ∈ C, ∀ v ∈ C, J u v = g v - g u) :
    ∃ (f : S.P → A) (χ : S.Γ → A),
      (∀ q u, segment ℝ (S.pt q) u ⊆ U → f (S.tr q u) - f q = J (S.pt q) u) ∧
      (∀ g h, χ (g * h) = χ g + χ h) ∧ ∀ g q, f (S.ρ g q) = χ g + f q := by
  obtain ⟨f, hf⟩ := S.H1 A (fun q q' ↦ c (S.pt q) (S.pt q')) fun q ↦ by
    obtain ⟨r, hr, h⟩ := hc _ (hUW (S.pt_mem q))
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
      (inter_mem (hU.mem_nhds (S.pt_mem q)) (ball_mem_nhds _ hr))
    have hb' := hb.trans inter_subset_left
    refine ⟨ε, hε, hb', fun u hu v hv w hw ↦ ?_⟩
    rw [S.pt_tr q _ (pt_tr_ball S hb' hu), S.pt_tr q _ (pt_tr_ball S hb' hv),
      S.pt_tr q _ (pt_tr_ball S hb' hw)]
    exact h _ ⟨(hb hu).2, hUW (hb' hu)⟩ _ ⟨(hb hv).2, hUW (hb' hv)⟩ _ ⟨(hb hw).2, hUW (hb' hw)⟩
  have hf : ∀ q u, segment ℝ (S.pt q) u ⊆ U → f (S.tr q u) - f q = J (S.pt q) u := by
    intro q u hs
    have hq := left_mem_segment ℝ (S.pt q) u
    have hc := convex_segment (S.pt q) u (𝕜 := ℝ)
    have hs' : ∀ x ∈ segment ℝ (S.pt q) u, segment ℝ (S.pt q) x ⊆ U := fun x hx ↦
      (hc.segment_subset hq hx).trans hs
    rw [hJ _ hc (hs.trans hUW) (fun x ↦ f (S.tr q x)) (fun x hx ↦ ?_) _ hq _
      (right_mem_segment ℝ _ _), S.tr_self]
    obtain ⟨ε, hε, h⟩ := hf (S.tr q x)
    rw [S.pt_tr q x (hs' x hx)] at h
    refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds x hε), fun v hv w hw ↦ ?_⟩
    have := h v hv.2 w hw.2
    have ht : ∀ v ∈ segment ℝ (S.pt q) u, S.tr (S.tr q x) v = S.tr q v := fun v hv ↦ S.tr_tr q x v
      ((convexHull_min (by rintro z (rfl | rfl | rfl); exacts [hq, hx, hv]) hc).trans hs)
    rwa [ht v hv.1, ht w hw.1, S.pt_tr q v (hs' v hv.1), S.pt_tr q w (hs' w hw.1)] at this
  rcases isEmpty_or_nonempty S.P with hP | ⟨⟨q₀⟩⟩
  · exact ⟨f, 0, hf, fun _ _ ↦ (add_zero _).symm, fun _ q ↦ hP.elim q⟩
  have h : ∀ g q, f (S.ρ g q) = (f (S.ρ g q₀) - f q₀) + f q := by
    intro g q
    rw [← sub_eq_iff_eq_add]
    refine S.conn A (fun q ↦ f (S.ρ g q) - f q) (fun q ↦ ?_) q q₀
    obtain ⟨ε, hε, hb⟩ := isOpen_iff.1 hU _ (S.pt_mem q)
    refine ⟨ε, hε, fun u hu ↦ ?_⟩
    have hs := pt_tr_ball S hb hu
    have h2 := hf (S.ρ g q) u (by rwa [S.pt_ρ])
    rwa [S.pt_ρ, S.tr_ρ g q u hs, ← hf q u hs, sub_eq_sub_iff_sub_eq_sub] at h2
  refine ⟨f, fun g ↦ f (S.ρ g q₀) - f q₀, hf, fun g g' ↦ ?_, h⟩
  simp only [map_mul, Equiv.Perm.mul_apply]
  rw [h g (S.ρ g' q₀)]
  abel

/-- **Classes from cocycles.** A cocycle on an open `W ⊇ U` gives a homomorphism, represented on
every lattice cover by an edge cochain that is closed on squares in `W` and equal to `c` where `c`
is additive. -/
private theorem exists_rep {U W : Set E3} (S : PathSys U) (K : Subgroup S.Γ) [K.Normal] {A : Type}
    [CommRing A] (hK : ∀ χ : K →* Multiplicative A, χ = 1) (hU : IsOpen U) (_ : IsOpen W)
    (hUW : U ⊆ W) (c : E3 → E3 → A) (hc : IsAS W c) :
    ∃ χ : S.Γ ⧸ K → A, Rep S K c χ ∧ ∃ α : ℕ → Fin 3 → Pt → A,
      (∀ n, IsBase (S.covOf K n) χ (α n)) ∧
      (∀ n i j v, i ≠ j → convexHull ℝ
          {pos n v, pos n (v + ev i), pos n (v + ev j), pos n (v + ev i + ev j)} ⊆ W →
        α n i v + α n j (v + ev i) = α n j v + α n i (v + ev j)) ∧
      ∀ n i v (O : Set E3), Convex ℝ O → O ⊆ W →
        (∀ v₁ ∈ O, ∀ v₂ ∈ O, ∀ v₃ ∈ O, c v₁ v₂ + c v₂ v₃ = c v₁ v₃) →
        pos n v ∈ O → pos n (v + ev i) ∈ O → α n i v = c (pos n v) (pos n (v + ev i)) := by
  obtain ⟨J, hJ⟩ := exists_segJ hc
  obtain ⟨f, χ, hf, hmul, hχ⟩ := exists_cover_prim S hU hUW hc hJ
  let ψ : S.Γ →* Multiplicative A := MonoidHom.mk' (fun g ↦ .ofAdd (χ g)) fun a b ↦ by
    rw [hmul, ofAdd_add]
  have hψ : K ≤ ψ.ker := fun g hg ↦ MonoidHom.mem_ker.2
    (DFunLike.congr_fun (hK (ψ.comp K.subtype)) ⟨g, hg⟩)
  have hJc : ∀ O : Set E3, Convex ℝ O → O ⊆ W →
      (∀ v₁ ∈ O, ∀ v₂ ∈ O, ∀ v₃ ∈ O, c v₁ v₂ + c v₂ v₃ = c v₁ v₃) →
        ∀ u ∈ O, ∀ v ∈ O, J u v = c u v := fun O hO hOW h u hu v hv ↦ by
    rw [hJ O hO hOW (c u) (fun x _ ↦ ⟨O, self_mem_nhdsWithin, fun v hv w hw ↦
      eq_sub_of_add_eq' (h u hu v hv w hw)⟩) u hu v hv, sub_eq_self]
    simpa using h u hu u hu u hu
  refine ⟨fun x ↦ (QuotientGroup.lift K ψ hψ x).toAdd,
    ⟨fun g h ↦ by simp only [map_mul, toAdd_mul], f, hχ, fun q ↦ ?_⟩,
    fun n i v ↦ J (pos n v) (pos n (v + ev i)), fun n ↦ ?_, fun n i j v _ hs ↦ ?_,
    fun n i v O hO hOW hadd h1 h2 ↦ hJc O hO hOW hadd _ h1 _ h2⟩
  · obtain ⟨r, hr, h⟩ := hc _ (hUW (S.pt_mem q))
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
      (inter_mem (hU.mem_nhds (S.pt_mem q)) (ball_mem_nhds _ hr))
    have hin : ∀ v ∈ ball (S.pt q) ε, v ∈ ball (S.pt q) r ∩ W := fun v hv ↦
      ⟨(hb hv).2, hUW (hb hv).1⟩
    refine ⟨ε, hε, fun u hu ↦ ?_⟩
    rw [hf q u (pt_tr_ball S (hb.trans inter_subset_left) hu)]
    exact hJc _ (convex_ball _ _) (fun v hv ↦ (hin v hv).2) (fun a ha b hb d hd ↦
      h a (hin a ha) b (hin b hb) d (hin d hd)) _ (mem_ball_self hε) u hu
  · refine ⟨Quotient.lift (fun q : S.Vx n ↦ f q.1) ?_, ?_, ?_⟩
    · rintro q q' ⟨g, hg, h⟩
      have : χ g = 0 := MonoidHom.mem_ker.1 (hψ hg)
      change f q.1 = f q'.1
      rw [← h, hχ, this, zero_add]
    · intro g x
      induction g using QuotientGroup.induction_on
      induction x using Quotient.inductionOn
      exact hχ _ _
    · rintro i x y ⟨q, q', rfl, rfl, hv, ht⟩
      change J (pos n (S.vert n q)) (pos n (S.vert n q + ev i)) = f q'.1 - f q.1
      have h1 : S.pt q.1 = pos n (S.vert n q) := q.2.choose_spec.2
      have h2 : S.pt q'.1 = pos n (S.vert n q') := q'.2.choose_spec.2
      have h3 : ball (pos n (S.vert n q)) (3 / 2 ^ n) ⊆ U := q.2.choose_spec.1
      rw [← hv, ← h1, ← h2, ← hf q.1 _ (pt_tr_ball S (h1 ▸ h3) ?_), ← ht]
      rw [h1, h2, hv]
      exact pos_near (ev_near _ i)
  · obtain ⟨g, hg⟩ := exists_primOn hc (convex_convexHull ℝ _) hs
    have h := fun a ha b hb ↦ hJ _ (convex_convexHull ℝ _) hs g hg a (subset_convexHull ℝ _ ha) b
      (subset_convexHull ℝ _ hb)
    simp [h, add_right_comm v (ev j)]

/-- The class of `c ∘ φ - c`. -/
private theorem rep_twist {U : Set E3} (S : PathSys U) (K : Subgroup S.Γ) [K.Normal] {A : Type}
    [AddCommGroup A] (hU : IsOpen U) (hne : U.Nonempty) (c : E3 → E3 → A) (χ χ' : S.Γ ⧸ K → A)
    (hχ : Rep S K c χ) (φ : E3 → E3) (hφ : ContinuousOn φ U) (_ : Set.MapsTo φ U U)
    (hχ' : Rep S K (fun u v => c (φ u) (φ v) - c u v) χ') (T : MulAut S.Γ) (Φ : S.P → S.P)
    (h1 : ∀ q, S.pt (Φ q) = φ (S.pt q)) (h2 : ∀ g q, Φ (S.ρ g q) = S.ρ (T g) (Φ q))
    (h3 : ∀ q, ∃ ε > 0, ∀ u ∈ Metric.ball (S.pt q) ε, Φ (S.tr q u) = S.tr (Φ q) (φ u)) :
    ∀ g : S.Γ, χ' (QuotientGroup.mk g) = χ (QuotientGroup.mk (T g)) - χ (QuotientGroup.mk g) := by
  obtain ⟨-, f, hf, hloc⟩ := hχ
  obtain ⟨-, f', hf', hloc'⟩ := hχ'
  have hconst := S.conn A (fun q ↦ f' q - (f (Φ q) - f q)) fun q ↦ by
    simp only [← eventually_nhds_iff_ball] at *
    filter_upwards [h3 q, hloc q, hloc' q, (hφ.continuousAt (hU.mem_nhds (S.pt_mem q))).eventually
      (h1 q ▸ hloc (Φ q))] with u e1 e2 e3 e4
    rw [e1, sub_eq_iff_eq_add.1 e2, sub_eq_iff_eq_add.1 e3, sub_eq_iff_eq_add.1 e4]
    abel
  obtain ⟨u, hu⟩ := hne
  obtain ⟨q, -⟩ := S.pt_surj u hu
  intro g
  have h := hconst (S.ρ g q) q
  simp only [h2, hf, hf'] at h
  linear_combination (norm := abel) h

/-- A class that extends over the segments swept by the action is invariant. -/
private theorem rep_invariant {U W : Set E3} (S : PathSys U) (K : Subgroup S.Γ) [K.Normal]
    {A : Type}
    [AddCommGroup A] (hU : IsOpen U) (hne : U.Nonempty) (hW : IsOpen W) (_ : U ⊆ W)
    (c : E3 → E3 → A) (hc : IsAS W c) (χ : S.Γ ⧸ K → A) (hχ : Rep S K c χ) (φ : E3 → E3)
    (hφ : ContinuousOn φ U) (hφU : Set.MapsTo φ U U) (hseg : ∀ u ∈ U, segment ℝ u (φ u) ⊆ W)
    (T : MulAut S.Γ) (Φ : S.P → S.P) (h1 : ∀ q, S.pt (Φ q) = φ (S.pt q))
    (h2 : ∀ g q, Φ (S.ρ g q) = S.ρ (T g) (Φ q))
    (h3 : ∀ q, ∃ ε > 0, ∀ u ∈ Metric.ball (S.pt q) ε, Φ (S.tr q u) = S.tr (Φ q) (φ u)) :
    ∀ g : S.Γ, χ (QuotientGroup.mk (T g)) = χ (QuotientGroup.mk g) := by
  obtain ⟨J, hJ⟩ := exists_segJ hc
  refine fun g ↦ (sub_eq_zero.1 (rep_twist S K hU hne c χ 0 hχ φ hφ hφU
    ⟨fun _ _ ↦ (add_zero 0).symm, fun q ↦ J (S.pt q) (φ (S.pt q)), fun g q ↦ by simp [S.pt_ρ],
      fun q ↦ ?_⟩ T Φ h1 h2 h3 g).symm)
  have ha := S.pt_mem q
  obtain ⟨δ, hδ, hV⟩ := (convexHull_pair (𝕜 := ℝ) (S.pt q) (φ (S.pt q)) ▸
    (toFinite _).isCompact_convexHull ℝ).exists_thickening_subset_open hW (hseg _ ha)
  have hc' := (convex_segment (𝕜 := ℝ) (S.pt q) (φ (S.pt q))).thickening δ
  have ho := isOpen_thickening (δ := δ) (E := segment ℝ (S.pt q) (φ (S.pt q)))
  have hsub := self_subset_thickening hδ (segment ℝ (S.pt q) (φ (S.pt q)))
  have ha' := hsub (left_mem_segment ℝ _ _)
  have hb' := hsub (right_mem_segment ℝ _ _)
  obtain ⟨g, hg⟩ := exists_primOn hc hc' hV
  obtain ⟨O, hO, hgO⟩ := hg _ ha'
  obtain ⟨O', hO', hgO'⟩ := hg _ hb'
  rw [ho.nhdsWithin_eq ha'] at hO
  rw [ho.nhdsWithin_eq hb'] at hO'
  have hφ' := hφ.continuousAt (hU.mem_nhds ha)
  rw [← eventually_nhds_iff_ball]
  filter_upwards [hO, ho.mem_nhds ha', hφ' hO', hφ' (ho.mem_nhds hb'),
    eventually_nhds_iff_ball.2 ((isOpen_iff.1 hU _ ha).imp fun ε h ↦ ⟨h.1, fun u hu ↦
      S.pt_tr q u (pt_tr_ball S h.2 hu)⟩)] with u m1 m2 m3 m4 e
  rw [e, hJ _ hc' hV g hg u m2 _ m4, hJ _ hc' hV g hg _ ha' _ hb',
    hgO' _ (mem_of_mem_nhds hO') _ m3, hgO _ (mem_of_mem_nhds hO) _ m1]
  abel

end

section

open LCov (Corner Bdry BdryEdge)

namespace CovH2

/-! ### The scaled lattice -/

/-- The position of the corner `w` of cubes. -/
private noncomputable def cp (n : ℕ) (w : Pt)
    : E3 := WithLp.toLp 2 fun i => ((w i : ℝ) - 1 / 2) / 2 ^ n

/-- The closed cube with centre `pos n v`. -/
private noncomputable def Q (n : ℕ) (v : Pt) : Set E3 := Cb (pos n v) (1 / 2 / 2 ^ n)

/-- The least corner of a cube containing `u`; it names the half open cube containing `u`. -/
private noncomputable def mn (n : ℕ) (u : E3) : Pt := fun i => ⌊u i * 2 ^ n + 1 / 2⌋

/-- The nearest corner to `u`. -/
private noncomputable def wn (n : ℕ) (u : E3) : Pt := fun i => ⌊u i * 2 ^ n + 1⌋

variable {n : ℕ} {u a : E3} {v w v' w' : Pt}

private lemma mem_Q : u ∈ Q n v ↔ ∀ i, |u i * 2 ^ n - v i| ≤ 1 / 2 := by simp only
    [Q, cb_div, pos_mul]

private lemma cp_apply (w : Pt) (i : Fin 3) : cp n w i * 2 ^ n = w i - 1 / 2 :=
  div_mul_cancel₀ _ (by positivity)

private lemma mem_Q_mn (u : E3) : u ∈ Q n (mn n u) := mem_Q.2 fun i => by
  have h1 := Int.floor_le (u i * 2 ^ n + 1 / 2)
  have h2 := Int.lt_floor_add_one (u i * 2 ^ n + 1 / 2)
  rw [abs_le]; constructor <;> simp only [mn] <;> linarith

private lemma pos_mem_Q (h : pos n w ∈ Q n v) : v = w := by
  funext i
  have h1 := mem_Q.1 h i
  rw [pos_mul] at h1
  have h2 : |((w i - v i : ℤ) : ℝ)| < 1 := by push_cast; linarith
  have := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  omega

private lemma pos_Q (v : Pt) : pos n v ∈ Q n v := cb_self (by positivity)

private lemma corner_wn (h : u ∈ Q n v) (ha : dist a u < 1 / 6 / 2 ^ n)
    : Corner v (wn n a) := fun i => by
  have h1 := abs_le.1 (cb_div.1 (cb_of_dist ha.le) i)
  have h2 := abs_le.1 (mem_Q.1 h i)
  have h3 : v i ≤ wn n a i := Int.le_floor.2 (by linarith)
  have h4 : wn n a i < v i + 2 := Int.floor_lt.2 (by push_cast; linarith)
  omega

private lemma wn_cp (w : Pt) : wn n (cp n w) = w := by
  funext i; simp only [wn, cp_apply]; rw [Int.floor_eq_iff]; constructor <;> linarith

private lemma cp_mem_Q : cp n w ∈ Q n v ↔ Corner v w := mem_Q.trans <| forall_congr' fun i => by
  have e : (w i : ℝ) - 1 / 2 - v i = ((2 * (w i - v i) - 1 : ℤ) : ℝ) / 2 := by push_cast; ring
  rw [cp_apply, e, abs_div, abs_two, div_le_div_iff_of_pos_right two_pos, ← Int.cast_abs]
  norm_cast; rw [abs_le]; omega

private lemma mem_bl (h : u ∈ Q n v) (ha : dist a u < 1 / 6 / 2 ^ n) (hv : ∀ i, |v' i - v i| ≤ 1) :
    a ∈ Bl n v' := by
  have h1 : u ∈ Cb (pos n v') (3 / 2 / 2 ^ n) := cb_div.2 fun i => by
    have h1 := abs_le.1 (mem_Q.1 h i)
    have h2 := abs_le.1 (show |(v' i : ℝ) - v i| ≤ 1 by exact_mod_cast hv i)
    rw [pos_mul, abs_le]; constructor <;> linarith
  refine (dist_triangle a u _).trans_lt ((add_lt_add_of_lt_of_le ha (cb_dist h1)).trans ?_)
  have h0 : (0 : ℝ) < 1 / 2 ^ n := by positivity
  linarith [show (3 : ℝ) / 2 ^ n = 3 * (1 / 2 ^ n) by ring,
    show 1 / 6 / 2 ^ n + 7 / 4 * (3 / 2 / (2 : ℝ) ^ n) = 67 / 24 * (1 / 2 ^ n) by ring]

private lemma Q_bl (h : u ∈ Q n v) : u ∈ Bl n v := mem_bl h (by simp) (by simp)

private lemma Q_adj (h : u ∈ Q n v) (h' : u ∈ Q n v') (i : Fin 3) : |v i - v' i| ≤ 1 := by
  have h3 : |((v i - v' i : ℤ) : ℝ)| ≤ 1 := by
    have := abs_le.1 (mem_Q.1 h i); have := abs_le.1 (mem_Q.1 h' i)
    push_cast; rw [abs_le]; constructor <;> linarith
  exact_mod_cast h3

/-- Two cubes with a common point have a common corner. -/
private lemma common_corner (h : u ∈ Q n v) (h' : u ∈ Q n v') : ∃ w, Corner v w ∧ Corner v' w :=
  ⟨v ⊔ v', forall_and.1 fun i => by
    have := abs_le.1 (Q_adj h h' i); simp only [Pi.sup_apply]; omega⟩

private lemma Q_btw (h : u ∈ Q n v) (h' : u ∈ Q n v') (hw : Btw v v' w)
    : u ∈ Q n w := mem_Q.2 fun i => by
  have := abs_le.1 (Q_adj h h' i)
  have := hw i
  rcases (by omega : w i = v i ∨ w i = v' i) with e | e <;> rw [e]
  exacts [mem_Q.1 h i, mem_Q.1 h' i]

/-- A point near `u` has a common cube with `u`. -/
private lemma exists_Q (n : ℕ) (u : E3) : ∃ ε > 0, ∀ a ∈ Metric.ball u ε, ∃ v, a ∈ Q n v ∧
    u ∈ Q n v := by
  have key : ∀ t : ℝ, ∃ δ > 0, ∀ s, |s - t| ≤ δ → ∃ v : ℤ, |s - v| ≤ 1 / 2 ∧ |t - v| ≤ 1 / 2 := by
    intro t
    have h1 := Int.floor_le (t + 1 / 2)
    have h2 := Int.lt_floor_add_one (t + 1 / 2)
    have h3 := Int.le_ceil (t - 1 / 2)
    have h4 := Int.ceil_lt_add_one (t - 1 / 2)
    refine ⟨min (⌊t + 1 / 2⌋ + 1 - (t + 1 / 2)) (t + 1 / 2 - ⌈t - 1 / 2⌉),
      lt_min (by linarith) (by linarith), fun s hs => ?_⟩
    obtain ⟨a1, a2⟩ := le_min_iff.1 hs
    rw [abs_le] at a1 a2
    rcases le_total t s with h | h
    exacts [⟨⌊t + 1 / 2⌋, by simp only [abs_le]; constructor <;> constructor <;> linarith⟩,
      ⟨⌈t - 1 / 2⌉, by simp only [abs_le]; constructor <;> constructor <;> linarith⟩]
  choose δ hδ hk using fun i => key (u i * 2 ^ n)
  have h0 : 0 < min (δ 0) (min (δ 1) (δ 2)) := by simp [hδ]
  refine ⟨min (δ 0) (min (δ 1) (δ 2)) / 2 ^ n, by positivity, fun a ha => ?_⟩
  choose v hv using fun i => hk i _ ((cb_div.1 (cb_of_dist (Metric.mem_ball.1 ha).le) i).trans (by
    fin_cases i <;> simp))
  exact ⟨v, mem_Q.2 fun i => (hv i).1, mem_Q.2 fun i => (hv i).2⟩

/-! ### Functions on the corners of a cube -/

private lemma corner_btw (h : Corner v w) (h' : Corner v w') {t : Pt} (ht : Btw w w' t)
    : Corner v t :=
  fun i => by have := h i; have := h' i; have := ht i; omega

/-- Two functions with the same increments along the common edges of two boxes. -/
private lemma box_diff {A : Type} [AddCommGroup A] (F G : Pt → A) {b b' w w' : Pt} (h1 : Corner b w)
    (h2 : Corner b w') (h1' : Corner b' w) (h2' : Corner b' w') (h : ∀ u k, Corner b u →
      Corner b (u + ev k) → Corner b' u → Corner b' (u + ev k) →
        F (u + ev k) - F u = G (u + ev k) - G u) : F w' - F w = G w' - G w := by
  exact sub_eq_sub_iff_sub_eq_sub.1 (lat_const (fun w => F w - G w) fun k u a a' =>
    sub_eq_sub_iff_sub_eq_sub.1 (h u k (corner_btw h1 h2 a) (corner_btw h1 h2 a')
      (corner_btw h1' h2' a) (corner_btw h1' h2' a'))).symm

/-- An edge cochain closed on the faces of a box is a coboundary on that box. -/
private lemma box_prim {A : Type} [AddCommGroup A] (Z : Pt → Fin 3 → A) (m : Pt)
    (hZ : ∀ l w, Corner m w → Corner m (w + ev (l + 1)) → Corner m (w + ev (l + 2)) →
      Z w (l + 1) + Z (w + ev (l + 1)) (l + 2) = Z w (l + 2) + Z (w + ev (l + 2)) (l + 1)) :
    ∃ F : Pt → A, ∀ w k, Corner m w → Corner m (w + ev k) → F (w + ev k) - F w = Z w k := by
  have e : ∀ w, Corner m w ↔ w ∈ Set.Icc m (m + 1) := fun w => by
    simp only [Corner, Set.mem_Icc, Pi.le_def, ← forall_and, Pi.add_apply, Pi.one_apply]
    exact forall_congr' fun i => by omega
  obtain ⟨F, hF⟩ := lat_pot (lo := m) (hi := m + 1) (by simp) (fun k w => Z w k)
    fun i j v hij a b c _ => by
    obtain ⟨l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ : ∃ l, i = l + 1 ∧ j = l + 2 ∨ i = l + 2 ∧ j = l + 1 := by
      clear * - hij; revert i j; decide
    all_goals rw [← e] at a b c
    exacts [hZ l v a b c, (hZ l v a c b).symm]
  exact ⟨F, fun w k a b => (hF k w ((e _).1 a) ((e _).1 b)).symm⟩

/-! ### The edge cochain -/

section

open PathSys Relation

variable {U : Set E3} {S : PathSys U} {K : Subgroup S.Γ} [K.Normal] {p : ℕ} {q : S.P}
  {x y : (S.covOf K n).X} {t : E3} {g : S.Γ} {i k : Fin 3} {z : Fin 3 → (S.covOf K n).X → ZMod p}
  {F : (S.covOf K n).X → ZMod p}

local notation "Cv" => S.covOf K

private lemma at_mem (h : S.At K q v x) : v ∈ Sn U n := at_pr h ▸ (Cv n).pr_mem x

private lemma pb_zero (hv : v ∉ Sn U n) : pb F q v = 0 := by
  rw [pb, dite_eq_right]; exact fun ⟨x, hx⟩ => hv (at_mem hx)

private lemma pb_move (hq : S.pt q ∈ Bl n v) (ht : t ∈ Bl n v) (hg : g ∈ K) :
    pb F (S.ρ g (S.tr q t)) v = pb F q v := by
  by_cases hv : v ∈ Sn U n
  · obtain ⟨x, hx⟩ := at_ex K (bl_cx hv) hq (bl_self n v) hv
    rw [pb_eq _ hx, pb_eq _ (at_move (bl_cx hv) hq (bl_self n v) ht hg hx)]
  · rw [pb_zero hv, pb_zero hv]

private lemma prev_pb (hx : S.At K q v x) (hq : S.pt q ∈ Bl n (v - ev i)) :
    (Cv n).prev i F x = pb F q (v - ev i) := by
  by_cases hs : v - ev i ∈ Sn U n
  · obtain ⟨y, hy⟩ := at_ex K (bl_cx hs) hq (bl_self n _) hs
    have hN : (Cv n).N i y x := at_N (bl_cx hs) hq (bl_self n _) (pos_near (ev_near _ i)) hy
      (by rwa [sub_add_cancel])
    have h : ∃ y, (Cv n).N i y x := ⟨y, hN⟩
    rw [pb_eq _ hy, LCov.prev, dite_eq_left h,
      ((Cv n).N_ex' i x (by rwa [at_pr hx])).unique h.choose_spec hN]
  · rw [pb_zero hs, LCov.prev, dite_eq_right]
    exact fun ⟨y, hy⟩ => hs (by
      rw [← at_pr hx, (Cv n).N_pr _ _ _ hy, add_sub_cancel_right]; exact (Cv n).pr_mem y)

/-- The value of `z` on the primal edge from `w` to `w + eₖ` near the point `q`. -/
private noncomputable def Zq (z : Fin 3 → (Cv n).X → ZMod p) (q : S.P) (w : Pt) (k : Fin 3)
    : ZMod p :=
  pb (z k) q (w - ev (k + 1) - ev (k + 2))

/-- It vanishes on edges in the closed complement. -/
private lemma Zq_bdry (hz : (Cv n).IsChain₂ z) (h : BdryEdge (Sn U n) w k) : Zq z q w k = 0 := by
  rw [Zq, pb]
  split_ifs with h1
  swap
  · rfl
  by_contra h0
  obtain ⟨c, c0, c1, c2, c3, -⟩ := hz.2 k _ h0
  obtain ⟨v, v1, v2, hv⟩ := h
  have m := fun i j => (Cv n).pr_mem (c i j)
  have m1 := m 1 0
  have m2 := m 0 1
  have m3 := m 1 1
  have m0 := m 0 0
  rw [(Cv n).N_pr _ _ _ c3, (Cv n).N_pr _ _ _ c2] at m3
  rw [(Cv n).N_pr _ _ _ c1] at m1
  rw [(Cv n).N_pr _ _ _ c2] at m2
  rw [c0, at_pr h1.choose_spec] at m0 m1 m2 m3
  have e : ∀ u ∈ Sn U n, ¬ (u k = v k ∧ u (k + 1) = v (k + 1) ∧ u (k + 2) = v (k + 2)) :=
    fun u hu ⟨a, b, c⟩ => hv (by
      rwa [show v = u by fin_cases k <;> funext i <;> fin_cases i <;> simp_all])
  have t : ev k k = 1 ∧ ev (k + 1) k = 0 ∧ ev (k + 1) (k + 1) = 1 ∧ ev (k + 1) (k + 2) = 0 ∧
      ev (k + 2) k = 0 ∧ ev (k + 2) (k + 1) = 0 ∧ ev (k + 2) (k + 2) = 1 := by
    fin_cases k <;> simp [ev]
  have := v1 k; have := v2 k; have := v1 (k + 1); have := v1 (k + 2)
  have := e _ m0; have := e _ m1; have := e _ m2; have := e _ m3
  simp only [Pi.add_apply, Pi.sub_apply, t] at *
  omega

private lemma edge_near {m : Pt} (h1 : Corner m w) (h2 : Corner m (w + ev k)) (i : Fin 3) :
    |(w - ev (k + 1) - ev (k + 2)) i - m i| ≤ 1 := by
  have a1 := h1 i
  have a2 := h2 i
  rw [abs_le]
  fin_cases k <;> fin_cases i <;> simp [ev] at a1 a2 ⊢ <;> omega

/-- The edge cochain is closed on the faces of a cube containing `q`. -/
private lemma Zq_face (hz : (Cv n).IsChain₂ z) (hcl : (Cv n).Closed₂ z) {m : Pt}
    (hq : S.pt q ∈ Q n m) (l : Fin 3) (w : Pt) (h1 : Corner m w) (h2 : Corner m (w + ev (l + 1)))
    (h3 : Corner m (w + ev (l + 2))) :
    Zq z q w (l + 1) + Zq z q (w + ev (l + 1)) (l + 2) =
      Zq z q w (l + 2) + Zq z q (w + ev (l + 2)) (l + 1) := by
  by_cases hA : w - ev l ∈ Sn U n ∧ w ∈ Sn U n
  · obtain ⟨hx, hy⟩ := hA
    have nr : ∀ v, (∀ i, |v i - m i| ≤ 1) → S.pt q ∈ Bl n v := fun v hv => mem_bl hq (by simp) hv
    obtain ⟨e1, e2, e3, e4⟩ :
        l + 1 + 1 = l + 2 ∧ l + 1 + 2 = l ∧ l + 2 + 1 = l ∧ l + 2 + 2 = l + 1 := by
      clear * -; revert l; decide
    have n1 := nr _ (edge_near h1 h2)
    have n2 := nr _ (edge_near h1 h3)
    have n3 := nr (w - ev l) fun i => by
      have := edge_near h1 h2 i; have a2 := h2 i; have a3 := h3 i; have a1 := h1 i
      rw [abs_le]; simp only [Pi.add_apply, Pi.sub_apply, ev_apply] at *; grind
    obtain ⟨x, hx⟩ := at_ex K (bl_cx hx) n3 (bl_self n _) hx
    have n4 := nr w fun i => by have := h1 i; rw [abs_le]; omega
    obtain ⟨y, hy⟩ := at_ex K (bl_cx hy) n4 (bl_self n _) hy
    simp only [Zq, e1, e2, e3, e4, sub_right_comm w _ (ev l)] at n1 n2 ⊢
    have := hcl l x y (at_N (bl_cx (at_mem hx)) n3 (bl_self n _) (pos_near (ev_near _ l)) hx
      (by rwa [sub_add_cancel]))
    rw [prev_pb hx n2, prev_pb hx n1, ← pb_eq (z (l + 1)) hx, ← pb_eq (z (l + 2)) hx] at this
    rw [show w + ev (l + 1) - ev l - ev (l + 1) = w - ev l by abel,
      show w + ev (l + 2) - ev (l + 2) - ev l = w - ev l by abel]
    linear_combination this
  · obtain ⟨v, hv, hvw⟩ : ∃ v, v ∉ Sn U n ∧ (v = w - ev l ∨ v = w) := by grind
    have c0 : Corner v w ∧ Corner v (w + ev (l + 1)) ∧ Corner v (w + ev (l + 2)) ∧
        Corner v (w + ev (l + 1) + ev (l + 2)) ∧ Corner v (w + ev (l + 2) + ev (l + 1)) := by
      rcases hvw with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases l <;>
        fin_cases i <;> simp [ev]
    rw [Zq_bdry hz ⟨v, c0.1, c0.2.1, hv⟩, Zq_bdry hz ⟨v, c0.2.1, c0.2.2.2.1, hv⟩,
      Zq_bdry hz ⟨v, c0.1, c0.2.2.1, hv⟩, Zq_bdry hz ⟨v, c0.2.2.1, c0.2.2.2.2, hv⟩]

/-! ### The potential on the path system -/

/-- The edge cochain is integrated by a function `H` on the path system. -/
private lemma exists_H (hU : IsOpen U) (hK : ∀ χ : K →* Multiplicative (ZMod p), χ = 1)
    (hz : (Cv n).IsChain₂ z) (hcl : (Cv n).Closed₂ z) :
    ∃ H : S.P → ZMod p, (∀ g ∈ K, ∀ q, H (S.ρ g q) = H q) ∧
      (∀ v ∉ Sn U n, ∀ q, S.pt q ∈ Q n v → ∀ u ∈ Q n v, segment ℝ (S.pt q) u ⊆ U →
        H (S.tr q u) = H q) ∧
      ∀ k (x : (Cv n).X), z k x =
        H (S.tr (S.rp K x) (cp n ((Cv n).pr x + ev (k + 1) + ev (k + 2) + ev k))) -
          H (S.tr (S.rp K x) (cp n ((Cv n).pr x + ev (k + 1) + ev (k + 2)))) := by
  choose φ hφ using fun q : S.P =>
    box_prim _ _ fun l w => Zq_face hz hcl (mem_Q_mn (n := n) (S.pt q)) l w
  have h2 : (0 : ℝ) < 1 / 12 / 2 ^ n := by positivity
  have h12 : (1 / 6 / 2 ^ n : ℝ) = 1 / 12 / 2 ^ n + 1 / 12 / 2 ^ n := by ring
  obtain ⟨H, hHK, hH⟩ := exists_glue (Φ := fun q u => φ q (wn n u)) hU hK fun q => by
    obtain ⟨ε, h0, hb⟩ := Metric.isOpen_iff.1 hU _ (S.pt_mem q)
    refine ⟨min ε (1 / 12 / 2 ^ n), lt_min h0 h2, fun g hg t ht a ha b hb' => ?_⟩
    have et : S.pt (S.ρ g (S.tr q t)) = t := by
      rw [S.pt_ρ, pt_t ⟨convex_ball _ _, hb⟩ (Metric.mem_ball_self h0)
        (Metric.ball_subset_ball (min_le_left _ _) ht)]
    have hs : ∀ a ∈ Metric.ball (S.pt q) (min ε (1 / 12 / 2 ^ n)),
      dist a (S.pt q) < 1 / 12 / 2 ^ n := fun a ha => (lt_min_iff.1 ha).2
    have h1 := mem_Q_mn (n := n) (S.pt q)
    have hc : ∀ a ∈ Metric.ball (S.pt q) (min ε (1 / 12 / 2 ^ n)), Corner (mn n t) (wn n a) ∧
        Corner (mn n (S.pt q)) (wn n a) := fun a ha =>
      ⟨corner_wn (mem_Q_mn t)
        ((dist_triangle_right _ _ _).trans_lt (h12 ▸ add_lt_add (hs a ha) (hs t ht))),
        corner_wn h1 ((hs a ha).trans (by linarith))⟩
    refine box_diff _ _ (hc a ha).1 (hc b hb').1 (hc a ha).2 (hc b hb').2 fun w k a1 a2 a3 a4 => ?_
    have := hφ (S.ρ g (S.tr q t)) w k
    rw [et] at this
    rw [this a1 a2, hφ q w k a3 a4]
    exact pb_move (mem_bl h1 (by simp) (edge_near a3 a4))
      (mem_bl h1 ((hs t ht).trans (by linarith)) (edge_near a3 a4)) hg
  -- integration over a convex part of a closed cube
  have int : ∀ {D v q}, Cx U D → D ⊆ Q n v → S.pt q ∈ D → ∀ G : Pt → ZMod p, (∀ t ∈ D, ∀ w k,
      Corner v w → Corner v (w + ev k) → G (w + ev k) - G w = Zq z (S.tr q t) w k) →
      ∀ s ∈ D, H (S.tr q s) - H q = G (wn n s) - G (wn n (S.pt q)) :=
    fun {D v q} hD hv hq G hG s hs => glue_int hH hD hq (fun u => G (wn n u)) (fun t ht =>
      ⟨1 / 6 / 2 ^ n, by positivity, fun s hs hst => by
      refine box_diff _ _ (corner_wn (mem_Q_mn t) (by simp)) (corner_wn (mem_Q_mn t) hst)
        (corner_wn (hv ht) (by simp)) (corner_wn (hv hs) (by simp)) fun w k b1 b2 b3 b4 => ?_
      have := hφ (S.tr q t) w k
      rw [pt_t hD hq ht] at this
      rw [this b1 b2, hG t ht w k b3 b4]⟩) hs
  refine ⟨H, hHK, fun v hv q hq u hu hs => ?_, fun k x => ?_⟩
  · have := int ⟨convex_segment (S.pt q) u, hs⟩ ((cb_convex _ _).segment_subset hq hu)
      (left_mem_segment ℝ _ _) (fun _ => 0) (fun t _ w k a b => by
        rw [sub_self, Zq_bdry hz ⟨v, a, b, hv⟩]) u (right_mem_segment ℝ _ _)
    rwa [sub_self, sub_eq_zero] at this
  · have hQ : S.pt (S.rp K x) ∈ Q n ((Cv n).pr x) := pt_rp x ▸ pos_Q _
    have hm : mn n (S.pt (S.rp K x)) = (Cv n).pr x := by rw [pt_rp]; exact pos_mem_Q (mem_Q_mn _)
    have hφ := hφ (S.rp K x)
    rw [hm] at hφ
    have key : ∀ w, Corner ((Cv n).pr x) w →
        H (S.tr (S.rp K x) (cp n w)) - H (S.rp K x) = _ := fun w hw =>
      int ⟨cb_convex _ _, fun u hu => (Cv n).pr_mem x (Q_bl hu)⟩ subset_rfl hQ (φ (S.rp K x))
        (fun t ht w k a b => by
          rw [hφ w k a b]
          simpa [Zq] using (pb_move (F := z k) (mem_bl hQ (by simp) (edge_near a b))
            (mem_bl ht (by simp) (edge_near a b)) K.one_mem).symm) _ (cp_mem_Q.2 hw)
    simp only [wn_cp] at key
    have c1 : Corner ((Cv n).pr x) ((Cv n).pr x + ev (k + 1) + ev (k + 2)) := fun i => by
      fin_cases k <;> fin_cases i <;> simp [ev]
    have c2 : Corner ((Cv n).pr x) ((Cv n).pr x + ev (k + 1) + ev (k + 2) + ev k) := fun i => by
      fin_cases k <;> fin_cases i <;> simp [ev]
    have h1 := hφ _ k c1 c2
    rw [Zq, show ∀ a b c : Pt, a + b + c - b - c = a by intros; abel, pb_eq _ (at_rp x)] at h1
    linear_combination key _ c1 - key _ c2 - h1

/-! ### Boundary flags -/

variable (n K) in
/-- Steps between points: the action of `K`, and segments in closed cubes outside `Sn U n`. -/
private def Stp (q q' : S.P) : Prop := (∃ g ∈ K, S.ρ g q = q') ∨ ∃ v ∉ Sn U n, ∃ u ∈ Q n v,
  S.pt q ∈ Q n v ∧ segment ℝ (S.pt q) u ⊆ U ∧ q' = S.tr q u

/-- The corner `w` of the cube `x`, up to steps. -/
private noncomputable def cl (x : (Cv n).X) (w : Pt) : Quot (Stp n K) :=
  Quot.mk _ (S.tr (S.rp K x) (cp n w))

private lemma cp_bl (h : Corner v w) : cp n w ∈ Bl n v := Q_bl (cp_mem_Q.2 h)

private lemma cl_eq (hx : S.At K q v x) (hw : Corner v w) (hq : S.pt q ∈ Bl n v) :
    cl x w = Quot.mk _ (S.tr q (cp n w)) := by
  obtain ⟨g, hg, e⟩ := rp_eq hx
  have hC := bl_cx (at_mem hx)
  rw [cl, e, ρ_t hC (by rw [pt_t hC hq (bl_self _ _)]; exact bl_self _ _) (cp_bl hw),
    t_t hC hq (bl_self _ _) (cp_bl hw)]
  exact (Quot.sound (r := Stp n K) (Or.inl ⟨g, hg, rfl⟩)).symm

omit [K.Normal] in
private lemma cl_seg (hv : v ∉ Sn U n) (hq : S.pt q ∈ Q n v) (hu : u ∈ Q n v)
    (hs : segment ℝ (S.pt q) u ⊆ U) : Quot.mk (Stp n K) (S.tr q u) = Quot.mk _ q :=
  (Quot.sound (r := Stp n K) (Or.inr ⟨v, hv, u, hu, hq, hs, rfl⟩)).symm

private lemma rp_bl (x : (Cv n).X) : S.pt (S.rp K x) ∈ Bl n ((Cv n).pr x) := pt_rp x ▸ bl_self _ _

private lemma cl_adj (h : (Cv n).Adj x y) (hx : Corner ((Cv n).pr x) w)
    (hy : Corner ((Cv n).pr y) w) : cl x w = cl y w := by
  have key : ∀ {i x y}, (Cv n).N i x y → Corner ((Cv n).pr y) w → cl x w = cl y w := by
    intro i x y hN hy
    refine (cl_eq (at_rp_N hN) hy ?_).symm
    rw [pt_rp, (Cv n).N_pr _ _ _ hN]
    exact pos_near fun j => by rw [abs_sub_comm]; exact ev_near _ _ j
  obtain ⟨i, h | h⟩ := h
  exacts [key h hy, (key h hx).symm]

private lemma cl_edge (hx : Corner ((Cv n).pr x) w) (hy : Corner ((Cv n).pr x) (w + ev k))
    (hb : BdryEdge (Sn U n) w k) : cl x w = cl x (w + ev k) := by
  obtain ⟨v, v1, v2, hv⟩ := hb
  have hC := bl_cx ((Cv n).pr_mem x)
  have e := pt_t hC (rp_bl x) (cp_bl hx)
  have := cl_seg (K := K) hv (q := S.tr (S.rp K x) (cp n w)) (by rw [e]; exact cp_mem_Q.2 v1)
    (cp_mem_Q.2 v2) (by rw [e]; exact (hC.1.segment_subset (cp_bl hx) (cp_bl hy)).trans hC.2)
  rw [t_t hC (rp_bl x) (cp_bl hx) (cp_bl hy)] at this
  exact this.symm

private lemma stp_ρ (g : S.Γ) (a b : S.P) (h : Stp n K a b) : Stp n K (S.ρ g a) (S.ρ g b) := by
  rcases h with ⟨k, hk, rfl⟩ | ⟨v, hv, u, hu, h1, h2, rfl⟩
  · exact Or.inl ⟨g * k * g⁻¹, ‹K.Normal›.conj_mem k hk g, by simp⟩
  · exact Or.inr ⟨v, hv, u, hu, by rwa [S.pt_ρ], by rwa [S.pt_ρ], (S.tr_ρ _ _ _ h2).symm⟩

private lemma cl_ρ (g : S.Γ) (hx : Corner ((Cv n).pr x) w) :
    cl ((Cv n).ρ (QuotientGroup.mk g) x) w = Quot.map (S.ρ g) (stp_ρ g) (cl x w) := by
  have hC := bl_cx ((Cv n).pr_mem x)
  obtain ⟨q', e, h1, h2⟩ := at_rp x
  have := cl_eq (q := S.ρ g (S.rp K x)) (x := (Cv n).ρ (QuotientGroup.mk g) x)
    ⟨actV g q', by rw [e]; rfl, by rw [vert_actV, h1], by
      rw [actV_val, h2, ρ_t hC (rp_bl x) (bl_self _ _)]⟩ hx (by rw [S.pt_ρ]; exact rp_bl x)
  rw [this, ρ_t hC (rp_bl x) (cp_bl hx)]; rfl

/-- The relation between flags: joined in the closed complement upstairs. -/
private def Ef (a b : (Cv n).X × Pt) : Prop := a = b ∨
  Corner ((Cv n).pr a.1) a.2 ∧ Corner ((Cv n).pr b.1) b.2 ∧ cl a.1 a.2 = cl b.1 b.2

private lemma Ef_step (a b : (Cv n).X × Pt) (h : (Cv n).BStep a b)
    (ha : Corner ((Cv n).pr a.1) a.2) (hb : Corner ((Cv n).pr b.1) b.2) : Ef a b := by
  refine Or.inr ⟨ha, hb, ?_⟩
  obtain ⟨x, w⟩ := a
  obtain ⟨y, w'⟩ := b
  dsimp only [LCov.BStep] at h ha hb
  rcases h with ⟨rfl, h⟩ | ⟨rfl, k, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
  exacts [cl_adj h ha hb, cl_edge ha hb h, (cl_edge hb ha h).symm]

private lemma Ef_ρ (g : S.Γ ⧸ K) (a b : (Cv n).X × Pt) (h : Ef a b) :
    Ef ((Cv n).ρ g a.1, a.2) ((Cv n).ρ g b.1, b.2) := by
  induction g using QuotientGroup.induction_on with | H g => ?_
  rcases h with rfl | ⟨h1, h2, h3⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨by simpa [(Cv n).pr_ρ], by simpa [(Cv n).pr_ρ],
      (cl_ρ g h1).trans ((congrArg _ h3).trans (cl_ρ g h2).symm)⟩

/-- The type of a boundary flag only depends on its class. -/
private lemma Ef_inn (inn : Pt → Prop) (hinn : ∀ w k, BdryEdge
    (Sn U n) w k → (inn w ↔ inn (w + ev k)))
    (a b : (Cv n).X × Pt) (ha : Bdry (Sn U n) a.2) (hb : Bdry (Sn U n) b.2) (h : Ef a b) :
    inn a.2 ↔ inn b.2 := by
  rcases h with rfl | ⟨h1, h2, h3⟩
  · rfl
  have hc : ∀ {v w w'}, v ∉ Sn U n → Corner v w → Corner v w' → (inn w ↔ inn w') :=
    fun {v w w'} hv h h' => iff_of_eq (lat_const inn fun k u a b =>
      propext (hinn u k ⟨v, corner_btw h h' a, corner_btw h h' b, hv⟩).symm)
  let I : S.P → Prop := fun q => ∃ v ∉ Sn U n, S.pt q ∈ Q n v ∧ ∃ w, Corner v w ∧ inn w
  have hI : ∀ {v q w}, v ∉ Sn U n → S.pt q ∈ Q n v → Corner v w → (I q ↔ inn w) := by
    intro v q w hv hq hw
    refine ⟨fun ⟨v', hv', hq', w', hw', h⟩ => ?_, fun h => ⟨v, hv, hq, w, hw, h⟩⟩
    obtain ⟨u, u1, u2⟩ := common_corner hq hq'
    exact (hc hv u1 hw).1 ((hc hv' hw' u2).1 h)
  have key := congrArg (Quot.lift I fun q q' h => by
    rcases h with ⟨k, hk, rfl⟩ | ⟨v, hv, u, hu, h1, h2, rfl⟩
    · simp only [I, S.pt_ρ]
    · have hw : Corner v v := fun i => Or.inl rfl
      exact propext ((hI hv h1 hw).trans (hI hv (by rwa [S.pt_tr _ _ h2]) hw).symm)) h3
  have hf : ∀ a : (Cv n).X × Pt, Bdry (Sn U n) a.2 → Corner ((Cv n).pr a.1) a.2 →
      (I (S.tr (S.rp K a.1) (cp n a.2)) ↔ inn a.2) := fun a ⟨v, v1, hv⟩ h => hI hv (by
    rw [pt_t (bl_cx ((Cv n).pr_mem _)) (rp_bl _) (cp_bl h)]; exact cp_mem_Q.2 v1) v1
  exact (hf a ha h1).symm.trans ((iff_of_eq key).trans (hf b hb h2))

/-! ### Connectedness -/

/-- The steps of the graph of cubes and boundary classes. -/
private def Lk (x y : (Cv n).X) : Prop :=
  (Cv n).Adj x y ∨ ∃ w w', Corner ((Cv n).pr x) w ∧ Bdry (Sn U n) w ∧
    Corner ((Cv n).pr y) w' ∧ Bdry (Sn U n) w' ∧ Ef (x, w) (y, w')

/-- The cube `x` has a boundary flag in the class of `q`. -/
private def Fl (q : S.P) (x : (Cv n).X) : Prop :=
  ∃ w, Corner ((Cv n).pr x) w ∧ Bdry (Sn U n) w ∧ cl x w = Quot.mk _ q

/-- The cube `x` contains `q` or has a flag in the class of `q`. -/
private def Rq (q : S.P) (x : (Cv n).X) : Prop := ∃ v, S.pt q ∈ Q n v ∧
    (S.At K q v x ∨ v ∉ Sn U n ∧ Fl q x)

private lemma rq_fl (hv : v ∉ Sn U n) (hq : S.pt q ∈ Q n v) (h : Rq q x) : Fl q x := by
  obtain ⟨v', hv', h | ⟨-, h⟩⟩ := h
  swap
  · exact h
  obtain ⟨w, w1, w2⟩ := common_corner hv' hq
  exact ⟨w, at_pr h ▸ w1, ⟨v, w2, hv⟩, (cl_eq h w1 (Q_bl hv')).trans (cl_seg hv hq (cp_mem_Q.2 w2)
    (((bl_cx (at_mem h)).1.segment_subset (Q_bl hv') (cp_bl w1)).trans (at_mem h)))⟩

/-- Two cubes related to the same point are linked. -/
private lemma rq_link (hx : Rq q x) (hy : Rq q y) : ReflTransGen Lk x y := by
  by_cases h : ∃ v ∉ Sn U n, S.pt q ∈ Q n v
  · obtain ⟨v, hv, hq⟩ := h
    obtain ⟨w, w1, w2, w3⟩ := rq_fl hv hq hx
    obtain ⟨w', w1', w2', w3'⟩ := rq_fl hv hq hy
    exact .single (Or.inr ⟨w, w', w1, w2, w1', w2', Or.inr ⟨w1, w1', w3.trans w3'.symm⟩⟩)
  · replace h : ∀ v, S.pt q ∈ Q n v → v ∈ Sn U n := by grind
    obtain ⟨v, hv, hx⟩ := hx
    obtain ⟨v', hv', hy⟩ := hy
    replace hx := hx.resolve_right fun a => a.1 (h v hv)
    replace hy := hy.resolve_right fun a => a.1 (h v' hv')
    have := lat_const (fun u => ∃ t, S.At K q u t ∧ ReflTransGen Lk x t) (w := v) (w' := v')
      fun k u a b => by
        have hu := Q_btw hv hv' a
        have hu' := Q_btw hv hv' b
        have hC := bl_cx (h _ hu)
        obtain ⟨t, ht⟩ := at_ex K hC (Q_bl hu) (bl_self _ _) (h _ hu)
        obtain ⟨t', ht'⟩ := at_ex K (bl_cx (h _ hu')) (Q_bl hu') (bl_self _ _) (h _ hu')
        have hN := at_N hC (Q_bl hu) (bl_self _ _) (pos_near (ev_near _ k)) ht ht'
        exact propext ⟨fun ⟨s, hs, h⟩ => ⟨t, ht, h.tail (at_inj hs ht' ▸ Or.inl ⟨k, Or.inr hN⟩)⟩,
          fun ⟨s, hs, h⟩ => ⟨t', ht', h.tail (at_inj hs ht ▸ Or.inl ⟨k, Or.inl hN⟩)⟩⟩
    obtain ⟨t, ht, hT⟩ := this.mp ⟨x, hx, .refl⟩
    exact at_inj ht hy ▸ hT

/-- The graph of cubes and boundary classes is connected. -/
private lemma Lk_conn (hU : IsOpen U) (x y : (Cv n).X) : ReflTransGen Lk x y := by
  have hc := S.conn Prop (fun q => ∃ t, Rq q t ∧ ReflTransGen Lk x t) fun q => by
    obtain ⟨ε, h0, hε⟩ := exists_Q n (S.pt q)
    obtain ⟨ε', h0', hε'⟩ := Metric.isOpen_iff.1 hU _ (S.pt_mem q)
    refine ⟨min ε ε', lt_min h0 h0', fun u hu => propext ?_⟩
    obtain ⟨v, hv, hq⟩ := hε u (Metric.ball_subset_ball (min_le_left _ _) hu)
    have hs := ((convex_ball _ _).segment_subset (Metric.mem_ball_self h0')
      (Metric.ball_subset_ball (min_le_right _ _) hu)).trans hε'
    have hv' : S.pt (S.tr q u) ∈ Q n v := by rwa [S.pt_tr _ _ hs]
    by_cases h : v ∈ Sn U n
    · obtain ⟨y, hy⟩ := at_ex K (bl_cx h) (Q_bl hq) (bl_self _ _) h
      have h1 : Rq q y := ⟨v, hq, Or.inl hy⟩
      have h2 : Rq (S.tr q u) y := ⟨v, hv', Or.inl (by
        simpa using at_move (bl_cx h) (Q_bl hq) (bl_self _ _) (Q_bl hv) K.one_mem hy)⟩
      exact ⟨fun ⟨t, ht, hT⟩ => ⟨y, h1, hT.trans (rq_link ht h2)⟩,
        fun ⟨t, ht, hT⟩ => ⟨y, h2, hT.trans (rq_link ht h1)⟩⟩
    · have e := cl_seg (K := K) h hq hv hs
      exact ⟨fun ⟨t, ht, hT⟩ => ⟨t, ⟨v, hq, Or.inr ⟨h, by rw [Fl, ← e]; exact rq_fl h hv' ht⟩⟩, hT⟩,
        fun ⟨t, ht, hT⟩ => ⟨t, ⟨v, hv', Or.inr ⟨h, by rw [Fl, e]; exact rq_fl h hq ht⟩⟩, hT⟩⟩
  obtain ⟨t, ⟨v, hv, h⟩, hT⟩ := (iff_of_eq (hc (S.rp K x) (S.rp K y))).1
    ⟨x, ⟨_, pt_rp x ▸ pos_Q _, Or.inl (at_rp x)⟩, .refl⟩
  rw [pt_rp] at hv
  obtain rfl := pos_mem_Q hv
  exact at_inj (h.resolve_right fun a => a.1 ((Cv n).pr_mem y)) (at_rp y) ▸ hT

end

end CovH2

/-- **Second homology of the lattice covers vanishes.** -/
private theorem cov_H2 {p : ℕ} [Fact p.Prime] (R : Region p) (S : PathSys (R.N \ R.I))
    (K : Subgroup S.Γ)
    [K.Normal] (hK : ∀ χ : K →* Multiplicative (ZMod p), χ = 1)
    (hsub : ∀ J : Subgroup (S.Γ ⧸ K), J ≠ ⊥ → ∃ χ : J →* Multiplicative (ZMod p), χ ≠ 1) (n : ℕ)
    (hinn : ∀ w k, LCov.BdryEdge (Sn (R.N \ R.I) n) w k → (innR R.I n w ↔ innR R.I n (w + ev k)))
    (htwo : ∀ f : Pt → ℤ, (∀ w k, LCov.BdryEdge (Sn (R.N \ R.I) n) w k → f w = f (w + ev k)) →
      ∀ w w', LCov.Bdry (Sn (R.N \ R.I) n) w → LCov.Bdry (Sn (R.N \ R.I) n) w' →
        (innR R.I n w ↔ innR R.I n w') → f w = f w')
    (hfin : (Sn (R.N \ R.I) n).Finite)
    (a : S.Γ ⧸ K → ℤ) (ha : ∀ g h, a (g * h) = a g + a h)
    (hirr : ¬ ∃ a₁ a₂ : S.Γ ⧸ K → ℤ, (∀ g h, a₁ (g * h) = a₁ g + a₁ h) ∧
      (∀ g h, a₂ (g * h) = a₂ g + a₂ h) ∧ (∀ g, a g = a₁ g + a₂ g) ∧
      (∀ g x w, LCov.Bdry (Sn (R.N \ R.I) n) w → LCov.Corner ((S.covOf K n).pr x) w →
        (S.covOf K n).SameB (x, w) ((S.covOf K n).ρ g x, w) → innR R.I n w → a₁ g = 0) ∧
      (∀ g x w, LCov.Bdry (Sn (R.N \ R.I) n) w → LCov.Corner ((S.covOf K n).pr x) w →
        (S.covOf K n).SameB (x, w) ((S.covOf K n).ρ g x, w) → ¬ innR R.I n w → a₂ g = 0))
    (z : Fin 3 → (S.covOf K n).X → ZMod p) (hz : (S.covOf K n).IsChain₂ z)
    (hcl : (S.covOf K n).Closed₂ z) : (S.covOf K n).Bounds z := by
  have hU : IsOpen (R.N \ R.I) := R.N_open.sdiff R.I_compact.isClosed
  obtain ⟨H, hHK, hH, hHz⟩ := CovH2.exists_H hU hK hz hcl
  have hE : Equivalence (CovH2.Ef (S := S) (K := K) (n := n)) :=
    ⟨fun _ => Or.inl rfl, by grind [CovH2.Ef], by grind [CovH2.Ef]⟩
  -- the potential is constant on classes of flags
  have hcl : ∀ {x y w w'}, CovH2.cl (K := K) (n := n) x w = CovH2.cl y w' →
      H (S.tr (S.rp K x) (CovH2.cp n w)) = H (S.tr (S.rp K y) (CovH2.cp n w')) := fun h =>
    congrArg (Quot.lift H fun q q' h => by
      rcases h with ⟨k, hk, rfl⟩ | ⟨v, hv, u, hu, h1, h2, rfl⟩
      exacts [(hHK k hk q).symm, (hH v hv q h1 u hu h2).symm]) h
  let f : (S.covOf K n).X → Pt → ZMod p := fun x w => H (S.tr (S.rp K x) (CovH2.cp n w))
  have hf : (S.covOf K n).IsPot f :=
    ⟨fun _ _ _ h h1 h2 => hcl (CovH2.cl_adj h h1 h2),
      fun _ _ _ h1 h2 h => hcl (CovH2.cl_edge h1 h2 h)⟩
  have hfz : (S.covOf K n).Cobounds f z := fun k x _ _ => hHz k x
  -- flags in the same boundary component are related
  have hEB : ∀ a b, (S.covOf K n).SameB a b → CovH2.Ef a b := by
    intro a b h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ h ih => exact hE.trans ih (CovH2.Ef_step _ _ h.1 h.2.1 h.2.2.2.1)
  obtain ⟨κ, h1, h2⟩ := (S.covOf K n).pot_const_gen hfin CovH2.Ef hE
    (fun a b h h1 _ h2 _ => CovH2.Ef_step a b h h1 h2) CovH2.Ef_ρ (CovH2.Lk_conn hU) hsub
    (innR R.I n) hinn htwo (CovH2.Ef_inn _ hinn) a ha
    (by
      rintro ⟨a₁, a₂, b1, b2, b3, b4, b5⟩
      exact hirr ⟨a₁, a₂, b1, b2, b3, fun g x w c1 c2 c3 => b4 g x w c1 c2 (hEB _ _ c3),
        fun g x w c1 c2 c3 => b5 g x w c1 c2 (hEB _ _ c3)⟩)
    z hz f hf (fun a b _ _ _ _ h => by rcases h with rfl | h; exacts [rfl, hcl h.2.2]) hfz
  exact (S.covOf K n).bounds_of_pot z hz f hf hfz κ h1 h2

end

private theorem mem_of_not_bdry {S : Set Pt} {w : Pt} (h : ¬ LCov.Bdry S w) (v : Pt)
    (hv : LCov.Corner v w) : v ∈ S := by_contra fun hn => h ⟨v, hv, hn⟩

open LCov (Corner Bdry BdryEdge)

namespace LCov

variable {S : Set Pt} {Γ : Type} [Group Γ] (C : LCov S Γ) {A : Type} [AddCommGroup A]

/-- Potentials round the part `J` of the boundary, if `χ` vanishes on the stabilisers of the
boundary classes at `J`. -/
private theorem flag_pot {χ : Γ → A} (hχ : ∀ g h, χ (g * h) = χ g + χ h) {J : Pt → Prop}
    (h0 : ∀ g x w, Bdry S w → Corner (C.pr x) w → C.SameB (x, w) (C.ρ g x, w) → J w → χ g = 0)
    {h : C.X → A} (hh : ∀ g x, h (C.ρ g x) = χ g + h x) : ∃ u : Pt → Pt → A,
      (∀ i x y w, J w → Bdry S w → C.N i x y → Corner (C.pr x) w → Corner (C.pr y) w →
        u w (C.pr y) - u w (C.pr x) = h y - h x) ∧
      ∀ x w j, J w → J (w + ev j) → BdryEdge S w j → Corner (C.pr x) w →
        Corner (C.pr x) (w + ev j) → u w (C.pr x) = u (w + ev j) (C.pr x) := by
  rcases isEmpty_or_nonempty C.X with hX | hX
  · exact ⟨0, fun _ x => hX.elim x, fun x => hX.elim x⟩
  -- `t` is equivariant on the flags at `J` and constant along `SameB`
  obtain ⟨t, ht⟩ : ∃ t : C.X × Pt → A, ∀ g a b, J b.2 → Bdry S b.2 → Corner (C.pr b.1) b.2 →
      C.SameB (C.ρ g a.1, a.2) b → t b = χ g + t a := by
    let P (b c : C.X × Pt) : Prop := ∃ g, C.SameB (C.ρ g c.1, c.2) b
    let r (b : C.X × Pt) := Classical.epsilon (P b)
    choose γ hγ using fun b =>
      show P b (r b) from Classical.epsilon_spec ⟨b, 1, by rw [map_one]; exact .refl⟩
    have hm {g} {a b : C.X × Pt} (c) (h : C.SameB (C.ρ g a.1, a.2) b) :
        C.SameB (C.ρ (c * g) a.1, a.2) (C.ρ c b.1, b.2) := by
      simpa [map_mul] using C.sameB_ρ c _ _ h
    have tr {a b c} (h : C.SameB a b) (h' : C.SameB b c) : C.SameB a c := h.trans h'
    refine ⟨fun a => χ (γ a), fun g a b h1 h2 h3 h => ?_⟩
    have hP : P a = P b := funext fun c => propext ⟨fun ⟨g', h'⟩ => ⟨_, tr (hm g h') h⟩,
      fun ⟨g', h'⟩ => ⟨g⁻¹ * g', by simpa using tr (hm g⁻¹ h') (C.sameB_symm (hm g⁻¹ h))⟩⟩
    have a1 := hγ a
    have b1 := hm (g * γ a * (γ b)⁻¹) (hγ b)
    rw [show r a = r b from congrArg Classical.epsilon hP] at a1
    rw [inv_mul_cancel_right] at b1
    have e := hχ (g * γ a * (γ b)⁻¹) (γ b)
    rwa [inv_mul_cancel_right, h0 _ b.1 b.2 h2 h3 (tr (C.sameB_symm (tr (hm g a1) h)) b1) h1,
      zero_add, hχ, eq_comm] at e
  have ht1 {a b} (h1 : J b.2) (h2 : Bdry S b.2) (h3 : Corner (C.pr b.1) b.2) (h : C.SameB a b) :
      t b = t a := by
    simpa [show χ 1 = 0 by simpa using hχ 1 1] using ht 1 a b h1 h2 h3 (by simpa using h)
  let l := Function.invFun C.pr
  have hu {x w} (h1 : J w) (h2 : Bdry S w) (h3 : Corner (C.pr x) w) :
      h (l (C.pr x)) - t (l (C.pr x), w) = h x - t (x, w) := by
    obtain ⟨g, hg⟩ := C.trans x (l (C.pr x)) (Function.invFun_eq ⟨x, rfl⟩).symm
    rw [← hg, hh, ht g (x, w) (C.ρ g x, w) h1 h2 (by rwa [C.pr_ρ]) .refl]; abel
  refine ⟨fun w v => h (l v) - t (l v, w), fun i x y w h1 h2 hN h3 h4 => ?_,
    fun x w j h1 h2 hb h3 h4 => ?_⟩ <;> dsimp only
  · rw [hu h1 h2 h3, hu h1 h2 h4, ht1 (a := (x, w)) (b := (y, w)) h1 h2 h4
      (.single ⟨.inl ⟨rfl, i, .inl hN⟩, h3, h2, h4, h2⟩)]
    abel
  · have hb' := bdry_of_edge hb
    rw [hu h1 hb'.1 h3, hu h2 hb'.2 h4, ht1 (a := (x, w)) (b := (x, w + ev j)) h2 hb'.2 h4
      (.single ⟨.inr ⟨rfl, j, .inl ⟨rfl, hb⟩⟩, h3, hb'.1, h4, hb'.2⟩)]

/-- An equivariant function on the cover has a coboundary downstairs. -/
private theorem exists_base {χ : Γ → A} {h : C.X → A} (hh : ∀ g x, h (C.ρ g x) = χ g + h x) :
    ∃ α : Fin 3 → Pt → A, ∀ i x y, C.N i x y → α i (C.pr x) = h y - h x := by
  refine ⟨fun i => Function.extend (fun p : {p : C.X × C.X // C.N i p.1 p.2} => C.pr p.1.1)
    (fun p => h p.1.2 - h p.1.1) 0, fun i x y hN =>
      Function.FactorsThrough.extend_apply ?_ _ (⟨(x, y), hN⟩ : {p : C.X × C.X // C.N i p.1 p.2})⟩
  rintro ⟨⟨x, y⟩, hN⟩ ⟨⟨x', y'⟩, hN'⟩ hp
  obtain ⟨g, rfl⟩ := C.trans _ _ hp
  obtain rfl : y' = C.ρ g y :=
    (C.N_ex i _ (C.N_pr _ _ _ hN' ▸ C.pr_mem _)).unique hN' (C.N_ρ i g _ _ hN)
  simp only [hh]; abel

/-- A cochain that lifts to a coboundary is closed. -/
private theorem closedB_of_lift {k : Type} [CommRing k] {α : Fin 3 → Pt → k} {h : C.X → k}
    (hα : ∀ i x y, C.N i x y → α i (C.pr x) = h y - h x) : ClosedB S α := by
  intro i j v hij h0 h1 h2 h3
  obtain ⟨x, rfl⟩ := C.pr_surj v h0
  obtain ⟨y, hy, -⟩ := C.N_ex i x h1
  obtain ⟨z, hz, -⟩ := C.N_ex j x h2
  have ey := C.N_pr _ _ _ hy
  have ez := C.N_pr _ _ _ hz
  obtain ⟨w, hw, -⟩ := C.N_ex j y (by rwa [ey])
  have hzw := C.sq i j x y z w hij hy hz hw (by rwa [ez, add_right_comm])
  rw [← ey, ← ez, hα _ _ _ hy, hα _ _ _ hz, hα _ _ _ hw, hα _ _ _ hzw]; ring

end LCov

/-! ### Summation by parts -/

/-- The coboundary of an edge cochain on the square orthogonal to `eₖ` with least vertex `v`. -/
private def coB {A : Type} [AddCommGroup A] (F : Fin 3 → Pt → A) (q : Fin 3 × Pt) : A :=
  F (q.1 + 1) q.2 + F (q.1 + 2) (q.2 + ev (q.1 + 1)) - F (q.1 + 2) q.2 -
    F (q.1 + 1) (q.2 + ev (q.1 + 2))

/-- The cubes round a primal edge have both ends as corners. -/
private theorem corners (j : Fin 3) (v : Pt) : ∀ c ∈ ({v + ev (j + 1), v + ev (j + 2),
    v + ev (j + 1) + ev (j + 2), v + ev (j + 2) + ev (j + 1)} : Set Pt),
      Corner c (v + ev (j + 1) + ev (j + 2)) ∧ Corner c (v + ev (j + 1) + ev (j + 2) + ev j) := by
  rintro _ (rfl | rfl | rfl | rfl) <;> refine ⟨fun l => ?_, fun l => ?_⟩ <;> simp only [add_ev] <;>
    fin_cases j <;> fin_cases l <;> simp

/-- The sum over all unit cubes `w` of the values of `d² (F w) = 0`. -/
private theorem sum_coB {A : Type} [AddCommGroup A] (F : Pt → Fin 3 → Pt → A)
    (hF : ∀ i c c', Function.HasFiniteSupport fun v => F (v + c) i (v + c')) :
    (Function.HasFiniteSupport fun q => jumpB (fun w => coB (F w) q) q) ∧
      ∑ᶠ q, jumpB (fun w => coB (F w) q) q = 0 := by
  have h1 l c c' : Function.HasFiniteSupport fun v => coB (F (v + c)) (l, v + c') := by
    simp only [coB, add_assoc]
    exact (((hF _ c c').fun_add (hF _ c _)).fun_sub (hF _ c c')).fun_sub (hF _ c _)
  have h2 (l) (v : Pt) : v + ev (l + 1) + ev (l + 2) + ev l = v + (ev 0 + ev 1 + ev 2) := by
    fin_cases l <;> simp <;> abel
  have h3 l : Function.HasFiniteSupport fun v => coB (F (v + (ev 0 + ev 1 + ev 2))) (l, v) := by
    simpa using h1 l (ev 0 + ev 1 + ev 2) 0
  have h4 l : Function.HasFiniteSupport fun v => coB (F (v + ev (l + 1) + ev (l + 2))) (l, v) := by
    simpa [add_assoc] using h1 l (ev (l + 1) + ev (l + 2)) 0
  simp only [jumpB, h2]
  rw [and_iff_left_of_imp fun hf => ?_]
  · refine (Set.finite_iUnion fun l => ((h3 l).fun_sub (h4 l)).image (Prod.mk l)).subset fun q hq =>
      Set.mem_iUnion.2 ⟨q.1, q.2, hq, rfl⟩
  · have h5 l : ∑ᶠ v, coB (F (v + ev (l + 1) + ev (l + 2))) (l, v) =
        ∑ᶠ v, coB (F (v + (ev 0 + ev 1 + ev 2))) (l, v + ev l) := by
      rw [← finsum_comp_equiv (Equiv.addRight (ev l))]
      simp [← h2 l, add_right_comm _ (ev l)]
    rw [finsum_curry _ hf, finsum_eq_sum_of_fintype]
    simp only [finsum_sub_distrib (h3 _) (h4 _), h5, ← finsum_sub_distrib (h3 _) (h1 _ _ _)]
    rw [← finsum_sum_comm _ _ fun l _ => (h3 l).fun_sub (h1 l _ _)]
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    simp [Fin.sum_univ_three, coB, add_right_comm v (ev 1) (ev 0), add_right_comm v (ev 2) (ev 0),
      add_right_comm v (ev 2) (ev 1)]
    abel

/-- **Summation by parts.** `β ∪ α` has integral zero over the surface round the set with indicator
`I` if there are functions `U w` on the cubes round `w` whose coboundary is `γ - I w * α`, constant
along boundary edges. -/
private theorem jump_zero {S : Set Pt} (hS : S.Finite) {k : Type} [CommRing k] {I : Pt → k}
    {β α γ : Fin 3 → Pt → k} {U : Pt → Pt → k} (hβ : ClosedB S β)
    (h1 : ∀ w j, BdryEdge S w j → I (w + ev j) = I w)
    (h2 : ∀ i v w, v ∈ S → v + ev i ∈ S → Corner v w → Corner (v + ev i) w →
      U w v - U w (v + ev i) = I w * α i v - γ i v)
    (h3 : ∀ v w j, BdryEdge S w j → v ∈ S → Corner v w → Corner v (w + ev j) →
      U (w + ev j) v = U w v) :
    ∑ᶠ q, jumpB I q * cupB β α q = 0 := by
  classical
  let F (w : Pt) (i : Fin 3) (v : Pt) : k :=
    if v ∈ S ∧ v + ev i ∈ S then β i v * U w (v + ev i) else 0
  refine (finsum_congr fun q => ?_).trans (sum_coB F fun i c c' => ?_).2
  swap
  · refine (hS.preimage (add_left_injective c').injOn).subset fun v hv => ?_
    by_contra h
    exact hv (ite_eq_right fun h' => h h'.1)
  obtain ⟨j, v⟩ := q
  have c := corners j v
  dsimp only [jumpB]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at c
  obtain ⟨c1, c2, c3, c4⟩ := c
  by_cases hb : BdryEdge S (v + ev (j + 1) + ev (j + 2)) j
  · have key {i v w} (hb : BdryEdge S w j)
        (c : Corner (v + ev i) w ∧ Corner (v + ev i) (w + ev j)) : F (w + ev j) i v = F w i v := by
      simp only [F]
      split_ifs with h
      · rw [h3 _ _ _ hb h.2 c.1 c.2]
      · rfl
    simp only [h1 _ _ hb, coB, key hb c1, key hb c2, key hb c3, key hb c4,
      sub_self, zero_mul]
  · obtain ⟨m0, m1, m2, m3⟩ := mem_of_not_edge j v hb
    have m4 : v + ev (j + 2) + ev (j + 1) ∈ S := add_right_comm v _ _ ▸ m3
    have a := hβ (j + 1) (j + 2) v (by simp) m0 m1 m2 m3
    have key {w} (c1 : Corner (v + ev (j + 1)) w) (c2 : Corner (v + ev (j + 2)) w)
        (c3 : Corner (v + ev (j + 1) + ev (j + 2)) w)
        (c4 : Corner (v + ev (j + 2) + ev (j + 1)) w) :
        I w * cupB β α (j, v) = coB (F w) (j, v) + cupB β γ (j, v) := by
      have e1 := h2 _ _ w m1 m3 c1 c3
      have e2 := h2 _ _ w m2 m4 c2 c4
      simp only [coB, cupB, F, m0, m1, m2, m3, m4, and_self, ite_true]
      rw [add_right_comm v (ev (j + 2))] at *
      linear_combination -β (j + 1) v * e1 + β (j + 2) v * e2 -
        U w (v + ev (j + 1) + ev (j + 2)) * a
    rw [sub_mul, key c1.1 c2.1 c3.1 c4.1, key c1.2 c2.2 c3.2 c4.2]
    ring

/-- If `a` and `b` have nonzero product on the surface round the inner component, then `a` does not
split along the two components. -/
private theorem no_split {S : Set Pt} {Γ : Type} [Group Γ] (C : LCov S Γ) (hS : S.Finite)
    {inn : Pt → Prop} (hinn : ∀ w k, BdryEdge S w k → (inn w ↔ inn (w + ev k))) {a b : Γ → ℤ}
    (hab : ∃ α β : Fin 3 → Pt → ℤ, IsBase C a α ∧ IsBase C b β ∧ omega ℤ S inn β α ≠ 0) :
    ¬ ∃ a₁ a₂ : Γ → ℤ, (∀ g h, a₁ (g * h) = a₁ g + a₁ h) ∧ (∀ g h, a₂ (g * h) = a₂ g + a₂ h) ∧
      (∀ g, a g = a₁ g + a₂ g) ∧
      (∀ g x w, Bdry S w → Corner (C.pr x) w → C.SameB (x, w) (C.ρ g x, w) → inn w → a₁ g = 0) ∧
      ∀ g x w, Bdry S w → Corner (C.pr x) w → C.SameB (x, w) (C.ρ g x, w) → ¬ inn w →
        a₂ g = 0 := by
  classical
  rintro ⟨a₁, a₂, h1, h2, h3, h4, h5⟩
  obtain ⟨α, β, ⟨h, hh, hα⟩, ⟨h', -, hβ⟩, hne⟩ := hab
  obtain ⟨φ, hφ⟩ := C.exists_equivariant a₁ h1
  have hψ g x : (h - φ) (C.ρ g x) = a₂ g + (h - φ) x := by
    simp only [Pi.sub_apply, hh, hφ, h3]; ring
  obtain ⟨u₁, hu₁, hu₁'⟩ := C.flag_pot h1 h4 hφ
  obtain ⟨u₂, hu₂, hu₂'⟩ := C.flag_pot h2 h5 hψ
  obtain ⟨γ, hγ⟩ := C.exists_base hψ
  choose! P hP using fun w (hw : ¬ Bdry S w) => cube_pot γ w fun i j v hij c1 c2 c3 c4 =>
    have hm := mem_of_not_bdry hw
    C.closedB_of_lift hγ i j v hij (hm _ c1) (hm _ c2) (hm _ c3) (hm _ c4)
  refine hne (jump_zero hS (C.closedB_of_lift hβ) (γ := γ) (U := fun w v => if Bdry S w then
    (if inn w then -u₁ w v else u₂ w v) else P w v) (fun w j => indI_edge hinn)
    (fun i v w m m' c c' => ?_) fun v w j hb m c c' => ?_)
  · obtain ⟨x, rfl⟩ := C.pr_surj v m
    obtain ⟨y, hy, -⟩ := C.N_ex i x m'
    have := fun hB => hP w hB i _ c c'
    rw [← C.N_pr _ _ _ hy] at c' this ⊢
    by_cases hB : Bdry S w <;> [by_cases hI : inn w; skip] <;>
      simp only [indI, *, true_and, false_and, ite_true, ite_false]
    · have e : γ i _ = (h y - φ y) - (h x - φ x) := hγ i x y hy
      linear_combination hu₁ i x y w hI hB hy c c' - hα i x y hy + e
    · linear_combination hγ i x y hy - hu₂ i x y w hI hB hy c c'
    · linear_combination this hB
  · obtain ⟨x, rfl⟩ := C.pr_surj v m
    have hB := LCov.bdry_of_edge hb
    by_cases hI : inn w
    · have hI' := (hinn w j hb).1 hI
      simp only [hB, hI, hI', ite_true, hu₁' x w j hI hI' hb c c']
    · have hI' := (hinn w j hb).not.1 hI
      simp only [hB, hI, hI', ite_true, ite_false, hu₂' x w j hI hI' hb c c']

open LCov (Corner Bdry BdryEdge)

/-- `H²(ℤ³; A) = 0`, arbitrary supports. -/
private theorem lat_H2a {A : Type} [AddCommGroup A] (W : Fin 3 → Pt → A)
    (hW : ∀ v, ∑ j, (W j (v + ev j) - W j v) = 0) :
    ∃ η : Fin 3 → Pt → A, ∀ q, coB η q = W q.1 q.2 := by
  obtain ⟨a, ha, -⟩ := exists_dir 2 (W 0)
  obtain ⟨b, hb, -⟩ := exists_dir 2 (W 1)
  obtain ⟨f, hf, hf'⟩ :=
    exists_dir 0 fun v => W 2 v - b v + a (v + ev 0) - a v + b (v + ev 1)
  have f2 := hf' 2 (by decide) fun v => by
    have h1 := ha (v + ev 0)
    have h2 := hb (v + ev 1)
    rw [add_right_comm v (ev 0)] at h1
    rw [add_right_comm v (ev 1)] at h2
    have h := hW v
    rw [Fin.sum_univ_three] at h
    linear_combination (norm := module) h - h1 - h2 + ha v + hb v
  refine ⟨![b, fun v => f v - a v, fun _ => 0], fun ⟨j, v⟩ => ?_⟩
  fin_cases j <;> simp [coB]
  · linear_combination (norm := module) - ha v - f2 v
  · linear_combination (norm := module) - hb v
  · linear_combination (norm := module) - hf v

/-- A one-cochain `θ` on the edges `T` that is not exact pairs nontrivially with a cycle. -/
private theorem cycle_dual {k : Type} [Field k] {T : Set (Fin 3 × Pt)} {θ : Fin 3 × Pt → k}
    (h : ¬ ∃ c : Pt → k, ∀ q ∈ T, θ q = c (q.2 + ev q.1) - c q.2) :
    ∃ Λ : Fin 3 × Pt →₀ k, (∀ q, Λ q ≠ 0 → q ∈ T) ∧ (∀ w, ∑ j, (Λ (j, w - ev j) - Λ (j, w)) = 0) ∧
      Finsupp.linearCombination k θ Λ ≠ 0 := by
  classical
  let D : (Fin 3 × Pt →₀ k) →ₗ[k] (Pt → k) :=
    LinearMap.pi fun w => ∑ j, (Finsupp.lapply (j, w - ev j) - Finsupp.lapply (j, w))
  by_contra! hc
  obtain ⟨c, hc⟩ : ∃ c : Module.Dual k (Pt → k),
      (D ∘ₗ Finsupp.lmapDomain k k ((↑) : T → Fin 3 × Pt)).dualMap c =
        Finsupp.linearCombination k fun q : T => θ q := by
    rw [← LinearMap.mem_range, LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    refine (Submodule.mem_dualAnnihilator _).2 fun x hx => ?_
    rw [← hc (x.mapDomain (↑)) (fun q hq => ?_) fun w => ?_, Finsupp.linearCombination_mapDomain]
    · rfl
    · by_contra h
      exact hq (Finsupp.mapDomain_of_notMem_range _ _ (by simpa using h))
    · simpa [D] using congrFun (LinearMap.mem_ker.1 hx) w
  refine h ⟨fun w => c (Pi.single w 1), fun q hq => ?_⟩
  have h1 : c (D ((Finsupp.single ⟨q, hq⟩ 1 : T →₀ k).mapDomain (↑))) = _ :=
    LinearMap.congr_fun hc (Finsupp.single ⟨q, hq⟩ 1)
  rw [Finsupp.mapDomain_single] at h1
  have h2 : D (Finsupp.single q 1) = Pi.single (q.2 + ev q.1) 1 - Pi.single q.2 1 := by
    obtain ⟨i, v⟩ := q
    funext w
    have (j : Fin 3) : v = w - ev j ↔ w = v + ev j := by rw [eq_sub_iff_add_eq, eq_comm]
    simp [D, Finsupp.single_apply, Pi.single_apply, ite_and, this, eq_comm (a := v)]
  rwa [h2, map_sub, Finsupp.linearCombination_single, one_smul, eq_comm] at h1

private theorem not_edge {S : Set Pt} {l : Fin 3} {v : Pt} (h1 : v ∈ S) (h2 : v + ev (l + 1) ∈ S)
    (h3 : v + ev (l + 2) ∈ S) (h4 : v + ev (l + 1) + ev (l + 2) ∈ S) :
    ¬ BdryEdge S (v + ev (l + 1) + ev (l + 2)) l := by
  rintro ⟨u, u1, u2, u3⟩
  have : u = v ∨ u = v + ev (l + 1) ∨ u = v + ev (l + 2) ∨ u = v + ev (l + 1) + ev (l + 2) := by
    clear h1 h2 h3 h4 u3
    simp only [Corner, add_ev, funext_iff] at *
    fin_cases l <;> simp [Fin.forall_fin_succ] at * <;> omega
  rcases this with rfl | rfl | rfl | rfl <;> exact u3 ‹_›

/-- **Duality.** Let `ζ` be an edge cochain closed near the inner component. If it is not exact
there (potentials on flags, constant along inner boundary edges), some closed cochain on `S` pairs
nontrivially with it. -/
private theorem exists_dual {k : Type} [Field k] {S : Set Pt} {inn : Pt → Prop}
    (hinn : ∀ w j, BdryEdge S w j → (inn w ↔ inn (w + ev j)))
    (hfin : {w | Bdry S w ∧ inn w}.Finite) {ζ : Fin 3 → Pt → k}
    (hζ : ∀ i j v w, i ≠ j → inn w → Corner v w →
      ζ i v + ζ j (v + ev i) = ζ j v + ζ i (v + ev j))
    (hne : ¬ ∃ h : Pt → Pt → k,
      (∀ i v w, Bdry S w → inn w → Corner v w → Corner (v + ev i) w →
        ζ i v = h (v + ev i) w - h v w) ∧
      ∀ v w j, BdryEdge S w j → inn w → Corner v w → Corner v (w + ev j) →
        h v w = h v (w + ev j)) :
    ∃ η : Fin 3 → Pt → k, ClosedB S η ∧ omega k S inn η ζ ≠ 0 := by
  classical
  choose! H hH using fun w (hw : Bdry S w ∧ inn w) =>
    cube_pot ζ w fun i j v hij c _ _ _ => hζ i j v w hij hw.2 c
  let T : Set (Fin 3 × Pt) := {q | BdryEdge S q.2 q.1 ∧ inn q.2}
  have hT {q} (hq : q ∈ T) : (Bdry S q.2 ∧ inn q.2) ∧ Bdry S (q.2 + ev q.1) ∧ inn (q.2 + ev q.1) :=
    have h := LCov.bdry_of_edge hq.1
    ⟨⟨h.1, hq.2⟩, h.2, (hinn _ _ hq.1).1 hq.2⟩
  obtain ⟨Λ, hΛ, hcyc, hne⟩ := cycle_dual (T := T)
      (θ := fun q => H (q.2 + ev q.1) q.2 - H q.2 q.2) fun ⟨c, hc⟩ => by
    refine hne ⟨fun v w => H w v - c w, fun i v w h1 h2 h3 h4 => ?_, fun v w j hB hi h1 h2 => ?_⟩
    · rw [hH w ⟨h1, h2⟩ i v h3 h4]; ring
    · have a := hT (q := (j, w)) ⟨hB, hi⟩
      have e := hc (j, w) ⟨hB, hi⟩
      have e' := edge_const (fun v => H (w + ev j) v - H w v) v w fun u i b b' => by
        have c {u : Pt} (hu : ∀ l, u l ∈ Set.uIcc (v l) (w l)) : Corner u w ∧ Corner u (w + ev j) :=
          forall_and.1 fun l => by
            have := Set.mem_uIcc.1 (hu l); have := h1 l; have := h2 l
            simp only [add_ev] at *; grind
        have x := hH w a.1 i u (c b).1 (c b').1
        have y := hH _ a.2 i u (c b).2 (c b').2
        linear_combination y - x
      simp only at e e'
      linear_combination -e - e'
  obtain ⟨η, hη⟩ := lat_H2a (fun j v => Λ (j, v + ev (j + 1) + ev (j + 2))) fun v => by
    have e j : v + ev j + ev (j + 1) + ev (j + 2) = v + ev 0 + ev 1 + ev 2 := by
      fin_cases j <;> simp <;> abel
    have e' j : v + ev (j + 1) + ev (j + 2) = v + ev 0 + ev 1 + ev 2 - ev j := by
      rw [← e j]; abel
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    simpa only [neg_sub, e, e'] using hcyc (v + ev 0 + ev 1 + ev 2)
  have hsq l v (h1 : v ∈ S) (h2 : v + ev (l + 1) ∈ S) (h3 : v + ev (l + 2) ∈ S)
      (h4 : v + ev (l + 1) + ev (l + 2) ∈ S) :
      η (l + 1) v + η (l + 2) (v + ev (l + 1)) = η (l + 2) v + η (l + 1) (v + ev (l + 2)) := by
    have h := hη (l, v)
    rw [show Λ _ = 0 from by_contra fun hc => not_edge h1 h2 h3 h4 (hΛ _ hc).1] at h
    simp only [coB] at h
    linear_combination h
  refine ⟨η, fun i j v hij h1 h2 h3 h4 => ?_, fun h0 => hne ?_⟩
  · obtain ⟨l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :
        ∃ l, (i = l + 1 ∧ j = l + 2) ∨ (i = l + 2 ∧ j = l + 1) := by
      clear * - hij; revert i j; decide
    · exact hsq l v h1 h2 h3 h4
    · exact (hsq l v h1 h3 h2 (by rwa [add_right_comm])).symm
  -- the pairing
  let F (w : Pt) (i : Fin 3) (v : Pt) : k := indI k S inn w * (η i v * H w (v + ev i))
  have hF := sum_coB F fun i c c' =>
    (hfin.preimage (add_left_injective c).injOn).subset fun v hv => by
      by_contra h
      exact hv (mul_eq_zero_of_left (ite_eq_right h) _)
  let e : Fin 3 × Pt ≃ Fin 3 × Pt :=
    .prodShear (.refl _) fun l => .addRight (ev (l + 1) + ev (l + 2))
  let g (q : Fin 3 × Pt) : k := Λ q * (H (q.2 + ev q.1) q.2 - H q.2 q.2)
  have hg : Function.support g ⊆ Λ.support := fun q hq =>
    Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hq)
  have key q : jumpB (indI k S inn) q * cupB η ζ q =
      g (e q) - jumpB (fun w => coB (F w) q) q := by
    obtain ⟨l, v⟩ := q
    have c := corners l v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at c
    obtain ⟨c1, c2, c3, c4⟩ := c
    have key {w} (c1 : Corner (v + ev (l + 1)) w) (c2 : Corner (v + ev (l + 2)) w)
        (c3 : Corner (v + ev (l + 1) + ev (l + 2)) w)
        (c4 : Corner (v + ev (l + 2) + ev (l + 1)) w) : indI k S inn w * cupB η ζ (l, v) =
        indI k S inn w * H w (v + ev (l + 1) + ev (l + 2)) * coB η (l, v) - coB (F w) (l, v) := by
      by_cases hw : Bdry S w ∧ inn w
      · have e1 := hH w hw _ _ c1 c3
        have e2 := hH w hw _ _ c2 c4
        simp only [coB, cupB, F]
        rw [add_right_comm v (ev (l + 2))] at *
        linear_combination indI k S inn w * (η (l + 1) v * e1 - η (l + 2) v * e2)
      · simp [coB, F, indI, hw]
    dsimp only [jumpB]
    rw [sub_mul, key c1.1 c2.1 c3.1 c4.1, key c1.2 c2.2 c3.2 c4.2, hη,
      show e (l, v) = (l, v + ev (l + 1) + ev (l + 2)) by simp [e, add_assoc]]
    dsimp only [g]
    by_cases hq : Λ (l, v + ev (l + 1) + ev (l + 2)) = 0
    · simp only [hq]; ring
    · have h := hT (hΛ _ hq)
      simp only [indI, h, and_self, ite_true]; ring
  have h2 : Function.HasFiniteSupport g := Λ.support.finite_toSet.subset hg
  have h1 : omega k S inn η ζ = _ := finsum_congr key
  rw [finsum_sub_distrib (h2.fun_comp_of_injective e.injective) hF.1, hF.2, sub_zero,
    finsum_comp_equiv e, h0, finsum_eq_sum_of_support_subset g hg] at h1
  exact h1.symm

/-! ## The end of the tower -/

section TowerEnd

open LCov (Corner Bdry BdryEdge)
open Finsupp (single supported linearCombination)

private theorem supp_mono {k β : Type} [CommRing k] {s t : Set β} {x : β →₀ k}
    (hx : x ∈ supported k k s) (h : ∀ b ∈ s, b ∈ t) : x ∈ supported k k t :=
  Finsupp.supported_mono h hx

section Chains

variable {k : Type} [Field k] {Q Q' : Type} [PartialOrder Q] [PartialOrder Q'] {n : ℕ}
  {Γ : Type} [Group Γ]

/-- The cap product with the coboundary of `f`: the first edge is evaluated. -/
private noncomputable def capL (f : Q → k) (n : ℕ) : OCh k Q (n + 1) →ₗ[k] OCh k Q n :=
  linearCombination k fun s =>
    (f (s 1) - f (s 0)) • single ((Fin.succAboveOrderEmb 0).trans s) 1

private noncomputable def ev1 (g : Q → k) : OCh k Q 1 →ₗ[k] k :=
  linearCombination k fun s => g (s 1) - g (s 0)

/-- The map of chains of an embedding. -/
private noncomputable def chJ (j : Q ↪o Q') : OCh k Q n →ₗ[k] OCh k Q' n :=
  Finsupp.lmapDomain k k fun s => s.trans j

private theorem hom_ext1 {V : Type} [AddCommGroup V] [Module k V] {F G : OCh k Q n →ₗ[k] V}
    (h : ∀ s, F (single s 1) = G (single s 1)) (x : OCh k Q n) : F x = G x :=
  LinearMap.congr_fun (Finsupp.lhom_ext' fun s => LinearMap.ext_ring (h s)) x

private theorem bd_single1 (s : Fin (n + 1 + 1) ↪o Q) : bd k Q n (single s 1) =
    ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) • single ((Fin.succAboveOrderEmb i).trans s) 1 := by
  simp [bd, LinearMap.sum_apply]

private theorem bd_bd1 (x : OCh k Q (n + 2)) : bd k Q n (bd k Q (n + 1) x) = 0 :=
  Ph_inj (RelEmbedding.refl _) n (by rw [← dd_Ph, ← dd_Ph, dd_dd, map_zero])

private theorem bd1_single (s : Fin (1 + 1 + 1) ↪o Q) : bd k Q 1 (single s 1) =
    single ((Fin.succAboveOrderEmb (0 : Fin 3)).trans s) 1 -
      single ((Fin.succAboveOrderEmb (1 : Fin 3)).trans s) 1 +
      single ((Fin.succAboveOrderEmb (2 : Fin 3)).trans s) 1 := by
  simp [bd_single1, Fin.sum_univ_three, sub_eq_add_neg]

private theorem capL_single (f : Q → k) (s : Fin (n + 1 + 1) ↪o Q) : capL f n (single s 1) =
    (f (s 1) - f (s 0)) • single ((Fin.succAboveOrderEmb 0).trans s) 1 := by
  simp [capL]

private theorem capL_bd (f : Q → k) (x : OCh k Q 3) :
    capL f 1 (bd k Q 2 x) = - bd k Q 1 (capL f 2 x) := by
  refine hom_ext1 (F := capL f 1 ∘ₗ bd k Q 2) (G := -(bd k Q 1 ∘ₗ capL f 2)) (fun s => ?_) x
  have h (i : Fin 3) : (Fin.succAboveOrderEmb 0).trans ((Fin.succAboveOrderEmb i.succ).trans s) =
    (Fin.succAboveOrderEmb i).trans ((Fin.succAboveOrderEmb 0).trans s) := by ext; simp
  rw [LinearMap.comp_apply, bd_single1, Fin.sum_univ_succ, Fin.sum_univ_three]
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, capL_single, map_smul, map_add, h,
    bd1_single]
  match_scalars <;> simp <;> ring!

private theorem cupEv_eq (f g : Q → k) (x : OCh k Q 2) : cupEv f g x = ev1 g (capL f 1 x) := by
  refine hom_ext1 (F := linearCombination k fun s : Fin (2 + 1) ↪o Q =>
    (f (s 1) - f (s 0)) * (g (s 2) - g (s 1))) (G := ev1 g ∘ₗ capL f 1) (fun s => ?_) x
  simp [ev1, capL]; ring!

private theorem chJ_bd (j : Q ↪o Q') (x : OCh k Q (n + 1))
    : bd k Q' n (chJ j x) = chJ j (bd k Q n x) :=
  hom_ext1 (F := bd k Q' n ∘ₗ chJ j) (G := chJ j ∘ₗ bd k Q n)
    (fun s => by simp [bd_single1, chJ]; rfl) x

private theorem chJ_capL (j : Q ↪o Q') (f : Q' → k) (x : OCh k Q (n + 1)) :
    capL f n (chJ j x) = chJ j (capL (fun a => f (j a)) n x) :=
  hom_ext1 (F := capL f n ∘ₗ chJ j) (G := chJ j ∘ₗ capL (fun a => f (j a)) n)
    (fun s => by simp [capL_single, chJ, -Finsupp.smul_single]; rfl) x

section Equiv

variable (τ : Γ →* (Q ≃o Q)) {τ' : Γ →* (Q' ≃o Q')}

private theorem coKer_kill {V : Type} [AddCommGroup V] [Module k V] (F : OCh k Q n →ₗ[k] V)
    (h : ∀ g s, F (single (s.trans (τ g).toOrderEmbedding) 1) = F (single s 1))
    {x : OCh k Q n} (hx : x ∈ coKer k τ ⊤ n) : F x = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker F)).2 ?_ hx
  rintro _ ⟨g, -, y, rfl⟩
  exact (map_sub F _ _).trans <| sub_eq_zero.2 <|
    hom_ext1 (F := F ∘ₗ moveCh k (τ g) n) (fun s => by simpa [moveCh] using h g s) y

private theorem coKer_map {m : ℕ} (G : OCh k Q n →ₗ[k] OCh k Q' m)
    (h : ∀ g y, G (moveCh k (τ g) n y) = moveCh k (τ' g) m (G y))
    {x : OCh k Q n} (hx : x ∈ coKer k τ ⊤ n) : G x ∈ coKer k τ' ⊤ m := by
  refine (Submodule.span_le (p := (coKer k τ' ⊤ m).comap G)).2 ?_ hx
  rintro _ ⟨g, hg, y, rfl⟩
  exact Submodule.subset_span ⟨g, hg, G y, (map_sub G _ _).trans (congrArg (· - G y) (h g y))⟩

private theorem bd_coKer {x : OCh k Q (n + 1)} (hx : x ∈ coKer k τ ⊤ (n + 1)) :
    bd k Q n x ∈ coKer k τ ⊤ n :=
  coKer_map τ _ (fun _ => chJ_bd _) hx

private theorem capL_coKer {χ : Γ → k} {f : Q → k} (hf : ∀ g q, f (τ g q) = χ g + f q)
    {x : OCh k Q (n + 1)} (hx : x ∈ coKer k τ ⊤ (n + 1)) : capL f n x ∈ coKer k τ ⊤ n :=
  coKer_map τ _ (fun g y => (chJ_capL _ f y).trans <| by simp [capL, hf]; rfl) hx

/-- A two-cochain that is the coboundary of an invariant one-cochain kills relative cycles. -/
private theorem coc_kill (Φ : OCh k Q 2 →ₗ[k] k) (μ : (Fin (1 + 1) ↪o Q) → k)
    (h1 : ∀ g s, μ (s.trans (τ g).toOrderEmbedding) = μ s)
    (h2 : ∀ s, Φ (single s 1) = linearCombination k μ (bd k Q 1 (single s 1)))
    {x : OCh k Q 2} (hx : bd k Q 1 x ∈ coKer k τ ⊤ 1) : Φ x = 0 :=
  (hom_ext1 (G := linearCombination k μ ∘ₗ bd k Q 1) h2 x).trans
    (coKer_kill τ (linearCombination k μ) (fun g s => by simp [h1]) hx)

/-- Change of the first potential. -/
private theorem capL_indep {χ : Γ → k} {f f' : Q → k} (hf : ∀ a q, f (τ a q) = χ a + f q)
    (hf' : ∀ a q, f' (τ a q) = χ a + f' q) (Λ : OCh k Q 1 →ₗ[k] k)
    (h1 : ∀ x ∈ coKer k τ ⊤ 1, Λ x = 0) (h2 : ∀ y, Λ (bd k Q 1 y) = 0) {x : OCh k Q 2}
    (hx : bd k Q 1 x ∈ coKer k τ ⊤ 1) : Λ (capL f 1 x) = Λ (capL f' 1 x) := by
  refine sub_eq_zero.1 (coc_kill τ (Λ ∘ₗ capL f 1 - Λ ∘ₗ capL f' 1)
    (fun s => (f (s 0) - f' (s 0)) * Λ (single s 1)) (fun g s => ?_) (fun s => ?_) hx)
  · have := h1 _ (Submodule.subset_span ⟨g, trivial, single s 1, rfl⟩)
    simp [moveCh, sub_eq_zero] at this
    simp [hf, hf', this]
  · have := h2 (single s 1)
    simp only [bd1_single, map_add, map_sub] at this
    simp [bd1_single, capL_single, -Finsupp.smul_single]
    linear_combination (norm := ring1!) (f' (s 0) - f (s 0)) * this

/-- The cup evaluation is skew-symmetric (`cupEv f g x = - cupEv g f x`) on quotient 2-cycles. -/
private theorem cupEv_swap {χ ψ : Γ → k} {f g : Q → k} (hf : ∀ a q, f (τ a q) = χ a + f q)
    (hg : ∀ a q, g (τ a q) = ψ a + g q) {x : OCh k Q 2}
    (hx : bd k Q 1 x ∈ coKer k τ ⊤ 1) : cupEv f g x = - cupEv g f x := by
  rw [cupEv_eq, cupEv_eq, eq_neg_iff_add_eq_zero]
  refine coc_kill τ (ev1 g ∘ₗ capL f 1 + ev1 f ∘ₗ capL g 1)
    (fun s => - ((f (s 1) - f (s 0)) * (g (s 1) - g (s 0)))) (fun a s => ?_) (fun s => ?_) hx
  · simp [hf, hg]
  · simp [bd1_single, capL_single, ev1]
    ring!

/-- Change of the second potential. -/
private theorem cupEv_indep {χ ψ : Γ → k} {f g g' : Q → k} (hf : ∀ a q, f (τ a q) = χ a + f q)
    (hg : ∀ a q, g (τ a q) = ψ a + g q) (hg' : ∀ a q, g' (τ a q) = ψ a + g' q) {x : OCh k Q 2}
    (hx : bd k Q 1 x ∈ coKer k τ ⊤ 1) : cupEv f g x = cupEv f g' x := by
  rw [cupEv_eq, cupEv_eq]
  refine sub_eq_zero.1 (coc_kill τ (ev1 g ∘ₗ capL f 1 - ev1 g' ∘ₗ capL f 1)
    (fun s => (f (s 1) - f (s 0)) * (g' (s 1) - g (s 1))) (fun a s => ?_) (fun s => ?_) hx)
  · simp [hf, hg, hg']
  · simp [bd1_single, capL_single, ev1]
    ring!

/-- The product kills boundaries and the kernel of the projection. -/
private theorem cupEv_null {χ ψ : Γ → k} {f g : Q → k} (hf : ∀ a q, f (τ a q) = χ a + f q)
    (hg : ∀ a q, g (τ a q) = ψ a + g q) {x : OCh k Q 2} {v : OCh k Q 3}
    (h : x - bd k Q 2 v ∈ coKer k τ ⊤ 2) : cupEv f g x = 0 := by
  have h0 (y : OCh k Q 2) : ev1 g (bd k Q 1 y) = 0 :=
    hom_ext1 (F := ev1 g ∘ₗ bd k Q 1) (G := 0) (fun s => by simp [bd1_single, ev1]; ring!) y
  have := coKer_kill τ (ev1 g) (fun a s => by simp [ev1, hg]) (capL_coKer τ hf h)
  rwa [map_sub, map_sub, capL_bd, map_neg, h0, neg_zero, sub_zero, ← cupEv_eq] at this

/-- An equivariant function exists for every homomorphism to the coefficients. -/
private theorem exists_potential (hfree : ∀ g q, τ g q = q → g = 1) (χ : Γ → k)
    (hχ : ∀ g h, χ (g * h) = χ g + χ h) : ∃ f : Q → k, ∀ g q, f (τ g q) = χ g + f q := by
  obtain ⟨s, hs⟩ := Delta.exists_equivariant (G := Γ) (E := Q)
    { toFun := fun g => (τ g).toEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl } hfree
  exact ⟨χ ∘ s, fun g q => (congrArg χ (hs g q)).trans (hχ _ _)⟩

/-- A functional on one-chains that kills boundaries and the kernel of the projection comes from
a homomorphism. -/
private theorem functional_potential (hQ : Acyc k Q) (φ : OCh k Q 1 →ₗ[k] k)
    (h1 : ∀ x ∈ coKer k τ ⊤ 1, φ x = 0) (h2 : ∀ y, φ (bd k Q 1 y) = 0) :
    ∃ (y : Γ → k) (f : Q → k), (∀ g h, y (g * h) = y g + y h) ∧ (∀ g q, f (τ g q) = y g + f q) ∧
      φ = ev1 f := by
  obtain ⟨⟨q₀⟩, h3, h4⟩ := hQ
  have h5 (z) (hz : bd k Q 0 z = 0) : φ z = 0 := by obtain ⟨y, rfl⟩ := h4 0 z hz; exact h2 y
  let pt (q : Q) : OCh k Q 0 :=
    single (OrderEmbedding.ofStrictMono (fun _ => q) fun a b h => by omega) 1
  have hp (t) : single t 1 = pt (t 0) := congrArg (single · 1) (by ext i; fin_cases i; rfl)
  have hb (s) : bd k Q 0 (single s 1) = pt (s 1) - pt (s 0) := by
    simp [bd_single1, Fin.sum_univ_two, hp, sub_eq_add_neg]
  choose Y hY using fun q => h3 (pt q - pt q₀) (by simp [pt, Finsupp.sum_sub_index])
  have key (g q) : φ (Y (τ g q)) = φ (Y (τ g q₀)) + φ (Y q) := by
    have h (q) : chJ (τ g).toOrderEmbedding (pt q) = pt (τ g q) := by simp [chJ, pt]; rfl
    have h := h5 (Y (τ g q) - Y (τ g q₀) - moveCh k (τ g) 1 (Y q)) (by
      rw [map_sub, map_sub, hY, hY, moveCh, ← chJ, chJ_bd, hY, map_sub, h, h]; abel)
    have := h1 _ (Submodule.subset_span ⟨g, trivial, Y q, rfl⟩)
    rw [map_sub] at h this
    rw [map_sub] at h
    linear_combination h + this
  refine ⟨fun g => φ (Y (τ g q₀)), fun q => φ (Y q), fun g h => ?_, key, ?_⟩
  · exact (congrArg (fun q => φ (Y q)) (by rw [map_mul]; rfl)).trans (key g (τ h q₀))
  · refine LinearMap.ext (hom_ext1 fun s => ?_)
    have := h5 (single s 1 - Y (s 1) + Y (s 0)) (by simp [hb, hY])
    simp at this
    simp [ev1]
    linear_combination this

end Equiv

section Maps

private theorem trans_inj (j : Q ↪o Q') : Function.Injective fun s
    : Fin (n + 1) ↪o Q => s.trans j :=
  fun s t h => by ext i; exact j.injective (DFunLike.congr_fun h i)

variable {τ : Γ →* (Q ≃o Q)} {τ' : Γ →* (Q' ≃o Q')} {j : Q ↪o Q'}
  (hj : ∀ g a, j (τ g a) = τ' g (j a))
include hj

private theorem chJ_coKer {x : OCh k Q n} (hx : x ∈ coKer k τ ⊤ n) : chJ j x ∈ coKer k τ' ⊤ n :=
  coKer_map τ _ (fun g => hom_ext1 (F := chJ j ∘ₗ moveCh k (τ g) n)
    (G := moveCh k (τ' g) n ∘ₗ chJ j) fun s => by
      simpa [chJ, moveCh] using congrArg (single · 1) (RelEmbedding.ext fun i => hj g (s i))) hx

private theorem chJ_coKer_inj {x : OCh k Q n} (hx : chJ j x ∈ coKer k τ' ⊤ n)
    : x ∈ coKer k τ ⊤ n := by
  have := coKer_map τ' (τ' := τ)
    (Finsupp.lcomapDomain (fun s => s.trans j) (trans_inj j)) (fun g y => ?_) hx
  · convert this
    exact (Finsupp.comapDomain_mapDomain _ (trans_inj j) x).symm
  · ext s
    obtain ⟨t, rfl⟩ : ∃ t, s = t.trans (τ g).toOrderEmbedding :=
      ⟨s.trans (τ g⁻¹).toOrderEmbedding, by ext; simp⟩
    have e : (t.trans (τ g).toOrderEmbedding).trans j = (t.trans j).trans (τ' g).toOrderEmbedding :=
      RelEmbedding.ext fun i => hj g (t i)
    change Finsupp.mapDomain _ y (RelEmbedding.trans _ j) = Finsupp.mapDomain _ _ _
    rw [e, Finsupp.mapDomain_apply_of_injective (trans_inj _),
      Finsupp.mapDomain_apply_of_injective (trans_inj _)]; rfl

end Maps

private theorem cupEv_chJ (j : Q ↪o Q') (f g : Q' → k) (x : OCh k Q 2) :
    cupEv f g (chJ j x) = cupEv (fun a => f (j a)) (fun a => g (j a)) x := by
  simp [cupEv, chJ, Finsupp.sum_mapDomain_index, add_mul]

private theorem chJ_supp (j : Q ↪o Q') {G : Set Q'} (h : ∀ a, j a ∈ G) (x : OCh k Q n) :
    chJ j x ∈ supported k k {t : Fin (n + 1) ↪o Q' | ∀ i, t i ∈ G} :=
  ca_map_mem .univ (chJ j) _ (fun s _ => by
    simpa [chJ] using Finsupp.single_mem_supported k 1 fun i => h (s i)) x (by simp)

private theorem capL_supp (f : Q → k) {G : Set Q} {x : OCh k Q (n + 1)}
    (hx : x ∈ supported k k {t : Fin (n + 1 + 1) ↪o Q | ∀ i, t i ∈ G}) :
    capL f n x ∈ supported k k {t : Fin (n + 1) ↪o Q | ∀ i, t i ∈ G} := by
  refine ca_map_mem _ (capL f n) _ (fun s hs => ?_) x hx
  rw [capL_single]
  exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ fun i => hs _)

private theorem exists_stage (F : ℕ → Set Q) (hm : Monotone F) (hc : ∀ q, ∃ m, q ∈ F m)
    (x : OCh k Q n) :
    ∃ m, x ∈ supported k k {t : Fin (n + 1) ↪o Q | ∀ i, t i ∈ F m} := by
  choose m h using hc
  exact ⟨x.support.sup fun s => Finset.univ.sup fun i => m (s i), fun s hs i =>
    hm ((Finset.le_sup (f := fun i => m (s i)) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun s : Fin (n + 1) ↪o Q => Finset.univ.sup fun i => m (s i)) hs)) (h _)⟩

end Chains
namespace LCov

/-- The trivial cover. -/
private def triv (S : Set Pt) : LCov S Unit where
  X := S
  pr := Subtype.val
  pr_mem x := x.2
  pr_surj v hv := ⟨⟨v, hv⟩, rfl⟩
  ρ := 1
  pr_ρ _ _ := rfl
  free _ _ _ := rfl
  trans x x' h := ⟨1, Subtype.ext h⟩
  N i x y := y.1 = x.1 + ev i
  N_pr _ _ _ h := h
  N_ex i x h := ⟨⟨_, h⟩, rfl, fun _ hy => Subtype.ext hy⟩
  N_ex' i y h := ⟨⟨_, h⟩, by simp, fun x hx => Subtype.ext (eq_sub_of_add_eq hx.symm)⟩
  N_ρ _ _ _ _ h := h
  sq i j x y z w _ h1 h2 h3 _ := by rw [h3, h1, h2, add_right_comm]

variable {S : Set Pt} {Γ : Type} [Group Γ] (C : LCov S Γ)

private def prS (x : C.X) : (triv S).X := ⟨C.pr x, C.pr_mem x⟩

/-- The image of a cell in the cell poset of the trivial cover. -/
private def proj (A : C.Cell) : (triv S).Cell :=
  ⟨C.prS '' A.1, Subtype.val_injective.injOn, by
    obtain ⟨a, J, h⟩ := A.2.2.1
    exact ⟨a, J, (Set.image_image ..).trans h⟩, fun _ _ _ _ _ h => h⟩

private theorem proj_image (A : C.Cell) : (triv S).pr ''
    (C.proj A).1 = C.pr '' A.1 := Set.image_image ..

private theorem prS_inj (A : C.Cell) : Set.InjOn C.prS A.1 :=
  fun _ hx _ hy h => A.2.1 hx hy (congrArg Subtype.val h)

private theorem cell_eq {A B : C.Cell} {x : C.X} (hA : x ∈ A.1) (hB : x ∈ B.1)
    (h : C.proj A = C.proj B) :
    A = B :=
  have h : C.pr '' A.1 = C.pr '' B.1 := by rw [← proj_image, h, proj_image]
  Subtype.ext ((C.cell_sub hA hB h).antisymm (C.cell_sub hB hA h.symm))

private theorem bas_proj (A : C.Cell) : (triv S).bas (C.proj A) = C.bas A := by
  have h := C.proj_image A
  rw [image_box, image_box] at h
  have h1 := (box_dirs h.le).antisymm (box_dirs h.ge)
  rw [h1] at h
  exact box_eq h.le

private theorem exists_bas (A : C.Cell) : ∃ x ∈ A.1, C.pr x = C.bas A :=
  (C.image_box A).symm.subset (mem_box _ _)

private theorem proj_act (g : Γ) (A : C.Cell) : C.proj (C.actHom g A) = C.proj A :=
  Subtype.ext ((Set.image_image ..).trans
    (Set.image_congr fun x _ => Subtype.ext (C.pr_ρ g x)))

/-- The image of a simplex. -/
private def projS {n : ℕ} (s : Fin (n + 1) ↪o C.Cell) : Fin (n + 1) ↪o (triv S).Cell :=
  OrderEmbedding.ofStrictMono (fun i => C.proj (s i)) fun _ _ h =>
    ((C.prS_inj _).image_ssubset_image_iff (s.strictMono h).le subset_rfl).2 (s.strictMono h)

private theorem projS_lift {n : ℕ} (t : Fin (n + 1) ↪o (triv S).Cell) : ∃ s, C.projS s = t := by
  let B := t (Fin.last n)
  obtain ⟨x, hx⟩ := C.pr_surj ((triv S).bas B)
    ((triv S).cell_sub_S ((triv S).image_box B ▸ mem_box _ _))
  obtain ⟨A, hA, -, hp⟩ := C.cell_ex x ((triv S).dirs B) (by
    rw [hx, ← image_box]; exact (triv S).cell_sub_S)
  have hB : C.prS '' A = B.1 := Set.image_injective.2 Subtype.val_injective
    ((Set.image_image ..).trans (hp.trans (hx ▸ ((triv S).image_box B).symm)))
  have h i : C.prS '' (A ∩ C.prS ⁻¹' (t i).1) = (t i).1 := by
    rw [Set.image_inter_preimage, Set.inter_eq_right, hB]
    exact t.monotone (Fin.le_last i)
  have hc i : C.IsCell (A ∩ C.prS ⁻¹' (t i).1) :=
    ⟨hA.1.mono Set.inter_subset_left, (t i).2.2.1.imp fun a => .imp fun J e =>
      (Set.image_image Subtype.val C.prS _).symm.trans ((congrArg _ (h i)).trans e),
      fun l x hx y hy => hA.2.2 l x hx.1 y hy.1⟩
  exact ⟨OrderEmbedding.ofMapLEIff (fun i => ⟨_, hc i⟩) fun a b =>
    ⟨fun e => t.le_iff_le.1 (((h a).symm.trans_le (Set.image_mono e)).trans (h b).le),
      fun e => Set.inter_subset_inter_right _ (Set.preimage_mono (t.monotone e))⟩,
    RelEmbedding.ext fun i => Subtype.ext (h i)⟩

private theorem projS_fiber {n : ℕ} {s t : Fin (n + 1) ↪o C.Cell} (h : C.projS s = C.projS t) :
    ∃ g, t = s.trans (C.actHom g).toOrderEmbedding := by
  have h1 i : C.proj (s i) = C.proj (t i) := DFunLike.congr_fun h i
  obtain ⟨x, hx, -⟩ := C.exists_bas (s 0)
  obtain ⟨y, hy, e⟩ := (congrArg Subtype.val (h1 0)).subset ⟨x, hx, rfl⟩
  obtain ⟨g, rfl⟩ := C.trans x y (congrArg Subtype.val e).symm
  exact ⟨g, RelEmbedding.ext fun i => C.cell_eq (t.monotone (Fin.zero_le i) hy)
    ⟨x, s.monotone (Fin.zero_le i) hx, rfl⟩ ((h1 i).symm.trans (C.proj_act g _).symm)⟩

variable {k : Type} [Field k] {n : ℕ}

/-- The projection on chains. -/
private noncomputable def Pr : OCh k C.Cell n →ₗ[k] OCh k (triv S).Cell n :=
  Finsupp.lmapDomain k k C.projS

private theorem Pr_bd (x : OCh k C.Cell (n + 1)) : C.Pr (bd k _ n x) = bd k _ n (C.Pr x) :=
  hom_ext1 (F := C.Pr ∘ₗ bd k _ n) (G := bd k _ n ∘ₗ C.Pr)
    (fun s => by simp [Pr, bd_single1]; rfl) x

private theorem Pr_surj (y : OCh k (triv S).Cell n) : ∃ x, C.Pr x = y :=
  Finsupp.mapDomain_surjective C.projS_lift y

private theorem Pr_of_mem {x : OCh k C.Cell n} (hx : x ∈ coKer k C.actHom ⊤ n) : C.Pr x = 0 :=
  coKer_kill C.actHom _ (fun g s => by
    simpa [Pr] using congrArg (single · 1) (RelEmbedding.ext fun i => C.proj_act g (s i))) hx

private theorem mem_of_Pr {x : OCh k C.Cell n} (hx : C.Pr x = 0) : x ∈ coKer k C.actHom ⊤ n := by
  choose l hl using C.projS_lift (n := n)
  have := hom_ext1 (F := (coKer k C.actHom ⊤ n).mkQ ∘ₗ Finsupp.lmapDomain k k l ∘ₗ C.Pr)
    (G := (coKer k C.actHom ⊤ n).mkQ) (fun s => ?_) x
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero, map_zero] at this
    exact (Submodule.Quotient.mk_eq_zero _).1 this.symm
  · obtain ⟨g, hg⟩ := C.projS_fiber (hl (C.projS s)).symm
    exact (Submodule.Quotient.eq _).2
      (Submodule.subset_span ⟨g, trivial, single s 1, by simp [Pr, moveCh, hg]⟩)

end LCov

namespace LCov

variable {S : Set Pt} {p : ℕ} {J : Pt → ZMod p} {k : Fin 3} {v : Pt}

/-- The jump of `J` along the primal edge dual to a square. -/
private def jmp (J : Pt → ZMod p) (k : Fin 3) (v : Pt) : ZMod p := J (v + 1) - J (v + 1 - ev k)

private theorem ev_one (k : Fin 3) (v : Pt) : v + ev (k + 1) + ev (k + 2) = v + 1 - ev k := by
  ext m; fin_cases k <;> fin_cases m <;> simp [ev]

private theorem bdryEdge_iff : BdryEdge S (v + 1 - ev k) k ↔ ¬ box v {k + 1, k + 2} ⊆ S := by
  have h u : u ∈ box v {k + 1, k + 2} ↔ Corner u (v + 1 - ev k) ∧ Corner u (v + 1) := by
    fin_cases k <;> simp [box, Corner, ev, Fin.forall_fin_succ] <;> omega
  simp [BdryEdge, Set.not_subset, h, and_assoc]

/-- The predecessor value for the trivial cover. -/
private theorem prev_triv (i : Fin 3) {g : Pt → ZMod p} (h0 : ∀ v, v ∉ S → g v = 0)
    (x : (triv S).X) :
    (triv S).prev i (fun x => g x.1) x = g (x.1 - ev i) := by
  rw [prev]
  split_ifs with h
  · exact congrArg g (eq_sub_of_add_eq h.choose_spec.symm)
  · exact (h0 _ fun h' => h ⟨⟨_, h'⟩, (sub_add_cancel _ _).symm⟩).symm

private theorem jmp_box (hJ : ∀ w k, BdryEdge S w k → J w = J (w + ev k)) (h : jmp J k v ≠ 0) :
    box v {k + 1, k + 2} ⊆ S := by
  by_contra hS
  exact h (by rw [jmp, hJ _ _ (bdryEdge_iff.2 hS), sub_add_cancel, sub_self])

private theorem jmp_chain (hS : S.Finite) (hJ : ∀ w k, BdryEdge S w k → J w = J (w + ev k)) :
    (triv S).IsChain₂ fun k x => jmp J k x.1 :=
  have : Finite (triv S).X := hS
  ⟨fun _ => Set.toFinite _, fun _ x hx => (triv S).good_around (x := x) (jmp_box hJ hx)⟩

private theorem jmp_closed (hJ : ∀ w k, BdryEdge S w k → J w = J (w + ev k)) (i : Fin 3)
    (x : (triv S).X) :
    (jmp J (i + 2) x.1 - (triv S).prev (i + 1) (fun x => jmp J (i + 2) x.1) x) -
      (jmp J (i + 1) x.1 - (triv S).prev (i + 2) (fun x => jmp J (i + 1) x.1) x) = 0 := by
  have h0 k v (hv : v ∉ S) : jmp J k v = 0 := by_contra fun h => hv (jmp_box hJ h (mem_box _ _))
  rw [prev_triv _ (h0 _), prev_triv _ (h0 _)]
  simp only [jmp, sub_add_eq_add_sub, sub_right_comm _ (ev (i + 2)) (ev (i + 1))]; ring

/-- Every closed two-chain of the region is a multiple of the surface round the inner component
plus a boundary. -/
private theorem lattice_rep (hS : S.Finite) {inn : Pt → Prop}
    (htwo : ∀ (f : Pt → ℤ), (∀ w k, BdryEdge S w k → f w = f (w + ev k)) →
      ∀ w w', Bdry S w → Bdry S w' → (inn w ↔ inn w') → f w = f w')
    (z : Fin 3 → (triv S).X → ZMod p) (hz : (triv S).IsChain₂ z) (hc : (triv S).Closed₂ z) :
    ∃ (c : ZMod p) (z' : Fin 3 → (triv S).X → ZMod p), (triv S).IsChain₂ z' ∧
      (triv S).Bounds z' ∧ z = c • (fun k x => jmp (indI (ZMod p) S inn) k x.1) + z' := by
  classical
  obtain ⟨Z, rfl, hZ⟩ : ∃ Z : Fin 3 → Pt → ZMod p, (fun k x => Z k x.1) = z ∧
      ∀ k v, v ∉ S → Z k v = 0 :=
    ⟨fun k => Function.extend Subtype.val (z k) 0, by
      ext k x; exact Subtype.val_injective.extend_apply _ _ _,
      fun k v hv => Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hv (hx ▸ x.2)⟩
  have hb k v (h : Z k v ≠ 0) : box v {k + 1, k + 2} ⊆ S := by
    have hv : v ∈ S := by_contra fun h' => h (hZ k v h')
    obtain ⟨q, hq⟩ := hz.2 k ⟨v, hv⟩ h
    exact (triv S).around_box hq
  have H i v : Z (i + 2) v - Z (i + 2) (v - ev (i + 1)) -
      (Z (i + 1) v - Z (i + 1) (v - ev (i + 2))) = 0 := by
    by_cases h : v ∈ S ∧ v + ev i ∈ S
    · linear_combination (norm := ring1!) hc i ⟨v, h.1⟩ ⟨_, h.2⟩ rfl +
        prev_triv (i + 1) (hZ (i + 2)) ⟨v, h.1⟩ - prev_triv (i + 2) (hZ (i + 1)) ⟨v, h.1⟩
    · have key k u (h1 : v ∈ box u {k + 1, k + 2}) (h2 : v + ev i ∈ box u {k + 1, k + 2}) :
        Z k u = 0 := by_contra fun h0 => h ⟨hb _ _ h0 h1, hb _ _ h0 h2⟩
      rw [key, key, key, key, sub_self] <;> intro m <;> fin_cases i <;> fin_cases m <;>
        simp [ev]
  have H' i v : Z i (v + ev i - 1) + Z (i + 1) (v + ev i + ev (i + 1) - 1) =
      Z (i + 1) (v + ev (i + 1) - 1) + Z i (v + ev (i + 1) + ev i - 1) := by
    have := H (i + 2) (v + ev i + ev (i + 1) - 1)
    rw [f21, f22, show v + ev i + ev (i + 1) - 1 - ev i = v + ev (i + 1) - 1 by abel,
      show v + ev i + ev (i + 1) - 1 - ev (i + 1) = v + ev i - 1 by abel] at this
    rw [add_right_comm v _ (ev i)]
    linear_combination this
  obtain ⟨M, hM⟩ := lat_H1 (fun k w => Z k (w + ev k - 1)) fun i j v => by
    rcases fin3 i j with rfl | rfl | rfl
    · rfl
    · exact H' i v
    · simpa only [f21] using (H' (i + 2) v).symm
  have hMe w k (h : BdryEdge S w k) : M w = M (w + ev k) := by
    have h0 : Z k (w + ev k - 1) = 0 := by_contra fun h0 => (bdryEdge_iff (S := S)).1
      (by rwa [sub_add_cancel, add_sub_cancel_right]) (hb _ _ h0)
    linear_combination hM k w - h0
  have hcon w w' (hw : Bdry S w) (hw' : Bdry S w') (hi : inn w ↔ inn w') : M w = M w' := by
    have h := htwo (fun u => if M u = M w then 1 else 0) (fun u k hu => by rw [hMe u k hu]) w w'
      hw hw' hi
    by_contra hne
    simp [Ne.symm hne] at h
  obtain ⟨g, hg⟩ : ∃ g : Prop → ZMod p, ∀ w, Bdry S w → M w = g (inn w) :=
    ⟨fun P => if h : ∃ w, Bdry S w ∧ (inn w ↔ P) then M h.choose else 0, fun w hw => by
      have h : ∃ w', Bdry S w' ∧ (inn w' ↔ inn w) := ⟨w, hw, .rfl⟩
      simp only [h, dite_true]
      exact hcon _ _ hw h.choose_spec.1 h.choose_spec.2.symm⟩
  let N w := M w - g False - (g True - g False) * indI (ZMod p) S inn w
  have hN w (hw : Bdry S w) : N w = 0 := by
    by_cases hi : inn w <;> simp [N, hg w hw, indI, hi, hw]
  refine ⟨g True - g False, fun k x => jmp N k x.1, jmp_chain hS fun w k ⟨u, h1, h2, h3⟩ => ?_,
    ⟨fun x => - N (x.1 + 1), ?_, fun x hx v hv => ?_, fun k x => ?_⟩, ?_⟩
  · rw [hN _ ⟨u, h1, h3⟩, hN _ ⟨u, h2, h3⟩]
  · have : Finite (triv S).X := hS
    exact Set.toFinite _
  · exact by_contra fun h => hx <| neg_eq_zero.2 <| hN _
      ⟨v, fun i => (hv i).symm.imp Eq.symm fun h => congrArg (· + 1) h.symm, h⟩
  · rw [prev_triv k (g := fun v => - N (v + 1)) fun v hv =>
      neg_eq_zero.2 (hN _ ⟨v, fun _ => .inr rfl, hv⟩)]
    simp only [jmp, sub_add_eq_add_sub]; ring
  · ext k x
    have := hM k (x.1 + 1 - ev k)
    rw [sub_add_cancel, add_sub_cancel_right] at this
    simp [this, jmp, N]; ring

end LCov

namespace LCov

variable {S : Set Pt} {Γ : Type} [Group Γ] (C : LCov S Γ) {p : ℕ}

/-- The subdivision of a closed two-chain is a cycle. -/
private theorem sqCh_cycle (z : Fin 3 → C.X → ZMod p) (hz : C.IsChain₂ z) (hc : ∀ i x,
      (z (i + 2) x - C.prev (i + 1) (z (i + 2)) x) -
        (z (i + 1) x - C.prev (i + 2) (z (i + 1)) x) = 0) :
    bd _ _ 1 (C.sqCh z hz) = 0 := by
  let G : Set (CB C.X) := {b | C.Good b ∧ rk b = 3}
  let W : CB C.X →₀ ZMod p := Finsupp.ofSupportFinite (fun | .f k x => z k x | _ => 0)
    ((Set.finite_iUnion fun k => (hz.1 k).image (CB.f k)).subset fun
      | .f k x, h => Set.mem_iUnion.2 ⟨k, x, h, rfl⟩
      | .o, h | .v _, h | .e _ _, h | .c _, h => absurd rfl h)
  have hW : W ∈ supported _ (ZMod p) G := fun
    | .f k x, h => ⟨C.around_box (hz.2 k x (Finsupp.mem_support_iff.1 h)).choose_spec, rfl⟩
    | .o, h | .v _, h | .e _ _, h | .c _, h => absurd rfl (Finsupp.mem_support_iff.1 h)
  have h2 := ca_map_mem G (C.del (ZMod p)) (supported _ _ {b : CB C.X | rk b = 2})
    (fun b hb => supp_mono (C.del_rk b hb.1) fun b' h => Nat.succ.inj (Eq.trans h hb.2)) W hW
  have hd : C.del (ZMod p) W = 0 := by
    ext b
    cases b with
    | e i x => rw [C.coef_e W hW]; exact hc i x
    | _ => exact (Finsupp.mem_supported' _ _).1 h2 _ (by simp [rk])
  obtain ⟨hz', h1⟩ := C.sdL_eq W hW
  have h3 := ca_eqOn G (dd (ZMod p) C.Cell ∘ₗ C.sdL) (C.sdL ∘ₗ C.del (ZMod p))
    (fun b hb => C.sdL_del b hb.1 hb.2.le) W hW
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hd, map_zero, h1, dd_Ph] at h3
  exact Ph_inj (RelEmbedding.refl _) 1 (h3.trans (map_zero _).symm)

/-- The subdivision of the boundary of a three-chain is a boundary. -/
private theorem sqCh_bounds (z : Fin 3 → C.X → ZMod p) (hz : C.IsChain₂ z) (hb : C.Bounds z) :
    ∃ y, bd _ _ 2 y = C.sqCh z hz := by
  classical
  obtain ⟨c, hc1, hc2, hc3⟩ := hb
  let G : Set (CB C.X) := {b | C.Good b ∧ rk b = 4}
  let I (A : C.Cell) : Set (CB C.X) := {b | rk b = 3 ∧ C.In A.1 b}
  let W : CB C.X →₀ ZMod p := Finsupp.mapDomain CB.c (Finsupp.ofSupportFinite c hc1)
  have hWc x : W (.c x) = c x :=
    Finsupp.mapDomain_apply_of_injective (fun _ _ h => CB.c.inj h) _ x
  have hW : W ∈ supported _ (ZMod p) G := fun b hb => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hb)
    exact ⟨fun v hv => hc2 x (Finsupp.mem_support_iff.1 hx) v fun i => (hv i).imp_right And.right,
      rfl⟩
  have hin b (hb : b ∈ G) : ∃ A : C.Cell, C.del (ZMod p) (single b 1) ∈
      supported _ (ZMod p) (I A) := by
    obtain ⟨A, hA, -⟩ := C.cl_ex b hb.1 (by rintro rfl; exact absurd hb.2 (by simp [rk]))
    refine ⟨A, ?_⟩
    rw [del_single]
    exact supp_mono (C.cbd_mem _ A.2 hA) fun b' h => ⟨Nat.succ.inj (h.1.trans hb.2), h.2⟩
  obtain ⟨hz', h1⟩ := C.sdL_eq (C.del (ZMod p) W) <| ca_map_mem G _ _ (fun b hb => by
    obtain ⟨A, hA⟩ := hin b hb
    exact supp_mono hA fun b' h => ⟨C.good_of_in h.2, h.1⟩) W hW
  obtain ⟨v, hv, hv'⟩ := ca_map_mem G (C.sdL ∘ₗ C.del (ZMod p))
    ((CC (ZMod p) (Set.univ : Set C.Cell)).map (dd (ZMod p) C.Cell)) (fun b hb => by
      obtain ⟨A, hA⟩ := hin b hb
      have h4 := ca_eqOn (I A) (dd (ZMod p) C.Cell ∘ₗ C.sdL) (C.sdL ∘ₗ C.del (ZMod p))
        (fun b' h => C.sdL_del b' (C.good_of_in h.2) h.1.le) _ hA
      rw [LinearMap.comp_apply, LinearMap.comp_apply, C.del_del _ b hb.1, map_zero] at h4
      have h3 : C.sdL (C.del (ZMod p) (single b 1)) ∈ CC (ZMod p) (Set.Iic A) :=
        ca_map_mem (I A) C.sdL _ (fun b' h => C.sdL_mem b' (C.good_of_in h.2) h.1.le
          (by rintro rfl; exact absurd h.1 (by simp [rk])) A h.2) _ hA
      obtain ⟨v, hv, hv'⟩ := ca_ac_Iic A _ h3 h4
      exact ⟨v, CC_mono _ _ (Set.subset_univ _) hv, hv'⟩) W hW
  let f : C.Cell ↪o C.Cell := RelEmbedding.refl _
  obtain ⟨y, h⟩ := Ph_surj f 3 v (by rwa [show Set.range f = Set.univ from Set.range_id])
  refine ⟨y, Ph_inj f 2 ?_⟩
  obtain rfl : z = fun k x => C.del (ZMod p) W (.f k x) := by
    ext k x; rw [C.coef_f W hW]; simpa only [hWc] using hc3 k x
  rw [← dd_Ph, h, dd_pr, hv', LinearMap.comp_apply, h1]
  exact pr_Ph f 2 _

end LCov

namespace LCov

variable {S : Set Pt} {Γ : Type} [Group Γ] (C : LCov S Γ) {k : Type}

/-- A function on a cell that agrees at neighbours is constant. -/
private theorem cell_const (A : C.Cell) (D : C.X → k)
    (hD : ∀ i, ∀ x ∈ A.1, ∀ y ∈ A.1, C.N i x y → D x = D y) : ∀ x ∈ A.1, ∀ y ∈ A.1, D x = D y := by
  obtain ⟨z, hz, ez⟩ := C.exists_bas A
  have key (I : Finset (Fin 3)) : ∀ y ∈ A.1, (∀ i ∉ I, C.pr y i = C.bas A i) → D y = D z := by
    induction I using Finset.induction_on with
    | empty => exact fun y hy h => by rw [A.2.1 hy hz (ez ▸ funext fun i => h i (by simp))]
    | insert i I _ ih =>
      intro y hy h
      by_cases hi : C.pr y i = C.bas A i
      · exact ih y hy fun m hm => if e : m = i then e ▸ hi else h m (by simp [e, hm])
      · have hb m := (C.image_box A).subset ⟨y, hy, rfl⟩ m
        obtain ⟨x, hx, e⟩ : C.pr y - ev i ∈ C.pr '' A.1 := (C.image_box A).superset fun m => by
          have := hb m
          by_cases e : m = i
          · subst e; rw [Pi.sub_apply, ev_same]; omega
          · simpa [ev_ne e] using this
        rw [← hD i x hx y hy (A.2.2.2 i x hx y hy (by rw [e, sub_add_cancel]))]
        refine ih x hx fun m hm => ?_
        rw [e, Pi.sub_apply]
        by_cases e : m = i
        · subst e; rw [ev_same]; have := hb m; omega
        · rw [ev_ne e, h m (by simp [e, hm]), sub_zero]
  exact fun x hx y hy => (key .univ x hx (by simp)).trans (key .univ y hy (by simp)).symm

variable [Field k]

/-- `P` is a potential of `η` on the cell `B`. -/
private def IsPF (η : Fin 3 → Pt → k) (B : (triv S).Cell) (P : Pt → k) : Prop :=
  ∀ i, ∀ x ∈ B.1, ∀ y ∈ B.1, (triv S).N i x y → η i x.1 = P y.1 - P x.1

/-- A closed cochain has potentials on the cells: extend it to the lattice by the projection to
the cell. -/
private theorem exists_pf {η : Fin 3 → Pt → k} (hη : ClosedB S η) (B : (triv S).Cell) :
    ∃ P, IsPF η B P := by
  classical
  obtain ⟨a, J, hB⟩ := B.2.2.1
  let r (t : Pt) : Pt := fun i => if i ∈ J ∧ a i < t i then a i + 1 else a i
  have hS t : r t ∈ S := (triv S).cell_sub_S (hB.superset fun i => by simp only [r]; grind)
  have hr t i : r (t + ev i) = if i ∈ J ∧ t i = a i then r t + ev i else r t := by
    ext m
    by_cases h : m = i
    · subst h; split_ifs <;> simp [r, ev_same] <;> grind
    · split_ifs <;> simp [r, ev_ne h]
  obtain ⟨P, hP⟩ := lat_H1 (fun i t => if i ∈ J ∧ t i = a i then η i (r t) else 0) fun i j t => by
    by_cases hij : i = j
    · rw [hij]
    have := hη i j (r t) hij (hS _)
    simp only [Pi.add_apply, ev_ne hij, ev_ne (Ne.symm hij), add_zero, hr]
    split_ifs with h1 h2 h2
    · exact this (by simpa [hr, h1] using hS (t + ev i)) (by simpa [hr, h2] using hS (t + ev j)) (by
        simpa [hr, h1, h2, ev_ne (Ne.symm hij)] using hS (t + ev i + ev j))
    all_goals simp
  refine ⟨P, fun i x hx y hy h => ?_⟩
  have h1 m : x.1 m = a m ∨ m ∈ J ∧ x.1 m = a m + 1 := hB.subset ⟨x, hx, rfl⟩ m
  have h : y.1 = x.1 + ev i := h
  have h2 : (x.1 + ev i) i = a i ∨ i ∈ J ∧ (x.1 + ev i) i = a i + 1 :=
    h ▸ hB.subset ⟨y, hy, rfl⟩ i
  rw [Pi.add_apply, ev_same] at h2
  have := hP i x.1
  rw [ite_eq_left (by have := h1 i; grind),
    show r x.1 = x.1 from funext fun m => by have := h1 m; grind] at this
  rw [this, h]

end LCov

namespace LCov

variable {S : Set Pt} {Γ : Type} [Group Γ] (C : LCov S Γ) {k : Type} [Field k]
  {ζ η : Fin 3 → Pt → k} {P P' : (triv S).Cell → Pt → k}

/-- The increment of the potentials `P` from the least point of `A` to that of `B`. -/
private noncomputable def inc (P : (triv S).Cell → Pt → k) (A B : (triv S).Cell) : k :=
  P B ((triv S).bas B) - P B ((triv S).bas A)

/-- The one-cochain on the cell poset of a family of potentials. -/
private noncomputable def lam (P : (triv S).Cell → Pt → k) : OCh k (triv S).Cell 1 →ₗ[k] k :=
  linearCombination k fun s => inc P (s 0) (s 1)

private theorem lam_bd (hP : ∀ B, IsPF η B (P B)) (x : OCh k (triv S).Cell 2) :
    lam P (bd k _ 1 x) = 0 := by
  refine hom_ext1 (F := lam P ∘ₗ bd k _ 1) (G := 0) (fun s => ?_) x
  have h01 : s 0 ≤ s 1 := s.monotone (by decide)
  have h12 : s 1 ≤ s 2 := s.monotone (by decide)
  obtain ⟨a, ha, ea⟩ := (triv S).exists_bas (s 0)
  obtain ⟨b, hb, eb⟩ := (triv S).exists_bas (s 1)
  have := (triv S).cell_const (s 1) (fun x => P (s 2) x.1 - P (s 1) x.1) (fun i x hx y hy h => by
    linear_combination hP _ i x (h12 hx) y (h12 hy) h - hP _ i x hx y hy h) a (h01 ha) b hb
  simp only [show a.1 = _ from ea, show b.1 = _ from eb] at this
  simp [bd1_single, lam, inc]
  linear_combination (norm := ring1!) this

/-- The potential of a cochain on the cover gives one on the cells. -/
private theorem exists_f {χ : Γ → k} (h : IsBase C χ ζ) (hP : ∀ B, IsPF ζ B (P B)) :
    ∃ f : C.Cell → k, (∀ g A, f (C.actHom g A) = χ g + f A) ∧
      ∀ A B, A ≤ B → f B - f A = inc P (C.proj A) (C.proj B) := by
  obtain ⟨h, hh, hN⟩ := h
  choose l hl1 hl2 using C.exists_bas
  refine ⟨fun A => h (l A), fun g A => ?_, fun A B hAB => ?_⟩
  · rw [← hh]
    refine congrArg h ((C.actHom g A).2.1 (hl1 _) ⟨_, hl1 A, rfl⟩ ?_)
    rw [hl2, C.pr_ρ, hl2, ← bas_proj, proj_act, bas_proj]
  · have := C.cell_const B (fun x => P (C.proj B) (C.pr x) - h x) (fun i x hx y hy e => by
      linear_combination (norm := ring1!) hP (C.proj B) i (C.prS x) ⟨x, hx, rfl⟩ (C.prS y)
        ⟨y, hy, rfl⟩ (C.N_pr _ _ _ e) - hN i x y e)
      _ (hl1 B) _ (hAB (hl1 A))
    simp only [hl2] at this
    rw [inc, bas_proj, bas_proj]
    linear_combination -this

/-- The product of two edge cochains on two-simplices of the cell poset of the trivial cover. -/
private noncomputable def cupT (P P' : (triv S).Cell → Pt → k) : OCh k (triv S).Cell 2 →ₗ[k] k :=
  linearCombination k fun t => inc P (t 0) (t 1) * inc P' (t 1) (t 2)

private theorem lam_capL {f : C.Cell → k} (hf
    : ∀ A B, A ≤ B → f B - f A = inc P (C.proj A) (C.proj B))
    (x : OCh k C.Cell 2) : lam P' (C.Pr (capL f 1 x)) = cupT P P' (C.Pr x) := by
  refine hom_ext1 (F := lam P' ∘ₗ C.Pr ∘ₗ capL f 1) (G := cupT P P' ∘ₗ C.Pr) (fun s => ?_) x
  have := hf (s 0) (s 1) (s.monotone (by decide))
  simp [capL_single, Pr, cupT, lam, this, -Finsupp.smul_single]
  rfl

private theorem bas_min {A : C.Cell} {x : C.X} (hx : x ∈ A.1) (h : ∀ y ∈ A.1, C.pr x ≤ C.pr y) :
    C.bas A = C.pr x := by
  obtain ⟨y, hy, e⟩ := C.exists_bas A
  funext i
  have h1 : C.pr x i ≤ C.pr y i := h y hy i
  rw [e] at h1
  have h2 := (C.image_box A).subset (Set.mem_image_of_mem _ hx) i
  omega

private theorem le_ev (v : Pt) (i : Fin 3) : v ≤ v + ev i :=
  le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one)

variable {p : ℕ} [Fact p.Prime] {ζ η : Fin 3 → Pt → ZMod p} {P P' : (triv S).Cell → Pt → ZMod p}

private theorem cupT_edFl (hP : ∀ B, IsPF ζ B (P B)) {i : Fin 3} {s t : (triv S).X}
    (h : (triv S).N i s t)
    {D : (triv S).Cell} (hD : (triv S).ec h < D) : cupT P P' ((triv S).edFl h hD) =
      ζ i s.1 * (P' D ((triv S).bas D) - P' D s.1) := by
  have h1 x : (triv S).bas ((triv S).vc x) = x.1 :=
    (triv S).bas_min rfl fun y hy => (congrArg _ hy).ge
  have h2 : (triv S).bas ((triv S).ec h) = s.1 := (triv S).bas_min (.inl rfl) (by
    rintro y (rfl | rfl)
    · rfl
    · exact (le_ev _ i).trans_eq h.symm)
  have h3 := hP ((triv S).ec h) i s (.inl rfl) t (.inr rfl) h
  rw [edFl, map_sub, cupT, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  change 1 • (inc P (vc _ s) (ec _ h) * inc P' (ec _ h) D) -
    1 • (inc P (vc _ t) (ec _ h) * inc P' (ec _ h) D) = _
  simp only [inc, h1, h2, h3]
  ring

private theorem cupT_sqd (hP : ∀ B, IsPF ζ B (P B)) (hP' : ∀ B, IsPF η B (P' B)) {k : Fin 3}
    {x : (triv S).X} {q : Fin 2 → Fin 2 → (triv S).X} (h : (triv S).Around k x q) :
    cupT P P' ((triv S).sqd k x) = - (η (k + 1) x.1 * ζ (k + 2) (x.1 + ev (k + 1)) -
      η (k + 2) x.1 * ζ (k + 1) (x.1 + ev (k + 2))) := by
  obtain rfl := h.1
  obtain ⟨-, h1, h2, h3⟩ := (triv S).around_pr h
  have hb : (triv S).bas ((triv S).sc h) = (q 0 0).1 := (triv S).bas_min (x := q 0 0) (.inl rfl) (by
    rintro y (rfl | rfl | rfl | rfl)
    · rfl
    · exact (le_ev _ _).trans_eq h1.symm
    · exact (le_ev _ _).trans_eq h2.symm
    · exact ((le_ev _ _).trans (le_ev _ _)).trans_eq h3.symm)
  rw [sqd_eq _ h, sqFl, map_add, map_sub, map_sub, cupT_edFl hP, cupT_edFl hP, cupT_edFl hP,
    cupT_edFl hP, hb, show (q 0 0).1 + ev (k + 1) = (q 1 0).1 from h1.symm,
    show (q 0 0).1 + ev (k + 2) = (q 0 1).1 from h2.symm,
    hP' (sc _ h) _ _ (.inl rfl) _ (.inr (.inl rfl)) h.2.1,
    hP' (sc _ h) _ _ (.inl rfl) _ (.inr (.inr (.inl rfl))) h.2.2.1]
  ring

end LCov

open LCov

/-- The product evaluated on the subdivided surface is `omega` up to sign. -/
private theorem LCov.cupT_surface {p : ℕ} [Fact p.Prime] {S : Set Pt} (hS : S.Finite)
    {inn : Pt → Prop}
    (hinn : ∀ w k, BdryEdge S w k → indI (ZMod p) S inn w = indI _ S inn (w + ev k))
    (hz : (triv S).IsChain₂ fun k x => jmp (indI (ZMod p) S inn) k x.1)
    {ζ η : Fin 3 → Pt → ZMod p} {P P' : (triv S).Cell → Pt → ZMod p} (hP : ∀ B, IsPF ζ B (P B))
    (hP' : ∀ B, IsPF η B (P' B)) :
    cupT P P' ((triv S).sqCh _ hz) = - omega (ZMod p) S inn η ζ := by
  have : Fintype (triv S).X := hS.fintype
  let F : Fin 3 × Pt → ZMod p := fun q => jmp (indI (ZMod p) S inn) q.1 q.2 *
    (η (q.1 + 1) q.2 * ζ (q.1 + 2) (q.2 + ev (q.1 + 1)) -
      η (q.1 + 2) q.2 * ζ (q.1 + 1) (q.2 + ev (q.1 + 2)))
  have h1 : omega (ZMod p) S inn η ζ = ∑ᶠ q, F q :=
    finsum_congr fun q => by simp only [F, jmp, ev_one, sub_add_cancel]
  rw [h1, finsum_eq_sum_of_support_subset (s := Finset.univ ×ˢ hS.toFinset) _ fun q hq => by
      simpa using jmp_box hinn (left_ne_zero_of_mul hq) (mem_box _ _),
    (triv S).sqCh_eq_sum _ hz (fun _ => Finset.univ) (fun _ _ _ => Finset.mem_univ _),
    Finset.sum_product, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum, Finset.sum_subtype _ (fun x => hS.mem_toFinset), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h3 : jmp (indI (ZMod p) S inn) k x.1 = 0
  · simp [F, h3]
  · obtain ⟨q, hq⟩ := hz.2 k x h3
    rw [map_smul, cupT_sqd hP hP' hq, smul_neg]; rfl

/-- The surface class of one stage: it spans second homology of the quotient (every quotient
2-cycle is homologous to a scalar multiple of `σ`), and its products are given by `omega`. -/
private theorem surface_class {p : ℕ} [Fact p.Prime] {S : Set Pt} {Γ : Type} [Group Γ]
    (C : LCov S Γ)
    (hS : S.Finite) {inn : Pt → Prop} (hinn : ∀ w k, BdryEdge S w k → (inn w ↔ inn (w + ev k)))
    (htwo : ∀ (f : Pt → ℤ), (∀ w k, BdryEdge S w k → f w = f (w + ev k)) →
      ∀ w w', Bdry S w → Bdry S w' → (inn w ↔ inn w') → f w = f w') :
    ∃ σ : OCh (ZMod p) C.Cell 2, bd _ _ 1 σ ∈ coKer _ C.actHom ⊤ 1 ∧
      (∀ x, bd _ _ 1 x ∈ coKer _ C.actHom ⊤ 1 → ∃ (c : ZMod p) (y : _),
        x - c • σ - bd _ _ 2 y ∈ coKer _ C.actHom ⊤ 2) ∧
      ∀ (ζ η : Fin 3 → Pt → ZMod p) (χ : Γ → ZMod p) (f : C.Cell → ZMod p), ClosedB S η →
        IsBase C χ ζ → (∀ g A, f (C.actHom g A) = χ g + f A) →
        ∃ Λ : OCh (ZMod p) C.Cell 1 →ₗ[ZMod p] ZMod p,
          (∀ x ∈ coKer _ C.actHom ⊤ 1, Λ x = 0) ∧ (∀ y, Λ (bd _ _ 1 y) = 0) ∧
          Λ (capL f 1 σ) = - omega (ZMod p) S inn η ζ ∧ ∀ ψ g, IsBase C ψ η →
            (∀ a A, g (C.actHom a A) = ψ a + g A) → Λ (capL f 1 σ) = cupEv f g σ := by
  classical
  have hI w k (h : BdryEdge S w k) : indI (ZMod p) S inn w = indI _ S inn (w + ev k) := by
    have ⟨u, h1, h2, h3⟩ := h
    have hb : Bdry S w := ⟨u, h1, h3⟩
    have hb' : Bdry S (w + ev k) := ⟨u, h2, h3⟩
    simp [indI, hb, hb', hinn w k h]
  have hz0 := jmp_chain hS hI
  obtain ⟨σ, hσ⟩ := C.Pr_surj ((triv S).sqCh _ hz0)
  have h1 : bd _ _ 1 σ ∈ coKer _ C.actHom ⊤ 1 := C.mem_of_Pr <| by
    rw [Pr_bd, hσ]; exact (triv S).sqCh_cycle _ hz0 (jmp_closed hI)
  refine ⟨σ, h1, fun x hx => ?_, fun ζ η χ f hη hζ hf => ?_⟩
  · have h2 := C.Pr_of_mem hx
    rw [Pr_bd] at h2
    obtain ⟨z, hz, hc, y, hy⟩ := (triv S).cell_two_rep _ h2
    obtain ⟨c, z', hz', hb, rfl⟩ := lattice_rep hS htwo z hz hc
    obtain ⟨y2, hy2⟩ := (triv S).sqCh_bounds z' hz' hb
    obtain ⟨Y, hY⟩ := C.Pr_surj (y + y2)
    have : Finite (triv S).X := hS
    have hc' : (triv S).IsChain₂ (c • fun k x => jmp (indI (ZMod p) S inn) k x.1) :=
      ⟨fun _ => Set.toFinite _, fun k x h => hz0.2 k x (right_ne_zero_of_mul h)⟩
    refine ⟨c, Y, C.mem_of_Pr ?_⟩
    rw [(triv S).sqCh_add hc' hz',
      (triv S).sqCh_smul c hz0, ← hy2, ← hσ] at hy
    rw [map_sub, map_sub, map_smul, Pr_bd, hY, map_add, hy]
    abel
  · have hζ' : ClosedB S ζ := let ⟨_, _, h⟩ := hζ; closedB_of_lift (C := C) (hα := h)
    choose P hP using exists_pf hζ'
    choose P' hP' using exists_pf hη
    obtain ⟨f', hf', e⟩ := C.exists_f hζ hP
    have hΛ (x) (hx : x ∈ coKer _ C.actHom ⊤ 1) : lam P' (C.Pr x) = 0 := by
      rw [C.Pr_of_mem hx, map_zero]
    have hb (y) : lam P' (C.Pr (bd _ _ 1 y)) = 0 := by rw [Pr_bd, lam_bd hP']
    refine ⟨lam P' ∘ₗ C.Pr, hΛ, hb, ?_, fun ψ g h hg => ?_⟩
    · rw [capL_indep C.actHom hf hf' (lam P' ∘ₗ C.Pr) hΛ hb h1, LinearMap.comp_apply,
        C.lam_capL e, hσ]
      exact cupT_surface hS hI hz0 hP hP'
    · obtain ⟨g', hg', e'⟩ := C.exists_f h hP'
      have := hom_ext1 (F := lam P' ∘ₗ C.Pr) (G := ev1 g') (fun s => by
        simp [lam, Pr, ev1, e' _ _ (s.monotone zero_le_one)]; rfl)
      rw [this, ← cupEv_eq, cupEv_indep C.actHom hf hg' hg h1]

/-- **The contradiction.** A tower with an automorphism `T` of its group, two integral `T`-invariant
classes `a, b` with nonzero product on the surface round the inner component, and a class `x` whose
difference `T x - x` pairs nontrivially with a closed cochain at every stage, cannot exist. -/
private theorem tower_end {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] (W : Tower p Γ)
    (T : MulAut Γ) (hT : ∀ g, ∃ m : ℕ, (T ^ p ^ m) g = g)
    (a b : Γ → ℤ) (ha : ∀ g h, a (g * h) = a g + a h) (hb : ∀ g h, b (g * h) = b g + b h)
    (haT : ∀ g, a (T g) = a g) (hbT : ∀ g, b (T g) = b g)
    (x : Γ → ZMod p) (hx : ∀ g h, x (g * h) = x g + x h)
    (inn : ℕ → Pt → Prop) (hinn : ∀ n w k, BdryEdge (W.S n) w k → (inn n w ↔ inn n (w + ev k)))
    (htwo : ∀ n (f : Pt → ℤ), (∀ w k, BdryEdge (W.S n) w k → f w = f (w + ev k)) →
      ∀ w w', Bdry (W.S n) w → Bdry (W.S n) w' → (inn n w ↔ inn n w') → f w = f w')
    (_hfin : ∀ n, {w | Bdry (W.S n) w ∧ inn n w}.Finite)
    (hab : ∀ n, ∃ α β : Fin 3 → Pt → ZMod p, IsBase (W.C n) (fun g => (a g : ZMod p)) α ∧
      IsBase (W.C n) (fun g => (b g : ZMod p)) β ∧ omega (ZMod p) (W.S n) (inn n) β α ≠ 0)
    (hz : ∀ n, ∃ η ζ : Fin 3 → Pt → ZMod p, ClosedB (W.S n) η ∧
      IsBase (W.C n) (fun g => x (T g) - x g) ζ ∧ omega (ZMod p) (W.S n) (inn n) η ζ ≠ 0) :
    False := by
  obtain ⟨Q, iQ, τ, hfree, hdim, hQ, h3, j, hj, _, F, hFm, hFc, hFj, hrel⟩ := W.exists_poset'
  choose s hs1 hs2 hs3 using fun n => surface_class (p := p) (W.C n) (W.fin n) (hinn n) (htwo n)
  obtain ⟨fa, hfa⟩ := exists_potential τ hfree (fun g => (a g : ZMod p)) (by simp [ha])
  obtain ⟨fb, hfb⟩ := exists_potential τ hfree (fun g => (b g : ZMod p)) (by simp [hb])
  obtain ⟨fz, hfz⟩ := exists_potential τ hfree (fun g => x (T g) - x g) fun g h => by
    rw [map_mul, hx, hx]; ring
  let K := coKer (ZMod p) τ ⊤
  let c n : OCh (ZMod p) Q 2 := chJ (j n) (s n)
  let G m n : Submodule (ZMod p) (OCh (ZMod p) Q n) :=
    supported _ _ {t : Fin (n + 1) ↪o Q | ∀ i, t i ∈ F m}
  have res (χ : Γ → ZMod p) (f : Q → ZMod p) (hf : ∀ g q, f (τ g q) = χ g + f q) n g A :
      f (j n ((W.C n).actHom g A)) = χ g + f (j n A) := by rw [hj, hf]
  have hc n : bd _ Q 1 (c n) ∈ K 1 := chJ_bd (j n) (s n) ▸ chJ_coKer (hj n) (hs1 n)
  have hN n : cupEv fa fb (c n) ≠ 0 := by
    obtain ⟨α, β, hα, hβ, hω⟩ := hab n
    have hβ' : ClosedB (W.S n) β := let ⟨_, _, h⟩ := hβ; closedB_of_lift (C := W.C n) (hα := h)
    obtain ⟨Λ, -, -, h1, h2⟩ := hs3 n α β _ (fun A => fa (j n A)) hβ' hα (res _ _ hfa n)
    rw [cupEv_chJ, ← h2 _ _ hβ (res _ _ hfb n), h1]
    exact neg_ne_zero.2 hω
  -- a relative cycle at level `m` comes from the stage `m`
  have lift m u (hu : u ∈ G m 2) v (h : bd _ Q 1 u - chJ (j m) v ∈ K 1) : ∃ w, ∃ y ∈ G m 3,
      u - chJ (j m) w - bd _ Q 2 y ∈ K 2 ∧ bd _ _ 1 w - v ∈ coKer _ (W.C m).actHom ⊤ 1 := by
    obtain ⟨y, hy, hy'⟩ := hrel ⊤ m 1 u hu (by
      rw [← sub_add_cancel (bd _ Q 1 u) (chJ (j m) v)]
      exact add_mem (Submodule.mem_sup_right h) (Submodule.mem_sup_left ⟨_, rfl⟩))
    obtain ⟨_, ⟨w, rfl⟩, κ, hκ, hw⟩ := Submodule.mem_sup.1 hy'
    obtain rfl : κ = u - chJ (j m) w - bd _ Q 2 y := by
      rw [sub_right_comm, ← hw]; exact (add_sub_cancel_left _ _).symm
    refine ⟨w, y, hy, hκ, chJ_coKer_inj (hj m) ?_⟩
    convert sub_mem h (bd_coKer τ hκ) using 1
    rw [map_sub, map_sub, map_sub, bd_bd1, chJ_bd]; abel
  have st m u (hu : u ∈ G m 2) (h : bd _ Q 1 u ∈ K 1) : ∃ d : ZMod p, ∃ y ∈ G m 3,
      u - d • c m - bd _ Q 2 y ∈ K 2 := by
    obtain ⟨w, y, hy, h1, h2⟩ := lift m u hu 0 (by rwa [map_zero, sub_zero])
    obtain ⟨d, y', h3⟩ := hs2 m w (by rwa [sub_zero] at h2)
    refine ⟨d, _, add_mem hy (chJ_supp (j m) (fun A => hFj m m A le_rfl) y'), ?_⟩
    convert add_mem h1 (chJ_coKer (hj m) h3) using 1
    simp only [map_sub, map_smul, map_add, chJ_bd, c]; abel
  have tr m : ∃ d : ZMod p, d ≠ 0 ∧ ∃ y ∈ G m 3, c 0 - d • c m - bd _ Q 2 y ∈ K 2 := by
    obtain ⟨d, y, hy, h⟩ := st m (c 0) (chJ_supp _ (fun A => hFj 0 m A m.zero_le) _) (hc 0)
    refine ⟨d, ?_, y, hy, h⟩
    rintro rfl
    exact hN 0 (cupEv_null τ hfa hfb (by rwa [zero_smul, sub_zero] at h))
  have hone u (hu : bd _ Q 1 u ∈ K 1) : ∃ (d : ZMod p) (v : _), u - d • c 0 - bd _ Q 2 v ∈ K 2 := by
    obtain ⟨m, hm⟩ := exists_stage F hFm hFc u
    obtain ⟨d, y, -, h1⟩ := st m u hm hu
    obtain ⟨d', hd, y', -, h2⟩ := tr m
    refine ⟨d / d', y - (d / d') • y', ?_⟩
    convert sub_mem h1 ((K 2).smul_mem (d / d') h2) using 1
    simp only [map_sub, map_smul, smul_sub, smul_smul, div_mul_cancel₀ _ hd]; abel
  obtain ⟨y, fy, hy, hfy, hyz⟩ : ∃ (y : Γ → ZMod p) (fy : Q → ZMod p),
      (∀ g h, y (g * h) = y g + y h) ∧ (∀ g q, fy (τ g q) = y g + fy q) ∧
        cupEv fz fy (c 0) ≠ 0 := by
    by_contra! hcon
    have h1 : capL fz 1 (c 0) ∈ LinearMap.range (bd _ Q 1) ⊔ K 1 := by
      by_contra hn
      obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_notMem hn
      obtain ⟨y, f, e1, e2, rfl⟩ := functional_potential τ hQ φ
        (fun x hx => hle (Submodule.mem_sup_right hx))
        fun y => hle (Submodule.mem_sup_left ⟨y, rfl⟩)
      exact hφ (cupEv_eq fz f _ ▸ hcon y f e1 e2)
    obtain ⟨_, ⟨e, rfl⟩, κ, hκ, hce⟩ := Submodule.mem_sup.1 h1
    obtain ⟨m, hm⟩ := exists_stage F hFm hFc e
    obtain ⟨d, hd, y, hy, hy'⟩ := tr m
    obtain ⟨w, -, -, -, h5⟩ := lift m (e + capL fz 2 y) (add_mem hm (capL_supp fz hy))
      (d • capL (fun A => fz (j m A)) 1 (s m)) (by
        convert sub_mem (capL_coKer τ hfz hy') hκ using 1
        rw [map_sub, map_sub, map_smul, map_smul, capL_bd, ← hce, chJ_capL, map_add]; abel)
    obtain ⟨η, ζ, hη, hζ, hω⟩ := hz m
    obtain ⟨Λ, h6, h7, h8, -⟩ := hs3 m ζ η _ (fun A => fz (j m A)) hη hζ (res _ _ hfz m)
    have := h6 _ h5
    rw [map_sub, h7, map_smul, h8] at this
    simp [hd, hω] at this
  refine alg_end_poset τ hfree hdim hQ h3 T hT a b ha hb haT hbT x y hx hy (c 0) (hc 0) hone
    fa fb fy fz hfa hfb hfy hfz (hN 0) ?_
  rw [cupEv_swap τ hfy hfz (hc 0)]
  exact neg_ne_zero.2 hyz

end TowerEnd

open LCov (Corner Bdry BdryEdge)

private theorem cross_cast (A : Type) [CommRing A] (P X : E3 → Prop) (u v : E3) :
    (cross ℤ P X u v : A) = cross A P X u v := by
  unfold cross; split_ifs <;> simp

private theorem IsBase.cast {S : Set Pt} {Γ A : Type} [Group Γ] [CommRing A] {C : LCov S Γ}
    {a : Γ → ℤ}
    {α : Fin 3 → Pt → ℤ} : IsBase C a α → IsBase C (fun g => (a g : A)) fun i v => (α i v : A) :=
  fun ⟨h, h1, h2⟩ => ⟨fun x => h x, fun g x => by simp [h1], fun i x y hN => by simp [h2 i x y hN]⟩

/-- The four cubes of a square are close to the first one. -/
private theorem sq_sub {U : Set E3} {n : ℕ} {v : Pt} {i j : Fin 3} (hij : i ≠ j) (h : v ∈ Sn U n) :
    convexHull ℝ {pos n v, pos n (v + ev i), pos n (v + ev j), pos n (v + ev i + ev j)} ⊆ U := by
  refine (convexHull_min ?_ (convex_ball _ _)).trans h
  rintro _ (rfl | rfl | rfl | rfl) <;>
    refine Metric.mem_ball.2 ((pos_dist_pos n fun l => ?_).trans_lt (by gcongr; norm_num)) <;>
    grind [add_ev]

/-- **The contradiction.** A region as constructed above does not exist. -/
private theorem region_false {p : ℕ} [Fact p.Prime] (R : Region p) : False := by
  have hU : IsOpen (R.N \ R.I) := R.N_open.sdiff R.I_compact.isClosed
  have hne := R.U_connected.nonempty
  have hφU : Set.MapsTo (R.act 1) (R.N \ R.I) (R.N \ R.I) := fun u hu =>
    ⟨R.maps 1 hu.1, fun h => hu.2 (by
      have h1 := R.maps_I (-1) h
      rwa [← R.act_add _ _ u hu.1, neg_add_cancel, R.act_zero u hu.1] at h1)⟩
  have hφ := R.act₁.mono (Set.sdiff_subset (t := R.I))
  obtain ⟨S, T, Φ, hΦ1, hΦ2, hΦ3, hT⟩ := exists_pathSys R
  obtain ⟨K, hKn, hKT, hKp, hKz, hsub⟩ := exists_radical p S.Γ
  obtain ⟨n₁, h₁⟩ := two_components R
  obtain ⟨hA, hB, ε, hε, hAB⟩ := coc_as R ℤ
  obtain ⟨n₂, h₂⟩ := omega_ab R
  obtain ⟨n₃, h₃⟩ := not_exact R
  obtain ⟨n₄, h₄⟩ := exists_scale 2 hε
  obtain ⟨n₅, h₅⟩ := innR_sub R
  obtain ⟨n₆, h₆⟩ := exists_scale 4 R.r_pos
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₁ + n₂ + n₃ + n₄ + n₅ + n₆ = n₀ := ⟨_, rfl⟩
  have h₁ n := h₁ (n₀ + n) (by omega)
  have h₂ n := h₂ (n₀ + n) (by omega)
  have h₃ n := h₃ (n₀ + n) (by omega)
  have h₄ n := h₄ (n₀ + n) (by omega)
  have h₅ n := h₅ (n₀ + n) (by omega)
  have h₆ n := h₆ (n₀ + n) (by omega)
  -- the classes
  have hc : Continuous (hdist R.o) := by unfold hdist; fun_prop
  have hWA : IsOpen {v : E3 | ¬ (hdist R.o v = 1 / 4 ∧ v 2 = R.o 2)} :=
    ((isClosed_eq hc continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).isOpen_compl
  have hWB : IsOpen {v | hdist R.o v ≠ 0} := (isClosed_eq hc continuous_const).isOpen_compl
  have hUA u hu := (R.seg 1 u hu u (left_mem_segment ℝ _ _)).2
  have hUB u hu := (R.seg 1 u hu u (left_mem_segment ℝ _ _)).1
  obtain ⟨a, ha, α, hαb, -, hαv⟩ := exists_rep S K hKz hU hWA hUA _ hA
  obtain ⟨b, hb, β, hβb, -, hβv⟩ := exists_rep S K hKz hU hWB hUB _ hB
  obtain ⟨x, hx, -⟩ := exists_rep S K hKp hU R.N_open Set.sdiff_subset _ R.x_as
  obtain ⟨z, hz, ζ, hζb, hζc, hζv⟩ := exists_rep S K hKp hU R.N_open Set.sdiff_subset _
    (R.x_as.twist R.act₁ (R.maps 1))
  -- the automorphism of the quotient
  set T' : MulAut (S.Γ ⧸ K) := QuotientGroup.congr K K T (hKT T)
  have hT' (m : ℕ) (g : S.Γ) : (T' ^ m) (QuotientGroup.mk g) = QuotientGroup.mk ((T ^ m) g) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ih]; rfl
  have haT : ∀ g, a (T' g) = a g := QuotientGroup.mk_surjective.forall.2 <|
    rep_invariant S K hU hne hWA hUA _ hA a ha (R.act 1) hφ hφU
      (fun u hu s hs => (R.seg 1 u hu s hs).2) T Φ hΦ1 hΦ2 hΦ3
  have hbT : ∀ g, b (T' g) = b g := QuotientGroup.mk_surjective.forall.2 <|
    rep_invariant S K hU hne hWB hUB _ hB b hb (R.act 1) hφ hφU
      (fun u hu s hs => (R.seg 1 u hu s hs).1) T Φ hΦ1 hΦ2 hΦ3
  have hzx : z = fun g => x (T' g) - x g := funext <| QuotientGroup.mk_surjective.forall.2 <|
    rep_twist S K hU hne _ x z hx (R.act 1) hφ hφU hz T Φ hΦ1 hΦ2 hΦ3
  subst hzx
  -- the cochains of `a` and `b`
  have hαβ n i v (hv : v ∈ Sn (R.N \ R.I) (n₀ + n)) :
      α (n₀ + n) i v = cocA ℤ R.o (pos (n₀ + n) v) (pos (n₀ + n) (v + ev i)) ∧
      β (n₀ + n) i v = cocB ℤ R.o (pos (n₀ + n) v) (pos (n₀ + n) (v + ev i)) := by
    have h2 : pos (n₀ + n) (v + ev i) ∈ Metric.ball (pos (n₀ + n) v) ε :=
      Metric.mem_ball.2 ((pos_dist_pos _ fun j => by
        rw [add_ev]; split_ifs <;> simp).trans_lt (h₄ n))
    have h3 := hAB _ (hv (Metric.mem_ball_self (by positivity)))
    exact ⟨hαv _ i v _ (convex_ball _ _) (fun w hw => (h3 w hw w hw w hw).1.1)
        (fun v₁ a v₂ b v₃ c => (h3 v₁ a v₂ b v₃ c).2.1) (Metric.mem_ball_self hε) h2,
      hβv _ i v _ (convex_ball _ _) (fun w hw => (h3 w hw w hw w hw).1.2)
        (fun v₁ a v₂ b v₃ c => (h3 v₁ a v₂ b v₃ c).2.2) (Metric.mem_ball_self hε) h2⟩
  have hom n (A : Type) [CommRing A] : omega A (Sn (R.N \ R.I) (n₀ + n)) (innR R.I (n₀ + n))
      (fun i v => (β (n₀ + n) i v : A)) (fun i v => (α (n₀ + n) i v : A)) = 1 :=
    h₂ n A _ _ (fun i v hv => by rw [(hαβ n i v hv).1]; exact cross_cast ..)
      fun i v hv => by rw [(hαβ n i v hv).2]; exact cross_cast ..
  have hfin n : (Sn (R.N \ R.I) n).Finite := PathSys.sn_finite (Set.sdiff_subset.trans R.N_sub) n
  obtain ⟨q₀, hq₀⟩ : ∃ v, v ∈ Sn (R.N \ R.I) (n₀ + 0) := by
    refine ⟨rnd (n₀ + 0) R.u₀, fun y hy => R.base_sub (Metric.mem_ball.2 ?_)⟩
    have h1 := (dist_triangle y _ R.u₀).trans_lt
      (add_lt_add_of_lt_of_le (Metric.mem_ball.1 hy) (dist_pos_rnd (n₀ + 0) R.u₀))
    exact h1.trans (by rw [← add_div]; exact lt_of_eq_of_lt (by norm_num) (h₆ 0))
  let W : Tower p (S.Γ ⧸ K) :=
    { S := fun n => Sn (R.N \ R.I) (n₀ + n)
      fin := fun n => hfin _
      C := fun n => S.covOf K (n₀ + n)
      ne := ⟨((S.covOf K (n₀ + 0)).pr_surj q₀ hq₀).choose⟩
      d := fun n => S.covD K (n₀ + n)
      d_pr := fun n x => S.covD_pr K (n₀ + n) x
      d_ρ := fun n g x => S.covD_ρ K (n₀ + n) g x
      d_N := fun n i x y h => S.covD_N K (n₀ + n) i x y h
      S_sub := fun n a J h => PathSys.sn_sub (n₀ + n) a J h
      conn := fun f h1 h2 => S.cov_conn K hU _ n₀ f h1 h2
      H1 := fun c u h1 h2 => S.cov_H1 K hU hKp n₀ c u h1 h2
      H2 := fun n => cov_H2 R S K hKp hsub _ (h₁ n).1 (h₁ n).2.1 (hfin _) a ha.1 <|
        no_split _ (hfin _) (h₁ n).1 ⟨_, _, hαb _, hβb _, by
          have := hom n ℤ; simp only [Int.cast_id] at this; rw [this]; exact one_ne_zero⟩ }
  refine tower_end W T' ?_ a b ha.1 hb.1 haT hbT x hx.1 (fun n => innR R.I (n₀ + n))
    (fun n => (h₁ n).1) (fun n => (h₁ n).2.1) (fun n => (h₁ n).2.2)
    (fun n => ⟨_, _, (hαb _).cast, (hβb _).cast, by rw [hom n]; exact one_ne_zero⟩) fun n => ?_
  · refine QuotientGroup.mk_surjective.forall.2 fun g => ?_
    obtain ⟨m, hm⟩ := hT g
    exact ⟨m, by rw [hT', hm]⟩
  · obtain ⟨η, hη, hηζ⟩ := exists_dual (h₁ n).1 (h₁ n).2.2
      (fun i j v w hij hw hv => hζc _ i j v hij (sq_sub hij (h₅ n v w hv hw))) (h₃ n _ (hζv _))
    exact ⟨η, _, hη, hζb _, hηζ⟩

end HilbertSmith3D

namespace MathlibExt.Topology.HilbertSmith3DWanted
namespace Topology

set_option linter.dupNamespace false in
/-- **Pardon's theorem: the p-adic integers cannot act faithfully and continuously on a
connected 3-manifold.** Let $p$ be a prime and $M$ a connected, Hausdorff, second-countable
topological space with an atlas of charts modelled on $\mathbb{R}^3$, that is, a connected
topological 3-manifold without boundary. Then there is no faithful action of the additive group
$\mathbb{Z}_p$ of $p$-adic integers on $M$ that is jointly continuous as a map
$\mathbb{Z}_p \times M \to M$.

This is the $p$-adic case of the Hilbert–Smith conjecture in dimension three; deducing that every
locally compact group acting faithfully on a connected 3-manifold is a Lie group also needs the
classical reduction to $\mathbb{Z}_p$-actions, which is not part of this statement.

Source: John Pardon, 'The Hilbert-Smith conjecture for three-manifolds', Journal of the American
Mathematical Society 26 (2013), no. 3, 879-899, Theorem 1.5.
https://doi.org/10.1090/S0894-0347-2013-00766-3 Via leanprover/lean-eval@38361be, problem
`hilbert_smith_padic_dimension_three`. -/
public theorem hilbert_smith_padic_dimension_three
    (p : ℕ) [Fact p.Prime]
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [AddAction (PadicInt p) M] [ContinuousVAdd (PadicInt p) M]
    [FaithfulVAdd (PadicInt p) M] :
    False := by
  obtain ⟨A⟩ := HilbertSmith3D.exists_smallAction p M (1 / 1024) (by norm_num)
  obtain ⟨S⟩ := HilbertSmith3D.exists_skeleton A
  obtain ⟨R⟩ := HilbertSmith3D.exists_region A S
  exact HilbertSmith3D.region_false R

end Topology
end MathlibExt.Topology.HilbertSmith3DWanted
