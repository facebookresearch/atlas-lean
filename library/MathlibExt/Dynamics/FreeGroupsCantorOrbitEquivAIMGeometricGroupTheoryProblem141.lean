/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Minimal
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Group.Action.TransferInstance
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Topology.Metrizable.Urysohn
import MathlibExt.GroupTheory.FreeGroup.ResiduallyFinite
import MathlibExt.Topology.DescriptiveSetTheory.CantorSpaceCharacterization

/-!
# Orbit equivalent free minimal Cantor actions of the free groups of ranks two and three

AimPL, L² invariants for finitely generated groups, Problem 2.3 (K. Medynets): are 2- and
3-generated groups topologically orbit equivalent? For the free groups `F₂` and `F₃`,
`freeGroupsRankTwoThreeTopologicallyOrbitEquivalent_holds` proves that they have topologically
orbit equivalent free minimal actions on the Cantor set.

Source: AimPL: L² invariants for finitely generated groups, Problem 2.3 (K. Medynets),
http://aimpl.org/l2invariantsgroups/2/. UnsolvedMath record UM-20001632
(`AIM-GEOMETRIC_GROUP_THEORY-0141`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The question sits in the section on orbit equivalence of measure preserving actions, where free
groups of different rank are not orbit equivalent (cost), and is read for the free groups `F₂` and
`F₃`. Medynets posed it at the AIM workshop L² invariants and their relatives for finitely generated
groups (12-16 September 2011). Medynets, Sauer and Thom began the paper that answers it, cited at
the theorem below, on a visit to AIM that month (Acknowledgments), and its headline corollary is
this case (abstract). Topological orbit equivalence is their Definition 2.5: free continuous actions
on the Cantor set and a homeomorphism `h` between them that maps orbits to orbits with continuous
cocycles (cocycles to discrete groups are continuous iff locally constant); the actions are also
minimal (Mathlib's `MulAction.IsMinimal`). The Cantor set is `ℕ → Bool`.
-/

@[expose] public section

open Function Set Topology

namespace MathlibExt.Dynamics.FreeGroupsCantorOrbitEquivAIMGeometricGroupTheoryProblem141Wanted

/-- The Cantor space `{0, 1}^ℕ` (every Cantor space is homeomorphic to it). -/
abbrev CantorSpace : Type := ℕ → Bool

/-- AimPL Problem 2.3 (L² invariants for finitely generated groups; K. Medynets), read for the free
groups `F₂` and `F₃`: they have free, minimal (`MulAction.IsMinimal`: every orbit is dense) and
continuous (`ContinuousConstSMul`) actions on the Cantor space that are topologically orbit
equivalent, i.e. there are a homeomorphism `h` and continuous (locally constant) cocycles `α`, `β`
with `α(γ, x) • h x = h (γ • x)` and `β(η, y) • h⁻¹ y = h⁻¹ (η • y)`. -/
def freeGroupsRankTwoThreeTopologicallyOrbitEquivalent : Prop :=
  ∃ (_ : MulAction (FreeGroup (Fin 2)) CantorSpace) (_ : MulAction (FreeGroup (Fin 3)) CantorSpace),
    ContinuousConstSMul (FreeGroup (Fin 2)) CantorSpace ∧
    ContinuousConstSMul (FreeGroup (Fin 3)) CantorSpace ∧
    MulAction.IsMinimal (FreeGroup (Fin 2)) CantorSpace ∧
    MulAction.IsMinimal (FreeGroup (Fin 3)) CantorSpace ∧
    (∀ (γ : FreeGroup (Fin 2)) (x : CantorSpace), γ • x = x → γ = 1) ∧
    (∀ (η : FreeGroup (Fin 3)) (y : CantorSpace), η • y = y → η = 1) ∧
    ∃ (h : CantorSpace ≃ₜ CantorSpace) (α : FreeGroup (Fin 2) → CantorSpace → FreeGroup (Fin 3))
      (β : FreeGroup (Fin 3) → CantorSpace → FreeGroup (Fin 2)),
      (∀ γ, IsLocallyConstant (α γ)) ∧ (∀ η, IsLocallyConstant (β η)) ∧
      (∀ γ x, α γ x • h x = h (γ • x)) ∧ ∀ η y, β η y • h.symm y = h.symm (η • y)

/-! ### Free minimal actions on the Cantor space -/

/-- A continuous action on a nonempty compact space is minimal on some nonempty closed invariant
subset. -/
private theorem exists_isMinimal_subMulAction (G : Type*) {X : Type*} [Monoid G]
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X] :
    ∃ M : SubMulAction G X, IsClosed (M : Set X) ∧ Nonempty M ∧ MulAction.IsMinimal G M := by
  obtain ⟨S, hS⟩ := zorn_superset
    {S : Set X | IsClosed S ∧ S.Nonempty ∧ ∀ (g : G), ∀ x ∈ S, g • x ∈ S} fun c hc hchain ↦ by
      refine ⟨⋂₀ c, ⟨isClosed_sInter fun s hs ↦ (hc hs).1, ?_, fun g x hx s hs ↦
        (hc hs).2.2 g x (hx s hs)⟩, fun s hs ↦ sInter_subset_of_mem hs⟩
      obtain rfl | hne := c.eq_empty_or_nonempty
      · simp
      · have := hne.to_subtype
        exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
          (IsChain.directedOn hchain.symm) (fun s hs ↦ (hc hs).2.1)
          (fun s hs ↦ (hc hs).1.isCompact) fun s hs ↦ (hc hs).1
  obtain ⟨hcl, hne, hinv⟩ := hS.prop
  refine ⟨⟨S, fun g {x} hx ↦ hinv g x hx⟩, hcl, hne.to_subtype, ⟨fun x ↦ Subtype.dense_iff.2 ?_⟩⟩
  rw [SubMulAction.val_image_orbit]
  exact hS.le_of_le
    ⟨isClosed_closure, (MulAction.nonempty_orbit _).closure, fun g y hy ↦
      smul_closure_orbit_subset g _ (smul_mem_smul_set hy)⟩
    (closure_minimal (range_subset_iff.2 fun g ↦ hinv g _ x.2) hcl)

/-- A compact space with a free minimal continuous action of an infinite group has no isolated
points. -/
private theorem perfectSpace_of_isMinimal {G X : Type*} [Group G] [Infinite G]
    [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    PerfectSpace X := by
  rw [perfectSpace_iff_forall_not_isolated]
  intro x
  by_contra hx
  have hopen : IsOpen ({x} : Set X) := by
    rwa [isOpen_singleton_iff_punctured_nhds, ← Filter.not_neBot]
  have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.2 fun y ↦ by
    obtain ⟨g, hg⟩ := hopen.exists_smul_mem G y ⟨x, rfl⟩
    convert hopen.preimage (continuous_const_smul g)
    ext z
    simp [← mem_singleton_iff.1 hg]
  have : Finite X := finite_of_compact_of_discrete
  refine not_injective_infinite_finite (fun g : G ↦ g • x) fun g g' h ↦ ?_
  have := hfree (g'⁻¹ * g) x (by simpa [mul_smul, inv_smul_eq_iff] using h)
  exact (inv_mul_eq_one.1 this).symm

open MathlibExt.Topology.DescriptiveSetTheory.CantorSpaceCharacterizationWanted in
/-- Let a countably infinite, residually finite group act continuously on a nonempty compact, second
countable, totally disconnected Hausdorff space `X`. Then some free minimal continuous action of the
group on the Cantor space has a continuous equivariant map to `X`. -/
private theorem exists_free_isMinimal_cantor (G : Type*) {X : Type*} [Group G] [Countable G]
    [Infinite G] [Group.ResiduallyFinite G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [TotallyDisconnectedSpace X] [Nonempty X] [MulAction G X]
    [ContinuousConstSMul G X] :
    ∃ (_ : MulAction G CantorSpace) (f : CantorSpace → X), ContinuousConstSMul G CantorSpace ∧
      MulAction.IsMinimal G CantorSpace ∧ (∀ (g : G) (x : CantorSpace), g • x = x → g = 1) ∧
      Continuous f ∧ ∀ (g : G) x, f (g • x) = g • f x := by
  -- `G` acts freely on the product of `X` and the finite quotients `G ⧸ N g`, where `g ∉ N g`.
  choose N hN using fun g : {g : G // g ≠ 1} ↦
    Group.exists_finiteIndexNormalSubgroup_notMem g.1 g.2
  let _ (g) : TopologicalSpace (G ⧸ (N g).toSubgroup) := ⊥
  have _ (g) : DiscreteTopology (G ⧸ (N g).toSubgroup) := ⟨rfl⟩
  have _ (g) : ContinuousConstSMul G (G ⧸ (N g).toSubgroup) :=
    ⟨fun _ ↦ continuous_of_discreteTopology⟩
  obtain ⟨M, hcl, _, _⟩ := exists_isMinimal_subMulAction G (X := X × ∀ g, G ⧸ (N g).toSubgroup)
  have hfree (g : G) (x : M) (hx : g • x = x) : g = 1 := by
    by_contra hg
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (x.1.2 ⟨g, hg⟩)
    have h : g • x.1.2 ⟨g, hg⟩ = x.1.2 ⟨g, hg⟩ := congr_fun (congr_arg (·.1.2) hx) ⟨g, hg⟩
    rw [← ha, MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq, smul_eq_mul, ← mul_assoc] at h
    exact hN ⟨g, hg⟩ (by simpa [mul_assoc] using (N ⟨g, hg⟩).isNormal'.conj_mem _ h a :
      g ∈ (N ⟨g, hg⟩).toSubgroup)
  have : ContinuousConstSMul G M := IsInducing.subtypeVal.continuousConstSMul id rfl
  have : CompactSpace M := isCompact_iff_compactSpace.1 hcl.isCompact
  have := perfectSpace_of_isMinimal hfree
  have := TopologicalSpace.Subtype.secondCountableTopology (M : Set (X × ∀ g, G ⧸ (N g).toSubgroup))
  obtain ⟨e⟩ := brouwer_cantor_space_characterization (X := M)
  let _ : MulAction G CantorSpace := e.symm.toEquiv.mulAction G
  have he (g : G) (x) : e.symm (g • x) = g • e.symm x := e.symm_apply_apply _
  exact ⟨inferInstance, fun x ↦ (e.symm x).1.1, e.symm.isInducing.continuousConstSMul id (he _ _),
    ⟨fun x ↦ e.surjective.denseRange.comp (denseRange_smul G (e.symm x)) e.continuous⟩,
    fun g x hx ↦ hfree g (e.symm x) (by rw [← he, hx]), by fun_prop, fun g x ↦ by simp [he]⟩

/-! ### Orbit equivalence from a bijection of groups -/

/-- Let `u₀ : G ≃ H` be a bijection of countable groups, with `G` infinite and residually finite.
Suppose that for every fixed `x` the element `u₀ (x * g) * (u₀ g)⁻¹` takes finitely many values as
`g` varies, and likewise for `u₀⁻¹`. Then some free minimal continuous action of `G` on the Cantor
space has a locally constant cocycle with values in `H` that is a bijection `G ≃ H` at every
point. -/
private theorem exists_isMinimal_cantor_cocycle {G H : Type*} [Group G] [Group H] [Countable G]
    [Countable H] [Infinite G] [Group.ResiduallyFinite G] (u₀ : G ≃ H)
    (hu₀ : ∀ x, (range fun g ↦ u₀ (x * g) * (u₀ g)⁻¹).Finite)
    (hu₀' : ∀ y, (range fun h ↦ u₀.symm (y * h) * (u₀.symm h)⁻¹).Finite) :
    ∃ (_ : MulAction G CantorSpace) (u : CantorSpace → G ≃ H), ContinuousConstSMul G CantorSpace ∧
      MulAction.IsMinimal G CantorSpace ∧ (∀ (g : G) (x : CantorSpace), g • x = x → g = 1) ∧
      (∀ (g : G) x k, u (g • x) k = u x (k * g) * (u x g)⁻¹) ∧
      ∀ g, IsLocallyConstant fun x ↦ u x g := by
  let _ : TopologicalSpace H := ⊥
  have _ : DiscreteTopology H := ⟨rfl⟩
  -- `τ g w` is the translate of `w` by `g`, and `Ω` is the space of the maps `w` with `w 1 = 1`
  -- whose translates are bijections obeying the same finite bounds `F` and `F'` as `u₀`.
  let F (x : G) : Set H := range fun g ↦ u₀ (x * g) * (u₀ g)⁻¹
  let F' (y : H) : Set G := range fun h ↦ u₀.symm (y * h) * (u₀.symm h)⁻¹
  let τ (g : G) (w : G → H) (x : G) : H := w (x * g) * (w g)⁻¹
  have hτ (g) : Continuous (τ g) :=
    continuous_pi fun x ↦ (continuous_apply (x * g)).mul (continuous_apply g).inv
  have hττ (g g' w) : τ g (τ g' w) = τ (g * g') w := by
    ext x
    simp [τ, mul_assoc]
  have hcl (x x') (P : H → H → Prop) : IsClosed {w : G → H | P (w x) (w x')} :=
    (isClosed_discrete {p : H × H | P p.1 p.2}).preimage
      ((continuous_apply (A := fun _ : G ↦ H) x).prodMk (continuous_apply x'))
  let A : Set (G → H) := {w | (∀ x, w x ∈ F x) ∧ Injective w ∧ ∀ y, ∃ x ∈ F' y, w x = y}
  have hA : IsClosed A := by
    have h (y) : IsClosed {w : G → H | ∃ x ∈ F' y, w x = y} := by
      simp only [← exists_prop, ofPred_exists]
      exact (hu₀' y).isClosed_biUnion fun x _ ↦ hcl x x fun a _ ↦ a = y
    simp only [A, Injective, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun x ↦ hcl x x fun a _ ↦ a ∈ F x).inter
      ((isClosed_iInter fun x ↦ isClosed_iInter fun x' ↦ hcl x x' fun a b ↦ a = b → x = x').inter
        (isClosed_iInter h))
  let Ω : Set (G → H) := {w | w 1 = 1 ∧ ∀ g, τ g w ∈ A}
  have hτ1 (w) (hw : w ∈ Ω) : τ 1 w = w := by
    ext x
    simp [τ, hw.1]
  have hΩA : Ω ⊆ A := fun w hw ↦ hτ1 w hw ▸ hw.2 1
  have hΩ : IsClosed Ω := by
    simp only [Ω, ofPred_and, ofPred_forall]
    exact (isClosed_eq (continuous_apply 1) continuous_const).inter
      (isClosed_iInter fun g ↦ hA.preimage (hτ g))
  have hΩc : IsCompact Ω :=
    (isCompact_univ_pi fun x ↦ (hu₀ x).isCompact).of_isClosed_subset hΩ fun w hw x _ ↦ (hΩA hw).1 x
  have _ : CompactSpace Ω := isCompact_iff_compactSpace.1 hΩc
  have _ : Nonempty Ω := by
    refine ⟨τ 1 u₀, by simp [τ], fun g ↦ ?_⟩
    rw [hττ, mul_one]
    exact ⟨fun x ↦ ⟨g, rfl⟩, fun x x' h ↦ by simpa [τ] using h, fun y ↦
      ⟨u₀.symm (y * u₀ g) * g⁻¹, ⟨u₀ g, by simp⟩, by simp [τ]⟩⟩
  let _ : MulAction G Ω :=
    { smul g w := ⟨τ g w, by simp [τ], fun g' ↦ hττ g' g w ▸ w.2.2 _⟩
      one_smul w := Subtype.ext (hτ1 w w.2)
      mul_smul g g' w := Subtype.ext (hττ g g' w).symm }
  have _ : ContinuousConstSMul G Ω :=
    ⟨fun g ↦ ((hτ g).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨_, f, _, _, hfree, hf, hfs⟩ := exists_free_isMinimal_cantor G (X := Ω)
  have hbij (x) : Bijective (f x).1 := by
    refine ⟨(hΩA (f x).2).2.1, fun y ↦ ?_⟩
    obtain ⟨g, -, hg⟩ := (hΩA (f x).2).2.2 y
    exact ⟨g, hg⟩
  refine ⟨inferInstance, fun x ↦ .ofBijective _ (hbij x), inferInstance, inferInstance, hfree,
    fun g x k ↦ ?_, fun g ↦ ?_⟩
  · exact congr_fun (congr_arg Subtype.val (hfs g x)) k
  · exact (IsLocallyConstant.iff_continuous _).2
      ((continuous_apply g).comp (continuous_subtype_val.comp hf))

/-- Let `G` act freely and minimally by homeomorphisms on `X`, and let `u` be a locally constant
cocycle of this action with values in `H` that is a bijection `G ≃ H` at every point. Then
`h • x = (u x)⁻¹ h • x` defines a free minimal action of `H` by homeomorphisms with the same orbits,
and `x ↦ (u x)⁻¹ h` is locally constant for every `h`. -/
private theorem exists_mulAction_of_bijective_cocycle {G H X : Type*} [Group G] [Group H]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (u : X → G ≃ H)
    (hu : ∀ (g : G) x k, u (g • x) k = u x (k * g) * (u x g)⁻¹)
    (hlc : ∀ g, IsLocallyConstant fun x ↦ u x g) :
    ∃ _ : MulAction H X, ContinuousConstSMul H X ∧ MulAction.IsMinimal H X ∧
      (∀ (h : H) (x : X), h • x = x → h = 1) ∧
      (∀ h, IsLocallyConstant fun x ↦ (u x).symm h) ∧
      (∀ (g : G) x, u x g • x = g • x) ∧ ∀ (h : H) x, (u x).symm h • x = h • x := by
  have hone (x) : u x 1 = 1 := by simpa using hu 1 x 1
  have hlc' (h : H) : IsLocallyConstant fun x ↦ (u x).symm h := by
    refine IsLocallyConstant.iff_exists_open _ |>.2 fun x ↦
      ⟨{y | u y ((u x).symm h) = h}, (hlc _).isOpen_fiber h, by simp, fun y hy ↦ ?_⟩
    rw [Equiv.symm_apply_eq, hy]
  let act : MulAction H X :=
    { smul h x := (u x).symm h • x
      one_smul x := by
        change (u x).symm 1 • x = x
        rw [(u x).symm_apply_eq.2 (hone x).symm, one_smul]
      mul_smul h k x := by
        change (u x).symm (h * k) • x = (u ((u x).symm k • x)).symm h • (u x).symm k • x
        have := hu ((u x).symm k) x ((u ((u x).symm k • x)).symm h)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, eq_mul_inv_iff_mul_eq] at this
        rw [← mul_smul, (u x).symm_apply_eq.2 this] }
  have hsmul (h : H) (x : X) : (u x).symm h • x = h • x := rfl
  have hsmul' (g : G) (x : X) : u x g • x = g • x := by rw [← hsmul, Equiv.symm_apply_apply]
  refine ⟨act, ⟨fun h ↦ ?_⟩, ⟨fun x ↦ ?_⟩, fun h x hx ↦ ?_, hlc', hsmul', hsmul⟩
  · refine continuous_iff_continuousAt.2 fun x ↦ ?_
    refine (continuous_const_smul ((u x).symm h)).continuousAt.congr ?_
    filter_upwards [(hlc' h).eventually_eq x] with y hy
    rw [← hsmul, hy]
  · refine (MulAction.dense_orbit G x).mono ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨u x g, hsmul' g x⟩
  · rw [← hsmul] at hx
    rw [← hone x, ← hfree _ _ hx, Equiv.apply_symm_apply]

/-! ### A bijection between the free groups of ranks two and three -/

open FreeGroup

/-- The homomorphism from the free group on `x₀, x₁, x₂` to the free group on `a, b` that sends
`x₀, x₁, x₂` to `a, b a b⁻¹, b²`. -/
private def freeGroupThreeToTwo : FreeGroup (Fin 3) →* FreeGroup (Fin 2) :=
  lift ![of 0, of 1 * of 0 * (of 1)⁻¹, of 1 * of 1]

/-- `freeGroupThreeToTwo` is injective, and for every `g` its image contains `g` or `b * g`. -/
private theorem freeGroupThreeToTwo_injective_and_mem_range :
    Injective freeGroupThreeToTwo ∧
      ∀ g, g ∈ range freeGroupThreeToTwo ∨ of 1 * g ∈ range freeGroupThreeToTwo := by
  -- Through `e`, `Φ` is the action of the free group on `a, b` on itself by left multiplication.
  let A : Equiv.Perm (FreeGroup (Fin 3) × Bool) :=
    { toFun p := (of (cond p.2 1 0) * p.1, p.2)
      invFun p := ((of (cond p.2 1 0))⁻¹ * p.1, p.2)
      left_inv p := by simp
      right_inv p := by simp }
  let B : Equiv.Perm (FreeGroup (Fin 3) × Bool) :=
    { toFun p := (cond p.2 1 (of 2) * p.1, !p.2)
      invFun p := (cond p.2 (of 2)⁻¹ 1 * p.1, !p.2)
      left_inv := by rintro ⟨w, _ | _⟩ <;> simp
      right_inv := by rintro ⟨w, _ | _⟩ <;> simp }
  let Φ : FreeGroup (Fin 2) →* Equiv.Perm (FreeGroup (Fin 3) × Bool) := lift ![A, B]
  let e (p : FreeGroup (Fin 3) × Bool) : FreeGroup (Fin 2) :=
    cond p.2 (of 1)⁻¹ 1 * freeGroupThreeToTwo p.1
  have h1 (w k) : Φ (freeGroupThreeToTwo w) (k, false) = (w * k, false) := by
    induction w using FreeGroup.induction_on generalizing k with
    | one => simp
    | of i => fin_cases i <;> simp [Φ, A, B, freeGroupThreeToTwo, Equiv.Perm.inv_def]
    | inv_of i hi => simp [Equiv.symm_apply_eq, hi]
    | mul x y hx hy => simp [hx, hy, mul_assoc]
  have h2 (g p) : e (Φ g p) = g * e p := by
    induction g using FreeGroup.induction_on generalizing p with
    | one => simp
    | of i =>
      obtain ⟨w, _ | _⟩ := p <;> fin_cases i <;> simp [Φ, A, B, e, freeGroupThreeToTwo, mul_assoc]
    | inv_of i hi => simp [← hi, eq_inv_mul_iff_mul_eq]
    | mul x y hx hy => simp [hx, hy, mul_assoc]
  refine ⟨fun v w h ↦ ?_, fun g ↦ ?_⟩
  · have := h1 v 1
    rw [h, h1] at this
    simpa using this.symm
  · have := h2 g (1, false)
    rcases h : Φ g (1, false) with ⟨w, _ | _⟩
    · exact .inl ⟨w, by simpa [h, e] using this⟩
    · exact .inr ⟨w, by simpa [h, e, inv_mul_eq_iff_eq_mul] using this⟩

/-- Some bijection `u` from the free group of rank two to the free group of rank three has the
property that, for every fixed `x`, the element `u (x * g) * (u g)⁻¹` takes finitely many values as
`g` varies, and likewise for `u⁻¹`. -/
private theorem exists_equiv_freeGroup_two_three : ∃ u : FreeGroup (Fin 2) ≃ FreeGroup (Fin 3),
    (∀ x, (range fun g ↦ u (x * g) * (u g)⁻¹).Finite) ∧
      ∀ y, (range fun h ↦ u.symm (y * h) * (u.symm h)⁻¹).Finite := by
  obtain ⟨hinj, hmem⟩ := freeGroupThreeToTwo_injective_and_mem_range
  have hcons (i) (x : FreeGroup (Fin 2)) (hx : x.toWord.head? ≠ some (i, false)) :
      (of i * x).toWord = (i, true) :: x.toWord := by
    rw [← mk_eq_of, toWord_mk_mul_eq, Bool.not_true, ite_eq_right hx]
  -- Some product of two generators moves `g` into the image, and no letter of `g` cancels.
  have key (g : FreeGroup (Fin 2)) : ∃ h i j, freeGroupThreeToTwo h * g⁻¹ = of i * of j ∧
      (freeGroupThreeToTwo h).toWord = (i, true) :: (j, true) :: g.toWord := by
    obtain ⟨j, hj⟩ : ∃ j, g.toWord.head? ≠ some (j, false) := by
      by_cases h : g.toWord.head? = some (0, false)
      · exact ⟨1, by simp [h]⟩
      · exact ⟨0, h⟩
    obtain ⟨i, h, hh⟩ : ∃ i, of i * (of j * g) ∈ range freeGroupThreeToTwo := by
      rcases hmem (of j * g) with ⟨h, hh⟩ | h
      · exact ⟨0, of 0 * h, by simp [freeGroupThreeToTwo, ← hh]⟩
      · exact ⟨1, h⟩
    refine ⟨h, i, j, by simp [hh, mul_assoc], ?_⟩
    rw [hh, hcons i _ (by simp [hcons j g hj]), hcons j g hj]
  choose f i j hf hfw using key
  have hf_inj : Injective f := fun g g' h ↦ by
    have := congr_arg (fun k ↦ (freeGroupThreeToTwo k).toWord) h
    simp only [hfw, List.cons.injEq, toWord_inj] at this
    exact this.2.2
  let S : Set (FreeGroup (Fin 2)) := insert 1 (range fun p : Fin 2 × Fin 2 ↦ of p.1 * of p.2)
  have hS : S.Finite := (finite_range _).insert 1
  obtain ⟨u, hu, huS⟩ := Embedding.schroeder_bernstein_of_rel hf_inj hinj
    (fun g h ↦ freeGroupThreeToTwo h * g⁻¹ ∈ S)
    (fun g ↦ .inr ⟨(i g, j g), (hf g).symm⟩) (fun h ↦ .inl (mul_inv_cancel _))
  refine ⟨.ofBijective u hu, fun x ↦ ?_, fun y ↦ ?_⟩
  · refine (((hS.mul (finite_singleton x)).mul hS.inv).preimage hinj.injOn).subset
      (range_subset_iff.2 fun g ↦ ⟨_, ⟨_, huS (x * g), x, rfl, rfl⟩, _, inv_mem_inv.2 (huS g), ?_⟩)
    simp [mul_assoc]
  · refine ((hS.inv.mul (finite_singleton (freeGroupThreeToTwo y))).mul hS).subset
      (range_subset_iff.2 fun h ↦ ?_)
    obtain ⟨g, rfl⟩ := hu.2 h
    obtain ⟨g', hg'⟩ := hu.2 (y * u g)
    refine ⟨_, ⟨_, inv_mem_inv.2 (huS g'), _, rfl, rfl⟩, _, huS g, ?_⟩
    rw [Equiv.ofBijective_symm_apply_apply, ← hg', Equiv.ofBijective_symm_apply_apply, hg']
    simp [mul_assoc]

/--
**Free groups of ranks two and three have orbit equivalent free minimal Cantor actions.**
The free groups $F_2$ and $F_3$ have continuous actions on the Cantor space
$\{0, 1\}^{\mathbb{N}}$ that are free (only the identity fixes a point), minimal (every orbit is
dense) and topologically orbit equivalent. That is, there are a homeomorphism $h$ of the Cantor
space onto itself and maps $\alpha \colon F_2 \times \{0, 1\}^{\mathbb{N}} \to F_3$ and
$\beta \colon F_3 \times \{0, 1\}^{\mathbb{N}} \to F_2$, both locally constant in the second
variable, such that $\alpha(\gamma, x) \cdot h(x) = h(\gamma \cdot x)$ and
$\beta(\eta, y) \cdot h^{-1}(y) = h^{-1}(\eta \cdot y)$ for all $\gamma \in F_2$, $\eta \in F_3$
and all points $x$, $y$ of the Cantor space. This answers AimPL Problem 2.3, read for $F_2$ and
$F_3$, in the affirmative.

Source: AimPL: L² invariants for finitely generated groups, Problem 2.3 (K.
Medynets), http://aimpl.org/l2invariantsgroups/2/; resolution: K. Medynets, R. Sauer and A. Thom,
Cantor systems and quasi-isometry of groups, Bull. Lond. Math. Soc. 49 (2017), 709-724,
arXiv:1508.07578, Definition 2.5 (topological orbit equivalence: an orbit equivalence h with
continuous cocycles), Corollary 3.3 (non-amenable quasi-isometric finitely generated groups have
topologically orbit equivalent free Cantor minimal systems) and Corollary 3.4 (non-abelian free
groups of different rank have topologically orbit equivalent free actions),
https://doi.org/10.1112/blms.12059.
-/
theorem freeGroupsRankTwoThreeTopologicallyOrbitEquivalent_holds :
    freeGroupsRankTwoThreeTopologicallyOrbitEquivalent := by
  obtain ⟨u₀, hu₀, hu₀'⟩ := exists_equiv_freeGroup_two_three
  obtain ⟨_, u, _, _, hfree, hu, hlc⟩ := exists_isMinimal_cantor_cocycle u₀ hu₀ hu₀'
  obtain ⟨_, _, _, hfree', hlc', hα, hβ⟩ := exists_mulAction_of_bijective_cocycle hfree u hu hlc
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hfree, hfree', .refl _, fun γ x ↦ u x γ, fun η y ↦ (u y).symm η, hlc, hlc', hα, hβ⟩

end MathlibExt.Dynamics.FreeGroupsCantorOrbitEquivAIMGeometricGroupTheoryProblem141Wanted
