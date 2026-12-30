/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.Frames
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.MatrixLogarithm
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Sheaves.EtaleSpace

/-!
# Logarithmic frames near one puncture

A rank-`r` local system on `ℂ \ S` has a logarithmic frame over each convex open set with at most
one point of `S` (`exists_logFrame_of_disjoint`, `exists_logFrame_of_mem`), and outside a large disc
it has coordinates in which its sections solve `u' = z⁻¹ B u` (`exists_model_at_infinity`). Families
of germs along `ζ ↦ a + exp ζ` that are locally given by sections are the lifts to the étalé space,
a covering; the translation by `2πi` acts on them by the monodromy, and `exp (ζ B)` trivializes them
when `exp (2πi B)` is the monodromy.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

open CategoryTheory TopologicalSpace Opposite Filter
open scoped Topology Matrix
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

variable {S : Finset ℂ} {r : ℕ} {L : TopCat.Sheaf (ModuleCat.{0} ℂ) (puncturedLine S)}

/-! ### Families of germs along a map -/

section

variable {X : TopCat.{0}} (F : TopCat.Presheaf (ModuleCat.{0} ℂ) X)
variable {A : Type} [TopologicalSpace A] (f : C(A, X))

/-- A family of germs along `f` is flat when it is locally given by sections. -/
private def IsFlat (s : ∀ α, F.stalk (f α)) : Prop :=
  ∀ α, ∃ (V : Opens X) (_ : f α ∈ V) (t : ToType (F.obj (op V))),
    ∀ᶠ β in 𝓝 α, ∃ h : f β ∈ V, s β = ConcreteCategory.hom (F.germ V (f β) h) t

/-- The space of flat families of germs along `f`. -/
private def flatSections : Submodule ℂ (∀ α, F.stalk (f α)) where
  carrier := {s | IsFlat F f s}
  zero_mem' := fun α => ⟨⊤, trivial, 0, .of_forall fun β => ⟨trivial, (map_zero _).symm⟩⟩
  add_mem' := by
    intro s s' hs hs' α
    obtain ⟨V, hV, t, ht⟩ := hs α
    obtain ⟨V', hV', t', ht'⟩ := hs' α
    refine ⟨V ⊓ V', ⟨hV, hV'⟩,
      ConcreteCategory.hom (F.map (homOfLE (inf_le_left : V ⊓ V' ≤ V)).op) t +
        ConcreteCategory.hom (F.map (homOfLE (inf_le_right : V ⊓ V' ≤ V')).op) t', ?_⟩
    filter_upwards [ht, ht'] with β hβ hβ'
    obtain ⟨h1, e1⟩ := hβ
    obtain ⟨h2, e2⟩ := hβ'
    refine ⟨⟨h1, h2⟩, ?_⟩
    have r1 := TopCat.Presheaf.germ_res_apply F (homOfLE (inf_le_left : V ⊓ V' ≤ V)) (f β)
      ⟨h1, h2⟩ t
    have r2 := TopCat.Presheaf.germ_res_apply F (homOfLE (inf_le_right : V ⊓ V' ≤ V')) (f β)
      ⟨h1, h2⟩ t'
    change s β + s' β = _
    rw [map_add, e1, e2]
    exact congrArg₂ (· + ·) r1.symm r2.symm
  smul_mem' := by
    intro c s hs α
    obtain ⟨V, hV, t, ht⟩ := hs α
    refine ⟨V, hV, c • t, ?_⟩
    filter_upwards [ht] with β hβ
    obtain ⟨h1, e1⟩ := hβ
    refine ⟨h1, ?_⟩
    rw [map_smul, ← e1]
    rfl

variable {F f}

/-- A flat family is a continuous lift of `f` to the étalé space. -/
private theorem IsFlat.continuous {s : ∀ α, F.stalk (f α)} (hs : IsFlat F f s) :
    Continuous fun α => (⟨f α, s α⟩ : TopCat.Presheaf.EtaleSpace F) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, t', rfl⟩
  rw [isOpen_iff_mem_nhds]
  rintro α ⟨hU, hα⟩
  obtain ⟨V, hV, t, ht⟩ := hs α
  obtain ⟨h0, e0⟩ := ht.self_of_nhds
  obtain ⟨W, hW, iU, iV, hWe⟩ := F.germ_eq (f α) hU hV t' t (hα.symm.trans e0)
  filter_upwards [ht, f.continuous.continuousAt.preimage_mem_nhds (W.isOpen.mem_nhds hW)]
    with β hβ hβW
  obtain ⟨h1, e1⟩ := hβ
  refine ⟨iU.le hβW, ?_⟩
  change s β = _
  rw [e1, ← TopCat.Presheaf.germ_res_apply F iV (f β) hβW t, ← hWe,
    TopCat.Presheaf.germ_res_apply]

private theorem mk_cast (e : TopCat.Presheaf.EtaleSpace F) {x : X} (h : e.base = x) :
    (⟨x, h ▸ e.germ⟩ : TopCat.Presheaf.EtaleSpace F) = e := by cases h; rfl

/-- A continuous lift of `f` to the étalé space is a flat family. -/
private theorem exists_flat_of_lift {G : A → TopCat.Presheaf.EtaleSpace F} (hG : Continuous G)
    (hb : ∀ α, (G α).base = f α) :
    ∃ s ∈ flatSections F f, ∀ α, (⟨f α, s α⟩ : TopCat.Presheaf.EtaleSpace F) = G α := by
  refine ⟨fun α => hb α ▸ (G α).germ, fun α => ?_, fun α => mk_cast (G α) (hb α)⟩
  obtain ⟨V, hV, t, ht⟩ := TopCat.Presheaf.EtaleSpace.exists_section_of_tendsto (hG.tendsto α)
  refine ⟨V, hb α ▸ hV, t, ?_⟩
  filter_upwards [ht] with β hβ
  have key : ∃ h : (⟨f β, hb β ▸ (G β).germ⟩ : TopCat.Presheaf.EtaleSpace F).base ∈ V,
      (⟨f β, hb β ▸ (G β).germ⟩ : TopCat.Presheaf.EtaleSpace F).germ =
        ConcreteCategory.hom (F.germ V _ h) t := by
    rw [mk_cast (G β) (hb β)]
    exact hβ
  exact key

/-- A flat family with the germ of a section at one point is given by that section nearby. -/
private theorem IsFlat.eventually_eq {s : ∀ α, F.stalk (f α)} (hs : IsFlat F f s) {α : A}
    {V : Opens X} (hV : f α ∈ V) (t : ToType (F.obj (op V)))
    (h : s α = ConcreteCategory.hom (F.germ V (f α) hV) t) :
    ∀ᶠ β in 𝓝 α, ∃ hβ : f β ∈ V, s β = ConcreteCategory.hom (F.germ V (f β) hβ) t := by
  obtain ⟨V', hV', t', ht'⟩ := hs α
  obtain ⟨h0, e0⟩ := ht'.self_of_nhds
  obtain ⟨W, hW, iU, iV, hWe⟩ := F.germ_eq (f α) hV h0 t t' (h.symm.trans e0)
  filter_upwards [ht', f.continuous.continuousAt.preimage_mem_nhds (W.isOpen.mem_nhds hW)]
    with β hβ hβW
  obtain ⟨h1, e1⟩ := hβ
  refine ⟨iU.le hβW, ?_⟩
  rw [e1, ← TopCat.Presheaf.germ_res_apply F iV (f β) hβW t', ← hWe,
    TopCat.Presheaf.germ_res_apply]

/-- Germs at equal points. -/
private def stalkCast {x y : X} (h : x = y) : F.stalk x ≃ₗ[ℂ] F.stalk y :=
  h ▸ LinearEquiv.refl ℂ _

private theorem mk_stalkCast {x y : X} (h : x = y) (g : F.stalk x) :
    (⟨y, stalkCast h g⟩ : TopCat.Presheaf.EtaleSpace F) = ⟨x, g⟩ := by cases h; rfl

private theorem eq_of_mk_eq {x : X} {g g' : F.stalk x}
    (h : (⟨x, g⟩ : TopCat.Presheaf.EtaleSpace F) = ⟨x, g'⟩) : g = g' := by
  rw [TopCat.Presheaf.EtaleSpace.mk.injEq] at h
  exact eq_of_heq h.2

/-- **Parallel transport.** Over a simply connected space along which `F` is locally constant, a
germ at one point extends to a unique flat family. -/
private theorem existsUnique_flat [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (hloc : ∀ x, ∃ W : Opens X, x ∈ W ∧
      ∀ y (hy : y ∈ W), Function.Bijective (ConcreteCategory.hom (F.germ W y hy)))
    (α₀ : A) (g : F.stalk (f α₀)) : ∃! s : flatSections F f, s.1 α₀ = g := by
  have hex := (TopCat.Presheaf.EtaleSpace.isCoveringMap_base hloc).existsUnique_continuousMap_lifts
    f α₀ (⟨f α₀, g⟩ : TopCat.Presheaf.EtaleSpace F) rfl
  obtain ⟨G, ⟨hG0, hGp⟩, -⟩ := id hex
  obtain ⟨s, hs, hsG⟩ := exists_flat_of_lift G.continuous (congrFun hGp)
  refine ⟨⟨s, hs⟩, ?_, ?_⟩
  · have h := (hsG α₀).trans hG0
    rw [TopCat.Presheaf.EtaleSpace.mk.injEq] at h
    exact eq_of_heq h.2
  · rintro ⟨s', hs'⟩ hs'0
    have h : (⟨_, IsFlat.continuous hs'⟩ : C(A, TopCat.Presheaf.EtaleSpace F)) =
        ⟨_, IsFlat.continuous hs⟩ := by
      refine hex.unique ⟨?_, rfl⟩ ⟨(hsG α₀).trans hG0, rfl⟩
      change (⟨f α₀, s' α₀⟩ : TopCat.Presheaf.EtaleSpace F) = ⟨f α₀, g⟩
      rw [show s' α₀ = g from hs'0]
    refine Subtype.ext (funext fun α => ?_)
    have hα := DFunLike.congr_fun h α
    change (⟨f α, s' α⟩ : TopCat.Presheaf.EtaleSpace F) = ⟨f α, s α⟩ at hα
    rw [TopCat.Presheaf.EtaleSpace.mk.injEq] at hα
    exact eq_of_heq hα.2

/-- Evaluation of flat families at a point, as a linear isomorphism onto the stalk. -/
private def flatEquiv [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (hloc : ∀ x, ∃ W : Opens X, x ∈ W ∧
      ∀ y (hy : y ∈ W), Function.Bijective (ConcreteCategory.hom (F.germ W y hy)))
    (α₀ : A) : flatSections F f ≃ₗ[ℂ] F.stalk (f α₀) :=
  LinearEquiv.ofBijective ((LinearMap.proj α₀).comp (flatSections F f).subtype)
    ⟨fun _ s' h => (existsUnique_flat hloc α₀ (s'.1 α₀)).unique h rfl,
      fun g => (existsUnique_flat hloc α₀ g).exists⟩

/-- **Monodromy.** A self-map `σ` of the parameter space over the identity of `X` acts on the flat
families by a linear automorphism. -/
private theorem exists_monodromy [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (hloc : ∀ x, ∃ W : Opens X, x ∈ W ∧
      ∀ y (hy : y ∈ W), Function.Bijective (ConcreteCategory.hom (F.germ W y hy)))
    (σ : C(A, A)) (hσ : ∀ α, f (σ α) = f α) :
    ∃ T : flatSections F f ≃ₗ[ℂ] flatSections F f, ∀ (m : flatSections F f) (α : A),
      (⟨f α, (T m).1 α⟩ : TopCat.Presheaf.EtaleSpace F) = ⟨f (σ α), m.1 (σ α)⟩ := by
  obtain ⟨α₀⟩ : Nonempty A := inferInstance
  let T : flatSections F f ≃ₗ[ℂ] flatSections F f :=
    (flatEquiv hloc (σ α₀)).trans ((stalkCast (hσ α₀)).trans (flatEquiv hloc α₀).symm)
  refine ⟨T, fun m α => ?_⟩
  obtain ⟨s, hs, hsG⟩ := exists_flat_of_lift ((IsFlat.continuous m.2).comp σ.continuous) hσ
  have h0 : (T m).1 α₀ = stalkCast (hσ α₀) (m.1 (σ α₀)) :=
    (flatEquiv hloc α₀).apply_symm_apply _
  have h1 : s α₀ = stalkCast (hσ α₀) (m.1 (σ α₀)) :=
    eq_of_mk_eq ((hsG α₀).trans (mk_stalkCast (hσ α₀) _).symm)
  have h2 : T m = ⟨s, hs⟩ := (existsUnique_flat hloc α₀ _).unique h0 h1
  rw [h2]
  exact hsG α

end

/-! ### The exponential chart -/

/-- The period `2πi` of the exponential. -/
private def period : ℂ := 2 * Real.pi * Complex.I

/-- The exponential chart `ζ ↦ a + exp ζ` with values in the punctured line. -/
private def expChart {S : Finset ℂ} {a : ℂ} {H : Set ℂ} (hHS : ∀ ζ ∈ H, a + Complex.exp ζ ∉ S) :
    C(H, puncturedLine S) :=
  ⟨fun ζ => (⟨a + Complex.exp ζ, hHS ζ ζ.2⟩ : {z : ℂ | z ∉ S}), by fun_prop⟩

/-- Translation by the period. -/
private def shift {H : Set ℂ} (hHp : ∀ ζ ∈ H, ζ + period ∈ H) : C(H, H) :=
  ⟨fun ζ => ⟨ζ + period, hHp ζ ζ.2⟩, by fun_prop⟩

private theorem expChart_shift {S : Finset ℂ} {a : ℂ} {H : Set ℂ}
    (hHS : ∀ ζ ∈ H, a + Complex.exp ζ ∉ S) (hHp : ∀ ζ ∈ H, ζ + period ∈ H) (ζ : H) :
    expChart hHS (shift hHp ζ) = expChart hHS ζ :=
  Subtype.ext (congrArg (a + ·) (Complex.exp_periodic ζ.1))

/-- The model solution `exp (ζ B) v` along the exponential chart. -/
private def model {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (ζ : ℂ) (v : Fin r → ℂ) : Fin r → ℂ :=
  NormedSpace.exp (ζ • B) *ᵥ v

private theorem model_add_period {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (ζ : ℂ) (v : Fin r → ℂ) :
    model B (ζ + period) v = model B ζ (NormedSpace.exp (period • B) *ᵥ v) := by
  unfold model
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl B).smul_left _).smul_right _),
    Matrix.mulVec_mulVec]

open scoped Matrix.Norms.Operator in
private theorem hasDerivAt_model {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ) {l : ℂ → ℂ}
    {l' z : ℂ} (hl : HasDerivAt l l' z) :
    HasDerivAt (fun w => model B (l w) v) (l' • (B *ᵥ model B (l z) v)) z := by
  let mv : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := fun M => M *ᵥ v
      map_add' := fun M N => Matrix.add_mulVec M N v
      map_smul' := fun c M => Matrix.smul_mulVec c M v }
  have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) B (l z)).scomp z hl
  have h2 := mv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z h1
  have h3 : HasDerivAt (fun w => model B (l w) v)
      ((l' • (B * NormedSpace.exp (l z • B))) *ᵥ v) z := h2
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at h3
  exact h3

/-- The model values of two flat families with the same germ over points `n` periods apart
agree. -/
private theorem model_eq_of_nat {a : ℂ} {H : Set ℂ} [SimplyConnectedSpace H]
    [LocallyPathConnectedSpace H] {hHS : ∀ ζ ∈ H, a + Complex.exp ζ ∉ S}
    (hHp : ∀ ζ ∈ H, ζ + period ∈ H)
    (hloc : ∀ x, ∃ W : Opens (puncturedLine S), x ∈ W ∧
      ∀ y (hy : y ∈ W), Function.Bijective (ConcreteCategory.hom (L.presheaf.germ W y hy)))
    (c : flatSections L.presheaf (expChart hHS) →ₗ[ℂ] (Fin r → ℂ))
    (B : Matrix (Fin r) (Fin r) ℂ)
    (T : flatSections L.presheaf (expChart hHS) ≃ₗ[ℂ] flatSections L.presheaf (expChart hHS))
    (hT : ∀ (m : flatSections L.presheaf (expChart hHS)) (ζ : H),
      (⟨expChart hHS ζ, (T m).1 ζ⟩ : TopCat.Presheaf.EtaleSpace L.presheaf) =
        ⟨expChart hHS (shift hHp ζ), m.1 (shift hHp ζ)⟩)
    (hB : ∀ m, NormedSpace.exp (period • B) *ᵥ c m = c (T m)) (n : ℕ) :
    ∀ (ζ ζ' : H), ζ'.1 = ζ.1 + n * period →
      ∀ m m' : flatSections L.presheaf (expChart hHS),
        (⟨expChart hHS ζ, m.1 ζ⟩ : TopCat.Presheaf.EtaleSpace L.presheaf) =
          ⟨expChart hHS ζ', m'.1 ζ'⟩ → model B ζ (c m) = model B ζ' (c m') := by
  induction n with
  | zero =>
    intro ζ ζ' h m m' hmm
    obtain rfl : ζ' = ζ := Subtype.ext (by simpa using h)
    rw [(flatEquiv hloc ζ').injective (eq_of_mk_eq hmm)]
  | succ n ih =>
    intro ζ ζ' h m m' hmm
    have hmem : ∀ k : ℕ, ζ.1 + k * period ∈ H := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have e : ζ.1 + ((k + 1 : ℕ) : ℂ) * period = ζ.1 + k * period + period := by
          push_cast; ring
        rw [e]
        exact hHp _ ihk
    have hζ' : ζ' = shift hHp ⟨ζ.1 + n * period, hmem n⟩ := by
      apply Subtype.ext
      rw [h]
      change _ = ζ.1 + n * period + period
      push_cast
      ring
    subst hζ'
    rw [ih ζ ⟨ζ.1 + n * period, hmem n⟩ rfl m (T m') (hmm.trans (hT m' _).symm), ← hB m',
      ← model_add_period]
    rfl

/-- Over the image of the exponential chart, a rank-`r` local system has coordinates in which its
sections solve `u' = (z - a)⁻¹ B u` for one constant matrix `B`. -/
private theorem exists_local_model (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L)
    (hrank : ∀ z : puncturedLine S, Module.finrank ℂ (L.presheaf.stalk z) = r) {a : ℂ} {H : Set ℂ}
    (hHo : IsOpen H) [SimplyConnectedSpace H] (hHp : ∀ ζ ∈ H, ζ + period ∈ H)
    (hHS : ∀ ζ ∈ H, a + Complex.exp ζ ∉ S) :
    ∃ (B : Matrix (Fin r) (Fin r) ℂ)
      (ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ)),
      (∀ ζ : H, Function.Bijective (ψ (expChart hHS ζ))) ∧
      ∀ ζ : H, SolvesAt ψ ((Complex.exp ζ)⁻¹ • B) (expChart hHS ζ) := by
  classical
  have : LocallyPathConnectedSpace H := hHo.locallyPathConnectedSpace
  have hloc := exists_germ_bijective hL
  obtain ⟨T, hT⟩ := exists_monodromy hloc (shift hHp) (expChart_shift hHS hHp)
  obtain ⟨⟨ζ₀, hζ₀⟩⟩ : Nonempty H := inferInstance
  have hfin : Module.Finite ℂ (flatSections L.presheaf (expChart hHS)) := by
    have := stalk_finite hL (expChart hHS ⟨ζ₀, hζ₀⟩)
    exact Module.Finite.equiv (flatEquiv hloc ⟨ζ₀, hζ₀⟩).symm
  have hdim : Module.finrank ℂ (flatSections L.presheaf (expChart hHS)) = r :=
    (flatEquiv hloc ⟨ζ₀, hζ₀⟩).finrank_eq.trans (hrank _)
  let b := Module.finBasisOfFinrankEq ℂ (flatSections L.presheaf (expChart hHS)) hdim
  let c : flatSections L.presheaf (expChart hHS) ≃ₗ[ℂ] (Fin r → ℂ) := b.equivFun
  have hdet : IsUnit (LinearMap.toMatrix b b T.toLinearMap).det := LinearEquiv.isUnit_det T b b
  obtain ⟨B₀, hB₀⟩ := exists_matrix_log hdet
  have hper : period ≠ 0 := by
    unfold period
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let B := period⁻¹ • B₀
  have hB : ∀ m, NormedSpace.exp (period • B) *ᵥ c m = c (T m) := by
    intro m
    have e : period • B = B₀ := by simp only [B, smul_smul, mul_inv_cancel₀ hper, one_smul]
    rw [e, hB₀]
    exact LinearMap.toMatrix_mulVec_repr b b T.toLinearMap m
  have hkey : ∀ (ζ ζ' : H) (m m' : flatSections L.presheaf (expChart hHS)),
      (⟨expChart hHS ζ, m.1 ζ⟩ : TopCat.Presheaf.EtaleSpace L.presheaf) =
        ⟨expChart hHS ζ', m'.1 ζ'⟩ → model B ζ (c m) = model B ζ' (c m') := by
    intro ζ ζ' m m' h
    have hpt : expChart hHS ζ = expChart hHS ζ' := congrArg TopCat.Presheaf.EtaleSpace.base h
    have hexp : Complex.exp ζ'.1 = Complex.exp ζ.1 := by
      have h1 : a + Complex.exp ζ.1 = a + Complex.exp ζ'.1 := congrArg Subtype.val hpt
      exact (add_left_cancel h1).symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact model_eq_of_nat hHp hloc c.toLinearMap B T hT hB k ζ ζ'
        (by rw [hn]; unfold period; push_cast; ring) m m' h
    · exact (model_eq_of_nat hHp hloc c.toLinearMap B T hT hB k ζ' ζ
        (by rw [hn]; unfold period; push_cast; ring) m' m h.symm).symm
  let ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ) := fun x =>
    if h : ∃ ζ : H, expChart hHS ζ = x then
      ((NormedSpace.exp (h.choose.1 • B)).mulVecLin).comp
        (c.toLinearMap.comp ((flatEquiv hloc h.choose).symm.toLinearMap.comp
          (stalkCast h.choose_spec.symm).toLinearMap))
    else 0
  have hψ : ∀ (ζ : H) (m : flatSections L.presheaf (expChart hHS)),
      ψ (expChart hHS ζ) (m.1 ζ) = model B ζ (c m) := by
    intro ζ m
    have h : ∃ ζ' : H, expChart hHS ζ' = expChart hHS ζ := ⟨ζ, rfl⟩
    have e1 : ψ (expChart hHS ζ) (m.1 ζ) = model B h.choose
        (c ((flatEquiv hloc h.choose).symm (stalkCast h.choose_spec.symm (m.1 ζ)))) := by
      simp only [ψ, dite_eq_left h]
      rfl
    rw [e1]
    apply hkey
    have e2 : ((flatEquiv hloc h.choose).symm (stalkCast h.choose_spec.symm (m.1 ζ))).1 h.choose =
        stalkCast h.choose_spec.symm (m.1 ζ) := (flatEquiv hloc h.choose).apply_symm_apply _
    rw [e2]
    exact mk_stalkCast _ _
  refine ⟨B, ψ, fun ζ => ?_, fun ζ V hV t => ?_⟩
  · have hE : IsUnit (NormedSpace.exp (ζ.1 • B)) := Matrix.isUnit_exp _
    have hfun : (ψ (expChart hHS ζ) : _ → _) =
        (fun v => NormedSpace.exp (ζ.1 • B) *ᵥ v) ∘ (c ∘ (flatEquiv hloc ζ).symm) := by
      funext g
      obtain ⟨m, rfl⟩ := (flatEquiv hloc ζ).surjective g
      have h1 := hψ ζ m
      rw [Function.comp_apply, Function.comp_apply, LinearEquiv.symm_apply_apply]
      exact h1
    rw [hfun]
    exact Function.Bijective.comp
      ⟨Matrix.mulVec_injective_of_isUnit hE, Matrix.mulVec_surjective_iff_isUnit.2 hE⟩
      (c.bijective.comp (flatEquiv hloc ζ).symm.bijective)
  · let m := (flatEquiv hloc ζ).symm (ConcreteCategory.hom (L.presheaf.germ V _ hV) t)
    have hm0 : m.1 ζ = ConcreteCategory.hom (L.presheaf.germ V _ hV) t :=
      (flatEquiv hloc ζ).apply_symm_apply _
    have hm : ∀ᶠ β : H in 𝓝 ζ, ∃ h : expChart hHS β ∈ V,
        m.1 β = ConcreteCategory.hom (L.presheaf.germ V _ h) t := IsFlat.eventually_eq m.2 hV t hm0
    let l : ℂ → ℂ := fun z => ζ.1 + Complex.log ((z - a) * Complex.exp (-ζ.1))
    have h2 : (a + Complex.exp ζ.1 - a) * Complex.exp (-ζ.1) = 1 := by
      rw [add_sub_cancel_left, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hl0 : l (a + Complex.exp ζ.1) = ζ.1 := by
      simp only [l]
      rw [h2, Complex.log_one, add_zero]
    have hld : HasDerivAt l (Complex.exp ζ.1)⁻¹ (a + Complex.exp ζ.1) := by
      have h1 : HasDerivAt (fun z : ℂ => (z - a) * Complex.exp (-ζ.1)) (Complex.exp (-ζ.1))
          (a + Complex.exp ζ.1) := by
        simpa using ((hasDerivAt_id (a + Complex.exp ζ.1)).sub_const a).mul_const
          (Complex.exp (-ζ.1))
      have h3 := (h1.clog (by rw [h2]; exact Complex.one_mem_slitPlane)).const_add ζ.1
      rw [h2, div_one] at h3
      rw [← Complex.exp_neg]
      exact h3
    refine ⟨fun z => model B (l z) (c m), ?_, by
      rw [Matrix.smul_mulVec]
      exact hasDerivAt_model B (c m) hld⟩
    have hcont : Tendsto (fun y : puncturedLine S => l y.1) (𝓝 (expChart hHS ζ)) (𝓝 ζ.1) := by
      have h4 : Tendsto l (𝓝 (a + Complex.exp ζ.1)) (𝓝 (l (a + Complex.exp ζ.1))) :=
        hld.continuousAt.tendsto
      rw [hl0] at h4
      exact h4.comp (continuous_subtype_val.tendsto (expChart hHS ζ))
    have hm' : ∀ᶠ w in 𝓝 ζ.1, ∀ β : H, β.1 = w → ∃ h : expChart hHS β ∈ V,
        m.1 β = ConcreteCategory.hom (L.presheaf.germ V _ h) t := by
      rw [nhds_subtype_eq_comap, eventually_comap] at hm
      exact hm
    have hne : ∀ᶠ y : puncturedLine S in 𝓝 (expChart hHS ζ), y.1 ≠ a := by
      refine (continuous_subtype_val.continuousAt).eventually_ne ?_
      change a + Complex.exp ζ.1 ≠ a
      simp [Complex.exp_ne_zero]
    filter_upwards [hcont.eventually hm', hcont.eventually (hHo.mem_nhds ζ.2), hne]
      with y hy1 hy2 hya
    have hexp : a + Complex.exp (l y.1) = y.1 := by
      simp only [l]
      rw [Complex.exp_add, Complex.exp_log (mul_ne_zero (sub_ne_zero.2 hya)
        (Complex.exp_ne_zero _)), mul_left_comm, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, mul_one]
      ring
    have hkey2 : ∀ (β : H) (y' : puncturedLine S), expChart hHS β = y' →
        (∃ h : expChart hHS β ∈ V, m.1 β = ConcreteCategory.hom (L.presheaf.germ V _ h) t) →
          ∃ hy : y' ∈ V, ψ y' (ConcreteCategory.hom (L.presheaf.germ V y' hy) t) =
            model B β.1 (c m) := by
      rintro β _ rfl ⟨h, e⟩
      exact ⟨h, by rw [← e]; exact hψ β m⟩
    exact hkey2 ⟨l y.1, hy2⟩ y (Subtype.ext hexp) (hy1 _ rfl)

/-! ### Frames -/

/-- For a convex open `W` containing `a`, the set of `ζ` with `a + exp ζ ∈ W` is contractible: it
retracts to a half-plane by moving `ζ` to the left. -/
private theorem contractibleSpace_expPreimage {W : Set ℂ} (hWo : IsOpen W) (hWc : Convex ℝ W)
    {a : ℂ} (ha : a ∈ W) : ContractibleSpace {ζ : ℂ | a + Complex.exp ζ ∈ W} := by
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hWo a ha
  let m : ℝ := Real.log δ - 1
  let H : Set ℂ := {ζ : ℂ | a + Complex.exp ζ ∈ W}
  have hleft : ∀ ζ ∈ H, ∀ s : ℝ, 0 ≤ s → ζ - (s : ℂ) ∈ H := by
    intro ζ hζ s hs
    have h := hWc.add_smul_sub_mem ha hζ (t := Real.exp (-s))
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 hs)⟩
    rw [add_sub_cancel_left, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add] at h
    change a + Complex.exp (ζ - (s : ℂ)) ∈ W
    have e : ζ - (s : ℂ) = ((-s : ℝ) : ℂ) + ζ := by push_cast; ring
    rw [e]
    exact h
  have hhalf : ∀ ζ : ℂ, ζ.re ≤ m → ζ ∈ H := by
    intro ζ hζ
    apply hδW
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    calc Real.exp ζ.re ≤ Real.exp m := Real.exp_le_exp.2 hζ
      _ < Real.exp (Real.log δ) := Real.exp_lt_exp.2 (by simp [m])
      _ = δ := Real.exp_log hδ
  let s : H → ℝ := fun ζ => max (ζ.1.re - m) 0
  have hs₀ : ∀ ζ, 0 ≤ s ζ := fun ζ => le_max_right _ _
  have hs₁ : Continuous s := by fun_prop
  let ρ : C(H, H) := ⟨fun ζ => ⟨ζ.1 - (s ζ : ℂ), hleft ζ ζ.2 _ (hs₀ ζ)⟩, by fun_prop⟩
  have hρre : ∀ ζ, (ρ ζ).1.re ≤ m := by
    intro ζ
    change (ζ.1 - (s ζ : ℂ)).re ≤ m
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith [le_max_left (ζ.1.re - m) 0]
  have h1 : (ContinuousMap.id H).Homotopic ρ := ⟨
    { toFun := fun q => ⟨q.2.1 - (((q.1 : ℝ) * s q.2 : ℝ) : ℂ),
        hleft q.2 q.2.2 _ (mul_nonneg q.1.2.1 (hs₀ _))⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun ζ => Subtype.ext (by simp)
      map_one_left := fun ζ => Subtype.ext (by simp [ρ]) }⟩
  have hmH : (m : ℂ) ∈ H := hhalf _ (by simp)
  have h2 : ρ.Homotopic (ContinuousMap.const H ⟨(m : ℂ), hmH⟩) := ⟨
    { toFun := fun q => ⟨(1 - (q.1 : ℝ) : ℝ) • (ρ q.2).1 + ((q.1 : ℝ) : ℝ) • (m : ℂ),
        hhalf _ (by
          rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
            Complex.re_ofReal_mul, Complex.ofReal_re]
          nlinarith [hρre q.2, q.1.2.1, q.1.2.2])⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun ζ => Subtype.ext (by simp)
      map_one_left := fun ζ => Subtype.ext (by simp) }⟩
  exact (contractible_iff_id_nullhomotopic H).2 ⟨_, h1.trans h2⟩

/-- A logarithmic frame over a convex open set containing exactly one point of `S`. -/
theorem exists_logFrame_of_mem (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L)
    (hrank : ∀ z : puncturedLine S, Module.finrank ℂ (L.presheaf.stalk z) = r) {W : Set ℂ}
    (hWo : IsOpen W) (hWc : Convex ℝ W) {a : ℂ} (ha : a ∈ W) (haS : a ∈ S)
    (hWS : ∀ z ∈ W, z ∈ S → z = a) :
    ∃ ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ), LogFrame W ψ := by
  let H : Set ℂ := {ζ : ℂ | a + Complex.exp ζ ∈ W}
  have hHo : IsOpen H := hWo.preimage (by fun_prop)
  have : ContractibleSpace H := contractibleSpace_expPreimage hWo hWc ha
  have : SimplyConnectedSpace H := SimplyConnectedSpace.ofContractible H
  have hHp : ∀ ζ ∈ H, ζ + period ∈ H := fun ζ hζ => by
    change a + Complex.exp (ζ + 2 * Real.pi * Complex.I) ∈ W
    rw [Complex.exp_periodic ζ]
    exact hζ
  have hHS : ∀ ζ ∈ H, a + Complex.exp ζ ∉ S := fun ζ hζ h => by
    have := hWS _ hζ h
    simp [Complex.exp_ne_zero] at this
  obtain ⟨B, ψ, hbij, hsec⟩ := exists_local_model hL hrank hHo hHp hHS
  have hsurj : ∀ x : puncturedLine S, x.1 ∈ W → ∃ ζ : H, expChart hHS ζ = x ∧
      Complex.exp ζ = x.1 - a := by
    intro x hx
    have hxa : x.1 - a ≠ 0 := sub_ne_zero.2 fun h => x.2 (by rw [h]; exact haS)
    have he : a + Complex.exp (Complex.log (x.1 - a)) = x.1 := by
      rw [Complex.exp_log hxa]
      ring
    refine ⟨⟨Complex.log (x.1 - a), ?_⟩, Subtype.ext he, Complex.exp_log hxa⟩
    change a + Complex.exp (Complex.log (x.1 - a)) ∈ W
    rw [he]
    exact hx
  have hsolve : ∀ x : puncturedLine S, x.1 ∈ W → SolvesAt ψ ((x.1 - a)⁻¹ • B) x := by
    intro x hx
    obtain ⟨ζ, rfl, hζ⟩ := hsurj x hx
    rw [← hζ]
    exact hsec ζ
  refine ⟨ψ, fun x hx => ?_, fun x hx => ?_, fun b hb hbW => ?_⟩
  · obtain ⟨ζ, rfl, -⟩ := hsurj x hx
    exact (hbij ζ).1
  · have hxa : x.1 - a ≠ 0 := sub_ne_zero.2 fun h => x.2 (by rw [h]; exact haS)
    refine ⟨fun z => (z - a)⁻¹ • B, EntriesAnalyticAt.smul
      ((analyticAt_id.sub analyticAt_const).inv hxa) (entriesAnalyticAt_const B x.1), ?_⟩
    exact ((continuous_subtype_val.tendsto x).eventually (hWo.mem_nhds hx)).mono hsolve
  · obtain rfl := hWS b hbW hb
    refine ⟨fun _ => B, entriesAnalyticAt_const B b, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hWo.mem_nhds hbW)] with z hz y hy
    subst hy
    exact hsolve y hz

/-- A logarithmic frame over a convex open set without points of `S`. -/
theorem exists_logFrame_of_disjoint (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L)
    (hrank : ∀ z : puncturedLine S, Module.finrank ℂ (L.presheaf.stalk z) = r) {W : Set ℂ}
    (hWo : IsOpen W) (hWc : Convex ℝ W) (hWS : ∀ z ∈ W, z ∉ S) :
    ∃ ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ), LogFrame W ψ := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨fun _ => 0, fun x hx => hx.elim, fun x hx => hx.elim, fun a _ ha => ha.elim⟩
  have : ContractibleSpace W := hWc.contractibleSpace ⟨z₀, hz₀⟩
  have : SimplyConnectedSpace W := SimplyConnectedSpace.ofContractible W
  have : LocallyPathConnectedSpace W := hWo.locallyPathConnectedSpace
  let f : C(W, puncturedLine S) := ⟨fun w => (⟨w.1, hWS w w.2⟩ : {z : ℂ | z ∉ S}), by fun_prop⟩
  have hloc := exists_germ_bijective hL
  let w₀ : W := ⟨z₀, hz₀⟩
  have hfin : Module.Finite ℂ (flatSections L.presheaf f) := by
    have := stalk_finite hL (f w₀)
    exact Module.Finite.equiv (flatEquiv hloc w₀).symm
  have hdim : Module.finrank ℂ (flatSections L.presheaf f) = r :=
    (flatEquiv hloc w₀).finrank_eq.trans (hrank _)
  let c : flatSections L.presheaf f ≃ₗ[ℂ] (Fin r → ℂ) :=
    (Module.finBasisOfFinrankEq ℂ (flatSections L.presheaf f) hdim).equivFun
  let ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ) := fun x =>
    if h : x.1 ∈ W then
      c.toLinearMap.comp ((flatEquiv (f := f) hloc ⟨x.1, h⟩).symm.toLinearMap :
        L.presheaf.stalk x →ₗ[ℂ] flatSections L.presheaf f)
    else 0
  have hψ : ∀ (w : W) (m : flatSections L.presheaf f), ψ (f w) (m.1 w) = c m := by
    intro w m
    have e : ψ (f w) = c.toLinearMap.comp (flatEquiv hloc w).symm.toLinearMap := dite_eq_left w.2
    rw [e]
    change c ((flatEquiv hloc w).symm (flatEquiv hloc w m)) = c m
    rw [LinearEquiv.symm_apply_apply]
  have hsolve : ∀ x : puncturedLine S, x.1 ∈ W → SolvesAt ψ 0 x := by
    intro x hx V hV t
    let w : W := ⟨x.1, hx⟩
    let m := (flatEquiv hloc w).symm (ConcreteCategory.hom (L.presheaf.germ V (f w) hV) t)
    have hm0 : m.1 w = ConcreteCategory.hom (L.presheaf.germ V (f w) hV) t :=
      (flatEquiv hloc w).apply_symm_apply _
    have hm := IsFlat.eventually_eq m.2 (α := w) hV t hm0
    rw [nhds_subtype_eq_comap, eventually_comap] at hm
    refine ⟨fun _ => c m, ?_, ?_⟩
    · filter_upwards [(continuous_subtype_val.tendsto x).eventually hm,
        (continuous_subtype_val.tendsto x).eventually (hWo.mem_nhds hx)] with y hy hyW
      obtain ⟨hyV, e⟩ := hy ⟨y.1, hyW⟩ rfl
      refine ⟨hyV, ?_⟩
      have h1 := hψ ⟨y.1, hyW⟩ m
      rw [e] at h1
      exact h1
    · rw [Matrix.zero_mulVec]
      exact hasDerivAt_const _ _
  refine ⟨ψ, fun x hx => ?_, fun x hx => ?_, fun a ha haW => absurd ha (hWS a haW)⟩
  · let w : W := ⟨x.1, hx⟩
    intro g g' hgg
    obtain ⟨m, rfl⟩ := (flatEquiv (f := f) hloc w).surjective g
    obtain ⟨m', rfl⟩ := (flatEquiv (f := f) hloc w).surjective g'
    have h1 : c m = c m' := (hψ w m).symm.trans (hgg.trans (hψ w m'))
    rw [c.injective h1]
  · refine ⟨fun _ => 0, entriesAnalyticAt_const 0 x.1, ?_⟩
    exact ((continuous_subtype_val.tendsto x).eventually (hWo.mem_nhds hx)).mono hsolve

/-- Coordinates outside a disc containing `S` in which the sections solve `u' = z⁻¹ B u`. -/
theorem exists_model_at_infinity (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L)
    (hrank : ∀ z : puncturedLine S, Module.finrank ℂ (L.presheaf.stalk z) = r) :
    ∃ R : ℝ, 0 < R ∧ (∀ a ∈ S, ‖a‖ ≤ R) ∧ ∃ (B : Matrix (Fin r) (Fin r) ℂ)
      (ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ)),
      (∀ x : puncturedLine S, R < ‖x.1‖ → Function.Injective (ψ x)) ∧
        ∀ x : puncturedLine S, R < ‖x.1‖ → SolvesAt ψ (x.1⁻¹ • B) x := by
  let R : ℝ := 1 + ∑ a ∈ S, ‖a‖
  have hR : 0 < R := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hSR : ∀ a ∈ S, ‖a‖ ≤ R := fun a ha =>
    (Finset.single_le_sum (f := fun a : ℂ => ‖a‖) (fun _ _ => norm_nonneg _) ha).trans
      (by simp [R])
  let H : Set ℂ := {ζ : ℂ | Real.log R < ζ.re}
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hHc : Convex ℝ H := convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear _
  have hHne : H.Nonempty := ⟨((Real.log R + 1 : ℝ) : ℂ), by simp [H]⟩
  have : ContractibleSpace H := hHc.contractibleSpace hHne
  have : SimplyConnectedSpace H := SimplyConnectedSpace.ofContractible H
  have hHp : ∀ ζ ∈ H, ζ + period ∈ H := fun ζ hζ => by
    have h : (period).re = 0 := by simp [period]
    change Real.log R < (ζ + period).re
    rw [Complex.add_re, h, add_zero]
    exact hζ
  have hHS : ∀ ζ ∈ H, 0 + Complex.exp ζ ∉ S := fun ζ hζ h => by
    have h1 := hSR _ h
    rw [zero_add, Complex.norm_exp] at h1
    exact absurd ((Real.exp_log hR).symm.trans_lt (Real.exp_lt_exp.2 hζ)) (not_lt.2 h1)
  obtain ⟨B, ψ, hbij, hsec⟩ := exists_local_model hL hrank hHo hHp hHS
  have hsurj : ∀ x : puncturedLine S, R < ‖x.1‖ → ∃ ζ : H, expChart hHS ζ = x ∧
      Complex.exp ζ = x.1 := by
    intro x hx
    have hx0 : x.1 ≠ 0 := norm_pos_iff.1 (hR.trans hx)
    refine ⟨⟨Complex.log x.1, ?_⟩, Subtype.ext ?_, Complex.exp_log hx0⟩
    · change Real.log R < (Complex.log x.1).re
      rw [Complex.log_re]
      exact Real.log_lt_log hR hx
    · change 0 + Complex.exp (Complex.log x.1) = x.1
      rw [Complex.exp_log hx0, zero_add]
  refine ⟨R, hR, hSR, B, ψ, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨ζ, rfl, -⟩ := hsurj x hx
    exact (hbij ζ).1
  · obtain ⟨ζ, rfl, hζ⟩ := hsurj x hx
    rw [← hζ]
    exact hsec ζ

end MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal
