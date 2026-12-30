/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePencilMap

@[expose] public noncomputable section

/-!
# The surjective locus of the cyclic pencil
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.UniversalBundleObstruction
open MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
open MathlibExt.LinearAlgebra.SectionPencil.Internal
open MathlibExt.LinearAlgebra.CyclicShiftMatrix.Internal

universe u
attribute [local instance] Abelian.hasFiniteBiproducts
variable {X Y : Scheme.{u}} {M N : X.Modules}

-- The first two entries test a morphism out of the codomain.
def Five.Generates (F : Five M N) : Prop :=
  ∀ {G : X.Modules} (a b : N ⟶ G), F.fst ≫ a = F.fst ≫ b → F.snd ≫ a = F.snd ≫ b → a = b

-- The two-map surjectivity property persists under arbitrary base change.
theorem Five.Generates.pull {F : Five M N}
    (h : F.Generates) (g : Y ⟶ X) : (F.pull g).Generates := by
  intro Q a b ha hb
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  apply (adj.homEquiv N Q).injective
  simp only [Five.pull] at ha hb
  apply h
  · rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, ha]
  · rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, hb]

private theorem original_epi {F : Five M N} (h : F.Generates) (n : ℕ) :
    Epi (arrayMap (F.original n)) := by
  have hl (j : Fin n) : inj M (Sum.inl j : Fin n ⊕ Fin n) ≫ arrayMap (F.original n) =
      F.fst ≫ inj N j := by
    refine biproduct.hom_ext _ _ fun i ↦ ?_
    rw [Category.assoc, Category.assoc, arrayMap_entry, Five.original]
    by_cases hji : j = i
    · subst j; simp [inj]
    · rw [biproduct.ι_π_ne _ hji, comp_zero, ite_eq_right (Ne.symm hji)]
  have hr (j : Fin n) : inj M (Sum.inr j : Fin n ⊕ Fin n) ≫ arrayMap (F.original n) =
      F.snd ≫ inj N j := by
    refine biproduct.hom_ext _ _ fun i ↦ ?_
    rw [Category.assoc, Category.assoc, arrayMap_entry, Five.original]
    by_cases hji : j = i
    · subst j; simp [inj]
    · rw [biproduct.ι_π_ne _ hji, comp_zero, ite_eq_right (Ne.symm hji)]
  constructor
  intro Z a b hab
  apply biproduct.hom_ext'
  intro i
  apply h
  · rw [← Category.assoc, ← Category.assoc, ← hl, Category.assoc, Category.assoc, hab]
  · rw [← Category.assoc, ← Category.assoc, ← hr, Category.assoc, Category.assoc, hab]

-- The pencil is surjective near the locus where the deformation parameter vanishes.
theorem Five.Generates.mem_epiOpen {F : Five M N} {r : ℕ} (h : F.Generates)
    (hN : IsVectorBundle N r) (n : ℕ) (ζ u z : Γ(X, ⊤)) (x : X)
    (hx : x ∉ X.basicOpen (z ^ n - 1)) : x ∈ epiOpen (F.pencil n ζ u z) := by
  let A := F.original n
  let B := F.variation n
    (MathlibExt.LinearAlgebra.CyclicShiftMatrix.Internal.shift u) (twistDiag ζ z)
  have he : F.pencil n ζ u z = arrayMap A + weightedMap (z ^ n - 1) (arrayMap B) := by
    apply arrayMap_ext
    intro i j
    rw [Five.pencil, arrayMap_entry, Five.entry, Preadditive.add_comp, Preadditive.comp_add,
      arrayMap_entry, weightedMap_post, weightedMap_pre, arrayMap_entry]
  have : Epi (arrayMap A) := original_epi h n
  apply mem_epiOpen_of_perturbation _ (arrayMap A) (bundle_copies hN (Fin n)) _ _ x hx
  intro W v
  refine ⟨(arrayMap B).app W v, ?_⟩
  rw [he]
  rfl

namespace PointCharts.Presentation

variable {k : Type u} [Field k] [IsIntegral X]
  {f : X ⟶ Spec (.of k)} [IsProperCurve f] {T : PointCharts X}
  [Algebra k X.functionField] {hf : algebraMap k X.functionField = kK f}
  {r : ℕ} {d : ℤ} (P : T.Presentation f hf r d)

private theorem nonzero_at_x (hq : 0 < P.q) :
    ∃ W : X.Opens, T.x ∈ W ∧ IsRegularOn W (T.τ ^ P.q * P.b)⁻¹ ∧ P.b ≠ 0 := by
  have hA : IsRegularOn T.U (T.τ ^ P.q * P.b) := P.scalar.sec.1.2
  have hu : Nonempty T.U := ⟨⟨_, T.left⟩⟩
  let a := hA.rep hu
  have heq : ratFun T.left a = T.τ ^ P.q * P.b := hA.germ_rep hu
  have hx : T.x ∈ X.basicOpen a := by
    rw [X.mem_basicOpen a T.x T.left]
    by_contra h0
    have h1 := isRegularOn_of_mem_maximalIdeal T.left T.unit T.span T.ne hu a (fun _ ↦ h0)
    change IsRegularOn (T.U ⊓ T.U) (T.τ⁻¹ * ratFun T.left a) at h1
    rw [inf_idem, heq, mul_comm T.τ⁻¹, mul_assoc] at h1
    have h2 : IsRegularOn T.U (T.τ ^ P.q * T.τ⁻¹) := by
      have hpow : T.τ ^ P.q = T.τ ^ (P.q - 1) * T.τ := by
        rw [← pow_succ, Nat.sub_add_cancel hq]
      rw [hpow, mul_assoc, mul_inv_cancel₀ T.ne, mul_one]
      exact isRegularOn_pow_of T.reg _
    have hi : IsRegularOn T.U T.τ⁻¹ := P.scalar.base _ h2 h1
    have h3 := mem_maximalIdeal_of_isRegularOn T.left T.span T.ne hu T.left 1
      (by rw [map_one, mul_one, inf_idem]; exact hi)
    rw [map_one] at h3
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  refine ⟨X.basicOpen a, hx, ?_, ?_⟩
  · rw [← heq]; exact isRegularOn_ratFun_inv T.left a
  · intro h0
    rw [h0, mul_zero] at heq
    have hz : a = 0 := X.germToFunctionField_injective T.U (heq.trans (map_zero _).symm)
    rw [hz, X.basicOpen_zero] at hx
    exact hx

private theorem surj_mulSection (j : ℤ) {a : X.functionField} (ha : a ∈ T.space f hf P.q)
    (ha' : a ≠ 0) {O : X.Opens} (ho : Nonempty O)
    (hV : IsRegularOn (O ⊓ T.V) a⁻¹) (hU : IsRegularOn (O ⊓ T.U) (T.τ ^ P.q * a)⁻¹) :
    Function.Surjective ((mulSection P.M j ha).app O) := by
  intro y
  let v := gluedTuple ho y
  have h1 : IsRegularTuple (O ⊓ T.V) (a⁻¹ • v) := fun i ↦ hV.mul ((y.2 ho).1 i)
  have h2 : IsRegularTuple (O ⊓ T.U) ((T.τ ^ j • P.M).mulVec (a⁻¹ • v)) := by
    have he : (T.τ ^ j • P.M).mulVec (a⁻¹ • v) = (T.τ ^ P.q * a)⁻¹ •
        (T.τ ^ (j + P.q) • P.M).mulVec v := by
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul, smul_smul,
        zpow_add₀ T.ne, zpow_natCast, mul_inv_rev, mul_assoc, mul_left_comm (T.τ ^ P.q)⁻¹,
        inv_mul_cancel₀ (pow_ne_zero _ T.ne), mul_one]
    rw [he]
    exact fun i ↦ hU.mul ((y.2 ho).2 i)
  obtain ⟨x, hx⟩ := exists_gluedTuple ho _ h1 h2
  refine ⟨x, gluedTuple_injective ho ?_⟩
  exact (tuple_mulSection P.M j ha ho x).trans
    ((congrArg (a • ·) hx).trans (smul_inv_smul₀ ha' _))

private theorem local_surj (j : ℤ) (O : X.Opens) (y : X) (hy : y ∈ O) :
    ∃ W ≤ O, y ∈ W ∧ (Function.Surjective ((P.five j).fst.app W) ∨
      Function.Surjective ((P.five j).snd.app W)) := by
  by_cases h : y = T.x ∧ 0 < P.q
  · obtain ⟨rfl', hq⟩ := h
    obtain ⟨V, hx, hv, hb⟩ := P.nonzero_at_x hq
    have hw : y ∈ O ⊓ (V ⊓ T.U) := ⟨hy, rfl'.symm ▸ hx, rfl'.symm ▸ T.left⟩
    refine ⟨O ⊓ (V ⊓ T.U), inf_le_left, hw, .inr (P.surj_mulSection j P.scalar.sec.1 hb
      ⟨⟨_, hw⟩⟩ ?_ (hv.mono (inf_le_left.trans (inf_le_right.trans inf_le_left))))⟩
    have hu : IsRegularOn (V ⊓ T.U) P.b⁻¹ := by
      have ht := (isRegularOn_pow_of T.reg P.q).mono (W' := V ⊓ T.U) inf_le_right
      have hr := ht.mul (hv.mono inf_le_left)
      rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ T.ne), mul_one] at hr
      exact hr
    exact hu.mono (inf_le_left.trans inf_le_right)
  · let W : X.Opens := O ⊓ ⟨{T.x}ᶜ, T.closed.isOpen_compl⟩
    by_cases hq : P.q = 0
    · refine ⟨O, le_rfl, hy, .inl (P.surj_mulSection j P.one_mem one_ne_zero ⟨⟨_, hy⟩⟩ ?_ ?_)⟩
      · rw [inv_one]; exact isRegularOn_one _
      · rw [hq, pow_zero, one_mul, inv_one]; exact isRegularOn_one _
    have hw : y ∈ W := ⟨hy, fun he ↦ h ⟨he, Nat.pos_of_ne_zero hq⟩⟩
    refine ⟨W, inf_le_left, hw, .inl (P.surj_mulSection j P.one_mem one_ne_zero ⟨⟨_, hw⟩⟩ ?_ ?_)⟩
    · rw [inv_one]; exact isRegularOn_one _
    · rw [mul_one, ← inv_pow]
      exact isRegularOn_pow_of ((isRegularOn_ratFun_inv T.left T.t).mono (W' := W ⊓ T.U)
        (fun z hz ↦ T.unit z hz.2 hz.1.2)) _

-- The undeformed pair of maps generates in every twist.
theorem generates (j : ℤ) : (P.five j).Generates := by
  intro G a b ha hb
  ext O s
  apply TopCat.Presheaf.section_ext (⟨G.presheaf, G.isSheaf⟩ : TopCat.Sheaf Ab.{u} X)
  intro y hy
  obtain ⟨W, hw, hyW, hs⟩ := P.local_surj j O y hy
  change G.presheaf.germ O y hy (a.app O s) = G.presheaf.germ O y hy (b.app O s)
  have haRes := ModulesCohomology.app_rs a hw s
  have hbRes := ModulesCohomology.app_rs b hw s
  unfold ModulesCohomology.rs at haRes hbRes
  rw [← TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE hw) y hyW,
    ← TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE hw) y hyW (b.app O s),
    ← haRes, ← hbRes]
  congr 1
  rcases hs with h1|h2
  · obtain ⟨x, hx⟩ := h1 ((T.twist P.M (j + P.q)).presheaf.map (homOfLE hw).op s)
    rw [← hx]
    exact congr($(congrArg (fun g ↦ Scheme.Modules.Hom.app g W) ha) x)
  · obtain ⟨x, hx⟩ := h2 ((T.twist P.M (j + P.q)).presheaf.map (homOfLE hw).op s)
    rw [← hx]
    exact congr($(congrArg (fun g ↦ Scheme.Modules.Hom.app g W) hb) x)

end PointCharts.Presentation

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
