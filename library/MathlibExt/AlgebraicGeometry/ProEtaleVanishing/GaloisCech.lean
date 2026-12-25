/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.ClopenClasses
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.TsenNorm
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.TwoColumn

/-!
# The Čech nerve of a separable closure

Let `A` be an algebra over a field `K` and `B = A ⊗_K K^sep`. The Čech terms of `Spec B → Spec A`
are described by the sections `Spec B → (Spec B)^{n+1}` given by tuples of elements of the Galois
group: classes on them are locally constant homogeneous cochains with values in the classes on
`Spec B`.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian Simplicial
open TopologicalSpace Topology
open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

-- **Separating idempotents.** For two homomorphisms `q₀, q₁` from a separable extension `L` of `K`
-- that agree on `K`, and conjugate elements `a, b` of `L`, the locus `q₁ a = q₀ b` is cut out by an
-- idempotent.
theorem exists_separating_idempotent {K L R : Type*} [Field K] [Field L] [Algebra K L] [CommRing R]
    (q₀ q₁ : L →+* R) (hq : ∀ c : K, q₀ (algebraMap K L c) = q₁ (algebraMap K L c)) (a b : L)
    (ha : IsSeparable K a) (hab : Polynomial.aeval b (minpoly K a) = 0) :
    ∃ e r : R, IsIdempotentElem e ∧ e * (q₁ a - q₀ b) = 0 ∧ 1 - e = (q₁ a - q₀ b) * r := by
  let P := (minpoly K a).map (algebraMap K L)
  have hPb : P.IsRoot b := by
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact hab
  let h := P /ₘ (Polynomial.X - Polynomial.C b)
  have hP : (Polynomial.X - Polynomial.C b) * h = P := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hPb
  have hhb : h.eval b ≠ 0 := by
    have h1 : P.derivative.eval b = h.eval b := by
      rw [← hP]
      simp
    rw [← h1]
    have h2 : P.Separable := Polynomial.Separable.map ha
    intro h3
    obtain ⟨s, t, hst⟩ := h2
    have h4 := congrArg (Polynomial.eval b) hst
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hPb, h3] at h4
    simp at h4
  let x := q₁ a - q₀ b
  let H := h.eval₂ q₀ (q₁ a)
  have hxH : x * H = 0 := by
    have h1 : P.eval₂ q₀ (q₁ a) = 0 := by
      rw [Polynomial.eval₂_map]
      have h2 : q₀.comp (algebraMap K L) = q₁.comp (algebraMap K L) := RingHom.ext hq
      rw [h2, ← Polynomial.hom_eval₂]
      have h3 : (minpoly K a).eval₂ (algebraMap K L) a = 0 := minpoly.aeval K a
      rw [h3, map_zero]
    rw [← hP, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at h1
    exact h1
  obtain ⟨r₀, hr₀⟩ : x ∣ H - q₀ (h.eval b) := by
    have h1 := Polynomial.sub_dvd_eval_sub (q₁ a) (q₀ b) (h.map q₀)
    rwa [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_at_apply] at h1
  let v := q₀ (h.eval b)⁻¹
  have hv : v * q₀ (h.eval b) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hhb, map_one]
  have h1e : 1 - v * H = x * (-(v * r₀)) := by
    linear_combination (-1 : R) * hv - v * hr₀
  have hex : v * H * x = 0 := by linear_combination v * hxH
  refine ⟨v * H, -(v * r₀), ?_, hex, h1e⟩
  have h2 : v * H * (1 - v * H) = 0 := by rw [h1e, ← mul_assoc, hex, zero_mul]
  unfold IsIdempotentElem
  linear_combination (-1 : R) * h2

section Setup

variable {A : Type u} [CommRing A] (K : Type u) [Field K] [Algebra K A]

-- The absolute Galois group.
abbrev GalSep := Gal(SeparableClosure K/K)

variable (A) in
-- The Galois action on `A ⊗_K K^sep`.
noncomputable def galAct (g : GalSep K) : TensorSep K A →ₐ[A] TensorSep K A :=
  (Algebra.TensorProduct.map (AlgHom.id A A) (g : SeparableClosure K →ₐ[K] SeparableClosure K) :
    A ⊗[K] SeparableClosure K →ₐ[A] A ⊗[K] SeparableClosure K)

variable (A) in
-- The inclusion of `K^sep`.
noncomputable def inclSep : SeparableClosure K →+* TensorSep K A :=
  (Algebra.TensorProduct.includeRight : SeparableClosure K →ₐ[K] A ⊗[K] SeparableClosure
    K).toRingHom

theorem galAct_inclSep (g : GalSep K) (c : SeparableClosure K) :
    galAct A K g (inclSep A K c) = inclSep A K (g c) := by
  change Algebra.TensorProduct.map (AlgHom.id A A)
    (g : SeparableClosure K →ₐ[K] SeparableClosure K) ((1 : A) ⊗ₜ[K] c) = (1 : A) ⊗ₜ[K] (g c)
  rw [Algebra.TensorProduct.map_tmul]
  rfl

theorem inclSep_algebraMap (c : K) :
    inclSep A K (algebraMap K _ c) = algebraMap A (TensorSep K A) (algebraMap K A c) := by
  change (1 : A) ⊗ₜ[K] (algebraMap K (SeparableClosure K) c) =
    (algebraMap K A c) ⊗ₜ[K] (1 : SeparableClosure K)
  exact (Algebra.TensorProduct.tmul_one_eq_one_tmul c).symm

variable {K}

-- Induction for `A ⊗_K K^sep`.
theorem tensorSep_induction {p : TensorSep K A → Prop}
    (h₁ : ∀ a c, p (algebraMap A _ a * inclSep A K c)) (h₂ : ∀ x y, p x → p y → p (x + y))
    (x : TensorSep K A) : p x := by
  exact TensorProduct.inductionOn (motive := p) x (fun a c ↦ by
    have h3 : algebraMap A (TensorSep K A) a * inclSep A K c = (a ⊗ₜ[K] c : A ⊗[K] _) := by
      refine (Algebra.TensorProduct.tmul_mul_tmul a 1 1 c).trans ?_
      rw [mul_one, one_mul]
    rw [← h3]
    exact h₁ a c) h₂

theorem galAct_mul (g h : GalSep K) : galAct A K (g * h) = (galAct A K g).comp (galAct A K h) := by
  refine AlgHom.ext fun x ↦ ?_
  induction x using tensorSep_induction with
  | h₁ a c =>
    rw [AlgHom.comp_apply, map_mul, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
      AlgHom.commutes, galAct_inclSep, galAct_inclSep, galAct_inclSep]
    rfl
  | h₂ x y hx hy => rw [map_add, map_add, hx, hy]

theorem galAct_one : galAct A K (1 : GalSep K) = AlgHom.id A _ := by
  refine AlgHom.ext fun x ↦ ?_
  induction x using tensorSep_induction with
  | h₁ a c =>
    rw [map_mul, AlgHom.commutes, galAct_inclSep]
    rfl
  | h₂ x y hx hy => rw [map_add, map_add, hx, hy]

theorem galAct_inv_apply (g : GalSep K) (x : TensorSep K A) :
    galAct A K g⁻¹ (galAct A K g x) = x := by
  rw [← AlgHom.comp_apply, ← galAct_mul, inv_mul_cancel, galAct_one]
  rfl

theorem galAct_apply_inv (g : GalSep K) (x : TensorSep K A) :
    galAct A K g (galAct A K g⁻¹ x) = x := by
  rw [← AlgHom.comp_apply, ← galAct_mul, mul_inv_cancel, galAct_one]
  rfl

-- The action on a fixed element is locally constant.
theorem isLocallyConstant_galAct (x : TensorSep K A) :
    IsLocallyConstant fun g : GalSep K ↦ galAct A K g x := by
  induction x using tensorSep_induction with
  | h₁ a c =>
    have h1 : IsLocallyConstant fun g : GalSep K ↦ g c := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      have hfin : FiniteDimensional K (IntermediateField.adjoin K {c}) :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
      have hc : Continuous fun h : GalSep K ↦ g⁻¹ * h := continuous_const.mul continuous_id
      have h2 : ∀ᶠ h in 𝓝 g, g⁻¹ * h ∈ (IntermediateField.adjoin K {c}).fixingSubgroup :=
        hc.continuousAt.eventually ((IntermediateField.fixingSubgroup_isOpen _).mem_nhds (by simp))
      filter_upwards [h2] with h hh
      have h3 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh c
        (IntermediateField.mem_adjoin_simple_self K c)
      have h4 := congrArg g h3
      change g (g⁻¹ (h c)) = g c at h4
      rwa [show g (g⁻¹ (h c)) = h c from g.apply_symm_apply _] at h4
    have h2 : (fun g : GalSep K ↦ galAct A K g (algebraMap A _ a * inclSep A K c)) =
        (fun d ↦ algebraMap A _ a * inclSep A K d) ∘ fun g : GalSep K ↦ g c := by
      funext g
      rw [map_mul, AlgHom.commutes, galAct_inclSep]
      rfl
    rw [h2]
    exact h1.comp _
  | h₂ x y hx hy =>
    simp only [map_add]
    exact hx.add hy

end Setup

theorem toSpecΓ_SpecMap_inv (R : CommRingCat.{u}) :
    (Spec R).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso R).inv = 𝟙 _ := by
  have h : Spec.map (Scheme.ΓSpecIso R).hom = (Spec R).toSpecΓ :=
    AlgebraicGeometry.SpecMap_ΓSpecIso_hom R
  rw [← h, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]

section Cech

variable {A : Type u} [CommRing A] (K : Type u) [Field K] [Algebra K A] {S : Scheme.{u}}
  {V : S.ProEt} (iso : (toScheme S).obj V ≅ Spec (.of A))

-- The object of `A ⊗_K K^sep`.
noncomputable abbrev sepObj : S.ProEt := algObj V iso (TensorSep K A) (weaklyEtale_tensorSep K A)

-- Its structure morphism.
noncomputable def sepι : sepObj K iso ⟶ V := overι V _ _

-- The Galois action on it.
noncomputable def sepAct (g : GalSep K) : sepObj K iso ⟶ sepObj K iso :=
  algObjMap V iso _ _ (galAct A K g)

theorem sepAct_comp (g h : GalSep K) :
    sepAct K iso g ≫ sepAct K iso h = sepAct K iso (g * h) := by
  unfold sepAct
  rw [algObjMap_comp, galAct_mul]

theorem sepAct_one : sepAct K iso 1 = 𝟙 _ := by
  unfold sepAct
  rw [galAct_one, algObjMap_id]

theorem sepAct_ι (g : GalSep K) : sepAct K iso g ≫ sepι K iso = sepι K iso := by
  apply (toScheme S).map_injective
  rw [Functor.map_comp]
  change Spec.map (CommRingCat.ofHom (galAct A K g).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (TensorSep K A))) ≫ iso.inv =
      Spec.map (CommRingCat.ofHom (algebraMap A (TensorSep K A))) ≫ iso.inv
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext a
  exact (galAct A K g).commutes a

-- The section of a Čech term given by a tuple of Galois elements.
noncomputable def graph (n : ℕ) (g : Fin (n + 1) → GalSep K) :
    sepObj K iso ⟶ cech (sepι K iso) _⦋n⦌ :=
  cechLift (sepι K iso) n (fun k ↦ sepAct K iso (g k)) fun k ↦ by rw [sepAct_ι, sepAct_ι]

theorem graph_π (n : ℕ) (g : Fin (n + 1) → GalSep K) (k : Fin (n + 1)) :
    graph K iso n g ≫ cechπ (sepι K iso) n k = sepAct K iso (g k) := cechLift_π _ _ _ _ _

theorem graph_smul (n : ℕ) (h : GalSep K) (g : Fin (n + 1) → GalSep K) :
    graph K iso n (h • g) = sepAct K iso h ≫ graph K iso n g := by
  refine cech_hom_ext _ fun k ↦ ?_
  rw [Category.assoc, graph_π, graph_π, sepAct_comp]
  rfl

theorem graph_δ (n : ℕ) (g : Fin (n + 2) → GalSep K) (i : Fin (n + 2)) :
    graph K iso (n + 1) g ≫ (cech (sepι K iso)).δ i = graph K iso n (g ∘ i.succAbove) := by
  refine cech_hom_ext _ fun k ↦ ?_
  rw [Category.assoc, cech_δ_π, graph_π, graph_π]
  rfl

theorem isAffine_sepObj : IsAffine ((toScheme S).obj (sepObj K iso)) :=
  inferInstanceAs (IsAffine (Spec (.of (TensorSep K A))))

include iso in
theorem isAffine_V : IsAffine ((toScheme S).obj V) := .of_isIso iso.hom

theorem isAffine_cech (n : ℕ) : IsAffine ((toScheme S).obj (cech (sepι K iso) _⦋n⦌)) :=
  isAffine_widePullback (ι := Fin (n + 1)) (sepι K iso) (isAffine_sepObj K iso) (isAffine_V iso)

-- Functions on the object of `A ⊗_K K^sep`.
noncomputable def sepFuns : funs (sepObj K iso) ≃+* TensorSep K A :=
  (Scheme.ΓSpecIso (.of (TensorSep K A))).commRingCatIsoToRingEquiv

theorem sepFuns_act (g : GalSep K) (r : funs (sepObj K iso)) :
    sepFuns K iso (pullFun (sepAct K iso g) r) = galAct A K g (sepFuns K iso r) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (galAct A K g).toRingHom)
  exact congrArg (fun φ ↦ φ.hom r) h

variable (n : ℕ)

-- Pullback along the projections of the Čech nerve.
noncomputable def pr (k : Fin (n + 1)) : TensorSep K A →+* funs (cech (sepι K iso) _⦋n⦌) :=
  (pullFun (cechπ (sepι K iso) n k)).comp (sepFuns K iso).symm.toRingHom

-- Restriction of functions along a graph.
noncomputable def ev (g : Fin (n + 1) → GalSep K) :
    funs (cech (sepι K iso) _⦋n⦌) →+* TensorSep K A :=
  (sepFuns K iso).toRingHom.comp (pullFun (graph K iso n g))

theorem ev_pr (g : Fin (n + 1) → GalSep K) (k : Fin (n + 1)) (b : TensorSep K A) :
    ev K iso n g (pr K iso n k b) = galAct A K (g k) b := by
  change sepFuns K iso (pullFun _ (pullFun _ ((sepFuns K iso).symm b))) = _
  rw [← pullFun_comp, graph_π, sepFuns_act, RingEquiv.apply_symm_apply]

theorem pr_algebraMap (k k' : Fin (n + 1)) (a : A) :
    pr K iso n k (algebraMap A _ a) = pr K iso n k' (algebraMap A _ a) := by
  -- functions on `V`
  have h1 : ∀ k, pr K iso n k (algebraMap A _ a) =
      pullFun (cechBase (sepι K iso) n) (iso.hom.appTop.hom ((Scheme.ΓSpecIso (.of A)).inv a)) :=
    fun k ↦ by
      rw [← cechπ_comp _ n k, pullFun_comp]
      change pullFun _ _ = pullFun _ _
      congr 1
      rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_eq]
      have h2 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap A (TensorSep K A)))
      have h3 : (Scheme.ΓSpecIso (.of (TensorSep K A))).hom.hom ((Spec.map (CommRingCat.ofHom
          (algebraMap A (TensorSep K A)))).appTop.hom ((Scheme.ΓSpecIso (.of A)).inv a)) =
            algebraMap A (TensorSep K A) ((Scheme.ΓSpecIso (.of A)).hom
              ((Scheme.ΓSpecIso (.of A)).inv a)) :=
        congrArg (fun φ ↦ φ.hom ((Scheme.ΓSpecIso (.of A)).inv a)) h2
      have h4 : (Scheme.ΓSpecIso (.of A)).hom ((Scheme.ΓSpecIso (.of A)).inv a) = a :=
        congrArg (fun φ ↦ φ.hom a) (Scheme.ΓSpecIso (.of A)).inv_hom_id
      rw [h4] at h3
      rw [← h3]
      change _ = (Scheme.ΓSpecIso (.of (TensorSep K A))).hom.hom ((Spec.map (CommRingCat.ofHom
          (algebraMap A (TensorSep K A))) ≫ iso.inv).appTop.hom _)
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
      congr 2
      have h5 : iso.inv.appTop.hom (iso.hom.appTop.hom ((Scheme.ΓSpecIso (.of A)).inv a)) =
          (Scheme.ΓSpecIso (.of A)).inv a := by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
        rfl
      exact h5.symm
  rw [h1, h1]

-- **The functions on a Čech term are generated by the pullbacks.**
theorem mem_of_pr_mem (T : Subring (funs (cech (sepι K iso) _⦋n⦌)))
    (hT : ∀ k b, pr K iso n k b ∈ T) (r : funs (cech (sepι K iso) _⦋n⦌)) : r ∈ T := by
  let W := cech (sepι K iso) _⦋n⦌
  have hW : IsAffine ((toScheme S).obj W) := isAffine_cech K iso n
  have hU := isAffine_sepObj K iso
  -- the Čech term is a wide pullback of schemes
  have hlim := isLimitOfPreserves (toScheme S)
    (limit.isLimit (WidePullbackShape.wideCospan V (fun _ : Fin (n + 1) ↦ sepObj K iso)
      fun _ ↦ sepι K iso))
  have hext : ∀ {X : Scheme.{u}} (a b : X ⟶ (toScheme S).obj W),
      (∀ k, a ≫ (toScheme S).map (cechπ (sepι K iso) n k) =
        b ≫ (toScheme S).map (cechπ (sepι K iso) n k)) → a = b := fun a b h ↦ by
    refine hlim.hom_ext fun j ↦ ?_
    rcases j with _ | k
    · have h1 : ((toScheme S).mapCone (limit.cone (WidePullbackShape.wideCospan V
          (fun _ : Fin (n + 1) ↦ sepObj K iso) fun _ ↦ sepι K iso))).π.app none =
          (toScheme S).map (cechπ (sepι K iso) n 0) ≫ (toScheme S).map (sepι K iso) := by
        rw [← Functor.map_comp, cechπ_comp]
        rfl
      rw [h1, ← Category.assoc, ← Category.assoc, h 0]
    · exact h k
  -- the spectrum of `T`
  let R := funs W
  let TT : CommRingCat.{u} := .of T
  let prT : ∀ k, TensorSep K A →+* T := fun k ↦ (pr K iso n k).codRestrict T (hT k)
  let q : ∀ k, Spec TT ⟶ (toScheme S).obj (sepObj K iso) := fun k ↦
    Spec.map (CommRingCat.ofHom (prT k))
  let j : (toScheme S).obj W ⟶ Spec TT :=
    (isoFuns W hW).hom ≫ Spec.map (CommRingCat.ofHom T.subtype)
  have hjq : ∀ k, j ≫ q k = (toScheme S).map (cechπ (sepι K iso) n k) := fun k ↦ by
    have h1 : Spec.map (CommRingCat.ofHom T.subtype) ≫ q k =
        Spec.map (CommRingCat.ofHom (pr K iso n k)) := (Spec.map_comp _ _).symm
    change ((isoFuns W hW).hom ≫ _) ≫ _ = _
    rw [Category.assoc, h1]
    have h2 : CommRingCat.ofHom (pr K iso n k) = (Scheme.ΓSpecIso (.of (TensorSep K A))).inv ≫
      ((toScheme S).map (cechπ (sepι K iso) n k)).appTop := rfl
    rw [h2, Spec.map_comp]
    have h3 := Scheme.toSpecΓ_naturality ((toScheme S).map (cechπ (sepι K iso) n k))
    change ((toScheme S).obj W).toSpecΓ ≫ _ ≫ _ = _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3.symm).trans
      ((Category.assoc _ _ _).trans ?_))
    have h4 : ((toScheme S).obj (sepObj K iso)).toSpecΓ ≫
        Spec.map (Scheme.ΓSpecIso (.of (TensorSep K A))).inv = 𝟙 _ :=
      toSpecΓ_SpecMap_inv (.of (TensorSep K A))
    exact (congrArg (_ ≫ ·) h4).trans (Category.comp_id _)
  have hqbase : ∀ k, q k ≫ (toScheme S).map (sepι K iso) =
      q 0 ≫ (toScheme S).map (sepι K iso) := fun k ↦ by
    change Spec.map _ ≫ Spec.map _ ≫ iso.inv = Spec.map _ ≫ Spec.map _ ≫ iso.inv
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext a
    exact pr_algebraMap K iso n k 0 a
  let cn : Cone (WidePullbackShape.wideCospan V (fun _ : Fin (n + 1) ↦ sepObj K iso)
      (fun _ ↦ sepι K iso) ⋙ toScheme S) :=
    { pt := Spec TT
      π :=
        { app := fun j ↦ match j with
            | none => q 0 ≫ (toScheme S).map (sepι K iso)
            | some k => q k
          naturality := by
            rintro i j f
            cases f with
            | id i =>
              refine (Category.id_comp _).trans ?_
              exact ((congrArg (_ ≫ ·) ((WidePullbackShape.wideCospan V
                (fun _ : Fin (n + 1) ↦ sepObj K iso) (fun _ ↦ sepι K iso) ⋙
                  toScheme S).map_id i)).trans (Category.comp_id _)).symm
            | term k => exact (Category.id_comp _).trans (hqbase k).symm } }
  let l : Spec TT ⟶ (toScheme S).obj W := hlim.lift cn
  have hl : ∀ k, l ≫ (toScheme S).map (cechπ (sepι K iso) n k) = q k := fun k ↦
    hlim.fac cn (some k)
  have hjl : j ≫ l = 𝟙 _ := hext _ _ fun k ↦ by rw [Category.assoc, hl, hjq, Category.id_comp]
  -- hence every function comes from `T`
  have h1 := congrArg (fun φ ↦ φ.appTop.hom r) hjl
  have h2 : ∀ t : Γ(Spec TT, ⊤), j.appTop.hom t ∈ T := fun t ↦ by
    have h3 : j.appTop.hom t = ((Scheme.ΓSpecIso TT).hom.hom t : T) := by
      have h4 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom T.subtype)
      have h5 : j.appTop = (Scheme.ΓSpecIso TT).hom ≫ CommRingCat.ofHom T.subtype := by
        rw [← h4]
        change ((isoFuns W hW).hom ≫ _).appTop = _
        rw [Scheme.Hom.comp_appTop]
        congr 1
        exact Scheme.toSpecΓ_appTop _
      rw [h5]
      rfl
    rw [h3]
    exact ((Scheme.ΓSpecIso TT).hom.hom t : T).2
  have h3 : j.appTop.hom (l.appTop.hom r) = r := by
    have h4 : (j ≫ l).appTop.hom r = r := by
      rw [hjl]
      rfl
    rw [Scheme.Hom.comp_appTop] at h4
    exact h4
  rw [← h3]
  exact h2 _

-- The function that vanishes where the `k`-th copy of `c` is the conjugate of the `0`-th copy given
-- by `g`.
noncomputable def rel (g : Fin (n + 1) → GalSep K) (k : Fin (n + 1)) (c : SeparableClosure K) :
    funs (cech (sepι K iso) _⦋n⦌) :=
  pr K iso n k (inclSep A K c) - pr K iso n 0 (inclSep A K (((g 0)⁻¹ * g k) c))

theorem ev_rel (g g' : Fin (n + 1) → GalSep K) (k : Fin (n + 1)) (c : SeparableClosure K) :
    ev K iso n g' (rel K iso n g k c) =
      inclSep A K (g' k c - g' 0 (((g 0)⁻¹ * g k) c)) := by
  rw [rel, map_sub, ev_pr, ev_pr, galAct_inclSep, galAct_inclSep, map_sub]

theorem exists_idempotent_rel (g : Fin (n + 1) → GalSep K) (k : Fin (n + 1))
    (c : SeparableClosure K) : ∃ e r, IsIdempotentElem e ∧ e * rel K iso n g k c = 0 ∧
      1 - e = rel K iso n g k c * r := by
  refine exists_separating_idempotent (K := K) ((pr K iso n 0).comp (inclSep A K))
    ((pr K iso n k).comp (inclSep A K)) (fun a ↦ ?_) c (((g 0)⁻¹ * g k) c)
    (Algebra.IsSeparable.isSeparable K c) ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, inclSep_algebraMap, pr_algebraMap K iso n 0 k]
  · have h := Polynomial.aeval_algHom_apply
      (((g 0)⁻¹ * g k : GalSep K) : SeparableClosure K →ₐ[K] SeparableClosure K) c (minpoly K c)
    rw [minpoly.aeval, map_zero] at h
    exact h

-- The ideal of the graph of `g`.
noncomputable def graphIdeal (g : Fin (n + 1) → GalSep K) :
    Ideal (funs (cech (sepι K iso) _⦋n⦌)) :=
  Ideal.span (Set.range fun x : Fin (n + 1) × SeparableClosure K ↦ rel K iso n g x.1 x.2)

theorem sub_mem_graphIdeal (g : Fin (n + 1) → GalSep K) (r : funs (cech (sepι K iso) _⦋n⦌)) :
    r - pr K iso n 0 (galAct A K (g 0)⁻¹ (ev K iso n g r)) ∈ graphIdeal K iso n g := by
  let J := graphIdeal K iso n g
  let φ₁ := Ideal.Quotient.mk J
  let φ₂ : funs (cech (sepι K iso) _⦋n⦌) →+* _ ⧸ J := (Ideal.Quotient.mk J).comp
    ((pr K iso n 0).comp ((galAct A K (g 0)⁻¹ : TensorSep K A →+* TensorSep K A).comp
      (ev K iso n g)))
  have h := mem_of_pr_mem K iso n (RingHom.eqLocus φ₁ φ₂) (fun k b ↦ by
    change Ideal.Quotient.mk J (pr K iso n k b) = Ideal.Quotient.mk J
      (pr K iso n 0 (galAct A K (g 0)⁻¹ (ev K iso n g (pr K iso n k b))))
    rw [ev_pr, ← AlgHom.comp_apply, ← galAct_mul]
    induction b using tensorSep_induction with
    | h₁ a c =>
      rw [map_mul (galAct A K _), AlgHom.commutes, galAct_inclSep, map_mul, map_mul, map_mul,
        map_mul, pr_algebraMap K iso n k 0]
      congr 1
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨(k, c), rfl⟩
    | h₂ x y hx hy => simp only [map_add, hx, hy]) r
  exact Ideal.Quotient.eq.1 h

theorem exists_kill_of_mem (g : Fin (n + 1) → GalSep K) {r : funs (cech (sepι K iso) _⦋n⦌)}
    (hr : r ∈ graphIdeal K iso n g) :
    ∃ c, IsIdempotentElem c ∧ ev K iso n g c = 1 ∧ c * r = 0 := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨k, a⟩, rfl⟩ := hx
    obtain ⟨e, r, he, he0, her⟩ := exists_idempotent_rel K iso n g k a
    refine ⟨e, he, ?_, he0⟩
    have h1 := congrArg (ev K iso n g) her
    have h2 : g k a - g 0 (((g 0)⁻¹ * g k) a) = 0 := by
      have h3 : g 0 (((g 0)⁻¹ * g k) a) = (g 0 * ((g 0)⁻¹ * g k)) a := rfl
      rw [h3, mul_inv_cancel_left, sub_self]
    rw [map_mul, ev_rel, h2, map_zero, zero_mul, map_sub, map_one, sub_eq_zero] at h1
    exact h1.symm
  | zero => exact ⟨1, IsIdempotentElem.one, map_one _, mul_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hc1, hcx⟩ := hx
    obtain ⟨d, hd, hd1, hdy⟩ := hy
    refine ⟨c * d, hc.mul hd, by rw [map_mul, hc1, hd1, one_mul], ?_⟩
    linear_combination d * hcx + c * hdy
  | smul a x _ hx =>
    obtain ⟨c, hc, hc1, hcx⟩ := hx
    refine ⟨c, hc, hc1, ?_⟩
    rw [smul_eq_mul]
    linear_combination a * hcx

theorem ev_eq_one_iff (g : Fin (n + 1) → GalSep K) (c : funs (cech (sepι K iso) _⦋n⦌)) :
    ev K iso n g c = 1 ↔ pullFun (graph K iso n g) c = 1 := by
  change sepFuns K iso _ = 1 ↔ _
  exact map_eq_one_iff _ (sepFuns K iso).injective

variable {K iso n}

-- **Classes vanishing along a graph vanish near it.**
theorem exists_locus_of_graph {F : Sheaf (ProEt.topology S) Ab.{u + 1}}
    (hF : ∀ q, AffineInj F q) {q : ℕ} (g : Fin (n + 1) → GalSep K)
    (y : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj (cech (sepι K iso) _⦋n⦌)) F q)
    (hy : res.{u + 1} _ F (graph K iso n g) y = 0) :
    ∃ c, IsIdempotentElem c ∧ ev K iso n g c = 1 ∧
      res.{u + 1} _ F (restrictι _ (locus _ c)) y = 0 := by
  obtain ⟨c, hc, hc1, hcy⟩ := exists_locus_res_eq_zero (isAffine_cech K iso n)
    (isAffine_sepObj K iso) (graph K iso n g) (fun b ↦ by
      refine ⟨pr K iso n 0 (galAct A K (g 0)⁻¹ (sepFuns K iso b)), (sepFuns K iso).injective ?_⟩
      have h := ev_pr K iso n g 0 (galAct A K (g 0)⁻¹ (sepFuns K iso b))
      rw [galAct_apply_inv] at h
      exact h) (fun r hr ↦ by
      have h1 : ev K iso n g r = 0 := by
        change sepFuns K iso _ = 0
        rw [hr, map_zero]
      have h2 := sub_mem_graphIdeal K iso n g r
      rw [h1, map_zero, map_zero, sub_zero] at h2
      obtain ⟨c, hc, hc1, hcr⟩ := exists_kill_of_mem K iso n g h2
      exact ⟨c, hc, (ev_eq_one_iff K iso n g c).1 hc1, hcr⟩) hF y hy
  exact ⟨c, hc, (ev_eq_one_iff K iso n g c).2 hc1, hcy⟩

-- The restriction of a function to the graph of `g` is locally constant in `g`.
theorem isLocallyConstant_ev (r : funs (cech (sepι K iso) _⦋n⦌)) :
    IsLocallyConstant fun g ↦ ev K iso n g r := by
  let T : Subring (funs (cech (sepι K iso) _⦋n⦌)) :=
    { carrier := {r | IsLocallyConstant fun g ↦ ev K iso n g r}
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_mul]
        exact IsLocallyConstant.mul ha hb
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one]
        exact IsLocallyConstant.const _
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_add]
        exact IsLocallyConstant.add ha hb
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]
        exact IsLocallyConstant.const _
      neg_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, map_neg]
        exact IsLocallyConstant.neg ha }
  refine mem_of_pr_mem K iso n T (fun k b ↦ ?_) r
  change IsLocallyConstant fun g ↦ ev K iso n g (pr K iso n k b)
  simp only [ev_pr]
  exact (isLocallyConstant_galAct b).comp_continuous (continuous_apply k)

-- **The graphs cover the Čech terms.**
theorem exists_graphIdeal_le (𝔪 : Ideal (funs (cech (sepι K iso) _⦋n⦌))) [h𝔪 : 𝔪.IsMaximal] :
    ∃ g, graphIdeal K iso n g ≤ 𝔪 := by
  let L := SeparableClosure K
  let κ := funs (cech (sepι K iso) _⦋n⦌) ⧸ 𝔪
  let _ : Field κ := Ideal.Quotient.field 𝔪
  let q : Fin (n + 1) → L →+* κ := fun k ↦
    (Ideal.Quotient.mk 𝔪).comp ((pr K iso n k).comp (inclSep A K))
  let _ : Algebra L κ := (q 0).toAlgebra
  let _ : Algebra K κ := ((q 0).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L κ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let q' : ∀ k, L →ₐ[K] κ := fun k ↦
    { q k with
      commutes' := fun c ↦ by
        change Ideal.Quotient.mk 𝔪 (pr K iso n k (inclSep A K (algebraMap K L c))) =
          Ideal.Quotient.mk 𝔪 (pr K iso n 0 (inclSep A K (algebraMap K L c)))
        rw [inclSep_algebraMap, pr_algebraMap K iso n k 0] }
  let g : Fin (n + 1) → GalSep K := fun k ↦ Normal.algHomEquivAut K κ L (q' k)
  have hg : ∀ k c, q 0 (g k c) = q k c := fun k c ↦ by
    have h1 := (Normal.algHomEquivAut K κ L).symm_apply_apply (q' k)
    exact congrArg (fun φ : L →ₐ[K] κ ↦ φ c) h1
  have hg0 : g 0 = 1 := AlgEquiv.ext fun c ↦ (q 0).injective (hg 0 c)
  refine ⟨g, Ideal.span_le.2 ?_⟩
  rintro _ ⟨⟨k, c⟩, rfl⟩
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  change Ideal.Quotient.mk 𝔪 (_ - _) = 0
  rw [map_sub, sub_eq_zero, hg0, inv_one, one_mul]
  exact (hg k c).symm

-- **A class that vanishes along all graphs vanishes.**
theorem eq_zero_of_graph {F : Sheaf (ProEt.topology S) Ab.{u + 1}} (hF : ∀ q, AffineInj F q)
    {q : ℕ}
    (y : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj (cech (sepι K iso) _⦋n⦌)) F q)
    (hy : ∀ g, res.{u + 1} _ F (graph K iso n g) y = 0) : y = 0 := by
  refine eq_zero_of_locus_cover (isAffine_cech K iso n) fun 𝔪 h𝔪 ↦ ?_
  obtain ⟨g, hg⟩ := exists_graphIdeal_le 𝔪
  obtain ⟨c, hc, hc1, hcy⟩ := exists_locus_of_graph hF g y (hy g)
  refine ⟨c, hc, fun hcm ↦ h𝔪.ne_top ((Ideal.eq_top_iff_one _).2 ?_), hcy⟩
  have h1 := sub_mem_graphIdeal K iso n g c
  rw [hc1, map_one, map_one] at h1
  have h2 := 𝔪.sub_mem hcm (hg h1)
  rwa [sub_sub_cancel] at h2

end Cech

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
