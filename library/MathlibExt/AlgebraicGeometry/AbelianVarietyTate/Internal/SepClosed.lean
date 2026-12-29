/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import MathlibExt.Algebra.Module.Torsion.TateModule
public import MathlibExt.AlgebraicGeometry.AbelianVarietyTate.Internal.Additivity
public import MathlibExt.AlgebraicGeometry.AbelianVarietyTate.Multiplication
public import MathlibExt.AlgebraicGeometry.EllAdicReductionComparison
public import MathlibExt.AlgebraicGeometry.FiniteEtaleGroupSepClosed
public import MathlibExt.AlgebraicGeometry.JetArcScheme.AffineLimit
public import MathlibExt.AlgebraicGeometry.WeaklyEtaleLimit

/-!
# The first `ℓ`-adic cohomology of an abelian variety over a separably closed field

Let `B` be an abelian variety over a separably closed field in which `ℓ` is invertible. The first
pro-étale cohomology of `B` with coefficients in `ℤ_ℓ` is isomorphic to the dual of the Tate module
of `B`, compatibly with the endomorphisms of the scheme `B` that commute with multiplication by `ℓ`
and twist the translations by an endomorphism of the group of rational points
(`exists_linearEquiv_dual_tateModule`).
-/

universe u

section Padic

open Topology Filter

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace PadicInt

-- Every compatible sequence of residue classes modulo the powers of a prime number `ℓ` is given by
-- an `ℓ`-adic integer.
private lemma exists_toZModPow_eq (s : ∀ m, ZMod (ℓ ^ m)) (hs : ∀ m,
    ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ m)) (ZMod (ℓ ^ m)) (s (m + 1)) = s m) :
    ∃ z : ℤ_[ℓ], ∀ m, toZModPow m z = s m := by
  let S : Subring (∀ m, ZMod (ℓ ^ m)) :=
    { carrier := {s | ∀ m k (h : m ≤ k), ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) (s k) = s m}
      mul_mem' := fun ha hb m k h ↦ by
        rw [Pi.mul_apply, Pi.mul_apply, map_mul, ha m k h, hb m k h]
      one_mem' := fun m k h ↦ map_one _
      add_mem' := fun ha hb m k h ↦ by
        rw [Pi.add_apply, Pi.add_apply, map_add, ha m k h, hb m k h]
      zero_mem' := fun m k h ↦ map_zero _
      neg_mem' := fun ha m k h ↦ by rw [Pi.neg_apply, Pi.neg_apply, map_neg, ha m k h] }
  have hS : s ∈ S := by
    intro m k h
    induction k, h using Nat.le_induction with
    | base => exact RingHom.congr_fun (RingHom.ext_zmod _ (RingHom.id _)) _
    | succ k hk ih =>
      rw [← ih, ← hs k, ← RingHom.comp_apply]
      exact RingHom.congr_fun (RingHom.ext_zmod _ _) _
  let f (m : ℕ) : S →+* ZMod (ℓ ^ m) := (Pi.evalRingHom _ m).comp S.subtype
  have hf (m k : ℕ) (h : m ≤ k) :
      (ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m))).comp (f k) = f m :=
    RingHom.ext fun a ↦ a.2 m k h
  exact ⟨PadicInt.lift hf ⟨s, hS⟩, fun m ↦ RingHom.congr_fun (PadicInt.lift_spec hf m) ⟨s, hS⟩⟩

-- A function from a topological space to the `ℓ`-adic integers that is locally constant modulo
-- every power of `ℓ` is continuous.
private lemma continuous_of_toZModPow {X : Type*} [TopologicalSpace X] (g : X → ℤ_[ℓ])
    (h : ∀ m x₀, ∀ᶠ x in 𝓝 x₀, toZModPow m (g x) = toZModPow m (g x₀)) :
    Continuous g := by
  rw [Metric.continuous_iff']
  intro x₀ ε hε
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt ℓ hε
  filter_upwards [h m x₀] with x hx
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hm
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hx,
    sub_self]

end PadicInt

namespace TateModule

variable {A : Type*} [AddCommGroup A]

-- An element of the `ℓ`-adic Tate module of an abelian group whose component of index `m` vanishes
-- is divisible by `ℓ ^ m`.
private lemma exists_eq_pow_smul (t : TateModule ℓ A) (m : ℕ) (ht : (t : ℕ → A) m = 0) :
    ∃ t' : TateModule ℓ A, t = ((ℓ ^ m : ℕ) : ℤ_[ℓ]) • t' := by
  refine ⟨⟨fun j ↦ (t : ℕ → A) (m + j), fun j ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · rw [compat_pow, ht]
  · exact compat t (m + j)
  · refine Subtype.ext (funext fun j ↦ ?_)
    rw [natCast_padicInt_smul_apply]
    refine Eq.trans ?_ (congrArg (fun i ↦ ((ℓ ^ m : ℕ) : ℤ) • (t : ℕ → A) i) (add_comm j m))
    exact (compat_pow t j m).symm

-- Every additive map from the `ℓ`-adic Tate module of an abelian group to the `ℓ`-adic integers is
-- linear over the `ℓ`-adic integers.
private lemma map_smul_of_additive (φ : TateModule ℓ A →+ ℤ_[ℓ]) (a : ℤ_[ℓ]) (t : TateModule ℓ A) :
    φ (a • t) = a * φ t := by
  rw [← PadicInt.ext_of_toZModPow]
  intro m
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec m a)
  have h₁ : a = ((a.appr m : ℕ) : ℤ_[ℓ]) + ((ℓ ^ m : ℕ) : ℤ_[ℓ]) * b := by
    rw [Nat.cast_pow, mul_comm, hb]
    ring
  have h₂ : PadicInt.toZModPow m ((ℓ ^ m : ℕ) : ℤ_[ℓ]) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  have h₃ : φ (a • t) = ((a.appr m : ℕ) : ℤ_[ℓ]) * φ t + ((ℓ ^ m : ℕ) : ℤ_[ℓ]) * φ (b • t) := by
    conv_lhs => rw [h₁]
    rw [add_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_add, map_nsmul,
      map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  rw [h₃]
  conv_rhs => rw [h₁]
  rw [map_add, map_mul, map_mul, h₂, zero_mul, add_zero, map_mul, map_add, map_mul, h₂, zero_mul,
    add_zero]

end TateModule

end Padic

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.AbelianSchemes

namespace AlgebraicGeometry.AbelianVarietyTate

variable {K : Type u} [Field K] (B : AbelianScheme (Spec (.of K)))

-- The group of rational points of an abelian variety over a field, written additively.
abbrev RatPoints := Additive (𝟙_ (Over (Spec (.of K))) ⟶ B.model)

end AlgebraicGeometry.AbelianVarietyTate

end

section MultiplicationTower

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory Topology Filter
open MathlibExt.AlgebraicGeometry.AbelianSchemes

namespace AlgebraicGeometry.AbelianVarietyTate

variable {K : Type u} [Field K]

section Tower

variable (B : AbelianScheme (Spec (.of K))) (ℓ : ℕ)

-- An inverse limit of the tower `B ← B ← ⋯` of multiplications by `ℓ` on an abelian variety `B`
-- over a field, such that the limit is connected and its projection of index `0` is weakly étale,
-- surjective and affine.
private structure Tower where
  -- The limit.
  pt : Scheme.{u}
  -- The projections.
  proj : ℕ → (pt ⟶ B.model.left)
  proj_succ : ∀ m, proj (m + 1) ≫ (B.multiplication ℓ).left = proj m
  -- The universal property.
  lift : ∀ {Z : Scheme.{u}} (a : ℕ → (Z ⟶ B.model.left)),
    (∀ m, a (m + 1) ≫ (B.multiplication ℓ).left = a m) → (Z ⟶ pt)
  lift_proj : ∀ {Z : Scheme.{u}} (a : ℕ → (Z ⟶ B.model.left)) (h) (m), lift a h ≫ proj m = a m
  hom_ext : ∀ {Z : Scheme.{u}} (f g : Z ⟶ pt), (∀ m, f ≫ proj m = g ≫ proj m) → f = g
  weaklyEtale : WeaklyEtale (proj 0)
  surjective : Surjective (proj 0)
  isAffineHom : IsAffineHom (proj 0)
  connectedSpace : ConnectedSpace pt

section Construction

private lemma multiplication_comp (a b : ℤ) :
    B.multiplication a ≫ B.multiplication b = B.multiplication (a * b) := by
  rw [AbelianScheme.multiplication, AbelianScheme.multiplication, AbelianScheme.multiplication,
    GrpObj.comp_zpow, Category.comp_id, zpow_mul]

private lemma multiplication_one : B.multiplication 1 = 𝟙 _ := by
  rw [AbelianScheme.multiplication, zpow_one]

private lemma comp_multiplication_pow {Z : Scheme.{u}} (a : ℕ → (Z ⟶ B.model.left))
    (h : ∀ m, a (m + 1) ≫ (B.multiplication ℓ).left = a m) (k m : ℕ) :
    a (m + k) ≫ (B.multiplication ((ℓ ^ k : ℕ) : ℤ)).left = a m := by
  induction k with
  | zero =>
    rw [_root_.pow_zero, Nat.cast_one, multiplication_one]
    exact Category.comp_id _
  | succ k ih =>
    rw [_root_.pow_succ', Nat.cast_mul, ← multiplication_comp, Over.comp_left, ← ih, ← h (m + k),
      Category.assoc]
    rfl

-- The diagram of multiplications by the powers of `ℓ`.
private noncomputable def towerDiagram : (ULift.{u} ℕ)ᵒᵖ ⥤ Scheme.{u} where
  obj _ := B.model.left
  map {i j} _ := (B.multiplication ((ℓ ^ (i.unop.down - j.unop.down) : ℕ) : ℤ)).left
  map_id i := by
    rw [Nat.sub_self, _root_.pow_zero, Nat.cast_one, multiplication_one]
    rfl
  map_comp {i j k} f g := by
    have hf : j.unop.down ≤ i.unop.down := f.unop.le
    have hg : k.unop.down ≤ j.unop.down := g.unop.le
    rw [← Over.comp_left, multiplication_comp, ← Nat.cast_mul, ← _root_.pow_add,
      Nat.sub_add_sub_cancel hf hg]

end Construction

-- A nonempty scheme over a separably closed field with only constant functions is connected.
private lemma connectedSpace_of_forall_constFn [IsSepClosed K] {X : Scheme.{u}} [Nonempty X]
    (t : X ⟶ Spec (.of K)) (h : ∀ s : Γ(X, ⊤), ∃ a : K, Scheme.constFn t a = s) (n : ℕ)
    (hn : (n : K) ≠ 0) (hn' : 1 < n) : ConnectedSpace X := by
  have : NeZero (n : K) := ⟨hn⟩
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have : PreconnectedSpace X := by
    classical
    refine preconnectedSpace_iff_clopen.2 fun U hU ↦ ?_
    by_contra! h'
    obtain ⟨⟨x, hx⟩, hU'⟩ := h'
    obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem U).1 hU'
    let b : C(X, ZMod n) := ⟨fun x ↦ if x ∈ U then 1 else 0,
      Continuous.if (fun x hx ↦ absurd hx (by
        rw [show {x | x ∈ U} = U from rfl, hU.frontier_eq]
        exact Set.notMem_empty x)) continuous_const continuous_const⟩
    obtain ⟨s, hs⟩ := Scheme.exists_isRootFn hζ t b
    obtain ⟨a, rfl⟩ := h s
    have h₁ := hs.2 x
    have h₂ := hs.2 y
    have hb₁ : b x = 1 := ite_eq_left hx
    have hb₂ : b y = 0 := ite_eq_right hy
    rw [hb₁, ZMod.val_one, _root_.pow_one] at h₁
    rw [hb₂, ZMod.val_zero, _root_.pow_zero] at h₂
    have h₃ : a = ζ := ((X.Γevaluation x).hom.comp (Scheme.constFn t)).injective h₁
    have h₄ : a = 1 := ((X.Γevaluation y).hom.comp (Scheme.constFn t)).injective h₂
    exact hζ.ne_one hn' (h₃.symm.trans h₄)
  exact ⟨inferInstance⟩

-- Over a separably closed field in which the natural number `ℓ > 1` is invertible, the tower of
-- multiplications by `ℓ` on an abelian variety `B` has a limit that is connected and whose
-- projection to `B` is weakly étale, surjective and affine.
private theorem nonempty_tower [IsSepClosed K] (hℓ : (ℓ : K) ≠ 0) (hℓ' : 1 < ℓ) :
    Nonempty (Tower B ℓ) := by
  have hpow (k : ℕ) : ((ℓ ^ k : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero k hℓ
  let D := towerDiagram B ℓ
  have hD₁ {i j : (ULift.{u} ℕ)ᵒᵖ} (f : i ⟶ j) : Etale (D.map f) :=
    etale_multiplication B _ (hpow _)
  have hD₂ {i j : (ULift.{u} ℕ)ᵒᵖ} (f : i ⟶ j) : IsFinite (D.map f) :=
    isFinite_multiplication B _ (hpow _)
  have hD₃ {i j : (ULift.{u} ℕ)ᵒᵖ} (f : i ⟶ j) : Surjective (D.map f) :=
    surjective_multiplication B _ (hpow _)
  let o : (ULift.{u} ℕ)ᵒᵖ := .op ⟨0⟩
  have ho : IsTerminal o := IsTerminal.ofUniqueHom
    (fun i ↦ (homOfLE (show (⟨0⟩ : ULift.{u} ℕ) ≤ i.unop from Nat.zero_le _)).op)
    fun _ _ ↦ Subsingleton.elim _ _
  have : HasLimit D := Scheme.hasLimit_of_affine_to_terminal D ho fun i ↦ inferInstance
  let c := limit.cone D
  have hc : IsLimit c := limit.isLimit D
  obtain ⟨h₁, h₂⟩ := weaklyEtale_and_surjective_of_isLimit D c hc o (fun f ↦ hD₁ f) fun f ↦ hD₃ f
  have hw (m : ℕ) : c.π.app (.op ⟨m + 1⟩) ≫ (B.multiplication ℓ).left = c.π.app (.op ⟨m⟩) := by
    let f : (.op ⟨m + 1⟩ : (ULift.{u} ℕ)ᵒᵖ) ⟶ .op ⟨m⟩ :=
      (homOfLE (show (⟨m⟩ : ULift.{u} ℕ) ≤ ⟨m + 1⟩ from Nat.le_succ m)).op
    have e : D.map f = (B.multiplication ℓ).left := by
      change (B.multiplication ((ℓ ^ (m + 1 - m) : ℕ) : ℤ)).left = _
      rw [Nat.add_sub_cancel_left, _root_.pow_one]
    rw [← e]
    exact c.w f
  refine ⟨{ pt := c.pt, proj := fun m ↦ c.π.app (.op ⟨m⟩), proj_succ := hw,
            lift := fun {Z} a h ↦ hc.lift ⟨Z, { app := fun i ↦ a i.unop.down, naturality := ?_ }⟩,
            lift_proj := fun {Z} a h m ↦ hc.fac _ _,
            hom_ext := fun {Z} f g h ↦ hc.hom_ext fun i ↦ h i.unop.down,
            weaklyEtale := h₁, surjective := h₂, isAffineHom := isAffineHom_π_app D c hc o,
            connectedSpace := ?_ }⟩
  · intro i j f
    have hf : j.unop.down ≤ i.unop.down := f.unop.le
    have h' := comp_multiplication_pow B ℓ a h (i.unop.down - j.unop.down) j.unop.down
    rw [Nat.add_sub_of_le hf] at h'
    exact (Category.id_comp _).trans h'.symm
  · obtain ⟨x⟩ := (inferInstance : Nonempty B.model.left)
    have : Nonempty c.pt := ⟨(h₂.surj x).choose⟩
    refine connectedSpace_of_forall_constFn (c.π.app o ≫ B.model.hom) (fun s ↦ ?_) ℓ hℓ hℓ'
    have (i : (ULift.{u} ℕ)ᵒᵖ) : CompactSpace (D.obj i) :=
      inferInstanceAs (CompactSpace B.model.left)
    have (i : (ULift.{u} ℕ)ᵒᵖ) : QuasiSeparatedSpace (D.obj i) :=
      inferInstanceAs (QuasiSeparatedSpace B.model.left)
    obtain ⟨i, r, rfl⟩ := exists_appTop_π_eq_of_isLimit D c hc s
    have hη : (η[B.model]).left ≫ B.model.hom = 𝟙 (Spec (.of K)) := Over.w (η[B.model])
    have := isIso_appTop_of_isIntegral_of_universallyClosed B.model.hom _ hη
    obtain ⟨a, ha'⟩ : ∃ a, Scheme.constFn B.model.hom a = r :=
      ((ConcreteCategory.isIso_iff_bijective _).1 this).2 r
    refine ⟨a, ?_⟩
    have h₃ : c.π.app o ≫ B.model.hom = c.π.app i ≫ B.model.hom :=
      (congrArg (· ≫ B.model.hom) (c.w (ho.from i)).symm).trans
        ((Category.assoc _ _ _).trans (congrArg (c.π.app i ≫ ·) (Over.w _)))
    exact ((congrArg (fun φ ↦ Scheme.constFn φ a) h₃).trans (Scheme.constFn_comp _ _ _)).trans
      (congrArg _ ha')

end Tower

section Translation

variable (B : AbelianScheme (Spec (.of K)))

section Torsion

-- Torsion points are rational. Over a separably closed field in which `n` is invertible, every
-- point of an abelian variety with values in a connected scheme that is killed by `n` is constant,
-- that is, comes from a rational point.
private theorem exists_toUnit_comp_eq [IsSepClosed K] (n : ℕ) (hn : (n : K) ≠ 0)
    {T : Over (Spec (.of K))} [ConnectedSpace T.left] (d : T ⟶ B.model) (hd : d ^ n = 1) :
    ∃ a : 𝟙_ (Over (Spec (.of K))) ⟶ B.model, toUnit T ≫ a = d := by
  have h₁ := etale_multiplication B n hn
  have h₂ := isFinite_multiplication B n hn
  let F : Over (Spec (.of K)) := Over.mk (pullback.snd (B.multiplication n).left (η[B.model]).left)
  have : IsFinite F.hom :=
    inferInstanceAs (IsFinite (pullback.snd (B.multiplication n).left (η[B.model]).left))
  have : Etale F.hom :=
    inferInstanceAs (Etale (pullback.snd (B.multiplication n).left (η[B.model]).left))
  have hη : (η[B.model]).left ≫ B.model.hom = 𝟙 (Spec (.of K)) := Over.w (η[B.model])
  let i : F ⟶ B.model := Over.homMk (pullback.fst (B.multiplication n).left (η[B.model]).left) (by
    rw [← Over.w (B.multiplication n), pullback.condition_assoc, hη]
    exact Category.comp_id _)
  have hd' : d.left ≫ (B.multiplication n).left = T.hom ≫ (η[B.model]).left := by
    have h : d ≫ B.multiplication n = 1 := by
      rw [AbelianScheme.multiplication, GrpObj.comp_zpow, Category.comp_id, zpow_natCast, hd]
    exact congrArg (fun φ : T ⟶ B.model ↦ φ.left) h
  let f : T ⟶ F := Over.homMk (pullback.lift d.left T.hom hd') (pullback.lift_snd _ _ _)
  obtain ⟨g, hg⟩ := (Scheme.bijective_toUnit_comp_of_iso_constant
    (Scheme.finiteEtaleIsoConstant F) T).2 f
  refine ⟨g ≫ i, ?_⟩
  rw [← Category.assoc]
  refine (congrArg (· ≫ i) hg).trans ?_
  ext1
  exact pullback.lift_fst _ _ _

-- A constant point is determined by its value over a field.
private lemma toUnit_comp_injective {F : Type u} [Field F] {κ : Spec (.of F) ⟶ Spec (.of K)}
    {a a' : 𝟙_ (Over (Spec (.of K))) ⟶ B.model}
    (h : toUnit (Over.mk κ) ≫ a = toUnit (Over.mk κ) ≫ a') : a = a' := by
  have h' : κ ≫ a.left = κ ≫ a'.left := congrArg (fun φ : Over.mk κ ⟶ B.model ↦ φ.left) h
  have : Surjective κ := ⟨Function.surjective_to_subsingleton (β := Spec (.of K)) _⟩
  have : Epi κ := Flat.epi_of_flat_of_surjective κ
  ext1
  exact (cancel_epi κ).1 h'

private lemma comp_mulRight {T : Over (Spec (.of K))} (u : T ⟶ B.model)
    (a : 𝟙_ (Over (Spec (.of K))) ⟶ B.model) :
    u ≫ (GrpObj.mulRight a).hom = u * (toUnit T ≫ a) := by
  rw [GrpObj.mulRight_hom, ← Hom.mul_def, comp_mul, Category.comp_id, ← Category.assoc,
    toUnit_unique (u ≫ toUnit _) (toUnit T)]

private lemma mulRight_comp_multiplication (n : ℕ) (a : 𝟙_ (Over (Spec (.of K))) ⟶ B.model) :
    (GrpObj.mulRight a).hom ≫ B.multiplication n =
      B.multiplication n ≫ (GrpObj.mulRight (a ^ n)).hom := by
  rw [comp_mulRight, AbelianScheme.multiplication, GrpObj.comp_zpow, Category.comp_id,
    GrpObj.mulRight_hom, ← Hom.mul_def, mul_zpow, ← GrpObj.comp_zpow, zpow_natCast, zpow_natCast]

end Torsion

namespace Tower

variable {B} {ℓ : ℕ} (P : Tower B ℓ)

private lemma proj_hom (m : ℕ) : P.proj m ≫ B.model.hom = P.proj 0 ≫ B.model.hom := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← ih, ← P.proj_succ m, Category.assoc, Over.w]

private lemma proj_multiplication (m : ℕ) :
    P.proj m ≫ (B.multiplication ((ℓ ^ m : ℕ) : ℤ)).left = P.proj 0 := by
  have h := comp_multiplication_pow B ℓ P.proj P.proj_succ m 0
  rwa [Nat.zero_add] at h

-- Let `P` be the limit of the tower of multiplications by `ℓ` on an abelian variety `B` over a
-- field. The translation of `P` by an element `t` of the `ℓ`-adic Tate module of the group of
-- rational points of `B` is the endomorphism of `P` whose component of index `m` is the translation
-- of `B` by the component of index `m` of `t`.
private noncomputable def translation (t : TateModule ℓ (RatPoints B)) : P.pt ⟶ P.pt :=
  P.lift (fun m ↦ P.proj m ≫
    (GrpObj.mulRight (Additive.toMul ((t : ℕ → RatPoints B) m))).hom.left) fun m ↦ by
      have h : (Additive.toMul ((t : ℕ → RatPoints B) (m + 1))) ^ ℓ =
          Additive.toMul ((t : ℕ → RatPoints B) m) := by
        have := TateModule.compat t m
        rw [natCast_zsmul] at this
        exact this
      rw [Category.assoc, ← Over.comp_left, mulRight_comp_multiplication, h, Over.comp_left,
        ← Category.assoc, P.proj_succ]

private lemma translation_proj (t : TateModule ℓ (RatPoints B)) (m : ℕ) :
    P.translation t ≫ P.proj m =
      P.proj m ≫ (GrpObj.mulRight (Additive.toMul ((t : ℕ → RatPoints B) m))).hom.left :=
  P.lift_proj _ _ _

private lemma translation_proj_zero (t : TateModule ℓ (RatPoints B)) :
    P.translation t ≫ P.proj 0 = P.proj 0 := by
  rw [translation_proj, TateModule.apply_zero]
  have h : (GrpObj.mulRight (Additive.toMul (0 : RatPoints B))).hom = 𝟙 B.model := by
    have := comp_mulRight B (𝟙 B.model) (Additive.toMul (0 : RatPoints B))
    rw [Category.id_comp] at this
    rw [this]
    change _ * (toUnit _ ≫ (1 : 𝟙_ (Over (Spec (.of K))) ⟶ B.model)) = _
    rw [comp_one, _root_.mul_one]
  rw [h]
  exact Category.comp_id _

private lemma translation_add (s t : TateModule ℓ (RatPoints B)) :
    P.translation (s + t) = P.translation s ≫ P.translation t := by
  apply P.hom_ext
  intro m
  rw [translation_proj, Category.assoc, translation_proj, ← Category.assoc, translation_proj,
    Category.assoc, ← Over.comp_left]
  congr 2
  rw [comp_mulRight, GrpObj.mulRight_hom, GrpObj.mulRight_hom, ← Hom.mul_def, ← Hom.mul_def,
    _root_.mul_assoc, ← comp_mul]
  rfl

section Coordinates

variable {Z : Scheme.{u}} {κ : Z ⟶ Spec (.of K)}

-- The coordinates of a point of the tower.
private noncomputable def coord (u : Z ⟶ P.pt) (h : u ≫ P.proj 0 ≫ B.model.hom = κ) (m : ℕ) :
    Over.mk κ ⟶ B.model :=
  Over.homMk (u ≫ P.proj m) (by rw [Category.assoc, proj_hom, h]; rfl)

private lemma coord_pow (u : Z ⟶ P.pt) (h : u ≫ P.proj 0 ≫ B.model.hom = κ) (m : ℕ) :
    P.coord u h (m + 1) ^ ℓ = P.coord u h m := by
  have h' : P.coord u h (m + 1) ≫ B.multiplication ℓ = P.coord u h m := by
    ext1
    exact (Category.assoc _ _ _).trans (congrArg (u ≫ ·) (P.proj_succ m))
  rwa [AbelianScheme.multiplication, GrpObj.comp_zpow, Category.comp_id, zpow_natCast] at h'

private lemma coord_pow_pow (u : Z ⟶ P.pt) (h : u ≫ P.proj 0 ≫ B.model.hom = κ) (m : ℕ) :
    P.coord u h m ^ (ℓ ^ m) = P.coord u h 0 := by
  induction m with
  | zero => rw [_root_.pow_zero, _root_.pow_one]
  | succ m ih => rw [_root_.pow_succ', _root_.pow_mul, coord_pow, ih]

private lemma coord_translation (u : Z ⟶ P.pt) (h : u ≫ P.proj 0 ≫ B.model.hom = κ)
    (t : TateModule ℓ (RatPoints B))
    (h' : (u ≫ P.translation t) ≫ P.proj 0 ≫ B.model.hom = κ) (m : ℕ) :
    P.coord (u ≫ P.translation t) h' m =
      P.coord u h m * (toUnit _ ≫ Additive.toMul ((t : ℕ → RatPoints B) m)) := by
  rw [← comp_mulRight]
  ext1
  change (u ≫ P.translation t) ≫ P.proj m = (u ≫ P.proj m) ≫ _
  rw [Category.assoc, translation_proj, Category.assoc]

private lemma ext_coord {u u' : Z ⟶ P.pt} (h : u ≫ P.proj 0 ≫ B.model.hom = κ)
    (h' : u' ≫ P.proj 0 ≫ B.model.hom = κ) (H : ∀ m, P.coord u h m = P.coord u' h' m) : u = u' :=
  P.hom_ext _ _ fun m ↦ congrArg (fun φ : Over.mk κ ⟶ B.model ↦ φ.left) (H m)

end Coordinates

section Field

variable {F : Type u} [Field F]

-- Fibres of the tower. Let `P` be the limit of the tower of multiplications by `ℓ` on an abelian
-- variety `B` over a separably closed field in which `ℓ` is invertible. Two points of `P` with
-- values in a field and with the same image in `B` differ by the translation by an element of the
-- `ℓ`-adic Tate module of the group of rational points of `B`.
private theorem exists_eq_comp_translation [IsSepClosed K] (hℓ : (ℓ : K) ≠ 0)
    (u u' : Spec (.of F) ⟶ P.pt) (h : u ≫ P.proj 0 = u' ≫ P.proj 0) :
    ∃ t, u' = u ≫ P.translation t := by
  obtain ⟨κ, hκ⟩ : ∃ κ, u ≫ P.proj 0 ≫ B.model.hom = κ := ⟨_, rfl⟩
  have hκ' : u' ≫ P.proj 0 ≫ B.model.hom = κ := by rw [← hκ, reassoc_of% h]
  have h0 : P.coord u hκ 0 = P.coord u' hκ' 0 := by
    ext1
    exact h
  have hd (m : ℕ) : ((P.coord u hκ m)⁻¹ * P.coord u' hκ' m) ^ (ℓ ^ m) = 1 := by
    rw [mul_pow, inv_pow, coord_pow_pow, coord_pow_pow, h0, inv_mul_cancel]
  have : ConnectedSpace (Over.mk κ).left := inferInstanceAs (ConnectedSpace (Spec (.of F)))
  have hpow (k : ℕ) : ((ℓ ^ k : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero k hℓ
  choose a ha using fun m ↦ exists_toUnit_comp_eq B (ℓ ^ m) (hpow m) _ (hd m)
  have ha₁ (m : ℕ) : a (m + 1) ^ ℓ = a m := by
    apply toUnit_comp_injective B (κ := κ)
    rw [comp_pow, ha, ha, mul_pow, inv_pow, coord_pow, coord_pow]
  have ha₂ (m : ℕ) : a m ^ (ℓ ^ m) = 1 := by
    apply toUnit_comp_injective B (κ := κ)
    rw [comp_pow, ha, hd, comp_one]
  let t : TateModule ℓ (RatPoints B) := ⟨fun m ↦ Additive.ofMul (a m), fun m ↦ ⟨by
    rw [natCast_zsmul]
    exact ha₂ m, by
    rw [natCast_zsmul]
    exact ha₁ m⟩⟩
  have hκ'' : (u ≫ P.translation t) ≫ P.proj 0 ≫ B.model.hom = κ := by
    rw [← Category.assoc, Category.assoc u, translation_proj_zero, Category.assoc, hκ]
  refine ⟨t, P.ext_coord hκ' hκ'' fun m ↦ ?_⟩
  rw [P.coord_translation u hκ]
  change _ = _ * (toUnit _ ≫ a m)
  rw [ha, mul_inv_cancel_left]

-- A translation is determined, up to level `m`, by the coordinate of index `m` of the image of a
-- point.
private lemma component_eq_of_comp_proj_eq (u : Spec (.of F) ⟶ P.pt) (m : ℕ)
    {a a' : 𝟙_ (Over (Spec (.of K))) ⟶ B.model}
    (h : u ≫ P.proj m ≫ (GrpObj.mulRight a).hom.left =
      u ≫ P.proj m ≫ (GrpObj.mulRight a').hom.left) : a = a' := by
  let κ : Spec (.of F) ⟶ Spec (.of K) := u ≫ P.proj 0 ≫ B.model.hom
  have h' : P.coord u (κ := κ) rfl m ≫ (GrpObj.mulRight a).hom =
      P.coord u (κ := κ) rfl m ≫ (GrpObj.mulRight a').hom := by
    ext1
    exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)
  rw [comp_mulRight, comp_mulRight] at h'
  exact toUnit_comp_injective B (mul_left_cancel h')

private lemma eq_of_comp_translation_eq (u : Spec (.of F) ⟶ P.pt)
    {t t' : TateModule ℓ (RatPoints B)} (h : u ≫ P.translation t = u ≫ P.translation t') :
    t = t' := by
  refine Subtype.ext (funext fun m ↦ ?_)
  apply Additive.toMul.injective
  apply P.component_eq_of_comp_proj_eq u m
  rw [← translation_proj, ← translation_proj, reassoc_of% h]

end Field

end Tower

end Translation

namespace Tower

variable {B : AbelianScheme (Spec (.of K))} {ℓ : ℕ} (P : Tower B ℓ)
  [IsSepClosed K] (hℓ : (ℓ : K) ≠ 0)

section Difference

variable {Z : Scheme.{u}} (u u' : Z ⟶ P.pt) (h : u ≫ P.proj 0 = u' ≫ P.proj 0)

include hℓ h in
-- Two points of the tower with values in `Z` and with the same image in the abelian variety differ,
-- at every point of `Z`, by a translation.
private lemma exists_difference (z : Z) : ∃ t, Z.fromSpecResidueField z ≫ u' =
    (Z.fromSpecResidueField z ≫ u) ≫ P.translation t :=
  P.exists_eq_comp_translation (F := Z.residueField z) hℓ _ _ (by
    rw [Category.assoc, Category.assoc, h])

-- Let `P` be the limit of the tower of multiplications by `ℓ` on an abelian variety `B` over a
-- separably closed field in which `ℓ` is invertible, and `u` and `u'` two points of `P` with values
-- in a scheme `Z` and with the same image in `B`. Their difference at a point `z` of `Z` is the
-- element of the `ℓ`-adic Tate module of the group of rational points of `B` whose translation maps
-- `u` to `u'` at `z`.
private noncomputable def difference (z : Z) : TateModule ℓ (RatPoints B) :=
  (P.exists_difference hℓ u u' h z).choose

-- At a point `z` of `Z` with values in a field, `u'` is the translate of `u` by the difference of
-- `u` and `u'` at `z`.
private lemma comp_eq_difference {F : Type u} [Field F] (j : Spec (.of F) ⟶ Z) {z : Z}
    {s : Spec (.of F)} (hz : j s = z) :
    j ≫ u' = (j ≫ u) ≫ P.translation (P.difference hℓ u u' h z) := by
  obtain ⟨⟨z', φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField _ _).symm.surjective j
  obtain rfl : z' = z := by
    rw [← hz]
    exact (Z.fromSpecResidueField_apply z' (Spec.map φ s)).symm
  have h' := (P.exists_difference hℓ u u' h z').choose_spec
  change (Spec.map φ ≫ Z.fromSpecResidueField z') ≫ u' =
    ((Spec.map φ ≫ Z.fromSpecResidueField z') ≫ u) ≫ _
  simp only [Category.assoc] at h' ⊢
  exact congrArg (Spec.map φ ≫ ·) h'

private lemma eq_difference {F : Type u} [Field F] (j : Spec (.of F) ⟶ Z) {z : Z}
    {s : Spec (.of F)} (hz : j s = z) {t : TateModule ℓ (RatPoints B)}
    (ht : j ≫ u' = (j ≫ u) ≫ P.translation t) : t = P.difference hℓ u u' h z :=
  P.eq_of_comp_translation_eq (j ≫ u) (ht.symm.trans (P.comp_eq_difference hℓ u u' h j hz))

private lemma difference_comp {Z' : Scheme.{u}} (f : Z' ⟶ Z)
    (h' : (f ≫ u) ≫ P.proj 0 = (f ≫ u') ≫ P.proj 0) (z : Z') :
    P.difference hℓ (f ≫ u) (f ≫ u') h' z = P.difference hℓ u u' h (f z) := by
  obtain ⟨s⟩ := (inferInstance : Nonempty (Spec (.of (Z'.residueField z))))
  have hz := Z'.fromSpecResidueField_apply z s
  refine P.eq_difference hℓ u u' h (F := Z'.residueField z) (Z'.fromSpecResidueField z ≫ f)
    (s := s) (congrArg f hz) ?_
  have := P.comp_eq_difference hℓ _ _ h' (F := Z'.residueField z) (Z'.fromSpecResidueField z) hz
  simpa only [Category.assoc] using this

private lemma difference_add (u'' : Z ⟶ P.pt) (h' : u' ≫ P.proj 0 = u'' ≫ P.proj 0) (z : Z) :
    P.difference hℓ u u' h z + P.difference hℓ u' u'' h' z =
      P.difference hℓ u u'' (h.trans h') z := by
  obtain ⟨s⟩ := (inferInstance : Nonempty (Spec (.of (Z.residueField z))))
  have hz := Z.fromSpecResidueField_apply z s
  refine P.eq_difference hℓ u u'' _ (F := Z.residueField z) (Z.fromSpecResidueField z) hz ?_
  rw [translation_add, P.comp_eq_difference hℓ u' u'' h' (F := Z.residueField z) _ hz,
    P.comp_eq_difference hℓ u u' h (F := Z.residueField z) _ hz, Category.assoc _ (P.translation _)]

private lemma difference_translation (t : TateModule ℓ (RatPoints B))
    (h' : u ≫ P.proj 0 = (u ≫ P.translation t) ≫ P.proj 0) (z : Z) :
    P.difference hℓ u (u ≫ P.translation t) h' z = t := by
  obtain ⟨s⟩ := (inferInstance : Nonempty (Spec (.of (Z.residueField z))))
  exact (P.eq_difference hℓ _ _ h' (F := Z.residueField z) (Z.fromSpecResidueField z)
    (Z.fromSpecResidueField_apply z s) (Category.assoc _ _ _).symm).symm

-- The components of the difference are locally constant.
private lemma eventually_difference (m : ℕ) (z₀ : Z) : ∀ᶠ z in 𝓝 z₀,
    (P.difference hℓ u u' h z : ℕ → RatPoints B) m =
      (P.difference hℓ u u' h z₀ : ℕ → RatPoints B) m := by
  obtain ⟨a, ha⟩ : ∃ a : 𝟙_ (Over (Spec (.of K))) ⟶ B.model,
      a = Additive.toMul ((P.difference hℓ u u' h z₀ : ℕ → RatPoints B) m) := ⟨_, rfl⟩
  have hn : ((ℓ ^ m : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero m hℓ
  have := etale_multiplication B (ℓ ^ m) hn
  let ν := (B.multiplication ((ℓ ^ m : ℕ) : ℤ)).left
  let f := u' ≫ P.proj m
  let g := (u ≫ P.proj m) ≫ (GrpObj.mulRight a).hom.left
  have ha' : a ^ (ℓ ^ m) = 1 := by
    have := TateModule.torsion (P.difference hℓ u u' h z₀) m
    rw [natCast_zsmul] at this
    rw [ha]
    exact this
  have hfg : f ≫ ν = g ≫ ν := by
    have h₁ : f ≫ ν = u' ≫ P.proj 0 :=
      (Category.assoc _ _ _).trans (congrArg (u' ≫ ·) (P.proj_multiplication m))
    have h₂ : (GrpObj.mulRight a).hom.left ≫ ν = ν := by
      have h₃ := mulRight_comp_multiplication B (ℓ ^ m) a
      have h₄ := comp_mulRight B (B.multiplication (ℓ ^ m : ℕ)) (a ^ (ℓ ^ m))
      rw [ha', comp_one, _root_.mul_one] at h₄
      rw [ha', h₄] at h₃
      exact congrArg (fun φ : B.model ⟶ B.model ↦ φ.left) h₃
    rw [h₁, ← h, Category.assoc, h₂, Category.assoc]
    exact congrArg (u ≫ ·) (P.proj_multiplication m).symm
  -- the open subscheme where the two morphisms agree
  let E := pullback (pullback.diagonal ν) (pullback.lift f g hfg)
  let e : E ⟶ Z := pullback.snd (pullback.diagonal ν) (pullback.lift f g hfg)
  have he : e ≫ f = e ≫ g := by
    have h₁ : e ≫ pullback.lift f g hfg = pullback.fst _ _ ≫ pullback.diagonal ν :=
      pullback.condition.symm
    have h₂ := congrArg (· ≫ pullback.fst ν ν) h₁
    have h₃ := congrArg (· ≫ pullback.snd ν ν) h₁
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
      pullback.diagonal_snd] at h₂ h₃
    exact h₂.trans h₃.symm
  have key {F : Type u} [Field F] (j : Spec (.of F) ⟶ Z) (s : Spec (.of F)) :
      j ≫ f = j ≫ g ↔ Additive.toMul ((P.difference hℓ u u' h (j s) : ℕ → RatPoints B) m) = a := by
    have h₁ := congrArg (· ≫ P.proj m) (P.comp_eq_difference hℓ u u' h j (s := s) rfl)
    simp only [Category.assoc, translation_proj] at h₁
    constructor
    · intro h₂
      apply P.component_eq_of_comp_proj_eq (j ≫ u) m
      simp only [Category.assoc]
      rw [← h₁]
      simpa only [f, g, Category.assoc] using h₂
    · intro h₂
      rw [h₂] at h₁
      simpa only [f, g, Category.assoc] using h₁
  have h₀ : z₀ ∈ Set.range e := by
    obtain ⟨s⟩ := (inferInstance : Nonempty (Spec (.of (Z.residueField z₀))))
    have hs : Z.fromSpecResidueField z₀ s = z₀ := Z.fromSpecResidueField_apply z₀ s
    have h₁ : Z.fromSpecResidueField z₀ ≫ f = Z.fromSpecResidueField z₀ ≫ g :=
      (key (F := Z.residueField z₀) _ s).2 (by rw [hs, ha])
    let l : Spec (Z.residueField z₀) ⟶ E :=
      pullback.lift (Z.fromSpecResidueField z₀ ≫ f) (Z.fromSpecResidueField z₀) (by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
        · simp only [Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id,
            h₁])
    have hl : l ≫ e = Z.fromSpecResidueField z₀ := pullback.lift_snd _ _ _
    refine ⟨l s, ?_⟩
    rw [← Scheme.Hom.comp_apply, hl]
    exact hs
  filter_upwards [e.isOpenEmbedding.isOpen_range.mem_nhds h₀] with z hz
  obtain ⟨y, rfl⟩ := hz
  obtain ⟨s⟩ := (inferInstance : Nonempty (Spec (.of (E.residueField y))))
  have hs : (E.fromSpecResidueField y ≫ e) s = e y := congrArg e (E.fromSpecResidueField_apply y s)
  have h₁ := (key (F := E.residueField y) (E.fromSpecResidueField y ≫ e) s).1 (by
    rw [Category.assoc, Category.assoc, he])
  rw [hs, ha] at h₁
  exact Additive.toMul.injective h₁

end Difference

section Cocycle

variable [Fact ℓ.Prime]

-- Let `P` be the limit of the tower of multiplications by a prime number `ℓ` on an abelian variety
-- `B` over a separably closed field in which `ℓ` is invertible. The cocycle for `P ⟶ B` with values
-- in `ℤ_ℓ` given by a linear form `φ` on the `ℓ`-adic Tate module of the group of rational points
-- of `B`: its value on two points of `P` with the same image in `B` is `φ` of their difference.
private noncomputable def cocycle (φ : TateModule ℓ (RatPoints B) →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) :
    ContCocycle (P.proj 0) (ULift.{u + 1} ℤ_[ℓ]) where
  val {Z} u u' h := ⟨fun z ↦ ULift.up (φ (P.difference hℓ u u' h z)),
    continuous_uliftUp.comp (PadicInt.continuous_of_toZModPow _ fun m z₀ ↦ by
      filter_upwards [P.eventually_difference hℓ u u' h m z₀] with z hz
      obtain ⟨t', ht'⟩ := TateModule.exists_eq_pow_smul
        (P.difference hℓ u u' h z - P.difference hℓ u u' h z₀) m (by
          rw [TateModule.coe_sub, Pi.sub_apply, hz, sub_self])
      rw [← sub_eq_zero, ← map_sub, ← map_sub, ht', map_smul, smul_eq_mul, map_mul, map_natCast,
        ZMod.natCast_self, zero_mul])⟩
  val_comp f u u' h h' := by
    exact ContinuousMap.ext fun z ↦
      congrArg (fun t ↦ ULift.up (φ t)) (P.difference_comp hℓ u u' h f h' z)
  val_add u u' u'' h h' := by
    exact ContinuousMap.ext fun z ↦ congrArg ULift.up
      ((map_add φ _ _).symm.trans (congrArg φ (P.difference_add hℓ u u' h u'' h' z)))

private lemma cocycle_val_apply (φ : TateModule ℓ (RatPoints B) →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) {Z : Scheme.{u}}
    (u u' : Z ⟶ P.pt) (h : u ≫ P.proj 0 = u' ≫ P.proj 0) (z : Z) :
    (P.cocycle hℓ φ).val u u' h z = ULift.up (φ (P.difference hℓ u u' h z)) := rfl

end Cocycle

end Tower

end AlgebraicGeometry.AbelianVarietyTate

end MultiplicationTower

section Primitive

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory Topology Filter
open MathlibExt.AlgebraicGeometry.AbelianSchemes

namespace AlgebraicGeometry

-- A continuous function with totally disconnected target on a flat quasi-compact covering of a
-- connected scheme that is constant along the fibres is constant.
private lemma eq_of_forall_comp_eq {V P : Scheme.{u}} (q : V ⟶ P) [Flat q] [Surjective q]
    [QuasiCompact q] [PreconnectedSpace P] {N : Type*} [TopologicalSpace N]
    [TotallyDisconnectedSpace N] (f : C(V, N))
    (h : ∀ ⦃Z : Scheme.{u}⦄ (a b : Z ⟶ V), a ≫ q = b ≫ q → f.comp a.base.hom = f.comp b.base.hom)
    (v v' : V) : f v = f v' := by
  have hq : IsQuotientMap q := Flat.isQuotientMap_of_surjective q
  have h₁ (v v' : V) (hv : q v = q v') : f v = f v' := by
    obtain ⟨w, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback v v' hv
    exact congrArg (fun φ : C(_, N) ↦ φ w) (h (pullback.fst q q) (pullback.snd q q)
      pullback.condition)
  let g : P → N := fun x ↦ f (q.surjective x).choose
  have hg : g ∘ q = f := funext fun v ↦ h₁ _ _ (q.surjective (q v)).choose_spec
  have hg' : Continuous g := by
    rw [hq.continuous_iff, hg]
    exact f.continuous
  have h₂ := (isPreconnected_univ.image g hg'.continuousOn).subsingleton
    (Set.mem_image_of_mem g (Set.mem_univ (q v))) (Set.mem_image_of_mem g (Set.mem_univ (q v')))
  rw [← hg]
  exact h₂

-- The sum of two cocycles.
private def ContCocycle.sum {Y X : Scheme.{u}} {p : Y ⟶ X} {M : Type*} [TopologicalSpace M]
    [AddCommGroup M] [IsTopologicalAddGroup M] (c c' : ContCocycle p M) : ContCocycle p M where
  val a b h := c.val a b h + c'.val a b h
  val_comp t a b h h' := by
    rw [c.val_comp t a b h, c'.val_comp t a b h]
    rfl
  val_add a b d h h' := by
    rw [← c.val_add a b d h h', ← c'.val_add a b d h h']
    exact add_add_add_comm _ _ _ _

private instance instTotallyDisconnectedSpaceULiftPadicInt {ℓ : ℕ} [Fact ℓ.Prime] :
    TotallyDisconnectedSpace (ULift.{u + 1} ℤ_[ℓ]) :=
  Homeomorph.ulift.symm.totallyDisconnectedSpace

namespace AbelianVarietyTate.Tower

variable {K : Type u} [Field K] {B : AbelianScheme (Spec (.of K))} {ℓ : ℕ} (P : Tower B ℓ)
  [IsSepClosed K] (hℓ : (ℓ : K) ≠ 0) [Fact ℓ.Prime]

-- The reduction modulo `ℓ ^ m` from the lifted `ℓ`-adic integers.
private noncomputable def red (m : ℕ) : ULift.{u + 1} ℤ_[ℓ] →ₜ+ ZMod (ℓ ^ m) where
  toFun z := PadicInt.toZModPow m z.down
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _
  continuous_toFun :=
    (MathlibExt.AlgebraicGeometry.EllAdicReductionComparison.continuous_toZModPow ℓ m).comp
      continuous_uliftDown

attribute [local instance] Tower.weaklyEtale Tower.surjective Tower.isAffineHom Tower.connectedSpace

variable {W : Scheme.{u}} (p : W ⟶ B.model.left) [WeaklyEtale p] [QuasiCompact p] [Surjective p]
  (c : ContCocycle p (ULift.{u + 1} ℤ_[ℓ]))

include hℓ in
-- Every cocycle becomes trivial on the tower modulo each power of `ℓ`.
private lemma trivialOn_proj_zero (m : ℕ) : (c.map (red m)).TrivialOn (P.proj 0) := by
  have hn : ((ℓ ^ m : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero m hℓ
  have h := (trivialOn_multiplication B (ℓ ^ m) hn p (c.map (red m))).comp _ (P.proj m)
  rwa [P.proj_multiplication] at h

include hℓ in
-- Primitives on the tower. Every `ℓ`-adic cocycle becomes trivial on the tower.
private theorem exists_hasPrimitive_pull : ∃ β, (c.pull (P.proj 0)).HasPrimitive β := by
  let V : Scheme.{u} := pullback (P.proj 0) p
  let q : V ⟶ P.pt := pullback.fst (P.proj 0) p
  choose b hb using fun m ↦ P.trivialOn_proj_zero hℓ p c m
  have hbv (m : ℕ) {Z : Scheme.{u}} (a a' : Z ⟶ V) (h : a ≫ q = a' ≫ q) (z : Z) :
      PadicInt.toZModPow m ((c.pull (P.proj 0)).val a a' h z).down = b m (a' z) - b m (a z) :=
    congrArg (fun f : C(Z, ZMod (ℓ ^ m)) ↦ f z) (hb m a a' h)
  obtain ⟨x₀⟩ := P.connectedSpace.toNonempty
  obtain ⟨v₀, -⟩ := q.surjective x₀
  have hcompat (m : ℕ) (v : V) : ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ m)) (ZMod (ℓ ^ m))
      (b (m + 1) v - b (m + 1) v₀) = b m v - b m v₀ := by
    let κ := ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ m)) (ZMod (ℓ ^ m))
    let f : C(V, ZMod (ℓ ^ m)) := ⟨fun v ↦ κ (b (m + 1) v) - b m v,
      (continuous_of_discreteTopology.comp (b (m + 1)).continuous).sub (b m).continuous⟩
    have hf : κ (b (m + 1) v) - b m v = κ (b (m + 1) v₀) - b m v₀ := by
      refine eq_of_forall_comp_eq q f (fun Z a a' h ↦ ContinuousMap.ext fun z ↦ ?_) v v₀
      have h₃ : κ (PadicInt.toZModPow (m + 1) ((c.pull (P.proj 0)).val a a' h z).down) =
          PadicInt.toZModPow m ((c.pull (P.proj 0)).val a a' h z).down :=
        RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m (m + 1) (Nat.le_succ m)) _
      rw [hbv (m + 1) a a' h z, hbv m a a' h z, map_sub] at h₃
      change κ (b (m + 1) (a z)) - b m (a z) = κ (b (m + 1) (a' z)) - b m (a' z)
      linear_combination -h₃
    rw [map_sub]
    linear_combination hf
  choose β₀ hβ₀ using fun v ↦
    PadicInt.exists_toZModPow_eq (fun m ↦ b m v - b m v₀) (fun m ↦ hcompat m v)
  have hcont : Continuous β₀ := PadicInt.continuous_of_toZModPow _ fun m v₁ ↦ by
    have h : ∀ᶠ v in 𝓝 v₁, b m v = b m v₁ :=
      (b m).continuous.continuousAt.preimage_mem_nhds ((isOpen_discrete {b m v₁}).mem_nhds rfl)
    filter_upwards [h] with v hv
    rw [hβ₀, hβ₀, hv]
  refine ⟨⟨fun v ↦ ULift.up (β₀ v), continuous_uliftUp.comp hcont⟩,
    fun Z a a' h ↦ ContinuousMap.ext fun z ↦ ULift.down_injective ?_⟩
  change _ = β₀ (a' z) - β₀ (a z)
  rw [← PadicInt.ext_of_toZModPow]
  intro m
  rw [map_sub, hβ₀, hβ₀]
  exact (hbv m a a' h z).trans (by ring)

section Translation

-- The translation of the tower on a covering pulled back from the abelian variety.
private noncomputable def coverTranslation (t : TateModule ℓ (RatPoints B)) :
    pullback (P.proj 0) p ⟶ pullback (P.proj 0) p :=
  pullback.lift (pullback.fst _ _ ≫ P.translation t) (pullback.snd _ _) (by
    rw [Category.assoc, translation_proj_zero, pullback.condition])

omit [IsSepClosed K] [Fact ℓ.Prime] [WeaklyEtale p] [QuasiCompact p] [Surjective p] in
private lemma coverTranslation_fst (t : TateModule ℓ (RatPoints B)) :
    P.coverTranslation p t ≫ pullback.fst _ _ = pullback.fst _ _ ≫ P.translation t :=
  pullback.lift_fst _ _ _

omit [IsSepClosed K] [Fact ℓ.Prime] [WeaklyEtale p] [QuasiCompact p] [Surjective p] in
private lemma coverTranslation_snd (t : TateModule ℓ (RatPoints B)) :
    P.coverTranslation p t ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

omit [IsSepClosed K] [Fact ℓ.Prime] [WeaklyEtale p] [QuasiCompact p] [Surjective p] in
private lemma coverTranslation_add (s t : TateModule ℓ (RatPoints B)) :
    P.coverTranslation p (s + t) = P.coverTranslation p s ≫ P.coverTranslation p t := by
  apply pullback.hom_ext
  · rw [coverTranslation_fst, Category.assoc, coverTranslation_fst, translation_add,
      ← Category.assoc, ← Category.assoc, coverTranslation_fst]
  · rw [coverTranslation_snd, Category.assoc, coverTranslation_snd, coverTranslation_snd]

variable {p c}

omit [IsSepClosed K] in
-- A primitive on the tower changes by constants under the translations.
private theorem exists_forall_coverTranslation
    {β : C((pullback (P.proj 0) p : Scheme.{u}), ULift.{u + 1} ℤ_[ℓ])}
    (hβ : (c.pull (P.proj 0)).HasPrimitive β) :
    ∃ φ : TateModule ℓ (RatPoints B) →ₗ[ℤ_[ℓ]] ℤ_[ℓ], ∀ t v,
      β (P.coverTranslation p t v) = β v + ULift.up (φ t) := by
  let V : Scheme.{u} := pullback (P.proj 0) p
  let q : V ⟶ P.pt := pullback.fst (P.proj 0) p
  obtain ⟨x₀⟩ := P.connectedSpace.toNonempty
  obtain ⟨v₀, -⟩ := q.surjective x₀
  have key (t : TateModule ℓ (RatPoints B)) (v : V) :
      β (P.coverTranslation p t v) - β v = β (P.coverTranslation p t v₀) - β v₀ := by
    refine eq_of_forall_comp_eq q
      ((β.comp (P.coverTranslation p t).base.hom) - β) (fun Z a a' h ↦ ?_) v v₀
    have h₁ : (a ≫ P.coverTranslation p t) ≫ q = (a' ≫ P.coverTranslation p t) ≫ q := by
      rw [Category.assoc, Category.assoc, coverTranslation_fst, ← Category.assoc, ← Category.assoc,
        h]
    have h₂ := hβ (a ≫ P.coverTranslation p t) (a' ≫ P.coverTranslation p t) h₁
    have h₃ : (c.pull (P.proj 0)).val (a ≫ P.coverTranslation p t) (a' ≫ P.coverTranslation p t)
        h₁ = (c.pull (P.proj 0)).val a a' h :=
      c.val_congr (by rw [Category.assoc, coverTranslation_snd])
        (by rw [Category.assoc, coverTranslation_snd]) _ _
    rw [h₃, hβ a a' h] at h₂
    refine ContinuousMap.ext fun z ↦ ?_
    have h₄ := congrArg (fun f : C(Z, ULift.{u + 1} ℤ_[ℓ]) ↦ f z) h₂
    change β (a' z) - β (a z) = β (P.coverTranslation p t (a' z)) - β (P.coverTranslation p t (a z))
      at h₄
    change β (P.coverTranslation p t (a z)) - β (a z) =
      β (P.coverTranslation p t (a' z)) - β (a' z)
    rw [sub_eq_sub_iff_sub_eq_sub, ← neg_sub, ← h₄, neg_sub]
  let φ₀ : TateModule ℓ (RatPoints B) → ℤ_[ℓ] := fun t ↦ (β (P.coverTranslation p t v₀) - β v₀).down
  have hφ₀ (t : TateModule ℓ (RatPoints B)) (v : V) :
      β (P.coverTranslation p t v) = β v + ULift.up (φ₀ t) := by
    rw [← sub_eq_iff_eq_add']
    exact key t v
  have hadd (s t : TateModule ℓ (RatPoints B)) : φ₀ (s + t) = φ₀ s + φ₀ t := by
    have h₁ := hφ₀ (s + t) v₀
    rw [coverTranslation_add, Scheme.Hom.comp_apply, hφ₀, hφ₀, _root_.add_assoc] at h₁
    exact (congrArg ULift.down (add_left_cancel h₁)).symm
  let φ₁ : TateModule ℓ (RatPoints B) →+ ℤ_[ℓ] := AddMonoidHom.mk' φ₀ hadd
  exact ⟨{ φ₁ with map_smul' := fun a t ↦ TateModule.map_smul_of_additive φ₁ a t }, hφ₀⟩

omit [WeaklyEtale p] [QuasiCompact p] [Surjective p] in
-- A primitive on the tower gives a primitive of the sum of the cocycle and of the cocycle on the
-- tower given by the constants by which the primitive changes under the translations.
private lemma hasPrimitive_sum {β : C((pullback (P.proj 0) p : Scheme.{u}), ULift.{u + 1} ℤ_[ℓ])}
    (hβ : (c.pull (P.proj 0)).HasPrimitive β) {φ : TateModule ℓ (RatPoints B) →ₗ[ℤ_[ℓ]] ℤ_[ℓ]}
    (hφ : ∀ t v, β (P.coverTranslation p t v) = β v + ULift.up (φ t))
    (w : (pullback.fst (P.proj 0) p ≫ P.proj 0) ≫ 𝟙 _ = pullback.snd (P.proj 0) p ≫ p)
    (w' : (pullback.fst (P.proj 0) p ≫ P.proj 0) ≫ 𝟙 _ = pullback.fst (P.proj 0) p ≫ P.proj 0) :
    ((c.comap (pullback.snd (P.proj 0) p) (𝟙 _) w).sum
      ((P.cocycle hℓ φ).comap (pullback.fst (P.proj 0) p) (𝟙 _) w')).HasPrimitive β := by
  intro Z a a' h
  refine ContinuousMap.ext fun z ↦ ?_
  obtain ⟨s⟩ := (inferInstance : Nonempty (Spec (.of (Z.residueField z))))
  let q := pullback.fst (P.proj 0) p
  let q' := pullback.snd (P.proj 0) p
  have hq : q ≫ P.proj 0 = q' ≫ p := pullback.condition
  let j : Spec (.of (Z.residueField z)) ⟶ Z := Z.fromSpecResidueField z
  have hj : j s = z := Z.fromSpecResidueField_apply z s
  have h' : (a ≫ q) ≫ P.proj 0 = (a' ≫ q) ≫ P.proj 0 := by
    rw [Category.assoc, Category.assoc]
    exact h
  have h'' : (a ≫ q') ≫ p = (a' ≫ q') ≫ p := by
    rw [Category.assoc, Category.assoc, ← hq]
    exact h
  obtain ⟨t, ht⟩ : ∃ t, t = P.difference hℓ (a ≫ q) (a' ≫ q) h' z := ⟨_, rfl⟩
  have ht' := P.comp_eq_difference hℓ (a ≫ q) (a' ≫ q) h' j hj
  rw [← ht] at ht'
  let a'' : Spec (.of (Z.residueField z)) ⟶ pullback (P.proj 0) p :=
    pullback.lift (j ≫ a ≫ q) (j ≫ a' ≫ q') (by
      simp only [Category.assoc] at h' ⊢
      rw [h', hq])
  have ha₁ : a'' ≫ q = j ≫ a ≫ q := pullback.lift_fst _ _ _
  have ha₂ : a'' ≫ q' = j ≫ a' ≫ q' := pullback.lift_snd _ _ _
  have h₁ : j ≫ a' = a'' ≫ P.coverTranslation p t := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, coverTranslation_fst]
      exact ht'.trans ((congrArg (· ≫ P.translation t) ha₁).symm.trans (Category.assoc _ _ _))
    · rw [Category.assoc, Category.assoc, coverTranslation_snd]
      exact ha₂.symm
  have h₂ : β (a' z) = β (a'' s) + ULift.up (φ t) := by
    rw [← hφ, ← Scheme.Hom.comp_apply, ← h₁, Scheme.Hom.comp_apply, hj]
  have h₃ : β (a'' s) - β (a z) = c.val (a ≫ q') (a' ≫ q') h'' z := by
    have h₄ := congrArg (fun f : C(_, ULift.{u + 1} ℤ_[ℓ]) ↦ f s) (hβ (j ≫ a) a'' (by
      rw [Category.assoc]
      exact ha₁.symm))
    have h₅ : (j ≫ a ≫ q') ≫ p = (j ≫ a' ≫ q') ≫ p := by
      rw [Category.assoc, h'', Category.assoc, Category.assoc, Category.assoc]
    have h₆ : (c.pull (P.proj 0)).val (j ≫ a) a'' (by rw [Category.assoc]; exact ha₁.symm) =
        (c.val (a ≫ q') (a' ≫ q') h'').comp j.base.hom := by
      rw [← c.val_comp j (a ≫ q') (a' ≫ q') h'' h₅]
      exact c.val_congr (Category.assoc _ _ _) ha₂ _ _
    rw [h₆] at h₄
    have h₇ : β (a'' s) - β ((j ≫ a) s) = c.val (a ≫ q') (a' ≫ q') h'' (j s) := h₄.symm
    rwa [Scheme.Hom.comp_apply, hj] at h₇
  change c.val (a ≫ q') (a' ≫ q') h'' z + ULift.up (φ (P.difference hℓ (a ≫ q) (a' ≫ q) h' z)) =
    β (a' z) - β (a z)
  rw [← ht, h₂, ← h₃]
  abel

end Translation

end AbelianVarietyTate.Tower

end AlgebraicGeometry

end Primitive

@[expose] public section

section SepClosed

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.AbelianSchemes
open MathlibExt.AlgebraicGeometry.ContinuousAdicCoefficients
open MathlibExt.AlgebraicGeometry.ProEtaleCohomologyFunctoriality
open MathlibExt.Algebra.Module.Torsion
open AlgebraicGeometry.ProEtaleCechClass

namespace AlgebraicGeometry.AbelianVarietyTate

variable {K : Type u} [Field K] (B : AbelianScheme (Spec (.of K)))

-- Two cocycles on a connected covering that define the same class with totally disconnected
-- coefficients are equal.
private lemma val_eq_of_representedBy {R : Type} [CommRing R] {M : Type (u + 1)}
    [TopologicalSpace M] [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] [TotallyDisconnectedSpace M] {X W : Scheme.{u}} {p : W ⟶ X}
    [WeaklyEtale p] [Surjective p] [QuasiCompact p] [PreconnectedSpace W] {x : H1 R M X}
    {c c' : ContCocycle p M} (h : RepresentedBy R x p c) (h' : RepresentedBy R x p c')
    {Z : Scheme.{u}} (a b : Z ⟶ W) (hab : a ≫ p = b ≫ p) : c.val a b hab = c'.val a b hab := by
  let c₁ : ContCocycle p M := c'.map (-ContinuousAddMonoidHom.id M)
  have h₁ : RepresentedBy R ((-1 : R) • x) p c₁ := h'.smul (-1) fun a b h ↦ by
    rw [neg_one_smul]
    rfl
  have h₂ : RepresentedBy R (x + (-1 : R) • x) p (c.sum c₁) := h.add h₁ fun _ _ _ ↦ rfl
  obtain ⟨f, hf⟩ := h₂.eq_zero_iff.1 (by rw [neg_one_smul, add_neg_cancel])
  have h₃ := hf a b hab
  have h₄ : f.comp b.base.hom = f.comp a.base.hom := ContinuousMap.ext fun z ↦
    (isPreconnected_univ.image f f.continuous.continuousOn).subsingleton
      (Set.mem_image_of_mem f (Set.mem_univ _)) (Set.mem_image_of_mem f (Set.mem_univ _))
  rw [h₄, sub_self] at h₃
  exact sub_eq_zero.1 ((sub_eq_add_neg _ _).trans h₃)

-- Let `B` be an abelian variety over a separably closed field in which the prime number `ℓ` is
-- invertible. There is a `ℤ_ℓ`-linear isomorphism `φ` from the first pro-étale cohomology of `B`
-- with coefficients in the continuous functions to `ℤ_ℓ` to the dual of the `ℓ`-adic Tate module of
-- the group of rational points of `B`, with the following property. Let `α` be an endomorphism of
-- the scheme `B` that commutes with multiplication by `ℓ`, and `s` an endomorphism of the group of
-- rational points of `B`, such that `α (b * s a) = α b * a` for every rational point `a` and every
-- point `b` of `B`. Then `φ (α^* x) (s t) = φ x t` for every class `x` and every element `t` of the
-- Tate module.
theorem exists_linearEquiv_dual_tateModule [IsSepClosed K] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : K) ≠ 0) :
    ∃ φ : Cohomology ℤ_[ℓ] B.model.left
          (continuousModuleSheaf ℤ_[ℓ] (ULift.{u + 1} ℤ_[ℓ]) B.model.left) 1
        ≃ₗ[ℤ_[ℓ]] Module.Dual ℤ_[ℓ] (_root_.TateModule ℓ (RatPoints B)),
      ∀ (α : B.model.left ⟶ B.model.left) (s : RatPoints B →+ RatPoints B),
        α ≫ (B.multiplication ℓ).left = (B.multiplication ℓ).left ≫ α →
        (∀ a, (GrpObj.mulRight (Additive.toMul (s a))).hom.left ≫ α =
          α ≫ (GrpObj.mulRight (Additive.toMul a)).hom.left) →
        ∀ x t, φ (continuousCohomologyPullback ℤ_[ℓ] (ULift.{u + 1} ℤ_[ℓ]) α 1 x)
          (TateModule.map s t) = φ x t := by
  obtain ⟨P⟩ := nonempty_tower B ℓ hℓ (Fact.out : ℓ.Prime).one_lt
  have := P.weaklyEtale
  have := P.surjective
  have := P.isAffineHom
  have := P.connectedSpace
  obtain ⟨x₀⟩ := P.connectedSpace.toNonempty
  choose Ψ₀ hΨ₀ using fun φ : Module.Dual ℤ_[ℓ] (_root_.TateModule ℓ (RatPoints B)) ↦
    exists_representedBy_of_contCocycle ℤ_[ℓ] (P.proj 0) (P.cocycle hℓ φ)
  let Ψ : Module.Dual ℤ_[ℓ] (_root_.TateModule ℓ (RatPoints B)) →ₗ[ℤ_[ℓ]]
      H1 ℤ_[ℓ] (ULift.{u + 1} ℤ_[ℓ]) B.model.left :=
    { toFun := Ψ₀
      map_add' := fun φ ψ ↦ (hΨ₀ (φ + ψ)).unique ((hΨ₀ φ).add (hΨ₀ ψ) fun _ _ _ ↦ rfl)
      map_smul' := fun r φ ↦ (hΨ₀ (r • φ)).unique ((hΨ₀ φ).smul r fun _ _ _ ↦ rfl) }
  have hval (φ : Module.Dual ℤ_[ℓ] (_root_.TateModule ℓ (RatPoints B)))
      (t : _root_.TateModule ℓ (RatPoints B)) (a : P.pt ⟶ P.pt)
      (h : a ≫ P.proj 0 = (a ≫ P.translation t) ≫ P.proj 0) :
      (P.cocycle hℓ φ).val a (a ≫ P.translation t) h x₀ = ULift.up (φ t) := by
    rw [Tower.cocycle_val_apply, Tower.difference_translation]
  have hfib (t : _root_.TateModule ℓ (RatPoints B)) (a : P.pt ⟶ P.pt) :
      a ≫ P.proj 0 = (a ≫ P.translation t) ≫ P.proj 0 := by
    rw [Category.assoc, Tower.translation_proj_zero]
  have hinj : Function.Injective Ψ := by
    intro φ ψ h
    refine LinearMap.ext fun t ↦ ?_
    have hφ := hΨ₀ φ
    rw [show Ψ₀ φ = Ψ₀ ψ from h] at hφ
    have h₁ := congrArg (fun f : C(_, ULift.{u + 1} ℤ_[ℓ]) ↦ f x₀)
      (val_eq_of_representedBy hφ (hΨ₀ ψ) (𝟙 _) (𝟙 _ ≫ P.translation t) (hfib t _))
    simp only [hval] at h₁
    exact congrArg ULift.down h₁
  have hsurj : Function.Surjective Ψ := by
    intro x
    obtain ⟨W, p, _, _, _, _, c, hc⟩ := exists_representedBy x
    obtain ⟨β, hβ⟩ := P.exists_hasPrimitive_pull hℓ p c
    obtain ⟨φ, hφ⟩ := P.exists_forall_coverTranslation hβ
    have w : (pullback.fst (P.proj 0) p ≫ P.proj 0) ≫ 𝟙 _ = pullback.snd (P.proj 0) p ≫ p := by
      rw [Category.comp_id, pullback.condition]
    have w' : (pullback.fst (P.proj 0) p ≫ P.proj 0) ≫ 𝟙 _ =
        pullback.fst (P.proj 0) p ≫ P.proj 0 := Category.comp_id _
    have h₁ := hc.pullback (𝟙 _) (pullback.fst (P.proj 0) p ≫ P.proj 0) _ w
    have h₂ := (hΨ₀ φ).pullback (𝟙 _) (pullback.fst (P.proj 0) p ≫ P.proj 0) _ w'
    rw [h1_pullback_id] at h₁ h₂
    have h₃ := (h₁.add h₂ (c'' := (c.comap _ _ w).sum ((P.cocycle hℓ φ).comap _ _ w'))
      fun _ _ _ ↦ rfl).eq_zero_iff.2 ⟨β, P.hasPrimitive_sum hℓ hβ hφ w w'⟩
    refine ⟨-φ, ?_⟩
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_left h₃
  let E := LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩
  refine ⟨E.symm, fun α s hα₁ hα₂ x t ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := hsurj x
  obtain ⟨ψ, hψ⟩ := hsurj (continuousCohomologyPullback ℤ_[ℓ] (ULift.{u + 1} ℤ_[ℓ]) α 1 (Ψ φ))
  have h₁ : E.symm (Ψ φ) = φ := E.symm_apply_apply φ
  have h₂ : E.symm (continuousCohomologyPullback ℤ_[ℓ] (ULift.{u + 1} ℤ_[ℓ]) α 1 (Ψ φ)) = ψ := by
    rw [← hψ]
    exact E.symm_apply_apply ψ
  rw [h₁, h₂]
  -- the endomorphism of the tower induced by `α`
  let α' : P.pt ⟶ P.pt := P.lift (fun m ↦ P.proj m ≫ α) fun m ↦ by
    rw [Category.assoc, hα₁, ← Category.assoc, P.proj_succ]
  have hα' (m : ℕ) : α' ≫ P.proj m = P.proj m ≫ α := P.lift_proj _ _ _
  have hcomm : P.translation (TateModule.map s t) ≫ α' = α' ≫ P.translation t := by
    apply P.hom_ext
    intro m
    rw [Category.assoc, hα', ← Category.assoc, Tower.translation_proj, Category.assoc,
      Category.assoc, Tower.translation_proj, ← Category.assoc α', hα', Category.assoc]
    exact congrArg (P.proj m ≫ ·) (hα₂ _)
  have h₃ := (hΨ₀ φ).pullback α (P.proj 0) α' (hα' 0).symm
  have h₄ := hΨ₀ ψ
  rw [show Ψ₀ ψ = _ from hψ] at h₄
  have h₅ := congrArg (fun f : C(_, ULift.{u + 1} ℤ_[ℓ]) ↦ f x₀)
    (val_eq_of_representedBy h₄ h₃ (𝟙 _) (𝟙 _ ≫ P.translation (TateModule.map s t)) (hfib _ _))
  have e : (𝟙 _ ≫ P.translation (TateModule.map s t)) ≫ α' = α' ≫ P.translation t := by
    rw [Category.id_comp, hcomm]
  have h₆ : ((P.cocycle hℓ φ).comap α' α (hα' 0).symm).val (𝟙 _)
      (𝟙 _ ≫ P.translation (TateModule.map s t)) (hfib _ _) =
      (P.cocycle hℓ φ).val α' (α' ≫ P.translation t) (hfib _ _) :=
    (P.cocycle hℓ φ).val_congr (Category.id_comp _) e _ _
  simp only [h₆, hval] at h₅
  exact congrArg ULift.down h₅

end AlgebraicGeometry.AbelianVarietyTate

end SepClosed
