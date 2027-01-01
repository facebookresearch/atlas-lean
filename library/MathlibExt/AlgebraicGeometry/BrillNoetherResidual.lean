/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import MathlibExt.AlgebraicGeometry.BrillNoetherLattices
import Mathlib.Tactic

@[expose] public noncomputable section

/-!
# Residual lattices and the reduction to short secant estimates

On a smooth proper integral curve of positive genus `g` with constant global functions and a point
condition, a residual idele of degree `2g − 2` computes the dimensions of the obstruction spaces
of all idele lattices (`residual`). Over an algebraically closed field, `of_short_secant` reduces
existence for a smooth proper integral curve and nonnegative Brill–Noether number to `ShortSecant`.
The last part describes sections as rational functions and gives joins of lattices.
-/

open CurveAdeles.Internal (structureModule_index)

open CurveAdeles.IsAdelic.Internal (finite_ker_coker)

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open Module

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [Algebra k X.functionField] {f : X ⟶ Spec (.of k)} [IsProperCurve f]
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "A" => adeles O
local notation "J" => (adeles O)ˣ
local notation "H" => isAdelic_localRings hf
local notation "T" => adelicMap (IsAdelic.finite_notMem H)
local notation "ι" => constants (IsAdelic.finite_notMem H)
local notation "B" => LinearMap.range (AlgHom.toLinearMap ι)

-- The adelic obstruction at a lattice.
abbrev obstruction (b : J) := (A ⧸ B) ⧸ (T b.val).range

-- Projection to the obstruction space.
private def proj (b : J) : A →ₗ[k] obstruction hf b :=
  (T b.val).range.mkQ ∘ₗ (B).mkQ

-- The obstruction projection is surjective.
private theorem proj_surj (b : J) : Function.Surjective (proj hf b) :=
  Submodule.mkQ_surjective _ |>.comp (Submodule.mkQ_surjective _)

-- Vanishing on diagonal rational functions and on the specified lattice.
private def Vanishes (b : J) (l : Dual k A) : Prop :=
  (∀ x, l ((ι) x) = 0) ∧ ∀ z, l (b.val * integralAdele z) = 0

-- Vanishing conditions for the pullback of an obstruction functional.
private theorem vanish_proj (b : J) (m : Dual k (obstruction hf b)) :
    Vanishes hf b (m ∘ₗ proj hf b) := by
  constructor
  · intro x
    have he : (B).mkQ ((ι) x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    simp [proj, he]
  · intro z
    have he : proj hf b (b.val * integralAdele z) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, rfl⟩
    simp [he]

-- Multiplication of an adelic functional by a rational section.
private def act (l : Dual k A) (a : J) : (T a.val).ker →ₗ[k] Dual k A :=
  { toFun z := l ∘ₗ LinearMap.mulLeft k (a.val * integralAdele z.val)
    map_add' := by intro z w; ext x; simp [mul_add, add_mul, mul_assoc]
    map_smul' := by intro c z; ext x; simp [mul_assoc] }

private theorem act_eq (l : Dual k A) (a : J) (z : (T a.val).ker) (y : A) :
    act hf l a z y = l (a.val * integralAdele z.val * y) := rfl

-- The diagonal rational function associated to a kernel vector.
private theorem rational (a : J) (z : (T a.val).ker) :
    ∃ x, (ι) x = a.val * integralAdele z.val := (Submodule.Quotient.mk_eq_zero _).mp z.property

private theorem act_inj (l : Dual k A) (hl : l ≠ 0) (a : J) :
    Function.Injective (act hf l a) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨x, hx⟩ := rational hf a z
  by_cases hx0 : x = 0
  · rw [hx0, map_zero] at hx
    have he : integralAdele z.val = 0 := a.isUnit.mul_right_inj.mp (by rw [← hx, mul_zero])
    exact Subtype.ext (funext fun i ↦ Subtype.ext (congrArg (fun t : A ↦ t.val i) he))
  · exfalso
    apply hl
    ext y
    have h := LinearMap.congr_fun hz ((ι) x⁻¹ * y)
    rw [act_eq, ← hx, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hx0, map_one, one_mul] at h
    exact h

private theorem descend_form (a : J) (l : Dual k A) (h : Vanishes hf a l) :
    ∃ m : Dual k (obstruction hf a), m ∘ₗ proj hf a = l := by
  let l' := (B).liftQ l (by rintro _ ⟨x, rfl⟩; exact h.1 x)
  exact ⟨(T a.val).range.liftQ l' (by rintro _ ⟨z, rfl⟩; exact h.2 z), rfl⟩

-- The map to the obstruction dual induced by a functional vanishing on the product lattice;
-- injectivity for a nonzero functional.
private theorem translate (l : Dual k A) (a b : J) (hl : Vanishes hf (a * b) l) :
    ∃ F : (T a.val).ker →ₗ[k] Dual k (obstruction hf b),
      (∀ z y, F z (proj hf b y) = act hf l a z y) ∧ (l ≠ 0 → Function.Injective F) := by
  have exists_m (z : (T a.val).ker) := descend_form hf b (act hf l a z) (by
    constructor
    · intro y
      obtain ⟨x, hx⟩ := rational hf a z
      rw [act_eq, ← hx, ← map_mul]; exact hl.1 _
    · intro w
      rw [act_eq, mul_mul_mul_comm, ← map_mul]
      exact hl.2 _)
  choose m hm using exists_m
  have ee (z : (T a.val).ker) (y : A) : m z (proj hf b y) = act hf l a z y :=
    LinearMap.congr_fun (hm z) y
  let F : (T a.val).ker →ₗ[k] Dual k (obstruction hf b) :=
    { toFun := m
      map_add' := by
        intro z w; apply LinearMap.ext; intro x
        obtain ⟨y, rfl⟩ := proj_surj hf b x
        simp only [ee, LinearMap.add_apply, map_add]
      map_smul' := by
        intro c z; apply LinearMap.ext; intro x
        obtain ⟨y, rfl⟩ := proj_surj hf b x
        simp only [ee, LinearMap.smul_apply, map_smul, RingHom.id_apply] }
  refine ⟨F, ee, fun h x y e ↦ act_inj hf l h a ?_⟩
  rw [← hm, ← hm]; exact congrArg (fun g : Dual k (obstruction hf b) ↦ g ∘ₗ proj hf b) e

-- Dimension of the dual space of obstructions.
private theorem dual_dim (b : J) :
    finrank k (Dual k (obstruction hf b)) = finrank k (obstruction hf b) := by
  have : Module.Finite k (obstruction hf b) := (finite_ker_coker (H) b).2
  exact Subspace.dual_finrank_eq

variable [HasConstantGlobalSections f]

-- The index formula for a proper integral curve with constant global functions.
theorem rr (a : J) : (hZero hf a : ℤ) - finrank k (obstruction hf a) =
    deg hf a + 1 - genus f := by
  have : IsNoetherian X := {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }
  obtain ⟨e⟩ := (structureModule_index hf (IsProperCurve.topologicalKrullDim_eq_one f).le).2
  have h1 := e.finrank_eq.symm.trans (finrank_cohomology_zero_structureModule f)
  have hg := obstruction_dim hf
  unfold hZero deg obstruction
  rw [IsAdelic.toAdd_degree, LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    h1, hg]
  ring

-- The degree bound for a lattice annihilated by a nonzero functional vanishing on the diagonal.
private theorem degree_bound (a : J) (l : Dual k A) (hl : l ≠ 0) (ha : Vanishes hf a l) :
    deg hf a ≤ 2 * (genus f : ℤ) - 2 := by
  have : Module.Finite k (obstruction hf 1) := (finite_ker_coker (H) 1).2
  obtain ⟨F, -, hF⟩ := translate hf l a 1 (by rwa [mul_one])
  have h := LinearMap.finrank_le_finrank_of_injective (hF hl)
  rw [dual_dim] at h
  change hZero hf a ≤ finrank k (_ ⧸ (T 1).range) at h
  rw [obstruction_dim] at h
  have : Module.Finite k (obstruction hf a) := (finite_ker_coker (H) a).2
  obtain ⟨m, hm⟩ := descend_form hf a l ha
  have hm0 : m ≠ 0 := by intro e; rw [e, LinearMap.zero_comp] at hm; exact hl hm.symm
  have : Nontrivial (Dual k (obstruction hf a)) := ⟨m, 0, hm0⟩
  have hp := Module.finrank_pos (R := k) (M := Dual k (obstruction hf a))
  rw [dual_dim] at hp
  have := rr hf a
  omega

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open Module

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [Algebra k X.functionField] {f : X ⟶ Spec (.of k)} [IsProperCurve f]
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "A" => adeles O
local notation "J" => (adeles O)ˣ
local notation "H" => isAdelic_localRings hf
local notation "T" => adelicMap (IsAdelic.finite_notMem H)
local notation "ι" => constants (IsAdelic.finite_notMem H)

omit [IsProperCurve f] in
private theorem integral_iff (v : A) : (∃ z, integralAdele z = v) ↔ ∀ x, v.val x ∈ O x := by
  constructor
  · rintro ⟨z, rfl⟩ x; exact (z x).property
  · intro h; exact ⟨fun x ↦ ⟨_, h x⟩, rfl⟩

variable [HasConstantGlobalSections f]

private theorem pos_effective (v : J) (hv : ContainsUnit hf v)
    (x : X) (hx : v.val.val x ∉ O x) : 0 < deg hf v := by
  obtain ⟨z, hz⟩ := hv
  obtain ⟨δ, hd, he, -⟩ := principal_map hf v z hz
  let m := LinearMap.mulLeft k z
  have hne : (1 : ∀ x, O x) ∉ m.range := by
    rintro ⟨w, hw⟩
    change z * w = 1 at hw
    have h : v.val = integralAdele w := by
      have h1 : integralAdele (z * w) = integralAdele (1 : ∀ y, O y) := congrArg integralAdele hw
      rw [map_mul, hz, map_one] at h1
      exact (v⁻¹ : J).isUnit.mul_right_inj.mp (v.inv_val.trans h1.symm)
    exact hx (h.symm ▸ (show (integralAdele w).val x ∈ O x from (w x).property))
  have : Nontrivial ((_ ⧸ m.range) : Type u) := ⟨m.range.mkQ 1, 0,
    fun h ↦ hne ((Submodule.Quotient.mk_eq_zero _).mp h)⟩
  rw [← he]
  exact_mod_cast Module.finrank_pos (R := k) (M := _ ⧸ m.range)

omit [HasConstantGlobalSections f] in
omit [IsProperCurve f] in
private theorem select (v : J) (x : X) :
    ∃ w : J, w.val.val x = v.val.val x ∧ w.inv.val x = v.inv.val x ∧
      ∀ y, y ≠ x → w.val.val y = 1 ∧ w.inv.val y = 1 := by
  classical
  let t (b : A) : A := ⟨Function.update (fun _ ↦ 1) x (b.val x),
    (Set.finite_singleton x).subset fun y hy ↦ by
      by_contra h
      apply hy
      change y ≠ x at h
      simp [h]⟩
  have ht (b : A) : (t b).val x = b.val x := by simp [t]
  have hs (b : A) (y : X) (hy : y ≠ x) : (t b).val y = 1 := by simp [t, hy]
  have he : t v.val * t v.inv = 1 := by
    refine Subtype.ext (funext fun y ↦ ?_)
    change (t v.val).val y * (t v.inv).val y = 1
    by_cases h : y = x
    · subst y; rw [ht, ht]; exact congrArg (fun z : A ↦ z.val x) v.val_inv
    · rw [hs _ _ h, hs _ _ h, one_mul]
  exact ⟨⟨t v.val, t v.inv, he, (mul_comm _ _).trans he⟩, ht _, ht _, fun y h ↦
    ⟨hs _ y h, hs _ y h⟩⟩

-- Containment in a lattice of maximal degree among those annihilated by the given functional.
private theorem maximal_contains [SmoothOfRelativeDimension 1 f] (l : Dual k A) (a b : J)
    (ha : Vanishes hf a l) (hb : Vanishes hf b l)
    (hmax : ∀ c : J, Vanishes hf c l → deg hf c ≤ deg hf a) :
    ∃ z, integralAdele z = a.inv * b.val := by
  classical
  apply (integral_iff hf _).mpr
  intro x
  by_contra hx
  let v := a⁻¹ * b
  obtain ⟨w, hw, hi, hw'⟩ := select hf v x
  have hnot : w.val.val x ∉ O x := hw.symm ▸ (show v.val.val x ∉ O x from hx)
  have heff : ContainsUnit hf w := by
    apply (integral_iff hf w.inv).mpr
    intro y
    by_cases h : y = x
    · subst y
      have he : w.inv.val x = (w.val.val x)⁻¹ :=
        eq_inv_of_mul_eq_one_left (congrArg (fun z : A ↦ z.val x) w.inv_val)
      rw [he]; exact (local_val hf x _).resolve_left hnot
    · rw [(hw' y h).2]; exact one_mem _
  have hv : Vanishes hf (a * w) l := by
    refine ⟨ha.1, fun z ↦ ?_⟩
    let z₁ := Function.update z x 0
    let z₂ : ∀ y, O y := Function.update (fun _ ↦ 0) x (z x)
    have he : (a * w).val * integralAdele z =
        a.val * integralAdele z₁ + b.val * integralAdele z₂ := by
      refine Subtype.ext (funext fun y ↦ ?_)
      change a.val.val y * w.val.val y * (z y).val =
        a.val.val y * (z₁ y).val + b.val.val y * (z₂ y).val
      by_cases h : y = x
      · subst y
        have e : a.val.val x * w.val.val x = b.val.val x := by
          rw [hw]
          exact congrArg (fun t : J ↦ t.val.val x) (mul_inv_cancel_left a b)
        simp [e, z₁, z₂]
      · simp [z₁, z₂, h, (hw' y h).1]
    rw [he, map_add, ha.2, hb.2, add_zero]
  have hm := hmax _ hv
  have he : deg hf (a * w) = deg hf a + deg hf w := by simp [deg]
  have hp := pos_effective hf w heff x hnot
  omega

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open Module

universe u
variable {k : Type u} [Field k]

private theorem common_multiple {U V W : Type u} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [Module k U] [Module k V] [Module k W] [FiniteDimensional k U]
    [FiniteDimensional k V] [FiniteDimensional k W] (F : U →ₗ[k] W) (G : V →ₗ[k] W)
    (hF : Function.Injective F) (hG : Function.Injective G)
    (hd : finrank k W < finrank k U + finrank k V) :
    ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ F x = G y := by
  let L := F ∘ₗ LinearMap.fst k U V - G ∘ₗ LinearMap.snd k U V
  have hn : ¬Function.Injective L := by
    intro hin
    have h := LinearMap.finrank_le_finrank_of_injective hin
    rw [Module.finrank_prod] at h
    omega
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨x, y⟩, h, hxy⟩ := hn
  have e : F x = G y := sub_eq_zero.mp h
  refine ⟨x, y, ?_, ?_, e⟩
  · intro h
    have := hG (e.symm.trans (by rw [h, map_zero, map_zero]))
    exact hxy (Prod.ext h this)
  · intro h
    have := hF (e.trans (by rw [h, map_zero, map_zero]))
    exact hxy (Prod.ext this h)

variable {X : Scheme.{u}} [IsIntegral X]
  [Algebra k X.functionField] {f : X ⟶ Spec (.of k)} [IsProperCurve f]
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "A" => adeles O
local notation "J" => (adeles O)ˣ
local notation "H" => isAdelic_localRings hf
local notation "T" => adelicMap (IsAdelic.finite_notMem H)
local notation "ι" => constants (IsAdelic.finite_notMem H)

private theorem section_unit (a : J) (z : (T a.val).ker) (hz : z ≠ 0) :
    ∃ x : X.functionFieldˣ, (ι) x.val = a.val * integralAdele z.val := by
  obtain ⟨x, hx⟩ := rational hf a z
  refine ⟨Units.mk0 x ?_, hx⟩
  intro e
  have he : integralAdele z.val = 0 :=
    a.isUnit.mul_right_inj.mp (by rw [← hx, e, map_zero, mul_zero])
  exact hz (Subtype.ext (funext fun i ↦ Subtype.ext (congrArg (fun t : A ↦ t.val i) he)))

-- Degree in additive notation for products of ideles.
theorem deg_product (a b : J) : deg hf (a * b) = deg hf a + deg hf b := by simp [deg]

variable [HasConstantGlobalSections f]

private theorem ratio (P : Condition hf) (l m : Dual k A) (b : J)
    (hl : Vanishes hf 1 l) (hm : Vanishes hf b m) (hl0 : l ≠ 0) (hm0 : m ≠ 0) :
    ∃ x : X.functionFieldˣ, ∀ y : A, m y = l ((ι) x.val * y) := by
  let n := hZero hf 1 + 3 * genus f + (deg hf b).natAbs + 1
  let D := P.t⁻¹ ^ n
  have hD : deg hf D = n := by
    have ht : ((H).degree P.t).toAdd = -1 := deg_t hf P
    simp [D, deg, ht]
  have hi : deg hf D⁻¹ = - (n : ℤ) := by
    rw [← hD]; simp [deg]
  have hz : hZero hf D⁻¹ ≤ hZero hf 1 := by
    have hpow (i : ℕ) : hZero hf (P.t ^ i) ≤ hZero hf 1 := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ]; exact (hZero_mul hf P _).1.trans ih
    simpa [D] using hpow n
  have := (finite_ker_coker (H) D).1
  have := (finite_ker_coker (H) (b * D)).1
  have : Module.Finite k (obstruction hf D⁻¹) := (finite_ker_coker (H) D⁻¹).2
  obtain ⟨F, hF, hFinj⟩ := translate hf l D D⁻¹ (by simpa using hl)
  obtain ⟨G, hG, hGinj⟩ := translate hf m (b * D) D⁻¹ (by simpa using hm)
  have hdim : finrank k (Dual k (obstruction hf D⁻¹)) < hZero hf D + hZero hf (b * D) := by
    rw [dual_dim]
    have h1 := rr hf D
    have h2 := rr hf (b * D)
    have h3 := rr hf D⁻¹
    rw [deg_product, hD] at h2
    unfold n at *
    omega
  obtain ⟨s, t, hs, ht, e⟩ := common_multiple F G (hFinj hl0) (hGinj hm0) hdim
  obtain ⟨x, hx⟩ := section_unit hf D s hs
  obtain ⟨y, hy⟩ := section_unit hf (b * D) t ht
  refine ⟨x * y⁻¹, fun z ↦ ?_⟩
  have he := LinearMap.congr_fun e (proj hf D⁻¹ ((ι) (y⁻¹ : X.functionFieldˣ) * z))
  rw [hF, hG] at he
  change l (_ * integralAdele s.val * _) = m (_ * integralAdele t.val * _) at he
  rw [← hx, ← hy, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, Units.mul_inv, map_one,
    one_mul] at he
  exact he.symm

private theorem dual_at [SmoothOfRelativeDimension 1 f] (P : Condition hf) (l : Dual k A)
    (hl : Vanishes hf 1 l) (hl0 : l ≠ 0) (a : J) (ha : Vanishes hf a l)
    (hmax : ∀ c, Vanishes hf c l → deg hf c ≤ deg hf a) (b : J) :
    hZero hf (a / b) = finrank k (obstruction hf b) := by
  obtain ⟨F, hF, hi⟩ := translate hf l (a / b) b (by simpa using ha)
  have hsur : Function.Surjective F := by
    intro L
    by_cases hL : L = 0
    · exact ⟨0, (map_zero F).trans hL.symm⟩
    let m := L ∘ₗ proj hf b
    have hm : Vanishes hf b m := vanish_proj hf b L
    have hm0 : m ≠ 0 := by
      intro e
      apply hL
      apply LinearMap.ext
      intro z
      obtain ⟨y, rfl⟩ := proj_surj hf b z
      exact LinearMap.congr_fun e y
    obtain ⟨x, hx⟩ := ratio hf P l m b hl hm hl0 hm0
    let u : J := Units.map (ι).toMonoidHom x
    have hu : Vanishes hf (u * b) l := by
      refine ⟨hl.1, fun z ↦ ?_⟩
      rw [Units.val_mul, mul_assoc]
      exact (hx _).symm.trans (hm.2 z)
    obtain ⟨z, hz⟩ := maximal_contains hf l a (u * b) ha hu hmax
    have hz' : (a / b).val * integralAdele z = (ι) x.val := by
      rw [hz]
      change (a / b).val * (a⁻¹ * (u * b) : J).val = u.val
      rw [← Units.val_mul, show (a / b) * (a⁻¹ * (u * b)) = u by
        rw [div_eq_mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul, mul_left_comm,
          inv_mul_cancel, mul_one]]
    have hz0 : z ∈ (T (a / b).val).ker := (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, hz'.symm⟩
    refine ⟨⟨z, hz0⟩, LinearMap.ext fun y ↦ ?_⟩
    obtain ⟨w, rfl⟩ := proj_surj hf b y
    rw [hF]
    change l ((a / b).val * integralAdele z * w) = m w
    rw [hz', hx]
  exact (LinearEquiv.ofBijective F ⟨hi hl0, hsur⟩).finrank_eq.trans (dual_dim hf b)

-- A residual idele of degree `2g − 2` and its dimension formula for positive genus, with a point
-- condition on a smooth proper integral curve with constant global functions.
theorem residual [SmoothOfRelativeDimension 1 f] (P : Condition hf) (hg : 0 < genus f) :
    ∃ a : J, deg hf a = 2 * (genus f : ℤ) - 2 ∧
      ∀ b : J, hZero hf (a / b) = finrank k (obstruction hf b) := by
  have hgen : finrank k (obstruction hf 1) = genus f := obstruction_dim hf
  have : Nontrivial (Dual k (obstruction hf 1)) :=
    Module.nontrivial_of_finrank_pos (by rw [dual_dim, hgen]; exact hg)
  obtain ⟨L, hL⟩ := exists_ne (0 : Dual k (obstruction hf 1))
  let l := L ∘ₗ proj hf 1
  have hl := vanish_proj hf 1 L
  have hl0 : l ≠ 0 := by
    intro e
    apply hL
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := proj_surj hf 1 z
    exact LinearMap.congr_fun e y
  let U := 2 * (genus f : ℤ) - 2
  let dist (a : J) := (U - deg hf a).toNat
  have hne : ∃ n, ∃ a, Vanishes hf a l ∧ dist a = n := ⟨_, 1, hl, rfl⟩
  classical
  obtain ⟨a, ha, hn⟩ := Nat.find_spec hne
  have hmax (c : J) (hc : Vanishes hf c l) : deg hf c ≤ deg hf a := by
    have hle := Nat.find_min' hne (m := dist c) ⟨c, hc, rfl⟩
    have ha' : deg hf a ≤ U := degree_bound hf a l hl0 ha
    have hc' : deg hf c ≤ U := degree_bound hf c l hl0 hc
    unfold dist at hn hle
    omega
  have hdual := dual_at hf P l hl hl0 a ha hmax
  refine ⟨a, ?_, hdual⟩
  have he := hdual 1
  have he' := hdual a
  rw [div_one, hgen] at he
  rw [div_eq_mul_inv, mul_inv_cancel] at he'
  have h1 := rr hf 1
  rw [hgen, show deg hf 1 = 0 by simp [deg]] at h1
  have h2 := rr hf a
  omega

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}

-- Choice of a series inside the space of sections of a degree-`d` line bundle.
private theorem nonempty_linearSeries_of_le_finrank (f : X ⟶ Spec (.of k)) [IsProperCurve f]
    {d r : ℕ} (L : X.Modules) (hL : IsLineBundle L) (hdeg : degree f L hL = (d : ℤ))
    (hr : r + 1 ≤ Module.finrank k (cohomology f L 0)) : Nonempty (LinearSeries f d r) := by
  have hpos : 0 < Module.finrank k (cohomology f L 0) := lt_of_lt_of_le (Nat.succ_pos r) hr
  have : Module.Finite k (cohomology f L 0) := Module.finite_of_finrank_pos hpos
  let b := Module.finBasis k (cohomology f L 0)
  let v : Fin (r + 1) → cohomology f L 0 := fun i ↦ b (Fin.castLE hr i)
  have hv : LinearIndependent k v :=
    b.linearIndependent.comp _ (Fin.castLE_injective hr)
  exact ⟨⟨L, hL, hdeg, Submodule.span k (Set.range v), by
    rw [finrank_span_eq_card hv, Fintype.card_fin]⟩⟩

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open Module

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [Algebra k X.functionField] {f : X ⟶ Spec (.of k)} [IsProperCurve f]
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))
  [HasConstantGlobalSections f]

local notation "O" => localRings hf
local notation "J" => (adeles O)ˣ
local notation "H" => isAdelic_localRings hf

-- A linear series specified by the degree and nullity of an adelic map.
private def HasSeries (d r : ℕ) : Prop := ∃ a : J, deg hf a = d ∧ r + 1 ≤ hZero hf a

-- The numerical bound required for effective representatives of rank `1 ≤ r ≤ q` in the range `e ≤
-- g`, `(r + 1)² ≤ g`, with the indicated section counts.
def ShortSecant (P : Condition hf) (q : ℕ) : Prop :=
  ∀ e r : ℕ, 1 ≤ r → r ≤ q → e ≤ genus f → (r + 1) ^ 2 ≤ genus f →
    (∃ a : J, ContainsUnit hf a ∧ deg hf a = e ∧ principalRank hf a + r ≤ e) →
    (∀ a : J, ContainsUnit hf a → deg hf a = e → principalRank hf a + r ≤ e →
      principalRank hf a + r = e ∧ hZero hf (a * P.t) = r) →
    e ≤ r * (genus f - e + r) + 2 * r

private theorem zero_series (P : Condition hf) (d : ℕ) : HasSeries hf d 0 := by
  induction d with
  | zero =>
    have he := rr hf 1
    have hg : finrank k (obstruction hf 1) = genus f := obstruction_dim hf
    rw [hg, show deg hf 1 = 0 by simp [deg]] at he
    exact ⟨1, by simp [deg], by omega⟩
  | succ d ih =>
    obtain ⟨a, ha, hz⟩ := ih
    have hd : deg hf (a * P.t⁻¹) = deg hf a - deg hf P.t := by simp [deg, sub_eq_add_neg]
    have he := (hZero_mul hf P (a * P.t⁻¹)).1
    rw [inv_mul_cancel_right] at he
    rw [ha, deg_t] at hd
    exact ⟨_, by push_cast; omega, hz.trans he⟩

private theorem downward {q : ℕ} (P : Condition hf) (hs : ShortSecant hf P q)
    (d r : ℕ) (hr : 1 ≤ r) (hq : r ≤ q) (hd : d < genus f)
    (hρ : 0 ≤ brillNoetherNumber (genus f) d r) (h : HasSeries hf (d + 1) r) :
      HasSeries hf d r := by
  have hg : (r + 1) ^ 2 ≤ genus f := by
    have h₁ : (d : ℤ) < genus f := by omega
    have h₂ : ((r : ℤ) + 1) ^ 2 ≤ genus f := by
      unfold brillNoetherNumber at hρ
      nlinarith [mul_nonneg (show 0 ≤ (r : ℤ) + 1 by omega)
        (show 0 ≤ (genus f : ℤ) - d - 1 by omega)]
    exact_mod_cast h₂
  by_contra hn
  unfold HasSeries at hn
  push Not at hn
  obtain ⟨a, ha, hz⟩ := h
  obtain ⟨b, hb, hb', hb'', -⟩ := effective_representative hf a (by omega)
  have he := principalRank_formula hf b hb
  have hle := hs (d + 1) r hr hq hd hg ⟨b, hb, hb'.trans ha, by omega⟩ (by
    intro c hc hc' hc''
    have hcform := principalRank_formula hf c hc
    have hdeg : deg hf (c * P.t) = d := by
      rw [show deg hf (c * P.t) = deg hf c + deg hf P.t by simp [deg], deg_t, hc']; omega
    have hlt := hn (c * P.t) hdeg
    have hu := (hZero_mul hf P c).2
    omega)
  have hle' : (d : ℤ) + 1 ≤ r * ((genus f : ℤ) - (d + 1) + r) + 2 * r := by
    have cast : ((d + 1 : ℕ) : ℤ) ≤
        ((r * (genus f - (d + 1) + r) + 2 * r : ℕ) : ℤ) := by exact_mod_cast hle
    push_cast [Nat.cast_sub hd] at cast
    exact cast
  unfold brillNoetherNumber at hρ
  linarith

variable [SmoothOfRelativeDimension 1 f]

private theorem dual_step (P : Condition hf) (d r : ℕ)
    (hρ : 0 ≤ brillNoetherNumber (genus f) d r) (hlt : d < genus f + r)
    (h : HasSeries hf (2 * genus f - 2 - d) (genus f + r - d - 1)) : HasSeries hf d r := by
  have hr : r + 1 ≤ genus f := by
    have hu : (genus f : ℤ) - d + r ≥ 1 := by omega
    unfold brillNoetherNumber at hρ
    have := mul_le_mul_of_nonneg_left hu (show 0 ≤ (r : ℤ) + 1 by omega)
    omega
  obtain ⟨a, ha, he⟩ := residual hf P (by omega)
  obtain ⟨b, hb, hz⟩ := h
  refine ⟨a / b, ?_, ?_⟩
  · rw [show deg hf (a / b) = deg hf a - deg hf b by simp [deg, div_eq_mul_inv, sub_eq_add_neg],
      ha, hb]; omega
  · rw [he]; have := rr hf b; omega

-- Reduction to `ShortSecant` by descent and residual duality.
private theorem small_suffices {q : ℕ} (P : Condition hf) (hs : ShortSecant hf P q)
    (d r : ℕ) (hρ : 0 ≤ brillNoetherNumber (genus f) d r) (hq : r ≤ q) : HasSeries hf d r := by
  rcases Nat.eq_zero_or_pos r with h | hr
  · subst r; exact zero_series hf P d
  by_cases h : genus f + r ≤ d
  · obtain ⟨a, ha, -⟩ := zero_series hf P d
    have := rr hf a
    exact ⟨a, ha, by omega⟩
  by_cases hd : d < genus f
  · have hρ' : 0 ≤ brillNoetherNumber (genus f) (d + 1) r := by
      simp only [brillNoetherNumber, Nat.cast_add, Nat.cast_one] at hρ ⊢
      linarith [Int.natCast_nonneg r]
    exact downward hf P hs d r hr hq hd hρ (small_suffices P hs (d + 1) r hρ' hq)
  · have hu : (genus f : ℤ) - d + r ≥ 1 := by omega
    have hρ' := hρ
    unfold brillNoetherNumber at hρ'
    have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ (r : ℤ) + 1 by omega)
    have hde : ((2 * genus f - 2 - d : ℕ) : ℤ) = 2 * (genus f : ℤ) - 2 - d := by omega
    have hre : ((genus f + r - d - 1 : ℕ) : ℤ) = (genus f : ℤ) + r - d - 1 := by omega
    have hrho : 0 ≤ brillNoetherNumber (genus f) (2 * genus f - 2 - d) (genus f + r - d - 1) := by
      unfold brillNoetherNumber; rw [hde, hre]; linarith
    exact dual_step hf P d r hρ (by omega)
      (small_suffices P hs _ _ hrho (by omega))
termination_by (r, genus f - d)
decreasing_by all_goals omega

omit [HasConstantGlobalSections f] [SmoothOfRelativeDimension 1 f] in
private theorem to_linear_series (d r : ℕ) (h : HasSeries hf d r) :
    Nonempty (LinearSeries f d r) := by
  obtain ⟨a, ha, hz⟩ := h
  obtain ⟨L, hL, hd, h0⟩ := realize_idele hf a
  exact nonempty_linearSeries_of_le_finrank f L hL (hd.trans ha) (h0.symm ▸ hz)

omit [Algebra k X.functionField] [IsProperCurve f] [HasConstantGlobalSections f]
  [SmoothOfRelativeDimension 1 f] in
-- Existence from `ShortSecant` for a smooth proper integral curve over an algebraically closed
-- field and nonnegative Brill–Noether number.
theorem of_short_secant (k : Type u) [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsIntegral C.left] [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom]
    (d r : ℕ) (hρ : 0 ≤ brillNoetherNumber (genus C.hom) d r)
    (hs : ∀ [Algebra k C.left.functionField]
      (h : ∀ c : k, algebraMap k C.left.functionField c =
        C.left.germToFunctionField ⊤ (globalScalarMap C.hom c))
      (P : Condition h), ShortSecant h P r) : Nonempty (LinearSeries C.hom d r) := by
  let := ((C.left.germToFunctionField ⊤).hom.comp (globalScalarMap C.hom)).toAlgebra
  have h : ∀ c : k, algebraMap k C.left.functionField c =
      C.left.germToFunctionField ⊤ (globalScalarMap C.hom c) := fun _ ↦ rfl
  obtain ⟨P⟩ := exists_condition h
  exact to_linear_series h d r (small_suffices h P (hs h P) d r hρ le_rfl)

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open Module

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [Algebra k X.functionField] {f : X ⟶ Spec (.of k)}
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "A" => adeles O
local notation "J" => (adeles O)ˣ
local notation "K" => X.functionField

-- The rational functions satisfying all the given local lattice bounds.
def space (a : J) : Submodule k K where
  carrier := {z | ∀ x, a.inv.val x * z ∈ O x}
  zero_mem' := fun x ↦ by simp
  add_mem' := fun {z w} h g x ↦ by rw [mul_add]; exact add_mem (h x) (g x)
  smul_mem' := fun c z h x ↦ by rw [mul_smul_comm]; exact Subalgebra.smul_mem _ (h x) _

-- Denominators multiply.
theorem space_mul {a b : J} {x y : K} (hx : x ∈ space hf a) (hy : y ∈ space hf b) :
    x * y ∈ space hf (a * b) := by
  intro t
  change (b.inv.val t * a.inv.val t) * (x * y) ∈ O t
  rw [mul_comm (b.inv.val t), mul_mul_mul_comm]
  exact mul_mem (hx t) (hy t)

-- Lattice domination in local coordinates.
def Below (a b : J) : Prop := ∀ x, b.inv.val x * a.val.val x ∈ O x

-- The inverse lattice generator is reciprocal pointwise.
theorem coord_inv (a : J) (x : X) : a.inv.val x * a.val.val x = 1 :=
  congrArg (fun v : A ↦ v.val x) a.inv_val

-- Increasing the bound increases the space of sections.
theorem space_mono {a b : J} (h : Below hf a b) : space hf a ≤ space hf b := by
  intro z hz x
  have ht := mul_mem (h x) (hz x)
  rwa [mul_assoc, ← mul_assoc (a.val.val x), mul_comm (a.val.val x), coord_inv, one_mul] at ht

variable [IsProperCurve f]
local notation "H" => isAdelic_localRings hf
local notation "T" => adelicMap (IsAdelic.finite_notMem H)
local notation "ι" => constants (IsAdelic.finite_notMem H)

-- Comparison with the kernel defining `hZero`.
private def spaceEquiv (a : J) : (T a.val).ker ≃ₗ[k] space hf a := by
  let ev : (T a.val).ker →ₗ[k] K := LinearMap.mulLeft k (a.val.val (genericPoint X)) ∘ₗ
    (O (genericPoint X)).val.toLinearMap ∘ₗ LinearMap.proj _ ∘ₗ (T a.val).ker.subtype
  have he (z : (T a.val).ker) (x : X) : ev z = a.val.val x * (z.val x).val := by
    obtain ⟨g, hg⟩ := rational hf a z
    exact (congrArg (fun v : A ↦ v.val (genericPoint X)) hg).symm.trans
      (congrArg (fun v : A ↦ v.val x) hg)
  have hcoord (z : (T a.val).ker) (x : X) : a.inv.val x * ev z = (z.val x).val := by
    rw [he z x, ← mul_assoc, coord_inv, one_mul]
  let F := ev.codRestrict (space hf a) (fun z x ↦ by rw [hcoord]; exact (z.val x).property)
  apply LinearEquiv.ofBijective F
  constructor
  · intro z w e
    have h : ev z = ev w := congrArg Subtype.val e
    refine Subtype.ext (funext fun x ↦ Subtype.ext ?_)
    rw [← hcoord, ← hcoord, h]
  · rintro ⟨g, hg⟩
    let z : ∀ x, O x := fun x ↦ ⟨_, hg x⟩
    have hz : z ∈ (T a.val).ker := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨g, Subtype.ext (funext fun x ↦ ?_)⟩
      change g = a.val.val x * (a.inv.val x * g)
      rw [mul_left_comm, ← mul_assoc, coord_inv, one_mul]
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    change ev ⟨z, hz⟩ = g
    rw [he _ (genericPoint X)]
    change a.val.val _ * (a.inv.val _ * g) = g
    rw [mul_left_comm, ← mul_assoc, coord_inv, one_mul]

-- Finite-dimensionality of rational sections on a proper integral curve.
theorem finite_space (a : J) : Module.Finite k (space hf a) := by
  have := (finite_ker_coker (H) a).1
  exact Module.Finite.equiv (spaceEquiv hf a)

-- Dimension in the rational-function model.
theorem dim_space (a : J) : finrank k (space hf a) = hZero hf a :=
  (spaceEquiv hf a).finrank_eq.symm

-- Degree in additive notation for quotients of ideles.
theorem deg_quotient (a b : J) : deg hf (a / b) = deg hf a - deg hf b := by
  simp [deg, div_eq_mul_inv, sub_eq_add_neg]

variable [HasConstantGlobalSections f]

-- Degree comparison for nested lattices.
theorem deg_mono {a b : J} (h : Below hf a b) : deg hf a ≤ deg hf b := by
  let z : ∀ x, O x := fun x ↦ ⟨_, h x⟩
  have hz : integralAdele z = (b / a).inv := by
    change _ = ((b / a)⁻¹ : J).val
    rw [div_eq_mul_inv, mul_inv_rev, inv_inv]
    refine Subtype.ext (funext fun x ↦ ?_)
    exact mul_comm _ _
  obtain ⟨δ, hδ, he, -⟩ := principal_map hf (b / a) z hz
  rw [deg_quotient] at he
  omega

-- The principal idele associated to a nonzero rational function.
def principal (x : Kˣ) : J := Units.map (ι).toMonoidHom x

omit [HasConstantGlobalSections f] in
-- Degree of a diagonal idele, in additive notation.
theorem deg_principal (x : Kˣ) : deg hf (principal hf x) = 0 := by
  rw [deg, (H).degree_eq_one_of_forall_eq_mul (principal hf x)
    (fun _ ↦ 1) x (fun _ ↦ (one_mul _).symm)]
  rfl

-- Nonzero sections force nonnegative degree.
private theorem deg_nonneg {a : J} {x : K} (hx : x ∈ space hf a) (h : x ≠ 0) : 0 ≤ deg hf a :=
  (deg_principal hf (Units.mk0 x h)).symm.le.trans (deg_mono hf hx)

-- The section dimension of a negative lattice is zero.
theorem hZero_neg {a : J} (ha : deg hf a < 0) : hZero hf a = 0 := by
  have he : space hf a = ⊥ := eq_bot_iff.mpr (fun _ hx ↦ by
    rw [Submodule.mem_bot]; by_contra h; exact ha.not_ge (deg_nonneg hf hx h))
  rw [← dim_space, he, finrank_bot]

-- Section dimension above degree `2g − 2` for positive genus, given a point condition on a smooth
-- curve with constant global functions.
theorem high [SmoothOfRelativeDimension 1 f] (P : Condition hf) (hg : 0 < genus f)
    (a : J) (ha : 2 * (genus f : ℤ) - 2 < deg hf a) :
    (finrank k (space hf a) : ℤ) = deg hf a + 1 - genus f := by
  obtain ⟨c, hc, hdual⟩ := residual hf P hg
  have h0 : hZero hf (c / a) = 0 := hZero_neg hf (by rw [deg_quotient, hc]; omega)
  rw [dim_space, ← rr hf a, ← hdual, h0, Nat.cast_zero, sub_zero]

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open Module

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [Algebra k X.functionField] {f : X ⟶ Spec (.of k)}
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "A" => adeles O
local notation "J" => (adeles O)ˣ
local notation "K" => X.functionField

-- A lattice given at each point by one of the two local generators, dominating both.
structure Join (a b c : J) : Prop where
  left : Below hf a c
  right : Below hf b c
  choice : ∀ x, c.val.val x = a.val.val x ∨ c.val.val x = b.val.val x

private theorem unit_coord (a : J) (x : X) : a.inv.val x = (a.val.val x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (coord_inv hf a x)

-- A join remains a join after multiplying by any common lattice.
theorem Join.mul {a b c : J} (h : Join hf a b c) (d : J) : Join hf (a * d) (b * d) (c * d) := by
  have hmul (e : J) (he : Below hf e c) : Below hf (e * d) (c * d) := by
    intro x
    change (d.inv.val x * c.inv.val x) * (e.val.val x * d.val.val x) ∈ O x
    rw [mul_comm (d.inv.val x), mul_mul_mul_comm, coord_inv, mul_one]
    exact he x
  refine ⟨hmul a h.left, hmul b h.right, fun x ↦ ?_⟩
  exact (h.choice x).imp (fun e ↦ congrArg (· * d.val.val x) e)
    (fun e ↦ congrArg (· * d.val.val x) e)

-- A common upper bound also dominates the join.
theorem Join.below {a b c d : J} (h : Join hf a b c) (ha : Below hf a d) (hb : Below hf b d) :
    Below hf c d := by
  intro x
  rcases h.choice x with hx | hx
  · rw [hx]; exact ha x
  · rw [hx]; exact hb x

-- A section common to two lattices is bounded by the complementary lattice of their join.
theorem Join.inter {a b c : J} (h : Join hf a b c) :
    space hf a ⊓ space hf b ≤ space hf (a * b / c) := by
  intro z hz x
  change (c.val.val x * (b.inv.val x * a.inv.val x)) * z ∈ O x
  rcases h.choice x with hx | hx
  · rw [hx, mul_left_comm, mul_comm (a.val.val x), coord_inv, mul_one]
    exact hz.2 x
  · rw [hx, ← mul_assoc, mul_comm (b.val.val x), coord_inv, one_mul]
    exact hz.1 x

variable [IsProperCurve f] [SmoothOfRelativeDimension 1 f]

-- Pointwise joins for the valuation rings of a smooth proper integral curve.
theorem exists_join (a b : J) : ∃ c, Join hf a b c := by
  classical
  let p (x : X) := a.inv.val x * b.val.val x ∈ O x
  let pick (u v : A) : A := ⟨fun x ↦ if p x then u.val x else v.val x,
    ((mem_adeles.mp u.property).union (mem_adeles.mp v.property)).subset fun x hx ↦ by
      by_cases h : p x
      · exact Or.inl (by simpa only [Set.mem_ofPred_eq, ite_eq_left h] using hx)
      · exact Or.inr (by simpa only [Set.mem_ofPred_eq, ite_eq_right h] using hx)⟩
  have h1 : pick a.val b.val * pick a.inv b.inv = 1 := by
    refine Subtype.ext (funext fun x ↦ ?_)
    change (if p x then a.val.val x else b.val.val x) *
      (if p x then a.inv.val x else b.inv.val x) = 1
    split <;> rw [mul_comm, coord_inv]
  let c : J := ⟨_, _, h1, (mul_comm _ _).trans h1⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x
    change (if p x then a.inv.val x else b.inv.val x) * a.val.val x ∈ O x
    split
    · rw [coord_inv]; exact one_mem _
    · rename_i hn
      have he := (local_val hf x (a.inv.val x * b.val.val x)).resolve_left hn
      rwa [unit_coord, mul_inv_rev, inv_inv, ← unit_coord] at he
  · intro x
    change (if p x then a.inv.val x else b.inv.val x) * b.val.val x ∈ O x
    split
    · assumption
    · rw [coord_inv]; exact one_mem _
  · intro x
    exact if h : p x then Or.inl (ite_eq_left h) else Or.inr (ite_eq_right h)

variable [HasConstantGlobalSections f]

omit [SmoothOfRelativeDimension 1 f] in
-- Reverse containment for equal-degree nested lattices.
theorem below_rev {a b : J} (h : Below hf a b) (he : deg hf a = deg hf b) :
    Below hf b a := by
  let z : ∀ x, O x := fun x ↦ ⟨_, h x⟩
  have hz : integralAdele z = (b / a).inv := by
    change _ = ((b / a)⁻¹ : J).val
    rw [div_eq_mul_inv, mul_inv_rev, inv_inv]
    exact Subtype.ext (funext fun _ ↦ mul_comm _ _)
  obtain ⟨δ, hδ, hd, -⟩ := principal_map hf (b / a) z hz
  rw [deg_quotient, he, sub_self] at hd
  have h0 : finrank k (_ ⧸ (LinearMap.mulLeft k z).range) = 0 := by exact_mod_cast hd
  have := Module.finrank_zero_iff.mp h0
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.mulLeft k z).range).mp
    (Subsingleton.elim (Submodule.Quotient.mk (1 : ∀ x, O x)) 0)
  intro x
  have hx : b.inv.val x * a.val.val x * (w x).val = 1 :=
    congrArg (fun y : ∀ x, O x ↦ (y x).val) hw
  have hxy : b.inv.val x * a.val.val x * (a.inv.val x * b.val.val x) = 1 := by
    rw [mul_assoc, ← mul_assoc (a.val.val x), mul_comm (a.val.val x), coord_inv,
      one_mul, coord_inv]
  rw [← mul_left_cancel₀ (left_ne_zero_of_mul (hx ▸ one_ne_zero)) (hx.trans hxy.symm)]
  exact (w x).property

omit [SmoothOfRelativeDimension 1 f] in
-- If lattices are nested and have the same degree, their sections coincide.
theorem space_eq_of_below {a b : J} (h : Below hf a b) (he : deg hf a = deg hf b) :
    space hf a = space hf b :=
  le_antisymm (space_mono hf h) (space_mono hf (below_rev hf h he))

-- Spanning the join by the two section spaces under the high-degree hypothesis on their
-- intersection.
theorem Join.span (P : Condition hf) (hg : 0 < genus f) {a b c : J} (h : Join hf a b c)
    (hm : 2 * (genus f : ℤ) - 2 < deg hf a + deg hf b - deg hf c) :
    space hf a ⊔ space hf b = space hf c := by
  have ha := deg_mono hf h.left
  have hb := deg_mono hf h.right
  have := finite_space hf a
  have := finite_space hf b
  have := finite_space hf c
  have := finite_space hf (a * b / c)
  refine Submodule.eq_of_le_of_finrank_le (sup_le (space_mono hf h.left)
    (space_mono hf h.right)) ?_
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (space hf a) (space hf b)
  have hi := Submodule.finrank_mono (Join.inter hf h)
  have h₁ := high hf P hg a (by omega)
  have h₂ := high hf P hg b (by omega)
  have h₃ := high hf P hg c (by omega)
  have h₄ := high hf P hg (a * b / c) (by rw [deg_quotient, deg_product]; exact hm)
  rw [deg_quotient, deg_product] at h₄
  omega

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal
