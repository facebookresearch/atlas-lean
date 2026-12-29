/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineIntersection
public import MathlibExt.AlgebraicGeometry.AnalyticFunctionLimits
public import MathlibExt.AlgebraicGeometry.AnalyticPullbackSections
public import MathlibExt.AlgebraicGeometry.SphericalTwists.SectionExt

/-!
# The functions on an open subset, extended to the scheme

For an open immersion into a scheme, the functions on the image form a module on the scheme. This
file describes its sections, and the functions on the complex points attached to the sections of
its analytic pullback.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AnalyticExtension

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.AffineModuleVanishing
open MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf
open MathlibExt.AlgebraicGeometry.AnalyticPullbackSections
open MathlibExt.Algebra.Category.ModuleCat.SectionRestriction

section Scheme

variable {X Z : Scheme.{0}} (f : Z ⟶ X) [IsOpenImmersion f]

/-- The functions on the image of an open immersion, as a module on the scheme. -/
abbrev extFun : X.Modules :=
  (Scheme.Modules.pushforward f).obj ((unitModule X).restrict f)

/-- The part of an open subset in the image of `f`, abbreviated from `SectionExt.cutO`. -/
abbrev inter (V : X.Opens) : X.Opens := SectionExt.cutO f V

/-- The intersection lies in `V`, a corollary of `SectionExt.cutO_le`. -/
theorem inter_le (V : X.Opens) : inter f V ≤ V := SectionExt.cutO_le f V

/-- The intersection is the meet with the image of `f`, a corollary of `SectionExt.cutO_eq`. -/
theorem inter_eq (V : X.Opens) : inter f V = f.opensRange ⊓ V := SectionExt.cutO_eq f V

theorem inter_mono {V V' : X.Opens} (h : V' ≤ V) : inter f V' ≤ inter f V :=
  f.image_mono (f.preimage_mono h)

theorem inter_le_range (V : X.Opens) : inter f V ≤ f.opensRange := by
  rw [inter_eq]
  exact inf_le_left

variable {f} in
/-- A section of the module of functions on the image of an open immersion, as a function. -/
def fn {V : X.Opens} (a : (extFun f).val.obj (op V)) : Γ(X, inter f V) := a

/-- The section given by a function. -/
def ofFn {V : X.Opens} (a : Γ(X, inter f V)) : (extFun f).val.obj (op V) := a

variable {f}

theorem fn_ofFn {V : X.Opens} (a : Γ(X, inter f V)) : fn (ofFn f a) = a := by
  exact rfl

theorem fn_injective {V : X.Opens} {a b : (extFun f).val.obj (op V)} (h : fn a = fn b) : a = b :=
  h

theorem fn_add {V : X.Opens} (a b : (extFun f).val.obj (op V)) : fn (a + b) = fn a + fn b := by
  exact rfl

theorem fn_zero {V : X.Opens} : fn (0 : (extFun f).val.obj (op V)) = 0 := by
  exact rfl

theorem fn_sum {ι : Type*} (s : Finset ι) {V : X.Opens} (a : ι → (extFun f).val.obj (op V)) :
    fn (∑ k ∈ s, a k) = ∑ k ∈ s, fn (a k) := by
  exact rfl

theorem fn_map {V V' : X.Opens} (h : V' ≤ V) (a : (extFun f).val.obj (op V)) :
    fn ((extFun f).val.map (homOfLE h).op a) =
      X.presheaf.map (homOfLE (inter_mono f h)).op (fn a) := by
  exact rfl

theorem fn_smul {V : X.Opens} (r : Γ(X, V)) (a : (extFun f).val.obj (op V)) :
    fn ((show X.ringCatSheaf.obj.obj (op V) from r) • a) =
      X.presheaf.map (homOfLE (inter_le f V)).op r * fn a := by
  have h₁ : (f.appIso (f ⁻¹ᵁ V)).inv (f.app V r) =
      X.presheaf.map (homOfLE (inter_le f V)).op r := by
    rw [← CommRingCat.comp_apply, f.app_appIso_inv]
    rfl
  rw [← h₁]
  exact rfl

/-- Successive restrictions of regular functions compose, a corollary of
`TopCat.Presheaf.restrict_restrict` for the structure sheaf. -/
theorem map_map {U V W : X.Opens} (h : W ≤ V) (h' : V ≤ U) (a : Γ(X, U)) :
    X.presheaf.map (homOfLE h).op (X.presheaf.map (homOfLE h').op a) =
      X.presheaf.map (homOfLE (h.trans h')).op a :=
  TopCat.Presheaf.restrict_restrict (F := X.presheaf) h h' a

variable (f) in
/-- The section over an open subset given by a function on the image of the open immersion. -/
def glob (b : Γ(X, f.opensRange)) (V : X.Opens) : (extFun f).val.obj (op V) :=
  ofFn f (X.presheaf.map (homOfLE (inter_le_range f V)).op b)

theorem fn_glob (b : Γ(X, f.opensRange)) (V : X.Opens) :
    fn (glob f b V) = X.presheaf.map (homOfLE (inter_le_range f V)).op b := by
  rw [glob, fn_ofFn]

theorem map_glob (b : Γ(X, f.opensRange)) {V V' : X.Opens} (h : V' ≤ V) :
    (extFun f).val.map (homOfLE h).op (glob f b V) = glob f b V' := by
  refine fn_injective ?_
  rw [fn_map, fn_glob, fn_glob, map_map]

/-- A morphism to the module of functions on the image of an open immersion. -/
private def homToExt {F : X.Modules} (t : ∀ V : X.Opens, F.val.obj (op V) → Γ(X, inter f V))
    (h₀ : ∀ V, t V 0 = 0) (hadd : ∀ V a b, t V (a + b) = t V a + t V b)
    (hsmul : ∀ (V : X.Opens) (r : Γ(X, V)) a,
      t V ((show X.ringCatSheaf.obj.obj (op V) from r) • a) =
        X.presheaf.map (homOfLE (inter_le f V)).op r * t V a)
    (hmap : ∀ {V V' : X.Opens} (h : V' ≤ V) a, t V' (F.val.map (homOfLE h).op a) =
      X.presheaf.map (homOfLE (inter_mono f h)).op (t V a)) : F ⟶ extFun f where
  val := PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom
        { toFun a := ofFn f (t V.unop a)
          map_zero' := fn_injective (h₀ V.unop)
          map_add' a b := fn_injective (hadd V.unop a b) }
      naturality V V' i := by
        ext a
        exact fn_injective (hmap i.unop.le a) }
    fun V r a ↦ fn_injective ((hsmul V.unop r a).trans
      (fn_smul (f := f) (V := V.unop) r (ofFn f (t V.unop a))).symm)

private theorem fn_homToExt {F : X.Modules}
    (t : ∀ V : X.Opens, F.val.obj (op V) → Γ(X, inter f V)) (h₀ hadd hsmul hmap) {V : X.Opens}
    (a : F.val.obj (op V)) :
    fn ((homToExt (f := f) t h₀ hadd hsmul hmap).val.app (op V) a) = t V a := by
  exact rfl

variable (f) in
/-- Multiplication by a function on the image of the open immersion. -/
def mulExt (b : Γ(X, f.opensRange)) : extFun f ⟶ extFun f :=
  homToExt (fun V a ↦ X.presheaf.map (homOfLE (inter_le_range f V)).op b * fn a)
    (fun V ↦ by rw [fn_zero, mul_zero]) (fun V a a' ↦ by rw [fn_add, mul_add])
    (fun V r a ↦ by rw [fn_smul, mul_left_comm])
    fun {V V'} h a ↦ by rw [fn_map, map_mul, map_map]

theorem fn_mulExt (b : Γ(X, f.opensRange)) {V : X.Opens} (a : (extFun f).val.obj (op V)) :
    fn ((mulExt f b).val.app (op V) a) =
      X.presheaf.map (homOfLE (inter_le_range f V)).op b * fn a :=
  fn_homToExt _ _ _ _ _ a

theorem mulExt_glob (b b' : Γ(X, f.opensRange)) (V : X.Opens) :
    (mulExt f b).val.app (op V) (glob f b' V) = glob f (b * b') V := by
  refine fn_injective ?_
  rw [fn_mulExt, fn_glob, fn_glob, map_mul]

variable (f) in
/-- The morphism from the structure sheaf given by a function on the image of the open
immersion. -/
def unitTo (b : Γ(X, f.opensRange)) : unitModule X ⟶ extFun f :=
  homToExt (fun V (r : Γ(X, V)) ↦ X.presheaf.map (homOfLE (inter_le f V)).op r *
      X.presheaf.map (homOfLE (inter_le_range f V)).op b)
    (fun V ↦ by
      change X.presheaf.map _ (0 : Γ(X, V)) * _ = 0
      rw [map_zero, zero_mul])
    (fun V (r r' : Γ(X, V)) ↦ by
      change X.presheaf.map _ (r + r') * _ = _
      rw [map_add, add_mul])
    (fun V r (r' : Γ(X, V)) ↦ by
      change X.presheaf.map _ (r * r') * _ = _
      rw [map_mul, mul_assoc])
    fun {V V'} h (r : Γ(X, V)) ↦ by
      change X.presheaf.map _ (X.presheaf.map (homOfLE h).op r) * _ = _
      rw [map_mul, map_map, map_map, map_map]

theorem fn_unitTo (b : Γ(X, f.opensRange)) {V : X.Opens} (r : Γ(X, V)) :
    fn ((unitTo f b).val.app (op V) r) = X.presheaf.map (homOfLE (inter_le f V)).op r *
      X.presheaf.map (homOfLE (inter_le_range f V)).op b :=
  fn_homToExt (F := unitModule X) _ _ _ _ _ r

theorem unitTo_app (b : Γ(X, f.opensRange)) {V : X.Opens} (r : Γ(X, V)) :
    (unitTo f b).val.app (op V) r = (show X.ringCatSheaf.obj.obj (op V) from r) • glob f b V := by
  refine fn_injective ?_
  rw [fn_unitTo, fn_smul, fn_glob]

theorem unitTo_app_one (b : Γ(X, f.opensRange)) (V : X.Opens) :
    (unitTo f b).val.app (op V) (1 : Γ(X, V)) = glob f b V := by
  refine fn_injective ?_
  rw [fn_unitTo, fn_glob, map_one, one_mul]

/-- Over an affine open subset, the functions on the image are combinations of functions on the
whole image. -/
theorem exists_eq_sum_smul_glob {R : CommRingCat.{0}} (i : X ⟶ Spec R) [IsSeparated i]
    (hf : IsAffineOpen f.opensRange) {V : X.Opens} (hV : IsAffineOpen V)
    (a : (extFun f).val.obj (op V)) : ∃ S : Finset (Γ(X, f.opensRange) × Γ(X, V)),
      a = ∑ k ∈ S, (show X.ringCatSheaf.obj.obj (op V) from k.2) • glob f k.1 V := by
  have h₁ : f.opensRange ⊓ V ≤ inter f V := (inter_eq f V).ge
  have h₂ : inter f V ≤ f.opensRange ⊓ V := (inter_eq f V).le
  obtain ⟨S, hS⟩ := AffineIntersection.exists_eq_sum_mul i hf hV
    (X.presheaf.map (homOfLE h₁).op (fn a))
  refine ⟨S, fn_injective ?_⟩
  have h₃ := congrArg (X.presheaf.map (homOfLE h₂).op) hS
  rw [map_map, map_sum] at h₃
  have h₄ : X.presheaf.map (homOfLE (h₂.trans h₁)).op (fn a) = fn a := by
    have h₅ : (homOfLE (h₂.trans h₁)).op = 𝟙 (op (inter f V)) := rfl
    rw [h₅, X.presheaf.map_id]
    rfl
  rw [h₄] at h₃
  rw [h₃, fn_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_map, map_map, fn_smul, fn_glob, mul_comm]

/-- If an ideal of functions on an affine open subset has no common zero in the image of the open
immersion, then its elements generate the unit ideal there. -/
theorem exists_sum_eq_one {R : CommRingCat.{0}} (i : X ⟶ Spec R) [IsSeparated i]
    (hf : IsAffineOpen f.opensRange) {V : X.Opens} (hV : IsAffineOpen V) (K : Ideal Γ(X, V))
    (hK : ∀ x ∈ f.opensRange ⊓ V, ∃ r ∈ K, x ∈ X.basicOpen r) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → Γ(X, V)) (b : ι → Γ(X, f.opensRange)), (∀ k, r k ∈ K) ∧
      ∀ b' : Γ(X, f.opensRange), ∑ k, (show X.ringCatSheaf.obj.obj (op V) from r k) •
        glob f (b k * b') V = glob f b' V := by
  have : X.IsSeparated := AffineIntersection.isSeparated_of_isSeparated i
  let U : X.Opens := f.opensRange ⊓ V
  have hU : IsAffineOpen U := hf.inf hV
  let ρ : Γ(X, V) → Γ(X, U) := X.presheaf.map (homOfLE (inf_le_right : U ≤ V)).op
  let σ : Γ(X, f.opensRange) → Γ(X, U) :=
    X.presheaf.map (homOfLE (inf_le_left : U ≤ f.opensRange)).op
  have hρ (r r' : Γ(X, V)) : ρ (r * r') = ρ r * ρ r' := map_mul _ _ _
  have hσ (b b' : Γ(X, f.opensRange)) : σ (b * b') = σ b * σ b' := map_mul _ _ _
  have h₁ : Ideal.span (ρ '' K) = ⊤ := by
    refine hU.self_le_iSup_basicOpen_iff.1 fun x hx ↦ ?_
    obtain ⟨r, hr, hxr⟩ := hK x hx
    refine Opens.mem_iSup.2 ⟨⟨ρ r, r, hr, rfl⟩, ?_⟩
    change x ∈ X.basicOpen (X.presheaf.map (homOfLE (inf_le_right : U ≤ V)).op r)
    rw [Scheme.basicOpen_res]
    exact ⟨hx, hxr⟩
  -- The unit is a sum of products.
  have h₂ : ∀ y ∈ Ideal.span (ρ '' K), ∃ (ι : Type) (_ : Fintype ι) (r : ι → Γ(X, V))
      (b : ι → Γ(X, f.opensRange)), (∀ k, r k ∈ K) ∧ y = ∑ k, ρ (r k) * σ (b k) := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ ↦ ∃ (ι : Type) (_ : Fintype ι)
      (r : ι → Γ(X, V)) (b : ι → Γ(X, f.opensRange)), (∀ k, r k ∈ K) ∧
        y = ∑ k, ρ (r k) * σ (b k)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨r, hr, rfl⟩
      refine ⟨Unit, inferInstance, fun _ ↦ r, fun _ ↦ 1, fun _ ↦ hr, ?_⟩
      have h₃ : σ 1 = 1 := map_one _
      rw [Finset.univ_unique, Finset.sum_singleton, h₃, mul_one]
    · exact ⟨Empty, inferInstance, fun k ↦ k.elim, fun k ↦ k.elim, fun k ↦ k.elim, by simp⟩
    · rintro y y' - - ⟨ι, _, r, b, hr, rfl⟩ ⟨ι', _, r', b', hr', rfl⟩
      refine ⟨ι ⊕ ι', inferInstance, Sum.elim r r', Sum.elim b b', ?_, ?_⟩
      · rintro (k | k)
        · exact hr k
        · exact hr' k
      · rw [Fintype.sum_sum_type]
        rfl
    · rintro x y - ⟨ι, _, r, b, hr, rfl⟩
      obtain ⟨S, hS⟩ := AffineIntersection.exists_eq_sum_mul i hf hV x
      refine ⟨ι × S, inferInstance, fun k ↦ k.2.1.2 * r k.1, fun k ↦ k.2.1.1 * b k.1,
        fun k ↦ K.mul_mem_left _ (hr k.1), ?_⟩
      rw [Fintype.sum_prod_type, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h₃ : x = ∑ l : S, σ l.1.1 * ρ l.1.2 := by
        rw [hS, ← Finset.sum_coe_sort]
      rw [h₃, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hρ, hσ]
      ring
  obtain ⟨ι, _, r, b, hr, h₃⟩ := h₂ 1 (by rw [h₁]; trivial)
  refine ⟨ι, inferInstance, r, b, hr, fun b' ↦ fn_injective ?_⟩
  have h₄ : inter f V ≤ U := (inter_eq f V).le
  have h₅ := congrArg (X.presheaf.map (homOfLE h₄).op) h₃
  rw [map_one, map_sum] at h₅
  rw [fn_sum, fn_glob]
  refine Eq.trans ?_ (one_mul _)
  rw [h₅, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fn_smul, fn_glob, map_mul, map_mul, ← mul_assoc]
  congr 2
  · exact (map_map h₄ inf_le_right (r k)).symm
  · exact (map_map h₄ inf_le_left (b k)).symm

/-- Multiplied by a power of a function on an affine open subset that vanishes outside the image of
the open immersion, every function on the image extends to the affine open subset. -/
theorem exists_pow_smul_glob {R : CommRingCat.{0}} (i : X ⟶ Spec R) [IsSeparated i]
    (hf : IsAffineOpen f.opensRange) {V : X.Opens} (hV : IsAffineOpen V) (r : Γ(X, V))
    (hr : X.basicOpen r ≤ f.opensRange) (b : Γ(X, f.opensRange)) : ∃ (n : ℕ) (a : Γ(X, V)),
      (show X.ringCatSheaf.obj.obj (op V) from r ^ n) • glob f b V =
        (show X.ringCatSheaf.obj.obj (op V) from a) • glob f 1 V := by
  have : X.IsSeparated := AffineIntersection.isSeparated_of_isSeparated i
  have hU : IsAffineOpen (inter f V) := by
    rw [inter_eq]
    exact hf.inf hV
  obtain ⟨m, y, hy⟩ := exists_eq_pow_mul_of_isAffineOpen X V hV r
    (X.presheaf.map (homOfLE hr).op b)
  let ρ : Γ(X, V) → Γ(X, inter f V) := X.presheaf.map (homOfLE (inter_le f V)).op
  let β : Γ(X, inter f V) := X.presheaf.map (homOfLE (inter_le_range f V)).op b
  have hle : X.basicOpen (ρ r) ≤ X.basicOpen r := by
    change X.basicOpen (X.presheaf.map (homOfLE (inter_le f V)).op r) ≤ _
    rw [Scheme.basicOpen_res]
    exact inf_le_right
  have h₁ := congrArg (X.presheaf.map (homOfLE hle).op) hy
  have h₂ : X.presheaf.map (homOfLE (X.basicOpen_le (ρ r))).op (ρ r ^ m * β - ρ y) = 0 := by
    have h₃ : X.presheaf.map (homOfLE hle).op (X.presheaf.map (homOfLE (X.basicOpen_le r)).op y) =
        X.presheaf.map (homOfLE hle).op (X.presheaf.map (homOfLE (X.basicOpen_le r)).op r ^ m *
          X.presheaf.map (homOfLE hr).op b) := h₁
    rw [map_mul, map_pow, map_map, map_map, map_map] at h₃
    rw [map_sub, map_mul, map_pow]
    change X.presheaf.map (homOfLE (X.basicOpen_le (ρ r))).op
        (X.presheaf.map (homOfLE (inter_le f V)).op r) ^ m *
      X.presheaf.map (homOfLE (X.basicOpen_le (ρ r))).op
        (X.presheaf.map (homOfLE (inter_le_range f V)).op b) -
      X.presheaf.map (homOfLE (X.basicOpen_le (ρ r))).op
        (X.presheaf.map (homOfLE (inter_le f V)).op y) = 0
    rw [map_map, map_map, map_map, h₃, sub_self]
  obtain ⟨k, hk⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen X hU _ _ h₂
  refine ⟨k + m, r ^ k * y, fn_injective ?_⟩
  rw [fn_smul, fn_smul, fn_glob, fn_glob, map_one, mul_one, map_mul, map_pow, map_pow]
  change ρ r ^ (k + m) * β = ρ r ^ k * ρ y
  rw [mul_sub, sub_eq_zero] at hk
  rw [pow_add, mul_assoc, hk]

/-- Denominators on a basic open subset of an affine open subset come, up to a power of the
equation, from denominators on the affine open subset. -/
theorem exists_denominator {R : CommRingCat.{0}} (i : X ⟶ Spec R) [IsSeparated i]
    (hf : IsAffineOpen f.opensRange) {V : X.Opens} (hV : IsAffineOpen V) (g : Γ(X, V))
    {V' : X.Opens} (hg : X.basicOpen g ≤ V') (b : Γ(X, f.opensRange)) (r s : Γ(X, V'))
    (hrs : (show X.ringCatSheaf.obj.obj (op V') from r) • glob f b V' =
      (show X.ringCatSheaf.obj.obj (op V') from s) • glob f 1 V') :
    ∃ (n : ℕ) (r₁ s₁ : Γ(X, V)), (show X.ringCatSheaf.obj.obj (op V) from r₁) • glob f b V =
        (show X.ringCatSheaf.obj.obj (op V) from s₁) • glob f 1 V ∧
      X.presheaf.map (homOfLE (X.basicOpen_le g)).op r₁ =
        X.presheaf.map (homOfLE (X.basicOpen_le g)).op g ^ n *
          X.presheaf.map (homOfLE hg).op r := by
  have : X.IsSeparated := AffineIntersection.isSeparated_of_isSeparated i
  have hU : IsAffineOpen (inter f V) := by
    rw [inter_eq]
    exact hf.inf hV
  let τ : Γ(X, V) → Γ(X, X.basicOpen g) := X.presheaf.map (homOfLE (X.basicOpen_le g)).op
  let τ' : Γ(X, V') → Γ(X, X.basicOpen g) := X.presheaf.map (homOfLE hg).op
  have hτ (a a' : Γ(X, V)) : τ (a * a') = τ a * τ a' := map_mul _ _ _
  have hτp (a : Γ(X, V)) (n : ℕ) : τ (a ^ n) = τ a ^ n := map_pow _ _ _
  obtain ⟨n₁, y₁, hy₁⟩ := exists_eq_pow_mul_of_isAffineOpen X V hV g (τ' r)
  obtain ⟨n₂, y₂, hy₂⟩ := exists_eq_pow_mul_of_isAffineOpen X V hV g (τ' s)
  have h₁ : τ (g ^ n₂ * y₁) = τ g ^ (n₁ + n₂) * τ' r := by
    have h₀ : τ y₁ = τ g ^ n₁ * τ' r := hy₁
    rw [hτ, hτp, h₀, pow_add]
    ring
  have h₂ : τ (g ^ n₁ * y₂) = τ g ^ (n₁ + n₂) * τ' s := by
    have h₀ : τ y₂ = τ g ^ n₂ * τ' s := hy₂
    rw [hτ, hτp, h₀, pow_add]
    ring
  generalize g ^ n₂ * y₁ = r₂ at h₁
  generalize g ^ n₁ * y₂ = s₂ at h₂
  -- The relation holds on the basic open subset.
  let ρ : Γ(X, V) → Γ(X, inter f V) := X.presheaf.map (homOfLE (inter_le f V)).op
  let β : Γ(X, inter f V) := X.presheaf.map (homOfLE (inter_le_range f V)).op b
  let U₀ : X.Opens := X.basicOpen (ρ g)
  have hle : U₀ ≤ X.basicOpen g := by
    change X.basicOpen (X.presheaf.map (homOfLE (inter_le f V)).op g) ≤ _
    rw [Scheme.basicOpen_res]
    exact inf_le_right
  have hle' : U₀ ≤ inter f V := X.basicOpen_le _
  have hU₀ : U₀ ≤ inter f V' := by
    rw [inter_eq]
    exact le_inf (hle'.trans (inter_le_range f V)) (hle.trans hg)
  have h₃ : X.presheaf.map (homOfLE hle').op (ρ r₂ * β - ρ s₂) = 0 := by
    have h₄ := congrArg (X.presheaf.map (homOfLE hU₀).op) (congrArg fn hrs)
    rw [fn_smul, fn_smul, fn_glob, fn_glob, map_one, mul_one, map_mul, map_map, map_map,
      map_map] at h₄
    have h₅ := congrArg (X.presheaf.map (homOfLE hle).op) h₁
    have h₆ := congrArg (X.presheaf.map (homOfLE hle).op) h₂
    have h₇ : X.presheaf.map (homOfLE hle').op (ρ r₂) =
        X.presheaf.map (homOfLE hle).op (τ r₂) :=
      (map_map _ _ _).trans (map_map _ _ _).symm
    have h₈ : X.presheaf.map (homOfLE hle').op (ρ s₂) =
        X.presheaf.map (homOfLE hle).op (τ s₂) :=
      (map_map _ _ _).trans (map_map _ _ _).symm
    have h₉ : X.presheaf.map (homOfLE hle').op β =
        X.presheaf.map (homOfLE (hle'.trans (inter_le_range f V))).op b := map_map _ _ _
    have h₁₀ (a : Γ(X, V')) : X.presheaf.map (homOfLE hle).op (τ' a) =
        X.presheaf.map (homOfLE (hle.trans hg)).op a := map_map _ _ _
    rw [map_sub, map_mul, h₇, h₈, h₅, h₆, h₉, map_mul, map_mul, h₁₀, h₁₀, mul_assoc, h₄, sub_self]
  obtain ⟨k, hk⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen X hU _ _ h₃
  refine ⟨k + (n₁ + n₂), g ^ k * r₂, g ^ k * s₂, fn_injective ?_, ?_⟩
  · rw [fn_smul, fn_smul, fn_glob, fn_glob, map_one, mul_one, map_mul, map_mul, map_pow]
    change ρ g ^ k * ρ r₂ * β = ρ g ^ k * ρ s₂
    rw [mul_sub, sub_eq_zero] at hk
    rw [mul_assoc, hk]
  · change τ (g ^ k * r₂) = τ g ^ (k + (n₁ + n₂)) * τ' r
    rw [hτ, hτp, h₁, pow_add _ k, mul_assoc]

end Scheme

end MathlibExt.AlgebraicGeometry.AnalyticExtension
