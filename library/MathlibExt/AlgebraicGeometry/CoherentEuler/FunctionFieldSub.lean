/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.MayerVietoris
public import MathlibExt.AlgebraicGeometry.RationalFunctionModules
public import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Subsheaves of the constant sheaf of the function field

Let `X` be an integral scheme. A `RatSheaf X` is a subsheaf of modules of the constant sheaf of the
function field of `X`, given by its stalks. For such an `N`, `N.sheaf` is the sheaf of modules and
`N.sec U` is the intersection of the stalks of `N` at the points of `U`, a subgroup of the function
field. If `U` is nonempty, `N.sec U` is identified with the group of sections of `N.sheaf` over `U`.
If `U` is empty, `N.sec U` is by convention the whole function field, while the group of sections is
zero. `N.stab` is the ring of the elements of the function field that multiply `N` into itself, and
`N.QC` is the quasi-coherence condition on the groups `N.sec U`.

* `RatSheaf.QC.isQC`: the condition `N.QC` implies that `N.sheaf` is quasi-coherent.
* `RatSheaf.seq_shortExact`: if `N₀` and `N₁` are contained in `N₂` and generate it, the sequence
  `0 ⟶ N₀ ⊓ N₁ ⟶ N₀ ⊕ N₁ ⟶ N₂ ⟶ 0` is exact.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

variable {X : Scheme.{u}} [IsIntegral X]

/-- The generic point of an integral scheme lies in every open subset that contains a point: this is
`RationalFunctionModules.genericPoint_mem`. -/
theorem genericPoint_mem {U : X.Opens} {x : X} (hx : x ∈ U) : genericPoint X ∈ U :=
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  RationalFunctionModules.genericPoint_mem U

-- The value of a function in the function field.
def ev (U : X.Opens) (h : genericPoint X ∈ U) : Γ(X, U) →+* X.functionField :=
  (X.presheaf.germ U (genericPoint X) h).hom

/-- Restricting a function does not change its value in the function field: this is
`TopCat.Presheaf.germ_res_apply` at the generic point. -/
theorem ev_ro {V U : X.Opens} (h : V ≤ U) (hV : genericPoint X ∈ V) (a : Γ(X, U)) :
    ev V hV (ro h a) = ev U (h hV) a :=
  X.presheaf.germ_res_apply (homOfLE h) (genericPoint X) hV a

/-- A function on a nonempty open subset of an integral scheme is determined by its value in the
function field: this is `AlgebraicGeometry.germ_injective_of_isIntegral` at the generic point. -/
theorem ev_injective (U : X.Opens) (h : genericPoint X ∈ U) : Function.Injective (ev U h) :=
  germ_injective_of_isIntegral X _ h

-- A subsheaf of the constant sheaf of the function field, given by its stalks.
structure RatSheaf (X : Scheme.{u}) [IsIntegral X] where
  -- The stalks.
  st : X → AddSubgroup X.functionField
  smul_mem : ∀ {U : X.Opens} {x : X} (hx : x ∈ U) (a : Γ(X, U)) {s : X.functionField},
    s ∈ st x → ev U (genericPoint_mem hx) a * s ∈ st x
  isOpen : ∀ {x : X} {s : X.functionField}, s ∈ st x → ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, s ∈ st y

namespace RatSheaf

variable (N : RatSheaf X)

-- The sections over `U`: constant functions with values in the stalks.
def secs (U : X.Opens) : AddSubgroup (U → X.functionField) where
  carrier := {s | (∀ x y : U, s x = s y) ∧ ∀ x : U, s x ∈ N.st x.1}
  add_mem' ha hb := ⟨fun x y ↦ by rw [Pi.add_apply, Pi.add_apply, ha.1 x y, hb.1 x y],
    fun x ↦ add_mem (ha.2 x) (hb.2 x)⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun x ↦ zero_mem _⟩
  neg_mem' ha := ⟨fun x y ↦ by rw [Pi.neg_apply, Pi.neg_apply, ha.1 x y], fun x ↦ neg_mem (ha.2 x)⟩

instance instModuleSecs (U : X.Opens) : Module Γ(X, U) (N.secs U) where
  smul a s := ⟨fun x ↦ ev U (genericPoint_mem x.2) a * s.1 x,
    fun x y ↦ congrArg (ev U (genericPoint_mem x.2) a * ·) (s.2.1 x y),
    fun x ↦ N.smul_mem x.2 a (s.2.2 x)⟩
  one_smul s := Subtype.ext (funext fun x ↦ by
    change ev U _ 1 * s.1 x = _
    rw [map_one, one_mul])
  mul_smul a b s := Subtype.ext (funext fun x ↦ by
    change ev U _ (a * b) * s.1 x = ev U _ a * (ev U _ b * s.1 x)
    rw [map_mul, mul_assoc])
  smul_zero a := Subtype.ext (funext fun x ↦ mul_zero _)
  smul_add a s t := Subtype.ext (funext fun x ↦ mul_add _ _ _)
  add_smul a b s := Subtype.ext (funext fun x ↦ by
    change ev U _ (a + b) * s.1 x = ev U _ a * s.1 x + ev U _ b * s.1 x
    rw [map_add, add_mul])
  zero_smul s := Subtype.ext (funext fun x ↦ by
    change ev U _ 0 * s.1 x = 0
    rw [map_zero, zero_mul])

-- Restriction.
def res {V U : X.Opens} (h : V ≤ U) : N.secs U →+ N.secs V where
  toFun s := ⟨fun x ↦ s.1 ⟨x.1, h x.2⟩, fun _ _ ↦ s.2.1 _ _, fun x ↦ s.2.2 ⟨x.1, h x.2⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

-- The presheaf of sections.
def psh : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (N.secs U.unop)
  map f := AddCommGrpCat.ofHom (N.res (leOfHom f.unop))

theorem isSheaf_psh : TopCat.Presheaf.IsSheaf N.psh := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have hval (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      (sf i).1 ⟨x, hi⟩ = (sf j).1 ⟨x, hj⟩ :=
    congrArg (fun s : N.secs (U i ⊓ U j) ↦ s.1 ⟨x, hi, hj⟩) (hsf i j)
  have hU (x : (iSup U : Opens X)) : ∃ i, x.1 ∈ U i := Opens.mem_iSup.1 x.2
  choose i hi using hU
  let s : N.secs (iSup U) := ⟨fun x ↦ (sf (i x)).1 ⟨x.1, hi x⟩, fun x y ↦
      ((sf (i x)).2.1 ⟨x.1, hi x⟩ ⟨genericPoint X, genericPoint_mem (hi x)⟩).trans
        ((hval (i x) (i y) _ (genericPoint_mem (hi x)) (genericPoint_mem (hi y))).trans
          ((sf (i y)).2.1 ⟨genericPoint X, genericPoint_mem (hi y)⟩ ⟨y.1, hi y⟩)),
      fun x ↦ (sf (i x)).2.2 ⟨x.1, hi x⟩⟩
  refine ⟨s, fun j ↦ ?_, fun t ht ↦ ?_⟩
  · exact Subtype.ext (funext fun x ↦ hval _ _ _ _ _)
  · refine Subtype.ext (funext fun x ↦ ?_)
    exact congrArg (fun r : N.secs (U (i x)) ↦ r.1 ⟨x.1, hi x⟩) (ht (i x))

instance instModulePsh (U : (Opens X)ᵒᵖ) : Module (X.ringCatSheaf.obj.obj U) (N.psh.obj U) :=
  inferInstanceAs (Module Γ(X, U.unop) (N.secs U.unop))

-- The sheaf of modules with given stalks in the function field.
def sheaf : X.Modules where
  val := PresheafOfModules.ofPresheaf (R := X.ringCatSheaf.obj) N.psh fun {U V} f r m ↦ by
    refine Subtype.ext (funext fun x ↦ ?_)
    exact congrArg (· * m.1 ⟨x.1, leOfHom f.unop x.2⟩)
      (ev_ro (leOfHom f.unop) (genericPoint_mem x.2) r).symm
  isSheaf := N.isSheaf_psh

-- Sections over `U` as elements of the function field.
def val {U : X.Opens} (hU : genericPoint X ∈ U) : Γ(N.sheaf, U) →+ X.functionField where
  toFun s := (show N.secs U from s).1 ⟨_, hU⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem val_injective {U : X.Opens} (hU : genericPoint X ∈ U) :
    Function.Injective (N.val hU) := fun s t h ↦
  Subtype.ext (funext fun x ↦ by
    rw [(show N.secs U from s).2.1 x ⟨_, hU⟩, (show N.secs U from t).2.1 x ⟨_, hU⟩]
    exact h)

theorem val_mem {U : X.Opens} (hU : genericPoint X ∈ U) (s : Γ(N.sheaf, U)) {x : X}
    (hx : x ∈ U) : N.val hU s ∈ N.st x := by
  have := (show N.secs U from s).2.2 ⟨x, hx⟩
  rwa [(show N.secs U from s).2.1 ⟨x, hx⟩ ⟨_, hU⟩] at this

-- The intersection of the stalks at the points of `U`. If `U` is nonempty, these are the values of
-- the sections over `U`. If `U` is empty, this is the whole function field.
def sec (N : RatSheaf X) (U : X.Opens) : AddSubgroup X.functionField where
  carrier := {s | ∀ x ∈ U, s ∈ N.st x}
  add_mem' ha hb x hx := add_mem (ha x hx) (hb x hx)
  zero_mem' _ _ := zero_mem _
  neg_mem' ha x hx := neg_mem (ha x hx)

-- The section with a given value.
def mk' {U : X.Opens} (s : X.functionField) (hs : s ∈ N.sec U) : Γ(N.sheaf, U) :=
  show N.secs U from ⟨fun _ ↦ s, fun _ _ ↦ rfl, fun x ↦ hs x x.2⟩

theorem val_mk' {U : X.Opens} (hU : genericPoint X ∈ U) (s : X.functionField)
    (hs : s ∈ N.sec U) : N.val hU (N.mk' s hs) = s := rfl

theorem val_smul {U : X.Opens} (hU : genericPoint X ∈ U) (a : Γ(X, U)) (s : Γ(N.sheaf, U)) :
    N.val hU (a • s) = ev U hU a * N.val hU s := rfl

theorem val_rs {V U : X.Opens} (h : V ≤ U) (hV : genericPoint X ∈ V) (s : Γ(N.sheaf, U)) :
    N.val hV (rs N.sheaf h s) = N.val (h hV) s := rfl

theorem subsingleton_of_notMem {U : X.Opens} (hU : genericPoint X ∉ U) :
    Subsingleton Γ(N.sheaf, U) := by
  have : U = ⊥ := by
    ext x
    simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    exact fun hx ↦ hU (genericPoint_mem hx)
  subst this
  exact subsingleton_sections_bot _

variable {N} {N' : RatSheaf X}

-- Multiplication by an element of the function field, as a morphism.
def mulHom (c : X.functionField) (h : ∀ x, ∀ s ∈ N.st x, c * s ∈ N'.st x) : N.sheaf ⟶ N'.sheaf :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun := fun s : N.secs U.unop ↦
            (⟨fun x ↦ c * s.1 x, fun x y ↦ congrArg (c * ·) (s.2.1 x y),
            fun x ↦ h x _ (s.2.2 x)⟩ : N'.secs U.unop)
          map_zero' := Subtype.ext (funext fun _ ↦ mul_zero _)
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ mul_add _ _ _) }
      naturality _ _ _ := rfl }
    fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ mul_left_comm _ _ _)⟩

theorem val_mulHom (c : X.functionField) (h : ∀ x, ∀ s ∈ N.st x, c * s ∈ N'.st x)
    {U : X.Opens} (hU : genericPoint X ∈ U) (s : Γ(N.sheaf, U)) :
    N'.val hU ((mulHom c h).app U s) = c * N.val hU s := rfl

theorem hom_ext' {F : X.Modules} {φ ψ : F ⟶ N.sheaf}
    (h : ∀ (U : X.Opens) (hU : genericPoint X ∈ U) (s : Γ(F, U)),
      N.val hU (φ.app U s) = N.val hU (ψ.app U s)) : φ = ψ := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  by_cases hU : genericPoint X ∈ U
  · exact N.val_injective hU (h U hU s)
  · have := N.subsingleton_of_notMem hU
    exact Subsingleton.elim _ _

instance instPartialOrder : PartialOrder (RatSheaf X) where
  le N N' := ∀ x, N.st x ≤ N'.st x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' x := (h x).trans (h' x)
  le_antisymm N N' h h' := by
    obtain ⟨st, _, _⟩ := N
    obtain ⟨st', _, _⟩ := N'
    have : st = st' := funext fun x ↦ le_antisymm (h x) (h' x)
    subst this
    rfl

theorem mulHom_comp {N'' : RatSheaf X} (c d : X.functionField)
    (h : ∀ x, ∀ s ∈ N.st x, c * s ∈ N'.st x) (h' : ∀ x, ∀ s ∈ N'.st x, d * s ∈ N''.st x)
    (h'' : ∀ x, ∀ s ∈ N.st x, (c * d) * s ∈ N''.st x) :
    mulHom c h ≫ mulHom d h' = mulHom (c * d) h'' :=
  hom_ext' fun U hU s ↦ (congrArg (d * ·) (val_mulHom c h hU s)).trans (by
    rw [val_mulHom, ← mul_assoc, mul_comm d c])

private theorem mulHom_one (h : ∀ x, ∀ s ∈ N.st x, 1 * s ∈ N.st x) : mulHom 1 h = 𝟙 N.sheaf :=
  hom_ext' fun _ _ _ ↦ one_mul _

private theorem mulHom_zero (h : ∀ x, ∀ s ∈ N.st x, 0 * s ∈ N'.st x) :
    mulHom 0 h = (0 : N.sheaf ⟶ N'.sheaf) :=
  hom_ext' fun _ hU s ↦ (val_mulHom _ _ hU s).trans ((zero_mul _).trans (map_zero _).symm)

private theorem mulHom_add (c d : X.functionField) (h : ∀ x, ∀ s ∈ N.st x, c * s ∈ N'.st x)
    (h' : ∀ x, ∀ s ∈ N.st x, d * s ∈ N'.st x)
    (h'' : ∀ x, ∀ s ∈ N.st x, (c + d) * s ∈ N'.st x) :
    mulHom (c + d) h'' = mulHom c h + mulHom d h' :=
  hom_ext' fun U hU s ↦ (add_mul c d (N.val hU s)).trans
    (map_add (N'.val hU) ((mulHom c h).app U s) ((mulHom d h').app U s)).symm

private theorem mono_mulHom (c : X.functionField) (hc : c ≠ 0)
    (h : ∀ x, ∀ s ∈ N.st x, c * s ∈ N'.st x) : Mono (mulHom c h) := by
  refine ⟨fun φ ψ e ↦ hom_ext' fun U hU s ↦ ?_⟩
  have := congrArg (fun θ ↦ N'.val hU (Scheme.Modules.Hom.app θ U s)) e
  exact mul_left_cancel₀ hc this

-- The inclusion of subsheaves.
def incl (h : N ≤ N') : N.sheaf ⟶ N'.sheaf :=
  mulHom 1 fun x s hs ↦ by rw [one_mul]; exact h x hs

theorem val_incl (h : N ≤ N') {U : X.Opens} (hU : genericPoint X ∈ U) (s : Γ(N.sheaf, U)) :
    N'.val hU ((incl h).app U s) = N.val hU s := one_mul _

instance mono_incl (h : N ≤ N') : Mono (incl h) := mono_mulHom 1 one_ne_zero _

-- The multipliers of a subsheaf.
def stab (N : RatSheaf X) : Subring X.functionField where
  carrier := {c | ∀ x, ∀ s ∈ N.st x, c * s ∈ N.st x}
  mul_mem' ha hb x s hs := by rw [mul_assoc]; exact ha x _ (hb x s hs)
  one_mem' x s hs := by rwa [one_mul]
  add_mem' ha hb x s hs := by rw [add_mul]; exact add_mem (ha x s hs) (hb x s hs)
  zero_mem' x s _ := by rw [zero_mul]; exact zero_mem _
  neg_mem' ha x s hs := by rw [neg_mul]; exact neg_mem (ha x s hs)

-- The action of a multiplier.
def act (c : N.stab) : N.sheaf ⟶ N.sheaf := mulHom c.1 c.2

private theorem act_mul (c d : N.stab) : act (c * d) = act d ≫ act c :=
  (mulHom_comp _ _ _ _ (by rw [mul_comm]; exact (c * d).2)).trans
    (by congr 1; exact mul_comm _ _) |>.symm

-- The cohomology is a module over the ring of multipliers.
instance instModuleHOn (U : X.Opens) (n : ℕ) : Module N.stab (HOn U N.sheaf n) where
  smul c x := post (act c) U n x
  one_smul x := by
    change post (act 1) U n x = x
    rw [show act (1 : N.stab) = 𝟙 N.sheaf from mulHom_one _, post_id]
  mul_smul c d x := by
    change post (act (c * d)) U n x = post (act c) U n (post (act d) U n x)
    rw [act_mul, post_comp]
  smul_zero c := map_zero _
  smul_add c x y := map_add _ x y
  add_smul c d x := by
    change post (act (c + d)) U n x = post (act c) U n x + post (act d) U n x
    rw [show act (c + d) = act c + act d from mulHom_add _ _ _ _ _, post_apply, Ext.mk₀_add,
      Ext.comp_add]
    rfl
  zero_smul x := by
    change post (act 0) U n x = 0
    rw [show act (0 : N.stab) = 0 from mulHom_zero _, post_apply, Ext.mk₀_zero, Ext.comp_zero]

theorem smul_def (U : X.Opens) (n : ℕ) (c : N.stab) (x : HOn U N.sheaf n) :
    c • x = post (act c) U n x := rfl

theorem it_act (c : N.stab) (k : ℕ) : it (act c) k = act (c ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact (mulHom_one (N := N) (1 : N.stab).2).symm
  | succ k ih => rw [it, ih, pow_succ', act_mul]

/-! ### Intersections and scalings -/

-- The intersection of two subsheaves.
def inf' (N N' : RatSheaf X) : RatSheaf X where
  st x := N.st x ⊓ N'.st x
  smul_mem hx a _ hs := ⟨N.smul_mem hx a hs.1, N'.smul_mem hx a hs.2⟩
  isOpen hs := by
    obtain ⟨U, hU, h⟩ := N.isOpen hs.1
    obtain ⟨V, hV, h'⟩ := N'.isOpen hs.2
    exact ⟨U ⊓ V, ⟨hU, hV⟩, fun y hy ↦ ⟨h y hy.1, h' y hy.2⟩⟩

-- The subsheaf `c N`.
def scale (N : RatSheaf X) (c : X.functionField) (_hc : c ≠ 0) : RatSheaf X where
  st x := (N.st x).map (AddMonoidHom.mulLeft c)
  smul_mem hx a s hs := by
    obtain ⟨t, ht, rfl⟩ := hs
    exact ⟨_, N.smul_mem hx a ht, mul_left_comm _ _ _⟩
  isOpen hs := by
    obtain ⟨t, ht, rfl⟩ := hs
    obtain ⟨U, hU, h⟩ := N.isOpen ht
    exact ⟨U, hU, fun y hy ↦ ⟨t, h y hy, rfl⟩⟩

theorem mem_scale {c : X.functionField} (hc : c ≠ 0) {x : X} {s : X.functionField} :
    s ∈ (N.scale c hc).st x ↔ c⁻¹ * s ∈ N.st x := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    change c⁻¹ * (c * t) ∈ _
    rwa [inv_mul_cancel_left₀ hc]
  · intro h
    exact ⟨_, h, mul_inv_cancel_left₀ hc s⟩

/-! ### Quasi-coherence -/

-- Quasi-coherence for subsheaves of the function field.
def QC (N : RatSheaf X) : Prop :=
  ∀ ⦃U : X.Opens⦄, IsAffineOpen U → ∀ (hU : genericPoint X ∈ U) (f : Γ(X, U)),
    ∀ s ∈ N.sec (X.basicOpen f), ∃ n : ℕ, ev U hU f ^ n * s ∈ N.sec U

theorem QC.isQC (h : N.QC) : IsQC N.sheaf := by
  refine .mk' (fun U hU f s hs ↦ ?_) (fun U hU f t ↦ ?_)
  · by_cases hf : genericPoint X ∈ X.basicOpen f
    · refine ⟨0, ?_⟩
      have h₁ : N.val (X.basicOpen_le f hf) s = 0 := by
        rw [← val_rs N (X.basicOpen_le f) hf, hs, map_zero]
      rw [pow_zero, one_smul]
      exact N.val_injective _ (h₁.trans (map_zero _).symm)
    · have h₁ : X.basicOpen f = ⊥ := by
        ext x
        simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        exact fun hx ↦ hf (genericPoint_mem hx)
      have h₂ : f = 0 := (basicOpen_eq_bot_iff f).1 h₁
      exact ⟨1, by rw [h₂, pow_one, zero_smul]⟩
  · by_cases hf : genericPoint X ∈ X.basicOpen f
    · have hU' : genericPoint X ∈ U := X.basicOpen_le f hf
      obtain ⟨n, hn⟩ := h hU hU' f (N.val hf t) fun x hx ↦ N.val_mem hf t hx
      refine ⟨n, N.mk' _ hn, N.val_injective hf ?_⟩
      rw [val_rs, val_mk', val_smul, map_pow, ev_ro]
    · have := N.subsingleton_of_notMem hf
      exact ⟨0, 0, Subsingleton.elim _ _⟩

theorem QC.inf' (h : N.QC) (h' : N'.QC) : (N.inf' N').QC := by
  intro U hU hη f s hs
  obtain ⟨n, hn⟩ := h hU hη f s fun x hx ↦ (hs x hx).1
  obtain ⟨m, hm⟩ := h' hU hη f s fun x hx ↦ (hs x hx).2
  refine ⟨n + m, fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [add_comm, pow_add, mul_assoc, ← map_pow]
    exact N.smul_mem hx _ (hn x hx)
  · rw [pow_add, mul_assoc, ← map_pow]
    exact N'.smul_mem hx _ (hm x hx)

theorem QC.scale (h : N.QC) (c : X.functionField) (hc : c ≠ 0) : (N.scale c hc).QC := by
  intro U hU hη f s hs
  obtain ⟨n, hn⟩ := h hU hη f (c⁻¹ * s) fun x hx ↦ (mem_scale hc).1 (hs x hx)
  exact ⟨n, fun x hx ↦ (mem_scale hc).2 (by rw [mul_left_comm]; exact hn x hx)⟩

/-! ### Short exact sequences -/

section Seq

variable {N₀ N₁ N₂ : RatSheaf X} (h₀ : N₀ ≤ N₂) (h₁ : N₁ ≤ N₂)

theorem inf'_le_left : N₀.inf' N₁ ≤ N₀ := fun _ _ h ↦ h.1

theorem inf'_le_right : N₀.inf' N₁ ≤ N₁ := fun _ _ h ↦ h.2

-- The first map of the two-chart sequence.
def seqF (N₀ N₁ : RatSheaf X) : (N₀.inf' N₁).sheaf ⟶ N₀.sheaf ⊞ N₁.sheaf :=
  biprod.lift (incl inf'_le_left) (incl inf'_le_right)

-- The second map of the two-chart sequence.
def seqG : N₀.sheaf ⊞ N₁.sheaf ⟶ N₂.sheaf := biprod.desc (incl h₀) (-incl h₁)

theorem incl_comp {N N' N'' : RatSheaf X} (h : N ≤ N') (h' : N' ≤ N'') :
    incl h ≫ incl h' = incl (h.trans h') :=
  hom_ext' fun _ hU s ↦ (val_incl h' hU _).trans ((val_incl h hU s).trans
    (val_incl (h.trans h') hU s).symm)

theorem seq_zero : seqF N₀ N₁ ≫ seqG h₀ h₁ = 0 := by
  rw [seqF, seqG, biprod.lift_desc, Preadditive.comp_neg, incl_comp, incl_comp, ← sub_eq_add_neg,
    sub_eq_zero]

-- The two-chart sequence.
abbrev seq : ShortComplex X.Modules := ShortComplex.mk _ _ (seq_zero h₀ h₁)

omit [IsIntegral X] in
private theorem app_biprod {A B : X.Modules} (U : X.Opens) (s : Γ(A ⊞ B, U)) :
    (biprod.inl : A ⟶ A ⊞ B).app U ((biprod.fst : A ⊞ B ⟶ A).app U s) +
      (biprod.inr : B ⟶ A ⊞ B).app U ((biprod.snd : A ⊞ B ⟶ B).app U s) = s := by
  have h := congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U s) (biprod.total (X := A) (Y := B))
  exact h

omit [IsIntegral X] in
private theorem app_biprod_ext {A B : X.Modules} {U : X.Opens} {s t : Γ(A ⊞ B, U)}
    (h₁ : (biprod.fst : A ⊞ B ⟶ A).app U s = (biprod.fst : A ⊞ B ⟶ A).app U t)
    (h₂ : (biprod.snd : A ⊞ B ⟶ B).app U s = (biprod.snd : A ⊞ B ⟶ B).app U t) : s = t := by
  rw [← app_biprod U s, ← app_biprod U t, h₁, h₂]

private theorem seqG_app (U : X.Opens) (hU : genericPoint X ∈ U) (s : Γ(N₀.sheaf ⊞ N₁.sheaf, U)) :
    N₂.val hU ((seqG h₀ h₁).app U s) =
      N₀.val hU ((biprod.fst : _ ⟶ N₀.sheaf).app U s) -
        N₁.val hU ((biprod.snd : _ ⟶ N₁.sheaf).app U s) := by
  have h : seqG h₀ h₁ = biprod.fst ≫ incl h₀ - biprod.snd ≫ incl h₁ := by
    rw [seqG, biprod.desc_eq, Preadditive.comp_neg, sub_eq_add_neg]
  rw [h]
  refine (map_sub (N₂.val hU) ((incl h₀).app U ((biprod.fst : _ ⟶ N₀.sheaf).app U s))
    ((incl h₁).app U ((biprod.snd : _ ⟶ N₁.sheaf).app U s))).trans ?_
  rw [val_incl, val_incl]

theorem seq_shortExact (hsurj : ∀ x, N₂.st x ≤ N₀.st x ⊔ N₁.st x) : (seq h₀ h₁).ShortExact := by
  have hm : Mono (seqF N₀ N₁) := by
    have h : seqF N₀ N₁ ≫ biprod.fst = incl inf'_le_left := biprod.lift_fst _ _
    have h' : Mono (incl (inf'_le_left (N₀ := N₀) (N₁ := N₁))) := inferInstance
    have : Mono (seqF N₀ N₁ ≫ biprod.fst) := h ▸ h'
    exact mono_of_mono (seqF N₀ N₁) biprod.fst
  have he : Epi (seqG h₀ h₁) := by
    refine (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun U s x hx ↦ ?_
    have hU := genericPoint_mem hx
    obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.1 (hsurj x (N₂.val_mem hU s hx))
    obtain ⟨V, hV, ha'⟩ := N₀.isOpen ha
    obtain ⟨W, hW, hb'⟩ := N₁.isOpen hb
    let O : X.Opens := U ⊓ (V ⊓ W)
    have hO : genericPoint X ∈ O := genericPoint_mem ⟨hx, hV, hW⟩
    let α : Γ(N₀.sheaf, O) := N₀.mk' a fun y hy ↦ ha' y hy.2.1
    let β : Γ(N₁.sheaf, O) := N₁.mk' (-b) fun y hy ↦ neg_mem (hb' y hy.2.2)
    refine ⟨O, inf_le_left, ⟨hx, hV, hW⟩, (biprod.inl : N₀.sheaf ⟶ _).app O α +
      (biprod.inr : N₁.sheaf ⟶ _).app O β, N₂.val_injective hO ?_⟩
    rw [map_add, map_add]
    have h₁' : (seqG h₀ h₁).app O ((biprod.inl : N₀.sheaf ⟶ _).app O α) = (incl h₀).app O α :=
      congrArg (fun φ ↦ Scheme.Modules.Hom.app φ O α) (biprod.inl_desc (incl h₀) (-incl h₁))
    have h₂' : (seqG h₀ h₁).app O ((biprod.inr : N₁.sheaf ⟶ _).app O β) = -(incl h₁).app O β :=
      congrArg (fun φ ↦ Scheme.Modules.Hom.app φ O β) (biprod.inr_desc (incl h₀) (-incl h₁))
    rw [h₁', h₂', map_neg, val_incl, val_incl]
    change a + -(-b) = N₂.val hU s
    rw [neg_neg, hab]
  have hk (F : X.Modules) (k : F ⟶ N₀.sheaf ⊞ N₁.sheaf) (hk : k ≫ seqG h₀ h₁ = 0) :
      ∃ l, l ≫ seqF N₀ N₁ = k := by
    refine ⟨Abelian.monoLift (seqF N₀ N₁) k (hom_eq_zero_of_affine _ fun U _ s ↦ ?_),
      Abelian.monoLift_comp _ _ _⟩
    by_cases hU : genericPoint X ∈ U
    · let t := k.app U s
      have ht : (seqG h₀ h₁).app U t = 0 :=
        congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U s) hk
      let a := (biprod.fst : _ ⟶ N₀.sheaf).app U t
      let b := (biprod.snd : _ ⟶ N₁.sheaf).app U t
      have hab : N₀.val hU a = N₁.val hU b := by
        rw [← sub_eq_zero, ← seqG_app h₀ h₁, ht, map_zero]
      let c : Γ((N₀.inf' N₁).sheaf, U) := (N₀.inf' N₁).mk' (N₀.val hU a) fun x hx ↦
        ⟨N₀.val_mem hU a hx, hab ▸ N₁.val_mem hU b hx⟩
      have hc : (seqF N₀ N₁).app U c = t := by
        refine app_biprod_ext ?_ ?_
        · refine (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U c) (biprod.lift_fst
            (incl inf'_le_left) (incl inf'_le_right))).trans (N₀.val_injective hU ?_)
          exact val_incl _ hU c
        · refine (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U c) (biprod.lift_snd
            (incl inf'_le_left) (incl inf'_le_right))).trans (N₁.val_injective hU ?_)
          exact (val_incl _ hU c).trans hab
      change (cokernel.π (seqF N₀ N₁)).app U t = 0
      rw [← hc]
      exact app_cokernel_π _ U c
    · have h₂ : U = ⊥ := by
        ext x
        simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        exact fun hx ↦ hU (genericPoint_mem hx)
      subst h₂
      have := subsingleton_sections_bot (cokernel (seqF N₀ N₁))
      exact Subsingleton.elim _ _
  exact
    { exact := ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _
        fun k hk' ↦ ⟨(hk _ k hk').choose, (hk _ k hk').choose_spec⟩) }

end Seq

end RatSheaf

end MathlibExt.AlgebraicGeometry.ModulesCohomology
