/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import MathlibExt.CategoryTheory.Waldhausen.FiniteAbelian
import Lean.Elab.Tactic.Omega

/-!
# A nonsplit short exact sequence of finite abelian groups

The coordinatewise reduction `ℤ/4 × ℤ/27 → ℤ/2 × ℤ/9` has kernel the image
of `ℤ/2 × ℤ/3` under coordinatewise scaling by `2` and `9`. Least-residue
representatives give a set-theoretic right inverse and a way to descend
additive maps that vanish on the kernel. They do not give an additive section:
the double of any lift of `(1, 0)` has first coordinate `2` in `ℤ/4`.
-/

namespace FiniteAbelianNonsplitClient

abbrev A := ZMod 2 × ZMod 3
abbrev B := ZMod 4 × ZMod 27
abbrev C := ZMod 2 × ZMod 9

private def scaledInt (n k : ℕ) : ℤ →+ ZMod (k * n) where
  toFun z := (k : ZMod (k * n)) * (z : ZMod (k * n))
  map_zero' := by simp
  map_add' z w := by simp only [Int.cast_add, mul_add]

private def scale (n k : ℕ) : ZMod n →+ ZMod (k * n) :=
  ZMod.lift n ⟨scaledInt n k, by
    change (k : ZMod (k * n)) * ((n : ℤ) : ZMod (k * n)) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]⟩

private theorem scale_apply (n k : ℕ) [NeZero n] (a : ZMod n) :
    scale n k a = ((k * a.val : ℕ) : ZMod (k * n)) := by
  calc
    scale n k a = scale n k ((a.val : ℤ) : ZMod n) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    _ = _ := by
      rw [scale, ZMod.lift_coe]
      change (k : ZMod (k * n)) * ((a.val : ℤ) : ZMod (k * n)) = _
      rw [Int.cast_natCast, Nat.cast_mul]

private def red {m n : ℕ} (h : m ∣ n) : ZMod n →+ ZMod m :=
  (ZMod.castHom h (ZMod m)).toAddMonoidHom

private theorem red_val {m n : ℕ} [NeZero n] (h : m ∣ n) (x : ZMod n) :
    (red h x).val = x.val % m := by
  change (ZMod.cast x : ZMod m).val = _
  rw [ZMod.cast_eq_val, ZMod.val_natCast]

private theorem d₂ : 2 ∣ (4 : ℕ) := by decide
private theorem d₉ : 9 ∣ (27 : ℕ) := by decide

/-- The additive injection given by scaling the two residue coordinates. -/
def i : A →+ B := (scale 2 2).prodMap (scale 3 9)

/-- The additive projection given by reduction modulo `2` and modulo `9`. -/
def p : B →+ C := (red d₂).prodMap (red d₉)

theorem i_vals (a : A) :
    (i a).1.val = 2 * a.1.val ∧ (i a).2.val = 9 * a.2.val := by
  constructor
  · change (scale 2 2 a.1).val = _
    rw [scale_apply]
    apply ZMod.val_natCast_of_lt
    have h := ZMod.val_lt a.1
    omega
  · change (scale 3 9 a.2).val = _
    rw [scale_apply]
    apply ZMod.val_natCast_of_lt
    have h := ZMod.val_lt a.2
    omega

theorem p_vals (x : B) :
    (p x).1.val = x.1.val % 2 ∧ (p x).2.val = x.2.val % 9 :=
  ⟨red_val d₂ x.1, red_val d₉ x.2⟩

theorem i_injective : Function.Injective i := by
  intro a b h
  have h₁ := congrArg (fun x : B => x.1.val) h
  have h₂ := congrArg (fun x : B => x.2.val) h
  change (i a).1.val = (i b).1.val at h₁
  change (i a).2.val = (i b).2.val at h₂
  rw [(i_vals a).1, (i_vals b).1] at h₁
  rw [(i_vals a).2, (i_vals b).2] at h₂
  exact Prod.ext (ZMod.val_injective 2 (by omega))
    (ZMod.val_injective 3 (by omega))

/-- The least nonnegative representative of each coordinate, lifted to `B`. -/
def rep (q : C) : B := ((q.1.val : ZMod 4), (q.2.val : ZMod 27))

theorem rep_rightInverse : Function.RightInverse rep p := by
  intro q
  apply Prod.ext
  · change ZMod.castHom d₂ (ZMod 2) (q.1.val : ZMod 4) = q.1
    rw [map_natCast, ZMod.natCast_zmod_val]
  · change ZMod.castHom d₉ (ZMod 9) (q.2.val : ZMod 27) = q.2
    rw [map_natCast, ZMod.natCast_zmod_val]

theorem p_surjective : Function.Surjective p :=
  rep_rightInverse.surjective

theorem p_eq_zero_iff (x : B) :
    p x = 0 ↔ x.1.val % 2 = 0 ∧ x.2.val % 9 = 0 := by
  have hv := p_vals x
  constructor
  · intro h
    rw [h] at hv
    exact ⟨hv.1.symm, hv.2.symm⟩
  · rintro ⟨h₁, h₂⟩
    exact Prod.ext (ZMod.val_injective 2 (hv.1.trans h₁))
      (ZMod.val_injective 9 (hv.2.trans h₂))

theorem range_eq_ker : i.range = p.ker := by
  apply AddSubgroup.ext
  intro x
  change (∃ a : A, i a = x) ↔ p x = 0
  constructor
  · rintro ⟨a, rfl⟩
    apply (p_eq_zero_iff _).2
    rw [(i_vals a).1, (i_vals a).2]
    exact ⟨by omega, by omega⟩
  · intro hx
    obtain ⟨h₁, h₂⟩ := (p_eq_zero_iff x).1 hx
    have b₁ := ZMod.val_lt x.1
    have b₂ := ZMod.val_lt x.2
    let a : A := (((x.1.val / 2 : ℕ) : ZMod 2),
                  ((x.2.val / 9 : ℕ) : ZMod 3))
    refine ⟨a, Prod.ext (ZMod.val_injective 4 ?_) (ZMod.val_injective 27 ?_)⟩
    · rw [(i_vals a).1]
      change 2 * (((x.1.val / 2 : ℕ) : ZMod 2).val) = x.1.val
      rw [ZMod.val_natCast]
      omega
    · rw [(i_vals a).2]
      change 9 * (((x.2.val / 9 : ℕ) : ZMod 3).val) = x.2.val
      rw [ZMod.val_natCast]
      omega

theorem p_comp_i : p.comp i = 0 := by
  apply AddMonoidHom.ext
  intro a
  change p (i a) = 0
  have h : i a ∈ p.ker := by
    rw [← range_eq_ker]
    exact AddMonoidHom.mem_range.mpr ⟨a, rfl⟩
  exact AddMonoidHom.mem_ker.mp h

/-- The injection, with codomain restricted to the kernel of the projection. -/
def intoKer : A →+ p.ker where
  toFun a := ⟨i a, by
    rw [← range_eq_ker]
    exact ⟨a, rfl⟩⟩
  map_zero' := Subtype.ext i.map_zero
  map_add' a b := Subtype.ext (i.map_add a b)

noncomputable def kernelEquiv : A ≃+ p.ker :=
  AddEquiv.ofBijective intoKer ⟨
    fun _ _ h => i_injective (congrArg (fun z : p.ker => (z : B)) h),
    by
      intro z
      have hz : (z : B) ∈ i.range := by
        rw [range_eq_ker]
        exact z.property
      obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.mp hz
      exact ⟨a, Subtype.ext ha⟩⟩

/-- Every additive map annihilated by `p` factors uniquely through `i`. -/
theorem kernel_desc {D : Type*} [AddCommGroup D] (f : D →+ B)
    (hf : ∀ x, p (f x) = 0) : ∃! l : D →+ A, i.comp l = f := by
  let fKer : D →+ p.ker :=
    { toFun := fun x => ⟨f x, AddMonoidHom.mem_ker.mpr (hf x)⟩
      map_zero' := Subtype.ext f.map_zero
      map_add' := fun x y => Subtype.ext (f.map_add x y) }
  let l : D →+ A := kernelEquiv.symm.toAddMonoidHom.comp fKer
  have hl : i.comp l = f := by
    apply AddMonoidHom.ext
    intro x
    change i (kernelEquiv.symm (fKer x)) = f x
    exact congrArg (fun z : p.ker => (z : B)) (kernelEquiv.apply_symm_apply (fKer x))
  refine ⟨l, hl, ?_⟩
  intro l' hl'
  apply AddMonoidHom.ext
  intro x
  apply i_injective
  exact (DFunLike.congr_fun hl' x).trans (DFunLike.congr_fun hl x).symm

/-- Every additive map killing `i` descends uniquely along `p`. -/
theorem cokernel_desc {D : Type*} [AddCommGroup D] (g : B →+ D)
    (hg : ∀ a, g (i a) = 0) :
    ∃! d : C →+ D, d.comp p = g := by
  have hker : p.ker ≤ g.ker := by
    rw [← range_eq_ker]
    intro x hx
    obtain ⟨a, rfl⟩ := AddMonoidHom.mem_range.mp hx
    exact AddMonoidHom.mem_ker.mpr (hg a)
  exact ⟨p.liftOfRightInverse rep rep_rightInverse ⟨g, hker⟩,
    p.liftOfRightInverse_comp rep rep_rightInverse ⟨g, hker⟩,
    fun d hd => p.eq_liftOfRightInverse rep rep_rightInverse g hker d hd⟩

def e : C := (1, 0)

/-- Doubling any lift of `e` gives `2` in the first coordinate, not `0`. -/
theorem odd_lift_double_fst (x : B) (hx : p x = e) :
    (x + x).1 = (2 : ZMod 4) := by
  have h := (p_vals x).1
  rw [hx] at h
  change 1 = x.1.val % 2 at h
  apply ZMod.val_injective 4
  change (x.1 + x.1).val = (2 : ZMod 4).val
  rw [ZMod.val_add]
  change (x.1.val + x.1.val) % 4 = 2
  omega

theorem no_additive_section :
    ¬ ∃ s : C →+ B, Function.RightInverse s p := by
  rintro ⟨s, hs⟩
  have he : e + e = 0 := by decide
  have hd : s e + s e = 0 := by
    rw [← s.map_add, he, s.map_zero]
  have h₂ : (2 : ZMod 4) = 0 :=
    (odd_lift_double_fst (s e) (hs e)).symm.trans (congrArg Prod.fst hd)
  exact (by decide : (2 : ZMod 4) ≠ 0) h₂

end FiniteAbelianNonsplitClient

/-!
# The finite abelian cofiber of the nonsplit injection

The pushout along the map to zero has the literal coordinatewise projection
as its right leg. The mediator is constructed from the additive cokernel
property for this projection. The installed finite Waldhausen instance identifies cofibrations with
monomorphisms.
-/

open CategoryTheory Limits ZeroObject

namespace FiniteAbelianCofiberWrapper

open FiniteAbelianNonsplitClient

noncomputable section

abbrev FinAb := AddCommGrpCat.isFinite.{0}.FullSubcategory

def X : FinAb := ⟨AddCommGrpCat.of A, by
  change Finite A
  infer_instance⟩

def Y : FinAb := ⟨AddCommGrpCat.of B, by
  change Finite B
  infer_instance⟩

def Z : FinAb := ⟨AddCommGrpCat.of C, by
  change Finite C
  infer_instance⟩

def inc : X ⟶ Y := ObjectProperty.homMk (AddCommGrpCat.ofHom i)

def proj : Y ⟶ Z := ObjectProperty.homMk (AddCommGrpCat.ofHom p)

private def toZero : X ⟶ (0 : FinAb) :=
  ObjectProperty.homMk (0 : X.obj ⟶ (0 : FinAb).obj)

private def fromZero : (0 : FinAb) ⟶ Z :=
  ObjectProperty.homMk (0 : (0 : FinAb).obj ⟶ Z.obj)

theorem inc_mono : Mono inc := by
  have : Mono inc.hom := (AddCommGrpCat.mono_iff_injective inc.hom).2 (by
    change Function.Injective i
    exact i_injective)
  constructor
  intro T f g h
  apply ObjectProperty.hom_ext
  apply (cancel_mono inc.hom).mp
  exact congrArg (fun k : T ⟶ Y => k.hom) h

private theorem square : toZero ≫ fromZero = inc ≫ proj := by
  apply ObjectProperty.hom_ext
  change (0 : X.obj ⟶ (0 : FinAb).obj) ≫ (0 : (0 : FinAb).obj ⟶ Z.obj) =
    inc.hom ≫ proj.hom
  rw [zero_comp]
  apply AddCommGrpCat.hom_ext
  change (0 : A →+ C) = p.comp i
  exact p_comp_i.symm

private theorem coconeFact (s : PushoutCocone toZero inc) :
    ∃! d : C →+ s.pt.obj, d.comp p = s.inr.hom.hom := by
  apply cokernel_desc
  intro a
  have hs := congrArg (fun f : X ⟶ s.pt => f.hom.hom) s.condition
  change s.inl.hom.hom.comp (0 : A →+ (0 : FinAb).obj) =
    s.inr.hom.hom.comp i at hs
  have ha := DFunLike.congr_fun hs a
  change s.inl.hom.hom 0 = s.inr.hom.hom (i a) at ha
  rw [map_zero] at ha
  exact ha.symm

private def descAdd (s : PushoutCocone toZero inc) : C →+ s.pt.obj :=
  Classical.choose (coconeFact s).exists

private theorem descAdd_fac (s : PushoutCocone toZero inc) :
    (descAdd s).comp p = s.inr.hom.hom :=
  Classical.choose_spec (coconeFact s).exists

private def desc (s : PushoutCocone toZero inc) : Z ⟶ s.pt :=
  ObjectProperty.homMk (AddCommGrpCat.ofHom (descAdd s))

private theorem pushout : IsPushout toZero inc fromZero proj := by
  apply IsPushout.of_isColimit (c := PushoutCocone.mk fromZero proj square)
  apply PushoutCocone.IsColimit.mk square desc
  · intro s
    exact (isZero_zero FinAb).eq_of_src _ _
  · intro s
    apply ObjectProperty.hom_ext
    apply AddCommGrpCat.hom_ext
    exact descAdd_fac s
  · intro s m _ hm
    apply ObjectProperty.hom_ext
    apply AddCommGrpCat.hom_ext
    have hm' := congrArg (fun f : Y ⟶ s.pt => f.hom.hom) hm
    change m.hom.hom.comp p = s.inr.hom.hom at hm'
    change m.hom.hom = descAdd s
    apply AddMonoidHom.ext
    intro q
    obtain ⟨b, rfl⟩ := p_surjective q
    exact (DFunLike.congr_fun hm' b).trans (DFunLike.congr_fun (descAdd_fac s) b).symm

theorem inc_cofibration : IsCofibration inc := by
  change Mono inc
  exact inc_mono

theorem isCofibrationSequence : IsCofibrationSequence inc proj :=
  ⟨inc_cofibration, toZero, fromZero, pushout⟩

theorem no_section : ¬ ∃ s : Z ⟶ Y, s ≫ proj = 𝟙 Z := by
  rintro ⟨s, hs⟩
  apply no_additive_section
  refine ⟨s.hom.hom, ?_⟩
  intro q
  have h := congrArg (fun f : Z ⟶ Z => f.hom.hom) hs
  change p.comp s.hom.hom = AddMonoidHom.id C at h
  exact DFunLike.congr_fun h q

end

end FiniteAbelianCofiberWrapper
