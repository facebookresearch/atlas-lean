/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Convex.PickTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open MeasureTheory Set
private abbrev E := Fin 2 → ℝ
private abbrev Z := Fin 2 → ℤ
private def inc (z : Z) : E := fun i ↦ z i
private def chart (A : E ≃L[ℝ] E) (b : E) := A.toHomeomorph.trans (Homeomorph.addLeft b)
private lemma inject : Function.Injective inc := by
  intro x y h; funext i; exact Int.cast_injective (α:=ℝ) (congrFun h i)
private lemma vol (A : E ≃L[ℝ] E) (b : E) (s : Set E) :
    (volume (chart A b '' s)).toReal=|LinearMap.det (A:E →ₗ[ℝ] E)| * (volume s).toReal := by
  have e : chart A b '' s = (fun x ↦ -b+x) ⁻¹' (A '' s) := by
    ext y; constructor
    · rintro ⟨x,h,rfl⟩; change -b+(b+A x)∈A '' s; simpa using (mem_image_of_mem A h)
    · rintro ⟨x,h,eq⟩; exact ⟨x,h,by change b+A x=y; rw [eq]; simp⟩
  rw [e,measure_preimage_add,volume.addHaar_image_continuousLinearEquiv,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
private abbrev pts (s : Set E) := inc ⁻¹' s
private def pop (A : E ≃L[ℝ] E) (b : E) (s : Set E) :=
  ((Set.range (fun z : Z ↦ chart A b (inc z))) ∩ s).ncard
private lemma popImage (A : E ≃L[ℝ] E) (b : E) (s : Set E) :
    pop A b (chart A b '' s)=(pts s).ncard := by
  unfold pop; let f (z : Z) := chart A b (inc z)
  have ne := (chart A b).injective.comp inject
  rw [← Set.ncard_image_of_injective (pts s) ne]; congr 1
  ext y; constructor
  · rintro ⟨⟨z,rfl⟩,⟨w,h,eq⟩⟩; exact ⟨z,show inc z ∈ s from (chart A b).injective eq ▸ h,rfl⟩
  · rintro ⟨z,h,rfl⟩; exact ⟨⟨z,rfl⟩,⟨inc z,h,rfl⟩⟩
private def closedBox (a : ℕ) : Set E := Set.univ.pi (fun _ ↦ Icc (-(a:ℝ)) a)
private def openBox (a : ℕ) : Set E := Set.univ.pi (fun _ ↦ Ioo (-(a:ℝ)) a)
private lemma intBox (a : ℕ) : interior (closedBox a)=openBox a := by
  rw [closedBox,interior_pi_set Set.finite_univ]; simp only [interior_Icc,openBox]
private lemma clBox (a : ℕ) (pos : 0 < a) : closure (openBox a)=closedBox a := by
  rw [openBox,closure_pi_set]; apply pi_congr rfl; intro i _
  exact closure_Ioo (by exact_mod_cast (by omega : -(a:ℤ)≠a))
private lemma boxClosed (a : ℕ) : IsClosed (closedBox a) := isClosed_set_pi fun _ _ ↦ isClosed_Icc
private lemma boxOpen (a : ℕ) : IsOpen (openBox a) := (intBox a) ▸ isOpen_interior
private lemma num (S : Set ℤ) (s : Finset ℤ) (H : S = (s : Set ℤ)) :
    (Set.univ.pi (fun _ : Fin 2 ↦ S)).ncard=s.card^2 := by
  subst S; let e : (Set.univ.pi (fun _ : Fin 2 ↦ (s:Set ℤ))) ≃ (Fin 2 → s) :=
    { toFun := fun x i ↦ ⟨x.val i,x.2 i (mem_univ _)⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).val,fun i _ ↦ (f i).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Nat.card_coe_set_eq,Nat.card_congr e,Nat.card_fun,Nat.card_fin,
    Nat.card_eq_fintype_card,Fintype.card_coe]
private lemma cInt (a : ℕ) : pts (closedBox a)=(Set.univ.pi (fun _ : Fin 2 ↦ Icc (-(a:ℤ)) a)) := by
  ext z
  simp only [pts,closedBox,Set.mem_preimage,Set.mem_pi,mem_univ,
    true_implies,mem_Icc,inc]; norm_cast
private lemma oInt (a : ℕ) : pts (openBox a)=(Set.univ.pi (fun _ : Fin 2 ↦ Ioo (-(a:ℤ)) a)) := by
  ext z
  simp only [pts,openBox,Set.mem_preimage,Set.mem_pi,mem_univ,
    true_implies,mem_Ioo,inc]; norm_cast
private lemma ccount (a : ℕ) : (pts (closedBox a)).ncard=(2*a+1)^2 := by
  rw [cInt,num _ (Finset.Icc (-(a:ℤ)) a) (by ext i; simp),Int.card_Icc]; congr 1; omega
private lemma ocount (a : ℕ) : (pts (openBox a)).ncard=(2*a-1)^2 := by
  rw [oInt,num _ (Finset.Ioo (-(a:ℤ)) a) (by ext i; simp),Int.card_Ioo]; congr 1; omega
private lemma finC (a : ℕ) : (pts (closedBox a)).Finite := by
  rw [cInt]
  exact (Set.Finite.pi' (fun _ : Fin 2 ↦ Set.finite_Icc (-(a:ℤ)) (a:ℤ))).subset
    (fun _ h i ↦ h i (mem_univ _))
private def ann (t : ℕ) := closedBox (2*t) \ openBox t
private lemma annulus (t : ℕ) (pos : 0 < t) :
    (volume (ann t)).toReal=12*(t:ℝ)^2 ∧ (pts (interior (ann t))).ncard=12*t^2-12*t ∧
    (pts (frontier (ann t))).ncard=24*t := by
  have small : closedBox t ⊆ openBox (2*t) := by
    intro x hx i _; have h := hx i (mem_univ _); change -(t:ℝ)≤x i ∧ x i≤t at h
    change -((2*t:ℕ):ℝ)<x i ∧ x i<((2*t:ℕ):ℝ); push_cast
    constructor <;> linarith [show 0<(t:ℝ) by exact_mod_cast pos]
  have inside (a : ℕ) : openBox a⊆closedBox a := (intBox a) ▸ interior_subset
  have sub := (inside t).trans (small.trans (inside _))
  have ic : interior (ann t)=openBox (2*t) \ closedBox t := by
    rw [ann,sdiff_eq,interior_inter,interior_compl,intBox,clBox t pos]; rfl
  have closed : IsClosed (ann t) := (boxClosed _).sdiff (boxOpen _)
  have cvol (a : ℕ) : volume.real (closedBox a)=(2*(a:ℝ))^2 := by
    change (volume _).toReal=_; rw [closedBox,Set.pi_univ_Icc,
      Real.volume_Icc_pi_toReal (fun i ↦ show -(a:ℝ)≤a by linarith [Nat.cast_nonneg (α:=ℝ) a])]
    simp; ring
  have ovol (a : ℕ) : volume.real (openBox a)=(2*(a:ℝ))^2 := by
    rw [openBox]; change (volume _).toReal=_; rw [
      Real.volume_pi_Ioo_toReal (fun i ↦ show -(a:ℝ)≤a by linarith [Nat.cast_nonneg (α:=ℝ) a])]
    simp; ring
  have fin : (pts (ann t)).Finite := (finC _).subset (Set.preimage_mono sdiff_subset)
  have ac := Set.ncard_sdiff_add_ncard_of_subset (Set.preimage_mono (f:=inc) sub) (finC _)
  have it := Set.ncard_sdiff_add_ncard_of_subset (Set.preimage_mono (f:=inc) small)
    ((finC _).subset (Set.preimage_mono (inside _)))
  have bd := Set.ncard_sdiff_add_ncard_of_subset
    (Set.preimage_mono (f:=inc) (interior_subset (s:=ann t))) fin
  change (pts (ann t)).ncard+_= _ at ac; change (pts (openBox (2*t) \ closedBox t)).ncard+_=_ at it
  rw [← ic] at it; rw [← Set.preimage_sdiff,← closed.frontier_eq] at bd
  rw [ocount,ccount] at ac; rw [ccount,ocount] at it
  have a : 2*(2*t)-1+1=4*t := by omega
  have b : 2*t-1+1=2*t := by omega
  have fv : volume (closedBox (2*t))≠⊤ := by
    rw [closedBox,Set.pi_univ_Icc]; exact isCompact_Icc.measure_ne_top
  constructor
  · change volume.real (_ \ _)=_
    rw [measureReal_sdiff sub (boxOpen _).measurableSet fv,cvol,ovol]; push_cast
    ring
  · constructor <;> nlinarith [congrArg (fun k : ℕ ↦ k^2) a,congrArg (fun k : ℕ ↦ k^2) b,
      Nat.sub_add_cancel (show 12*t ≤ 12*t^2 by nlinarith [Nat.le_self_pow (by decide : 2≠0) t])]

/-- **Pick's formula in an affine planar lattice and the square annulus.**
Let $L$ be a lattice in the plane (possibly translated) with covolume $c$. A full-dimensional convex
polygon with vertices in $L$, $I$ interior and $B$ boundary points of $L$, has area $c\,(I+B/2-1)$.
For a positive integer $t$, take the closed region in the real plane between the squares
$\max(|x|,|y|)\le2t$ and $\max(|x|,|y|)\le t$, and count points of the integer lattice
$\mathbb Z^2$: the area is $12t^2$, the boundary count is $24t$, and the area equals $I+B/2$.

Source: posed as an exercise in P. L. Clark, *Number Theory: A Contemporary Introduction*,
Chapter 13 §1.5, Exercise 13.4, p. 169, and the concentric-square example on pp. 168–169
(not read; unverified). The affine transport and the dilated annulus counts are derived. -/
public theorem affine_planar_lattice_pick_and_square_annulus (A : (Fin 2 → ℝ) ≃L[ℝ] Fin 2 → ℝ)
    (b : Fin 2 → ℝ) :
    let T (x : Fin 2 → ℝ) := b+A x
    let embed (z : Fin 2 → ℤ) := fun i ↦ (z i:ℝ)
    let count (S : Set (Fin 2 → ℝ)) := (Set.range (T ∘ embed) ∩ S).ncard
    let covol := |LinearMap.det (A.toLinearEquiv: (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)|
    (∀ V : Finset (Fin 2 → ℤ), let P := convexHull ℝ (T '' (embed '' (V:Set (Fin 2 → ℤ))))
      (interior P).Nonempty → (volume P).toReal=
        covol*((count (interior P):ℝ)+count (frontier P)/2-1)) ∧
    (∀ t : ℕ, 0<t → let H := T '' (Set.univ.pi (fun _ : Fin 2 ↦ Icc (-(2*t:ℝ)) (2*t)) \
      Set.univ.pi (fun _ : Fin 2 ↦ Ioo (-(t:ℝ)) t))
      (volume H).toReal=covol*(12*(t:ℝ)^2) ∧ count (frontier H)=24*t ∧
        count (interior H)=12*t^2-12*t) := by
  let L := chart A b
  let f := (AffineEquiv.constVAdd ℝ E b).toAffineMap.comp A.toLinearEquiv.toAffineEquiv.toAffineMap
  have hull (V : Finset Z) : convexHull ℝ (L '' (inc '' (V:Set Z)))=
      L '' convexHull ℝ (inc '' (V:Set Z)) :=
    (f.image_convexHull _).symm
  constructor
  · intro V; dsimp only; intro h; let S := convexHull ℝ (inc '' (V:Set Z))
    change (interior (convexHull ℝ (L '' (inc '' (V:Set Z))))).Nonempty at h
    rw [hull V,← L.image_interior] at h; have non := h.of_image
    let P := convexHull ℝ (L '' (inc '' (V:Set Z)))
    change (volume P).toReal=|LinearMap.det (A:E →ₗ[ℝ] E)| *
      ((pop A b (interior P):ℝ)+pop A b (frontier P)/2-1)
    have pe : P=L '' S := hull V
    rw [pe,← L.image_interior,← L.image_frontier,popImage,popImage,vol]
    exact congrArg (fun v : ℝ ↦ |LinearMap.det (A:E →ₗ[ℝ] E)| * v)
      (pick_convex_lattice_polygon V non)
  · intro t pos; obtain ⟨av,ii,bb⟩ := annulus t pos
    have H : Set.univ.pi (fun _ : Fin 2 ↦ Icc (-(2*t:ℝ)) (2*t)) \
        Set.univ.pi (fun _ : Fin 2 ↦ Ioo (-(t:ℝ)) t)=ann t := by
      simp [ann,closedBox,openBox]
    change (volume (L '' _)).toReal=_ ∧ pop A b (frontier (L '' _))=_ ∧
      pop A b (interior (L '' _))=_
    rw [H,← L.image_interior,← L.image_frontier,popImage,popImage,vol,av,ii,bb]; exact ⟨rfl,rfl,rfl⟩

end
end MetaMathlibExt
