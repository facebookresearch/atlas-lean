/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialDifferencePrefix

/-!
# The limit of finite sequential-difference kernels

The finite-coordinate solution kernels form an inverse tower by restriction.
The actual inverse limit of the original tower is a limit of this
approximation tower as well. The comparison remembers the original head
projection via the inclusion of each finite kernel into the product.
-/

public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C] [HasKernels C]

private abbrev prefixProduct (A : ℕᵒᵖ ⥤ C) (r : ℕ) :=
  ∏ᶜ (fun i : Fin r => A.obj (op (i : ℕ)))

private def prefixRestriction (A : ℕᵒᵖ ⥤ C) (r : ℕ) :
    prefixProduct A (r + 1) ⟶ prefixProduct A r :=
  Pi.lift fun i : Fin r =>
    Pi.π (fun j : Fin (r + 1) => A.obj (op (j : ℕ))) (Fin.castSucc i)

omit [Preadditive C] [HasKernels C] in
private theorem prefixRestriction_π (A : ℕᵒᵖ ⥤ C) (r : ℕ) (i : Fin r) :
    prefixRestriction A r ≫ Pi.π (fun j : Fin r => A.obj (op (j : ℕ))) i =
      Pi.π (fun j : Fin (r + 1) => A.obj (op (j : ℕ))) (Fin.castSucc i) :=
  Pi.lift_comp_π _ i

omit [HasKernels C] in
private theorem prefixDifference_comp_restriction (A : ℕᵒᵖ ⥤ C) (r : ℕ) :
    sequentialDifferencePrefix A (r + 1) ≫ prefixRestriction A r =
      sequentialDifferencePrefix A r := by
  apply Pi.hom_ext
  intro i
  let g := sequentialDifferencePrefix A (r + 1)
  let q := Pi.π (fun j : Fin r => A.obj (op (j : ℕ))) i
  let p := Pi.π (fun j : Fin (r + 1) => A.obj (op (j : ℕ))) (Fin.castSucc i)
  let ρ := prefixRestriction A r
  change (g ≫ ρ) ≫ q = sequentialDifferencePrefix A r ≫ q
  have h : ρ ≫ q = p := prefixRestriction_π A r i
  have hp : g ≫ p = sequentialDifference A ≫ Pi.π (fun j : ℕ => A.obj (op j)) (i : ℕ) :=
    sequentialDifferencePrefix_π A (r + 1) (Fin.castSucc i)
  exact (Category.assoc g ρ q).trans
    ((congrArg (fun a : prefixProduct A (r + 1) ⟶ A.obj (op (i : ℕ)) => g ≫ a) h).trans
      (hp.trans (sequentialDifferencePrefix_π A r i).symm))

/-- Restrict a finite-coordinate solution to one fewer coordinate. -/
def sequentialDifferencePrefixKernelStep (A : ℕᵒᵖ ⥤ C) (r : ℕ) :
    kernel (sequentialDifferencePrefix A (r + 1)) ⟶ kernel (sequentialDifferencePrefix A r) :=
  kernel.lift _ (kernel.ι (sequentialDifferencePrefix A (r + 1))) (by
    let d := sequentialDifferencePrefix A (r + 1)
    let ι := kernel.ι d
    let ρ := prefixRestriction A r
    change ι ≫ sequentialDifferencePrefix A r = 0
    calc
      ι ≫ sequentialDifferencePrefix A r = ι ≫ (d ≫ ρ) :=
        congrArg (fun a : sequentialProduct A ⟶ prefixProduct A r => ι ≫ a)
          (prefixDifference_comp_restriction A r).symm
      _ = (ι ≫ d) ≫ ρ := (Category.assoc ι d ρ).symm
      _ = (0 : kernel d ⟶ prefixProduct A (r + 1)) ≫ ρ :=
        congrArg (fun a : kernel d ⟶ prefixProduct A (r + 1) => a ≫ ρ) (kernel.condition d)
      _ = 0 := zero_comp)

/-- The actual finite-coordinate kernels and their restriction maps. -/
@[expose]
def sequentialDifferencePrefixKernelTower (A : ℕᵒᵖ ⥤ C) : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun r => kernel (sequentialDifferencePrefix A r))
    (sequentialDifferencePrefixKernelStep A)

private theorem prefixKernelTower_succ (A : ℕᵒᵖ ⥤ C) (r : ℕ) :
    (sequentialDifferencePrefixKernelTower A).map (homOfLE (Nat.le_succ r)).op =
      sequentialDifferencePrefixKernelStep A r :=
  Functor.ofOpSequence_map_homOfLE_succ (X := fun j => kernel (sequentialDifferencePrefix A j))
    (sequentialDifferencePrefixKernelStep A) r

private theorem prefixKernelStep_ι (A : ℕᵒᵖ ⥤ C) (r : ℕ) :
    (sequentialDifferencePrefixKernelTower A).map (homOfLE (Nat.le_succ r)).op ≫
        kernel.ι (sequentialDifferencePrefix A r) =
      kernel.ι (sequentialDifferencePrefix A (r + 1)) := by
  have h : sequentialDifferencePrefixKernelStep A r ≫ kernel.ι (sequentialDifferencePrefix A r) =
      kernel.ι (sequentialDifferencePrefix A (r + 1)) := kernel.lift_ι _ _ _
  exact (congrArg (fun f : kernel (sequentialDifferencePrefix A (r + 1)) ⟶
      kernel (sequentialDifferencePrefix A r) => f ≫ kernel.ι (sequentialDifferencePrefix A r))
      (prefixKernelTower_succ A r)).trans h

private def prefixKernelInclusion (A : ℕᵒᵖ ⥤ C) :
    sequentialDifferencePrefixKernelTower A ⟶ (Functor.const ℕᵒᵖ).obj (sequentialProduct A) :=
  NatTrans.ofOpSequence (fun r => kernel.ι (sequentialDifferencePrefix A r)) (fun r => by
    change (sequentialDifferencePrefixKernelTower A).map (homOfLE (Nat.le_succ r)).op ≫
      kernel.ι (sequentialDifferencePrefix A r) =
      kernel.ι (sequentialDifferencePrefix A (r + 1)) ≫ 𝟙 (sequentialProduct A)
    exact (prefixKernelStep_ι A r).trans (Category.comp_id _).symm)

variable (A : ℕᵒᵖ ⥤ C) [HasLimit A]

omit [HasKernels C] in
private theorem limitToProduct_comp_prefix (r : ℕ) :
    sequentialLimitToProduct A ≫ sequentialDifferencePrefix A r = 0 := by
  apply Pi.hom_ext
  intro i
  let p := Pi.π (fun j : ℕ => A.obj (op j)) (i : ℕ)
  let q := Pi.π (fun j : Fin r => A.obj (op (j : ℕ))) i
  let l := sequentialLimitToProduct A
  let d := sequentialDifference A
  let g := sequentialDifferencePrefix A r
  change (l ≫ g) ≫ q = (0 : limit A ⟶ prefixProduct A r) ≫ q
  calc
    (l ≫ g) ≫ q = l ≫ (g ≫ q) := Category.assoc l g q
    _ = l ≫ (d ≫ p) :=
      congrArg (fun a : sequentialProduct A ⟶ A.obj (op (i : ℕ)) => l ≫ a)
        (sequentialDifferencePrefix_π A r i)
    _ = (l ≫ d) ≫ p := (Category.assoc l d p).symm
    _ = 0 :=
      (congrArg (fun a : limit A ⟶ sequentialProduct A => a ≫ p)
         (sequentialLimitToProduct_comp_difference A)).trans zero_comp
    _ = (0 : limit A ⟶ prefixProduct A r) ≫ q := zero_comp.symm

private def prefixKernelConeLeg (r : ℕ) : limit A ⟶ kernel (sequentialDifferencePrefix A r) :=
  kernel.lift _ (sequentialLimitToProduct A) (limitToProduct_comp_prefix A r)

private theorem prefixKernelConeLeg_ι (r : ℕ) :
    prefixKernelConeLeg A r ≫ kernel.ι (sequentialDifferencePrefix A r) =
      sequentialLimitToProduct A :=
  kernel.lift_ι _ _ _

/-- The original limit gives a compatible family of finite-coordinate solutions. -/
def sequentialDifferencePrefixKernelConeLegs :
    (Functor.const ℕᵒᵖ).obj (limit A) ⟶ sequentialDifferencePrefixKernelTower A :=
  NatTrans.ofOpSequence (prefixKernelConeLeg A) (fun r => by
    change 𝟙 (limit A) ≫ prefixKernelConeLeg A r =
      prefixKernelConeLeg A (r + 1) ≫
        (sequentialDifferencePrefixKernelTower A).map (homOfLE (Nat.le_succ r)).op
    refine (Category.id_comp (prefixKernelConeLeg A r)).trans ?_
    apply (cancel_mono (kernel.ι (sequentialDifferencePrefix A r))).1
    have h :=
      (Category.assoc (prefixKernelConeLeg A (r + 1))
        ((sequentialDifferencePrefixKernelTower A).map (homOfLE (Nat.le_succ r)).op)
        (kernel.ι (sequentialDifferencePrefix A r))).trans
        ((congrArg (fun f => prefixKernelConeLeg A (r + 1) ≫ f) (prefixKernelStep_ι A r)).trans
          (prefixKernelConeLeg_ι A (r + 1)))
    exact (prefixKernelConeLeg_ι A r).trans h.symm)

/-- Each compatible sequence gives a finite-coordinate solution at every cutoff. -/
@[expose]
def sequentialDifferencePrefixKernelCone : Cone (sequentialDifferencePrefixKernelTower A) where
  pt := limit A
  π := sequentialDifferencePrefixKernelConeLegs A

/-- The cone leg followed by the kernel inclusion is the original limit map into the product. -/
@[reassoc]
theorem sequentialDifferencePrefixKernelCone_π_ι (r : ℕ) :
    (sequentialDifferencePrefixKernelCone A).π.app (op r) ≫
      kernel.ι (sequentialDifferencePrefix A r) =
      sequentialLimitToProduct A := by
  change prefixKernelConeLeg A r ≫ kernel.ι (sequentialDifferencePrefix A r) =
    sequentialLimitToProduct A
  exact prefixKernelConeLeg_ι A r

/-- The actual head projection of the full limit factors through each finite kernel. -/
@[reassoc]
theorem sequentialDifferencePrefixKernelCone_head (r : ℕ) :
    (sequentialDifferencePrefixKernelCone A).π.app (op r) ≫
      kernel.ι (sequentialDifferencePrefix A r) ≫
        Pi.π (fun j : ℕ => A.obj (op j)) 0 = limit.π A (op 0) := by
  let p : sequentialProduct A ⟶ A.obj (op 0) := Pi.π (fun j : ℕ => A.obj (op j)) 0
  exact (Category.assoc ((sequentialDifferencePrefixKernelCone A).π.app (op r))
    (kernel.ι (sequentialDifferencePrefix A r)) p).symm.trans
      ((sequentialDifferencePrefixKernelCone_π_ι_assoc A r p).trans
        (sequentialLimitToProduct_π A 0))

/-- A compatible system in every finite-coordinate kernel is a solution of the
full sequential difference equation. -/
def sequentialDifferencePrefixKernelConeIsLimit :
    IsLimit (sequentialDifferencePrefixKernelCone A) := by
  let T := sequentialDifferencePrefixKernelTower A
  let c := sequentialDifferencePrefixKernelCone A
  let ι := prefixKernelInclusion A
  let P := sequentialProduct A
  let d := sequentialDifference A
  let h (s : Cone T) : s.pt ⟶ P := s.π.app (op 0) ≫ kernel.ι (sequentialDifferencePrefix A 0)
  have hc (s : Cone T) (r : ℕ) :
      s.π.app (op r) ≫ kernel.ι (sequentialDifferencePrefix A r) = h s := by
    let t : op r ⟶ op (0 : ℕ) := (homOfLE (Nat.zero_le r)).op
    have w := (s.π ≫ ι).naturality t
    change 𝟙 s.pt ≫ h s = (s.π.app (op r) ≫ kernel.ι (sequentialDifferencePrefix A r)) ≫ 𝟙 P at w
    exact (Category.comp_id _).symm.trans (w.symm.trans (Category.id_comp _))
  have hz (s : Cone T) : h s ≫ d = 0 := by
    apply Pi.hom_ext
    intro j
    let p := Pi.π (fun n : ℕ => A.obj (op n)) j
    let i : Fin (j + 1) := ⟨j, Nat.lt_succ_self j⟩
    let g := sequentialDifferencePrefix A (j + 1)
    let q := Pi.π (fun n : Fin (j + 1) => A.obj (op (n : ℕ))) i
    have hg : h s ≫ g = 0 := by
      let a := s.π.app (op (j + 1))
      let f := kernel.ι g
      calc
        h s ≫ g = (a ≫ f) ≫ g := congrArg (fun x : s.pt ⟶ P => x ≫ g) (hc s (j + 1)).symm
        _ = a ≫ (f ≫ g) := Category.assoc a f g
        _ = a ≫ 0 := congrArg (fun x : kernel g ⟶ prefixProduct A (j + 1) => a ≫ x)
          (kernel.condition g)
        _ = 0 := comp_zero
    change (h s ≫ d) ≫ p = (0 : s.pt ⟶ P) ≫ p
    calc
      (h s ≫ d) ≫ p = h s ≫ (d ≫ p) := Category.assoc (h s) d p
      _ = h s ≫ (g ≫ q) :=
        congrArg (fun x : P ⟶ A.obj (op j) => h s ≫ x)
          (sequentialDifferencePrefix_π A (j + 1) i).symm
      _ = (h s ≫ g) ≫ q := (Category.assoc (h s) g q).symm
      _ = 0 :=
        (congrArg (fun x : s.pt ⟶ prefixProduct A (j + 1) => x ≫ q) hg).trans zero_comp
      _ = (0 : s.pt ⟶ P) ≫ p := zero_comp.symm
  let e := sequentialLimitKernelIso A
  let u (s : Cone T) : s.pt ⟶ limit A := kernel.lift d (h s) (hz s) ≫ e.inv
  have hu (s : Cone T) : u s ≫ sequentialLimitToProduct A = h s :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun x : kernel d ⟶ P => kernel.lift d (h s) (hz s) ≫ x)
         (sequentialLimitKernelIso_inv_comp_toProduct A)).trans (kernel.lift_ι d (h s) (hz s)))
  refine { lift := u, fac := ?_, uniq := ?_ }
  · intro s j
    rcases j with ⟨r⟩
    apply (cancel_mono (kernel.ι (sequentialDifferencePrefix A r))).1
    have he : (u s ≫ c.π.app (op r)) ≫ kernel.ι (sequentialDifferencePrefix A r) = h s :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun x : limit A ⟶ P => u s ≫ x)
           (sequentialDifferencePrefixKernelCone_π_ι A r)).trans (hu s))
    exact he.trans (hc s r).symm
  · intro s m hm
    apply (cancel_mono (sequentialLimitToProduct A)).1
    calc
      m ≫ sequentialLimitToProduct A =
          m ≫ (c.π.app (op 0) ≫ kernel.ι (sequentialDifferencePrefix A 0)) :=
        congrArg (fun x : limit A ⟶ P => m ≫ x) (sequentialDifferencePrefixKernelCone_π_ι A 0).symm
      _ = (m ≫ c.π.app (op 0)) ≫ kernel.ι (sequentialDifferencePrefix A 0) :=
        (Category.assoc _ _ _).symm
      _ = h s := congrArg (fun x : s.pt ⟶ kernel (sequentialDifferencePrefix A 0) =>
          x ≫ kernel.ι (sequentialDifferencePrefix A 0)) (hm (op 0))
      _ = u s ≫ sequentialLimitToProduct A := (hu s).symm

end CategoryTheory.Limits
