/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialActualLiftFiberFunctor
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Category.Preorder
public import MathlibExt.Algebra.Homology.ShortComplexFiniteFiberImages
import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMittagLeffler
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Actual finite kernel images control compatible middle lifts

For a native short exact module diagram $0\to K\to M\to I\to0$, prescribe a
compatible original family $x_r\in I_r$. Its actual middle fibers form the
restricted native Type-valued diagram. The finite image of each fiber is a
translate of the corresponding finite image of the actual kernel map.

An explicit schedule of stable kernel images therefore gives stable finite
images of the actual fibers. Their nonemptiness follows from the original epic
projections. A Mittag–Leffler tower of nonempty types has a compatible section,
which gives original middle representatives with exactly the prescribed target values. No epic
kernel bonds, inverse-limit lift or vanishing of a derived limit is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR u

namespace CategoryTheory.Limits

variable {R : Type uR} [Ring R]
  (S : ShortComplex (OrderDual ℕ ⥤ ModuleCat.{u} R)) (hS : S.ShortExact)
  (x : ∀ r : OrderDual ℕ, S.X₃.obj r)
  (hx : ∀ (r s : OrderDual ℕ) (f : r ⟶ s), S.X₃.map f (x r) = x s)

/-- **The actual finite middle-fiber image.** In the original short exact module
tower, for $r\le s$ and compatible $x_j\in I_j$, take the original image of
$\{m\in M_s\mid p_s(m)=x_s\}$ under $M(s\to r)$. -/
def sequentialActualMiddleFiberImage (x : ∀ r : OrderDual ℕ, S.X₃.obj r)
    (r s : ℕ) (hrs : r ≤ s) :
    Set (S.X₂.obj (r : OrderDual ℕ)) :=
  Set.image (S.X₂.map (@homOfLE (OrderDual ℕ) _ s r hrs))
    {m : S.X₂.obj (s : OrderDual ℕ) | (S.g.app (s : OrderDual ℕ)) m = x (s : OrderDual ℕ)}

include hS hx in
/-- **Stable actual kernel images identify finite middle-fiber images.** For
$r\le N\le t$, if the actual images $K_t\to K_r$ and $K_N\to K_r$ agree, the
original images of the prescribed fibers from stages $t$ and $N$ also agree.
Their common finite center is supplied by an original stage-$t$ lift.

Source: derived here. -/
lemma sequentialActualMiddleFiberImage_eq_of_kernelImage_eq
    (r N t : ℕ) (hrN : r ≤ N) (hNt : N ≤ t)
    (hkernel : LinearMap.range (S.X₁.map (@homOfLE (OrderDual ℕ) _ t r (Nat.le_trans hrN hNt))).hom =
      LinearMap.range (S.X₁.map (@homOfLE (OrderDual ℕ) _ N r hrN)).hom) :
    sequentialActualMiddleFiberImage S x r t (Nat.le_trans hrN hNt) =
      sequentialActualMiddleFiberImage S x r N hrN := by
  let tt : OrderDual ℕ := t
  let nn : OrderDual ℕ := N
  let rr : OrderDual ℕ := r
  let a : @Quiver.Hom (OrderDual ℕ) inferInstance tt nn := @homOfLE (OrderDual ℕ) _ tt nn hNt
  let b : @Quiver.Hom (OrderDual ℕ) inferInstance nn rr := @homOfLE (OrderDual ℕ) _ nn rr hrN
  let c : @Quiver.Hom (OrderDual ℕ) inferInstance tt rr :=
    @homOfLE (OrderDual ℕ) _ tt rr (Nat.le_trans hrN hNt)
  have hc : a ≫ b = c := Subsingleton.elim _ _
  have evaluationZero (j : OrderDual ℕ) :
      ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj j).PreservesZeroMorphisms := by
    refine ⟨?_⟩
    intro X Y
    change (0 : X ⟶ Y).app j = (0 : X.obj j ⟶ Y.obj j)
    rfl
  letI : ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj tt).PreservesZeroMorphisms :=
    evaluationZero tt
  letI : ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj nn).PreservesZeroMorphisms :=
    evaluationZero nn
  letI : ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj rr).PreservesZeroMorphisms :=
    evaluationZero rr
  have evaluationFiniteLimits (j : OrderDual ℕ) :
      PreservesFiniteLimits ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj j) := by
    refine ⟨?_⟩
    intro J _ _
    exact evaluation_preservesLimitsOfShape (J := J) (K := OrderDual ℕ)
      (C := ModuleCat.{u} R) j
  have evaluationFiniteColimits (j : OrderDual ℕ) :
      PreservesFiniteColimits ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj j) := by
    refine ⟨?_⟩
    intro J _ _
    exact evaluation_preservesColimitsOfShape (J := J) (K := OrderDual ℕ)
      (C := ModuleCat.{u} R) j
  letI : PreservesFiniteLimits ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj tt) :=
    evaluationFiniteLimits tt
  letI : PreservesFiniteColimits ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj tt) :=
    evaluationFiniteColimits tt
  letI : PreservesFiniteLimits ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj nn) :=
    evaluationFiniteLimits nn
  letI : PreservesFiniteColimits ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj nn) :=
    evaluationFiniteColimits nn
  let α := S.mapNatTrans ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).map a)
  let β := S.mapNatTrans ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).map b)
  have ht := hS.map_of_exact ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj tt)
  have hN := hS.map_of_exact ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj nn)
  obtain ⟨m₀, hm₀⟩ := ht.moduleCat_surjective_g (x tt)
  let m : S.X₂.obj tt := m₀
  have hm : (S.g.app tt).hom m = x tt := hm₀
  have hmap₁ : (S.X₁.map a ≫ S.X₁.map b : S.X₁.obj tt ⟶ S.X₁.obj rr) = S.X₁.map c :=
    (S.X₁.map_comp a b).symm.trans
      (congrArg (fun f : @Quiver.Hom (OrderDual ℕ) inferInstance tt rr => S.X₁.map f) hc)
  have hk : LinearMap.range (α ≫ β).τ₁.hom = LinearMap.range β.τ₁.hom := by
    change LinearMap.range (S.X₁.map a ≫ S.X₁.map b).hom = LinearMap.range (S.X₁.map b).hom
    exact (congrArg (fun f : S.X₁.obj tt ⟶ S.X₁.obj rr => LinearMap.range f.hom) hmap₁).trans
      hkernel
  have h := ShortComplex.finiteFiberImage_comp_eq_of_stable_kernelImage
    (S.map ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj tt))
    (S.map ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj rr))
    (S.map ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj nn))
    ht.exact hN.exact α β m hk
  let imageFromT (value : S.X₃.obj tt) : Set (S.X₂.obj rr) :=
    Set.image (S.X₂.map a ≫ S.X₂.map b) {z : S.X₂.obj tt | (S.g.app tt).hom z = value}
  let imageFromN (value : S.X₃.obj nn) : Set (S.X₂.obj rr) :=
    Set.image (S.X₂.map b) {z : S.X₂.obj nn | (S.g.app nn).hom z = value}
  change imageFromT ((S.g.app tt).hom m) = imageFromN ((S.X₃.map a).hom ((S.g.app tt).hom m)) at h
  have hTarget : (S.X₃.map a).hom ((S.g.app tt).hom m) = x nn :=
    (congrArg (fun z : S.X₃.obj tt => (S.X₃.map a).hom z) hm).trans (hx tt nn a)
  have hImages : imageFromT (x tt) = imageFromN (x nn) :=
    (congrArg imageFromT hm).symm.trans (h.trans (congrArg imageFromN hTarget))
  have hmap₂ : (S.X₂.map a ≫ S.X₂.map b : S.X₂.obj tt ⟶ S.X₂.obj rr) = S.X₂.map c :=
    (S.X₂.map_comp a b).symm.trans
      (congrArg (fun f : @Quiver.Hom (OrderDual ℕ) inferInstance tt rr => S.X₂.map f) hc)
  have hImageMap : imageFromT (x tt) =
      sequentialActualMiddleFiberImage S x r t (Nat.le_trans hrN hNt) :=
    congrArg (fun f : S.X₂.obj tt ⟶ S.X₂.obj rr =>
      Set.image f {z : S.X₂.obj tt | (S.g.app tt).hom z = x tt}) hmap₂
  exact hImageMap.symm.trans hImages

include hS hx in
/-- **Finite actual kernel-image stabilization yields compatible original lifts.**
For the native short exact module tower and compatible $x_r\in I_r$, give stages
$N(r)\ge r$ such that $\operatorname{im}(K_s\to K_r)$ is unchanged for
$s\ge N(r)$. Then there are $m_r\in M_r$ with $p_r(m_r)=x_r$ and
$M(r+1\to r)m_{r+1}=m_r$ for every original $r$.

Source: derived here. -/
lemma sequentialShortExact_compatibleLifts_of_finiteKernelImageStabilization
    (N : ℕ → ℕ) (hN : ∀ r, r ≤ N r)
    (hkernel : ∀ r s : ℕ, ∀ hs : N r ≤ s,
      LinearMap.range (S.X₁.map (@homOfLE (OrderDual ℕ) _ s r (Nat.le_trans (hN r) hs))).hom =
      LinearMap.range (S.X₁.map (@homOfLE (OrderDual ℕ) _ (N r) r (hN r))).hom) :
    ∃ m : ∀ r : ℕ, S.X₂.obj (r : OrderDual ℕ),
      (∀ r : ℕ, (S.g.app (r : OrderDual ℕ)) (m r) = x (r : OrderDual ℕ)) ∧
        ∀ r : ℕ, S.X₂.map (@homOfLE (OrderDual ℕ) _ (r + 1 : ℕ) r (Nat.le_succ r))
          (m (r + 1)) = m r := by
  let F := sequentialActualLiftFiberFunctor S x hx
  have hn : ∀ r : ℕ, Nonempty (F.obj (r : OrderDual ℕ)) :=
    fun r => sequentialActualLiftFiberFunctor_nonempty S x hx hS (r : OrderDual ℕ)
  have hstable : ∀ r s : ℕ, ∀ hs : N r ≤ s,
      Set.range (F.map (@homOfLE (OrderDual ℕ) _ s r (Nat.le_trans (hN r) hs))) =
      Set.range (F.map (@homOfLE (OrderDual ℕ) _ (N r) r (hN r))) := by
    intro r s hs
    apply Set.ext
    intro y
    have h0 := sequentialActualLiftFiberFunctor_range_iff S x hx
      (@homOfLE (OrderDual ℕ) _ s r (Nat.le_trans (hN r) hs)) y
    have h1 := sequentialActualLiftFiberFunctor_range_iff S x hx
      (@homOfLE (OrderDual ℕ) _ (N r) r (hN r)) y
    have hI := sequentialActualMiddleFiberImage_eq_of_kernelImage_eq S hS x hx
      r (N r) s (hN r) hs (hkernel r s hs)
    constructor
    · intro hy
      have hm := h0.1 hy
      change y.val ∈ sequentialActualMiddleFiberImage S x r s (Nat.le_trans (hN r) hs) at hm
      rw [hI] at hm
      exact h1.2 hm
    · intro hy
      have hm := h1.1 hy
      change y.val ∈ sequentialActualMiddleFiberImage S x r (N r) (hN r) at hm
      rw [← hI] at hm
      exact h0.2 hm
  let G : ℕᵒᵖ ⥤ Type u := (orderDualEquivalence ℕ).inverse ⋙ F
  have hG : G.IsMittagLeffler :=
    (Functor.isSequentialMittagLeffler_iff_range_stabilizes G).2
      (fun r => ⟨N r, hN r, fun s hs => hstable r s hs⟩)
  have : ∀ j : ℕᵒᵖ, Nonempty (G.obj j) := fun j => hn j.unop
  obtain ⟨m⟩ := G.nonempty_sections_of_isMittagLeffler hG
  refine ⟨fun r => (m.val (Opposite.op r)).val, fun r => (m.val (Opposite.op r)).property, ?_⟩
  intro r
  exact congrArg Subtype.val (m.property (homOfLE (Nat.le_succ r)).op)

end CategoryTheory.Limits
