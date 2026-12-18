/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialActualLiftFiberFunctor
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteImageCompatibleValues
public import MathlibExt.Algebra.Homology.ShortComplexFiniteFiberImages

/-!
# Actual finite kernel images control compatible middle lifts

For a native short exact module diagram $0\to K\to M\to I\to0$, prescribe a
compatible original family $x_r\in I_r$. Its actual middle fibers form the
restricted native Type-valued diagram. The finite image of each fiber is a
translate of the corresponding finite image of the actual kernel map.

An explicit schedule of stable kernel images therefore gives stable finite
images of the actual fibers. Their nonemptiness follows from the original epic
projections. The finite-image compatible-value criterion constructs original
middle representatives with exactly the prescribed target values. No epic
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

local instance actualShortExact_f_mono : Mono S.f := hS.mono_f
local instance actualShortExact_g_epi : Epi S.g := hS.epi_g
local notation "ev" r => (evaluation (OrderDual ℕ) (ModuleCat R)).obj (r : OrderDual ℕ)

/-- **The actual finite middle-fiber image.** In the original short exact module
tower, for $r\le s$ and compatible $x_j\in I_j$, take the original image of
$\{m\in M_s\mid p_s(m)=x_s\}$ under $M(s\to r)$.

Source: derived here. -/
def sequentialActualMiddleFiberImage (r s : ℕ) (hrs : r ≤ s) :
    Set (S.X₂.obj (r : OrderDual ℕ)) :=
  Set.image (S.X₂.map (homOfLE hrs : (s : OrderDual ℕ) ⟶ (r : OrderDual ℕ)))
    {m : S.X₂.obj (s : OrderDual ℕ) | (S.g.app (s : OrderDual ℕ)) m = x (s : OrderDual ℕ)}

/-- **Stable actual kernel images identify finite middle-fiber images.** For
$r\le N\le t$, if the actual images $K_t\to K_r$ and $K_N\to K_r$ agree, the
original images of the prescribed fibers from stages $t$ and $N$ also agree.
Their common finite center is supplied by an original stage-$t$ lift.

Source: derived here. -/
lemma sequentialActualMiddleFiberImage_eq_of_kernelImage_eq
    (r N t : ℕ) (hrN : r ≤ N) (hNt : N ≤ t)
    (hkernel : LinearMap.range (S.X₁.map (homOfLE (le_trans hrN hNt) :
        (t : OrderDual ℕ) ⟶ (r : OrderDual ℕ))).hom =
      LinearMap.range (S.X₁.map (homOfLE hrN :
        (N : OrderDual ℕ) ⟶ (r : OrderDual ℕ))).hom) :
    sequentialActualMiddleFiberImage S x r t (le_trans hrN hNt) =
      sequentialActualMiddleFiberImage S x r N hrN := by
  let a : (t : OrderDual ℕ) ⟶ (N : OrderDual ℕ) := homOfLE hNt
  let b : (N : OrderDual ℕ) ⟶ (r : OrderDual ℕ) := homOfLE hrN
  let c : (t : OrderDual ℕ) ⟶ (r : OrderDual ℕ) := homOfLE (le_trans hrN hNt)
  have hc : a ≫ b = c := Subsingleton.elim _ _
  let α := S.mapNatTrans ((evaluation (OrderDual ℕ) (ModuleCat R)).map a)
  let β := S.mapNatTrans ((evaluation (OrderDual ℕ) (ModuleCat R)).map b)
  have ht := hS.map (ev t)
  have hN := hS.map (ev N)
  obtain ⟨m, hm⟩ := ht.moduleCat_surjective_g (x (t : OrderDual ℕ))
  have hk : LinearMap.range (α ≫ β).τ₁.hom = LinearMap.range β.τ₁.hom := by
    change LinearMap.range (S.X₁.map a ≫ S.X₁.map b).hom =
      LinearMap.range (S.X₁.map b).hom
    rw [← S.X₁.map_comp, hc]
    exact hkernel
  have h := ShortComplex.finiteFiberImage_comp_eq_of_stable_kernelImage
    (S.map (ev t)) (S.map (ev r)) (S.map (ev N)) ht.exact hN.exact α β m hk
  change Set.image (S.X₂.map a ≫ S.X₂.map b)
      {z : S.X₂.obj (t : OrderDual ℕ) | (S.g.app (t : OrderDual ℕ)) z =
        (S.g.app (t : OrderDual ℕ)) m} =
    Set.image (S.X₂.map b)
      {z : S.X₂.obj (N : OrderDual ℕ) | (S.g.app (N : OrderDual ℕ)) z =
        S.X₃.map a ((S.g.app (t : OrderDual ℕ)) m)} at h
  rw [hm, hx (t : OrderDual ℕ) (N : OrderDual ℕ) a] at h
  rw [← S.X₂.map_comp, hc] at h
  exact h

/-- **Finite actual kernel-image stabilization yields compatible original lifts.**
For the native short exact module tower and compatible $x_r\in I_r$, give stages
$N(r)\ge r$ such that $\operatorname{im}(K_s\to K_r)$ is unchanged for
$s\ge N(r)$. Then there are $m_r\in M_r$ with $p_r(m_r)=x_r$ and
$M(r+1\to r)m_{r+1}=m_r$ for every original $r$.

Source: derived here. -/
lemma sequentialShortExact_compatibleLifts_of_finiteKernelImageStabilization
    (N : ℕ → ℕ) (hN : ∀ r, r ≤ N r)
    (hkernel : ∀ r s : ℕ, ∀ hs : N r ≤ s,
      LinearMap.range (S.X₁.map (homOfLE (le_trans (hN r) hs) :
        (s : OrderDual ℕ) ⟶ (r : OrderDual ℕ))).hom =
      LinearMap.range (S.X₁.map (homOfLE (hN r) :
        (N r : OrderDual ℕ) ⟶ (r : OrderDual ℕ))).hom) :
    ∃ m : ∀ r : ℕ, S.X₂.obj (r : OrderDual ℕ),
      (∀ r, (S.g.app (r : OrderDual ℕ)) (m r) = x (r : OrderDual ℕ)) ∧
        ∀ r, S.X₂.map (homOfLE (Nat.le_succ r) :
          (r + 1 : OrderDual ℕ) ⟶ (r : OrderDual ℕ)) (m (r + 1)) = m r := by
  let F := sequentialActualLiftFiberFunctor S x hx
  have hn : ∀ r : ℕ, Nonempty (F.obj (r : OrderDual ℕ)) :=
    fun r => sequentialActualLiftFiberFunctor_nonempty S x hx hS (r : OrderDual ℕ)
  have hstable : ∀ r s : ℕ, ∀ hs : N r ≤ s,
      Set.range (F.map (homOfLE (le_trans (hN r) hs) :
        (s : OrderDual ℕ) ⟶ (r : OrderDual ℕ))) =
      Set.range (F.map (homOfLE (hN r) :
        (N r : OrderDual ℕ) ⟶ (r : OrderDual ℕ))) := by
    intro r s hs
    apply Set.ext
    intro y
    have h0 := sequentialActualLiftFiberFunctor_range_iff S x hx
      (homOfLE (le_trans (hN r) hs) : (s : OrderDual ℕ) ⟶ (r : OrderDual ℕ)) y
    have h1 := sequentialActualLiftFiberFunctor_range_iff S x hx
      (homOfLE (hN r) : (N r : OrderDual ℕ) ⟶ (r : OrderDual ℕ)) y
    have hI := sequentialActualMiddleFiberImage_eq_of_kernelImage_eq S hS x hx
      r (N r) s (hN r) hs (hkernel r s hs)
    constructor
    · intro hy
      have hm := h0.1 hy
      change y.val ∈ sequentialActualMiddleFiberImage S x r s (le_trans (hN r) hs) at hm
      rw [hI] at hm
      exact h1.2 hm
    · intro hy
      have hm := h1.1 hy
      change y.val ∈ sequentialActualMiddleFiberImage S x r (N r) (hN r) at hm
      rw [← hI] at hm
      exact h0.2 hm
  obtain ⟨m, hm⟩ := sequentialCompatibleValues_of_finiteImageStabilization F N hN hn hstable
  refine ⟨fun r => (m r).val, fun r => (m r).property, ?_⟩
  intro r
  exact congrArg Subtype.val (hm r)

end CategoryTheory.Limits
