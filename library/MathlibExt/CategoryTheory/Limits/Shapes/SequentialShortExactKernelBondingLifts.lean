/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.Tactic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Actual short-exact diagram lifts from surjective kernel bonding maps

Let $0\to K\xrightarrow{i}M\xrightarrow{p}I\to0$ be a short exact diagram of
$R$-module towers on $\mathbb N^{\mathrm{op}}$. A compatible family $x_r\in I_r$
has pointwise lifts. The bonding error of any next pointwise lift lies in the
actual kernel image $i_r(K_r)$. If the original bonding map $K_{r+1}\to K_r$ is
surjective, lift that error and subtract its image from the next lift. This
retains $x_{r+1}$ and gives exact compatibility with the preceding middle term.
Natural-number recursion constructs compatible middle lifts of every $x_r$.

The condition is on the actual kernel bonding maps. It is not an assumption
that the map on limits is surjective.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uR u

variable {R : Type uR} [Ring R]

/-- **The actual consecutive tower arrow.** For $r\in\mathbb N$, let
$\rho_r:(r+1)\to r$ be the unique arrow in $\mathbb N^{\mathrm{op}}$ corresponding
to the original inequality $r\le r+1$. -/
def originalSequentialBondArrow (r : ℕ) :
    @Quiver.Hom (OrderDual ℕ) inferInstance (r + 1 : ℕ) r :=
  @homOfLE (OrderDual ℕ) _ (r + 1 : ℕ) r (Nat.le_succ r)

variable (S : ShortComplex (OrderDual ℕ ⥤ ModuleCat.{u} R)) (hS : S.ShortExact)

include hS in
private lemma evaluatedShortExact (j : OrderDual ℕ) :
    (ShortComplex.mk (S.f.app j) (S.g.app j) (by
      exact congrArg (fun f : S.X₁ ⟶ S.X₃ => f.app j) S.zero)).ShortExact := by
  letI : ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj j).PreservesZeroMorphisms := by
    refine ⟨?_⟩
    intro X Y
    change (0 : X ⟶ Y).app j = (0 : X.obj j ⟶ Y.obj j)
    rfl
  letI : PreservesFiniteLimits ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj j) := by
    refine ⟨?_⟩
    intro J _ _
    exact evaluation_preservesLimitsOfShape (J := J) (K := OrderDual ℕ)
      (C := ModuleCat.{u} R) j
  letI : PreservesFiniteColimits ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj j) := by
    refine ⟨?_⟩
    intro J _ _
    exact evaluation_preservesColimitsOfShape (J := J) (K := OrderDual ℕ)
      (C := ModuleCat.{u} R) j
  exact hS.map_of_exact ((evaluation (OrderDual ℕ) (ModuleCat.{u} R)).obj j)

include hS in
/-- **An actual finite bonding error has a kernel primitive.** Let $R$ be a
ring and $S=(0\to K\xrightarrow{i}M\xrightarrow{p}I\to0)$ an actual short exact
module tower, with consecutive maps $\rho_K,\rho_M,\rho_I$. For
$m\in M_{r+1}$ and $z\in M_r$, assume $\rho_I(p_{r+1}m)=p_rz$. Then
$\exists k\in K_r,\ i_rk=\rho_Mm-z$.

Source: derived here. -/
lemma originalSequentialBondingError_kernelPrimitive (r : ℕ)
    (m : S.X₂.obj (r + 1 : ℕ)) (z : S.X₂.obj (r : OrderDual ℕ))
    (hcompat : (S.X₃.map (originalSequentialBondArrow r)) ((S.g.app (r + 1 : ℕ)) m) =
      (S.g.app (r : OrderDual ℕ)) z) :
    ∃ k : S.X₁.obj (r : OrderDual ℕ),
      (S.f.app (r : OrderDual ℕ)) k = (S.X₂.map (originalSequentialBondArrow r)) m - z := by
  let k : OrderDual ℕ := r
  have hs := evaluatedShortExact S hS k
  have he : LinearMap.range (S.f.app k).hom = LinearMap.ker (S.g.app k).hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 hs.exact
  have hn := congrArg
    (fun f : S.X₂.obj (r + 1 : ℕ) ⟶ S.X₃.obj (r : OrderDual ℕ) => f.hom m)
    (S.g.naturality (originalSequentialBondArrow r))
  change (S.g.app (r : OrderDual ℕ)) ((S.X₂.map (originalSequentialBondArrow r)) m) =
    (S.X₃.map (originalSequentialBondArrow r)) ((S.g.app (r + 1 : ℕ)) m) at hn
  have hk : (S.X₂.map (originalSequentialBondArrow r)) m - z ∈ LinearMap.ker (S.g.app (r : OrderDual ℕ)).hom := by
    rw [LinearMap.mem_ker, map_sub]
    change (S.g.app (r : OrderDual ℕ)) ((S.X₂.map (originalSequentialBondArrow r)) m) -
      (S.g.app (r : OrderDual ℕ)) z = 0
    rw [hn, hcompat, sub_self]
  rw [← he] at hk
  exact hk

include hS in
/-- **Lifting an actual kernel error corrects the next representative.** Let
$R$ be a ring and $S=(0\to K\xrightarrow{i}M\xrightarrow{p}I\to0)$ an actual
short exact module tower, with consecutive maps $\rho_K,\rho_M,\rho_I$. For
$x\in I_{r+1}$, $y\in I_r$ and $z\in M_r$, assume $\rho_Ix=y$, $p_rz=y$, and
surjectivity of the actual $\rho_K:K_{r+1}\to K_r$. Then
$\exists z'\in M_{r+1},\ p_{r+1}z'=x\ \wedge\ \rho_Mz'=z$.

Source: derived here. -/
lemma originalSequentialMiddleLift_correct (r : ℕ)
    (x : S.X₃.obj (r + 1 : ℕ)) (y : S.X₃.obj (r : OrderDual ℕ))
    (hxy : (S.X₃.map (originalSequentialBondArrow r)) x = y)
    (z : S.X₂.obj (r : OrderDual ℕ)) (hz : (S.g.app (r : OrderDual ℕ)) z = y)
    (hkernel : Function.Surjective (S.X₁.map (originalSequentialBondArrow r))) :
    ∃ z' : S.X₂.obj (r + 1 : ℕ),
      (S.g.app (r + 1 : ℕ)) z' = x ∧ (S.X₂.map (originalSequentialBondArrow r)) z' = z := by
  let j : OrderDual ℕ := (r + 1 : ℕ)
  let k : OrderDual ℕ := r
  have hs := evaluatedShortExact S hS j
  obtain ⟨m₀, hm₀⟩ := hs.moduleCat_surjective_g x
  let m : S.X₂.obj j := m₀
  have hm : (S.g.app j).hom m = x := hm₀
  have hcompat : (S.X₃.map (originalSequentialBondArrow r)).hom ((S.g.app j).hom m) =
      (S.g.app k).hom z :=
    (congrArg (fun v : S.X₃.obj j => (S.X₃.map (originalSequentialBondArrow r)).hom v) hm).trans
      (hxy.trans hz.symm)
  obtain ⟨kerr, hk⟩ := originalSequentialBondingError_kernelPrimitive S hS r m z hcompat
  obtain ⟨k', hk'⟩ := hkernel kerr
  have hf := congrArg
    (fun f : S.X₁.obj (r + 1 : ℕ) ⟶ S.X₂.obj (r : OrderDual ℕ) => f.hom k')
    (S.f.naturality (originalSequentialBondArrow r))
  change (S.f.app (r : OrderDual ℕ)) ((S.X₁.map (originalSequentialBondArrow r)) k') =
    (S.X₂.map (originalSequentialBondArrow r)) ((S.f.app (r + 1 : ℕ)) k') at hf
  have hg : (S.g.app (r + 1 : ℕ)) ((S.f.app (r + 1 : ℕ)) k') = 0 := by
    have h := congrArg
      (fun f : S.X₁ ⟶ S.X₃ => (f.app (r + 1 : ℕ)).hom k') S.zero
    exact h
  have hf' : (S.X₂.map (originalSequentialBondArrow r)) ((S.f.app (r + 1 : ℕ)) k') = (S.X₂.map (originalSequentialBondArrow r)) m - z := by
    rw [← hf, hk', hk]
  refine ⟨m - (S.f.app (r + 1 : ℕ)) k', ?_, ?_⟩
  · change (S.g.app j).hom (m - (S.f.app j).hom k') = x
    have hg' : (S.g.app j).hom ((S.f.app j).hom k') = 0 := hg
    rw [map_sub, hm, hg', sub_zero]
  · rw [map_sub, hf']
    abel

include hS in
/-- **Compatible targets have compatible actual middle lifts.** Let $R$ be a
ring and $S=(0\to K\xrightarrow{i}M\xrightarrow{p}I\to0)$ an actual short exact
module tower. Assume every original $\rho_K:K_{r+1}\to K_r$ is epic. If
$x_r\in I_r$ satisfy $\rho_Ix_{r+1}=x_r$, then there are $z_r\in M_r$ with
$p_rz_r=x_r$ and $\rho_Mz_{r+1}=z_r$ for every original index $r$.

Source: derived here. -/
lemma originalSequentialShortExact_compatibleLifts
    (x : ∀ r : ℕ, S.X₃.obj (r : OrderDual ℕ))
    (hx : ∀ r, (S.X₃.map (originalSequentialBondArrow r)) (x (r + 1)) = x r)
    (hkernel : ∀ r, Epi (S.X₁.map (originalSequentialBondArrow r))) :
    ∃ z : ∀ r : ℕ, S.X₂.obj (r : OrderDual ℕ),
      (∀ r, (S.g.app (r : OrderDual ℕ)) (z r) = x r) ∧
        ∀ r, (S.X₂.map (originalSequentialBondArrow r)) (z (r + 1)) = z r := by
  classical
  let P (r : ℕ) := {z : S.X₂.obj (r : OrderDual ℕ) //
    (S.g.app (r : OrderDual ℕ)) z = x r}
  let j₀ : OrderDual ℕ := (0 : ℕ)
  obtain ⟨z0, hz0⟩ := (evaluatedShortExact S hS j₀).moduleCat_surjective_g (x 0)
  let start : P 0 := ⟨z0, hz0⟩
  have hstep (r : ℕ) (z : P r) :
      ∃ z' : P (r + 1), (S.X₂.map (originalSequentialBondArrow r)) z'.val = z.val := by
    obtain ⟨z', hclass, hbond⟩ := originalSequentialMiddleLift_correct S hS r
      (x (r + 1)) (x r) (hx r) z.val z.property
      ((ModuleCat.epi_iff_surjective (S.X₁.map (originalSequentialBondArrow r))).1 (hkernel r))
    exact ⟨⟨z', hclass⟩, hbond⟩
  let next (r : ℕ) (z : P r) : P (r + 1) := Classical.choose (hstep r z)
  let z : ∀ r, P r := Nat.rec start (fun r zr => next r zr)
  refine ⟨fun r => (z r).val, fun r => (z r).property, ?_⟩
  intro r
  change (S.X₂.map (originalSequentialBondArrow r)) (next r (z r)).val = (z r).val
  exact Classical.choose_spec (hstep r (z r))

end CategoryTheory.Limits
