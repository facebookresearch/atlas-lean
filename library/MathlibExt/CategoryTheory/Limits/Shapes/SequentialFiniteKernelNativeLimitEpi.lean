/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialShortExactFiniteKernelImages
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialShortExactNativeLimitEpi
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Explicit finite kernel-image schedules lift the original native limit

For the actual short exact $R$-module tower $0\to K\to M\to I\to0$, give stages
$N(r)\ge r$ at which the original finite images $K_s\to K_r$ stabilize. A native
limit element of $I$ supplies its original compatible target values. The actual
fiber-image criterion produces compatible original middle values; native type
limits and the native forgetful limit comparison realize them in $\lim M$.
The same original $\operatorname{limMap}$ then maps that value to the prescribed
limit element. Thus its epimorphism is earned from finite kernel-image data.

Neither epic kernel bonding maps, a limit lift nor a derived-limit vanishing
condition is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR u

namespace CategoryTheory.Limits

variable {R : Type uR} [Ring R]

/-- **Stable actual kernel images make the original native limit map epic.**
Let $R$ be a ring and $S=(0\to K\to M\xrightarrow{p}I\to0)$ an actual short exact
module diagram on $\mathbb N^{\mathrm{op}}$. Give stages $N(r)\ge r$ for which
$\operatorname{im}(K_s\to K_r)=\operatorname{im}(K_{N(r)}\to K_r)$ whenever
$s\ge N(r)$. Then $\operatorname{limMap}(p):\lim M\to\lim I$ is epic.

Source: derived here. -/
lemma nativeSequentialLimitMap_epi_of_finiteKernelImageStabilization
    (S : ShortComplex (OrderDual ℕ ⥤ ModuleCat.{u} R)) (hS : S.ShortExact)
    (N : ℕ → ℕ) (hN : ∀ r, r ≤ N r)
    (hkernel : ∀ r s : ℕ, ∀ hs : N r ≤ s,
      LinearMap.range (S.X₁.map (@homOfLE (OrderDual ℕ) _ s r (Nat.le_trans (hN r) hs))).hom =
      LinearMap.range (S.X₁.map (@homOfLE (OrderDual ℕ) _ (N r) r (hN r))).hom) :
    Epi (limMap S.g) := by
  apply (ModuleCat.epi_iff_surjective (limMap S.g)).2
  intro x
  let xv (r : OrderDual ℕ) := limit.π S.X₃ r x
  have hx : ∀ (r s : OrderDual ℕ) (f : @Quiver.Hom (OrderDual ℕ) inferInstance r s),
      S.X₃.map f (xv r) = xv s := by
    intro r s f
    have h := congrArg
      (fun k : limit S.X₃ ⟶ S.X₃.obj s => k.hom x) (limit.w S.X₃ f)
    exact h
  obtain ⟨m, hm, hmbond⟩ := sequentialShortExact_compatibleLifts_of_finiteKernelImageStabilization
    S hS xv hx N hN hkernel
  let mt : ∀ r : OrderDual ℕ, (S.X₂ ⋙ forget (ModuleCat R)).obj r := fun r => m (r : ℕ)
  have hmt : ∀ (r s : OrderDual ℕ) (f : @Quiver.Hom (OrderDual ℕ) inferInstance r s),
      (S.X₂ ⋙ forget (ModuleCat R)).map f (mt r) = mt s :=
    originalSequentialValues_compatible_all_arrows S.X₂ m hmbond
  let t := Types.Limit.mk (S.X₂ ⋙ forget (ModuleCat R)) mt hmt
  let e := preservesLimitIso (forget (ModuleCat R)) S.X₂
  let z : ↑(limit S.X₂) := ConcreteCategory.hom e.inv t
  have hz : ∀ r : OrderDual ℕ, limit.π S.X₂ r z = m (r : ℕ) := by
    intro r
    have h := congrArg
      (fun f : limit (S.X₂ ⋙ forget (ModuleCat R)) ⟶ (S.X₂ ⋙ forget (ModuleCat R)).obj r => f t)
      (preservesLimitIso_inv_π (forget (ModuleCat R)) S.X₂ r)
    change limit.π S.X₂ r z = limit.π (S.X₂ ⋙ forget (ModuleCat R)) r t at h
    exact h.trans (Types.Limit.π_mk (S.X₂ ⋙ forget (ModuleCat R)) mt hmt r)
  refine ⟨z, ?_⟩
  apply Concrete.limit_ext S.X₃ ((limMap S.g) z) x
  intro r
  have h := congrArg
    (fun f : limit S.X₂ ⟶ S.X₃.obj r => f.hom z) (limMap_π S.g r)
  change limit.π S.X₃ r ((limMap S.g) z) =
    (S.g.app r) (limit.π S.X₂ r z) at h
  exact h.trans
    ((congrArg (fun v : S.X₂.obj r => (S.g.app r).hom v) (hz r)).trans (hm (OrderDual.ofDual r)))

end CategoryTheory.Limits
