/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr
import MathlibExt.Analysis.Convex.FirstOrderCondition
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Global and domestic social costs of carbon

Countries `i` emit `x i` and get the benefit `B i (x i)`. Global emissions `X = ∑ᵢ x i` cause
country `i` the damage `α i * X`. The domestic social cost of carbon of country `i` is `α i`, and
the global social cost of carbon is `A = ∑ᵢ α i`. Aggregate surplus is `∑ᵢ B i (x i) - A * X`, and
country `i`'s net benefit is `B i (x i) - α i * X`.

When every benefit is differentiable with a strictly decreasing derivative on an open interval of
emissions, efficient emissions are those at which every country's marginal benefit equals the
global social cost of carbon, while in the emissions game each country's best response, whatever
the others emit, makes its marginal benefit equal to its domestic social cost of carbon. There is
at most one Nash equilibrium, and with at least two countries and positive damages every country
emits more in it than in any efficient profile.

## Main definitions

* `globalSocialCostOfCarbon α`: the global social cost of carbon `∑ᵢ α i`.
* `surplus B α x`: aggregate surplus.
* `netBenefit B α i x`: country `i`'s net benefit.
* `emissionsGame B α U hU`: the game in which country `i` chooses its emissions in `U i`.
* `emissionsDemand B U s`: a point `x ∈ U` with marginal benefit `B'(x) = s`, when one exists.

## Main results

* `efficient_and_nash_emissions`: efficiency, best responses and the Nash equilibrium, and
  over-emission in the Nash equilibrium.
* `hasDerivAt_emissionsDemand`: for benefits twice differentiable on an open interval `U` with
  `B'' < 0`, the emissions demand at each shadow value `s ∈ B'(U)` is the unique solution of
  `B'(x) = s`, and is differentiable there with derivative `1 / B''(x(s)) < 0`.

## References

* M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the
  Association of Environmental and Resource Economists* 5(3):673–694, 2018 (the version read: the
  published article, on the author's page), Sections 1, 2 and 3.
-/

@[expose] public section

open Set MathlibExt.GameTheory
open scoped Topology

namespace MathlibExt.Economics.SocialCostOfCarbon

variable {ι : Type*} [Fintype ι]

/-- **Global social cost of carbon.** For marginal damages $\alpha_i$ of global emissions to the
countries $i$, the global social cost of carbon is $A = \sum_i \alpha_i$; the domestic social cost
of carbon of country $i$ is $\alpha_i$ itself.

Source: introduced here, for the global and domestic social costs of carbon of M. J. Kotchen,
"Which social cost of carbon? A theoretical perspective", *Journal of the Association of
Environmental and Resource Economists* 5(3):673–694, 2018 (the version read: the published
article, on the author's page), Section 1, Definitions 1 and 2, which are stated there for
$n \ge 2$ countries with marginal damages $\alpha_i > 0$. -/
def globalSocialCostOfCarbon (α : ι → ℝ) : ℝ :=
  ∑ i, α i

/-- **Aggregate surplus of emissions.** For benefits $B_i$ of emissions and marginal damages
$\alpha_i$, the aggregate surplus of the emissions $x$ is $\sum_i B_i(x_i) - A \cdot X$, where
$A = \sum_i \alpha_i$ is the global social cost of carbon and $X = \sum_i x_i$ the global
emissions.

Source: introduced here, for the objective of problem (1) of M. J. Kotchen, "Which social cost
of carbon? A theoretical perspective", *Journal of the Association of Environmental and Resource
Economists* 5(3):673–694, 2018 (the version read: the published article, on the author's page),
Section 2, which is stated there in the shadow values $s_i$, with $x_i = x_i(s_i)$, for $n \ge 2$
countries with $\alpha_i > 0$ and benefits with $B_i' > 0$ and $B_i'' < 0$ (Section 1). -/
def surplus (B : ι → ℝ → ℝ) (α : ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, B i (x i) - globalSocialCostOfCarbon α * ∑ i, x i

/-- **Net benefit of a country.** For benefits $B_j$ of emissions and marginal damages $\alpha_j$,
the net benefit of country $i$ at the emissions $x$ is $B_i(x_i) - \alpha_i \cdot X$, where
$X = \sum_j x_j$ is the global emissions.

Source: introduced here, for the objective of problem (3) of M. J. Kotchen, "Which social cost
of carbon? A theoretical perspective", *Journal of the Association of Environmental and Resource
Economists* 5(3):673–694, 2018 (the version read: the published article, on the author's page),
Section 2, and for its values $\hat v_i$ and $v_i^\ast$ at the Nash and the efficient emissions in
Section 3, which are stated there in the shadow value $s_i$, with $x_i = x_i(s_i)$, for $n \ge 2$
countries with $\alpha_i > 0$ and benefits with $B_i' > 0$ and $B_i'' < 0$ (Section 1). -/
def netBenefit (B : ι → ℝ → ℝ) (α : ι → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  B i (x i) - α i * ∑ j, x j

/-- **Emissions game.** Each country $i$ chooses its emissions in a nonempty set $U_i$ of real
numbers, and its payoff is its net benefit $B_i(x_i) - \alpha_i \cdot X$, where $X$ is the global
emissions.

Source: introduced here, for the Nash problem (3) of M. J. Kotchen, "Which social cost of carbon?
A theoretical perspective", *Journal of the Association of Environmental and Resource
Economists* 5(3):673–694, 2018 (the version read: the published article, on the author's page),
Section 2, which is stated there for $n \ge 2$ countries with $\alpha_i > 0$ and benefits with
$B_i' > 0$ and $B_i'' < 0$ (Section 1), each choosing a shadow value $s_i$ on emissions, with
emissions $x_i(s_i)$, and taking the others' emissions as given. -/
def emissionsGame (B : ι → ℝ → ℝ) (α : ι → ℝ) (U : ι → Set ℝ) (hU : ∀ i, (U i).Nonempty) :
    StrategicGame ι (fun i => U i) where
  payoff i σ := netBenefit B α i fun j => σ j
  strategy_nonempty i := (hU i).to_subtype

-- Where `g` is differentiable with a strictly decreasing derivative on an open interval `U`, a
-- point `t` of `U` maximizes `g y - c * y` on `U` exactly when `g' t = c`. Public for the results
-- of `SocialCostOfCarbonInternalization` on the same model.
theorem forall_sub_mul_le_iff {g : ℝ → ℝ} {U : Set ℝ} (hUo : IsOpen U)
    (hUc : Convex ℝ U) (hg : DifferentiableOn ℝ g U) (hg' : StrictAntiOn (deriv g) U)
    {t c : ℝ} (ht : t ∈ U) : (∀ y ∈ U, g y - c * y ≤ g t - c * t) ↔ deriv g t = c := by
  have hdg : HasDerivAt g (deriv g t) t :=
    ((hg t ht).differentiableAt (hUo.mem_nhds ht)).hasDerivAt
  have hd : HasDerivAt (fun y => c * y - g y) (c - deriv g t) t := by
    have := ((hasDerivAt_id t).const_mul c).sub hdg
    rw [mul_one] at this
    exact this
  constructor
  · intro h
    have hmin : IsLocalMin (fun y => c * y - g y) t :=
      Filter.mem_of_superset (hUo.mem_nhds ht) fun y hy => by
        have := h y hy
        change c * t - g t ≤ c * y - g y
        linarith
    have := hmin.hasDerivAt_eq_zero hd
    linarith
  · intro hc y hy
    have hanti : StrictAntiOn (deriv g) (interior U) := by rwa [hUo.interior_eq]
    have hconc : ConcaveOn ℝ U g := (hanti.strictConcaveOn_of_deriv hUc hg.continuousOn).concaveOn
    have hconv : ConvexOn ℝ U (fun y => c * y - g y) := by
      have h1 := (LinearMap.convexOn (c • LinearMap.id : ℝ →ₗ[ℝ] ℝ) hUc).add hconc.neg
      convert h1 using 1
    have h0 : HasFDerivAt (fun y => c * y - g y) (0 : ℝ →L[ℝ] ℝ) t := by
      have := hd.hasFDerivAt
      rw [hc, sub_self] at this
      simpa using this
    have := MathlibExt.Analysis.Convex.FirstOrderCondition.isMinOn_of_hasFDerivAt_eq_zero hconv ht
      h0 hy
    change c * t - g t ≤ c * y - g y at this
    linarith

/-- Changing one coordinate of `x` changes a sum of coordinatewise terms by the change in that
coordinate's term. -/
private theorem sum_update_sub [DecidableEq ι] {S : ι → Type*} (f : ∀ i, S i → ℝ)
    (x : ∀ i, S i) (i : ι) (y : S i) :
    ∑ j, f j (Function.update x i y j) - ∑ j, f j (x j) = f i y - f i (x i) := by
  simp_rw [Function.apply_update f x i y]
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  ring

private theorem surplus_eq (B : ι → ℝ → ℝ) (α : ι → ℝ) (x : ι → ℝ) :
    surplus B α x = ∑ i, (B i (x i) - globalSocialCostOfCarbon α * x i) := by
  rw [surplus, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem isMaxOn_surplus_iff {B : ι → ℝ → ℝ} {α : ι → ℝ} {U : ι → Set ℝ}
    (hUo : ∀ i, IsOpen (U i)) (hUc : ∀ i, Convex ℝ (U i))
    (hB : ∀ i, DifferentiableOn ℝ (B i) (U i)) (hB' : ∀ i, StrictAntiOn (deriv (B i)) (U i))
    {x : ι → ℝ} (hx : x ∈ univ.pi U) :
    IsMaxOn (surplus B α) (univ.pi U) x ↔ ∀ i, deriv (B i) (x i) = globalSocialCostOfCarbon α := by
  classical
  set A := globalSocialCostOfCarbon α
  have hx' : ∀ i, x i ∈ U i := fun i => hx i (mem_univ i)
  constructor
  · intro hmax i
    refine (forall_sub_mul_le_iff (hUo i) (hUc i) (hB i) (hB' i) (hx' i)).1 fun y hy => ?_
    have hmem : Function.update x i y ∈ univ.pi U := by
      intro j _
      rcases eq_or_ne j i with rfl | hj
      · simpa using hy
      · simpa [Function.update_of_ne hj] using hx' j
    have hle : surplus B α (Function.update x i y) ≤ surplus B α x := hmax hmem
    rw [surplus_eq, surplus_eq] at hle
    have hd := sum_update_sub (fun j (t : ℝ) => B j t - A * t) x i y
    linarith
  · intro hfoc z hz
    have hz' : ∀ i, z i ∈ U i := fun i => hz i (mem_univ i)
    change surplus B α z ≤ surplus B α x
    rw [surplus_eq, surplus_eq]
    exact Finset.sum_le_sum fun i _ =>
      (forall_sub_mul_le_iff (hUo i) (hUc i) (hB i) (hB' i) (hx' i)).2 (hfoc i) (z i) (hz' i)

private theorem isBestResponse_iff [DecidableEq ι] {B : ι → ℝ → ℝ} {α : ι → ℝ}
    {U : ι → Set ℝ} (hUo : ∀ i, IsOpen (U i)) (hUc : ∀ i, Convex ℝ (U i))
    (hUn : ∀ i, (U i).Nonempty) (hB : ∀ i, DifferentiableOn ℝ (B i) (U i))
    (hB' : ∀ i, StrictAntiOn (deriv (B i)) (U i)) (σ : ∀ i, U i) (i : ι) (s : U i) :
    (emissionsGame B α U hUn).IsBestResponse i σ s ↔ deriv (B i) s = α i := by
  rw [← forall_sub_mul_le_iff (hUo i) (hUc i) (hB i) (hB' i) s.2]
  have key (t : U i) : (emissionsGame B α U hUn).payoff i (Function.update σ i t) ≤
      (emissionsGame B α U hUn).payoff i (Function.update σ i s) ↔
      B i t - α i * t ≤ B i s - α i * s := by
    have h := sum_update_sub (fun j (u : U j) => (u : ℝ)) (Function.update σ i s) i t
    simp only [Function.update_idem, Function.update_self] at h
    simp only [emissionsGame, netBenefit, Function.update_self]
    have h' : ∑ j, ((Function.update σ i t j : U j) : ℝ) =
        ∑ j, ((Function.update σ i s j : U j) : ℝ) + (t - s) := by linarith
    rw [h', mul_add, mul_sub]
    constructor <;> intro hle <;> linarith
  constructor
  · intro h y hy
    exact (key ⟨y, hy⟩).1 (h ⟨y, hy⟩)
  · intro h t
    exact (key t).2 (h t t.2)

/-- **Efficient and Nash emissions under global and domestic social costs of carbon.** Let finitely
many countries `i` choose emissions in nonempty open intervals `U i`, let each benefit `B i` be
differentiable on `U i` with a strictly decreasing derivative `B i'` there, and let `α i` be the
marginal damages. Write `A = ∑ᵢ α i` for the global social cost of carbon. Then:

1. *(Efficiency.)* Emissions `x` with `x i ∈ U i` for every `i` maximize the aggregate surplus
   `∑ᵢ B i (x i) - A * ∑ᵢ x i` over all such emissions if and only if `B i' (x i) = A` for every
   `i`.
2. *(Best responses.)* In the emissions game, whose payoffs are the net benefits
   `B i (x i) - α i * ∑ⱼ x j`, emissions `s ∈ U i` are a best response of country `i` to a profile
   `σ` if and only if `B i' s = α i`, whatever the other countries' emissions in `σ` are.
3. *(Nash equilibrium.)* A profile `σ` is a Nash equilibrium of the emissions game if and only if
   `B i' (σ i) = α i` for every `i`, and the game has at most one Nash equilibrium.
4. *(Over-emission.)* If there are at least two countries and every `α i > 0`, then for efficient
   emissions `x` as in part 1 and a Nash equilibrium `σ`, every country emits more in the
   equilibrium, `x i < σ i`, and so global emissions are larger, `∑ᵢ x i < ∑ᵢ σ i`.

Source's version: there are `n ≥ 2` countries with `αᵢ > 0`, and the benefits satisfy `Bᵢ' > 0`,
which is not used here, and `Bᵢ'' < 0`, which makes `Bᵢ'` strictly decreasing. Interior solutions
are assumed, and each country chooses a shadow value `sᵢ` on emissions, with emissions `xᵢ(sᵢ)`
given by `Bᵢ'(xᵢ(sᵢ)) = sᵢ`; here emissions are chosen directly in open intervals, where every
maximizer is interior. The source states the conditions `Bᵢ'(xᵢ*) = A` and `Bᵢ'(x̂ᵢ) = αᵢ` as
the ones that define the efficient emissions and the unique solution of each country's problem,
and the first inequality of part 4, for every country, from `sᵢ* = A > αᵢ = ŝᵢ` and
`xᵢ'(sᵢ) < 0`; the inequality for global emissions is derived here.

Source: M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the
Association of Environmental and Resource Economists* 5(3):673–694, 2018 (the version read: the
published article, on the author's page), Section 1 and Section 2, equations (1)–(4) and
footnote 7, which notes that the equilibrium emissions do not depend on the other countries'
emissions because damages are linear. -/
theorem efficient_and_nash_emissions [DecidableEq ι] {B : ι → ℝ → ℝ} {α : ι → ℝ}
    {U : ι → Set ℝ} (hUo : ∀ i, IsOpen (U i)) (hUc : ∀ i, Convex ℝ (U i))
    (hUn : ∀ i, (U i).Nonempty) (hB : ∀ i, DifferentiableOn ℝ (B i) (U i))
    (hB' : ∀ i, StrictAntiOn (deriv (B i)) (U i)) :
    (∀ x ∈ univ.pi U, IsMaxOn (surplus B α) (univ.pi U) x ↔
        ∀ i, deriv (B i) (x i) = globalSocialCostOfCarbon α) ∧
    (∀ (σ : ∀ i, U i) (i : ι) (s : U i),
        (emissionsGame B α U hUn).IsBestResponse i σ s ↔ deriv (B i) s = α i) ∧
    ((∀ σ : ∀ i, U i, (emissionsGame B α U hUn).IsNash σ ↔ ∀ i, deriv (B i) (σ i) = α i) ∧
      ∀ σ τ : ∀ i, U i, (emissionsGame B α U hUn).IsNash σ →
        (emissionsGame B α U hUn).IsNash τ → σ = τ) ∧
    (Nontrivial ι → (∀ i, 0 < α i) → ∀ x ∈ univ.pi U, ∀ σ : ∀ i, U i,
        IsMaxOn (surplus B α) (univ.pi U) x →
        (emissionsGame B α U hUn).IsNash σ → (∀ i, x i < σ i) ∧ ∑ i, x i < ∑ i, (σ i : ℝ)) := by
  have hbr := isBestResponse_iff (α := α) hUo hUc hUn hB hB'
  have hnash (σ : ∀ i, U i) :
      (emissionsGame B α U hUn).IsNash σ ↔ ∀ i, deriv (B i) (σ i) = α i :=
    forall_congr' fun i => hbr σ i (σ i)
  refine ⟨fun x hx => isMaxOn_surplus_iff hUo hUc hB hB' hx, hbr, ⟨hnash, ?_⟩, ?_⟩
  · intro σ τ hσ hτ
    funext i
    exact Subtype.ext ((hB' i).injOn (σ i).2 (τ i).2
      (((hnash σ).1 hσ i).trans ((hnash τ).1 hτ i).symm))
  · intro hnt hα x hx σ hmax hσ
    have hx' : ∀ i, x i ∈ U i := fun i => hx i (mem_univ i)
    have hfoc := (isMaxOn_surplus_iff hUo hUc hB hB' hx).1 hmax
    have hlt (i : ι) : x i < σ i := by
      have hA : α i < globalSocialCostOfCarbon α := by
        classical
        obtain ⟨j, hj⟩ := exists_ne i
        rw [globalSocialCostOfCarbon, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hpos : 0 < ∑ k ∈ Finset.univ.erase i, α k :=
          Finset.sum_pos (fun k _ => hα k) ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩
        linarith
      have hd : deriv (B i) (σ i) < deriv (B i) (x i) := by
        rw [(hnash σ).1 hσ i, hfoc i]
        exact hA
      exact ((hB' i).lt_iff_gt (σ i).2 (hx' i)).1 hd
    exact ⟨hlt, Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hlt i⟩

/-! ### The emissions demand -/

/-- **Emissions demand.** For a benefit $B$ of emissions and a set $U$ of emissions, the emissions
demand at the shadow value $s$ is a point $x \in U$ with marginal benefit $B'(x) = s$, one chosen
among them if there are several, when such a point exists, and an unspecified value otherwise;
here $B'(x)$ is read as $0$ at a point where $B$ is not differentiable.

Source: introduced here, for the demand for emissions
$x_i(p_i) = \lbrace x_i : B_i'(x_i) = p_i \rbrace$ of M. J. Kotchen, "Which social cost of carbon?
A theoretical perspective", *Journal of the Association of Environmental and Resource
Economists* 5(3):673–694, 2018 (the version read: the published article, on the author's page),
Section 1, which is stated there for benefits with $B_i' > 0$ and $B_i'' < 0$ and is evaluated at
the shadow values $s_i$ in Section 2. -/
noncomputable def emissionsDemand (B : ℝ → ℝ) (U : Set ℝ) (s : ℝ) : ℝ :=
  Function.invFunOn (deriv B) U s

/-- **The emissions demand is differentiable with derivative `1 / B''`.** Let `B` be twice
differentiable on an open interval `U`, with derivative `B'` and second derivative `B''` there,
and `B'' < 0` on `U`. For every shadow value `s` in the image `B'(U)`:

1. the emissions demand `x(s)` (`emissionsDemand B U s`) lies in `U` and solves `B'(x(s)) = s`, and
   it is the only point of `U` that does;
2. the demand is differentiable at `s`, with derivative `x'(s) = 1 / B''(x(s))`;
3. this derivative is negative.

Source's version: Kotchen defines the demand `xᵢ(pᵢ) = {xᵢ : Bᵢ'(xᵢ) = pᵢ}` for benefits with
`Bᵢ' > 0` and `Bᵢ'' < 0` (Section 1) and uses that it is strictly decreasing, `xᵢ'(sᵢ) < 0`
(Section 2). The uniqueness, the differentiability and the derivative `1 / B''(x(s))` are derived
here.

Source: M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the
Association of Environmental and Resource Economists* 5(3):673–694, 2018 (the version read: the
published article, on the author's page), Section 1, the demand for emissions, and Section 2, the
comparison of the efficient and the equilibrium emissions. -/
theorem hasDerivAt_emissionsDemand {B B' B'' : ℝ → ℝ} {U : Set ℝ} (hUo : IsOpen U)
    (hUc : Convex ℝ U) (hB : ∀ x ∈ U, HasDerivAt B (B' x) x)
    (hB' : ∀ x ∈ U, HasDerivAt B' (B'' x) x) (hB'' : ∀ x ∈ U, B'' x < 0) {s : ℝ}
    (hs : s ∈ deriv B '' U) :
    (emissionsDemand B U s ∈ U ∧ deriv B (emissionsDemand B U s) = s ∧
      ∀ x ∈ U, deriv B x = s → x = emissionsDemand B U s) ∧
    HasDerivAt (emissionsDemand B U) (1 / B'' (emissionsDemand B U s)) s ∧
    1 / B'' (emissionsDemand B U s) < 0 := by
  set g := emissionsDemand B U with hgdef
  set J := deriv B '' U with hJ
  have hderiv (x : ℝ) (hx : x ∈ U) : deriv B x = B' x := (hB x hx).deriv
  have hcont : ContinuousOn B' U := fun x hx => (hB' x hx).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn B' U := strictAntiOn_of_deriv_neg hUc hcont fun x hx => by
    rw [hUo.interior_eq] at hx
    rw [(hB' x hx).deriv]
    exact hB'' x hx
  have hantiD : StrictAntiOn (deriv B) U := fun a ha b hb hab => by
    rw [hderiv a ha, hderiv b hb]
    exact hanti ha hb hab
  have hgJ (y : ℝ) (hy : y ∈ J) : g y ∈ U ∧ deriv B (g y) = y := by
    obtain ⟨x, hx, rfl⟩ := hy
    exact Function.invFunOn_pos ⟨x, hx, rfl⟩
  have huniq (y : ℝ) (hy : y ∈ J) (x : ℝ) (hx : x ∈ U) (hxy : deriv B x = y) : x = g y :=
    hantiD.injOn hx (hgJ y hy).1 (hxy.trans (hgJ y hy).2.symm)
  -- the image `B'(U)` is a neighbourhood of each of its points
  have hJnhds (y : ℝ) (hy : y ∈ J) : J ∈ 𝓝 y := by
    obtain ⟨hxU, hxy⟩ := hgJ y hy
    set x := g y
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
    have hIcc : Icc (x - ε / 2) (x + ε / 2) ⊆ U := fun z hz => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2])
    have ha : x - ε / 2 ∈ U := hIcc ⟨le_rfl, by linarith⟩
    have hb : x + ε / 2 ∈ U := hIcc ⟨by linarith, le_rfl⟩
    have hivt := intermediate_value_Icc' (by linarith : x - ε / 2 ≤ x + ε / 2)
      (hcont.mono hIcc)
    have hlo : B' (x + ε / 2) < y := by
      rw [← hxy, hderiv x hxU]
      exact hanti hxU hb (by linarith)
    have hhi : y < B' (x - ε / 2) := by
      rw [← hxy, hderiv x hxU]
      exact hanti ha hxU (by linarith)
    refine Filter.mem_of_superset (Ioo_mem_nhds hlo hhi) fun z hz => ?_
    obtain ⟨w, hw, hwz⟩ := hivt (Ioo_subset_Icc_self hz)
    exact ⟨w, hIcc hw, by rw [hderiv w (hIcc hw), hwz]⟩
  -- the demand is strictly decreasing on `B'(U)` and maps it onto `U`
  have hganti : StrictAntiOn g J := by
    intro a ha b hb hab
    rcases lt_trichotomy (g a) (g b) with h | h | h
    · have := hantiD (hgJ a ha).1 (hgJ b hb).1 h
      rw [(hgJ a ha).2, (hgJ b hb).2] at this
      linarith
    · have := congrArg (deriv B) h
      rw [(hgJ a ha).2, (hgJ b hb).2] at this
      linarith
    · exact h
  have himage : (fun y => -g y) '' J = (fun z => -z) ⁻¹' U := by
    ext z
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using (hgJ y hy).1
    · intro hz
      refine ⟨deriv B (-z), ⟨-z, hz, rfl⟩, ?_⟩
      rw [← huniq _ ⟨-z, hz, rfl⟩ (-z) hz rfl, neg_neg]
  obtain ⟨hgU, hgs⟩ := hgJ s hs
  have hcontg : ContinuousAt g s := by
    have hmono : StrictMonoOn (fun y => -g y) J := fun a ha b hb hab =>
      neg_lt_neg (hganti ha hb hab)
    have h := hmono.continuousAt_of_image_mem_nhds (hJnhds s hs) (by
      rw [himage]
      exact (hUo.preimage continuous_neg).mem_nhds (by simpa using hgU))
    simpa using h.neg
  have hf : HasDerivAt (deriv B) (B'' (g s)) (g s) :=
    (hB' (g s) hgU).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hUo.mem_nhds hgU) fun x hx => hderiv x hx)
  have hfg : ∀ᶠ y in 𝓝 s, deriv B (g y) = y :=
    Filter.mem_of_superset (hJnhds s hs) fun y hy => (hgJ y hy).2
  refine ⟨⟨hgU, hgs, fun x hx hxs => huniq s hs x hx hxs⟩, ?_, one_div_neg.mpr (hB'' _ hgU)⟩
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse hcontg hf (hB'' _ hgU).ne hfg

end MathlibExt.Economics.SocialCostOfCarbon
