/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Trade.HornMaggiStaiger
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.Convex.Jensen
import MathlibExt.Analysis.Calculus.ImplicitSolution

/-!
# Subsidy constraints and the terms of trade in the Horn–Maggi–Staiger model

In a Horn–Maggi–Staiger model, with a state $(\sigma, \gamma, \alpha)$ fixed, Home's welfare under
a constrained subsidy $s$ is written through its import volume $m$, as
$W(m; s) = \Gamma(p) + \Pi(p + s) + (p - P^*(m)) m - (s - \sigma) X(p + s) - \gamma d(p)$ with
$p = p(m; s)$. `Model.hasDerivAt_importChoice` shows that Home's choice of import volume
$\hat M(s)$ has the derivative $0$ at the noncooperative subsidy $\sigma - \gamma$, so that a
constraint on the subsidy near its noncooperative level, with the tariff left to Home, leaves the
terms of trade $P^*(\hat M(s))$ and Foreign's welfare unchanged to first order.

## Implementation notes

The consumer price $p(m; s)$, which solves $d(p) - X(p + s) = m$, and the world price $P^*(m)$,
which solves $E^*(P^*(m)) = m$ for Foreign's export supply $E^* = X^* - d^*$, are given functions
with these defining equations for all $m$ and $s$. Home's choices range over the import volumes
at which the consumer, producer and world prices are positive, where the economy's supplies,
profits and demands are those of maximizing producers and consumers, so that consumer surplus and
profit have the derivatives $-d$ and $X$ there, and Foreign's welfare the derivative $E^*$.

The proof follows the source's computation:
$\partial W / \partial m = p - P^* - m P^{*\prime} - \gamma - (s - \sigma + \gamma) X' p_m$, whose
derivative in $s$ vanishes at $s = \sigma - \gamma$. The derivative of $\hat M$ then comes from the
first-order condition $\partial W / \partial m (\hat M(s); s) = 0$ by the mean value theorem in $m$,
using the continuity of $\hat M$ at $\sigma - \gamma$, the joint continuity of
$\partial^2 W / \partial m^2$ and its sign at the noncooperative choice. The continuity of $\hat M$
comes from the model's concavity of Home's welfare in the tariff: $W(m; s)$ is Home's welfare at
the tariff $p(m; s) - P^*(m)$, which decreases in $m$, and a choice escaping a neighborhood of
$\hat M(\sigma - \gamma)$ would make a nearby import volume, worse than
$\hat M(\sigma - \gamma)$, at least as good as it.

## References

* H. Horn, G. Maggi and R. W. Staiger, "Trade agreements as endogenously incomplete contracts",
  American Economic Review 100 (2010), 394–419.
-/

@[expose] public section

namespace Domains.Economics.HornMaggiStaiger

open Filter Topology Set MathlibExt.Analysis.Calculus

/-! ### Calculus helpers -/

-- A function whose increment from `x` to `y` lies between `(y - x) g(x)` and `(y - x) g(y)` near
-- `x` has derivative `g(x)` at `x` when `g` is continuous there.
private theorem hasDerivAt_of_sandwich {f g : ℝ → ℝ} {x : ℝ}
    (h : ∀ᶠ y in 𝓝 x, (y - x) * g x ≤ f y - f x ∧ f y - f x ≤ (y - x) * g y)
    (hg : ContinuousAt g x) : HasDerivAt f (g x) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hgy : Tendsto g (𝓝[≠] x) (𝓝 (g x)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  have hlo : Tendsto (fun y => min (g x) (g y)) (𝓝[≠] x) (𝓝 (g x)) := by
    simpa using (tendsto_const_nhds (x := g x)).min hgy
  have hhi : Tendsto (fun y => max (g x) (g y)) (𝓝[≠] x) (𝓝 (g x)) := by
    simpa using (tendsto_const_nhds (x := g x)).max hgy
  have hb : ∀ᶠ y in 𝓝[≠] x, min (g x) (g y) ≤ slope f x y ∧ slope f x y ≤ max (g x) (g y) := by
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y hy hne
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show y ≠ x from hne) with hlt | hgt
    · have hneg : y - x < 0 := sub_neg.2 hlt
      constructor
      · exact (min_le_right _ _).trans ((le_div_iff_of_neg hneg).2 (by linarith [hy.2]))
      · exact ((div_le_iff_of_neg hneg).2 (by linarith [hy.1])).trans (le_max_left _ _)
    · have hpos : 0 < y - x := sub_pos.2 hgt
      constructor
      · exact (min_le_left _ _).trans ((le_div_iff₀ hpos).2 (by linarith [hy.1]))
      · exact ((div_le_iff₀ hpos).2 (by linarith [hy.2])).trans (le_max_right _ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hb.mono fun _ h => h.1)
    (hb.mono fun _ h => h.2)

-- A product `(s - a) k(s)` with `k` continuous at `a` has derivative `k(a)` at `a`.
private theorem hasDerivAt_sub_mul {k : ℝ → ℝ} {a : ℝ} (hk : ContinuousAt k a) :
    HasDerivAt (fun s => (s - a) * k s) (k a) a := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hk.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsne : s - a ≠ 0 := sub_ne_zero.2 hs
  rw [slope_def_field]
  field_simp
  ring

/-! ### Inverse functions -/

-- The inverse of a continuous strictly increasing function on all reals is continuous.
private theorem continuous_of_rightInverse {Es P : ℝ → ℝ} (hEs : Continuous Es)
    (hmono : StrictMono Es) (hP : ∀ m, Es (P m) = m) : Continuous P := by
  rw [continuous_iff_continuousAt]
  intro m
  exact continuousAt_of_eq_of_strictAnti (G := fun y (_ : ℝ) => -Es y) (c := fun t => -t)
    (hEs.comp continuous_fst).neg (fun _ _ _ hab => neg_lt_neg (hmono hab))
    continuous_neg.continuousAt (fun t => by simp only [hP t])

-- The solution `p(m; s)` of `d(p) - X(p + s) = m`, for a strictly decreasing `d` and a strictly
-- increasing `X`, both continuous, is jointly continuous in `(m, s)`.
private theorem continuous_of_solves {d X : ℝ → ℝ} (hd : Continuous d) (hX : Continuous X)
    (hdanti : StrictAnti d) (hXmono : StrictMono X) {price : ℝ → ℝ → ℝ}
    (hprice : ∀ m s, d (price m s) - X (price m s + s) = m) :
    Continuous fun p : ℝ × ℝ => price p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro t₀
  refine continuousAt_of_eq_of_strictAnti (T := ℝ × ℝ) (G := fun y t => d y - X (y + t.2))
    (c := fun t => t.1) (x := fun t => price t.1 t.2) ?_ ?_ continuous_fst.continuousAt
    (fun t => hprice t.1 t.2)
  · exact (hd.comp continuous_fst).sub
      (hX.comp (continuous_fst.add (continuous_snd.comp continuous_snd)))
  · intro t a b hab
    have h1 := hdanti hab
    have h2 : X (a + t.2) < X (b + t.2) := hXmono (by linarith)
    simp only
    linarith

namespace Economy

variable (E : Economy)

/-! ### The model through Home's import volume -/

-- Foreign's export supply `E*(p*) = X*(p*) - d*(p*)`.
@[nolint docBlame]
def exportSupply (p : ℝ) : ℝ := E.foreignSupply p - E.foreignDemand p

-- Foreign's welfare `Γ*(p*) + Π*(p*)` at the world price `p*`.
@[nolint docBlame]
def foreignWelfareAt (p : ℝ) : ℝ := E.foreignConsumerSurplus p + E.foreignProfit p

-- Home's welfare `W(m; s)` through its import volume `m`, given the Home consumer price
-- `price m s` and the world price `P m` at which Foreign exports `m`.
@[nolint docBlame]
def importWelfare (σ γ α : ℝ) (price : ℝ → ℝ → ℝ) (P : ℝ → ℝ) (m s : ℝ) : ℝ :=
  E.consumerSurplus α (price m s) + E.profit (price m s + s) + (price m s - P m) * m -
    (s - σ) * E.supply (price m s + s) - γ * E.demand α (price m s)

-- The import volumes at which Home's consumer and producer prices and the world price are
-- positive.
@[nolint docBlame]
def IsInteriorImport (price : ℝ → ℝ → ℝ) (P : ℝ → ℝ) (m s : ℝ) : Prop :=
  0 < price m s ∧ 0 < price m s + s ∧ 0 < P m

-- Home's choice of import volume under the subsidy `s`: the unique maximizer of `W(·; s)` among
-- the import volumes at which the prices are positive.
@[nolint docBlame]
def IsImportChoice (σ γ α : ℝ) (price : ℝ → ℝ → ℝ) (P : ℝ → ℝ) (s m : ℝ) : Prop :=
  IsInteriorImport price P m s ∧
    (∀ m', IsInteriorImport price P m' s →
      E.importWelfare σ γ α price P m' s ≤ E.importWelfare σ γ α price P m s) ∧
    ∀ m', IsInteriorImport price P m' s →
      E.importWelfare σ γ α price P m' s = E.importWelfare σ γ α price P m s → m' = m

-- The derivative `∂W/∂m` in the source's form
-- `p - P* - m P*' - γ - (s - σ + γ) X'(q) / (d'(p) - X'(q))`.
@[nolint docBlame]
noncomputable def importWelfareDeriv (σ γ α : ℝ) (price : ℝ → ℝ → ℝ) (P : ℝ → ℝ) (m s : ℝ) : ℝ :=
  price m s - P m - m * (deriv E.exportSupply (P m))⁻¹ - γ -
    (s - σ + γ) * (deriv E.supply (price m s + s) /
      (deriv (E.demand α) (price m s) - deriv E.supply (price m s + s)))

-- The second derivative `∂²W/∂m²` in closed form.
@[nolint docBlame]
noncomputable def importWelfareDeriv2 (σ γ α : ℝ) (price : ℝ → ℝ → ℝ) (P : ℝ → ℝ) (m s : ℝ) : ℝ :=
  (deriv (E.demand α) (price m s) - deriv E.supply (price m s + s))⁻¹ -
    2 * (deriv E.exportSupply (P m))⁻¹ +
    m * deriv (deriv E.exportSupply) (P m) / deriv E.exportSupply (P m) ^ 3 -
    (s - σ + γ) * ((deriv (deriv E.supply) (price m s + s) * deriv (E.demand α) (price m s) -
      deriv E.supply (price m s + s) * deriv (deriv (E.demand α)) (price m s)) /
      (deriv (E.demand α) (price m s) - deriv E.supply (price m s + s)) ^ 3)

/-! ### Envelope derivatives -/

-- At a positive price `p` at which Home's demand is continuous, Home's consumer surplus has the
-- derivative `-d(p)`.
theorem hasDerivAt_consumerSurplus {α p : ℝ} (hp : 0 < p) (hd : ContinuousAt (E.demand α) p) :
    HasDerivAt (E.consumerSurplus α) (-E.demand α p) p := by
  refine hasDerivAt_of_sandwich (g := fun y => -E.demand α y) ?_ hd.neg
  filter_upwards [lt_mem_nhds hp] with y hy
  have h1 := E.isUtilityMax α y hy (E.demand α p)
  have h2 := E.isUtilityMax α p hp (E.demand α y)
  simp only [consumerSurplus]
  constructor <;> linarith

-- At a positive price `q` at which Home's supply is continuous, Home's profit has the
-- derivative `X(q)`.
theorem hasDerivAt_profit {q : ℝ} (hq : 0 < q) (hX : ContinuousAt E.supply q) :
    HasDerivAt E.profit (E.supply q) q := by
  refine hasDerivAt_of_sandwich ?_ hX
  filter_upwards [lt_mem_nhds hq] with y hy
  obtain ⟨L, hL, hXL, hPiL, hmaxq⟩ := E.isProfitMax q hq
  obtain ⟨L', hL', hXL', hPiL', hmaxy⟩ := E.isProfitMax y hy
  have h1 := hmaxy L hL
  have h2 := hmaxq L' hL'
  rw [hXL, hXL', hPiL, hPiL']
  rw [hPiL'] at h1
  rw [hPiL] at h2
  constructor <;> linarith

-- At a positive price `p` at which Foreign's export supply is continuous, Foreign's welfare has
-- the derivative `E*(p)`.
theorem hasDerivAt_foreignWelfareAt {p : ℝ} (hp : 0 < p) (hEs : ContinuousAt E.exportSupply p) :
    HasDerivAt E.foreignWelfareAt (E.exportSupply p) p := by
  refine hasDerivAt_of_sandwich ?_ hEs
  filter_upwards [lt_mem_nhds hp] with y hy
  obtain ⟨L, hL, hXL, hPiL, hmaxp⟩ := E.isProfitMax_foreign p hp
  obtain ⟨L', hL', hXL', hPiL', hmaxy⟩ := E.isProfitMax_foreign y hy
  have h1 := hmaxy L hL
  have h2 := hmaxp L' hL'
  have h3 := E.isUtilityMax_foreign y hy (E.foreignDemand p)
  have h4 := E.isUtilityMax_foreign p hp (E.foreignDemand y)
  simp only [foreignWelfareAt, foreignConsumerSurplus, exportSupply]
  rw [hXL, hXL', hPiL, hPiL']
  rw [hPiL'] at h1
  rw [hPiL] at h2
  constructor <;> linarith

/-! ### Regularity and the inverse functions -/

-- The page's regularity hypotheses, with the defining equations of `p(m; s)` and `P*(m)`.
@[nolint docBlame]
structure Regular (E : Economy) (α : ℝ) (price : ℝ → ℝ → ℝ) (P : ℝ → ℝ) : Prop where
  contDiff_demand : ContDiff ℝ 2 (E.demand α)
  deriv_demand_neg : ∀ p, deriv (E.demand α) p < 0
  contDiff_supply : ContDiff ℝ 2 E.supply
  deriv_supply_pos : ∀ q, 0 < deriv E.supply q
  contDiff_exportSupply : ContDiff ℝ 2 E.exportSupply
  deriv_exportSupply_pos : ∀ p, 0 < deriv E.exportSupply p
  price_eq : ∀ m s, E.demand α (price m s) - E.supply (price m s + s) = m
  exportSupply_eq : ∀ m, E.exportSupply (P m) = m

namespace Regular

variable {E} {α : ℝ} {price : ℝ → ℝ → ℝ} {P : ℝ → ℝ} (h : E.Regular α price P)
include h

-- Differentiability and continuity of the primitives and of their derivatives.
theorem differentiable_demand : Differentiable ℝ (E.demand α) :=
  h.contDiff_demand.differentiable (by norm_num)

theorem differentiable_supply : Differentiable ℝ E.supply :=
  h.contDiff_supply.differentiable (by norm_num)

theorem differentiable_exportSupply : Differentiable ℝ E.exportSupply :=
  h.contDiff_exportSupply.differentiable (by norm_num)

theorem contDiff_deriv_demand : ContDiff ℝ 1 (deriv (E.demand α)) :=
  ((contDiff_succ_iff_deriv (n := 1)).1 h.contDiff_demand).2.2

theorem contDiff_deriv_supply : ContDiff ℝ 1 (deriv E.supply) :=
  ((contDiff_succ_iff_deriv (n := 1)).1 h.contDiff_supply).2.2

theorem contDiff_deriv_exportSupply : ContDiff ℝ 1 (deriv E.exportSupply) :=
  ((contDiff_succ_iff_deriv (n := 1)).1 h.contDiff_exportSupply).2.2

theorem continuous_deriv_demand : Continuous (deriv (E.demand α)) :=
  h.contDiff_deriv_demand.continuous

theorem continuous_deriv_supply : Continuous (deriv E.supply) :=
  h.contDiff_deriv_supply.continuous

theorem continuous_deriv_exportSupply : Continuous (deriv E.exportSupply) :=
  h.contDiff_deriv_exportSupply.continuous

theorem differentiable_deriv_demand : Differentiable ℝ (deriv (E.demand α)) :=
  h.contDiff_deriv_demand.differentiable (by norm_num)

theorem differentiable_deriv_supply : Differentiable ℝ (deriv E.supply) :=
  h.contDiff_deriv_supply.differentiable (by norm_num)

theorem differentiable_deriv_exportSupply : Differentiable ℝ (deriv E.exportSupply) :=
  h.contDiff_deriv_exportSupply.differentiable (by norm_num)

theorem continuous_deriv2_demand : Continuous (deriv (deriv (E.demand α))) :=
  h.contDiff_deriv_demand.continuous_deriv le_rfl

theorem continuous_deriv2_supply : Continuous (deriv (deriv E.supply)) :=
  h.contDiff_deriv_supply.continuous_deriv le_rfl

theorem continuous_deriv2_exportSupply : Continuous (deriv (deriv E.exportSupply)) :=
  h.contDiff_deriv_exportSupply.continuous_deriv le_rfl

-- The denominator `d'(p) - X'(q)` is negative.
theorem denom_neg (p q : ℝ) : deriv (E.demand α) p - deriv E.supply q < 0 := by
  linarith [h.deriv_demand_neg p, h.deriv_supply_pos q]

-- The world price at which Foreign exports `m` is continuous in `m`, with derivative
-- `1 / E*'(P*(m))`.
theorem continuous_P : Continuous P :=
  continuous_of_rightInverse h.contDiff_exportSupply.continuous
    (strictMono_of_deriv_pos h.deriv_exportSupply_pos) h.exportSupply_eq

theorem hasDerivAt_P (m : ℝ) : HasDerivAt P (deriv E.exportSupply (P m))⁻¹ m :=
  HasDerivAt.of_local_left_inverse h.continuous_P.continuousAt
    (h.differentiable_exportSupply (P m)).hasDerivAt (h.deriv_exportSupply_pos (P m)).ne'
    (Eventually.of_forall h.exportSupply_eq)

-- Home's consumer price `p(m; s)` is jointly continuous, with partial derivatives
-- `1 / (d'(p) - X'(q))` in `m` and `X'(q) / (d'(p) - X'(q))` in `s`.
theorem continuous_price : Continuous fun p : ℝ × ℝ => price p.1 p.2 :=
  continuous_of_solves h.contDiff_demand.continuous h.contDiff_supply.continuous
    (strictAnti_of_deriv_neg h.deriv_demand_neg) (strictMono_of_deriv_pos h.deriv_supply_pos)
    h.price_eq

theorem hasDerivAt_price_fst (m s : ℝ) : HasDerivAt (fun m => price m s)
    (deriv (E.demand α) (price m s) - deriv E.supply (price m s + s))⁻¹ m := by
  refine HasDerivAt.of_local_left_inverse (f := fun y => E.demand α y - E.supply (y + s)) ?_ ?_
    (h.denom_neg _ _).ne (Eventually.of_forall fun y => h.price_eq y s)
  · exact (h.continuous_price.comp (continuous_id.prodMk continuous_const)).continuousAt
  · exact (h.differentiable_demand _).hasDerivAt.sub
      (HasDerivAt.comp_add_const _ _ (h.differentiable_supply _).hasDerivAt)

theorem hasDerivAt_price_snd (m s : ℝ) : HasDerivAt (fun s => price m s)
    (deriv E.supply (price m s + s) /
      (deriv (E.demand α) (price m s) - deriv E.supply (price m s + s))) s := by
  have key := hasDerivAt_of_implicit (F := fun y s => E.demand α y - E.supply (y + s))
    (Fx := fun y s => deriv (E.demand α) y - deriv E.supply (y + s)) (x := fun s => price m s)
    (s₀ := s) (a := -deriv E.supply (price m s + s))
    (Eventually.of_forall fun p => (h.differentiable_demand _).hasDerivAt.sub
      (HasDerivAt.comp_add_const _ _ (h.differentiable_supply _).hasDerivAt))
    ((h.continuous_deriv_demand.comp continuous_fst).sub
      (h.continuous_deriv_supply.comp (continuous_fst.add continuous_snd))).continuousAt
    (h.denom_neg _ _).ne
    (h.continuous_price.comp (continuous_const.prodMk continuous_id)).continuousAt
    (Eventually.of_forall fun s' => by simp only [h.price_eq])
    ((HasDerivAt.comp_const_add (price m s) s (h.differentiable_supply _).hasDerivAt).const_sub _)
  convert key using 1
  rw [neg_neg]

/-! ### The derivatives of Home's welfare in its import volume -/

-- At an import volume with positive consumer and producer prices, `W(·; s)` has the derivative
-- `importWelfareDeriv`.
theorem hasDerivAt_importWelfare {σ γ m s : ℝ} (hp : 0 < price m s) (hq : 0 < price m s + s) :
    HasDerivAt (fun m => E.importWelfare σ γ α price P m s)
      (E.importWelfareDeriv σ γ α price P m s) m := by
  have hpm := h.hasDerivAt_price_fst m s
  have hPm := h.hasDerivAt_P m
  have hG := (E.hasDerivAt_consumerSurplus hp h.contDiff_demand.continuous.continuousAt).comp m
    hpm
  have hPi := (E.hasDerivAt_profit hq h.contDiff_supply.continuous.continuousAt).comp m
    (hpm.add_const s)
  have hX := (h.differentiable_supply (price m s + s)).hasDerivAt.comp m (hpm.add_const s)
  have hd := (h.differentiable_demand (price m s)).hasDerivAt.comp m hpm
  have htot := (((hG.add hPi).add ((hpm.sub hPm).mul (hasDerivAt_id m))).sub
    (hX.const_mul (s - σ))).sub (hd.const_mul γ)
  convert htot using 1
  · funext x
    simp only [importWelfare, Function.comp, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id]
  · have hD := (h.denom_neg (price m s) (price m s + s)).ne
    have hE := (h.deriv_exportSupply_pos (P m)).ne'
    have heq := h.price_eq m s
    simp only [importWelfareDeriv, id, Pi.sub_apply]
    field_simp
    linear_combination deriv E.exportSupply (P m) * heq

-- `importWelfareDeriv(·, s)` has the derivative `importWelfareDeriv2` at every import volume.
theorem hasDerivAt_importWelfareDeriv (σ γ m s : ℝ) :
    HasDerivAt (fun m => E.importWelfareDeriv σ γ α price P m s)
      (E.importWelfareDeriv2 σ γ α price P m s) m := by
  have hpm := h.hasDerivAt_price_fst m s
  have hPm := h.hasDerivAt_P m
  have hE1 := (h.differentiable_deriv_exportSupply (P m)).hasDerivAt.comp m hPm
  have hinv := hE1.inv (h.deriv_exportSupply_pos (P m)).ne'
  have hd1 := (h.differentiable_deriv_demand (price m s)).hasDerivAt.comp m hpm
  have hX1 := (h.differentiable_deriv_supply (price m s + s)).hasDerivAt.comp m (hpm.add_const s)
  have hk := hX1.div (hd1.sub hX1) (h.denom_neg _ _).ne
  have htot := (((hpm.sub hPm).sub ((hasDerivAt_id m).mul hinv)).sub_const γ).sub
    (hk.const_mul (s - σ + γ))
  convert htot using 1
  · funext x
    simp only [importWelfareDeriv, Function.comp, Pi.sub_apply, Pi.mul_apply, Pi.inv_apply,
      Pi.div_apply, id]
  · have hD := (h.denom_neg (price m s) (price m s + s)).ne
    have hE := (h.deriv_exportSupply_pos (P m)).ne'
    simp only [importWelfareDeriv2, Function.comp_apply, Pi.sub_apply, Pi.inv_apply, id]
    field_simp
    ring

-- `importWelfareDeriv2` is jointly continuous.
theorem continuous_importWelfareDeriv2 (σ γ : ℝ) :
    Continuous fun p : ℝ × ℝ => E.importWelfareDeriv2 σ γ α price P p.1 p.2 := by
  have hp := h.continuous_price
  have hq : Continuous fun p : ℝ × ℝ => price p.1 p.2 + p.2 := hp.add continuous_snd
  have hP : Continuous fun p : ℝ × ℝ => P p.1 := h.continuous_P.comp continuous_fst
  have hD : Continuous fun p : ℝ × ℝ =>
      deriv (E.demand α) (price p.1 p.2) - deriv E.supply (price p.1 p.2 + p.2) :=
    (h.continuous_deriv_demand.comp hp).sub (h.continuous_deriv_supply.comp hq)
  have hDne : ∀ p : ℝ × ℝ,
      deriv (E.demand α) (price p.1 p.2) - deriv E.supply (price p.1 p.2 + p.2) ≠ 0 :=
    fun p => (h.denom_neg _ _).ne
  have hE1 : Continuous fun p : ℝ × ℝ => deriv E.exportSupply (P p.1) :=
    h.continuous_deriv_exportSupply.comp hP
  have hE1ne : ∀ p : ℝ × ℝ, deriv E.exportSupply (P p.1) ≠ 0 :=
    fun p => (h.deriv_exportSupply_pos _).ne'
  have t1 := hD.inv₀ hDne
  have t2 := continuous_const.mul (hE1.inv₀ hE1ne) (f := fun _ : ℝ × ℝ => (2 : ℝ))
  have t3 := (continuous_fst.mul (h.continuous_deriv2_exportSupply.comp hP)).div₀ (hE1.pow 3)
    (fun p => pow_ne_zero 3 (hE1ne p))
  have t4 := ((continuous_snd.sub continuous_const).add continuous_const).mul
    ((((h.continuous_deriv2_supply.comp hq).mul (h.continuous_deriv_demand.comp hp)).sub
      ((h.continuous_deriv_supply.comp hq).mul (h.continuous_deriv2_demand.comp hp))).div₀
      (hD.pow 3) (fun p => pow_ne_zero 3 (hDne p))) (f := fun p : ℝ × ℝ => p.2 - σ + γ)
  exact ((t1.sub t2).add t3).sub t4

-- `∂W/∂m (m, ·)` has the derivative `0` at the noncooperative subsidy `σ - γ`.
theorem hasDerivAt_importWelfareDeriv_snd (σ γ m : ℝ) :
    HasDerivAt (fun s => E.importWelfareDeriv σ γ α price P m s) 0 (σ - γ) := by
  set k : ℝ → ℝ := fun s => deriv E.supply (price m s + s) /
    (deriv (E.demand α) (price m s) - deriv E.supply (price m s + s)) with hk
  have hp : Continuous fun s => price m s :=
    h.continuous_price.comp (continuous_const.prodMk continuous_id)
  have hkc : ContinuousAt k (σ - γ) :=
    ((h.continuous_deriv_supply.comp (hp.add continuous_id)).div₀
      ((h.continuous_deriv_demand.comp hp).sub (h.continuous_deriv_supply.comp
        (hp.add continuous_id))) (fun s => (h.denom_neg _ _).ne)).continuousAt
  have h1 := h.hasDerivAt_price_snd m (σ - γ)
  have h2 := hasDerivAt_sub_mul hkc
  have hfun : (fun s => E.importWelfareDeriv σ γ α price P m s) = fun s =>
      (price m s - (P m + m * (deriv E.exportSupply (P m))⁻¹ + γ)) - (s - (σ - γ)) * k s := by
    funext s
    simp only [importWelfareDeriv, hk]
    ring
  rw [hfun]
  convert (h1.sub_const _).sub h2 using 1
  simp [hk]

/-! ### The tariff and the continuity of Home's choice -/

-- At the tariff `p(m; s) - P*(m)`, the world price is `P*(m)`: the market-clearing price is unique.
theorem worldPrice_eq (m s : ℝ) : E.worldPrice α (price m s - P m) s = P m := by
  set τ := price m s - P m with hτ
  -- The excess demand `d(w + τ) - X(w + (τ + s)) - E*(w)` is strictly decreasing in `w`.
  have hG : StrictAnti fun w => E.demand α (w + τ) - E.supply (w + (τ + s)) - E.exportSupply w := by
    refine strictAnti_of_deriv_neg fun w => ?_
    have hd := HasDerivAt.comp_add_const w τ (h.differentiable_demand (w + τ)).hasDerivAt
    have hX := HasDerivAt.comp_add_const w (τ + s)
      (h.differentiable_supply (w + (τ + s))).hasDerivAt
    have hder : HasDerivAt (fun w => E.demand α (w + τ) - E.supply (w + (τ + s)) -
        E.exportSupply w) (deriv (E.demand α) (w + τ) - deriv E.supply (w + (τ + s)) -
          deriv E.exportSupply w) w :=
      (hd.sub hX).sub (h.differentiable_exportSupply w).hasDerivAt
    rw [hder.deriv]
    linarith [h.deriv_demand_neg (w + τ), h.deriv_supply_pos (w + (τ + s)),
      h.deriv_exportSupply_pos w]
  have h1 : E.demand α (E.worldPrice α τ s + τ) - E.supply (E.worldPrice α τ s + (τ + s)) -
      E.exportSupply (E.worldPrice α τ s) = 0 := by
    have hc := E.clears α τ s
    rw [← add_assoc]
    simp only [exportSupply]
    linarith
  have h2 : E.demand α (P m + τ) - E.supply (P m + (τ + s)) - E.exportSupply (P m) = 0 := by
    have e1 : P m + τ = price m s := by rw [hτ]; ring
    have e2 : P m + (τ + s) = price m s + s := by rw [hτ]; ring
    rw [e1, e2, h.price_eq, h.exportSupply_eq, sub_self]
  exact hG.injective (h1.trans h2.symm)

-- Home's welfare through its import volume is its welfare at the tariff `p(m; s) - P*(m)`.
theorem importWelfare_eq_homeWelfare (σ γ m s : ℝ) :
    E.importWelfare σ γ α price P m s = E.homeWelfare σ γ α (price m s - P m) s := by
  have e1 : P m + (price m s - P m) = price m s := by ring
  simp only [importWelfare, homeWelfare, imports, consumerPrice, producerPrice, h.worldPrice_eq,
    e1, h.price_eq]
  ring

-- The tariff `p(m; s) - P*(m)` is strictly decreasing in the import volume.
theorem strictAnti_tariff (s : ℝ) : StrictAnti fun m => price m s - P m := by
  have hf : StrictAnti fun p => E.demand α p - E.supply (p + s) := by
    intro a b hab
    have h1 := strictAnti_of_deriv_neg h.deriv_demand_neg hab
    have h2 := strictMono_of_deriv_pos h.deriv_supply_pos (show a + s < b + s by linarith)
    change E.demand α b - E.supply (b + s) < E.demand α a - E.supply (a + s)
    linarith
  have hpr : StrictAnti fun m => price m s := by
    intro a b hab
    by_contra hle
    have := hf.antitone (not_lt.1 hle)
    simp only [h.price_eq] at this
    linarith
  have hP : StrictMono P := by
    intro a b hab
    by_contra hle
    have := (strictMono_of_deriv_pos h.deriv_exportSupply_pos).monotone (not_lt.1 hle)
    simp only [h.exportSupply_eq] at this
    linarith
  intro a b hab
  have := hpr hab
  have := hP hab
  linarith

-- At an import volume with positive consumer and producer prices, Home's welfare is continuous
-- in the subsidy.
theorem continuousAt_importWelfare_snd (σ γ m s : ℝ) (hp : 0 < price m s)
    (hq : 0 < price m s + s) : ContinuousAt (fun s => E.importWelfare σ γ α price P m s) s := by
  have hpr : Continuous fun s => price m s :=
    h.continuous_price.comp (continuous_const.prodMk continuous_id)
  have hq' : Continuous fun s => price m s + s := hpr.add continuous_id
  have hCS : ContinuousAt (fun s => E.consumerSurplus α (price m s)) s :=
    (E.hasDerivAt_consumerSurplus hp (h.differentiable_demand _).continuousAt).continuousAt.comp
      (f := fun s => price m s) hpr.continuousAt
  have hPi : ContinuousAt (fun s => E.profit (price m s + s)) s :=
    (E.hasDerivAt_profit hq (h.differentiable_supply _).continuousAt).continuousAt.comp
      (f := fun s => price m s + s) hq'.continuousAt
  have hX : ContinuousAt (fun s => E.supply (price m s + s)) s :=
    (h.differentiable_supply.continuous.comp hq').continuousAt
  have hd : ContinuousAt (fun s => E.demand α (price m s)) s :=
    (h.differentiable_demand.continuous.comp hpr).continuousAt
  simp only [importWelfare]
  exact ((((hCS.add hPi).add ((hpr.continuousAt.sub continuousAt_const).mul
    continuousAt_const)).sub ((continuousAt_id.sub continuousAt_const).mul hX)).sub
      (continuousAt_const.mul hd))

-- When `W` is concave in the tariff, Home's unique interior choice of import volume near `s₀` is
-- continuous at `s₀`: a choice escaping a neighborhood of `M s₀` would, by concavity, make a nearby
-- volume as good as `M s₀`.
theorem continuousAt_importChoice {σ γ s₀ : ℝ} {M : ℝ → ℝ}
    (hconc : ∀ s, ConcaveOn ℝ univ fun τ => E.homeWelfare σ γ α τ s)
    (hM : ∀ᶠ s in 𝓝 s₀, E.IsImportChoice σ γ α price P s (M s)) : ContinuousAt M s₀ := by
  obtain ⟨⟨hp0, hq0, hP0⟩, hmax0, huniq0⟩ := hM.self_of_nhds
  set m₀ := M s₀ with hm₀
  -- The interior import volumes at `s₀` form an open set around `m₀`.
  have hc1 : Continuous fun m => price m s₀ :=
    h.continuous_price.comp (continuous_id.prodMk continuous_const)
  have hopen : IsOpen {m | IsInteriorImport price P m s₀} := by
    change IsOpen ({m | 0 < price m s₀} ∩ ({m | 0 < price m s₀ + s₀} ∩ {m | 0 < P m}))
    exact (isOpen_lt continuous_const hc1).inter ((isOpen_lt continuous_const
      (hc1.add continuous_const)).inter (isOpen_lt continuous_const h.continuous_P))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen m₀ ⟨hp0, hq0, hP0⟩
  have hint : ∀ m, |m - m₀| < δ → IsInteriorImport price P m s₀ := fun m hm =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hm)
  -- `m₀` stays interior for subsidies near `s₀`.
  have hpr0 : Continuous fun s => price m₀ s :=
    h.continuous_price.comp (continuous_const.prodMk continuous_id)
  have hm₀int : ∀ᶠ s in 𝓝 s₀, IsInteriorImport price P m₀ s := by
    filter_upwards [hpr0.continuousAt.eventually (lt_mem_nhds hp0),
      (hpr0.add continuous_id).continuousAt.eventually (lt_mem_nhds hq0)] with s h1 h2
    exact ⟨h1, h2, hP0⟩
  -- A volume `m₁ ≠ m₀` interior at `s₀` stays strictly worse than `m₀` for subsidies near `s₀`.
  have hworse : ∀ m₁, |m₁ - m₀| < δ → m₁ ≠ m₀ → ∀ᶠ s in 𝓝 s₀,
      E.importWelfare σ γ α price P m₁ s < E.importWelfare σ γ α price P m₀ s := by
    intro m₁ hm₁ hne
    obtain ⟨hp1, hq1, -⟩ := hint m₁ hm₁
    have hlt : E.importWelfare σ γ α price P m₁ s₀ < E.importWelfare σ γ α price P m₀ s₀ :=
      lt_of_le_of_ne (hmax0 m₁ (hint m₁ hm₁)) fun heq => hne (huniq0 m₁ (hint m₁ hm₁) heq)
    have hcont := (h.continuousAt_importWelfare_snd σ γ m₁ s₀ hp1 hq1).sub
      (h.continuousAt_importWelfare_snd σ γ m₀ s₀ hp0 hq0)
    filter_upwards [hcont.eventually (gt_mem_nhds (sub_neg.2 hlt))] with s hs
    exact sub_neg.1 hs
  -- By concavity in the tariff, Home's choice cannot pass beyond such a volume.
  have hbetween : ∀ s m₁, IsImportChoice E σ γ α price P s (M s) → IsInteriorImport price P m₀ s →
      E.importWelfare σ γ α price P m₁ s < E.importWelfare σ γ α price P m₀ s →
      (price m₁ s - P m₁) ∈ Icc (min (price m₀ s - P m₀) (price (M s) s - P (M s)))
        (max (price m₀ s - P m₀) (price (M s) s - P (M s))) → False := by
    intro s m₁ hMs hm₀s hlt hmem
    have key : min (E.homeWelfare σ γ α (price m₀ s - P m₀) s)
        (E.homeWelfare σ γ α (price (M s) s - P (M s)) s) ≤
          E.homeWelfare σ γ α (price m₁ s - P m₁) s := by
      rcases le_total (price m₀ s - P m₀) (price (M s) s - P (M s)) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hmem
        exact (hconc s).min_le_of_mem_Icc (mem_univ _) (mem_univ _) hmem
      · rw [min_eq_right hle, max_eq_left hle] at hmem
        rw [min_comm]
        exact (hconc s).min_le_of_mem_Icc (mem_univ _) (mem_univ _) hmem
    rw [← h.importWelfare_eq_homeWelfare, ← h.importWelfare_eq_homeWelfare,
      ← h.importWelfare_eq_homeWelfare] at key
    have hge := hMs.2.1 m₀ hm₀s
    rw [min_eq_left hge] at key
    linarith
  have hanti := h.strictAnti_tariff
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- A volume `m₁` between `a` and `m₀`.
    set m₁ := max a (m₀ - δ / 2)
    have hm₁lt : m₁ < m₀ := max_lt ha (by linarith)
    have hm₁δ : |m₁ - m₀| < δ := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      linarith [le_max_right a (m₀ - δ / 2)]
    filter_upwards [hM, hm₀int, hworse m₁ hm₁δ hm₁lt.ne] with s hMs hm₀s hlt
    by_contra hle
    have hMle : M s ≤ m₁ := (not_lt.1 hle).trans (le_max_left _ _)
    have h1 := (hanti s).antitone hMle
    have h2 := hanti s hm₁lt
    exact hbetween s m₁ hMs hm₀s hlt ⟨(min_le_left _ _).trans h2.le, h1.trans (le_max_right _ _)⟩
  · -- A volume `m₂` between `m₀` and `b`.
    set m₂ := min b (m₀ + δ / 2)
    have hm₂gt : m₀ < m₂ := lt_min hb (by linarith)
    have hm₂δ : |m₂ - m₀| < δ := by
      rw [abs_of_pos (by linarith)]
      linarith [min_le_right b (m₀ + δ / 2)]
    filter_upwards [hM, hm₀int, hworse m₂ hm₂δ hm₂gt.ne'] with s hMs hm₀s hlt
    by_contra hle
    have hMge : m₂ ≤ M s := (min_le_left _ _).trans (not_lt.1 hle)
    have h1 := (hanti s).antitone hMge
    have h2 := hanti s hm₂gt
    exact hbetween s m₂ hMs hm₀s hlt ⟨(min_le_right _ _).trans h1, h2.le.trans (le_max_left _ _)⟩

end Regular

-- The conclusion of `Model.hasDerivAt_importChoice` for an economy in which Home's choice is
-- continuous at the noncooperative subsidy.
theorem hasDerivAt_importChoice_of_continuousAt (E : Economy) {σ γ α : ℝ}
    (hd : ContDiff ℝ 2 (E.demand α)) (hd' : ∀ p, deriv (E.demand α) p < 0)
    (hX : ContDiff ℝ 2 E.supply) (hX' : ∀ q, 0 < deriv E.supply q)
    (hEs : ContDiff ℝ 2 E.exportSupply) (hEs' : ∀ p, 0 < deriv E.exportSupply p)
    {price : ℝ → ℝ → ℝ} (hprice : ∀ m s, E.demand α (price m s) - E.supply (price m s + s) = m)
    {P : ℝ → ℝ} (hP : ∀ m, E.exportSupply (P m) = m)
    {M : ℝ → ℝ} (hM : ∀ᶠ s in 𝓝 (σ - γ), E.IsImportChoice σ γ α price P s (M s))
    (hWmm : deriv (fun m => deriv (fun m' => E.importWelfare σ γ α price P m' (σ - γ)) m)
      (M (σ - γ)) < 0)
    (hMc : ContinuousAt M (σ - γ)) :
    HasDerivAt M 0 (σ - γ) ∧ HasDerivAt (fun s => P (M s)) 0 (σ - γ) ∧
      HasDerivAt (fun s => E.foreignWelfareAt (P (M s))) 0 (σ - γ) := by
  have h : E.Regular α price P := ⟨hd, hd', hX, hX', hEs, hEs', hprice, hP⟩
  have hMN := hM.self_of_nhds
  -- The first-order condition at Home's choice.
  have hfoc : ∀ s, E.IsImportChoice σ γ α price P s (M s) →
      E.importWelfareDeriv σ γ α price P (M s) s = 0 := by
    intro s hs
    obtain ⟨⟨hp, hq, hPpos⟩, hmax, -⟩ := hs
    have hc1 : Continuous fun m => price m s :=
      h.continuous_price.comp (continuous_id.prodMk continuous_const)
    have hopen : IsOpen {m | IsInteriorImport price P m s} := by
      change IsOpen ({m | 0 < price m s} ∩ ({m | 0 < price m s + s} ∩ {m | 0 < P m}))
      exact (isOpen_lt continuous_const hc1).inter ((isOpen_lt continuous_const
        (hc1.add continuous_const)).inter (isOpen_lt continuous_const h.continuous_P))
    have hloc : IsLocalMax (fun m => E.importWelfare σ γ α price P m s) (M s) :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨hp, hq, hPpos⟩) fun m hm => hmax m hm
    exact hloc.hasDerivAt_eq_zero (h.hasDerivAt_importWelfare hp hq)
  -- The second derivative at the noncooperative choice is negative.
  have hWmm' : E.importWelfareDeriv2 σ γ α price P (M (σ - γ)) (σ - γ) < 0 := by
    obtain ⟨⟨hp, hq, -⟩, -, -⟩ := hMN
    have hc1 : Continuous fun m => price m (σ - γ) :=
      h.continuous_price.comp (continuous_id.prodMk continuous_const)
    have hev : (fun m => deriv (fun m' => E.importWelfare σ γ α price P m' (σ - γ)) m)
        =ᶠ[𝓝 (M (σ - γ))] fun m => E.importWelfareDeriv σ γ α price P m (σ - γ) := by
      filter_upwards [hc1.continuousAt.eventually (lt_mem_nhds hp),
        (hc1.add continuous_const).continuousAt.eventually (lt_mem_nhds hq)] with m hm1 hm2
      exact (h.hasDerivAt_importWelfare hm1 hm2).deriv
    rw [hev.deriv_eq, (h.hasDerivAt_importWelfareDeriv σ γ (M (σ - γ)) (σ - γ)).deriv] at hWmm
    exact hWmm
  have hM' : HasDerivAt M 0 (σ - γ) := by
    have key := hasDerivAt_of_implicit (F := E.importWelfareDeriv σ γ α price P)
      (Fx := E.importWelfareDeriv2 σ γ α price P) (x := M) (s₀ := σ - γ) (a := 0)
      (Eventually.of_forall fun p => h.hasDerivAt_importWelfareDeriv σ γ p.1 p.2)
      (h.continuous_importWelfareDeriv2 σ γ).continuousAt hWmm'.ne hMc
      (hM.mono fun s hs => by rw [hfoc s hs, hfoc (σ - γ) hMN])
      (h.hasDerivAt_importWelfareDeriv_snd σ γ (M (σ - γ)))
    simpa using key
  have hT : HasDerivAt (fun s => P (M s)) 0 (σ - γ) := by
    convert (h.hasDerivAt_P (M (σ - γ))).comp (σ - γ) hM' using 1
    · rfl
    · simp
  refine ⟨hM', hT, ?_⟩
  convert (E.hasDerivAt_foreignWelfareAt hMN.1.2.2 hEs.continuous.continuousAt).comp
    (σ - γ) hT using 1
  · rfl
  · simp

end Economy

namespace Model

/-- **Subsidy constraints leave the terms of trade unchanged to first order.** In a
Horn–Maggi–Staiger model, Home has the demand $d(p; \alpha)$ at the consumer price $p$, with the
demand shifter $\alpha$, the supply $X(q)$ at the producer price $q$, the consumer surplus
$\Gamma(p)$ and the profit $\Pi(q)$; Foreign has the supply $X^*$, the demand $d^*$, the consumer
surplus $\Gamma^*$ and the profit $\Pi^*$ at the world price. A state $(\sigma, \gamma, \alpha)$
consists of the production externality $\sigma$, the consumption externality $\gamma$ and the
demand shifter $\alpha$. Fix a state with $\sigma > 0$ and $\gamma > 0$, and suppose that the
subsidy is constrained to a value $s$ while Home chooses the tariff. Write Home's choice through
its import volume $m$: let $p(m; s)$ be the Home consumer price with $d(p; \alpha) - X(p + s) = m$,
and $P^*(m)$ the world price at which Foreign exports $m$, $E^*(P^*(m)) = m$, where
$E^* = X^* - d^*$ is Foreign's export supply, both taken to exist for all $m$ and $s$. Home's
welfare is

$$
W(m; s) = \Gamma(p) + \Pi(p + s) + \bigl(p - P^*(m)\bigr) m - (s - \sigma) X(p + s) -
  \gamma\, d(p; \alpha), \qquad p = p(m; s),
$$

the tariff being $p(m; s) - P^*(m)$. Suppose that $d(\cdot; \alpha)$, $X$ and $E^*$ are twice
continuously differentiable with $d' < 0$, $X' > 0$ and $E^{*\prime} > 0$ at all prices; that for
each $s$ in a neighborhood of $s^N = \sigma - \gamma$, among the import volumes at which the
consumer, producer and world prices are positive, a unique one $\hat M(s)$ maximizes $W(\cdot; s)$;
and that $\partial^2 W / \partial m^2 (\hat M(s^N); s^N) < 0$. Then $\hat M$ is differentiable at
$s^N$ with $\hat M'(s^N) = 0$, and the terms of trade $P^*(\hat M(s))$ and Foreign's welfare
$\Gamma^*(P^*(\hat M(s))) + \Pi^*(P^*(\hat M(s)))$ have the derivative $0$ in $s$ at $s^N$.

Source: H. Horn, G. Maggi and R. W. Staiger, "Trade agreements as endogenously incomplete
contracts", American Economic Review 100 (2010), 394–419 (read in the published article as posted
by R. W. Staiger at Dartmouth College), Section I.D, the explanation after Proposition 1 (p. 403),
and the Appendix, proof of Proposition 1 (p. 416), which shows $W_{Ms} = 0$ at the noncooperative
policies and concludes $\hat M'(s^N) = 0$ from it, under the source's assumptions of increasing
supplies, decreasing demands and $W(\tau, s)$ concave in $\tau$ and $s$ (Section I, pp. 397–399);
the regularity at all prices, and the existence of $p(m; s)$ and $P^*(m)$ for all $m$ and $s$, are
introduced here. -/
theorem hasDerivAt_importChoice (M : Model) {σ γ α : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hd : ContDiff ℝ 2 (M.economy.demand α)) (hd' : ∀ p, deriv (M.economy.demand α) p < 0)
    (hX : ContDiff ℝ 2 M.economy.supply) (hX' : ∀ q, 0 < deriv M.economy.supply q)
    (hEs : ContDiff ℝ 2 M.economy.exportSupply)
    (hEs' : ∀ p, 0 < deriv M.economy.exportSupply p) {price : ℝ → ℝ → ℝ}
    (hprice : ∀ m s, M.economy.demand α (price m s) - M.economy.supply (price m s + s) = m)
    {P : ℝ → ℝ} (hP : ∀ m, M.economy.exportSupply (P m) = m) {Mh : ℝ → ℝ}
    (hM : ∀ᶠ s in 𝓝 (σ - γ), M.economy.IsImportChoice σ γ α price P s (Mh s))
    (hWmm : deriv (fun m => deriv (fun m' => M.economy.importWelfare σ γ α price P m' (σ - γ)) m)
      (Mh (σ - γ)) < 0) :
    HasDerivAt Mh 0 (σ - γ) ∧ HasDerivAt (fun s => P (Mh s)) 0 (σ - γ) ∧
      HasDerivAt (fun s => M.economy.foreignWelfareAt (P (Mh s))) 0 (σ - γ) := by
  have h : M.economy.Regular α price P := ⟨hd, hd', hX, hX', hEs, hEs', hprice, hP⟩
  -- Home's welfare is concave in the tariff, for each subsidy.
  have hconc : ∀ s, ConcaveOn ℝ univ fun τ => M.economy.homeWelfare σ γ α τ s := by
    intro s
    have hc := M.concaveOn_homeWelfare σ γ α hσ hγ
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have key := hc.2 (mem_univ (x, s)) (mem_univ (y, s)) ha hb hab
    have e : a • (x, s) + b • (y, s) = (a • x + b • y, s) := by
      ext
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [← add_mul, hab, one_mul]
    rw [e] at key
    exact key
  exact M.economy.hasDerivAt_importChoice_of_continuousAt hd hd' hX hX' hEs hEs' hprice hP hM hWmm
    (h.continuousAt_importChoice hconc hM)

end Model

end Domains.Economics.HornMaggiStaiger
