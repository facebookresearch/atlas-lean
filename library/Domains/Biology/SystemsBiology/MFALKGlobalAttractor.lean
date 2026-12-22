/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.RectangularInvariant
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Analysis.ODE.WeightedColumnDecay
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mean-field exclusion with Langmuir kinetics

Sites are numbered from zero in the code. Bond `0` is the left reservoir and bond `n` the
right reservoir. The boundary exchange rates belong to the environment terms, not to bonds
between occupied sites.

The difference of two vector fields is exactly a cooperative linear field whose coefficients
are evaluated at the coordinate midpoints. Under `Rates.PersistentRates`, compactness and
propagation from the reservoirs give a uniform interior strip after any positive time. If, in
addition, the total hopping rate is positive on every internal bond, every such bond transfers
uniformly toward the dissipative first site on this strip. A small change of weights then gives
a strictly negative column bound, even when the unweighted bound is zero.
-/

@[expose] public section

open Set
open scoped BigOperators NNReal

noncomputable section

open Filter Topology

namespace MFALK

/-- **Chain rates.** For `n` sites, each of the `n+1` bonds has nonnegative forward and
backward rates, and each site has nonnegative attachment and detachment rates.

Sources: Zarai, Margaliot and Tuller, PLoS ONE 12 (2017), doi:10.1371/journal.pone.0182178,
§1, Eq. (1). -/
structure Rates (n : ℕ) where
  /-- Forward rates `λ` on the two reservoir bonds and all internal bonds, each nonnegative.
Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, §1, Eq. (1). -/
  forward : Fin (n + 1) → ℝ≥0
  /-- Backward rates `γ` on the two reservoir bonds and all internal bonds, each nonnegative.
Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, §1, Eq. (1). -/
  backward : Fin (n + 1) → ℝ≥0
  /-- Attachment rate `β` from the environment at each site, nonnegative.
Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, §1, Eq. (1). -/
  attach : Fin n → ℝ≥0
  /-- Detachment rate `α` to the environment at each site, nonnegative.
Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, §1, Eq. (1). -/
  detach : Fin n → ℝ≥0

namespace Rates

/-- **Environmental supply at a site.** With nonnegative rates this is attachment, plus entry
from the left reservoir at the first site and from the right reservoir at the last.
Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Eqs. (1)–(2). -/
def supply {n : ℕ} (r : Rates n) (i : Fin n) : ℝ :=
  (r.attach i : ℝ) + (if i.val = 0 then (r.forward i.castSucc : ℝ) else 0) +
    (if i.val + 1 = n then (r.backward i.succ : ℝ) else 0)

/-- **Environmental loss at a site.** With nonnegative rates this is detachment, plus backward
exit at the first site and forward exit at the last.
Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Eqs. (1)–(2). -/
def loss {n : ℕ} (r : Rates n) (i : Fin n) : ℝ :=
  (r.detach i : ℝ) + (if i.val = 0 then (r.backward i.castSucc : ℝ) else 0) +
    (if i.val + 1 = n then (r.forward i.succ : ℝ) else 0)

/-- **Internal directed hopping rate.** For nonnegative rates a hop to the next site has its
bond's forward rate, a hop to the preceding site its backward rate, and any other hop rate zero.
Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Eq. (1). -/
def hop {n : ℕ} (r : Rates n) (i j : Fin n) : ℝ :=
  if i.val + 1 = j.val then (r.forward i.succ : ℝ)
  else if j.val + 1 = i.val then (r.backward i.castSucc : ℝ) else 0

/-- **Entry rate per vacancy.** For nonnegative rates the environmental supply plus the sum of
incoming hop rates times their source occupancies is the entry rate per vacancy at a site.
Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Eq. (1). -/
def inflow {n : ℕ} (r : Rates n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.supply i + ∑ j, r.hop j i * x j

/-- **Exit rate per occupant.** For nonnegative rates the environmental loss plus the sum of
outgoing hop rates times the target vacancies is the exit rate per occupant at a site.
Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Eq. (1). -/
def outflow {n : ℕ} (r : Rates n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.loss i + ∑ j, r.hop i j * (1 - x j)

/-- **MFALK vector field.** For nonnegative rates and occupancies `x` the derivative at a
site `i` is `(1 − xᵢ)(bᵢ + ∑ⱼ kⱼᵢ xⱼ) − xᵢ(dᵢ + ∑ⱼ kᵢⱼ(1 − xⱼ))`, where internal hops `k` are
zero except for forward and backward nearest neighbors. The site supply `bᵢ` is attachment plus
left forward and right backward reservoir entry at the corresponding ends; the site loss `dᵢ`
is detachment plus left backward and right forward exit. The polynomial is defined also off the
physical cube; when there is only one site, both reservoirs act there.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Eqs. (1), (11)–(12).
-/
def field {n : ℕ} (r : Rates n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 - x i) * r.inflow x i - x i * r.outflow x i

/-- **Reduction to the ribosome flow model.** For `m+1` sites and arbitrary nonnegative forward
rates, suppose all backward, attachment and detachment rates vanish. At every real state `x`,
the field at site `i` is `λᵢ xₚ(1−xᵢ) − λᵢ₊₁ xᵢ(1−xₛ)` in zero-based indexing. Here `xₚ` is
the preceding occupancy, or `1` at the first site, and `xₛ` is the next occupancy, or `0` at the
last site. When `m=0` both reservoir conventions apply at the same site.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, §1, Eq. (1)
and the ribosome-flow specialization following Eq. (3); the one-site case follows from Eqs.
(11)–(12). -/
theorem field_eq_ribosomeFlow {m : ℕ} (r : Rates (m + 1)) (hγ : r.backward = 0)
    (hβ : r.attach = 0) (hα : r.detach = 0) (x : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    r.field x i = r.forward i.castSucc *
        Fin.cases (motive := fun _ => ℝ) 1 (fun j => x j.castSucc) i * (1 - x i) -
      r.forward i.succ * x i *
        (1 - Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => x j.succ) i) := by
  have hop' (j k : Fin (m + 1)) : r.hop j k =
      if j.val + 1 = k.val then (r.forward j.succ : ℝ) else 0 := by simp [hop, hγ]
  have hin (k : Fin (m + 1)) : r.inflow x k = r.forward k.castSucc *
      Fin.cases (motive := fun _ => ℝ) 1 (fun j => x j.castSucc) k := by
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [inflow, supply, hop', hβ, hγ]
    · have he (l : Fin (m + 1)) : l.val + 1 = j.succ.val ↔ l = j.castSucc := by
        simp [Fin.ext_iff]
      unfold inflow
      simp_rw [hop', he]
      simp [supply, hβ, hγ, ite_mul]
  have hout (k : Fin (m + 1)) : r.outflow x k = r.forward k.succ *
      (1 - Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => x j.succ) k) := by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · have he (l : Fin (m + 1)) : m + 1 ≠ l.val := l.isLt.ne'
      simp [outflow, hop', he, loss, hα, hγ]
    · have he (l : Fin (m + 1)) : j.castSucc.val + 1 = l.val ↔ l = j.succ := by
        rw [Fin.ext_iff]; exact eq_comm
      unfold outflow
      simp_rw [hop', he]
      simp [loss, hα, hγ, j.isLt.ne, ite_mul]
  rw [field, hin, hout]
  ring

/-- **Right-end output.** On a nonempty chain of `m+1` sites with nonnegative rates and state
`x`, the net output is `(λ + α)x − (γ + β)(1 − x)` using the last site's occupancy, detachment
and attachment and the right reservoir's forward and backward rates.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Eq. (3). -/
def output {m : ℕ} (r : Rates (m + 1)) (x : Fin (m + 1) → ℝ) : ℝ :=
  ((r.forward (Fin.last (m + 1)) : ℝ) + r.detach (Fin.last m)) * x (Fin.last m) -
    ((r.backward (Fin.last (m + 1)) : ℝ) + r.attach (Fin.last m)) * (1 - x (Fin.last m))

private theorem hop_nonneg {n : ℕ} (r : Rates n) (i j : Fin n) : 0 ≤ r.hop i j := by
  unfold hop
  split_ifs <;> positivity

private theorem supply_nonneg {n : ℕ} (r : Rates n) (i : Fin n) : 0 ≤ r.supply i := by
  unfold supply
  split_ifs <;> positivity

private theorem loss_nonneg {n : ℕ} (r : Rates n) (i : Fin n) : 0 ≤ r.loss i := by
  unfold loss
  split_ifs <;> positivity

private theorem flow_nonneg {n : ℕ} (r : Rates n) {x : Fin n → ℝ} (hx : x ∈ Icc 0 1) (i : Fin n) :
    0 ≤ r.inflow x i ∧ 0 ≤ r.outflow x i := by
  exact ⟨add_nonneg (r.supply_nonneg _) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (r.hop_nonneg _ _) (hx.1 j)),
    add_nonneg (r.loss_nonneg _) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (r.hop_nonneg _ _) (sub_nonneg.mpr (hx.2 j)))⟩

private theorem smooth_field {n : ℕ} (r : Rates n) : ContDiff ℝ 1 r.field := by
  apply contDiff_pi.2
  intro i
  unfold field inflow outflow
  fun_prop

private theorem inward {n : ℕ} (r : Rates n) (x : Fin n → ℝ) (hx : x ∈ Icc 0 1) (i : Fin n) :
    (x i = 0 → 0 ≤ r.field x i) ∧ (x i = 1 → r.field x i ≤ 0) := by
  obtain ⟨ha, hb⟩ := r.flow_nonneg hx i
  constructor <;> intro hi <;> simp [field, hi, ha, hb]

/-- **Existence in the unit cube.** For nonnegative chain rates, from every initial occupancy in
`[0,1]ⁿ` there is a solution of the MFALK equations for all nonnegative times that stays in the
cube, including at time zero.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, §§1, 2.1. -/
theorem exists_solution {n : ℕ} (r : Rates n) {a : Fin n → ℝ} (ha : a ∈ Icc 0 1) :
    ∃ x : ℝ → Fin n → ℝ, x 0 = a ∧ (∀ t ∈ Ici 0, x t ∈ Icc 0 1) ∧
      ∀ t ∈ Ici 0, HasDerivAt x (r.field (x t)) t := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (0 : Fin n → ℝ) 1))
    ((r.smooth_field.locallyLipschitz).locallyLipschitzOn)
  exact MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc zero_le_one hK r.inward 0 ha

/-- **Cube invariance.** For nonnegative rates, every solution of the MFALK on a closed time
interval `[s,t]` whose state at `s` lies in the closed unit cube stays there throughout `[s,t]`.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, §2.1. -/
theorem mapsTo_cube {n : ℕ} (r : Rates n) {s t : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => r.field) (Icc s t)) (hs : x s ∈ Icc 0 1) :
    MapsTo x (Icc s t) (Icc 0 1) :=
  MathlibExt.Analysis.ODE.mapsTo_Icc_of_inward zero_le_one
    (r.smooth_field.locallyLipschitz) r.inward hx hs

/-- **A steady state in the closed cube.** For any nonnegative chain rates, there is an
occupancy vector in `[0,1]ⁿ` at which every component of the MFALK field vanishes. This does
not assert interiority or uniqueness without hypotheses on the rates.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, §2.3;
the normalized fixed-point map used in the proof is derived here. -/
theorem exists_steadyState {n : ℕ} (r : Rates n) : ∃ e ∈ Icc (0 : Fin n → ℝ) 1, r.field e = 0 := by
  let T (x : Fin n → ℝ) (i : Fin n) := (x i + r.inflow x i) / (1 + r.inflow x i + r.outflow x i)
  have hd {x : Fin n → ℝ} (hx : x ∈ Icc 0 1) (i : Fin n) :
      0 < 1 + r.inflow x i + r.outflow x i := by linarith [(r.flow_nonneg hx i).1,
        (r.flow_nonneg hx i).2]
  have hT : ContinuousOn T (Icc 0 1) := by
    apply continuousOn_pi.2
    intro i
    apply ContinuousOn.div
    · unfold inflow
      fun_prop
    · unfold inflow outflow
      fun_prop
    · exact fun x hx => (hd hx i).ne'
  have hbox : MapsTo T (Icc 0 1) (Icc 0 1) := by
    intro x hx
    constructor <;> intro i
    · exact div_nonneg (add_nonneg (hx.1 i) (r.flow_nonneg hx i).1) (hd hx i).le
    · apply (div_le_one (hd hx i)).2
      linarith [(show x i ≤ 1 from hx.2 i), (r.flow_nonneg hx i).2]
  obtain ⟨e, he, h⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    isCompact_Icc (convex_Icc _ _) (nonempty_Icc.mpr zero_le_one) hT hbox
  refine ⟨e, he, funext fun i => ?_⟩
  have hfix : (e i + r.inflow e i) / (1 + r.inflow e i + r.outflow e i) = e i :=
    congrFun h i
  have hmul := (div_eq_iff (hd he i).ne').mp hfix
  change (1 - e i) * r.inflow e i - e i * r.outflow e i = 0
  linarith only [hmul]


-- A solution with the right derivative at time zero has the same forward values as an ambient
-- differentiable representative. No behavior before time zero is imposed on the input curve.
private theorem extension {n : ℕ} (r : Rates n) {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => r.field) (Ici 0)) (ha : x 0 ∈ Icc 0 1) :
    ∃ y : ℝ → Fin n → ℝ, EqOn y x (Ici 0) ∧ ∀ t ∈ Ici 0, HasDerivAt y (r.field (y t)) t := by
  obtain ⟨y, hy₀, hyC, hy⟩ := r.exists_solution ha
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (0 : Fin n → ℝ) 1))
    r.smooth_field.locallyLipschitz.locallyLipschitzOn
  refine ⟨y, ?_, hy⟩
  intro t ht
  have hB := r.mapsTo_cube (s := 0) (t := t) (hx.mono Icc_subset_Ici_self) ha
  have heq := ODE_solution_unique_of_mem_Icc_right (a := 0) (b := t) (v := fun _ => r.field)
    (s := fun _ => Icc 0 1) (fun _ _ => hK)
    (fun u hu => (hy u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => (hy u hu.1).hasDerivWithinAt) (fun u hu => hyC u hu.1)
    (fun u hu => (hx u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu => (hx u hu.1).mono (Ici_subset_Ici.mpr hu.1))
    (fun u hu => hB (Ico_subset_Icc_self hu)) hy₀
  exact heq ⟨ht, le_rfl⟩

private def transfer {n : ℕ} (r : Rates n) (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  r.hop j i * (1 - (x i + y i) / 2) + r.hop i j * ((x i + y i) / 2)

private def secant {n : ℕ} (r : Rates n) (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  r.transfer x y i j - if i = j then r.supply i + r.loss i + ∑ k, r.transfer x y k i else 0

private theorem transfer_nonneg {n : ℕ} (r : Rates n) {x y : Fin n → ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (i j : Fin n) : 0 ≤ r.transfer x y i j := by
  have hxi : x i ≤ 1 := hx.2 i
  have hyi : y i ≤ 1 := hy.2 i
  exact add_nonneg (mul_nonneg (r.hop_nonneg _ _) (by linarith))
    (mul_nonneg (r.hop_nonneg _ _) (by
      linarith [show 0 ≤ x i from hx.1 i, show 0 ≤ y i from hy.1 i]))

private theorem secant_apply {n : ℕ} (r : Rates n) (x y : Fin n → ℝ) (i : Fin n) :
    r.field x i - r.field y i = ∑ j, r.secant x y i j * (x j - y j) := by
  let H (v : Fin n → ℝ) (j : Fin n) := (1 - v i) * (r.hop j i * v j) -
    v i * (r.hop i j * (1 - v j))
  have hf (v : Fin n → ℝ) : r.field v i = (1 - v i) * r.supply i - v i * r.loss i + ∑ j, H v j := by
    simp only [field, inflow, outflow, H, Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    ring
  have hpair (j) : H x j - H y j =
      r.transfer x y i j * (x j - y j) - r.transfer x y j i * (x i - y i) := by
    dsimp [H, transfer]; ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hpair j)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
  rw [hf, hf]
  simp only [secant, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  linarith only [hsum]

private theorem secant_column {n : ℕ} (r : Rates n) (x y w : Fin n → ℝ) (j : Fin n) :
    (∑ i, w i * r.secant x y i j) =
      (∑ i, (w i - w j) * r.transfer x y i j) - w j * (r.supply j + r.loss j) := by
  simp only [secant, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_mul, Finset.sum_sub_distrib,
    mul_add, Finset.mul_sum]
  ring

private theorem cube_at {n : ℕ} (r : Rates n) {x : ℝ → Fin n → ℝ}
    (hx : ∀ t ∈ Ici 0, HasDerivAt x (r.field (x t)) t) (ha : x 0 ∈ Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ Icc 0 1 :=
  r.mapsTo_cube (s := 0) (t := t) (fun u hu => (hx u hu.1).hasDerivWithinAt) ha ⟨ht, le_rfl⟩

private theorem weighted_estimate {n : ℕ} (r : Rates n) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {s t k : ℝ} (hst : s ≤ t) {x y : ℝ → Fin n → ℝ}
    (hx : ∀ u ∈ Icc s t, HasDerivAt x (r.field (x u)) u)
    (hy : ∀ u ∈ Icc s t, HasDerivAt y (r.field (y u)) u)
    (hxC : ∀ u ∈ Icc s t, x u ∈ Icc 0 1) (hyC : ∀ u ∈ Icc s t, y u ∈ Icc 0 1)
    (hcol : ∀ u ∈ Icc s t, ∀ j, (∑ i, (w i - w j) * r.transfer (x u) (y u) i j) -
      w j * (r.supply j + r.loss j) ≤ k * w j) :
    (∑ i, w i * |x t i - y t i|) ≤ Real.exp (k * (t - s)) * ∑ i, w i * |x s i - y s i| := by
  apply MathlibExt.Analysis.ODE.weighted_l1_le_exp_of_column_sum hst hw
    (A := fun u => r.secant (x u) (y u)) (z := fun u i => x u i - y u i)
  · intro u hu i
    rw [← r.secant_apply]
    exact (hasDerivAt_pi.mp (hx u hu) i).sub (hasDerivAt_pi.mp (hy u hu) i)
  · intro u hu i j hij
    simpa [secant, hij] using r.transfer_nonneg (hxC u hu) (hyC u hu) i j
  · intro u hu j
    rw [r.secant_column]
    exact hcol u hu j

/-- **ℓ¹ contraction rate.** For a nonempty chain of `m+1` sites with nonnegative rates, `η` is
the largest of the negatives of the total environmental exchange rates at individual sites,
including the reservoir terms at the endpoints. Both ends contribute for a one-site chain.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Proposition 2
for distinct endpoints. The one-site exponent, with both reservoirs, is derived here from
Eqs. (11)–(12). -/
def eta {m : ℕ} (r : Rates (m + 1)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => -(r.supply j + r.loss j))

private theorem l1_contraction_aux {m : ℕ} (r : Rates (m + 1)) {x y : ℝ → Fin (m + 1) → ℝ}
    (hx : ∀ t ∈ Ici 0, HasDerivAt x (r.field (x t)) t)
    (hy : ∀ t ∈ Ici 0, HasDerivAt y (r.field (y t)) t)
    (ha : x 0 ∈ Icc 0 1) (hb : y 0 ∈ Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    r.eta ≤ 0 ∧ (∑ i, |x t i - y t i|) ≤ Real.exp (r.eta * t) * ∑ i, |x 0 i - y 0 i| := by
  constructor
  · exact (Finset.sup'_le_iff _ _).mpr fun i _ => neg_nonpos.mpr (add_nonneg (r.supply_nonneg i)
      (r.loss_nonneg i))
  · have h := r.weighted_estimate (w := fun _ => 1) (fun _ => zero_lt_one) (k := r.eta) ht
      (fun u hu => hx u hu.1) (fun u hu => hy u hu.1)
      (fun _ hu => r.cube_at hx ha hu.1) (fun _ hu => r.cube_at hy hb hu.1) (by
        intro u hu j
        simpa only [sub_self, zero_mul, Finset.sum_const_zero, one_mul, zero_sub, mul_one, eta]
          using Finset.le_sup' (fun i => -(r.supply i + r.loss i)) (Finset.mem_univ j))
    simpa using h

private def dual {n : ℕ} (r : Rates n) : Rates n := ⟨r.backward, r.forward, r.detach, r.attach⟩

private theorem dual_hop {n : ℕ} (r : Rates n) (i j : Fin n) : r.dual.hop i j = r.hop j i := by
  by_cases a : i.val + 1 = j.val
  · have b : j.val + 1 ≠ i.val := by omega
    have e : i.succ = j.castSucc := Fin.ext a
    simp [hop, dual, a, b, e]
  · by_cases b : j.val + 1 = i.val
    · have e : j.succ = i.castSucc := Fin.ext b
      simp [hop, dual, a, b, e]
    · simp [hop, a, b]

private theorem dual_field {n : ℕ} (r : Rates n) (x : Fin n → ℝ) (i : Fin n) :
    r.dual.field (1 - x) i = -r.field x i := by
  simp only [field, inflow, outflow, Pi.sub_apply, Pi.one_apply, sub_sub_cancel,
    dual_hop, show r.dual.supply i = r.loss i from rfl,
    show r.dual.loss i = r.supply i from rfl]
  ring

private def leftEnabled {n : ℕ} (r : Rates n) : Prop :=
  (∀ i : Fin n, 0 < (r.forward i.castSucc : ℝ) + r.attach i) ∧ 0 < r.forward (Fin.last n)

private def allForward {n : ℕ} (r : Rates n) : Prop := ∀ j, 0 < r.forward j

/-- **Two-sided persistence hypothesis.** All rates are nonnegative. Either both
`λᵢ + βᵢ₊₁ > 0` and `γᵢ + αᵢ₊₁ > 0` hold at every bond `0 ≤ i ≤ n`, using zero for the two
site rates at `n+1`, or all forward rates are positive, or all backward rates are positive.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Proposition 1,
Eqs. (4)–(6); the two-sided sufficient hypothesis is a correction, not the printed disjunction.
-/
def PersistentRates {n : ℕ} (r : Rates n) : Prop :=
  (((∀ i : Fin n, 0 < (r.forward i.castSucc : ℝ) + r.attach i) ∧ 0 < r.forward (Fin.last n)) ∧
    ((∀ i : Fin n, 0 < (r.backward i.castSucc : ℝ) + r.detach i) ∧ 0 < r.backward (Fin.last n))) ∨
    (∀ j, 0 < r.forward j) ∨ (∀ j, 0 < r.backward j)

private theorem forward_left {n : ℕ} (r : Rates n) (h : r.allForward) : r.leftEnabled :=
  ⟨fun i => add_pos_of_pos_of_nonneg (show 0 < (r.forward i.castSucc : ℝ) from h _) (r.attach i).2,
    h _⟩

private theorem persistent_dual {n : ℕ} (r : Rates n)
    (h : r.PersistentRates) : r.dual.PersistentRates := by
  rcases h with h | h | h
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private theorem interior_test {m : ℕ} (r : Rates (m + 1)) (hP : r.PersistentRates)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ Icc 0 1)
    (hz : ∀ i, x i = 0 → r.field x i = 0) : ∀ i, 0 < x i := by
  have hI (i) (h : x i = 0) : r.inflow x i = 0 := by simpa [field, h] using hz i h
  have hseed (i) (h : 0 < r.supply i) : 0 < x i := by
    by_contra! hneg
    have he := hI i (le_antisymm hneg (hx.1 i))
    have hsum := Finset.sum_nonneg (s := Finset.univ) (fun j _ =>
      mul_nonneg (r.hop_nonneg j i) (show 0 ≤ x j from hx.1 j))
    dsimp [inflow] at he
    linarith
  have hmove (i j) (hi : 0 < x i) (hij : 0 < r.hop i j) : 0 < x j := by
    by_contra! hn
    have he := hI j (le_antisymm hn (hx.1 j))
    have hterm := Finset.single_le_sum (f := fun k => r.hop k j * x k)
      (fun k _ => mul_nonneg (r.hop_nonneg _ _) (hx.1 k)) (Finset.mem_univ i)
    dsimp [inflow] at he
    linarith [r.supply_nonneg j, mul_pos hij hi]
  have hatt (i) (h : 0 < (r.attach i : ℝ)) : 0 < x i := by
    apply hseed; unfold supply; split_ifs <;> positivity
  have hleft (h : r.leftEnabled) : ∀ i, 0 < x i := by
    apply Fin.induction
    · apply hseed
      have h0 := h.1 0
      unfold supply
      simp only [Fin.val_zero, ite_true]
      apply add_pos_of_pos_of_nonneg (by linarith only [h0])
      exact ite_nonneg (r.backward _).2 le_rfl
    · intro j ih
      have ha := h.1 j.succ
      by_cases hb : 0 < (r.attach j.succ : ℝ)
      · exact hatt _ hb
      · apply hmove j.castSucc j.succ ih
        simp only [hop, Fin.val_castSucc, Fin.val_succ, ite_true]
        change 0 < (r.forward j.succ.castSucc : ℝ)
        linarith
  rcases hP with h | h | h
  · exact hleft h.1
  · exact hleft (r.forward_left h)
  · apply Fin.reverseInduction
    · apply hseed
      have he : 0 < (r.backward (Fin.last m).succ : ℝ) := h _
      unfold supply
      simp only [Fin.val_last, ite_true]
      split_ifs <;> positivity
    · intro j ih
      apply hmove j.succ j.castSucc ih
      have hh : j.val + 1 + 1 ≠ j.val := by omega
      simpa [hop, hh] using (show 0 < (r.backward j.succ.castSucc : ℝ) from h _)

private theorem interior_faces {m : ℕ} (r : Rates (m + 1)) (hP : r.PersistentRates)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ Icc 0 1)
    (hz : ∀ i, x i = 0 → r.field x i = 0) (ho : ∀ i, x i = 1 → r.field x i = 0) :
    ∀ i, x i ∈ Ioo (0 : ℝ) 1 := by
  have hv : (1 - x) ∈ Icc (0 : Fin (m + 1) → ℝ) 1 := by
    constructor <;> intro i
    · exact sub_nonneg.mpr (hx.2 i)
    · exact sub_le_self _ (hx.1 i)
  have hu := r.dual.interior_test (r.persistent_dual hP) hv (by
    intro i hi
    have hi' : x i = 1 := by change 1 - x i = 0 at hi; linarith
    rw [r.dual_field, ho i hi', neg_zero])
  exact fun i => ⟨r.interior_test hP hx hz i, sub_pos.mp (hu i)⟩

private theorem interior_at {m : ℕ} (r : Rates (m + 1)) (hP : r.PersistentRates)
    {x : ℝ → Fin (m + 1) → ℝ} (hx : ∀ t ∈ Ici 0, HasDerivAt x (r.field (x t)) t)
    (ha : x 0 ∈ Icc 0 1) {t : ℝ} (ht : 0 < t) : ∀ i, x t i ∈ Ioo (0 : ℝ) 1 := by
  apply r.interior_faces hP (r.cube_at hx ha ht.le)
  · intro i hi
    have hmin : IsLocalMin (fun u => x u i) t := by
      filter_upwards [lt_mem_nhds ht] with u hu
      change x t i ≤ x u i
      rw [hi]
      exact (r.cube_at hx ha (le_of_lt hu)).1 i
    exact hmin.hasDerivAt_eq_zero (hasDerivAt_pi.mp (hx t ht.le) i)
  · intro i hi
    have hmax : IsLocalMax (fun u => x u i) t := by
      filter_upwards [lt_mem_nhds ht] with u hu
      change x u i ≤ x t i
      rw [hi]
      exact (r.cube_at hx ha (le_of_lt hu)).2 i
    exact hmax.hasDerivAt_eq_zero (hasDerivAt_pi.mp (hx t ht.le) i)

private theorem persistence_aux {m : ℕ} (r : Rates (m + 1)) (hP : r.PersistentRates)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ d ∈ Ioc (0 : ℝ) (1 / 2), ∀ x : ℝ → Fin (m + 1) → ℝ,
      (∀ u ∈ Ici 0, HasDerivAt x (r.field (x u)) u) → x 0 ∈ Icc 0 1 →
      ∀ t ∈ Ici 0, ∀ i, x (t + τ) i ∈ Icc d (1 - d) := by
  let C := Icc (0 : Fin (m + 1) → ℝ) 1
  choose X h0 hC hODE using fun a : C => r.exists_solution a.property
  have hlip (i) : Continuous (fun a : C => X a τ i) := by
    apply LipschitzWith.continuous (K := (Fintype.card (Fin (m + 1)) : ℝ≥0))
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have h := r.l1_contraction_aux (hODE a) (hODE b) (hC a 0 le_rfl) (hC b 0 le_rfl) hτ.le
    have h₁ : Real.exp (r.eta * τ) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg h.1 hτ.le)
    calc dist (X a τ i) (X b τ i) = |X a τ i - X b τ i| := Real.dist_eq _ _
      _ ≤ ∑ j, |X a τ j - X b τ j| := Finset.single_le_sum
        (fun j _ => abs_nonneg (X a τ j - X b τ j)) (Finset.mem_univ i)
      _ ≤ ∑ j, |X a 0 j - X b 0 j| := h.2.trans (mul_le_of_le_one_left (by positivity) h₁)
      _ ≤ ∑ _j : Fin (m + 1), dist a b := Finset.sum_le_sum fun j _ => by
        rw [h0 a, h0 b, ← Real.dist_eq]; exact dist_le_pi_dist a.val b.val j
      _ = _ := by simp
  have hi (i) := (isCompact_univ : IsCompact (univ : Set C)).exists_forall_le'
    (a := (0 : ℝ)) (f := fun a : C => min (X a τ i) (1 - X a τ i))
    ((hlip i).min (continuous_const.sub (hlip i))).continuousOn (by
      intro a _
      obtain ⟨hu, hv⟩ := r.interior_at hP (hODE a) (hC a 0 le_rfl) hτ i
      exact lt_min hu (sub_pos.mpr hv))
  choose d hd hd' using hi
  let d₀ := Finset.univ.inf' Finset.univ_nonempty d
  refine ⟨min (1 / 2) d₀, ⟨lt_min (by norm_num) ((Finset.lt_inf'_iff _).mpr fun j _ => hd j),
    min_le_left _ _⟩, ?_⟩
  intro x hx ha t ht i
  let b : C := ⟨x t, r.cube_at hx ha ht⟩
  let y (u : ℝ) := x (t + u)
  have hy (u : ℝ) (hu : 0 ≤ u) : HasDerivAt y (r.field (y u)) u := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [y, Function.comp_def] using
      (hasDerivAt_pi.mp (hx (t + u) (add_nonneg ht hu)) i).comp u ((hasDerivAt_id u).const_add t)
  have hy₀ : y 0 = b := by simp [y, b]
  have h := (r.l1_contraction_aux hy (hODE b) (by rw [hy₀]; exact b.property)
    (hC b 0 le_rfl) hτ.le).2
  rw [hy₀, h0 b] at h
  simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero] at h
  have heq := (Finset.single_le_sum (f := fun j => |y τ j - X b τ j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans h
  have hei : y τ i = X b τ i := sub_eq_zero.mp (abs_nonpos_iff.mp heq)
  change y τ i ∈ _
  rw [hei]
  have hd₀ : min (1 / 2) d₀ ≤ d i := (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hdᵢ := le_min_iff.mp (hd' i b (mem_univ _))
  exact ⟨hd₀.trans hdᵢ.1, by linarith [hdᵢ.2]⟩

private theorem positive_boundary_loss {m : ℕ} (r : Rates (m + 1)) (hP : r.PersistentRates) :
    0 < r.supply 0 + r.loss 0 := by
  have h : 0 < (r.forward (0 : Fin (m + 1)).castSucc : ℝ) + r.attach 0 ∨
      0 < (r.backward (0 : Fin (m + 1)).castSucc : ℝ) := by
    rcases hP with h | h | h
    · exact Or.inl (h.1.1 0)
    · exact Or.inl ((r.forward_left h).1 0)
    · exact Or.inr (h _)
  rcases h with h | h
  · apply add_pos_of_pos_of_nonneg _ (r.loss_nonneg _)
    unfold supply
    simp only [Fin.val_zero, ite_true]
    exact add_pos_of_pos_of_nonneg (by rwa [add_comm]) (ite_nonneg (r.backward _).2 le_rfl)
  · apply add_pos_of_nonneg_of_pos (r.supply_nonneg _) _
    unfold loss
    simp only [Fin.val_zero, ite_true]
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (r.detach _).2 h)
      (ite_nonneg (r.forward _).2 le_rfl)

private theorem transfer_le {n : ℕ} (r : Rates n) {x y : Fin n → ℝ} (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 1) (i j : Fin n) : r.transfer x y i j ≤ r.hop j i + r.hop i j := by
  have hl : 0 ≤ (x i + y i) / 2 := by linarith [show 0 ≤ x i from hx.1 i, show 0 ≤ y i from hy.1 i]
  have hu : (x i + y i) / 2 ≤ 1 := by linarith [show x i ≤ 1 from hx.2 i, show y i ≤ 1 from hy.2 i]
  exact add_le_add (mul_le_of_le_one_right (r.hop_nonneg _ _) (sub_le_self _ hl))
    (mul_le_of_le_one_right (r.hop_nonneg _ _) hu)

private theorem nonexpansion {m : ℕ} (r : Rates (m + 1)) {x y : ℝ → Fin (m + 1) → ℝ}
    (hx : ∀ t ∈ Ici 0, HasDerivAt x (r.field (x t)) t)
    (hy : ∀ t ∈ Ici 0, HasDerivAt y (r.field (y t)) t)
    (ha : x 0 ∈ Icc 0 1) (hb : y 0 ∈ Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, |x t i - y t i|) ≤ ∑ i, |x 0 i - y 0 i| := by
  have h := r.l1_contraction_aux hx hy ha hb ht
  exact h.2.trans (mul_le_of_le_one_left (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h.1 ht)))

private theorem contraction_after_overshoot_aux {m : ℕ} (r : Rates (m + 1)) (hP : r.PersistentRates)
    (hconn : ∀ j : Fin m, 0 < (r.forward j.castSucc.succ : ℝ) + r.backward j.castSucc.succ)
    {ε : ℝ} (hε : 0 < ε) : ∃ ℓ > 0, ∀ x y : ℝ → Fin (m + 1) → ℝ,
      (∀ t ∈ Ici 0, HasDerivAt x (r.field (x t)) t) →
      (∀ t ∈ Ici 0, HasDerivAt y (r.field (y t)) t) → x 0 ∈ Icc 0 1 → y 0 ∈ Icc 0 1 →
      ∀ t ∈ Ici 0, (∑ i, |x t i - y t i|) ≤
        (1 + ε) * Real.exp (-ℓ * t) * ∑ i, |x 0 i - y 0 i| := by
  classical
  obtain ⟨d, hd, hpersist⟩ := r.persistence_aux hP (τ := 1) zero_lt_one
  let cap (i j : Fin (m + 1)) := r.hop j i + r.hop i j
  have hcap (i j) : 0 ≤ cap i j := add_nonneg (r.hop_nonneg _ _) (r.hop_nonneg _ _)
  let M := 1 + ∑ j, ∑ i, cap i j
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hcap i j)
  have hsum (j) : (∑ i, cap i j) ≤ M := by
    have h := Finset.single_le_sum (f := fun j => ∑ i, cap i j)
      (fun j _ => Finset.sum_nonneg fun i _ => hcap i j) (Finset.mem_univ j)
    dsimp only [M]; linarith
  obtain ⟨δ, hδ, hδ'⟩ := (isCompact_univ : IsCompact (univ : Set (Fin m))).exists_forall_le'
    (f := fun j => cap j.castSucc j.succ * d) (a := 0) continuous_of_discreteTopology.continuousOn
    (by intro j _
        apply mul_pos _ hd.1
        have hh : j.val + 1 + 1 ≠ j.val := by omega
        have hj := hconn j
        rw [add_comm] at hj
        simpa [cap, hop, hh] using hj)
  let K := 1 + ε / 2
  have hK : 0 < K := by dsimp [K]; linarith
  obtain ⟨w, hw, k, hk, hdec⟩ := MathlibExt.Analysis.ODE.exists_chain_weights
    (c := fun i => r.supply i + r.loss i)
    (fun i => add_nonneg (r.supply_nonneg i) (r.loss_nonneg i))
    (r.positive_boundary_loss hP) hM hδ (ε := ε / 2) (half_pos hε)
  let ℓ := min (-k) (Real.log ((1 + ε) / K))
  have hr : 1 < (1 + ε) / K := (one_lt_div hK).mpr (by dsimp [K]; linarith)
  have hℓ : 0 < ℓ := lt_min (neg_pos.mpr hk) (Real.log_pos hr)
  have hℓk : ℓ ≤ -k := min_le_left _ _
  have hG : K * Real.exp ℓ ≤ 1 + ε := by
    have h := Real.exp_le_exp.mpr (min_le_right (-k) (Real.log ((1 + ε) / K)))
    rw [Real.exp_log (zero_lt_one.trans hr)] at h
    simpa only [mul_comm K] using (le_div_iff₀ hK).mp h
  refine ⟨ℓ, hℓ, ?_⟩
  intro x y hx hy ha hb t ht
  let D (u : ℝ) := ∑ i, |x u i - y u i|
  have hD (u) : 0 ≤ D u := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hnon (u) (hu : 0 ≤ u) : D u ≤ D 0 := r.nonexpansion hx hy ha hb hu
  change D t ≤ (1 + ε) * Real.exp (-ℓ * t) * D 0
  by_cases hshort : t ≤ 1
  · apply (hnon t ht).trans
    apply le_mul_of_one_le_left (hD 0)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
    calc Real.exp (ℓ * t) ≤ Real.exp ℓ := Real.exp_le_exp.mpr (mul_le_of_le_one_right hℓ.le hshort)
      _ ≤ K * Real.exp ℓ := le_mul_of_one_le_left (Real.exp_pos _).le (by dsimp [K]; linarith)
      _ ≤ 1 + ε := hG
  have hlong : 1 ≤ t := (lt_of_not_ge hshort).le
  have hstrip {z : ℝ → Fin (m + 1) → ℝ} (hz : ∀ u ∈ Ici 0, HasDerivAt z (r.field (z u)) u)
      (hza : z 0 ∈ Icc 0 1) {u : ℝ} (hu : 1 ≤ u) (i) : z u i ∈ Icc d (1 - d) := by
    simpa using hpersist z hz hza (u - 1) (sub_nonneg.mpr hu) i
  have H := r.weighted_estimate (fun i => lt_of_lt_of_le zero_lt_one (hw i).1) (k := k) hlong
    (fun u hu => hx u (zero_le_one.trans hu.1)) (fun u hu => hy u (zero_le_one.trans hu.1))
    (fun u hu => r.cube_at hx ha (zero_le_one.trans hu.1))
    (fun u hu => r.cube_at hy hb (zero_le_one.trans hu.1)) (by
      intro u hu
      have hu₀ := zero_le_one.trans hu.1
      apply hdec (r.transfer (x u) (y u))
      · exact r.transfer_nonneg (r.cube_at hx ha hu₀) (r.cube_at hy hb hu₀)
      · intro j
        exact (Finset.sum_le_sum fun i _ => r.transfer_le (r.cube_at hx ha hu₀)
          (r.cube_at hy hb hu₀) i j).trans (hsum j)
      · intro j
        obtain ⟨hl, hh⟩ := hstrip hx ha hu.1 j.castSucc
        obtain ⟨hl', hh'⟩ := hstrip hy hb hu.1 j.castSucc
        apply (hδ' j (mem_univ _)).trans
        rw [show cap j.castSucc j.succ * d = r.hop j.succ j.castSucc * d +
          r.hop j.castSucc j.succ * d by unfold cap; ring]
        exact add_le_add (mul_le_mul_of_nonneg_left (by linarith : d ≤
          1 - (x u j.castSucc + y u j.castSucc) / 2) (r.hop_nonneg _ _))
          (mul_le_mul_of_nonneg_left (by linarith) (r.hop_nonneg _ _)))
  have hW : (∑ i, w i * |x 1 i - y 1 i|) ≤ K * D 1 := by
    dsimp only [D]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i).2 (abs_nonneg _)
  have hE : Real.exp (k * (t - 1)) ≤ Real.exp ℓ * Real.exp (-ℓ * t) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show k + ℓ ≤ 0 by linarith) (sub_nonneg.mpr hlong)]
  calc D t ≤ ∑ i, w i * |x t i - y t i| := Finset.sum_le_sum fun i _ =>
          le_mul_of_one_le_left (abs_nonneg _) (hw i).1
    _ ≤ _ := H
    _ ≤ (Real.exp ℓ * Real.exp (-ℓ * t)) * (K * D 0) :=
      mul_le_mul hE (hW.trans (mul_le_mul_of_nonneg_left (hnon 1 zero_le_one) hK.le))
        (Finset.sum_nonneg fun i _ => mul_nonneg (zero_le_one.trans (hw i).1) (abs_nonneg _))
        (by positivity)
    _ = (K * Real.exp ℓ) * Real.exp (-ℓ * t) * D 0 := by ring
    _ ≤ _ := by gcongr


/-- **ℓ¹ estimate.** For any nonempty chain with nonnegative rates, two solutions of its
MFALK equations on nonnegative times starting in the unit cube have ℓ¹ distance at time `t ≥ 0`
at most `exp(ηt)` times their initial ℓ¹ distance, where `η ≤ 0` is the maximum over the sites of
minus the total environmental exchange rate. No persistence or connectedness is required.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Proposition 2
for distinct endpoints. The one-site exponent, with both reservoirs, is derived here from
Eqs. (11)–(12). -/
theorem l1_contraction {m : ℕ} (r : Rates (m + 1)) {x y : ℝ → Fin (m + 1) → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => r.field) (Ici 0))
    (hy : IsIntegralCurveOn y (fun _ => r.field) (Ici 0))
    (ha : x 0 ∈ Icc 0 1) (hb : y 0 ∈ Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    r.eta ≤ 0 ∧ (∑ i, |x t i - y t i|) ≤ Real.exp (r.eta * t) * ∑ i, |x 0 i - y 0 i| := by
  obtain ⟨u, hu, hdu⟩ := r.extension hx ha
  obtain ⟨v, hv, hdv⟩ := r.extension hy hb
  have hu₀ := hu (show 0 ∈ Ici (0 : ℝ) from le_rfl)
  have hv₀ := hv (show 0 ∈ Ici (0 : ℝ) from le_rfl)
  simpa only [hu ht, hv ht, hu₀, hv₀] using
    r.l1_contraction_aux hdu hdv (by rwa [hu₀]) (by rwa [hv₀]) ht

/-- **Uniform persistence.** For a nonempty MFALK chain with nonnegative rates, assume one of the
following conditions: at every bond both `λᵢ+βᵢ₊₁` and `γᵢ+αᵢ₊₁` are positive (with the final
site-rate padding zero), or all forward rates are positive, or all backward rates are positive.
After every positive time `τ` there is a common `0 < d ≤ 1/2` such that every occupancy of every
solution starting in the cube belongs to `[d,1−d]` at every time `t+τ` for `t ≥ 0`.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Proposition 1;
proved here under the corrected rate hypothesis. -/
theorem persistence {m : ℕ} (r : Rates (m + 1)) (hP : r.PersistentRates) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d ∈ Ioc (0 : ℝ) (1 / 2), ∀ x : ℝ → Fin (m + 1) → ℝ,
      IsIntegralCurveOn x (fun _ => r.field) (Ici 0) → x 0 ∈ Icc 0 1 →
      ∀ t ∈ Ici 0, ∀ i, x (t + τ) i ∈ Icc d (1 - d) := by
  obtain ⟨d, hd, H⟩ := r.persistence_aux hP hτ
  refine ⟨d, hd, ?_⟩
  intro x hx ha t ht i
  obtain ⟨u, hu, hdv⟩ := r.extension hx ha
  simpa only [hu (show t + τ ∈ Ici 0 from add_nonneg ht hτ.le)] using
    H u hdv (by rwa [hu le_rfl]) t ht i

/-- **Contraction after arbitrarily small overshoot.** For `m+1` sites, assume nonnegative
rates and positive total hopping rate on every internal bond. Assume also that at every bond
both `λᵢ+βᵢ₊₁` and `γᵢ+αᵢ₊₁` are positive (with final site-rate padding zero), or all forward
rates are positive, or all backward rates are positive. For every `ε>0` there
is `ℓ>0`, independent of the solutions and time, such that two MFALK solutions starting in the
cube satisfy `‖x(t)−y(t)‖₁ ≤ (1+ε) exp(−ℓt) ‖x(0)−y(0)‖₁` at every `t ≥ 0`.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Proposition 3,
Eq. (10); proved here using the corrected persistence assumption. -/
theorem contraction_after_overshoot {m : ℕ} (r : Rates (m + 1)) (hP : r.PersistentRates)
    (hconn : ∀ j : Fin m, 0 < (r.forward j.castSucc.succ : ℝ) + r.backward j.castSucc.succ)
    {ε : ℝ} (hε : 0 < ε) : ∃ ℓ > 0, ∀ x y : ℝ → Fin (m + 1) → ℝ,
      IsIntegralCurveOn x (fun _ => r.field) (Ici 0) →
      IsIntegralCurveOn y (fun _ => r.field) (Ici 0) →
      x 0 ∈ Icc 0 1 → y 0 ∈ Icc 0 1 → ∀ t ∈ Ici 0, (∑ i, |x t i - y t i|) ≤
        (1 + ε) * Real.exp (-ℓ * t) * ∑ i, |x 0 i - y 0 i| := by
  obtain ⟨ℓ, hℓ, H⟩ := r.contraction_after_overshoot_aux hP hconn hε
  refine ⟨ℓ, hℓ, ?_⟩
  intro x y hx hy ha hb t ht
  obtain ⟨u, hu, hdu⟩ := r.extension hx ha
  obtain ⟨v, hv, hdv⟩ := r.extension hy hb
  have hu₀ := hu (show 0 ∈ Ici (0 : ℝ) from le_rfl)
  have hv₀ := hv (show 0 ∈ Ici (0 : ℝ) from le_rfl)
  simpa only [hu ht, hv ht, hu₀, hv₀] using
    H u v hdu hdv (by rwa [hu₀]) (by rwa [hv₀]) t ht

/-- **Unique globally attracting interior steady state.** In a nonempty chain with nonnegative
rates, assume positive total hopping rate on each internal bond. Assume also that at every bond
both `λᵢ+βᵢ₊₁` and `γᵢ+αᵢ₊₁` are positive (with final site-rate padding zero), or all forward
rates are positive, or all backward rates are positive. There is an
interior zero of the MFALK field. It is the only zero in the closed cube, and every solution
starting anywhere in that cube converges to it as time tends to infinity.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Corollary 1;
proved here with the corrected persistence hypothesis. -/
theorem globally_attracting_steadyState {m : ℕ} (r : Rates (m + 1)) (hP : r.PersistentRates)
    (hconn : ∀ j : Fin m, 0 < (r.forward j.castSucc.succ : ℝ) + r.backward j.castSucc.succ) :
    ∃ e : Fin (m + 1) → ℝ, (∀ i, e i ∈ Ioo (0 : ℝ) 1) ∧ r.field e = 0 ∧
      (∀ f ∈ Icc (0 : Fin (m + 1) → ℝ) 1, r.field f = 0 → f = e) ∧
      ∀ x : ℝ → Fin (m + 1) → ℝ, IsIntegralCurveOn x (fun _ => r.field) (Ici 0) →
        x 0 ∈ Icc 0 1 → Tendsto x atTop (𝓝 e) := by
  obtain ⟨e, heC, he⟩ := r.exists_steadyState
  have he' (i) : r.field e i = 0 := congrFun he i
  have hi := r.interior_faces hP heC (fun i _ => he' i) (fun i _ => he' i)
  have hc {v : Fin (m + 1) → ℝ} (hv : r.field v = 0) (t : ℝ) :
      HasDerivAt (fun _ : ℝ => v) (r.field v) t := hv ▸ hasDerivAt_const t v
  obtain ⟨ℓ, hℓ, hdec⟩ := r.contraction_after_overshoot hP hconn (ε := 1) zero_lt_one
  have hlim (x : ℝ → Fin (m + 1) → ℝ) (hx : IsIntegralCurveOn x (fun _ => r.field) (Ici 0))
      (ha : x 0 ∈ Icc 0 1) : Tendsto x atTop (𝓝 e) := by
    let d := ∑ i, |x 0 i - e i|
    have hlin : Tendsto (fun t : ℝ => ℓ * t) atTop atTop := tendsto_id.const_mul_atTop hℓ
    have hE : Tendsto (fun t : ℝ => Real.exp (-ℓ * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    have hE' : Tendsto (fun t : ℝ => (1 + 1) * Real.exp (-ℓ * t) * d) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hE.const_mul (1 + 1)).mul_const d
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hE'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h := hdec x (fun _ => e) hx (fun u _ => (hc he u).hasDerivWithinAt) ha heC t ht
    apply le_trans _ h
    apply (dist_pi_le_iff (Finset.sum_nonneg fun i _ => abs_nonneg (x t i - e i))).mpr
    intro i
    rw [Real.dist_eq]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (x t j - e j)) (Finset.mem_univ i)
  refine ⟨e, hi, he, ?_, hlim⟩
  intro f hf hf₀
  exact tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℝ => f) atTop (𝓝 f))
    (hlim (fun _ => f) (fun t _ => (hc hf₀ t).hasDerivWithinAt) hf)

end Rates
end MFALK
