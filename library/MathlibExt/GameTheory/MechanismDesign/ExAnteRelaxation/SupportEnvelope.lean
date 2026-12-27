/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Deriv
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.GeneralAuction

@[expose] public section

/-! # Incentive compatibility on the support only

`integral_payment_le_of_concave_general` asks for incentive compatibility between every report
and every type in `[0, ∞)`. A mechanism designed for a law `μ` is often only incentive
compatible among the reports and types of a set `S` carrying all of `μ` (`μ Sᶜ = 0`). Types
outside `S` occur with probability zero under truthful play, but a report outside `S` is still
available to a type that deviates; excluding such reports is a separate modeling restriction,
not a consequence of the law. The results here assume incentive compatibility only for the
pairs of a report in `S` and a type in `S`, and individual rationality only at the types in `S`;
no incentive or participation constraint is assumed for reports or types outside `S`. The other
hypotheses (measurability, allocations in `[0, 1]`, integrable payments, and for the auction ex
post feasibility) are stated as usual. Continuing the rules flat across a gap of `S` does not in
general give an incentive-compatible mechanism: for values `1` and `3`, selling at price `2` to
every type `t ≥ 3` is incentive compatible between the two support types, but type `5 / 2` gains
`1 / 2` by reporting `3`.

Instead, take the menu utility `U t = sup ({0} ∪ {t Q s - P s | s ∈ S})`, the supremum of the
utilities of the support options and of the null option (the real `sSup`, which is `0` for a set
that is not bounded above). When the options are incentive compatible among the types of `S` and
`Q ∈ [0, 1]` on `S`, these utilities are bounded above and `U` is a convex, nondecreasing and
`1`-Lipschitz function of the type; off `S` the supremum need not be attained by any option. On
`S` it is the truthful utility, by support-restricted incentive compatibility and individual
rationality. Keep `(Q, P)` on `S`, and off `S` take as allocation `Q̃ t` the infimum of the
right secant slopes `(U t' - U t) / (t' - t)`, `t' > t`, which under these hypotheses is the
right derivative of `U` (`hasDerivWithinAt_menuUtility`), with payment `t Q̃ t - U t`. This
gives single-agent interim rules `(Q̃, P̃)` that are incentive compatible at every type, with
`Q̃ ∈ [0, 1]` and `U 0 ≥ 0`, and equal to `(Q, P)` on `S` (`envelopeAlloc`, `envelopePay`,
`isIncentiveCompatibleOn_envelope`). These rules are a device of the proof, not an auction the
seller runs. Since `μ` is carried by `S`, both rules agree with the original ones `μ`-almost
everywhere, and the general bound transfers:

`∫ P dμ ≤ R (∫ Q dμ)`   (`integral_payment_le_of_concave_support`),

for `R` concave on `[0, 1]` with `c * q ≤ R q` whenever `c ≥ 0`, `q ∈ [0, 1]` and
`q ≤ μ.real [c, ∞)`.

No closedness or finiteness of `S` and no finite mean of `μ` is assumed. Individual
rationality on `S` follows from individual rationality at a least element of `S`
(`truthfulUtility_nonneg_of_isLeast`). The auction version replaces the interim incentive
hypothesis of `integral_sum_payment_le_exAnteRevenue_general` by incentive compatibility among
the reports and types of a carrier of each bidder's law and individual rationality at its types
(`integral_sum_payment_le_exAnteRevenue_support`). It extends only the single-agent interim
rules in the proof; the auction's ex post rules, its feasibility and its payments are those of
the given mechanism.

The carrier hypothesis is needed. For the point mass at `1` and `S = {3}`, which does not carry
it, take the constant rules that allocate the item and charge `3` at every report. They are
incentive compatible and individually rational on `S`, but the buyer's actual type `1` has
utility `-2`, and the expected payment `3` exceeds `R 1 = 1` for the curve `R q = q`, which
satisfies the posted-price condition above. The test module checks this, and that off `S` the
menu utility can exceed the truthful utility of the original rules.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

section Envelope

variable (S : Set ℝ) (Q P : ℝ → ℝ)

/-- **Menu utility.** The supremum of the utilities `t * Q s - P s` of type `t` over the options
`(Q s, P s)`, `s ∈ S`, and of the utility `0` of the null option; it need not be attained by any
option. This is the real `sSup`, so it is `0` when these utilities are not bounded above; they
are bounded above when `Q ∈ [0, 1]` on `S` and the options are incentive compatible among the
types of `S` (`bddAbove_menu`). -/
noncomputable def menuUtility (t : ℝ) : ℝ :=
  sSup (insert 0 ((fun s => t * Q s - P s) '' S))

open Classical in
/-- **Envelope allocation.** `Q t` for `t ∈ S`; for `t ∉ S`, the infimum of the right secant
slopes `(menuUtility S Q P t' - menuUtility S Q P t) / (t' - t)` over `t' > t` (the real `sInf`,
which is `0` if these slopes are not bounded below). When `Q ∈ [0, 1]` on `S` and the options are
incentive compatible among the types of `S`, it is the right derivative of the menu utility at
every `t ∉ S` (`hasDerivWithinAt_menuUtility`). -/
noncomputable def envelopeAlloc (t : ℝ) : ℝ :=
  if t ∈ S then Q t
  else sInf ((fun t' => (menuUtility S Q P t' - menuUtility S Q P t) / (t' - t)) '' Ioi t)

/-- **Envelope payment.** The payment `t * envelopeAlloc S Q P t - menuUtility S Q P t`, which
leaves type `t` its menu utility. -/
noncomputable def envelopePay (t : ℝ) : ℝ :=
  t * envelopeAlloc S Q P t - menuUtility S Q P t

variable {S Q P}
variable (hIC : ∀ s ∈ S, ∀ t ∈ S, t * Q s - P s ≤ truthfulUtility Q P t)
  (hQ : ∀ t ∈ S, Q t ∈ Icc (0 : ℝ) 1)

include hIC hQ

theorem bddAbove_menu (t : ℝ) : BddAbove (insert 0 ((fun s => t * Q s - P s) '' S)) := by
  rcases S.eq_empty_or_nonempty with hS | ⟨s₀, hs₀⟩
  · exact ⟨0, by simp [hS]⟩
  refine ⟨max 0 (truthfulUtility Q P s₀ + |t - s₀|), ?_⟩
  rintro _ (rfl | ⟨s, hs, rfl⟩)
  · exact le_max_left _ _
  · have h1 := hIC s hs s₀ hs₀
    have h2 : (t - s₀) * Q s ≤ |t - s₀| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (hQ s hs).1).trans
        (mul_le_of_le_one_right (abs_nonneg _) (hQ s hs).2)
    refine le_trans ?_ (le_max_right _ _)
    simp only
    linarith

theorem le_menuUtility {s : ℝ} (hs : s ∈ S) (t : ℝ) : t * Q s - P s ≤ menuUtility S Q P t :=
  le_csSup (bddAbove_menu hIC hQ t) (mem_insert_of_mem _ ⟨s, hs, rfl⟩)

omit hIC hQ in
theorem menuUtility_le {t c : ℝ} (h : ∀ s ∈ S, t * Q s - P s ≤ c) (hc : 0 ≤ c) :
    menuUtility S Q P t ≤ c :=
  csSup_le (insert_nonempty _ _) (by
    rintro _ (rfl | ⟨s, hs, rfl⟩)
    · exact hc
    · exact h s hs)

/-- **On the support the menu utility is the truthful utility**, under incentive compatibility and
individual rationality among the types of `S`, with `Q ∈ [0, 1]` on `S`. Off `S` it can be
larger. -/
theorem menuUtility_eq (hIR : ∀ t ∈ S, 0 ≤ truthfulUtility Q P t) {t : ℝ} (ht : t ∈ S) :
    menuUtility S Q P t = truthfulUtility Q P t :=
  le_antisymm (menuUtility_le (fun s hs => hIC s hs t ht) (hIR t ht))
    (le_menuUtility hIC hQ ht t)

theorem menuUtility_mono {x y : ℝ} (hxy : x ≤ y) : menuUtility S Q P x ≤ menuUtility S Q P y :=
  menuUtility_le (fun s hs => by
    have := le_menuUtility hIC hQ hs y
    nlinarith [(hQ s hs).1]) (le_csSup (bddAbove_menu hIC hQ y) (mem_insert _ _))

theorem menuUtility_le_add {x y : ℝ} (hxy : x ≤ y) :
    menuUtility S Q P y ≤ menuUtility S Q P x + (y - x) :=
  menuUtility_le (fun s hs => by
    have := le_menuUtility hIC hQ hs x
    nlinarith [(hQ s hs).2])
    (add_nonneg (le_csSup (bddAbove_menu hIC hQ x) (mem_insert _ _)) (sub_nonneg.2 hxy))

theorem convexOn_menuUtility : ConvexOn ℝ univ (menuUtility S Q P) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine menuUtility_le (fun s hs => ?_)
    (add_nonneg (mul_nonneg ha (le_csSup (bddAbove_menu hIC hQ x) (mem_insert _ _)))
      (mul_nonneg hb (le_csSup (bddAbove_menu hIC hQ y) (mem_insert _ _))))
  have hx := le_menuUtility hIC hQ hs x
  have hy := le_menuUtility hIC hQ hs y
  have e : (a * x + b * y) * Q s - P s = a * (x * Q s - P s) + b * (y * Q s - P s) := by
    linear_combination (P s) * hab
  rw [e]
  nlinarith

private theorem slope_mem {t t' : ℝ} (h : t < t') :
    (menuUtility S Q P t' - menuUtility S Q P t) / (t' - t) ∈ Icc (0 : ℝ) 1 := by
  have hp : 0 < t' - t := sub_pos.2 h
  refine ⟨div_nonneg (sub_nonneg.2 (menuUtility_mono hIC hQ h.le)) hp.le, ?_⟩
  rw [div_le_one hp]
  linarith [menuUtility_le_add hIC hQ h.le]

theorem envelopeAlloc_mem (t : ℝ) : envelopeAlloc S Q P t ∈ Icc (0 : ℝ) 1 := by
  unfold envelopeAlloc
  split_ifs with ht
  · exact hQ t ht
  · set T := (fun t' => (menuUtility S Q P t' - menuUtility S Q P t) / (t' - t)) '' Ioi t
    have hlow : ∀ y ∈ T, 0 ≤ y := by
      rintro _ ⟨t', ht', rfl⟩
      exact (slope_mem hIC hQ ht').1
    have hmem : (menuUtility S Q P (t + 1) - menuUtility S Q P t) / (t + 1 - t) ∈ T :=
      ⟨t + 1, lt_add_one t, rfl⟩
    exact ⟨le_csInf ⟨_, hmem⟩ hlow,
      (csInf_le ⟨0, hlow⟩ hmem).trans (slope_mem hIC hQ (lt_add_one t)).2⟩

/-- **Off the support the envelope allocation is the right derivative of the menu utility.** If
`Q ∈ [0, 1]` on `S` and the options are incentive compatible among the types of `S`, then at every
`t ∉ S` the menu utility has right derivative `envelopeAlloc S Q P t`, the limit of its right
secant slopes. -/
theorem hasDerivWithinAt_menuUtility {t : ℝ} (ht : t ∉ S) :
    HasDerivWithinAt (menuUtility S Q P) (envelopeAlloc S Q P t) (Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)]
  have hsl : (fun t' => (menuUtility S Q P t' - menuUtility S Q P t) / (t' - t)) =
      slope (menuUtility S Q P) t := by
    funext t'
    rw [slope_def_field]
  have hmono : MonotoneOn (slope (menuUtility S Q P) t) (Ioi t) :=
    ((convexOn_menuUtility hIC hQ).slope_mono (mem_univ t)).mono
      fun u hu => ⟨mem_univ u, by simpa using (mem_Ioi.1 hu).ne'⟩
  have hbdd : BddBelow (slope (menuUtility S Q P) t '' Ioi t) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [← hsl]
    exact (slope_mem hIC hQ hu).1
  have h := hmono.tendsto_nhdsGT hbdd
  simpa only [envelopeAlloc, ht, ite_false, hsl] using h

/-- **The envelope allocation is a subgradient of the menu utility**:
`menuUtility S Q P t + (t' - t) * envelopeAlloc S Q P t ≤ menuUtility S Q P t'` for all `t, t'`,
when the options are incentive compatible among the types of `S`, `Q ∈ [0, 1]` on `S`, and the
truthful utility is nonnegative at every type of `S`. -/
theorem menuUtility_add_mul_le (hIR : ∀ t ∈ S, 0 ≤ truthfulUtility Q P t) (t t' : ℝ) :
    menuUtility S Q P t + (t' - t) * envelopeAlloc S Q P t ≤ menuUtility S Q P t' := by
  by_cases ht : t ∈ S
  · simp only [envelopeAlloc, ht, ite_true]
    rw [menuUtility_eq hIC hQ hIR ht, truthfulUtility]
    have := le_menuUtility hIC hQ ht t'
    linarith
  simp only [envelopeAlloc, ht, ite_false]
  set T := (fun t' => (menuUtility S Q P t' - menuUtility S Q P t) / (t' - t)) '' Ioi t
  have hbdd : BddBelow T := ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact (slope_mem hIC hQ hu).1⟩
  rcases lt_trichotomy t' t with h | rfl | h
  · -- a slope from the left is below every slope to the right
    have hle : (menuUtility S Q P t - menuUtility S Q P t') / (t - t') ≤ sInf T := by
      refine le_csInf (nonempty_Ioi.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact (convexOn_menuUtility hIC hQ).slope_mono_adjacent (mem_univ _) (mem_univ _) h hu
    have hp : 0 < t - t' := sub_pos.2 h
    rw [div_le_iff₀ hp] at hle
    nlinarith
  · simp
  · have hle : sInf T ≤ (menuUtility S Q P t' - menuUtility S Q P t) / (t' - t) :=
      csInf_le hbdd ⟨t', h, rfl⟩
    rw [le_div_iff₀ (sub_pos.2 h)] at hle
    nlinarith

/-- **The envelope interim rules are incentive compatible at every type**, given incentive
compatibility and individual rationality only among the types of `S`, with `Q ∈ [0, 1]` on
`S`. -/
theorem isIncentiveCompatibleOn_envelope (hIR : ∀ t ∈ S, 0 ≤ truthfulUtility Q P t) (a b : ℝ) :
    IsIncentiveCompatibleOn (envelopeAlloc S Q P) (envelopePay S Q P) a b := by
  intro s _ t _
  have h := menuUtility_add_mul_le hIC hQ hIR s t
  unfold truthfulUtility envelopePay
  linarith

omit hIC hQ in
theorem truthfulUtility_envelope (t : ℝ) :
    truthfulUtility (envelopeAlloc S Q P) (envelopePay S Q P) t = menuUtility S Q P t := by
  unfold truthfulUtility envelopePay
  ring

omit hQ hIC in
theorem envelopeAlloc_of_mem {t : ℝ} (ht : t ∈ S) : envelopeAlloc S Q P t = Q t := by
  simp [envelopeAlloc, ht]

theorem envelopePay_of_mem (hIR : ∀ t ∈ S, 0 ≤ truthfulUtility Q P t) {t : ℝ} (ht : t ∈ S) :
    envelopePay S Q P t = P t := by
  rw [envelopePay, envelopeAlloc_of_mem ht, menuUtility_eq hIC hQ hIR ht, truthfulUtility]
  ring

end Envelope

/-- **Individual rationality from a least support type.** If `(Q, P)` is incentive compatible
among the reports and types of `S` and `Q ≥ 0` on `S`, a nonnegative utility at a least element
of `S` gives a nonnegative utility at every type of `S`. For `S = [a, b]` with `a ≤ b` and the
least element `a`, it gives the conclusion of `IsIncentiveCompatibleOn.utility_nonneg_of_lowest`
from the same hypotheses. -/
theorem truthfulUtility_nonneg_of_isLeast {S : Set ℝ} {Q P : ℝ → ℝ}
    (hIC : ∀ s ∈ S, ∀ t ∈ S, t * Q s - P s ≤ truthfulUtility Q P t)
    (hQ : ∀ t ∈ S, 0 ≤ Q t) {m : ℝ} (hm : IsLeast S m) (h : 0 ≤ truthfulUtility Q P m) :
    ∀ t ∈ S, 0 ≤ truthfulUtility Q P t := by
  intro t ht
  have h1 := hIC m hm.1 t ht
  have h2 : m * Q m ≤ t * Q m := mul_le_mul_of_nonneg_right (hm.2 ht) (hQ m hm.1)
  unfold truthfulUtility at h h1 ⊢
  linarith

/-- **Single-agent ex ante bound with incentive compatibility on the support only.** Let `μ` be
a probability law on `[0, ∞)` carried by a set `S` (`μ Sᶜ = 0`). Let `(Q, P)` be incentive
compatible for every pair of a report and a type in `S` and individually rational at the types
of `S`, with `Q ∈ [0, 1]` on `S` and `P` integrable; no incentive or participation constraint is
assumed for reports or types outside `S`. If `R` is concave on `[0, 1]` and
`c * q ≤ R q` whenever `c ≥ 0`, `q ∈ [0, 1]` and `q ≤ μ.real [c, ∞)`, then
`∫ P dμ ≤ R (∫ Q dμ)`. -/
theorem integral_payment_le_of_concave_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) {S : Set ℝ} (hS : μ Sᶜ = 0) {Q P : ℝ → ℝ}
    (hIC : ∀ s ∈ S, ∀ t ∈ S, t * Q s - P s ≤ truthfulUtility Q P t)
    (hQ : ∀ t ∈ S, Q t ∈ Icc (0 : ℝ) 1) (hIR : ∀ t ∈ S, 0 ≤ truthfulUtility Q P t)
    (hP : Integrable P μ) {R : ℝ → ℝ} (hR : ConcaveOn ℝ (Icc 0 1) R)
    (hRmaj : ∀ c, 0 ≤ c → ∀ q ∈ Icc (0 : ℝ) 1, q ≤ μ.real (Ici c) → c * q ≤ R q) :
    ∫ t, P t ∂μ ≤ R (∫ t, Q t ∂μ) := by
  have hae : ∀ᵐ t ∂μ, t ∈ S := ae_iff.2 hS
  have hPe : envelopePay S Q P =ᵐ[μ] P := hae.mono fun t ht => envelopePay_of_mem hIC hQ hIR ht
  have hQe : envelopeAlloc S Q P =ᵐ[μ] Q := hae.mono fun t ht => envelopeAlloc_of_mem ht
  have h := integral_payment_le_of_concave_general h0
    (fun b => isIncentiveCompatibleOn_envelope hIC hQ hIR 0 b)
    (fun t _ => envelopeAlloc_mem hIC hQ t)
    (by rw [truthfulUtility_envelope]; exact le_csSup (bddAbove_menu hIC hQ 0) (mem_insert _ _))
    (hP.congr hPe.symm) hR hRmaj
  rwa [integral_congr_ae hPe, integral_congr_ae hQe] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Optimal revenue is at most the ex ante relaxation, incentive compatibility on supports.**
For independent bidders (the profile law is the product of probability laws `ν i` on `[0, ∞)`)
and sets `S i` carrying `ν i` (`ν i (S i)ᶜ = 0`): every ex post feasible mechanism with
measurable allocations in `[0, 1]` and integrable payments, whose interim rules are incentive
compatible for every pair of a report and a type in `S i` and individually rational at the types
of `S i`, earns at most `exAnteRevenue R`, for curves `R i` concave on `[0, 1]` with
`c * q ≤ R i q` whenever `c ≥ 0`, `q ∈ [0, 1]` and `q ≤ (ν i).real [c, ∞)`, provided the ex ante
program is bounded above. No incentive or participation constraint is assumed for reports or
types outside `S i`, so the interim rules need not be incentive compatible on `[0, ∞)` as in
`integral_sum_payment_le_exAnteRevenue_general`.
The inequality uses the Bochner interim rules. At the reports in `S i` these are ordinary
expected payments when their slices are integrable, which joint integrability alone does not
imply. -/
theorem integral_sum_payment_le_exAnteRevenue_support (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    {S : ι → Set ℝ} (hS : ∀ i, ν i (S i)ᶜ = 0)
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, t * interimAlloc (Measure.pi ν) p i s -
      interimPayment (Measure.pi ν) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    (hIR : ∀ i, ∀ t ∈ S i, 0 ≤
      truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    {R : ι → ℝ → ℝ} (hR : ∀ i, ConcaveOn ℝ (Icc 0 1) (R i))
    (hRmaj : ∀ i c, 0 ≤ c → ∀ q ∈ Icc (0 : ℝ) 1, q ≤ (ν i).real (Ici c) → c * q ≤ R i q)
    (hbdd : BddAbove (exAnteValues R)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ exAnteRevenue R := by
  rw [integral_finsetSum _ fun i _ => hx i]
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    (sum_le_exAnteRevenue hbdd (isExAnteFeasible_integral_alloc (Measure.pi ν) hpm hp hfeas))
  have hpi : Integrable (fun t => p t i) (Measure.pi ν) := by
    refine Integrable.of_bound (C := 1) (hpm i).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hp t i).1, (hp t i).2]
  rw [SingleParameter.integral_eq_integral_integral_update ν i (hx i),
    SingleParameter.integral_eq_integral_integral_update ν i hpi]
  exact integral_payment_le_of_concave_support (h0 i) (hS i) (hIC i)
    (fun s _ => interimAlloc_mem_Icc ν hpm hp i s) (hIR i)
    (integrable_integral_update ν i (hx i)) (hR i) (hRmaj i)

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
