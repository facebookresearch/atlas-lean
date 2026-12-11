/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.CompetingExponentialClocks
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fossilized birth–death trees

Time is age before the present. Fossil sampling does not remove the sampled lineage.
The first-event recursion prunes unsampled lineages, retains degree-two sampled ancestors,
and conditions on at least one sampled present-day tip. For the supercritical chart we also
give the change of coordinates and the origin-conditioned density of a labeled, non-oriented
tree. The tree datatype stores a traversal, not a probability distribution on label orders.
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.FossilizedBirthDeath

open MeasureTheory Set
open scoped Function
open scoped ENNReal

/-- Constant per-lineage speciation, extinction and Poisson fossil-sampling rates `λ, μ, ψ ≥ 0`,
and independent present-day sampling probability `0 < ρ ≤ 1`. Fossil sampling is nonremoving.
Sources: Gavryushkina et al. (2017), “Modeling the Speciation Process”,
doi:10.1093/sysbio/syw060. -/
@[ext] structure Rates where
  birth : ℝ
  death : ℝ
  fossil : ℝ
  present : Set.Ioc (0 : ℝ) 1
  birth_nonneg : 0 ≤ birth
  death_nonneg : 0 ≤ death
  fossil_nonneg : 0 ≤ fossil

/-- The chart with `λ > μ > 0`, `ψ ≥ 0` and `0 < ρ ≤ 1`.
Sources: Gavryushkina et al. (2017), Eq. (2), doi:10.1093/sysbio/syw060; chart domain as stated. -/
abbrev GrowingRates := {p : Rates // 0 < p.death ∧ p.death < p.birth}

/-- Net diversification `d > 0`, turnover `0 < ν < 1`, fossil proportion `0 ≤ s < 1`, and
present-day sampling probability `0 < ρ ≤ 1`.
Sources: Gavryushkina et al. (2017), Eq. (2), doi:10.1093/sysbio/syw060; ranges derived here. -/
@[ext] structure Diversification where
  net : Set.Ioi (0 : ℝ)
  turnover : Set.Ioo (0 : ℝ) 1
  sampling : Set.Ico (0 : ℝ) 1
  present : Set.Ioc (0 : ℝ) 1

/-- For λ > μ > 0, ψ ≥ 0 and 0 < ρ ≤ 1, send the rates to (λ−μ, μ/λ, ψ/(μ+ψ), ρ).
Sources: Gavryushkina et al. (2017), Eq. (2), doi:10.1093/sysbio/syw060. -/
def Rates.toDiversification (p : GrowingRates) : Diversification :=
  let b := p.1.birth
  let m := p.1.death
  let f := p.1.fossil
  have hb : 0 < b := p.2.1.trans p.2.2
  have hmf : 0 < m + f := add_pos_of_pos_of_nonneg p.2.1 p.1.fossil_nonneg
  { net := ⟨b - m, sub_pos.mpr p.2.2⟩
    turnover := ⟨m / b, div_pos p.2.1 hb, (div_lt_one hb).2 p.2.2⟩
    sampling := ⟨f / (m + f), div_nonneg p.1.fossil_nonneg hmf.le,
      (div_lt_one hmf).2 (lt_add_of_pos_left _ p.2.1)⟩
    present := p.1.present }

/-- For d > 0, 0 < ν < 1, 0 ≤ s < 1 and 0 < ρ ≤ 1, recover λ = d/(1−ν), μ = νλ and ψ = sμ/(1−s),
preserving ρ.
Sources: Gavryushkina et al. (2017), Eq. (2), doi:10.1093/sysbio/syw060. Inverse derived here.
-/
def Diversification.toRates (v : Diversification) : GrowingRates :=
  let d := v.net.val
  let r := v.turnover.val
  let s := v.sampling.val
  let b := d / (1 - r)
  let m := r * b
  have hb : 0 < b := div_pos v.net.property (sub_pos.mpr v.turnover.property.2)
  have hm : 0 < m := mul_pos v.turnover.property.1 hb
  ⟨⟨b, m, s * m / (1 - s), v.present, hb.le, hm.le,
    div_nonneg (mul_nonneg v.sampling.property.1 hm.le) (sub_pos.mpr v.sampling.property.2).le⟩,
    hm, (mul_lt_iff_lt_one_left hb).2 v.turnover.property.2⟩

/-- For `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1`, the coordinates
`(λ−μ, μ/λ, ψ/(μ+ψ), ρ)` give a bijection onto `d > 0`, `0 < ν < 1`, `0 ≤ s < 1`, `0 < ρ ≤ 1`.
Its inverse is `λ = d/(1−ν)`, `μ = νλ`, `ψ = sμ/(1−s)`, with `ρ` unchanged.
Sources: Gavryushkina et al. (2017), Eq. (2), doi:10.1093/sysbio/syw060, gives the forward
coordinates; both inverse identities and all range bounds are derived here. -/
def diversificationEquiv : GrowingRates ≃ Diversification where
  toFun := Rates.toDiversification
  invFun := Diversification.toRates
  left_inv p := by
    let b := p.1.birth
    let m := p.1.death
    let f := p.1.fossil
    have hb : 0 < b := p.2.1.trans p.2.2
    have hm : 0 < m := p.2.1
    have hmf : 0 < m + f := add_pos_of_pos_of_nonneg hm p.1.fossil_nonneg
    have h₁ : 0 < 1 - m / b := sub_pos.mpr ((div_lt_one hb).2 p.2.2)
    have h₂ : 0 < 1 - f / (m + f) := sub_pos.mpr ((div_lt_one hmf).2 (by linarith))
    have hl : (b - m) / (1 - m / b) = b := by
      apply (div_eq_iff h₁.ne').2; field_simp
    have hd : m / b * ((b - m) / (1 - m / b)) = m := by rw [hl]; field_simp
    apply Subtype.ext
    apply Rates.ext
    · exact hl
    · exact hd
    · change f / (m + f) * (m / b * ((b - m) / (1 - m / b))) / (1 - f / (m + f)) = f
      rw [hd]; apply (div_eq_iff h₂.ne').2; field_simp; ring
    · rfl
  right_inv v := by
    let d := v.net.val
    let r := v.turnover.val
    let s := v.sampling.val
    let b := d / (1 - r)
    let m := r * b
    have hr : 0 < 1 - r := sub_pos.mpr v.turnover.property.2
    have hs : 0 < 1 - s := sub_pos.mpr v.sampling.property.2
    have hb : 0 < b := div_pos v.net.property hr
    have hm : 0 < m := mul_pos v.turnover.property.1 hb
    have hmf : 0 < m + s * m / (1 - s) := add_pos_of_pos_of_nonneg hm
      (div_nonneg (mul_nonneg v.sampling.property.1 hm.le) hs.le)
    apply Diversification.ext
    · apply Subtype.ext; change d / (1 - r) - r * (d / (1 - r)) = d
      field_simp
    · apply Subtype.ext; change r * b / b = r; field_simp
    · apply Subtype.ext; change s * m / (1 - s) / (m + s * m / (1 - s)) = s
      apply (div_eq_iff hmf.ne').2; field_simp; ring
    · rfl

/-- For `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1`, the fossil proportion is the integral of the
first-fossil density `ψ exp(−(μ+ψ)t)` over positive waiting times: the fossil clock rings
before extinction when only these two independent clocks compete. For `ψ = 0` it never rings.
Sources: Gavryushkina et al. (2017), Eq. (2), doi:10.1093/sysbio/syw060; integral derived here. -/
theorem fossil_first (p : GrowingRates) :
    (∫ t in Ioi (0 : ℝ), p.1.fossil * Real.exp (-(p.1.death + p.1.fossil) * t)) =
      (diversificationEquiv p).sampling.val := by
  have h := add_pos_of_pos_of_nonneg p.2.1 p.1.fossil_nonneg
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr h)]
  change _ = p.1.fossil / (p.1.death + p.1.fossil)
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div, div_eq_mul_inv]

/-- On a probability space, let two measurable independent clocks `X₀, X₁` have exponential
laws of rates `ψ, μ` when `ψ > 0`. If `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1`, the probability
of a fossil before extinction equals `s`. For `ψ = 0` the fossil clock is disabled, so its
value is immaterial and the event is empty. No speciation clock competes in this comparison.
Sources: Gavryushkina et al. (2017), Eq. (2), doi:10.1093/sysbio/syw060; probability identity
derived here from the competing-exponential-clocks law. -/
theorem prob_fossil_before_extinction (p : GrowingRates) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Fin 2 → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hi : ProbabilityTheory.iIndepFun X P)
    (hl : 0 < p.1.fossil → ∀ i, ProbabilityTheory.HasLaw (X i)
      (ProbabilityTheory.expMeasure (if i = 0 then p.1.fossil else p.1.death)) P) :
    P.real {ω | 0 < p.1.fossil ∧ X 0 ω < X 1 ω} = (diversificationEquiv p).sampling.val := by
  change _ = p.1.fossil / (p.1.death + p.1.fossil)
  by_cases hf : 0 < p.1.fossil
  · let a (i : Fin 2) := if i = 0 then p.1.fossil else p.1.death
    have ha (i : Fin 2) : 0 < a i := by dsimp [a]; split <;> first | exact hf | exact p.2.1
    obtain ⟨J, _, hw, _, _, hmass, _⟩ :=
      ProbabilityTheory.competing_exponential_clocks a ha hm (hl hf) hi
    calc
      _ = P.real (J ⁻¹' {0}) := by
        apply measureReal_congr
        filter_upwards [hw] with ω hω
        change (0 < p.1.fossil ∧ X 0 ω < X 1 ω) ↔ J ω = 0
        rw [and_iff_right hf]
        by_cases hj : J ω = 0
        · have h := hω.2 1 (by rw [hj]; decide)
          rw [hω.1, hj] at h
          exact ⟨fun _ => hj, fun _ => h⟩
        · have h := hω.2 0 (Ne.symm hj)
          have hj' := (show ∀ j : Fin 2, j ≠ 0 → j = 1 by decide) (J ω) hj
          rw [hω.1, hj'] at h
          exact ⟨fun hx => (not_lt_of_ge h.le hx).elim, fun hx => (hj hx).elim⟩
      _ = _ := by simpa [a, Fin.sum_univ_two, add_comm] using hmass 0
  · have hzero := le_antisymm (le_of_not_gt hf) p.1.fossil_nonneg
    simp [hzero]

/-- A traversal of a reconstructed sampled tree: extant tip, terminal fossil of age `t`, fossil
of age `t` directly ancestral to a sampled subtree, or bifurcation of age `t` with two sampled
subtrees. Times are real ages; the support conditions are imposed separately. Taxon names and the
arbitrary left/right enumeration do not enter the constant-rate density.
Sources: Gavryushkina et al. (2014), Fig. 1 and Eq. (2), doi:10.1371/journal.pcbi.1003919. -/
inductive SampledTree where
  | extant
  | tip (age : ℝ)
  | ancestor (age : ℝ) (child : SampledTree)
  | split (age : ℝ) (left right : SampledTree)

/-- At age t, fossil sampling on a lineage with no sampled descendants produces a fossil tip. With a
sampled subtree, it produces a unary sampled ancestor of that subtree.
Sources: Gavryushkina et al. (2014), Eq. (2), doi:10.1371/journal.pcbi.1003919. -/
def SampledTree.mark (t : ℝ) : Option SampledTree → Option SampledTree
  | none => some (.tip t)
  | some g => some (.ancestor t g)

/-- At a bifurcation of age t, retain both sampled children if both exist. With at most one nonempty
child, suppress the bifurcation and return the surviving subtree, or none.
Sources: Gavryushkina et al. (2014), Eq. (2), doi:10.1371/journal.pcbi.1003919. -/
def SampledTree.join (t : ℝ) : Option SampledTree → Option SampledTree → Option SampledTree
  | some l, some r => some (.split t l r)
  | none, r => r
  | l, none => l

/-- A sampled tree contains a present-day tip precisely when an extant leaf occurs below its root;
terminal fossils do not count.
Sources: Gavryushkina et al. (2014), Eq. (2), doi:10.1371/journal.pcbi.1003919. -/
def SampledTree.hasExtant : SampledTree → Bool
  | .extant => true
  | .tip _ => false
  | .ancestor _ g => g.hasExtant
  | .split _ l r => l.hasExtant || r.hasExtant

-- At depth zero discard the unfinished history (zero mass, not an extinction event).
/-- For nonnegative speciation, extinction and fossil rates and present sampling probability in
(0,1], integrate a nonnegative extended-real payoff on optional reconstructed subtrees from one
lineage at age h. Zero budget discards an unfinished lineage. One unit allows either reaching
the present without another event or terminal extinction. A fossil or split consumes one unit
before its continuation or children are evaluated, so a path may end in extinction on its nth
event. Integrate children independently. Use nonnegative ages and measurable payoffs.
Sources: Gavryushkina et al. (2017), “Modeling the Speciation Process”,
doi:10.1093/sysbio/syw060; finite-depth first-event construction. -/
def finiteMass (p : Rates) : ℕ → ℝ → (Option SampledTree → ℝ≥0∞) → ℝ≥0∞
  | 0, _, _ => 0
  | n + 1, h, F =>
    let a := p.birth + p.death + p.fossil
    ENNReal.ofReal (Real.exp (-a * h)) *
      (ENNReal.ofReal (1 - p.present.val) * F none +
        ENNReal.ofReal p.present.val * F (some .extant)) +
    ∫⁻ t in Ioo 0 h, ENNReal.ofReal (Real.exp (-a * (h - t))) *
      (ENNReal.ofReal p.death * F none +
        ENNReal.ofReal p.fossil * finiteMass p n t (F ∘ SampledTree.mark t) +
        ENNReal.ofReal p.birth * finiteMass p n t
          (fun l => finiteMass p n t (fun r => F (SampledTree.join t l r))))

/-- A fixed sampled-tree topology with measurably varying real ages on a parameter space `X`.
Extant leaves are constant; a tip, unary fossil or split adds one measurable age and, in the
latter cases, one or two fixed-topology families of subtrees. No ranking assumption is needed
to specify the measurable structure on all traversals.
Sources: Gavryushkina et al. (2014), Fig. 1 and Eq. (2), doi:10.1371/journal.pcbi.1003919;
encoding of topology and time vectors. -/
inductive SampledTree.Chart {X : Type} [MeasurableSpace X] : (X → SampledTree) → Prop
  | extant : Chart (fun _ => .extant)
  | tip {t : X → ℝ} (ht : Measurable t) : Chart (fun x => .tip (t x))
  | ancestor {t : X → ℝ} {g : X → SampledTree} (ht : Measurable t) (hg : Chart g) :
      Chart (fun x => .ancestor (t x) (g x))
  | split {t : X → ℝ} {l r : X → SampledTree} (ht : Measurable t) (hl : Chart l) (hr : Chart r) :
      Chart (fun x => .split (t x) (l x) (r x))

/-- An event satisfies the fixed-topology Borel condition when its preimage under every
fixed-topology measurable age chart is measurable.
Sources: Gavryushkina et al. (2014), Fig. 1, doi:10.1371/journal.pcbi.1003919; age coordinates. -/
structure SampledTree.MeasurableEvent (A : Set SampledTree) : Prop where
  preimage {X : Type} [MeasurableSpace X] {g : X → SampledTree} :
    SampledTree.Chart g → MeasurableSet (g ⁻¹' A)

/-- A tree event is measurable when its preimage in every fixed-topology family with measurable
ages is measurable. Thus measurability is checked separately in each topology's age coordinates.
Sources: Gavryushkina et al. (2014), Fig. 1, doi:10.1371/journal.pcbi.1003919;
coordinate σ-algebra. -/
instance SampledTree.instMeasurableSpace : MeasurableSpace SampledTree where
  MeasurableSet' := SampledTree.MeasurableEvent
  measurableSet_empty := ⟨fun _ => MeasurableSet.empty⟩
  measurableSet_compl _ h := ⟨fun hg => (h.preimage hg).compl⟩
  measurableSet_iUnion f hf := ⟨by
    intro X _ g hg
    rw [preimage_iUnion]; exact MeasurableSet.iUnion fun n => (hf n).preimage hg⟩

private lemma chart_comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {g : X → SampledTree} (hg : SampledTree.Chart g) {v : Y → X} (hv : Measurable v) :
    SampledTree.Chart (g ∘ v) := by
  induction hg with
  | extant => exact .extant
  | tip ht => exact .tip (ht.comp hv)
  | ancestor ht _ ih => exact .ancestor (ht.comp hv) ih
  | split ht _ _ il ir => exact .split (ht.comp hv) il ir

private lemma chart_extant {X : Type} [MeasurableSpace X] {g : X → SampledTree}
    (hg : SampledTree.Chart g) : ∃ b : Bool, ∀ x, (g x).hasExtant = b := by
  induction hg with
  | extant => exact ⟨true, fun _ => rfl⟩
  | tip => exact ⟨false, fun _ => rfl⟩
  | ancestor _ _ ih => exact ih
  | split _ _ _ il ir =>
    obtain ⟨a, ha⟩ := il; obtain ⟨b, hb⟩ := ir
    exact ⟨a || b, fun x => by simp [SampledTree.hasExtant, ha x, hb x]⟩

private inductive Plot {X : Type} [MeasurableSpace X] : (X → Option SampledTree) → Prop
  | none : Plot (fun _ => none)
  | some {g : X → SampledTree} (hg : SampledTree.Chart g) : Plot (fun x => some (g x))

private lemma plot_comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {g : X → Option SampledTree} (hg : Plot g) {v : Y → X} (hv : Measurable v) : Plot (g ∘ v) := by
  cases hg with
  | none => exact .none
  | some h => exact .some (chart_comp h hv)

private lemma plot_const {X : Type} [MeasurableSpace X] (v : Option SampledTree) :
    Plot (fun _ : X => v) := by
  cases v with
  | none => exact .none
  | some g =>
    apply Plot.some
    induction g with
    | extant => exact .extant
    | tip => exact .tip measurable_const
    | ancestor _ _ ih => exact .ancestor measurable_const ih
    | split _ _ _ il ir => exact .split measurable_const il ir

private lemma plot_mark {X : Type} [MeasurableSpace X] {t : X → ℝ} {g : X → Option SampledTree}
    (ht : Measurable t) (hg : Plot g) : Plot (fun x => SampledTree.mark (t x) (g x)) := by
  cases hg with
  | none => exact .some (.tip ht)
  | some h => exact .some (.ancestor ht h)

private lemma plot_join {X : Type} [MeasurableSpace X] {t : X → ℝ} {l r : X → Option SampledTree}
    (ht : Measurable t) (hl : Plot l) (hr : Plot r) :
    Plot (fun x => SampledTree.join (t x) (l x) (r x)) := by
  cases hl with
  | none => cases hr with
    | none => exact .none
    | some h => exact .some h
  | some h => cases hr with
    | none => exact .some h
    | some h' => exact .some (.split ht h h')

private def Regular {X : Type} [MeasurableSpace X] (F : X → Option SampledTree → ℝ≥0∞) :=
  ∀ {U : Type} [MeasurableSpace U] (v : U → X) (g : U → Option SampledTree),
    Measurable v → Plot g → Measurable (fun u => F (v u) (g u))

private def EvalMeas (p : Rates) (n : ℕ) := ∀ {X : Type} [MeasurableSpace X]
  {h : X → ℝ} {F : X → Option SampledTree → ℝ≥0∞}, Measurable h → Regular F →
    Measurable (fun x => finiteMass p n (h x) (F x))

private lemma regular_mark {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {F : X → Option SampledTree → ℝ≥0∞} (hF : Regular F) {v : Y → X} (hv : Measurable v)
    {t : Y → ℝ} (ht : Measurable t) : Regular (fun y g => F (v y) (SampledTree.mark (t y) g)) :=
  fun u _ hu hg => hF (v ∘ u) _ (hv.comp hu) (plot_mark (ht.comp hu) hg)

private lemma regular_split (p : Rates) {n : ℕ} (hn : EvalMeas p n) {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y] {F : X → Option SampledTree → ℝ≥0∞} (hF : Regular F)
    {v : Y → X} (hv : Measurable v) {t : Y → ℝ} (ht : Measurable t) : Regular
      (fun y l => finiteMass p n (t y) (fun r => F (v y) (SampledTree.join (t y) l r))) := by
  intro U _ u l hu hl
  apply hn (ht.comp hu)
  intro V _ w r hw hr
  exact hF (v ∘ u ∘ w) _ (hv.comp (hu.comp hw))
    (plot_join (ht.comp (hu.comp hw)) (plot_comp hl hw) hr)

private lemma measurable_integral_age {X : Type} [MeasurableSpace X] {h : X → ℝ}
    (hh : Measurable h) {f : X × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x => ∫⁻ t in Ioo 0 (h x), f (x, t)) := by
  let A : Set (X × ℝ) := {z | 0 < z.2 ∧ z.2 < h z.1}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hh.comp measurable_fst))
  convert (hf.indicator hA).lintegral_prod_right' (ν := volume) using 1
  funext x; rw [← lintegral_indicator measurableSet_Ioo]; rfl

private lemma finiteMass_meas (p : Rates) (n : ℕ) : EvalMeas p n := by
  induction n with
  | zero => intro X _ h F hh hF; exact measurable_const
  | succ n ih =>
    intro X _ h F hh hF
    have mk : Measurable (fun z : X × ℝ => finiteMass p n z.2
        (fun g => F z.1 (SampledTree.mark z.2 g))) :=
      ih (F := fun z g => F z.1 (SampledTree.mark z.2 g)) measurable_snd
        (regular_mark hF measurable_fst measurable_snd)
    have sp : Measurable (fun z : X × ℝ => finiteMass p n z.2
        (fun l => finiteMass p n z.2 (fun r => F z.1 (SampledTree.join z.2 l r)))) :=
      ih (F := fun z l => finiteMass p n z.2 (fun r => F z.1 (SampledTree.join z.2 l r)))
        measurable_snd (regular_split p ih hF measurable_fst measurable_snd)
    have h0 := hF id _ measurable_id (Plot.none (X := X))
    have h1 := hF id _ measurable_id (plot_const (X := X) (some .extant))
    unfold finiteMass
    apply Measurable.add
    · dsimp only [id_eq] at h0 h1
      fun_prop
    · apply measurable_integral_age hh (f := fun z : X × ℝ =>
        ENNReal.ofReal (Real.exp (-(p.birth + p.death + p.fossil) * (h z.1 - z.2))) *
        (ENNReal.ofReal p.death * F z.1 none + ENNReal.ofReal p.fossil *
          finiteMass p n z.2 (fun g => F z.1 (SampledTree.mark z.2 g)) + ENNReal.ofReal p.birth *
          finiteMass p n z.2 (fun l =>
            finiteMass p n z.2 (fun r => F z.1 (SampledTree.join z.2 l r)))))
      have h0' : Measurable (fun z : X × ℝ => F z.1 none) := h0.comp measurable_fst
      apply Measurable.mul
      · fun_prop
      · exact ((measurable_const.mul h0').add (measurable_const.mul mk)).add
          (measurable_const.mul sp)

/-- For a nonnegative constant event rate `a` and age `h ≥ 0`, integrating the density
`a exp(−a(h−t))` over `0 < t < h` gives `1−exp(−ah)`, also for `a = 0`.
Sources: Gavryushkina et al. (2017), “Modeling the Speciation Process”, doi:10.1093/sysbio/syw060;
first-event integral derived here. -/
theorem firstEventIntegral {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    (∫⁻ t in Ioo 0 h, ENNReal.ofReal (Real.exp (-a * (h - t))) * ENNReal.ofReal a) =
      ENNReal.ofReal (1 - Real.exp (-a * h)) := by
  let f (t : ℝ) := Real.exp (-a * (h - t)) * a
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun x => Real.exp (-a * (h - x))) (f t) t := by
    convert (((hasDerivAt_const t h).sub (hasDerivAt_id t)).const_mul (-a)).exp using 1 <;>
      simp [f]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := h)
    (fun t _ => hd t) (hc.intervalIntegrable 0 h)
  rw [intervalIntegral.integral_of_le hh] at he
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero] at he
  simp_rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume)),
    ← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ (fun x => mul_nonneg (Real.exp_nonneg _) ha)), he]

/-- With nonnegative rates and `0 < ρ ≤ 1`, the finite-depth evaluator at any nonnegative age
carries every payoff bounded by one to a mass bounded by one, at every budget including zero.
Sources: Gavryushkina et al. (2017), “Modeling the Speciation Process”, doi:10.1093/sysbio/syw060;
subprobability bound derived here by induction. -/
theorem finiteMass_le_one (p : Rates) (n : ℕ) {h : ℝ} (hh : 0 ≤ h)
    {F : Option SampledTree → ℝ≥0∞} (hF : ∀ x, F x ≤ 1) : finiteMass p n h F ≤ 1 := by
  let a := p.birth + p.death + p.fossil
  have ha : 0 ≤ a := add_nonneg (add_nonneg p.birth_nonneg p.death_nonneg) p.fossil_nonneg
  have hr : ENNReal.ofReal (1 - p.present.val) + ENNReal.ofReal p.present.val = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr p.present.property.2) p.present.property.1.le]
    simp
  have hsum : ENNReal.ofReal p.death + ENNReal.ofReal p.fossil + ENNReal.ofReal p.birth =
      ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_add p.death_nonneg p.fossil_nonneg,
      ← ENNReal.ofReal_add (add_nonneg p.death_nonneg p.fossil_nonneg) p.birth_nonneg]
    congr 1; dsimp [a]; ring
  induction n generalizing h F with
  | zero => simp [finiteMass]
  | succ n ih =>
    unfold finiteMass
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-a * h)) * 1 +
          ∫⁻ t in Ioo 0 h, ENNReal.ofReal (Real.exp (-a * (h - t))) * ENNReal.ofReal a := by
        apply add_le_add
        · apply mul_le_mul_right; rw [← hr]
          exact add_le_add (mul_le_of_le_one_right' (hF _)) (mul_le_of_le_one_right' (hF _))
        · apply setLIntegral_mono' measurableSet_Ioo
          intro t ht
          apply mul_le_mul_right; rw [← hsum]
          apply add_le_add
          · exact add_le_add (mul_le_of_le_one_right' (hF _))
              (mul_le_of_le_one_right' (ih ht.1.le (fun _ => hF _)))
          · exact mul_le_of_le_one_right' (ih ht.1.le (fun _ => ih ht.1.le (fun _ => hF _)))
      _ = 1 := by
        rw [mul_one, firstEventIntegral ha hh, ← ENNReal.ofReal_add (Real.exp_nonneg _)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr ha) hh)))]
        simp

/-- For a set `A` of reconstructed traversals, the payoff is one for a tree in `A` with an extant
tip and zero for all other outcomes, including the absence of a sampled subtree.
Sources: Gavryushkina et al. (2014), Eq. (2), doi:10.1371/journal.pcbi.1003919. -/
def extantPayoff (A : Set SampledTree) : Option SampledTree → ℝ≥0∞ := by
  classical
  exact fun g => match g with
    | none => 0
    | some x => if x.hasExtant = true ∧ x ∈ A then 1 else 0

/-- For nonnegative rates, `0 < ρ ≤ 1`, origin age `h > 0` and tree event `A`, take the supremum
over the finite-depth masses of `A` intersected with the presence of a sampled extant tip.
Sources: Gavryushkina et al. (2017), “Modeling the Speciation Process”,
doi:10.1093/sysbio/syw060. -/
def extantMass (p : Rates) (h : Ioi (0 : ℝ)) (A : Set SampledTree) : ℝ≥0∞ :=
  ⨆ n : ℕ, finiteMass p n h.val (extantPayoff A)

/-- With nonnegative rates, `0 < ρ ≤ 1` and `h > 0`, the conditioning mass is positive and at
most one: the no-event path already yields an extant sample with weight `ρ exp(−(λ+μ+ψ)h)`.
Sources: Gavryushkina et al. (2017), “Modeling the Speciation Process”, doi:10.1093/sysbio/syw060;
both bounds derived here. -/
theorem extantMass_univ_bounds (p : Rates) (h : Ioi (0 : ℝ)) :
    0 < extantMass p h univ ∧ extantMass p h univ ≤ 1 := by
  constructor
  · apply lt_of_lt_of_le _ (le_iSup (fun n => finiteMass p n h.val (extantPayoff univ)) 1)
    simp only [finiteMass, extantPayoff, SampledTree.hasExtant, mem_univ, and_self, ite_true,
      mul_zero, mul_one, zero_add]
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (mul_ne_zero
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      (ENNReal.ofReal_pos.mpr p.present.property.1).ne')) le_self_add
  · refine iSup_le fun n => finiteMass_le_one p n h.property.le ?_
    rintro (_ | g)
    · simp [extantPayoff]
    · simp [extantPayoff]; split <;> simp

private theorem finiteMass_tsum (p : Rates) (n : ℕ) {X : Type} [MeasurableSpace X]
    (F : ℕ → X → Option SampledTree → ℝ≥0∞) (hF : ∀ i, Regular (F i)) (x : X) (h : ℝ) :
    finiteMass p n h (fun g => ∑' i, F i x g) = ∑' i, finiteMass p n h (F i x) := by
  induction n generalizing X h with
  | zero => simp [finiteMass]
  | succ n ih =>
    let M (i : ℕ) (t : ℝ) (g : Option SampledTree) := F i x (SampledTree.mark t g)
    let L (i : ℕ) (t : ℝ) (l : Option SampledTree) :=
      finiteMass p n t (fun r => F i x (SampledTree.join t l r))
    have hm i : Regular (M i) := regular_mark (hF i) measurable_const measurable_id
    have hl i : Regular (L i) := regular_split p (finiteMass_meas p n) (hF i)
      measurable_const measurable_id
    have hm' (t : ℝ) : finiteMass p n t ((fun g => ∑' i, F i x g) ∘ SampledTree.mark t) =
        ∑' i, finiteMass p n t (M i t) := ih M hm t t
    have hi' (t : ℝ) (l : Option SampledTree) :
        finiteMass p n t (fun r => ∑' i, F i x (SampledTree.join t l r)) = ∑' i, L i t l := by
      apply ih (X := Unit) (fun i _ r => F i x (SampledTree.join t l r)) _ () t
      intro i U _ v g _ hg
      exact hF i (fun _ => x) _ measurable_const (plot_join measurable_const (plot_const l) hg)
    have hl' (t : ℝ) : finiteMass p n t (fun l => finiteMass p n t
          (fun r => ∑' i, F i x (SampledTree.join t l r))) = ∑' i, finiteMass p n t (L i t) := by
      simp_rw [hi']; exact ih L hl t t
    let a := p.birth + p.death + p.fossil
    let I (i : ℕ) (t : ℝ) := ENNReal.ofReal (Real.exp (-a * (h - t))) *
      (ENNReal.ofReal p.death * F i x none + ENNReal.ofReal p.fossil * finiteMass p n t (M i t) +
        ENNReal.ofReal p.birth * finiteMass p n t (L i t))
    have hI (i : ℕ) : Measurable (I i) := by
      have h₁ := finiteMass_meas p n (F := M i) measurable_id (hm i)
      have h₂ := finiteMass_meas p n (F := L i) measurable_id (hl i)
      dsimp only [id_eq] at h₁ h₂
      dsimp only [I]; fun_prop
    unfold finiteMass
    simp_rw [hm', hl']
    have hpoint (t : ℝ) : ENNReal.ofReal (Real.exp (-a * (h - t))) *
        (ENNReal.ofReal p.death * (∑' i, F i x none) +
          ENNReal.ofReal p.fossil * (∑' i, finiteMass p n t (M i t)) +
          ENNReal.ofReal p.birth * (∑' i, finiteMass p n t (L i t))) = ∑' i, I i t := by
      simp only [I, ENNReal.tsum_mul_left, tsum_add]
    have heq := (lintegral_tsum (μ := volume.restrict (Ioo 0 h)) (fun i => (hI i).aemeasurable))
    simp_rw [← hpoint] at heq
    rw [heq]
    simp only [tsum_add, ENNReal.tsum_mul_left, I, M, L, a, Function.comp_def]

private theorem finiteMass_mono (p : Rates) {n m : ℕ} (hn : n ≤ m) (h : ℝ)
    {F G : Option SampledTree → ℝ≥0∞} (hf : ∀ g, F g ≤ G g) :
    finiteMass p n h F ≤ finiteMass p m h G := by
  induction n generalizing m h F G with
  | zero => simp [finiteMass]
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hnm : n ≤ m := by omega
    unfold finiteMass
    apply add_le_add
    · apply mul_le_mul_right
      exact add_le_add (mul_le_mul_right (hf _) _) (mul_le_mul_right (hf _) _)
    · apply lintegral_mono; intro t
      apply mul_le_mul_right; apply add_le_add
      · exact add_le_add (mul_le_mul_right (hf _) _)
          (mul_le_mul_right (ih hnm t (fun _ => hf _)) _)
      · exact mul_le_mul_right (ih hnm t (fun _ => ih hnm t (fun _ => hf _))) _

private theorem regular_payoff {A : Set SampledTree} (hA : MeasurableSet A) :
    Regular (fun (_ : Unit) => extantPayoff A) := by
  classical
  intro X _ v g _ hg
  cases hg with
  | none => exact measurable_const
  | some h =>
    obtain ⟨b, hb⟩ := chart_extant h
    have hs := (show SampledTree.MeasurableEvent A from hA).preimage h
    cases b with
    | false => simp [extantPayoff, hb]
    | true =>
      simp only [extantPayoff, hb, true_and]
      exact Measurable.ite hs measurable_const measurable_const

private lemma payoff_union {A : ℕ → Set SampledTree} (hd : Pairwise (Disjoint on A))
    (g : Option SampledTree) : extantPayoff (⋃ i, A i) g = ∑' i, extantPayoff (A i) g := by
  classical
  cases g with
  | none => simp [extantPayoff]
  | some x =>
    by_cases hx : x.hasExtant = true
    · by_cases hm : ∃ i, x ∈ A i
      · obtain ⟨i, hi⟩ := hm
        rw [tsum_eq_single i]
        · simp [extantPayoff, hx, hi, show x ∈ ⋃ j, A j from mem_iUnion.mpr ⟨i, hi⟩]
        · intro j hj
          have hnot : x ∉ A j := fun h => Set.disjoint_left.mp (hd hj) h hi
          simp [extantPayoff, hx, hnot]
      · have hn : ∀ i, x ∉ A i := fun i h => hm ⟨i, h⟩
        simp [extantPayoff, hx, hn]
    · simp [extantPayoff, hx]

/-- For nonnegative rates, `0 < ρ ≤ 1` and `h > 0`, the empty event has zero extant-sampled mass.
Sources: Gavryushkina et al. (2017), “Modeling the Speciation Process”, doi:10.1093/sysbio/syw060;
derived here from the recursion. -/
theorem extantMass_empty (p : Rates) (h : Ioi (0 : ℝ)) : extantMass p h ∅ = 0 := by
  have hz (n : ℕ) (t : ℝ) : finiteMass p n t (fun _ => 0) = 0 := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih => simp [finiteMass, Function.comp_def, ih]
  have he : extantPayoff ∅ = fun _ => 0 := by funext g; cases g <;> simp [extantPayoff]
  simp [extantMass, he, hz]

/-- For nonnegative rates, `0 < ρ ≤ 1`, `h > 0` and pairwise disjoint measurable tree events,
the unnormalized extant-sampled mass of the union is the sum of the masses.
Sources: Gavryushkina et al. (2017), “Modeling the Speciation Process”, doi:10.1093/sysbio/syw060;
derived here by monotone convergence in the depth budget. -/
theorem extantMass_iUnion (p : Rates) (h : Ioi (0 : ℝ)) {A : ℕ → Set SampledTree}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    extantMass p h (⋃ i, A i) = ∑' i, extantMass p h (A i) := by
  let m (n i : ℕ) := finiteMass p n h.val (extantPayoff (A i))
  have he : extantPayoff (⋃ i, A i) = fun g => ∑' i, extantPayoff (A i) g :=
    funext (payoff_union hd)
  have hm : Monotone m := fun _ _ hn i => finiteMass_mono p hn h.val fun _ => le_rfl
  calc
    _ = ⨆ n : ℕ, ∑' i, m n i := by
      unfold extantMass; rw [he]
      congr 1; funext n
      exact finiteMass_tsum p n (fun i (_ : Unit) => extantPayoff (A i))
        (fun i => regular_payoff (hA i)) () h.val
    _ = ∫⁻ i, ⨆ n, m n i ∂Measure.count := by
      rw [lintegral_iSup (fun _ => measurable_from_nat) hm]
      simp only [lintegral_count]
    _ = _ := lintegral_count _

/-- The origin-conditioned FBD probability measure on reconstructed trees (with a traversal order).
For `λ, μ, ψ ≥ 0`, `0 < ρ ≤ 1`, start a single lineage at `h > 0`. Over a gap `u` its no-event
factor is `exp(−(λ+μ+ψ)u)`. A split of rate `λ` starts two independent copies; extinction of rate
`μ` leaves no sample; a fossil of rate `ψ` marks a continuing copy. At zero, retain an extant tip
with probability `ρ`. Prune empty branches: a fossil with sampled descendants is a unary node,
not a tip. For each measurable event, divide its extant-sampled mass by the total extant-sampled
mass. The monotone limit of the finite-depth masses is countably additive.
Sources: Gavryushkina et al. (2017), “Modeling the Speciation Process”, doi:10.1093/sysbio/syw060;
first-event recursion for the described process. -/
def fossilizedBirthDeath (p : Rates) (h : Set.Ioi (0 : ℝ)) : Measure SampledTree :=
  (extantMass p h univ)⁻¹ • Measure.ofMeasurable (fun A _ => extantMass p h A)
    (extantMass_empty p h) (fun {f} hf hd => extantMass_iUnion p h (A := f) hf hd)

/-- For nonnegative rates, `0 < ρ ≤ 1`, positive origin age `h`, and a measurable tree event `A`,
the conditioned law evaluates to the ratio of its extant-sampled mass to the total such mass.
Sources: Gavryushkina et al. (2017), “Modeling the Speciation Process”, doi:10.1093/sysbio/syw060;
measure construction derived here. -/
theorem fossilizedBirthDeath_apply (p : Rates) (h : Ioi (0 : ℝ)) {A : Set SampledTree}
    (hA : MeasurableSet A) :
    fossilizedBirthDeath p h A = extantMass p h A / extantMass p h univ := by
  rw [fossilizedBirthDeath, smul_apply, Measure.ofMeasurable_apply A hA,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- At nonnegative rates, positive sampling probability `ρ ≤ 1` and positive origin age, the
extant-conditioned mass of the whole tree space equals one.
Sources: Gavryushkina et al. (2017), “Modeling the Speciation Process”, doi:10.1093/sysbio/syw060;
normalization derived here. -/
theorem fossilizedBirthDeath_univ (p : Rates) (h : Ioi (0 : ℝ)) :
    fossilizedBirthDeath p h univ = 1 := by
  rw [fossilizedBirthDeath_apply p h MeasurableSet.univ]
  exact ENNReal.div_self (extantMass_univ_bounds p h).1.ne'
    ((extantMass_univ_bounds p h).2.trans_lt ENNReal.one_lt_top).ne

/-- The origin-conditioned reconstructed-tree law is a probability measure for all nonnegative
rates, `0 < ρ ≤ 1` and `h > 0`.
Sources: Gavryushkina et al. (2017), “Modeling the Speciation Process”, doi:10.1093/sysbio/syw060;
normalization derived here. -/
instance instIsProbabilityMeasureFossilizedBirthDeath (p : Rates) (h : Ioi (0 : ℝ)) :
    IsProbabilityMeasure (fossilizedBirthDeath p h) := ⟨fossilizedBirthDeath_univ p h⟩

/-- For nonnegative rates, `0 < ρ ≤ 1`, `h > 0` and any sequence of pairwise disjoint measurable
sampled-tree events, the probability of their union is the sum of their probabilities.
Sources: Gavryushkina et al. (2017), “Modeling the Speciation Process”, doi:10.1093/sysbio/syw060;
countable additivity of the finite-depth limit derived here. -/
theorem fossilizedBirthDeath_iUnion (p : Rates) (h : Ioi (0 : ℝ)) {A : ℕ → Set SampledTree}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    fossilizedBirthDeath p h (⋃ i, A i) = ∑' i, fossilizedBirthDeath p h (A i) :=
  measure_iUnion hd hA

/-- For `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1`, `c₁ = √((λ−μ−ψ)² + 4λψ)`.
Sources: Gavryushkina et al. (2014), Eqs. (1)–(2), doi:10.1371/journal.pcbi.1003919. -/
def c₁ (p : GrowingRates) : ℝ :=
  √((p.1.birth - p.1.death - p.1.fossil) ^ 2 + 4 * p.1.birth * p.1.fossil)

/-- For `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1`, `c₂ = −(λ−μ−2λρ−ψ)/c₁` (present-day sampling).
Sources: Gavryushkina et al. (2014), Eq. (2), doi:10.1371/journal.pcbi.1003919. -/
def c₂ (p : GrowingRates) : ℝ :=
  -(p.1.birth - p.1.death - 2 * p.1.birth * p.1.present.val - p.1.fossil) / c₁ p

/-- For λ > μ > 0, ψ ≥ 0, 0 < ρ ≤ 1 and real t, the common denominator is exp(−c₁t)(1−c₂) + (1+c₂).
Sources: Gavryushkina et al. (2014), Eq. (2), doi:10.1371/journal.pcbi.1003919. -/
def denom (p : GrowingRates) (t : ℝ) : ℝ :=
  Real.exp (-c₁ p * t) * (1 - c₂ p) + (1 + c₂ p)

/-- For `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1` and real `t`, put `E = exp(−c₁t)` and
`D = E(1−c₂)+(1+c₂)`. Then `p₀(t) = (λ+μ+ψ + c₁(E(1−c₂)−(1+c₂))/D)/(2λ)`.
On ages `t ≥ 0` this is the model's no-sample factor, including both fossil and extant sampling.
The expression is totalized by real division outside that time domain.
Sources: Gavryushkina et al. (2014), Eqs. (1)–(2), doi:10.1371/journal.pcbi.1003919. -/
def p₀ (p : GrowingRates) (t : ℝ) : ℝ :=
  (p.1.birth + p.1.death + p.1.fossil +
    c₁ p * ((Real.exp (-c₁ p * t) * (1 - c₂ p) - (1 + c₂ p)) / denom p t)) / (2 * p.1.birth)

/-- For `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1` and real `t`, `q(t) = 4E/[E(1−c₂)+(1+c₂)]²`,
where `E = exp(−c₁t)`. The branch factor uses this expression on nonnegative ages; real division
is totalized elsewhere.
Sources: Gavryushkina et al. (2014), Eqs. (1)–(2), doi:10.1371/journal.pcbi.1003919, factored. -/
def q (p : GrowingRates) (t : ℝ) : ℝ := 4 * Real.exp (-c₁ p * t) / denom p t ^ 2

/-- For `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1`, put `d = λ−μ`. This is
`1−p̂₀(t) = ρd/[λρ+(λ(1−ρ)−μ)exp(−dt)]`. On `t ≥ 0` it is the probability factor for at least
one sampled extant lineage, not `1−p₀(t)`; the expression uses total real division for all `t`.
Sources: Gavryushkina et al. (2014), Eq. (2), doi:10.1371/journal.pcbi.1003919. -/
def extantSurvival (p : GrowingRates) (t : ℝ) : ℝ :=
  let b := p.1.birth
  let m := p.1.death
  let r := p.1.present.val
  r * (b - m) / (b * r + (b * (1 - r) - m) * Real.exp (-(b - m) * t))

private theorem c₁_bounds (p : GrowingRates) :
    p.1.birth - p.1.death + p.1.fossil ≤ c₁ p ∧ c₁ p ≤ p.1.birth + p.1.death + p.1.fossil := by
  have hm := p.2.1
  have hb := hm.trans p.2.2
  have hf := p.1.fossil_nonneg
  have h := Real.sq_sqrt (add_nonneg (sq_nonneg (p.1.birth - p.1.death - p.1.fossil))
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hb.le) hf))
  change c₁ p ^ 2 = _ at h
  have hc : 0 ≤ c₁ p := Real.sqrt_nonneg _
  constructor
  · by_contra! hn
    nlinarith [mul_self_lt_mul_self hc hn, mul_nonneg hm.le hf]
  · by_contra! hn
    nlinarith [mul_self_lt_mul_self (by linarith : 0 ≤ p.1.birth + p.1.death + p.1.fossil) hn,
      mul_pos hb hm]

/-- If `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1`, then `c₁ > 0`, also when `ψ = 0`.
Sources: Gavryushkina et al. (2014), Eqs. (1)–(2), doi:10.1371/journal.pcbi.1003919; derived
here. -/
theorem c₁_pos (p : GrowingRates) : 0 < c₁ p := by
  linarith [(c₁_bounds p).1, p.2.2, p.1.fossil_nonneg]

private theorem one_add_c₂_pos (p : GrowingRates) : 0 < 1 + c₂ p := by
  unfold c₂
  have hc := c₁_pos p
  have hb := p.2.1.trans p.2.2
  apply (mul_pos_iff_of_pos_right hc).mp
  rw [add_mul, div_mul_cancel₀ _ hc.ne']
  linarith [(c₁_bounds p).1, mul_pos hb p.1.present.property.1, p.1.fossil_nonneg]

private theorem denom_pos (p : GrowingRates) {t : ℝ} (ht : 0 ≤ t) : 0 < denom p t := by
  let E := Real.exp (-c₁ p * t)
  have hE : 0 < E := Real.exp_pos _
  have hE' : E ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [c₁_pos p]) ht)
  change 0 < E * (1 - c₂ p) + (1 + c₂ p)
  linarith [mul_nonneg (one_add_c₂_pos p).le (sub_nonneg.mpr hE')]

/-- For `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1` and age `t ≥ 0`, the branch factor `q(t)` is positive.
Sources: Gavryushkina et al. (2014), Eqs. (1)–(2), doi:10.1371/journal.pcbi.1003919; derived
here. -/
theorem q_pos (p : GrowingRates) {t : ℝ} (ht : 0 ≤ t) : 0 < q p t :=
  div_pos (mul_pos (by norm_num) (Real.exp_pos _)) (sq_pos_of_pos (denom_pos p ht))

/-- For `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1` and `t ≥ 0`, the branch factor is also
`4/[2(1−c₂²)+exp(−c₁t)(1−c₂)²+exp(c₁t)(1+c₂)²]`.
Sources: Gavryushkina et al. (2014), Eq. (1) with the `c₂` of Eq. (2),
doi:10.1371/journal.pcbi.1003919; equivalence of the two forms derived here. -/
theorem q_expanded (p : GrowingRates) {t : ℝ} (ht : 0 ≤ t) :
    q p t = 4 / (2 * (1 - c₂ p ^ 2) + Real.exp (-c₁ p * t) * (1 - c₂ p) ^ 2 +
      Real.exp (c₁ p * t) * (1 + c₂ p) ^ 2) := by
  let E := Real.exp (-c₁ p * t)
  have he : 0 < E := Real.exp_pos _
  have hinv : Real.exp (c₁ p * t) = E⁻¹ := by simp [E, neg_mul, Real.exp_neg]
  rw [hinv]
  have hh : 2 * (1 - c₂ p ^ 2) + E * (1 - c₂ p) ^ 2 + E⁻¹ * (1 + c₂ p) ^ 2 =
      denom p t ^ 2 / E := by
    change _ = (E * (1 - c₂ p) + (1 + c₂ p)) ^ 2 / E
    field_simp; ring
  change 4 * E / denom p t ^ 2 = 4 / _
  rw [hh]; field_simp [(denom_pos p ht).ne']

/-- At the present, `p₀(0) = 1−ρ` and `q(0) = 1` for `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1`.
Sources: Gavryushkina et al. (2014), Eqs. (1)–(2), doi:10.1371/journal.pcbi.1003919; derived
here. -/
theorem at_present (p : GrowingRates) : p₀ p 0 = 1 - p.1.present.val ∧ q p 0 = 1 := by
  have hd : denom p 0 = 2 := by simp [denom]; ring
  have hb := p.2.1.trans p.2.2
  have hc := c₁_pos p
  constructor
  · simp only [p₀, hd, mul_zero, Real.exp_zero, one_mul, c₂]
    field_simp; ring
  · norm_num [q, hd]

/-- If `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1` and `t ≥ 0`, then `0 ≤ p₀(t) < 1`.
Sources: Gavryushkina et al. (2014), Eqs. (1)–(2), doi:10.1371/journal.pcbi.1003919; derived
here. -/
theorem p₀_mem (p : GrowingRates) {t : ℝ} (ht : 0 ≤ t) : p₀ p t ∈ Set.Ico 0 1 := by
  let b := p.1.birth
  let m := p.1.death
  let f := p.1.fossil
  let r := p.1.present.val
  let E := Real.exp (-c₁ p * t)
  let D := denom p t
  let u := (1 + c₂ p) * (1 - E)
  let L := (b + m + f - c₁ p) / (2 * b)
  have hb : 0 < b := p.2.1.trans p.2.2
  have hr : 0 < r := p.1.present.property.1
  have hr' : r ≤ 1 := p.1.present.property.2
  have he : 0 < E := Real.exp_pos _
  have he' : E ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (c₁_pos p).le) ht)
  have hD : 0 < D := denom_pos p ht
  have hu : 0 ≤ u := mul_nonneg (one_add_c₂_pos p).le (sub_nonneg.mpr he')
  have hL : 0 ≤ L := div_nonneg (sub_nonneg.mpr (c₁_bounds p).2) (by positivity)
  have hL' : L < 1 := (div_lt_one (by positivity : 0 < 2 * b)).2 (by
    have h : b - m + f ≤ c₁ p := (c₁_bounds p).1
    have h' : m < b := p.2.2
    linarith)
  have hsum : D = 2 * E + u := by dsimp [D, denom, E, u]; ring
  have hc₂ : c₂ p * c₁ p = -(b - m - 2 * b * r - f) := div_mul_cancel₀ _ (c₁_pos p).ne'
  have hw : p₀ p t * D = 2 * E * (1 - r) + u * L := by
    change ((b + m + f + c₁ p * ((E * (1 - c₂ p) - (1 + c₂ p)) / D)) / (2 * b)) * D = _
    have hden : D = E * (1 - c₂ p) + (1 + c₂ p) := rfl
    have hcenter : r * (2 * b) = c₂ p * c₁ p + b - m - f := by linarith only [hc₂]
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity : 2 * b ≠ 0), add_mul,
      mul_assoc (c₁ p), div_mul_cancel₀ _ hD.ne']
    dsimp only [u, L]
    rw [add_mul (2 * E * (1 - r)), mul_assoc ((1 + c₂ p) * (1 - E)),
      div_mul_cancel₀ _ (by positivity : 2 * b ≠ 0),
      hden, mul_assoc (2 * E), sub_mul, hcenter]
    ring
  constructor
  · exact (nonneg_of_mul_nonneg_left (by rw [hw]; positivity) hD)
  · apply (mul_lt_mul_iff_left₀ hD).mp
    rw [hw, one_mul, hsum]
    nlinarith [mul_pos he hr, mul_nonneg hu (sub_nonneg.mpr hL'.le)]

/-- If `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1`, `t ≥ 0`, the extant-sample conditioning factor is in
`(0,1]`.
Sources: Gavryushkina et al. (2014), Eq. (2), doi:10.1371/journal.pcbi.1003919; derived here. -/
theorem extantSurvival_mem (p : GrowingRates) {t : ℝ} (ht : 0 ≤ t) :
    extantSurvival p t ∈ Set.Ioc 0 1 := by
  let b := p.1.birth
  let m := p.1.death
  let r := p.1.present.val
  let d := b - m
  let E := Real.exp (-d * t)
  have hb : 0 < b := p.2.1.trans p.2.2
  have hm : 0 < m := p.2.1
  have hd : 0 < d := sub_pos.mpr p.2.2
  have hr : 0 < r := p.1.present.property.1
  have hr' : r ≤ 1 := p.1.present.property.2
  have he : 0 < E := Real.exp_pos _
  have he' : E ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  have hD : 0 < b * r + (b * (1 - r) - m) * E := by
    have h := mul_nonneg (mul_nonneg hb.le hr.le) (sub_nonneg.mpr he')
    dsimp only [d] at hd ⊢
    nlinarith [mul_pos hd he]
  change 0 < r * d / _ ∧ r * d / _ ≤ 1
  refine ⟨div_pos (mul_pos hr hd) hD, (div_le_one hD).2 ?_⟩
  have h₁ := mul_nonneg (mul_nonneg hm.le hr.le) (sub_nonneg.mpr he')
  have h₂ := mul_nonneg (mul_nonneg hd.le he.le) (sub_nonneg.mpr hr')
  dsimp only [d] at h₂ ⊢
  linarith

/-- For `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1` and `t ≥ 0`, the closed forms obey the no-sample
equation `p₀′ = μ − (λ+μ+ψ)p₀ + λp₀²` and the edge equation `q′ = (2λp₀−λ−μ−ψ)q`.
Sources: Gavryushkina et al. (2014), Eqs. (1)–(2), doi:10.1371/journal.pcbi.1003919;
differential identities derived here from the stated formulas. -/
theorem factor_derivatives (p : GrowingRates) {t : ℝ} (ht : 0 ≤ t) :
    let S := p.1.birth + p.1.death + p.1.fossil
    HasDerivAt (p₀ p) (p.1.death - S * p₀ p t + p.1.birth * p₀ p t ^ 2) t ∧
      HasDerivAt (q p) ((2 * p.1.birth * p₀ p t - S) * q p t) t := by
  let b := p.1.birth
  let S := b + p.1.death + p.1.fossil
  let c := c₁ p
  let E (x : ℝ) := Real.exp (-c * x)
  let A (x : ℝ) := E x * (1 - c₂ p)
  let B := 1 + c₂ p
  have hb : 0 < b := p.2.1.trans p.2.2
  have hD : A t + B ≠ 0 := (denom_pos p ht).ne'
  have hE : HasDerivAt E (-c * E t) t := by
    simpa [E, mul_comm] using (((hasDerivAt_id t).const_mul (-c)).exp)
  have hA : HasDerivAt A (-c * A t) t := by
    simpa [A, mul_assoc] using hE.mul_const (1 - c₂ p)
  have hplus := hA.add_const B
  have hm : p.1.death = (S ^ 2 - c ^ 2) / (4 * b) := by
    apply (eq_div_iff (by positivity : 4 * b ≠ 0)).2
    have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (b - p.1.death - p.1.fossil))
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hb.le) p.1.fossil_nonneg))
    change c ^ 2 = _ at hsq
    dsimp only [S]; linarith only [hsq]
  constructor
  · convert ((((hA.sub_const B).fun_div hplus hD).const_mul c).const_add S).div_const (2 * b)
      using 1
    · rfl
    change p.1.death - S * ((S + c * ((A t - B) / (A t + B))) / (2 * b)) +
      b * ((S + c * ((A t - B) / (A t + B))) / (2 * b)) ^ 2 = _
    rw [hm]; field_simp [hD, hb.ne']; ring
  · convert (hE.const_mul 4).fun_div (hplus.pow 2) (pow_ne_zero 2 hD) using 1
    · rfl
    change (2 * b * ((S + c * ((A t - B) / (A t + B))) / (2 * b)) - S) *
      (4 * E t / (A t + B) ^ 2) = _
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hD, hb.ne']; ring

/-- Sufficient node data in the FBD density: number `n` of extant tips, number `k` of sampled
ancestors, bifurcation ages `xᵢ`, and terminal-fossil ages `yᵢ` (their count is `m`).
Sources: Gavryushkina et al. (2014), Eq. (2), doi:10.1371/journal.pcbi.1003919. -/
structure Events where
  living : ℕ
  ancestors : ℕ
  splits : List ℝ
  tips : List ℝ

/-- For any reconstructed tree, read its extant-tip and unary-fossil counts and its bifurcation
and terminal-fossil ages in traversal order. Unary-fossil ages do not enter these statistics.
Sources: Gavryushkina et al. (2014), Eq. (2), doi:10.1371/journal.pcbi.1003919. -/
def SampledTree.events : SampledTree → Events
  | .extant => ⟨1, 0, [], []⟩
  | .tip t => ⟨0, 0, [], [t]⟩
  | .ancestor _ g => { g.events with ancestors := g.events.ancestors + 1 }
  | .split t l r =>
    ⟨l.events.living + r.events.living, l.events.ancestors + r.events.ancestors,
      t :: (l.events.splits ++ r.events.splits), l.events.tips ++ r.events.tips⟩

/-- Every reconstructed tree with `m` terminal fossil tips and `n` extant tips has exactly
`m+n−1` bifurcations, irrespective of the number of unary sampled ancestors.
Sources: Gavryushkina et al. (2014), Eq. (2), doi:10.1371/journal.pcbi.1003919; proved by
counting. -/
theorem SampledTree.bifurcation_count (g : SampledTree) :
    g.events.splits.length + 1 = g.events.tips.length + g.events.living := by
  induction g with
  | extant | tip => rfl
  | ancestor t g ih => exact ih
  | split t l r il ir => simp only [events, List.length_cons, List.length_append]; omega

/-- The list of ages of all non-present events in a traversal, including the ages of fossils that
are sampled ancestors. Extant tips, which are all simultaneous at zero, contribute no entry.
Sources: Gavryushkina et al. (2014), Fig. 1 and Eq. (2), doi:10.1371/journal.pcbi.1003919. -/
def SampledTree.eventAges : SampledTree → List ℝ
  | .extant => []
  | .tip t => [t]
  | .ancestor t g => t :: g.eventAges
  | .split t l r => t :: (l.eventAges ++ r.eventAges)

/-- The present is at age zero; `g.Dated h` requires every node to be younger than its parent
(starting from the origin `h`), and every fossil and bifurcation to be strictly older than zero.
Ages of non-present events in the two children of a split are disjoint, so they give a ranking.
Sources: Gavryushkina et al. (2014), Fig. 1 and Eq. (2), doi:10.1371/journal.pcbi.1003919. -/
def SampledTree.Dated : SampledTree → ℝ → Prop
  | .extant, h => 0 < h
  | .tip t, h => 0 < t ∧ t < h
  | .ancestor t g, h => (0 < t ∧ t < h) ∧ g.Dated t
  | .split t l r, h => (0 < t ∧ t < h) ∧ l.Dated t ∧ r.Dated t ∧ l.eventAges.Disjoint r.eventAges

-- Accumulate factors from the edges, before cancellation of q at the intermediate nodes.
/-- For λ > μ > 0, ψ ≥ 0 and 0 < ρ ≤ 1, multiply q(parent)/q(child) along the edges, 2λ at splits, ψ
at unary fossils, ψ p₀ at terminal fossils and ρ at extant tips. This is an unconditioned factor
on a dated traversal; the algebraic evaluator uses total real division even off its time domain.
Sources: Gavryushkina et al. (2014), Eq. (2), doi:10.1371/journal.pcbi.1003919. -/
def edgeWeight (p : GrowingRates) : SampledTree → ℝ → ℝ
  | .extant, h => q p h * p.1.present.val
  | .tip t, h => q p h / q p t * (p.1.fossil * p₀ p t)
  | .ancestor t g, h => q p h / q p t * p.1.fossil * edgeWeight p g t
  | .split t l r, h => q p h / q p t * (2 * p.1.birth) * edgeWeight p l t * edgeWeight p r t

/-- Edge-recursive evaluation of the origin-conditioned FBD density for `λ > μ > 0`, `ψ ≥ 0`,
`0 < ρ ≤ 1` on a non-oriented labeled sampled tree represented by a traversal `g`, at origin age
`h`. It is zero unless ages decrease along edges, interior and fossil ages are positive, and there
is an extant sample and all non-present event ages are distinct. Each edge from age `a` to `b`
supplies `q(a)/q(b)`; a split supplies `2λ`,
a unary fossil `ψ`, a terminal fossil `ψ p₀(b)`, and an extant tip `ρ` (with `q(0)=1`). Divide by
`(m+k)!` for `m` terminal fossils and `k` sampled ancestors, and by `1−p̂₀(h)` for extant sampling.
This is a per-labeled-tree density, not a mass for an unordered, unlabeled topology.
Sources: Gavryushkina et al. (2014), Eq. (2), doi:10.1371/journal.pcbi.1003919; edge
factorization. -/
def treeDensity (p : GrowingRates) (g : SampledTree) (h : ℝ) : ℝ := by
  classical
  exact if g.Dated h ∧ 0 < g.events.living then
    edgeWeight p g h / (g.events.tips.length + g.events.ancestors).factorial / extantSurvival p h
  else 0

private def nodeProduct (p : GrowingRates) (e : Events) : ℝ :=
  p.1.fossil ^ e.ancestors * p.1.present.val ^ e.living *
    (e.splits.map (fun t => 2 * p.1.birth * q p t)).prod *
    (e.tips.map (fun t => p.1.fossil * p₀ p t / q p t)).prod

private theorem cancel_edge (x a b : ℝ) {y : ℝ} (hy : y ≠ 0) :
    x / y * a * (y * b) = x * a * b := by field_simp

private theorem edge_product (p : GrowingRates) (g : SampledTree) {h : ℝ} (hg : g.Dated h) :
    edgeWeight p g h = q p h * nodeProduct p g.events := by
  induction g generalizing h with
  | extant => simp [edgeWeight, nodeProduct, SampledTree.events]
  | tip t => simp [edgeWeight, nodeProduct, SampledTree.events]; ring
  | ancestor t g ih =>
    have hq := (q_pos p hg.1.1.le).ne'
    rw [edgeWeight, ih hg.2, cancel_edge _ _ _ hq]
    simp only [nodeProduct, SampledTree.events, pow_succ]
    ring
  | split t l r il ir =>
    have hq := (q_pos p hg.1.1.le).ne'
    rw [edgeWeight, il hg.2.1, ir hg.2.2.1, cancel_edge _ _ _ hq]
    simp only [nodeProduct, SampledTree.events, List.map_cons, List.map_append,
      List.prod_cons, List.prod_append, pow_add]
    ring

/-- For `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1`, strictly descending ages from the origin `h` with
distinct positive fossil and bifurcation ages, and `n > 0` sampled extant tips, the density of each
labeled, non-oriented tree is `ψᵏρⁿ q(h) / ((m+k)! (1−p̂₀(h)))` times the product of `2λ q(xᵢ)`
over its
`m+n−1` bifurcations and of `ψ p₀(yᵢ)/q(yᵢ)` over its `m` terminal fossils. The `k` unary fossil
events contribute `ψᵏ` regardless of their ages. Empty products are one.
Sources: Gavryushkina et al. (2014), Eq. (2), doi:10.1371/journal.pcbi.1003919; used by
Gavryushkina et al. (2017), “Modeling the Speciation Process”, doi:10.1093/sysbio/syw060. -/
theorem treeDensity_eq_product (p : GrowingRates) (g : SampledTree) {h : ℝ}
    (hg : g.Dated h) (hn : 0 < g.events.living) :
    treeDensity p g h =
      p.1.fossil ^ g.events.ancestors * p.1.present.val ^ g.events.living * q p h /
        ((g.events.tips.length + g.events.ancestors).factorial * extantSurvival p h) *
        (g.events.splits.map (fun t => 2 * p.1.birth * q p t)).prod *
        (g.events.tips.map (fun t => p.1.fossil * p₀ p t / q p t)).prod := by
  rw [treeDensity, ite_eq_left ⟨hg, hn⟩, edge_product p g hg]
  simp only [nodeProduct, div_eq_mul_inv, mul_inv_rev]; ring

/-- For `λ > μ > 0`, `ψ ≥ 0`, `0 < ρ ≤ 1`, the tree density is nonnegative for every traversal
and real origin age. Incompatible ages and samples with no extant tip have density zero.
Sources: Gavryushkina et al. (2014), Eq. (2), doi:10.1371/journal.pcbi.1003919; derived here. -/
theorem treeDensity_nonneg (p : GrowingRates) (g : SampledTree) (h : ℝ) :
    0 ≤ treeDensity p g h := by
  have hweight (x : SampledTree) {a : ℝ} (hx : x.Dated a) : 0 < a ∧ 0 ≤ edgeWeight p x a := by
    induction x generalizing a with
    | extant => exact ⟨hx, mul_nonneg (q_pos p hx.le).le p.1.present.property.1.le⟩
    | tip t =>
      have ha := hx.1.trans hx.2
      exact ⟨ha, mul_nonneg (div_nonneg (q_pos p ha.le).le (q_pos p hx.1.le).le)
        (mul_nonneg p.1.fossil_nonneg (p₀_mem p hx.1.le).1)⟩
    | ancestor t x ih =>
      have ha := hx.1.1.trans hx.1.2
      exact ⟨ha, mul_nonneg (mul_nonneg (div_nonneg (q_pos p ha.le).le (q_pos p hx.1.1.le).le)
        p.1.fossil_nonneg) (ih hx.2).2⟩
    | split t l r il ir =>
      have ha := hx.1.1.trans hx.1.2
      exact ⟨ha, mul_nonneg (mul_nonneg (mul_nonneg
        (div_nonneg (q_pos p ha.le).le (q_pos p hx.1.1.le).le)
        (mul_nonneg (by norm_num) p.1.birth_nonneg)) (il hx.2.1).2) (ir hx.2.2.1).2⟩
  unfold treeDensity
  split
  · rename_i hs
    obtain ⟨ha, hw⟩ := hweight g hs.1
    exact div_nonneg (div_nonneg hw (Nat.cast_nonneg _)) (extantSurvival_mem p ha.le).1.le
  · exact le_rfl

end Domains.Biology.FossilizedBirthDeath
