/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic

/-! # Message passing and edge-based non-Markovian SIR -/

@[expose] public section

namespace WantedExt.Biology.MessagePassingEBCMWanted

open MeasureTheory Set
open scoped ENNReal

/-- A probability density for a nonnegative waiting time, extended by zero to negative ages. -/
def IsWaitingDensity (r : ℝ → ℝ) : Prop :=
  Measurable r ∧ Integrable r ∧ (∀ a, 0 ≤ r a) ∧
    (∀ a, a < 0 → r a = 0) ∧ (∫ a, r a) = 1

/-- A degree distribution with finite, positive mean. -/
def IsDegreeLaw (p : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ Summable p ∧ (∑' k, p k) = 1 ∧
    Summable (fun k : ℕ => (k : ℝ) * p k) ∧ 0 < ∑' k : ℕ, (k : ℝ) * p k

noncomputable def meanDegree (p : ℕ → ℝ) : ℝ := ∑' k : ℕ, (k : ℝ) * p k

noncomputable def G₀ (p : ℕ → ℝ) (x : ℝ) : ℝ := ∑' k, p k * x ^ k

noncomputable def G₁ (p : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) * p k * x ^ (k - 1)) / meanDegree p

noncomputable def survival (r : ℝ → ℝ) (a : ℝ) : ℝ := ∫ s in Ici a, r s

/-- The hazard rate of `r` at age `a`: `r a / survival r a`, where
`survival r a = ∫ s in Ici a, r s`. -/
noncomputable def hazard (r : ℝ → ℝ) (a : ℝ) : ℝ := r a / survival r a

noncomputable def transmissionDensity (τ q : ℝ → ℝ) (a : ℝ) : ℝ :=
  τ a * survival q a

/-- The message-passing renewal equations with initially susceptible fraction `z`:
`H` is continuous on `[0, ∞)` with `H 0 = 1` and values in `[0, 1]`, and for `t ≥ 0`,
`H t = 1 - ∫ a in 0..t, transmissionDensity τ q a * (1 - z * G₁ p (H (t - a)))`,
`S t = z * G₀ p (H t)`, `R t = ∫ a in 0..t, q a * (1 - S (t - a))`,
and `I t = 1 - S t - R t`. -/
def MPCore (p : ℕ → ℝ) (z : ℝ) (τ q H S I R : ℝ → ℝ) : Prop :=
  ContinuousOn H (Ici 0) ∧ H 0 = 1 ∧
    (∀ t, 0 ≤ t → H t ∈ Icc 0 1) ∧
    ∀ t, 0 ≤ t →
      H t = 1 - ∫ a in (0 : ℝ)..t,
        transmissionDensity τ q a * (1 - z * G₁ p (H (t - a))) ∧
      S t = z * G₀ p (H t) ∧
      R t = ∫ a in (0 : ℝ)..t, q a * (1 - S (t - a)) ∧
      I t = 1 - S t - R t

/-- The greatest bounded message-passing solution: `MPCore` holds, and every other
`MPCore` solution has `H' t ≤ H t` for all `t ≥ 0`. -/
def IsMP (p : ℕ → ℝ) (z : ℝ) (τ q H S I R : ℝ → ℝ) : Prop :=
  MPCore p z τ q H S I R ∧
    ∀ H' S' I' R', MPCore p z τ q H' S' I' R' →
      ∀ t, 0 ≤ t → H' t ≤ H t

/-- The age distribution at time `t`: the image of `B` restricted to `[0, t]` under
`s ↦ t - s`, weighted by the density `w (t - s)`. -/
noncomputable def ageMeasure (w : ℝ → ℝ) (B : Measure ℝ) (t : ℝ) : Measure ℝ :=
  Measure.map (fun s => t - s)
    ((B.restrict (Icc 0 t)).withDensity (fun s => ENNReal.ofReal (w (t - s))))

noncomputable def edgeSurvival (τ q : ℝ → ℝ) (a : ℝ) : ℝ :=
  survival τ a * survival q a

noncomputable def edgeFlux (τ q : ℝ → ℝ) (B : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ a, hazard τ a ∂ageMeasure (edgeSurvival τ q) B t

noncomputable def recoveryFlux (q : ℝ → ℝ) (C : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ a, hazard q a ∂ageMeasure (survival q) C t

/-- EBCM in integrated form. `Θ` is continuous on `[0, ∞)` with `Θ 0 = 1` and values
in `[0, 1]`. The incidence measures `B` and `C` vanish on `(-∞, 0)` with
`B univ ≤ 1` and `C univ ≤ 1`, and the hazards are integrable against the age measures
for almost every `t ≥ 0`. For `t ≥ 0`, the fluxes are interval integrable and
`Θ t = 1 - ∫ s in 0..t, edgeFlux τ q B s`, `B (Icc 0 t) = 1 - z * G₁ p (Θ t)`,
`S t = z * G₀ p (Θ t)`, `C (Icc 0 t) = 1 - S t`,
`I t = (ageMeasure (survival q) C t).real univ`,
and `R t = ∫ s in 0..t, recoveryFlux q C s`. -/
def EBCMCore (p : ℕ → ℝ) (z : ℝ) (τ q Θ S I R : ℝ → ℝ)
    (B C : Measure ℝ) : Prop :=
  ContinuousOn Θ (Ici 0) ∧ Θ 0 = 1 ∧
    (∀ t, 0 ≤ t → Θ t ∈ Icc 0 1) ∧
    B (Iio 0) = 0 ∧ C (Iio 0) = 0 ∧ B univ ≤ 1 ∧ C univ ≤ 1 ∧
    (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      Integrable (hazard τ) (ageMeasure (edgeSurvival τ q) B t) ∧
      Integrable (hazard q) (ageMeasure (survival q) C t)) ∧
    ∀ t, 0 ≤ t →
      IntervalIntegrable (edgeFlux τ q B) volume 0 t ∧
      IntervalIntegrable (recoveryFlux q C) volume 0 t ∧
      Θ t = 1 - ∫ s in (0 : ℝ)..t, edgeFlux τ q B s ∧
      B (Icc 0 t) = ENNReal.ofReal (1 - z * G₁ p (Θ t)) ∧
      S t = z * G₀ p (Θ t) ∧
      C (Icc 0 t) = ENNReal.ofReal (1 - S t) ∧
      I t = (ageMeasure (survival q) C t).real univ ∧
      R t = ∫ s in (0 : ℝ)..t, recoveryFlux q C s

/-- The greatest bounded EBCM solution: `EBCMCore` holds, and every other `EBCMCore`
solution has `Θ' t ≤ Θ t` for all `t ≥ 0`. -/
def IsEBCM (p : ℕ → ℝ) (z : ℝ) (τ q Θ S I R : ℝ → ℝ)
    (B C : Measure ℝ) : Prop :=
  EBCMCore p z τ q Θ S I R B C ∧
    ∀ Θ' S' I' R' B' C', EBCMCore p z τ q Θ' S' I' R' B' C' →
      ∀ t, 0 ≤ t → Θ' t ≤ Θ t

/-- Ulam labels; the parent of `k :: v` is `v`. -/
abbrev Vertex := List ℕ

/-- Vertex marks: offspring number, initial infection, transmission delay, duration. -/
structure TreeMarks (Ω : Type*) where
  offspring : Vertex → Ω → ℕ
  initiallyInfected : Vertex → Ω → Bool
  delay : Vertex → Ω → ℝ
  duration : Vertex → Ω → ℝ

def encodedMark {Ω : Type*} (M : TreeMarks Ω) (i : Vertex × Fin 4) (ω : Ω) : ℝ :=
  match i.2.val with
  | 0 => M.offspring i.1 ω
  | 1 => if M.initiallyInfected i.1 ω then 1 else 0
  | 2 => M.delay i.1 ω
  | _ => M.duration i.1 ω

/-- The rooted marked-tree law: encoded marks are measurable and independent, offspring
follow `p` at the root and the size-biased law `(k + 1) * p (k + 1) / meanDegree p`
elsewhere, each vertex is initially infected with probability `1 - z`, delays have
density `τ` and durations have density `q`. -/
def IsConfigurationTreeLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : TreeMarks Ω) (p : ℕ → ℝ) (z : ℝ) (τ q : ℝ → ℝ) : Prop :=
  (∀ i, Measurable (encodedMark M i)) ∧
    ProbabilityTheory.iIndepFun (encodedMark M) μ ∧
    (∀ v k, μ {ω | M.offspring v ω = k} = ENNReal.ofReal
      (if v = [] then p k else ((k + 1 : ℕ) : ℝ) * p (k + 1) / meanDegree p)) ∧
    (∀ v, μ {ω | M.initiallyInfected v ω = true} = ENNReal.ofReal (1 - z)) ∧
    (∀ v, Measure.map (M.delay v) μ = volume.withDensity (fun a => ENNReal.ofReal (τ a))) ∧
    (∀ v, Measure.map (M.duration v) μ = volume.withDensity (fun a => ENNReal.ofReal (q a)))

/-- Whether a descendant exists in the subtree rooted at `base`. -/
def present {Ω : Type*} (M : TreeMarks Ω) (ω : Ω) (base : Vertex) : Vertex → Prop
  | [] => True
  | k :: v => present M ω base v ∧ k < M.offspring (v ++ base) ω

/-- Passage time along the unique ancestral path, infinite if recovery blocks an edge. -/
noncomputable def passageTime {Ω : Type*} (M : TreeMarks Ω) (ω : Ω)
    (base : Vertex) : Vertex → ℝ≥0∞
  | [] => 0
  | k :: v => if M.delay ((k :: v) ++ base) ω < M.duration ((k :: v) ++ base) ω
      then ENNReal.ofReal (M.delay ((k :: v) ++ base) ω) + passageTime M ω base v
      else ⊤

/-- Infection time from all initially infected descendants, via finite ancestral paths. -/
noncomputable def infectionTime {Ω : Type*} (M : TreeMarks Ω) (ω : Ω)
    (base : Vertex) : ℝ≥0∞ := by
  classical
  exact ⨅ v : Vertex, if present M ω base v ∧ M.initiallyInfected (v ++ base) ω = true
    then passageTime M ω base v else ⊤

/-- The attempt time of vertex `[0]` into a test node held in the cavity state:
its infection time plus its delay when the delay is below its duration, else `⊤`. -/
noncomputable def cavityAttemptTime {Ω : Type*} (M : TreeMarks Ω) (ω : Ω) : ℝ≥0∞ :=
  if M.delay [0] ω < M.duration [0] ω
    then infectionTime M ω [0] + ENNReal.ofReal (M.delay [0] ω) else ⊤

/-- **Equivalence and exactness of the message-passing and edge-based compartmental models.**
Let `p` be a degree law with finite positive mean, `z ∈ [0, 1]` the initially susceptible
fraction, and `τ`, `q` probability densities of the transmission delay and the infectious
duration on `[0, ∞)`, and let `μ` be a probability measure carrying the marks of a rooted tree
with the law `IsConfigurationTreeLaw μ M p z τ q`. Then a greatest bounded message-passing
solution (`IsMP`) and a greatest bounded EBCM solution (`IsEBCM`) exist. For any two such
solutions, for all `t ≥ 0`, `Θ t = H t` and the two models' `S`, `I` and `R` agree, and
`Θ t` is the probability that the cavity attempt time of vertex `[0]` exceeds `t`, `S t` the
probability that the root's infection time exceeds `t`, `I t` the probability that the root
is infected by time `t` and not yet recovered, and `R t` the probability that the root has
recovered by time `t`.

Sources: N. Sherborne, J. C. Miller, K. B. Blyuss and I. Z. Kiss,
"Mean-field models for non-Markovian epidemics on networks", Journal of Mathematical Biology
76 (2018), 755–778, Section 2, Theorem 1, https://doi.org/10.1007/s00285-017-1155-0;
B. Karrer and M. E. J. Newman, "Message passing approach for general epidemic models",
Physical Review E 82 (2010), 016101, https://doi.org/10.1103/PhysRevE.82.016101. Theorem 1
states that the two models give identical trajectories; the sources do not prove the
existence clauses or the characterization by greatest bounded solutions. -/
public theorem_wanted messagePassing_ebcm_equivalence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : TreeMarks Ω) (p : ℕ → ℝ) (z : ℝ) (τ q : ℝ → ℝ)
    (hp : IsDegreeLaw p) (hz : z ∈ Icc 0 1)
    (hτ : IsWaitingDensity τ) (hq : IsWaitingDensity q)
    (hmarks : IsConfigurationTreeLaw μ M p z τ q) :
    (∃ H S I R, IsMP p z τ q H S I R) ∧
    (∃ Θ S I R B C, IsEBCM p z τ q Θ S I R B C) ∧
    ∀ H Θ Smp Imp Rmp Seb Ieb Reb B C,
      IsMP p z τ q H Smp Imp Rmp → IsEBCM p z τ q Θ Seb Ieb Reb B C →
      EqOn Θ H (Ici 0) ∧ EqOn Seb Smp (Ici 0) ∧
      EqOn Ieb Imp (Ici 0) ∧ EqOn Reb Rmp (Ici 0) ∧
      ∀ t, 0 ≤ t →
        Θ t = μ.real {ω | ENNReal.ofReal t < cavityAttemptTime M ω} ∧
        Seb t = μ.real {ω | ENNReal.ofReal t < infectionTime M ω []} ∧
        Ieb t = μ.real {ω | infectionTime M ω [] ≤ ENNReal.ofReal t ∧
          ENNReal.ofReal t < infectionTime M ω [] + ENNReal.ofReal (M.duration [] ω)} ∧
        Reb t = μ.real {ω | infectionTime M ω [] +
          ENNReal.ofReal (M.duration [] ω) ≤ ENNReal.ofReal t}

end WantedExt.Biology.MessagePassingEBCMWanted
