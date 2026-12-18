/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-! # Geometry and boundary data of a human superficial nephron -/

@[expose] public section

namespace WantedExt.Biology.HumanSuperficialNephronWanted

/-- The fifteen transported species: Na⁺ (`sodium`), K⁺ (`potassium`), Cl⁻ (`chloride`), HCO₃⁻
(`bicarbonate`), H₂CO₃ (`carbonicAcid`), CO₂ (`carbonDioxide`), HPO₄²⁻ (`hydrogenPhosphate`), H₂PO₄⁻
(`dihydrogenPhosphate`), urea, NH₃ (`ammonia`), NH₄⁺ (`ammonium`), H⁺ (`hydrogen`), HCO₂⁻
(`formate`), H₂CO₂ (`formicAcid`) and glucose. Interstitial protein is recorded separately. -/
inductive Solute
  | sodium | potassium | chloride | bicarbonate | carbonicAcid | carbonDioxide
  | hydrogenPhosphate | dihydrogenPhosphate | urea | ammonia | ammonium
  | hydrogen | formate | formicAcid | glucose
  deriving DecidableEq

/-- The species to which the individual, non-reacting solute inflow condition applies: Na⁺
(`sodium`), K⁺ (`potassium`), Cl⁻ (`chloride`), urea and glucose. -/
def NonReacting (k : Solute) : Prop :=
  k = .sodium ∨ k = .potassium ∨ k = .chloride ∨ k = .urea ∨ k = .glucose

/-- The nine segments of the superficial nephron and its collecting duct: proximal tubule,
descending limb, medullary and cortical thick ascending limbs, distal convoluted tubule, connecting
tubule, and cortical, outer-medullary and inner-medullary collecting ducts. -/
inductive Segment
  | proximalTubule | descendingLimb | medullaryThickAscendingLimb
  | corticalThickAscendingLimb | distalConvolutedTubule | connectingTubule
  | corticalCollectingDuct | outerMedullaryCollectingDuct | innerMedullaryCollectingDuct

/-- Segment length in cm and luminal diameter in μm, in that order: proximal tubule (1.7, 37),
descending limb (0.32, 26), medullary thick ascending limb (0.5, 26), cortical thick ascending limb
(0.5, 26), distal convoluted tubule (0.2, 20), connecting tubule (0.4, 24), cortical collecting duct
(0.4, 45), outer-medullary collecting duct (0.5, 45), inner-medullary collecting duct (1.2, 50). -/
def segmentGeometry : Segment → ℝ × ℝ
  | .proximalTubule => (1.7, 37)
  | .descendingLimb => (0.32, 26)
  | .medullaryThickAscendingLimb => (0.5, 26)
  | .corticalThickAscendingLimb => (0.5, 26)
  | .distalConvolutedTubule => (0.2, 20)
  | .connectingTubule => (0.4, 24)
  | .corticalCollectingDuct => (0.4, 45)
  | .outerMedullaryCollectingDuct => (0.5, 45)
  | .innerMedullaryCollectingDuct => (1.2, 50)

/-- The concentration rows of the interstitial table, together with dimensionless pH: Na⁺, K⁺, Cl⁻,
HCO₃⁻, H₂CO₃, CO₂, the phosphate total HPO₄²⁻ + H₂PO₄⁻, urea, the ammonia total NH₃ + NH₄⁺, the
formate total HCO₂⁻ + H₂CO₂, glucose, protein, and pH. -/
inductive Quantity
  | sodium | potassium | chloride | bicarbonate | carbonicAcid | carbonDioxide
  | phosphateTotal | urea | ammoniaTotal | formateTotal | glucose | protein | pH

/-- Species concentrations and protein concentration in mM; pH is dimensionless. -/
structure Composition where
  soluteMM : Solute → ℝ
  proteinMM : ℝ
  pH : ℝ

/-- Table observables; each grouped buffer row is the sum of its constituents. -/
def Composition.observe (c : Composition) : Quantity → ℝ
  | .sodium => c.soluteMM .sodium
  | .potassium => c.soluteMM .potassium
  | .chloride => c.soluteMM .chloride
  | .bicarbonate => c.soluteMM .bicarbonate
  | .carbonicAcid => c.soluteMM .carbonicAcid
  | .carbonDioxide => c.soluteMM .carbonDioxide
  | .phosphateTotal => c.soluteMM .hydrogenPhosphate + c.soluteMM .dihydrogenPhosphate
  | .urea => c.soluteMM .urea
  | .ammoniaTotal => c.soluteMM .ammonia + c.soluteMM .ammonium
  | .formateTotal => c.soluteMM .formate + c.soluteMM .formicAcid
  | .glucose => c.soluteMM .glucose
  | .protein => c.proteinMM
  | .pH => c.pH

/-- Cortex, outer–inner medullary boundary, and papillary-tip values, in that order. Concentrations
are in mM, including grouped totals; the pH row is dimensionless. Na⁺ (140, 299, 239); K⁺ (4, 8,
15); Cl⁻ (100, 280.4, 236.5); HCO₃⁻ (25, 25, 25); H₂CO₃ (0.00441, 0.00441, 0.00441); CO₂ (1.45,
1.45, 1.45); HPO₄²⁻ + H₂PO₄⁻ (1.45, 1.45, 1.45); urea (5, 60, 200); NH₃ + NH₄⁺ (1, 3.9, 8.95); HCO₂⁻
+ H₂CO₂ (1, 1, 1); glucose (5, 6.25, 7.5); protein (2, 2, 2); pH (7.4, 7.4, 7.3). -/
def boundaryValues : Quantity → ℝ × ℝ × ℝ
  | .sodium => (140, 299, 239)
  | .potassium => (4, 8, 15)
  | .chloride => (100, 280.4, 236.5)
  | .bicarbonate => (25, 25, 25)
  | .carbonicAcid => (0.00441, 0.00441, 0.00441)
  | .carbonDioxide => (1.45, 1.45, 1.45)
  | .phosphateTotal => (1.45, 1.45, 1.45)
  | .urea => (5, 60, 200)
  | .ammoniaTotal => (1, 3.9, 8.95)
  | .formateTotal => (1, 1, 1)
  | .glucose => (5, 6.25, 7.5)
  | .protein => (2, 2, 2)
  | .pH => (7.4, 7.4, 7.3)

/-- Calibration data: a segment geometry (length, diameter); the outer, inner and total medullary
lengths; the connecting-tubule fraction and the inner-medullary collecting ducts per nephron, as
functions of distance from the segment's entrance; the flows at the connecting-tubule exit and the
cortical-collecting-duct entrance and the luminal solute concentrations there; the single-nephron
filtration rate; the proximal inflow pressure; the proximal inflow composition; and the interstitial
composition at each cortical location and at each medullary depth. `Cortex` labels cortical
locations without imposing a cortical geometry. The medullary coordinate is depth in mm;
population-profile coordinates are distance in cm. Flows are per tubule in nl/min, luminal
concentrations are in mM, and the pressure is in mmHg. -/
structure CalibrationData (Cortex : Type) where
  geometry : Segment → ℝ × ℝ
  outerMedullaMm : ℝ
  innerMedullaMm : ℝ
  medullaMm : ℝ
  cntFraction : ℝ → ℝ
  imcdDuctsPerNephron : ℝ → ℝ
  cntExitFlowNlMin : ℝ
  ccdEntranceFlowNlMin : ℝ
  cntExitConcentrationMM : Solute → ℝ
  ccdEntranceConcentrationMM : Solute → ℝ
  filtrationNlMin : ℝ
  proximalPressureMmHg : ℝ
  proximalInflow : Composition
  cortical : Cortex → Composition
  medullary : ℝ → Composition

/-- The calibration constraints: the geometry is `segmentGeometry`; the outer, inner and total
medullary lengths are 5, 12 and 17 mm, with 17 = 5 + 12; the connecting-tubule length `L` is
positive and the connecting-tubule fraction at distance `x` is `2 ^ (-3.32 * x / L)` for `0 ≤ x ≤
L`; the inner-medullary collecting-duct length `L'` is positive and the ducts per nephron at
distance `x` are `0.1 * (1 - 0.95 * (x / L') ^ 2) * exp (-2.75 * x / L')` for `0 ≤ x ≤ L'`; the
cortical-collecting-duct entrance flow is 10 times the connecting-tubule exit flow, and for each
non-reacting species the entrance flow times the entrance concentration is 10 times the exit flow
times the exit concentration; the filtration rate is 100 nl/min and the proximal pressure 21 mmHg;
the proximal inflow has the solute concentrations and pH of the marked cortical location `c₀` and no
protein; each table observable takes the cortex value of `boundaryValues` at `c₀` and at medullary
depth 0, the boundary value at depth 5 and the papillary-tip value at depth 17, and is the linear
interpolation of these values in depth on [0, 5] and on [5, 17]; every cortical location has the
solute concentrations (ammonia and ammonium excepted), protein and pH of `c₀`; and `Solute` has
fifteen elements. Individual buffer splits and cortical ammonia variation are unspecified. -/
structure IsCalibrated (Cortex : Type) (c₀ : Cortex) (d : CalibrationData Cortex) : Prop where
  solute_count : Nonempty (Solute ≃ Fin 15)
  geometry : ∀ s : Segment, d.geometry s = segmentGeometry s
  medulla : d.outerMedullaMm = 5 ∧ d.innerMedullaMm = 12 ∧ d.medullaMm = 17 ∧
    d.medullaMm = d.outerMedullaMm + d.innerMedullaMm
  cnt_length_pos : 0 < (d.geometry .connectingTubule).1
  cnt_coalescence : ∀ x : ℝ, 0 ≤ x → x ≤ (d.geometry .connectingTubule).1 →
    d.cntFraction x = (2 : ℝ) ^ (-3.32 * x / (d.geometry .connectingTubule).1)
  imcd_length_pos : 0 < (d.geometry .innerMedullaryCollectingDuct).1
  imcd_coalescence : ∀ x : ℝ, 0 ≤ x → x ≤ (d.geometry .innerMedullaryCollectingDuct).1 →
    d.imcdDuctsPerNephron x =
      0.1 * (1 - 0.95 * (x / (d.geometry .innerMedullaryCollectingDuct).1) ^ 2) *
        Real.exp (-2.75 * x / (d.geometry .innerMedullaryCollectingDuct).1)
  fluid_inflow : d.ccdEntranceFlowNlMin = 10 * d.cntExitFlowNlMin
  solute_inflow : ∀ k : Solute, NonReacting k →
    d.ccdEntranceFlowNlMin * d.ccdEntranceConcentrationMM k =
      10 * d.cntExitFlowNlMin * d.cntExitConcentrationMM k
  filtration : d.filtrationNlMin = 100
  proximal_pressure : d.proximalPressureMmHg = 21
  proximal_composition : d.proximalInflow.soluteMM = (d.cortical c₀).soluteMM ∧
    d.proximalInflow.proteinMM = 0 ∧ d.proximalInflow.pH = (d.cortical c₀).pH
  boundary_levels : ∀ q : Quantity,
    (d.cortical c₀).observe q = (boundaryValues q).1 ∧
      (d.medullary 0).observe q = (boundaryValues q).1 ∧
      (d.medullary 5).observe q = (boundaryValues q).2.1 ∧
      (d.medullary 17).observe q = (boundaryValues q).2.2
  outer_interpolation : ∀ (q : Quantity) (x : ℝ), 0 ≤ x → x ≤ 5 →
    (d.medullary x).observe q =
      AffineMap.lineMap (boundaryValues q).1 (boundaryValues q).2.1 (x / 5)
  inner_interpolation : ∀ (q : Quantity) (x : ℝ), 5 ≤ x → x ≤ 17 →
    (d.medullary x).observe q =
      AffineMap.lineMap (boundaryValues q).2.1 (boundaryValues q).2.2 ((x - 5) / 12)
  cortical_homogeneity : ∀ c : Cortex,
    (∀ k : Solute, k ≠ .ammonia → k ≠ .ammonium →
      (d.cortical c).soluteMM k = (d.cortical c₀).soluteMM k) ∧
      (d.cortical c).proteinMM = (d.cortical c₀).proteinMM ∧
      (d.cortical c).pH = (d.cortical c₀).pH

/-- Geometry, collecting-duct coalescence, and boundary data for the calibrated human
superficial nephron with fifteen transported solutes. Segment lengths are in cm and diameters
in μm; medullary depths are in mm (10 mm = 1 cm, 10000 μm = 1 cm). Flow rates are in nl/min,
pressure in mmHg, concentrations in mM, and pH is dimensionless. The marked cortical location
`c₀` supplies the cortical table values and proximal entering composition, with protein removed.
No cortical ammonia profile or individual grouped-buffer split is prescribed.

The nominal 10:1 inflow conditions are read at the CCD entrance and CNT exit. These evaluation
locations are the page's reading; the source does not print them in the equations. The
individual-solute condition applies only to non-reacting species. The separate conservation
conditions for reacting buffers and hydrogen ion are outside this statement's scope.

Source: A. T. Layton and H. E. Layton, "A computational model of epithelial solute and water
transport along a human nephron", PLoS Computational Biology 15(2), e1006108 (2019),
https://doi.org/10.1371/journal.pcbi.1006108. Edition: the published article deposited in PubMed
Central, PMC6405173, Model equations (19)–(22), Model parameters, and Tables 1–2. -/
public def_wanted calibratedHumanSuperficialNephron (Cortex : Type) (c₀ : Cortex) :
    {d : CalibrationData Cortex // IsCalibrated Cortex c₀ d}

end WantedExt.Biology.HumanSuperficialNephronWanted
