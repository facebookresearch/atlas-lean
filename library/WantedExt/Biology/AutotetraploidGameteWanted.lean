/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Linkage
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Uniform

/-! # Parental-origin chains for autotetraploid gametes -/

@[expose] public section

namespace WantedExt.Biology.AutotetraploidGameteWanted

open Filter Topology MeasureTheory
open MathlibExt.Biology.PopulationGenetics.Linkage
open scoped Kronecker

/-- The three bivalent pairings and the quadrivalent formation, fixed for one meiosis. -/
inductive Formation
  | bi12_34 | bi13_24 | bi14_23 | quadrivalent
  deriving DecidableEq

instance : Fintype Formation where
  elems := {.bi12_34, .bi13_24, .bi14_23, .quadrivalent}
  complete := by intro v; cases v <;> simp

/-- Each gamete homolog has two possible origins in a bivalent, or four in a quadrivalent. -/
def HomologState : Formation → Type
  | .quadrivalent => Fin 4
  | _ => Fin 2

instance (v : Formation) : Fintype (HomologState v) := by
  cases v <;> dsimp [HomologState] <;> infer_instance

instance (v : Formation) : DecidableEq (HomologState v) := by
  cases v <;> dsimp [HomologState] <;> infer_instance

/-- The ordered origins of the two gamete homologs; repeated quadrivalent origins are allowed. -/
abbrev GameteState (v : Formation) := HomologState v × HomologState v

/-- The parental homologs of the two gamete homologs in state `s` under formation `v`, with
zero-based labels (`0,1,2,3` for homologs `1,2,3,4`): under `[1:2][3:4]` the first comes from
`{1,2}` and the second from `{3,4}`, under `[1:3][2:4]` from `{1,3}` and `{2,4}`, under
`[1:4][2:3]` from `{1,4}` and `{2,3}`; under the quadrivalent the state is the pair of origins
itself. -/
def origins : (v : Formation) → GameteState v → Fin 4 × Fin 4
  | .bi12_34, s => (![0, 1] s.1, ![2, 3] s.2)
  | .bi13_24, s => (![0, 2] s.1, ![1, 3] s.2)
  | .bi14_23, s => (![0, 3] s.1, ![1, 2] s.2)
  | .quadrivalent, s => s

/-- The quadrivalent recombination fraction `r_quad(d) = 3/4 (1 - e^{-4d/3})` at distance `d`
Morgans without interference. -/
noncomputable def quadrivalentRecombination (d : ℝ) : ℝ :=
  3 / 4 * (1 - Real.exp (-4 * d / 3))

/-- The homolog transition matrix, with rows indexed by the current origin: under the quadrivalent,
`1 - r_quad(d)` on the diagonal and `r_quad(d)/3` off it; under a bivalent, `1 - haldane d` on the
diagonal and `haldane d` off it. -/
noncomputable def homologTransition (v : Formation) (d : ℝ) :
    Matrix (HomologState v) (HomologState v) ℝ :=
  fun a b =>
    if v = .quadrivalent then
      if a = b then 1 - quadrivalentRecombination d else quadrivalentRecombination d / 3
    else if a = b then 1 - haldane d else haldane d

/-- Independent transitions of the two ordered gamete homologs. -/
noncomputable def gameteTransition (v : Formation) (d : ℝ) :
    Matrix (GameteState v) (GameteState v) ℝ :=
  homologTransition v d ⊗ₖ homologTransition v d

/-- The initial weight is `1/4` at each bivalent state, or `1/16` at each quadrivalent state. -/
noncomputable def initialWeight (v : Formation) (_ : GameteState v) : ℝ :=
  if v = .quadrivalent then 1 / 16 else 1 / 4

/-- A path at `n+1` map-ordered markers, with one formation throughout the meiosis. -/
abbrev GametePath (n : ℕ) (v : Formation) := Fin (n + 1) → GameteState v

/-- Initial weight times the marker-dependent transitions over the `n` adjacent intervals. -/
noncomputable def pathWeight (n : ℕ) (d : Fin n → ℝ) (v : Formation)
    (x : GametePath n v) : ℝ :=
  initialWeight v (x 0) *
    ∏ t : Fin n, gameteTransition v (d t) (x t.castSucc) (x t.succ)

/-- Real probability of an event on a finite probability mass function. -/
noncomputable def eventProb {α : Type*} [Fintype α] (p : PMF α) (E : α → Prop) : ℝ := by
  classical
  exact ∑ x, if E x then (p x).toReal else 0

/-- A specified history through the current marker `t`, including that marker. -/
def HasHistory (n : ℕ) (v : Formation) (t : Fin n)
    (h : Fin (t.val + 1) → GameteState v) (x : GametePath n v) : Prop :=
  ∀ i, x (Fin.castLE (Nat.succ_le_succ t.isLt.le) i) = h i

/-- The next-origin law depends only on the current origin and this interval's distance.
The event identity also applies to histories of probability zero. -/
def ConditionalMarkov (n : ℕ) (d : Fin n → ℝ) (v : Formation)
    (p : PMF (GametePath n v)) : Prop :=
  ∀ (t : Fin n) (h : Fin (t.val + 1) → GameteState v) (b : GameteState v),
    eventProb p (fun x => HasHistory n v t h x ∧ x t.succ = b) =
      eventProb p (HasHistory n v t h) * gameteTransition v (d t) (h (Fin.last t.val)) b

/-- A meiosis records its formation once, together with its entire ordered-origin path. -/
abbrev Meiosis (n : ℕ) := (v : Formation) × GametePath n v

/-- Ordered homolog origins tagged by their parent; two gametes may have the same parent tag. -/
def parentalPath {Parent : Type*} (n : ℕ) (parent : Parent) (m : Meiosis n) :
    Fin (n + 1) → (Parent × Fin 4) × (Parent × Fin 4) :=
  fun t => ((parent, (origins m.1 (m.2 t)).1), (parent, (origins m.1 (m.2 t)).2))

/-- Two independent gamete draws; taking `p = q` retains independence under selfing. -/
noncomputable def independentGametes {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind (fun x => q.map (fun y => (x, y)))

/-- The zygote transition conditional on the two gametes' fixed formations: the Kronecker product
`gameteTransition v d ⊗ₖ gameteTransition w d` of the two gametes' transition matrices. -/
noncomputable def zygoteTransition (v w : Formation) (d : ℝ) :
    Matrix (GameteState v × GameteState w) (GameteState v × GameteState w) ℝ :=
  gameteTransition v d ⊗ₖ gameteTransition w d

/-- The disagreement probability of two independent uniform draws from `k+1` origins. -/
noncomputable def uniformDisagreement (k : ℕ) : ℝ :=
  let u : Measure (Fin (k + 1)) := Measure.uniformOfFinset Finset.univ
  (u.prod u).real {s | s.1 ≠ s.2}

/-- Under the no-crossover-interference model, a diploid gamete of an autotetraploid parent
has a conditional parental-origin Markov law with the specified bivalent or quadrivalent
initial distribution and Kronecker transition matrices. `n` intervals give `n+1 ≥ 1` markers;
distances are finite, nonnegative real numbers and may vary by interval. Origin indices are
mapped to the parental homolog labels by `origins`. The formation prior is uniform on the
three bivalents and the quadrivalent. Zygotes combine independent meioses: the same product
law applies to distinct parents and to two independent draws from one parent under selfing.
The recombination fractions strictly increase, vanish at zero, and tend to the disagreement
probabilities of independent uniform draws from two and four origins.

Source: C. Zheng, R. R. Amadeu, P. R. Muñoz and J. B. Endelman,
"Haplotype reconstruction in connected tetraploid F1 populations", Genetics 219 (2021),
iyab106, parental-origin process and Table 1, https://doi.org/10.1093/genetics/iyab106,
PMCID PMC8633103. -/
public theorem_wanted parentalOrigin_markov (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ t, 0 ≤ d t) :
    (∀ (t : Fin n) (v : Formation) (a : HomologState v),
      (∀ b, 0 ≤ homologTransition v (d t) a b) ∧
        ∑ b, homologTransition v (d t) a b = 1) ∧
    (∃ q : (v : Formation) → PMF (GametePath n v),
      (∀ (v : Formation) (x : GametePath n v),
        0 ≤ pathWeight n d v x ∧ (q v x).toReal = pathWeight n d v x) ∧
      (∀ v, ∑ x, pathWeight n d v x = 1) ∧
      (∀ (v : Formation) (s : GameteState v),
        eventProb (q v) (fun x => x 0 = s) = initialWeight v s) ∧
      (∀ v, ConditionalMarkov n d v (q v)) ∧
      (∀ (v w : Formation) (x : GametePath n v) (y : GametePath n w),
        (independentGametes (q v) (q w) (x, y)).toReal =
          initialWeight v (x 0) * initialWeight w (y 0) *
            ∏ t : Fin n, zygoteTransition v w (d t)
              (x t.castSucc, y t.castSucc) (x t.succ, y t.succ)) ∧
      ∃ p : PMF (Meiosis n),
        (∀ (v : Formation) (x : GametePath n v), p ⟨v, x⟩ = (1 / 4) * q v x) ∧
        (∀ v, eventProb p (fun m => m.1 = v) = 1 / 4) ∧
        (∀ (m₁ m₂ : Meiosis n),
          independentGametes p p (m₁, m₂) = p m₁ * p m₂) ∧
        (∀ (Parent : Type*) (parent₁ parent₂ : Parent),
          (independentGametes p p).map
              (fun m => (parentalPath n parent₁ m.1, parentalPath n parent₂ m.2)) =
            independentGametes (p.map (parentalPath n parent₁))
              (p.map (parentalPath n parent₂)))) ∧
    StrictMonoOn haldane (Set.Ici 0) ∧
    StrictMonoOn quadrivalentRecombination (Set.Ici 0) ∧
    haldane 0 = 0 ∧ quadrivalentRecombination 0 = 0 ∧
    Tendsto haldane atTop (𝓝 (1 / 2)) ∧
    Tendsto quadrivalentRecombination atTop (𝓝 (3 / 4)) ∧
    uniformDisagreement 1 = 1 / 2 ∧ uniformDisagreement 3 = 3 / 4

end WantedExt.Biology.AutotetraploidGameteWanted

namespace WantedExt.Biology.PolyploidEmissionWanted

open WantedExt.Biology.AutotetraploidGameteWanted

/-- Four offspring alleles at marker `t`, from two phased tetraploid parents and two meioses.
The parent slots may contain the same phased genotype under selfing. -/
def tetraploidAlleles (n : ℕ) (t : Fin (n + 1))
    (G : Fin 2 → Fin 4 → Bool) (m : Meiosis n × Meiosis n) : Fin 4 → Bool :=
  let a := origins m.1.1 (m.1.2 t)
  let b := origins m.2.1 (m.2.2 t)
  ![G 0 a.1, G 0 a.2, G 1 b.1, G 1 b.2]

end WantedExt.Biology.PolyploidEmissionWanted
