/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.ComputableMetricSpace
public import Mathlib.Computability.Partrec
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace WantedExt.TheoryOfComputation.AlmostComputabilityWanted

open MeasureTheory
open CSLibExt.Computability.ComputableMetricSpace

/-- **Almost computability on Polish spaces.** The first class consists of the Borel
maps $f:S\to T$ for which there is a Borel set $D$ with $\mu(D)=1$ and a single
algorithm which, given a basic ball $B$ in $T$, enumerates basic balls in $S$ whose
union $U_B$ satisfies $f^{-1}(B)\cap D=U_B\cap D$. The companion class of
$\mu$-almost continuous maps consists of the Borel maps continuous on some Borel
set of measure one, with its subspace topology. The two domains need not agree,
and the enumeration algorithm is not given a domain as input.

Completeness and the effective dense sequences restrict $S$ and $T$ to computable
Polish presentations. Their measurable structures are Borel, and $\mu$ is a
probability measure, not assumed computable.

Source: N. L. Ackerman, C. E. Freer, and D. M. Roy, “On the Computability of
Conditional Probability,” *Journal of the ACM* 66(3), Article 23 (2019),
doi:10.1145/3321699. -/
def_wanted almostComputability
    {S T : Type*} [_metricS : MetricSpace S] [_metricT : MetricSpace T]
    [_completeS : CompleteSpace S] [_completeT : CompleteSpace T]
    [_measS : MeasurableSpace S] [_borelS : BorelSpace S]
    [_measT : MeasurableSpace T] [_borelT : BorelSpace T]
    (s : ℕ → S) (t : ℕ → T)
    (_effectiveS : IsEffectiveDenseSequence s) (_effectiveT : IsEffectiveDenseSequence t)
    (μ : Measure S) [_prob : IsProbabilityMeasure μ] :
    let maps := {f : S → T // Measurable f}
    let radius := fun b : ℕ × ℕ × ℕ =>
      ((b.2.1 : ℝ) + 1) / ((b.2.2 : ℝ) + 1)
    let onFull := fun P : Set S → Prop =>
      ∃ D : Set S, MeasurableSet D ∧ μ D = 1 ∧ P D
    {C : Set maps × Set maps //
      ∀ f : maps,
        (f ∈ C.1 ↔ onFull (fun D =>
          ∃ e : (ℕ × ℕ × ℕ) × ℕ → Option (ℕ × ℕ × ℕ),
            Computable e ∧
            ∀ (b : ℕ × ℕ × ℕ) (x : S), x ∈ D →
              (f.1 x ∈ Metric.ball (t b.1) (radius b) ↔
                ∃ (n : ℕ) (a : ℕ × ℕ × ℕ),
                  e (b, n) = some a ∧ x ∈ Metric.ball (s a.1) (radius a)))) ∧
        (f ∈ C.2 ↔ onFull (fun D => ContinuousOn f.1 D))}

end WantedExt.TheoryOfComputation.AlmostComputabilityWanted
