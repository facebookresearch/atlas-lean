/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Uniform subsequential limits with prescribed phase

Rotation of a phase changes each point of the complex wave by the same distance. Thus a
strictly increasing sequence of indices realizing a limit on the angle circle also realizes
uniform convergence to the corresponding wave.
-/

public section

open Filter Set Metric Topology Real

namespace Complex

/-- **The unit complex wave with a prescribed initial phase.**
For real $t$ and $a$, the value of the wave with phase $a$ at $t$ is $e^{i(2\pi t+a)}$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6,
Exercise 11.6.10, p. 177. The phase-wave formula is given on the unit interval; its definition for
every real argument is derived here. -/
@[expose] noncomputable def phaseWave (a t : ℝ) : ℂ := Circle.exp (2 * π * t + a)

private theorem chord_shift (u v s : ℝ) :
    dist (Circle.exp (s + u) : ℂ) (Circle.exp (s + v) : ℂ) =
      dist (Circle.exp u : ℂ) (Circle.exp v : ℂ) := by
  simp only [Circle.exp_add, Circle.coe_mul, dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe,
    one_mul]

/-- **Distance between two phase waves is independent of the observation point.**
For all real $a,b,t$, the distance between $e^{i(2\pi t+a)}$ and $e^{i(2\pi t+b)}$ equals
$|e^{ia}-e^{ib}|$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6, Exercise 11.6.10, p. 177; the distance
identity used for uniform convergence is derived here. -/
theorem dist_phaseWave (a b t : ℝ) : dist (phaseWave a t) (phaseWave b t) =
    dist (Circle.exp a : ℂ) (Circle.exp b : ℂ) := chord_shift a b _

/-- **Uniform convergence to a prescribed phase for an irrational angular step.**
If $a/(2\pi)$ is irrational, then for every real $\gamma$ there are strictly increasing
natural numbers $n_k$ such that $t\mapsto e^{i(2\pi t+n_k a)}$ converges uniformly on the
real line to $t\mapsto e^{i(2\pi t+\gamma)}$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6,
Exercise 11.6.10 (posed as an exercise), p. 177, treats step one on the unit interval; the general
step and the whole-line conclusion are derived here. -/
theorem exists_uniform_phase_subsequence {a : ℝ} (ha : Irrational (a / (2 * π))) (γ : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k => phaseWave ((φ k : ℝ) * a)) (phaseWave γ) atTop := by
  have : Fact (0 < 2 * π) := ⟨mul_pos (by norm_num) pi_pos⟩
  let u : AddCircle (2 * π) := a
  let v : AddCircle (2 * π) := γ
  have hd : DenseRange (fun n : ℤ => n • u) := AddCircle.denseRange_zsmul_coe_iff.mpr ha
  have hcl : MapClusterPt v atTop (fun n : ℕ => n • u) :=
    ((mapClusterPt_atTop_nsmul_tfae v u).out 1 4).mpr (hd v)
  obtain ⟨φ, hφ, hlim⟩ := hcl.tendsto_subseq
  have hc := (AddCircle.homeomorphCircle'.continuous.tendsto v).comp hlim
  have hp : Tendsto (fun k => Circle.exp ((φ k : ℝ) * a)) atTop (𝓝 (Circle.exp γ)) := by
    simpa only [Function.comp_apply, u, v, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      AddCircle.homeomorphCircle'_apply_mk, Function.comp_def] using hc
  have coe_cont : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
  have hp' := (coe_cont.tendsto (Circle.exp γ)).comp hp
  refine ⟨φ, hφ, Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_)⟩
  filter_upwards [Metric.tendsto_nhds.mp hp' ε hε] with k hk t
  rw [dist_phaseWave, dist_comm]
  exact hk

/-- **Integer phases on the unit interval admit every phase as a uniform subsequential limit.**
The functions $f_n(t)=e^{i(2\pi t+n)}$ on $[0,1]$ have modulus one and form a uniformly
equicontinuous family. For every real $\gamma$, a subsequence converges uniformly on $[0,1]$
to $t\mapsto e^{i(2\pi t+\gamma)}$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6, Exercise 11.6.10, p. 177. The source
states uniform boundedness; the exact modulus one is derived here from its formula. -/
theorem phaseWave_unit_interval_subsequences :
    (∀ (n : ℕ) (t : Icc (0 : ℝ) 1), ‖phaseWave n t‖ = 1) ∧
    UniformEquicontinuous (fun (n : ℕ) (t : Icc (0 : ℝ) 1) => phaseWave n t) ∧
    ∀ γ : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformlyOn (fun k => phaseWave (φ k)) (phaseWave γ) atTop (Icc 0 1) := by
  refine ⟨fun _ _ => Circle.norm_coe _, ?_, ?_⟩
  · let g (t : Icc (0 : ℝ) 1) := (Circle.exp (2 * π * t) : ℂ)
    have hg : Continuous g := by unfold g; fun_prop
    have hu := CompactSpace.uniformContinuous_of_continuous hg
    refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuous_iff.mp hu ε hε
    refine ⟨δ, hδ, fun x y hxy n => ?_⟩
    simpa only [phaseWave, add_comm (2 * π * (x : ℝ)), add_comm (2 * π * (y : ℝ)), chord_shift]
      using (show dist (g x) (g y) < ε from hm hxy)
  · intro γ
    have hirr : Irrational (1 / (2 * π)) := by
      simpa only [one_div, Nat.cast_ofNat] using
        (irrational_pi.natCast_mul (m := 2) (by decide)).inv
    obtain ⟨φ, hφ, ht⟩ := exists_uniform_phase_subsequence hirr γ
    exact ⟨φ, hφ, by simpa only [mul_one] using ht.tendstoUniformlyOn (s := Icc 0 1)⟩

end Complex
