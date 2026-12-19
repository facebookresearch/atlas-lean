/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.WitnessRankKernel

/-!
# Witness rank

The characterization of the witness rank of a finite class of measurable-kernel models of a
contextual decision process (`CSLibExt.Algorithms.Lean.MDP.WitnessRankKernel`) by bounded
factorizations, and the attainment of the rank and of its supremum over stages.
The hypotheses are a measurable context space, a finite nonempty action space with measurable
singletons, a positive horizon, contextual-decision-process true and class models, selected optimal
measurable policies, `0 < κ ≤ 1`, and `0 < β`.
The characterization holds for an arbitrary test class; Bellman domination is required only
for admissibility of the real-projected misfit matrix and attainment among witness matrices.

The private helpers `Cslib.Algorithms.Lean.MarkovDecision.WitnessRank.factorization_le`,
`Cslib.Algorithms.Lean.MarkovDecision.WitnessRank.minimum_rank`, and
`Cslib.Algorithms.Lean.MarkovDecision.WitnessRank.symmetric_misfit` establish exact-dimension
factorizations, minimum attainment, and finiteness and nonnegativity of symmetric-test misfits.

## Main results

* `Cslib.Algorithms.Lean.MarkovDecision.WitnessRank.witnessRank_characterization`:
  exact finite dimensions, infinite rank, conditional matrix attainment, and stage attainment.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford,
*Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements
 over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933;
https://arxiv.org/abs/1811.08540v3, Sections 2.1–2.2, Definition 3, Eqs. (2)–(4),
Assumption 2 and Definition 5.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.WitnessRank

open MeasureTheory ProbabilityTheory
open scoped Matrix

private theorem factorization_le {m n : Type*} (S : Set (Matrix m n ℝ)) (β : ℝ)
    (k : ℕ) :
    (⨅ B ∈ S, B.boundedFactorizationRank β) ≤ (k : ℕ∞) ↔
      ∃ U : Matrix m (Fin k) ℝ, ∃ V : Matrix n (Fin k) ℝ,
        U * Vᵀ ∈ S ∧ ∀ i j, ‖WithLp.toLp 2 (U i)‖ * ‖WithLp.toLp 2 (V j)‖ ≤ β := by
  classical
  constructor
  · intro hr
    obtain ⟨B, hB⟩ := iInf_lt_iff.mp (ENat.lt_natCast_add_one_iff.mpr hr)
    obtain ⟨hmem, hlt⟩ := iInf_lt_iff.mp hB
    obtain ⟨j, hj, U, V, heq, hUV⟩ :=
      Matrix.exists_of_boundedFactorizationRank_ne_top (ne_top_of_lt hlt)
    have hjk : j ≤ k := by
      exact_mod_cast ENat.lt_natCast_add_one_iff.mp (hj ▸ hlt)
    let e := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hjk)
    let U' : Matrix m (Fin k) ℝ := fun i => WithLp.ofLp (e (WithLp.toLp 2 (U i)))
    let V' : Matrix n (Fin k) ℝ := fun i => WithLp.ofLp (e (WithLp.toLp 2 (V i)))
    have hmul : U' * V'ᵀ = U * Vᵀ := by
      ext i l
      change (∑ t : Fin k, WithLp.ofLp (e (WithLp.toLp 2 (U i))) t *
        WithLp.ofLp (e (WithLp.toLp 2 (V l))) t) = ∑ t : Fin j, U i t * V l t
      simpa only [PiLp.inner_apply, Real.inner_apply] using
        e.inner_map_map (WithLp.toLp 2 (U i)) (WithLp.toLp 2 (V l))
    refine ⟨U', V', hmul.trans heq.symm ▸ hmem, fun i j => ?_⟩
    simpa only [U', V', WithLp.toLp_ofLp, e.norm_map] using hUV i j
  · rintro ⟨U, V, hmem, hUV⟩
    exact (iInf₂_le (U * Vᵀ) hmem).trans (Matrix.boundedFactorizationRank_le U V rfl hUV)

private theorem minimum_rank {m n : Type*} (S : Set (Matrix m n ℝ)) (β : ℝ)
    (hS : S.Nonempty) :
    ∃ B ∈ S, B.boundedFactorizationRank β = ⨅ C ∈ S, C.boundedFactorizationRank β := by
  have : Nonempty S := hS.to_subtype
  obtain ⟨B, hB⟩ := ENat.exists_eq_iInf (fun B : S => B.val.boundedFactorizationRank β)
  exact ⟨B, B.property, by simpa only [iInf_subtype] using hB⟩

private theorem symmetric_misfit {Z : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) (F : Set (Z → ℝ)) (hfin : F.Finite)
    (hsym : ∀ f ∈ F, -f ∈ F) (hne : F.Nonempty) :
    ∃ r : ℝ, 0 ≤ r ∧
      (⨆ f ∈ F, (((∫ z, f z ∂μ) - ∫ z, f z ∂ν : ℝ) : EReal)) = r := by
  classical
  have : Finite F := hfin.to_subtype
  have : Nonempty F := hne.to_subtype
  let d : (Z → ℝ) → ℝ := fun f => (∫ z, f z ∂μ) - ∫ z, f z ∂ν
  obtain ⟨f, hf⟩ := exists_eq_ciSup_of_finite (f := fun f : F => (d f.val : EReal))
  have heq : (⨆ f ∈ F, (d f : EReal)) = (d f.val : EReal) := by
    simpa only [iSup_subtype] using hf.symm
  refine ⟨d f.val, ?_, heq⟩
  have hneg : (d (-f.val) : EReal) ≤ ⨆ f ∈ F, (d f : EReal) :=
    le_iSup₂_of_le (-f.val) (hsym f.val f.property) le_rfl
  rw [heq, EReal.coe_le_coe_iff] at hneg
  dsimp [d] at hneg ⊢
  simp only [integral_neg] at hneg
  linarith

/-- **Bounded-factorization characterization of the measurable-kernel witness rank.** For a finite
model class on a general measurable context space, the stagewise rank is the least nonnegative
`β`-bounded-factorization dimension of a matrix between scaled average Bellman errors and witnessed
model misfits. Dimension zero is allowed, and the rank is infinite exactly when no admissible
bounded factorization exists. These characterizations hold for an arbitrary test class, assuming a
horizon $H > 0$, a scale $0 < \kappa \le 1$ and a bound $\beta > 0$; the horizon supremum is
attained at some stage. Bellman domination is needed only for the conditional claim that the
real-projected misfit matrix is admissible and that some admissible matrix attains the minimum,
including an infinite minimum.

Models share the measurable context space, the finite nonempty action space (with measurable
singletons) and the level map; their initial distributions may differ. Reward and transition kernels
are measurable probability kernels. The true model and every model in the class are measurable
contextual decision processes: levels are measurable, initial mass sits on level zero, transitions
from levels below the horizon `H` land on the next level, rewards lie in $[0, 1]$ almost surely, and
total reward is at most one almost surely under every measurable deterministic policy. Selected
policies are measurable and optimal at every context
in their own models. Optimal values are computed by finite-horizon dynamic programming,
independently of initial laws. Misfit chooses one test before averaging, uses true visitation,
and draws rewards and next contexts independently. Extended-real misfits retain an unbounded
supremum for arbitrary test classes (the empty class gives $\bot$, so not an integral probability
metric in general). Lean stage `h` is source stage $h + 1$, and terminal action values vanish
at level `H`.

The source's Definition 5 defines the witness rank at stage $h$ as the minimum of
$\operatorname{rank}(A, \beta)$ over the set $\mathcal{N}_{\kappa,h}$ of real square matrices $A$,
indexed by the model class, that lie entrywise between $\kappa$ times the average Bellman errors and
the witnessed model misfits; $\operatorname{rank}(A, \beta)$ is the smallest integer $k$ such that
$A = UV^\top$ with $k$-column matrices $U$ and $V$ whose rows satisfy
$\|u_i\|_2 \|v_j\|_2 \le \beta$. This theorem states that rank in extended-natural form, as the
$\mathbb{N}_\infty$ infimum of `Matrix.boundedFactorizationRank` over the admissible matrices, and
its attainment claim says the infimum is a minimum. The characterization for an arbitrary test
class, the explicit infinite-rank case and the absence of a realizability assumption are features of
this theorem, not of Definition 5.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford,
*Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements
 over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933;
https://arxiv.org/abs/1811.08540v3, Sections 2.1–2.2, Definition 3, Eqs. (2)–(4),
Assumption 2 and Definition 5. -/
public theorem witnessRank_characterization {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {H : ℕ} (hH : 0 < H) (level : X → Fin (H + 1))
    (Mstar : Model X A) (pol : Model X A → X → A)
    (𝓜 : Finset (Model X A)) (𝓕 : Set (X × A × ℝ × X → ℝ)) (κ β : ℝ)
    (hcdpStar : IsContextualDecisionProcess level Mstar)
    (hcdp : ∀ M ∈ 𝓜, IsContextualDecisionProcess level M)
    (hpol : ∀ M ∈ 𝓜, IsOptimalPolicy level M (pol M))
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 0 < β) :
    (∀ h : Fin H,
      (∀ k : ℕ, witnessRank level Mstar pol 𝓜 𝓕 κ β h ≤ (k : ℕ∞) ↔
        ∃ U V : Matrix 𝓜 (Fin k) ℝ,
          U * Vᵀ ∈ witnessMatrices level Mstar pol 𝓜 𝓕 κ h ∧
            ∀ M M' : 𝓜, ‖WithLp.toLp 2 (U M)‖ * ‖WithLp.toLp 2 (V M')‖ ≤ β) ∧
      (witnessRank level Mstar pol 𝓜 𝓕 κ β h = ⊤ ↔
        ¬ ∃ (k : ℕ) (U V : Matrix 𝓜 (Fin k) ℝ),
          U * Vᵀ ∈ witnessMatrices level Mstar pol 𝓜 𝓕 κ h ∧
            ∀ M M' : 𝓜, ‖WithLp.toLp 2 (U M)‖ * ‖WithLp.toLp 2 (V M')‖ ≤ β) ∧
      (IsBellmanDominated level Mstar pol 𝓜 𝓕 →
        (fun M M' : 𝓜 => (witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕).toReal) ∈
          witnessMatrices level Mstar pol 𝓜 𝓕 κ h ∧
        ∃ B ∈ witnessMatrices level Mstar pol 𝓜 𝓕 κ h,
          B.boundedFactorizationRank β = witnessRank level Mstar pol 𝓜 𝓕 κ β h)) ∧
    maxWitnessRank level Mstar pol 𝓜 𝓕 κ β =
      ⨆ h : Fin H, witnessRank level Mstar pol 𝓜 𝓕 κ β h ∧
    ∃ h : Fin H,
      maxWitnessRank level Mstar pol 𝓜 𝓕 κ β = witnessRank level Mstar pol 𝓜 𝓕 κ β h
    := by
  classical
  have _ := hcdpStar
  have _ := hcdp
  have _ := hpol
  have _ := hβ
  have hfinite (h : Fin H) (k : ℕ) :=
    factorization_le (witnessMatrices level Mstar pol 𝓜 𝓕 κ h) β k
  refine ⟨fun h => ⟨hfinite h, ?_, ?_⟩, rfl, ?_⟩
  · constructor
    · rintro htop ⟨k, U, V, hmem, hUV⟩
      have hk := (hfinite h k).mpr ⟨U, V, hmem, hUV⟩
      change witnessRank level Mstar pol 𝓜 𝓕 κ β h ≤ (k : ℕ∞) at hk
      rw [htop] at hk
      exact ENat.natCast_ne_top k (top_le_iff.mp hk)
    · intro hnone
      by_contra hn
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hn
      obtain ⟨U, V, hmem, hUV⟩ := (hfinite h k).mp (hk ▸ le_rfl)
      exact hnone ⟨k, U, V, hmem, hUV⟩
  · intro hdom
    have hmem : (fun M M' : 𝓜 =>
        (witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕).toReal) ∈
        witnessMatrices level Mstar pol 𝓜 𝓕 κ h := by
      intro M M'
      have hne : 𝓕.Nonempty := by
        by_contra hn
        have hempty := Set.not_nonempty_iff_eq_empty.mp hn
        have hd := hdom.2.2.2 h M M'
        simp only [witnessedMisfit, hempty, Set.mem_empty_iff_false, iSup_false,
          iSup_bot, le_bot_iff, EReal.coe_ne_bot] at hd
      obtain ⟨r, hr, heq⟩ := symmetric_misfit
        (witnessedLaw Mstar (pol M) (pol M') M' h)
        (witnessedLaw Mstar (pol M) (pol M') Mstar h) 𝓕 hdom.1 hdom.2.1 hne
      change witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕 = (r : EReal) at heq
      have hd := hdom.2.2.2 h M M'
      rw [heq, EReal.coe_le_coe_iff] at hd
      simp only [heq, EReal.toReal_coe]
      refine ⟨?_, le_rfl⟩
      calc
        κ * averageBellmanError level Mstar (pol M) (pol M') M' h ≤ κ * r :=
          mul_le_mul_of_nonneg_left hd hκ0.le
        _ ≤ r := by simpa using mul_le_mul_of_nonneg_right hκ1 hr
    exact ⟨hmem, minimum_rank _ β ⟨_, hmem⟩⟩
  · have : Nonempty (Fin H) := ⟨⟨0, hH⟩⟩
    obtain ⟨h, hh⟩ := exists_eq_ciSup_of_finite
      (f := fun h : Fin H => witnessRank level Mstar pol 𝓜 𝓕 κ β h)
    exact ⟨h, hh.symm⟩

end Cslib.Algorithms.Lean.MarkovDecision.WitnessRank

end
