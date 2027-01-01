/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Set.Density
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Dynamics.Ergodic.BernoulliShiftTwoSided
import MathlibExt.Dynamics.Ergodic.OrbitFrequency
import MathlibExt.Dynamics.Ergodic.PairedReturns

/-!
# Shifted restricted sumsets in sets of positive density

Code the set as a point of the two-sided shift. Paired returns give a fixed offset and
a limiting sequence whose marked positions can be matched on arbitrarily long prefixes.
Each new summand matches all the previously selected positions at once.
-/

open Set Filter MeasureTheory Topology
open MathlibExt.Dynamics.Ergodic BernoulliShift

namespace MathlibExt.Combinatorics

private theorem select_summands {A J : Set ℕ} (t : ℕ)
    (h : ∀ N : ℕ, ∃ n ≥ N, n ∈ A ∧ n + t ∈ J ∧ ∀ j ≤ N, j ∈ J → n + j ∈ A) :
    ∃ B ⊆ A, B.Infinite ∧ ∀ b ∈ B, ∀ c ∈ B, b ≠ c → b + c + t ∈ A := by
  choose f hf ha hj hstep using h
  let u : ℕ → ℕ := Nat.rec (f 0) (fun _ z => f (z + t + 1))
  have hu (i : ℕ) : u (i + 1) = f (u i + t + 1) := rfl
  have hs : StrictMono u := strictMono_nat_of_lt_succ fun i => by
    rw [hu]
    exact lt_of_lt_of_le (by omega) (hf (u i + t + 1))
  have hm (i : ℕ) : u i ∈ A ∧ u i + t ∈ J := by
    cases i with
    | zero => exact ⟨ha _, hj _⟩
    | succ i => rw [hu]; exact ⟨ha _, hj _⟩
  have hp (i j : ℕ) (hij : i < j) : u i + u j + t ∈ A := by
    obtain _ | j := j
    · omega
    have hle := hs.monotone (Nat.le_of_lt_succ hij)
    rw [hu, add_comm (u i), add_assoc]
    exact hstep _ _ (by omega) (hm i).2
  refine ⟨range u, range_subset_iff.2 fun i => (hm i).1,
    infinite_range_of_injective hs.injective, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  rcases lt_or_gt_of_ne (fun e => hne (congrArg u e)) with hij | hji
  · exact hp i j hij
  · rw [add_comm (u i)]
    exact hp j i hji

private theorem average_marks {X : Type*} {T : X → X} {s : X} {A : Set ℕ} {E : Set X}
    (h : ∀ n : ℕ, T^[n] s ∈ E ↔ n ∈ A) (N : ℕ) :
    birkhoffAverage ℝ T (E.indicator 1) N s = A.partialDensity univ N := by
  classical
  have he : A ∩ Iio N = ↑((Finset.range N).filter (· ∈ A)) := by
    ext i
    simp [and_comm]
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, indicator_apply, Pi.one_apply, h,
    Finset.sum_boole, partialDensity, inter_univ, univ_inter, he, ncard_coe_finset, ncard_Iio_nat,
    div_eq_inv_mul]

/-- **Restricted sums with a nonnegative shift.** If a set of natural numbers has positive upper
natural density, it contains an infinite subset whose sums of distinct pairs all belong to the
original set after adding one fixed natural number. -/
public theorem exists_restricted_sumset_shift {A : Set ℕ} (ha : 0 < A.upperDensity) :
    ∃ B ⊆ A, B.Infinite ∧ ∃ t : ℕ, ∀ b ∈ B, ∀ c ∈ B, b ≠ c → b + c + t ∈ A := by
  classical
  let T : (ℤ → Bool) ≃ₜ (ℤ → Bool) :=
    { toEquiv := twoSidedShiftEquiv.toEquiv
      continuous_toFun := SymbolicDynamics.FullShift.continuous_shift 1
      continuous_invFun := SymbolicDynamics.FullShift.continuous_shift (-1) }
  let s (j : ℤ) := decide (0 ≤ j ∧ j.toNat ∈ A)
  let E : Set (ℤ → Bool) := {x | x 0 = true}
  have he : IsClopen E := (isClopen_discrete {true}).preimage (continuous_apply 0)
  have hmark (n : ℕ) : T^[n] s ∈ E ↔ n ∈ A := by
    change twoSidedShift^[n] s 0 = true ↔ _
    simp [twoSidedShift_iterate_apply, s]
  obtain ⟨c, hc, hd⟩ := exists_between ha
  let g := BoundedContinuousFunction.indicator E he
  have hf : ∃ᶠ n in atTop, c ≤ birkhoffAverage ℝ T g (n + 1) s := by
    change ∃ᶠ n in atTop, c ≤ birkhoffAverage ℝ T (E.indicator 1) (n + 1) s
    simp only [average_marks hmark]
    rw [upperDensity, ← limsup_nat_add _ 1] at hd
    exact (frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop (x := (0 : ℝ))
      (fun n => by unfold partialDensity; positivity)) hd).mono fun _ h => h.le
  obtain ⟨μ, hμ, ht, hi, hs⟩ := exists_ergodic_of_frequently_le_birkhoffAverage T.continuous g hf
  have hp : 0 < μ.real E := by
    rw [← integral_indicator_one he.isOpen.measurableSet]
    exact hc.trans_le hi
  obtain ⟨y, hy, t, hret⟩ := exists_paired_returns (T := T) ht hs he.isOpen.measurableSet hp
  let J : Set ℕ := {j | y j = true}
  suffices h : ∀ N : ℕ, ∃ n ≥ N, n ∈ A ∧ n + t ∈ J ∧ ∀ j ≤ N, j ∈ J → n + j ∈ A by
    obtain ⟨B, hb, hi, hsum⟩ := select_summands t h
    exact ⟨B, hb, hi, t, hsum⟩
  intro N
  let U := ⋂ j ≤ N, T^[j] ⁻¹' {z | z 0 = y (j : ℤ)}
  have hu : U ∈ 𝓝 y := by
    apply (biInter_mem (finite_Iic N)).2
    intro j _
    apply ((T.continuous.iterate j).continuousAt).preimage_mem_nhds
    have h0 : Continuous (fun z : ℤ → Bool => z 0) := continuous_apply _
    have ho : IsOpen {z : ℤ → Bool | z 0 = y (j : ℤ)} :=
      (isOpen_discrete {y (j : ℤ)}).preimage h0
    apply ho.mem_nhds
    change twoSidedShift^[j] y 0 = y (j : ℤ)
    simp [twoSidedShift_iterate_apply]
  obtain ⟨n, hn, hu', ht'⟩ := frequently_atTop.1 (hret U hu) N
  have hstep (j) (hj : j ≤ N) (hm : j ∈ J) : n + j ∈ A := by
    rw [← hmark, add_comm, Function.iterate_add_apply]
    exact (show T^[j] (T^[n] s) 0 = y (j : ℤ) from mem_iInter₂.1 hu' j hj).trans hm
  have hj : 0 ∈ J := by simpa [J, E] using hy
  refine ⟨n, hn, by simpa using hstep 0 (Nat.zero_le N) hj, ?_, hstep⟩
  change twoSidedShift^[n + t] y 0 = true at ht'
  rw [twoSidedShift_iterate_apply, zero_add] at ht'
  exact ht'

namespace DensityRestrictedSumsetShiftErdosProblem656Wanted

@[expose] public section

/-!
Source: T. F. Bloom, Erdős Problems, Problem #656, https://www.erdosproblems.com/656 (status
PROVED). UnsolvedMath record UM-30006971 (`EP-656`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Positive upper density is `0 < A.upperDensity`, with MathlibExt's `Set.upperDensity` (the limsup
of `|A ∩ [0, N)| / N`; whether `0 ∈ ℕ` does not matter); the shift `t` is an integer, and each `b₁ +
b₂ + t` is required to be an element of `A`.
-/

/-- **Erdős Problem 656 (shifted restricted sumsets in dense sets).** The statement that for every
set $A$ of natural numbers with positive upper density, that is, with
$\limsup_{N \to \infty} |A \cap \{0, \dots, N - 1\}| / N > 0$, there are an infinite set
$B \subseteq A$ and an integer $t$ such that $b_1 + b_2 + t \in A$ for all distinct
$b_1, b_2 \in B$. -/
def restrictedSumsetShiftInDenseSet : Prop :=
  ∀ A : Set ℕ, 0 < A.upperDensity →
    ∃ B ⊆ A, B.Infinite ∧ ∃ t : ℤ, ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
      ∃ a ∈ A, (a : ℤ) = b₁ + b₂ + t

/--
**Erdős Problem 656, as a statement to prove.**
The statement that for every set $A$ of natural numbers with positive upper density, that is, with
$\limsup_{N \to \infty} |A \cap \{0, \dots, N - 1\}| / N > 0$, there are an infinite set
$B \subseteq A$ and an integer $t$ such that $b_1 + b_2 + t \in A$ for all distinct
$b_1, b_2 \in B$.

This is the theorem of Kra, Moreira, Richter and Robertson.

As of 7 December 2026, `restrictedSumsetShiftInDenseSet_holds` is proved in B. Kra, J. Moreira, F.
K. Richter and D. Robertson, A proof of Erdős's B + B + t conjecture, Commun. Amer. Math. Soc. 4
(2024), 480–494, Theorem 1.2(i) (not read; unverified); not proved here.

Source: T. F.
Bloom, Erdős Problems, Problem #656, https://www.erdosproblems.com/656 (status PROVED); resolution:
B. Kra, J. Moreira, F. K. Richter and D. Robertson, A proof of Erdős's B + B + t conjecture, Commun.
Am. Math. Soc. (2024), 480-494, arXiv:2206.12377, abstract: every set A of natural numbers with
positive upper density can be shifted to contain the restricted sumset {b₁ + b₂ : b₁, b₂ ∈ B, b₁ ≠
b₂} for some infinite set B ⊂ A, https://arxiv.org/abs/2206.12377.
-/
theorem restrictedSumsetShiftInDenseSet_holds : restrictedSumsetShiftInDenseSet := by
  intro A ha
  obtain ⟨B, hb, hi, t, h⟩ := exists_restricted_sumset_shift ha
  exact ⟨B, hb, hi, t, fun b h₁ c h₂ hne => ⟨_, h b h₁ c h₂ hne, by push_cast; rfl⟩⟩

end

end DensityRestrictedSumsetShiftErdosProblem656Wanted

end MathlibExt.Combinatorics
