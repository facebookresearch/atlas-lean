/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.RewardStack

/-!
# The reward-stack model has the canonical law

In the reward-stack model `rewardStackLaw ν π n` of a stochastic `k`-armed bandit `ν` played by a
policy `π`, the history `(A_1, X_1, …, A_n, X_n)` has the canonical law `canonicalLaw ν π n`
(Lattimore and Szepesvári, Section 4.6 and Exercise 4.4). A policy whose kernels are point masses,
`π.kernel t = Kernel.deterministic (f t) _` for measurable maps `f t` from the histories of `t`
rounds to the arms, is the source's deterministic policy; the statement holds for every policy, as
the policy's kernel reads the history and not the stacks.

## Main statements

* `map_stack_shift`: under the law of the stacks, the first entry of arm `a`'s stack is
  independent of the stacks with that entry removed, and the latter have the law of the stacks.
* `map_history_unused_rewardStackLaw`: under the reward-stack model of horizon `n`, the history
  and the unused entries of the stacks, those after the `pullCount i h` entries of arm `i` already
  read, are independent, the history has the canonical law and the unused entries have the law of
  the stacks.
* `map_snd_rewardStackLaw`: the history of the reward-stack model has the canonical law.

## Proof outline

By induction on the horizon. At round `n + 1`, the policy's kernel reads the history only, so
the arm is drawn independently of the unused entries given the history; the reward is the first
unused entry of the chosen arm's stack, which is independent of the history, the arm and the
other unused entries, with the arm's reward law, by `map_stack_shift`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 4.6 (the reward-stack model) and Exercise 4.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ} (ν : StochasticBandit k) (π : Policy k)

private theorem measurable_first_stack_shift (a : Fin k) :
    Measurable (fun x : ℕ → Fin k → ℝ ↦
      (x 0 a, fun s i ↦ x (s + if a = i then 1 else 0) i)) := by
  fun_prop

private theorem measurable_snoc_stack_shift {n : ℕ} :
    Measurable (fun q : (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
      ((Fin.snoc q.1.1 (q.1.2, q.2 0 q.1.2) : History k (n + 1)),
        fun s i ↦ q.2 (s + if q.1.2 = i then 1 else 0) i)) :=
  ((History.measurable_snoc n).comp (measurable_fst.prodMk (measurable_stack_apply.comp
    (measurable_snd.prodMk (measurable_const.prodMk measurable_fst.snd))))).prodMk
    (.of_eval fun s ↦ .of_eval fun i ↦ measurable_stack_apply.comp (measurable_snd.prodMk
      (((Measurable.of_discrete (f := fun a : Fin k ↦ s + if a = i then 1 else 0)).comp
        measurable_fst.snd).prodMk measurable_const)))

/- Under the law of the stacks, the first entry of arm `a`'s stack is independent of the stacks
with that entry removed, which have the law of the stacks: the entry has the law `P_a` and the
shifted stacks the product law. -/
theorem map_stack_shift (a : Fin k) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).map
        (fun x : ℕ → Fin k → ℝ ↦ (x 0 a, fun s i ↦ x (s + if a = i then 1 else 0) i)) =
      (ν.law a).prod (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) := by
  have hpair := measurable_first_stack_shift a
  have hmem (s : ℕ) (i : Fin k) :
      (s + (if a = i then 1 else 0), i) ∈ ({(0, a)} : Set (ℕ × Fin k))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    rintro ⟨h, rfl⟩
    simp at h
  have hIndep : IndepFun (fun x : ℕ → Fin k → ℝ ↦ x 0 a)
      (fun x s i ↦ x (s + if a = i then 1 else 0) i)
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) :=
    (iIndepFun.indepFun_set {(0, a)} {(0, a)}ᶜ disjoint_compl_right (iIndepFun_stack ν)
      fun p ↦ by fun_prop).comp
        (φ := fun y : ({(0, a)} : Set (ℕ × Fin k)) → ℝ ↦ y ⟨(0, a), Set.mem_singleton _⟩)
        (ψ := fun (y : ({(0, a)}ᶜ : Set (ℕ × Fin k)) → ℝ) s i ↦
          y ⟨(s + if a = i then 1 else 0, i), hmem s i⟩)
        (measurable_pi_apply _) (by fun_prop)
  refine ((indepFun_iff_map_prod_eq_prod_map_map hpair.fst.aemeasurable
    hpair.snd.aemeasurable).1 hIndep).trans ?_
  rw [map_stack_apply ν 0 a]
  congr 1
  have hmu : (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) =
      (Measure.infinitePi fun p : ℕ × Fin k ↦ ν.law p.2).map
        (MeasurableEquiv.curry ℕ (Fin k) ℝ) := by
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_curry fun (_ : ℕ) (i : Fin k) ↦ ν.law i).symm
  have hinj : Function.Injective
      (fun q : ℕ × Fin k ↦ (q.1 + (if a = q.2 then 1 else 0), q.2)) := by
    rintro ⟨s, i⟩ ⟨s', i'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h, rfl⟩ := h
    simpa using h
  rw [hmu, Measure.map_map hpair.snd (MeasurableEquiv.measurable _)]
  conv_rhs => rw [← Measure.map_infinitePi_infinitePi_of_inj
    (P := fun p : ℕ × Fin k ↦ ν.law p.2) hinj,
    Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
  rfl

/- A composition-product with a kernel that reads only the second coordinate: if the second
coordinate `h` and a function `S` of both coordinates are independent with laws `ρ` and `Q`, then
the pair `(h, a)`, with `a` drawn from the kernel at `h`, is independent of `S`, with law
`ρ ⊗ₘ κ`. -/
private theorem map_compProd_prodMkLeft_eq_prod {X H A Y : Type*} [MeasurableSpace X]
    [MeasurableSpace H] [MeasurableSpace A] [MeasurableSpace Y] (μ : Measure (X × H))
    [IsProbabilityMeasure μ] (κ : Kernel H A) [IsMarkovKernel κ] {S : X × H → Y}
    (hS : Measurable S) (ρ : Measure H) [IsProbabilityMeasure ρ] (Q : Measure Y)
    [IsProbabilityMeasure Q] (h : μ.map (fun p ↦ (p.2, S p)) = ρ.prod Q) :
    (μ ⊗ₘ Kernel.prodMkLeft X κ).map (fun q ↦ ((q.1.2, q.2), S q.1)) = (ρ ⊗ₘ κ).prod Q := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have hF : Measurable (fun q : (X × H) × A ↦ ((q.1.2, q.2), S q.1)) := by fun_prop
  have hg : Measurable (fun h0 : H ↦ (κ h0) (Prod.mk h0 ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left hs
  have hind : Measurable (t.indicator (1 : Y → ENNReal)) := measurable_const.indicator ht
  rw [Measure.map_apply hF (hs.prod ht), Measure.compProd_apply (hF (hs.prod ht))]
  calc _ = ∫⁻ p, κ p.2 (Prod.mk p.2 ⁻¹' s) * t.indicator 1 (S p) ∂μ := lintegral_congr fun p ↦ by
        rw [Kernel.prodMkLeft_apply]
        by_cases hp : S p ∈ t <;> simp [Set.preimage, hp]
    _ = ∫⁻ z, κ z.1 (Prod.mk z.1 ⁻¹' s) * t.indicator 1 z.2 ∂(μ.map fun p ↦ (p.2, S p)) :=
        (lintegral_map ((hg.comp measurable_fst).mul (hind.comp measurable_snd))
          (measurable_snd.prodMk hS)).symm
    _ = _ := by
        rw [h, lintegral_prod_mul hg.aemeasurable hind.aemeasurable, ← Measure.compProd_apply hs,
          lintegral_indicator_one ht]

/- One round, from the unused stacks: if the history of `n` rounds with the chosen arm has law
`ρ` and is independent of stacks with the law of the stacks, then appending the arm and the first
entry of its stack, and removing that entry from the stacks, gives a history of `n + 1` rounds
with law the image of `ρ ⊗ₘ ν.rewardKernel n`, independent of the remaining stacks, which have
the law of the stacks. -/
private theorem map_snoc_stack_shift_prod (n : ℕ) (ρ : Measure (History k n × Fin k))
    [IsProbabilityMeasure ρ] :
    (ρ.prod (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law)).map
        (fun q ↦ ((Fin.snoc q.1.1 (q.1.2, q.2 0 q.1.2) : History k (n + 1)),
          fun s i ↦ q.2 (s + if q.1.2 = i then 1 else 0) i)) =
      ((ρ ⊗ₘ ν.rewardKernel n).map
          fun p ↦ (Fin.snoc p.1.1 (p.1.2, p.2) : History k (n + 1))).prod
        (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) := by
  refine (Measure.prod_eq fun T U hT hU ↦ ?_).symm
  have hsnoc := History.measurable_snoc (k := k) n
  rw [Measure.map_apply measurable_snoc_stack_shift (hT.prod hU),
    Measure.prod_apply (measurable_snoc_stack_shift (hT.prod hU)), Measure.map_apply hsnoc hT,
    Measure.compProd_apply (hsnoc hT),
    ← lintegral_mul_const _ (Kernel.measurable_kernel_prodMk_left (hsnoc hT))]
  refine lintegral_congr fun q ↦ ?_
  have hV : MeasurableSet {r | (Fin.snoc q.1 (q.2, r) : History k (n + 1)) ∈ T} :=
    (hsnoc.comp measurable_prodMk_left) hT
  have h := congrArg (· ({r | (Fin.snoc q.1 (q.2, r) : History k (n + 1)) ∈ T} ×ˢ U))
    (map_stack_shift ν q.2)
  rw [Measure.map_apply (measurable_first_stack_shift q.2) (hV.prod hU), Measure.prod_prod] at h
  exact h

private theorem measurable_history_unusedStack {n : ℕ} :
    Measurable (fun p : (ℕ → Fin k → ℝ) × History k n ↦
      (p.2, fun s i ↦ p.1 (s + pullCount i p.2) i)) :=
  measurable_snd.prodMk (.of_eval fun _ ↦ .of_eval fun i ↦ measurable_stack_apply.comp
    (measurable_fst.prodMk ((measurable_const.add
      ((measurable_pullCount i).comp measurable_snd)).prodMk measurable_const)))

/- **The unused rewards of the reward-stack model.** Fix a stochastic `k`-armed bandit
`ν = (P_1, …, P_k)`, a policy `π` and a horizon `n`. In the reward-stack model, after the `n`
rounds `(A_1, X_1, …, A_n, X_n)`, arm `i` has been pulled `T_i(n)` times, and its unused rewards
are the entries `X_{T_i(n)+1, i}, X_{T_i(n)+2, i}, …` of its stack. Then the history and the
unused rewards are independent, the history has the canonical law `ℙ_{ν,π}` and the unused
rewards have the law of the stacks, the product `⨂_{s ≥ 1} ⨂_{i=1}^k P_i`. In Lean, positions,
arms and rounds are counted from `0`: the unused stack of a stack `x` after a history `h` is
`fun s i ↦ x (s + pullCount i h) i`. -/
theorem map_history_unused_rewardStackLaw (n : ℕ) :
    (rewardStackLaw ν π n).map (fun p ↦ (p.2, fun s i ↦ p.1 (s + pullCount i p.2) i)) =
      (canonicalLaw ν π n).prod (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) := by
  induction n with
  | zero =>
    have hpc (i : Fin k) : pullCount i (default : History k 0) = 0 :=
      Nat.le_zero.1 (pullCount_le i _)
    rw [rewardStackLaw_zero, canonicalLaw_zero, Measure.dirac_prod,
      Measure.map_map measurable_history_unusedStack (by fun_prop)]
    simp only [Function.comp_def, hpc, add_zero]
  | succ n ih =>
    have hS : Measurable (fun p : (ℕ → Fin k → ℝ) × History k n ↦
        fun s i ↦ p.1 (s + pullCount i p.2) i) := measurable_snd.comp measurable_history_unusedStack
    have hT : Measurable (fun q : ((ℕ → Fin k → ℝ) × History k n) × Fin k ↦
        ((q.1.2, q.2), fun s i ↦ q.1.1 (s + pullCount i q.1.2) i)) :=
      (measurable_fst.snd.prodMk measurable_snd).prodMk (hS.comp measurable_fst)
    rw [rewardStackLaw_succ, Measure.map_map measurable_history_unusedStack (measurable_step n),
      canonicalLaw_succ, ← map_snoc_stack_shift_prod,
      ← map_compProd_prodMkLeft_eq_prod _ (π.kernel n) hS _ _ ih,
      Measure.map_map measurable_snoc_stack_shift hT]
    congr 1
    funext ⟨⟨x, h⟩, a⟩
    simp only [Function.comp_apply, pullCount_snoc, zero_add, add_right_comm, ← add_assoc]

/-- **Equality in law of the reward-stack and canonical bandit models** (Lattimore and
Szepesvári, Section 4.6 and Exercise 4.4). Fix a stochastic `k`-armed bandit
`ν = (P_1, …, P_k)`, a policy `π` and a horizon `n`. In the reward-stack model, where the rewards
of each arm are read in turn from a stack of independent rewards with the arm's law drawn before
the first round, the history `(A_1, X_1, …, A_n, X_n)` has the canonical law `ℙ_{ν,π}`. This
holds in particular for a deterministic policy, whose kernels are point masses
`π.kernel t = Kernel.deterministic (f t) _` at measurable functions `f t` of the history, the
source's model. -/
theorem map_snd_rewardStackLaw (n : ℕ) :
    (rewardStackLaw ν π n).map Prod.snd = canonicalLaw ν π n := by
  have h : Prod.snd = Prod.fst ∘ (fun p : (ℕ → Fin k → ℝ) × History k n ↦
      (p.2, fun s i ↦ p.1 (s + pullCount i p.2) i)) := rfl
  rw [h, ← Measure.map_map measurable_fst measurable_history_unusedStack,
    map_history_unused_rewardStackLaw]
  exact MeasureTheory.measurePreserving_fst.map_eq

end Cslib.MachineLearning.Bandit
