/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ToricSteadyStates
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Domains.Biology.Dynamics.ElementaryModes
public import Mathlib.Basic.Sign.Defs
import Domains.Biology.Dynamics.FluxTopes

/-!
# Sign criterion for multistationarity of networks with toric steady states

For a finite mass-action network with a common Condition 3.1 partition at all positive rates,
let the integer matrix `A` have independent rows and kernel spanned by within-block complex
differences. If the nonnegative flux cone lies in no coordinate hyperplane and the integer matrix
`Z` has at least one column, some positive rates admit two distinct positive steady states whose
difference lies in `ker Zᵀ` exactly when `im Aᵀ` and `ker Zᵀ` contain nonzero vectors with
identical coordinate signs.

## References

* [M. Pérez Millán, A. Dickenstein, A. Shiu and C. Conradi, *Chemical Reaction Systems with
  Toric Steady States* (arXiv:1102.1590v2, §5, Proposition 5.2, Theorem 5.5,
  equations (5.8)–(5.11))][perezMillan2012toric]
-/

@[expose] public section

namespace WantedExt.Biology.SignCriterionToricSteadyStatesWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.ToricSteadyStatesWanted

/-- Complex-pair rates obtained by summing the rates of the network's reactions with those
endpoints; absent reactions have rate zero. -/
noncomputable def complexPairRates {s r m : ℕ} (G : ReactionNetwork (Fin s) (Fin r))
    (y : Fin m → Fin s → ℕ) (k : Fin r → ℝ) : Fin m → Fin m → ℝ := by
  classical
  exact fun c c' => ∑ j, if G.src j = y c ∧ G.prod j = y c' then k j else 0

/-- The stoichiometric matrix, with reaction displacement vectors as columns. -/
def stoichiometricMatrix {s r : ℕ} (G : ReactionNetwork (Fin s) (Fin r)) :
    Matrix (Fin s) (Fin r) ℝ :=
  fun i j => (G.prod j i : ℝ) - G.src j i

/-- Positive rates `k` and two distinct positive steady states `x₁ ≠ x₂` of the mass-action
system with rates `k`, with `x₁ - x₂ ∈ ker Zᵀ`. -/
def IsMultistationarityWitness {s r q : ℕ} (G : ReactionNetwork (Fin s) (Fin r))
    (Z : Matrix (Fin s) (Fin q) ℤ) (k : Fin r → ℝ) (x₁ x₂ : Fin s → ℝ) : Prop :=
  (∀ j, 0 < k j) ∧ (∀ i, 0 < x₁ i) ∧ (∀ i, 0 < x₂ i) ∧ x₁ ≠ x₂ ∧
    G.massActionField k x₁ = 0 ∧ G.massActionField k x₂ = 0 ∧
    x₁ - x₂ ∈ (Matrix.mulVecLin (fun j i => (Z i j : ℝ))).ker

/-- Nonzero vectors in `im Aᵀ` and `ker Zᵀ` with equal coordinate signs, including zeros. -/
def IsSignWitness {s w q : ℕ} (A : Matrix (Fin w) (Fin s) ℤ)
    (Z : Matrix (Fin s) (Fin q) ℤ) (α σ : Fin s → ℝ) : Prop :=
  α ≠ 0 ∧ σ ≠ 0 ∧ α ∈ (Matrix.mulVecLin (fun i j => (A j i : ℝ))).range ∧
    σ ∈ (Matrix.mulVecLin (fun j i => (Z i j : ℝ))).ker ∧
    ∀ i, SignType.sign (α i) = SignType.sign (σ i)

/-- The first concentration vector: `x₁ᵢ = σᵢ / (e^{αᵢ} - 1)` where `αᵢ ≠ 0`, and `x₁ᵢ = aᵢ`
where `αᵢ = 0`. -/
noncomputable def firstState {s : ℕ} (α σ a : Fin s → ℝ) : Fin s → ℝ :=
  fun i => if α i = 0 then a i else σ i / (Real.exp (α i) - 1)

open Domains.Biology.Dynamics.ToricSteadyStates

variable {s r m d w q : ℕ} {G : ReactionNetwork (Fin s) (Fin r)}
  {y : Fin m → Fin s → ℕ} {part : Fin m → Fin d} {A : Matrix (Fin w) (Fin s) ℤ}
  {Z : Matrix (Fin s) (Fin q) ℤ}

private theorem pair_field (hy : Function.Injective y) (hcomplexes : Set.range y = G.complexes)
    (k : Fin r → ℝ) (x : Fin s → ℝ) :
    massActionField y (complexPairRates G y k) x = G.massActionField k x := by
  classical
  funext i
  simp only [massActionField, complexPairRates, ReactionNetwork.massActionField, Finset.sum_mul]
  conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨p, hp⟩ : G.src j ∈ Set.range y := hcomplexes.symm ▸ Or.inl ⟨j, rfl⟩
  obtain ⟨t, ht⟩ : G.prod j ∈ Set.range y := hcomplexes.symm ▸ Or.inr ⟨j, rfl⟩
  rw [← hp, ← ht]
  simp [hy.eq_iff, ite_and, ite_mul]

private theorem parameter_iff_log_mem {x₁ x₂ : Fin s → ℝ} (h₁ : ∀ i, 0 < x₁ i)
    (h₂ : ∀ i, 0 < x₂ i) :
    (∃ t : Fin w → ℝ, (∀ j, 0 < t j) ∧ x₂ = fun i => x₁ i * ∏ j, t j ^ A j i) ↔
      (fun i => Real.log (x₂ i) - Real.log (x₁ i)) ∈
        (Matrix.mulVecLin (fun i j => (A j i : ℝ))).range := by
  have logs (t : Fin w → ℝ) (ht : ∀ j, 0 < t j) (i : Fin s) :
      Real.log (x₁ i * ∏ j, t j ^ A j i) - Real.log (x₁ i) =
        ∑ j, (A j i : ℝ) * Real.log (t j) := by
    have hp (j : Fin w) := zpow_pos (ht j) (A j i)
    rw [Real.log_mul (h₁ i).ne' (Finset.prod_pos fun j _ => hp j).ne', add_sub_cancel_left,
      Real.log_prod fun j _ => (hp j).ne']
    simp only [Real.log_zpow]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨fun j => Real.log (t j), funext fun i => (logs t ht i).symm⟩
  · rintro ⟨u, hu⟩
    refine ⟨fun j => Real.exp (u j), fun j => Real.exp_pos _, funext fun i => ?_⟩
    apply Real.log_injOn_pos (h₂ i) (mul_pos (h₁ i) (Finset.prod_pos fun j _ =>
      zpow_pos (Real.exp_pos _) _))
    apply (sub_left_inj (a := Real.log (x₁ i))).mp
    rw [logs _ (fun _ => Real.exp_pos _)]
    simp only [Real.log_exp]
    exact (congrFun hu i).symm

private def HasLogCriterion (G : ReactionNetwork (Fin s) (Fin r))
    (A : Matrix (Fin w) (Fin s) ℤ) : Prop :=
  ∀ {k x₁ x₂}, (∀ j, 0 < k j) → (∀ i, 0 < x₁ i) → (∀ i, 0 < x₂ i) →
    G.massActionField k x₁ = 0 → (G.massActionField k x₂ = 0 ↔
      (fun i => Real.log (x₂ i) - Real.log (x₁ i)) ∈
        (Matrix.mulVecLin (fun i j => (A j i : ℝ))).range)

private theorem hasLogCriterion (hy : Function.Injective y) (hcomplexes : Set.range y = G.complexes)
    (h31 : ∀ k : Fin r → ℝ, (∀ j, 0 < k j) →
      ∃ b : Module.Basis (Fin d) ℝ (LinearMap.ker (sigmaMap y (complexPairRates G y k))),
        Condition31 y (complexPairRates G y k) b part)
    (hA : LinearIndependent ℝ fun j i => (A j i : ℝ))
    (hker : ∀ v : Fin s → ℝ, (∀ j, ∑ i, (A j i : ℝ) * v i = 0) ↔
      v ∈ Submodule.span ℝ {u | ∃ c c', part c = part c' ∧
        u = fun i => (y c' i : ℝ) - y c i}) : HasLogCriterion G A := by
  classical
  intro k x₁ x₂ hk h₁ h₂ hs
  obtain ⟨b, hb⟩ := h31 k hk
  have hκ (c c' : Fin m) : 0 ≤ complexPairRates G y k c c' :=
    Finset.sum_nonneg fun j _ => ite_nonneg (hk j).le le_rfl
  rw [← pair_field hy hcomplexes] at hs ⊢
  obtain ⟨h34, h36⟩ := (exists_pos_steadyState_iff y hκ b part hb).mp ⟨x₁, h₁, hs⟩
  have hparam := (pos_solutions_eq_monomial_image y hκ b part hb h34 h36 A hA hker h₁ hs).1 x₂ h₂
  rw [massActionField_eq_sigmaMap, ← LinearMap.mem_ker, ← solvesBinomials_iff_mem_ker y b hb,
    hparam, parameter_iff_log_mem h₁ h₂]

private theorem exists_pos_flux (hflux : ∀ j : Fin r,
    ∃ v ∈ ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ, v j ≠ 0) :
    ∃ v ∈ ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ, ∀ j, 0 < v j := by
  cases r with
  | zero => exact ⟨0, Submodule.zero_mem _, fun j => Fin.elim0 j⟩
  | succ r =>
    have hc : Domains.Biology.Dynamics.FluxTopes.IsConsistent
        (stoichiometricMatrix G) Set.univ := by
      intro i
      obtain ⟨v, hv, hi⟩ := hflux i
      exact ⟨⟨v, hv, (hv.2 i (Set.mem_univ i)).lt_of_ne hi.symm⟩, fun hn => (hn trivial).elim⟩
    obtain ⟨v, hv, _, hn⟩ := (hc.full_support.1 0).1
    exact ⟨v, hv, fun i => (hv.2 i (Set.mem_univ i)).lt_of_ne (hn i).symm⟩

private theorem field_eq_mulVec (k : Fin r → ℝ) (x : Fin s → ℝ) :
    G.massActionField k x = (stoichiometricMatrix G).mulVec
      (fun j => k j * ∏ i, x i ^ G.src j i) := by
  funext i
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem signWitness_of_states (H : HasLogCriterion G A) {k x₁ x₂}
    (h : IsMultistationarityWitness G Z k x₁ x₂) :
    IsSignWitness A Z (fun i => Real.log (x₂ i) - Real.log (x₁ i)) (x₂ - x₁) := by
  obtain ⟨hk, h₁, h₂, hne, hs₁, hs₂, hZ⟩ := h
  refine ⟨?_, sub_ne_zero.mpr hne.symm, (H hk h₁ h₂ hs₁).mp hs₂, ?_, fun i => ?_⟩
  · intro he
    exact hne (funext fun i => Real.log_injOn_pos (h₁ i) (h₂ i)
      (sub_eq_zero.mp (congrFun he i)).symm)
  · simpa only [neg_sub] using Submodule.neg_mem _ hZ
  · simp only [Pi.sub_apply, sign_apply, sub_pos, sub_neg, Real.log_lt_log_iff (h₁ i) (h₂ i),
      Real.log_lt_log_iff (h₂ i) (h₁ i)]

private theorem firstState_coordinate {α σ a : Fin s → ℝ} (i : Fin s)
    (hs : SignType.sign (α i) = SignType.sign (σ i)) (ha : α i = 0 → 0 < a i) :
    0 < firstState α σ a i ∧
      firstState α σ a i * Real.exp (α i) - firstState α σ a i = σ i := by
  by_cases hz : α i = 0
  · have hσ : σ i = 0 := sign_eq_zero_iff.mp (by simpa [hz] using hs.symm)
    simp [firstState, hz, hσ, ha hz]
  · have hden : Real.exp (α i) - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
    rw [firstState, ite_eq_right hz]
    constructor
    · rcases lt_or_gt_of_ne hz with hn | hp
      · exact div_pos_of_neg_of_neg (sign_eq_neg_one_iff.mp (hs.symm.trans (sign_neg hn)))
          (sub_neg.mpr (Real.exp_lt_one_iff.mpr hn))
      · exact div_pos (sign_eq_one_iff.mp (hs.symm.trans (sign_pos hp)))
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr hp))
    · rw [← mul_sub_one, div_mul_cancel₀ _ hden]

private theorem states_of_flux (H : HasLogCriterion G A) {α σ : Fin s → ℝ}
    (h : IsSignWitness A Z α σ) (a : Fin s → ℝ) (ha : ∀ i, α i = 0 → 0 < a i)
    {v : Fin r → ℝ} (hv : (stoichiometricMatrix G).mulVec v = 0) (hp : ∀ j, 0 < v j) :
    let x₁ := firstState α σ a
    let x₂ := fun i => x₁ i * Real.exp (α i)
    let k := fun j => v j / ∏ i, x₁ i ^ G.src j i
    IsMultistationarityWitness G Z k x₁ x₂ ∧ x₂ - x₁ = σ ∧
      ∀ i, α i = 0 → x₁ i = a i ∧ x₂ i = a i := by
  intro x₁ x₂ k
  obtain ⟨_, hσ, hA, hZ, hsign⟩ := h
  have hc i := firstState_coordinate i (hsign i) (ha i)
  have h₁ (i) : 0 < x₁ i := (hc i).1
  have h₂ (i) : 0 < x₂ i := mul_pos (h₁ i) (Real.exp_pos _)
  have hdiff : x₂ - x₁ = σ := funext fun i => (hc i).2
  have hm (j) : 0 < ∏ i, x₁ i ^ G.src j i := Finset.prod_pos fun i _ => pow_pos (h₁ i) _
  have hk (j) : 0 < k j := div_pos (hp j) (hm j)
  have hrate : (fun j => k j * ∏ i, x₁ i ^ G.src j i) = v :=
    funext fun j => div_mul_cancel₀ _ (hm j).ne'
  have hs₁ : G.massActionField k x₁ = 0 := by rwa [field_eq_mulVec, hrate]
  have hlog : (fun i => Real.log (x₂ i) - Real.log (x₁ i)) = α := by
    funext i
    simp [x₂, Real.log_mul (h₁ i).ne' (Real.exp_pos _).ne']
  refine ⟨⟨hk, h₁, h₂, fun he => hσ (hdiff ▸ sub_eq_zero.mpr he.symm), hs₁,
    (H hk h₁ h₂ hs₁).mpr (hlog ▸ hA), ?_⟩, hdiff, fun i hi => ?_⟩
  · rw [← neg_sub, hdiff]
    exact Submodule.neg_mem _ hZ
  · simp [x₁, x₂, firstState, hi]

private theorem recover_states {x₁ x₂ : Fin s → ℝ} (h₁ : ∀ i, 0 < x₁ i)
    (h₂ : ∀ i, 0 < x₂ i) :
    let α := fun i => Real.log (x₂ i) - Real.log (x₁ i)
    x₁ = firstState α (x₂ - x₁) x₁ ∧ x₂ = fun i => x₁ i * Real.exp (α i) := by
  intro α
  have he i : x₁ i * Real.exp (α i) = x₂ i := by
    rw [Real.exp_sub, Real.exp_log (h₂ i), Real.exp_log (h₁ i), mul_comm,
      div_mul_cancel₀ _ (h₁ i).ne']
  refine ⟨funext fun i => ?_, funext fun i => (he i).symm⟩
  by_cases hz : α i = 0
  · simp [firstState, hz]
  · rw [firstState, ite_eq_right hz, eq_div_iff (sub_ne_zero.mpr (by simpa using hz)),
      mul_sub_one, he, Pi.sub_apply]

/-- **Sign criterion for multistationarity with toric steady states.** For a finite mass-action
network, a single partition of its complexes satisfies Condition 3.1 for every positive rate
vector. The integer matrix `A` has independent rows and kernel spanned by the within-block
complex differences, as in the monomial parametrization theorem. Let `Z` be any integer matrix
with a positive number of columns, as required in the source. If the nonnegative flux cone is
not contained in any coordinate hyperplane, some positive rates have two distinct positive
steady states compatible with `ker Zᵀ` exactly when `im Aᵀ` and `ker Zᵀ` contain nonzero vectors
with identical coordinate signs. Zero coordinates are allowed.

For every matrix `M` generating the flux cone by nonnegative combinations, a nonnegative `λ`
with strictly positive `Mλ` exists. Every sign witness and every such `λ` give the explicit
states `x₁ = firstState α σ a`, `x₂ᵢ = x₁ᵢ exp αᵢ`, and rates
`kⱼ = (Mλ)ⱼ / ∏ᵢ x₁ᵢ ^ (G.src j i)`. Values of `a` at zero coordinates of `α` are arbitrary
positive numbers; there `x₁ᵢ = x₂ᵢ = aᵢ`. These formulas give `x₂ - x₁ = σ`. Conversely,
every multistationarity witness has this representation with `α = log x₂ - log x₁`,
`σ = x₂ - x₁`, and suitable nonnegative flux coefficients.

Source: M. Pérez Millán, A. Dickenstein, A. Shiu and C. Conradi,
"Chemical Reaction Systems with Toric Steady States", Bulletin of Mathematical Biology
74 (2012), 1027–1065, doi:10.1007/s11538-011-9685-x; arXiv:1102.1590,
Section 5, Proposition 5.2 and Theorem 5.5, equations (5.8)–(5.11). -/
theorem exists_multistationarity_iff_sign_witness
    {s r m d w q : ℕ} (G : ReactionNetwork (Fin s) (Fin r))
    (y : Fin m → Fin s → ℕ) (hy : Function.Injective y)
    (hcomplexes : Set.range y = G.complexes) (part : Fin m → Fin d)
    (h31 : ∀ k : Fin r → ℝ, (∀ j, 0 < k j) →
      ∃ b : Module.Basis (Fin d) ℝ (LinearMap.ker (sigmaMap y (complexPairRates G y k))),
        Condition31 y (complexPairRates G y k) b part)
    (A : Matrix (Fin w) (Fin s) ℤ)
    (hA : LinearIndependent ℝ fun j i => (A j i : ℝ))
    (hker : ∀ v : Fin s → ℝ, (∀ j, ∑ i, (A j i : ℝ) * v i = 0) ↔
      v ∈ Submodule.span ℝ {u | ∃ c c', part c = part c' ∧
        u = fun i => (y c' i : ℝ) - y c i})
    (Z : Matrix (Fin s) (Fin q) ℤ) (hq : 0 < q)
    (hflux : ∀ j : Fin r, ∃ v ∈ ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ,
      v j ≠ 0) :
    ((∃ k x₁ x₂, IsMultistationarityWitness G Z k x₁ x₂) ↔
      ∃ α σ, IsSignWitness A Z α σ) ∧
    ∀ (ℓ : ℕ) (M : Matrix (Fin r) (Fin ℓ) ℝ),
      (∀ v : Fin r → ℝ, v ∈ ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ ↔
        ∃ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) ∧ M.mulVec lam = v) →
      (∃ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) ∧ (∀ j, 0 < M.mulVec lam j)) ∧
      (∀ α σ : Fin s → ℝ, IsSignWitness A Z α σ →
        ∀ a : Fin s → ℝ, (∀ i, α i = 0 → 0 < a i) →
        ∀ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) → (∀ j, 0 < M.mulVec lam j) →
          let x₁ := firstState α σ a
          let x₂ := fun i => x₁ i * Real.exp (α i)
          let k := fun j => M.mulVec lam j / (∏ i, x₁ i ^ G.src j i)
          IsMultistationarityWitness G Z k x₁ x₂ ∧ x₂ - x₁ = σ ∧
            ∀ i, α i = 0 → x₁ i = a i ∧ x₂ i = a i) ∧
      (∀ (k : Fin r → ℝ) (x₁ x₂ : Fin s → ℝ),
        IsMultistationarityWitness G Z k x₁ x₂ →
          let α := fun i => Real.log (x₂ i) - Real.log (x₁ i)
          let σ := x₂ - x₁
          IsSignWitness A Z α σ ∧
            ∃ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) ∧ (∀ j, 0 < M.mulVec lam j) ∧
              x₁ = firstState α σ x₁ ∧
              x₂ = (fun i => x₁ i * Real.exp (α i)) ∧
              k = (fun j => M.mulVec lam j / (∏ i, x₁ i ^ G.src j i))) := by
  have H : HasLogCriterion G A := hasLogCriterion hy hcomplexes h31 hA hker
  obtain ⟨v, hv, hp⟩ := exists_pos_flux hflux
  constructor
  · constructor
    · rintro ⟨k, x₁, x₂, hs⟩
      exact ⟨_, _, signWitness_of_states H hs⟩
    · rintro ⟨α, σ, hs⟩
      -- The positive column count supplies a default on the unchanged coordinates.
      have hw := states_of_flux H hs (fun _ => (q : ℝ)) (fun _ _ => Nat.cast_pos.mpr hq) hv.1 hp
      exact ⟨_, _, _, hw.1⟩
  · intro ℓ M hM
    obtain ⟨lam, hlam, hgen⟩ := (hM v).mp hv
    refine ⟨⟨lam, hlam, hgen ▸ hp⟩, ?_, ?_⟩
    · intro α σ hs a ha l hl hpos
      have hmem := (hM (M.mulVec l)).mpr ⟨l, hl, rfl⟩
      exact states_of_flux H hs a ha hmem.1 hpos
    · intro k x₁ x₂ hs
      refine ⟨signWitness_of_states H hs, ?_⟩
      obtain ⟨hk, h₁, h₂, _, hs₁, _, _⟩ := hs
      let f j := k j * ∏ i, x₁ i ^ G.src j i
      have hm j : 0 < ∏ i, x₁ i ^ G.src j i := Finset.prod_pos fun i _ => pow_pos (h₁ i) _
      have hf j : 0 < f j := mul_pos (hk j) (hm j)
      obtain ⟨l, hl, he⟩ := (hM f).mp
        ⟨(field_eq_mulVec k x₁).symm.trans hs₁, fun j _ => (hf j).le⟩
      obtain ⟨hx, hx'⟩ := recover_states h₁ h₂
      refine ⟨l, hl, he ▸ hf, hx, hx', funext fun j => ?_⟩
      rw [he, eq_div_iff (hm j).ne']

end WantedExt.Biology.SignCriterionToricSteadyStatesWanted
