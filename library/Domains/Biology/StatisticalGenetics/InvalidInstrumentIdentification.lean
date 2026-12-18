/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Identification with some invalid instruments

`WantedExt.Biology.InvalidInstrumentIdentificationWanted.Admissible` describes sparse
solutions of the reduced-form moment equation.
`WantedExt.Biology.InvalidInstrumentIdentificationWanted.Candidate` describes instrument
subsets sharing a ratio.

## Main results

`WantedExt.Biology.InvalidInstrumentIdentificationWanted.identification_iff_consistent`
reduces the population moment equation, characterizes uniqueness by consistency of
candidate ratios, proves the majority rule, and relates coefficient and vector uniqueness.

## References

H. Kang, A. Zhang, T. T. Cai and D. S. Small,
"Instrumental Variables Estimation With Some Invalid Instruments and its
Application to Mendelian Randomization", JASA 111 (2016), 132–144,
https://doi.org/10.1080/01621459.2014.994705.
-/

@[expose] public section

namespace WantedExt.Biology.InvalidInstrumentIdentificationWanted

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization

/-- A pair `θ = (α, β)` is admissible for `γ`, `Γ` and the bound `U` when it solves the
reduced-form equation `Γ j = α j + γ j * β` for every instrument `j` and has fewer than `U`
invalid instruments, that is, fewer than `U` indices `j` with `α j ≠ 0`. -/
def Admissible {L : ℕ} (γ Γ : Fin L → ℝ) (U : ℕ)
    (θ : (Fin L → ℝ) × ℝ) : Prop :=
  (∀ j, Γ j = θ.1 j + γ j * θ.2) ∧ (Function.support θ.1).ncard < U

/-- A set `C` of instruments is a candidate with value `q` when it has `L - U + 1` elements
(truncated subtraction) and the single-instrument ratio `ratioEstimate γ Γ j = Γ j / γ j`
equals `q` for every `j ∈ C` (with the convention `x / 0 = 0`). -/
def Candidate {L : ℕ} (γ Γ : Fin L → ℝ) (U : ℕ)
    (C : Finset (Fin L)) (q : ℝ) : Prop :=
  C.card = L - U + 1 ∧ ∀ j ∈ C, ratioEstimate γ Γ j = q

private theorem candidate_of_admissible {L : ℕ} (γ Γ : Fin L → ℝ) (U : ℕ)
    (hγ : ∀ j, γ j ≠ 0) (hUL : U ≤ L)
    (θ : (Fin L → ℝ) × ℝ) (hθ : Admissible γ Γ U θ) :
    ∃ C, Candidate γ Γ U C θ.2 := by
  classical
  let S := (Function.support θ.1).toFinset
  have hS : S.card = (Function.support θ.1).ncard :=
    (Set.ncard_eq_toFinset_card' _).symm
  have hcard : L - U + 1 ≤ Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
    have hbound := hθ.2
    omega
  obtain ⟨C, hC, hsize⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨C, hsize, ?_⟩
  intro j hj
  have hz : θ.1 j = 0 := by
    have := hC hj
    simpa [S, Function.mem_support] using this
  change Γ j / γ j = θ.2
  rw [div_eq_iff (hγ j)]
  simpa [hz, mul_comm] using hθ.1 j

private theorem admissible_of_candidate {L : ℕ} (γ Γ : Fin L → ℝ) (U : ℕ)
    (hγ : ∀ j, γ j ≠ 0) (hUpos : 1 ≤ U) (hUL : U ≤ L)
    (C : Finset (Fin L)) (q : ℝ) (hC : Candidate γ Γ U C q) :
    Admissible γ Γ U (fun j => Γ j - γ j * q, q) := by
  classical
  refine ⟨fun j => by dsimp; ring, ?_⟩
  have hsub : Function.support (fun j => Γ j - γ j * q) ⊆ (Cᶜ : Finset (Fin L)) := by
    intro j hj
    change j ∈ Cᶜ
    rw [Finset.mem_compl]
    intro hmem
    have heq := (div_eq_iff (hγ j)).mp (hC.2 j hmem)
    apply hj
    dsimp
    rw [heq, mul_comm, sub_self]
  change (Function.support (fun j => Γ j - γ j * q)).ncard < U
  have hcard := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset, Finset.card_compl, Fintype.card_fin, hC.1] at hcard
  omega

/-- **Identification with some invalid instruments** (Kang, Zhang, Cai and Small).
For the population moments `G = E[ZᵀZ]`, `zD = E[ZᵀD]`, and `zY = E[ZᵀY]`,
full rank of `G` and `G γ = zD` reduce the moment equation to
`Γ = α + γ β`, where `Γ = G⁻¹ zY`. The linear structural model
`Y = Z α + D β + ε` with `E[ε | Z] = 0` supplies the moment condition
`zY - G α - β zD = 0`; the statement is formulated at this population-moment level.
An instrument is invalid exactly when its entry of `α` is nonzero.

Given `1 ≤ U ≤ L`, nonzero entries of `γ`, and a solution with fewer than `U`
invalid instruments, the admissible solution is unique if and only if all
subsets of size `L - U + 1` with a common ratio have the same ratio. Under
`U ≤ L / 2` uniqueness always holds. Uniqueness of the causal coefficient
is equivalent to uniqueness of the vector of direct instrument effects.
All qualifying subsets and all admissible alternatives are quantified over.

Source: H. Kang, A. Zhang, T. T. Cai and D. S. Small,
"Instrumental Variables Estimation With Some Invalid Instruments and its
Application to Mendelian Randomization", JASA 111 (2016), 132–144,
https://doi.org/10.1080/01621459.2014.994705. -/
public theorem identification_iff_consistent {L : ℕ}
    (G : Matrix (Fin L) (Fin L) ℝ) (zD zY γ α : Fin L → ℝ) (β : ℝ) (U : ℕ)
    (hG : G.det ≠ 0) (hfirst : G.mulVec γ = zD) (hγ : ∀ j, γ j ≠ 0)
    (hUpos : 1 ≤ U) (hUL : U ≤ L)
    (hmoment : zY - G.mulVec α - β • zD = 0)
    (hs : (Function.support α).ncard < U) :
    let Γ := G⁻¹.mulVec zY
    (∀ (a : Fin L → ℝ) (b : ℝ),
      zY - G.mulVec a - b • zD = 0 ↔ ∀ j, Γ j = a j + γ j * b) ∧
    ((∃! θ : (Fin L → ℝ) × ℝ, Admissible γ Γ U θ) ↔
      ∀ (C C' : Finset (Fin L)) (q q' : ℝ),
        Candidate γ Γ U C q → Candidate γ Γ U C' q' → q = q') ∧
    (U ≤ L / 2 → ∃! θ : (Fin L → ℝ) × ℝ, Admissible γ Γ U θ) ∧
    ((∀ θ : (Fin L → ℝ) × ℝ, Admissible γ Γ U θ → θ.2 = β) ↔
      ∀ θ : (Fin L → ℝ) × ℝ, Admissible γ Γ U θ → θ.1 = α)
    := by
  classical
  let Γ := G⁻¹.mulVec zY
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  have hreduce (a : Fin L → ℝ) (b : ℝ) :
      zY - G.mulVec a - b • zD = 0 ↔ ∀ j, Γ j = a j + γ j * b := by
    have hm : zY - G.mulVec a - b • zD = 0 ↔ G.mulVec (a + b • γ) = zY := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hfirst, sub_eq_zero,
        sub_eq_iff_eq_add, add_comm, eq_comm]
    have hi : G.mulVec (a + b • γ) = zY ↔ a + b • γ = Γ := by
      constructor
      · intro h
        dsimp [Γ]
        rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hunit, Matrix.one_mulVec]
      · intro h
        rw [h]
        dsimp [Γ]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hunit, Matrix.one_mulVec]
    rw [hm, hi]
    simp only [funext_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm, eq_comm]
  have hsol : Admissible γ Γ U (α, β) := ⟨(hreduce α β).mp hmoment, hs⟩
  -- Compare the direct effects and causal coefficient of two admissible solutions.
  have hdirect_eq_iff_coefficient_eq (θ : (Fin L → ℝ) × ℝ)
      (hθ : Admissible γ Γ U θ) : θ.1 = α ↔ θ.2 = β := by
    have hpoint (j : Fin L) : θ.1 j = α j ↔ θ.2 = β :=
      (eq_iff_eq_of_add_eq_add ((hθ.1 j).symm.trans (hsol.1 j))).trans
        (mul_right_inj' (hγ j))
    let j₀ : Fin L := ⟨0, hUpos.trans hUL⟩
    exact ⟨fun ha => (hpoint j₀).mp (congrFun ha j₀),
      fun hb => funext fun j => (hpoint j).mpr hb⟩
  have hconsistent :
      (∃! θ : (Fin L → ℝ) × ℝ, Admissible γ Γ U θ) ↔
        ∀ (C C' : Finset (Fin L)) (q q' : ℝ),
          Candidate γ Γ U C q → Candidate γ Γ U C' q' → q = q' := by
    constructor
    · rintro ⟨θ, _, hunique⟩ C C' q q' hC hC'
      have hq := congrArg Prod.snd
        (hunique _ (admissible_of_candidate γ Γ U hγ hUpos hUL C q hC))
      have hq' := congrArg Prod.snd
        (hunique _ (admissible_of_candidate γ Γ U hγ hUpos hUL C' q' hC'))
      exact hq.trans hq'.symm
    · intro hc
      refine ⟨(α, β), hsol, ?_⟩
      intro θ hθ
      obtain ⟨C, hC⟩ := candidate_of_admissible γ Γ U hγ hUL θ hθ
      obtain ⟨C', hC'⟩ := candidate_of_admissible γ Γ U hγ hUL (α, β) hsol
      have hb : θ.2 = β := hc C C' θ.2 β hC hC'
      exact Prod.ext ((hdirect_eq_iff_coefficient_eq θ hθ).mpr hb) hb
  refine ⟨hreduce, hconsistent, ?_, ?_⟩
  · intro hmajority
    apply hconsistent.mpr
    intro C C' q q' hC hC'
    have hinter : (C ∩ C').Nonempty := by
      by_contra h
      have hd : Disjoint C C' := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.not_nonempty_iff_eq_empty.mp h)
      have hsum := Finset.card_union_of_disjoint hd
      have hle := Finset.card_le_univ (C ∪ C')
      rw [Fintype.card_fin] at hle
      rw [hC.1, hC'.1] at hsum
      omega
    obtain ⟨j, hj⟩ := hinter
    exact (hC.2 j (Finset.mem_inter.mp hj).1).symm.trans
      (hC'.2 j (Finset.mem_inter.mp hj).2)
  · exact forall₂_congr fun θ hθ => (hdirect_eq_iff_coefficient_eq θ hθ).symm

end WantedExt.Biology.InvalidInstrumentIdentificationWanted
