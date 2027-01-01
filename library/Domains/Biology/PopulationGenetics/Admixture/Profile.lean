/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Admixture.ConstrainedFit
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Profiling qpGraph edge lengths

At fixed admixture weights the design matrix is constant. Both qpGraph scores are
polynomials of total degree at most two in the edge lengths. Profiling takes the
supremum over allowed lengths in the extended reals, so it also covers unbounded
fits. A maximizing weight yields a joint maximizer exactly when the chosen length
vector attains its profile.
-/

@[expose] public section

open Matrix MvPolynomial

namespace MathlibExt.Biology.PopulationGenetics.QpGraph

variable {ι E W : Type*} [Fintype E]

private theorem residual_polynomials (B : Matrix ι E ℝ) (f : ι → ℝ) :
    ∃ r : ι → MvPolynomial E ℝ, (∀ i, (r i).totalDegree ≤ 1) ∧
      ∀ l i, eval l (r i) = (B *ᵥ l - f) i := by
  refine ⟨fun i => (∑ e, C (B i e) * X e) + C (-f i), fun i => ?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; decide))
    refine totalDegree_finsetSum_le fun e _ => (totalDegree_mul _ _).trans ?_
    simp
  · intro l i
    simp [mulVec, dotProduct, sub_eq_add_neg]

private theorem scoreS1_polynomial [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (f : ι → ℝ) (B : Matrix ι E ℝ) :
    ∃ p : MvPolynomial E ℝ, p.totalDegree ≤ 2 ∧ ∀ l, eval l p = scoreS1 Q f (B *ᵥ l) := by
  obtain ⟨r, hd, he⟩ := residual_polynomials B f
  refine ⟨C (-(1 / 2 : ℝ)) * ∑ i, r i * ∑ j, C (Q⁻¹ i j) * r j, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine totalDegree_finsetSum_le fun i _ =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (hd i) (show _ ≤ 1 from ?_))
    refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hd j
  · intro l
    simp only [scoreS1, eval_mul, eval_C, eval_sum, he, mulVec, dotProduct]

private theorem scoreS2_polynomial [Fintype ι] (Q : Matrix ι ι ℝ) (lam : ℝ) (f : ι → ℝ)
    (B : Matrix ι E ℝ) :
    ∃ p : MvPolynomial E ℝ, p.totalDegree ≤ 2 ∧ ∀ l, eval l p = scoreS2 Q lam f (B *ᵥ l) := by
  obtain ⟨r, hd, he⟩ := residual_polynomials B f
  refine ⟨C (-1 : ℝ) * ∑ i, r i ^ 2 * C (Q i i + lam)⁻¹, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hd i))
  · intro l
    simp [scoreS2, he, div_eq_mul_inv]

/-- For a score on predicted statistics and a design matrix `B a` at each weight `a`,
the profile is the supremum of the scores over all lengths in `Λ`. It can equal `⊤`
for unbounded scores and is `⊥` if `Λ` is empty. -/
noncomputable def profileScore (score : (ι → ℝ) → ℝ) (B : W → Matrix ι E ℝ)
    (Λ : Set (E → ℝ)) (a : W) : EReal :=
  ⨆ l ∈ Λ, (score (B a *ᵥ l) : EReal)

private theorem profile_fit (score : (ι → ℝ) → ℝ) (B : W → Matrix ι E ℝ)
    {A : Set W} {Λ : Set (E → ℝ)} (hA : A.Nonempty) (hΛ : Λ.Nonempty) :
    let F := fun x : W × (E → ℝ) => score (B x.1 *ᵥ x.2)
    let P := profileScore score B Λ
    (∀ a ∈ A, ⊥ < P a) ∧
      ⊥ < (⨆ x ∈ A ×ˢ Λ, (F x : EReal)) ∧
      (⨆ x ∈ A ×ˢ Λ, (F x : EReal)) = ⨆ a ∈ A, P a ∧
      ∀ a ∈ A, ∀ l ∈ Λ, IsMaxOn F (A ×ˢ Λ) (a, l) ↔
        IsMaxOn P A a ∧ (F (a, l) : EReal) = P a := by
  intro F P
  have le (a : W) {l : E → ℝ} (hl : l ∈ Λ) : (F (a, l) : EReal) ≤ P a :=
    le_biSup (fun v => (F (a, v) : EReal)) hl
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨l₀, hl₀⟩ := hΛ
  have pos (a : W) : ⊥ < P a := (EReal.bot_lt_coe _).trans_le (le a hl₀)
  have eq : (⨆ x ∈ A ×ˢ Λ, (F x : EReal)) = ⨆ a ∈ A, P a := biSup_prod
  refine ⟨fun a _ => pos a, ?_, eq, ?_⟩
  · rw [eq]
    exact (pos a₀).trans_le (le_biSup P ha₀)
  · intro a ha l hl
    rw [isMaxOn_iff, isMaxOn_iff]
    constructor
    · intro h
      have bound (b : W) (hb : b ∈ A) : P b ≤ (F (a, l) : EReal) :=
        iSup₂_le fun v hv => EReal.coe_le_coe (h (b, v) ⟨hb, hv⟩)
      exact ⟨fun b hb => (bound b hb).trans (le a hl), le_antisymm (le a hl) (bound a ha)⟩
    · rintro ⟨h, he⟩ ⟨b, v⟩ ⟨hb, hv⟩
      apply EReal.coe_le_coe_iff.mp
      exact (le b hv).trans ((h b hb).trans he.ge)

variable [Fintype ι]

/-- For finite statistics and edges, arbitrary real matrices `Q` and `B a`, and nonempty
sets of weights `A` and lengths `Λ`, the first qpGraph score at each fixed weight is a
polynomial of total degree at most two in the lengths. Each profile and the joint
supremum are strictly above `⊥`, possibly `⊤`. The joint supremum equals the supremum of
the profiles. A feasible pair maximizes the score exactly when its weight maximizes
the profile and its lengths attain that profile.

Source: [N. Patterson et al., *Ancient admixture in human history* (Materials and Methods,
"Admixture graph fitting", eq. (6) and the paragraph after
eq. (7))][patterson2012ancient] (not read; unverified). -/
theorem sup_scoreS1_eq_sup_profile [DecidableEq ι] (Q : Matrix ι ι ℝ) (f : ι → ℝ)
    (B : W → Matrix ι E ℝ) {A : Set W} {Λ : Set (E → ℝ)} (hA : A.Nonempty) (hΛ : Λ.Nonempty) :
    let F := fun x : W × (E → ℝ) => scoreS1 Q f (B x.1 *ᵥ x.2)
    let P := profileScore (scoreS1 Q f) B Λ
    (∀ a ∈ A, ∃ p : MvPolynomial E ℝ, p.totalDegree ≤ 2 ∧ ∀ l, eval l p = F (a, l)) ∧
      (∀ a ∈ A, ⊥ < P a) ∧
      ⊥ < (⨆ x ∈ A ×ˢ Λ, (F x : EReal)) ∧
      (⨆ x ∈ A ×ˢ Λ, (F x : EReal)) = ⨆ a ∈ A, P a ∧
      ∀ a ∈ A, ∀ l ∈ Λ, IsMaxOn F (A ×ˢ Λ) (a, l) ↔
        IsMaxOn P A a ∧ (F (a, l) : EReal) = P a :=
  ⟨fun a _ => scoreS1_polynomial Q f (B a), profile_fit (scoreS1 Q f) B hA hΛ⟩

/-- For finite statistics and edges, any matrices `Q` and `B a`, any regularizer `lam`
and nonempty weight and length sets, the second qpGraph score has degree at most two
in the lengths at each weight. Its profiles and joint supremum are above `⊥`, and
the supremum of the profiles equals the joint supremum. A feasible pair maximizes the
score iff its weight maximizes the profile and its lengths attain it. This includes
zero denominators, whose summands in `scoreS2` vanish.

Source: [N. Patterson et al., *Ancient admixture in human history* (Materials and Methods,
"Admixture graph fitting", paragraph after
eq. (7))][patterson2012ancient] (not read; unverified). -/
theorem sup_scoreS2_eq_sup_profile (Q : Matrix ι ι ℝ) (lam : ℝ) (f : ι → ℝ)
    (B : W → Matrix ι E ℝ) {A : Set W} {Λ : Set (E → ℝ)} (hA : A.Nonempty) (hΛ : Λ.Nonempty) :
    let F := fun x : W × (E → ℝ) => scoreS2 Q lam f (B x.1 *ᵥ x.2)
    let P := profileScore (scoreS2 Q lam f) B Λ
    (∀ a ∈ A, ∃ p : MvPolynomial E ℝ, p.totalDegree ≤ 2 ∧ ∀ l, eval l p = F (a, l)) ∧
      (∀ a ∈ A, ⊥ < P a) ∧
      ⊥ < (⨆ x ∈ A ×ˢ Λ, (F x : EReal)) ∧
      (⨆ x ∈ A ×ˢ Λ, (F x : EReal)) = ⨆ a ∈ A, P a ∧
      ∀ a ∈ A, ∀ l ∈ Λ, IsMaxOn F (A ×ˢ Λ) (a, l) ↔
        IsMaxOn P A a ∧ (F (a, l) : EReal) = P a :=
  ⟨fun a _ => scoreS2_polynomial Q lam f (B a), profile_fit (scoreS2 Q lam f) B hA hΛ⟩

variable [DecidableEq ι]

/-- For the first score with nonnegative lengths, a constrained maximizer at weight
`a` is exactly a nonnegative length vector attaining the profile at `a`. -/
theorem isConstrainedMaximizer_iff_eq_profileScore (Q : Matrix ι ι ℝ) (f : ι → ℝ)
    (B : W → Matrix ι E ℝ) (a : W) (l : E → ℝ) :
    IsConstrainedMaximizer Q (B a) f l ↔ 0 ≤ l ∧
      (scoreS1 Q f (B a *ᵥ l) : EReal) = profileScore (scoreS1 Q f) B (Set.Ici 0) a := by
  unfold IsConstrainedMaximizer profileScore
  rw [isMaxOn_iff]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨hl, le_antisymm (le_biSup (fun v => (scoreS1 Q f (B a *ᵥ v) : EReal)) hl)
      (iSup₂_le fun v hv => EReal.coe_le_coe (h v hv))⟩
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun v hv => EReal.coe_le_coe_iff.mp ?_⟩
    rw [h]
    exact le_biSup (fun v => (scoreS1 Q f (B a *ᵥ v) : EReal)) hv

/-- For singular `Q`, the first score vanishes at every prediction and every feasible
pair of weights and edge lengths is a joint maximizer. -/
theorem scoreS1_zero_and_isMaxOn_of_det_eq_zero {Q : Matrix ι ι ℝ} (hQ : Q.det = 0)
    (f : ι → ℝ) (B : W → Matrix ι E ℝ) (A : Set W) (Λ : Set (E → ℝ)) :
    (∀ g, scoreS1 Q f g = 0) ∧ ∀ a ∈ A, ∀ l ∈ Λ,
      IsMaxOn (fun x => scoreS1 Q f (B x.1 *ᵥ x.2)) (A ×ˢ Λ) (a, l) := by
  have hz : ∀ g, scoreS1 Q f g = 0 := by
    intro g
    simp [scoreS1, nonsing_inv_apply_not_isUnit Q (by simp [hQ])]
  refine ⟨hz, fun a _ l _ => ?_⟩
  simp [isMaxOn_iff, hz]

/-- With no statistics, the first score is zero for all estimated and predicted vectors. -/
theorem scoreS1_of_isEmpty [IsEmpty ι] (Q : Matrix ι ι ℝ) (f g : ι → ℝ) :
    scoreS1 Q f g = 0 := by
  simp [scoreS1, dotProduct]

omit [Fintype ι] [DecidableEq ι] in
/-- With no edges, every length vector is zero and every nonempty length set is the
singleton containing zero. The profile at any weight is the score at prediction zero. -/
theorem profileScore_of_isEmpty [IsEmpty E] (score : (ι → ℝ) → ℝ) (B : W → Matrix ι E ℝ)
    {Λ : Set (E → ℝ)} (hΛ : Λ.Nonempty) :
    (∀ l : E → ℝ, l = 0) ∧ Λ = {0} ∧ ∀ a, profileScore score B Λ a = (score 0 : EReal) := by
  have hzero : ∀ l : E → ℝ, l = 0 := fun _ => Subsingleton.elim _ _
  obtain ⟨l, hl⟩ := hΛ
  have h : Λ = {0} := Set.subsingleton_of_subsingleton.eq_singleton_of_mem (hzero l ▸ hl)
  refine ⟨hzero, h, fun a => ?_⟩
  rw [profileScore, h, iSup_singleton, mulVec_zero]

end MathlibExt.Biology.PopulationGenetics.QpGraph
