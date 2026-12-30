/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.MultivariateMixedModelAssociation.Likelihood
public import Mathlib.Order.Filter.Extr

/-!
# Counting the block calculations and fitting the two hypotheses

The row fold adds three scalars per row. Each proposal then costs a whole parameter
evaluation and one comparison, in addition to the proposal generator's own charge.
-/

public section

namespace WantedExt.Biology.MultivariateMixedModelAssociationWanted

open Matrix

variable {n d c : ℕ} {K U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
  {Vg Ve Hg He Jg Je : Matrix (Fin d) (Fin d) ℝ}

private lemma block_cost (hd : 0 < d) (l : ℝ) (r : Fin d → ℝ) :
    (evaluateBlock l r Vg Ve Hg He Jg Je).operations + 3 ≤ 100 * (d + 1) ^ 3 := by
  have h : (evaluateBlock l r Vg Ve Hg He Jg Je).operations + 3 =
      8 * d ^ 3 + 14 * d ^ 2 + 8 * d + 15 := by
    dsimp only [evaluateBlock, Bind.bind, Pure.pure, instMonadCounted, charge]
    ring
  rw [h]
  have h1 : d ≤ d ^ 2 := Nat.le_self_pow (by decide) _
  have h2 : d ^ 2 ≤ d ^ 3 := Nat.pow_le_pow_right hd (by decide)
  exact le_trans (b := 100 * d ^ 3) (by omega) (by gcongr; omega)

private lemma fold_rows (f : Fin n → Counted (ℝ × ℝ × ℝ)) (b : ℕ)
    (hb : ∀ i, (f i).operations + 3 ≤ b) (l : List (Fin n)) (a : Counted (ℝ × ℝ × ℝ)) :
    let result := l.foldl (fun acc i => do
      let u ← acc
      let v ← f i
      charge 3 (u + v)) a
    result.value = (a.value.1 + (l.map fun i => (f i).value.1).sum,
      a.value.2.1 + (l.map fun i => (f i).value.2.1).sum,
      a.value.2.2 + (l.map fun i => (f i).value.2.2).sum) ∧
    result.operations ≤ a.operations + b * l.length := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    let next := charge (a.operations + ((f i).operations + 3)) (a.value + (f i).value)
    refine ⟨(ih next).1.trans ?_, (ih next).2.trans ?_⟩
    · simp [next, charge, add_assoc]
    · simp only [next, charge, List.length_cons, Nat.mul_succ]
      have := hb i
      omega

lemma evaluateRows_spec (hd : 0 < d) (lam : Fin n → ℝ) (r : Matrix (Fin n) (Fin d) ℝ)
    (Vg Ve Hg He Jg Je : Matrix (Fin d) (Fin d) ℝ) :
    let result := evaluateRows lam r Vg Ve Hg He Jg Je
    result.value = (blockLogLikelihood lam r Vg Ve, covarianceScore lam r Vg Ve Hg He,
      covarianceCurvature lam r Vg Ve Hg He Jg Je) ∧
    result.operations ≤ 100 * (d + 1) ^ 3 * n := by
  let f := fun i => evaluateBlock (lam i) (r i) Vg Ve Hg He Jg Je
  have h := fold_rows f (100 * (d + 1) ^ 3) (fun i => block_cost hd _ _) (List.finRange n)
    (charge 0 (0, 0, 0))
  have hs (g : Fin n → ℝ) : ((List.finRange n).map g).sum = ∑ i, g i := by
    rw [← List.sum_toFinset g (List.nodup_finRange n)]
    simp
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · simp only [hs, charge, zero_add, blockLogLikelihood, covarianceScore, covarianceCurvature,
      Finset.mul_sum]
    rfl
  · simp [charge]

lemma evaluateSNP_spec (hd : 0 < d) (lam : Fin n → ℝ) (y : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ) (A : Matrix (Fin c) (Fin d) ℝ)
    (β : Fin d → ℝ) (Vg Ve Hg He Jg Je : Matrix (Fin d) (Fin d) ℝ) :
    let result := evaluateSNP lam y W x A β Vg Ve Hg He Jg Je
    result.value = (evaluateRows lam (y - modelMean W x A β) Vg Ve Hg He Jg Je).value ∧
    result.operations ≤ (100 * (d + 1) ^ 3 + 2 * c * d + 3 * d) * n := by
  refine ⟨rfl, ?_⟩
  change 2 * n * c * d + (n * d + (n * d + n * d)) +
    (evaluateRows lam (y - modelMean W x A β) Vg Ve Hg He Jg Je).operations ≤ _
  apply le_trans (Nat.add_le_add_left (evaluateRows_spec hd _ _ _ _ _ _ _ _).2 _)
  exact le_of_eq (by ring)

section Fit

variable {null : Bool} {y : Matrix (Fin n) (Fin d) ℝ} {W : Matrix (Fin n) (Fin c) ℝ}
  {x : Fin n → ℝ} {ℓ : Parameters c d → ℝ} {q b B : ℕ}

private lemma select_candidates
    (hval : ∀ p : {p : Parameters c d // p.Valid null},
      (evaluateParameters lam y W x p.val).value = ℓ p.val ∧
      (evaluateParameters lam y W x p.val).operations + 1 ≤ B)
    (l : List {p : Parameters c d // p.Valid null})
    (acc : Counted ({p : Parameters c d // p.Valid null} × ℝ))
    (hacc : acc.value.2 = ℓ acc.value.1.val) :
    let result := l.foldl (fun a p => do
      let prev ← a
      let v ← evaluateParameters lam y W x p.val
      charge 1 (if prev.2 ≤ v then (p, v) else prev)) acc
    result.value.2 = ℓ result.value.1.val ∧ acc.value.2 ≤ result.value.2 ∧
      result.operations ≤ acc.operations + l.length * B := by
  induction l generalizing acc with
  | nil => simp [hacc]
  | cons p l ih =>
    let e := evaluateParameters lam y W x p.val
    let next := charge (acc.operations + (e.operations + 1))
      (if acc.value.2 ≤ e.value then (p, e.value) else acc.value)
    have hnext : next.value.2 = ℓ next.value.1.val ∧ acc.value.2 ≤ next.value.2 := by
      dsimp only [next, charge]
      split
      · exact ⟨(hval p).1, by assumption⟩
      · exact ⟨hacc, le_rfl⟩
    obtain ⟨heq, hle, hcost⟩ := ih next hnext.1
    refine ⟨heq, hnext.2.trans hle, hcost.trans ?_⟩
    have hb : e.operations + 1 ≤ B := (hval p).2
    simp only [next, charge, List.length_cons, Nat.succ_mul]
    omega

lemma fit_spec (initial : {p : Parameters c d // p.Valid null})
    (proposals : ℕ → {p : Parameters c d // p.Valid null} →
      Counted (List {p : Parameters c d // p.Valid null}))
    (hproposals : ∀ t p, (proposals t p).value.length ≤ q ∧ (proposals t p).operations ≤ b)
    (hval : ∀ p : {p : Parameters c d // p.Valid null},
      (evaluateParameters lam y W x p.val).value = ℓ p.val ∧
      (evaluateParameters lam y W x p.val).operations + 1 ≤ B) (t : ℕ) :
    let run := fit null lam y W x initial proposals
    (run t).value.2 = ℓ (run t).value.1.val ∧
    (run t).operations ≤ (1 + t * q) * B + t * b ∧
    (run t).value.2 ≤ (run (t + 1)).value.2 := by
  let run := fit null lam y W x initial proposals
  have step (s : ℕ) (hs : (run s).value.2 = ℓ (run s).value.1.val) :
      (run (s + 1)).value.2 = ℓ (run (s + 1)).value.1.val ∧
      (run s).value.2 ≤ (run (s + 1)).value.2 ∧
      (run (s + 1)).operations ≤ (run s).operations + (b + q * B) := by
    let ps := proposals s (run s).value.1
    have hps := hproposals s (run s).value.1
    have h := select_candidates hval ps.value (charge 0 (run s).value) hs
    unfold run
    rw [fit]
    refine ⟨h.1, h.2.1, Nat.add_le_add_left (Nat.add_le_add hps.2 ?_) _⟩
    exact h.2.2.trans (by simpa [charge] using Nat.mul_le_mul_right B hps.1)
  have inv (s : ℕ) : (run s).value.2 = ℓ (run s).value.1.val ∧
      (run s).operations ≤ (1 + s * q) * B + s * b := by
    induction s with
    | zero =>
      unfold run
      rw [fit]
      refine ⟨(hval initial).1, ?_⟩
      change (evaluateParameters lam y W x initial.val).operations + 0 ≤ _
      simpa using (Nat.le_of_succ_le (hval initial).2)
    | succ s ih =>
      have h := step s ih.1
      refine ⟨h.1, h.2.2.trans ?_⟩
      apply le_trans (Nat.add_le_add_right ih.2 _)
      exact le_of_eq (by ring)
  exact ⟨(inv t).1, (inv t).2, (step t (inv t).1).2.1⟩

lemma evaluateParameters_spec (hn : 0 < n) (hd : 0 < d) (hU : Uᵀ * U = 1)
    (hK : K = U * diagonal lam * Uᵀ) (hl : ∀ i, 0 ≤ lam i)
    (y : Matrix (Fin n) (Fin d) ℝ) (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (p : {p : Parameters c d // p.Valid null}) :
    let e := evaluateParameters lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x) p.val
    e.value = logLikelihood y W x K p.val.fixed p.val.snp p.val.genetic p.val.residual ∧
    e.operations + 1 ≤ (100 * (d + 1) ^ 3 + 2 * c * d + 3 * d + 1) * n := by
  have he := evaluateSNP_spec hd lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x) p.val.fixed p.val.snp
    p.val.genetic p.val.residual 0 0 0 0
  constructor
  · rw [likelihood_blocks hU hK y W x _ _ (fun i =>
      (rowCov_pos hl p.property.1 p.property.2.1 i).det_pos), Matrix.mul_sub, rotate_mean]
    exact congrArg Prod.fst (he.1.trans (evaluateRows_spec hd _ _ _ _ _ _ _ _).1)
  · rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add he.2 hn

variable {full blocks : Matrix (Fin c) (Fin d) ℝ → (Fin d → ℝ) →
  Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ}

lemma profile_congr (h : ∀ A β Vg Ve, Vg.PosSemidef → Ve.PosDef →
    full A β Vg Ve = blocks A β Vg Ve) (null : Bool) :
    profileLogLikelihood null full = profileLogLikelihood null blocks := by
  unfold profileLogLikelihood
  congr 1
  ext v
  constructor <;> rintro ⟨A, β, Vg, Ve, hg, he, hβ, rfl⟩
  · exact ⟨A, β, Vg, Ve, hg, he, hβ, h A β Vg Ve hg he⟩
  · exact ⟨A, β, Vg, Ve, hg, he, hβ, (h A β Vg Ve hg he).symm⟩

lemma profile_max {p : Parameters c d} (hp : p.Valid null)
    (hmax : IsMaxOn (fun a : Parameters c d => full a.fixed a.snp a.genetic a.residual)
      {a | a.Valid null} p) :
    profileLogLikelihood null full = full p.fixed p.snp p.genetic p.residual := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, _, _, _, hp.1, hp.2.1, hp.2.2, rfl⟩, ?_⟩
  rintro _ ⟨A, β, Vg, Ve, hg, he, hβ, rfl⟩
  exact isMaxOn_iff.mp hmax ⟨A, β, Vg, Ve⟩ ⟨hg, he, hβ⟩

end Fit

end WantedExt.Biology.MultivariateMixedModelAssociationWanted
