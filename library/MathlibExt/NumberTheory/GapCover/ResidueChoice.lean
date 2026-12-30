/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.CappedVotes
import Mathlib.Tactic

/-!
# Choosing one residue per step

Allocate to each residue the sum of the weights of the starts in that
residue class, assigning any unused mass to zero. Independent choices
across the steps then bound the missed weight by the exponential sum
of negative scores.
-/

open Finset Real

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

variable {P Q : Finset ℕ} {w k p y : ℕ} {v : ℕ → ℕ → ℝ}

private lemma residue_law (H : BoxShape P Q w k y) (hp : p ∈ P)
    (hv : ∀ p n, 0 ≤ v p n) (hm : ∑ n ∈ Icc 1 y, v p n ≤ 1) :
    ∃ f : Fin p → ℝ, (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 ∧
      ∀ q ∈ Q, ∑ i, f i * (if i.val ≠ q % p then 1 else 0) ≤
        exp (-(∑ j, v p (q - offsets w k j * p))) := by
  have hp' := (H.steps p hp).1.pos
  let r (n : ℕ) : Fin p := ⟨n % p, Nat.mod_lt n hp'⟩
  let F (i : Fin p) := ∑ n ∈ Icc 1 y, if r n = i then v p n else 0
  let f (i : Fin p) := F i + if r 0 = i then 1 - ∑ n ∈ Icc 1 y, v p n else 0
  have hF (i : Fin p) : F i ≤ f i := by
    unfold f
    exact le_add_of_nonneg_right (by split <;> simp [hm])
  have hsum : ∑ i, f i = 1 := by
    unfold f F
    rw [sum_add_distrib, sum_comm]
    simp
  refine ⟨f, fun i => le_trans ?_ (hF i), hsum, ?_⟩
  · exact sum_nonneg fun _ _ => by split <;> simp [hv]
  intro q hq
  have hl : ∑ j, v p (q - offsets w k j * p) ≤ F (r q) := by
    refine sum_le_sum_of_injOn (fun j => q - offsets w k j * p)
      (H.starts_injective hp hq).injOn ?_ ?_ ?_
    · intro n hn
      obtain ⟨j, -, rfl⟩ := mem_image.mp hn
      exact (H.start hp hq j).1
    · intro j _
      have he : r (q - offsets w k j * p) = r q := by
        apply Fin.ext
        have h := congrArg (· % p) (H.start hp hq j).2
        simpa [Nat.add_mod, r] using h
      simp [he]
    · intro n _ _
      split <;> simp [hv]
  have he (i : Fin p) : f i * (if i.val ≠ q % p then 1 else 0) =
      f i - if r q = i then f i else 0 := by
    by_cases h : i.val = q % p
    · simp [h, show r q = i from Fin.ext h.symm]
    · simp [h, show r q ≠ i from fun e => h (congrArg Fin.val e.symm)]
  simp_rw [he, sum_sub_distrib, hsum, sum_ite_eq, ite_eq_left (mem_univ _)]
  linarith [hl.trans (hF _), add_one_le_exp (-(∑ j, v p (q - offsets w k j * p)))]

private lemma choose_min {Ω : Type} [Fintype Ω] [Nonempty Ω] (f b : Ω → ℝ)
    (hb : ∀ x, 0 ≤ b x) (hs : ∑ x, b x = 1) :
    ∃ x, f x ≤ ∑ y, b y * f y := by
  obtain ⟨x, -, hx⟩ := exists_min_image univ f univ_nonempty
  refine ⟨x, le_trans ?_ (sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hx y hy) (hb y))⟩
  rw [← sum_mul, hs, one_mul]

/-- For nonnegative row entries of mass at most one on `[1,y]` for each
step in a `BoxShape`, and nonnegative target weights `J`, one can choose
one residue per step so the missed weight is at most the sum of the
weights times the exponentials of the negative scores. -/
public theorem choose_residues (H : BoxShape P Q w k y) (hv : ∀ p n, 0 ≤ v p n)
    (hm : ∀ p ∈ P, ∑ n ∈ Icc 1 y, v p n ≤ 1) (J : ℕ → ℝ) (hJ : ∀ q, 0 ≤ J q) :
    ∃ a : Draw P, ∑ q ∈ Q, J q * avoids a {q} ≤
      ∑ q ∈ Q, J q * exp (-score P (offsets w k) v q) := by
  let : Nonempty (Draw P) := ⟨fun p => ⟨0, (H.steps _ p.property).1.pos⟩⟩
  choose f hf hs he using fun p : P => residue_law H p.property hv (hm _ p.property)
  let b := fun a : Draw P => ∏ p, f p (a p)
  have hb (a : Draw P) : 0 ≤ b a := prod_nonneg fun p _ => hf p _
  have hsum : ∑ a, b a = 1 := by
    unfold b
    rw [← Fintype.prod_sum f]
    simp [hs]
  obtain ⟨a, ha⟩ := choose_min (fun a => ∑ q ∈ Q, J q * avoids a {q}) b hb hsum
  refine ⟨a, ha.trans ?_⟩
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro q hq
  let g (p : P) (i : Fin p.val) := if i.val ≠ q % p.val then (1 : ℝ) else 0
  have h (a : Draw P) :
      b a * (J q * avoids a {q}) = J q * ∏ p, (f p (a p) * g p (a p)) := by
    rw [prod_mul_distrib]
    simp only [g, Fintype.prod_boole, avoids_singleton, b]
    ring
  simp_rw [h]
  rw [← mul_sum, ← Fintype.prod_sum (fun p i => f p i * g p i)]
  apply mul_le_mul_of_nonneg_left _ (hJ q)
  rw [score, ← sum_neg_distrib, exp_sum, prod_subtype P (fun _ => Iff.rfl)]
  refine prod_le_prod₀ ?_ (fun p _ => he p q hq)
  exact fun p _ => sum_nonneg fun i _ => mul_nonneg (hf _ _) (by unfold g; split <;> norm_num)

end

end MathlibExt.NumberTheory.GapCover
