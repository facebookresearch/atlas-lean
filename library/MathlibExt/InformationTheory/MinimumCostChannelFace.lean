/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field



open scoped BigOperators ENNReal

namespace InformationTheory
namespace MinimumCostChannel

variable {α I Y M : Type*}

private abbrev MinLetter (c : α → ℝ) (b : ℝ) := {a : α // c a = b}

private abbrev AllowedWord (c : α → ℝ) (b : ℝ) (n : ℕ) :=
  {w : Fin n → α // (∑ i, c (w i)) ≤ (n : ℝ) * b}

private theorem word_cost_iff {c : α → ℝ} {b : ℝ}
    (hc : ∀ a, b ≤ c a) {n : ℕ} (w : Fin n → α) :
    (∑ i, c (w i)) ≤ (n : ℝ) * b ↔ ∀ i, c (w i) = b := by
  classical
  constructor
  · intro h i
    have hz : (∑ j, (c (w j) - b)) ≤ 0 := by
      simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] using (sub_nonpos.mpr h)
    have hi : c (w i) - b ≤ ∑ j, (c (w j) - b) :=
      Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hc (w j))) (Finset.mem_univ i)
    exact le_antisymm (sub_nonpos.mp (hi.trans hz)) (hc (w i))
  · intro h
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, le_refl]

-- This equivalence does not change any underlying input letter. In
-- particular its two directions also transport deterministic encoders.
private def wordEquiv {c : α → ℝ} {b : ℝ} (hc : ∀ a, b ≤ c a) (n : ℕ) :
    AllowedWord c b n ≃ (Fin n → MinLetter c b) where
  toFun w i := ⟨w.val i, (word_cost_iff hc w.val).mp w.property i⟩
  invFun u :=
    ⟨fun i => (u i).val, (word_cost_iff hc _).mpr (fun i => (u i).property)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext (fun _ => Subtype.ext rfl)

private noncomputable def decoded (enc : M → PMF I) (W : I → PMF Y)
    (dec : Y → PMF M) (m : M) : PMF M :=
  ((enc m).bind W).bind dec

private noncomputable def uniformSuccess {k : ℕ}
    (T : Fin (k + 1) → PMF (Fin (k + 1))) : ℝ :=
  (∑ m, ((T m) m).toReal) / ((k + 1 : ℕ) : ℝ)

private theorem sum_real_pmf {J : Type*} [Fintype J] (q : PMF J) :
    (∑ j, (q j).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun j _ => q.apply_ne_top j),
    ← tsum_fintype (L := .unconditional J), q.tsum_coe, ENNReal.toReal_one]

end MinimumCostChannel

open MinimumCostChannel

variable {α Y M : Type*}


private theorem face {n : ℕ} (c : α → ℝ) (b : ℝ)
    (hc : ∀ a, b ≤ c a) (W : (Fin n → α) → PMF Y) (dec : Y → PMF M) :
    Set.range (fun enc : M → PMF (AllowedWord c b n) =>
      decoded enc (fun w => W w.val) dec) =
    Set.range (fun enc : M → PMF (Fin n → MinLetter c b) =>
      decoded enc (fun u => W (fun i => (u i).val)) dec) := by
  let e := MinimumCostChannel.wordEquiv hc n
  apply Set.ext
  intro T
  constructor
  · rintro ⟨enc, rfl⟩
    refine ⟨fun m => (enc m).map e, ?_⟩
    funext m
    simp only [decoded, PMF.bind_map, Function.comp_def]; rfl
  · rintro ⟨enc, rfl⟩
    refine ⟨fun m => (enc m).map e.symm, ?_⟩
    funext m
    simp only [decoded, PMF.bind_map, Function.comp_def]; rfl


private theorem empty_face {c : α → ℝ} {b : ℝ} {n : ℕ}
    (hn : 0 < n) (hc : ∀ a, b < c a) : IsEmpty (AllowedWord c b n) := by
  refine ⟨fun w => ?_⟩
  let i : Fin n := ⟨0, hn⟩
  have hi : c (w.val i) = b :=
    (MinimumCostChannel.word_cost_iff (fun a => (hc a).le) w.val).mp w.property i
  exact (hc (w.val i)).ne' hi


private theorem singleton_success {n k : ℕ} (c : α → ℝ) (a₀ : α)
    (hmin : ∀ a, c a₀ ≤ c a)
    (hunique : ∀ a, c a = c a₀ → a = a₀)
    (W : (Fin n → α) → PMF Y) (dec : Y → PMF (Fin (k + 1)))
    (enc : Fin (k + 1) → PMF (AllowedWord c (c a₀) n)) :
    uniformSuccess (decoded enc (fun w => W w.val) dec) =
      1 / ((k + 1 : ℕ) : ℝ) := by
  let w₀ : Fin n → α := fun _ => a₀
  have hrow :
      (fun w : AllowedWord c (c a₀) n => W w.val) =
        (fun _ : AllowedWord c (c a₀) n => W w₀) := by
    funext w
    apply congrArg W
    funext i
    exact hunique _ ((MinimumCostChannel.word_cost_iff hmin w.val).mp w.property i)
  let q : PMF (Fin (k + 1)) := (W w₀).bind dec
  have hdecoded (m : Fin (k + 1)) :
      decoded enc (fun w => W w.val) dec m = q := by
    unfold decoded
    rw [hrow, PMF.bind_const]
  unfold uniformSuccess
  simp only [hdecoded, MinimumCostChannel.sum_real_pmf]

/-- **At the minimum cost only the minimizing letters can transmit information.**
Let every letter cost at least $b$. For any blocklength, any channel from input words to an
output, and any randomized decoder, the attainable conditional decoded laws are unchanged if
encoders of total word cost at most $nb$ are restricted to strings of cost-$b$ letters.
If all costs exceed $b$, no word is allowed at positive length. If precisely one letter
attains $b$, every encoder and decoder succeeds on uniform messages with probability $1/M$
for $M>0$. Encoders may randomize; the cost limit applies to every word they can send.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.23(a–c), (IV.6)–(IV.8), p. 466, asks for the
capacity at the cost boundary of a stationary memoryless channel. The finite-block reduction
for arbitrary block channels and the exact uniform-message success are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem minimum_cost_channel_face {n : ℕ} (c : α → ℝ) (b : ℝ) (hc : ∀ a, b ≤ c a)
    (W : (Fin n → α) → PMF Y) (dec : Y → PMF M) :
    let A := {w : Fin n → α // (∑ i,c (w i)) ≤ (n : ℝ)*b}
    let F := {a : α // c a = b}
    (Set.range (fun enc : M → PMF A => fun m => ((enc m).bind (fun w => W w.val)).bind dec) =
      Set.range (fun enc : M → PMF (Fin n → F) => fun m =>
        ((enc m).bind (fun w => W (fun i => (w i).val))).bind dec)) ∧
      (0 < n → (∀ a, b < c a) → IsEmpty A) ∧
      ∀ a₀ : α, c a₀ = b → (∀ a, c a = b → a = a₀) → ∀ k : ℕ,
        ∀ (enc : Fin (k+1) → PMF A) (D : Y → PMF (Fin (k+1))),
          (∑ m, ((((enc m).bind (fun w => W w.val)).bind D) m).toReal) / (k+1 : ℕ) =
            1 / ((k+1 : ℕ):ℝ) := by
  intro A F
  refine ⟨face c b hc W dec, fun hn h => empty_face hn h, ?_⟩
  intro a₀ eq hu k enc D;subst b
  exact singleton_success c a₀ hc hu W D enc

end InformationTheory
