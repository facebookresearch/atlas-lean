/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

@[expose] public section

section
namespace MetaMathlibExt

namespace Kurosaki

private def kurS01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def kurS12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private def kurTau : ℕ → Equiv.Perm (Fin 3)
  | 0 => kurS01
  | 1 => 1
  | _ + 1 + 1 => kurS12

private def kurGam : ℕ → Equiv.Perm (Fin 3)
  | 0 => 1
  | n + 1 => kurS01 * kurGam ((n + 1) / 3) * kurTau ((n + 1) % 3)
termination_by n => n
decreasing_by
  simp_wf
  omega

private def kurSigFn : Fin 3 → Fin 3 := fun a => if a.val = 0 then 1 else if a.val = 1 then 0 else 2
private def kurRhoFn : Fin 3 → Fin 3 := fun a => if a.val = 1 then 2 else if a.val = 2 then 1 else 0

private def kurW : ℕ → List (Fin 3) := fun n => Nat.rec (motive := fun _ => List (Fin 3))
    [(1 : Fin 3)]
  (fun _ ih => (List.map kurSigFn ih ++ ih) ++ List.map kurRhoFn ih) n

private theorem kurGam_zero : kurGam 0 = 1 := by
  rw [kurGam]

private theorem kurGam_succ (n : ℕ) :
    kurGam (n + 1) = kurS01 * kurGam ((n + 1) / 3) * kurTau ((n + 1) % 3) := by
  rw [kurGam]

private theorem kurS01_sq : kurS01 * kurS01 = 1 := Equiv.swap_mul_self 0 1

private theorem kurGam_three_mul_add (k d : ℕ) (hd : d < 3) :
    kurGam (3 * k + d) = kurS01 * kurGam k * kurTau d := by
  cases hn : 3 * k + d with
  | zero =>
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ d = 0 := by omega
    simp [kurGam_zero, kurTau, kurS01_sq]
  | succ n => rw [kurGam_succ, show (n + 1) / 3 = k by omega, show (n + 1) % 3 = d by omega]

/-- For `d < 3` and `k < 3 ^ n`, the leading ternary digit `d` of `d * 3 ^ n + k` acts on the
normalized value `kurS01 ^ n * kurGam k` as `kurTau d`. -/
private theorem kurGam_digit (n d k : ℕ) (hd : d < 3) (hk : k < 3 ^ n) :
    kurS01 ^ (n + 1) * kurGam (d * 3 ^ n + k) = kurTau d * (kurS01 ^ n * kurGam k) := by
  have hs : ∀ (n : ℕ) (g : Equiv.Perm (Fin 3)),
      kurS01 ^ (n + 1) * (kurS01 * g) = kurS01 ^ n * g := fun n g => by
    rw [pow_succ, mul_assoc, ← mul_assoc kurS01, kurS01_sq, one_mul]
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by simpa using hk
    simpa [kurGam_zero, ← mul_assoc, kurS01_sq] using
      congrArg (kurS01 * ·) (kurGam_three_mul_add 0 d hd)
  | succ n ih =>
    have hr : k % 3 < 3 := Nat.mod_lt k (by omega)
    have h3 : d * 3 ^ (n + 1) = 3 * (d * 3 ^ n) := by ring
    have hγ := kurGam_three_mul_add (k / 3) (k % 3) hr
    rw [Nat.div_add_mod] at hγ
    rw [show d * 3 ^ (n + 1) + k = 3 * (d * 3 ^ n + k / 3) + k % 3 by omega,
      kurGam_three_mul_add _ _ hr, hγ, mul_assoc, mul_assoc, hs, hs, ← mul_assoc,
      ih _ (by omega), mul_assoc, mul_assoc]

/-- The word `kurW n` lists the letters `(kurS01 ^ n * kurGam k) 1` for `k < 3 ^ n`. -/
private theorem kurW_eq (n : ℕ) :
    kurW n = (List.range (3 ^ n)).map fun k => (kurS01 ^ n * kurGam k) 1 := by
  induction n with
  | zero => simp [kurGam_zero, kurW]
  | succ n ih =>
    have hW : kurW (n + 1) = ((kurW n).map (kurTau 0) ++ (kurW n).map (kurTau 1)) ++
        (kurW n).map (kurTau 2) := by
      rw [show ⇑(kurTau 0) = kurSigFn by decide, show ⇑(kurTau 1) = id from rfl,
        show ⇑(kurTau 2) = kurRhoFn by decide, List.map_id]
      rfl
    have hd : ∀ d < 3, (kurW n).map (kurTau d) = (List.range (3 ^ n)).map fun k =>
        (kurS01 ^ (n + 1) * kurGam (d * 3 ^ n + k)) 1 := by
      intro d hd
      rw [ih, List.map_map]
      refine List.map_congr_left fun k hk => ?_
      rw [kurGam_digit n d k hd (List.mem_range.mp hk)]
      rfl
    rw [hW, hd 0 (by omega), hd 1 (by omega), hd 2 (by omega),
      show 3 ^ (n + 1) = 3 ^ n + 3 ^ n + 3 ^ n by ring, List.range_add, List.range_add]
    simp [Function.comp_def, two_mul]

private theorem kurW_length (n : ℕ) : (kurW n).length = 3 ^ n := by
  simp [kurW_eq]

private theorem kurW_get (n : ℕ) (k : ℕ) (hk : k < 3 ^ n) :
    (kurW n)[k]? = some ((kurS01 ^ n * kurGam k) (1 : Fin 3)) := by
  simp [kurW_eq, hk]

/-- step(k) = γ(k)⁻¹·γ(k+1) -/
private def kurStep (k : ℕ) : Equiv.Perm (Fin 3) := (kurGam k)⁻¹ * kurGam (k + 1)

private theorem kurGam_step (k : ℕ) : kurGam (k + 1) = kurGam k * kurStep k :=
  (mul_inv_cancel_left _ _).symm

/-- For `d < 2`, the step at `3 * j + d` is the quotient of consecutive `kurTau` values. -/
private theorem kurStep_three_mul_add (j d : ℕ) (hd : d < 2) :
    kurStep (3 * j + d) = (kurTau d)⁻¹ * kurTau (d + 1) := by
  rw [kurStep, add_assoc, kurGam_three_mul_add j d (by omega),
    kurGam_three_mul_add j (d + 1) (by omega)]
  simp [mul_assoc]

/-- The step at a position `t` with `t % 3 = 0` is `kurS01`. -/
private theorem kurStep_of_mod_zero (t : ℕ) (h : t % 3 = 0) : kurStep t = kurS01 := by
  rw [← Nat.div_add_mod t 3, h, kurStep_three_mul_add _ 0 (by omega)]
  decide

/-- The step at a position `t` with `t % 3 = 1` is `kurS12`. -/
private theorem kurStep_of_mod_one (t : ℕ) (h : t % 3 = 1) : kurStep t = kurS12 := by
  rw [← Nat.div_add_mod t 3, h, kurStep_three_mul_add _ 1 (by omega)]
  decide

private theorem kurStep_mem (k : ℕ) : kurStep k = kurS01 ∨ kurStep k = kurS12 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain h | h | h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    · exact .inl (kurStep_of_mod_zero k h)
    · exact .inr (kurStep_of_mod_one k h)
    · obtain ⟨j, rfl⟩ : ∃ j, k = 3 * j + 2 := ⟨k / 3, by omega⟩
      have e : kurStep (3 * j + 2) = (kurTau 2)⁻¹ * kurStep j * kurTau 0 := by
        rw [kurStep, show 3 * j + 2 + 1 = 3 * (j + 1) + 0 by omega,
          kurGam_three_mul_add _ 0 (by omega), kurGam_step j, kurGam_three_mul_add _ 2 (by omega)]
        simp [mul_assoc]
      rw [e]
      obtain hs | hs := ih j (by omega) <;> rw [hs] <;> decide

private theorem kurStep_eq_of_next {a q : ℕ} (h1 : kurGam a = kurGam (a + q))
    (h2 : kurGam (a + 1) = kurGam (a + 1 + q)) : kurStep a = kurStep (a + q) := by
  rw [kurStep, kurStep, h1, h2, add_right_comm]

private theorem kurGam_rep_transfer {s m r k d t : ℕ}
    (hG : ∀ i, i + 3 * r < m → kurGam (s + i) = kurGam (s + i + 3 * r))
    (htd : t = 3 * k + d) (hd : d < 3) (hst : s ≤ t) (htm : t + 3 * r < s + m) :
    kurGam k = kurGam (k + r) := by
  have h1 := hG (t - s) (by omega)
  rw [show s + (t - s) + 3 * r = 3 * (k + r) + d by omega, show s + (t - s) = 3 * k + d by omega,
    kurGam_three_mul_add k d hd, kurGam_three_mul_add (k + r) d hd] at h1
  exact mul_left_cancel (mul_right_cancel h1)

private theorem kurGam_rep_desubst (r s m : ℕ) (hr : 1 ≤ r) (hm : 3 * r < m)
    (hG : ∀ i, i + 3 * r < m → kurGam (s + i) = kurGam (s + i + 3 * r)) :
    (∀ i, i + r < (s + m - 1) / 3 - s / 3 + 1 → kurGam (s / 3 + i) = kurGam (s / 3 + i + r))
    ∧ m ≤ 3 * ((s + m - 1) / 3 - s / 3 + 1) :=
  ⟨fun i hi => kurGam_rep_transfer hG (t := max s (3 * (s / 3 + i)))
    (d := s - 3 * (s / 3 + i)) (by omega) (by omega) (by omega) (by omega), by omega⟩

private theorem kurGam_rep_short (q s m : ℕ) (hq3 : q % 3 ≠ 0)
    (hG : ∀ i, i + q < m → kurGam (s + i) = kurGam (s + i + q)) :
    m ≤ q + 3 := by
  by_contra hcon
  -- compare the steps at the position congruent to `q - 1` modulo `3`
  have hst := kurStep_eq_of_next (hG ((2 * s + q + 2) % 3) (by omega))
    (hG ((2 * s + q + 2) % 3 + 1) (by omega))
  obtain h | h : q % 3 = 1 ∨ q % 3 = 2 := by omega
  · rw [kurStep_of_mod_zero _ (by omega), kurStep_of_mod_one _ (by omega)] at hst
    exact absurd hst (by decide)
  · rw [kurStep_of_mod_one _ (by omega), kurStep_of_mod_zero _ (by omega)] at hst
    exact absurd hst (by decide)

private theorem kurGam_rep_one (s m : ℕ)
    (hG : ∀ i, i + 1 < m → kurGam (s + i) = kurGam (s + i + 1)) : m ≤ 1 := by
  by_contra hcon
  have h1 : kurStep s = 1 := by
    rw [kurStep, ← show kurGam s = kurGam (s + 1) from hG 0 (by omega), inv_mul_cancel]
  obtain hs | hs := kurStep_mem s <;> exact absurd (hs.symm.trans h1) (by decide)

private theorem kurGam_rep_two (s m : ℕ)
    (hG : ∀ i, i + 2 < m → kurGam (s + i) = kurGam (s + i + 2)) : m ≤ 3 := by
  by_contra hcon
  have g0 : kurGam s = kurGam (s + 2) := hG 0 (by omega)
  have e1 : kurStep s * kurStep (s + 1) = 1 := by simp [kurStep, g0]
  have e2 : kurStep s = kurStep (s + 2) := kurStep_eq_of_next g0 (hG 1 (by omega))
  obtain hs | hs | hs : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  · rw [kurStep_of_mod_zero s hs, kurStep_of_mod_one (s + 1) (by omega)] at e1
    exact absurd e1 (by decide)
  · rw [kurStep_of_mod_one s hs, kurStep_of_mod_zero (s + 2) (by omega)] at e2
    exact absurd e2 (by decide)
  · rw [e2, kurStep_of_mod_one (s + 2) (by omega), kurStep_of_mod_zero (s + 1) (by omega)] at e1
    exact absurd e1 (by decide)

private theorem kurGam_rep_bound (q s m : ℕ) (hq : 1 ≤ q)
    (hG : ∀ i, i + q < m → kurGam (s + i) = kurGam (s + i + q)) : 4 * m ≤ 7 * q := by
  induction q using Nat.strong_induction_on generalizing s m with
  | _ q ih =>
    by_cases hmle : m ≤ q
    · omega
    by_cases hq0 : q % 3 = 0
    · obtain ⟨r, rfl⟩ : ∃ r, q = 3 * r := ⟨q / 3, by omega⟩
      obtain ⟨hGM, hmM⟩ := kurGam_rep_desubst r s m (by omega) (by omega) hG
      have ihM := ih r (by omega) _ _ (by omega) hGM
      omega
    · have hm3 := kurGam_rep_short q s m hq0 hG
      obtain rfl | rfl | hq4 : q = 1 ∨ q = 2 ∨ 4 ≤ q := by omega
      · have hm1 := kurGam_rep_one s m hG
        omega
      · have hm2 := kurGam_rep_two s m hG
        omega
      · omega

/-- N8(a): two agreeing letters determine a permutation of `Fin 3`. -/
private theorem kurPerm3_twopt : ∀ a b : Equiv.Perm (Fin 3), ∀ x y : Fin 3,
    x ≠ y → a x = b x → a y = b y → a = b := by decide

/-- N8(b): left-boundary lift through a step in {σ, ρ}. -/
private theorem kurPerm3_liftL : ∀ a b D D' : Equiv.Perm (Fin 3), ∀ x : Fin 3,
    (D = kurS01 ∨ D = kurS12) → (D' = kurS01 ∨ D' = kurS12) →
    a * D = b * D' → a x = b x → a = b := by decide

/-- N8(c): one letter determines the step in {σ, ρ}. -/
private theorem kurPerm3_stepdet : ∀ a D D' : Equiv.Perm (Fin 3), ∀ x : Fin 3,
    (D = kurS01 ∨ D = kurS12) → (D' = kurS01 ∨ D' = kurS12) →
    (a * D) x = (a * D') x → D = D' := by decide

/-- The six possible 3-blocks. -/
private def kurPerms6 : List (List (Fin 3)) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

private theorem kurPerm3_mem6 : ∀ g : Equiv.Perm (Fin 3), [g 0, g 1, g 2] ∈ kurPerms6 := by decide

/-- ω, the infinite ternary word: ω(k) = γ(k)(1). -/
private def kurWord (k : ℕ) : Fin 3 := kurGam k 1

/-- ORep(s, m, p): ω agrees with its p-shift on the window starting at s. -/
private def ORep (s m p : ℕ) : Prop :=
  ∀ i : ℕ, i + p < m → kurWord (s + i) = kurWord (s + i + p)

private theorem kurTau_apply_one : ∀ d : Fin 3, kurTau d.val 1 = d := by decide

/-- N9(i): block formula. -/
private theorem kurWord_block (k : ℕ) (d : Fin 3) :
    kurWord (3 * k + d.val) = kurS01 (kurGam k d) := by
  rw [kurWord, kurGam_three_mul_add k d.val d.2, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    kurTau_apply_one d]

/-- N9(ii): lift an ω-repetition of period 3q to a γ-repetition of period q. -/
private theorem kurWord_rep_lift (q s m : ℕ) (hm : 3 * q + 3 ≤ m)
    (h : ORep s m (3 * q)) :
    (∀ i, i + q < (s + (m - 3 * q) - 1) / 3 - s / 3 + 1 + q →
      kurGam (s / 3 + i) = kurGam (s / 3 + i + q)) ∧
    m ≤ 3 * ((s + (m - 3 * q) - 1) / 3 - s / 3 + 1 + q) := by
  -- one letter of a block inside the range
  have hlet : ∀ (k : ℕ) (d : Fin 3), s ≤ 3 * k + d.val → 3 * k + d.val + 3 * q < s + m →
      kurGam k d = kurGam (k + q) d := by
    intro k d h1 h2
    have e := h (3 * k + d.val - s) (by omega)
    rw [show s + (3 * k + d.val - s) + 3 * q = 3 * (k + q) + d.val by omega,
      show s + (3 * k + d.val - s) = 3 * k + d.val by omega, kurWord_block, kurWord_block] at e
    exact kurS01.injective e
  -- two letters of a block inside the range
  have htwo : ∀ (k : ℕ) (d e : Fin 3), d.val < e.val → s ≤ 3 * k + d.val →
      3 * k + e.val + 3 * q < s + m → kurGam k = kurGam (k + q) := fun k d e hde h1 h2 =>
    kurPerm3_twopt _ _ d e (Fin.ne_of_lt hde) (hlet k d h1 (by omega)) (hlet k e (by omega) h2)
  refine ⟨fun i hi => ?_, by omega⟩
  generalize hk : s / 3 + i = k
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ | hs | hs : (s ≤ 3 * k ∧ 3 * k + 1 + 3 * q < s + m) ∨
      (s ≤ 3 * k + 1 ∧ 3 * k + 2 + 3 * q < s + m) ∨ s = 3 * k + 2 ∨
      s + m = 3 * k + 3 * q + 1 := by omega
  · exact htwo k 0 1 (by decide) h1 h2
  · exact htwo k 1 2 (by decide) h1 h2
  · -- left boundary: only position 3k+2 meets the range
    refine kurPerm3_liftL _ _ _ _ 2 (kurStep_mem k) (kurStep_mem (k + q)) ?_
      (hlet k 2 (by omega) (by omega))
    rw [← kurGam_step, ← kurGam_step, add_right_comm]
    exact htwo (k + 1) 0 1 (by decide) (by omega) (by omega)
  · -- right boundary: only position 3k meets the range
    obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    have hc := hlet (c + 1) 0 (by omega) (by omega)
    have hc' := htwo c 1 2 (by decide) (by omega) (by omega)
    rw [add_right_comm, kurGam_step, kurGam_step, ← hc'] at hc ⊢
    rw [kurPerm3_stepdet _ _ _ _ (kurStep_mem _) (kurStep_mem _) hc]

/-- The 3-block of ω at k. -/
private def kurBlock (k : ℕ) : List (Fin 3) :=
  [kurWord (3 * k), kurWord (3 * k + 1), kurWord (3 * k + 2)]

/-- Step bit: true iff the step is ρ. -/
private def kurStepBit (k : ℕ) : Bool := decide (kurStep k = kurS12)

/-- How a step transforms a block. -/
private def kurStepBlock : Bool → List (Fin 3) → List (Fin 3)
  | false, [x, y, z] => [y, x, z]
  | true, [x, y, z] => [x, z, y]
  | _, l => l

/-- Step bits from k to k+K-1. -/
private def kurBits : ℕ → ℕ → List Bool
  | _, 0 => []
  | k, K + 1 => kurStepBit k :: kurBits (k + 1) K

/-- Local model of a 3(K+1)-letter window of ω. -/
private def kurModelWin : List (Fin 3) → List Bool → List (Fin 3)
  | b, [] => b
  | b, t :: ts => b ++ kurModelWin (kurStepBlock t b) ts

/-- Step-pattern validity. -/
private def kurPatternOK (e : ℕ) (ts : List Bool) : Bool :=
  List.all (List.range ts.length) (fun i =>
    if (e + i) % 3 = 0 then ts[i]? == some false
    else if (e + i) % 3 = 1 then ts[i]? == some true else true)

private theorem kurBlock_eq (k : ℕ) :
    kurBlock k = [kurS01 (kurGam k 0), kurS01 (kurGam k 1), kurS01 (kurGam k 2)] := by
  rw [← kurWord_block, ← kurWord_block, ← kurWord_block]
  rfl

private theorem kurStepBlock_block (k : ℕ) :
    kurStepBlock (kurStepBit k) (kurBlock k) = kurBlock (k + 1) := by
  rw [kurBlock_eq, kurBlock_eq, kurGam_step, kurStepBit]
  obtain hs | hs := kurStep_mem k <;> rw [hs] <;> rfl

private theorem kurBits_length (k K : ℕ) : (kurBits k K).length = K := by
  induction K generalizing k with
  | zero => rfl
  | succ K ih => rw [kurBits, List.length_cons, ih]

private theorem kurBits_get (k K i : ℕ) (hi : i < K) :
    (kurBits k K)[i]? = some (kurStepBit (k + i)) := by
  induction K generalizing k i with
  | zero => omega
  | succ K ih =>
    cases i with
    | zero => rfl
    | succ i => rw [kurBits, List.getElem?_cons_succ, ih _ _ (by omega), add_assoc, add_comm 1]

/-- N10(a): letter `n` after position `s` of ω, read in the model window of `K + 1` blocks from
block `s / 3`, when `s % 3 + n < 3 * (K + 1)`. -/
private theorem kurWord_window (s K n : ℕ) (hn : s % 3 + n < 3 * (K + 1)) :
    (kurModelWin (kurBlock (s / 3)) (kurBits (s / 3) K))[s % 3 + n]? =
      some (kurWord (s + n)) := by
  have hwin : ∀ k j, j < 3 * (K + 1) →
      (kurModelWin (kurBlock k) (kurBits k K))[j]? = some (kurWord (3 * k + j)) := by
    clear hn
    induction K with
    | zero => intro k j hj; interval_cases j <;> rfl
    | succ K ih =>
      intro k j hj
      match j with
      | 0 | 1 | 2 => rfl
      | j + 3 =>
        change (kurModelWin (kurStepBlock (kurStepBit k) (kurBlock k)) (kurBits (k + 1) K))[j]? = _
        rw [kurStepBlock_block, ih _ _ (by omega), show 3 * (k + 1) + j = 3 * k + (j + 3) by omega]
  rw [hwin _ _ hn, show 3 * (s / 3) + (s % 3 + n) = s + n by omega]

/-- N10(b): the step bits satisfy the pattern. -/
private theorem kurPatternOK_bits (k K : ℕ) : kurPatternOK (k % 3) (kurBits k K) = true := by
  simp only [kurPatternOK, List.all_eq_true]
  intro i hi
  rw [List.mem_range, kurBits_length] at hi
  rw [kurBits_get k K i hi, show (k % 3 + i) % 3 = (k + i) % 3 by omega]
  split_ifs with h0 h1
  · rw [kurStepBit, kurStep_of_mod_zero _ h0]; decide
  · rw [kurStepBit, kurStep_of_mod_one _ h1]; decide
  · rfl

/-- N10(c): every block is one of the six permutations. -/
private theorem kurBlock_mem (k : ℕ) : kurBlock k ∈ kurPerms6 := by
  rw [kurBlock_eq]
  exact kurPerm3_mem6 (kurS01 * kurGam k)

/-- Mark of a position: agreement at +2 (weight 1) and +3 (weight 2). -/
private def kurMark (x : List (Fin 3)) (i : ℕ) : ℕ :=
  (if x[i]? = x[i + 2]? then 1 else 0) + (if x[i]? = x[i + 3]? then 2 else 0)

/-- Phase detection on a 9-letter window. -/
private def kurPhase9 (x : List (Fin 3)) : ℕ :=
  match [1, 2, 3, 4, 5].find? (fun i => kurMark x i != (kurMark x (i - 1) + 1) % 3) with
  | some i => (3 - i % 3) % 3
  | none => 0

/-- N11(a): finite synchronization table. -/
private def kurSyncCheck : Bool :=
  decide (∀ b ∈ kurPerms6, ∀ e ∈ List.range 3, ∀ t0 t1 t2 : Bool,
    kurPatternOK e [t0, t1, t2] = true → ∀ d ∈ List.range 3,
    kurPhase9 (((kurModelWin b [t0, t1, t2]).drop d).take 9) = d)

private theorem kurWord_sync_table : kurSyncCheck = true := by decide

/-- N11(b): phase recovery for ω. -/
private theorem kurPhase9_window (s : ℕ) :
    kurPhase9 ((List.range 9).map (fun i => kurWord (s + i))) = s % 3 := by
  have hmod : ∀ t, t % 3 ∈ List.range 3 := fun t => List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have htab : kurPhase9 (((kurModelWin (kurBlock (s / 3)) (kurBits (s / 3) 3)).drop
      (s % 3)).take 9) = s % 3 :=
    of_decide_eq_true kurWord_sync_table _ (kurBlock_mem _) _ (hmod _) _ _ _
      (kurPatternOK_bits (s / 3) 3) _ (hmod _)
  convert htab using 2
  refine List.ext_getElem? fun n => ?_
  by_cases hn : n < 9
  · simp [hn, kurWord_window s 3 n (by omega)]
  · simp [hn]

/-- N11(c): non-multiple-of-3 periods give m ≤ p + 8. -/
private theorem kurWord_rep_nomod (p s m : ℕ) (hp3 : p % 3 ≠ 0) (h : ORep s m p) :
    m ≤ p + 8 := by
  by_contra hcon
  have hlists : (List.range 9).map (fun i => kurWord (s + i)) =
      (List.range 9).map fun i => kurWord (s + p + i) :=
    List.map_congr_left fun n hn => by
      rw [h n (by have := List.mem_range.mp hn; omega), add_right_comm]
  have e1 := kurPhase9_window s
  rw [hlists, kurPhase9_window] at e1
  omega

/-- N12(a): one row of the finite table: some index disagrees. -/
private def kurSmallRow (b : List (Fin 3)) (ts : List Bool) (d p : ℕ) : Bool :=
  List.any (List.range (7 * p / 4 + 1 - p)) (fun i =>
    decide (¬((kurModelWin b ts)[d + i]? = (kurModelWin b ts)[d + i + p]?)))

/-- N12(a): finite table for the seven small periods. -/
private def kurSmallCheck : Bool :=
  List.all kurPerms6 (fun b =>
    List.all (List.range 3) (fun e =>
      List.all [false, true] (fun t0 =>
        List.all [false, true] (fun t1 =>
          List.all [false, true] (fun t2 =>
            List.all [false, true] (fun t3 =>
              List.all [false, true] (fun t4 =>
                List.all [false, true] (fun t5 =>
                  List.all (List.range 3) (fun d =>
                    List.all [1, 2, 4, 5, 7, 8, 10] (fun p =>
                      if kurPatternOK e [t0, t1, t2, t3, t4, t5]
                      then kurSmallRow b [t0, t1, t2, t3, t4, t5] d p
                      else true))))))))))

private theorem kurWord_small_table : kurSmallCheck = true := by decide

private theorem kurSmallCheck_apply (b : List (Fin 3)) (e : ℕ) (t0 t1 t2 t3 t4 t5 : Bool)
    (d p : ℕ) (hb : b ∈ kurPerms6) (he : e < 3)
    (hpat : kurPatternOK e [t0, t1, t2, t3, t4, t5] = true) (hd : d < 3)
    (hmem : p ∈ [1, 2, 4, 5, 7, 8, 10]) :
    kurSmallRow b [t0, t1, t2, t3, t4, t5] d p = true := by
  have hB : ∀ t, t ∈ [false, true] := by decide
  have h := kurWord_small_table
  simp only [kurSmallCheck, List.all_eq_true] at h
  have h10 := h b hb e (List.mem_range.mpr he) t0 (hB _) t1 (hB _) t2 (hB _) t3 (hB _) t4 (hB _)
    t5 (hB _) d (List.mem_range.mpr hd) p hmem
  rwa [ite_eq_left hpat] at h10

/-- N12(b): the seven small periods satisfy the bound. -/
private theorem kurWord_rep_small_conseq (p s m : ℕ) (hmem : p ∈ [1, 2, 4, 5, 7, 8, 10])
    (h : ORep s m p) : 4 * m ≤ 7 * p := by
  by_contra hcon
  have hp10 := (by decide : ∀ p ∈ [1, 2, 4, 5, 7, 8, 10], 1 ≤ p ∧ p ≤ 10) p hmem
  have htab : kurSmallRow (kurBlock (s / 3)) (kurBits (s / 3) 6) (s % 3) p = true :=
    kurSmallCheck_apply _ _ _ _ _ _ _ _ _ p (kurBlock_mem _) (Nat.mod_lt _ (by omega))
      (kurPatternOK_bits (s / 3) 6) (Nat.mod_lt _ (by omega)) hmem
  simp only [kurSmallRow, List.any_eq_true, List.mem_range, decide_eq_true_eq] at htab
  obtain ⟨i, hi, hne⟩ := htab
  rw [add_assoc, kurWord_window s 6 i (by omega), kurWord_window s 6 (i + p) (by omega),
    h i (by omega), add_assoc] at hne
  exact hne rfl

/-- N13: every ω-repetition satisfies 4m ≤ 7p. -/
private theorem kurWord_rep_bound (p s m : ℕ) (hp : 1 ≤ p) (h : ORep s m p) :
    4 * m ≤ 7 * p := by
  by_cases h3 : p % 3 = 0
  · obtain ⟨q, rfl⟩ : ∃ q, p = 3 * q := ⟨p / 3, by omega⟩
    by_cases hm2 : m ≤ 3 * q + 2
    · omega
    · obtain ⟨hG, hmM⟩ := kurWord_rep_lift q s m (by omega) h
      have hN7 := kurGam_rep_bound q _ _ (by omega) hG
      omega
  · by_cases h11 : 11 ≤ p
    · have hm8 := kurWord_rep_nomod p s m h3 h
      omega
    · refine kurWord_rep_small_conseq p s m ?_ h
      interval_cases p <;> first | decide | omega

end Kurosaki

/--
**Kurosaki's words are $(7/4)^+$-power-free.** On the alphabet $\{1, 2, 3\}$, let $\sigma$ be the
permutation that swaps $1$ and $2$ and fixes $3$, let $\rho$ be the permutation that swaps $2$ and
$3$ and fixes $1$, and for a finite word $w$ let $\varphi(w) = \sigma(w)\,w\,\rho(w)$, where
$\sigma(w)$ and $\rho(w)$ apply the permutation to each letter of $w$. Call $p \ge 1$ a period of
a finite word $u = u_0 u_1 \cdots$ when $u_i = u_{i+p}$ for every $i$ with $i + p < |u|$. For every
$n \ge 1$, every factor $u$ of the word $\varphi^n(2)$ and every period $p$ of $u$ satisfy
$4|u| \le 7p$; that is, every factor of $\varphi^n(2)$ has exponent at most $7/4$.

Proves `Wanted` entry `kurosaki_phi_pow_power_free`.

Source: Serina Camungol and Narad Rampersad, "Concerning Kurosaki's
Squarefree Word," Journal of Integer Sequences 16 (2013), Article
13.9.4, Theorem (label 7/4powerfree), lines 184–188, with the
σ/ρ/φ definitions at lines 116–124,
https://cs.uwaterloo.ca/journals/JIS/VOL16/Camungol/ramper4.tex
-/
theorem kurosaki_phi_pow_power_free :
    let sigma : Fin 3 → Fin 3 := fun a => if a.val = 0 then 1 else if a.val = 1 then 0 else 2;
    let rho : Fin 3 → Fin 3 := fun a => if a.val = 1 then 2 else if a.val = 2 then 1 else 0;
    let phiW : List (Fin 3) → List (Fin 3) := fun a => (List.map sigma a) ++ a ++ (List.map rho a);
    let W : Nat → List (Fin 3) := fun n => Nat.rec (motive := fun _ => List (Fin 3)) [(1 : Fin 3)]
      (fun _ ih => phiW ih) n;
    ∀ n : Nat, 1 ≤ n → ∀ w l1 l2 : List (Fin 3), W n = l1 ++ w ++ l2 → ∀ p : Nat, 0 < p →
      (∀ i : Nat, i + p < List.length w → w[i]? = w[i + p]?) → 4 * List.length w ≤ 7 * p := by
  intro sigma rho phiW W n hn w l1 l2 h p hp hper
  replace h : Kurosaki.kurW n = l1 ++ w ++ l2 := h
  have hlen := Kurosaki.kurW_length n
  rw [h, List.length_append, List.length_append] at hlen
  have hget : ∀ i < w.length, w[i]? = some ((Kurosaki.kurS01 ^ n *
      Kurosaki.kurGam (l1.length + i)) 1) := by
    intro i hi
    rw [← Kurosaki.kurW_get n _ (by omega), h, List.getElem?_append_left (by simpa using hi),
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  refine Kurosaki.kurWord_rep_bound p l1.length w.length hp fun i hi => ?_
  have ep := hper i hi
  rw [hget i (by omega), hget (i + p) hi, ← add_assoc] at ep
  exact (Kurosaki.kurS01 ^ n).injective (Option.some_inj.mp ep)

end MetaMathlibExt
end
