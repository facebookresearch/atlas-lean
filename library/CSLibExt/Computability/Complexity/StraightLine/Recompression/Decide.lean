/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Deciding the equality of grammar-compressed strings by recompression
-/
module

public import CSLibExt.Computability.Complexity.StraightLine.Recompression.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deciding the equality of grammar-compressed strings by recompression

`recompEq G i j` appends two rules describing the strings of rules `i` and `j` of `G`, runs
polynomially many rounds of recompression, and compares the two short strings left. It decides
whether rules `i` and `j` describe the same string (`recompEq_eq`).
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine.Recompression

/-! ### Many rounds -/

/-- For `m ≥ 1`, `2 (m - 1) ^ m ≤ m ^ m`. -/
private theorem two_mul_pow_le {m : ℕ} (hm : 1 ≤ m) : 2 * (m - 1) ^ m ≤ m ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have key : ∀ n : ℕ, k ^ (n + 1) + (n + 1) * k ^ n ≤ (k + 1) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h₁ : (k + 1) ^ (n + 1 + 1) = (k + 1) ^ (n + 1) * (k + 1) := pow_succ _ _
      have h₂ : k ^ (n + 1) = k ^ n * k := pow_succ _ _
      have h₃ : k ^ (n + 1 + 1) = k ^ n * k * k := by rw [pow_succ, pow_succ]
      rw [h₁]
      calc k ^ (n + 1 + 1) + (n + 1 + 1) * k ^ (n + 1)
          ≤ (k ^ (n + 1) + (n + 1) * k ^ n) * (k + 1) := by
            rw [h₃, h₂]
            have : 0 ≤ (n + 1) * k ^ n := Nat.zero_le _
            nlinarith
        _ ≤ (k + 1) ^ (n + 1) * (k + 1) := Nat.mul_le_mul_right _ ih
  have h := key k
  have h₄ : k ^ (k + 1) = k ^ k * k := pow_succ _ _
  have h₅ : (k + 1) * k ^ k = k ^ k * k + k ^ k := by ring
  omega

theorem refsBelow_iterate_round {R : ℕ} {G : Grammar} (hG : RefsBelow R G) (t : ℕ) :
    RefsBelow R ((round R)^[t] G) := by
  induction t with
  | zero => exact hG
  | succ t ih => rw [Function.iterate_succ_apply']; exact refsBelow_round ih

theorem counts_iterate_round (R : ℕ) (G : Grammar) (t : ℕ) :
    symCount ((round R)^[t] G) ≤ symCount G + 4 * t * ntCount G ∧
      ntCount ((round R)^[t] G) ≤ ntCount G := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h₁, h₂⟩ := counts_round R ((round R)^[t] G)
    obtain ⟨ih₁, ih₂⟩ := ih
    constructor
    · have : 4 * (t + 1) * ntCount G = 4 * t * ntCount G + 4 * ntCount G := by ring
      have : 4 * ntCount ((round R)^[t] G) ≤ 4 * ntCount G := by omega
      omega
    · omega

/-- **Geometric shrinking over rounds.** -/
private theorem rootLen_iterate_round {R : ℕ} {G : Grammar} (hG : RefsBelow R G) {B : ℕ}
    (hB : 1 ≤ B) (t : ℕ) (hBt : ∀ s < t,
      (letterList (blockHalf R ((round R)^[s] G))).length.size ≤ B) :
    (2 * B) ^ t * (rootLen R ((round R)^[t] G) - 2) ≤ (2 * B - 1) ^ t * (rootLen R G - 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := round_rootLen (refsBelow_iterate_round hG t) hB (hBt t (by omega))
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    have ih' := ih fun s hs => hBt s (by omega)
    calc (2 * B) ^ t * (2 * B) * (rootLen R (round R ((round R)^[t] G)) - 2)
        = (2 * B) ^ t * (2 * B * (rootLen R (round R ((round R)^[t] G)) - 2)) := by ring
      _ ≤ (2 * B) ^ t * ((2 * B - 1) * (rootLen R ((round R)^[t] G) - 2)) :=
          Nat.mul_le_mul_left _ h
      _ = (2 * B - 1) * ((2 * B) ^ t * (rootLen R ((round R)^[t] G) - 2)) := by ring
      _ ≤ (2 * B - 1) * ((2 * B - 1) ^ t * (rootLen R G - 2)) := Nat.mul_le_mul_left _ ih'
      _ = (2 * B - 1) ^ t * (2 * B - 1) * (rootLen R G - 2) := by ring

private theorem iterate_round_eq_iff {R : ℕ} {G : Grammar} (hG : RefsBelow R G) (t : ℕ) :
    eval ((round R)^[t] G) R = eval ((round R)^[t] G) (R + 1) ↔ eval G R = eval G (R + 1) := by
  induction t with
  | zero => exact Iff.rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', round_eq_iff (refsBelow_iterate_round hG t), ih]

/-- **Polynomially many rounds leave short strings**: when `P ≥ 32` bounds the number of symbols of
`G` and `2 ^ P` the total length of the strings of its roots, that length is at most `2` after
`8 P ^ 2` rounds. -/
private theorem rootLen_iterate_le_two {R P : ℕ} {G : Grammar} (hG : RefsBelow R G) (hP : 32 ≤ P)
    (hS : symCount G ≤ P) (hL : rootLen R G ≤ 2 ^ P) :
    rootLen R ((round R)^[2 * (4 * P) * P] G) ≤ 2 := by
  have hN := ntCount_le_symCount G
  have hB : ∀ s < 2 * (4 * P) * P,
      (letterList (blockHalf R ((round R)^[s] G))).length.size ≤ 4 * P := by
    intro s hs
    rw [Nat.size_le]
    have h₁ := length_letterList_le (blockHalf R ((round R)^[s] G))
    have h₂ : symCount (blockHalf R ((round R)^[s] G)) ≤ _ :=
      (counts_rename_phase sound_blockScheme R ((round R)^[s] G)).1
    obtain ⟨h₃, h₄⟩ := counts_iterate_round R G s
    have h₅ : 4 * s * ntCount G ≤ 4 * (2 * (4 * P) * P) * P := by gcongr; omega
    have h₆ : 4 * (2 * (4 * P) * P) * P = 32 * (P * P * P) := by ring
    have h₇ : P + 1 ≤ 2 ^ P := Nat.lt_two_pow_self
    have h₈ : (P + 1) ^ 4 ≤ 2 ^ (4 * P) := by
      rw [Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left h₇ 4
    have h₉ : (P + 1) ^ 4 = P * (P * P * P) + 4 * (P * P * P) + 6 * (P * P) + 4 * P + 1 := by ring
    have h₁₀ : 32 * (P * P * P) ≤ P * (P * P * P) := Nat.mul_le_mul_right _ hP
    omega
  have h := rootLen_iterate_round hG (B := 4 * P) (by omega) (2 * (4 * P) * P) hB
  -- Compare the two powers.
  have hpow : 2 ^ P * (2 * (4 * P) - 1) ^ (2 * (4 * P) * P) ≤
      (2 * (4 * P)) ^ (2 * (4 * P) * P) := by
    have := Nat.pow_le_pow_left (two_mul_pow_le (m := 2 * (4 * P)) (by omega)) P
    rwa [mul_pow, ← pow_mul, ← pow_mul] at this
  set A := (2 * (4 * P)) ^ (2 * (4 * P) * P)
  set D := (2 * (4 * P) - 1) ^ (2 * (4 * P) * P)
  set n := rootLen R ((round R)^[2 * (4 * P) * P] G)
  have hA : 0 < A := by positivity
  by_contra hcon
  have hn : 1 ≤ n - 2 := by omega
  have hP2 : 32 ≤ 2 ^ P := hP.trans Nat.lt_two_pow_self.le
  have h₁ : 2 ^ P * A ≤ (2 ^ P - 2) * A := by
    calc 2 ^ P * A ≤ 2 ^ P * (A * (n - 2)) := by
          gcongr
          exact Nat.le_mul_of_pos_right _ hn
      _ ≤ 2 ^ P * (D * (rootLen R G - 2)) := by gcongr
      _ = (2 ^ P * D) * (rootLen R G - 2) := by ring
      _ ≤ A * (2 ^ P - 2) := by gcongr
      _ = (2 ^ P - 2) * A := by ring
  have h₂ := Nat.le_of_mul_le_mul_right h₁ hA
  omega

/-! ### The decision procedure -/

/-- The body of a root describing the string of rule `i` of `G`. -/
def rootBody (G : Grammar) (i : ℕ) : List Sym := if i < G.length then [(i, 0)] else []

/-- **Adding two roots** to `G`, describing the strings of its rules `i` and `j`. -/
def rootGrammar (G : Grammar) (i j : ℕ) : Grammar := G ++ [rootBody G i, rootBody G j]

private theorem bodyEval_rootBody (G H : Grammar) (i : ℕ) :
    bodyEval (evals (G ++ H)) (rootBody G i) = eval G i := by
  unfold rootBody
  split_ifs with h
  · rw [bodyEval, List.flatMap_singleton, symEval_nt, eval_append_left _ _ h]
  · rw [eval_of_length_le (Nat.le_of_not_lt h)]
    rfl

private theorem eval_rootGrammar (G : Grammar) (i j : ℕ) :
    eval (rootGrammar G i j) G.length = eval G i ∧
      eval (rootGrammar G i j) (G.length + 1) = eval G j := by
  have e : rootGrammar G i j = (G ++ [rootBody G i]) ++ [rootBody G j] := by simp [rootGrammar]
  constructor
  · rw [e, eval_append_left _ _ (by simp), eval_snoc_self]
    simpa using bodyEval_rootBody G [] i
  · have h := eval_snoc_self (G ++ [rootBody G i]) (rootBody G j)
    rw [List.length_append, List.length_singleton] at h
    rw [e, h, bodyEval_rootBody]

theorem refsBelow_rootGrammar (G : Grammar) (i j : ℕ) :
    RefsBelow G.length (rootGrammar G i j) := by
  intro k hk s hs _
  have hbody : ∀ l, ∀ t ∈ rootBody G l, t.1 < G.length := by
    intro l t ht
    unfold rootBody at ht
    split_ifs at ht with h
    · simp only [List.mem_singleton] at ht; subst ht; exact h
    · simp at ht
  by_cases hkG : k < G.length
  · by_cases hsG : s.1 < G.length
    · exact Or.inl hsG
    · exact Or.inr (by omega)
  · left
    rw [rootGrammar, List.getD_append_right _ _ _ _ (by omega)] at hs
    simp only [rootGrammar, List.length_append, List.length_cons, List.length_nil] at hk
    rcases Nat.lt_or_ge (k - G.length) 1 with h | h
    · rw [show k - G.length = 0 by omega, List.getD_cons_zero] at hs
      exact hbody i s hs
    · rw [show k - G.length = 1 by omega, List.getD_cons_succ, List.getD_cons_zero] at hs
      exact hbody j s hs

private theorem symCount_rootGrammar (G : Grammar) (i j : ℕ) :
    symCount (rootGrammar G i j) ≤ symCount G + 2 := by
  have hbody : ∀ l, (rootBody G l).length ≤ 1 := fun l => by
    unfold rootBody; split_ifs <;> simp
  have h₁ := hbody i
  have h₂ := hbody j
  have : symCount (rootGrammar G i j) =
      symCount G + ((rootBody G i).length + (rootBody G j).length) := by
    simp [rootGrammar, symCount]
  omega

/-- **The letter sums of the rules**: for each rule, the sum of `a + 1` over the letters `a` of its
string. -/
def letterSums (G : Grammar) : List ℕ := weigh (fun s => s.2 * (s.1 + 1)) G

/-- **Deciding the equality of two rules by recompression**: `T` rounds from the grammar with two
roots, then a comparison of the letter sums of the roots. -/
def recompEq (T : ℕ) (G : Grammar) (i j : ℕ) : Bool :=
  decide ((letterSums ((round G.length)^[T] (rootGrammar G i j))).getD G.length 0 =
    (letterSums ((round G.length)^[T] (rootGrammar G i j))).getD (G.length + 1) 0)

private theorem sum_succ_eq_iff {u v : List ℕ} (h : u.length + v.length ≤ 2) :
    (u.map (· + 1)).sum = (v.map (· + 1)).sum ↔ u = v := by
  constructor
  · intro e
    rcases u with _ | ⟨a, _ | ⟨b, u⟩⟩ <;> rcases v with _ | ⟨c, _ | ⟨d, v⟩⟩ <;>
      simp at h e ⊢ <;> omega
  · rintro rfl; rfl

/-- **Recompression decides equality of grammar-compressed strings.** When `P ≥ 32` is at least the
number of symbols of `G` plus two, and the strings of rules `i` and `j` have total length at most
`2 ^ P`, then `8 P ^ 2` rounds decide whether they are equal. -/
theorem recompEq_eq {G : Grammar} {i j P : ℕ} (hP : 32 ≤ P) (hS : symCount G + 2 ≤ P)
    (hL : (eval G i).length + (eval G j).length ≤ 2 ^ P) :
    recompEq (2 * (4 * P) * P) G i j = decide (eval G i = eval G j) := by
  have hG := refsBelow_rootGrammar G i j
  obtain ⟨e₁, e₂⟩ := eval_rootGrammar G i j
  have h := rootLen_iterate_le_two hG hP ((symCount_rootGrammar G i j).trans hS)
    (by rw [rootLen_eq, e₁, e₂]; exact hL)
  have hiff := iterate_round_eq_iff hG (2 * (4 * P) * P)
  rw [e₁, e₂] at hiff
  rw [rootLen_eq] at h
  have hw : ∀ s : Sym, s.2 ≠ 0 → (fun s : Sym => s.2 * (s.1 + 1)) s = s.2 * (· + 1) s.1 :=
    fun _ _ => rfl
  unfold recompEq letterSums
  rw [getD_weigh hw, getD_weigh hw]
  exact decide_eq_decide.mpr ((sum_succ_eq_iff h).trans hiff)

end Cslib.Complexity.StraightLine.Recompression
