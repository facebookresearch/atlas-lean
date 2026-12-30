/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.CutFamily
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.List.GetD
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.FreeGroup.CyclicEnds
import MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62.Words
import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.FreeGroupLemmas

/-!
# Twisted solutions of `[x, y] d = 1`

Internal helpers for `MathlibExt.GroupTheory.FreeGroupImplicitFunction.Commutator`. In this file
`[x, y]` is `x⁻¹ y⁻¹ x y`.

The substitutions `x ↦ yⁿ x` and `y ↦ xⁿ y` keep the solutions of `[x, y] d = 1`. If `d ≠ 1` and
this equation has a solution, then `small_base` gives one whose entries do not commute and whose
products of two entries have little cancellation. `generic` twists it in turn with given exponents.
The two entries of a twisted solution are positive words in the entries of the first one,
`genLetters`. Their reduced words are the reduced words of the factors, each without the few letters
that cancel in the products with its neighbours (`generic_toWord`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal

open MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted
  (exists_tripod)
open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open FreeGroup hiding map_mul map_one map_inv

variable {r : ℕ}

/-! ### A solution with little cancellation -/

-- The pair `x 0`, `x 1` solves `[x, y] d = 1`.
def CommSolves (d : FreeGroup (Fin r)) (x : Env r) : Prop :=
  (x 0)⁻¹ * (x 1)⁻¹ * x 0 * x 1 * d = 1

-- At most a twelfth of the smaller length is lost in the product.
def SmallJoin (x y : FreeGroup (Fin r)) : Prop :=
  12 * (norm x + norm y - norm (x * y)) ≤ min (norm x) (norm y)

-- Nontrivial elements whose products, in all orders, have little cancellation.
def Positive (a b : FreeGroup (Fin r)) : Prop :=
  a ≠ 1 ∧ b ≠ 1 ∧ SmallJoin a a ∧ SmallJoin a b ∧ SmallJoin b a ∧ SmallJoin b b

-- A solution whose entries do not commute and have little cancellation.
def SmallBase (d : FreeGroup (Fin r)) (x : Env r) : Prop :=
  CommSolves d x ∧ ¬ Commute (x 0) (x 1) ∧ Positive (x 0) (x 1)

-- If `u` and `v` do not commute, then `vⁿ u` and `vⁿ t` have little cancellation for large `n`.
private theorem small_join_pow {u v : FreeGroup (Fin r)} (huv : ¬ Commute u v)
    (t : FreeGroup (Fin r)) :
    ∃ N, ∀ n : ℕ, N ≤ n → SmallJoin (v ^ n * u) (v ^ n * t) := by
  have hv : v ≠ 1 := fun h => huv (h.symm ▸ Commute.one_right u)
  let w := u⁻¹ * v⁻¹ * u
  have hn : ¬ Commute w v := by
    intro he
    have hc : Commute (u⁻¹ * v⁻¹ * (u⁻¹)⁻¹) v⁻¹ := by simpa [w] using he.inv_right
    have h := commute_of_commute_conj (inv_ne_one.mpr hv) hc
    exact huv (Commute.inv_left_iff.mp (Commute.inv_right_iff.mp h))
  obtain ⟨c, N, hc⟩ := exists_hasEndProduct hn
  let K := c.natAbs + 2 * norm u + 2 * norm t
  refine ⟨N + 12 * K + norm u + norm t, ?_⟩
  intro n h
  have he := hc n (by omega) n (by omega)
  let a := v ^ n * u
  let b := v ^ n * t
  have ha : (w ^ n)⁻¹ = u⁻¹ * a := by
    rw [show w = u⁻¹ * v⁻¹ * (u⁻¹)⁻¹ by simp [w], conj_pow, inv_pow]
    simp [a, mul_assoc]
  have h₁ := norm_mul_le u (w ^ n)⁻¹
  rw [norm_inv_eq, show u * (w ^ n)⁻¹ = a by rw [ha, mul_inv_cancel_left]] at h₁
  have h₂ : norm b ≤ norm (v ^ n) + norm t := norm_mul_le _ _
  have h₃ := norm_mul_le (u⁻¹ * (a * b)) t⁻¹
  have h₄ := norm_mul_le u⁻¹ (a * b)
  rw [norm_inv_eq] at h₄
  rw [norm_inv_eq, show u⁻¹ * (a * b) * t⁻¹ = (w ^ n)⁻¹ * v ^ n by
    rw [ha]; simp [b, mul_assoc]] at h₃
  have hk : norm a + norm b - norm (a * b) ≤ K := by
    unfold doubledGromov at he
    unfold K
    omega
  have h₅ := norm_mul_le a u⁻¹
  have h₆ := norm_mul_le b t⁻¹
  rw [show a * u⁻¹ = v ^ n by simp [a], norm_inv_eq] at h₅
  rw [show b * t⁻¹ = v ^ n by simp [b], norm_inv_eq] at h₆
  have := le_norm_pow hv n
  have hmin : 12 * K ≤ min (norm a) (norm b) := le_min (by omega) (by omega)
  exact (Nat.mul_le_mul_left 12 hk).trans hmin

-- The two twists keep the solutions.
private theorem twist_pow {d : FreeGroup (Fin r)} {x : Env r} (hx : CommSolves d x)
    (n : ℕ) : CommSolves d (Function.update x 0 (x 1 ^ n * x 0)) ∧
      CommSolves d (Function.update x 1 (x 0 ^ n * x 1)) := by
  unfold CommSolves at *
  simp only [Function.update_self, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
    Function.update_of_ne]
  constructor <;> rw [← hx] <;> group

-- If `d ≠ 1` and the equation has a solution, then it has one whose entries do not commute and have
-- little cancellation.
theorem small_base {d : FreeGroup (Fin r)} (hd : d ≠ 1) (hsol : ∃ x, CommSolves d x) :
    ∃ x, SmallBase d x := by
  have ne (x : Env r) (hx : CommSolves d x) : ¬ Commute (x 0) (x 1) := by
    intro hh
    unfold CommSolves at hx
    rw [mul_assoc (x 0)⁻¹, hh.inv_right.symm.eq, inv_mul_cancel_left, inv_mul_cancel,
      one_mul] at hx
    exact hd hx
  obtain ⟨x, hx⟩ := hsol
  have h := ne x hx
  have h' : ¬ Commute (x 0 * x 1) (x 1) := by
    intro he
    exact h (mul_right_cancel (he.eq.trans (mul_assoc _ _ _).symm))
  obtain ⟨n₁, h₁⟩ := small_join_pow h (x 0)
  obtain ⟨n₂, h₂⟩ := small_join_pow h (x 0 * x 1)
  obtain ⟨n₃, h₃⟩ := small_join_pow h' (x 0)
  obtain ⟨n₄, h₄⟩ := small_join_pow h' (x 0 * x 1)
  let n := n₁ + n₂ + n₃ + n₄
  let y : Env r := Function.update x 0 (x 1 ^ n * x 0)
  let z : Env r := Function.update y 1 (y 0 ^ 1 * y 1)
  have hz : CommSolves d z := (twist_pow (twist_pow hx n).1 1).2
  have hz₀ : z 0 = x 1 ^ n * x 0 := by simp [z, y]
  have hz₁ : z 1 = x 1 ^ n * (x 0 * x 1) := by simp [z, y, mul_assoc]
  have hc := ne z hz
  refine ⟨z, hz, hc, fun e => hc (e ▸ Commute.one_left _), fun e => hc (e ▸ Commute.one_right _),
    ?_⟩
  rw [hz₀, hz₁]
  exact ⟨h₁ n (by omega), h₂ n (by omega), h₃ n (by omega), h₄ n (by omega)⟩

/-! ### Twisting in turn -/

-- The `j`-th twist, with exponent `n`: it changes `x 0` when `j` is `1` modulo `3`, and `x 1`
-- otherwise.
def step (j n : ℕ) (x : Env r) : Env r :=
  if j % 3 = 1 then Function.update x 0 (x 1 ^ n * x 0)
  else Function.update x 1 (x 0 ^ n * x 1)

-- The solution `x` after `l` twists with the exponents `p 0`, `p 1`, …
def generic (x : Env r) (p : ℕ → ℕ) : ℕ → Env r
  | 0 => x
  | j + 1 => step j (p j) (generic x p j)

theorem generic_solves {d : FreeGroup (Fin r)} {x : Env r} (h : CommSolves d x)
    (p : ℕ → ℕ) (l : ℕ) : CommSolves d (generic x p l) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [generic, step]
    split
    · exact (twist_pow ih _).1
    · exact (twist_pow ih _).2

/-! ### Reduced words of products with little cancellation -/

-- Half the length that the product `g * h` loses.
def joinLen (g h : FreeGroup (Fin r)) : ℕ := (norm g + norm h - norm (g * h)) / 2

-- The reduced word of `g` without its first `i` and its last `j` letters.
def trim (g : FreeGroup (Fin r)) (i j : ℕ) : List (Fin r × Bool) :=
  (g.toWord.drop i).take (norm g - i - j)

-- The reduced words of the factors, each without the letters that cancel in the products with its
-- two neighbours. The first factor is also trimmed at its start, by `i` letters or by all its
-- letters if it has fewer.
def trimSeq : ℕ → List (FreeGroup (Fin r)) → List (List (Fin r × Bool))
  | _, [] => []
  | i, [g] => [trim g i 0]
  | i, g :: h :: l => trim g i (joinLen g h) :: trimSeq (joinLen g h) (h :: l)

-- The number `joinLen g h` counts the letters of `g`, and of `h`, that cancel in `g * h`.
theorem split_joinLen (g h : FreeGroup (Fin r)) :
    ∃ p q s : List (Fin r × Bool), g.toWord = p ++ q ∧ h.toWord = FreeGroup.invRev q ++ s ∧
      (g * h).toWord = p ++ s ∧ q.length = joinLen g h := by
  obtain ⟨p, q, s, hg, hh, hgh⟩ := exists_tripod g h
  refine ⟨p, q, s, hg, hh, hgh, ?_⟩
  unfold joinLen norm
  rw [hg, hh, hgh]
  simp only [List.length_append, FreeGroup.invRev, List.length_reverse, List.length_map]
  omega

-- A product with little cancellation cancels at most a 24th of each factor.
theorem joinLen_small {g h : FreeGroup (Fin r)} (hj : SmallJoin g h) :
    24 * joinLen g h ≤ norm g ∧ 24 * joinLen g h ≤ norm h := by
  obtain ⟨p, q, s, hg, hh, hgh, hq⟩ := split_joinLen g h
  unfold SmallJoin at hj
  rw [le_min_iff] at hj
  have e1 : norm g = p.length + q.length := by rw [norm, hg, List.length_append]
  have e2 : norm h = q.length + s.length := by
    rw [norm, hh, List.length_append]
    simp [FreeGroup.invRev]
  have e3 : norm (g * h) = p.length + s.length := by rw [norm, hgh, List.length_append]
  rw [← hq]
  omega

-- If the reduced words of `W` and `h` have a common prefix longer than the part of `h` that cancels
-- in `g * h`, then the same letters cancel in `g * W`.
private theorem toWord_mul_prefix {g h W : FreeGroup (Fin r)} {P : List (Fin r × Bool)}
    (hP : P <+: h.toWord) (hW : P <+: W.toWord) (hlen : joinLen g h < P.length) :
    (g * W).toWord = g.toWord.take (norm g - joinLen g h) ++ W.toWord.drop (joinLen g h) := by
  obtain ⟨p, q, s, hg, hh, hgh, hq⟩ := split_joinLen g h
  rw [← hq] at hlen ⊢
  obtain ⟨X, hX⟩ := hP
  obtain ⟨Y, hY⟩ := hW
  have hlq : (FreeGroup.invRev q).length = q.length := by simp [FreeGroup.invRev]
  have htake : P.take q.length = FreeGroup.invRev q := by
    have := congrArg (List.take q.length) (hX.trans hh)
    rwa [List.take_append_of_le_length (by omega), List.take_left' hlq] at this
  obtain ⟨c, R, hcR⟩ : ∃ c R, P.drop q.length = c :: R := by
    cases hd : P.drop q.length with
    | nil =>
      have := congrArg List.length hd
      simp at this
      omega
    | cons c R => exact ⟨c, R, rfl⟩
  have hPdec : P = FreeGroup.invRev q ++ c :: R := by
    rw [← htake, ← hcR, List.take_append_drop]
  have hs : s = c :: (R ++ X) := by
    have := hX.trans hh
    rw [hPdec, List.append_assoc] at this
    exact (List.append_cancel_left this).symm.trans (by simp)
  have hWdec : W.toWord = FreeGroup.invRev q ++ c :: (R ++ Y) := by
    rw [← hY, hPdec]
    simp
  have hgt : g.toWord.take (norm g - q.length) = p := by
    rw [norm, hg, List.length_append, Nat.add_sub_cancel, List.take_left' rfl]
  have hWd : W.toWord.drop q.length = c :: (R ++ Y) := by
    rw [hWdec, List.drop_left' hlq]
  rw [hgt, hWd]
  have hmk : g * W = FreeGroup.mk (p ++ c :: (R ++ Y)) := by
    rw [← FreeGroup.mk_toWord (x := g), ← FreeGroup.mk_toWord (x := W), hg, hWdec,
      FreeGroup.mul_mk]
    rw [show p ++ q ++ (FreeGroup.invRev q ++ c :: (R ++ Y)) =
      p ++ (q ++ FreeGroup.invRev q) ++ c :: (R ++ Y) by simp]
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk (L₁ := q), ← FreeGroup.inv_mk,
      mul_inv_cancel, mul_one, FreeGroup.mul_mk]
  have hred1 : FreeGroup.IsReduced (p ++ [c]) := by
    have h0 : FreeGroup.IsReduced (p ++ s) := hgh ▸ FreeGroup.isReduced_toWord
    rw [hs] at h0
    exact h0.infix ⟨[], R ++ X, by simp⟩
  have hred2 : FreeGroup.IsReduced ([c] ++ (R ++ Y)) := by
    have h0 : FreeGroup.IsReduced W.toWord := FreeGroup.isReduced_toWord
    rw [hWdec] at h0
    exact h0.infix ⟨FreeGroup.invRev q, [], by simp⟩
  have hred : FreeGroup.IsReduced (p ++ c :: (R ++ Y)) := by
    have := hred1.append_overlap hred2 (by simp)
    simpa using this
  rw [hmk, FreeGroup.toWord_mk, hred.reduce_eq]

private theorem trimSeq_cons (i : ℕ) (h : FreeGroup (Fin r)) (l : List (FreeGroup (Fin r))) :
    trimSeq i (h :: l) = trim h i (match l with | [] => 0 | h' :: _ => joinLen h h') ::
      (match l with | [] => [] | h' :: l' => trimSeq (joinLen h h') (h' :: l')) := by
  cases l <;> rfl

theorem trim_drop (h : FreeGroup (Fin r)) (i j : ℕ) :
    (trim h 0 j).drop i = trim h i j := by
  simp only [trim, List.drop_zero, Nat.sub_zero, List.drop_take]
  congr 1
  omega

private theorem length_trim_zero (h : FreeGroup (Fin r)) (j : ℕ) :
    (trim h 0 j).length = norm h - j := by
  simp [trim, norm]

-- **Reduced words of products with little cancellation.** If the factors are nontrivial and
-- neighbours have little cancellation, then the reduced word of the product is the concatenation of
-- the words `trimSeq 0 L`.
private theorem toWord_prod_trimSeq (L : List (FreeGroup (Fin r))) (hne : ∀ g ∈ L, g ≠ 1)
    (hj : L.IsChain SmallJoin) : L.prod.toWord = (trimSeq 0 L).flatten := by
  induction L with
  | nil => simp [trimSeq]
  | cons g l ih =>
    cases l with
    | nil => simp [trimSeq, trim, norm]
    | cons h l =>
      have hgh : SmallJoin g h := (List.isChain_cons_cons.1 hj).1
      have hj' : (h :: l).IsChain SmallJoin := (List.isChain_cons_cons.1 hj).2
      have IH := ih (fun x hx => hne x (List.mem_cons_of_mem _ hx)) hj'
      set j₁ := (match l with | [] => 0 | h' :: _ => joinLen h h') with hj₁
      set T := (match l with | [] => [] | h' :: l' => trimSeq (joinLen h h') (h' :: l'))
      have hseq : ∀ i, trimSeq i (h :: l) = trim h i j₁ :: T := fun i => trimSeq_cons i h l
      have hsmall₁ : 24 * j₁ ≤ norm h := by
        cases l with
        | nil => simp [hj₁]
        | cons h' l' =>
          exact (joinLen_small (List.isChain_cons_cons.1 hj').1).1
      have hsmall := joinLen_small hgh
      have hh1 : 1 ≤ norm h := by
        rcases Nat.eq_zero_or_pos (norm h) with h0 | h0
        · exact absurd (FreeGroup.norm_eq_zero.mp h0) (hne h (by simp))
        · exact h0
      have hW : (h :: l).prod.toWord = trim h 0 j₁ ++ T.flatten := by
        rw [IH, hseq 0, List.flatten_cons]
      have hlen : joinLen g h < (trim h 0 j₁).length := by
        rw [length_trim_zero]
        omega
      have hstep := toWord_mul_prefix (g := g) (h := h) (W := (h :: l).prod)
        (P := trim h 0 j₁) ⟨h.toWord.drop (norm h - j₁), by
          simp [trim, List.take_append_drop]⟩ ⟨T.flatten, hW.symm⟩ hlen
      rw [List.prod_cons, hstep, hW, List.drop_append_of_le_length hlen.le, trim_drop]
      change _ = (trim g 0 (joinLen g h) :: trimSeq (joinLen g h) (h :: l)).flatten
      rw [hseq, List.flatten_cons, List.flatten_cons]
      simp [trim]

theorem length_trim (g : FreeGroup (Fin r)) (i j : ℕ) :
    (trim g i j).length = norm g - i - j := by
  simp only [trim, List.length_take, List.length_drop, norm]
  omega

-- If neighbours have little cancellation, and the first factor loses at most a 24th of its letters
-- at its start, then each factor keeps at least eleven twelfths of its letters.
theorem trimSeq_long (L : List (FreeGroup (Fin r))) (hj : L.IsChain SmallJoin)
    (i : ℕ) (hi : ∀ g ∈ L.head?, 24 * i ≤ norm g) :
    (trimSeq i L).length = L.length ∧
      ∀ k < L.length, 11 * norm (L.getD k 1) ≤ 12 * ((trimSeq i L).getD k []).length := by
  induction L generalizing i with
  | nil => simp [trimSeq]
  | cons g l ih =>
    have hg : 24 * i ≤ norm g := hi g rfl
    cases l with
    | nil =>
      refine ⟨rfl, fun k hk => ?_⟩
      obtain rfl : k = 0 := by simpa using hk
      simp only [trimSeq, List.getD_cons_zero, length_trim]
      omega
    | cons h l =>
      have hgh : SmallJoin g h := (List.isChain_cons_cons.1 hj).1
      obtain ⟨hJg, hJh⟩ := joinLen_small hgh
      obtain ⟨ihl, ihk⟩ := ih (List.isChain_cons_cons.1 hj).2 (joinLen g h)
        (fun x hx => by simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
                        exact hx ▸ hJh)
      refine ⟨by simp [trimSeq, ihl], fun k hk => ?_⟩
      cases k with
      | zero =>
        simp only [trimSeq, List.getD_cons_zero, length_trim]
        omega
      | succ k =>
        have := ihk k (by simpa using hk)
        simpa [trimSeq] using this

-- The number of letters to drop at the start of the `k`-th factor in `trimSeq i₀ L`.
def jAt (i₀ : ℕ) (L : List (FreeGroup (Fin r))) (k : ℕ) : ℕ :=
  if k = 0 then i₀ else if k < L.length then joinLen (L.getD (k - 1) 1) (L.getD k 1) else 0

-- The `k`-th word of `trimSeq i₀ L`.
theorem trimSeq_getD : ∀ (i₀ : ℕ) (L : List (FreeGroup (Fin r))) (k : ℕ),
    k < L.length →
      (trimSeq i₀ L).getD k [] = trim (L.getD k 1) (jAt i₀ L k) (jAt i₀ L (k + 1))
  | _, [], _, h => by simp at h
  | i₀, [g], k, h => by
    obtain rfl : k = 0 := by simpa using h
    simp [trimSeq, jAt]
  | i₀, g :: h :: l, 0, _ => by
    simp [trimSeq, jAt]
  | i₀, g :: h :: l, k + 1, hk => by
    have hk' : k < (h :: l).length := by simpa using hk
    have hA : jAt (joinLen g h) (h :: l) k = jAt i₀ (g :: h :: l) (k + 1) := by
      cases k with
      | zero => simp [jAt]
      | succ k =>
        have h1 : k + 1 < (h :: l).length := hk'
        have h2 : k + 1 + 1 < (g :: h :: l).length := by simp at h1 ⊢; omega
        simp only [jAt, Nat.add_one_ne_zero, ite_false, h1, h2, ite_true, Nat.add_sub_cancel,
          List.getD_cons_succ]
    have hB : jAt (joinLen g h) (h :: l) (k + 1) = jAt i₀ (g :: h :: l) (k + 1 + 1) := by
      simp only [jAt, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, List.getD_cons_succ,
        List.length_cons]
      by_cases h2 : k + 1 < l.length + 1
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
    rw [show trimSeq i₀ (g :: h :: l) = trim g i₀ (joinLen g h) :: trimSeq (joinLen g h) (h :: l)
      from rfl, List.getD_cons_succ, trimSeq_getD (joinLen g h) (h :: l) k hk', hA, hB,
      List.getD_cons_succ]

private theorem chain_getD {L : List (FreeGroup (Fin r))} (hj : L.IsChain SmallJoin) {k : ℕ}
    (hk : k + 1 < L.length) : SmallJoin (L.getD k 1) (L.getD (k + 1) 1) := by
  have := List.isChain_iff_getElem.1 hj k hk
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem (show k < L.length by omega)] using this

-- Each factor loses at most a 24th of its letters at each end.
private theorem jAt_small {L : List (FreeGroup (Fin r))} (hj : L.IsChain SmallJoin) {k : ℕ}
    (hk : k < L.length) :
    24 * jAt 0 L k ≤ norm (L.getD k 1) ∧ 24 * jAt 0 L (k + 1) ≤ norm (L.getD k 1) := by
  constructor
  · cases k with
    | zero => simp [jAt]
    | succ k =>
      rw [jAt, ite_eq_right (Nat.add_one_ne_zero k), ite_eq_left hk, Nat.add_sub_cancel]
      exact (joinLen_small (chain_getD hj (k := k) hk)).2
  · rw [jAt, ite_eq_right (Nat.add_one_ne_zero k)]
    split_ifs with h1
    · rw [Nat.add_sub_cancel]
      exact (joinLen_small (chain_getD hj (k := k) h1)).1
    · simp

theorem length_trimSeq : ∀ (i₀ : ℕ) (L : List (FreeGroup (Fin r))),
    (trimSeq i₀ L).length = L.length
  | _, [] => rfl
  | _, [_] => rfl
  | i₀, g :: h :: l => by
    rw [show trimSeq i₀ (g :: h :: l) = trim g i₀ (joinLen g h) :: trimSeq (joinLen g h) (h :: l)
      from rfl, List.length_cons, length_trimSeq]
    simp

-- The value of the first `i` words of `trimSeq 0 L`: the product of the first `i` factors, times
-- the letters that the next factor loses at its start.
theorem mk_take_trimSeq (L : List (FreeGroup (Fin r))) (hj : L.IsChain SmallJoin) :
    ∀ i ≤ L.length, FreeGroup.mk (((trimSeq 0 L).take i).flatten) =
      (L.take i).prod * FreeGroup.mk ((L.getD i 1).toWord.take (jAt 0 L i)) := by
  intro i
  induction i with
  | zero => intro _; simp [jAt, ← FreeGroup.one_eq_mk]
  | succ i ih =>
    intro hi
    have hil : i < L.length := by omega
    obtain ⟨hs1, hs2⟩ := jAt_small hj hil
    have hit : i < (trimSeq 0 L).length := by rwa [length_trimSeq]
    rw [List.take_succ_eq_append_getElem hit, ← List.getD_eq_getElem _ [] hit, List.flatten_append,
      List.flatten_singleton, ← FreeGroup.mul_mk, ih hil.le, trimSeq_getD 0 L i hil, mul_assoc,
      FreeGroup.mul_mk, trim, ← List.take_add]
    have hsum : jAt 0 L i + (norm (L.getD i 1) - jAt 0 L i - jAt 0 L (i + 1)) =
        norm (L.getD i 1) - jAt 0 L (i + 1) := by omega
    rw [hsum, List.take_succ_eq_append_getElem hil, ← List.getD_eq_getElem L 1 hil,
      List.prod_append, List.prod_singleton, mul_assoc]
    congr 1
    by_cases hlast : i + 1 < L.length
    · obtain ⟨pp, q, ss, hg, hh, -, hq⟩ := split_joinLen (L.getD i 1) (L.getD (i + 1) 1)
      have hJ : jAt 0 L (i + 1) = joinLen (L.getD i 1) (L.getD (i + 1) 1) := by
        simp [jAt, hlast]
      rw [hJ, ← hq]
      have h1 : (L.getD i 1).toWord.take (norm (L.getD i 1) - q.length) = pp := by
        rw [hg, norm, hg, List.length_append, Nat.add_sub_cancel, List.take_left' rfl]
      have h2 : (L.getD (i + 1) 1).toWord.take q.length = FreeGroup.invRev q := by
        rw [hh, List.take_left' (by simp [FreeGroup.invRev])]
      rw [h1, h2, show L.getD i 1 = FreeGroup.mk pp * FreeGroup.mk q by
        rw [FreeGroup.mul_mk, ← hg, FreeGroup.mk_toWord], ← FreeGroup.inv_mk,
        mul_inv_cancel_right]
    · have hJ : jAt 0 L (i + 1) = 0 := by simp [jAt, hlast]
      have hd : L.getD (i + 1) 1 = 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rw [hJ, hd, Nat.sub_zero]
      simp [norm, FreeGroup.mk_toWord, ← FreeGroup.one_eq_mk]

/-! ### The entries of a twisted solution -/

-- If `Positive a b`, then the factors in a list of copies of `a` and `b` are nontrivial, and
-- neighbours have little cancellation.
theorem Positive.chain {a b : FreeGroup (Fin r)} (hab : Positive a b)
    (L : List (FreeGroup (Fin r))) (hL : ∀ g ∈ L, g = a ∨ g = b) :
    (∀ g ∈ L, g ≠ 1) ∧ L.IsChain SmallJoin := by
  obtain ⟨ha, hb, h₁, h₂, h₃, h₄⟩ := hab
  refine ⟨fun g hg => by rcases hL g hg with rfl | rfl <;> assumption, ?_⟩
  induction L with
  | nil => exact List.isChain_nil
  | cons g l ih =>
    cases l with
    | nil => exact List.isChain_singleton g
    | cons g' l =>
      refine List.isChain_cons_cons.2 ⟨?_, ih fun x hx => hL x (List.mem_cons_of_mem _ hx)⟩
      rcases hL g (by simp) with rfl | rfl <;> rcases hL g' (by simp) with rfl | rfl <;>
        assumption

-- The entries of a twisted solution as words in the entries `0` and `1` of the first solution.
def genLetters (p : ℕ → ℕ) : ℕ → Fin 2 → List (Fin 2)
  | 0 => fun j => [j]
  | l + 1 => fun j =>
    if l % 3 = 1 then
      (if j = 0 then (List.replicate (p l) (genLetters p l 1)).flatten ++ genLetters p l 0
        else genLetters p l 1)
    else
      (if j = 1 then (List.replicate (p l) (genLetters p l 0)).flatten ++ genLetters p l 1
        else genLetters p l 0)

-- The entry `k` of a pair.
def baseOf (x : Env r) (k : Fin 2) : FreeGroup (Fin r) := x k.val

private theorem prod_replicate_flatten {G : Type} [Group G] (f : Fin 2 → G) (L : List (Fin 2))
    (n : ℕ) : (((List.replicate n L).flatten).map f).prod = ((L.map f).prod) ^ n := by
  simp only [List.map_flatten, List.map_replicate, List.prod_flatten, List.prod_replicate]

-- The entries of a twisted solution are the values of the words `genLetters`.
private theorem generic_eq_prod (x : Env r) (p : ℕ → ℕ) (l : ℕ) :
    generic x p l 0 = ((genLetters p l 0).map (baseOf x)).prod ∧
      generic x p l 1 = ((genLetters p l 1).map (baseOf x)).prod := by
  induction l with
  | zero => simp [generic, genLetters, baseOf]
  | succ l ih =>
    obtain ⟨h0, h1⟩ := ih
    rw [generic, step]
    by_cases hl : l % 3 = 1
    · simp only [hl, ↓reduceIte, genLetters, Function.update_self,
        Function.update_of_ne (show (1 : ℕ) ≠ 0 by decide)]
      refine ⟨?_, h1⟩
      rw [List.map_append, List.prod_append, prod_replicate_flatten, ← h0, ← h1]
    · simp only [hl, ↓reduceIte, genLetters, Function.update_self,
        Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide)]
      refine ⟨h0, ?_⟩
      rw [List.map_append, List.prod_append, prod_replicate_flatten, ← h0, ← h1]

-- The reduced words of the entries of a twisted solution.
theorem generic_toWord {x : Env r} (hx : Positive (x 0) (x 1)) (p : ℕ → ℕ) (l : ℕ)
    (j : Fin 2) :
    (generic x p l j.val).toWord = (trimSeq 0 ((genLetters p l j).map (baseOf x))).flatten := by
  have he : generic x p l j.val = ((genLetters p l j).map (baseOf x)).prod := by
    fin_cases j
    · exact (generic_eq_prod x p l).1
    · exact (generic_eq_prod x p l).2
  rw [he]
  obtain ⟨hne, hch⟩ := hx.chain ((genLetters p l j).map (baseOf x)) (by
    intro g hg
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg
    fin_cases k
    · exact .inl rfl
    · exact .inr rfl)
  exact toWord_prod_trimSeq _ hne hch

-- The value of a segment of a word.
theorem mk_segment (w : List (Fin r × Bool)) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    FreeGroup.mk ((w.take q₂).drop q₁) =
      (FreeGroup.mk (w.take q₁))⁻¹ * FreeGroup.mk (w.take q₂) := by
  have h : w.take q₂ = w.take q₁ ++ (w.take q₂).drop q₁ := by
    conv_lhs => rw [← List.take_append_drop q₁ (w.take q₂)]
    rw [List.take_take, min_eq_left hq]
  conv_rhs => rw [h, ← FreeGroup.mul_mk, inv_mul_cancel_left]

end MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal
