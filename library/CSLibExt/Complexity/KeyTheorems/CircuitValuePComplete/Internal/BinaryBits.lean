/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal.Tableau
public import MathlibExt.Computability.BinaryNatEncoding

-- LSB-first binary arithmetic and nested self-delimiting bitstring encodings for the log-space
-- circuit emitter.
--
-- Every tableau gate index `gateIdx tm W t i o = blockSize tm * (t * 2 ^ (W + 2) + i) + o` with
-- `blockSize tm = 2 ^ cellBits tm` is pure bit concatenation `fixedBits (cellBits tm) o ++
-- fixedBits (W + 2) i ++ fixedBits (W + 1) t`, and stripping trailing `false` bits yields
-- `Computability.encodeNat` exactly.

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal.BinaryBits

open MetaMathlibExt BitstringEncoding Computability

-- LSB-first bitstrings and `Computability.encodeNat`

def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

def stripLeadingFalse : List Bool → List Bool
  | false :: rest => stripLeadingFalse rest
  | rest => rest

def canonBits (bs : List Bool) : List Bool :=
  (stripLeadingFalse bs.reverse).reverse

def fixedBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, v => decide (v % 2 = 1) :: fixedBits w (v / 2)

theorem length_fixedBits (w v : ℕ) : (fixedBits w v).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih => simp [fixedBits, ih]

theorem bitsVal_append (xs ys : List Bool) :
    bitsVal (xs ++ ys) = bitsVal xs + 2 ^ xs.length * bitsVal ys := by
  induction xs with
  | nil => simp [bitsVal]
  | cons b xs ih =>
    simp only [List.cons_append, bitsVal, List.length_cons, pow_succ', ih]
    ring

theorem bitsVal_fixedBits {w v : ℕ} (hv : v < 2 ^ w) : bitsVal (fixedBits w v) = v := by
  induction w generalizing v with
  | zero =>
    simp only [pow_zero] at hv
    have : v = 0 := by omega
    subst this; rfl
  | succ w ih =>
    simp only [fixedBits, bitsVal]
    have hdiv : v / 2 < 2 ^ w := by
      rw [pow_succ'] at hv; omega
    rw [ih hdiv]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h] <;> omega

theorem bitsVal_replicate_false (k : ℕ) : bitsVal (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bitsVal, ih]

private theorem encodePosNum_eq_of_val (p : PosNum) :
    bitsVal (encodePosNum p) = (p : ℕ) ∧ (encodePosNum p).getLast? = some true := by
  induction p with
  | one => simp [encodePosNum, bitsVal]
  | bit0 p ih =>
    rcases ih with ⟨hv, hl⟩
    refine ⟨?_, ?_⟩
    · simp only [encodePosNum, bitsVal, Bool.false_eq_true, ↓reduceIte, zero_add, hv]
      rw [PosNum.cast_bit0]; ring
    · have hne : encodePosNum p ≠ [] := encodePosNum_nonempty p
      rw [encodePosNum, List.getLast?_cons_of_ne_nil hne]
      exact hl
  | bit1 p ih =>
    rcases ih with ⟨hv, hl⟩
    refine ⟨?_, ?_⟩
    · simp only [encodePosNum, bitsVal, ↓reduceIte, hv]
      rw [PosNum.cast_bit1]; ring
    · have hne : encodePosNum p ≠ [] := encodePosNum_nonempty p
      rw [encodePosNum, List.getLast?_cons_of_ne_nil hne]
      exact hl

theorem bitsVal_encodeNat (n : ℕ) : bitsVal (encodeNat n) = n := by
  unfold encodeNat
  cases hn : (n : Num) with
  | zero =>
    have : n = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) hn
      simpa using this
    subst this; rfl
  | pos p =>
    have h1 := (encodePosNum_eq_of_val p).1
    have h2 : (p : ℕ) = n := by
      have := congrArg (fun x : Num => (x : ℕ)) hn
      simpa using this.symm
    simpa [encodeNum, h2] using h1

private theorem bitsVal_pos_of_last_true (xs : List Bool) (h : xs.getLast? = some true) :
    0 < bitsVal xs := by
  induction xs with
  | nil => simp at h
  | cons b rest ih =>
    cases rest with
    | nil => simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h; decide
    | cons b2 rest2 =>
      rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at h
      have := ih h
      change 0 < (if b then 1 else 0) + 2 * bitsVal (b2 :: rest2)
      omega

private theorem encodeNat_of_last_true (l : List Bool) (hl : l.getLast? = some true) :
    l = encodeNat (bitsVal l) := by
  have huniq : ∀ (a b : List Bool),
      (a = [] ∨ a.getLast? = some true) →
      (b = [] ∨ b.getLast? = some true) →
      bitsVal a = bitsVal b → a = b := by
    intro a
    induction a with
    | nil =>
      intro b _ hb hv
      rcases hb with rfl | hb
      · rfl
      · exfalso
        have hpos := bitsVal_pos_of_last_true b hb
        simp [bitsVal] at hv; omega
    | cons x xs ih =>
      intro b ha hb hv
      have hxa : xs = [] ∧ x = true ∨ xs.getLast? = some true := by
        rcases ha with h | h
        · cases h
        · cases xs with
          | nil => left; simp only [List.getLast?_singleton, Option.some.injEq] at h; exact ⟨rfl, h⟩
          | cons y ys =>
            right
            rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at h
      cases b with
      | nil =>
        exfalso
        have hpos : 0 < bitsVal (x :: xs) := by
          rcases hxa with ⟨rfl, rfl⟩ | hxs
          · decide
          · have := bitsVal_pos_of_last_true xs hxs
            change 0 < (if x then 1 else 0) + 2 * bitsVal xs
            omega
        rw [hv] at hpos; exact Nat.lt_irrefl 0 hpos
      | cons y ys =>
        have hyb : ys = [] ∧ y = true ∨ ys.getLast? = some true := by
          rcases hb with h | h
          · cases h
          · cases ys with
            | nil =>
              left
              simp only [List.getLast?_singleton, Option.some.injEq] at h
              exact ⟨rfl, h⟩
            | cons z zs =>
              right
              rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at h
        simp only [bitsVal] at hv
        have hxy : x = y := by cases x <;> cases y <;> simp at hv ⊢ <;> omega
        subst hxy
        have hxsys : bitsVal xs = bitsVal ys := by cases x <;> simp at hv <;> omega
        have ha' : xs = [] ∨ xs.getLast? = some true := by
          rcases hxa with ⟨rfl, _⟩ | h
          · exact Or.inl rfl
          · exact Or.inr h
        have hb' : ys = [] ∨ ys.getLast? = some true := by
          rcases hyb with ⟨rfl, _⟩ | h
          · exact Or.inl rfl
          · exact Or.inr h
        rw [ih ys ha' hb' hxsys]
  apply huniq l (encodeNat (bitsVal l)) (Or.inr hl) _ (bitsVal_encodeNat (bitsVal l)).symm
  unfold encodeNat
  cases hn : ((bitsVal l) : Num) with
  | zero => exact Or.inl rfl
  | pos p => exact Or.inr (encodePosNum_eq_of_val p).2

private theorem bitsVal_stripLeadingFalse_reverse (r : List Bool) :
    bitsVal (stripLeadingFalse r).reverse = bitsVal r.reverse ∧
      ((stripLeadingFalse r).reverse = [] ∨
        (stripLeadingFalse r).reverse.getLast? = some true) := by
  induction r with
  | nil => simp [stripLeadingFalse]
  | cons b r ih =>
    cases b with
    | false =>
      rcases ih with ⟨hv, hl⟩
      refine ⟨?_, hl⟩
      simp only [stripLeadingFalse, List.reverse_cons, bitsVal_append, bitsVal,
        Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
      exact hv
    | true =>
      refine ⟨rfl, Or.inr ?_⟩
      simp [stripLeadingFalse]

theorem canonBits_eq_encodeNat (bs : List Bool) : canonBits bs = encodeNat (bitsVal bs) := by
  have h := bitsVal_stripLeadingFalse_reverse bs.reverse
  rw [List.reverse_reverse] at h
  rcases h with ⟨hv, hlast⟩
  unfold canonBits
  rcases hlast with hnil | htrue
  · rw [hnil] at hv ⊢
    rw [← hv]
    rfl
  · rw [← hv]
    exact encodeNat_of_last_true _ htrue

theorem length_encodeNat_succ (n : ℕ) : (encodeNat (n + 1)).length = Nat.log 2 (n + 1) + 1 := by
  rw [BinaryNatEncoding.length_encodeNat]
  have h1 : (n + 1).size ≤ Nat.log 2 (n + 1) + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1))
  have h2 : 2 ^ Nat.log 2 (n + 1) < 2 ^ (n + 1).size :=
    (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)).trans_lt (Nat.lt_size_self (n + 1))
  have h3 : Nat.log 2 (n + 1) < (n + 1).size :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
  omega

theorem encodeNat_append_replicate_false {w n : ℕ} (hn : n < 2 ^ w) :
    encodeNat n ++ List.replicate (w - (encodeNat n).length) false = fixedBits w n := by
  have hlen : (encodeNat n).length ≤ w := by
    rw [BinaryNatEncoding.length_encodeNat]
    exact Nat.size_le.mpr hn
  have h1 : (encodeNat n ++ List.replicate (w - (encodeNat n).length) false).length = w := by
    rw [List.length_append, List.length_replicate]; omega
  have h2 : bitsVal (encodeNat n ++ List.replicate (w - (encodeNat n).length) false) = n := by
    rw [bitsVal_append, bitsVal_encodeNat, bitsVal_replicate_false, mul_zero, add_zero]
  -- Two bitlists of length `w` with the same `bitsVal` are equal.
  have hinj : ∀ (w : ℕ) (a b : List Bool), a.length = w → b.length = w → bitsVal a = bitsVal b →
      a = b := by
    intro w
    induction w with
    | zero =>
      intro a b ha hb _
      rw [List.eq_nil_of_length_eq_zero ha, List.eq_nil_of_length_eq_zero hb]
    | succ w ih =>
      intro a b ha hb hv
      cases a with
      | nil => simp at ha
      | cons x xs =>
        cases b with
        | nil => simp at hb
        | cons y ys =>
          simp only [bitsVal] at hv
          have hxy : x = y := by cases x <;> cases y <;> simp at hv ⊢ <;> omega
          subst hxy
          have hxs : bitsVal xs = bitsVal ys := by cases x <;> simp at hv <;> omega
          rw [ih xs ys (by simpa using ha) (by simpa using hb) hxs]
  exact hinj w _ _ h1 (length_fixedBits w n) (h2.trans (bitsVal_fixedBits hn).symm)

-- Stack-level binary operations

def incUnbBits : List Bool → List Bool
  | [] => [true]
  | false :: rest => true :: rest
  | true :: rest => false :: incUnbBits rest

theorem incUnbBits_encodeNat (n : ℕ) : incUnbBits (encodeNat n) = encodeNat (n + 1) := by
  have hval : ∀ bs, bitsVal (incUnbBits bs) = bitsVal bs + 1 := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [incUnbBits, bitsVal, ih] <;> omega
  have hlast : ∀ bs, (bs = [] ∨ bs.getLast? = some true) →
      (incUnbBits bs).getLast? = some true := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro h
      cases b with
      | false =>
        cases bs with
        | nil => rfl
        | cons c cs =>
          rcases h with h | h
          · cases h
          · rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at h
            simp only [incUnbBits]
            rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)]
            exact h
      | true =>
        cases bs with
        | nil => rfl
        | cons c cs =>
          rcases h with h | h
          · cases h
          · rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at h
            have hih := ih (Or.inr h)
            have hne : incUnbBits (c :: cs) ≠ [] := by intro he; simp [he] at hih
            simp only [incUnbBits]
            rw [List.getLast?_cons_of_ne_nil hne]
            exact hih
  have h0 : encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
    unfold encodeNat
    cases hn : (n : Num) with
    | zero => exact Or.inl rfl
    | pos p => exact Or.inr (encodePosNum_eq_of_val p).2
  have hl := hlast _ h0
  rw [encodeNat_of_last_true _ hl, hval, bitsVal_encodeNat]

def incFixBits : List Bool → List Bool
  | [] => []
  | false :: rest => true :: rest
  | true :: rest => false :: incFixBits rest

theorem length_incFixBits (bs : List Bool) : (incFixBits bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [incFixBits, ih]

theorem incFixBits_fixedBits {w v : ℕ} (hv : v + 1 < 2 ^ w) :
    incFixBits (fixedBits w v) = fixedBits w (v + 1) := by
  induction w generalizing v with
  | zero => simp at hv
  | succ w ih =>
    simp only [fixedBits]
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · have h1 : (v + 1) % 2 = 1 := by omega
      have h2 : (v + 1) / 2 = v / 2 := by omega
      simp [incFixBits, h, h1, h2]
    · have h1 : (v + 1) % 2 = 0 := by omega
      have h2 : (v + 1) / 2 = v / 2 + 1 := by omega
      have hlt : v / 2 + 1 < 2 ^ w := by rw [pow_succ'] at hv; omega
      simp [incFixBits, h, h1, h2, ih hlt]

theorem incFixBits_allTrue (w : ℕ) :
    incFixBits (List.replicate w true) = List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, incFixBits, ih]

def decFixBits : List Bool → List Bool
  | [] => []
  | true :: rest => false :: rest
  | false :: rest => true :: decFixBits rest

theorem length_decFixBits (bs : List Bool) : (decFixBits bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [decFixBits, ih]

theorem decFixBits_fixedBits {w v : ℕ} (hv : v + 1 < 2 ^ w) :
    decFixBits (fixedBits w (v + 1)) = fixedBits w v := by
  induction w generalizing v with
  | zero => simp at hv
  | succ w ih =>
    simp only [fixedBits]
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · have h1 : (v + 1) % 2 = 1 := by omega
      have h2 : (v + 1) / 2 = v / 2 := by omega
      simp [decFixBits, h, h1, h2]
    · have h1 : (v + 1) % 2 = 0 := by omega
      have h2 : (v + 1) / 2 = v / 2 + 1 := by omega
      have hlt : v / 2 + 1 < 2 ^ w := by rw [pow_succ'] at hv; omega
      simp [decFixBits, h, h1, h2, ih hlt]

theorem fixedBits_zero (w : ℕ) : fixedBits w 0 = List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simp [fixedBits, List.replicate_succ, ih]

theorem fixedBits_max (w : ℕ) : fixedBits w (2 ^ w - 1) = List.replicate w true := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have h1 : (2 ^ (w + 1) - 1) % 2 = 1 := by rw [pow_succ']; omega
    have h2 : (2 ^ (w + 1) - 1) / 2 = 2 ^ w - 1 := by rw [pow_succ']; omega
    simp [fixedBits, List.replicate_succ, h1, h2, ih]

theorem all_false_fixedBits {w v : ℕ} (hv : v < 2 ^ w) :
    (fixedBits w v).all (· == false) = decide (v = 0) := by
  induction w generalizing v with
  | zero =>
    simp only [pow_zero] at hv
    have : v = 0 := by omega
    subst this; rfl
  | succ w ih =>
    simp only [fixedBits, List.all_cons]
    have hdiv : v / 2 < 2 ^ w := by rw [pow_succ'] at hv; omega
    rw [ih hdiv]
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · simp only [h, show ¬ (0 = 1) by decide, decide_false, beq_self_eq_true, Bool.true_and]
      rw [Bool.eq_iff_iff]; simp; omega
    · simp only [h, decide_true, show (true == false) = false by rfl, Bool.false_and]
      rw [Bool.eq_iff_iff]; simp; omega

theorem all_true_fixedBits {w v : ℕ} (hv : v < 2 ^ w) :
    (fixedBits w v).all (· == true) = decide (v = 2 ^ w - 1) := by
  induction w generalizing v with
  | zero =>
    simp only [pow_zero] at hv
    have : v = 0 := by omega
    subst this; rfl
  | succ w ih =>
    simp only [fixedBits, List.all_cons]
    have hdiv : v / 2 < 2 ^ w := by rw [pow_succ'] at hv; omega
    rw [ih hdiv]
    have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · simp only [h, show ¬ (0 = 1) by decide, decide_false, show (false == true) = false by rfl,
        Bool.false_and]
      rw [Bool.eq_iff_iff]; simp [pow_succ']; omega
    · simp only [h, decide_true, beq_self_eq_true, Bool.true_and]
      rw [Bool.eq_iff_iff]; simp [pow_succ']; omega

theorem msb_fixedBits_pow {W t : ℕ} (ht : t ≤ 2 ^ W) :
    (fixedBits (W + 1) t).reverse.headD false = decide (t = 2 ^ W) := by
  have hgen : ∀ (w v : ℕ), v < 2 ^ (w + 1) →
      (fixedBits (w + 1) v).reverse.headD false = decide (2 ^ w ≤ v) := by
    intro w
    induction w with
    | zero =>
      intro v hv
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl <;> rfl
    | succ w ih =>
      intro v hv
      conv_lhs =>
        rw [show fixedBits (w + 1 + 1) v = decide (v % 2 = 1) :: fixedBits (w + 1) (v / 2) from rfl,
          List.reverse_cons]
      have hne : (fixedBits (w + 1) (v / 2)).reverse ≠ [] := by
        intro h
        have := congrArg List.length h
        simp [length_fixedBits] at this
      have hhead : ∀ (l : List Bool) (x : Bool),
          l ≠ [] → (l ++ [x]).headD false = l.headD false := by
        intro l x hl; cases l with | nil => exact (hl rfl).elim | cons _ _ => rfl
      rw [hhead _ _ hne, ih (v / 2) (by rw [pow_succ'] at hv; omega)]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, pow_succ']
      omega
  have hlt : t < 2 ^ (W + 1) := by rw [pow_succ']; have := Nat.one_le_two_pow (n := W); omega
  rw [hgen W t hlt, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  omega

-- Compare two equal-length LSB-first bit lists from LSB to MSB.
def ltBitsLoop : List Bool → List Bool → Bool → Bool
  | a :: as, b :: bs, acc => ltBitsLoop as bs (if a == b then acc else b)
  | _, _, acc => acc

theorem ltBitsLoop_eq (as bs : List Bool) (acc : Bool) (hlen : as.length = bs.length) :
    ltBitsLoop as bs acc =
      if bitsVal as = bitsVal bs then acc else decide (bitsVal as < bitsVal bs) := by
  induction as generalizing bs acc with
  | nil =>
    cases bs with
    | nil => simp [ltBitsLoop, bitsVal]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [ltBitsLoop, bitsVal]
      rw [ih bs _ (by simpa using hlen)]
      rcases lt_trichotomy (bitsVal as) (bitsVal bs) with h | h | h
      · have h1 : (if a = true then 1 else 0) + 2 * bitsVal as ≠
            (if b = true then 1 else 0) + 2 * bitsVal bs := by
          cases a <;> cases b <;> simp <;> omega
        have h2 : (if a = true then 1 else 0) + 2 * bitsVal as <
            (if b = true then 1 else 0) + 2 * bitsVal bs := by
          cases a <;> cases b <;> simp <;> omega
        simp [h.ne, h, h1, h2]
      · simp only [h, ↓reduceIte, Nat.add_right_cancel_iff]
        cases a <;> cases b <;> simp
      · have h1 : (if a = true then 1 else 0) + 2 * bitsVal as ≠
            (if b = true then 1 else 0) + 2 * bitsVal bs := by
          cases a <;> cases b <;> simp <;> omega
        have h2 : ¬ ((if a = true then 1 else 0) + 2 * bitsVal as <
            (if b = true then 1 else 0) + 2 * bitsVal bs) := by
          cases a <;> cases b <;> simp <;> omega
        simp [h.ne', h1, h2, not_lt.mpr h.le]

theorem ltBitsLoop_fixedBits {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    ltBitsLoop (fixedBits w a) (fixedBits w b) false = decide (a < b) := by
  rw [ltBitsLoop_eq _ _ _ (by simp [length_fixedBits]), bitsVal_fixedBits ha, bitsVal_fixedBits hb]
  by_cases h : a = b <;> simp [h]

theorem fixedBits_powTwoPlusOne {W : ℕ} (hW : 2 ≤ W) :
    fixedBits (W + 2) (2 ^ W + 1) =
      true :: (List.replicate (W - 1) false ++ [true, false]) := by
  have h1 : (2 ^ W + 1) % 2 = 1 := by
    have : 2 ∣ 2 ^ W := dvd_pow_self 2 (by omega)
    omega
  have h2 : (2 ^ W + 1) / 2 = 2 ^ (W - 1) := by
    have hpow : 2 ^ W = 2 * 2 ^ (W - 1) := by
      conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ']
    omega
  have hpowBits : ∀ k : ℕ, fixedBits (k + 2) (2 ^ k) =
      List.replicate k false ++ [true, false] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hm : (2 ^ (k + 1)) % 2 = 0 := by rw [pow_succ']; omega
      have hd : (2 ^ (k + 1)) / 2 = 2 ^ k := by rw [pow_succ']; omega
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, fixedBits, hm, hd]
      simp only [show ¬ (0 = 1) by decide, decide_false, ih, List.replicate_succ, List.cons_append]
  rw [show W + 2 = ((W - 1) + 2) + 1 by omega, fixedBits]
  simp only [h1, decide_true, h2]
  exact congrArg (true :: ·) (hpowBits (W - 1))

-- Nested self-delimiting bitstring encoding

def doubleTrue (s : List Bool) : List Bool :=
  s.flatMap fun b => [true, b]

theorem doubleTrue_nil : doubleTrue [] = [] := rfl

theorem doubleTrue_cons (b : Bool) (s : List Bool) :
    doubleTrue (b :: s) = true :: b :: doubleTrue s := rfl

theorem doubleTrue_append (u v : List Bool) :
    doubleTrue (u ++ v) = doubleTrue u ++ doubleTrue v := by
  simp [doubleTrue]

theorem delimit_eq_doubleTrue (s : List Bool) :
    delimit s = doubleTrue s ++ [false] := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [delimit, doubleTrue_cons, ih]

theorem doubleTrue_iter_append (d : ℕ) (u v : List Bool) :
    doubleTrue^[d] (u ++ v) = doubleTrue^[d] u ++ doubleTrue^[d] v := by
  induction d generalizing u v with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      doubleTrue_append, ih]

theorem doubleTrue_iter_delimit (d : ℕ) (s : List Bool) :
    doubleTrue^[d] (delimit s) = doubleTrue^[d + 1] s ++ doubleTrue^[d] [false] := by
  rw [delimit_eq_doubleTrue, doubleTrue_iter_append, Function.iterate_succ_apply]

theorem doubleTrue_three_eq (s : List Bool) :
    doubleTrue^[3] s = s.flatMap fun b => [true, true, true, true, true, true, true, b] := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change doubleTrue (doubleTrue (doubleTrue (b :: s))) = _
    simp only [doubleTrue_cons, List.flatMap_cons, List.cons_append, List.nil_append]
    exact congrArg (fun r => true :: true :: true :: true :: true :: true :: true :: b :: r) ih

-- Bitstring emitted for one natural number reference inside a gate inside `delimit (bitEncode C)`.
def emitRefBits (r : ℕ) : List Bool :=
  doubleTrue^[2] (delimit (encodeNat r))

theorem emitRefBits_eq (r : ℕ) :
    emitRefBits r =
      (encodeNat r).flatMap (fun b => [true, true, true, true, true, true, true, b]) ++
        [true, true, true, false] := by
  unfold emitRefBits
  rw [doubleTrue_iter_delimit 2 (encodeNat r), doubleTrue_three_eq]
  rfl

-- Exact bitstring emitted for one gate `(kind, refs)` inside `delimit (bitEncode C)`.
def emitGateBits (g : ℕ × List ℕ) : List Bool :=
  doubleTrue (delimit (bitEncode g))

theorem emitGateBits_eq (kind : ℕ) (refs : List ℕ) :
    emitGateBits (kind, refs) =
      emitRefBits kind ++ (refs.map emitRefBits).flatten ++ [true, false] := by
  unfold emitGateBits emitRefBits
  have h1 : bitEncode (kind, refs) =
      delimit (encodeNat kind) ++ (refs.map fun r => delimit (encodeNat r)).flatten := by
    change delimit (bitEncode kind) ++ ((refs.map bitEncode).map delimit).flatten = _
    simp [BinaryNatEncoding.bitEncode_nat, List.map_map, Function.comp_def]
  rw [h1, delimit_eq_doubleTrue, doubleTrue_append]
  have h2 : doubleTrue (doubleTrue (delimit (encodeNat kind) ++
      (refs.map fun r => delimit (encodeNat r)).flatten)) =
      doubleTrue^[2] (delimit (encodeNat kind)) ++
        (refs.map fun r => doubleTrue^[2] (delimit (encodeNat r))).flatten := by
    clear h1
    change doubleTrue^[2] _ = _
    rw [doubleTrue_iter_append]
    congr 1
    induction refs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, List.flatten_cons]
      rw [doubleTrue_iter_append, ih]
  rw [h2]
  rfl

theorem bitEncode_cvp_eq (n : ℕ) (C : List (ℕ × List ℕ)) (w : List Bool) :
    bitEncode (n, C, w) =
      delimit (encodeNat n) ++
        (C.map emitGateBits).flatten ++ [false] ++
        w.flatMap (fun b => [true, b, false]) := by
  change delimit (bitEncode n) ++
      (delimit ((C.map bitEncode |>.map delimit).flatten) ++
        ((w.map fun b => [b]).map delimit).flatten) = _
  rw [BinaryNatEncoding.bitEncode_nat,
    delimit_eq_doubleTrue ((C.map bitEncode |>.map delimit).flatten)]
  have hC : doubleTrue ((C.map bitEncode |>.map delimit).flatten) =
      (C.map emitGateBits).flatten := by
    induction C with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, List.flatten_cons, doubleTrue_append, ih, emitGateBits]
  have hW : ((w.map fun b => [b]).map delimit).flatten = w.flatMap (fun b => [true, b, false]) := by
    induction w with
    | nil => rfl
    | cons b ws ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, delimit, ih]
  rw [hC, hW]
  simp only [List.append_assoc]

-- Connecting `gateIdx` to `canonBits` of concatenated fixed-width counters.
theorem canonBits_gateIdx {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : Cslib.Turing.SingleTapeTM Symbol) {W t i o : ℕ}
    (ht : t ≤ 2 ^ W) (hi : i < 2 ^ (W + 2)) (ho : o < Tableau.blockSize tm) :
    canonBits (fixedBits (Tableau.cellBits tm) o ++ fixedBits (W + 2) i ++
        fixedBits (W + 1) t) =
      encodeNat (Tableau.gateIdx tm W t i o) := by
  rw [canonBits_eq_encodeNat]
  congr 1
  have ht' : t < 2 ^ (W + 1) := by rw [pow_succ']; have := Nat.one_le_two_pow (n := W); omega
  have ho' : o < 2 ^ Tableau.cellBits tm := ho
  rw [bitsVal_append, bitsVal_append, length_fixedBits, List.length_append,
    length_fixedBits, length_fixedBits,
    bitsVal_fixedBits ho', bitsVal_fixedBits hi, bitsVal_fixedBits ht']
  unfold Tableau.gateIdx Tableau.blockSize
  rw [pow_add]
  ring

end MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal.BinaryBits
