/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCPTheorem.GraphPowering
public import CSLibExt.Complexity.PCPTheorem.PolyTimeSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time compilation of Dinur preprocessing and graph powering

This file compiles `powerCSP explicitExpanderFamily G t` (for any fixed constant
walk length `t : ℕ`) into an `IsPolyTime` map on bitstring-encoded CSP instances `(uV, G)` where
`uV : List Bool` is a unary witness bounding `G.numVars ≤ uV.length`.

## Main definitions and results

* `isPolyTime_listSum`, `isPolyTime_idxOfNat`, `isPolyTime_dedupNat`, `isPolyTime_levelOfAndSize`;
* `powerCSPEncBounded t (uV, G) : PoweredCSPEnc`, proved `IsPolyTime` for every fixed `t : ℕ`
  (`isPolyTime_powerCSPEncBounded`);
* `decodePoweredCSP_powerCSPEncBounded`: exact agreement with `powerCSP E0 (decodeCSP16 G) t`
  whenever `G.1 ≤ uV.length`.
-/

@[expose] public section

namespace Cslib.Complexity.PCPTheorem

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
  Cslib.Complexity.PolyTimeCore Cslib.Complexity.PolyTimeLib

/-! ### Reusable `PolyTimeLib` list and numeric helpers -/

private theorem size_add_le (x y : ℕ) : (x + y).size ≤ max x.size y.size + 1 := by
  rw [Nat.size_le]
  have hx := Nat.lt_size_self x
  have hy := Nat.lt_size_self y
  have h1 : 2 ^ x.size ≤ 2 ^ max x.size y.size :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : 2 ^ y.size ≤ 2 ^ max x.size y.size :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hp : 2 ^ (max x.size y.size + 1) = 2 * 2 ^ max x.size y.size := by rw [Nat.pow_succ]; ring
  omega

private theorem size_mul_le (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  rw [Nat.size_le, Nat.pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)

private theorem foldl_sum_eq (l : List ℕ) (acc : ℕ) :
    l.foldl (fun s a => s + a) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih => simp [ih]; omega

private theorem size_sum_le_bitEncode (l : List ℕ) :
    l.sum.size ≤ (bitEncode l).length := by
  induction l with
  | nil => simp [bitEncode_nil]
  | cons a t ih =>
      rw [List.sum_cons, length_bitEncode_cons, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
      have h := size_add_le a t.sum
      have hm : max a.size t.sum.size ≤ a.size + (bitEncode t).length :=
        max_le (by omega) (ih.trans (by omega))
      omega

/-- **`List.sum` on `List ℕ` is polynomial-time.** -/
theorem isPolyTime_listSum : IsPolyTime (List.sum : List ℕ → ℕ) := by
  let B : Polynomial ℕ := Polynomial.X + Polynomial.C 1
  have hfold := isPolyTime_foldl_poly (σ := ℕ) (α := ℕ) isPolyTime_natAdd B (fun acc l i _ => by
    rw [foldl_sum_eq, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    have h1 := size_add_le acc (l.take i).sum
    have h2 := size_sum_le_bitEncode (l.take i)
    have h3 := length_bitEncode_take_le l i
    have hN : (bitEncode (acc, l)).length = 2 * acc.size + 1 + (bitEncode l).length := by
      simp only [length_bitEncode_pair, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    have hm : max acc.size (l.take i).sum.size ≤ (bitEncode (acc, l)).length :=
      max_le (by omega) (by omega)
    simp only [B, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega)
  refine isPolyTime_of_eq ((isPolyTime_pair (isPolyTime_const (0 : ℕ)) isPolyTime_id).comp hfold)
    fun l => ?_
  simp only [Function.comp_apply, id_eq]
  rw [foldl_sum_eq, Nat.zero_add]

/-- One step of `List.idxOf` implemented via `foldl`. -/
def idxOfStep (st : ℕ × (Bool × ℕ)) (x : ℕ) : ℕ × (Bool × ℕ) :=
  if st.2.1 then st
  else if decide (x = st.1) then (st.1, (true, st.2.2))
  else (st.1, (false, st.2.2 + 1))

private theorem foldl_idxOfStep (l : List ℕ) :
    ∀ (target : ℕ) (found : Bool) (k : ℕ),
      l.foldl idxOfStep (target, (found, k)) =
        if found then (target, (true, k))
        else (target, (decide (target ∈ l), k + l.idxOf target)) := by
  induction l with
  | nil =>
      intro target found k
      cases found <;> simp
  | cons a t ih =>
      intro target found k
      cases found with
      | true =>
          simp only [List.foldl_cons, idxOfStep, ite_true, ih]
      | false =>
          simp only [List.foldl_cons, idxOfStep, Bool.false_eq_true, ite_false]
          by_cases h : a = target
          · subst h
            simp only [decide_true, ite_true, ih, List.mem_cons, true_or, List.idxOf_cons_self,
              Nat.add_zero]
          · have hne : target ≠ a := Ne.symm h
            simp only [h, decide_false, Bool.false_eq_true, ite_false, ih, List.mem_cons, hne,
              false_or, List.idxOf_cons_ne _ (by simpa using h)]
            congr 2; omega

/-- **`List.idxOf` on `List ℕ` is polynomial-time.** -/
theorem isPolyTime_idxOfNat : IsPolyTime (fun p : List ℕ × ℕ => p.1.idxOf p.2) := by
  have hstep : IsPolyTime (fun q : (ℕ × (Bool × ℕ)) × ℕ => idxOfStep q.1 q.2) :=
    isPolyTime_ite ((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_fst)
      isPolyTime_fst
      (isPolyTime_ite
        ((isPolyTime_pair isPolyTime_snd (isPolyTime_fst.comp isPolyTime_fst)).comp isPolyTime_beq)
        (isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst)
          (isPolyTime_pair (isPolyTime_const true)
            ((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_snd)))
        (isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst)
          (isPolyTime_pair (isPolyTime_const false)
            (((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_snd).comp isPolyTime_natSucc))))
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 8
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨target, ⟨found, k⟩⟩ l i _ => by
    rw [foldl_idxOfStep]
    set N := (bitEncode ((target, (found, k)), l)).length
    have hN : N = 2 * (2 * target.size + 1 + (2 * 1 + 1 + k.size)) + 1 + (bitEncode l).length := by
      simp only [N, length_bitEncode_pair, bitEncode_bool, List.length_singleton,
        MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    have hidx_le : (l.take i).idxOf target ≤ (l.take i).length := List.idxOf_le_length
    have htake_le : (l.take i).length ≤ l.length := by simp
    have hl_le := length_le_length_bitEncode_list l
    have hk_add : (k + (l.take i).idxOf target).size ≤ k.size + l.length + 1 := by
      have h1 := size_add_le k ((l.take i).idxOf target)
      have h2 : ((l.take i).idxOf target).size ≤ l.length := by
        have hlt : (l.take i).idxOf target < 2 ^ l.length :=
          lt_of_le_of_lt (hidx_le.trans htake_le) Nat.lt_two_pow_self
        exact Nat.size_le.mpr hlt
      have hm : max k.size ((l.take i).idxOf target).size ≤ k.size + l.length :=
        max_le (by omega) (by omega)
      omega
    cases found <;>
      simp only [ite_true, Bool.false_eq_true, ite_false, length_bitEncode_pair, bitEncode_bool,
        List.length_singleton, MetaMathlibExt.BinaryNatEncoding.length_bitEncode, B,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> omega)
  have hprep : IsPolyTime (fun p : List ℕ × ℕ => ((p.2, (false, (0 : ℕ))), p.1)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_snd (isPolyTime_const (false, (0 : ℕ))))
      isPolyTime_fst
  refine isPolyTime_of_eq (((hprep.comp hfold).comp isPolyTime_snd).comp isPolyTime_snd)
    fun ⟨l, a⟩ => ?_
  simp only [Function.comp_apply, foldl_idxOfStep, Bool.false_eq_true, ite_false, Nat.zero_add]

/-- One step of `dedupNat` via `foldl` over the reversed list. -/
def dedupNatStep (acc : List ℕ) (x : ℕ) : List ℕ :=
  if acc.all fun y => !decide (y = x) then x :: acc else acc

private theorem foldl_dedupNatStep_reverse (l : List ℕ) :
    l.reverse.foldl dedupNatStep [] = dedupNat l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      simp only [dedupNatStep, dedupNat]
      by_cases hmem : a ∈ dedupNat t
      · have hall : ((dedupNat t).all fun y => !decide (y = a)) = false := by
          rw [List.all_eq_false]
          exact ⟨a, hmem, by simp⟩
        simp [hmem, hall]
      · have hall : ((dedupNat t).all fun y => !decide (y = a)) = true := by
          rw [List.all_eq_true]
          intro y hy
          have hne : y ≠ a := fun h => hmem (h ▸ hy)
          simp [hne]
        simp [hmem, hall]

/-- **`dedupNat` is polynomial-time.** -/
theorem isPolyTime_dedupNat : IsPolyTime dedupNat := by
  have hnotMem : IsPolyTime (fun p : List ℕ × ℕ => p.1.all fun y => !decide (y = p.2)) :=
    (isPolyTime_pair isPolyTime_snd isPolyTime_fst).comp
      (isPolyTime_allWithEnv
        (((isPolyTime_pair isPolyTime_snd isPolyTime_fst).comp isPolyTime_beq).comp isPolyTime_not))
  have hstep : IsPolyTime (fun p : List ℕ × ℕ => dedupNatStep p.1 p.2) :=
    isPolyTime_ite hnotMem
      ((isPolyTime_pair isPolyTime_snd isPolyTime_fst).comp isPolyTime_cons)
      isPolyTime_fst
  let B : Polynomial ℕ := Polynomial.X
  have hfold := isPolyTime_foldl_poly hstep B (fun acc l i _ => by
    have hgrow : ∀ (xs : List ℕ) (a0 : List ℕ),
        (bitEncode (xs.foldl dedupNatStep a0)).length ≤
          (bitEncode a0).length + (bitEncode xs).length := by
      intro xs
      induction xs with
      | nil => intro a0; simp
      | cons x t ih =>
          intro a0
          simp only [List.foldl_cons, dedupNatStep]
          split_ifs
          · have h1 := ih (x :: a0)
            rw [length_bitEncode_cons] at h1 ⊢
            omega
          · have h1 := ih a0
            rw [length_bitEncode_cons]
            omega
    have h1 := hgrow (l.take i) acc
    have h2 := length_bitEncode_take_le l i
    have hN := length_bitEncode_pair acc l
    simp only [B, Polynomial.eval_X]
    change (bitEncode ((l.take i).foldl dedupNatStep acc)).length ≤ _
    omega)
  have hprep : IsPolyTime (fun l : List ℕ => (([] : List ℕ), l.reverse)) :=
    isPolyTime_pair (isPolyTime_const ([] : List ℕ)) isPolyTime_reverse
  refine isPolyTime_of_eq (hprep.comp hfold) fun l => ?_
  simp only [Function.comp_apply, foldl_dedupNatStep_reverse]

/-- Replicate a constant `c` copies of `false` per element of `l` (without reducing `c`). -/
theorem isPolyTime_flatMap_replicate_const {α : Type} [BitstringEncoding α] [Inhabited α] (c : ℕ) :
    IsPolyTime (fun l : List α => l.flatMap fun _ => List.replicate c false) :=
  (isPolyTime_pair (isPolyTime_const false) isPolyTime_id).comp
    (isPolyTime_flatMapWithEnv (isPolyTime_const (List.replicate c false)))

/-- Build `List.range (min k u.length)` from a unary bound list `u` and target `k`. -/
def rangeBounded (u : List Bool) (k : ℕ) : List ℕ :=
  ((u.zipIdx).map Prod.snd).take k

private theorem range'_zero_eq_range (n : ℕ) : List.range' 0 n = List.range n := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp

theorem rangeBounded_eq (u : List Bool) (k : ℕ) (hk : k ≤ u.length) :
    rangeBounded u k = List.range k := by
  have hzip : ∀ (l : List Bool) (s : ℕ), (l.zipIdx s).map Prod.snd = List.range' s l.length := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons _ t ih => intro s; simp [List.zipIdx_cons, ih, List.range'_succ]
  simp only [rangeBounded, hzip, range'_zero_eq_range, List.take_range, Nat.min_eq_left hk]

theorem isPolyTime_rangeBounded : IsPolyTime (fun p : List Bool × ℕ => rangeBounded p.1 p.2) :=
  (isPolyTime_pair isPolyTime_snd
    ((isPolyTime_fst.comp isPolyTime_zipIdx).comp (isPolyTime_map isPolyTime_snd))).comp
    isPolyTime_take

/-! ### `levelOf` and `E.size (levelOf E k)` in polynomial time -/

/-- One step of the `O(log k)` expander-level finder. -/
def levelStep (b : ℕ) (st : ℕ × (Bool × (ℕ × ℕ))) (_ : Bool) :
    ℕ × (Bool × (ℕ × ℕ)) :=
  let k := st.1
  if st.2.1 then st
  else if decide (k ≤ st.2.2.2) then (k, (true, st.2.2))
  else (k, (false, (st.2.2.1 + 1, b * st.2.2.2)))

/-- Compute `(levelOf E k, E.size (levelOf E k))` in `O(log k)` steps by folding over
`false :: Computability.encodeNat k`. -/
def levelOfAndSize (E : ExpanderFamily) (k : ℕ) : ℕ × ℕ :=
  ((false :: Computability.encodeNat k).foldl (levelStep E.base) (k, (false, (0, E.base)))).2.2

private theorem levelOfFrom_min_aux (b k lvl fuel : ℕ) (h : lvl = 0 ∨ b ^ lvl < k) :
    levelOfFrom b k lvl fuel = 0 ∨ b ^ (levelOfFrom b k lvl fuel) < k := by
  induction fuel generalizing lvl with
  | zero => simpa [levelOfFrom] using h
  | succ fuel ih =>
      simp only [levelOfFrom]
      split_ifs with hk
      · exact h
      · exact ih (lvl + 1) (Or.inr (Nat.lt_of_not_ge hk))

private theorem foldl_levelStep_done (b k lvl pow : ℕ) (l : List Bool) :
    l.foldl (levelStep b) (k, (true, (lvl, pow))) = (k, (true, (lvl, pow))) := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [levelStep, ih]

private theorem foldl_levelStep_eq (b : ℕ) (l : List Bool) :
    ∀ (k lvl : ℕ),
      k ≤ b ^ (lvl + l.length) →
      (l.foldl (levelStep b) (k, (false, (lvl, b ^ (lvl + 1))))).2.2 =
        (levelOfFrom b k lvl l.length, b ^ (levelOfFrom b k lvl l.length + 1)) := by
  induction l with
  | nil =>
      intro k lvl _
      simp [levelOfFrom]
  | cons _ t ih =>
      intro k lvl hbound
      simp only [List.foldl_cons, levelStep, Bool.false_eq_true, ite_false, List.length_cons,
        levelOfFrom]
      by_cases hle : k ≤ b ^ (lvl + 1)
      · simp only [hle, decide_true, ite_true, foldl_levelStep_done]
      · simp only [hle, decide_false, Bool.false_eq_true, ite_false]
        have hpow : b * b ^ (lvl + 1) = b ^ (lvl + 1 + 1) := by rw [← pow_succ']
        rw [hpow]
        have hbound' : k ≤ b ^ (lvl + 1 + t.length) := by
          have : lvl + 1 + t.length = lvl + (t.length + 1) := by omega
          rw [this]; exact hbound
        exact ih k (lvl + 1) hbound'

private theorem levelOfFrom_eq_of_ge (b k lvl f1 f2 : ℕ)
    (h1 : k ≤ b ^ (lvl + 1 + f1)) (h2 : k ≤ b ^ (lvl + 1 + f2)) :
    levelOfFrom b k lvl f1 = levelOfFrom b k lvl f2 := by
  induction f1 generalizing lvl f2 with
  | zero =>
      have hle : k ≤ b ^ (lvl + 1) := by simpa using h1
      cases f2 with
      | zero => rfl
      | succ f2 => simp [levelOfFrom, hle]
  | succ f1 ih =>
      cases f2 with
      | zero =>
          have hle : k ≤ b ^ (lvl + 1) := by simpa using h2
          simp [levelOfFrom, hle]
      | succ f2 =>
          simp only [levelOfFrom]
          split_ifs with hle
          · rfl
          · exact ih (lvl + 1) f2 (by convert h1 using 2; omega) (by convert h2 using 2; omega)

theorem levelOfAndSize_eq (E : ExpanderFamily) (k : ℕ) :
    levelOfAndSize E k = (levelOf E k, E.size (levelOf E k)) := by
  have hlen : (false :: Computability.encodeNat k).length = k.size + 1 := by
    simp [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  have hlt1 : k ≤ E.base ^ (0 + (false :: Computability.encodeNat k).length) := by
    rw [zero_add, hlen]
    calc k ≤ 2 ^ k.size := (Nat.lt_size_self k).le
      _ ≤ 2 ^ (k.size + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ E.base ^ (k.size + 1) := Nat.pow_le_pow_left E.base_ge_two _
  have hstep := foldl_levelStep_eq E.base (false :: Computability.encodeNat k) k 0 hlt1
  simp only [zero_add, pow_one, hlen] at hstep
  have heq : levelOfFrom E.base k 0 (k.size + 1) = levelOf E k := by
    apply levelOfFrom_eq_of_ge
    · rw [zero_add]
      calc k ≤ 2 ^ k.size := (Nat.lt_size_self k).le
        _ ≤ 2 ^ (1 + (k.size + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ E.base ^ (1 + (k.size + 1)) := Nat.pow_le_pow_left E.base_ge_two _
    · rw [zero_add]
      calc k ≤ 2 ^ k := Nat.lt_two_pow_self.le
        _ ≤ 2 ^ (1 + k) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ E.base ^ (1 + k) := Nat.pow_le_pow_left E.base_ge_two _
  simpa [levelOfAndSize, ExpanderFamily.size, heq] using hstep

private theorem foldl_levelStep_bound (b : ℕ) (l : List Bool) :
    ∀ (k : ℕ) (done : Bool) (lvl pow : ℕ),
      let st := l.foldl (levelStep b) (k, (done, (lvl, pow)))
      st.1 = k ∧ st.2.2.1 ≤ lvl + l.length ∧
        st.2.2.2 ≤ max pow (b * k) := by
  induction l with
  | nil => intro k done lvl pow; simp
  | cons _ t ih =>
      intro k done lvl pow
      simp only [List.foldl_cons, levelStep, List.length_cons]
      cases done with
      | true =>
          simp only [ite_true]
          obtain ⟨h1, h2, h3⟩ := ih k true lvl pow
          exact ⟨h1, by omega, h3⟩
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          by_cases hle : k ≤ pow
          · simp only [hle, decide_true, ite_true]
            obtain ⟨h1, h2, h3⟩ := ih k true lvl pow
            exact ⟨h1, by omega, h3⟩
          · simp only [hle, decide_false, Bool.false_eq_true, ite_false]
            obtain ⟨h1, h2, h3⟩ := ih k false (lvl + 1) (b * pow)
            have hbp : b * pow ≤ b * k := Nat.mul_le_mul_left b (by omega)
            have hmax : max (b * pow) (b * k) ≤ max pow (b * k) :=
              max_le (hbp.trans (le_max_right _ _)) (le_max_right _ _)
            exact ⟨h1, by omega, h3.trans hmax⟩

theorem isPolyTime_levelOfAndSize (E : ExpanderFamily) : IsPolyTime (levelOfAndSize E) := by
  have hk : IsPolyTime (fun q : (ℕ × (Bool × (ℕ × ℕ))) × Bool => q.1.1) :=
    isPolyTime_fst.comp isPolyTime_fst
  have hdone : IsPolyTime (fun q : (ℕ × (Bool × (ℕ × ℕ))) × Bool => q.1.2.1) :=
    (isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_fst
  have hlvl : IsPolyTime (fun q : (ℕ × (Bool × (ℕ × ℕ))) × Bool => q.1.2.2.1) :=
    ((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_snd).comp isPolyTime_fst
  have hpow : IsPolyTime (fun q : (ℕ × (Bool × (ℕ × ℕ))) × Bool => q.1.2.2.2) :=
    ((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_snd).comp isPolyTime_snd
  have hstep : IsPolyTime (fun q : (ℕ × (Bool × (ℕ × ℕ))) × Bool => levelStep E.base q.1 q.2) :=
    isPolyTime_ite hdone isPolyTime_fst
      (isPolyTime_ite ((isPolyTime_pair hk hpow).comp isPolyTime_natLe)
        (isPolyTime_pair hk (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair hlvl hpow)))
        (isPolyTime_pair hk
          (isPolyTime_pair (isPolyTime_const false)
            (isPolyTime_pair (hlvl.comp isPolyTime_natSucc)
              ((isPolyTime_pair (isPolyTime_const E.base) hpow).comp isPolyTime_natMul)))))
  let B : Polynomial ℕ := Polynomial.C 16 * Polynomial.X + Polynomial.C (2 * E.base.size + 16)
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨k, ⟨done, ⟨lvl, pow⟩⟩⟩ l i _ => by
    obtain ⟨h1, h2, h3⟩ := foldl_levelStep_bound E.base (l.take i) k done lvl pow
    set st := (l.take i).foldl (levelStep E.base) (k, (done, (lvl, pow)))
    set N := (bitEncode ((k, (done, (lvl, pow))), l)).length
    have hN : N = 2 * (2 * k.size + 1 + (2 * 1 + 1 + (2 * lvl.size + 1 + pow.size))) + 1 +
        3 * l.length := by
      simp only [N, length_bitEncode_pair, bitEncode_bool, List.length_singleton,
        MetaMathlibExt.BinaryNatEncoding.length_bitEncode, length_bitEncode_list_bool]
    have hti : (l.take i).length ≤ l.length := by simp
    have hlvl_sz : st.2.2.1.size ≤ lvl.size + l.length + 1 := by
      have ha := size_add_le lvl (l.take i).length
      have hll : (l.take i).length.size ≤ l.length :=
        Nat.size_le.mpr (lt_of_le_of_lt hti Nat.lt_two_pow_self)
      have hm : max lvl.size (l.take i).length.size ≤ lvl.size + l.length :=
        max_le (by omega) (by omega)
      exact (Nat.size_le_size h2).trans (ha.trans (by omega))
    have hpow_sz : st.2.2.2.size ≤ pow.size + E.base.size + k.size := by
      have hbk : (E.base * k).size ≤ E.base.size + k.size := size_mul_le E.base k
      have hm : (max pow (E.base * k)).size ≤ max pow.size (E.base * k).size := by
        cases le_total pow (E.base * k) with
        | inl h => rw [max_eq_right h]; exact le_max_right _ _
        | inr h => rw [max_eq_left h]; exact le_max_left _ _
      have hm2 : max pow.size (E.base * k).size ≤ pow.size + E.base.size + k.size :=
        max_le (by omega) (by omega)
      exact (Nat.size_le_size h3).trans (hm.trans hm2)
    rw [length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair, bitEncode_bool,
      List.length_singleton, MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode, h1]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change 2 * k.size + 1 + (2 * 1 + 1 + (2 * st.2.2.1.size + 1 + st.2.2.2.size)) ≤ _
    omega)
  have hprep : IsPolyTime (fun k : ℕ =>
      ((k, (false, ((0 : ℕ), E.base))), false :: Computability.encodeNat k)) :=
    isPolyTime_pair
      (isPolyTime_pair isPolyTime_id (isPolyTime_const (false, ((0 : ℕ), E.base))))
      ((isPolyTime_pair (isPolyTime_const false) isPolyTime_encodeNatBits).comp isPolyTime_cons)
  refine isPolyTime_of_eq (((hprep.comp hfold).comp isPolyTime_snd).comp isPolyTime_snd) fun k => ?_
  simp only [Function.comp_apply, levelOfAndSize]

/-! ### Polynomial-time preprocessing primitives for `explicitExpanderFamily` -/

/-- Abbreviate our explicit zig-zag expander family. -/
abbrev E0 : ExpanderFamily := explicitExpanderFamily

/-- Bounded rotation-map fuel list of length `16 * G.2.length + 8`. -/
def rotFuelOf (G : CSP16Enc) : List Bool :=
  (G.2.flatMap fun _ => List.replicate 16 false) ++ List.replicate 8 false

theorem rotFuelOf_length (G : CSP16Enc) : (rotFuelOf G).length = 16 * G.2.length + 8 := by
  have h : ∀ l : List Edge16Enc, (l.flatMap fun _ => List.replicate 16 false).length =
      16 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_replicate, ih,
          List.length_cons]
        omega
  simp only [rotFuelOf, List.length_append, h, List.length_replicate]

theorem isPolyTime_rotFuelOf : IsPolyTime rotFuelOf :=
  (isPolyTime_pair (isPolyTime_snd.comp (isPolyTime_flatMap_replicate_const 16))
    (isPolyTime_const (List.replicate 8 false))).comp isPolyTime_append

theorem four_mul_two_pow_levelOf_le_rotFuel (G : CSP16Enc) {k : ℕ}
    (hk : k ≤ 2 * E0.base * G.2.length) :
    4 * 2 ^ levelOf E0 k ≤ (rotFuelOf G).length := by
  rw [rotFuelOf_length]
  have hbase : 2 ≤ E0.base := E0.base_ge_two
  set lvl := levelOf E0 k
  by_cases h0 : lvl = 0
  · simp [h0]
  · by_cases h1 : lvl = 1
    · simp [h1]
    · have hmin : lvl = 0 ∨ E0.base ^ lvl < k := by
        unfold lvl levelOf
        exact levelOfFrom_min_aux E0.base k 0 k (Or.inl rfl)
      have hlt : E0.base ^ lvl < k := hmin.resolve_left h0
      have hlt2 : E0.base ^ lvl < 2 * E0.base * G.2.length := lt_of_lt_of_le hlt hk
      have hge2 : 1 ≤ lvl := by omega
      have hpow_split : E0.base ^ lvl = E0.base * E0.base ^ (lvl - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hge2, pow_succ']
      rw [hpow_split] at hlt2
      have hmul : E0.base ^ (lvl - 1) < 2 * G.2.length := by
        have hpos : 0 < E0.base := by omega
        have : E0.base * E0.base ^ (lvl - 1) < E0.base * (2 * G.2.length) := by
          linarith
        exact Nat.lt_of_mul_lt_mul_left this
      have h2pow : 2 ^ (lvl - 1) ≤ E0.base ^ (lvl - 1) := Nat.pow_le_pow_left hbase _
      have h2split : 2 ^ lvl = 2 * 2 ^ (lvl - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hge2, pow_succ']
      omega

/-- Encoded `incVertex` on `CSP16Enc`. -/
def incVertexEnc (G : CSP16Enc) (idx : ℕ) : ℕ :=
  if decide (idx / 2 < G.2.length) then
    let e := G.2.getD (idx / 2) (((0, 0), pred16True))
    if decide (idx % 2 = 0) then e.1.1 else e.1.2
  else 0

theorem incVertexEnc_eq (G : CSP16Enc) (idx : ℕ) :
    incVertexEnc G idx = incVertex (decodeCSP16 G) idx := by
  simp only [incVertexEnc, incVertex, decodeCSP16]
  by_cases h : idx / 2 < G.2.length
  · have hmap : idx / 2 < (G.2.map decodeEdge16).length := by simpa using h
    rw [List.getElem?_eq_getElem hmap, List.getElem_map, List.getD_eq_getElem _ _ h]
    simp [h, decodeEdge16]
  · have hnone : (G.2.map decodeEdge16)[idx / 2]? = none :=
      List.getElem?_eq_none (by simp; omega)
    simp only [hnone, h, decide_false, Bool.false_eq_true, ite_false]

theorem isPolyTime_incVertexEnc : IsPolyTime (fun p : CSP16Enc × ℕ => incVertexEnc p.1 p.2) := by
  have hdiv : IsPolyTime (fun p : CSP16Enc × ℕ => p.2 / 2) :=
    (isPolyTime_pair isPolyTime_snd (isPolyTime_const (2 : ℕ))).comp isPolyTime_natDiv
  have hmod : IsPolyTime (fun p : CSP16Enc × ℕ => p.2 % 2) :=
    (isPolyTime_pair isPolyTime_snd (isPolyTime_const (2 : ℕ))).comp isPolyTime_natMod
  have hget : IsPolyTime (fun p : CSP16Enc × ℕ =>
      p.1.2.getD (p.2 / 2) (((0 : ℕ), (0 : ℕ)), pred16True)) :=
    (isPolyTime_pair (isPolyTime_fst.comp isPolyTime_snd)
      (isPolyTime_pair hdiv (isPolyTime_const (((0 : ℕ), (0 : ℕ)), pred16True)))).comp
      isPolyTime_getD
  exact isPolyTime_ite
    ((isPolyTime_pair hdiv ((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_length)).comp
      isPolyTime_natLt)
    (isPolyTime_ite ((isPolyTime_pair hmod (isPolyTime_const (0 : ℕ))).comp isPolyTime_beq)
      ((hget.comp isPolyTime_fst).comp isPolyTime_fst)
      ((hget.comp isPolyTime_fst).comp isPolyTime_snd))
    (isPolyTime_const (0 : ℕ))

/-- Transpose a 256-bit truth table `(a, b) ↦ f b a`. -/
def swapTable16 (tbl : List Bool) : List Bool :=
  (List.range 256).map fun k => tbl.getD (16 * (k % 16) + k / 16) false

theorem decodePred16_swapTable16 (tbl : List Bool) :
    decodePred16 (swapTable16 tbl) = fun a b => decodePred16 tbl b a := by
  funext a b
  have hk : 16 * a.val + b.val < 256 := by omega
  have hdiv : (16 * a.val + b.val) / 16 = a.val := by omega
  have hmod : (16 * a.val + b.val) % 16 = b.val := by omega
  simp only [decodePred16, swapTable16, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk, Option.map_some, Option.getD_some, hdiv, hmod]

theorem isPolyTime_swapTable16 : IsPolyTime swapTable16 :=
  isPolyTime_map_const (List.range 256) fun k _ =>
    (isPolyTime_pair isPolyTime_id (isPolyTime_const (16 * (k % 16) + k / 16, false))).comp
      isPolyTime_getD

/-- Encoded `incPred` returning a 256-bit table. -/
def incPredEnc (G : CSP16Enc) (idx : ℕ) : List Bool :=
  if decide (idx / 2 < G.2.length) then
    let tbl := (G.2.getD (idx / 2) (((0, 0), pred16True))).2
    if decide (idx % 2 = 0) then tbl else swapTable16 tbl
  else pred16True

theorem decodePred16_incPredEnc (G : CSP16Enc) (idx : ℕ) :
    decodePred16 (incPredEnc G idx) = incPred (decodeCSP16 G) idx := by
  simp only [incPredEnc, incPred, decodeCSP16]
  by_cases h : idx / 2 < G.2.length
  · have hmap : idx / 2 < (G.2.map decodeEdge16).length := by simpa using h
    rw [List.getElem?_eq_getElem hmap, List.getElem_map, List.getD_eq_getElem _ _ h]
    simp only [h, decide_true, ite_true, decodeEdge16]
    by_cases he : idx % 2 = 0
    · simp [he]
    · simp [he, decodePred16_swapTable16]
  · have hnone : (G.2.map decodeEdge16)[idx / 2]? = none :=
      List.getElem?_eq_none (by simp; omega)
    simp only [hnone, h, decide_false, Bool.false_eq_true, ite_false, decodePred16_pred16True]

theorem isPolyTime_incPredEnc : IsPolyTime (fun p : CSP16Enc × ℕ => incPredEnc p.1 p.2) := by
  have hdiv : IsPolyTime (fun p : CSP16Enc × ℕ => p.2 / 2) :=
    (isPolyTime_pair isPolyTime_snd (isPolyTime_const (2 : ℕ))).comp isPolyTime_natDiv
  have hmod : IsPolyTime (fun p : CSP16Enc × ℕ => p.2 % 2) :=
    (isPolyTime_pair isPolyTime_snd (isPolyTime_const (2 : ℕ))).comp isPolyTime_natMod
  have htbl : IsPolyTime (fun p : CSP16Enc × ℕ =>
      (p.1.2.getD (p.2 / 2) (((0 : ℕ), (0 : ℕ)), pred16True)).2) :=
    ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_snd)
      (isPolyTime_pair hdiv (isPolyTime_const (((0 : ℕ), (0 : ℕ)), pred16True)))).comp
      isPolyTime_getD).comp isPolyTime_snd
  exact isPolyTime_ite
    ((isPolyTime_pair hdiv ((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_length)).comp
      isPolyTime_natLt)
    (isPolyTime_ite ((isPolyTime_pair hmod (isPolyTime_const (0 : ℕ))).comp isPolyTime_beq)
      htbl (htbl.comp isPolyTime_swapTable16))
    (isPolyTime_const pred16True)

/-- Encoded `incList` on `CSP16Enc`. -/
def incListEnc (G : CSP16Enc) (x : ℕ) : List ℕ :=
  (((G.2 ++ G.2).zipIdx).map Prod.snd).filter fun idx => decide (incVertexEnc G idx = x)

theorem incListEnc_eq (G : CSP16Enc) (x : ℕ) :
    incListEnc G x = incList (decodeCSP16 G) x := by
  have hrange : ((G.2 ++ G.2).zipIdx).map Prod.snd = List.range (2 * G.2.length) := by
    have h : ∀ {α : Type} (l : List α) (s : ℕ),
        (l.zipIdx s).map Prod.snd = List.range' s l.length := by
      intro α l
      induction l with
      | nil => intro s; simp
      | cons _ t ih => intro s; simp [List.zipIdx_cons, ih, List.range'_succ]
    rw [h, range'_zero_eq_range, List.length_append]
    congr 1; omega
  simp only [incListEnc, incList, hrange, incVertexEnc_eq]
  have hlen : (decodeCSP16 G).edges.length = G.2.length := by simp [decodeCSP16]
  rw [hlen]

theorem isPolyTime_incListEnc : IsPolyTime (fun p : CSP16Enc × ℕ => incListEnc p.1 p.2) := by
  have hrange : IsPolyTime (fun p : CSP16Enc × ℕ => ((p.1.2 ++ p.1.2).zipIdx).map Prod.snd) :=
    ((((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_dup).comp isPolyTime_append).comp
      isPolyTime_zipIdx).comp (isPolyTime_map isPolyTime_snd)
  have hpred : IsPolyTime (fun q : (CSP16Enc × ℕ) × ℕ => decide (incVertexEnc q.1.1 q.2 = q.1.2)) :=
    (isPolyTime_pair
      ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst) isPolyTime_snd).comp
        isPolyTime_incVertexEnc)
      (isPolyTime_fst.comp isPolyTime_snd)).comp isPolyTime_beq
  exact (isPolyTime_pair isPolyTime_id hrange).comp (isPolyTime_filterWithEnv hpred)

/-- Encoded `cloudSize E0 G x`. -/
def cloudSizeEnc (G : CSP16Enc) (x : ℕ) : ℕ :=
  let d := (incListEnc G x).length
  if decide (d = 0) then 0 else (levelOfAndSize E0 d).2

theorem cloudSizeEnc_eq (G : CSP16Enc) (x : ℕ) :
    cloudSizeEnc G x = cloudSize E0 (decodeCSP16 G) x := by
  simp only [cloudSizeEnc, cloudSize, vertDeg, incListEnc_eq, levelOfAndSize_eq]
  by_cases h0 : (incList (decodeCSP16 G) x).length = 0 <;> simp [h0]

theorem isPolyTime_cloudSizeEnc : IsPolyTime (fun p : CSP16Enc × ℕ => cloudSizeEnc p.1 p.2) := by
  have hd : IsPolyTime (fun p : CSP16Enc × ℕ => (incListEnc p.1 p.2).length) :=
    isPolyTime_incListEnc.comp isPolyTime_length
  exact isPolyTime_ite ((isPolyTime_pair hd (isPolyTime_const (0 : ℕ))).comp isPolyTime_beq)
    (isPolyTime_const (0 : ℕ))
    ((hd.comp (isPolyTime_levelOfAndSize E0)).comp isPolyTime_snd)

/-- Encoded `cloudOffset E0 G x` bounded by unary list `uV`. -/
def cloudOffsetEnc (uV : List Bool) (G : CSP16Enc) (x : ℕ) : ℕ :=
  ((rangeBounded uV x).map (cloudSizeEnc G)).sum

theorem cloudOffsetEnc_eq (uV : List Bool) (G : CSP16Enc) (x : ℕ) (hx : x ≤ uV.length) :
    cloudOffsetEnc uV G x = cloudOffset E0 (decodeCSP16 G) x := by
  simp only [cloudOffsetEnc, cloudOffset, rangeBounded_eq uV x hx]
  congr 1
  exact List.map_congr_left fun m _ => cloudSizeEnc_eq G m

theorem isPolyTime_cloudOffsetEnc :
    IsPolyTime (fun p : (List Bool × CSP16Enc) × ℕ => cloudOffsetEnc p.1.1 p.1.2 p.2) :=
  ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_snd)
    ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst) isPolyTime_snd).comp
      isPolyTime_rangeBounded)).comp (isPolyTime_mapWithEnv isPolyTime_cloudSizeEnc)).comp
    isPolyTime_listSum

/-- Compute `findCloud E0 G v n` via a forward scan over `rangeBounded uV n`. -/
def findCloudEnc (uV : List Bool) (G : CSP16Enc) (v n : ℕ) : ℕ × ℕ :=
  let cands := (rangeBounded uV n).filter fun m => decide (cloudOffsetEnc uV G m ≤ v)
  if cands.isEmpty then (0, 0)
  else
    let best := cands.reverse.headD 0
    (best, v - cloudOffsetEnc uV G best)

theorem findCloudEnc_eq (uV : List Bool) (G : CSP16Enc) (v n : ℕ) (hn : n ≤ uV.length) :
    findCloudEnc uV G v n = findCloud E0 (decodeCSP16 G) v n := by
  simp only [findCloudEnc, rangeBounded_eq uV n hn]
  have hfilt : (List.range n).filter (fun m => decide (cloudOffsetEnc uV G m ≤ v)) =
      (List.range n).filter (fun m => decide (cloudOffset E0 (decodeCSP16 G) m ≤ v)) := by
    refine List.filter_congr fun m hm => ?_
    rw [List.mem_range] at hm
    rw [cloudOffsetEnc_eq uV G m (by omega)]
  rw [hfilt]
  clear hfilt
  induction n with
  | zero => simp [findCloud]
  | succ n ih =>
      have hn' : n ≤ uV.length := by omega
      rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      by_cases hle : cloudOffset E0 (decodeCSP16 G) n ≤ v
      · simp only [hle, decide_true, ite_true, findCloud]
        have hne : (((List.range n).filter fun m =>
            decide (cloudOffset E0 (decodeCSP16 G) m ≤ v)) ++ [n]).isEmpty = false := by
          cases (List.range n).filter _ <;> simp
        simp only [hne, Bool.false_eq_true, ite_false, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.headD_cons, cloudOffsetEnc_eq uV G n hn']
      · simp only [hle, decide_false, Bool.false_eq_true, ite_false, List.append_nil, findCloud]
        exact ih hn'

theorem isPolyTime_findCloudEnc :
    IsPolyTime (fun p : (List Bool × CSP16Enc) × (ℕ × ℕ) =>
      findCloudEnc p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hcands : IsPolyTime (fun p : (List Bool × CSP16Enc) × (ℕ × ℕ) =>
      (rangeBounded p.1.1 p.2.2).filter fun m => decide (cloudOffsetEnc p.1.1 p.1.2 m ≤ p.2.1)) :=
    (isPolyTime_pair isPolyTime_id
      ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst)
        (isPolyTime_snd.comp isPolyTime_snd)).comp isPolyTime_rangeBounded)).comp
      (isPolyTime_filterWithEnv
        ((isPolyTime_pair
          ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst) isPolyTime_snd).comp
            isPolyTime_cloudOffsetEnc)
          ((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_fst)).comp isPolyTime_natLe))
  have hbest : IsPolyTime (fun p : (List Bool × CSP16Enc) × (ℕ × ℕ) =>
      ((rangeBounded p.1.1 p.2.2).filter fun m =>
        decide (cloudOffsetEnc p.1.1 p.1.2 m ≤ p.2.1)).reverse.headD 0) :=
    (isPolyTime_pair (hcands.comp isPolyTime_reverse) (isPolyTime_const (0 : ℕ))).comp
      isPolyTime_headD
  exact isPolyTime_ite (hcands.comp isPolyTime_isEmpty)
    (isPolyTime_const ((0 : ℕ), (0 : ℕ)))
    (isPolyTime_pair hbest
      ((isPolyTime_pair (isPolyTime_snd.comp isPolyTime_fst)
        ((isPolyTime_pair isPolyTime_fst hbest).comp isPolyTime_cloudOffsetEnc)).comp
        isPolyTime_natSub))

/-- Constant equality truth table `decide (a = b)` on `Fin 16 × Fin 16`. -/
def pred16Eq : List Bool := encodePred16 (fun a b => decide (a = b))

theorem decodePred16_pred16Eq : decodePred16 pred16Eq = fun a b => decide (a = b) :=
  decodePred16_encodePred16 _

/-- Encoded `degRedRot E0 G v p` using `zigzagStackExec` and unary `uV`. -/
def degRedRotEnc (uV : List Bool) (G : CSP16Enc) (v p : ℕ) : ℕ × ℕ :=
  let xj := findCloudEnc uV G v G.1
  let x := xj.1
  let j := xj.2
  if decide (p < E0.deg) then
    let lvl := (levelOfAndSize E0 (incListEnc G x).length).1
    let r := zigzagStackExec (rotFuelOf G) lvl j p
    (cloudOffsetEnc uV G x + r.1, r.2)
  else
    let inc := incListEnc G x
    if decide (j < inc.length) then
      let idx := inc.getD j 0
      let idx' := if decide (idx % 2 = 0) then idx + 1 else idx - 1
      let x' := incVertexEnc G idx'
      let j' := (incListEnc G x').idxOf idx'
      (cloudOffsetEnc uV G x' + j', E0.deg)
    else (v, E0.deg)

theorem degRedRotEnc_eq (uV : List Bool) (G : CSP16Enc) (v p : ℕ)
    (hG : (decodeCSP16 G).WellFormed) (huV : G.1 ≤ uV.length) :
    degRedRotEnc uV G v p = degRedRot E0 (decodeCSP16 G) v p := by
  have hnv : (decodeCSP16 G).numVars = G.1 := rfl
  simp only [degRedRotEnc, degRedRot, hnv, findCloudEnc_eq uV G v G.1 huV,
    incListEnc_eq, levelOfAndSize_eq, incVertexEnc_eq]
  set x := (findCloud E0 (decodeCSP16 G) v G.1).1
  set j := (findCloud E0 (decodeCSP16 G) v G.1).2
  have hx_le : x ≤ uV.length := by
    have : ∀ n, (findCloud E0 (decodeCSP16 G) v n).1 ≤ n := by
      intro n
      induction n with
      | zero => simp [findCloud]
      | succ n ih =>
          simp only [findCloud]
          split_ifs
          · omega
          · omega
    exact (this G.1).trans huV
  by_cases hp : p < E0.deg
  · simp only [hp, decide_true, ite_true]
    have hdeg_le : vertDeg (decodeCSP16 G) x ≤ 2 * E0.base * G.2.length := by
      have h1 : vertDeg (decodeCSP16 G) x ≤ 2 * (decodeCSP16 G).edges.length := by
        simp only [vertDeg, incList]
        exact (List.length_filter_le _ _).trans (by simp)
      have hb : 1 ≤ E0.base := by have := E0.base_ge_two; omega
      have hlen : (decodeCSP16 G).edges.length = G.2.length := by simp [decodeCSP16]
      rw [hlen] at h1
      nlinarith
    have hfuel := four_mul_two_pow_levelOf_le_rotFuel G hdeg_le
    change (cloudOffsetEnc uV G x + (zigzagStackExec (rotFuelOf G)
        (levelOf E0 (vertDeg (decodeCSP16 G) x)) j p).1,
      (zigzagStackExec (rotFuelOf G) (levelOf E0 (vertDeg (decodeCSP16 G) x)) j p).2) = _
    rw [zigzagStackExec_eq _ _ _ _ hfuel, cloudOffsetEnc_eq uV G x hx_le]
    rfl
  · simp only [hp, decide_false, Bool.false_eq_true, ite_false]
    by_cases hj : j < (incList (decodeCSP16 G) x).length
    · simp only [hj, decide_true, ite_true, List.getElem?_eq_getElem hj,
        List.getD_eq_getElem _ _ hj]
      set idx := (incList (decodeCSP16 G) x)[j]
      have hmem : idx ∈ incList (decodeCSP16 G) x := List.getElem_mem hj
      have hidx_lt : idx < 2 * (decodeCSP16 G).edges.length := by
        simp only [incList, List.mem_filter, List.mem_range] at hmem
        exact hmem.1
      have hidx'_lt : incPartner idx < 2 * (decodeCSP16 G).edges.length := by
        unfold incPartner; split_ifs <;> omega
      have hx'_lt : incVertex (decodeCSP16 G) (incPartner idx) < G.1 := by
        have hdiv : incPartner idx / 2 < (decodeCSP16 G).edges.length := by omega
        unfold incVertex
        rw [List.getElem?_eq_getElem hdiv]
        have hw := hG _ (List.getElem_mem hdiv)
        split_ifs
        · exact hw.1
        · exact hw.2
      have hpart : (if decide (idx % 2 = 0) then idx + 1 else idx - 1) = incPartner idx := by
        unfold incPartner; by_cases h2 : idx % 2 = 0 <;> simp [h2]
      rw [hpart, cloudOffsetEnc_eq uV G _ (hx'_lt.le.trans huV)]
    · have hnone : (incList (decodeCSP16 G) x)[j]? = none :=
        List.getElem?_eq_none (Nat.le_of_not_lt hj)
      simp only [hj, decide_false, Bool.false_eq_true, ite_false, hnone]

theorem isPolyTime_degRedRotEnc :
    IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) =>
      degRedRotEnc q.1.1 q.1.2 q.2.1 q.2.2) := by
  have huV : IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) => q.1.1) :=
    isPolyTime_fst.comp isPolyTime_fst
  have hG : IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) => q.1.2) :=
    isPolyTime_fst.comp isPolyTime_snd
  have hv : IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) => q.2.1) :=
    isPolyTime_snd.comp isPolyTime_fst
  have hp : IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) => q.2.2) :=
    isPolyTime_snd.comp isPolyTime_snd
  have hxj := (isPolyTime_pair isPolyTime_fst
    (isPolyTime_pair hv (hG.comp isPolyTime_fst))).comp isPolyTime_findCloudEnc
  have hx := hxj.comp isPolyTime_fst
  have hj := hxj.comp isPolyTime_snd
  have hinc := (isPolyTime_pair hG hx).comp isPolyTime_incListEnc
  have hlvl := ((hinc.comp isPolyTime_length).comp (isPolyTime_levelOfAndSize E0)).comp
    isPolyTime_fst
  have hr := (isPolyTime_pair (hG.comp isPolyTime_rotFuelOf)
    (isPolyTime_pair hlvl (isPolyTime_pair hj hp))).comp isPolyTime_zigzagStackExec
  have hbranch1 := isPolyTime_pair
    ((isPolyTime_pair ((isPolyTime_pair isPolyTime_fst hx).comp isPolyTime_cloudOffsetEnc)
      (hr.comp isPolyTime_fst)).comp isPolyTime_natAdd)
    (hr.comp isPolyTime_snd)
  have hidx := (isPolyTime_pair hinc (isPolyTime_pair hj (isPolyTime_const (0 : ℕ)))).comp
    isPolyTime_getD
  have hidx' := isPolyTime_ite
    ((isPolyTime_pair ((isPolyTime_pair hidx (isPolyTime_const (2 : ℕ))).comp isPolyTime_natMod)
      (isPolyTime_const (0 : ℕ))).comp isPolyTime_beq)
    (hidx.comp isPolyTime_natSucc)
    ((isPolyTime_pair hidx (isPolyTime_const (1 : ℕ))).comp isPolyTime_natSub)
  have hx' := (isPolyTime_pair hG hidx').comp isPolyTime_incVertexEnc
  have hj' := (isPolyTime_pair ((isPolyTime_pair hG hx').comp isPolyTime_incListEnc) hidx').comp
    isPolyTime_idxOfNat
  have hbranch2 := isPolyTime_ite
    ((isPolyTime_pair hj (hinc.comp isPolyTime_length)).comp isPolyTime_natLt)
    (isPolyTime_pair
      ((isPolyTime_pair ((isPolyTime_pair isPolyTime_fst hx').comp isPolyTime_cloudOffsetEnc)
        hj').comp isPolyTime_natAdd)
      (isPolyTime_const E0.deg))
    (isPolyTime_pair hv (isPolyTime_const E0.deg))
  refine isPolyTime_of_eq
    (isPolyTime_ite ((isPolyTime_pair hp (isPolyTime_const E0.deg)).comp isPolyTime_natLt)
      hbranch1 hbranch2)
    fun ⟨⟨uV, G⟩, ⟨v, p⟩⟩ => ?_
  simp only [Function.comp_apply, degRedRotEnc]

/-- Encoded `degRedPred E0 G v p` returning a 256-bit table. -/
def degRedPredEnc (uV : List Bool) (G : CSP16Enc) (v p : ℕ) : List Bool :=
  let xj := findCloudEnc uV G v G.1
  let x := xj.1
  let j := xj.2
  if decide (p < E0.deg) then pred16Eq
  else
    let inc := incListEnc G x
    if decide (j < inc.length) then incPredEnc G (inc.getD j 0) else pred16True

theorem decodePred16_degRedPredEnc (uV : List Bool) (G : CSP16Enc) (v p : ℕ)
    (huV : G.1 ≤ uV.length) :
    decodePred16 (degRedPredEnc uV G v p) = degRedPred E0 (decodeCSP16 G) v p := by
  have hnv : (decodeCSP16 G).numVars = G.1 := rfl
  simp only [degRedPredEnc, degRedPred, hnv, findCloudEnc_eq uV G v G.1 huV, incListEnc_eq]
  set x := (findCloud E0 (decodeCSP16 G) v G.1).1
  set j := (findCloud E0 (decodeCSP16 G) v G.1).2
  by_cases hp : p < E0.deg
  · simp [hp, decodePred16_pred16Eq]
  · simp only [hp, decide_false, Bool.false_eq_true, ite_false]
    by_cases hj : j < (incList (decodeCSP16 G) x).length
    · simp only [hj, decide_true, ite_true, List.getElem?_eq_getElem hj,
        List.getD_eq_getElem _ _ hj, decodePred16_incPredEnc]
    · have hnone : (incList (decodeCSP16 G) x)[j]? = none :=
        List.getElem?_eq_none (Nat.le_of_not_lt hj)
      simp only [hj, decide_false, Bool.false_eq_true, ite_false, hnone, decodePred16_pred16True]

theorem isPolyTime_degRedPredEnc :
    IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) =>
      degRedPredEnc q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hG : IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) => q.1.2) :=
    isPolyTime_fst.comp isPolyTime_snd
  have hv : IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) => q.2.1) :=
    isPolyTime_snd.comp isPolyTime_fst
  have hp : IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) => q.2.2) :=
    isPolyTime_snd.comp isPolyTime_snd
  have hxj := (isPolyTime_pair isPolyTime_fst
    (isPolyTime_pair hv (hG.comp isPolyTime_fst))).comp isPolyTime_findCloudEnc
  have hinc := (isPolyTime_pair hG (hxj.comp isPolyTime_fst)).comp isPolyTime_incListEnc
  have hj := hxj.comp isPolyTime_snd
  have hidx := (isPolyTime_pair hinc (isPolyTime_pair hj (isPolyTime_const (0 : ℕ)))).comp
    isPolyTime_getD
  refine isPolyTime_of_eq
    (isPolyTime_ite ((isPolyTime_pair hp (isPolyTime_const E0.deg)).comp isPolyTime_natLt)
      (isPolyTime_const pred16Eq)
      (isPolyTime_ite ((isPolyTime_pair hj (hinc.comp isPolyTime_length)).comp isPolyTime_natLt)
        ((isPolyTime_pair hG hidx).comp isPolyTime_incPredEnc)
        (isPolyTime_const pred16True)))
    fun ⟨⟨uV, G⟩, ⟨v, p⟩⟩ => ?_
  simp only [Function.comp_apply, degRedPredEnc]

/-- Computable well-formedness and nonemptiness check on `CSP16Enc`. -/
def checkValidCSP (G : CSP16Enc) : Bool :=
  !G.2.isEmpty && G.2.all fun e => decide (e.1.1 < G.1) && decide (e.1.2 < G.1)

theorem checkValidCSP_eq_true_iff (G : CSP16Enc) :
    checkValidCSP G = true ↔ (decodeCSP16 G).WellFormed ∧ 0 < (decodeCSP16 G).edges.length := by
  simp only [checkValidCSP, RawCSP16.WellFormed, decodeCSP16, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq, List.mem_map, List.length_map]
  constructor
  · rintro ⟨hne, hall⟩
    refine ⟨?_, List.length_pos_of_ne_nil hne⟩
    rintro _ ⟨e, he, rfl⟩
    exact hall e he
  · rintro ⟨hwf, hpos⟩
    refine ⟨List.ne_nil_of_length_pos hpos, fun e he => hwf _ ⟨e, he, rfl⟩⟩

theorem isPolyTime_checkValidCSP : IsPolyTime checkValidCSP :=
  (isPolyTime_pair
    ((isPolyTime_snd.comp isPolyTime_isEmpty).comp isPolyTime_not)
    (isPolyTime_allWithEnv
      ((isPolyTime_pair
        ((isPolyTime_pair ((isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_fst)
          isPolyTime_fst).comp isPolyTime_natLt)
        ((isPolyTime_pair ((isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_snd)
          isPolyTime_fst).comp isPolyTime_natLt)).comp isPolyTime_and))).comp isPolyTime_and

/-- Encoded `(preprocess E0 (decodeCSP16 G)).numVars`. -/
def preNumVarsEnc (uV : List Bool) (G : CSP16Enc) : ℕ :=
  if checkValidCSP G then (levelOfAndSize E0 (cloudOffsetEnc uV G G.1)).2 else 1

theorem preNumVarsEnc_eq (uV : List Bool) (G : CSP16Enc) (huV : G.1 ≤ uV.length) :
    preNumVarsEnc uV G = (preprocess E0 (decodeCSP16 G)).numVars := by
  simp only [preNumVarsEnc, preprocess]
  by_cases hv : checkValidCSP G = true
  · obtain ⟨hG, hm⟩ := (checkValidCSP_eq_true_iff G).mp hv
    have hwf : (decodeCSP16 G).checkWF = true := (checkWF_eq_true_iff _).mpr hG
    simp only [hv, ite_true, hwf, hm, and_self, dite_true, preprocessValid,
      cloudOffsetEnc_eq uV G G.1 huV, levelOfAndSize_eq]
    rfl
  · have hnot : ¬ ((decodeCSP16 G).checkWF = true ∧ 0 < (decodeCSP16 G).edges.length) := by
      rintro ⟨hwf, hm⟩
      have := (checkValidCSP_eq_true_iff G).mpr ⟨(checkWF_eq_true_iff _).mp hwf, hm⟩
      exact hv this
    simp [hv, hnot, trivialPreCSP]

theorem isPolyTime_preNumVarsEnc :
    IsPolyTime (fun p : List Bool × CSP16Enc => preNumVarsEnc p.1 p.2) :=
  isPolyTime_ite (isPolyTime_snd.comp isPolyTime_checkValidCSP)
    ((((isPolyTime_pair isPolyTime_id (isPolyTime_snd.comp isPolyTime_fst)).comp
      isPolyTime_cloudOffsetEnc).comp (isPolyTime_levelOfAndSize E0)).comp isPolyTime_snd)
    (isPolyTime_const (1 : ℕ))

/-- Encoded `(preprocess E0 (decodeCSP16 G)).rot v p`. -/
def preRotEncAux (d : ℕ) (uV : List Bool) (G : CSP16Enc) (v p : ℕ) : ℕ × ℕ :=
  if checkValidCSP G then
    let n1 := cloudOffsetEnc uV G G.1
    let lvl := (levelOfAndSize E0 n1).1
    if decide (p < d + 1) then
      if decide (v < n1) then degRedRotEnc uV G v p else (v, p)
    else if decide (p < d + 1 + d) then
      let r := zigzagStackExec (rotFuelOf G) lvl v (p - (d + 1))
      (r.1, d + 1 + r.2)
    else if decide (p < d + d + d + 1) then
      let r := zigzagStackExec (rotFuelOf G) lvl v (p - (d + 1 + d))
      (r.1, d + 1 + d + r.2)
    else (v, p)
  else (v, p)

/-- Encoded `(preprocess E0 (decodeCSP16 G)).rot v p`. -/
def preRotEnc (uV : List Bool) (G : CSP16Enc) (v p : ℕ) : ℕ × ℕ :=
  preRotEncAux E0.deg uV G v p

theorem preRotEnc_eq (uV : List Bool) (G : CSP16Enc) (v p : ℕ) (huV : G.1 ≤ uV.length) :
    preRotEnc uV G v p = (preprocess E0 (decodeCSP16 G)).rot v p := by
  have hnv : (decodeCSP16 G).numVars = G.1 := rfl
  have h3d : E0.deg + E0.deg + E0.deg + 1 = 3 * E0.deg + 1 := by omega
  simp only [preRotEnc, preRotEncAux, h3d, preprocess]
  by_cases hv : checkValidCSP G = true
  · obtain ⟨hG, hm⟩ := (checkValidCSP_eq_true_iff G).mp hv
    have hwf : (decodeCSP16 G).checkWF = true := (checkWF_eq_true_iff _).mpr hG
    simp only [hv, ite_true, hwf, hm, and_self, dite_true, preprocessValid, hnv,
      cloudOffsetEnc_eq uV G G.1 huV, levelOfAndSize_eq]
    have hn1_le : cloudOffset E0 (decodeCSP16 G) G.1 ≤ 2 * E0.base * G.2.length := by
      have hsum : ∑ x ∈ Finset.range (decodeCSP16 G).numVars,
          cloudSize E0 (decodeCSP16 G) x ≤ 2 * E0.base * (decodeCSP16 G).edges.length := by
        have h1 : ∀ x, cloudSize E0 (decodeCSP16 G) x ≤ E0.base * vertDeg (decodeCSP16 G) x := by
          intro x
          unfold cloudSize
          split_ifs with h0
          · simp
          · have hpos : 0 < vertDeg (decodeCSP16 G) x := Nat.pos_of_ne_zero h0
            rcases levelOfFrom_min_aux E0.base (vertDeg (decodeCSP16 G) x) 0
              (vertDeg (decodeCSP16 G) x) (Or.inl rfl) with h0' | hlt
            · change E0.base ^ (levelOf E0 (vertDeg (decodeCSP16 G) x) + 1) ≤ _
              rw [levelOf, h0', zero_add, pow_one]
              exact Nat.le_mul_of_pos_right E0.base hpos
            · change E0.base ^ (levelOf E0 (vertDeg (decodeCSP16 G) x) + 1) ≤ _
              rw [pow_succ']
              exact Nat.mul_le_mul_left E0.base (Nat.le_of_lt hlt)
        have h2 : ∑ x ∈ Finset.range (decodeCSP16 G).numVars, vertDeg (decodeCSP16 G) x =
            2 * (decodeCSP16 G).edges.length := by
          have hcard : ∀ x, vertDeg (decodeCSP16 G) x =
              ((Finset.range (2 * (decodeCSP16 G).edges.length)).filter
                fun idx => incVertex (decodeCSP16 G) idx = x).card := by
            intro x
            unfold vertDeg
            have hnodup : (incList (decodeCSP16 G) x).Nodup := (List.nodup_range).filter _
            rw [← List.toFinset_card_of_nodup hnodup]
            congr 1; ext idx; simp [incList]
          simp_rw [hcard]
          rw [← Finset.card_biUnion]
          · have hu : (Finset.range (decodeCSP16 G).numVars).biUnion
                (fun x => (Finset.range (2 * (decodeCSP16 G).edges.length)).filter
                  fun idx => incVertex (decodeCSP16 G) idx = x) =
                Finset.range (2 * (decodeCSP16 G).edges.length) := by
              ext idx
              simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
              constructor
              · rintro ⟨_, _, hlt, _⟩; exact hlt
              · intro hlt
                refine ⟨incVertex (decodeCSP16 G) idx, ?_, hlt, rfl⟩
                unfold incVertex
                have hdiv : idx / 2 < (decodeCSP16 G).edges.length := by omega
                rw [List.getElem?_eq_getElem hdiv]
                have hw := hG _ (List.getElem_mem hdiv)
                split_ifs
                · exact hw.1
                · exact hw.2
            rw [hu, Finset.card_range]
          · intro x _ y _ hxy
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro idx hx hy
            simp only [Finset.mem_filter] at hx hy
            exact hxy (hx.2.symm.trans hy.2)
        calc ∑ x ∈ Finset.range (decodeCSP16 G).numVars, cloudSize E0 (decodeCSP16 G) x
            ≤ ∑ x ∈ Finset.range (decodeCSP16 G).numVars,
                E0.base * vertDeg (decodeCSP16 G) x := Finset.sum_le_sum fun x _ => h1 x
          _ = E0.base * ∑ x ∈ Finset.range (decodeCSP16 G).numVars, vertDeg (decodeCSP16 G) x := by
              rw [← Finset.mul_sum]
          _ = E0.base * (2 * (decodeCSP16 G).edges.length) := by rw [h2]
          _ = 2 * E0.base * (decodeCSP16 G).edges.length := by ring
      have hoff : cloudOffset E0 (decodeCSP16 G) G.1 =
          ∑ x ∈ Finset.range (decodeCSP16 G).numVars, cloudSize E0 (decodeCSP16 G) x := by
        have h : ∀ n, cloudOffset E0 (decodeCSP16 G) n =
            ∑ x ∈ Finset.range n, cloudSize E0 (decodeCSP16 G) x := by
          intro n
          induction n with
          | zero => simp [cloudOffset]
          | succ n ih =>
              simp only [cloudOffset, List.range_succ, List.map_append, List.map_singleton,
                List.sum_append, List.sum_singleton, Finset.sum_range_succ]
              rw [← cloudOffset, ih]
        exact h G.1
      rw [hoff]
      have hlen : (decodeCSP16 G).edges.length = G.2.length := by simp [decodeCSP16]
      rwa [hlen] at hsum
    have hfuel := four_mul_two_pow_levelOf_le_rotFuel G hn1_le
    by_cases h1 : p < E0.deg + 1
    · simp only [h1, decide_true, ite_true]
      by_cases hv1 : v < cloudOffset E0 (decodeCSP16 G) G.1
      · simp only [hv1, decide_true, ite_true, degRedRotEnc_eq uV G v p hG huV]
      · simp only [hv1, decide_false, Bool.false_eq_true, ite_false]
    · by_cases h2 : p < E0.deg + 1 + E0.deg
      · simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]
        change ((zigzagStackExec (rotFuelOf G) (levelOf E0 (cloudOffset E0 (decodeCSP16 G) G.1))
            v (p - (E0.deg + 1))).1,
          E0.deg + 1 + (zigzagStackExec (rotFuelOf G)
            (levelOf E0 (cloudOffset E0 (decodeCSP16 G) G.1)) v (p - (E0.deg + 1))).2) = _
        rw [zigzagStackExec_eq _ _ _ _ hfuel]
        rfl
      · by_cases h3 : p < 3 * E0.deg + 1
        · simp only [h1, h2, h3, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]
          change ((zigzagStackExec (rotFuelOf G) (levelOf E0 (cloudOffset E0 (decodeCSP16 G) G.1))
              v (p - (E0.deg + 1 + E0.deg))).1,
            E0.deg + 1 + E0.deg + (zigzagStackExec (rotFuelOf G)
              (levelOf E0 (cloudOffset E0 (decodeCSP16 G) G.1))
              v (p - (E0.deg + 1 + E0.deg))).2) = _
          rw [zigzagStackExec_eq _ _ _ _ hfuel]
          rfl
        · simp only [h1, h2, h3, decide_false, Bool.false_eq_true, ite_false]
  · have hnot : ¬ ((decodeCSP16 G).checkWF = true ∧ 0 < (decodeCSP16 G).edges.length) := by
      rintro ⟨hwf, hm⟩
      exact hv ((checkValidCSP_eq_true_iff G).mpr ⟨(checkWF_eq_true_iff _).mp hwf, hm⟩)
    simp [hv, hnot, trivialPreCSP]

private theorem isPolyTime_preRotEncAux (d : ℕ) :
    IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) =>
      preRotEncAux d q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hG : IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) => q.1.2) :=
    isPolyTime_fst.comp isPolyTime_snd
  have hv : IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) => q.2.1) :=
    isPolyTime_snd.comp isPolyTime_fst
  have hp : IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) => q.2.2) :=
    isPolyTime_snd.comp isPolyTime_snd
  have hn1 := (isPolyTime_pair isPolyTime_fst (hG.comp isPolyTime_fst)).comp
    isPolyTime_cloudOffsetEnc
  have hlvl := (hn1.comp (isPolyTime_levelOfAndSize E0)).comp isPolyTime_fst
  have hr2 := (isPolyTime_pair (hG.comp isPolyTime_rotFuelOf)
    (isPolyTime_pair hlvl (isPolyTime_pair hv
      ((isPolyTime_pair hp (isPolyTime_const (d + 1))).comp isPolyTime_natSub)))).comp
    isPolyTime_zigzagStackExec
  have hr3 := (isPolyTime_pair (hG.comp isPolyTime_rotFuelOf)
    (isPolyTime_pair hlvl (isPolyTime_pair hv
      ((isPolyTime_pair hp (isPolyTime_const (d + 1 + d))).comp isPolyTime_natSub)))).comp
    isPolyTime_zigzagStackExec
  refine isPolyTime_of_eq
    (isPolyTime_ite (hG.comp isPolyTime_checkValidCSP)
      (isPolyTime_ite ((isPolyTime_pair hp (isPolyTime_const (d + 1))).comp isPolyTime_natLt)
        (isPolyTime_ite ((isPolyTime_pair hv hn1).comp isPolyTime_natLt)
          isPolyTime_degRedRotEnc isPolyTime_snd)
        (isPolyTime_ite
          ((isPolyTime_pair hp (isPolyTime_const (d + 1 + d))).comp isPolyTime_natLt)
          (isPolyTime_pair (hr2.comp isPolyTime_fst)
            ((isPolyTime_pair (isPolyTime_const (d + 1)) (hr2.comp isPolyTime_snd)).comp
              isPolyTime_natAdd))
          (isPolyTime_ite
            ((isPolyTime_pair hp (isPolyTime_const (d + d + d + 1))).comp isPolyTime_natLt)
            (isPolyTime_pair (hr3.comp isPolyTime_fst)
              ((isPolyTime_pair (isPolyTime_const (d + 1 + d))
                (hr3.comp isPolyTime_snd)).comp isPolyTime_natAdd))
            isPolyTime_snd)))
      isPolyTime_snd)
    fun ⟨⟨uV, G⟩, ⟨v, p⟩⟩ => ?_
  simp only [Function.comp_apply, preRotEncAux]

theorem isPolyTime_preRotEnc :
    IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) =>
      preRotEnc q.1.1 q.1.2 q.2.1 q.2.2) :=
  isPolyTime_preRotEncAux E0.deg

/-- Encoded `(preprocess E0 (decodeCSP16 G)).pred v p` returning a 256-bit table. -/
def prePredEnc (uV : List Bool) (G : CSP16Enc) (v p : ℕ) : List Bool :=
  if checkValidCSP G then
    if decide (p < E0.deg + 1) then
      if decide (v < cloudOffsetEnc uV G G.1) then degRedPredEnc uV G v p else pred16True
    else pred16True
  else pred16True

theorem decodePred16_prePredEnc (uV : List Bool) (G : CSP16Enc) (v p : ℕ)
    (huV : G.1 ≤ uV.length) :
    decodePred16 (prePredEnc uV G v p) = (preprocess E0 (decodeCSP16 G)).pred v p := by
  have hnv : (decodeCSP16 G).numVars = G.1 := rfl
  simp only [prePredEnc, preprocess]
  by_cases hv : checkValidCSP G = true
  · obtain ⟨hG, hm⟩ := (checkValidCSP_eq_true_iff G).mp hv
    have hwf : (decodeCSP16 G).checkWF = true := (checkWF_eq_true_iff _).mpr hG
    simp only [hv, ite_true, hwf, hm, and_self, dite_true, preprocessValid, hnv,
      cloudOffsetEnc_eq uV G G.1 huV]
    by_cases hp : p < E0.deg + 1
    · by_cases hv1 : v < cloudOffset E0 (decodeCSP16 G) G.1
      · simp only [hp, hv1, decide_true, ite_true, decodePred16_degRedPredEnc uV G v p huV]
      · simp only [hp, hv1, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
          decodePred16_pred16True]
    · simp only [hp, decide_false, Bool.false_eq_true, ite_false, decodePred16_pred16True]
  · have hnot : ¬ ((decodeCSP16 G).checkWF = true ∧ 0 < (decodeCSP16 G).edges.length) := by
      rintro ⟨hwf, hm⟩
      exact hv ((checkValidCSP_eq_true_iff G).mpr ⟨(checkWF_eq_true_iff _).mp hwf, hm⟩)
    simp [hv, hnot, trivialPreCSP, decodePred16_pred16True]

theorem isPolyTime_prePredEnc :
    IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) =>
      prePredEnc q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hG : IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) => q.1.2) :=
    isPolyTime_fst.comp isPolyTime_snd
  have hv : IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) => q.2.1) :=
    isPolyTime_snd.comp isPolyTime_fst
  have hp : IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) => q.2.2) :=
    isPolyTime_snd.comp isPolyTime_snd
  have hn1 := (isPolyTime_pair isPolyTime_fst (hG.comp isPolyTime_fst)).comp
    isPolyTime_cloudOffsetEnc
  refine isPolyTime_of_eq
    (isPolyTime_ite (hG.comp isPolyTime_checkValidCSP)
      (isPolyTime_ite ((isPolyTime_pair hp (isPolyTime_const (E0.deg + 1))).comp isPolyTime_natLt)
        (isPolyTime_ite ((isPolyTime_pair hv hn1).comp isPolyTime_natLt)
          isPolyTime_degRedPredEnc (isPolyTime_const pred16True))
        (isPolyTime_const pred16True))
      (isPolyTime_const pred16True))
    fun ⟨⟨uV, G⟩, ⟨v, p⟩⟩ => ?_
  simp only [Function.comp_apply, prePredEnc]

/-! ### Polynomial-time graph powering for any fixed constant `t` -/

/-- Encoded `ballWalks (preprocess E0 (decodeCSP16 G)) v k`. -/
def ballWalksEnc (uV : List Bool) (G : CSP16Enc) (v : ℕ) : ℕ → List ℕ
  | 0 => [v]
  | k + 1 => v :: (ballWalksEnc uV G v k).flatMap fun u =>
      (List.range (preDeg E0)).map fun p => (preRotEnc uV G u p).1

theorem ballWalksEnc_eq (uV : List Bool) (G : CSP16Enc) (v k : ℕ) (huV : G.1 ≤ uV.length) :
    ballWalksEnc uV G v k = ballWalks (preprocess E0 (decodeCSP16 G)) v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [ballWalksEnc, ballWalks, ih, preprocess_deg]
      exact congrArg (v :: ·) (List.flatMap_congr fun u _ =>
        List.map_congr_left fun p _ => by rw [preRotEnc_eq uV G u p huV])

theorem isPolyTime_ballWalksEnc (k : ℕ) :
    IsPolyTime (fun q : (List Bool × CSP16Enc) × ℕ => ballWalksEnc q.1.1 q.1.2 q.2 k) := by
  induction k with
  | zero =>
      exact (isPolyTime_pair isPolyTime_snd (isPolyTime_const ([] : List ℕ))).comp isPolyTime_cons
  | succ k ih =>
      have hneighbors : IsPolyTime (fun q : (List Bool × CSP16Enc) × ℕ =>
          (List.range (preDeg E0)).map fun p => (preRotEnc q.1.1 q.1.2 q.2 p).1) :=
        isPolyTime_map_const (List.range (preDeg E0)) fun p _ =>
          ((isPolyTime_pair isPolyTime_fst (isPolyTime_pair isPolyTime_snd
            (isPolyTime_const p))).comp isPolyTime_preRotEnc).comp isPolyTime_fst
      exact (isPolyTime_pair isPolyTime_snd
        ((isPolyTime_pair isPolyTime_fst ih).comp (isPolyTime_flatMapWithEnv hneighbors))).comp
        isPolyTime_cons

/-- Encoded `ballPos` returning `ℕ` (`< ballCap E0 t`). -/
def ballPosEnc (uV : List Bool) (G : CSP16Enc) (t v u : ℕ) : ℕ :=
  let idx := (dedupNat (ballWalksEnc uV G v t)).idxOf u
  if decide (idx < ballCap E0 t) then idx else 0

theorem ballPosEnc_eq (uV : List Bool) (G : CSP16Enc) (t v u : ℕ) (huV : G.1 ≤ uV.length) :
    ballPosEnc uV G t v u =
      (ballPos (preprocess E0 (decodeCSP16 G)) (ballCap E0 t) (ballCap_pos E0 t) v t u).val := by
  simp only [ballPosEnc, ballPos, ballList, ballWalksEnc_eq uV G v t huV]
  by_cases h : (dedupNat (ballWalks (preprocess E0 (decodeCSP16 G)) v t)).idxOf u < ballCap E0 t
  · simp [h]
  · simp [h]

theorem isPolyTime_ballPosEnc (t : ℕ) :
    IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) =>
      ballPosEnc q.1.1 q.1.2 t q.2.1 q.2.2) := by
  have hidx : IsPolyTime (fun q : (List Bool × CSP16Enc) × (ℕ × ℕ) =>
      (dedupNat (ballWalksEnc q.1.1 q.1.2 q.2.1 t)).idxOf q.2.2) :=
    (isPolyTime_pair
      (((isPolyTime_pair isPolyTime_fst (isPolyTime_snd.comp isPolyTime_fst)).comp
        (isPolyTime_ballWalksEnc t)).comp isPolyTime_dedupNat)
      (isPolyTime_snd.comp isPolyTime_snd)).comp isPolyTime_idxOfNat
  exact isPolyTime_ite
    ((isPolyTime_pair hidx (isPolyTime_const (ballCap E0 t))).comp isPolyTime_natLt)
    hidx (isPolyTime_const (0 : ℕ))

/-- Encoded `walkVert` along a fixed step sequence `steps : Fin t → Fin (preDeg E0)`. -/
def walkVertEnc (uV : List Bool) (G : CSP16Enc) (v0 : ℕ) {t : ℕ}
    (steps : Fin t → Fin (preDeg E0)) : (k : ℕ) → k ≤ t → ℕ
  | 0, _ => v0
  | k + 1, hk =>
      (preRotEnc uV G (walkVertEnc uV G v0 steps k (Nat.le_of_succ_le hk)) (steps ⟨k, hk⟩).val).1

theorem walkVertEnc_eq (uV : List Bool) (G : CSP16Enc) (v0 : ℕ) {t : ℕ}
    (steps : Fin t → Fin (preDeg E0)) (k : ℕ) (hk : k ≤ t) (huV : G.1 ≤ uV.length) :
    walkVertEnc uV G v0 steps k hk =
      walkVert (preprocess E0 (decodeCSP16 G)) v0
        (fun i => (steps i).cast (preprocess_deg E0 (decodeCSP16 G)).symm) k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [walkVertEnc, walkVert, ih (Nat.le_of_succ_le hk), preRotEnc_eq uV G _ _ huV,
        Fin.val_cast]

theorem isPolyTime_walkVertEnc {t : ℕ} (steps : Fin t → Fin (preDeg E0)) (k : ℕ) (hk : k ≤ t) :
    IsPolyTime (fun q : (List Bool × CSP16Enc) × ℕ => walkVertEnc q.1.1 q.1.2 q.2 steps k hk) := by
  induction k with
  | zero => exact isPolyTime_snd
  | succ k ih =>
      exact ((isPolyTime_pair isPolyTime_fst
        (isPolyTime_pair (ih (Nat.le_of_succ_le hk)) (isPolyTime_const (steps ⟨k, hk⟩).val))).comp
        isPolyTime_preRotEnc).comp isPolyTime_fst

/-- Encoded `walkEdge` for a fixed step sequence `steps : Fin t → Fin (preDeg E0)`. -/
def walkEdgeEnc (uV : List Bool) (G : CSP16Enc) (t : ℕ) (v0 : ℕ)
    (steps : Fin t → Fin (preDeg E0)) : PoweredEdgeEnc :=
  let v := walkVertEnc uV G v0 steps t le_rfl
  ((v0, v), (List.finRange t).map fun i =>
    let vi := walkVertEnc uV G v0 steps i.val (Nat.le_of_lt i.isLt)
    let vi1 := walkVertEnc uV G v0 steps (i.val + 1) i.isLt
    ((ballPosEnc uV G t v0 vi, ballPosEnc uV G t v vi1),
      prePredEnc uV G vi (steps i).val))

theorem decodePoweredEdge_walkEdgeEnc (uV : List Bool) (G : CSP16Enc) (t : ℕ)
    (v0 : Fin (preprocess E0 (decodeCSP16 G)).numVars) (steps : Fin t → Fin (preDeg E0))
    (huV : G.1 ≤ uV.length) :
    decodePoweredEdge (t := t) (ballCap_pos E0 t) (walkEdgeEnc uV G t v0.val steps) =
      walkEdge (preprocess E0 (decodeCSP16 G)) (ballCap E0 t) (ballCap_pos E0 t) t v0
        (fun i => (steps i).cast (preprocess_deg E0 (decodeCSP16 G)).symm) := by
  simp only [decodePoweredEdge, walkEdgeEnc, walkEdge, PoweredEdge.mk.injEq,
    walkVertEnc_eq uV G v0.val steps t le_rfl huV, true_and]
  funext i
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_finRange]
  simp only [decodeLocalCheck, LocalCheck.mk.injEq, Fin.ext_iff, Fin.val_cast]
  refine ⟨?_, ?_, ?_⟩
  · rw [walkVertEnc_eq uV G v0.val steps i.val (Nat.le_of_lt i.isLt) huV,
      ballPosEnc_eq uV G t _ _ huV, Nat.mod_eq_of_lt (Fin.isLt _)]
  · rw [walkVertEnc_eq uV G v0.val steps (i.val + 1) i.isLt huV,
      ballPosEnc_eq uV G t _ _ huV, Nat.mod_eq_of_lt (Fin.isLt _)]
  · rw [walkVertEnc_eq uV G v0.val steps i.val (Nat.le_of_lt i.isLt) huV,
      decodePred16_prePredEnc uV G _ _ huV]
    rfl

theorem isPolyTime_walkEdgeEnc (t : ℕ) (steps : Fin t → Fin (preDeg E0)) :
    IsPolyTime (fun q : (List Bool × CSP16Enc) × ℕ => walkEdgeEnc q.1.1 q.1.2 t q.2 steps) := by
  have hv := isPolyTime_walkVertEnc steps t le_rfl
  have hchecks := isPolyTime_map_const (List.finRange t) fun i _ =>
    have hvi := isPolyTime_walkVertEnc steps i.val (Nat.le_of_lt i.isLt)
    have hvi1 := isPolyTime_walkVertEnc steps (i.val + 1) i.isLt
    isPolyTime_pair
      (isPolyTime_pair
        ((isPolyTime_pair isPolyTime_fst (isPolyTime_pair isPolyTime_snd hvi)).comp
          (isPolyTime_ballPosEnc t))
        ((isPolyTime_pair isPolyTime_fst (isPolyTime_pair hv hvi1)).comp
          (isPolyTime_ballPosEnc t)))
      ((isPolyTime_pair isPolyTime_fst (isPolyTime_pair hvi (isPolyTime_const (steps i).val))).comp
        isPolyTime_prePredEnc)
  exact isPolyTime_pair (isPolyTime_pair isPolyTime_snd hv) hchecks

/-- Encoded `powerCSP explicitExpanderFamily (decodeCSP16 G) t` using unary bound `uV`. -/
def powerCSPEncBounded (t : ℕ) (p : List Bool × CSP16Enc) : PoweredCSPEnc :=
  let uV := p.1
  let G := p.2
  let nV := preNumVarsEnc uV G
  let uPre := (G.2.flatMap fun _ => List.replicate (preVarMult E0) false) ++ [false]
  let verts := rangeBounded uPre nV
  (nV, verts.flatMap fun v0 =>
    (allFinFuncs (preDeg E0) t).map fun steps => walkEdgeEnc uV G t v0 steps)

private theorem allFinFuncs_cast (d1 d2 : ℕ) (hd : d1 = d2) (t : ℕ) :
    allFinFuncs d2 t = (allFinFuncs d1 t).map fun f i => (f i).cast hd := by
  subst hd
  simp

/-- **Exactness of `powerCSPEncBounded` whenever `G.1 ≤ uV.length`.** -/
theorem decodePoweredCSP_powerCSPEncBounded (t : ℕ) (uV : List Bool) (G : CSP16Enc)
    (huV : G.1 ≤ uV.length) :
    decodePoweredCSP (ballCap_pos E0 t) (powerCSPEncBounded t (uV, G)) =
      powerCSP E0 (decodeCSP16 G) t := by
  set R := preprocess E0 (decodeCSP16 G)
  have hnV : preNumVarsEnc uV G = R.numVars := preNumVarsEnc_eq uV G huV
  have hlen_uPre : R.numVars ≤
      ((G.2.flatMap fun _ => List.replicate (preVarMult E0) false) ++ [false]).length := by
    have hfm : ∀ l : List Edge16Enc,
        (l.flatMap fun _ => List.replicate (preVarMult E0) false).length =
          preVarMult E0 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons _ tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_replicate, ih,
            List.length_cons, Nat.mul_add, Nat.mul_one]
          omega
    rw [List.length_append, hfm, List.length_singleton]
    by_cases hv : checkValidCSP G = true
    · obtain ⟨hG, hm⟩ := (checkValidCSP_eq_true_iff G).mp hv
      have hle : R.numVars ≤ preVarMult E0 * G.2.length := by
        simpa [R, decodeCSP16] using preprocess_numVars_le E0 (decodeCSP16 G) hG hm
      omega
    · have hnot : ¬ ((decodeCSP16 G).checkWF = true ∧ 0 < (decodeCSP16 G).edges.length) := by
        rintro ⟨hwf, hm⟩
        exact hv ((checkValidCSP_eq_true_iff G).mpr ⟨(checkWF_eq_true_iff _).mp hwf, hm⟩)
      have h1 : R.numVars = 1 := by simp [R, preprocess, hnot, trivialPreCSP]
      omega
  have hverts : rangeBounded
      ((G.2.flatMap fun _ => List.replicate (preVarMult E0) false) ++ [false])
      R.numVars = List.range R.numVars := rangeBounded_eq _ _ hlen_uPre
  simp only [decodePoweredCSP, powerCSPEncBounded, powerCSP, hnV, hverts, List.map_flatMap,
    List.map_map]
  congr 1
  have hrange_fin : List.range R.numVars = (List.finRange R.numVars).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  rw [hrange_fin, List.flatMap_map]
  refine List.flatMap_congr fun v0 _ => ?_
  have hdeg_eq : preDeg E0 = R.deg := (preprocess_deg E0 (decodeCSP16 G)).symm
  rw [allFinFuncs_cast (preDeg E0) R.deg hdeg_eq t, List.map_map]
  refine List.map_congr_left fun steps _ => ?_
  exact decodePoweredEdge_walkEdgeEnc uV G t v0 steps huV

/-- **For every fixed walk length `t : ℕ`, `powerCSPEncBounded t` is polynomial-time.** -/
public theorem isPolyTime_powerCSPEncBounded (t : ℕ) : IsPolyTime (powerCSPEncBounded t) := by
  have hnV : IsPolyTime (fun p : List Bool × CSP16Enc => preNumVarsEnc p.1 p.2) :=
    isPolyTime_preNumVarsEnc
  have huPre : IsPolyTime (fun p : List Bool × CSP16Enc =>
      (p.2.2.flatMap fun _ => List.replicate (preVarMult E0) false) ++ [false]) :=
    (isPolyTime_pair
      ((isPolyTime_snd.comp isPolyTime_snd).comp
        (isPolyTime_flatMap_replicate_const (preVarMult E0)))
      (isPolyTime_const [false])).comp isPolyTime_append
  have hverts : IsPolyTime (fun p : List Bool × CSP16Enc =>
      rangeBounded ((p.2.2.flatMap fun _ => List.replicate (preVarMult E0) false) ++ [false])
        (preNumVarsEnc p.1 p.2)) :=
    (isPolyTime_pair huPre hnV).comp isPolyTime_rangeBounded
  have hinner : IsPolyTime (fun q : (List Bool × CSP16Enc) × ℕ =>
      (allFinFuncs (preDeg E0) t).map fun steps => walkEdgeEnc q.1.1 q.1.2 t q.2 steps) :=
    isPolyTime_map_const (allFinFuncs (preDeg E0) t) fun steps _ =>
      isPolyTime_walkEdgeEnc t steps
  exact isPolyTime_pair hnV ((isPolyTime_pair isPolyTime_id hverts).comp
    (isPolyTime_flatMapWithEnv hinner))

end Cslib.Complexity.PCPTheorem
