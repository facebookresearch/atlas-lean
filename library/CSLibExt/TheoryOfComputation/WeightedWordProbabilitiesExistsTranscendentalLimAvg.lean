/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Probability.WordValues
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Topology.Algebra.InfiniteSum.Real
import MathlibExt.Dynamics.Ergodic.BernoulliShift
import MathlibExt.Dynamics.Ergodic.Birkhoff
import MathlibExt.NumberTheory.ThueSiegelRoth

/-!
# Transcendental limiting average of weighted words

Michaliszyn and Otop, *Non-deterministic weighted automata evaluated over Markov chains*,
arXiv:1908.04625v2, Theorem 6(2).

Two automata minimize an integer cost separately on each block between resets. The difference
between their block costs detects the words whose successive unary lengths are powers of four.
The ergodic theorem converts their block costs into limiting averages per input letter.
The resulting difference is a lacunary series to which Roth's theorem applies.
-/

@[expose] public section

namespace Cslib.Automata.WordProbability

open Filter MeasureTheory Set
open scoped Topology ENNReal

private theorem transcendental_gap_series (e : ℕ → ℕ) (he : StrictMono e)
    (hg : ∀ n ≥ 1, 3 * e n + 1 ≤ e (n + 1)) :
    Transcendental ℚ (∑' n : ℕ, (1 / 3 : ℝ) ^ e n) := by
  let a : ℕ → ℝ := fun n => (1 / 3 : ℝ) ^ e n
  let x : ℝ := ∑' n, a n
  let d (n : ℕ) : ℕ := 3 ^ e n
  let p (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), 3 ^ (e n - e i)
  let q (n : ℕ) : ℚ := Rat.divInt (p n : ℤ) (d n : ℤ)
  have hs : Summable a := by
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num)).comp_injective he.injective
  have hq (n : ℕ) : (q n : ℝ) = ∑ i ∈ Finset.range (n + 1), a i := by
    dsimp only [q]
    rw [Rat.cast_divInt]
    change ((p n : ℕ) : ℝ) / ((d n : ℕ) : ℝ) = _
    simp only [p, d, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hij := he.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    change (3 : ℝ) ^ (e n - e i) / 3 ^ e n = (1 / 3 : ℝ) ^ e i
    rw [div_pow, one_pow]
    have hd : (3 : ℝ) ^ e n = 3 ^ (e n - e i) * 3 ^ e i := by
      rw [← pow_add, Nat.sub_add_cancel hij]
    rw [hd]
    field_simp
  have hden (n : ℕ) : (q n).den ≤ d n := by
    apply Nat.le_of_dvd (by positivity)
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have htail (n : ℕ) : 0 < x - (q n : ℝ) ∧ x - (q n : ℝ) ≤ (3 / 2) * a (n + 1) := by
    have ht := (summable_nat_add_iff (n + 1)).mpr hs
    have hsum : x - (q n : ℝ) = ∑' j, a (j + (n + 1)) := by
      change (∑' i, a i) - _ = _
      rw [hq, ← hs.sum_add_tsum_nat_add (n + 1)]
      ring
    rw [hsum]
    constructor
    · exact lt_of_lt_of_le (show 0 < a (0 + (n + 1)) by dsimp [a]; positivity)
        (ht.le_tsum 0 fun j _ => by dsimp [a]; positivity)
    · have hgeom := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
          (by norm_num)).mul_left (a (n + 1))
      calc
        _ ≤ ∑' j : ℕ, a (n + 1) * (1 / 3 : ℝ) ^ j := by
          apply ht.tsum_le_tsum _ hgeom
          intro j
          change (1 / 3 : ℝ) ^ e (j + (n + 1)) ≤ (1 / 3 : ℝ) ^ e (n + 1) * _
          rw [← pow_add]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
            induction j with
            | zero => simp
            | succ j ih =>
              have h := he (show j + (n + 1) < j + 1 + (n + 1) by omega)
              omega)
        _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have happrox (n : ℕ) (hn : 1 ≤ n) :
      0 < x - (q n : ℝ) ∧ x - (q n : ℝ) < 1 / (d n : ℝ) ^ 3 := by
    refine ⟨(htail n).1, (htail n).2.trans_lt ?_⟩
    have h₁ : a (n + 1) ≤ (1 / 3 : ℝ) ^ (3 * e n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hg n hn)
    apply (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans_lt
    rw [pow_succ, mul_comm 3 (e n), pow_mul, div_pow, one_pow]
    simp only [d, Nat.cast_pow, Nat.cast_ofNat]
    have : 0 < (3 : ℝ) ^ e n := by positivity
    calc
      3 / 2 * ((1 / (3 : ℝ) ^ e n) ^ 3 * (1 / 3)) = (1 / 2) / ((3 : ℝ) ^ e n) ^ 3 := by ring
      _ < _ := div_lt_div_of_pos_right (by norm_num) (by positivity)
  have hxirr : Irrational x := by
    intro ⟨r, hr⟩
    have hr := hr.symm
    let n := r.den + 1
    have hn : r.den < n := Nat.lt_succ_self _
    have hdn : r.den < d n := hn.trans_le ((he.id_le n).trans
      (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 3))))
    have hdiff : (0 : ℚ) < r - q n := by
      have h := (htail n).1
      rw [hr, ← Rat.cast_sub] at h
      exact_mod_cast h
    have hnum : (1 : ℝ) ≤ (r - q n).num := by
      exact_mod_cast (Int.add_one_le_iff.mpr (Rat.num_pos.mpr hdiff))
    have hdd : ((r - q n).den : ℝ) ≤ (r.den : ℝ) * d n := by
      exact_mod_cast (Nat.le_of_dvd (by positivity) (Rat.sub_den_dvd r (q n))).trans
        (Nat.mul_le_mul_left r.den (hden n))
    have hlower : 1 / ((r.den : ℝ) * d n) ≤ x - (q n : ℝ) := by
      rw [hr, ← Rat.cast_sub, Rat.cast_def]
      exact div_le_div₀ (by linarith) hnum (by exact_mod_cast (r - q n).pos) hdd
    have hbound : (r.den : ℝ) * d n ≤ (d n : ℝ) ^ 3 := by
      have hd : (1 : ℝ) ≤ d n := by
        exact_mod_cast (show 1 ≤ d n from Nat.one_le_pow _ _ (by decide))
      have hh : (r.den : ℝ) ≤ d n := by exact_mod_cast hdn.le
      calc
        _ ≤ (d n : ℝ) * d n := mul_le_mul_of_nonneg_right hh (by positivity)
        _ ≤ _ := by nlinarith
    exact (not_lt_of_ge ((one_div_le_one_div_of_le (by positivity) hbound).trans hlower))
      (happrox n (Nat.succ_pos _)).2
  intro hx
  have hfin := MathlibExt.NumberTheory.ThueSiegelRothWanted.thue_siegel_roth x hx hxirr
    1 zero_lt_one
  have hinj : Function.Injective fun n : ℕ => q (n + 1) := by
    apply StrictMono.injective
    apply strictMono_nat_of_lt_succ
    intro n
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [hq, hq, Finset.sum_range_succ (n := n + 1 + 1)]
    exact lt_add_of_pos_right _ (show 0 < a (n + 1 + 1) by dsimp [a]; positivity)
  refine (Set.infinite_range_of_injective hinj) (hfin.subset ?_)
  rintro _ ⟨n, rfl⟩
  simp only [mem_ofPred_eq, show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num]
  change |x - (q (n + 1) : ℝ)| < 1 / ((q (n + 1)).den : ℝ) ^ ((3 : ℕ) : ℝ)
  rw [Real.rpow_natCast, abs_of_pos (htail (n + 1)).1]
  refine (happrox (n + 1) (by omega)).2.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hden (n + 1)) 3

-- A pair of signs prices the constraints on the two sides of the current unary chunk.
-- At a separator, the outgoing sign becomes the incoming sign of the next chunk.
private abbrev Sign := Fin 3
private abbrev State := Option (Sign × Sign)

private def sign (s : Sign) : ℤ := (s.val : ℤ) - 1

private theorem sign_mul_ge (s : Sign) (x : ℤ) : -|x| ≤ sign s * x := by
  fin_cases s <;> simp [sign, le_abs_self]
  linarith [neg_le_abs x]

private theorem exists_sign_mul (x : ℤ) : ∃ s : Sign, sign s * x = -|x| := by
  rcases le_total x 0 with h | h
  · exact ⟨2, by simp [sign, abs_of_nonpos h]⟩
  · exact ⟨0, by simp [sign, abs_of_nonneg h]⟩

private def endBlock : State → Prop
  | none => True
  | some (_, t) => t = 1

private def dataStep (s : State) (a : Bool) (t : State) : Prop :=
  if a then
    match s, t with
    | none, none => True
    | some (_, u), some (v, _) => u = v
    | _, _ => False
  else s = t

private def dataWeight (s : State) (a : Bool) : ℤ :=
  if a then 0 else
    match s with
    | none => 0
    | some (u, v) => sign u - 4 * sign v

private def resetWeight (b : Bool) : State → ℤ
  | none => if b then -1 else 0
  | some (u, _) => -sign u

/-- A path over the letters between two resets, ending in a state that permits a reset. -/
private inductive BlockPath : State → List Bool → ℤ → Prop
  | nil (s : State) (h : endBlock s) : BlockPath s [] 0
  | cons {s t : State} {a : Bool} {w : List Bool} {z : ℤ}
      (hs : dataStep s a t) (ht : BlockPath t w z) :
      BlockPath s (a :: w) (dataWeight s a + z)

private def chunks : List Bool → ℕ × List ℕ
  | [] => (0, [])
  | false :: u => ((chunks u).1 + 1, (chunks u).2)
  | true :: u => (0, (chunks u).1 :: (chunks u).2)

private def encode (n : ℕ) : List ℕ → List Bool
  | [] => List.replicate n false
  | m :: ms => List.replicate n false ++ true :: encode m ms

private theorem chunks_replicate (n : ℕ) (w : List Bool) :
    chunks (List.replicate n false ++ w) = ((chunks w).1 + n, (chunks w).2) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, chunks, ih, Nat.add_assoc]

private theorem chunks_encode (n : ℕ) (ns : List ℕ) : chunks (encode n ns) = (n, ns) := by
  induction ns generalizing n with
  | nil => simpa [encode, chunks] using chunks_replicate n []
  | cons m ms ih => simp [encode, chunks_replicate, chunks, ih]

private theorem encode_chunks (w : List Bool) : encode (chunks w).1 (chunks w).2 = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a
    · cases h : (chunks w).2 <;>
        simp_all [chunks, encode, List.replicate_succ]
    · simpa [chunks, encode] using congrArg (List.cons true) ih

private def penalty (n : ℕ) : List ℕ → ℤ
  | [] => 0
  | m :: ms => -|(m : ℤ) - 4 * n| + penalty m ms

private theorem blockPath_replicate (s : State) (n : ℕ) (w : List Bool) (z : ℤ) :
    BlockPath s (List.replicate n false ++ w) z ↔
      ∃ y : ℤ, BlockPath s w y ∧ z = n * dataWeight s false + y := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    constructor
    · intro h
      cases h with
      | cons h₁ h₂ =>
        have hst : _ = _ := h₁
        subst_vars
        obtain ⟨y, hy, rfl⟩ := (ih _).mp h₂
        exact ⟨y, hy, by push_cast; ring⟩
    · rintro ⟨y, hy, rfl⟩
      have h := (ih _).mpr ⟨y, hy, rfl⟩
      rw [List.replicate_succ, List.cons_append]
      convert BlockPath.cons (show dataStep s false s from rfl) h using 1
      push_cast
      ring

private theorem blockPath_none (w : List Bool) (z : ℤ) : BlockPath none w z ↔ z = 0 := by
  induction w generalizing z with
  | nil =>
    exact ⟨fun h => by cases h; rfl, fun h => h ▸ .nil _ trivial⟩
  | cons a w ih =>
    constructor
    · intro h
      cases h with
      | @cons _ t _ _ y h₁ h₂ =>
        have ht : t = none := by cases a <;> cases t <;> simp_all [dataStep]
        subst t
        simp [(ih _).mp h₂, dataWeight]
    · rintro rfl
      have h := BlockPath.cons (s := none) (t := none) (a := a)
        (by cases a <;> trivial) ((ih 0).mpr rfl)
      simpa [dataWeight] using h

private theorem blockPath_some (n : ℕ) (ns : List ℕ) (s : Sign) :
    (∀ t z, BlockPath (some (s, t)) (encode n ns) z → sign s * n + penalty n ns ≤ z) ∧
      ∃ t, BlockPath (some (s, t)) (encode n ns) (sign s * n + penalty n ns) := by
  induction ns generalizing n s with
  | nil =>
    constructor
    · intro t z h
      obtain ⟨y, hp, rfl⟩ := (blockPath_replicate _ _ [] _).mp (by simpa [encode] using h)
      cases hp with
      | nil _ ht =>
        have : t = 1 := ht
        subst t
        simp [dataWeight, sign, penalty, mul_comm]
    · refine ⟨1, ?_⟩
      change BlockPath _ (List.replicate n false) _
      conv_lhs => rw [← List.append_nil (List.replicate n false)]
      apply (blockPath_replicate _ _ [] _).mpr
      exact ⟨0, .nil _ rfl, by simp [dataWeight, sign, penalty, mul_comm]⟩
  | cons m ms ih =>
    constructor
    · intro t z h
      obtain ⟨y, hp, rfl⟩ := (blockPath_replicate _ _ _ _).mp h
      cases hp with
      | @cons _ dest _ _ v h₁ h₂ =>
        rcases dest with _ | ⟨u, r⟩
        · exact False.elim h₁
        · have htu : t = u := h₁
          subst u
          have hb := (ih m t).1 r v h₂
          have hc := sign_mul_ge t ((m : ℤ) - 4 * n)
          simp only [dataWeight, penalty, ite_true, ite_false, Bool.false_eq_true]
          linarith only [hb, hc]
    · obtain ⟨t, ht⟩ := exists_sign_mul ((m : ℤ) - 4 * n)
      obtain ⟨r, hr⟩ := (ih m t).2
      refine ⟨t, (blockPath_replicate _ _ _ _).mpr
        ⟨0 + (sign t * m + penalty m ms), .cons (t := some (t, r)) rfl hr, ?_⟩⟩
      simp only [dataWeight, penalty, ite_false, Bool.false_eq_true]
      linarith only [ht]

private def checkCost (w : List Bool) : ℤ :=
  -|((chunks w).1 : ℤ) - 1| + penalty (chunks w).1 (chunks w).2

private def blockCost (b : Bool) (w : List Bool) : ℤ :=
  min (resetWeight b none) (checkCost w)

private theorem blockCost_le {b : Bool} {s : State} {w : List Bool} {z : ℤ}
    (h : BlockPath s w z) : blockCost b w ≤ resetWeight b s + z := by
  cases s with
  | none => simp [(blockPath_none _ _).mp h, blockCost]
  | some st =>
    rcases st with ⟨u, v⟩
    have hp : BlockPath (some (u, v)) (encode (chunks w).1 (chunks w).2) z :=
      by rw [encode_chunks]; exact h
    have h₁ := (blockPath_some _ _ u).1 v z hp
    have h₂ := sign_mul_ge u (((chunks w).1 : ℤ) - 1)
    apply (min_le_right _ _).trans
    unfold checkCost resetWeight
    linarith only [h₁, h₂]

private theorem blockCost_attained (b : Bool) (w : List Bool) :
    ∃ s z, BlockPath s w z ∧ resetWeight b s + z = blockCost b w := by
  rcases le_total (resetWeight b none) (checkCost w) with h | h
  · exact ⟨none, 0, (blockPath_none _ _).mpr rfl, by simp [blockCost, min_eq_left h]⟩
  · obtain ⟨s, hs⟩ := exists_sign_mul (((chunks w).1 : ℤ) - 1)
    obtain ⟨t, ht⟩ := (blockPath_some (chunks w).1 (chunks w).2 s).2
    refine ⟨some (s, t), _, encode_chunks w ▸ ht, ?_⟩
    rw [blockCost, min_eq_right h]
    simp only [resetWeight, checkCost]
    linarith only [hs]

private def goodTail (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => 4 * m :: goodTail (4 * m) n

private def goodWord (n : ℕ) : List Bool := encode 1 (goodTail 1 n)

private theorem penalty_nonpos (m : ℕ) (ms : List ℕ) : penalty m ms ≤ 0 := by
  induction ms generalizing m with
  | nil => simp [penalty]
  | cons n ns ih => exact add_nonpos (neg_nonpos.mpr (abs_nonneg _)) (ih n)

private theorem penalty_eq_zero (m : ℕ) (ms : List ℕ) :
    penalty m ms = 0 ↔ ms = goodTail m ms.length := by
  induction ms generalizing m with
  | nil => simp [penalty, goodTail]
  | cons n ns ih =>
    have hp := penalty_nonpos n ns
    simp only [penalty, List.length_cons, goodTail, List.cons.injEq]
    constructor
    · intro h
      have hz : |(n : ℤ) - 4 * m| = 0 := by linarith [abs_nonneg ((n : ℤ) - 4 * m)]
      have hn : n = 4 * m := by exact_mod_cast sub_eq_zero.mp (abs_eq_zero.mp hz)
      exact ⟨hn, hn ▸ (ih n).mp (by linarith)⟩
    · rintro ⟨rfl, h⟩
      simp [(ih _).mpr h]

private theorem checkCost_nonpos (w : List Bool) : checkCost w ≤ 0 :=
  add_nonpos (neg_nonpos.mpr (abs_nonneg _)) (penalty_nonpos _ _)

private theorem checkCost_eq_zero (w : List Bool) :
    checkCost w = 0 ↔ w ∈ range goodWord := by
  constructor
  · intro h
    have ha := abs_nonneg (((chunks w).1 : ℤ) - 1)
    have hp := penalty_nonpos (chunks w).1 (chunks w).2
    unfold checkCost at h
    have h₁ : (chunks w).1 = 1 := by
      exact_mod_cast sub_eq_zero.mp (abs_eq_zero.mp (show |((chunks w).1 : ℤ) - 1| = 0
        by linarith))
    have h₂ := (penalty_eq_zero _ _).mp (show penalty (chunks w).1 (chunks w).2 = 0 by linarith)
    exact ⟨(chunks w).2.length, by rw [goodWord, ← h₁, ← h₂, encode_chunks]⟩
  · rintro ⟨n, rfl⟩
    have hlen (m k : ℕ) : (goodTail m k).length = k := by
      induction k generalizing m with
      | zero => rfl
      | succ k ih => simp [goodTail, ih]
    simp [goodWord, checkCost, chunks_encode, penalty_eq_zero, hlen]

private theorem blockCost_difference (w : List Bool) :
    blockCost false w - blockCost true w = if checkCost w = 0 then 1 else 0 := by
  classical
  have h := checkCost_nonpos w
  by_cases hw : checkCost w = 0
  · simp [blockCost, resetWeight, hw]
  · have h' : checkCost w ≤ -1 := by
      omega
    simp [blockCost, resetWeight, min_eq_right h, min_eq_right h', hw]

private theorem goodWord_length (m n : ℕ) :
    (encode m (goodTail m n)).length = m * (∑ i ∈ Finset.range (n + 1), 4 ^ i) + n := by
  induction n generalizing m with
  | zero => simp [goodTail, encode]
  | succ n ih =>
    rw [goodTail, encode, List.length_append, List.length_replicate, List.length_cons, ih,
      Finset.sum_range_succ' (n := n + 1)]
    simp only [pow_succ', pow_zero, ← Finset.mul_sum]
    ring

private def exponent (n : ℕ) : ℕ := (goodWord n).length + 2

private theorem exponent_succ (n : ℕ) : exponent (n + 1) = exponent n + 4 ^ (n + 1) + 1 := by
  simp only [exponent, goodWord, goodWord_length, one_mul, Finset.sum_range_succ (n := n + 1)]
  omega

private theorem exponent_strictMono : StrictMono exponent :=
  strictMono_nat_of_lt_succ fun n => by
    rw [exponent_succ]
    exact Nat.lt_succ_of_le (Nat.le_add_right ..)

private theorem exponent_gap (n : ℕ) (hn : 1 ≤ n) : 3 * exponent n + 1 ≤ exponent (n + 1) := by
  have h (j : ℕ) : 2 * exponent (j + 1) ≤ 4 ^ (j + 1 + 1) := by
    induction j with
    | zero => decide
    | succ j ih =>
      have hp : 1 ≤ 4 ^ (j + 1 + 1) := Nat.one_le_pow _ _ (by decide)
      rw [exponent_succ (j + 1), pow_succ]
      omega
  have := h (n - 1)
  rw [Nat.sub_add_cancel hn] at this
  rw [exponent_succ]
  omega

open MathlibExt.Dynamics.Ergodic.BernoulliShift

private abbrev Word := ℕ → Fin 3
private noncomputable abbrev μ := uniformLetters (Fin 3)
private abbrev reset : Fin 3 := 2

private def letter (a : Bool) : Fin 3 := if a then 1 else 0

private theorem letter_ne_reset (a : Bool) : letter a ≠ reset := by
  cases a <;> decide

private theorem letter_injective : Function.Injective letter := by decide

/-- A block starts at a reset and ends just before the next reset. -/
private def IsBlock (w : Word) (u : List Bool) : Prop :=
  w 0 = reset ∧ (∀ i : Fin u.length, w (i.val + 1) = letter (u.get i)) ∧
    w (u.length + 1) = reset

private theorem isBlock_unique {w : Word} {u v : List Bool}
    (hu : IsBlock w u) (hv : IsBlock w v) : u = v := by
  have hle (x y : List Bool) (hx : IsBlock w x) (hy : IsBlock w y) :
      x.length ≤ y.length := by
    by_contra! h
    exact letter_ne_reset _ ((hx.2.1 ⟨_, h⟩).symm.trans hy.2.2)
  have hlen := le_antisymm (hle u v hu hv) (hle v u hv hu)
  apply List.ext_get hlen
  intro i hi hj
  exact letter_injective ((hu.2.1 ⟨i, hi⟩).symm.trans (hv.2.1 ⟨i, hj⟩))

private theorem measurableSet_wordCylinder (w : List (Fin 3)) : MeasurableSet (wordCylinder w) :=
  MeasurableSet.iInter fun i => (measurable_pi_apply i.val) (measurableSet_singleton _)

private theorem isBlock_cylinder (u : List Bool) :
    {w | IsBlock w u} = wordCylinder (reset :: u.map letter ++ [reset]) := by
  ext w
  simp only [mem_ofPred_eq, wordCylinder, mem_iInter]
  have hlen : (reset :: u.map letter ++ [reset]).length = u.length + 1 + 1 := by simp
  constructor
  · intro h i
    rcases Nat.eq_zero_or_pos i.val with h₀ | h₀
    · simpa [List.get_eq_getElem, h₀] using h.1
    · have hi : i.val < u.length + 1 + 1 := by simpa only [hlen] using i.isLt
      by_cases hm : i.val - 1 < u.length
      · have hj := h.2.1 ⟨i.val - 1, hm⟩
        have hr : i.val - 1 + 1 = i.val := by omega
        rw [hr] at hj
        have hmap : i.val - 1 < (u.map letter).length := by simpa using hm
        simpa [List.get_eq_getElem, List.getElem_cons, show i.val ≠ 0 by omega,
          List.getElem_append_left (bs := [reset]) hmap] using hj
      · have hj : i.val = u.length + 1 := by omega
        simpa [List.get_eq_getElem, hj, List.getElem_append_right] using h.2.2
  · intro h
    constructor
    · simpa [List.get_eq_getElem] using h ⟨0, by simp⟩
    constructor
    · intro i
      have hi : i.val < (u.map letter).length := by simp
      have hh := h ⟨i.val + 1, by omega⟩
      change w (i.val + 1) = (u.map letter ++ [reset])[i.val] at hh
      rwa [List.getElem_append_left hi, List.getElem_map] at hh
    · simpa [List.get_eq_getElem, List.getElem_append_right] using
        h ⟨u.length + 1, by omega⟩

private theorem measure_isBlock (u : List Bool) :
    μ {w | IsBlock w u} = (1 / 3 : ℝ≥0∞) ^ (u.length + 2) := by
  unfold μ
  rw [isBlock_cylinder, ← uniform_wordLaw, MarkovSource.wordLaw_cylinder]
  have h (v : List (Fin 3)) : (MarkovSource.uniform (Fin 3)).prefixMass v =
      (1 / 3 : ℝ≥0∞) ^ v.length := by
    change pathMass _ _ v () = _
    induction v with
    | nil => simp [pathMass]
    | cons a v ih =>
      simpa [pathMass, MarkovSource.uniform, pow_succ, mul_comm] using
        congrArg (fun x : ℝ≥0∞ => (1 / 3 : ℝ≥0∞) * x) ih
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    h (reset :: u.map letter ++ [reset])

private noncomputable def payload (w : Word) : Option (List Bool) := by
  classical
  exact if h : ∃ u, IsBlock w u then some h.choose else none

private theorem payload_eq_some (w : Word) (u : List Bool) :
    payload w = some u ↔ IsBlock w u := by
  classical
  unfold payload
  split
  · rename_i h
    exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun hu => congrArg some (isBlock_unique h.choose_spec hu)⟩
  · rename_i h
    exact ⟨by simp, fun hu => (h ⟨u, hu⟩).elim⟩

local instance : MeasurableSpace (Option (List Bool)) := ⊤
local instance : MeasurableSingletonClass (Option (List Bool)) := ⟨fun _ => trivial⟩

private theorem measurable_payload : Measurable payload := by
  apply measurable_to_countable' _
  intro a
  cases a with
  | some u =>
    change MeasurableSet {w | payload w = some u}
    simp_rw [payload_eq_some, isBlock_cylinder u]
    exact measurableSet_wordCylinder _
  | none =>
    have he : payload ⁻¹' {none} = (⋃ u : List Bool, {w | IsBlock w u})ᶜ := by
      ext w
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        ← payload_eq_some]
      cases payload w <;> simp
    rw [he]
    exact (MeasurableSet.iUnion fun u => isBlock_cylinder u ▸ measurableSet_wordCylinder _).compl

private noncomputable def charge (f : List Bool → ℝ) (w : Word) : ℝ :=
  (payload w).elim 0 f

private theorem payload_mass (u : List Bool) :
    (μ.map payload).real {some u} = (1 / 3 : ℝ) ^ (u.length + 2) := by
  rw [measureReal_def, Measure.map_apply measurable_payload (measurableSet_singleton _)]
  change (μ {w | payload w = some u}).toReal = _
  simp_rw [payload_eq_some, measure_isBlock]
  simp

private theorem charge_integrable (f : List Bool → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ u, ‖f u‖ ≤ C * (u.length + 1)) : Integrable (charge f) μ := by
  let g : Option (List Bool) → ℝ := fun o => o.elim 0 f
  have hm : Measurable g := measurable_of_countable _
  apply (integrable_map_measure hm.aestronglyMeasurable measurable_payload.aemeasurable).mp
  rw [← Measure.sum_smul_dirac (μ.map payload)]
  refine integrable_sum_dirac (fun _ => measure_ne_top _ _) ?_
  rw [← (Option.some_injective _).summable_iff (by
    intro o ho
    cases o with
    | none => simp [g]
    | some u => exact (ho ⟨u, rfl⟩).elim)]
  change Summable (fun u : List Bool => ((μ.map payload) {some u}).toReal * ‖f u‖)
  simp_rw [← measureReal_def, payload_mass]
  refine Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun u => mul_le_mul_of_nonneg_left (hf u) (by positivity)) ?_
  rw [← List.equivSigmaTuple.symm.summable_iff]
  simp only [Function.comp_def, List.equivSigmaTuple_symm_apply, List.length_ofFn]
  refine (summable_sigma_of_nonneg (fun x => by
    exact mul_nonneg (by positivity) (mul_nonneg hC (by positivity)))).mpr
    ⟨fun n => (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(2 / 3 : ℝ)‖ < 1)
  have hs' := summable_geometric_of_lt_one (by norm_num : 0 ≤ (2 / 3 : ℝ)) (by norm_num)
  apply (((hs.add hs').mul_left (C * (1 / 3 : ℝ) ^ 2))).congr
  intro n
  simp only [pow_one, pow_add, div_pow, one_pow]
  ring

private theorem orbit_average (g : Word → ℝ) (hint : Integrable g μ) :
    ∀ᵐ w ∂μ, Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, g (fun j => w (i + j))) / n) atTop
        (𝓝 (∫ w, g w ∂μ)) := by
  let p : Measure (Fin 3) := (Cslib.Probability.PMF.uniformOfFintype (Fin 3)).toMeasure
  have he : Ergodic (shift (S := Fin 3)) μ := ergodic_shift p
  filter_upwards [MathlibExt.Dynamics.Ergodic.BirkhoffWanted.birkhoff_pointwise_ergodic
    he hint] with w hw
  refine hw.congr fun n => ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg g (funext fun j => by rw [shift_iterate_apply, Nat.add_comm])

private def decode (a : Fin 3) : Bool := a = 1

private theorem letter_decode {a : Fin 3} (h : a ≠ reset) : letter (decode a) = a := by
  fin_cases a
  · decide
  · decide
  · exact (h rfl).elim

private theorem decode_letter (a : Bool) : decode (letter a) = a := by cases a <;> decide

private def tailAt (w : Word) (i : ℕ) : Word := fun j => w (i + j)

private def total {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range n, f i

private theorem total_add {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m n : ℕ) :
    total f (m + n) = total f m + total (fun j => f (m + j)) n := by
  simpa [total, Nat.add_comm m] using Finset.sum_range_add f m n

private theorem total_eq_zero {R : Type*} [AddCommMonoid R] {f : ℕ → R} {n : ℕ}
    (h : ∀ i < n, f i = 0) : total f n = 0 :=
  Finset.sum_eq_zero fun i hi => h i (Finset.mem_range.mp hi)

private theorem total_bound {f : ℕ → ℝ} {c : ℝ} {n : ℕ}
    (h : ∀ i < n, |f i| ≤ c) : |total f n| ≤ c * n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [nsmul_eq_mul, mul_comm] using
    Finset.sum_le_sum (s := Finset.range n) (fun i hi => h i (Finset.mem_range.mp hi))

private theorem charge_at {w : Word} {u : List Bool} (f : List Bool → ℝ)
    (h : IsBlock w u) : charge f w = f u := by
  simp [charge, (payload_eq_some _ _).mpr h]

private theorem charge_of_nonreset {w : Word} (f : List Bool → ℝ) (h : w 0 ≠ reset) :
    charge f w = 0 := by
  unfold charge
  cases hp : payload w with
  | none => rfl
  | some u => exact (h ((payload_eq_some _ _).mp hp).1).elim

private structure Partition (w : Word) where
  time : ℕ → ℕ
  word : ℕ → List Bool
  first : ∀ i < time 0, w i ≠ reset
  next : ∀ k, time (k + 1) = time k + ((word k).length + 1)
  block : ∀ k, IsBlock (tailAt w (time k)) (word k)

private theorem exists_partition {w : Word} (h : ∀ i, ∃ j ≥ i, w j = reset) :
    Nonempty (Partition w) := by
  let r (i : ℕ) := Nat.find (h i)
  have hr (i : ℕ) : i ≤ r i ∧ w (r i) = reset := Nat.find_spec (h i)
  have hn (i j : ℕ) (hi : i ≤ j) (hj : j < r i) : w j ≠ reset :=
    fun hw => (Nat.find_min (h i) hj) ⟨hi, hw⟩
  let t : ℕ → ℕ := Nat.rec (r 0) (fun _ n => r (n + 1))
  let len (k : ℕ) := t (k + 1) - (t k + 1)
  let u (k : ℕ) := List.ofFn fun i : Fin (len k) => decode (w (t k + (i.val + 1)))
  have ht (k : ℕ) : t (k + 1) = r (t k + 1) := rfl
  have hs (k : ℕ) : t k + 1 ≤ t (k + 1) := (hr (t k + 1)).1
  have he (k : ℕ) : w (t k) = reset := by
    cases k with
    | zero => exact (hr 0).2
    | succ k => exact (hr (t k + 1)).2
  have hlen (k : ℕ) : (u k).length = len k := List.length_ofFn
  refine ⟨⟨t, u, fun i hi => hn 0 i (Nat.zero_le i) hi, ?_, ?_⟩⟩
  · intro k
    have := hs k
    simp only [hlen, len]
    omega
  · intro k
    refine ⟨by simpa [tailAt] using he k, ?_, ?_⟩
    · intro i
      have hi : i.val < len k := hlen k ▸ i.isLt
      have hlt : t k + (i.val + 1) < r (t k + 1) := by
        rw [← ht]
        dsimp [len] at hi
        omega
      simp only [tailAt, u, List.get_ofFn]
      exact (letter_decode (hn _ _ (by omega) hlt)).symm
    · have hh : t k + ((u k).length + 1) = t (k + 1) := by
        have := hs k
        simp only [hlen, len]
        omega
      simpa [tailAt, hh] using he (k + 1)

private theorem Partition.strictMono {w : Word} (p : Partition w) : StrictMono p.time :=
  strictMono_nat_of_lt_succ fun k => by rw [p.next]; omega

private theorem Partition.reset_at {w : Word} (p : Partition w) (k : ℕ) :
    w (p.time k) = reset := by simpa [tailAt] using (p.block k).1

private theorem Partition.no_reset {w : Word} (p : Partition w) (k i : ℕ)
    (hl : p.time k < i) (hr : i < p.time (k + 1)) : w i ≠ reset := by
  have h : i - (p.time k + 1) < (p.word k).length := by
    rw [p.next] at hr
    omega
  have hh := (p.block k).2.1 ⟨_, h⟩
  have hidx : p.time k + (i - (p.time k + 1) + 1) = i := by omega
  change w (p.time k + (i - (p.time k + 1) + 1)) = _ at hh
  rw [hidx] at hh
  exact hh ▸ letter_ne_reset _

private theorem Partition.cover {w : Word} (p : Partition w) {i : ℕ} (hi : p.time 0 ≤ i) :
    ∃ k, p.time k ≤ i ∧ i < p.time (k + 1) := by
  have h : ∃ k, i < p.time (k + 1) :=
    ⟨i, (Nat.lt_succ_self i).trans_le (p.strictMono.id_le (i + 1))⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  cases hk : Nat.find h with
  | zero => exact hi
  | succ k =>
    exact le_of_not_gt (Nat.find_min h (hk ▸ Nat.lt_succ_self k))

private theorem Partition.cover_unique {w : Word} (p : Partition w) {i k l : ℕ}
    (hk : p.time k ≤ i ∧ i < p.time (k + 1))
    (hl : p.time l ≤ i ∧ i < p.time (l + 1)) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · exact (not_lt_of_ge ((p.strictMono.monotone (Nat.succ_le_of_lt h)).trans hl.1) hk.2).elim
  · exact h
  · exact (not_lt_of_ge ((p.strictMono.monotone (Nat.succ_le_of_lt h)).trans hk.1) hl.2).elim

private noncomputable def glueState {w : Word} (p : Partition w) (s : ℕ → ℕ → State)
    (i : ℕ) : State := by
  classical
  exact if h : p.time 0 < i then
    let k := (p.cover (show p.time 0 ≤ i - 1 by omega)).choose
    s k (i - (p.time k + 1))
  else none

private theorem glueState_on {w : Word} (p : Partition w) (s : ℕ → ℕ → State)
    (i k : ℕ) (h₁ : p.time k < i) (h₂ : i ≤ p.time (k + 1)) :
    glueState p s i = s k (i - (p.time k + 1)) := by
  have h : p.time 0 < i := lt_of_le_of_lt (p.strictMono.monotone (Nat.zero_le k)) h₁
  unfold glueState
  rw [dite_eq_left h]
  exact congrArg (fun n => s n (i - (p.time n + 1)))
    (p.cover_unique (Exists.choose_spec (p.cover (i := i - 1) (by omega))) (by omega))

private theorem glueState_before {w : Word} (p : Partition w) (s : ℕ → ℕ → State)
    (i : ℕ) (hi : i ≤ p.time 0) : glueState p s i = none := by
  simp [glueState, not_lt_of_ge hi]

private def pathWeight (u : List Bool) (s : ℕ → State) : ℤ :=
  ∑ i : Fin u.length, dataWeight (s i.val) (u.get i)

private def Reads (u : List Bool) (s : ℕ → State) : Prop :=
  (∀ i : Fin u.length, dataStep (s i.val) (u.get i) (s (i.val + 1))) ∧ endBlock (s u.length)

private theorem reads_cons (u : List Bool) (a : Bool) (s : ℕ → State) :
    Reads (a :: u) s ↔ dataStep (s 0) a (s 1) ∧ Reads u (fun i => s (i + 1)) := by
  simp [Reads, Fin.forall_fin_succ, Nat.add_assoc, and_assoc]

private theorem pathWeight_cons (u : List Bool) (a : Bool) (s : ℕ → State) :
    pathWeight (a :: u) s = dataWeight (s 0) a + pathWeight u (fun i => s (i + 1)) := by
  simp [pathWeight, Fin.sum_univ_succ]

private theorem Reads.blockPath {u : List Bool} {s : ℕ → State} (h : Reads u s) :
    BlockPath (s 0) u (pathWeight u s) := by
  induction u generalizing s with
  | nil => simpa [pathWeight] using BlockPath.nil (s 0) h.2
  | cons a u ih =>
    rw [reads_cons] at h
    rw [pathWeight_cons]
    exact BlockPath.cons h.1 (ih h.2)

private theorem BlockPath.exists_reads {u : List Bool} {q : State} {z : ℤ} (h : BlockPath q u z) :
    ∃ s : ℕ → State, s 0 = q ∧ Reads u s ∧ pathWeight u s = z := by
  induction h with
  | nil q h =>
    exact ⟨fun _ => q, rfl, ⟨fun i => Fin.elim0 i, h⟩, by simp [pathWeight]⟩
  | @cons q t a u z hd _ ih =>
    obtain ⟨s, hs, hr, hw⟩ := ih
    let s' : ℕ → State := fun i => Nat.casesOn i q s
    refine ⟨s', rfl, (reads_cons ..).mpr ⟨by simpa [s', hs] using hd, hr⟩, ?_⟩
    rw [pathWeight_cons]
    exact congrArg (dataWeight q a + ·) hw

private def edgeStep (a : Fin 3) (s t : State) : Prop :=
  if a = reset then endBlock s else dataStep s (decode a) t

private def edgeWeight (b : Bool) (a : Fin 3) (s t : State) : ℤ :=
  if a = reset then resetWeight b t else dataWeight s (decode a)

private theorem dataWeight_bound (s : State) (a : Bool) : |dataWeight s a| ≤ 5 := by
  cases a with
  | true => simp [dataWeight]
  | false =>
    rcases s with _ | ⟨u, v⟩
    · decide
    · revert u v
      decide

private theorem resetWeight_bound (b : Bool) (s : State) : |resetWeight b s| ≤ 5 := by
  revert b s
  decide

private theorem edgeWeight_bound (b : Bool) (a : Fin 3) (s t : State) :
    |edgeWeight b a s t| ≤ 5 := by
  unfold edgeWeight
  split
  · exact resetWeight_bound b t
  · exact dataWeight_bound s (decode a)

private theorem blockCost_bound (b : Bool) (u : List Bool) :
    |blockCost b u| ≤ 5 * ((u.length : ℤ) + 1) := by
  obtain ⟨q, z, hz, he⟩ := blockCost_attained b u
  obtain ⟨s, rfl, _, rfl⟩ := hz.exists_reads
  rw [← he]
  have h := Finset.abs_sum_le_sum_abs (fun i : Fin u.length =>
    dataWeight (s i.val) (u.get i)) Finset.univ
  have hm := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin u.length)))
    (fun i _ => dataWeight_bound (s i.val) (u.get i))
  have h' : |pathWeight u s| ≤ 5 * (u.length : ℤ) :=
    h.trans (by simpa [nsmul_eq_mul, mul_comm] using hm)
  exact (abs_add_le _ _).trans (by linarith [resetWeight_bound b (s 0)])

private noncomputable def stateEquiv : State ≃ Fin 10 :=
  Fintype.equivFinOfCardEq (by decide)

private noncomputable def checker (b : Bool) : WeightedNFA (Fin 3) (Fin 10) where
  step s a := {t | edgeStep a (stateEquiv.symm s) (stateEquiv.symm t)}
  start := {stateEquiv none}
  accept := univ
  weight s a t _ := edgeWeight b a (stateEquiv.symm s) (stateEquiv.symm t)

private theorem checker_integer (b : Bool) : (checker b).HasIntegerWeights :=
  fun s a t _ => ⟨edgeWeight b a (stateEquiv.symm s) (stateEquiv.symm t), rfl⟩

private def edgeSequence (b : Bool) (w : Word) (s : ℕ → State) (i : ℕ) : ℤ :=
  edgeWeight b (w i) (s i) (s (i + 1))

private theorem Partition.reads {w : Word} (p : Partition w) (s : ℕ → State)
    (hs : ∀ i, edgeStep (w i) (s i) (s (i + 1))) (k : ℕ) :
    Reads (p.word k) (fun i => s (p.time k + 1 + i)) := by
  constructor
  · intro i
    have hw : w (p.time k + 1 + i.val) = letter ((p.word k).get i) := by
      simpa [tailAt, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using (p.block k).2.1 i
    have he := hs (p.time k + 1 + i.val)
    rw [hw, edgeStep, ite_eq_right (letter_ne_reset _), decode_letter] at he
    simpa only [Nat.add_assoc] using he
  · change endBlock (s (p.time k + 1 + (p.word k).length))
    rw [show p.time k + 1 + (p.word k).length = p.time (k + 1) by rw [p.next]; omega]
    simpa [edgeStep, p.reset_at] using hs (p.time (k + 1))

private theorem Partition.edge_total {w : Word} (p : Partition w)
    (b : Bool) (s : ℕ → State) (k : ℕ) :
    total (fun j => edgeSequence b w s (p.time k + j)) ((p.word k).length + 1) =
      resetWeight b (s (p.time k + 1)) +
        pathWeight (p.word k) (fun i => s (p.time k + 1 + i)) := by
  rw [Nat.add_comm _ 1, total_add]
  congr 1
  · simp [total, edgeSequence, edgeWeight, p.reset_at]
  · unfold total pathWeight
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    have hw := (p.block k).2.1 i
    have he : w (p.time k + (1 + i.val)) = letter ((p.word k).get i) := by
      simpa only [tailAt, Nat.add_comm 1] using hw
    rw [edgeSequence, edgeWeight, he, ite_eq_right (letter_ne_reset _), decode_letter]
    simp only [Nat.add_assoc]

private theorem Partition.make_run {w : Word} (p : Partition w) (b : Bool) :
    ∃ s : ℕ → State, s 0 = none ∧ (∀ i, edgeStep (w i) (s i) (s (i + 1))) ∧
      ∀ k, total (fun j => edgeSequence b w s (p.time k + j)) ((p.word k).length + 1) =
        blockCost b (p.word k) := by
  classical
  have h (k : ℕ) : ∃ s : ℕ → State, Reads (p.word k) s ∧
      resetWeight b (s 0) + pathWeight (p.word k) s = blockCost b (p.word k) := by
    obtain ⟨q, z, hz, he⟩ := blockCost_attained b (p.word k)
    obtain ⟨s, rfl, hr, rfl⟩ := hz.exists_reads
    exact ⟨s, hr, he⟩
  choose s hs hw using h
  refine ⟨glueState p s, glueState_before p s 0 (Nat.zero_le _), ?_, ?_⟩
  · intro i
    by_cases hbefore : i < p.time 0
    · rw [glueState_before p s i hbefore.le, glueState_before p s (i + 1) (by omega),
        edgeStep, ite_eq_right (p.first i hbefore)]
      cases decode (w i) <;> trivial
    · obtain ⟨k, hk₁, hk₂⟩ := p.cover (by omega : p.time 0 ≤ i)
      by_cases he : p.time k = i
      · subst i
        rw [edgeStep, p.reset_at, ite_eq_left rfl]
        cases k with
        | zero => simp [glueState_before p s _ le_rfl, endBlock]
        | succ k =>
          rw [glueState_on p s _ k (p.strictMono (Nat.lt_succ_self _)) le_rfl]
          have he : p.time (k + 1) - (p.time k + 1) = (p.word k).length := by
            rw [p.next]
            omega
          rw [he]
          exact (hs k).2
      · have hl : p.time k < i := lt_of_le_of_ne hk₁ he
        have hidx : i - (p.time k + 1) < (p.word k).length := by
          rw [p.next] at hk₂
          omega
        have hi := (p.block k).2.1 ⟨_, hidx⟩
        have ha : p.time k + (i - (p.time k + 1) + 1) = i := by omega
        have hb : i + 1 - (p.time k + 1) = i - (p.time k + 1) + 1 := by omega
        rw [edgeStep, ite_eq_right (p.no_reset k i hl hk₂),
          glueState_on p s i k hl hk₂.le, glueState_on p s (i + 1) k (by omega) (by omega), hb]
        simp only [tailAt, ha] at hi
        rw [hi, decode_letter]
        exact (hs k).1 ⟨_, hidx⟩
  · intro k
    rw [p.edge_total, ← hw k]
    have he (i : ℕ) (hi : i ≤ (p.word k).length) :
        glueState p s (p.time k + 1 + i) = s k i := by
      rw [glueState_on p s _ k (by omega) (by rw [p.next]; omega)]
      simp
    congr 1
    · simpa using congrArg (resetWeight b) (he 0 (Nat.zero_le _))
    · unfold pathWeight
      apply Finset.sum_congr rfl
      intro i _
      simp only [he i.val i.isLt.le]

private noncomputable def average (f : ℕ → ℝ) (n : ℕ) : ℝ := total f n / n

private def blockLength (u : List Bool) : ℝ := u.length + 1

private theorem length_integrable : Integrable (charge blockLength) μ :=
  charge_integrable _ 1 zero_le_one fun u => by
    unfold blockLength
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]

private theorem length_integral_pos : 0 < ∫ w, charge blockLength w ∂μ := by
  let E : Set Word := {w | IsBlock w []}
  have hE : MeasurableSet E := by
    dsimp [E]
    rw [isBlock_cylinder]
    exact measurableSet_wordCylinder _
  have hmono : ∫ w, E.indicator (fun _ => (1 : ℝ)) w ∂μ ≤ ∫ w, charge blockLength w ∂μ := by
    apply integral_mono ((integrable_const (1 : ℝ)).indicator hE) length_integrable
    intro w
    by_cases h : w ∈ E
    · rw [indicator_of_mem h, charge_at blockLength h]
      simp [blockLength]
    · rw [indicator_of_notMem h]
      unfold charge
      cases payload w with
      | none => exact le_rfl
      | some u => change 0 ≤ (u.length : ℝ) + 1; positivity
  rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one] at hmono
  have hpos : 0 < μ.real E := by
    rw [measureReal_def, show E = {w | IsBlock w []} from rfl, measure_isBlock]
    norm_num
  exact hpos.trans_le hmono

private theorem recurrent_ae :
    ∀ᵐ w ∂μ, ∀ i, ∃ j ≥ i, w j = reset := by
  filter_upwards [orbit_average _ length_integrable] with w hw
  by_contra! h
  obtain ⟨i, hi⟩ := h
  let f : ℕ → ℝ := fun j => charge blockLength (tailAt w j)
  have he : ∀ᶠ n : ℕ in atTop, total f n / n = total f i / n := by
    filter_upwards [eventually_ge_atTop i] with n hn
    have hsum : total f n = total f i := calc
      total f n = total f i + total (fun j => f (i + j)) (n - i) := by
        rw [← total_add, Nat.add_sub_of_le hn]
      _ = total f i := by
        have hz : total (fun j => f (i + j)) (n - i) = 0 := by
          apply total_eq_zero
          intro j _
          apply charge_of_nonreset
          simpa only [tailAt, Nat.add_zero] using hi (i + j) (Nat.le_add_right ..)
        rw [hz, add_zero]
    rw [hsum]
  have hz := (tendsto_const_div_atTop_nhds_zero_nat (total f i)).congr'
    (he.mono fun _ h => h.symm)
  exact length_integral_pos.ne' (tendsto_nhds_unique hw hz)

private theorem term_div_tendsto_zero {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (average f) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0) := by
  have hshift := h.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    simpa [inv_div] using
      (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ (by norm_num)
  have ht := (hshift.mul hratio).sub h
  simp only [mul_one, sub_self] at ht
  apply ht.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  change average f (n + 1) * (((n : ℝ) + 1) / n) - average f n = _
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold average total
  rw [Finset.sum_range_succ]
  push_cast
  field_simp
  ring

private noncomputable def Partition.index {w : Word} (p : Partition w) (i : ℕ) : ℕ :=
  if h : p.time 0 ≤ i then (p.cover h).choose else 0

private theorem Partition.index_spec {w : Word} (p : Partition w) {i : ℕ}
    (h : p.time 0 ≤ i) :
    p.time (p.index i) ≤ i ∧ i < p.time (p.index i + 1) := by
  unfold Partition.index
  rw [dite_eq_left h]
  exact (p.cover h).choose_spec

private theorem Partition.cut_tendsto {w : Word} (p : Partition w) :
    Tendsto (fun n => p.time (p.index n)) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop (p.time m)] with n hn
  have hs := p.index_spec ((p.strictMono.monotone (Nat.zero_le m)).trans hn)
  have hm : m ≤ p.index n := by
    by_contra! h
    exact (not_lt_of_ge ((p.strictMono.monotone (Nat.succ_le_of_lt h)).trans hn)) hs.2
  exact (p.strictMono.id_le m).trans (p.strictMono.monotone hm)

private noncomputable def Partition.error {w : Word} (p : Partition w) (n : ℕ) : ℝ :=
  (5 * p.time 0 + 10 * blockLength (p.word (p.index n))) / n

-- Convergence of the averages of block lengths makes the incomplete block negligible.
private theorem Partition.error_tendsto {w : Word} (p : Partition w) {c : ℝ}
    (h : Tendsto (average fun i => charge blockLength (tailAt w i)) atTop (𝓝 c)) :
    Tendsto p.error atTop (𝓝 0) := by
  have ht := (term_div_tendsto_zero h).comp p.cut_tendsto
  have hg : Tendsto (fun n : ℕ => blockLength (p.word (p.index n)) / n) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun n => by
      unfold blockLength; positivity) ?_
    filter_upwards [eventually_ge_atTop (p.time 0),
      p.cut_tendsto.eventually (eventually_gt_atTop 0)] with n hstart hp
    have hcut := (p.index_spec hstart).1
    change _ ≤ charge blockLength (tailAt w (p.time (p.index n))) / _
    rw [charge_at _ (p.block (p.index n))]
    exact div_le_div₀ (by unfold blockLength; positivity) le_rfl
      (by exact_mod_cast hp) (by exact_mod_cast hcut)
  have h0 := tendsto_const_div_atTop_nhds_zero_nat (5 * (p.time 0 : ℝ))
  have h' := h0.add (hg.const_mul 10)
  simp only [mul_zero, add_zero] at h'
  exact h'.congr fun n => by rw [Partition.error, add_div, ← mul_div_assoc 10]

private noncomputable def blockCharge (b : Bool) (u : List Bool) : ℝ := blockCost b u

private theorem blockCharge_integrable (b : Bool) : Integrable (charge (blockCharge b)) μ :=
  charge_integrable _ 5 (by norm_num) fun u => by
    rw [Real.norm_eq_abs]
    unfold blockCharge
    exact_mod_cast blockCost_bound b u

private theorem Partition.charge_total {w : Word} (p : Partition w) (f : List Bool → ℝ)
    (k l : ℕ) (hl : l ≤ (p.word k).length + 1) :
    total (fun i => charge f (tailAt w (p.time k + i))) l = if l = 0 then 0 else f (p.word k) := by
  cases l with
  | zero => simp [total]
  | succ l =>
    have hz : total (fun i => charge f (tailAt w (p.time k + (1 + i)))) l = 0 := by
      apply total_eq_zero
      intro i hi
      apply charge_of_nonreset
      change w (p.time k + (1 + i) + 0) ≠ reset
      rw [Nat.add_zero]
      apply p.no_reset k
      · omega
      · rw [p.next]
        omega
    rw [Nat.add_comm _ 1, total_add, hz, add_zero]
    simpa [total] using charge_at f (p.block k)

private theorem total_cast_int (f : ℕ → ℤ) (n : ℕ) :
    total (fun i => (f i : ℝ)) n = ((total f n : ℤ) : ℝ) := by simp [total]

-- Compare complete blocks, then bound the contribution of the two ends of the prefix.
private theorem Partition.prefix_compare {w : Word} (p : Partition w)
    {f : List Bool → ℝ} {v : ℕ → ℝ} (hf : ∀ u, |f u| ≤ 5 * blockLength u)
    (hv : ∀ i, |v i| ≤ 5)
    (h : ∀ k, f (p.word k) ≤ total (fun i => v (p.time k + i)) ((p.word k).length + 1)) :
    ∀ᶠ n : ℕ in atTop, average (fun i => charge f (tailAt w i)) n - p.error n ≤ average v n := by
  let g : ℕ → ℝ := fun i => charge f (tailAt w i)
  have hb (k : ℕ) : total g (p.time k) - 5 * p.time 0 ≤ total v (p.time k) := by
    induction k with
    | zero =>
      rw [total_eq_zero (fun i hi => charge_of_nonreset f (by simpa [tailAt] using p.first i hi))]
      linarith [neg_abs_le (total v (p.time 0)), total_bound (fun i _ => hv i) (n := p.time 0)]
    | succ k ih =>
      rw [p.next, total_add g, total_add v]
      rw [p.charge_total f k _ le_rfl, ite_eq_right (by omega)]
      linarith [h k]
  filter_upwards [eventually_ge_atTop (p.time 0)] with n hn
  let k := p.index n
  have hk : p.time k ≤ n ∧ n < p.time (k + 1) := p.index_spec hn
  let l := n - p.time k
  have hnl : n = p.time k + l := by omega
  have hl : l ≤ (p.word k).length + 1 := by
    have := hk.2
    rw [p.next] at this
    omega
  have hglob : total g n - (5 * p.time 0 + 10 * blockLength (p.word k)) ≤ total v n := by
    rw [hnl, total_add g, total_add v, p.charge_total f k l hl]
    have hv' := total_bound (f := fun i => v (p.time k + i)) (n := l) (fun i _ => hv _)
    have hl' : (l : ℝ) ≤ blockLength (p.word k) := by
      unfold blockLength
      exact_mod_cast hl
    have hpos : 0 ≤ blockLength (p.word k) := by unfold blockLength; positivity
    have hf' := le_abs_self (f (p.word k))
    have hv'' := neg_abs_le (total (fun i => v (p.time k + i)) l)
    split_ifs <;> linarith [hb k, hf (p.word k)]
  unfold average Partition.error
  rw [← sub_div]
  exact div_le_div_of_nonneg_right hglob (by positivity)

private theorem charge_neg (f : List Bool → ℝ) (w : Word) :
    charge (fun u => -f u) w = -charge f w := by
  unfold charge
  cases payload w <;> simp

private noncomputable def meanCost (b : Bool) : ℝ := ∫ w, charge (blockCharge b) w ∂μ

private theorem checker_ae (b : Bool) : ∀ᵐ w ∂μ, (checker b).limAvgValue w = meanCost b := by
  filter_upwards [recurrent_ae, orbit_average _ length_integrable,
    orbit_average _ (blockCharge_integrable b)] with w hw hlen havg
  obtain ⟨p⟩ := exists_partition hw
  let f := blockCharge b
  let g : ℕ → ℝ := fun i => charge f (tailAt w i)
  have hlim : Tendsto (average g) atTop (𝓝 (meanCost b)) := havg
  have herr := p.error_tendsto hlen
  have hl := hlim.sub herr
  have hu := hlim.add herr
  rw [sub_zero] at hl
  rw [add_zero] at hu
  have hf (u : List Bool) : |f u| ≤ 5 * blockLength u := by
    unfold f blockCharge blockLength
    exact_mod_cast blockCost_bound b u
  have hv (s : ℕ → State) (i : ℕ) : |(edgeSequence b w s i : ℝ)| ≤ 5 := by
    exact_mod_cast edgeWeight_bound b (w i) (s i) (s (i + 1))
  have hprefix (r : (checker b).InfiniteRun w) :
      WeightedNFA.prefixMean (fun i => (checker b).weight (r.state i) (w i)
        (r.state (i + 1)) (r.follows i)) =
      fun n => average (fun i => (edgeSequence b w (stateEquiv.symm ∘ r.state) i : ℝ)) (n + 1) := by
    funext n
    simp [WeightedNFA.prefixMean, average, total, checker, edgeSequence]
  apply le_antisymm
  · obtain ⟨s, hs₀, hs, hcost⟩ := p.make_run b
    let r : (checker b).InfiniteRun w := {
      state := stateEquiv ∘ s
      starts := by simp [checker, hs₀]
      follows := by
        intro i
        change edgeStep (w i) (stateEquiv.symm (stateEquiv (s i)))
          (stateEquiv.symm (stateEquiv (s (i + 1))))
        simpa using hs i }
    let v : ℕ → ℝ := fun i => edgeSequence b w s i
    have he (k : ℕ) : total (fun i => v (p.time k + i)) ((p.word k).length + 1) = f (p.word k) := by
      change total (fun i => (edgeSequence b w s (p.time k + i) : ℝ)) _ = _
      rw [total_cast_int, hcost]
      rfl
    have hleft := p.prefix_compare hf (hv s) fun k => (he k).ge
    have hright := p.prefix_compare (f := fun u => -f u) (v := fun i => -v i)
      (fun u => by simpa using hf u) (fun i => by simpa using hv s i) (fun k => by
        simp only [total, Finset.sum_neg_distrib]
        exact neg_le_neg (he k).le)
    have hr : ∀ᶠ n in atTop, average v n ≤ average g n + p.error n := by
      filter_upwards [hright] with n hn
      simp only [charge_neg, average, total, Finset.sum_neg_distrib, neg_div] at hn
      change -average g n - p.error n ≤ -average v n at hn
      linarith
    have ht := (hl.squeeze' hu hleft hr).comp (tendsto_add_atTop_nat 1)
    refine (iInf_le _ r).trans (EReal.coe_le_coe_iff.mpr ?_)
    unfold WeightedNFA.runMean WeightedNFA.upperMean
    simp only [hprefix]
    have hState : (⇑stateEquiv.symm ∘ r.state) = s := by
      funext i
      exact stateEquiv.symm_apply_apply (s i)
    rw [hState]
    exact ht.limsup_eq.le
  · apply le_iInf
    intro r
    let s := stateEquiv.symm ∘ r.state
    have hs (i : ℕ) : edgeStep (w i) (s i) (s (i + 1)) := r.follows i
    let v : ℕ → ℝ := fun i => edgeSequence b w s i
    have h (k : ℕ) : f (p.word k) ≤ total (fun i => v (p.time k + i)) ((p.word k).length + 1) := by
      change _ ≤ total (fun i => (edgeSequence b w s (p.time k + i) : ℝ)) _
      rw [total_cast_int, p.edge_total]
      change (blockCost b (p.word k) : ℝ) ≤ _
      have hb := blockCost_le (b := b) (p.reads s hs k).blockPath
      simp only [Nat.add_zero] at hb
      exact_mod_cast hb
    have hlow := (tendsto_add_atTop_nat 1).eventually (p.prefix_compare hf (hv s) h)
    have ht := hl.comp (tendsto_add_atTop_nat 1)
    have hbound : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => average v (n + 1)) := by
      refine ⟨5, ?_⟩
      change ∀ᶠ n : ℕ in atTop, average v (n + 1) ≤ 5
      refine Eventually.of_forall fun n => ?_
      unfold average
      apply (div_le_iff₀ (by positivity)).mpr
      exact (le_abs_self _).trans (total_bound (fun i _ => hv s i))
    apply EReal.coe_le_coe_iff.mpr
    unfold WeightedNFA.runMean WeightedNFA.upperMean
    simp only [hprefix]
    rw [← ht.limsup_eq]
    exact limsup_le_limsup hlow ht.isCoboundedUnder_le hbound

private theorem charge_integral (f : List Bool → ℝ) (hf : Integrable (charge f) μ) :
    ∫ w, charge f w ∂μ = ∑' u : List Bool, (1 / 3 : ℝ) ^ (u.length + 2) * f u := by
  let g : Option (List Bool) → ℝ := fun o => o.elim 0 f
  have hg : Measurable g := measurable_of_countable _
  have hm := (integrable_map_measure hg.aestronglyMeasurable measurable_payload.aemeasurable).mpr hf
  change ∫ w, g (payload w) ∂μ = _
  rw [← integral_map measurable_payload.aemeasurable hg.aestronglyMeasurable, integral_countable hm]
  have hs : Function.support (fun o => (μ.map payload).real {o} • g o) ⊆ range some := by
    intro o ho
    cases o with
    | none => exact (ho (by simp [g])).elim
    | some u => exact ⟨u, rfl⟩
  rw [← (Option.some_injective _).tsum_eq hs]
  apply tsum_congr
  intro u
  simp only [smul_eq_mul, g, Option.elim_some, payload_mass]

private theorem meanCost_difference :
    meanCost false - meanCost true = ∑' n : ℕ, (1 / 3 : ℝ) ^ exponent n := by
  let f : List Bool → ℝ := fun u => if checkCost u = 0 then 1 else 0
  have he : charge f = fun w => charge (blockCharge false) w - charge (blockCharge true) w := by
    funext w
    unfold charge
    cases payload w with
    | none => simp
    | some u =>
      change f u = (blockCost false u : ℝ) - (blockCost true u : ℝ)
      dsimp [f]
      by_cases h : checkCost u = 0
      · have h' : blockCost false u - blockCost true u = 1 := by
          simpa [h] using blockCost_difference u
        simp only [h, ite_true]
        exact_mod_cast h'.symm
      · have h' : blockCost false u - blockCost true u = 0 := by
          simpa [h] using blockCost_difference u
        simp only [h, ite_false]
        exact_mod_cast h'.symm
  have hF : Integrable (charge f) μ := he ▸ (blockCharge_integrable false).sub
    (blockCharge_integrable true)
  unfold meanCost
  rw [← integral_sub (blockCharge_integrable false) (blockCharge_integrable true), ← he,
    charge_integral f hF]
  have hinj : Function.Injective goodWord := by
    intro n m h
    exact exponent_strictMono.injective (congrArg (fun u : List Bool => u.length + 2) h)
  have hs : Function.support (fun u : List Bool => (1 / 3 : ℝ) ^ (u.length + 2) * f u) ⊆
      range goodWord := by
    intro u hu
    by_contra h
    have h' := mt (checkCost_eq_zero u).mp h
    exact hu (by simp [f, h'])
  rw [← hinj.tsum_eq hs]
  apply tsum_congr
  intro n
  simp [f, (checkCost_eq_zero _).mpr (mem_range_self n), exponent]

/-- Theorem 6(2). Under iid uniform letters, almost every word has the *same*
transcendental value, which is also the expectation. The mass at that value is one. -/
public theorem exists_transcendental_limAvg :
    ∃ k n : ℕ, ∃ A : WeightedNFA (Fin (k + 1)) (Fin n), A.HasIntegerWeights ∧
      ∃ c : ℝ, Transcendental ℚ c ∧
        (∀ᵐ w ∂uniformLetters (Fin (k + 1)), A.limAvgValue w = c) ∧
        signedMean (uniformLetters (Fin (k + 1))).completion A.limAvgValue = c
    := by
  have ht := transcendental_gap_series exponent exponent_strictMono exponent_gap
  rw [← meanCost_difference] at ht
  have h : ∃ b : Bool, Transcendental ℚ (meanCost b) := by
    classical
    by_contra! h
    have hfalse : IsAlgebraic ℚ (meanCost false) := not_not.mp (h false)
    have htrue : IsAlgebraic ℚ (meanCost true) := not_not.mp (h true)
    exact ht (hfalse.isIntegral.sub htrue.isIntegral).isAlgebraic
  obtain ⟨b, hb⟩ := h
  have hAE := checker_ae b
  have : IsProbabilityMeasure μ.completion := ⟨by change μ Set.univ = 1; simp⟩
  have hAE' : ∀ᵐ w ∂μ.completion, (checker b).limAvgValue w = meanCost b := hAE
  exact ⟨2, 10, checker b, checker_integer b, meanCost b, hb, hAE,
    signedMean_eq_of_ae_const (μ := μ.completion) hAE'⟩

end Cslib.Automata.WordProbability
