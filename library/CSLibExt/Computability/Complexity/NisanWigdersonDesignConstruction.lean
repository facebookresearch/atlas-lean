/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigdersonDesign
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.TuringMachine.Computable
import Batteries.Data.Nat.Lemmas
import CSLibExt.Computability.Automata.Transducers.SequentialPolyTime
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolyTime.Measure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Recursive.BitsVal

/-!
# Greedy construction of Nisan–Wigderson designs

For `a < n` and `ℓ > 10 n² / a`, the greedy family
`Cslib.NisanWigdersonDesign.greedyDesign ℓ n a` is an `(ℓ, n, a)`-design with `⌊2 ^ (a / 10)⌋`
blocks, and one multi-stack Turing machine with finite stack alphabets writes it down in time
`2 ^ O(ℓ)`: `Cslib.NisanWigdersonDesignWanted.nisan_wigderson_design`.
-/

public section

namespace Cslib.NisanWigdersonDesign

/-! ### The greedy family is a design of the stated size -/

section Design

variable {ℓ n a : ℕ}

-- One step of the greedy search of `greedyDesign`, before the size cap.
private def accept (ℓ n a : ℕ) (L : List (Finset (Fin ℓ))) (k : ℕ) : List (Finset (Fin ℓ)) :=
  let S := blockFromMask ℓ k
  if S.card == n && L.all (fun T => decide ((S ∩ T).card ≤ a)) then L ++ [S] else L

private theorem accept_eq (L : List (Finset (Fin ℓ))) (k : ℕ) :
    accept ℓ n a L k = if (blockFromMask ℓ k).card = n ∧ ∀ T ∈ L, (blockFromMask ℓ k ∩ T).card ≤ a
      then L ++ [blockFromMask ℓ k] else L :=
  if_congr (by simp) rfl rfl

-- Every block has `n` elements and blocks at distinct positions meet in at most `a` elements.
private def Good (n a : ℕ) (L : List (Finset (Fin ℓ))) : Prop :=
  (∀ T ∈ L, T.card = n) ∧ L.Pairwise fun S T => (S ∩ T).card ≤ a

private theorem good_foldl (ks : List ℕ) {L : List (Finset (Fin ℓ))} (hL : Good n a L) :
    Good n a (ks.foldl (accept ℓ n a) L) := by
  induction ks generalizing L with
  | nil => exact hL
  | cons k ks ih =>
    refine ih ?_
    rw [accept_eq]
    split_ifs with h
    · refine ⟨fun T hT => ?_, List.pairwise_append.2 ⟨hL.2, List.pairwise_singleton _ _, ?_⟩⟩
      · rcases List.mem_append.1 hT with hT | hT
        · exact hL.1 T hT
        · rw [List.mem_singleton.1 hT, h.1]
      · intro T hT S hS
        rw [List.mem_singleton.1 hS, Finset.inter_comm]
        exact h.2 T hT
    · exact hL

private theorem isDesign_greedyDesign (ℓ n a : ℕ) : IsDesign ℓ n a (greedyDesign ℓ n a) := by
  have h : Good n a ((List.range (2 ^ ℓ)).foldl (accept ℓ n a) []) :=
    good_foldl _ ⟨by simp, List.Pairwise.nil⟩
  have h₂ : (greedyDesign ℓ n a).Pairwise fun S T => (S ∩ T).card ≤ a :=
    h.2.sublist (List.take_sublist _ _)
  rw [List.pairwise_iff_get] at h₂
  refine ⟨fun i => h.1 _ (List.mem_of_mem_take (List.get_mem _ i)), fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact h₂ i j hij
  · rw [Finset.inter_comm]
    exact h₂ j i hij

private theorem subset_foldl (ks : List ℕ) (L : List (Finset (Fin ℓ))) :
    L ⊆ ks.foldl (accept ℓ n a) L := by
  induction ks generalizing L with
  | nil => exact List.Subset.refl _
  | cons k ks ih =>
    refine List.Subset.trans ?_ (ih _)
    rw [accept_eq]
    split_ifs
    · exact List.subset_append_left _ _
    · exact List.Subset.refl _

-- Every block of size `n` that the search visits meets an accepted block in more than `a` elements.
private theorem exists_lt_card_inter (han : a < n) (ks : List ℕ) (L : List (Finset (Fin ℓ)))
    {k : ℕ} (hk : k ∈ ks) (hn : (blockFromMask ℓ k).card = n) :
    ∃ T ∈ ks.foldl (accept ℓ n a) L, a < (blockFromMask ℓ k ∩ T).card := by
  induction ks generalizing L with
  | nil => simp at hk
  | cons k' ks ih =>
    rcases List.mem_cons.1 hk with rfl | hk
    · rw [List.foldl_cons]
      by_cases h : ∀ T ∈ L, (blockFromMask ℓ k ∩ T).card ≤ a
      · refine ⟨blockFromMask ℓ k, subset_foldl _ _ ?_, by rwa [Finset.inter_self, hn]⟩
        rw [accept_eq, ite_eq_left ⟨hn, h⟩]
        simp
      · push Not at h
        obtain ⟨T, hT, h⟩ := h
        exact ⟨T, subset_foldl _ _ (subset_foldl [k] L hT), h⟩
    · exact ih _ hk

private theorem exists_blockFromMask (X : Finset (Fin ℓ)) :
    ∃ k < 2 ^ ℓ, blockFromMask ℓ k = X := by
  refine ⟨Nat.ofBits fun i => decide (i ∈ X), Nat.ofBits_lt_two_pow _, ?_⟩
  ext i
  simp [blockFromMask]

-- If every `n`-set meets some block of `L` in more than `a` elements, then `L` is long.
private theorem choose_le_length_mul (han : a < n) (L : List (Finset (Fin ℓ)))
    (hL : ∀ T ∈ L, T.card = n)
    (hX : ∀ X : Finset (Fin ℓ), X.card = n → ∃ T ∈ L, a < (X ∩ T).card) :
    ℓ.choose n ≤ L.length * (n.choose (a + 1) * (ℓ - (a + 1)).choose (n - (a + 1))) := by
  let P := (Finset.univ : Finset (Fin ℓ)).powersetCard n
  let cover (W : Finset (Fin ℓ)) := P.filter (W ⊆ ·)
  have hP : P ⊆ L.toFinset.biUnion fun T => (T.powersetCard (a + 1)).biUnion cover := by
    intro X hXP
    obtain ⟨T, hT, h⟩ := hX X (Finset.mem_powersetCard.1 hXP).2
    obtain ⟨W, hW, hc⟩ := Finset.exists_subset_card_eq h
    exact Finset.mem_biUnion.2 ⟨T, List.mem_toFinset.2 hT, Finset.mem_biUnion.2
      ⟨W, Finset.mem_powersetCard.2 ⟨hW.trans Finset.inter_subset_right, hc⟩,
        Finset.mem_filter.2 ⟨hXP, hW.trans Finset.inter_subset_left⟩⟩⟩
  rw [show ℓ.choose n = P.card by simp [P]]
  refine (Finset.card_le_card hP).trans <|
    (Finset.card_biUnion_le_card_mul _ _ _ fun T hT => ?_).trans
      (Nat.mul_le_mul_right _ (List.toFinset_card_le L))
  refine (Finset.card_biUnion_le_card_mul _ _ _ fun W hW => ?_).trans_eq
    (by rw [Finset.card_powersetCard, hL T (List.mem_toFinset.1 hT)])
  have hW := (Finset.mem_powersetCard.1 hW).2
  simpa [P, cover, hW] using (Finset.card_filter_powersetCard_subset W Finset.univ n
    (Finset.subset_univ _) (by omega)).le

private theorem pow_self_le (t : ℕ) : t ^ t ≤ 3 ^ t * t.factorial := by
  have h₁ := Real.pow_div_factorial_le_exp (x := t) (Nat.cast_nonneg t) t
  have h₂ : Real.exp t ≤ 3 ^ t := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le t
  exact_mod_cast (div_le_iff₀ (by positivity)).1 (h₁.trans h₂)

private theorem ten_mul_lt (han : a < n) (h : 10 * n ^ 2 < ℓ * a) : 10 * n < ℓ := by
  by_contra! hc
  have h₁ := Nat.mul_le_mul hc han.le
  rw [pow_two, ← mul_assoc] at h
  omega

private theorem mul_choose_sq_le {K : ℕ} (han : a < n) (h : 10 * n ^ 2 < ℓ * a)
    (hK : K ^ 10 ≤ 2 ^ a) : K * n.choose (a + 1) ^ 2 ≤ ℓ.choose (a + 1) := by
  have hnl := ten_mul_lt han h
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + a := ⟨ℓ - a, by omega⟩
  have h₁ : (a + 1).factorial * n.choose (a + 1) ≤ n ^ (a + 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have h₂ : m ^ (a + 1) ≤ (a + 1).factorial * (m + a).choose (a + 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    simpa using Nat.pow_sub_le_descFactorial (m + a) (a + 1)
  have h₃ : 9 * n ^ 2 ≤ a * m := by
    have := Nat.pow_le_pow_left han.le 2
    rw [add_mul, ← pow_two, mul_comm m] at h
    omega
  have h₄ : K ≤ 3 ^ (a + 1) := (Nat.le_self_pow (by decide) K).trans (hK.trans
    ((Nat.pow_le_pow_left (by decide) a).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ a))))
  have h₅ : a ^ (a + 1) ≤ 3 ^ (a + 1) * (a + 1).factorial :=
    (Nat.pow_le_pow_left (Nat.le_succ a) _).trans (pow_self_le _)
  refine Nat.le_of_mul_le_mul_left (c := 9 ^ (a + 1) * (a + 1).factorial ^ 2) ?_ (by positivity)
  calc 9 ^ (a + 1) * (a + 1).factorial ^ 2 * (K * n.choose (a + 1) ^ 2)
      = 9 ^ (a + 1) * K * ((a + 1).factorial * n.choose (a + 1)) ^ 2 := by ring
    _ ≤ 9 ^ (a + 1) * K * (n ^ (a + 1)) ^ 2 := by gcongr
    _ = K * (9 * n ^ 2) ^ (a + 1) := by ring
    _ ≤ 3 ^ (a + 1) * (a * m) ^ (a + 1) := by gcongr
    _ = 3 ^ (a + 1) * a ^ (a + 1) * m ^ (a + 1) := by ring
    _ ≤ 3 ^ (a + 1) * (3 ^ (a + 1) * (a + 1).factorial) *
        ((a + 1).factorial * (m + a).choose (a + 1)) := by gcongr
    _ = 9 ^ (a + 1) * (a + 1).factorial ^ 2 * (m + a).choose (a + 1) := by
      rw [show (9 : ℕ) = 3 * 3 from rfl, mul_pow]
      ring

private theorem nthRoot_le_length (han : a < n) (h : 10 * n ^ 2 < ℓ * a)
    (L : List (Finset (Fin ℓ))) (hL : ∀ T ∈ L, T.card = n)
    (hX : ∀ X : Finset (Fin ℓ), X.card = n → ∃ T ∈ L, a < (X ∩ T).card) :
    Nat.nthRoot 10 (2 ^ a) ≤ L.length := by
  by_contra! hc
  have h₁ := choose_le_length_mul han L hL hX
  have h₂ := mul_choose_sq_le han h (Nat.pow_nthRoot_le_iff.2 (.inl (by decide)))
  have hnl := ten_mul_lt han h
  have hn : 0 < n.choose (a + 1) := Nat.choose_pos han
  have hl : 0 < (ℓ - (a + 1)).choose (n - (a + 1)) := Nat.choose_pos (by omega)
  refine lt_irrefl (ℓ.choose n * n.choose (a + 1)) ?_
  calc ℓ.choose n * n.choose (a + 1)
      ≤ L.length * (n.choose (a + 1) * (ℓ - (a + 1)).choose (n - (a + 1))) *
          n.choose (a + 1) := by gcongr
    _ = L.length * (n.choose (a + 1) ^ 2 * (ℓ - (a + 1)).choose (n - (a + 1))) := by ring
    _ < Nat.nthRoot 10 (2 ^ a) *
          (n.choose (a + 1) ^ 2 * (ℓ - (a + 1)).choose (n - (a + 1))) := by gcongr
    _ = Nat.nthRoot 10 (2 ^ a) * n.choose (a + 1) ^ 2 *
          (ℓ - (a + 1)).choose (n - (a + 1)) := by ring
    _ ≤ ℓ.choose (a + 1) * (ℓ - (a + 1)).choose (n - (a + 1)) := by gcongr
    _ = ℓ.choose n * n.choose (a + 1) := (Nat.choose_mul han).symm

private theorem length_greedyDesign (han : a < n) (h : 10 * n ^ 2 < ℓ * a) :
    (greedyDesign ℓ n a).length = Nat.nthRoot 10 (2 ^ a) := by
  have hg : Good n a ((List.range (2 ^ ℓ)).foldl (accept ℓ n a) []) :=
    good_foldl _ ⟨by simp, List.Pairwise.nil⟩
  refine (List.length_take ..).trans (min_eq_left (nthRoot_le_length han h _ hg.1 fun X hX => ?_))
  obtain ⟨k, hk, rfl⟩ := exists_blockFromMask X
  exact exists_lt_card_inter han _ _ (List.mem_range.2 hk) hX

private theorem floor_two_rpow (a : ℕ) :
    ⌊(2 : ℝ) ^ ((a : ℝ) / 10)⌋₊ = Nat.nthRoot 10 (2 ^ a) := by
  refine eq_of_forall_le_iff fun k => ?_
  rw [Nat.le_floor_iff (by positivity), Nat.le_nthRoot_iff (by decide),
    ← pow_le_pow_iff_left₀ (Nat.cast_nonneg k) (by positivity) (by decide : 10 ≠ 0),
    ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul two_pos.le]
  norm_num
  exact_mod_cast Iff.rfl

end Design

/-! ### The greedy search on bit strings -/

section Search

open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.ComplexityTheory.PolyTime
open BitstringEncoding BinaryNatEncoding Computability
open Cslib.Complexity.PolynomialEncoding.BinaryNatArith
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)

-- The number of positions at which both bit strings hold `true`.
private def meet (x y : List Bool) : ℕ :=
  (x.foldl (fun s b => (s.1.tail, if b && s.1.headD false then s.2 + 1 else s.2)) (y, 0)).2

private theorem polyMeet : IsPolyTime (fun p : List Bool × List Bool => meet p.1 p.2) := by
  have h := foldl (fun q : Bool × List Bool × ℕ =>
      (q.2.1.tail, if q.1 && q.2.1.headD false then q.2.2 + 1 else q.2.2))
    (pair ((snd.comp fst).comp tail) (ite (comp2 fst ((snd.comp fst).comp (headD false)) band)
      (comp2 (snd.comp snd) (const 1) natAdd) (snd.comp snd))) 1 (fun b s => by
        obtain ⟨y, k⟩ := s
        have hk : (k + 1).size ≤ k.size + 1 := by
          have := Nat.lt_size_self k
          rw [Nat.size_le, pow_succ]
          omega
        simp only [len_pair, len_bits, len_bool, length_bitEncode, List.length_tail]
        split_ifs <;> omega)
  exact (comp2 fst (comp2 snd (const 0) polyId) h).comp snd

private theorem polyAllMeet : IsPolyTime (fun p : List (List Bool) × List Bool × ℕ =>
    p.1.all fun t => decide (meet p.2.1 t ≤ p.2.2)) := by
  have h := foldl (fun q : List Bool × Bool × List Bool × ℕ =>
      (q.2.1 && decide (meet q.2.2.1 q.1 ≤ q.2.2.2), q.2.2))
    (pair (comp2 (snd.comp fst) (comp2 (comp2 ((snd.comp snd).comp fst) fst polyMeet)
      ((snd.comp snd).comp snd) isPolyTime_natLe) band) (snd.comp snd)) 0 (fun t s => by
        obtain ⟨b, s⟩ := s
        simp only [len_pair, len_bool]
        omega)
  refine of_eq ((comp2 fst (comp2 (const true) snd polyId) h).comp fst) fun p => ?_
  obtain ⟨L, x, a⟩ := p
  have hL (b : Bool) : (L.foldl (fun s t => (s.1 && decide (meet s.2.1 t ≤ s.2.2), s.2))
      (b, x, a)) = (b && L.all fun t => decide (meet x t ≤ a), x, a) := by
    induction L generalizing b with
    | nil => simp
    | cons t L ih => rw [List.foldl_cons, ih, List.all_cons, Bool.and_assoc]
  simp only [Function.comp_apply]
  rw [hL, Bool.true_and]

-- The binary length of `(L.length + 1) ^ 10 - 1`, which is at most `a` exactly when
-- `(L.length + 1) ^ 10 ≤ 2 ^ a`.
private def capSize (L : List (List Bool)) : ℕ := ((L.length + 1) ^ 10 - 1).size

private theorem polyCapSize : IsPolyTime capSize := by
  have hlen : IsPolyTime (fun L : List (List Bool) => L.length + 1) :=
    comp2 (of_eq (lengthU.comp length) fun L => by simp) (const 1) natAdd
  have hsq {f : List (List Bool) → ℕ} (hf : IsPolyTime f) : IsPolyTime (fun L => f L * f L) :=
    comp2 hf hf isPolyTime_natMul
  refine of_eq (((comp2 (comp2 (hsq (hsq (hsq hlen))) (hsq hlen) isPolyTime_natMul) (const 1)
      isPolyTime_natSub).comp sizeUnary).comp length) fun L => ?_
  simp only [Function.comp_apply, List.length_replicate, capSize]
  congr 2
  ring

-- One step of the greedy search on the bit strings of the blocks, with the size cap.
private def pick (n a : ℕ) (acc : List (List Bool)) (m : List Bool) : List (List Bool) :=
  if (decide (capSize acc ≤ a) && decide (n ≤ meet m m)) &&
      (decide (meet m m ≤ n) && acc.all fun t => decide (meet m t ≤ a)) then acc ++ [m] else acc

private theorem polyPick : IsPolyTime (fun q : List Bool × List (List Bool) × ℕ × ℕ =>
    pick q.2.2.1 q.2.2.2 q.2.1 q.1) := by
  have hm : IsPolyTime (fun q : List Bool × List (List Bool) × ℕ × ℕ => q.1) := fst
  have hacc : IsPolyTime (fun q : List Bool × List (List Bool) × ℕ × ℕ => q.2.1) := snd.comp fst
  have hn : IsPolyTime (fun q : List Bool × List (List Bool) × ℕ × ℕ => q.2.2.1) :=
    (snd.comp snd).comp fst
  have ha : IsPolyTime (fun q : List Bool × List (List Bool) × ℕ × ℕ => q.2.2.2) :=
    (snd.comp snd).comp snd
  have hmm := comp2 hm hm polyMeet
  refine of_eq (ite (comp2 (comp2 (comp2 (hacc.comp polyCapSize) ha isPolyTime_natLe)
      (comp2 hn hmm isPolyTime_natLe) band) (comp2 (comp2 hmm hn isPolyTime_natLe)
      (comp2 hacc (pair hm ha) polyAllMeet) band) band) (comp2 hacc hm snoc) hacc) fun q => ?_
  simp only [pick, Function.comp_apply]

private def search (p : List (List Bool) × ℕ × ℕ) : List (List Bool) :=
  p.1.foldl (pick p.2.1 p.2.2) []

private theorem polySearch : IsPolyTime search := by
  have h := foldl (fun q : List Bool × List (List Bool) × ℕ × ℕ =>
      (pick q.2.2.1 q.2.2.2 q.2.1 q.1, q.2.2)) (pair polyPick (snd.comp snd)) 2 (fun m s => by
        obtain ⟨acc, n, a⟩ := s
        have : (bitEncode (pick n a acc m)).length ≤
            (bitEncode acc).length + 2 * (bitEncode m).length + 1 := by
          unfold pick
          split_ifs
          · simp only [len_append, len_cons, len_nil]
            omega
          · omega
        simp only [len_pair] at this ⊢
        omega)
  refine of_eq ((comp2 fst (comp2 (const []) snd polyId) h).comp fst) fun p => ?_
  obtain ⟨L, n, a⟩ := p
  have hL (acc : List (List Bool)) : L.foldl (fun s m => (pick s.2.1 s.2.2 s.1 m, s.2))
      (acc, n, a) = (L.foldl (pick n a) acc, n, a) := by
    induction L generalizing acc with
    | nil => rfl
    | cons m L ih => rw [List.foldl_cons, ih, List.foldl_cons]
  simp only [Function.comp_apply]
  rw [hL]
  rfl

-- The bit string of a block.
private def bits {ℓ : ℕ} (S : Finset (Fin ℓ)) : List Bool := List.ofFn fun i => decide (i ∈ S)

private theorem meet_bits {ℓ : ℕ} (S T : Finset (Fin ℓ)) :
    meet (bits S) (bits T) = (S ∩ T).card := by
  have h {ℓ : ℕ} (f g : Fin ℓ → Bool) (k : ℕ) : ((List.ofFn f).foldl (fun s b => (s.1.tail,
      if b && s.1.headD false then s.2 + 1 else s.2)) (List.ofFn g, k)).2 =
        k + ∑ i, if f i && g i then 1 else 0 := by
    induction ℓ generalizing k with
    | zero => simp
    | succ ℓ ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.foldl_cons, Fin.sum_univ_succ]
      simp only [List.tail_cons, List.headD_cons]
      rw [ih, ← Nat.add_assoc]
      by_cases h : (f 0 && g 0) = true <;> simp [h]
  refine (h _ _ 0).trans ?_
  rw [Nat.zero_add, ← Finset.card_filter]
  congr 1
  ext i
  simp

private theorem capSize_le_iff (L : List (List Bool)) (a : ℕ) :
    capSize L ≤ a ↔ L.length < Nat.nthRoot 10 (2 ^ a) := by
  have : 0 < (L.length + 1) ^ 10 := Nat.pow_pos (Nat.succ_pos _)
  rw [capSize, Nat.size_le, Nat.lt_iff_add_one_le, Nat.lt_iff_add_one_le,
    Nat.le_nthRoot_iff (by decide)]
  omega

private theorem pick_bits (ℓ n a k : ℕ) (L : List (Finset (Fin ℓ))) :
    pick n a ((L.take (Nat.nthRoot 10 (2 ^ a))).map bits) (bits (blockFromMask ℓ k)) =
      ((accept ℓ n a L k).take (Nat.nthRoot 10 (2 ^ a))).map bits := by
  rw [accept_eq]
  generalize blockFromMask ℓ k = S
  have hcap (L : List (Finset (Fin ℓ))) :
      capSize (L.map bits) ≤ a ↔ L.length < Nat.nthRoot 10 (2 ^ a) := by
    rw [capSize_le_iff, List.length_map]
  generalize Nat.nthRoot 10 (2 ^ a) = K at hcap ⊢
  have hp (L : List (Finset (Fin ℓ))) : pick n a (L.map bits) (bits S) =
      if L.length < K ∧ S.card = n ∧ ∀ T ∈ L, (S ∩ T).card ≤ a then (L ++ [S]).map bits
      else L.map bits := by
    rw [pick, List.map_append, List.map_singleton]
    refine if_congr ?_ rfl rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map, hcap,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, meet_bits, Finset.inter_self]
    rw [and_assoc, ← and_assoc (a := n ≤ _), ← le_antisymm_iff, eq_comm (a := n)]
  rw [hp]
  rcases lt_or_ge L.length K with hL | hL
  · rw [List.take_of_length_le hL.le]
    split_ifs with h₁ h₂ h₂
    · rw [List.take_of_length_le (by rw [List.length_append]; exact hL)]
    · exact absurd h₁.2 h₂
    · exact absurd ⟨hL, h₂⟩ h₁
    · rw [List.take_of_length_le hL.le]
  · rw [ite_eq_right fun h => by have := h.1; rw [List.length_take] at this; omega]
    split_ifs
    · rw [List.take_append_of_le_length hL]
    · rfl

-- The bit strings of length `i` in the order of the masks they encode.
private def masks (i : ℕ) : List (List Bool) :=
  (List.range (2 ^ i)).map fun k => List.ofFn fun j : Fin i => k.testBit j

private theorem search_masks (ℓ n a : ℕ) :
    search (masks ℓ, n, a) = (greedyDesign ℓ n a).map bits := by
  have hm : masks ℓ = (List.range (2 ^ ℓ)).map fun k => bits (blockFromMask ℓ k) := by
    refine List.map_congr_left fun k _ => ?_
    simp [bits, blockFromMask]
  have h (ks : List ℕ) (L : List (Finset (Fin ℓ))) :
      (ks.map fun k => bits (blockFromMask ℓ k)).foldl (pick n a)
        ((L.take (Nat.nthRoot 10 (2 ^ a))).map bits) =
          ((ks.foldl (accept ℓ n a) L).take (Nat.nthRoot 10 (2 ^ a))).map bits := by
    induction ks generalizing L with
    | nil => rfl
    | cons k ks ih => rw [List.map_cons, List.foldl_cons, pick_bits, ih, List.foldl_cons]
  have h' := h (List.range (2 ^ ℓ)) []
  rw [List.take_nil, List.map_nil, ← hm] at h'
  exact h'

/-! ### Listing the masks -/

-- Read one bit of a number, most significant first: double a unary counter and add the bit.
private def countStep {σ : Type} (q : Bool × List Bool × σ) : List Bool × σ :=
  ((q.2.1 ++ q.2.1) ++ (if q.1 then [true] else []), q.2.2)

private theorem polyCountStep {σ : Type} [BitstringEncoding σ] :
    IsPolyTime (countStep (σ := σ)) := by
  have hu : IsPolyTime (fun q : Bool × List Bool × σ => q.2.1) := snd.comp fst
  exact pair (comp2 (comp2 hu hu append) (ite fst (const [true]) (const [])) append) (snd.comp snd)

-- The value of the counter after reading the bits `b` from the value `v`.
private def horner (v : ℕ) (b : List Bool) : ℕ := b.foldl (fun m x => 2 * m + x.toNat) v

private theorem le_horner (v : ℕ) (b : List Bool) : v ≤ horner v b := by
  induction b generalizing v with
  | nil => exact le_rfl
  | cons x b ih =>
    have : 2 * v + x.toNat ≤ horner v (x :: b) := ih _
    omega

private theorem horner_take_le (b : List Bool) (k : ℕ) : horner 0 (b.take k) ≤ horner 0 b := by
  conv_rhs => rw [← List.take_append_drop k b, horner, List.foldl_append]
  exact le_horner _ _

private theorem horner_encodeNat (n : ℕ) : horner 0 (encodeNat n).reverse = n := by
  have h (l : List Bool) : horner 0 l.reverse = TM2Recursive.bitsVal l := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [TM2Recursive.bitsVal_cons, ← ih]
      simp [horner, List.foldl_append, add_comm]
  rw [h, TM2Recursive.bitsVal_encodeNat]

private theorem foldl_countStep {σ : Type} (b : List Bool) (v : ℕ) (r : σ) :
    b.foldl (fun s x => countStep (x, s)) (List.replicate v true, r) =
      (List.replicate (horner v b) true, r) := by
  induction b generalizing v with
  | nil => rfl
  | cons x b ih =>
    have h : countStep (x, List.replicate v true, r) =
        (List.replicate (2 * v + x.toNat) true, r) := by
      cases x <;> simp [countStep, List.replicate_append_replicate, two_mul, List.replicate_succ']
    rw [List.foldl_cons, h, ih]
    rfl

-- List the strings that are one bit longer.
private def extend (L : List (List Bool)) : List (List Bool) :=
  L.foldl (fun acc m => (acc ++ [false :: m]) ++ [true :: m]) []

private theorem polyExtend : IsPolyTime extend := by
  have h := foldl (fun q : List Bool × List (List Bool) =>
      (q.2 ++ [false :: q.1]) ++ [true :: q.1])
    (comp2 (comp2 snd (comp2 (const false) fst cons) snoc) (comp2 (const true) fst cons) snoc) 14
    (fun m acc => by
      simp only [len_append, len_cons, len_nil, len_bool]
      omega)
  exact comp2 polyId (const []) h

private theorem extend_masks (i : ℕ) : extend (masks i) = masks (i + 1) := by
  have hflat (L acc : List (List Bool)) :
      L.foldl (fun acc m => (acc ++ [false :: m]) ++ [true :: m]) acc =
        acc ++ L.flatMap fun m => [false :: m, true :: m] := by
    induction L generalizing acc with
    | nil => simp
    | cons m L ih => rw [List.foldl_cons, ih]; simp
  have hrange (N : ℕ) :
      List.range (N * 2) = (List.range N).flatMap fun k => [2 * k, 2 * k + 1] := by
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [Nat.succ_mul, List.range_succ, List.range_succ, ih, List.range_succ (n := N),
        List.flatMap_append, Nat.mul_comm N]
      simp
  have hbit (k : ℕ) (b : Bool) : (List.ofFn fun j : Fin (i + 1) => (2 * k + b.toNat).testBit j) =
      b :: List.ofFn fun j : Fin i => k.testBit j := by
    have h : (2 * k + b.toNat) / 2 = k := by
      have := b.toNat_lt
      omega
    rw [List.ofFn_succ]
    congr 1
    · cases b <;> simp [Nat.testBit_zero]
    · simp only [Fin.val_succ, Nat.testBit_add_one, h]
  rw [extend, hflat, List.nil_append, masks, masks, pow_succ, hrange, List.flatMap_map,
    List.map_flatMap]
  simp only [List.map_cons, List.map_nil]
  congr 1
  funext k
  rw [← hbit k false, ← hbit k true]
  rfl

private theorem foldl_extend (u i : ℕ) (c : ℕ × ℕ) :
    (List.replicate u true).foldl (fun s _ => (extend s.1, s.2)) (masks i, c) =
      (masks (i + u), c) := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [List.replicate_succ, List.foldl_cons, extend_masks, ih, Nat.add_right_comm, Nat.add_assoc]

/-! ### Reading the parameters and writing the blocks -/

open Cslib.Automata

-- The output of a transducer on a word, without the initial output.
private def out {Q A B : Type} (S : SequentialTransducer Q A B) (q : Q) (x : List A) : List B :=
  S.runOut q x ++ S.finalOut (S.runState q x)

private theorem out_cons {Q A B : Type} (S : SequentialTransducer Q A B) (q : Q) (a : A)
    (x : List A) : out S q (a :: x) = (S.step q a).2 ++ out S (S.step q a).1 x := by
  rw [out, out, SequentialTransducer.runOut_cons, SequentialTransducer.runState_cons,
    List.append_assoc]

-- The input word of the machine.
private abbrev inputWord (p : ℕ × ℕ × ℕ) : List (Bool ⊕ (Bool ⊕ Bool)) :=
  (encodingProd encodingNatBool (encodingProd encodingNatBool encodingNatBool)).encode p

-- Translate the input word into the bit string encoding; the state is the current component.
private def reader : SequentialTransducer (Fin 3) (Bool ⊕ (Bool ⊕ Bool)) Bool where
  step
    | 0, .inl b => (0, [true, b])
    | 0, .inr (.inl b) => (1, [false, true, b])
    | 0, .inr (.inr b) => (2, [false, false, b])
    | 1, .inr (.inl b) => (1, [true, b])
    | 1, .inr (.inr b) => (2, [false, b])
    | 2, .inr (.inr b) => (2, [b])
    | q, _ => (q, [])
  start := 0
  accept := Set.univ
  initOut := []
  finalOut
    | 0 => [false, false]
    | 1 => [false]
    | 2 => []

private theorem out_reader (p : ℕ × ℕ × ℕ) : out reader 0 (inputWord p) = bitEncode p := by
  obtain ⟨ℓ, n, a⟩ := p
  have h₂ (w : List Bool) : out reader 2 (w.map fun b => .inr (.inr b)) = w := by
    induction w with
    | nil => rfl
    | cons b w ih => rw [List.map_cons, out_cons]; exact congrArg (b :: ·) ih
  have h₁ (v w : List Bool) : out reader 1
      ((v.map fun b => .inr (.inl b)) ++ w.map fun b => .inr (.inr b)) = delimit v ++ w := by
    induction v with
    | nil =>
      cases w with
      | nil => rfl
      | cons b w => exact (out_cons ..).trans (congrArg ([false, b] ++ ·) (h₂ w))
    | cons b v ih => exact (out_cons ..).trans (congrArg ([true, b] ++ ·) ih)
  have h₀ (u v w : List Bool) : out reader 0
      (u.map .inl ++ ((v.map fun b => .inr (.inl b)) ++ w.map fun b => .inr (.inr b))) =
        delimit u ++ (delimit v ++ w) := by
    induction u with
    | nil =>
      rcases v with _ | ⟨b, v⟩
      · cases w with
        | nil => rfl
        | cons b w => exact (out_cons ..).trans (congrArg ([false, false, b] ++ ·) (h₂ w))
      · exact (out_cons ..).trans (congrArg ([false, true, b] ++ ·) (h₁ v w))
    | cons b u ih => exact (out_cons ..).trans (congrArg ([true, b] ++ ·) ih)
  refine Eq.trans ?_ (h₀ (encodeNat ℓ) (encodeNat n) (encodeNat a))
  simp [inputWord, encodingProd, encodingNatBool, Function.comp_def]

-- Translate the bit string encoding of a list of bit strings into the bracketed encoding. The state
-- records whether a new string starts and the position within the six-bit code of a bit.
private def writer : SequentialTransducer (Bool × Fin 6) Bool Γ' where
  step
    | (q, 0), true => ((false, 1), if q then [.bra] else [])
    | (q, 0), false => ((true, 0), if q then [.bra, .ket] else [.ket])
    | (_, 1), _ => ((false, 2), [])
    | (_, 2), _ => ((false, 3), [])
    | (_, 3), b => ((false, 4), [.bit b])
    | (_, 4), _ => ((false, 5), [])
    | (_, 5), _ => ((false, 0), [])
  start := (true, 0)
  accept := Set.univ
  initOut := []
  finalOut _ := []

private theorem out_writer (L : List (List Bool)) : out writer (true, 0) (bitEncode L) =
    L.flatMap fun m => .bra :: m.map .bit ++ [.ket] := by
  have h (m r : List Bool) (q : Bool) : out writer (q, 0) (delimit (bitEncode m) ++ r) =
      (if q then [.bra] else []) ++ m.map .bit ++ .ket :: out writer (true, 0) r := by
    induction m generalizing q with
    | nil => cases q <;> rfl
    | cons b m ih =>
      have h := ih false
      cases q <;>
        simpa [bitEncode_cons, bitEncode_bool, delimit, out_cons, writer] using h
  induction L with
  | nil => rfl
  | cons m L ih => rw [bitEncode_cons, h, ih]; simp

/-! ### The machine -/

-- The bits of `ℓ`, most significant first, a unary counter, a list of masks and the parameters
-- `n` and `a`.
private def init (p : ℕ × ℕ × ℕ) : List Bool × List Bool × List (List Bool) × ℕ × ℕ :=
  ((encodeNat p.1).reverse, [], masks 0, p.2)

private theorem polyInit : IsPolyTime init := by
  have h := foldl (fun q : Bool × List Bool => q.1 :: q.2) cons 3
    (fun b l => by simp only [len_bits, List.length_cons]; omega)
  have hrev : IsPolyTime (fun l : List Bool => l.reverse) :=
    of_eq ((comp2 polyId (const []) polyId).comp h) fun l => by
      simp only [Function.comp_apply]
      rw [List.foldl_flip_cons_eq_append', List.append_nil]
  exact pair ((fst.comp natBits).comp hrev) (pair (const []) (pair (const (masks 0)) snd))

private theorem len_masks (i : ℕ) : (bitEncode (masks i)).length = 2 ^ i * (6 * i + 1) := by
  have h (L : List (List Bool)) (hL : ∀ m ∈ L, m.length = i) :
      (bitEncode L).length = L.length * (6 * i + 1) := by
    induction L with
    | nil => simp [len_nil]
    | cons m L ih =>
      rw [len_cons, len_bits, hL m (by simp), ih fun m hm => hL m (by simp [hm]),
        List.length_cons, Nat.add_one_mul L.length]
      omega
  rw [h _ (by simp [masks])]
  simp [masks]

-- The size measure in which the machine runs in polynomial time.
private abbrev expSize (p : ℕ × ℕ × ℕ) : ℕ := 2 ^ (p.1 + p.2.1 + p.2.2)

private theorem size_add_le_expSize (p : ℕ × ℕ × ℕ) :
    p.1.size ≤ p.1 ∧ p.2.1.size ≤ p.2.1 ∧ p.2.2.size ≤ p.2.2 ∧
      p.1 + p.2.1 + p.2.2 + 1 ≤ expSize p :=
  have h (n : ℕ) : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  ⟨h _, h _, h _, Nat.lt_two_pow_self⟩

private theorem len_inputWord (p : ℕ × ℕ × ℕ) :
    (inputWord p).length ≤ Polynomial.X.eval (expSize p) := by
  have := size_add_le_expSize p
  simp only [inputWord, encodingProd, encodingNatBool, List.length_append, List.length_map,
    length_encodeNat, Polynomial.eval_X]
  omega

private theorem len_masks_params (i : ℕ) (c : ℕ × ℕ) : (bitEncode (masks i, c)).length =
    2 * (2 ^ i * (6 * i + 1)) + 2 * c.1.size + c.2.size + 2 := by
  obtain ⟨n, a⟩ := c
  simp only [len_pair, len_masks, length_bitEncode]
  omega

private theorem len_masks_params_le (p : ℕ × ℕ × ℕ) {i : ℕ} (hi : i ≤ p.1) :
    (bitEncode (masks i, p.2)).length ≤
      (Polynomial.C 14 * Polynomial.X ^ 2).eval (expSize p) := by
  have h₀ := size_add_le_expSize p
  have h₁ : 2 ^ i ≤ expSize p := Nat.pow_le_pow_right two_pos (by omega)
  have h₂ : 2 ^ i * (6 * i + 1) ≤ expSize p * (6 * expSize p) := Nat.mul_le_mul h₁ (by omega)
  have h₃ : expSize p ≤ expSize p ^ 2 := Nat.le_self_pow two_ne_zero _
  rw [show expSize p * (6 * expSize p) = 6 * expSize p ^ 2 by ring] at h₂
  rw [len_masks_params, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  omega

private theorem isPolyTimeIn_greedyDesign : IsPolyTimeIn expSize inputWord
    (fun p => encodeDesign p.1 (greedyDesign p.1 p.2.1 p.2.2)) := by
  -- Read the parameters.
  have h₁ : IsPolyTimeIn expSize inputWord (fun p => bitEncode (init p)) := by
    obtain ⟨T⟩ := reader.nonempty_computable (f := fun p : ℕ × ℕ × ℕ => p)
      fun p => ⟨trivial, out_reader p⟩
    obtain ⟨T'⟩ := polyInit
    exact .of_polyTime (tm2ComputableInPolyTime_comp T T') id Polynomial.X len_inputWord
  -- Write `ℓ` in unary.
  have h₂ := IsPolyTimeIn.foldl (m := expSize) polyCountStep (fun p => (encodeNat p.1).reverse)
    (fun p : ℕ × ℕ × ℕ => (List.replicate 0 true, masks 0, p.2)) (Polynomial.C 9 * Polynomial.X)
    (fun p => by
      have := size_add_le_expSize p
      rw [len_bits, List.length_reverse, length_encodeNat, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega)
    (fun p k => by
      have := size_add_le_expSize p
      have h := horner_take_le (encodeNat p.1).reverse k
      rw [horner_encodeNat] at h
      rw [foldl_countStep, len_pair, len_bits, len_masks_params, List.length_replicate,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  -- List the masks.
  have h₃ := IsPolyTimeIn.foldl (m := expSize)
    (g := fun q : Bool × List (List Bool) × ℕ × ℕ => (extend q.2.1, q.2.2))
    (pair ((snd.comp fst).comp polyExtend) (snd.comp snd)) (fun p => List.replicate p.1 true)
    (fun p : ℕ × ℕ × ℕ => (masks 0, p.2)) (Polynomial.C 14 * Polynomial.X ^ 2)
    (fun p => by
      have := size_add_le_expSize p
      have : expSize p ≤ expSize p ^ 2 := Nat.le_self_pow two_ne_zero _
      rw [len_bits, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      omega)
    (fun p k => by
      rw [List.take_replicate, foldl_extend, Nat.zero_add]
      exact len_masks_params_le p (min_le_right _ _))
  simp only [foldl_countStep, horner_encodeNat] at h₂
  simp only [foldl_extend, Nat.zero_add] at h₃
  -- Search the masks and write the blocks.
  have h₄ : IsPolyTimeIn expSize (fun p => bitEncode (masks p.1, p.2))
      (fun p => encodeDesign p.1 (greedyDesign p.1 p.2.1 p.2.2)) := by
    obtain ⟨T⟩ := writer.nonempty_computable (eα := bitEncode) (eβ := id)
      fun L => ⟨trivial, out_writer L⟩
    obtain ⟨T'⟩ := polySearch
    have h := IsPolyTimeIn.of_polyTime (m := expSize) (tm2ComputableInPolyTime_comp T' T)
      (fun p : ℕ × ℕ × ℕ => (masks p.1, p.2)) _ fun p => len_masks_params_le p le_rfl
    have e (p : ℕ × ℕ × ℕ) : encodeDesign p.1 (greedyDesign p.1 p.2.1 p.2.2) =
        (search (masks p.1, p.2)).flatMap fun m => .bra :: m.map Γ'.bit ++ [.ket] := by
      obtain ⟨ℓ, n, a⟩ := p
      rw [search_masks, List.flatMap_map]
      simp [encodeDesign, bits, List.map_ofFn, Function.comp_def]
    simp only [e]
    exact h
  exact ((h₁.comp h₂ _ len_inputWord).comp h₃ _ len_inputWord).comp h₄ _ len_inputWord

end Search

end Cslib.NisanWigdersonDesign

namespace Cslib.NisanWigdersonDesignWanted

open Cslib.NisanWigdersonDesign

/-- **Combinatorial designs for the Nisan–Wigderson generator.** For positive
integers `ℓ`, `n`, and `a` with `a < n` and `ℓ > 10 n² / a`, greedy search
constructs an `(ℓ, n, a)`-design of size exactly `⌊2^(a/10)⌋` in time `2^{O(ℓ)}`.
Division and exponentiation in this size formula are over the reals; the
executable search uses the integer tenth root of `2 ^ a`.

The family is indexed by its list positions, and `Fin ℓ` represents `{1, …, ℓ}`
by sending `i` to `i.val + 1`. The greedy search is the fixed mask enumeration
`Cslib.NisanWigdersonDesign.greedyDesign`, the design predicate is
`Cslib.NisanWigdersonDesign.IsDesign`, and the output is the encoding
`Cslib.NisanWigdersonDesign.encodeDesign`. One machine, with finite alphabets on all its stacks,
computes its bracketed characteristic-vector output on binary-encoded inputs.
Its actual execution steps are bounded by `C * 2 ^ (c * ℓ)`, with positive
constants `C` and `c` shared by all inputs. Mathlib's finite multi-stack
Turing machines provide the standard deterministic computation model.

Sources: N. Nisan and A. Wigderson, "Hardness vs randomness", Journal of
Computer and System Sciences 49(2):149–167, 1994; S. Arora and B. Barak,
Computational Complexity: A Modern Approach, web draft of September 28, 2006,
Section 17.2.2, Definition 17.17 and Lemmas 17.18–17.19; Cambridge University
Press, 2009. -/
theorem nisan_wigderson_design :
  ∃ M : Turing.TM2ComputableAux
      (Bool ⊕ (Bool ⊕ Bool)) Computability.Γ',
    (∀ k : M.tm.K, Finite (M.tm.Γ k)) ∧
    ∃ C c : ℕ, 0 < C ∧ 0 < c ∧
      ∀ (ℓ n a : ℕ) (_hℓ : 0 < ℓ) (_hn : 0 < n) (_ha : 0 < a)
        (_han : a < n) (_hbound : 10 * (n : ℝ) ^ 2 / (a : ℝ) < (ℓ : ℝ)),
        let S := greedyDesign ℓ n a
        IsDesign ℓ n a S ∧
        S.length = ⌊(2 : ℝ) ^ ((a : ℝ) / 10)⌋₊ ∧
        Nonempty (Turing.TM2OutputsInTime M.tm
          (((Computability.encodingProd Computability.encodingNatBool
            (Computability.encodingProd Computability.encodingNatBool
              Computability.encodingNatBool)).encode (ℓ, n, a)).map
                M.inputAlphabet.symm)
          (some ((encodeDesign ℓ S).map M.outputAlphabet.symm))
          (C * 2 ^ (c * ℓ))) := by
  obtain ⟨M, hfin, C, c, hC, hc, h⟩ := isPolyTimeIn_greedyDesign.exists_two_pow
  refine ⟨M, hfin, C, 3 * c, hC, by omega, fun ℓ n a _ _ ha han hb => ?_⟩
  have hb : 10 * n ^ 2 < ℓ * a := by
    rw [div_lt_iff₀ (by exact_mod_cast ha)] at hb
    exact_mod_cast hb
  have hnl := ten_mul_lt han hb
  refine ⟨isDesign_greedyDesign ℓ n a,
    (length_greedyDesign han hb).trans (floor_two_rpow a).symm, ?_⟩
  obtain ⟨r⟩ := h (ℓ, n, a)
  refine ⟨⟨r.toEvalsTo, r.steps_le_m.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos ?_))⟩⟩
  rw [mul_comm 3, mul_assoc]
  exact Nat.mul_le_mul_left c (by dsimp only; omega)

end Cslib.NisanWigdersonDesignWanted
