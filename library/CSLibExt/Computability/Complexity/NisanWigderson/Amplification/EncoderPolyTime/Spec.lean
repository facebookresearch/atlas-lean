/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.Encoder
public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.EncoderPolyTime.Arith
public import CSLibExt.Computability.Complexity.NisanWigderson.SeedList.Spec
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# The hardness-amplifying encoder on natural numbers

A reformulation of the encoder `Cslib.Complexity.NisanWigderson.Amplification.ampFun` in terms of
counted loops over natural numbers, the form that the realizers of
`CSLibExt.Computability.Complexity.NisanWigderson.Amplification.EncoderPolyTime.Arith` compute.
Inputs of $\ell$ bits are read as numbers below $2^\ell$, the greedy design as a list of bit masks,
its blocks through the positions of the true bits of a mask, and the field $\mathbb{Z}_p$ through
residues, the inverse of a nonzero residue $d$ being $d^{p-2}$ (Fermat). The main statement
`ampFun_eq` writes the encoder as the list of the values of `ampN` on $0, \dots, 2^{A(\ell+1)}-1$.
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.Amplification.EncoderSpec

open Cslib.Complexity.NisanWigderson Cslib.Complexity.NisanWigderson.Amplification
open Cslib.Complexity.NisanWigderson.Amplification.PolyKit Cslib.NisanWigdersonDesign
open Cslib.Complexity.Classes Finset

set_option autoImplicit false

/-! ### Inputs as numbers -/

/-- **Bits of a number.** The assignment of $\ell$ inputs given by the low binary digits of $X$. -/
def bitsOf (ℓ X : ℕ) : Bits ℓ := fun i => X.testBit i

private theorem bitsToNat_bitsOf {ℓ X : ℕ} (h : X < 2 ^ ℓ) :
    bitsToNat (List.ofFn (bitsOf ℓ X)) = X := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < ℓ
  · exact testBit_bitsToNat_ofFn _ ⟨i, hi⟩
  · have hle : 2 ^ ℓ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsToNat_ofFn_lt _) hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h hle)]

private theorem bitsOf_bitsToNat {ℓ : ℕ} (x : Bits ℓ) : bitsOf ℓ (bitsToNat (List.ofFn x)) = x :=
  funext fun i => testBit_bitsToNat_ofFn x i

private theorem sum_bits {M : Type} [AddCommMonoid M] (ℓ : ℕ) (F : Bits ℓ → M) :
    ∑ x : Bits ℓ, F x = ∑ X ∈ range (2 ^ ℓ), F (bitsOf ℓ X) := by
  symm
  refine Finset.sum_nbij' (fun X => bitsOf ℓ X) (fun x => bitsToNat (List.ofFn x)) ?_ ?_ ?_ ?_ ?_
  · intro X _; exact mem_univ _
  · intro x _; simpa using bitsToNat_ofFn_lt x
  · intro X hX; exact bitsToNat_bitsOf (by simpa using hX)
  · intro x _; exact bitsOf_bitsToNat x
  · intro X _; rfl

private theorem bitAt_bitsOf {ℓ X : ℕ} (h : X < 2 ^ ℓ) (i : ℕ) :
    bitAt (bitsOf ℓ X) i = X.testBit i := by
  unfold bitAt
  split
  · rfl
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))]

private theorem blockVal_eq_horner {N : ℕ} (x : Bits N) (start len : ℕ) :
    blockVal x start len = horner (fun b => bitAt x (start + b)) len := by
  rw [horner_eq, blockVal,
    Fin.sum_univ_eq_sum_range (fun b => if bitAt x (start + b) then 2 ^ b else 0) len]
  refine Finset.sum_congr rfl fun b _ => ?_
  split <;> simp

private theorem horner_lt (b : ℕ → Bool) (L : ℕ) : horner b L < 2 ^ L :=
  horner_partial_lt b L L le_rfl

/-- **Zero counts.** No $i < N$ satisfies $P$ exactly when the count of such $i$ is $0$. -/
theorem countB_eq_zero_iff (N : ℕ) (P : ℕ → Bool) : countB N P = 0 ↔ ∀ i < N, P i = false := by
  rw [countB_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

private theorem card_filter_fin {D : ℕ} (P : Fin D → Bool) (Q : ℕ → Bool)
    (h : ∀ i : Fin D, P i = Q i) :
    (Finset.univ.filter fun i => P i = true).card = countB D Q := by
  rw [countB_eq]
  have : (Finset.univ.filter fun i : Fin D => P i = true).map Fin.valEmbedding =
      (Finset.range D).filter fun i => Q i = true := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.isLt, by rw [← h]; exact hi⟩
    · rintro ⟨hx, hq⟩
      exact ⟨⟨x, hx⟩, by rw [h]; exact hq, rfl⟩
  rw [← this, Finset.card_map]

/-! ### The low-degree extension on residues -/

/-- **Inverse by Fermat.** $d^{p-2} \bmod p$. -/
def invN (p d : ℕ) : ℕ := PolyKit.natFold (fun _ acc => acc * d % p) (p - 2) 1

/-- **Lagrange basis on residues.** The residue of
$\prod_{b < 2^h, b \ne a} (z - b)(a - b)^{-1}$ modulo $p$. -/
def lagN (p h a z : ℕ) : ℕ :=
  PolyKit.natFold (fun b acc => if b = a then acc else
    acc * ((z + p - b) % p) % p * invN p ((a + p - b) % p) % p) (2 ^ h) 1

/-- **Block embedding of a number.** The number read from bits $ch, \dots, ch + h - 1$ of $X$. -/
def embN (h X c : ℕ) : ℕ := horner (fun b => X.testBit (c * h + b)) h

/-- **Product of the Lagrange factors.** -/
def prodN (p h m X : ℕ) (z : ℕ → ℕ) : ℕ :=
  PolyKit.natFold (fun c acc => acc * lagN p h (embN h X c) (z c) % p) m 1

/-- **Low-degree extension on residues.** The residue modulo $p$ of
$\sum_{X < 2^\ell,\ t_X} \prod_{c < m} L_{e(X)_c}(z_c)$. -/
def ldeN (p ℓ m h : ℕ) (t : List Bool) (z : ℕ → ℕ) : ℕ :=
  PolyKit.natFold (fun X acc => (acc + if t.getD X false then prodN p h m X z else 0) % p)
    (2 ^ ℓ) 0

section field

variable {p : ℕ} [hp : Fact p.Prime]

private theorem cast_invN (d : ℕ) : ((invN p d : ℕ) : ZMod p) = (d : ZMod p) ^ (p - 2) := by
  unfold invN
  generalize p - 2 = n
  induction n with
  | zero => simp
  | succ n ih => rw [natFold_succ, ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ]

private theorem pow_sub_two_eq_inv {a : ZMod p} (ha : a ≠ 0) : a ^ (p - 2) = a⁻¹ := by
  have h2 := hp.out.two_le
  have : a * a ^ (p - 2) = 1 := by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one ha
  exact (inv_eq_of_mul_eq_one_right this).symm

private theorem cast_sub_mod {z b : ℕ} (hb : b ≤ p) : (((z + p - b) % p : ℕ) : ZMod p) = z - b := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

private theorem cast_lagN {h a z : ℕ} (ha : a < 2 ^ h) (hph : 2 ^ h < p) :
    ((lagN p h a z : ℕ) : ZMod p) = lagBasis p h a (z : ZMod p) := by
  have key : ∀ N ≤ 2 ^ h, ((PolyKit.natFold (fun b acc => if b = a then acc else
      acc * ((z + p - b) % p) % p * invN p ((a + p - b) % p) % p) N 1 : ℕ) : ZMod p) =
      ∏ b ∈ range N, (if b = a then 1 else ((z : ZMod p) - b) * ((a : ZMod p) - b)⁻¹) := by
    intro N hN
    induction N with
    | zero => simp
    | succ N ih =>
      rw [natFold_succ, Finset.prod_range_succ, ← ih (by omega)]
      by_cases hNa : N = a
      · simp [hNa]
      · rw [ite_eq_right hNa, ite_eq_right hNa]
        have hne : ((a : ZMod p) - N) ≠ 0 := by
          rw [sub_ne_zero]
          intro e
          rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at e
          exact hNa e.symm
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, cast_sub_mod (by omega),
          cast_invN, cast_sub_mod (by omega), pow_sub_two_eq_inv hne, mul_assoc]
  rw [lagN, key _ le_rfl, Finset.prod_ite, Finset.prod_const_one, one_mul, lagBasis]
  congr 1
  ext b
  simp [and_comm]

private theorem cast_prodN {h m X : ℕ} (z : ℕ → ℕ) (hph : 2 ^ h < p) :
    ((prodN p h m X z : ℕ) : ZMod p) =
      ∏ c ∈ range m, lagBasis p h (embN h X c) (z c : ZMod p) := by
  unfold prodN
  induction m with
  | zero => simp
  | succ m ih =>
    rw [natFold_succ, ZMod.natCast_mod, Nat.cast_mul, ih, Finset.prod_range_succ,
      cast_lagN (a := embN h X m) (by unfold embN; exact horner_lt _ _) hph]

private theorem cast_ldeN {ℓ m h : ℕ} (t : List Bool) (z : ℕ → ℕ) (hph : 2 ^ h < p) :
    ((ldeN p ℓ m h t z : ℕ) : ZMod p) = ∑ X ∈ range (2 ^ ℓ),
      if t.getD X false then ∏ c ∈ range m, lagBasis p h (embN h X c) (z c : ZMod p) else 0 := by
  unfold ldeN
  generalize 2 ^ ℓ = N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [natFold_succ, ZMod.natCast_mod, Nat.cast_add, ih, Finset.sum_range_succ]
    congr 1
    split
    · exact cast_prodN z hph
    · simp

private theorem ldeN_lt {ℓ m h : ℕ} (t : List Bool) (z : ℕ → ℕ) : ldeN p ℓ m h t z < p := by
  unfold ldeN
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero ℓ (two_ne_zero : (2 : ℕ) ≠ 0))
  rw [hn, natFold_succ]
  exact Nat.mod_lt _ hp.out.pos

private theorem lde_eq_ldeN {ℓ m h : ℕ} (hph : 2 ^ h < p) (t : List Bool) (z : ℕ → ℕ) :
    lde p ℓ m h (fun x => t.getD (bitsToNat (List.ofFn x)) false)
      (fun c : Fin m => ((z c : ℕ) : ZMod p)) = (ldeN p ℓ m h t z : ZMod p) := by
  rw [lde, sum_bits, cast_ldeN t z hph]
  refine Finset.sum_congr rfl fun X hX => ?_
  have hX' : X < 2 ^ ℓ := by simpa using hX
  rw [bitsToNat_bitsOf hX']
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun c => lagBasis p h (embN h X c) (z c : ZMod p)) m]
  refine Finset.prod_congr rfl fun c _ => ?_
  congr 1
  rw [blockEmb, blockVal_eq_horner, embN]
  congr 1
  funext b
  exact bitAt_bitsOf hX' _

/-- **The mild-hardness function on residues.** -/
theorem mildFun_eq {ℓ m h K κ : ℕ} (hph : 2 ^ h < p) (t : List Bool) (y : Bits (m * K + κ)) :
    mildFun p ℓ m h K κ (fun x => t.getD (bitsToNat (List.ofFn x)) false) y =
      if (countB m fun c => decide (p ≤ blockVal y (c * K) K)) = 0 &&
          decide (blockVal y (m * K) κ < K) then
        (ldeN p ℓ m h t fun c => blockVal y (c * K) K).testBit (blockVal y (m * K) κ)
      else false := by
  unfold mildFun
  have hc : (∀ c : Fin m, blockVal y (c.val * K) K < p) ↔
      (countB m fun c => decide (p ≤ blockVal y (c * K) K)) = 0 := by
    rw [countB_eq_zero_iff]
    constructor
    · intro H c hc
      simpa using H ⟨c, hc⟩
    · intro H c
      simpa using H c.val c.isLt
  by_cases h1 : (∀ c : Fin m, blockVal y (c.val * K) K < p) ∧ blockVal y (m * K) κ < K
  · have h2 : ((countB m fun c => decide (p ≤ blockVal y (c * K) K)) = 0 &&
        decide (blockVal y (m * K) κ < K)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hc.mp h1.1, h1.2⟩
    rw [ite_eq_left h1, ite_eq_left h2, lde_eq_ldeN hph t (fun c => blockVal y (c * K) K),
      ZMod.val_natCast, Nat.mod_eq_of_lt (ldeN_lt _ _)]
  · have h2 : ((countB m fun c => decide (p ≤ blockVal y (c * K) K)) = 0 &&
        decide (blockVal y (m * K) κ < K)) = false := by
      rw [Bool.eq_false_iff]
      simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]
      exact fun h' => h1 ⟨hc.mpr h'.1, h'.2⟩
    rw [ite_eq_right h1, h2]
    rfl

end field

/-! ### The design on masks -/

/-- **Position of a true bit.** The position of the $q$-th true bit (from $0$) among the low $D$
bits of $M$, or $0$ when there are at most $q$ of them. -/
def selN (D M q : ℕ) : ℕ := ((List.range D).filter fun i => M.testBit i).getD q 0

/-- **Number of true bits** among the low $D$ bits of $M$. -/
def popN (D M : ℕ) : ℕ := countB D fun i => M.testBit i

/-- **Number of common true bits** among the low $D$ bits of $M$ and $T$. -/
def interN (D M T : ℕ) : ℕ := countB D fun i => M.testBit i && T.testBit i

/-- **Greedy step on masks.** -/
def greedyStep (D n a k : ℕ) (acc : List ℕ) : List ℕ :=
  if decide (popN D k = n) && acc.all (fun T => decide (interN D k T ≤ a)) then acc ++ [k]
  else acc

/-- **Accepted masks of the greedy design.** -/
def masksN (D n a : ℕ) : List ℕ := PolyKit.natFold (greedyStep D n a) (2 ^ D) []

private theorem card_eq_popN (D k : ℕ) : (blockFromMask D k).card = popN D k :=
  card_filter_fin _ _ fun _ => rfl

private theorem card_inter_eq_interN (D k T : ℕ) :
    (blockFromMask D k ∩ blockFromMask D T).card = interN D k T := by
  rw [SeedList.blockFromMask_inter]
  exact card_filter_fin _ _ fun _ => rfl

/-- **The greedy design on numeric masks.** The greedy design is the list of the blocks of the
first $\lfloor (2^a)^{1/10} \rfloor$ masks accepted by `masksN`. -/
theorem greedyDesign_eq_masks (D n a : ℕ) :
    greedyDesign D n a = ((masksN D n a).map (blockFromMask D)).take (Nat.nthRoot 10 (2 ^ a)) := by
  have e : masksN D n a = greedyMasks D n a id (popN D) (interN D) := by
    unfold masksN
    rw [natFold_eq_foldl]
    rfl
  rw [e]
  exact greedyDesign_eq_greedyMasks D n a id (blockFromMask D) (popN D) (interN D)
    (fun _ => rfl) (fun k => (card_eq_popN D k).symm)
    (fun k k' => (card_inter_eq_interN D k k').symm)

private theorem blockFromMask_zero (D : ℕ) : blockFromMask D 0 = ∅ := by
  ext i
  simp [blockFromMask]

private theorem take_getD {X : Type} (l : List X) (n j : ℕ) (d : X) (h : j < n) :
    (l.take n).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true]

private theorem map_val_filter_finRange (D : ℕ) (f : ℕ → Bool) :
    ((List.finRange D).filter fun i => f i.val).map Fin.val = (List.range D).filter f := by
  have hr : List.range D = (List.finRange D).map Fin.val :=
    List.ext_getElem (by simp) (fun i h1 h2 => by simp)
  rw [hr, List.filter_map]
  rfl

private theorem sort_blockFromMask_getD (D M q : ℕ) (d : Fin D) (hd : d.val = 0) :
    (((blockFromMask D M).sort (· ≤ ·)).getD q d).val = selN D M q := by
  rw [blockFromMask, SeedList.sort_filter_univ (fun i : Fin D => M.testBit i.val), selN,
    ← map_val_filter_finRange D (fun i => M.testBit i), ← hd, List.getD_map]

private theorem pCopies_le_nthRoot (c ℓ : ℕ) : pCopies c ℓ ≤ Nat.nthRoot 10 (2 ^ pInter c ℓ) := by
  rw [Nat.le_nthRoot_iff (by norm_num), pCopies, pKappa2, pInter, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem designMap_val (c ℓ : ℕ) (j : Fin (pCopies c ℓ)) (q : Fin (pN1 c ℓ)) :
    (designMap c ℓ j q).val =
      selN (pD1 c ℓ) ((masksN (pD1 c ℓ) (pN1 c ℓ) (pInter c ℓ)).getD j 0) q := by
  unfold designMap designList
  rw [greedyDesign_eq_masks, take_getD _ _ _ _ (lt_of_lt_of_le j.isLt (pCopies_le_nthRoot c ℓ)),
    ← blockFromMask_zero, List.getD_map]
  exact sort_blockFromMask_getD _ _ _ _ rfl

/-! ### The derandomized XOR on numbers -/

/-- **Bit of a block.** Bit $q$ of block $j$ of the derandomized XOR at the seed with binary digits
those of $i$. -/
def yN (c ℓ i j q : ℕ) : Bool :=
  Bool.xor (i.testBit (selN (pD1 c ℓ) ((masksN (pD1 c ℓ) (pN1 c ℓ) (pInter c ℓ)).getD j 0) q))
    (Bool.xor (i.testBit (pD1 c ℓ + (pN1 c ℓ + pKappa2 c ℓ + q)))
      (decide (countB (pKappa2 c ℓ)
        (fun s => i.testBit (pD1 c ℓ + (q + s)) && j.testBit s) % 2 = 1)))

private theorem dxorBlock_eq (c ℓ i : ℕ) (j : Fin (pCopies c ℓ)) (q : Fin (pN1 c ℓ)) :
    dxorBlock (designMap c ℓ)
      (fun r : Fin (pD1 c ℓ + ((pN1 c ℓ + pKappa2 c ℓ) + pN1 c ℓ)) => i.testBit r) j q =
        yN c ℓ i j q := by
  simp only [dxorBlock, seedDesign, seedKey, seedShift, hankel, yN, Fin.val_castAdd,
    Fin.val_natAdd, designMap_val]
  congr 2
  congr 2
  congr 1
  exact card_filter_fin _ _ fun s => rfl

/-- **Number read from a block.** The number with binary digits bits $s, \dots, s + L - 1$ of block
$j$, bits beyond the block reading as false. -/
def zN (c ℓ i j s L : ℕ) : ℕ :=
  horner (fun b => if s + b < pN1 c ℓ then yN c ℓ i j (s + b) else false) L

private theorem blockVal_dxorBlock (c ℓ i : ℕ) (j : Fin (pCopies c ℓ)) (s L : ℕ) :
    blockVal (dxorBlock (designMap c ℓ)
      (fun r : Fin (pD1 c ℓ + ((pN1 c ℓ + pKappa2 c ℓ) + pN1 c ℓ)) => i.testBit r) j) s L =
      zN c ℓ i j s L := by
  rw [blockVal_eq_horner, zN]
  congr 1
  funext b
  unfold bitAt
  split
  · rename_i hb
    exact dxorBlock_eq c ℓ i j ⟨s + b, hb⟩
  · rfl

/-- **Mild-hardness bit of a block, on numbers.** -/
def mildN (c ℓ : ℕ) (t : List Bool) (i j : ℕ) : Bool :=
  if (countB (pM c) fun c' => decide (pP c ℓ ≤ zN c ℓ i j (c' * pK c ℓ) (pK c ℓ))) = 0 &&
      decide (zN c ℓ i j (pM c * pK c ℓ) (pKappa c ℓ) < pK c ℓ) then
    (ldeN (pP c ℓ) ℓ (pM c) (pH c ℓ) t fun c' => zN c ℓ i j (c' * pK c ℓ) (pK c ℓ)).testBit
      (zN c ℓ i j (pM c * pK c ℓ) (pKappa c ℓ))
  else false

/-- **The amplified function on numbers.** The parity of the number of blocks $j < k$ whose
mild-hardness bit is true, at the seed with the binary digits of $i$. -/
def ampN (c ℓ : ℕ) (t : List Bool) (i : ℕ) : Bool :=
  decide (countB (pCopies c ℓ) (fun j => mildN c ℓ t i j) % 2 = 1)

/-- **The field size.** $p$ is a prime with $p \ge 2^{K-1} + 1$. -/
theorem pP_spec (c ℓ : ℕ) : 2 ^ (pK c ℓ - 1) + 1 ≤ pP c ℓ ∧ (pP c ℓ).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (2 ^ (pK c ℓ - 1) + 1))

private theorem two_pow_pH_lt_pP (c ℓ : ℕ) : 2 ^ pH c ℓ < pP c ℓ := by
  have h := (pP_spec c ℓ).1
  have : 2 ^ pH c ℓ ≤ 2 ^ (pK c ℓ - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by unfold pK; omega)
  omega

private theorem mildFun_eq_mildN (c ℓ : ℕ) (t : List Bool) (i j : ℕ)
    (y : Bits (pM c * pK c ℓ + pKappa c ℓ)) (hz : ∀ s L, blockVal y s L = zN c ℓ i j s L) :
    mildFun (pP c ℓ) ℓ (pM c) (pH c ℓ) (pK c ℓ) (pKappa c ℓ)
      (fun x => t.getD (bitsToNat (List.ofFn x)) false) y = mildN c ℓ t i j := by
  have : Fact (pP c ℓ).Prime := ⟨(pP_spec c ℓ).2⟩
  rw [mildFun_eq (two_pow_pH_lt_pP c ℓ), mildN]
  simp only [hz]

private theorem ampG_eq (c ℓ : ℕ) (t : List Bool) (i : ℕ) :
    ampG c ℓ (fun x => t.getD (bitsToNat (List.ofFn x)) false)
      (fun q : Fin (pN2 c ℓ) => i.testBit q) = ampN c ℓ t i := by
  unfold ampG dxorFun ampN
  congr 2
  congr 1
  refine card_filter_fin _ _ fun j => ?_
  exact mildFun_eq_mildN c ℓ t i j _ (blockVal_dxorBlock c ℓ i j)

private theorem ofFn_eq_map_range {X : Type} (N : ℕ) (g : ℕ → X) :
    List.ofFn (fun i : Fin N => g i) = (List.range N).map g := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp

/-- **The encoder on numbers.** The encoder lists the values of the amplified function on numbers
at $i = 0, 1, \dots, 2^{A(\ell+1)} - 1$, where $\ell = \lfloor \log_2 |t| \rfloor$. -/
theorem ampFun_eq (c : ℕ) (t : List Bool) :
    ampFun c t = (List.range (2 ^ (pA c * (Nat.log 2 t.length + 1)))).map
      (ampN c (Nat.log 2 t.length) t) := by
  unfold ampFun
  rw [← ofFn_eq_map_range]
  congr 1
  funext i
  exact ampG_eq c _ t i

end Cslib.Complexity.NisanWigderson.Amplification.EncoderSpec
