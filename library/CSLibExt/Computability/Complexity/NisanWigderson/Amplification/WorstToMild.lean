/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.CircuitKit
public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.LowDegree

/-!
# From worst-case hardness to mild average-case hardness

If a circuit agrees with the mild-hardness function of $f$ (one bit of the low-degree extension
$\hat f$ at a point of $\mathbb{Z}_p^m$) on all but a $\delta_1$ fraction of its inputs, then $f$
has a circuit that is correct everywhere and only polynomially larger (`worst_to_mild`).

## References

* [S. Vadhan, *Pseudorandomness* (§7.5.1, Theorem 7.42; §7.5.2, Lemmas 7.47 and 7.48; §7.9,
  p. 281)][vadhan2012pseudorandomness]
* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§17.5.4,
  Definition 17.22; §17.6, Theorem 17.24)][arora2007complexity]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.Amplification

open Cslib.Complexity.Classes Finset

set_option autoImplicit false

/-! ### Binary encodings of field points -/

/-- The number with the given binary digits, least significant first. -/
private def numBits {K : ℕ} (σ : Bits K) : ℕ := ∑ b : Fin K, if σ b then 2 ^ b.val else 0

private lemma sum_testBit_eq (len n : ℕ) (hn : n < 2 ^ len) :
    ∑ b : Fin len, (if n.testBit b.val then 2 ^ b.val else 0) = n := by
  induction len generalizing n with
  | zero => simp at hn; simp [hn]
  | succ len ih =>
    rw [Fin.sum_univ_succ]
    have h2 : n / 2 < 2 ^ len := by rw [pow_succ] at hn; omega
    have hs : ∑ b : Fin len, (if n.testBit (b.succ : Fin (len + 1)).val then
        2 ^ (b.succ : Fin (len + 1)).val else 0) = 2 * (n / 2) := by
      rw [← ih (n / 2) h2, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [Fin.val_succ, Nat.testBit_succ, pow_succ]
      split <;> ring
    rw [hs]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
      simp [Nat.testBit_zero, h] <;> omega

private lemma numBits_testBit {K n : ℕ} (hn : n < 2 ^ K) :
    numBits (fun b : Fin K => n.testBit b.val) = n :=
  sum_testBit_eq K n hn

/-- The input of the mild-hardness function for the point $z$ and the bit index $j$. -/
private def enc (m K κ p : ℕ) (z : Fin m → ZMod p) (j : ℕ) : Bits (m * K + κ) := fun pos =>
  if h : pos.val < m * K then
    (z ⟨pos.val / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (Nat.mul_comm m K))⟩).val.testBit
      (pos.val % K)
  else j.testBit (pos.val - m * K)

private lemma blockVal_enc_coord {m K κ p : ℕ} [NeZero p] (hp : p ≤ 2 ^ K) (z : Fin m → ZMod p)
    (j : ℕ) (c : Fin m) : blockVal (enc m K κ p z j) (c.val * K) K = (z c).val := by
  unfold blockVal
  refine (sum_congr rfl fun b _ => ?_).trans
    (sum_testBit_eq K (z c).val (lt_of_lt_of_le (ZMod.val_lt _) hp))
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  have hlt : c.val * K + b.val < m * K := by
    have := c.isLt; have := b.isLt; nlinarith
  have hdiv : (c.val * K + b.val) / K = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  have hmod : (c.val * K + b.val) % K = b.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  have hbit : bitAt (enc m K κ p z j) (c.val * K + b.val) = (z c).val.testBit b.val := by
    unfold bitAt enc
    rw [dite_eq_left (by omega), dite_eq_left hlt]
    simp only [hdiv, hmod]
  rw [hbit]

private lemma blockVal_enc_index {m K κ p : ℕ} (z : Fin m → ZMod p) {j : ℕ} (hj : j < 2 ^ κ) :
    blockVal (enc m K κ p z j) (m * K) κ = j := by
  unfold blockVal
  refine (sum_congr rfl fun b _ => ?_).trans (sum_testBit_eq κ j hj)
  have := b.isLt
  have hbit : bitAt (enc m K κ p z j) (m * K + b.val) = j.testBit b.val := by
    unfold bitAt enc
    rw [dite_eq_left (by omega), dite_eq_right (show ¬ (m * K + b.val < m * K) by omega)]
    simp
  rw [hbit]

private lemma mildFun_enc {p ℓ m h K κ : ℕ} [Fact p.Prime] (hp : p ≤ 2 ^ K) (hκ : K ≤ 2 ^ κ)
    (f : Bits ℓ → Bool) (z : Fin m → ZMod p) {j : ℕ} (hj : j < K) :
    mildFun p ℓ m h K κ f (enc m K κ p z j) = (lde p ℓ m h f z).val.testBit j := by
  have hcoord := blockVal_enc_coord (κ := κ) hp z j
  have hidx := blockVal_enc_index (K := K) (p := p) z (lt_of_lt_of_le hj hκ)
  unfold mildFun
  rw [ite_eq_left ⟨fun c => by rw [hcoord]; exact ZMod.val_lt _, by rw [hidx]; exact hj⟩]
  simp only [hcoord, hidx, ZMod.natCast_zmod_val]

private lemma enc_injective {m K κ p : ℕ} [NeZero p] (hp : p ≤ 2 ^ K) {z z' : Fin m → ZMod p}
    {j j' : ℕ} (hj : j < 2 ^ κ) (hj' : j' < 2 ^ κ) (h : enc m K κ p z j = enc m K κ p z' j') :
    z = z' ∧ j = j' := by
  refine ⟨funext fun c => ?_, ?_⟩
  · have h1 := blockVal_enc_coord (κ := κ) hp z j c
    have h2 := blockVal_enc_coord (κ := κ) hp z' j' c
    rw [h] at h1
    exact ZMod.val_injective _ (h1.symm.trans h2)
  · have h1 := blockVal_enc_index (K := K) z hj
    have h2 := blockVal_enc_index (K := K) z' hj'
    rw [h] at h1
    exact h1.symm.trans h2

/-! ### Counting bad directions -/

private lemma card_line_preimage {p m : ℕ} [Fact p.Prime] (e : Fin m → ZMod p) {t : ZMod p}
    (ht : t ≠ 0) (S : Finset (Fin m → ZMod p)) :
    (univ.filter fun v => e + t • v ∈ S).card = S.card := by
  refine Finset.card_nbij' (fun v => e + t • v) (fun w => t⁻¹ • (w - e)) ?_ ?_ ?_ ?_
  · intro v hv; simpa using hv
  · intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rw [smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]
    exact hw
  · intro v _
    simp only
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]
  · intro w _
    simp only
    rw [smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]

private lemma exists_good_trials {Ω X : Type*} [Fintype Ω] [Fintype X] [Nonempty X]
    [DecidableEq Ω] (ℓ : ℕ)
    (hX : Fintype.card X ≤ 2 ^ ℓ) (B : X → Finset Ω)
    (hB : ∀ x, 8 * (B x).card < Fintype.card Ω) :
    ∃ V : Fin (2 * ℓ + 1) → Ω, ∀ x, (univ.filter fun t => V t ∈ B x).card ≤ ℓ := by
  classical
  set P := Fintype.card Ω
  set R := 2 * ℓ + 1
  by_contra hcon
  push Not at hcon
  let bad (x : X) := univ.filter fun V : Fin R → Ω => ℓ + 1 ≤ (univ.filter fun t => V t ∈ B x).card
  have hcover : (univ : Finset (Fin R → Ω)) ⊆ univ.biUnion bad := by
    intro V _
    obtain ⟨x, hx⟩ := hcon V
    simp only [mem_biUnion, mem_univ, true_and, bad, mem_filter]
    exact ⟨x, hx⟩
  have hPR : P ^ R ≤ ∑ x, (bad x).card := by
    have := (card_le_card hcover).trans card_biUnion_le
    simpa [Fintype.card_fun] using this
  -- exponential moments
  have hmoment : ∀ x, (bad x).card * 4 ^ (ℓ + 1) ≤ (P + 3 * (B x).card) ^ R := by
    intro x
    calc (bad x).card * 4 ^ (ℓ + 1) = ∑ _V ∈ bad x, 4 ^ (ℓ + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ V ∈ bad x, 4 ^ (univ.filter fun t => V t ∈ B x).card :=
          sum_le_sum fun V hV => Nat.pow_le_pow_right (by norm_num) (mem_filter.mp hV).2
      _ ≤ ∑ V : Fin R → Ω, 4 ^ (univ.filter fun t => V t ∈ B x).card :=
          sum_le_sum_of_subset (subset_univ _)
      _ = ∑ V : Fin R → Ω, ∏ t, (if V t ∈ B x then 4 else 1) := by
          refine sum_congr rfl fun V _ => ?_
          rw [prod_ite, prod_const_one, mul_one, prod_const]
      _ = ∏ _t : Fin R, ∑ v : Ω, (if v ∈ B x then 4 else 1) := by
          rw [prod_univ_sum]; simp
      _ = (P + 3 * (B x).card) ^ R := by
          rw [prod_const, card_univ, Fintype.card_fin]
          congr 1
          rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
          have := card_filter_add_card_filter_not (s := (univ : Finset Ω)) (fun v => v ∈ B x)
          rw [card_univ] at this
          have hf : (univ.filter fun v => v ∈ B x) = B x := by ext; simp
          rw [hf] at this ⊢
          omega
  have hstep : ∀ x, 8 ^ R * (P + 3 * (B x).card) ^ R ≤ (11 * P) ^ R := by
    intro x
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := hB x; omega) R
  have hsum : 8 ^ R * (P ^ R * 4 ^ (ℓ + 1)) ≤ 2 ^ ℓ * (11 * P) ^ R := by
    calc 8 ^ R * (P ^ R * 4 ^ (ℓ + 1)) ≤ 8 ^ R * ∑ x, (bad x).card * 4 ^ (ℓ + 1) := by
          rw [← sum_mul]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hPR)
      _ ≤ ∑ x : X, (11 * P) ^ R := by
          rw [mul_sum]
          exact sum_le_sum fun x _ =>
            (Nat.mul_le_mul_left _ (hmoment x)).trans (hstep x)
      _ = Fintype.card X * (11 * P) ^ R := by rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ 2 ^ ℓ * (11 * P) ^ R := Nat.mul_le_mul_right _ hX
  have hPpos : 0 < P := by have := hB (Classical.arbitrary X); omega
  have hnum : 2 ^ ℓ * 11 ^ R < 8 ^ R * 4 ^ (ℓ + 1) := by
    have h1 : (2 : ℕ) ^ ℓ * 121 ^ ℓ ≤ 256 ^ ℓ := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) ℓ
    have e1 : (11 : ℕ) ^ R = 11 * 121 ^ ℓ := by
      simp only [R]; rw [show (121 : ℕ) = 11 ^ 2 by norm_num, ← pow_mul]; ring
    have e2 : (8 : ℕ) ^ R * 4 ^ (ℓ + 1) = 32 * 256 ^ ℓ := by
      simp only [R]
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, show (4 : ℕ) = 2 ^ 2 by norm_num,
        show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]
      ring
    rw [e1, e2]
    have : 0 < 256 ^ ℓ := by positivity
    nlinarith
  have hpow : 0 < P ^ R := by positivity
  rw [mul_pow] at hsum
  have : 8 ^ R * 4 ^ (ℓ + 1) * P ^ R ≤ 2 ^ ℓ * 11 ^ R * P ^ R := by
    calc 8 ^ R * 4 ^ (ℓ + 1) * P ^ R = 8 ^ R * (P ^ R * 4 ^ (ℓ + 1)) := by ring
      _ ≤ 2 ^ ℓ * (11 ^ R * P ^ R) := hsum
      _ = 2 ^ ℓ * 11 ^ R * P ^ R := by ring
  have := Nat.le_of_mul_le_mul_right this hpow
  omega

/-! ### One trial: a line through the embedded point -/

private def emb (p ℓ m h : ℕ) (x : Bits ℓ) : Fin m → ZMod p :=
  fun c => (blockEmb ℓ m h x c : ZMod p)

private def tpt (p d : ℕ) (i : Fin (d + 1)) : ZMod p := (((i : ℕ) + 1 : ℕ) : ZMod p)

/-- The number read by `K` copies of `C₁` at the point `z`. -/
private def ynum {m K κ : ℕ} (p : ℕ) (C₁ : List (ACGate (m * K + κ))) (z : Fin m → ZMod p) : ℕ :=
  numBits (fun j : Fin K => output C₁ (enc m K κ p z j))

/-- The Lagrange combination of the first `i'` values read on the line. -/
private def accVal {m K κ : ℕ} (p ℓ h d : ℕ) (C₁ : List (ACGate (m * K + κ))) (x : Bits ℓ)
    (v : Fin m → ZMod p) (i' : ℕ) : ZMod p :=
  ∑ i : Fin (d + 1), if i.val < i' then
    lagCoeff p d i * (ynum p C₁ (emb p ℓ m h x + tpt p d i • v) : ZMod p) else 0

private lemma tpt_ne_zero {p d : ℕ} [Fact p.Prime] (hd : d + 1 < p) (i : Fin (d + 1)) :
    tpt p d i ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [tpt, ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- When no query of the trial hits an error, the trial computes `f`. -/
private lemma trial_correct {p ℓ m h K κ : ℕ} [Fact p.Prime] (hℓ : ℓ ≤ m * h) (h2h : 2 ^ h ≤ p)
    (hd : m * (2 ^ h - 1) + 1 < p) (hp : p ≤ 2 ^ K) (hκ : K ≤ 2 ^ κ) (f : Bits ℓ → Bool)
    (C₁ : List (ACGate (m * K + κ))) (x : Bits ℓ) (v : Fin m → ZMod p)
    (hok : ∀ (i : Fin (m * (2 ^ h - 1) + 1)) (j : Fin K),
      output C₁ (enc m K κ p (emb p ℓ m h x + tpt p _ i • v) j) =
        mildFun p ℓ m h K κ f (enc m K κ p (emb p ℓ m h x + tpt p _ i • v) j)) :
    decide (accVal p ℓ h (m * (2 ^ h - 1)) C₁ x v (m * (2 ^ h - 1) + 1) = 1) = f x := by
  set d := m * (2 ^ h - 1)
  have hread : ∀ i : Fin (d + 1), (ynum p C₁ (emb p ℓ m h x + tpt p d i • v) : ZMod p) =
      lde p ℓ m h f (emb p ℓ m h x + tpt p d i • v) := by
    intro i
    unfold ynum
    have : (fun j : Fin K => output C₁ (enc m K κ p (emb p ℓ m h x + tpt p d i • v) j)) =
        fun j : Fin K => (lde p ℓ m h f (emb p ℓ m h x + tpt p d i • v)).val.testBit j := by
      funext j; rw [hok i j, mildFun_enc hp hκ f _ j.isLt]
    rw [this, numBits_testBit (lt_of_lt_of_le (ZMod.val_lt _) hp), ZMod.natCast_zmod_val]
  obtain ⟨Q, hQdeg, hQ⟩ := exists_poly_lde_line (h := h) f (emb p ℓ m h x) v
  have hsum : accVal p ℓ h d C₁ x v (d + 1) = Q.eval 0 := by
    rw [eval_zero_eq_sum_lagCoeff hd Q hQdeg]
    unfold accVal
    refine sum_congr rfl fun i _ => ?_
    rw [ite_eq_left i.isLt, hread i, hQ]
    rfl
  have h0 : Q.eval 0 = if f x then 1 else 0 := by
    rw [hQ, zero_smul, add_zero]
    exact lde_blockEmb hℓ h2h f x
  rw [hsum, h0]
  cases f x <;> simp

private lemma accVal_zero {m K κ : ℕ} (p ℓ h d : ℕ) (C₁ : List (ACGate (m * K + κ)))
    (x : Bits ℓ) (v : Fin m → ZMod p) : accVal p ℓ h d C₁ x v 0 = 0 := by
  simp [accVal]

private lemma accVal_succ {m K κ : ℕ} (p ℓ h d : ℕ) (C₁ : List (ACGate (m * K + κ)))
    (x : Bits ℓ) (v : Fin m → ZMod p) (i : ℕ) (hi : i < d + 1) :
    accVal p ℓ h d C₁ x v (i + 1) = accVal p ℓ h d C₁ x v i +
      lagCoeff p d ⟨i, hi⟩ * (ynum p C₁ (emb p ℓ m h x + tpt p d ⟨i, hi⟩ • v) : ZMod p) := by
  unfold accVal
  have hsingle : lagCoeff p d ⟨i, hi⟩ * (ynum p C₁ (emb p ℓ m h x + tpt p d ⟨i, hi⟩ • v) : ZMod p) =
      ∑ j : Fin (d + 1), if j = ⟨i, hi⟩ then
        lagCoeff p d j * (ynum p C₁ (emb p ℓ m h x + tpt p d j • v) : ZMod p) else 0 := by
    rw [sum_ite_eq']; simp
  rw [hsingle, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hj : j = ⟨i, hi⟩ ↔ j.val = i := Fin.ext_iff
  by_cases h1 : j.val < i
  · have h2 : j.val < i + 1 := by omega
    have h3 : ¬ j.val = i := by omega
    simp [h1, h2, hj, h3]
  · by_cases h3 : j.val = i
    · have h2 : j.val < i + 1 := by omega
      simp [hj, h3]
    · have h2 : ¬ j.val < i + 1 := by omega
      simp [h1, h2, hj, h3]

/-- The circuit of one trial: from input wires and constants, the bit of the trial with
direction `v`. -/
private lemma ext_trial {ℓ m h K κ p : ℕ} [Fact p.Prime] (hp : p ≤ 2 ^ K) (hK : 0 < K)
    (C₁ : List (ACGate (m * K + κ))) (hC₁ : IsCircuit C₁) (hne : C₁ ≠ [])
    (v : Fin m → ZMod p) (Q : List (ACGate ℓ))
    (hin : ∀ i, HasWire Q (fun x => x i)) (hc : ∀ b, HasWire Q (fun _ => b)) :
    Ext Q ((m * (2 ^ h - 1) + 1) * (m * K) * lookupCost h +
      (m * (2 ^ h - 1) + 1) * K * C₁.length +
      (m * (2 ^ h - 1) + 1) * (K * lookupCost (2 * K)) + lookupCost K)
      (fun R => HasWire R (fun x => decide
        (accVal p ℓ h (m * (2 ^ h - 1)) C₁ x v (m * (2 ^ h - 1) + 1) = 1))) := by
  classical
  set d := m * (2 ^ h - 1)
  have hbit : ∀ Q', Q <+: Q' → ∀ n, HasWire Q' (fun x : Bits ℓ => bitAt x n) := by
    intro Q' hQQ n
    by_cases hn : n < ℓ
    · have : (fun x : Bits ℓ => bitAt x n) = fun x => x ⟨n, hn⟩ := by
        funext x; simp [bitAt, hn]
      rw [this]; exact (hin _).mono hQQ
    · have : (fun x : Bits ℓ => bitAt x n) = fun _ => false := by
        funext x; simp [bitAt, hn]
      rw [this]; exact (hc _).mono hQQ
  -- the bits of the query points
  let pb (icb : Fin (d + 1) × Fin m × Fin K) (x : Bits ℓ) : Bool :=
    ((emb p ℓ m h x + tpt p d icb.1 • v) icb.2.1).val.testBit icb.2.2
  let L1 := (univ : Finset (Fin (d + 1) × Fin m × Fin K)).toList
  have hL1 : L1.length = (d + 1) * (m * K) := by
    simp [L1, Fintype.card_prod]
  have h1 := ext_each (P := Q) L1 (lookupCost h) (g := pb) (fun R hQR icb _ => by
    have hl := ext_lookup (P := R) (w := fun b' : Fin h => fun x : Bits ℓ =>
        bitAt x (icb.2.1.val * h + b'.val)) (fun b' => hbit R hQR _)
      (fun σ => (((numBits σ : ℕ) : ZMod p) + tpt p d icb.1 * v icb.2.1).val.testBit icb.2.2)
    refine hl.weaken le_rfl (fun _ _ hT => ?_)
    convert hT using 2 with x
    simp only [pb, emb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rfl)
  -- the values read by the copies of `C₁`
  let L2 := (univ : Finset (Fin (d + 1) × Fin K)).toList
  have hL2 : L2.length = (d + 1) * K := by simp [L2, Fintype.card_prod]
  let yb (ij : Fin (d + 1) × Fin K) (x : Bits ℓ) : Bool :=
    output C₁ (enc m K κ p (emb p ℓ m h x + tpt p d ij.1 • v) ij.2)
  have h2 : Ext Q ((d + 1) * (m * K) * lookupCost h + (d + 1) * K * C₁.length)
      (fun R => ∀ ij, HasWire R (yb ij)) := by
    rw [← hL1, ← hL2]
    refine h1.bind fun R hQR hR => ?_
    have he := ext_each (P := R) L2 C₁.length (g := yb) (fun R' hRR ij _ => by
      have hw : ∀ pos : Fin (m * K + κ), HasWire R'
          (fun x => enc m K κ p (emb p ℓ m h x + tpt p d ij.1 • v) ij.2 pos) := by
        intro pos
        by_cases hpos : pos.val < m * K
        · have hc' : pos.val / K < m :=
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hpos (Nat.mul_comm m K))
          have : (fun x => enc m K κ p (emb p ℓ m h x + tpt p d ij.1 • v) ij.2 pos) =
              pb (ij.1, ⟨pos.val / K, hc'⟩, ⟨pos.val % K, Nat.mod_lt _ hK⟩) := by
            funext x; simp [enc, hpos, pb]
          rw [this]
          exact (hR _ (by simp [L1])).mono hRR
        · have : (fun x => enc m K κ p (emb p ℓ m h x + tpt p d ij.1 • v) ij.2 pos) =
              fun _ => (ij.2 : ℕ).testBit (pos.val - m * K) := by
            funext x; simp [enc, hpos]
          rw [this]
          exact (hc _).mono (hQR.trans hRR)
      exact ext_subst C₁ hC₁ hne hw)
    refine he.weaken le_rfl (fun R' _ hR' ij => hR' ij (by simp [L2]))
  -- the accumulator
  let ab (i' : ℕ) (b : Fin K) (x : Bits ℓ) : Bool := (accVal p ℓ h d C₁ x v i').val.testBit b
  have hacc : ∀ i', i' ≤ d + 1 → ∀ R, Q <+: R → (∀ ij, HasWire R (yb ij)) →
      Ext R (i' * (K * lookupCost (2 * K))) (fun R' => ∀ b, HasWire R' (ab i' b)) := by
    intro i'
    induction i' with
    | zero =>
      intro _ R hQR _
      refine (Ext.rfl' (fun b => ?_)).weaken (by simp) (fun _ _ h => h)
      have : ab 0 b = fun _ => false := by funext x; simp [ab, accVal_zero]
      rw [this]; exact (hc _).mono hQR
    | succ i' ih =>
      intro hi R hQR hy
      refine ((ih (by omega) R hQR hy).bind (d := K * lookupCost (2 * K))
        fun R1 hR1 habits => ?_).weaken (le_of_eq (by ring)) (fun _ _ h => h)
      have hstep := ext_each (P := R1) (List.finRange K) (lookupCost (2 * K))
        (g := ab (i' + 1)) (fun R2 hR12 b _ => by
          have hl := ext_lookup (P := R2) (b := K + K)
            (w := fun q x => if hq : q.val < K then ab i' ⟨q.val, hq⟩ x
              else yb (⟨i', by omega⟩, ⟨q.val - K, by omega⟩) x)
            (fun q => by
              by_cases hq : q.val < K
              · simpa [hq] using (habits ⟨q.val, hq⟩).mono hR12
              · simpa [hq] using ((hy _).mono hR1).mono hR12)
            (fun σ => ((((numBits (fun b' : Fin K => σ ⟨b'.val, by omega⟩) : ℕ) : ZMod p) +
              lagCoeff p d ⟨i', by omega⟩ *
                ((numBits (fun j : Fin K => σ ⟨K + j.val, by omega⟩) : ℕ) : ZMod p)).val.testBit b))
          refine hl.weaken (by rw [two_mul]) (fun _ _ hT => ?_)
          convert hT using 2 with x
          have e1 : (fun b' : Fin K => (if hq : b'.val < K then ab i' ⟨b'.val, hq⟩ x
              else yb (⟨i', by omega⟩, ⟨b'.val - K, by omega⟩) x)) = fun b' => ab i' b' x := by
            funext b'; simp [b'.isLt]
          have e2 : (fun j : Fin K => (if hq : K + j.val < K then ab i' ⟨K + j.val, hq⟩ x
              else yb (⟨i', by omega⟩, ⟨K + j.val - K, by omega⟩) x)) =
              fun j => yb (⟨i', by omega⟩, j) x := by
            funext j
            have : ¬ (K + j.val < K) := by omega
            simp only [this, dite_false, Nat.add_sub_cancel_left]
          simp only [] at e1 e2 ⊢
          rw [e1, e2]
          simp only [ab]
          rw [numBits_testBit (lt_of_lt_of_le (ZMod.val_lt _) hp), ZMod.natCast_zmod_val,
            accVal_succ p ℓ h d C₁ x v i' (by omega)]
          rfl)
      refine hstep.weaken (by simp) (fun _ _ h b => h b (List.mem_finRange b))
  -- assemble
  refine (h2.bind (d := (d + 1) * (K * lookupCost (2 * K)) + lookupCost K)
    fun R hQR hy => ?_).weaken (le_of_eq (by ring)) (fun _ _ h => h)
  refine ((hacc (d + 1) le_rfl R hQR hy).bind (d := lookupCost K) fun R' _ hR' => ?_).weaken
    le_rfl (fun _ _ h => h)
  have hl := ext_lookup (P := R') (w := ab (d + 1)) hR'
    (fun σ => decide (((numBits σ : ℕ) : ZMod p) = 1))
  refine hl.weaken le_rfl (fun _ _ hT => ?_)
  convert hT using 2 with x
  simp only [ab]
  rw [numBits_testBit (lt_of_lt_of_le (ZMod.val_lt _) hp), ZMod.natCast_zmod_val]

/-- **Worst-case to mild hardness.** Let $p$ be a prime, $m > 0$, $\ell \le mh$,
$d = m(2^h - 1)$ with $d + 2 \le p$, $2^{K-1} < p \le 2^K$ and $K \le 2^\kappa \le 2K$. If a
well-formed mod-free circuit $C_1$ on $mK + \kappa$ inputs agrees with the mild-hardness function
of $f$ on more than a $1 - \delta_1$ fraction of its inputs, where
$\delta_1 = 1/(2^{m+4} K (d + 1))$, then some well-formed mod-free circuit on $\ell$ inputs
computes $f$ and has at most $\mathrm{wtm}(\ell, m, h, K, |C_1|)$ gates. -/
theorem worst_to_mild (ℓ m h K p κ : ℕ) [Fact p.Prime] (hm : 0 < m) (hℓ : ℓ ≤ m * h)
    (hdp : m * (2 ^ h - 1) + 2 ≤ p) (hpK : 2 ^ (K - 1) < p) (hpK' : p ≤ 2 ^ K)
    (hκ : K ≤ 2 ^ κ) (hκ' : 2 ^ κ ≤ 2 * K) (f : Bits ℓ → Bool)
    (C₁ : List (ACGate (m * K + κ))) (hC₁ : IsCircuit C₁)
    (hagree : (1 - mildDelta m h K) * 2 ^ (m * K + κ) <
      (agreeCount C₁ (mildFun p ℓ m h K κ f) : ℚ)) :
    ∃ C : List (ACGate ℓ), IsCircuit C ∧ Computes C f ∧ C.length ≤ wtmSize ℓ m h K C₁.length := by
  -- On a random line through the embedded point, the `d + 1` query points are uniform, so `C₁`
  -- reads `f̂` correctly at all of them except with probability `1/8`, and Lagrange interpolation
  -- recovers `f`; the majority of `2ℓ + 1` independent lines is correct on every input for a
  -- suitable fixed choice of lines.
  classical
  set d := m * (2 ^ h - 1) with hd
  have h1h : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have h2h : 2 ^ h ≤ p := by
    have : 2 ^ h - 1 ≤ m * (2 ^ h - 1) := Nat.le_mul_of_pos_left _ hm
    omega
  have hdp' : d + 1 < p := by omega
  have hK1 : 1 ≤ K := by have := Nat.one_le_two_pow (n := κ); omega
  set g₁ := mildFun p ℓ m h K κ f with hg₁
  set δ := mildDelta m h K with hδ
  have hdq : ((d : ℕ) : ℚ) = (m : ℚ) * (2 ^ h - 1) := by
    rw [hd]; push_cast [Nat.cast_sub h1h]; ring
  have hδeq : δ = 1 / (2 ^ (m + 4) * K * ((d : ℚ) + 1)) := by rw [hδ, mildDelta, hdq]
  have hden : (0 : ℚ) < 2 ^ (m + 4) * K * ((d : ℚ) + 1) := by
    have : (1 : ℚ) ≤ K := by exact_mod_cast hK1
    positivity
  have hδpos : 0 < δ := by rw [hδeq]; positivity
  have hδle : δ ≤ 1 := by
    rw [hδeq, div_le_one hden]
    have h1 : (1 : ℚ) ≤ 2 ^ (m + 4) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ K := by exact_mod_cast hK1
    have h3 : (1 : ℚ) ≤ (d : ℚ) + 1 := by have := Nat.cast_nonneg (α := ℚ) d; linarith
    calc (1 : ℚ) = 1 * 1 * 1 := by ring
      _ ≤ 2 ^ (m + 4) * K * ((d : ℚ) + 1) := by gcongr
  have hn2 : (0 : ℚ) < 2 ^ (m * K + κ) := by positivity
  -- the circuit is not empty
  have hne : C₁ ≠ [] := by
    rintro rfl
    have h0 : agreeCount ([] : List (ACGate (m * K + κ))) g₁ = 0 := by
      simp [agreeCount, circuitEval]
    rw [h0] at hagree
    push_cast at hagree
    have : (0 : ℚ) ≤ (1 - δ) * 2 ^ (m * K + κ) := mul_nonneg (by linarith) hn2.le
    linarith
  -- errors of `C₁`
  set Err := univ.filter fun y : Bits (m * K + κ) => ¬ (output C₁ y = g₁ y) with hErrdef
  have hErr : (Err.card : ℚ) < δ * 2 ^ (m * K + κ) := by
    have h1 := agreeCount_eq_of_ne_nil hne g₁
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Bits (m * K + κ))))
      (fun y => output C₁ y = g₁ y)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
    rw [h1] at hagree
    have h3 : ((univ.filter fun y => output C₁ y = g₁ y).card : ℚ) + Err.card =
        2 ^ (m * K + κ) := by exact_mod_cast h2
    linarith
  -- bad points for each bit index
  let Bad (j : Fin K) : Finset (Fin m → ZMod p) :=
    univ.filter fun z => ¬ (output C₁ (enc m K κ p z j) = g₁ (enc m K κ p z j))
  have hBad : ∑ j, (Bad j).card ≤ Err.card := by
    let S := univ.filter fun jz : Fin K × (Fin m → ZMod p) => jz.2 ∈ Bad jz.1
    have hS : S.card = ∑ j, (Bad j).card := by
      rw [card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [← card_filter]
      congr 1; ext z; simp
    rw [← hS]
    refine card_le_card_of_injOn (fun jz => enc m K κ p jz.2 jz.1) ?_ ?_
    · intro jz hjz
      simp only [S, Bad, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hjz
      simp only [hErrdef, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact hjz
    · intro jz _ jz' _ heq
      obtain ⟨hz, hj⟩ := enc_injective (κ := κ) hpK' (lt_of_lt_of_le jz.1.isLt hκ)
        (lt_of_lt_of_le jz'.1.isLt hκ) heq
      exact Prod.ext (Fin.ext hj) hz
  -- bad directions for each input
  let Bx (x : Bits ℓ) : Finset (Fin m → ZMod p) := univ.filter fun v =>
    ∃ i : Fin (d + 1), ∃ j : Fin K, emb p ℓ m h x + tpt p d i • v ∈ Bad j
  have hBx : ∀ x, (Bx x).card ≤ (d + 1) * ∑ j, (Bad j).card := by
    intro x
    calc (Bx x).card ≤ (univ.biUnion fun ij : Fin (d + 1) × Fin K =>
          univ.filter fun v => emb p ℓ m h x + tpt p d ij.1 • v ∈ Bad ij.2).card := by
          apply card_le_card
          intro v hv
          simp only [Bx, mem_filter, mem_univ, true_and] at hv
          obtain ⟨i, j, hij⟩ := hv
          simp only [mem_biUnion, mem_univ, true_and, mem_filter]
          exact ⟨(i, j), hij⟩
      _ ≤ ∑ ij : Fin (d + 1) × Fin K,
          (univ.filter fun v => emb p ℓ m h x + tpt p d ij.1 • v ∈ Bad ij.2).card :=
          card_biUnion_le
      _ = ∑ ij : Fin (d + 1) × Fin K, (Bad ij.2).card :=
          sum_congr rfl fun ij _ => card_line_preimage _ (tpt_ne_zero hdp' ij.1) _
      _ = (d + 1) * ∑ j, (Bad j).card := by
          rw [Fintype.sum_prod_type]
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hcardΩ : Fintype.card (Fin m → ZMod p) = p ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h8 : ∀ x, 8 * (Bx x).card < Fintype.card (Fin m → ZMod p) := by
    intro x
    rw [hcardΩ]
    have hB1 : ((Bx x).card : ℚ) ≤ ((d : ℚ) + 1) * Err.card := by
      have := (hBx x).trans (Nat.mul_le_mul_left _ hBad)
      exact_mod_cast this
    have h2K : (2 : ℚ) ^ K ≤ 2 * p := by
      have : 2 ^ K = 2 * 2 ^ (K - 1) := by
        rw [← pow_succ']; congr 1; omega
      have : 2 ^ K ≤ 2 * p := by omega
      exact_mod_cast this
    have hκq : (2 : ℚ) ^ κ ≤ 2 * K := by exact_mod_cast hκ'
    have hpow : (2 : ℚ) ^ (m * K + κ) ≤ 2 ^ m * (p : ℚ) ^ m * (2 * K) := by
      rw [pow_add, pow_mul', ← mul_pow]
      gcongr
    have hkey : 8 * (((d : ℚ) + 1) * (δ * 2 ^ (m * K + κ))) ≤ (p : ℚ) ^ m := by
      have hdd : (0 : ℚ) ≤ (d : ℚ) + 1 := by positivity
      calc 8 * (((d : ℚ) + 1) * (δ * 2 ^ (m * K + κ)))
          ≤ 8 * (((d : ℚ) + 1) * (δ * (2 ^ m * (p : ℚ) ^ m * (2 * K)))) := by gcongr
        _ = (δ * (2 ^ (m + 4) * K * ((d : ℚ) + 1))) * (p : ℚ) ^ m := by ring
        _ = (p : ℚ) ^ m := by rw [hδeq, one_div_mul_cancel hden.ne', one_mul]
    have hlt : (8 * (Bx x).card : ℚ) < (p : ℚ) ^ m := by
      have hdd : (0 : ℚ) < (d : ℚ) + 1 := by positivity
      calc (8 * (Bx x).card : ℚ) ≤ 8 * (((d : ℚ) + 1) * Err.card) := by linarith
        _ < 8 * (((d : ℚ) + 1) * (δ * 2 ^ (m * K + κ))) := by gcongr
        _ ≤ (p : ℚ) ^ m := hkey
    exact_mod_cast hlt
  -- good directions for every input
  obtain ⟨V, hV⟩ := exists_good_trials (X := Bits ℓ) ℓ (by simp) Bx h8
  let tv (s : Fin (2 * ℓ + 1)) (x : Bits ℓ) : Bool :=
    decide (accVal p ℓ h d C₁ x (V s) (d + 1) = 1)
  have htv : ∀ s x, V s ∉ Bx x → tv s x = f x := by
    intro s x hs
    apply trial_correct hℓ h2h hdp' hpK' hκ f C₁ x (V s)
    intro i j
    by_contra hbad
    exact hs (by
      simp only [Bx, mem_filter, mem_univ, true_and]
      exact ⟨i, j, by simpa [Bad] using hbad⟩)
  have hmaj : ∀ x, decide (ℓ + 1 ≤ (univ.filter fun s => tv s x).card) = f x := by
    intro x
    have hbad : (univ.filter fun s => V s ∈ Bx x).card ≤ ℓ := by convert hV x
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * ℓ + 1))))
      (fun s => V s ∈ Bx x)
    rw [card_univ, Fintype.card_fin] at hsplit
    cases hf : f x
    · apply decide_eq_false
      have hsub : (univ.filter fun s => tv s x) ⊆ univ.filter fun s => V s ∈ Bx x := by
        intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs ⊢
        by_contra hn
        rw [htv s x hn, hf] at hs
        exact Bool.false_ne_true hs
      have := card_le_card hsub
      omega
    · apply decide_eq_true
      have hsub : (univ.filter fun s => ¬ V s ∈ Bx x) ⊆ univ.filter fun s => tv s x := by
        intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs ⊢
        rw [htv s x hs, hf]
      have := card_le_card hsub
      omega
  -- the circuit
  have hA : Ext ([] : List (ACGate ℓ)) (ℓ + 2) (fun Q => (∀ i, HasWire Q (fun x => x i)) ∧
      ∀ b, HasWire Q (fun _ => b)) := by
    have hv := ext_each (P := ([] : List (ACGate ℓ))) (List.finRange ℓ) 1 (g := fun i x => x i)
      (fun Q _ i _ => ext_var Q i)
    refine (hv.bind (d := 2) fun Q1 _ hQ1 => ?_).weaken (by simp) (fun _ _ h => h)
    refine ((ext_const Q1 true).bind (d := 1) fun Q2 h2 ht => ?_).weaken le_rfl
      (fun _ _ h => h)
    refine (ext_const Q2 false).weaken le_rfl (fun Q3 h3 hf => ⟨fun i => ?_, ?_⟩)
    · exact (hQ1 i (List.mem_finRange i)).mono (h2.trans h3)
    · intro b; cases b
      · exact hf
      · exact ht.mono h3
  set TT := (d + 1) * (m * K) * lookupCost h + (d + 1) * K * C₁.length +
      (d + 1) * (K * lookupCost (2 * K)) + lookupCost K with hTT
  have hB : Ext ([] : List (ACGate ℓ)) (ℓ + 2 + (2 * ℓ + 1) * TT)
      (fun Q => ∀ s, HasWire Q (tv s)) := by
    refine hA.bind fun Q _ ⟨hin, hc⟩ => ?_
    have he := ext_each (P := Q) (List.finRange (2 * ℓ + 1)) TT (g := tv) (fun Q' hQQ s _ =>
      ext_trial hpK' (by omega) C₁ hC₁ hne (V s) Q' (fun i => (hin i).mono hQQ)
        (fun b => (hc b).mono hQQ))
    exact he.weaken (by simp) (fun _ _ h s => h s (List.mem_finRange s))
  obtain ⟨Q, _, hQlen, hQc, hQ⟩ := hB
  obtain ⟨Q', _, hQ'len, hQ'c, hthr⟩ := ext_threshold (P := Q) hQ (ℓ + 1)
  have hQc' : IsCircuit Q' := hQ'c (hQc ⟨fun j hj => by simp at hj, fun g hg => by simp at hg⟩)
  obtain ⟨C, _, hCc, hClen, hcomp, -⟩ := exists_computes_of_hasWire hQc' hthr
  refine ⟨C, hCc, ?_, ?_⟩
  · intro x
    exact (hcomp x).trans (congrArg some (by convert hmaj x))
  · -- size accounting
    simp only [List.length_nil, zero_add] at hQlen
    have hTT' : TT ≤ (m * 2 ^ h + 1) * K * (m * lookupCost h + C₁.length +
        lookupCost (2 * K)) + lookupCost K := by
      have hd1 : d + 1 ≤ m * 2 ^ h + 1 := by
        have : m * (2 ^ h - 1) ≤ m * 2 ^ h := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        omega
      rw [hTT]
      have : (d + 1) * (m * K) * lookupCost h + (d + 1) * K * C₁.length +
          (d + 1) * (K * lookupCost (2 * K)) =
          (d + 1) * K * (m * lookupCost h + C₁.length + lookupCost (2 * K)) := by ring
      rw [this]
      gcongr
    have hR : (2 * ℓ + 1) * TT ≤ (2 * ℓ + 1) * ((m * 2 ^ h + 1) * K *
        (m * lookupCost h + C₁.length + lookupCost (2 * K)) + lookupCost K) :=
      Nat.mul_le_mul_left _ hTT'
    unfold wtmSize
    have hthrc : 2 * (2 * ℓ + 1) * (ℓ + 1 + 1) + 2 ≤ 2 * (2 * ℓ + 1) * (2 * ℓ + 3) := by
      nlinarith
    omega

end Cslib.Complexity.NisanWigderson.Amplification
