/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.KraftMcMillan
public import MathlibExt.InformationTheory.MethodOfTypes
public import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace InformationTheory

open Finset Real MathlibExt.InformationTheory
open MathlibExt.InformationTheory.MethodOfTypes

/-- **Fitingof's type-class prefix code.** For words of fixed length $n$ over a nonempty finite
alphabet, a type is the multiset of letters in a word. Let $K$ count the types and $B_s$ count
the words of type $s$. The assignment $Q(w)=1/(K B_s)$ is a probability law, giving each type
the same mass. Without knowing a source distribution, one binary prefix code assigns every
word of type $s$ exactly $\lceil\log_2(K B_s)\rceil$ bits. In particular its overhead above
$\log_2 B_s$ is less than $1+\log_2 K$, and $K\le(n+1)^{|A|}$ for alphabet $A$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §13.2, (13.6)–(13.7), pp. 246–247, gives Fitingof’s type-class assignment and
logarithmic overhead. Applying the binary prefix-length rule on p. 244 gives the ceiling here.
This formalization proves the finite type-count bound and strict overhead for every blocklength.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem type_class_universal_prefix {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (n : ℕ) : let K := Fintype.card (Sym A n)
    let B := fun s : Sym A n => (typeClass s).card
    let Q := fun w => 1 / ((K:ℝ) * B (seqType w))
    (∑ w, Q w = 1) ∧ K ≤ (n+1)^Fintype.card A ∧ ∃ code : (Fin n → A) → List Bool,
      IsPrefixFree code ∧ ∀ w, (code w).length = ⌈logb 2 ((K:ℝ)*B (seqType w))⌉₊ ∧
        ((code w).length : ℝ) < logb 2 (B (seqType w)) + logb 2 K + 1 := by
  classical
  intro K B Q
  have bp (s) : 0 < B s := by
    obtain ⟨w,e⟩ := exists_seqType_eq s; exact card_pos.mpr ⟨w,mem_typeClass.mpr e⟩
  have ins : Nonempty (Sym A n) := ⟨seqType (fun _ : Fin n => Classical.arbitrary A)⟩
  have kp : 0 < (K:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have bc (s) : 0 < (B s:ℝ) := Nat.cast_pos.mpr (bp s)
  have qs : ∑ w, Q w = 1 := by
    have row (s : Sym A n) : ∑ w ∈ typeClass s, Q w = 1/(K:ℝ) := by
      have e := sum_congr (s₁ := typeClass s) rfl fun w hw =>
        (show Q w = 1/((K:ℝ)*B s) by dsimp only [Q]; rw [mem_typeClass.mp hw])
      rw [e,sum_const,nsmul_eq_mul]; change (B s:ℝ)*(1/((K:ℝ)*B s)) = _; field_simp [(bc s).ne']
    rw [← sum_fiberwise univ seqType Q]; change ∑ s : Sym A n, ∑ w ∈ typeClass s, Q w = 1
    simp_rw [row]; rw [sum_const,card_univ,nsmul_eq_mul]; change (K:ℝ)*(1/K)=1; field_simp
  let L := fun w : Fin n → A => ⌈logb 2 ((K:ℝ)*B (seqType w))⌉₊
  have kraft : ∑ w, 1/(Fintype.card Bool:ℝ)^L w ≤ 1 := by
    apply le_trans _ qs.le; apply sum_le_sum; intro w _; dsimp only [Q]
    norm_num only [Fintype.card_bool,Nat.cast_ofNat]
    apply one_div_le_one_div_of_le (mul_pos kp (bc _))
    rw [← rpow_natCast]; exact (rpow_logb (b := 2) (by norm_num) (by norm_num)
      (mul_pos kp (bc _))).symm.le.trans (rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
  obtain ⟨code,hpf,len⟩ :=
    (KraftMcMillan.kraft_mcmillan_lengths L (β := Bool) (by decide)).mpr kraft
  refine ⟨qs,card_sym_le_pow,⟨code,hpf,?_⟩⟩
  intro w; refine ⟨len w,?_⟩; rw [len]
  have prod1 : (1:ℝ) ≤ (K:ℝ)*B (seqType w) := by
    exact_mod_cast (show 1 ≤ K*B (seqType w) from Nat.mul_pos (by exact_mod_cast kp) (bp _))
  have h := Nat.ceil_lt_add_one (logb_nonneg (by norm_num : (1:ℝ)<2) prod1)
  apply h.trans_eq; rw [logb_mul (b := 2) kp.ne' (bc _).ne',add_comm (logb 2 K)]

end InformationTheory
