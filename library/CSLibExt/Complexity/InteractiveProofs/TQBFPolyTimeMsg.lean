/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.InteractiveProofs.TQBFPolyTimeParse
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# The verifier's messages in polynomial time

`isPolyTime_tqbfVmsg`: the message function `tqbfVmsg` of Shamir's protocol for TQBF is
polynomial-time. In round $i + 1$ it writes the challenge $r_i < p$ in $p$ bits (`natToBits`),
computed by halving a unary number $p$ times (`isPolyTime_natToBits`).
-/

@[expose] public section

namespace Cslib.Complexity.TQBFProtocol

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory Cslib.Complexity.QBFArithmetization
open Cslib.Complexity.PolynomialEncoding.FrameLoop (length_bitEncode_bits)
open MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.Internal
  (natToBits natToBits_length)

/-- **One step of writing bits.** From a unary number $n$ and the bits written so far, write the
low bit of $n$ and halve $n$:
`(List.replicate (n.length / 2) (), acc ++ [decide (n.length % 2 = 1)])`. -/
def bitStep (st : List Unit × List Bool) : List Unit × List Bool :=
  (List.replicate (st.1.length / 2) (), st.2 ++ [decide (st.1.length % 2 = 1)])

theorem bitStep_foldl (n : ℕ) (acc : List Bool) : ∀ w : ℕ,
    (List.replicate w ()).foldl (fun st (_ : Unit) => bitStep st) (List.replicate n (), acc) =
      (List.replicate (n / 2 ^ w) (), acc ++ natToBits w n)
  | 0 => by simp [natToBits_width_zero]
  | w + 1 => by
    rw [List.replicate_succ', List.foldl_append, bitStep_foldl n acc w]
    simp only [List.foldl_cons, List.foldl_nil, bitStep, List.length_replicate]
    have h1 : natToBits (w + 1) n = natToBits w n ++ [decide (n / 2 ^ w % 2 = 1)] := by
      clear acc
      induction w generalizing n with
      | zero => rw [natToBits_succ, natToBits_width_zero, natToBits_width_zero]; simp
      | succ w ih =>
        rw [natToBits_succ, ih (n / 2), natToBits_succ, Nat.div_div_eq_div_mul, ← pow_succ']
        rfl
    rw [h1, Nat.div_div_eq_div_mul, ← pow_succ, List.append_assoc]

section bits

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]

/-- **Writing a number in a given width is polynomial-time** for a `UPoly` width and a `UPoly`
number. -/
theorem isPolyTime_natToBits {w n : α → ℕ} (hw : UPoly w) (hn : UPoly n) :
    IsPolyTime fun a => natToBits (w a) (n a) := by
  obtain ⟨qw, hqw⟩ := hw.length_bound
  obtain ⟨qn, hqn⟩ := hn.length_bound
  have hs : IsPolyTime fun q : α × (List Unit × List Bool) × Unit => bitStep q.2.1 := by
    have h21 : IsPolyTime fun q : α × (List Unit × List Bool) × Unit => q.2.1 :=
      isPolyTime_prod_snd.comp isPolyTime_prod_fst
    have hl : UPoly fun q : α × (List Unit × List Bool) × Unit => q.2.1.1.length :=
      upoly_of_unit (h21.comp isPolyTime_prod_fst)
    exact isPolyTime_fun_pair (hl.div (upoly_const 2)) ((isPolyTime_fun_pair
      (h21.comp isPolyTime_prod_snd) (isPolyTime_ueq (hl.mod (upoly_const 2)) (upoly_const 1))).comp
      isPolyTime_list_concat)
  refine isPolyTime_congr ((isPolyTime_foldl
    (init := fun a => ((List.replicate (n a) (), []) : List Unit × List Bool))
    (step := fun _ st (_ : Unit) => bitStep st) hw
    (isPolyTime_fun_pair hn (isPolyTime_fun_const [])) hs
    (Polynomial.C 2 * qn + Polynomial.C 3 * qw + Polynomial.C 1) (fun a k => ?_)).comp
    isPolyTime_prod_snd) (fun a => ?_)
  · rw [List.take_replicate, bitStep_foldl]
    simp only [encode_prod, List.length_append, length_delimit, length_encode_unit_list,
      List.length_replicate, length_bitEncode_bits, List.nil_append, natToBits_length,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    have h1 := Nat.div_le_self (n a) (2 ^ min k (w a))
    have h2 := hqn a
    have h3 := hqw a
    have h4 := Nat.min_le_right k (w a)
    omega
  · simp only [Function.comp_apply]
    rw [bitStep_foldl, List.nil_append]

end bits

/-- **The verifier's message function is polynomial-time.** -/
theorem isPolyTime_tqbfVmsg : IsPolyTime tqbfVmsg := by
  have hD : IsPolyTime fun inp : List Bool × List Bool × List (List Bool) =>
      decodeD (α := TQBFInst) inp.1 := isPolyTime_prod_fst.comp PolyDecode.isPolyTime_decodeD
  have hv : IsPolyTime fun inp : List Bool × List Bool × List (List Bool) =>
      (bitDecode (α := TQBFInst) inp.1).isSome :=
    isPolyTime_prod_fst.comp PolyDecode.isPolyTime_isSome
  have hp : UPoly fun inp : List Bool × List Bool × List (List Bool) =>
      tqbfPrime (decodeD (α := TQBFInst) inp.1).1 (decodeD (α := TQBFInst) inp.1).2 :=
    UPoly.comp (f := fun i : TQBFInst => tqbfPrime i.1 i.2) hD upoly_tqbfPrime
  have hL : UPoly fun inp : List Bool × List Bool × List (List Bool) =>
      (shamirOps (decodeD (α := TQBFInst) inp.1).1).length :=
    UPoly.comp (f := fun i : TQBFInst => (shamirOps i.1).length) hD upoly_rounds
  have hi : UPoly fun inp : List Bool × List Bool × List (List Bool) => inp.2.2.length / 2 :=
    (upoly_length (isPolyTime_prod_snd.comp isPolyTime_prod_snd)).div (upoly_const 2)
  have hrs := isPolyTime_challenges hp (fun inp => tqbfPrime_pos _ _) hL
    (isPolyTime_prod_snd.comp isPolyTime_prod_fst)
  have hr : UPoly fun inp : List Bool × List Bool × List (List Bool) =>
      (challenges (tqbfPrime (decodeD (α := TQBFInst) inp.1).1
        (decodeD (α := TQBFInst) inp.1).2) (shamirOps (decodeD (α := TQBFInst) inp.1).1).length
        inp.2.1).getD (inp.2.2.length / 2 - 1) 0 :=
    isPolyTime_congr (isPolyTime_getD hrs (hi.sub (upoly_const 1)) (isPolyTime_fun_const []))
      (fun inp => by
        rw [List.length_replicate, show ([] : List Unit) = List.replicate 0 () from rfl,
          List.getD_map]
        rfl)
  refine isPolyTime_congr (isPolyTime_fun_ite (isPolyTime_fun_and hv
    (isPolyTime_ule (upoly_const 1) hi)) (isPolyTime_natToBits hp hr)
    (isPolyTime_fun_const [])) (fun inp => ?_)
  rcases inp with ⟨x, coins, t⟩
  rcases h : bitDecode (α := TQBFInst) x with _ | ⟨Q, φ⟩
  · simp [tqbfVmsg, vmsgCore, h]
  · cases hk : t.length / 2 with
    | zero => simp [tqbfVmsg, vmsgCore, h, hk]
    | succ i => simp [tqbfVmsg, vmsgCore, h, hk, decodeD]

end Cslib.Complexity.TQBFProtocol
