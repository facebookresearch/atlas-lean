/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.EncoderPolyTime.Params

/-!
# Realizers for the encoder on numbers

The pieces of the encoder on numbers from
`CSLibExt.Computability.Complexity.NisanWigderson.Amplification.EncoderPolyTime.Spec` are
realizable: the positions of the true bits of a mask, the greedy design on masks, the bits of the
blocks of the derandomized XOR, the numbers read from them, the field operations on residues, the
low-degree extension, the mild-hardness bit, the amplified bit, and finally the list of all
amplified bits, which is the encoder.
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.Amplification.EncoderSpec

open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.NisanWigderson Cslib.Complexity.NisanWigderson.Amplification
open Cslib.Complexity.NisanWigderson.Amplification.PolyKit

set_option autoImplicit false

variable {α : Type} [Enc α]

/-! ### Tabulating bits -/

/-- **Appending a bit is realizable.** -/
theorem Re.bSnoc' : Re (fun p : List Bool × Bool => p.1 ++ [p.2]) :=
  ⟨fun s => firstFrame s ++ afterFrame s, polyAppend polyFirstFrame polyAfterFrame,
    fun p => by simp⟩

/-- **Tabulating a realizable test is realizable.** -/
theorem Re.tabulate {N : α → ℕ} {g : α → ℕ → Bool} (hN : Re N)
    (hg : Re (fun p : α × ℕ => g p.1 p.2)) : Re (fun a => (List.range (N a)).map (g a)) := by
  have key : ∀ a n, PolyKit.natFold (fun i (acc : List Bool) => acc ++ [g a i]) n [] =
      (List.range n).map (g a) := by
    intro a n
    induction n with
    | zero => rfl
    | succ n ih => rw [natFold_succ, ih, List.range_succ, List.map_append]; rfl
  have hbody : Re (fun p : α × ℕ × List Bool => p.2.2 ++ [g p.1 p.2.1]) :=
    Re.bSnoc'.comp (Re.pair (Re.snd (Re.snd Re.id))
      (hg.comp (Re.pair (Re.fst Re.id) (Re.fst (Re.snd Re.id)))))
  have h := Re.natFold N (fun _ => 1) (fun _ => ([] : List Bool))
    (fun a i acc => acc ++ [g a i]) hN (Re.const 1) (Re.const []) hbody (fun a i _ => by
      simp [natFold_succ])
  exact Re.congr h fun a => key a _

/-! ### Masks -/

-- The positions of true bits, with a count.
private def selStep (M Q : ℕ) (i : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if M.testBit i then (s.1 + 1, if s.1 = Q then i else s.2) else s

private theorem selStep_iter (M Q n : ℕ) :
    PolyKit.natFold (selStep M Q) n (0, 0) =
      (((List.range n).filter fun i => M.testBit i).length,
        ((List.range n).filter fun i => M.testBit i).getD Q 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natFold_succ, ih, List.range_succ, List.filter_append]
    unfold selStep
    by_cases hb : M.testBit n = true
    · rw [ite_eq_left hb]
      have hf : List.filter (fun i => M.testBit i) [n] = [n] := by simp [hb]
      rw [hf]
      simp only [List.length_append, List.length_singleton, Prod.mk.injEq, true_and]
      set L := (List.range n).filter fun i => M.testBit i
      simp only [List.getD_eq_getElem?_getD]
      by_cases hq : Q < L.length
      · rw [ite_eq_right (by omega), List.getElem?_append_left hq]
      · rw [List.getElem?_append_right (by omega)]
        by_cases hq' : L.length = Q
        · rw [ite_eq_left hq']
          subst hq'
          simp
        · rw [ite_eq_right hq', List.getElem?_eq_none (by omega)]
          simp only [Option.getD_none]
          rw [List.getElem?_eq_none (by simp; omega)]
          rfl
    · rw [ite_eq_right hb]
      have hf : List.filter (fun i => M.testBit i) [n] = [] := by simp [hb]
      rw [hf, List.append_nil]

private theorem re_selN {D M Q : α → ℕ} (hD : Re D) (hM : Re M) (hQ : Re Q) :
    Re (fun a => selN (D a) (M a) (Q a)) := by
  have hbody : Re (fun p : α × ℕ × (ℕ × ℕ) => selStep (M p.1) (Q p.1) p.2.1 p.2.2) :=
    Re.ite (Re.testBit (hM.comp (Re.fst Re.id)) (Re.fst (Re.snd Re.id)))
      (Re.pair (Re.succ (Re.fst (Re.snd (Re.snd Re.id))))
        (Re.ite' (p := fun p : α × ℕ × (ℕ × ℕ) => p.2.2.1 = Q p.1)
          (Re.eq (Re.fst (Re.snd (Re.snd Re.id))) (hQ.comp (Re.fst Re.id)))
          (Re.fst (Re.snd Re.id)) (Re.snd (Re.snd (Re.snd Re.id)))))
      (Re.snd (Re.snd Re.id))
  have h := Re.natFoldB D (fun a => 3 * D a + 1) (fun _ => ((0 : ℕ), (0 : ℕ)))
    (fun a => selStep (M a) (Q a)) hD
    (Re.succ ((Re.add (Re.add hD hD) hD).congr fun a => by ring)) (Re.const _) hbody
    (fun a i hi => by
      rw [selStep_iter]
      simp only [length_enc_prod, enc_nat, List.length_replicate]
      set L := (List.range i).filter fun j => (M a).testBit j
      have h1 : L.length ≤ i := (List.length_filter_le _ _).trans (by simp)
      have h2 : L.getD (Q a) 0 ≤ i := by
        rw [List.getD_eq_getElem?_getD]
        cases hx : L[Q a]? with
        | none => simp
        | some x =>
          have hm : x ∈ L := List.mem_of_getElem? hx
          have : x < i := by simpa [L] using (List.mem_filter.mp hm).1
          simp only [Option.getD_some]
          omega
      omega)
  refine Re.congr (Re.snd h) fun a => ?_
  rw [selStep_iter]
  rfl

private theorem re_popN {D M : α → ℕ} (hD : Re D) (hM : Re M) : Re (fun a => popN (D a) (M a)) :=
  Re.countB hD (Re.testBit (hM.comp (Re.fst Re.id)) (Re.snd Re.id))

private theorem re_interN {D M T : α → ℕ} (hD : Re D) (hM : Re M) (hT : Re T) :
    Re (fun a => interN (D a) (M a) (T a)) :=
  Re.countB hD (Re.and (Re.testBit (hM.comp (Re.fst Re.id)) (Re.snd Re.id))
    (Re.testBit (hT.comp (Re.fst Re.id)) (Re.snd Re.id)))

private theorem re_masksN {D N A : α → ℕ} (hD : Re D) (hD2 : Re (fun a => 2 ^ D a)) (hN : Re N)
    (hA : Re A) : Re (fun a => masksN (D a) (N a) (A a)) := by
  have hbody : Re (fun p : α × ℕ × List ℕ => greedyStep (D p.1) (N p.1) (A p.1) p.2.1 p.2.2) := by
    have hall : Re (fun p : α × ℕ × List ℕ =>
        p.2.2.all fun T => decide (interN (D p.1) p.2.1 T ≤ A p.1)) :=
      Re.lAll (Re.snd (Re.snd Re.id)) (Re.le (re_interN (hD.comp (Re.fst (Re.fst Re.id)))
        (Re.fst (Re.snd (Re.fst Re.id))) (Re.snd Re.id)) (hA.comp (Re.fst (Re.fst Re.id))))
    exact Re.ite (Re.and (Re.eq (re_popN (hD.comp (Re.fst Re.id)) (Re.fst (Re.snd Re.id)))
        (hN.comp (Re.fst Re.id))) hall)
      (Re.lSnoc (Re.snd (Re.snd Re.id)) (Re.fst (Re.snd Re.id))) (Re.snd (Re.snd Re.id))
  have h := Re.natFold (fun a => 2 ^ D a) (fun a => 2 * 2 ^ D a + 1) (fun _ => ([] : List ℕ))
    (fun a => greedyStep (D a) (N a) (A a)) hD2
    (Re.succ (Re.mul (Re.const 2) hD2)) (Re.const _) hbody (fun a i hi => by
      rw [natFold_succ]
      unfold greedyStep
      split
      · rw [enc_listNat_append, List.length_append]
        simp only [enc_listNat_cons, enc_listNat_nil, List.append_nil, length_delimit, enc_nat,
          List.length_replicate]
        omega
      · omega)
  exact h

/-! ### Bits and numbers of the blocks -/

section blocks

variable (c : ℕ) {T : α → List Bool}

private theorem re_masks (hT : Re T) : Re (fun a => masksN (pD1 c (Nat.log 2 (T a).length))
    (pN1 c (Nat.log 2 (T a).length)) (pInter c (Nat.log 2 (T a).length))) :=
  re_masksN (Re.pD1 c (Re.lg hT)) (Re.twoPowD1 c hT) (Re.pN1 c (Re.lg hT))
    (Re.pInter c (Re.lg hT))

private theorem re_yN {I J Q : α → ℕ} (hT : Re T) (hI : Re I) (hJ : Re J) (hQ : Re Q) :
    Re (fun a => yN c (Nat.log 2 (T a).length) (I a) (J a) (Q a)) := by
  have hL := Re.lg hT
  have hD1 := Re.pD1 c hL
  have hn1 := Re.pN1 c hL
  have hk2 := Re.pKappa2 c hL
  have hsel := re_selN hD1 (Re.lGetD (re_masks c hT) hJ) hQ
  have hcnt : Re (fun a => countB (pKappa2 c (Nat.log 2 (T a).length))
      (fun s => (I a).testBit (pD1 c (Nat.log 2 (T a).length) + (Q a + s)) && (J a).testBit s)) :=
    Re.countB hk2 (Re.and (Re.testBit (hI.comp (Re.fst Re.id))
      (Re.add (hD1.comp (Re.fst Re.id)) (Re.add (hQ.comp (Re.fst Re.id)) (Re.snd Re.id))))
      (Re.testBit (hJ.comp (Re.fst Re.id)) (Re.snd Re.id)))
  exact Re.xor (Re.testBit hI hsel) (Re.xor (Re.testBit hI (Re.add hD1 (Re.add (Re.add hn1 hk2)
    hQ))) (Re.eq (Re.mod hcnt (Re.const 2)) (Re.const 1)))

private theorem re_zN {I J S Ln : α → ℕ} (hT : Re T) (hI : Re I) (hJ : Re J) (hS : Re S)
    (hLn : Re Ln)
    (hle : ∀ a, Ln a ≤ pK c (Nat.log 2 (T a).length)) :
    Re (fun a => zN c (Nat.log 2 (T a).length) (I a) (J a) (S a) (Ln a)) := by
  have hT' : Re (fun p : α × ℕ => T p.1) := hT.comp (Re.fst Re.id)
  have hb : Re (fun p : α × ℕ => if S p.1 + p.2 < pN1 c (Nat.log 2 (T p.1).length) then
      yN c (Nat.log 2 (T p.1).length) (I p.1) (J p.1) (S p.1 + p.2) else false) :=
    Re.ite' (Re.lt (Re.add (hS.comp (Re.fst Re.id)) (Re.snd Re.id)) (Re.pN1 c (Re.lg hT')))
      (re_yN c hT' (hI.comp (Re.fst Re.id)) (hJ.comp (Re.fst Re.id))
        (Re.add (hS.comp (Re.fst Re.id)) (Re.snd Re.id))) (Re.const false)
  exact Re.horner hLn (Re.twoPowK c hT) hb fun a =>
    Nat.pow_le_pow_right (by norm_num) (hle a)

end blocks

/-! ### Field operations on residues -/

private theorem re_invN {P D : α → ℕ} (hP : Re P) (hD : Re D) (hP0 : ∀ a, 0 < P a) :
    Re (fun a => invN (P a) (D a)) := by
  refine Re.natFoldB (fun a => P a - 2) P (fun _ => 1) (fun a _ acc => acc * D a % P a)
    (Re.sub hP (Re.const 2)) hP (Re.const 1)
    (Re.mod (Re.mul (Re.snd (Re.snd Re.id)) (hD.comp (Re.fst Re.id))) (hP.comp (Re.fst Re.id)))
    (fun a i _ => ?_)
  simp only [enc_nat, List.length_replicate]
  have := hP0 a
  cases i with
  | zero => simp; omega
  | succ i => rw [natFold_succ]; exact (Nat.mod_lt _ this).le

private theorem re_lagN {P H A Z : α → ℕ} (hP : Re P) (hH2 : Re (fun a => 2 ^ H a)) (hA : Re A)
    (hZ : Re Z) (hP0 : ∀ a, 0 < P a) : Re (fun a => lagN (P a) (H a) (A a) (Z a)) := by
  have hP' : Re (fun p : α × ℕ × ℕ => P p.1) := hP.comp (Re.fst Re.id)
  have hinv : Re (fun p : α × ℕ × ℕ => invN (P p.1) ((A p.1 + P p.1 - p.2.1) % P p.1)) :=
    re_invN hP' (Re.mod (Re.sub (Re.add (hA.comp (Re.fst Re.id)) hP') (Re.fst (Re.snd Re.id))) hP')
      (fun p => hP0 p.1)
  have hbody : Re (fun p : α × ℕ × ℕ => if p.2.1 = A p.1 then p.2.2 else
      p.2.2 * ((Z p.1 + P p.1 - p.2.1) % P p.1) % P p.1 *
        invN (P p.1) ((A p.1 + P p.1 - p.2.1) % P p.1) % P p.1) :=
    Re.ite' (Re.eq (Re.fst (Re.snd Re.id)) (hA.comp (Re.fst Re.id))) (Re.snd (Re.snd Re.id))
      (Re.mod (Re.mul (Re.mod (Re.mul (Re.snd (Re.snd Re.id))
        (Re.mod (Re.sub (Re.add (hZ.comp (Re.fst Re.id)) hP') (Re.fst (Re.snd Re.id))) hP')) hP')
        hinv) hP')
  refine Re.natFoldB (fun a => 2 ^ H a) P (fun _ => 1) (fun a b acc => if b = A a then acc else
      acc * ((Z a + P a - b) % P a) % P a * invN (P a) ((A a + P a - b) % P a) % P a)
    hH2 hP (Re.const 1) hbody (fun a i _ => ?_)
  simp only [enc_nat, List.length_replicate]
  have hp := hP0 a
  induction i with
  | zero => simp; omega
  | succ i ih =>
    rw [natFold_succ]
    split
    · exact ih (by omega)
    · exact (Nat.mod_lt _ hp).le

private theorem re_embN {H X C : α → ℕ} (hH : Re H) (hH2 : Re (fun a => 2 ^ H a)) (hX : Re X)
    (hC : Re C) : Re (fun a => embN (H a) (X a) (C a)) :=
  Re.horner hH hH2 (Re.testBit (hX.comp (Re.fst Re.id))
    (Re.add (Re.mul (hC.comp (Re.fst Re.id)) (hH.comp (Re.fst Re.id))) (Re.snd Re.id)))
    fun _ => le_rfl

private theorem re_prodN {P H M X : α → ℕ} {Z : α → ℕ → ℕ} (hP : Re P) (hH : Re H)
    (hH2 : Re (fun a => 2 ^ H a)) (hM : Re M) (hX : Re X) (hZ : Re (fun p : α × ℕ => Z p.1 p.2))
    (hP0 : ∀ a, 0 < P a) : Re (fun a => prodN (P a) (H a) (M a) (X a) (Z a)) := by
  have f1 : ∀ {β : Type} [Enc β] {F : α → β}, Re F → Re (fun p : α × ℕ × ℕ => F p.1) :=
    fun hF => hF.comp (Re.fst Re.id)
  have hlag : Re (fun p : α × ℕ × ℕ =>
      lagN (P p.1) (H p.1) (embN (H p.1) (X p.1) p.2.1) (Z p.1 p.2.1)) :=
    re_lagN (f1 hP) (f1 hH2) (re_embN (f1 hH) (f1 hH2) (f1 hX) (Re.fst (Re.snd Re.id)))
      (hZ.comp (Re.pair (Re.fst Re.id) (Re.fst (Re.snd Re.id)))) (fun p => hP0 p.1)
  refine Re.natFoldB M P (fun _ => 1)
    (fun a c acc => acc * lagN (P a) (H a) (embN (H a) (X a) c) (Z a c) % P a)
    hM hP (Re.const 1) (Re.mod (Re.mul (Re.snd (Re.snd Re.id)) hlag) (f1 hP)) (fun a i _ => ?_)
  simp only [enc_nat, List.length_replicate]
  have hp := hP0 a
  cases i with
  | zero => simp; omega
  | succ i => rw [natFold_succ]; exact (Nat.mod_lt _ hp).le

private theorem re_ldeN {P Lv M H : α → ℕ} {T : α → List Bool} {Z : α → ℕ → ℕ} (hP : Re P)
    (hL2 : Re (fun a => 2 ^ Lv a)) (hM : Re M) (hH : Re H) (hH2 : Re (fun a => 2 ^ H a))
    (hT : Re T) (hZ : Re (fun p : α × ℕ => Z p.1 p.2)) (hP0 : ∀ a, 0 < P a) :
    Re (fun a => ldeN (P a) (Lv a) (M a) (H a) (T a) (Z a)) := by
  have f1 : ∀ {β : Type} [Enc β] {F : α → β}, Re F → Re (fun p : α × ℕ × ℕ => F p.1) :=
    fun hF => hF.comp (Re.fst Re.id)
  have hZ' : Re (fun p : (α × ℕ × ℕ) × ℕ => Z p.1.1 p.2) :=
    hZ.comp (Re.pair (Re.fst (Re.fst Re.id)) (Re.snd Re.id))
  have hprod : Re (fun p : α × ℕ × ℕ => prodN (P p.1) (H p.1) (M p.1) p.2.1 (Z p.1)) :=
    re_prodN (f1 hP) (f1 hH) (f1 hH2) (f1 hM) (Re.fst (Re.snd Re.id)) hZ' (fun p => hP0 p.1)
  have hbody : Re (fun p : α × ℕ × ℕ => (p.2.2 + if (T p.1).getD p.2.1 false then
      prodN (P p.1) (H p.1) (M p.1) p.2.1 (Z p.1) else 0) % P p.1) :=
    Re.mod (Re.add (Re.snd (Re.snd Re.id)) (Re.ite (Re.getD (f1 hT) (Re.fst (Re.snd Re.id)))
      hprod (Re.const 0))) (f1 hP)
  refine Re.natFoldB (fun a => 2 ^ Lv a) P (fun _ => 0)
    (fun a X acc => (acc + if (T a).getD X false then prodN (P a) (H a) (M a) X (Z a) else 0)
      % P a) hL2 hP (Re.const 0) hbody (fun a i _ => ?_)
  simp only [enc_nat, List.length_replicate]
  have hp := hP0 a
  cases i with
  | zero => simp
  | succ i => rw [natFold_succ]; exact (Nat.mod_lt _ hp).le

/-! ### The amplified bit and the encoder -/

section amp

variable (c : ℕ) {T : α → List Bool}

private theorem pP_pos (c ℓ : ℕ) : 0 < pP c ℓ := (pP_spec c ℓ).2.pos

private theorem re_mildN {I J : α → ℕ} (hT : Re T) (hI : Re I) (hJ : Re J) :
    Re (fun a => mildN c (Nat.log 2 (T a).length) (T a) (I a) (J a)) := by
  have hL := Re.lg hT
  have hK := Re.pK c hL
  have hT' : Re (fun p : α × ℕ => T p.1) := hT.comp (Re.fst Re.id)
  have hz : Re (fun p : α × ℕ => zN c (Nat.log 2 (T p.1).length) (I p.1) (J p.1)
      (p.2 * pK c (Nat.log 2 (T p.1).length)) (pK c (Nat.log 2 (T p.1).length))) :=
    re_zN c hT' (hI.comp (Re.fst Re.id)) (hJ.comp (Re.fst Re.id))
      (Re.mul (Re.snd Re.id) (Re.pK c (Re.lg hT'))) (Re.pK c (Re.lg hT')) fun _ => le_rfl
  have hidx : Re (fun a => zN c (Nat.log 2 (T a).length) (I a) (J a)
      (pM c * pK c (Nat.log 2 (T a).length)) (pKappa c (Nat.log 2 (T a).length))) :=
    re_zN c hT hI hJ (Re.mul (Re.const (pM c)) hK) (Re.pKappa c hL) fun a => pKappa_le c _
  have hcond : Re (fun a => (countB (pM c) fun c' => decide (pP c (Nat.log 2 (T a).length) ≤
      zN c (Nat.log 2 (T a).length) (I a) (J a) (c' * pK c (Nat.log 2 (T a).length))
        (pK c (Nat.log 2 (T a).length)))) = 0 &&
      decide (zN c (Nat.log 2 (T a).length) (I a) (J a) (pM c * pK c (Nat.log 2 (T a).length))
        (pKappa c (Nat.log 2 (T a).length)) < pK c (Nat.log 2 (T a).length))) :=
    Re.and (Re.eq (Re.countB (Re.const (pM c)) (Re.le (Re.pP c hT') hz)) (Re.const 0))
      (Re.lt hidx hK)
  have hlde := re_ldeN (Z := fun a c' => zN c (Nat.log 2 (T a).length) (I a) (J a)
      (c' * pK c (Nat.log 2 (T a).length)) (pK c (Nat.log 2 (T a).length))) (Re.pP c hT)
    (Re.twoPowLg hT) (Re.const (pM c)) (Re.pH c hL)
    (Re.twoPowH c hT) hT hz (fun a => pP_pos c _)
  exact Re.ite hcond (Re.testBit hlde hidx) (Re.const false)

private theorem re_ampN {I : α → ℕ} (hT : Re T) (hI : Re I) :
    Re (fun a => ampN c (Nat.log 2 (T a).length) (T a) (I a)) := by
  have hm : Re (fun p : α × ℕ => mildN c (Nat.log 2 (T p.1).length) (T p.1) (I p.1) p.2) :=
    re_mildN c (hT.comp Re.fst') (hI.comp Re.fst') Re.snd'
  have hc : Re (fun a => countB (pCopies c (Nat.log 2 (T a).length))
      (fun j => mildN c (Nat.log 2 (T a).length) (T a) (I a) j)) :=
    Re.countB (Re.pCopies c hT) hm
  unfold ampN
  exact Re.eq (Re.mod hc (Re.const 2)) (Re.const 1)

private theorem re_ampN_pair :
    Re (fun p : List Bool × ℕ => ampN c (Nat.log 2 p.1.length) p.1 p.2) :=
  re_ampN c (T := fun p : List Bool × ℕ => p.1) Re.fst' Re.snd'

private theorem re_outCount_id : Re (fun t : List Bool => 2 ^ (pA c * (Nat.log 2 t.length + 1))) :=
  Re.outCount c (T := fun t : List Bool => t) Re.id

private theorem re_ampTable : Re (fun t : List Bool =>
    (List.range (2 ^ (pA c * (Nat.log 2 t.length + 1)))).map (ampN c (Nat.log 2 t.length) t)) := by
  refine Re.tabulate ?_ ?_
  · exact re_outCount_id c
  · exact re_ampN_pair c

private theorem ampFun_eq_fun : ampFun c = fun t : List Bool =>
    (List.range (2 ^ (pA c * (Nat.log 2 t.length + 1)))).map (ampN c (Nat.log 2 t.length) t) :=
  funext fun t => ampFun_eq c t

/-- **The encoder is realizable.** -/
theorem re_ampFun : Re (ampFun c) := by
  rw [ampFun_eq_fun]
  exact re_ampTable c

end amp

end Cslib.Complexity.NisanWigderson.Amplification.EncoderSpec
