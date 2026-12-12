/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.PiLex
import Mathlib.Order.Fin.Tuple
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

namespace MetaMathlibExt

/-- A word without spaces, with letters numbered alphabetically from `0` for A to `25` for Z. -/
public abbrev SteinLetterWord (n : ℕ) := Fin n → Fin 26
private def value (b c : ℕ) : (n : ℕ) → SteinLetterWord n → ℕ
  | 0, _ => 0
  | n+1, w => value b c n (Fin.tail w)+b^n*((w 0).val+c)
/-- The leftmost letter is the most significant digit; digits one through 26 encode letters. -/
public def letterEncoding {n : ℕ} (w : SteinLetterWord n) := value 27 1 n w
private lemma before_succ {n : ℕ} (w v : SteinLetterWord (n + 1)) :
    Pi.Lex (· < ·) (· < ·) w v ↔
      w 0<v 0 ∨ w 0=v 0 ∧ Pi.Lex (· < ·) (· < ·) (Fin.tail w) (Fin.tail v) := by
  conv_lhs => rw [← Fin.cons_self_tail w,← Fin.cons_self_tail v]
  exact Fin.pi_lex_lt_cons_cons (fun {_} x y ↦ x<y)

private lemma bounded (b c : ℕ) (h : 26 + c ≤ b) (n) (w : SteinLetterWord n) :
    value b c n w<b^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have l := ih (Fin.tail w); have e := (w 0).isLt
    have d := Nat.mul_le_mul_left (b^n) (show (w 0).val+c+1≤b by omega)
    rw [Nat.mul_succ] at d; change _+b^n*((w 0).val+c)<_; rw [pow_succ]; omega
private lemma cmp (A B a b M : ℕ) (hA : A < M) (hB : B < M) :
    A+M*a<B+M*b ↔ a<b ∨ a=b ∧ A<B := by
  have inc (i j : ℕ) (h : i<j) := Nat.mul_le_mul_left M (show i+1≤j from h)
  rcases lt_trichotomy a b with h|rfl|h
  · have hi := inc a b h; rw [Nat.mul_succ] at hi; omega
  · simp
  · have hi := inc b a h; rw [Nat.mul_succ] at hi; omega
private lemma order (b c : ℕ) (hb : 26 + c ≤ b) (n) (w v : SteinLetterWord n) :
    value b c n w<value b c n v ↔ Pi.Lex (· < ·) (· < ·) w v := by
  induction n with
  | zero => simp [value,Pi.Lex]
  | succ n ih => rw [value,value,cmp _ _ _ _ _ (bounded _ _ hb _ _) (bounded _ _ hb _ _),ih,
                   before_succ]
                 simp only [Nat.add_lt_add_iff_right,Nat.add_left_inj,
                   Fin.ext_iff,Fin.lt_def]
private def ranking : (n : ℕ) → SteinLetterWord n ≃ Fin (26^n)
  | 0 => (Equiv.ofUnique (SteinLetterWord 0) (Fin 1)).trans (finCongr rfl)
  | n+1 => (Fin.consEquiv (fun _ : Fin (n+1) ↦ Fin 26)).symm.trans <|
      ((Equiv.refl _).prodCongr (ranking n)).trans <|
      finProdFinEquiv.trans (finCongr (by ring))
private lemma rankVal (n) (w : SteinLetterWord n) : (ranking n w).val=value 26 0 n w := by
  induction n with
  | zero => have h := (ranking 0 w).isLt; change _<1 at h; change _=0; omega
  | succ n ih => change (ranking n (Fin.tail w)).val+26^n*(w 0).val=value ..
                 rw [ih]; rfl
private lemma less {n} (w v : SteinLetterWord n) : letterEncoding w<letterEncoding v ↔
    (ranking n w).val<(ranking n v).val := by
  rw [rankVal,rankVal]; exact (order 27 1 (by decide) ..).trans (order 26 0 (by decide) ..).symm
private def low (n : ℕ) := value 27 1 n (fun _ ↦ 0)
private def high (n : ℕ) := value 27 1 n (fun _ ↦ 25)
private lemma extrema (n : ℕ) (w : SteinLetterWord n) : low n≤letterEncoding w ∧
    letterEncoding w≤high n := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨lo,hi⟩ := ih (Fin.tail w)
    change low n+27^n*(0+1)≤value 27 1 n (Fin.tail w)+27^n*((w 0).val+1) ∧
      value 27 1 n (Fin.tail w)+27^n*((w 0).val+1)≤high n+27^n*(25+1)
    exact ⟨Nat.add_le_add lo (Nat.mul_le_mul_left _ (by omega)),
      Nat.add_le_add hi (Nat.mul_le_mul_left _ (by have := (w 0).isLt; omega))⟩
private lemma lowMono : Monotone low := monotone_nat_of_le_succ (fun n ↦ by
  change low n≤low n+27^n*(0+1); omega)
private lemma highMono : Monotone high := monotone_nat_of_le_succ (fun n ↦ by
  change high n≤high n+27^n*(25+1); omega)
private abbrev lastWord : SteinLetterWord 14 := ![23,17,5,16,14,13,2,25,7,16,0,25,25,25]
private abbrev nextWord : SteinLetterWord 14 := ![23,17,5,16,14,13,2,25,7,16,1,0,0,0]
private abbrev cut := 58709497494580289864
private lemma rankLast : (ranking 14 lastWord).val=cut-1 := (rankVal ..).trans (by decide +kernel)
private lemma rankNext : (ranking 14 nextWord).val=cut := (rankVal ..).trans (by decide +kernel)
private lemma boundary (w : SteinLetterWord 14) :
    letterEncoding w<10^20 ↔ (ranking 14 w).val<cut := by
  have a : letterEncoding lastWord=99999999999999999737 := by decide +kernel
  have b : letterEncoding nextWord=100000000000000000495 := by decide +kernel
  have l := less lastWord w; have r := less w nextWord; rw [rankLast,a] at l; rw [rankNext,b] at r
  omega
private lemma cardAt : Nat.card {w : SteinLetterWord 14 // letterEncoding w<10^20}=cut := by
  let swap := (ranking 14).subtypeEquiv (p:=fun w ↦ letterEncoding w<10^20)
    (q:=fun i ↦ i.val<cut) boundary
  let e : {i : Fin (26^14) // i.val<cut} ≃ Fin cut :=
    { toFun := fun i ↦ ⟨i.val.val,i.2⟩,
      invFun := fun i ↦ ⟨⟨i.val,i.isLt.trans_le (by decide)⟩,i.isLt⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr (swap.trans e),Nat.card_fin]

/-- **Guaranteed and attainable lengths of base-27 letter words below ten to the twentieth.**
All words of at most thirteen letters fit; some but not all fourteen-letter words fit, and no
longer word does. Exactly 58,709,497,494,580,289,864 of the fourteen-letter words fit. In
alphabetical order their last word is XRFQONCZHQAZZZ; its successor already exceeds the cutoff.

Source: posed as an exercise in William Stein, *Elementary Number Theory: Primes,
Congruences, and Secrets*, §3.5, Exercise 3.1, p. 67, using §3.3.2, pp. 58–59,
<https://wstein.org/ent/ent.pdf#page=74>. The distinction between guaranteed and attainable
length and the exact count and boundary words are derived. -/
public theorem base_twenty_seven_letter_capacity_at_ten_to_twenty :
    (∀ n,(∀ w : SteinLetterWord n,letterEncoding w<10^20) ↔ n≤13) ∧
    (∀ n,(∃ w : SteinLetterWord n,letterEncoding w<10^20) ↔ n≤14) ∧
    Nat.card {w : SteinLetterWord 14 // letterEncoding w<10^20}=58709497494580289864 ∧
    let last : SteinLetterWord 14 := ![23,17,5,16,14,13,2,25,7,16,0,25,25,25]
    let next : SteinLetterWord 14 := ![23,17,5,16,14,13,2,25,7,16,1,0,0,0]
    letterEncoding last=99999999999999999737 ∧ letterEncoding next=100000000000000000495 ∧
    (∀ w : SteinLetterWord 14,letterEncoding w<10^20 ↔ ¬Pi.Lex (· < ·) (· < ·) last w) ∧
    (∀ w : SteinLetterWord 14,
      ¬(Pi.Lex (· < ·) (· < ·) last w ∧ Pi.Lex (· < ·) (· < ·) w next)) := by
  refine ⟨?_,?_,cardAt,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro n; constructor
    · intro h; by_contra! big; have v := h (fun _ ↦ 25)
      have e := highMono (show 14≤n by omega); have big0 : 10^20≤high 14 := by decide +kernel
      change high n<10^20 at v; omega
    · intro le w; exact (extrema n w).2.trans_lt ((highMono le).trans_lt (by decide +kernel))
  · intro n; constructor
    · rintro ⟨w,hw⟩; by_contra! big
      have e := lowMono (show 15≤n by omega); have lo := (extrema n w).1
      have big0 : 10^20≤low 15 := by decide +kernel
      omega
    · intro le; exact ⟨fun _ ↦ 0,(lowMono le).trans_lt (by decide +kernel)⟩
  · intro w
    have compare : Pi.Lex (· < ·) (· < ·) lastWord w ↔
        (ranking 14 lastWord).val<(ranking 14 w).val :=
      (order 26 0 (by decide) 14 lastWord w).symm.trans (by rw [rankVal,rankVal])
    have ar (x y C : ℕ) (pos : 0<C) (e : y=C-1) : x<C ↔ ¬y<x := by omega
    exact (boundary w).trans ((ar _ _ cut (by decide) rankLast).trans (not_congr compare.symm))
  · intro w
    change ¬(Pi.Lex (· < ·) (· < ·) lastWord w ∧ Pi.Lex (· < ·) (· < ·) w nextWord)
    rintro ⟨h₁,h₂⟩; have a := (order 26 0 (by decide) 14 lastWord w).mpr h₁
    have b := (order 26 0 (by decide) 14 w nextWord).mpr h₂
    have x := rankVal 14 lastWord; have y := rankVal 14 nextWord
    rw [rankLast] at x; rw [rankNext] at y; omega

end MetaMathlibExt
