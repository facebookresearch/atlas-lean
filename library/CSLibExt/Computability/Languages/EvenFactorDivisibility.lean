/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Congruences.Minimality
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-! # State complexity of binary divisibility -/

@[expose] public section

namespace Cslib.Language

-- Keep the language expression local; the public results concern the even-factor quotient.
private abbrev binaryMultiples (m : ℕ) : Language (Fin 2) :=
  {w | m ∣ Nat.ofDigits 2 (w.reverse.map Fin.val)}

namespace EvenFactorDivisibility

private abbrev val (w : List (Fin 2)) := Nat.ofDigits 2 (w.reverse.map Fin.val)

private theorem val_append (u v : List (Fin 2)) :
    val (u ++ v) = 2 ^ v.length * val u + val v := by
  simp [val, Nat.ofDigits_append, Nat.add_comm]

private theorem val_snoc (u : List (Fin 2)) (b : Fin 2) :
    val (u ++ [b]) = 2 * val u + b.val := by
  simp [val, Nat.ofDigits_cons, Nat.add_comm]

private theorem exists_bits (l n : ℕ) (hn : n < 2 ^ l) : ∃ w, w.length = l ∧ val w = n := by
  induction l generalizing n with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    change 0 = n
    simpa using (show n = 0 by simpa using hn).symm
  | succ l ih =>
    have hq : n / 2 < 2 ^ l := by rw [pow_succ] at hn; omega
    obtain ⟨u, hu, hv⟩ := ih _ hq
    refine ⟨u ++ [⟨n % 2, Nat.mod_lt _ (by decide)⟩], by simp [hu], ?_⟩
    rw [val_snoc, hv]
    change 2 * (n / 2) + n % 2 = n
    omega

private abbrev Same (d k x y : ℕ) : Prop :=
  x ≡ y [MOD d] ∧ ∀ i ≤ k, (2 ^ i * d ∣ x ↔ 2 ^ i * d ∣ y)

private theorem same_step {d k x y : ℕ} (h : Same d k x y) (b : Fin 2) :
    Same d k (2 * x + b.val) (2 * y + b.val) := by
  have hm := (h.1.mul_left 2).add_right b.val
  refine ⟨hm, ?_⟩
  intro i hi
  cases i with
  | zero => simpa using hm.dvd_iff (dvd_refl d)
  | succ i =>
    have he : 2 ^ (i + 1) * d = 2 * (2 ^ i * d) := by rw [pow_succ]; ac_rfl
    rw [he]
    have hb : b.val = 0 ∨ b.val = 1 := by have := b.isLt; omega
    rcases hb with hb | hb <;> rw [hb]
    · simpa [Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] using h.2 i (by omega)
    · have no (z : ℕ) : ¬ 2 * (2 ^ i * d) ∣ 2 * z + 1 := fun hh => by
        have := (Nat.dvd_mul_right 2 _).trans hh
        omega
      exact iff_of_false (no x) (no y)

-- A nonzero residue is stored on the left. On the right, record the largest surviving
-- divisibility test, including level zero and capping at k.
private abbrev State (d k : ℕ) := Fin (d - 1) ⊕ Fin (k + 1)

private def rep {d k : ℕ} : State d k → ℕ
  | .inl r => r.val + 1
  | .inr s => 2 ^ s.val * d

private def classify (d k : ℕ) (hd : 0 < d) (x : ℕ) : State d k :=
  if hx : d ∣ x then .inr ⟨Nat.findGreatest (fun i => 2 ^ i * d ∣ x) k,
    Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩
  else .inl ⟨x % d - 1, by
    have hr := Nat.mod_lt x hd
    have hn : x % d ≠ 0 := fun e => hx (Nat.dvd_of_mod_eq_zero e)
    omega⟩

private theorem power_test {d : ℕ} (hd : 0 < d) (i j : ℕ) :
    2 ^ i * d ∣ 2 ^ j * d ↔ i ≤ j := by
  rw [Nat.mul_dvd_mul_iff_right hd, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]

private theorem same_class (d k : ℕ) (hd : 0 < d) (x : ℕ) :
    Same d k x (rep (classify d k hd x)) := by
  unfold classify
  split
  · rename_i hx
    let g := Nat.findGreatest (fun i => 2 ^ i * d ∣ x) k
    change Same d k x (2 ^ g * d)
    refine ⟨hx.modEq_zero_nat.trans (Nat.dvd_mul_left d _).zero_modEq_nat, ?_⟩
    intro i hi
    rw [power_test hd]
    refine ⟨Nat.le_findGreatest (P := fun i => 2 ^ i * d ∣ x) hi, fun hig => ?_⟩
    have hg : 2 ^ g * d ∣ x := Nat.findGreatest_spec (P := fun i => 2 ^ i * d ∣ x)
      (Nat.zero_le k) (by simpa using hx)
    exact ((power_test hd i g).2 hig).trans hg
  · rename_i hx
    have hr : x % d ≠ 0 := fun he => hx (Nat.dvd_of_mod_eq_zero he)
    change Same d k x (x % d - 1 + 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ x % d)]
    have hm := (Nat.mod_modEq x d).symm
    refine ⟨hm, fun i _ => iff_of_false (fun h => hx ((Nat.dvd_mul_left d _).trans h))
      (fun h => hx ((hm.dvd_iff (dvd_refl d)).2 ((Nat.dvd_mul_left d _).trans h)))⟩

private def machine (d k : ℕ) (hd : 0 < d) : DFA (Fin 2) (State d k) where
  start := classify d k hd 0
  step s b := classify d k hd (2 * rep s + b.val)
  accept := {s | 2 ^ k * d ∣ rep s}

private theorem machine_correct (d k : ℕ) (hd : 0 < d) :
    (machine d k hd).accepts = binaryMultiples (2 ^ k * d) := by
  ext w
  suffices h : Same d k (val w) (rep ((machine d k hd).eval w)) from (h.2 k le_rfl).symm
  induction w using List.reverseRecOn with
  | nil => exact same_class d k hd 0
  | append_singleton w b ih =>
    rw [val_snoc, DFA.eval_append_singleton]
    have h := same_step ih b
    have h' := same_class d k hd (2 * rep ((machine d k hd).eval w) + b.val)
    exact ⟨h.1.trans h'.1, fun i hi => (h.2 i hi).trans (h'.2 i hi)⟩

-- Among all suffixes, two kinds suffice: a residue correction followed by k zeroes,
-- and a string of zeroes alone. The latter probes each level of the capped depth.
private theorem recover {d k x y : ℕ} (hd : Odd d)
    (h : ∀ l t : ℕ, t < 2 ^ l → (2 ^ k * d ∣ 2 ^ l * x + t ↔ 2 ^ k * d ∣ 2 ^ l * y + t)) :
    Same d k x y := by
  constructor
  · let r := d - (2 ^ d * x) % d
    have hr : r < 2 ^ d := (Nat.sub_le _ _).trans_lt Nat.lt_two_pow_self
    have hx : d ∣ 2 ^ d * x + r := by
      apply Nat.modEq_zero_iff_dvd.mp
      have hm := (Nat.mod_modEq (2 ^ d * x) d).symm.add_right r
      have he : (2 ^ d * x) % d + r = d := Nat.add_sub_of_le (Nat.mod_lt _ hd.pos).le
      rw [he] at hm
      exact hm.trans Nat.modulus_modEq_zero
    have lift (z : ℕ) : 2 ^ (k + d) * z + 2 ^ k * r = 2 ^ k * (2 ^ d * z + r) := by
      rw [pow_add]; ring
    have both := h (k + d) (2 ^ k * r) (by
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hr (by positivity))
    simp only [lift, Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ k)] at both
    have hm := hx.modEq_zero_nat.trans (both.mp hx).zero_modEq_nat
    exact Nat.ModEq.cancel_left_of_coprime (hd.coprime_two_right.pow_right d)
      (Nat.ModEq.add_right_cancel' r hm)
  · intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    have fac : 2 ^ (i + j) * d = 2 ^ j * (2 ^ i * d) := by rw [pow_add]; ac_rfl
    simpa only [fac, Nat.add_zero, Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ j)] using
      h j 0 (by positivity)

/-- **Suffixes distinguish residues and capped divisibility levels.** Fix an odd positive $d$
and a natural number $k$. Interpret binary words most significant digit first, allowing leading
zeroes and giving the empty word value zero. For words with values $x,y$, every common suffix
gives the same divisibility decision modulo $2^k d$ exactly when $x\equiv y\pmod d$ and, for each
$0\le i\le k$, either both or neither of $x,y$ are multiples of $2^i d$.

A nonzero residue modulo $d$ needs no further information. In residue zero the distinguishing
quantity is the largest $i\le k$ with $2^i d\mid x$; it equals $k$ at $x=0$.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3,
Exercise 1(j), p. 21 of Lecture 3 (PDF p. 56),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a DFA for binary multiples of seven. The suffix equivalence for modulus
$2^k d$ with $d$ odd, allowing padding and assigning zero to the empty word, is proved here. -/
theorem nerode_iff {d : ℕ} (hd : Odd d) (k : ℕ) (u v : List (Fin 2)) :
    nerodeRel ({w | 2 ^ k * d ∣ Nat.ofDigits 2 (w.reverse.map Fin.val)} : Language (Fin 2)) u v ↔
      Nat.ofDigits 2 (u.reverse.map Fin.val) ≡ Nat.ofDigits 2 (v.reverse.map Fin.val) [MOD d] ∧
        ∀ i ≤ k, (2 ^ i * d ∣ Nat.ofDigits 2 (u.reverse.map Fin.val) ↔
          2 ^ i * d ∣ Nat.ofDigits 2 (v.reverse.map Fin.val)) := by
  change nerodeRel (binaryMultiples (2 ^ k * d)) u v ↔ Same d k (val u) (val v)
  rw [nerodeRel_iff]
  constructor
  · intro h
    apply recover hd
    intro l a ha
    obtain ⟨w, hw, hv⟩ := exists_bits l a ha
    have hh := h w
    change (2 ^ k * d ∣ val (u ++ w)) ↔ (2 ^ k * d ∣ val (v ++ w)) at hh
    simpa only [val_append, hw, hv] using hh
  · intro h w
    suffices hh : Same d k (val (u ++ w)) (val (v ++ w)) from hh.2 k le_rfl
    induction w using List.reverseRecOn with
    | nil => simpa using h
    | append_singleton w b ih =>
      simpa only [← List.append_assoc, val_snoc] using same_step ih b

private theorem eq_of_rep_same {d k : ℕ} (hd : 0 < d) {s t : State d k}
    (h : Same d k (rep s) (rep t)) : s = t := by
  have nz (r : Fin (d-1)) : ¬ d ∣ r.val+1 :=
    Nat.not_dvd_of_pos_of_lt (by omega) (by have := r.isLt; omega)
  cases s with
  | inl r =>
    cases t with
    | inl q =>
      have he := h.1.eq_of_lt_of_lt (by change r.val+1 < d; have := r.isLt; omega)
        (by change q.val+1 < d; have := q.isLt; omega)
      exact congrArg Sum.inl (Fin.ext (Nat.add_right_cancel he))
    | inr j => exact (nz r ((h.1.dvd_iff (dvd_refl d)).2 (Nat.dvd_mul_left _ _))).elim
  | inr i =>
    cases t with
    | inl q => exact (nz q ((h.1.dvd_iff (dvd_refl d)).1 (Nat.dvd_mul_left _ _))).elim
    | inr j =>
      have hij := (h.2 i.val (Nat.le_of_lt_succ i.isLt)).1 (dvd_refl _)
      have hji := (h.2 j.val (Nat.le_of_lt_succ j.isLt)).2 (dvd_refl _)
      exact congrArg Sum.inr (Fin.ext (le_antisymm ((power_test hd _ _).1 hij)
        ((power_test hd _ _).1 hji)))

private theorem lower_bound {d k : ℕ} (hd : Odd d) {n : ℕ} (M : DFA (Fin 2) (Fin n))
    (hM : M.accepts = binaryMultiples (2 ^ k * d)) : d + k ≤ n := by
  classical
  choose pre _ hpre using fun s : State d k => exists_bits (rep s) (rep s) Nat.lt_two_pow_self
  let f (s : State d k) := M.eval (pre s)
  have inj : Function.Injective f := by
    intro s t he
    apply eq_of_rep_same hd.pos
    have hr := nerodeRel_of_eval_eq M he
    rw [hM, nerode_iff hd] at hr
    change Same d k (val (pre s)) (val (pre t)) at hr
    simpa only [hpre] using hr
  have hb := Fintype.card_le_of_injective f inj
  simp only [State, Fintype.card_sum, Fintype.card_fin] at hb
  have := hd.pos
  omega

/-- **Minimum state count for binary divisibility.** Let $d$ be an odd positive integer and
$k$ a natural number. Among complete DFAs on the binary digits recognizing divisibility by
$2^k d$, the least number of states is $d+k$, counting the start state. Inputs are read most
significant digit first, with arbitrary leading zeroes, and the empty input denotes zero.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3,
Exercise 1(j), p. 21 of Lecture 3 (PDF p. 56),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for recognition of binary multiples of seven, not for the smallest machine.
The exact $d+k$ state minimum for modulus $2^k d$ with $d$ odd and the stated numeral
conventions is proved here. -/
theorem isLeast_stateCount {d : ℕ} (hd : Odd d) (k : ℕ) :
    IsLeast {n : ℕ | ∃ M : DFA (Fin 2) (Fin n), M.accepts =
      {w | 2 ^ k * d ∣ Nat.ofDigits 2 (w.reverse.map Fin.val)}}
      (d + k) := by
  classical
  have hcard : Fintype.card (State d k) = d + k := by
    simp only [State, Fintype.card_sum, Fintype.card_fin]
    have := hd.pos
    omega
  refine ⟨⟨DFA.reindex (Fintype.equivFinOfCardEq hcard) (machine d k hd.pos), ?_⟩,
    fun _ ⟨M, hM⟩ => lower_bound hd M hM⟩
  rw [DFA.accepts_reindex, machine_correct]

end EvenFactorDivisibility

end Cslib.Language
