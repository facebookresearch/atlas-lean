/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Finite diagonal classes of the Fibonacci map at factorial moduli
-/

namespace FactorialFibonacciLifts
open Nat Finset
private def fb (m : ℕ) : ℕ → ZMod m × ZMod m :=
  Nat.binaryRec (0, 1) fun b _ p =>
    if b then (p.2 ^ 2 + p.1 ^ 2, p.2 * (2 * p.1 + p.2))
    else (p.1 * (2 * p.2 - p.1), p.2 ^ 2 + p.1 ^ 2)

private lemma fbBit (m n : ℕ) (b : Bool) :
    fb m (Nat.bit b n) =
      (let p := fb m n
      if b then (p.2 ^ 2 + p.1 ^ 2, p.2 * (2 * p.1 + p.2))
      else (p.1 * (2 * p.2 - p.1), p.2 ^ 2 + p.1 ^ 2)) := by
  rw [fb, Nat.binaryRec_eq]
  · rfl
  · simp

private lemma fbEq (m n : ℕ) : fb m n = ((fib n : ZMod m), (fib (n + 1) : ZMod m)) := by
  refine Nat.binaryRec ?_ ?_ n
  · simp [fb]
  · intro b k ih; rw [fbBit, ih]
    have le : fib k ≤ 2 * fib (k + 1) := by have := fib_le_fib_succ (n := k); omega
    cases b <;>
      simp [Nat.bit, fib_two_mul, fib_two_mul_add_one, fib_two_mul_add_two,
        Nat.cast_sub le]

private def ok (m n : ℕ) : Bool :=
  decide ((fb m n).1 = (n : ZMod m))

private lemma okIff (m n : ℕ) : ok m n = true ↔ fib n ≡ n [MOD m] := by
  simp only [ok, decide_eq_true_eq, fbEq]; exact ZMod.natCast_eq_natCast_iff ..

private lemma periodic {m : ℕ} (h : fb m m = (0, 1)) (n : ℕ) :
    fib (n + m) ≡ fib n [MOD m] ∧ fib (n + m + 1) ≡ fib (n + 1) [MOD m] := by
  rw [fbEq] at h
  induction n with
  | zero =>
    rw [zero_add]; constructor
    · exact (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using congrArg Prod.fst h)
    · exact (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using congrArg Prod.snd h)
  | succ n ih =>
    rw [show n + 1 + m = n + m + 1 by
    omega]
    exact ⟨ih.2, by rw [fib_add_two, fib_add_two]; exact ih.1.add ih.2⟩

private lemma red {m : ℕ} (hm : fb m m = (0, 1)) (n : ℕ) : fib n ≡ fib (n % m) [MOD m] := by
  have f : Function.Periodic (fun x => fib x % m) m := fun x => (periodic hm x).1
  have e : (fib (n % m + (n / m) * m)) % m = fib (n % m) % m := (f.nsmul (n / m)) (n % m)
  rwa [Nat.mul_comm (n / m), Nat.mod_add_div] at e

private def kids (m q x : ℕ) : List ℕ :=
  ((List.range q).map fun d => x + m * d).filter (ok (m * q))

private lemma memKids {m q x n : ℕ} (mp : 0 < m) (hx : x < m) :
    n ∈ kids m q x ↔ n < m * q ∧ n % m = x ∧ fib n ≡ n [MOD m * q] := by
  simp only [kids, List.mem_filter, List.mem_map, List.mem_range, okIff]; constructor
  · rintro ⟨⟨j, h, rfl⟩, e⟩
    refine ⟨?_, by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx], e⟩
    nlinarith [Nat.mul_le_mul_left m (show j + 1 ≤ q by omega)]
  · rintro ⟨h, rfl, e⟩
    exact
      ⟨⟨n / m, (Nat.div_lt_iff_lt_mul mp).mpr (by simpa [mul_comm] using h),
          Nat.mod_add_div ..⟩,
        e⟩

private def good (m : ℕ) (L : List ℕ) : Prop :=
  ∀ n, n ∈ L ↔ n < m ∧ fib n ≡ n [MOD m]

private lemma step {m q : ℕ} {L : List ℕ} (mp : 0 < m) (p : fb m m = (0, 1))
    (h : good m L) : good (m * q) (L.flatMap (kids m q)) := by
  intro n; rw [List.mem_flatMap]; constructor
  · rintro ⟨x, hx, nn⟩; have z := (memKids mp ((h x).mp hx).1).mp nn; exact ⟨z.1, z.2.2⟩
  · rintro ⟨lt, e⟩; have v := e.of_dvd (dvd_mul_right m q)
    have eq := (red p n).symm.trans (v.trans (Nat.mod_modEq n m).symm)
    exact
      ⟨n % m, (h _).mpr ⟨Nat.mod_lt _ mp, eq⟩,
        (memKids mp (Nat.mod_lt _ mp)).mpr ⟨lt, rfl, e⟩⟩

private def full (m : ℕ) : Finset ℕ :=
  (range m).filter (fun x => fib x ≡ x [MOD m])

private lemma tabFin {m : ℕ} {L : List ℕ} (h : good m L) : full m = L.toFinset := by
  ext n; simp only [full, mem_filter, mem_range, List.mem_toFinset]; exact (h n).symm

private def tables : Fin 9 → List ℕ :=
  ![[0, 1, 5], [0, 1, 25, 49, 73, 97, 5, 29, 53, 77, 101],
    [0, 1, 145, 289, 433, 577, 5, 149, 293, 437, 581],
    [0, 1, 3025, 1009, 4033, 2017, 5, 3029, 1013, 4037, 2021],
    [0, 1, 8065, 16129, 24193, 32257, 5, 8069, 16133, 24197, 32261],
    [0, 1, 290305, 217729, 145153, 72577, 5, 290309, 217733, 145157, 72581],
    [0, 1, 725761, 1451521, 2177281, 2903041, 290305, 1016065, 1741825, 2467585, 3193345,
      580609, 1306369, 2032129, 2757889, 3483649, 5, 725765, 1451525, 2177285, 2903045,
      290309, 1016069, 1741829, 2467589, 3193349, 435461, 1161221, 1886981, 2612741,
      3338501],
    [0, 1, 7983361, 15966721, 23950081, 31933441, 36578305, 4644865, 12628225, 20611585,
      28594945, 22353409, 30336769, 38320129, 6386689, 14370049, 5, 7983365, 15966725,
      23950085, 31933445, 25691909, 33675269, 1741829, 9725189, 17708549, 11321861,
      19305221, 27288581, 35271941, 3338501],
    [0, 1, 287400961, 95800321, 383201281, 191600641, 36578305, 323979265, 132378625,
      419779585, 228178945, 421521409, 229920769, 38320129, 325721089, 134120449, 5,
      287400965, 95800325, 383201285, 191600645, 384943109, 193342469, 1741829, 289142789,
      97542149, 250822661, 59222021, 346622981, 155022341, 442423301]]

private abbrev modulus (i : Fin 9) :=
  (i.val + 4).factorial

private lemma periods (i : Fin 9) : fb (modulus i) (modulus i) = (0, 1) :=
  (by decide +kernel : ∀ i : Fin 9, fb (modulus i) (modulus i) = (0, 1)) i

private lemma base : good 24 (tables 0) := by
  intro n; constructor
  · intro h; change n ∈ [0, 1, 5] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide
  · rintro ⟨p, q⟩; let i : Fin 24 := ⟨n, p⟩
    exact
      (by decide +kernel : ∀ i : Fin 24, fib i.val ≡ i.val [MOD 24] → i.val ∈ tables 0) i
        q

private lemma data (i : Fin 8) :
    (tables i.castSucc).flatMap (kids (modulus i.castSucc) (i.val + 5)) = tables i.succ :=
  by fin_cases i <;> decide +kernel

private lemma complete (i : Fin 9) : good (modulus i) (tables i) := by
  induction i using Fin.induction with
  | zero => exact base
  | succ i ih =>
    have h := step (q := i.val + 5) (factorial_pos _) (periods _) ih
    rw [data] at h; convert h using 1; dsimp [modulus]; rw [factorial_succ]; ring

private def degree (T : Finset ℕ) (m x : ℕ) : ℕ :=
  (T.filter fun y => y % m = x).card

private def freq (P T : Finset ℕ) (m d : ℕ) : ℕ :=
  (P.filter fun x => degree T m x = d).card

private lemma hist (i : Fin 8) (d : ℕ) :
    freq (full (modulus i.castSucc)) (full (modulus i.succ)) (modulus i.castSucc) d =
      if d = 0 then (if i.val = 5 then 4 else 0)
      else
        if d = 1 then (if i.val = 0 ∨ i.val = 5 then 1 else if i.val < 5 then 11 else 31)
        else if d = 5 then (if i.val = 0 then 2 else if i.val = 5 then 6 else 0) else 0 := by
  rw [tabFin (complete _), tabFin (complete _)]; by_cases h : d = 0 ∨ d = 1 ∨ d = 5
  · rcases h with rfl | rfl | rfl <;> fin_cases i <;> decide +kernel
  · have z :
      (∀ i : Fin 8,
        ∀ x ∈ (tables i.castSucc).toFinset,
          degree (tables i.succ).toFinset (modulus i.castSucc) x ∈
            ([0, 1, 5] : List ℕ)) :=
      by decide +kernel
    have empty :
      ((tables i.castSucc).toFinset.filter fun x =>
          degree (tables i.succ).toFinset (modulus i.castSucc) x = d) =
        ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro x; rw [mem_filter]; rintro ⟨hx, e⟩
      have t := z i x hx; rw [e] at t; exact h (by simpa using t)
    simp [freq, empty, show d ≠ 0 by tauto, show d ≠ 1 by tauto, show d ≠ 5 by tauto]

/-- **Fixed classes of the Fibonacci map at factorial moduli.**
For $4\le k\le12$, put $M=k!$ and let $T_k$ contain the integers $0\le x<M$
with $F_x=x\pmod M$. The Fibonacci pair $(F_M,F_{M+1})$ equals $(0,1)$
modulo $M$, so this test depends only on the residue class of $x$.
Starting at $T_4=\{0,1,5\}$, the complete digit rule is
$T_{k+1}=\{x+dM:x\in T_k,\ 0\le d\le k,\ F_{x+dM}=x+dM\pmod{(k+1)!}\}$.
The successive sizes are $3,11,11,11,11,11,31,31,31$. From $4!$ to $5!$,
one class has one child and two have five. From $9!$ to $10!$, four
classes have no child, one has one, and six have five. In every other
transition through $12!$, each class has exactly one child.

Source: H. W. Lenstra, Jr., [Profinite Fibonacci numbers](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/2006a/art.pdf#page=18),
pp. 16–18. The article describes factorial digits and profinite fixed points.
The counts here refer only to finite congruences. -/
public theorem finite_fibonacci_fixed_point_lifts_through_twelve_factorial :
    let m (i : Fin 9) := (i.val + 4).factorial
    let S (i : Fin 9) := (range (m i)).filter fun x => fib x ≡ x [MOD m i]
    S 0 = {0, 1, 5} ∧
      (∀ i : Fin 9,
          (S i).card = (![3, 11, 11, 11, 11, 11, 31, 31, 31] : Fin 9 → ℕ) i ∧
            (∀ n : ℕ, fib (n + m i) ≡ fib n [MOD m i]) ∧
              ∀ n : ℕ, n % (m i) ∈ S i ↔ fib n ≡ n [MOD m i]) ∧
        (∀ i : Fin 8,
            ∀ n : ℕ,
              n ∈ S i.succ ↔
                ∃ x ∈ S i.castSucc,
                  ∃ d : ℕ,
                    d < i.val + 5 ∧ n = x + m i.castSucc * d ∧ fib n ≡ n [MOD m i.succ]) ∧
          ∀ (i : Fin 8) (d : ℕ),
            ((S i.castSucc).filter fun x =>
                  ((S i.succ).filter fun y => y % m i.castSucc = x).card = d).card =
              if d = 0 then (if i.val = 5 then 4 else 0)
              else
                if d = 1 then
                  (if i.val = 0 ∨ i.val = 5 then 1 else if i.val < 5 then 11 else 31)
                else
                  if d = 5 then (if i.val = 0 then 2 else if i.val = 5 then 6 else 0)
                  else 0 := by
  intro m S; refine ⟨?_, ?_, ?_, hist⟩
  · change full (modulus 0) = _; rw [tabFin (complete _)]; decide
  · intro i; change (full _).card = _ ∧ _; rw [tabFin (complete i)]
    refine
      ⟨(by decide +kernel :
            ∀ i : Fin 9,
              (tables i).toFinset.card =
                (![3, 11, 11, 11, 11, 11, 31, 31, 31] : Fin 9 → ℕ) i)
          i,
        fun n => (periodic (periods i) n).1, ?_⟩
    intro n; change n % modulus i ∈ full (modulus i) ↔ fib n ≡ n [MOD modulus i]
    simp only [full, mem_filter, mem_range,
      (show n % modulus i < modulus i from Nat.mod_lt _ (factorial_pos _)), true_and]
    have e := red (periods i) n; have a := Nat.mod_modEq n (modulus i)
    exact ⟨fun h => e.trans (h.trans a), fun h => e.symm.trans (h.trans a.symm)⟩
  · intro i n; change n ∈ full _ ↔ ∃ _ ∈ full _, _
    rw [tabFin (complete i.succ), tabFin (complete i.castSucc)]
    simp only [List.mem_toFinset, ← data, List.mem_flatMap, kids, List.mem_filter,
      List.mem_map, List.mem_range, okIff]
    have e : modulus i.succ = modulus i.castSucc * (i.val + 5) := by
      change (i.val + 4 + 1).factorial = _; rw [factorial_succ]; dsimp [modulus]; ring
    change
      _ ↔
        ∃ x ∈ tables i.castSucc,
          ∃ d < i.val + 5, n = x + modulus i.castSucc * d ∧ fib n ≡ n [MOD modulus i.succ]
    rw [e]; constructor
    · rintro ⟨x, h, ⟨d, p, rfl⟩, q⟩; exact ⟨x, h, d, p, rfl, q⟩
    · rintro ⟨x, h, d, p, rfl, q⟩; exact ⟨x, h, ⟨d, p, rfl⟩, q⟩


end FactorialFibonacciLifts
