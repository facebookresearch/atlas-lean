/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ExistentialPresburgerArithmeticDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Existential Presburger arithmetic belongs to NP

`existentialPresburgerArithmetic_mem_NP` uses a binary assignment as certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExistentialPresburgerArithmetic

section Helpers

open Cslib.Logic.LegacyPL
open NonTautology (parse valuation pushToken)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Atom := List ℕ × ℕ × List ℕ × ℕ
private abbrev Bits := List Bool
private abbrev Inst := ExistentialPresburgerArithmeticInstance

private def dot (a y : List ℕ) := (List.zipWith (· * ·) a y).sum

/-- Round a coordinate down after scaling by the fraction `t / m`. -/
private def part (m t x : ℕ) := t * x / m

private lemma part_le {m t : ℕ} (ht : t ≤ m) (x : ℕ) : part m t x ≤ x := by
  by_cases h : m = 0
  · simp [part, h]
  exact (Nat.div_le_div_right (Nat.mul_le_mul_right x ht)).trans
    (le_of_eq (Nat.mul_div_cancel_left x (by omega)))

private lemma part_mono {s t : ℕ} (h : s ≤ t) (m x : ℕ) :
    part m s x ≤ part m t x :=
  Nat.div_le_div_right (Nat.mul_le_mul_right x h)

private lemma round_bound (a y : List ℕ) {m : ℕ} (hm : 0 < m) (t : ℕ) :
    m * dot a (y.map (part m t)) ≤ t * dot a y ∧
    t * dot a y ≤ m * (dot a (y.map (part m t)) + a.sum) := by
  induction a generalizing y with
  | nil => simp [dot]
  | cons b a ih =>
    cases y with
    | nil => simp [dot]
    | cons x y =>
      obtain ⟨h, k⟩ := ih y
      have l := Nat.mul_le_mul_left b (Nat.div_mul_le_self (t * x) m)
      have u := Nat.mul_le_mul_left b (Nat.le_of_lt (Nat.lt_mul_div_succ (t * x) hm))
      simp only [dot, List.map_cons, List.zipWith_cons_cons, List.sum_cons, part] at *
      constructor <;> nlinarith

/-- Orient each comparison to be true and include its nonnegative slack in the left side. -/
private def orient (p : Atom) (y : List ℕ) : Atom :=
  if atomValue p y then p else (p.2.2.1, p.2.2.2 + 1, p.1, p.2.1)

private def slack (p : Atom) (y : List ℕ) :=
  dot p.2.2.1 y + p.2.2.2 - (dot p.1 y + p.2.1)

private def holds (p : Atom) (y : List ℕ) :=
  dot p.1 y + p.2.1 ≤ dot p.2.2.1 y + p.2.2.2

private lemma orient_iff (p : Atom) (y z : List ℕ) :
    holds (orient p y) z ↔ atomValue p z = atomValue p y := by
  unfold orient
  cases h : atomValue p y <;> simp [holds, dot, atomValue, ← Nat.add_assoc]

private def weight (p : Atom) := p.1.sum + p.2.1 + p.2.2.1.sum + p.2.2.2 + 2

private def leftPart (p : Atom) (y : List ℕ) (m t : ℕ) :=
  dot p.1 (y.map (part m t)) + part m t (slack p y)

private def rightPart (p : Atom) (y : List ℕ) (m t : ℕ) :=
  dot p.2.2.1 (y.map (part m t))

private lemma error_bound (p : Atom) (y : List ℕ) (h : holds p y)
    {m t : ℕ} (hm : 0 < m) (ht : t ≤ m) :
    leftPart p y m t ≤ rightPart p y m t + weight p ∧
    rightPart p y m t ≤ leftPart p y m t + weight p := by
  have he : dot p.1 y + p.2.1 + slack p y = dot p.2.2.1 y + p.2.2.2 :=
    Nat.add_sub_of_le h
  have eq := congrArg (t * ·) he
  obtain ⟨a, b⟩ := round_bound p.1 y hm t
  obtain ⟨c, d⟩ := round_bound p.2.2.1 y hm t
  have u : m * part m t (slack p y) ≤ t * slack p y := Nat.mul_div_le _ _
  have v : t * slack p y ≤ m * (part m t (slack p y) + 1) :=
    (Nat.lt_mul_div_succ _ hm).le
  have e := Nat.mul_le_mul_right p.2.1 ht
  have f := Nat.mul_le_mul_right p.2.2.2 ht
  unfold leftPart rightPart weight
  constructor <;> apply Nat.le_of_mul_le_mul_left _ hm <;> nlinarith

private def shrink (m s t : ℕ) (x : ℕ) := x - part m t x + part m s x

private lemma dot_shrink (a y : List ℕ) {m s t : ℕ} (ht : t ≤ m) :
    dot a (y.map (shrink m s t)) + dot a (y.map (part m t)) =
      dot a y + dot a (y.map (part m s)) := by
  induction a generalizing y with
  | nil => simp [dot]
  | cons b a ih =>
    cases y with
    | nil => simp [dot]
    | cons x y =>
      have e : shrink m s t x + part m t x = x + part m s x := by
        unfold shrink
        have := part_le ht x
        omega
      have k := congrArg (b * ·) e
      have l := ih y
      simp only [dot, List.map_cons, List.zipWith_cons_cons, List.sum_cons, Nat.mul_add] at *
      omega

private lemma sum_shrink {m s t : ℕ} (hs : s < t) (ht : t ≤ m) (y : List ℕ) (hy : m ∈ y) :
    (y.map (shrink m s t)).sum < y.sum := by
  have h (x : ℕ) : shrink m s t x ≤ x := by
    have := part_le ht x
    have := part_mono hs.le m x
    unfold shrink
    omega
  have aux (l : List ℕ) : (l.map (shrink m s t)).sum ≤ l.sum := by
    induction l with
    | nil => exact le_rfl
    | cons x l ih => exact Nat.add_le_add (h x) ih
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hy
  have hm : 0 < m := by omega
  have hm' : shrink m s t m < m := by
    simp only [shrink, part, Nat.mul_div_cancel _ hm]
    omega
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  exact Nat.add_lt_add_of_le_of_lt (aux l) (Nat.add_lt_add_of_lt_of_le hm' (aux r))

private def value (ps : List Atom) (y : List ℕ) (j : ℕ) :=
  atomValue (ps.getD j ([], 0, [], 0)) y

/-- Shift the rounding error by the row weight so the result fits in a natural number. -/
private def score (p : Atom) (y : List ℕ) (m t : ℕ) :=
  leftPart p y m t + weight p - rightPart p y m t

private lemma same_score (p : Atom) (y : List ℕ) (h : holds p y)
    {m s t : ℕ} (hs : s < t) (ht : t ≤ m)
    (he : score p y m s = score p y m t) : holds p (y.map (shrink m s t)) := by
  have hm : 0 < m := by omega
  have a := (error_bound p y h hm (hs.le.trans ht)).2
  have b := (error_bound p y h hm ht).2
  have k := part_le ht (slack p y)
  have l := dot_shrink p.1 y (s := s) ht
  have r := dot_shrink p.2.2.1 y (s := s) ht
  unfold score leftPart rightPart at he
  unfold leftPart rightPart at a b
  unfold slack at *
  unfold holds at *
  omega

/-- On a minimum-sum assignment every coordinate bounds a family of distinct error vectors. -/
private lemma small (ps : List Atom) (y : List ℕ) (d : ℕ)
    (hd : ∀ p ∈ ps, 2 * (weight p + 1) < 2 ^ d) :
    ∃ z : List ℕ, z.length = y.length ∧ value ps z = value ps y ∧
      ∀ m ∈ z, m.size ≤ d * ps.length := by
  classical
  let P (n : ℕ) := ∃ z : List ℕ, z.sum = n ∧ z.length = y.length ∧ value ps z = value ps y
  have ex : ∃ n, P n := ⟨_, y, rfl, rfl, rfl⟩
  obtain ⟨z, hz, hl, hv⟩ := Nat.find_spec ex
  refine ⟨z, hl, hv, fun m hm => Nat.size_le.mpr ?_⟩
  by_cases h0 : m = 0
  · subst m
    exact Nat.two_pow_pos _
  have hp : 0 < m := by omega
  let q (j : Fin ps.length) := orient ps[j.val] z
  have ho (j) : holds (q j) z := (orient_iff _ _ _).mpr rfl
  let f : Fin (m + 1) → Fin ps.length → Fin (2 ^ d) := fun t j =>
    ⟨score (q j) z m t.val, by
      have hw : weight (q j) ≤ weight ps[j.val] + 1 := by
        unfold q orient weight
        split
        · omega
        · simp only
          omega
      have := hd ps[j.val] (List.getElem_mem _)
      have := (error_bound _ _ (ho j) hp (Nat.le_of_lt_succ t.isLt)).1
      unfold score
      omega⟩
  have sep (s t : Fin (m + 1)) (h : s.val < t.val) (e : f s = f t) : False := by
    have ht := Nat.le_of_lt_succ t.isLt
    let w := z.map (shrink m s.val t.val)
    have ew : value ps w = value ps z := by
      funext j
      unfold value
      by_cases hj : j < ps.length
      · rw [List.getD_eq_getElem _ _ hj]
        exact (orient_iff _ _ _).mp (same_score _ _ (ho ⟨j, hj⟩) h ht
          (congrArg Fin.val (congrFun e ⟨j, hj⟩)))
      · simp [List.getD, List.getElem?_eq_none (by omega : ps.length ≤ j), atomValue]
    have hmin := Nat.find_min' ex (m := w.sum) ⟨w, rfl, by simpa [w] using hl, ew.trans hv⟩
    exact (sum_shrink h ht z hm).not_ge (hz.le.trans hmin)
  have hinj : Function.Injective f := by
    intro s t e
    rcases lt_trichotomy s.val t.val with h|h|h
    · exact (sep s t h e).elim
    · exact Fin.ext h
    · exact (sep t s h e.symm).elim
  have hc := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_fun, pow_mul] using hc

/-- Every valid stack ends with a marker. Underflow erases it permanently. -/
private def push (k : ℕ) (v : Bool) (s : Bits) : Bits :=
  let a := s.tail.headD false
  let b := s.headD false
  let binary := if decide (k = 2) then a && b else
    if decide (k = 3) then a || b else !a || b
  if decide (k = 0) then (if s.isEmpty then [] else v :: s)
  else if decide (k = 1) then (if s.tail.isEmpty then [] else (!b) :: s.tail)
  else if s.tail.tail.isEmpty || decide (4 < k) then [] else binary :: s.tail.tail

private def bitsOf (σ : ℕ → Bool) (s : Option (List (Proposition (WithBot ℕ)))) :=
  (s.map fun l => l.map (Proposition.evalBool (valuation σ)) ++ [true]).getD []

private lemma push_eq (σ : ℕ → Bool) (s : Option (List (Proposition (WithBot ℕ)))) (k j : ℕ) :
    push k (σ j) (bitsOf σ s) = bitsOf σ (pushToken s (k, j)) := by
  rcases k with _|_|_|_|_|k <;> rcases s with _|(_|⟨b, _|⟨a, l⟩⟩) <;>
    first | rfl | simp [push, bitsOf, pushToken, Proposition.evalBool, Proposition.neg, valuation]

private def stack (z : Inst × List ℕ) : Bits :=
  z.1.2.2.foldl (fun s t => push t.1 (value z.1.2.1 z.2 t.2) s) [true]

private lemma stack_eq (i : Inst) (y : List ℕ) :
    stack (i, y) = [true, true] ↔
      ∃ E, parse i.2.2 = some E ∧ E.evalBool (valuation (value i.2.1 y)) = true := by
  let σ := value i.2.1 y
  have run : stack (i, y) = bitsOf σ (i.2.2.foldl pushToken (some [])) :=
    List.foldl_hom (bitsOf σ) (g₁ := pushToken) (g₂ := fun s t => push t.1 (σ t.2) s)
      (l := i.2.2) (init := some []) fun s t => push_eq σ s t.1 t.2
  rw [run, parse]
  rcases i.2.2.foldl pushToken (some []) with _|(_|⟨a, _|⟨b, l⟩⟩) <;> simp [bitsOf, σ]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.tail PolyRaw.zip in
private lemma polyStack : PolyRaw stack := by
  have mul (a y : List ℕ) : List.zipWith (· * ·) a y = (a.zip y).map (fun p => p.1 * p.2) := by
    rw [List.map_zip_eq_zipWith]
    rfl
  refine PolyRaw.foldl_delimit (c := fun _ : Inst × List ℕ => [true]) (l := fun z => z.1.2.2)
    (f := fun z => push z.2.2.1 (value z.1.1.2.1 z.1.2 z.2.2.2) z.2.1)
    (PolyRaw.const _) (by fun_prop) ?_ ?_
  · simp only [push, value, atomValue, mul]
    fun_prop
  · intro z s t
    -- A token adds at most one Boolean to the stack.
    simp only [length_bitEncode_bits, PolyRaw.length_encode_prod, push]
    split_ifs <;> simp only [List.length_nil, List.length_cons, List.length_tail] <;> omega

private def verify (z : Inst × List ℕ) :=
  decide (z.2.length = z.1.1) &&
    z.1.2.1.all (fun p => decide (p.1.length = z.1.1) && decide (p.2.2.1.length = z.1.1)) &&
    z.1.2.2.all (fun t => !decide (t.1 = 0) || decide (t.2 < z.1.2.1.length)) &&
    decide (stack z = [true, true])

private lemma polyVerify : PolyRaw verify := by
  have := polyStack
  unfold verify
  fun_prop

private lemma verify_eq (i : Inst) (y : List ℕ) :
    verify (i, y) = true ↔ WellFormed i ∧ y.length = i.1 ∧
      ∃ E, parse i.2.2 = some E ∧ E.evalBool (valuation (value i.2.1 y)) = true := by
  simp only [verify, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, ← imp_iff_not_or, stack_eq, WellFormed]
  constructor
  · rintro ⟨⟨⟨l, hp⟩, hr⟩, E, he, he'⟩
    exact ⟨⟨by simp [he], hr, hp⟩, l, E, he, he'⟩
  · rintro ⟨⟨_, hr, hp⟩, l, he⟩
    exact ⟨⟨⟨l, hp⟩, hr⟩, he⟩

/-- A valid postfix expression starts with an atom, so a coefficient row bounds the arity. -/
private lemma hasAtom {i : Inst} (hi : WellFormed i) : ∃ p, p ∈ i.2.1 := by
  have h := hi.1
  cases ht : i.2.2 with
  | nil => simp [ht, parse] at h
  | cons t ts =>
    have e : t.1 = 0 := by
      by_contra hn
      have aux (l : List (ℕ × ℕ)) : l.foldl pushToken none = none := by
        induction l with
        | nil => rfl
        | cons a l ih => exact ih
      have hp : pushToken (some []) t = none := by
        rcases t with ⟨_|k, j⟩
        · exact (hn rfl).elim
        · rcases k with _|_|_|_|k <;> rfl
      simp [ht, parse, hp, aux] at h
    have hj := hi.2.1 t (by simp [ht]) e
    exact ⟨_, List.getElem_mem hj⟩

private lemma atomBound {p : Atom} {n : ℕ} (h : (bitEncode p).length ≤ n) :
    2 * (weight p + 1) < 2 ^ (n + 3) := by
  have sumBound (l : List ℕ) : (bitEncode l.sum).length ≤ (bitEncode l).length := by
    induction l with
    | nil => decide
    | cons a l ih =>
      rw [List.sum_cons, PolyRaw.encode_cons, List.length_append, length_delimit]
      have := PolyRaw.length_encode_add_le a l.sum
      omega
  have numBound {x : ℕ} (hx : (bitEncode x).length ≤ n) : x < 2 ^ n := by
    rw [BinaryNatEncoding.length_bitEncode] at hx
    exact Nat.size_le.mp hx
  simp only [PolyRaw.length_encode_prod] at h
  have := numBound ((sumBound p.1).trans (by omega))
  have := numBound ((sumBound p.2.2.1).trans (by omega))
  have := numBound (x := p.2.1) (by omega)
  have := numBound (x := p.2.2.2) (by omega)
  rw [pow_add]
  unfold weight
  omega

open Polynomial in
private noncomputable def bound : Polynomial ℕ :=
  X * (C 2 * ((X + C 3) * X) + C 1)

private lemma certificate {i : Inst} (hi : WellFormed i) (y : List ℕ) (hy : y.length = i.1) :
    ∃ z : List ℕ, z.length = i.1 ∧ value i.2.1 z = value i.2.1 y ∧
      (bitEncode z).length ≤ bound.eval (bitEncode i).length := by
  let n := (bitEncode i).length
  have ha : (bitEncode i.2.1).length ≤ n :=
    (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  have hl := (PolyRaw.length_le_encode_list i.2.1).trans ha
  have row (p : Atom) (hp : p ∈ i.2.1) := (PolyRaw.length_encode_mem_le hp).trans ha
  obtain ⟨p, hp⟩ := hasAtom hi
  have hk : i.1 ≤ n := by
    rw [← (hi.2.2 p hp).1]
    exact (PolyRaw.length_le_encode_list p.1).trans
      ((PolyRaw.length_encode_fst_le p).trans (row p hp))
  obtain ⟨z, hz, hv, hs⟩ := small i.2.1 y (n + 3) (fun a h => atomBound (row a h))
  refine ⟨z, hz.trans hy, hv, ?_⟩
  refine (PolyRaw.length_encode_list_le z ((n + 3) * i.2.1.length) ?_).trans ?_
  · simpa only [BinaryNatEncoding.length_bitEncode] using hs
  simp only [bound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  exact Nat.mul_le_mul ((hz.trans hy).le.trans hk) (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (n + 3) hl)) 1)

end Helpers

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop in
/-- **EXISTENTIAL PRESBURGER ARITHMETIC belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem existentialPresburgerArithmetic_mem_NP :
    existentialPresburgerArithmeticDec ∈ Cslib.Complexity.NP := by
  classical
  have c := polyCanonical_nat
  have cl := polyCanonical_list c
  have ca := polyCanonical_prod cl (polyCanonical_prod c (polyCanonical_prod cl c))
  have ci : PolyCanonical Inst := polyCanonical_prod c (polyCanonical_prod
    (polyCanonical_list ca) (polyCanonical_list (polyCanonical_prod c c)))
  have d := polyDecodable_nat
  have dl := polyDecodable_list d
  have da := polyDecodable_prod dl (polyDecodable_prod d (polyDecodable_prod dl d))
  have di : PolyDecodable Inst := polyDecodable_prod d (polyDecodable_prod
    (polyDecodable_list da) (polyDecodable_list (polyDecodable_prod d d)))
  refine mem_NP_of_polyRaw ci di cl dl
    (P := fun i => WellFormed i ∧ ExistentialPresburgerArithmeticFeasible i)
    ?_ polyVerify ?_ bound ?_
  · intro x
    cases hx : bitDecode (α := Inst) x <;> simp [existentialPresburgerArithmeticDec, hx]
  · intro i y h
    obtain ⟨hi, hy, E, hE, he⟩ := (verify_eq i y).mp h
    exact ⟨hi, E, hE, y, hy, he⟩
  · rintro i ⟨hi, E, hE, y, hy, he⟩
    obtain ⟨z, hz, hv, hl⟩ := certificate hi y hy
    refine ⟨z, (verify_eq i z).mpr ⟨hi, hz, E, hE, ?_⟩, hl⟩
    rw [hv]
    exact he

end MetaMathlibExt.Complexity.NPComplete.ExistentialPresburgerArithmetic
