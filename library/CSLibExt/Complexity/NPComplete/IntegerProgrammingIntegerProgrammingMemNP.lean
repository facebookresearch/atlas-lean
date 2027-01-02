/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegerProgrammingDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
# INTEGER PROGRAMMING belongs to NP

Split signed coordinates into nonnegative parts and add a slack variable for each inequality.
Along the segment from zero to a minimum-sum solution, rounding down gives points whose row
sums lie in a fixed box. Two points with equal row sums would shorten the solution. Counting
the box bounds the binary length of the coordinates. The verifier checks the signed dot
products with binary arithmetic.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntegerProgramming

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private theorem small_nonneg_solution {ι ρ : Type} [Fintype ι] [Fintype ρ]
    (A : ρ → ι → ℤ) (b : ρ → ℤ) (C : ℕ)
    (hA : ∀ r i, |A r i| ≤ (C : ℤ)) (hb : ∀ r, |b r| ≤ (C : ℤ))
    (feas : ∃ x : ι → ℕ, ∀ r, ∑ i, A r i * (x i : ℤ) = b r) :
    ∃ x : ι → ℕ, (∀ r, ∑ i, A r i * (x i : ℤ) = b r) ∧
      ∀ i, x i ≤ (2 * ((Fintype.card ι + 1) * C) + 1) ^ Fintype.card ρ := by
  classical
  let P (s : ℕ) := ∃ x : ι → ℕ, (∀ r, ∑ i, A r i * (x i : ℤ) = b r) ∧ ∑ i, x i = s
  have hex : ∃ s, P s := by
    obtain ⟨x, hx⟩ := feas
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, hmin⟩ := Nat.find_spec hex
  refine ⟨x, hx, fun j => ?_⟩
  let T := x j
  let K := (Fintype.card ι + 1) * C
  change T ≤ (2 * K + 1) ^ Fintype.card ρ
  by_contra! hbig
  have hT : 0 < T := by omega
  have hTz : (0 : ℤ) < T := by exact_mod_cast hT
  -- At coordinate j the rounded point is exactly t. In every row, division with
  -- remainder expresses its row sum as t/T times b plus a bounded rounding error.
  let v (t : Fin (T + 1)) (i : ι) := t.val * x i / T
  let S (t : Fin (T + 1)) (r : ρ) := ∑ i, A r i * (v t i : ℤ)
  have bound (t : Fin (T + 1)) (r : ρ) : |S t r| ≤ (K : ℤ) := by
    let rem (i : ι) := t.val * x i % T
    have he (i : ι) : (T : ℤ) * (v t i : ℤ) + rem i = (t.val : ℤ) * x i := by
      exact_mod_cast Nat.div_add_mod (t.val * x i) T
    have heq : (T : ℤ) * S t r + ∑ i, A r i * (rem i : ℤ) = t.val * b r := by
      dsimp only [S]
      rw [← hx r, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      linear_combination A r i * he i
    have hh : |∑ i, A r i * (rem i : ℤ)| ≤ Fintype.card ι * ((C : ℤ) * T) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply le_trans (Finset.sum_le_sum (g := fun _ => (C : ℤ) * T) ?_)
      · simp
      · intro i _
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        apply mul_le_mul (hA r i) _ (by positivity) (by positivity)
        exact_mod_cast (Nat.mod_lt (t.val * x i) hT).le
    have ht : (t.val : ℤ) ≤ T := by exact_mod_cast Nat.le_of_lt_succ t.isLt
    have hmain := calc
      (T : ℤ) * |S t r| = |(T : ℤ) * S t r| := by rw [abs_mul, abs_of_pos hTz]
      _ = |(t.val : ℤ) * b r - ∑ i, A r i * (rem i : ℤ)| := by congr 1; omega
      _ ≤ |(t.val : ℤ) * b r| + |∑ i, A r i * (rem i : ℤ)| := abs_sub _ _
      _ ≤ (T : ℤ) * C + Fintype.card ι * ((C : ℤ) * T) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact add_le_add (mul_le_mul ht (hb r) (abs_nonneg _) (by positivity)) hh
    dsimp [K]
    nlinarith
  let code (t : Fin (T + 1)) (r : ρ) : Fin (2 * K + 1) :=
    ⟨(S t r + K).toNat, by have := abs_le.mp (bound t r); omega⟩
  obtain ⟨t, u, htu, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt (f := code) (by
    simp only [Fintype.card_fin, Fintype.card_fun]; omega)
  wlog hlt : t < u generalizing t u
  · exact this u t htu.symm hc.symm (lt_of_le_of_ne (le_of_not_gt hlt) htu.symm)
  have hs (r : ρ) : S t r = S u r := by
    have e := congrArg Fin.val (congrFun hc r)
    change (S t r + K).toNat = (S u r + K).toNat at e
    have := abs_le.mp (bound t r)
    have := abs_le.mp (bound u r)
    omega
  have hv (i : ι) : v t i ≤ v u i :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (show t.val ≤ u.val from hlt.le))
  have hu (i : ι) : v u i ≤ x i := by
    calc
      _ ≤ T * x i / T :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ u.isLt))
      _ = _ := Nat.mul_div_cancel_left _ hT
  -- Remove the difference of these two rounded points. Its row sums vanish, and
  -- it is positive at j and lies between zero and x in every coordinate.
  let z (i : ι) := x i - v u i + v t i
  have hz (r : ρ) : ∑ i, A r i * (z i : ℤ) = b r := by
    simp only [z, Nat.cast_add, Nat.cast_sub (hu _), mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hx]
    change b r - S u r + S t r = b r
    rw [hs]; ring
  have hj (t : Fin (T + 1)) : v t j = t.val := Nat.mul_div_cancel _ hT
  have hsum : ∑ i, z i < ∑ i, x i := by
    apply Finset.sum_lt_sum
    · intro i _
      dsimp [z]
      have := hv i
      have := hu i
      omega
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      dsimp only [z]
      rw [hj, hj]
      have := Nat.le_of_lt_succ u.isLt
      change t.val < u.val at hlt
      change u.val ≤ x j at this
      omega
  have := Nat.find_min' hex (show P (∑ i, z i) from ⟨z, hz, rfl⟩)
  omega

private abbrev Coord := ℕ × ℕ
private abbrev Row := List Coord × Coord

private def part (negative : Bool) (a : Coord) : ℕ := if negative then a.2 else a.1

private def unsigned (p q : Bool) (xs ys : List Coord) : ℕ :=
  (List.zipWith (fun a b => part p a * part q b) xs ys).sum

private theorem signed_dot (xs ys : List Coord) :
    dot xs (ys.map toInt) =
      (unsigned false false xs ys : ℤ) + unsigned true true xs ys -
        unsigned false true xs ys - unsigned true false xs ys := by
  induction xs generalizing ys with
  | nil => simp [dot, unsigned]
  | cons a xs ih =>
    cases ys with
    | nil => simp [dot, unsigned]
    | cons b ys =>
      have h := ih ys
      simp [dot, unsigned, part, toInt] at h ⊢
      linarith only [h, show
        ((a.1 : ℤ) - a.2) * ((b.1 : ℤ) - b.2) =
          a.1 * (b.1 : ℤ) + a.2 * (b.2 : ℤ) - a.1 * (b.2 : ℤ) - a.2 * (b.1 : ℤ) by ring]

-- Compare the positive and negative contributions after moving the bound to the left.
private def sideTotal (neg : Bool) (ys : List Coord) (r : Row) : ℕ :=
  part (!neg) r.2 + (unsigned false neg r.1 ys + unsigned true (!neg) r.1 ys)

private def rowOK (objective : Bool) (d : ℕ) (ys : List Coord) (r : Row) : Bool :=
  decide (r.1.length = d) && decide (sideTotal objective ys r ≤ sideTotal (!objective) ys r)

private theorem row_spec (obj : Bool) (d : ℕ) (ys : List Coord) (a : Row) :
    rowOK obj d ys a = true ↔ a.1.length = d ∧
      (if obj then toInt a.2 ≤ dot a.1 (ys.map toInt) else dot a.1 (ys.map toInt) ≤ toInt a.2) := by
  cases obj <;> simp [rowOK, sideTotal, signed_dot, part, toInt] <;> omega

private def check (z : IntegerProgrammingInstance × List Coord) : Bool :=
  decide (z.2.length = z.1.1) && rowOK true z.1.1 z.2 z.1.2.2 &&
    z.1.2.1.all fun r => rowOK false z.1.1 z.2 r

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip in
private theorem polyCheck : PolyRaw check := by
  unfold check rowOK sideTotal unsigned
  simp only [← List.map_uncurry_zip_eq_zipWith, part, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  fun_prop

private def Valid (i : IntegerProgrammingInstance) (ys : List Coord) : Prop :=
  WellFormed i ∧ ys.length = i.1 ∧ (∀ p ∈ i.2.1, dot p.1 (ys.map toInt) ≤ toInt p.2) ∧
    toInt i.2.2.2 ≤ dot i.2.2.1 (ys.map toInt)

private theorem check_spec (i : IntegerProgrammingInstance) (ys : List Coord) :
    check (i, ys) = true ↔ Valid i ys := by
  simp [check, row_spec, Valid, WellFormed, forall_and, and_assoc, and_left_comm, and_comm]

private theorem small_inequalities {ι ρ : Type} [Fintype ι] [Fintype ρ]
    (A : ρ → ι → ℤ) (b : ρ → ℤ) (C : ℕ) (hC : 1 ≤ C)
    (hA : ∀ r i, |A r i| ≤ (C : ℤ)) (hb : ∀ r, |b r| ≤ (C : ℤ))
    (y : ι → ℤ) (hy : ∀ r, ∑ i, A r i * y i ≤ b r) :
    ∃ z : ι → Coord, (∀ r, ∑ i, A r i * toInt (z i) ≤ b r) ∧
      ∀ i, ∀ k : Bool, part k (z i) ≤
        (2 * ((Fintype.card ι + Fintype.card ι + Fintype.card ρ + 1) * C) + 1) ^
          Fintype.card ρ := by
  classical
  let M (r : ρ) : (ι ⊕ ι) ⊕ ρ → ℤ :=
    Sum.elim (Sum.elim (A r) (fun i => -A r i)) (fun s => if s = r then 1 else 0)
  have hm (r j) : |M r j| ≤ (C : ℤ) := by
    rcases j with (i | i) | s
    · exact hA r i
    · simpa [M] using hA r i
    · by_cases e : s = r
      · simpa [M, e] using (show (1 : ℤ) ≤ C by exact_mod_cast hC)
      · simp [M, e]
  have eqn (r : ρ) (x : (ι ⊕ ι) ⊕ ρ → ℕ) :
      ∑ j, M r j * (x j : ℤ) =
        (∑ i, A r i * toInt (x (.inl (.inl i)), x (.inl (.inr i)))) + x (.inr r) := by
    simp [M, Fintype.sum_sum_type, toInt, mul_add, Finset.sum_add_distrib, ite_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  let x : (ι ⊕ ι) ⊕ ρ → ℕ := Sum.elim (Sum.elim (fun i => (y i).toNat)
    (fun i => (-y i).toNat)) (fun r => (b r - ∑ i, A r i * y i).toNat)
  have hx (r : ρ) : ∑ j, M r j * (x j : ℤ) = b r := by
    rw [eqn]
    simp only [x, Sum.elim_inl, Sum.elim_inr, toInt, Int.toNat_sub_toNat_neg,
      Int.toNat_of_nonneg (sub_nonneg.mpr (hy r))]
    omega
  obtain ⟨w, hw, hsmall⟩ := small_nonneg_solution M b C hm hb ⟨x, hx⟩
  refine ⟨fun i => (w (.inl (.inl i)), w (.inl (.inr i))), fun r => ?_, fun i k => ?_⟩
  · rw [← hw r, eqn]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  · cases k
    · simpa [part, Fintype.card_sum] using hsmall (.inl (.inl i))
    · simpa [part, Fintype.card_sum] using hsmall (.inl (.inr i))

private def coeff {m : ℕ} (xs : List Coord) (j : Fin m) : ℤ :=
  toInt (xs.getD j (0, 0))

private theorem dot_ofFn {m : ℕ} (xs : List Coord) (hx : xs.length = m) (y : Fin m → ℤ) :
    dot xs (List.ofFn y) = ∑ j, coeff xs j * y j := by
  rw [dot, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [hx]
  · intro i hi hj
    simp [coeff, hx]

open PolyRaw (length_encode_fst_le length_encode_snd_le length_encode_mem_le
  length_le_encode_list length_encode_list_le length_encode_prod)

private theorem small_cert {i : IntegerProgrammingInstance}
    (hw : WellFormed i) (hf : IntegerProgrammingFeasible i) :
    let N := (bitEncode i).length
    ∃ ys, Valid i ys ∧ (bitEncode ys).length ≤ N * (6 * ((4 * N + 9) * (N + 1) + 1) + 3) := by
  classical
  intro N
  let ρ := Option (Fin i.2.1.length)
  let C := 2 ^ (N + 1)
  let A : ρ → Fin i.1 → ℤ
    | none, j => -coeff i.2.2.1 j
    | some r, j => coeff i.2.1[r.val].1 j
  let b : ρ → ℤ
    | none => -toInt i.2.2.2
    | some r => toInt i.2.1[r.val].2
  have hrowsLen : (bitEncode i.2.1).length ≤ N :=
    (length_encode_fst_le i.2).trans (length_encode_snd_le i)
  have hobjLen : (bitEncode i.2.2).length ≤ N :=
    (length_encode_snd_le i.2).trans (length_encode_snd_le i)
  have hr (r : Fin i.2.1.length) : (bitEncode i.2.1[r.val]).length ≤ N :=
    (length_encode_mem_le (List.getElem_mem r.isLt)).trans hrowsLen
  have magnitude {a : Coord} (ha : (bitEncode a).length ≤ N) : |toInt a| ≤ (C : ℤ) := by
    simp only [length_encode_prod, BinaryNatEncoding.length_bitEncode] at ha
    have hp : a.1 < C := Nat.size_le.mp (by omega)
    have hn : a.2 < C := Nat.size_le.mp (by omega)
    rw [abs_le, toInt]
    omega
  have bound {p : Row} (hp : (bitEncode p).length ≤ N) (hx : p.1.length = i.1) (j : Fin i.1) :
      |coeff p.1 j| ≤ (C : ℤ) := by
    rw [coeff, List.getD_eq_getElem _ _ (hx.symm ▸ j.isLt)]
    exact magnitude ((length_encode_mem_le (List.getElem_mem ..)).trans
      ((length_encode_fst_le p).trans hp))
  have hA (r : ρ) (j : Fin i.1) : |A r j| ≤ (C : ℤ) := by
    cases r with
    | none => exact (abs_neg _).le.trans (bound hobjLen hw.2 j)
    | some r => exact bound (hr r) (hw.1 _ (List.getElem_mem ..)) j
  have hb (r : ρ) : |b r| ≤ (C : ℤ) := by
    cases r with
    | none => exact (abs_neg _).le.trans (magnitude ((length_encode_snd_le _).trans hobjLen))
    | some r => exact magnitude ((length_encode_snd_le _).trans (hr r))
  have spec (y : Fin i.1 → ℤ) :
      (∀ r, ∑ j, A r j * y j ≤ b r) ↔
        (∀ p ∈ i.2.1, dot p.1 (List.ofFn y) ≤ toInt p.2) ∧
          toInt i.2.2.2 ≤ dot i.2.2.1 (List.ofFn y) := by
    constructor
    · intro h
      constructor
      · intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        rw [dot_ofFn _ (hw.1 _ (List.getElem_mem ..))]
        exact h (some ⟨j, hj⟩)
      · have he := h none
        simpa [A, b, neg_mul, Finset.sum_neg_distrib, dot_ofFn _ hw.2] using he
    · rintro ⟨hrows, hobj⟩ (_ | r)
      · simpa [A, b, neg_mul, Finset.sum_neg_distrib, dot_ofFn _ hw.2] using hobj
      · simpa [A, b, dot_ofFn _ (hw.1 _ (List.getElem_mem ..))] using
          hrows i.2.1[r.val] (List.getElem_mem ..)
  obtain ⟨y, hlen, hrows, hobj⟩ := hf
  let f (j : Fin i.1) := y.getD j 0
  have he : List.ofFn f = y := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj hy
      simp [f, List.getElem?_eq_getElem hy]
  have hC : 0 < C := Nat.pow_pos (by decide)
  obtain ⟨z, hz, hsmall⟩ := small_inequalities A b C hC hA hb f
    ((spec f).mpr (by rw [he]; exact ⟨hrows, hobj⟩))
  have hm : i.1 ≤ N := by
    rw [← hw.2]
    exact (length_le_encode_list _).trans ((length_encode_fst_le i.2.2).trans hobjLen)
  let D := (4 * N + 9) * (N + 1) + 1
  have hsize (j : Fin i.1) (k : Bool) : (part k (z j)).size ≤ D := by
    have hrows := (length_le_encode_list _).trans hrowsLen
    have H := hsmall j k
    simp only [ρ, Fintype.card_fin, Fintype.card_option] at H
    have hn : 3 * N + 2 ≤ 2 ^ (3 * N + 2) := (Nat.lt_two_pow_self).le
    have hbase : 2 * ((i.1 + i.1 + (i.2.1.length + 1) + 1) * C) + 1 ≤ 2 ^ (4 * N + 9) := by
      have hn' : i.1 + i.1 + (i.2.1.length + 1) + 1 ≤ 2 ^ (3 * N + 2) := by omega
      have hprod := Nat.mul_le_mul_right C hn'
      change _ ≤ _ * 2 ^ (N + 1) at hprod
      rw [← pow_add] at hprod
      have he' : 4 * N + 9 = ((3 * N + 2) + (N + 1)) + 6 := by omega
      rw [he', pow_add]
      have hp : 0 < 2 ^ (3 * N + 2 + (N + 1)) := by positivity
      omega
    apply Nat.size_le.mpr
    unfold D
    rw [pow_succ]
    apply lt_of_le_of_lt H
    have hpow := Nat.pow_le_pow_left hbase (i.2.1.length + 1)
    rw [← pow_mul] at hpow
    have hdeg : (4 * N + 9) * (i.2.1.length + 1) ≤ (4 * N + 9) * (N + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hfin := hpow.trans (Nat.pow_le_pow_right (by decide) hdeg)
    have hpos : 0 < 2 ^ ((4 * N + 9) * (N + 1)) := by positivity
    omega
  refine ⟨List.ofFn z, ?_, ?_⟩
  · have hh := (spec (fun j => toInt (z j))).mp hz
    simpa [Valid, hw, List.map_ofFn, Function.comp_def] using hh
  · have hlen := length_encode_list_le (List.ofFn z) (3 * D + 1) fun a ha => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      have hp : (z j).1.size ≤ D := hsize j false
      have hn : (z j).2.size ≤ D := hsize j true
      simp only [length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    rw [List.length_ofFn, show 2 * (3 * D + 1) + 1 = 6 * D + 3 by omega] at hlen
    exact hlen.trans (Nat.mul_le_mul_right _ hm)

/-- **INTEGER PROGRAMMING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem integerProgramming_mem_NP :
    integerProgrammingDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hcRow := polyCanonical_prod (polyCanonical_list hc) hc
  have hdRow := polyDecodable_prod (polyDecodable_list hd) hd
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ IntegerProgrammingFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hcRow) hcRow))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hdRow) hdRow))
    (polyCanonical_list hc) (polyDecodable_list hd) ?_ polyCheck ?_
    (Polynomial.X * (6 * ((4 * Polynomial.X + 9) * (Polynomial.X + 1) + 1) + 3)) ?_
  · intro s
    cases hs : bitDecode (α := IntegerProgrammingInstance) s <;> simp [integerProgrammingDec, hs]
  · intro i ys h
    obtain ⟨hw, hlen, hrows, hobj⟩ := (check_spec i ys).mp h
    exact ⟨hw, ys.map toInt, by simpa using hlen, hrows, hobj⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨ys, hv, hlen⟩ := small_cert hw hf
    exact ⟨ys, (check_spec i ys).mpr hv, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.IntegerProgramming
