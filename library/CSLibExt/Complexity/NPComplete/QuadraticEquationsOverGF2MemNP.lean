/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticEquationsOverGF2Defs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# ALGEBRAIC EQUATIONS OVER GF[2] with at most two variables per term belongs to NP

A certificate is a list `T` of variable indices, read as the assignment `u` with `uⱼ = 1` for
`j ∈ T` and `uⱼ = 0` otherwise, together with one list of bits per polynomial `Pᵢ`, one bit per
term of `Pᵢ`. The check `check i (T, B)` asks that every term has at most two variables, that
they are distinct and below `n`, that `B` has one bit list per polynomial and each bit list one bit
per term, that each bit is `1` exactly when every variable of its term lies in `T`, and that every
bit list has an even number of ones. The bit of a term is the value of the term under `u`, and the
value of `Pᵢ` under `u` is the number of ones of its bit list, read in `GF[2]`. Only the variables
with value `1` are listed, so the certificate stays short when `n` is large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance whose
  polynomials have a common zero, and a well-formed instance whose polynomials have a common zero
  `u` passes the certificate of `u`, which has at most `11 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le_of_decode`).
* `checkPoly`: the polynomial-time list operations in `PolyRaw` check the terms and the
  paired lists of bits. A fold with a one-bit accumulator computes parity.
* `quadraticEquationsOverGF2_mem_NP`: ALGEBRAIC EQUATIONS OVER GF[2] with at most two variables
  per term belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolyTimeKit
open DecodedInputTests (mem_NP_of_checks)
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check on decoded instances -/

/-- The certificate: the indices `T` of the variables with value `1`, and for each polynomial the
values of its terms. -/
private abbrev Certificate := List ℕ × List (List Bool)

/-- A term is well formed: it has at most two variables, they are distinct, and each is below
`n`. -/
private def termOk (n : ℕ) (t : List ℕ) : Bool :=
  !decide (2 < t.length) && (!decide (t.length = 2) || !decide (t.getD 0 0 = t.getD 1 0)) &&
    t.all fun j => decide (j < n)

/-- Every variable of the term `t` lies in `T`. -/
private def termIsOne (T t : List ℕ) : Bool :=
  t.all fun j => T.any fun k => decide (j = k)

/-- The bits `bs` are the values `termIsOne T t` of the terms `t` of `P`, one per term, and an even
number of them is `true`. -/
private def bitsOk (T : List ℕ) (P : List (List ℕ)) (bs : List Bool) : Bool :=
  (decide (P.length = bs.length) && (P.zip bs).all fun p => decide (p.2 = termIsOne T p.1)) &&
    !bs.foldl xor false

/-- The check of a certificate against a decoded instance. -/
private def check (i : AlgebraicEquationsOverGF2Instance) (c : Certificate) : Bool :=
  i.2.all (fun P => P.all (termOk i.1)) &&
    (decide (i.2.length = c.2.length) && (i.2.zip c.2).all fun p => bitsOk c.1 p.1 p.2)

private theorem termOk_eq_true (n : ℕ) (t : List ℕ) :
    termOk n t = true ↔ t.length ≤ 2 ∧ t.Nodup ∧ ∀ j ∈ t, j < n := by
  match t with
  | [] => simp [termOk]
  | [a] => simp [termOk]
  | [a, b] => simp [termOk]
  | a :: b :: c :: t => simp [termOk]

/-- **The value of a polynomial.** Under an assignment `u` that gives each variable `j` of `P`,
which is below `n`, the value `1` when `j ∈ T` and `0` otherwise, a polynomial `P` whose terms
repeat no variable takes the value in `GF[2]` of the number of its terms whose variables all lie
in `T`. -/
private theorem eval_poly {n : ℕ} {u : Fin n → ZMod 2} {T : List ℕ} {P : List (List ℕ)}
    (hu : ∀ t ∈ P, t.Nodup ∧ ∀ j ∈ t, ∃ h : j < n, u ⟨j, h⟩ = if j ∈ T then 1 else 0) :
    MvPolynomial.eval u (poly n P) = (P.map fun t => if termIsOne T t then 1 else 0).sum := by
  simp only [poly, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨hnd, hval⟩ := hu t ht
  simp only [Function.comp_apply, term, map_list_prod, List.map_map]
  rw [List.map_congr_left (g := fun j => if j ∈ T then (1 : ZMod 2) else 0) fun j hj => ?_,
    ← List.prod_toFinset _ hnd, Finset.prod_boole]
  · simp [termIsOne]
  · obtain ⟨h, hj'⟩ := hval j hj
    simp [var, h, hj']

/-- The number of ones of a bit list, read in `GF[2]`, is its parity: the exclusive or of its
bits. -/
private theorem sum_ite_eq_foldl_xor (bs : List Bool) :
    (bs.map fun b => if b then (1 : ZMod 2) else 0).sum = if bs.foldl xor false then 1 else 0 := by
  suffices h : ∀ q : Bool, (if bs.foldl xor q then (1 : ZMod 2) else 0) =
      (if q then 1 else 0) + (bs.map fun b => if b then (1 : ZMod 2) else 0).sum by
    simpa using (h false).symm
  induction bs with
  | nil => simp
  | cons b bs ih =>
    intro q
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    cases q <;> cases b <;> decide

/-! ### Soundness and completeness of the check -/

/-- **Soundness.** A passing certificate gives a well-formed instance whose polynomials have a
common zero. -/
private theorem check_sound {i : AlgebraicEquationsOverGF2Instance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ AlgebraicEquationsOverGF2Feasible i := by
  obtain ⟨n, Ps⟩ := i
  obtain ⟨T, B⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hterms, hlen, hbits⟩ := h
  have hwf : ∀ P ∈ Ps, ∀ t ∈ P, t.length ≤ 2 ∧ t.Nodup ∧ ∀ j ∈ t, j < n :=
    fun P hP t ht => (termOk_eq_true n t).mp (hterms P hP t ht)
  refine ⟨⟨fun P hP t ht => (hwf P hP t ht).2, fun P hP t ht => (hwf P hP t ht).1⟩,
    fun x => if (x : ℕ) ∈ T then 1 else 0, fun P hP => ?_⟩
  have hP' : P ∈ (Ps.zip B).map Prod.fst := by rwa [List.map_fst_zip hlen.le]
  obtain ⟨⟨P, bs⟩, hmem, rfl⟩ := List.mem_map.mp hP'
  have hb := hbits _ hmem
  simp only [bitsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
    at hb
  obtain ⟨⟨hlen', hzip⟩, hpar⟩ := hb
  have hbs : P.map (termIsOne T) = bs := by
    have h₂ : List.Forall₂ (fun t b => termIsOne T t = b) P bs :=
      List.forall₂_iff_zip.mpr ⟨hlen', fun hp => (hzip _ hp).symm⟩
    rw [← List.forall₂_map_left_iff (f := termIsOne T), List.forall₂_eq_eq_eq] at h₂
    exact h₂
  dsimp only
  rw [eval_poly (T := T) fun t ht =>
    ⟨(hwf _ (List.of_mem_zip hmem).1 t ht).2.1,
      fun j hj => ⟨(hwf _ (List.of_mem_zip hmem).1 t ht).2.2 j hj, rfl⟩⟩]
  have h₃ := sum_ite_eq_foldl_xor bs
  rw [← hbs, List.map_map, hbs, hpar] at h₃
  simpa [Function.comp_def] using h₃

/-- The variables of the instance with value `1` under `u`. -/
private def supportOf (i : AlgebraicEquationsOverGF2Instance) (u : Fin i.1 → ZMod 2) :
    List ℕ :=
  i.2.flatten.flatten.filter fun j => if h : j < i.1 then decide (u ⟨j, h⟩ = 1) else false

/-- The certificate of an assignment: the variables with value `1`, and the values of the
terms. -/
private def certificateOf (i : AlgebraicEquationsOverGF2Instance) (u : Fin i.1 → ZMod 2) :
    Certificate :=
  (supportOf i u, i.2.map fun P => P.map (termIsOne (supportOf i u)))

/-- **Completeness.** A well-formed instance whose polynomials have the common zero `u` passes
the certificate of `u`. -/
private theorem check_complete {i : AlgebraicEquationsOverGF2Instance} (hw : WellFormed i)
    {u : Fin i.1 → ZMod 2} (hu : ∀ P ∈ i.2, MvPolynomial.eval u (poly i.1 P) = 0) :
    check i (certificateOf i u) = true := by
  obtain ⟨n, Ps⟩ := i
  obtain ⟨hnd, hlen2⟩ := hw
  dsimp only at hnd hlen2 hu u ⊢
  set T := supportOf (n, Ps) u with hT
  simp only [check, certificateOf, ← hT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.length_map, true_and]
  refine ⟨fun P hP t ht =>
    (termOk_eq_true n t).mpr ⟨hlen2 P hP t ht, (hnd P hP t ht).1, (hnd P hP t ht).2⟩, ?_⟩
  intro p hp
  rw [← List.map_prod_left_eq_zip] at hp
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hp
  simp only [bitsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map,
    true_and, Bool.not_eq_true']
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [← List.map_prod_left_eq_zip] at hq
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hq
    rfl
  · have hval : (P.map fun t => if termIsOne T t then (1 : ZMod 2) else 0).sum = 0 := by
      rw [← eval_poly (u := u) fun t ht => ⟨(hnd P hP t ht).1, fun j hj => ?_⟩]
      · exact hu P hP
      have hjn := (hnd P hP t ht).2 j hj
      refine ⟨hjn, ?_⟩
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h01 (u ⟨j, hjn⟩) with h0 | h1
      · simp [hT, supportOf, hjn, h0]
      · have hmem : j ∈ T := by
          rw [hT]
          simp only [supportOf, List.mem_filter, List.mem_flatten]
          exact ⟨⟨t, ⟨P, hP, ht⟩, hj⟩, by simp [hjn, h1]⟩
        simp [hmem, h1]
    have h₃ := sum_ite_eq_foldl_xor (P.map (termIsOne T))
    rw [List.map_map] at h₃
    rw [Function.comp_def, hval] at h₃
    cases hf : (P.map (termIsOne T)).foldl xor false
    · rfl
    · rw [hf] at h₃
      exact absurd h₃ (by decide)

/-! ### Polynomial time on decoded inputs -/

private theorem checkPoly : PolyRaw fun z : AlgebraicEquationsOverGF2Instance × Certificate =>
    check z.1 z.2 := by
  unfold check
  apply PolyRaw.and_comp
  · unfold termOk
    fun_prop
  apply PolyRaw.and_comp (by fun_prop)
  apply PolyRaw.all_comp
  · exact (PolyRaw.fst.snd_comp.pair PolyRaw.snd.snd_comp).comp PolyRaw.zip
  unfold bitsOk
  apply PolyRaw.and_comp
  · apply PolyRaw.and_comp (by fun_prop)
    apply PolyRaw.all_comp
    · exact (PolyRaw.snd.fst_comp.pair PolyRaw.snd.snd_comp).comp PolyRaw.zip
    · unfold termIsOne
      fun_prop
  · -- The accumulator of the parity fold always occupies one bit.
    apply PolyRaw.not_comp
    exact ((PolyRaw.const false).pair PolyRaw.snd.snd_comp).comp
      (PolyRaw.foldl (PolyRaw.boolOp xor PolyRaw.fst PolyRaw.snd) 1 (by simp))

/-! ### The certificate is short -/

-- The final estimate follows the private lemma of the same name in
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
/-- **The certificate is short.** The certificate of an assignment for a well-formed instance is
at most `11 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : AlgebraicEquationsOverGF2Instance} (hx : bitDecode x = some i) (hw : WellFormed i)
    (u : Fin i.1 → ZMod 2) :
    (bitEncode (certificateOf i u)).length ≤ 11 * (x.length + 1) ^ 2 := by
  obtain ⟨n, Ps⟩ := i
  obtain ⟨Np, Pr, rfl, hNp, hPr⟩ := decoded_pair_parts hx
  have en : decodeNat Np = n := Option.some.inj hNp
  obtain ⟨hnd, -⟩ := hw
  dsimp only at hnd u ⊢
  set T := supportOf (n, Ps) u with hT
  -- The support lists variables that occur in the instance, each below `n`.
  have hTlen : T.length ≤ Pr.length := by
    refine (List.length_filter_le _ _).trans ?_
    have h₁ := sum_le_of_decode
      (fun P : List (List ℕ) => P.flatten.length) (fun b P hb => by
        rw [List.length_flatten]
        exact sum_le_of_decode List.length
          (fun _ _ ht => decoded_list_length_le ht) hb) hPr
    simpa [List.length_flatten, List.map_flatten, List.sum_flatten, Function.comp_def] using h₁
  have hTsize : ∀ j ∈ T, j.size ≤ n.size := by
    intro j hj
    simp only [hT, supportOf, List.mem_filter, List.mem_flatten] at hj
    obtain ⟨⟨t, ⟨P, hP, ht⟩, hjt⟩, -⟩ := hj
    exact Nat.size_le_size ((hnd P hP t ht).2 j hjt).le
  have hTenc := list_nat_encode_length_le T n.size hTsize
  have hsn : n.size ≤ Np.length + 1 := by
    simpa only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, en] using
      Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  -- One bit list per polynomial, one bit per term.
  have hterms := sum_le_of_decode List.length (fun _ _ hb => decoded_list_length_le hb) hPr
  have hB := length_bitEncode_list_le (l := Ps.map fun P => P.map (termIsOne T))
    (m := 3 * Pr.length) (by
      intro bs hbs
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hbs
      rw [length_bitEncode_bits, List.length_map]
      exact Nat.mul_le_mul_left _ ((List.le_sum_of_mem (List.mem_map_of_mem hP)).trans hterms))
  rw [List.length_map] at hB
  have hPs := decoded_list_length_le hPr
  rw [length_bitEncode_prod]
  change 2 * (bitEncode T).length + 1 +
    (bitEncode (Ps.map fun P => P.map (termIsOne T))).length ≤ _
  simp only [List.length_append, length_delimit]
  have h₄ : T.length * (2 * n.size + 1) ≤ Pr.length * (2 * (Np.length + 1) + 1) :=
    Nat.mul_le_mul hTlen (by omega)
  set X := 2 * Np.length + 1 + Pr.length
  have h₅ : Pr.length * (2 * (Np.length + 1) + 1) ≤ X * (X + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₆ : Ps.length * (2 * (3 * Pr.length) + 1) ≤ X * (6 * X + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **ALGEBRAIC EQUATIONS OVER GF[2] with at most two variables per term belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem quadraticEquationsOverGF2_mem_NP :
    quadraticEquationsOverGF2Dec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ AlgebraicEquationsOverGF2Feasible i)
    (check := fun i c => check i c = true) (fun _ h => h.comp Decodable.isSome)
    (fun _ h => h.comp Decodable.isSome) (Polynomial.C 11 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) ⟨_, polyDecodeThen checkPoly.isPolyTime false, fun h => by simp [h]⟩
    (fun _ _ h => check_sound h) ?_
  · cases hx : bitDecode (α := AlgebraicEquationsOverGF2Instance) x <;>
      simp [quadraticEquationsOverGF2Dec, hx]
  · rintro x i hx ⟨hw, u, hu⟩
    exact ⟨certificateOf i u, check_complete hw hu,
      by simpa using length_certificateOf_le_of_decode hx hw u⟩

end MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2
