/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2Defs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# ALGEBRAIC EQUATIONS OVER GF[2] belongs to NP

* `algebraicEquationsOverGF2_mem_NP`: ALGEBRAIC EQUATIONS OVER GF[2] belongs to NP.

## Implementation notes

The folds with a one-bit accumulator in `polyRaw_all` and `polyRaw_evenOn` follow a test of
`Cslib.Complexity.PolynomialEncoding.PolyRaw.foldl` in
`CSLibExtTest.Computability.Complexity.PolynomialEncoding.PolyRawTests`, and the proof of
`algebraicEquationsOverGF2_mem_NP` follows the shape of that of `conjunctiveBooleanQuery_mem_NP` in
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check on decoded values -/

-- The certificate is the list of the variables with value `1`. The check `accepts` reads the
-- decoded instance and certificate; it is polynomial-time by the closure properties of raw
-- polynomial-time maps (`Cslib.Complexity.PolynomialEncoding.PolyRaw`), with the distinctness of
-- the variables of a term tested by the public `BanksWinner.nodupRaw`.

/-- Every variable of the term `t` is listed in `T`. -/
private def allIn (T t : List ℕ) : Bool := t.all T.contains

/-- The exclusive or of the bits `allIn T t`, over the terms `t` of `P`, is `false`. -/
private def evenOn (T : List ℕ) (P : List (List ℕ)) : Bool := !(P.map (allIn T)).foldl xor false

/-- The variables of the term `t` are pairwise distinct and below `n`. -/
private def goodTerm (n : ℕ) (t : List ℕ) : Bool := decide t.Nodup && t.all fun j => decide (j < n)

/-- The check of a list `T` against an instance `(n, Ps)`: every term of every polynomial of `Ps`
passes `goodTerm n`, and every polynomial of `Ps` passes `evenOn T`. -/
private def accepts (q : AlgebraicEquationsOverGF2Instance × List ℕ) : Bool :=
  (q.1.2.all fun P => P.all (goodTerm q.1.1)) && q.1.2.all (evenOn q.2)

/-! ### Values of terms and polynomials -/

/-- When each variable `x_j` of the term `t` takes the value `1` for `j ∈ T` and `0` otherwise,
the term takes the value `1` when `allIn T t` holds and `0` otherwise. -/
private theorem eval_term {n : ℕ} {u : Fin n → ZMod 2} {T t : List ℕ}
    (hu : ∀ j ∈ t, MvPolynomial.eval u (var n j) = if j ∈ T then 1 else 0) :
    MvPolynomial.eval u (term n t) = if allIn T t then 1 else 0 := by
  induction t with
  | nil => simp [term, allIn]
  | cons j t ih =>
    have h₁ := hu j List.mem_cons_self
    have h₂ := ih fun k hk => hu k (List.mem_cons_of_mem j hk)
    simp only [term, List.map_cons, List.prod_cons, map_mul] at h₂ ⊢
    rw [h₁, h₂]
    by_cases hj : j ∈ T <;> simp [allIn, hj]

/-- When each variable `x_j` of the polynomial `P` takes the value `1` for `j ∈ T` and `0`
otherwise, the value of `P`, plus `1` when the bit `c` is `true`, is `1` when the exclusive or of
`c` and the bits `allIn T t` over the terms `t` of `P` is `true`, and `0` otherwise. -/
private theorem eval_poly_add {n : ℕ} {u : Fin n → ZMod 2} {T : List ℕ} {P : List (List ℕ)}
    (hu : ∀ t ∈ P, ∀ j ∈ t, MvPolynomial.eval u (var n j) = if j ∈ T then 1 else 0)
    (c : Bool) :
    (if c then 1 else 0) + MvPolynomial.eval u (poly n P) =
      if (P.map (allIn T)).foldl xor c then 1 else 0 := by
  induction P generalizing c with
  | nil => simp [poly]
  | cons t P ih =>
    have h₁ := eval_term (hu t List.mem_cons_self)
    have h₂ := ih (fun s hs => hu s (List.mem_cons_of_mem t hs)) (xor c (allIn T t))
    simp only [poly, List.map_cons, List.sum_cons, map_add, List.foldl_cons] at h₂ ⊢
    rw [← h₂, h₁, ← add_assoc]
    congr 1
    cases c <;> cases allIn T t <;> decide

/-! ### Soundness and completeness -/

/-- **Soundness.** An instance `i` and a list `T` that pass the check give a well-formed instance
whose polynomials have a common zero. -/
private theorem sound {i : AlgebraicEquationsOverGF2Instance} {T : List ℕ}
    (h : accepts (i, T) = true) : WellFormed i ∧ AlgebraicEquationsOverGF2Feasible i := by
  obtain ⟨n, Ps⟩ := i
  simp only [accepts, goodTerm, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hgood, heven⟩ := h
  refine ⟨hgood, fun x => if (x : ℕ) ∈ T then 1 else 0, fun P hP => ?_⟩
  have hval := eval_poly_add (T := T) (P := P) (u := fun x : Fin n => if (x : ℕ) ∈ T then 1 else 0)
    (fun t ht j hj => by simp [var, (hgood P hP t ht).2 j hj]) false
  have he := heven P hP
  simp only [evenOn, Bool.not_eq_true'] at he
  simpa [he] using hval

-- The same certificate as the private `supportOf` of
-- `CSLibExt.Complexity.NPComplete.QuadraticEquationsOverGF2MemNP`, written differently.
/-- The variables that occur in the instance `i` and have value `1` under `u`, once per
occurrence. -/
private def onesOf (i : AlgebraicEquationsOverGF2Instance) (u : Fin i.1 → ZMod 2) : List ℕ :=
  i.2.flatten.flatten.filter fun j => decide (∃ x : Fin i.1, (x : ℕ) = j ∧ u x = 1)

/-- **Completeness.** A well-formed instance `i` whose polynomials have the common zero `u` passes
the check with the list `onesOf i u`. -/
private theorem complete {i : AlgebraicEquationsOverGF2Instance} (hw : WellFormed i)
    {u : Fin i.1 → ZMod 2} (hu : ∀ P ∈ i.2, MvPolynomial.eval u (poly i.1 P) = 0) :
    accepts (i, onesOf i u) = true := by
  obtain ⟨n, Ps⟩ := i
  simp only [accepts, goodTerm, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨hw, fun P hP => ?_⟩
  have hval := eval_poly_add (T := onesOf (n, Ps) u) (P := P) (u := u) (fun t ht j hjt => ?_) false
  · rw [hu P hP] at hval
    simp only [evenOn, Bool.not_eq_true']
    cases hf : (P.map (allIn (onesOf (n, Ps) u))).foldl xor false
    · rfl
    · rw [hf] at hval
      exact absurd hval (by decide)
  · have hj := (hw P hP t ht).2 j hjt
    have hmem : j ∈ onesOf (n, Ps) u ↔ u ⟨j, hj⟩ = 1 := by
      simp only [onesOf, List.mem_filter, List.mem_flatten, decide_eq_true_eq]
      constructor
      · rintro ⟨-, x, rfl, hx⟩
        exact hx
      · intro h1
        exact ⟨⟨t, ⟨P, hP, ht⟩, hjt⟩, ⟨j, hj⟩, rfl, h1⟩
    rw [show MvPolynomial.eval u (var n j) = u ⟨j, hj⟩ by simp [var, hj]]
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (u ⟨j, hj⟩) with h0 | h1
    · have hn : j ∉ onesOf (n, Ps) u := fun hm => absurd (h0.symm.trans (hmem.mp hm)) (by decide)
      simp [h0, hn]
    · simp [h1, hmem.mpr h1]

/-- **The certificate is short.** For a bit string `x` that decodes to a well-formed instance `i`
and every `u`, the encoding of `onesOf i u` has at most `3 (|x| + 1)²` bits. -/
private theorem length_onesOf_le {x : List Bool} {i : AlgebraicEquationsOverGF2Instance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (u : Fin i.1 → ZMod 2) :
    (bitEncode (onesOf i u)).length ≤ 3 * (x.length + 1) ^ 2 := by
  obtain ⟨n, Ps⟩ := i
  obtain ⟨Np, Pr, rfl, hNp, hPr⟩ := decoded_pair_parts hx
  have hn : n.size ≤ Np.length + 1 :=
    Option.some.inj hNp ▸ MinimumEquivalentDigraph.size_decodeNat_le Np
  -- The listed variables occur in the instance, so they are below `n` and at most as many as the
  -- bits of `Pr`.
  have hlt : ∀ j ∈ onesOf (n, Ps) u, j.size ≤ n.size := by
    intro j hj
    simp only [onesOf, List.mem_filter, List.mem_flatten] at hj
    obtain ⟨⟨t, ⟨P, hP, ht⟩, hjt⟩, -⟩ := hj
    exact Nat.size_le_size ((hw P hP t ht).2 j hjt).le
  have hocc : (Ps.flatten.flatten).length ≤ Pr.length := by
    have h := sum_le_of_decode (fun P : List (List ℕ) => (P.map List.length).sum)
      (fun b P hb => sum_le_of_decode List.length
        (fun _ _ hc => decoded_list_length_le hc) hb) hPr
    simpa [List.length_flatten, List.map_flatten, List.sum_flatten, Function.comp_def] using h
  have hT : (onesOf (n, Ps) u).length ≤ Pr.length := by
    simp only [onesOf]
    exact (List.length_filter_le _ _).trans hocc
  have hE := list_nat_encode_length_le (onesOf (n, Ps) u) n.size hlt
  simp only [List.length_append, length_delimit]
  have hprod : (onesOf (n, Ps) u).length * (2 * n.size + 1) ≤
      (2 * Np.length + 1 + Pr.length) * (2 * (2 * Np.length + 1 + Pr.length) + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-! ### The check is polynomial-time -/

/-- A conjunction over a list with a shared context is raw polynomial-time: if `h` and
`(a, d) ↦ p a d` are raw polynomial-time, then so is `a ↦ (h a).all (p a)`. -/
private theorem polyRaw_all {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]
    {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (h a).all (p a) := by
  have hfold := PolyRaw.foldl (PolyRaw.boolOp (· && ·) PolyRaw.fst PolyRaw.snd) (Polynomial.C 1)
    (fun (_ : Bool) (_ : List Bool) => by simp [PolyRaw.encode_bool])
  refine (PolyRaw.comp (PolyRaw.pair (PolyRaw.const true) (PolyRaw.listMap hh hp)) hfold).congr
    fun a => ?_
  have key : ∀ (l : List δ) (c : Bool),
      (l.map (p a)).foldl (fun c b => c && b) c = (c && l.all (p a)) := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih => intro c; simp [ih, Bool.and_assoc]
  simpa using key (h a) true

/-- A disjunction over a list with a shared context is raw polynomial-time: if `h` and
`(a, d) ↦ p a d` are raw polynomial-time, then so is `a ↦ (h a).any (p a)`. -/
private theorem polyRaw_any {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]
    {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (h a).any (p a) := by
  have hn := polyRaw_all (p := fun a d => !p a d) hh (PolyRaw.boolOp (fun b _ => !b) hp hp)
  exact (PolyRaw.boolOp (fun b _ => !b) hn hn).congr fun a => List.any_eq_not_all_not.symm

/-- Distinctness of a list of numbers is raw polynomial-time. -/
private theorem polyRaw_nodup : PolyRaw fun t : List ℕ => decide t.Nodup := by
  have henc : PolyRaw fun t : List ℕ => bitEncode t :=
    ⟨bitEncode, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  refine (PolyRaw.comp henc
    (PolyRaw.of_bits (BanksWinner.polyNodupRaw true polyId))).congr fun t => ?_
  exact BanksWinner.nodupRaw_nat (bitDecode_bitEncode t)

private theorem polyRaw_goodTerm : PolyRaw fun q : ℕ × List ℕ => goodTerm q.1 q.2 :=
  PolyRaw.boolOp (· && ·) (PolyRaw.comp PolyRaw.snd polyRaw_nodup)
    (polyRaw_all (h := fun q : ℕ × List ℕ => q.2) (p := fun q j => decide (j < q.1)) PolyRaw.snd
      (PolyRaw.comp (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst PolyRaw.fst))
        PolyRaw.natLt))

private theorem polyRaw_allIn : PolyRaw fun q : List ℕ × List ℕ => allIn q.1 q.2 := by
  have hmem := polyRaw_any (h := fun r : (List ℕ × List ℕ) × ℕ => r.1.1)
    (p := fun r k => decide (r.2 = k)) (PolyRaw.comp PolyRaw.fst PolyRaw.fst)
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd) PolyRaw.natEq)
  refine (polyRaw_all (h := fun q : List ℕ × List ℕ => q.2) (p := fun q j => q.1.contains j)
    PolyRaw.snd (hmem.congr fun r => ?_)).congr fun _ => rfl
  rw [Bool.eq_iff_iff]
  simp

private theorem polyRaw_evenOn : PolyRaw fun q : List ℕ × List (List ℕ) => evenOn q.1 q.2 := by
  have hfold := PolyRaw.foldl (PolyRaw.boolOp xor PolyRaw.fst PolyRaw.snd) (Polynomial.C 1)
    (fun (_ : Bool) (_ : List Bool) => by simp [PolyRaw.encode_bool])
  have hmap := PolyRaw.listMap (h := fun q : List ℕ × List (List ℕ) => q.2)
    (f := fun q t => allIn q.1 t) PolyRaw.snd
    (PolyRaw.comp (g := fun q : List ℕ × List ℕ => allIn q.1 q.2)
      (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd) polyRaw_allIn)
  have hx := PolyRaw.comp (PolyRaw.pair (PolyRaw.const false) hmap) hfold
  exact (PolyRaw.boolOp (fun b _ => !b) hx hx).congr fun _ => rfl

private theorem polyRaw_accepts : PolyRaw accepts :=
  PolyRaw.boolOp (· && ·)
    (polyRaw_all (h := fun q : AlgebraicEquationsOverGF2Instance × List ℕ => q.1.2)
      (p := fun q P => P.all (goodTerm q.1.1)) (PolyRaw.comp PolyRaw.fst PolyRaw.snd)
      (polyRaw_all
        (h := fun r : (AlgebraicEquationsOverGF2Instance × List ℕ) × List (List ℕ) => r.2)
        (p := fun r t => goodTerm r.1.1.1 t) PolyRaw.snd
        (PolyRaw.comp (g := fun q : ℕ × List ℕ => goodTerm q.1 q.2)
          (PolyRaw.pair (PolyRaw.comp (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst)
            PolyRaw.fst) PolyRaw.fst) PolyRaw.snd) polyRaw_goodTerm)))
    (polyRaw_all (h := fun q : AlgebraicEquationsOverGF2Instance × List ℕ => q.1.2)
      (p := fun q P => evenOn q.2 P) (PolyRaw.comp PolyRaw.fst PolyRaw.snd)
      (PolyRaw.comp (g := fun q : List ℕ × List (List ℕ) => evenOn q.1 q.2)
        (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd) polyRaw_evenOn))

/-! ### The verifier -/

/-- The verifier on a pair `(x, w)` of bit strings: it decodes `delimit x ++ w` as an instance and a
list and runs `accepts` on them, and it rejects when decoding fails. -/
private def verifier (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := AlgebraicEquationsOverGF2Instance × List ℕ) (delimit q.1 ++ q.2)).elim false
    accepts

private theorem polyVerifier : IsPolyTime verifier := by
  have hc : PolyCanonical (AlgebraicEquationsOverGF2Instance × List ℕ) :=
    polyCanonical_prod (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_list (polyCanonical_list polyCanonical_nat))))
      (polyCanonical_list polyCanonical_nat)
  have hd : PolyDecodable (AlgebraicEquationsOverGF2Instance × List ℕ) :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list (polyDecodable_list polyDecodable_nat))))
      (polyDecodable_list polyDecodable_nat)
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp
      (PolyRaw.decodeElim hc hd polyRaw_accepts false)) fun q => ?_
  simp only [verifier, PolyRaw.encode_prod, Function.comp_apply, firstFrame_delimit,
    afterFrame_delimit, StreamScan.unframeBits_encode]

/-- **ALGEBRAIC EQUATIONS OVER GF[2] belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem algebraicEquationsOverGF2_mem_NP :
    algebraicEquationsOverGF2Dec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 3 * (Polynomial.X + 1) ^ 2, verifier, polyVerifier, fun x => ?_⟩
  -- `delimit x ++ w` decodes as an instance and a list when `x` and `w` decode.
  have hpair (w : List Bool) :
      bitDecode (α := AlgebraicEquationsOverGF2Instance × List ℕ) (delimit x ++ w) =
        (bitDecode x).bind fun i => (bitDecode w).map fun T => (i, T) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  cases hx : bitDecode (α := AlgebraicEquationsOverGF2Instance) x with
  | none => simp [algebraicEquationsOverGF2Dec, hx, verifier, hpair]
  | some i =>
    simp only [algebraicEquationsOverGF2Dec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, u, hu⟩
      refine ⟨bitEncode (onesOf i u), by simpa using length_onesOf_le hx hw u, ?_⟩
      simpa [verifier, hpair, hx] using complete hw hu
    · rintro ⟨w, -, hv⟩
      cases hT : bitDecode (α := List ℕ) w with
      | none => simp [verifier, hpair, hx, hT] at hv
      | some T => exact sound (by simpa [verifier, hpair, hx, hT] using hv)

end MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2
