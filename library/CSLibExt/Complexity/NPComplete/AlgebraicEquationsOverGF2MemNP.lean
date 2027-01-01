/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2Defs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# ALGEBRAIC EQUATIONS OVER GF[2] belongs to NP

* `algebraicEquationsOverGF2_mem_NP`: ALGEBRAIC EQUATIONS OVER GF[2] belongs to NP.

## Implementation notes

The fold with a one-bit accumulator in `polyRaw_evenOn` follows a test of
`Cslib.Complexity.PolynomialEncoding.PolyRaw.foldl` in
`CSLibExtTest.Computability.Complexity.PolynomialEncoding.PolyRawTests`.
`DecodedInputTests.mem_NP_of_checks` supplies the verifier. The certificate `onesOf i u` is a
sublist of the variable occurrences, so the output length bound for listing all occurrences
suffices.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2

open MetaMathlibExt BitstringEncoding DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop Cslib.Complexity.PolyTimeKit

/-! ### The check on decoded values -/

-- The certificate lists the variables with value `1`.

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

/-! ### The check is polynomial-time -/

private theorem polyRaw_evenOn : PolyRaw fun q : List ℕ × List (List ℕ) => evenOn q.1 q.2 := by
  have hfold := PolyRaw.foldl (PolyRaw.boolOp xor PolyRaw.fst PolyRaw.snd) (Polynomial.C 1)
    (fun (_ : Bool) (_ : List Bool) => by simp [PolyRaw.encode_bool])
  have hmap : PolyRaw fun q : List ℕ × List (List ℕ) => q.2.map (allIn q.1) := by
    change PolyRaw fun q : List ℕ × List (List ℕ) => q.2.map fun t => t.all fun j => q.1.contains j
    simp only [List.contains_eq_mem]
    fun_prop
  exact (PolyRaw.comp (PolyRaw.pair (PolyRaw.const false) hmap) hfold).not_comp

private theorem polyRaw_accepts : PolyRaw accepts := by
  unfold accepts
  apply PolyRaw.and_comp
  · have hd (t : List ℕ) : decide t.Nodup = decide (t.dedup = t) := by
      simp [List.dedup_eq_self]
    unfold goodTerm
    simp only [hd]
    fun_prop
  · apply PolyRaw.all_comp (by fun_prop)
    exact PolyRaw.comp (g := fun q : List ℕ × List (List ℕ) => evenOn q.1 q.2)
      (PolyRaw.pair PolyRaw.fst.snd_comp PolyRaw.snd) polyRaw_evenOn

/-- **ALGEBRAIC EQUATIONS OVER GF[2] belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem algebraicEquationsOverGF2_mem_NP :
    algebraicEquationsOverGF2Dec ∈ Cslib.Complexity.NP := by
  have hocc : PolyRaw fun i : AlgebraicEquationsOverGF2Instance => i.2.flatten.flatten := by
    fun_prop
  -- The bound takes the encoded length of the input list of bits, three times its raw length.
  obtain ⟨p, hp⟩ := polyLengthBound (polyDecodeThen hocc.isPolyTime [])
  have hT := polyDecodable_list polyDecodable_nat
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list hT))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ AlgebraicEquationsOverGF2Feasible i)
    (check := fun i T => accepts (i, T) = true) hi hT (p.comp (Polynomial.C 3 * Polynomial.X))
    (fun x => ?_) ?_ (fun _ _ => sound) ?_
  · cases hx : bitDecode (α := AlgebraicEquationsOverGF2Instance) x <;>
      simp [algebraicEquationsOverGF2Dec, hx]
  · refine ⟨_, polyDecodeThen polyRaw_accepts.isPolyTime false, ?_⟩
    intro s q hq
    simp [hq]
  · rintro x i hx ⟨hw, u, hu⟩
    refine ⟨onesOf i u, complete hw hu, ?_⟩
    have hsub : (onesOf i u).Sublist i.2.flatten.flatten := List.filter_sublist
    refine (length_bitEncode_sublist hsub).trans ?_
    simpa [hx, length_bitEncode_bits, Polynomial.eval_comp] using hp x

end MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2
