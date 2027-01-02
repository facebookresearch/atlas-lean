/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinTwoSatDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.SAT.DPLL.Solver
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MINIMUM 2-SATISFIABILITY belongs to NP

A certificate is a pair `(T, M)` of a list `T` of variables and a list `M` of Booleans, one per
clause. The assignment it describes sets the variables in `T` to true and every other variable to
false, so the certificate stays short when the number `n` of variables is large; `M` marks the
clauses that this assignment satisfies. The check `check i (T, M)` asks that the instance is well
formed, that `M` has one entry per clause and marks exactly the clauses that the assignment
satisfies, and that it marks at most `K` of them.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with an
  assignment of the variables `0, …, n - 1` that satisfies at most `K` clauses, and a well-formed
  instance with such an assignment passes the certificate built from it, which has at most
  `9 (|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le`).
* `checkPoly`: the check pairs each clause with its mark and counts the true marks by filtering.
  Polynomial-time canonicalization lets us run it on every successful decoding.
* `minTwoSat_mem_NP`: MINIMUM 2-SATISFIABILITY belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinTwoSat

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Logic.LegacyPL
open Cslib.Algorithms.SAT.DPLL (clauseSatisfied clauseSatisfied_eq_true_iff)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DecodedInputTests

/-! ### The check on decoded instances -/

/-- The certificate: the variables set to true, and one mark per clause. -/
private abbrev Certificate := List ℕ × List Bool

/-- A clause has at most two literals, each with a variable below `n`. -/
private def clauseOk (n : ℕ) (c : CNFClause) : Bool :=
  decide (c.length ≤ 2) && c.all fun l => decide (l.1 < n)

/-- The check of a certificate `(T, M)` against a decoded instance `(n, φ, K)`: every clause has
at most two literals with variables below `n`, `M` marks exactly the clauses that hold when the
variables in `T` are true and all others false, and at most `K` clauses are marked. -/
private def check (i : MinTwoSatInstance) (c : Certificate) : Bool :=
  i.2.1.all (clauseOk i.1) &&
    (decide (i.2.1.length = c.2.length) &&
      (i.2.1.zip c.2).all fun p =>
        p.2 == clauseSatisfied (fun x => c.1.any fun t => decide (t = x)) p.1) &&
    decide (c.2.count true ≤ i.2.2)

/-- A clause has the same truth value under two assignments that agree on its variables. -/
private theorem satisfies_iff_of_agree {c : CNFClause} {σ τ : ℕ → Bool}
    (h : ∀ l ∈ c, σ l.1 = τ l.1) : c.Satisfies σ ↔ c.Satisfies τ := by
  have hv : ∀ x ∈ CNF.vars [c], σ x = τ x := by
    intro x hx
    obtain ⟨c', hc', b, hb⟩ := CNF.mem_vars.mp hx
    rw [List.mem_singleton] at hc'
    subst hc'
    exact h (x, b) hb
  have e : ∀ v : ℕ → Bool, CNF.Satisfies v [c] ↔ c.Satisfies v := fun v => by
    simp
  rw [← e, ← e]
  exact ⟨CNF.satisfies_congr hv, CNF.satisfies_congr fun x hx => (hv x hx).symm⟩

/-- The number of `true` entries of a list of Booleans is the number of its positions that hold
`true`. -/
private theorem count_true_eq_card (M : List Bool) :
    M.count true = (Finset.univ.filter fun a : Fin M.length => M[(a : ℕ)] = true).card := by
  conv_lhs => rw [← List.ofFn_getElem (xs := M)]
  rw [List.count_ofFn]

/-- **Soundness.** A passing certificate gives a well-formed instance and an assignment of the
variables `0, …, n - 1` that satisfies at most `K` clauses. -/
private theorem check_sound {i : MinTwoSatInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MinTwoSatFeasible i := by
  obtain ⟨n, φ, K⟩ := i
  obtain ⟨T, M⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hok, hlen, hM⟩, hK⟩ := h
  have hwf : WellFormed (n, φ, K) := fun cl hcl => by
    have := hok cl hcl
    simp only [clauseOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    exact this
  refine ⟨hwf, (List.range n).map (fun x => decide (x ∈ T)), by simp,
    (Finset.univ.filter fun a : Fin M.length => M[(a : ℕ)] = true).map Fin.valEmbedding, ?_, ?_,
    ?_⟩
  · intro j hj
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hj
    obtain ⟨a, -, rfl⟩ := hj
    simp [hlen]
  · rw [Finset.card_map, ← count_true_eq_card]
    exact hK
  · intro j hj
    have hj' : j < M.length := hlen ▸ hj
    have hz : j < (φ.zip M).length := by simp only [List.length_zip]; omega
    have hmem := List.getElem_mem hz
    rw [List.getElem_zip] at hmem
    have hMj : M[j] = clauseSatisfied (fun x => T.any fun t => decide (t = x)) φ[j] := by
      simpa using hM _ hmem
    have hagree : ∀ l ∈ φ[j], (T.any fun t => decide (t = l.1)) =
        ((List.range n).map fun x => decide (x ∈ T)).getD l.1 false := by
      intro l hl
      have hl' : l.1 < n := (hwf _ (List.getElem_mem hj)).2 l hl
      rw [Bool.eq_iff_iff]
      simp [List.getD_eq_getElem?_getD, hl']
    simp only [List.getD_eq_getElem _ _ hj, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.valEmbedding_apply]
    rw [← satisfies_iff_of_agree (σ := fun x => T.any fun t => decide (t = x)) hagree,
      ← clauseSatisfied_eq_true_iff, ← hMj]
    constructor
    · intro hm
      exact ⟨⟨j, hj'⟩, hm, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha

/-- The certificate of an assignment `v`: the variables of `φ` that `v` sets to true, and the
clauses of `φ` that hold. -/
private def certificateOf (φ : CNF) (v : ℕ → Bool) : Certificate :=
  ((φ.flatMap fun c => c.map Prod.fst).filter v,
    φ.map (clauseSatisfied fun x =>
      ((φ.flatMap fun c => c.map Prod.fst).filter v).any fun t => decide (t = x)))

/-- On the variables of `φ`, the assignment that the certificate of `v` describes agrees with
`v`. -/
private theorem certificateOf_agree {φ : CNF} {v : ℕ → Bool} {c : CNFClause} (hc : c ∈ φ)
    {l : ℕ × Bool} (hl : l ∈ c) :
    ((certificateOf φ v).1.any fun t => decide (t = l.1)) = v l.1 := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp only [certificateOf, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
  exact ⟨fun ⟨t, ⟨_, ht⟩, e⟩ => e ▸ ht, fun h => ⟨l.1, ⟨⟨c, hc, l, hl, rfl⟩, h⟩, rfl⟩⟩

/-- **Completeness.** A well-formed instance with an assignment that satisfies at most `K`
clauses passes the certificate of that assignment. -/
private theorem check_complete {i : MinTwoSatInstance} (hw : WellFormed i) {assign : List Bool}
    {S : Finset ℕ} (hcard : S.card ≤ i.2.2)
    (hsat : ∀ j < i.2.1.length,
      CNFClause.Satisfies (fun x => assign.getD x false) (i.2.1.getD j []) ↔ j ∈ S) :
    check i (certificateOf i.2.1 fun x => assign.getD x false) = true := by
  obtain ⟨n, φ, K⟩ := i
  dsimp only at hw hcard hsat ⊢
  have hholds : ∀ c ∈ φ, clauseSatisfied (fun x =>
      (certificateOf φ fun x => assign.getD x false).1.any fun t => decide (t = x)) c = true ↔
      CNFClause.Satisfies (fun x => assign.getD x false) c := fun c hc => by
    rw [clauseSatisfied_eq_true_iff]
    exact satisfies_iff_of_agree fun l hl => certificateOf_agree hc hl
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨fun c hc => ?_, ?_, ?_⟩, ?_⟩
  · simp only [clauseOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact hw c hc
  · simp [certificateOf]
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    simp [certificateOf]
  · set M := (certificateOf φ fun x => assign.getD x false).2 with hM
    have hMlen : M.length = φ.length := by simp [hM, certificateOf]
    rw [count_true_eq_card, ← Finset.card_map Fin.valEmbedding]
    refine le_trans (Finset.card_le_card fun j hj => ?_) hcard
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hj
    obtain ⟨a, ha, rfl⟩ := hj
    have haφ : (a : ℕ) < φ.length := hMlen ▸ a.isLt
    refine (hsat a haφ).mp ?_
    rw [List.getD_eq_getElem _ _ haφ, ← hholds _ (List.getElem_mem haφ)]
    simpa [hM, certificateOf] using ha

/-! ### Polynomial-time check -/

private theorem checkPoly : PolyRaw (fun z : MinTwoSatInstance × Certificate => check z.1 z.2) := by
  have hz : PolyRaw (fun z : MinTwoSatInstance × Certificate => z.1.2.1.zip z.2.2) :=
    (PolyRaw.pair (by fun_prop) (by fun_prop)).comp PolyRaw.zip
  have le (a b : ℕ) : decide (a ≤ b) = !decide (b < a) := by simp [← decide_not]
  unfold check clauseOk
  simp only [clauseSatisfied, le, List.count_eq_length_filter, Bool.beq_eq_decide_eq]
  fun_prop

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, the certificate of
any assignment has at most `9 (|x| + 1)²` bits. -/
private theorem length_certificateOf_le {x : List Bool} {i : MinTwoSatInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (v : ℕ → Bool) :
    (bitEncode (certificateOf i.2.1 v)).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨n, φ, K⟩ := i
  obtain ⟨Np, r, rfl, hNp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Fp, Kp, rfl, hFp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  have en : decodeNat Np = n := Option.some.inj hNp
  dsimp only at hw ⊢
  set T := (φ.flatMap fun c => c.map Prod.fst).filter v with hT
  have hTlen : T.length ≤ Fp.length := by
    refine (List.length_filter_le _ _).trans ?_
    simp only [List.length_flatMap, List.length_map]
    exact sum_le_of_decode List.length
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hFp
  have hTsize : ∀ t ∈ T, t.size ≤ n.size := by
    intro t ht
    simp only [hT, List.mem_filter, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨⟨c, hc, l, hl, rfl⟩, -⟩ := ht
    exact Nat.size_le_size ((hw c hc).2 l hl).le
  have hnsize : n.size ≤ Np.length + 1 := by
    rw [← en, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  have hTenc := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le T n.size hTsize
  have hφlen : φ.length ≤ Fp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hFp
  rw [Cslib.Complexity.PolyTimeKit.length_bitEncode_prod]
  simp only [certificateOf, ← hT, List.length_append, length_delimit, length_bitEncode_bits,
    List.length_map]
  set X := 2 * Np.length + 1 + (2 * Fp.length + 1 + Kp.length) + 1 with hX
  have h₁ : T.length * (2 * n.size + 1) ≤ X * (2 * X + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hX3 : 3 ≤ X := by omega
  nlinarith

/-- **MINIMUM 2-SATISFIABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minTwoSat_mem_NP :
    minTwoSatDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hφ := polyDecodable_list (polyDecodable_list (polyDecodable_prod hn polyDecodable_bool))
  have hi : PolyDecodable MinTwoSatInstance := polyDecodable_prod hn (polyDecodable_prod hφ hn)
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list hn) (polyDecodable_list polyDecodable_bool)
  have canon : PolyCanonical (MinTwoSatInstance × Certificate) := by
    repeat' first | exact polyCanonical_nat | exact polyCanonical_bool
                  | apply polyCanonical_prod | apply polyCanonical_list
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MinTwoSatFeasible i)
    (check := fun i c => check i c = true) hi hc (Polynomial.C 9 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) ⟨_, checkPoly.decodeElim canon (polyDecodable_prod hi hc) false, fun h => ?_⟩
    (fun _ _ => check_sound) ?_
  · cases hx : bitDecode (α := MinTwoSatInstance) x <;> simp [minTwoSatDec, hx]
  · simp [h]
  · rintro x i hx ⟨hw, assign, -, S, -, hcard, hsat⟩
    exact ⟨_, check_complete hw hcard hsat, by simpa using length_certificateOf_le hx hw _⟩

end MetaMathlibExt.Complexity.NPComplete.MinTwoSat
