/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# NON-TAUTOLOGY OF 3DNF belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [LO8] NON-TAUTOLOGY, comment: remains
NP-complete for `E` in disjunctive normal form with three literals per disjunct;
S. A. Cook, "The complexity of theorem-proving procedures", Proceedings of the 3rd Annual ACM
Symposium on Theory of Computing (1971), 151-158, doi:10.1145/800157.805047.
-/
module

public import CSLibExt.Complexity.NPComplete.NonTautology3DnfDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# NON-TAUTOLOGY OF 3DNF belongs to NP

A certificate is a list `T` of variables: the assignment that sets `u_v` to true exactly when
`v ∈ T`. The check `check i T` asks that the instance is well formed and that every disjunct has a
literal that this assignment makes false, so that it makes the whole expression false.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance whose
  expression is not a tautology, and a well-formed instance whose expression some assignment `σ`
  makes false passes the certificate that lists the variables of the literals of the expression
  that `σ` sets to true, which has at most `(|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le_of_decode`).
* `checkPoly` uses `DecodedInputTests` to check the certificate in polynomial time on every
  encoding of the instance and certificate.
* `nonTautology3Dnf_mem_NP`: NON-TAUTOLOGY OF 3DNF belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NonTautology3Dnf

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open DecodedInputTests
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.KarpLuby (dnfSat)

/-! ### The check on decoded instances -/

/-- The certificate: the variables that the assignment sets to true. -/
private abbrev Certificate := List ℕ

/-- The literal `l = (v, b)` is false under the assignment that sets exactly the variables of `T`
to true. -/
private def litFalse (T : Certificate) (l : ℕ × Bool) : Bool :=
  (T.any fun v => decide (v = l.1)) != l.2

/-- A disjunct has three literals, each naming one of `u₀, …, u_{n-1}`, and one of them is false
under the assignment of `T`. -/
private def termOk (n : ℕ) (T : Certificate) (t : List (ℕ × Bool)) : Bool :=
  decide (t.length = 3) && t.all (fun l => decide (l.1 < n)) && t.any (litFalse T)

/-- The check of a certificate against a decoded instance. -/
private def check (i : NonTautology3DnfInstance) (T : Certificate) : Bool :=
  decide (0 < i.2.length) && i.2.all (termOk i.1 T)

/-- **Soundness.** A passing certificate gives a well-formed instance whose expression is not a
tautology. -/
private theorem check_sound {i : NonTautology3DnfInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ NonTautology3DnfFeasible i := by
  obtain ⟨n, φ⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hne, hterms⟩ := h
  simp only [termOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    at hterms
  refine ⟨⟨List.ne_nil_of_length_pos hne, fun t ht => ⟨(hterms t ht).1.1, (hterms t ht).1.2⟩⟩,
    fun v => T.any fun w => decide (w = v), ?_⟩
  rintro ⟨t, ht, hsat⟩
  obtain ⟨l, hl, hfalse⟩ := (hterms t ht).2
  simp only [litFalse, bne_iff_ne, ne_eq] at hfalse
  exact hfalse (hsat l hl)

/-- The certificate of an assignment `σ`: the variables of the literals of `φ` that `σ` sets to
true. -/
private def certificateOf (φ : List (List (ℕ × Bool))) (σ : ℕ → Bool) : Certificate :=
  φ.flatMap fun t => (t.filter fun l => σ l.1).map Prod.fst

private theorem mem_certificateOf {φ : List (List (ℕ × Bool))} {σ : ℕ → Bool} {v : ℕ} :
    v ∈ certificateOf φ σ ↔ σ v = true ∧ ∃ t ∈ φ, ∃ l ∈ t, l.1 = v := by
  simp only [certificateOf, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨t, ht, l, ⟨hl, hσ⟩, rfl⟩
    exact ⟨hσ, t, ht, l, hl, rfl⟩
  · rintro ⟨hσ, t, ht, l, hl, rfl⟩
    exact ⟨t, ht, l, ⟨hl, hσ⟩, rfl⟩

/-- On a variable of a literal of `φ`, the assignment of the certificate of `σ` is `σ`. -/
private theorem any_certificateOf {φ : List (List (ℕ × Bool))} {σ : ℕ → Bool} {t l}
    (ht : t ∈ φ) (hl : l ∈ t) :
    ((certificateOf φ σ).any fun v => decide (v = l.1)) = σ l.1 := by
  cases hσ : σ l.1 with
  | true =>
    rw [List.any_eq_true]
    exact ⟨l.1, mem_certificateOf.mpr ⟨hσ, t, ht, l, hl, rfl⟩, by simp⟩
  | false =>
    rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
    rintro ⟨v, hv, hvl⟩
    rw [decide_eq_true_eq] at hvl
    subst hvl
    rw [(mem_certificateOf.mp hv).1] at hσ
    exact Bool.noConfusion hσ

/-- **Completeness.** A well-formed instance whose expression an assignment `σ` makes false passes
the certificate of `σ`. -/
private theorem check_complete {i : NonTautology3DnfInstance} (hw : WellFormed i) {σ : ℕ → Bool}
    (hσ : ¬ dnfSat σ i.2) : check i (certificateOf i.2 σ) = true := by
  obtain ⟨n, φ⟩ := i
  obtain ⟨hne, hterms⟩ := hw
  dsimp only at hσ hne hterms ⊢
  simp only [dnfSat, not_exists, not_and, not_forall] at hσ
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨List.length_pos_iff.mpr hne, fun t ht => ?_⟩
  simp only [termOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
  refine ⟨⟨(hterms t ht).1, (hterms t ht).2⟩, ?_⟩
  obtain ⟨l, hl, hfalse⟩ := hσ t ht
  refine ⟨l, hl, ?_⟩
  rw [litFalse, any_certificateOf ht hl, bne_iff_ne]
  exact hfalse

private theorem checksLitFalse {α : Type} [BitstringEncoding α] {T : α → Certificate}
    {l : α → ℕ × Bool} (hT : Reads T) (hl : Reads l) :
    Checks (fun x => litFalse (T x) (l x) = true) := by
  obtain ⟨P, hP, hmem⟩ := Checks.mem hl.fst hT
  obtain ⟨_, hb, hd⟩ := hl.snd
  refine ⟨_, combine bne hP (polyHead hb), ?_⟩
  intro s x hs
  have he : P s = ((T x).any fun v => decide (v = (l x).1)) := by
    rw [Bool.eq_iff_iff, hmem hs]
    simp
  simp only [litFalse, he, bool_eq_of_decode (hd hs), List.headD_cons]

private theorem checkPoly : Checks (fun z : NonTautology3DnfInstance × Certificate =>
    check z.1 z.2 = true) := by
  have h : Reads (fun z : NonTautology3DnfInstance × Certificate => z) := Reads.self
  simp only [check, termOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, Nat.pos_iff_ne_zero]
  apply Checks.and (Checks.lengthEq h.fst.snd (Reads.const 0)).not
  apply Checks.all h.fst.snd
  apply Checks.and
  · apply Checks.and (Checks.lengthEq Reads.self.snd (Reads.const 3))
    apply Checks.all Reads.self.snd
    exact Checks.lt Reads.self.snd.fst h.fst.fst.lift.lift
  · apply Checks.any Reads.self.snd
    exact checksLitFalse h.snd.lift.lift Reads.self.snd

/-! ### The certificate is short -/

private theorem length_certificateOf_le (φ : List (List (ℕ × Bool))) (σ : ℕ → Bool) :
    (certificateOf φ σ).length ≤ (φ.map List.length).sum := by
  induction φ with
  | nil => simp [certificateOf]
  | cons t φ ih =>
    have := List.length_filter_le (fun l : ℕ × Bool => σ l.1) t
    simp only [certificateOf, List.flatMap_cons, List.length_append, List.length_map,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, the certificate of
any assignment is at most `(|x| + 1)²` bits long. -/
private theorem length_certificateOf_le_of_decode {x : List Bool} {i : NonTautology3DnfInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (σ : ℕ → Bool) :
    (bitEncode (certificateOf i.2 σ)).length ≤ (x.length + 1) ^ 2 := by
  obtain ⟨n, φ⟩ := i
  obtain ⟨Np, D, rfl, hNp, hD⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have en : decodeNat Np = n := Option.some.inj hNp
  dsimp only
  have hcount : (certificateOf φ σ).length ≤ D.length :=
    (length_certificateOf_le φ σ).trans (sum_le_of_decode List.length
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hD)
  have hsize : ∀ v ∈ certificateOf φ σ, v.size ≤ n.size := by
    intro v hv
    obtain ⟨-, t, ht, l, hl, rfl⟩ := mem_certificateOf.mp hv
    exact Nat.size_le_size ((hw.2 t ht).2 l hl).le
  have hl := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ _ hsize
  have hsn := Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, en] at hsn
  have h₁ : (certificateOf φ σ).length * (2 * n.size + 1) ≤ D.length * (2 * Np.length + 3) :=
    Nat.mul_le_mul hcount (by omega)
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **NON-TAUTOLOGY OF 3DNF belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem nonTautology3Dnf_mem_NP :
    nonTautology3DnfDec ∈ Cslib.Complexity.NP := by
  have hl := polyDecodable_prod polyDecodable_nat polyDecodable_bool
  have hi : PolyDecodable NonTautology3DnfInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list hl))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ NonTautology3DnfFeasible i)
    (check := fun i c => check i c = true) hi (polyDecodable_list polyDecodable_nat)
    ((Polynomial.X + 1) ^ 2) (fun x => ?_) checkPoly (fun _ _ => check_sound) ?_
  · cases hx : bitDecode (α := NonTautology3DnfInstance) x <;> simp [nonTautology3DnfDec, hx]
  · rintro x i hx ⟨hw, σ, hσ⟩
    exact ⟨certificateOf i.2 σ, check_complete hw hσ,
      by simpa using length_certificateOf_le_of_decode hx hw σ⟩

end MetaMathlibExt.Complexity.NPComplete.NonTautology3Dnf
