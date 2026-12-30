/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFqDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.PrimalityCertificate
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.FieldTheory.Finite.Polynomial

/-!
# SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF[q] belongs to NP

This module proves `quadraticEquations_mem_NP`. Membership is derived here.

A certificate of an instance `(q, n, P, K)` consists of a primality certificate of `q`
(`Cslib.Complexity.primalityCheck`), a list of points of `GF[q]ⁿ` such that every two polynomials of
`P` have different values at one of them, and a point at which at least `K` polynomials of `P`
vanish. A point is a table of pairs `(j, v)`: the coordinate `x_j` is the sum of the values `v`
listed with the index `j`, so an index that is not listed has the coordinate `0`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFq

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open FrameLoop (PolyDecodable polyDecodable_nat polyDecodable_prod polyDecodable_list)
open MinimumEquivalentDigraph (length_encode_list_le)

/-- The terms `(a, t)` of a polynomial. -/
private abbrev Terms := List (ℕ × List ℕ)

/-- The pairs `(j, v)` of a point. -/
private abbrev Table := List (ℕ × ℕ)

/-! ### Values of a polynomial -/

/-- The value over `ℕ` of the polynomial with terms `p` when the variable `x_j` is `v j`. -/
private def total (v : ℕ → ℕ) (p : Terms) : ℕ := (p.map fun t => t.1 * (t.2.map v).prod).sum

/-- The value that a table gives to the variable `x_j`. -/
private def value (A : Table) (j : ℕ) : ℕ := (A.map fun e => if e.1 = j then e.2 else 0).sum

/-- The value modulo `q` of a polynomial at the point of a table. -/
private def residue (q : ℕ) (A : Table) (p : Terms) : ℕ := total (value A) p % q

/-- The point of `GF[q]ⁿ` of a table. -/
private def point (q n : ℕ) (A : Table) : Fin n → ZMod q := fun j => (value A j : ZMod q)

private theorem eval_poly {q n : ℕ} {p : Terms} (hp : ∀ t ∈ p, ∀ j ∈ t.2, j < n) (v : ℕ → ℕ)
    (x : Fin n → ZMod q) (hx : ∀ t ∈ p, ∀ j ∈ t.2, ∀ h : j < n, x ⟨j, h⟩ = v j) :
    MvPolynomial.eval x (poly q n p) = (total v p : ℕ) := by
  simp only [poly, total, map_list_sum, List.map_map, Nat.cast_list_sum]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  simp only [Function.comp_apply, term, map_mul, MvPolynomial.eval_C, map_list_prod, List.map_map,
    Nat.cast_mul, Nat.cast_list_prod]
  refine congrArg _ (congrArg List.prod (List.map_congr_left fun j hj => ?_))
  have h := hp t ht j hj
  simp [var, h, hx t ht j hj h]

private theorem residue_eq {q n : ℕ} {p : Terms} (hp : ∀ t ∈ p, ∀ j ∈ t.2, j < n) (A : Table) :
    residue q A p = (MvPolynomial.eval (point q n A) (poly q n p)).val := by
  rw [eval_poly hp (value A) _ fun _ _ _ _ _ => rfl, ZMod.val_natCast, residue]

/-! ### Points that separate two polynomials -/

private theorem poly_mem_restrictDegree {q n : ℕ} [Fact q.Prime] {p : Terms}
    (hp : ∀ t ∈ p, t.2.Nodup) :
    poly q n p ∈ MvPolynomial.restrictDegree (Fin n) (ZMod q) (Fintype.card (ZMod q) - 1) := by
  classical
  refine list_sum_mem fun f hf => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hf
  rw [MvPolynomial.mem_restrictDegree_iff_sup, ZMod.card]
  intro i
  have hv (j : ℕ) : MvPolynomial.degreeOf i (var q n j) ≤ if j = i.val then 1 else 0 := by
    unfold var
    split
    · rw [MvPolynomial.degreeOf_X]
      split <;> simp_all
    · simp
  have h₁ : MvPolynomial.degreeOf i (term q n t) ≤ _ := MvPolynomial.degreeOf_mul_le i _ _
  have h₂ : MvPolynomial.degreeOf i (t.2.toFinset.prod (var q n)) ≤ _ :=
    (MvPolynomial.degreeOf_prod_le i _ _).trans (Finset.sum_le_sum fun j _ => hv j)
  rw [MvPolynomial.degreeOf_C, zero_add, ← List.prod_toFinset _ (hp t ht)] at h₁
  rw [Finset.sum_ite_eq'] at h₂
  have hq := (Fact.out : q.Prime).two_le
  rw [← MvPolynomial.degreeOf_def]
  split at h₂ <;> omega

/-- Two distinct polynomials without repeated variables in a term differ at some point. -/
private theorem exists_eval_ne {q n : ℕ} (hq : q.Prime) {p p' : Terms}
    (hp : ∀ t ∈ p, t.2.Nodup) (hp' : ∀ t ∈ p', t.2.Nodup) (h : poly q n p ≠ poly q n p') :
    ∃ x : Fin n → ZMod q,
      MvPolynomial.eval x (poly q n p) ≠ MvPolynomial.eval x (poly q n p') := by
  have : Fact q.Prime := ⟨hq⟩
  by_contra! hne
  exact h (sub_eq_zero.1 (MvPolynomial.eq_zero_of_eval_eq_zero _ _ _
    (fun v => by rw [map_sub, hne v, sub_self])
    (sub_mem (poly_mem_restrictDegree hp) (poly_mem_restrictDegree hp'))))

/-! ### The verifier -/

/-- A primality certificate, a list of points and a point. -/
private abbrev Certificate := List (ℕ × List ℕ) × List Table × Table

/-- The conditions of `WellFormed` on a term. -/
private def termOK (q n : ℕ) (t : ℕ × List ℕ) : Bool :=
  decide (t.1 < q) && decide (t.2.Pairwise fun j k => (!decide (j = k)) = true) &&
    decide (t.2.length < 3) && t.2.all fun j => decide (j < n)

/-- The conditions of `WellFormed` on the terms of the polynomials. -/
private def termsOK (q n : ℕ) (P : List Terms) : Bool := P.all fun p => p.all (termOK q n)

/-- Whether every two polynomials of `P` differ at a point of the list `W`. -/
private def distinct (q : ℕ) (P : List Terms) (W : List Table) : Bool :=
  decide (P.Pairwise fun p p' =>
    (W.any fun A => !decide (residue q A p = residue q A p')) = true)

/-- The number of polynomials of `P` that vanish at the point of the table `A`. -/
private def zeros (q : ℕ) (P : List Terms) (A : Table) : ℕ :=
  (P.map fun p => if residue q A p = 0 then 1 else 0).sum

/-- The check of a certificate against an instance. -/
private def verify (x : QuadraticEquationsInstance × Certificate) : Bool :=
  primalityCheck x.2.1 x.1.1 && termsOK x.1.1 x.1.2.1 x.1.2.2.1 &&
    distinct x.1.1 x.1.2.2.1 x.2.2.1 && decide (0 < x.1.2.2.2) &&
    !decide (zeros x.1.1 x.1.2.2.1 x.2.2.2 < x.1.2.2.2)

/-! ### Polynomial time -/

section PolyTime

open PolyRaw

variable {α : Type} [BitstringEncoding α]

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := comp (pair hf hg) natEq

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) := comp (pair hf hg) natLt

private theorem polyNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw (fun a => !p a) :=
  boolOp (fun s _ => !s) hp hp

private theorem polyIteEq {f g u v : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) (hu : PolyRaw u)
    (hv : PolyRaw v) : PolyRaw (fun a => if f a = g a then u a else v a) :=
  (ite (polyEq hf hg) hu hv).congr fun _ => by simp

private theorem polyValue {A : α → Table} {j : α → ℕ} (hA : PolyRaw A) (hj : PolyRaw j) :
    PolyRaw (fun a => value (A a) (j a)) :=
  listSum (listMap (f := fun a e => if e.1 = j a then e.2 else 0) hA
    (polyIteEq (snd_fst (β := α)) (comp fst hj) snd_snd (const 0)))

private theorem polyResidue {q : α → ℕ} {A : α → Table} {p : α → Terms} (hq : PolyRaw q)
    (hA : PolyRaw A) (hp : PolyRaw p) : PolyRaw (fun a => residue (q a) (A a) (p a)) := by
  have hA' : PolyRaw (fun x : (α × (ℕ × List ℕ)) × ℕ => A x.1.1) := comp (comp fst fst) hA
  exact BinaryNatGcd.mod2 (listSum (listMap (f := fun a t => t.1 * (t.2.map (value (A a))).prod) hp
    (natMul (snd_fst (β := α)) (listProd (listMap (f := fun x j => value (A x.1) j)
      (snd_snd (β := α)) (polyValue hA' snd)))))) hq

private theorem polyTermOK {q n : α → ℕ} {t : α → ℕ × List ℕ} (hq : PolyRaw q) (hn : PolyRaw n)
    (ht : PolyRaw t) : PolyRaw (fun a => termOK (q a) (n a) (t a)) := by
  have hl : PolyRaw (fun a => (t a).2) := comp ht snd
  have hj : PolyRaw (fun x : (α × ℕ) × ℕ => x.1.2) := comp fst snd
  have h₁ := polyLt (comp ht fst) hq
  have h₂ := listPairwise (R := fun _ j k => !decide (j = k)) hl (polyNot (polyEq hj snd))
  have h₃ := polyLt (comp hl length) (const 3)
  have h₄ := all_comp (p := fun a j => decide (j < n a)) hl (polyLt snd (comp fst hn))
  exact boolOp (· && ·) (boolOp (· && ·) (boolOp (· && ·) h₁ h₂) h₃) h₄

private theorem polyTermsOK {q n : α → ℕ} {P : α → List Terms} (hq : PolyRaw q) (hn : PolyRaw n)
    (hP : PolyRaw P) : PolyRaw (fun a => termsOK (q a) (n a) (P a)) := by
  have ha : PolyRaw (fun x : (α × Terms) × (ℕ × List ℕ) => x.1.1) := comp fst fst
  exact all_comp (p := fun a p => p.all (termOK (q a) (n a))) hP
    (all_comp (l := fun x : α × Terms => x.2) (p := fun x => termOK (q x.1) (n x.1)) snd
      (polyTermOK (comp ha hq) (comp ha hn) snd))

private theorem polyDistinct {q : α → ℕ} {P : α → List Terms} {W : α → List Table}
    (hq : PolyRaw q) (hP : PolyRaw P) (hW : PolyRaw W) :
    PolyRaw (fun a => distinct (q a) (P a) (W a)) := by
  have hx : PolyRaw (fun x : ((α × Terms) × Terms) × Table => x.1) := fst
  have ha : PolyRaw (fun x : (α × Terms) × Terms => x.1.1) := comp fst fst
  have hp : PolyRaw (fun x : (α × Terms) × Terms => x.1.2) := comp fst snd
  have hq' := comp hx (comp ha hq)
  exact listPairwise (R := fun a p p' =>
      (W a).any fun A => !decide (residue (q a) A p = residue (q a) A p')) hP
    (any_comp (p := fun x A => !decide (residue (q x.1.1) A x.1.2 = residue (q x.1.1) A x.2))
      (comp ha hW) (polyNot (polyEq (polyResidue hq' snd (comp hx hp))
        (polyResidue hq' snd (comp hx snd)))))

private theorem polyZeros {q : α → ℕ} {P : α → List Terms} {A : α → Table} (hq : PolyRaw q)
    (hP : PolyRaw P) (hA : PolyRaw A) : PolyRaw (fun a => zeros (q a) (P a) (A a)) :=
  listSum (listMap (f := fun a p => if residue (q a) (A a) p = 0 then 1 else 0) hP
    (polyIteEq (polyResidue (comp fst hq) (comp fst hA) snd) (const 0) (const 1) (const 0)))

private theorem polyVerify : PolyRaw verify := by
  -- The fields of the instance and of the certificate.
  have hq : PolyRaw (fun x : QuadraticEquationsInstance × Certificate => x.1.1) := comp fst fst
  have h₁ : PolyRaw (fun x : QuadraticEquationsInstance × Certificate => x.1.2) := comp fst snd
  have hn : PolyRaw (fun x : QuadraticEquationsInstance × Certificate => x.1.2.1) := comp h₁ fst
  have h₂ : PolyRaw (fun x : QuadraticEquationsInstance × Certificate => x.1.2.2) := comp h₁ snd
  have hP : PolyRaw (fun x : QuadraticEquationsInstance × Certificate => x.1.2.2.1) := comp h₂ fst
  have hK : PolyRaw (fun x : QuadraticEquationsInstance × Certificate => x.1.2.2.2) := comp h₂ snd
  have hc : PolyRaw (fun x : QuadraticEquationsInstance × Certificate => x.2.1) := comp snd fst
  have h₃ : PolyRaw (fun x : QuadraticEquationsInstance × Certificate => x.2.2) := comp snd snd
  have hW : PolyRaw (fun x : QuadraticEquationsInstance × Certificate => x.2.2.1) := comp h₃ fst
  have hA : PolyRaw (fun x : QuadraticEquationsInstance × Certificate => x.2.2.2) := comp h₃ snd
  exact boolOp (· && ·) (boolOp (· && ·) (boolOp (· && ·) (boolOp (· && ·)
    (polyRaw_primalityCheck hc hq) (polyTermsOK hq hn hP)) (polyDistinct hq hP hW))
    (polyLt (const 0) hK)) (polyNot (polyLt (polyZeros hq hP hA) hK))

end PolyTime

/-! ### What the verifier accepts -/

private theorem verify_iff {i : QuadraticEquationsInstance} {c : Certificate} :
    verify (i, c) = true ↔ primalityCheck c.1 i.1 = true ∧
      (∀ p ∈ i.2.2.1, ∀ t ∈ p, t.1 < i.1 ∧ t.2.Nodup ∧ t.2.length ≤ 2 ∧ ∀ j ∈ t.2, j < i.2.1) ∧
      (i.2.2.1.Pairwise fun p p' => ∃ A ∈ c.2.1,
        MvPolynomial.eval (point i.1 i.2.1 A) (poly i.1 i.2.1 p) ≠
          MvPolynomial.eval (point i.1 i.2.1 A) (poly i.1 i.2.1 p')) ∧
      0 < i.2.2.2 ∧ i.2.2.2 ≤ (i.2.2.1.map fun p =>
        if MvPolynomial.eval (point i.1 i.2.1 c.2.2) (poly i.1 i.2.1 p) = 0 then 1 else 0).sum := by
  simp only [verify, termsOK, termOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Nat.lt_succ_iff, and_assoc]
  refine and_congr_right fun hq => and_congr_right fun hs => ?_
  have : NeZero i.1 := ⟨(prime_of_primalityCheck hq).ne_zero⟩
  have hlt : ∀ p ∈ i.2.2.1, ∀ t ∈ p, ∀ j ∈ t.2, j < i.2.1 :=
    fun p hp t ht => (hs p hp t ht).2.2.2
  refine and_congr ?_ (and_congr Iff.rfl ?_)
  · rw [distinct, decide_eq_true_eq]
    refine List.Pairwise.iff_of_mem fun {p p'} h h' => ?_
    simp only [List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      residue_eq (hlt p h), residue_eq (hlt p' h'), (ZMod.val_injective i.1).eq_iff, ne_eq]
  · rw [not_lt, zeros]
    refine iff_of_eq (congrArg (i.2.2.2 ≤ ·) (congrArg List.sum
      (List.map_congr_left fun p h => ?_)))
    simp only [residue_eq (hlt p h), ZMod.val_eq_zero]

private theorem feasible_iff (i : QuadraticEquationsInstance) :
    QuadraticEquationsFeasible i ↔ ∃ x : Fin i.2.1 → ZMod i.1, i.2.2.2 ≤
      (i.2.2.1.map fun p => if MvPolynomial.eval x (poly i.1 i.2.1 p) = 0 then 1 else 0).sum := by
  have hcard (x : Fin i.2.1 → ZMod i.1) : (Finset.univ.filter fun k : Fin i.2.2.1.length =>
      MvPolynomial.eval x (poly i.1 i.2.1 (i.2.2.1.get k)) = 0).card =
      (i.2.2.1.map fun p => if MvPolynomial.eval x (poly i.1 i.2.1 p) = 0 then 1 else 0).sum := by
    rw [Finset.card_filter, ← Fin.sum_univ_fun_getElem]
    rfl
  constructor
  · rintro ⟨P', hK, x, hx⟩
    refine ⟨x, hK.trans ((Finset.card_le_card fun k hk => ?_).trans (hcard x).le)⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ k, hx k hk⟩
  · rintro ⟨x, hK⟩
    exact ⟨_, hK.trans (hcard x).ge, x, fun k hk => (Finset.mem_filter.1 hk).2⟩

private theorem sound {i : QuadraticEquationsInstance} {c : Certificate}
    (h : verify (i, c) = true) : WellFormed i ∧ QuadraticEquationsFeasible i := by
  obtain ⟨hq, hs, hd, hK, hz⟩ := verify_iff.1 h
  refine ⟨⟨prime_of_primalityCheck hq, hs, ?_, hK⟩, (feasible_iff i).2 ⟨_, hz⟩⟩
  exact List.pairwise_map.2 (hd.imp fun ⟨A, _, hA⟩ he => hA (congrArg _ he))

/-! ### The table of a point -/

/-- The indices of the variables that occur in the polynomials of `P`. -/
private def indices (P : List Terms) : List ℕ := (P.flatten.map Prod.snd).flatten

private theorem mem_indices {P : List Terms} {p : Terms} (hp : p ∈ P) {t : ℕ × List ℕ}
    (ht : t ∈ p) {j : ℕ} (hj : j ∈ t.2) : j ∈ indices P :=
  List.mem_flatten.2 ⟨t.2, List.mem_map.2 ⟨t, List.mem_flatten.2 ⟨p, hp, ht⟩, rfl⟩, hj⟩

/-- The table of the coordinates of `x` with index in `s`. -/
private noncomputable def table {q n : ℕ} (s : List ℕ) (x : Fin n → ZMod q) : Table :=
  s.toFinset.toList.map fun j => (j, if h : j < n then (x ⟨j, h⟩).val else 0)

private theorem eval_table {q n : ℕ} [NeZero q] {P : List Terms} {p : Terms} (hp : p ∈ P)
    (hlt : ∀ t ∈ p, ∀ j ∈ t.2, j < n) (x : Fin n → ZMod q) :
    MvPolynomial.eval (point q n (table (indices P) x)) (poly q n p) =
      MvPolynomial.eval x (poly q n p) := by
  rw [eval_poly hlt (value (table (indices P) x)) _ fun _ _ _ _ _ => rfl,
    eval_poly hlt (value (table (indices P) x)) x fun t ht j hj h => ?_]
  have hv : value (table (indices P) x) j = (x ⟨j, h⟩).val := by
    simp [value, table, Function.comp_def, mem_indices hp ht hj, h]
  rw [hv, ZMod.natCast_zmod_val]

/-! ### Lengths of certificates -/

private theorem length_encode_le_of_mem {β : Type} [BitstringEncoding β] {a : β} {l : List β}
    (h : a ∈ l) : (bitEncode a).length ≤ (bitEncode l).length := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem h
  simp only [PolyRaw.encode_append, PolyRaw.encode_cons, List.length_append, length_delimit]
  omega

private theorem length_encode_flatten_le {β : Type} [BitstringEncoding β] (L : List (List β)) :
    (bitEncode L.flatten).length ≤ (bitEncode L).length := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    simp only [List.flatten_cons, PolyRaw.encode_append, PolyRaw.encode_cons, List.length_append,
      length_delimit]
    omega

private theorem length_encode_map_snd_le {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ]
    (l : List (β × γ)) : (bitEncode (l.map Prod.snd)).length ≤ (bitEncode l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, PolyRaw.encode_cons, PolyRaw.encode_prod, List.length_append,
      length_delimit]
    omega

private theorem length_encode_indices_le (P : List Terms) :
    (bitEncode (indices P)).length ≤ (bitEncode P).length :=
  (length_encode_flatten_le _).trans
    ((length_encode_map_snd_le _).trans (length_encode_flatten_le P))

private theorem length_encode_table_le {q n N : ℕ} [NeZero q] {s : List ℕ} (x : Fin n → ZMod q)
    (hs : (bitEncode s).length ≤ N) (hq : q.size ≤ N) :
    (bitEncode (table s x)).length ≤ N * (6 * N + 3) := by
  have hl : (table s x).length ≤ N := by
    rw [table, List.length_map, Finset.length_toList]
    exact (List.toFinset_card_le s).trans ((PolyRaw.length_le_encode_list s).trans hs)
  refine (length_encode_list_le _ (3 * N + 1) fun e he => ?_).trans
    ((Nat.mul_le_mul_right _ hl).trans_eq (by ring))
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  have h₁ := (length_encode_le_of_mem (List.mem_toFinset.1 (Finset.mem_toList.1 hj))).trans hs
  have h₂ : (if h : j < n then (x ⟨j, h⟩).val else 0).size ≤ N := by
    split
    · exact (Nat.size_le_size (ZMod.val_lt _).le).trans hq
    · simp
  rw [BinaryNatEncoding.length_bitEncode] at h₁
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  dsimp only
  omega

private theorem length_encode_certificate_le {q n : ℕ} [NeZero q] {P : List Terms} (K : ℕ)
    {c : List (ℕ × List ℕ)} (hc : (bitEncode c).length ≤ 17 * q.size ^ 2)
    (y : Terms × Terms → Fin n → ZMod q) (x : Fin n → ZMod q) :
    (bitEncode ((c, (P ×ˢ P).map fun r => table (indices P) (y r), table (indices P) x) :
      Certificate)).length ≤
      25 * ((bitEncode ((q, n, P, K) : QuadraticEquationsInstance)).length + 1) ^ 4 := by
  obtain ⟨N, hN⟩ : ∃ N, N = (bitEncode ((q, n, P, K) : QuadraticEquationsInstance)).length :=
    ⟨_, rfl⟩
  rw [← hN]
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode] at hN ⊢
  have hq : q.size ≤ N := by omega
  have hP : (bitEncode P).length ≤ N := by omega
  have ht (z : Fin n → ZMod q) :=
    length_encode_table_le z ((length_encode_indices_le P).trans hP) hq
  have hl : ((P ×ˢ P).map fun r => table (indices P) (y r)).length ≤ N * N := by
    have := (PolyRaw.length_le_encode_list P).trans hP
    rw [List.length_map, List.length_product]
    exact Nat.mul_le_mul this this
  have h₁ := hc.trans (Nat.mul_le_mul_left 17 (Nat.pow_le_pow_left hq 2))
  have h₂ := (length_encode_list_le ((P ×ˢ P).map fun r => table (indices P) (y r))
    (N * (6 * N + 3)) fun A hA => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hA
      exact ht _).trans (Nat.mul_le_mul_right _ hl)
  have h₃ := ht x
  have e₁ : N * N * (2 * (N * (6 * N + 3)) + 1) = 12 * N ^ 4 + 6 * N ^ 3 + N ^ 2 := by ring
  have e₂ : N * (6 * N + 3) = 6 * N ^ 2 + 3 * N := by ring
  have e₃ : 25 * (N + 1) ^ 4 = 25 * N ^ 4 + 100 * N ^ 3 + 150 * N ^ 2 + 100 * N + 25 := by ring
  rw [e₁] at h₂
  rw [e₂] at h₃
  rw [e₃]
  omega

/-! ### Membership in NP -/

private theorem complete {i : QuadraticEquationsInstance} (hw : WellFormed i)
    (hf : QuadraticEquationsFeasible i) : ∃ c : Certificate, verify (i, c) = true ∧
      (bitEncode c).length ≤ 25 * ((bitEncode i).length + 1) ^ 4 := by
  obtain ⟨hq, hs, hd, hK⟩ := hw
  have : NeZero i.1 := ⟨hq.ne_zero⟩
  obtain ⟨x, hx⟩ := (feasible_iff i).1 hf
  obtain ⟨c, hc, hcl⟩ := exists_primalityCheck hq
  have hlt : ∀ p ∈ i.2.2.1, ∀ t ∈ p, ∀ j ∈ t.2, j < i.2.1 :=
    fun p hp t ht => (hs p hp t ht).2.2.2
  have hnd : ∀ p ∈ i.2.2.1, ∀ t ∈ p, t.2.Nodup := fun p hp t ht => (hs p hp t ht).2.1
  -- A point for every two polynomials, at which they differ if they are distinct.
  have hsep (r : Terms × Terms) : ∃ y : Fin i.2.1 → ZMod i.1, r.1 ∈ i.2.2.1 → r.2 ∈ i.2.2.1 →
      poly i.1 i.2.1 r.1 ≠ poly i.1 i.2.1 r.2 →
        MvPolynomial.eval y (poly i.1 i.2.1 r.1) ≠ MvPolynomial.eval y (poly i.1 i.2.1 r.2) := by
    by_cases h : r.1 ∈ i.2.2.1 ∧ r.2 ∈ i.2.2.1 ∧ poly i.1 i.2.1 r.1 ≠ poly i.1 i.2.1 r.2
    · obtain ⟨y, hy⟩ := exists_eval_ne hq (hnd _ h.1) (hnd _ h.2.1) h.2.2
      exact ⟨y, fun _ _ _ => hy⟩
    · exact ⟨0, fun h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ h⟩
  choose y hy using hsep
  refine ⟨(c, (i.2.2.1 ×ˢ i.2.2.1).map fun r => table (indices i.2.2.1) (y r),
    table (indices i.2.2.1) x), verify_iff.2 ⟨hc, hs, ?_, hK, ?_⟩, ?_⟩
  · refine (List.pairwise_map.1 hd).imp_of_mem fun {p p'} h h' hne => ?_
    refine ⟨_, List.mem_map.2 ⟨(p, p'), List.mem_product.2 ⟨h, h'⟩, rfl⟩, ?_⟩
    rw [eval_table h (hlt p h), eval_table h' (hlt p' h')]
    exact hy (p, p') h h' hne
  · refine hx.trans_eq (congrArg List.sum (List.map_congr_left fun p h => ?_))
    rw [eval_table h (hlt p h)]
  · exact length_encode_certificate_le (n := i.2.1) i.2.2.2 hcl y x

/-- **SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF[q] belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem quadraticEquations_mem_NP :
    quadraticEquationsDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hi : PolyCanonical QuadraticEquationsInstance :=
    polyCanonical_prod hn (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list
      (polyCanonical_list (polyCanonical_prod hn (polyCanonical_list hn)))) hn))
  have di : PolyDecodable QuadraticEquationsInstance :=
    polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_list dn)))) dn))
  have hc : PolyCanonical Certificate :=
    polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn (polyCanonical_list hn)))
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list (polyCanonical_prod hn hn)))
        (polyCanonical_list (polyCanonical_prod hn hn)))
  have dc : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_list dn)))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list (polyDecodable_prod dn dn)))
        (polyDecodable_list (polyDecodable_prod dn dn)))
  refine mem_NP_of_polyRaw hi di hc dc (P := fun i => WellFormed i ∧ QuadraticEquationsFeasible i)
    (fun x => ?_) polyVerify (fun _ _ => sound) (25 * (Polynomial.X + 1) ^ 4) fun i h => ?_
  · cases h : bitDecode (α := QuadraticEquationsInstance) x <;> simp [quadraticEquationsDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFq
