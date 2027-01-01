/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.TheoryOfComputation.ConstraintSatisfaction
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# CSP(A) belongs to NP

For a triple `A = (σ, m, R)` of the shape of a finite relational structure, `cspDec A` accepts
the encodings of the well-formed finite structures `X = (σ, n, S)` over the signature `σ` of `A`
that have a homomorphism to `A`. This module proves that `cspDec A` belongs to NP for every such
triple, well formed or not (`cspDec_mem_NP`), and derives the statement for well-formed templates
(`csp_mem_NP`).

A certificate is a list `T` of pairs `(x, v)`: a value `v` for an element `x`. The check
`check A X T` asks that `X` is well formed and has the signature `σ`, that `T` gives each element
at most one value, that every value in `T` is below `m` and `0 < m`, and that every tuple
`(x₁, …, x_r)` listed for a symbol `s` in `X` has a tuple `(v₁, …, v_r)` listed for `s` in `A`
with `(xⱼ, vⱼ) ∈ T` for each `j`. Elements are only compared, never enumerated, so the certificate
stays short when `n` is large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed structure over `σ`
  with a homomorphism to `A` (an element listed in `T` goes to its value, any other element to
  `0`), and a well-formed structure over `σ` with a homomorphism `f` to `A` passes the certificate
  that lists `(x, f x)` at each occurrence of an element `x` in a tuple of `X`; that certificate
  has at most `(2 b + 11) (|x| + 1)²` bits on an encoding `x` of `X`, where `b` is the number of
  binary digits of `m` (`length_certificateOf_le_of_decode`).
* `checkPoly`: polynomial-time tests on decoded inputs, using `BusRouting.Reads.zip` to
  compare signatures, relations and tuples position by position.
* `cspDec_mem_NP`: `CSP(A)` belongs to NP for every triple `A`; `csp_mem_NP`: the statement for
  well-formed templates.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.CSP

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.NPComplete DecodedInputTests
open ConjunctiveBooleanQuery (length_encode_pairs_le)
open MinimumEquivalentDigraph (size_decodeNat_le)

/-! ### The check on decoded structures -/

/-- The certificate: pairs `(x, v)` giving the value `v` of the element `x`. -/
private abbrev Certificate := List (ℕ × ℕ)

/-- The relations of `A`, one for each symbol of its signature: the `s`-th listed relation of `A`,
or no tuple when `A` lists fewer relations. -/
private def templateRels (A : FinRelStruct) : List (List (List ℕ)) :=
  (List.range A.1.length).map fun s => A.2.2.getD s []

/-- A relation of arity `r` whose tuples have length `r` and entries below `n`. -/
private def relationOk (n r : ℕ) (R : List (List ℕ)) : Bool :=
  R.all fun t => decide (t.length = r) && t.all fun v => decide (v < n)

/-- The certificate lists the pair `(a, b)`. -/
private def entryIn (T : Certificate) (a b : ℕ) : Bool :=
  T.any fun p => decide (p.1 = a) && decide (p.2 = b)

/-- The certificate sends the tuple `t` to the tuple `u`, position by position. -/
private def tupleMatch (T : Certificate) (t u : List ℕ) : Bool :=
  decide (t.length = u.length) && (t.zip u).all fun q => entryIn T q.1 q.2

/-- The certificate sends every tuple of the relation `R` to some tuple of the relation `U`. -/
private def relationHom (T : Certificate) (R U : List (List ℕ)) : Bool :=
  R.all fun t => U.any fun u => tupleMatch T t u

/-- The certificate gives each element at most one value. -/
private def certificateOk (T : Certificate) : Bool :=
  T.all fun p => T.all fun q => !decide (p.1 = q.1) || decide (p.2 = q.2)

/-- The check of a certificate `T` against a decoded structure `X`, for the triple `A`. -/
private def check (A X : FinRelStruct) (T : Certificate) : Bool :=
  (X.1.all fun r => decide (0 < r)) && decide (0 < X.2.1) &&
    (decide (X.1.length = X.2.2.length) &&
      (X.1.zip X.2.2).all fun p => relationOk X.2.1 p.1 p.2) &&
    (decide (X.1.length = A.1.length) && (X.1.zip A.1).all fun p => decide (p.1 = p.2)) &&
    (decide (X.2.2.length = (templateRels A).length) &&
      (X.2.2.zip (templateRels A)).all fun p => relationHom T p.1 p.2) &&
    certificateOk T && (T.all fun p => decide (p.2 < A.2.1)) && decide (0 < A.2.1)

/-- A lockstep check of two lists holds exactly when it holds position by position. -/
private theorem forall₂_iff_zipAll {α β : Type} (Q : α → β → Bool) (l₁ : List α) (l₂ : List β) :
    List.Forall₂ (fun a b => Q a b = true) l₁ l₂ ↔
      decide (l₁.length = l₂.length) = true ∧ ((l₁.zip l₂).all fun p => Q p.1 p.2) = true := by
  rw [List.forall₂_iff_zip, decide_eq_true_eq, List.all_eq_true]
  exact and_congr_right fun _ => ⟨fun h p hp => h hp, fun h _ _ hab => h _ hab⟩

/-- The entries of the tuples of a well-formed structure are elements of its domain. -/
private theorem lt_of_mem_of_wellFormed {X : FinRelStruct} (hw : StructWellFormed X)
    {R : List (List ℕ)} (hR : R ∈ X.2.2) {t : List ℕ} (ht : t ∈ R) {x : ℕ} (hx : x ∈ t) :
    x < X.2.1 := by
  obtain ⟨-, -, hlen, hrel⟩ := hw
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hR
  exact (hrel s (hlen ▸ hs) t (by rw [List.getD_eq_getElem _ _ hs]; exact ht)).2 x hx

/-- **Soundness.** A passing certificate gives a well-formed structure over the signature of `A`
with a homomorphism to `A`. -/
private theorem check_sound {A X : FinRelStruct} {T : Certificate} (h : check A X T = true) :
    StructWellFormed X ∧ 0 < X.2.1 ∧ X.1 = A.1 ∧ HomExists X A := by
  classical
  obtain ⟨σ, n, Rs⟩ := X
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3a, h3b⟩, h4a, h4b⟩, h5a, h5b⟩, h6⟩, h7⟩, h8⟩ := h
  have hn : 0 < n := of_decide_eq_true h2
  have hA : 0 < A.2.1 := of_decide_eq_true h8
  have h3 := (forall₂_iff_zipAll (relationOk n) σ Rs).mpr ⟨h3a, h3b⟩
  have h4 := (forall₂_iff_zipAll (fun a b => decide (a = b)) σ A.1).mpr ⟨h4a, h4b⟩
  have h5 := (forall₂_iff_zipAll (relationHom T) Rs (templateRels A)).mpr ⟨h5a, h5b⟩
  simp only [decide_eq_true_eq] at h4
  rw [List.forall₂_eq_eq_eq] at h4
  simp only [certificateOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h6
  simp only [List.all_eq_true, decide_eq_true_eq] at h7
  have hlen : σ.length = Rs.length := h3.length_eq
  -- An element listed in `T` goes to its value, any other element to `0`.
  let f : ℕ → ℕ := fun x => if hx : ∃ v, (x, v) ∈ T then Classical.choose hx else 0
  have hf : ∀ x v, (x, v) ∈ T → f x = v := by
    intro x v hxv
    have hx : ∃ v, (x, v) ∈ T := ⟨v, hxv⟩
    have hc := Classical.choose_spec hx
    simp only [f, hx, dite_true]
    rcases h6 _ hc _ hxv with h | h
    · exact absurd rfl h
    · exact h
  have hfA : ∀ x, f x < A.2.1 := by
    intro x
    by_cases hx : ∃ v, (x, v) ∈ T
    · simp only [f, hx, dite_true]
      exact h7 _ (Classical.choose_spec hx)
    · simp only [f, hx, dite_false]
      exact hA
  have hmem : ∀ a b, entryIn T a b = true → (a, b) ∈ T := by
    intro a b hab
    simp only [entryIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
    obtain ⟨p, hp, rfl, rfl⟩ := hab
    exact hp
  refine ⟨⟨fun r hr => ?_, hn, hlen.symm, fun s hs t ht => ?_⟩, hn, h4, f, fun x _ => hfA x, h4,
    fun s hs t ht => ?_⟩
  · have := List.all_eq_true.mp h1 r hr
    rw [decide_eq_true_eq] at this
    exact this
  · have hs' : s < Rs.length := hlen ▸ hs
    rw [List.getD_eq_getElem _ _ hs'] at ht
    rw [List.getD_eq_getElem _ _ hs]
    have := h3.get hs hs'
    simp only [List.get_eq_getElem, relationOk, List.all_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at this
    exact this t ht
  · have hs' : s < Rs.length := hlen ▸ hs
    have hs'' : s < (templateRels A).length := h5.length_eq ▸ hs'
    have hU : (templateRels A)[s] = A.2.2.getD s [] := by simp [templateRels]
    have := h5.get hs' hs''
    simp only [List.get_eq_getElem, hU, relationHom, List.all_eq_true, List.any_eq_true] at this
    rw [List.getD_eq_getElem _ _ hs'] at ht
    obtain ⟨u, hu, hm⟩ := this t ht
    simp only [tupleMatch, Bool.and_eq_true] at hm
    have hm' := (forall₂_iff_zipAll (entryIn T) t u).mpr hm
    have hmap : List.Forall₂ (fun a b => a = b) (t.map f) u :=
      List.forall₂_map_left_iff.mpr (hm'.imp fun a b hab => hf a b (hmem a b hab))
    rw [List.forall₂_eq_eq_eq] at hmap
    rw [hmap]
    exact hu

/-- The certificate of a map `f`: the pair `(x, f x)` at each occurrence of an element `x` in a
tuple of the relations `Rs`. -/
private def certificateOf (Rs : List (List (List ℕ))) (f : ℕ → ℕ) : Certificate :=
  Rs.flatMap fun R => R.flatMap fun t => t.map fun x => (x, f x)

private theorem mem_certificateOf {Rs : List (List (List ℕ))} {f : ℕ → ℕ} {p : ℕ × ℕ}
    (hp : p ∈ certificateOf Rs f) : p.2 = f p.1 ∧ ∃ R ∈ Rs, ∃ t ∈ R, p.1 ∈ t := by
  simp only [certificateOf, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨R, hR, t, ht, x, hx, rfl⟩ := hp
  exact ⟨rfl, R, hR, t, ht, hx⟩

/-- **Completeness.** A well-formed structure over the signature of `A` with a homomorphism `f` to
`A` passes the certificate of `f`. -/
private theorem check_complete {A X : FinRelStruct} (hw : StructWellFormed X) (hsig : X.1 = A.1)
    {f : ℕ → ℕ} (hf : IsHom X A f) : check A X (certificateOf X.2.2 f) = true := by
  have hent := fun {R} (hR : R ∈ X.2.2) {t} (ht : t ∈ R) {x} (hx : x ∈ t) =>
    lt_of_mem_of_wellFormed hw hR ht hx
  obtain ⟨σ, n, Rs⟩ := X
  obtain ⟨hsw, hn, hlen, hrel⟩ := hw
  obtain ⟨hfA, -, hhom⟩ := hf
  dsimp only at hsig hsw hn hlen hrel hfA hhom hent ⊢
  have hmemT : ∀ R ∈ Rs, ∀ t ∈ R, ∀ x ∈ t, (x, f x) ∈ certificateOf Rs f := by
    intro R hR t ht x hx
    simp only [certificateOf, List.mem_flatMap, List.mem_map]
    exact ⟨R, hR, t, ht, x, hx, rfl⟩
  simp only [check, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, decide_eq_true hn⟩, (forall₂_iff_zipAll (relationOk n) σ Rs).mp ?_⟩,
    (forall₂_iff_zipAll (fun a b => decide (a = b)) σ A.1).mp ?_⟩,
    (forall₂_iff_zipAll (relationHom (certificateOf Rs f)) Rs (templateRels A)).mp ?_⟩, ?_⟩, ?_⟩,
    decide_eq_true (lt_of_le_of_lt (Nat.zero_le _) (hfA 0 hn))⟩
  · simp only [List.all_eq_true, decide_eq_true_eq]
    exact fun r hr => hsw r hr
  · refine List.forall₂_iff_get.mpr ⟨hlen.symm, fun i h₁ h₂ => ?_⟩
    simp only [List.get_eq_getElem, relationOk, List.all_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    intro t ht
    have := hrel i h₁ t (by rw [List.getD_eq_getElem _ _ h₂]; exact ht)
    rw [List.getD_eq_getElem _ _ h₁] at this
    exact this
  · rw [hsig]
    exact List.forall₂_same.mpr fun a _ => decide_eq_true rfl
  · have hlenU : (templateRels A).length = σ.length := by simp [templateRels, hsig]
    refine List.forall₂_iff_get.mpr ⟨by rw [hlenU, hlen], fun i h₁ h₂ => ?_⟩
    have hU : (templateRels A)[i] = A.2.2.getD i [] := by simp [templateRels]
    have hi : i < σ.length := hlen ▸ h₁
    simp only [List.get_eq_getElem, hU, relationHom, List.all_eq_true, List.any_eq_true]
    intro t ht
    refine ⟨t.map f, hhom i hi t (by rw [List.getD_eq_getElem _ _ h₁]; exact ht), ?_⟩
    simp only [tupleMatch, Bool.and_eq_true]
    refine (forall₂_iff_zipAll (entryIn (certificateOf Rs f)) t (t.map f)).mp ?_
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun x hx => ?_
    simp only [entryIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(x, f x), hmemT _ (List.getElem_mem h₁) t ht x hx, rfl, rfl⟩
  · simp only [certificateOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    intro p hp q hq
    obtain ⟨hp₂, -⟩ := mem_certificateOf hp
    obtain ⟨hq₂, -⟩ := mem_certificateOf hq
    by_cases h : p.1 = q.1
    · exact Or.inr (by rw [hp₂, hq₂, h])
    · exact Or.inl h
  · simp only [List.all_eq_true, decide_eq_true_eq]
    intro p hp
    obtain ⟨hp₂, R, hR, t, ht, hx⟩ := mem_certificateOf hp
    rw [hp₂]
    exact hfA _ (hent hR ht hx)

/-! ### Polynomial-time tests on decoded inputs -/

private theorem checkPoly (A : FinRelStruct) :
    Checks (fun z : FinRelStruct × Certificate => check A z.1 z.2 = true) := by
  have h := Reads.self (α := FinRelStruct × Certificate)
  have hσ := h.fst.fst
  have hn := h.fst.snd.fst
  have hR := h.fst.snd.snd
  have hT := h.snd
  simp only [check, Bool.and_eq_true, ← forall₂_iff_zipAll,
    ← forall₂_iff_zipAll (fun a b : ℕ => decide (a = b)), and_assoc]
  simp only [decide_eq_true_eq]
  apply Checks.and
  · simp only [List.all_eq_true, decide_eq_true_eq]
    apply Checks.all hσ
    exact Checks.lt (Reads.const 0) Reads.self.snd
  apply Checks.and (Checks.lt (Reads.const 0) hn)
  apply Checks.and
  · apply BusRouting.Reads.zip hσ hR
    simp only [relationOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    apply Checks.all Reads.self.snd.snd
    apply Checks.and (Checks.lengthEq Reads.self.snd Reads.self.fst.snd.fst)
    apply Checks.all Reads.self.snd
    exact Checks.lt Reads.self.snd hn.lift.lift.lift
  apply Checks.and
  · apply BusRouting.Reads.zip hσ (Reads.const A.1)
    exact Checks.eq Reads.self.snd.fst Reads.self.snd.snd
  apply Checks.and
  · apply BusRouting.Reads.zip hR (Reads.const (templateRels A))
    simp only [relationHom, List.all_eq_true, List.any_eq_true]
    apply Checks.all Reads.self.snd.fst
    apply Checks.any Reads.self.fst.snd.snd
    simp only [tupleMatch, Bool.and_eq_true, ← forall₂_iff_zipAll]
    apply BusRouting.Reads.zip Reads.self.fst.snd Reads.self.snd
    simp only [entryIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    apply Checks.any hT.lift.lift.lift.lift
    exact (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst).and
      (Checks.eq Reads.self.snd.snd Reads.self.fst.snd.snd)
  apply Checks.and
  · simp only [certificateOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    apply Checks.all hT
    apply Checks.all hT.lift
    exact (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst).not.or
      (Checks.eq Reads.self.fst.snd.snd Reads.self.snd.snd)
  refine Checks.and ?_ (Checks.lt (Reads.const 0) (Reads.const A.2.1))
  simp only [List.all_eq_true, decide_eq_true_eq]
  apply Checks.all hT
  exact Checks.lt Reads.self.snd.snd (Reads.const A.2.1)

/-! ### The certificate is short -/

/-- **The certificate is short.** For a homomorphism `f` from a well-formed structure `X` to `A`,
the certificate of `f` has at most `(2 b + 11) (|x| + 1)²` bits on an encoding `x` of `X`, where
`b` is the number of binary digits of the domain size of `A`. -/
private theorem length_certificateOf_le_of_decode {A : FinRelStruct} {x : List Bool}
    {X : FinRelStruct} (hx : bitDecode x = some X) (hw : StructWellFormed X) {f : ℕ → ℕ}
    (hf : IsHom X A f) :
    (bitEncode (certificateOf X.2.2 f)).length ≤ (2 * A.2.1.size + 11) * (x.length + 1) ^ 2 := by
  have hent := fun {R} (hR : R ∈ X.2.2) {t} (ht : t ∈ R) {y} (hy : y ∈ t) =>
    lt_of_mem_of_wellFormed hw hR ht hy
  obtain ⟨σ, n, Rs⟩ := X
  obtain ⟨Sp, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Np, Rp, rfl, hNp, hRp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  have en : decodeNat Np = n := Option.some.inj hNp
  dsimp only at hent hf ⊢
  have hcount : (certificateOf Rs f).length ≤ Rp.length := by
    have hl : (certificateOf Rs f).length = (Rs.map fun R => (R.map List.length).sum).sum := by
      simp [certificateOf, List.length_flatMap]
    rw [hl]
    exact sum_le_of_decode _ (fun b R hb => sum_le_of_decode List.length
      (fun b' t ht => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le ht) hb) hRp
  have hsize : ∀ p ∈ certificateOf Rs f, p.1.size ≤ n.size ∧ p.2.size ≤ A.2.1.size := by
    intro p hp
    obtain ⟨hp₂, R, hR, t, ht, hy⟩ := mem_certificateOf hp
    have hpn := hent hR ht hy
    exact ⟨Nat.size_le_size hpn.le, hp₂ ▸ Nat.size_le_size (hf.1 _ hpn).le⟩
  have hl := length_encode_pairs_le _ _ _ hsize
  have hsn := size_decodeNat_le Np
  rw [en] at hsn
  have h₁ : (certificateOf Rs f).length * (4 * n.size + 2 * A.2.1.size + 3) ≤
      Rp.length * (4 * (Np.length + 1) + 2 * A.2.1.size + 3) :=
    Nat.mul_le_mul hcount (by omega)
  simp only [List.length_append, length_delimit]
  set L := 2 * Sp.length + 1 + (2 * Np.length + 1 + Rp.length)
  have h₂ : Rp.length * (4 * (Np.length + 1) + 2 * A.2.1.size + 3) ≤
      L * (4 * L + 2 * A.2.1.size + 7) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₃ : L * (4 * L + 2 * A.2.1.size + 7) ≤ (2 * A.2.1.size + 11) * (L + 1) ^ 2 := by
    nlinarith [Nat.zero_le (A.2.1.size * L * L), Nat.zero_le (A.2.1.size * L), Nat.zero_le (L * L)]
  exact hl.trans (h₁.trans (h₂.trans h₃))

/-! ### CSP(A) belongs to NP -/

/-- **CSP(A) lies in NP for every triple A, well formed or not.** Let $A = (\sigma, m, (R_s)_s)$ be
any triple of a finite list $\sigma = (\sigma_0, \dots, \sigma_{k-1})$ of natural numbers, a natural
number $m$ and a finite list $(R_s)_s$ of finite lists of tuples of natural numbers, well formed
or not; for $s < k$, read $R_s$ as the empty list when $A$ lists at most $s$ relations. Let
$\mathrm{CSP}(A)$ be the decision problem that accepts a bit string exactly when it decodes, under
the canonical bitstring encoding, to a triple $X = (\sigma, n, (S_s)_s)$ with the same list
$\sigma$ such that

- $X$ is a well-formed finite structure: $\sigma_s \ge 1$ for every $s < k$, $n \ge 1$, $X$ lists
  exactly $k$ relations $S_0, \dots, S_{k-1}$, and every tuple of $S_s$ has length $\sigma_s$ and
  entries below $n$;
- $X$ has a homomorphism to $A$: a map $f$ from the natural numbers to the natural numbers with
  $f(x) < m$ for every $x < n$ such that, for every $s < k$ and every tuple $(x_1, \dots, x_r)$
  of $S_s$, the tuple $(f(x_1), \dots, f(x_r))$ belongs to $R_s$.

Then $\mathrm{CSP}(A)$ belongs to NP: there are a polynomial $p$ with natural-number coefficients
and a polynomial-time computable test $V$ on pairs of bit strings such that a bit string $x$ is
accepted exactly when $V(x, w)$ holds for some bit string $w$ of length at most
$p(\lvert x \rvert)$, where $\lvert x \rvert$ is the length of $x$. Polynomial time refers to the
canonical bitstring encodings of pairs of bit strings and of Booleans.

Source: derived here. -/
public theorem cspDec_mem_NP (A : FinRelStruct) : cspDec A ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have ht := polyDecodable_list hn
  have hi : PolyDecodable FinRelStruct := polyDecodable_prod ht
    (polyDecodable_prod hn (polyDecodable_list (polyDecodable_list ht)))
  have hc : PolyDecodable Certificate := polyDecodable_list (polyDecodable_prod hn hn)
  refine mem_NP_of_checks
    (good := fun X => StructWellFormed X ∧ 0 < X.2.1 ∧ X.1 = A.1 ∧ HomExists X A)
    (check := fun X T => check A X T = true) hi hc
    (Polynomial.C (2 * A.2.1.size + 11) * (Polynomial.X + 1) ^ 2) (fun x => ?_) (checkPoly A)
    (fun _ _ h => check_sound h) (fun x X hx hg => ?_)
  · cases hx : bitDecode (α := FinRelStruct) x <;> simp [cspDec, hx]
  · obtain ⟨hw, -, hsig, f, hf⟩ := hg
    exact ⟨certificateOf X.2.2 f, check_complete hw hsig hf,
      by simpa using length_certificateOf_le_of_decode hx hw hf⟩

-- The template hypothesis is not needed: `cspDec_mem_NP` proves this for every triple `A`.
set_option linter.unusedVariables false in
/-- **Every finite-template CSP lies in NP.** Let `A` be a well-formed finite relational
template (finite signature with arities at least `1`, finite nonempty domain). Then `CSP(A)`
is in `Cslib.Complexity.NP`: a candidate homomorphism is a polynomial-size certificate,
checkable against the finitely many listed tuples.

Source: Tomás Feder and Moshe Y. Vardi, "The Computational Structure of Monotone Monadic SNP
and Constraint Satisfaction: A Study through Datalog and Group Theory", SIAM Journal on
Computing 28(1) (1998); Andrei Bulatov, Peter Jeavons and Andrei Krokhin, "Classifying the
Complexity of Constraints Using Finite Algebras", SIAM Journal on Computing 34(3) (2005). -/
@[nolint unusedArguments]
public theorem csp_mem_NP (A : FinRelStruct) (hA : TemplateWellFormed A) :
    cspDec A ∈ Cslib.Complexity.NP :=
  cspDec_mem_NP A

end MetaMathlibExt.Complexity.CSP
