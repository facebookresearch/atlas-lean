/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONJUNCTIVE BOOLEAN QUERY belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR31] CONJUNCTIVE BOOLEAN QUERY,
p. 233 (reference [Chandra and Merlin, 1977]; transformation from CLIQUE);
A. K. Chandra and P. M. Merlin, "Optimal implementation of conjunctive queries in relational
data bases", Proceedings of the 9th Annual ACM Symposium on Theory of Computing (STOC 1977),
77-90, doi:10.1145/800105.803397.
-/
module

public import CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# CONJUNCTIVE BOOLEAN QUERY belongs to NP

A certificate is a list `T` of pairs `(v, e)`: the value `e` of the variable `y_v` at each
occurrence of a variable in the query. The check `check i T` asks that the instance is well
formed, that `l = 0` or `D` is nonempty, that `T` gives each variable at most one value, and that
each atom `Rⱼ(u₁, …, u_d)` has a tuple `(e₁, …, e_d)` of `Rⱼ` with `eₖ = uₖ` for each domain
element `uₖ` and `(v, eₖ) ∈ T` for each variable `uₖ = y_v`. Variables and domain elements are
only compared, never enumerated, so the certificate stays short when `l` and `|D|` are large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance whose query
  is true (a variable that occurs in the query takes its value in `T`, any other variable `0`),
  and a well-formed instance whose query is true passes the certificate of a satisfying
  assignment, which has at most `9 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le_of_decode`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `conjunctiveBooleanQuery_mem_NP`: CONJUNCTIVE BOOLEAN QUERY belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConjunctiveBooleanQuery

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: the value `e` of the variable `y_v` for pairs `(v, e)`. -/
private abbrev Certificate := List (ℕ × ℕ)

/-- An argument term `u` takes the value `e`: `(v, e) ∈ T` for the variable `y_v`, and `e = c`
for the domain element `c`. -/
private def termTakes (T : Certificate) (u : Bool × ℕ) (e : ℕ) : Bool :=
  if u.1 then T.any fun p => decide (p.1 = u.2) && decide (p.2 = e) else decide (u.2 = e)

/-- The arguments `us` of an atom take the values of the tuple `t`, position by position. -/
private def argsTake (T : Certificate) (us : List (Bool × ℕ)) (t : List ℕ) : Bool :=
  decide (us.length = t.length) && (us.zip t).all fun p => termTakes T p.1 p.2

/-- A relation of arity `d` whose tuples have length `d` and entries below `n`. -/
private def relationOk (n : ℕ) (r : ℕ × List (List ℕ)) : Bool :=
  r.2.all fun t => decide (t.length = r.1) && t.all fun e => decide (e < n)

/-- A term names a variable `y_v` with `v < l` or a domain element below `n`. -/
private def termOk (n l : ℕ) (u : Bool × ℕ) : Bool :=
  if u.1 then decide (u.2 < l) else decide (u.2 < n)

/-- An atom names a relation, has as many arguments as its arity, has well-formed terms, and
takes the values of some tuple of its relation. -/
private def atomOk (n : ℕ) (rels : List (ℕ × List (List ℕ))) (l : ℕ) (T : Certificate)
    (a : ℕ × List (Bool × ℕ)) : Bool :=
  decide (a.1 < rels.length) && decide (a.2.length = (rels.getD a.1 (0, [])).1) &&
    a.2.all (termOk n l) && (rels.getD a.1 (0, [])).2.any (argsTake T a.2)

/-- The certificate gives each variable at most one value. -/
private def certificateOk (T : Certificate) : Bool :=
  T.all fun p => T.all fun q => !decide (p.1 = q.1) || decide (p.2 = q.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : ConjunctiveBooleanQueryInstance) (T : Certificate) : Bool :=
  i.2.1.all (relationOk i.1) && i.2.2.2.all (atomOk i.1 i.2.1 i.2.2.1 T) &&
    (decide (i.2.2.1 = 0) || decide (0 < i.1)) && certificateOk T

private theorem map_eq_of_zip {X Y : Type} (f : X → Y) :
    ∀ (us : List X) (t : List Y), us.length = t.length → (∀ p ∈ us.zip t, f p.1 = p.2) →
      us.map f = t
  | [], [], _, _ => rfl
  | u :: us, e :: t, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    simp [h.1, map_eq_of_zip f us t hl h.2]

/-- **Soundness.** A passing certificate gives a well-formed instance whose query is true. -/
private theorem check_sound {i : ConjunctiveBooleanQueryInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ ConjunctiveBooleanQueryFeasible i := by
  classical
  obtain ⟨n, rels, l, atoms⟩ := i
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    at h
  obtain ⟨⟨⟨hrels, hatoms⟩, hnl⟩, hT⟩ := h
  simp only [relationOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrels
  simp only [atomOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    at hatoms
  simp only [certificateOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at hT
  -- A variable that occurs in the query takes its value in `T`, any other variable `0`.
  let σ : ℕ → ℕ := fun v =>
    if hv : (∃ a ∈ atoms, (true, v) ∈ a.2) ∧ ∃ e, (v, e) ∈ T then Classical.choose hv.2 else 0
  have hσ : ∀ a ∈ atoms, ∀ v e, (true, v) ∈ a.2 → (v, e) ∈ T → σ v = e := by
    intro a ha v e hu he
    have hv : (∃ a ∈ atoms, (true, v) ∈ a.2) ∧ ∃ e, (v, e) ∈ T := ⟨⟨a, ha, hu⟩, e, he⟩
    have hc := Classical.choose_spec hv.2
    simp only [σ, hv]
    rcases hT _ hc _ he with h | h
    · exact absurd rfl h
    · exact h
  have hmap : ∀ a ∈ atoms, a.2.map (termValue σ) ∈ (rels.getD a.1 (0, [])).2 := by
    intro a ha
    obtain ⟨⟨⟨-, -⟩, -⟩, t, ht, hargs⟩ := hatoms a ha
    simp only [argsTake, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hargs
    convert ht
    refine map_eq_of_zip _ a.2 t hargs.1 fun p hp => ?_
    have hu := (List.of_mem_zip hp).1
    have hp' := hargs.2 p hp
    obtain ⟨⟨b, v⟩, e⟩ := p
    cases b with
    | true =>
      simp only [termTakes, ite_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        at hp'
      obtain ⟨⟨k, e'⟩, hk, rfl, rfl⟩ := hp'
      exact hσ a ha k e' hu hk
    | false =>
      simpa [termTakes, termValue] using hp'
  refine ⟨⟨hrels, fun a ha => ⟨(hatoms a ha).1.1.1, (hatoms a ha).1.1.2, fun u hu => ?_⟩⟩,
    σ, ?_, hmap⟩
  · have := (hatoms a ha).1.2 u hu
    cases hb : u.1 <;> simp_all [termOk]
  · intro v hv
    dsimp only at hv ⊢
    by_cases hocc : (∃ a ∈ atoms, (true, v) ∈ a.2) ∧ ∃ e, (v, e) ∈ T
    · obtain ⟨a, ha, hu⟩ := hocc.1
      have hmem := hmap a ha
      have hj := (hatoms a ha).1.1.1
      have hr : rels.getD a.1 (0, []) ∈ rels := by
        rw [List.getD_eq_getElem _ _ hj]
        exact List.getElem_mem hj
      have := (hrels _ hr _ hmem).2 (termValue σ (true, v))
        (List.mem_map_of_mem hu)
      simpa [termValue] using this
    · have hσ0 : σ v = 0 := by simp only [σ, hocc, dite_false]
      rw [hσ0]
      rcases hnl with h | h
      · omega
      · exact h

private theorem mem_zip_map_self {X Y : Type} (f : X → Y) :
    ∀ (us : List X) (p : X × Y), p ∈ us.zip (us.map f) → p.1 ∈ us ∧ p.2 = f p.1
  | [], _, h => by simp at h
  | u :: us, p, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := mem_zip_map_self f us p h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

/-- The certificate of an assignment: the value of each variable at each of its occurrences. -/
private def certificateOf (atoms : List (ℕ × List (Bool × ℕ))) (σ : ℕ → ℕ) : Certificate :=
  atoms.flatMap fun a => (a.2.filter (·.1)).map fun u => (u.2, σ u.2)

private theorem mem_certificateOf {atoms : List (ℕ × List (Bool × ℕ))} {σ : ℕ → ℕ}
    {p : ℕ × ℕ} (hp : p ∈ certificateOf atoms σ) :
    p.2 = σ p.1 ∧ ∃ a ∈ atoms, (true, p.1) ∈ a.2 := by
  simp only [certificateOf, List.mem_flatMap, List.mem_map, List.mem_filter] at hp
  obtain ⟨a, ha, ⟨b, v⟩, ⟨hu, hb⟩, rfl⟩ := hp
  simp only at hb
  subst hb
  exact ⟨rfl, a, ha, hu⟩

/-- **Completeness.** A well-formed instance whose query is true passes the certificate of a
satisfying assignment. -/
private theorem check_complete {i : ConjunctiveBooleanQueryInstance} (hw : WellFormed i) {σ : ℕ → ℕ}
    (hσ : ∀ v < i.2.2.1, σ v < i.1)
    (hq : ∀ a ∈ i.2.2.2, a.2.map (termValue σ) ∈ (i.2.1.getD a.1 (0, [])).2) :
    check i (certificateOf i.2.2.2 σ) = true := by
  obtain ⟨n, rels, l, atoms⟩ := i
  obtain ⟨hrels, hatoms⟩ := hw
  dsimp only at hσ hq hrels hatoms ⊢
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨fun r hr => ?_, fun a ha => ?_⟩, ?_⟩, ?_⟩
  · simp only [relationOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact hrels r hr
  · obtain ⟨hj, hlen, hterms⟩ := hatoms a ha
    simp only [atomOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    refine ⟨⟨⟨hj, hlen⟩, fun u hu => ?_⟩, _, hq a ha, ?_⟩
    · have := hterms u hu
      cases hb : u.1 <;> simp_all [termOk]
    · simp only [argsTake, List.length_map, decide_true, Bool.true_and, List.all_eq_true]
      intro p hp
      obtain ⟨hu, hpe⟩ := mem_zip_map_self _ _ p hp
      obtain ⟨⟨b, v⟩, e⟩ := p
      dsimp only at hu hpe
      subst hpe
      cases b with
      | true =>
        simp only [termTakes, ite_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨(v, σ v), ?_, rfl, rfl⟩
        simp only [certificateOf, List.mem_flatMap, List.mem_map, List.mem_filter]
        exact ⟨a, ha, (true, v), ⟨hu, rfl⟩, rfl⟩
      | false => simp [termTakes, termValue]
  · by_cases hl : l = 0
    · exact Or.inl hl
    · exact Or.inr (by have := hσ 0 (by omega); omega)
  · simp only [certificateOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    intro p hp q hq'
    obtain ⟨hp2, -⟩ := mem_certificateOf hp
    obtain ⟨hq2, -⟩ := mem_certificateOf hq'
    by_cases h : p.1 = q.1
    · exact Or.inr (by rw [hp2, hq2, h])
    · exact Or.inl h

/-! ### The check on raw bit strings -/

/-- A tuple, read on `delimit (delimit N ++ d) ++ t`: it has `d` entries, each below `N`. -/
private def tupleOkRaw (c t : List Bool) : Bool :=
  frameCountEq (afterFrame c) t &&
    allF (fun N e => decide (decodeNat e < decodeNat N)) (firstFrame c) t

/-- A relation `r`, read on `delimit N ++ r`. -/
private def relationOkRaw (N r : List Bool) : Bool :=
  allF tupleOkRaw (delimit N ++ firstFrame r) (afterFrame r)

/-- A term `u`, read on `delimit (delimit N ++ L) ++ u`. -/
private def termOkRaw (c u : List Bool) : Bool :=
  if (firstFrame u).headD false then decide (decodeNat (afterFrame u) < decodeNat (afterFrame c))
  else decide (decodeNat (afterFrame u) < decodeNat (firstFrame c))

/-- A certificate pair `p` equal to the pair `k`, read on `delimit k ++ p`. -/
private def pairEqRaw (k p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame k))

/-- A term `u` taking the value `e`, read on `delimit T ++ delimit u ++ e`. -/
private def termTakesRaw (T u e : List Bool) : Bool :=
  if (firstFrame u).headD false then anyF pairEqRaw (delimit (afterFrame u) ++ e) T
  else decide (decodeNat (afterFrame u) = decodeNat e)

/-- The arguments of an atom taking the values of a tuple `t`, read on
`delimit (delimit T ++ us) ++ t`. -/
private def argsTakeRaw (c t : List Bool) : Bool :=
  all2 termTakesRaw (firstFrame c) (afterFrame c) t

/-- An atom `a`, read on `delimit (delimit N ++ delimit R ++ delimit L ++ T) ++ a`. -/
private def atomOkRaw (c a : List Bool) : Bool :=
  frameLt (firstFrame a) (firstFrame (afterFrame c)) &&
    frameCountEq (firstFrame (frameAt (firstFrame a) (firstFrame (afterFrame c))))
      (afterFrame a) &&
    allF termOkRaw (delimit (firstFrame c) ++ firstFrame (afterFrame (afterFrame c)))
      (afterFrame a) &&
    anyF argsTakeRaw (delimit (afterFrame (afterFrame (afterFrame c))) ++ afterFrame a)
      (afterFrame (frameAt (firstFrame a) (firstFrame (afterFrame c))))

/-- Two certificate pairs `p` and `q` that agree when their variables agree, read on
`delimit p ++ q`. -/
private def consistentRaw (p q : List Bool) : Bool :=
  !decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) ||
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF relationOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    allF atomOkRaw (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++
      (delimit (firstFrame (afterFrame (afterFrame x))) ++ w)))
      (afterFrame (afterFrame (afterFrame x))) &&
    ((firstFrame (afterFrame (afterFrame x))).isEmpty || !(firstFrame x).isEmpty) &&
    allF (fun T p => allF consistentRaw p T) w w

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ConjunctiveBooleanQueryInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem tupleOkRaw_eq (N D t : List Bool) {tl : List ℕ}
    (ht : bitDecode (α := List ℕ) t = some tl) :
    tupleOkRaw (delimit N ++ D) t =
      (decide (tl.length = decodeNat D) && tl.all fun e => decide (e < decodeNat N)) := by
  simp only [tupleOkRaw, firstFrame_delimit, afterFrame_delimit, frameCountEq_decode ht]
  rw [allF_decode ht]
  intro e v he
  rw [decodeNat_eq_of_decode he]

private theorem relationOkRaw_eq (N r : List Bool) {rel : ℕ × List (List ℕ)}
    (hr : bitDecode r = some rel) : relationOkRaw N r = relationOk (decodeNat N) rel := by
  obtain ⟨d, ts⟩ := rel
  obtain ⟨hd, hts⟩ := decode_pair_fields hr
  simp only [relationOkRaw, relationOk]
  rw [allF_decode hts]
  intro t tl ht
  rw [tupleOkRaw_eq N _ t ht, decodeNat_eq_of_decode hd]

private theorem termOkRaw_eq (N L u : List Bool) {term : Bool × ℕ}
    (hu : bitDecode u = some term) :
    termOkRaw (delimit N ++ L) u = termOk (decodeNat N) (decodeNat L) term := by
  obtain ⟨b, v⟩ := term
  obtain ⟨hb, hv⟩ := decode_pair_fields hu
  simp only [termOkRaw, firstFrame_delimit, afterFrame_delimit, termOk,
    decodeNat_eq_of_decode hv, bool_eq_of_decode hb, List.headD_cons]

private theorem termTakesRaw_eq (Tw u e : List Bool) {T : Certificate} {term : Bool × ℕ}
    {v : ℕ} (hT : bitDecode Tw = some T) (hu : bitDecode u = some term)
    (he : bitDecode (α := ℕ) e = some v) :
    termTakesRaw Tw u e = termTakes T term v := by
  obtain ⟨b, k⟩ := term
  obtain ⟨hb, hk⟩ := decode_pair_fields hu
  have hb' := bool_eq_of_decode hb
  cases b with
  | true =>
    simp only [termTakesRaw, hb', List.headD_cons, ite_true, termTakes]
    rw [anyF_decode hT]
    intro p q hp
    obtain ⟨q₁, q₂⟩ := q
    obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
    simp only [pairEqRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hp₁,
      decodeNat_eq_of_decode hp₂, decodeNat_eq_of_decode hk, decodeNat_eq_of_decode he]
  | false =>
    simp only [termTakesRaw, hb', List.headD_cons, Bool.false_eq_true, ite_false, termTakes,
      decodeNat_eq_of_decode hk, decodeNat_eq_of_decode he]

private theorem argsTakeRaw_eq (Tw U t : List Bool) {T : Certificate}
    {us : List (Bool × ℕ)} {tl : List ℕ} (hT : bitDecode Tw = some T)
    (hU : bitDecode U = some us) (ht : bitDecode t = some tl) :
    argsTakeRaw (delimit Tw ++ U) t = argsTake T us tl := by
  simp only [argsTakeRaw, firstFrame_delimit, afterFrame_delimit, argsTake]
  exact all2_decode hU ht fun u e term v hu he => termTakesRaw_eq Tw u e hT hu he

private theorem atomOkRaw_eq (N R L Tw a : List Bool) {rels : List (ℕ × List (List ℕ))}
    {T : Certificate} {atom : ℕ × List (Bool × ℕ)} (hR : bitDecode R = some rels)
    (hT : bitDecode Tw = some T) (ha : bitDecode a = some atom) :
    atomOkRaw (delimit N ++ (delimit R ++ (delimit L ++ Tw))) a =
      atomOk (decodeNat N) rels (decodeNat L) T atom := by
  obtain ⟨j, us⟩ := atom
  obtain ⟨hj, hus⟩ := decode_pair_fields ha
  have ej := decodeNat_eq_of_decode hj
  subst ej
  simp only [atomOkRaw, firstFrame_delimit, afterFrame_delimit, atomOk, frameLt_decode hR]
  by_cases hlt : decodeNat (firstFrame a) < rels.length
  · have hr := frameAt_decode hR hlt
    rw [List.getD_eq_getElem _ _ hlt]
    generalize rels[decodeNat (firstFrame a)] = rel at hr ⊢
    obtain ⟨d, ts⟩ := rel
    obtain ⟨hd, hts⟩ := decode_pair_fields hr
    rw [frameCountEq_decode hus, decodeNat_eq_of_decode hd,
      allF_decode hus (fun u term hu => termOkRaw_eq N L u hu), anyF_decode hts
        (fun t tl ht => argsTakeRaw_eq Tw _ t hT hus ht)]
  · simp [hlt]

private theorem consistent_eq {p q : List Bool} {x y : ℕ × ℕ} (hp : bitDecode p = some x)
    (hq : bitDecode q = some y) :
    consistentRaw p q = (!decide (x.1 = y.1) || decide (x.2 = y.2)) := by
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  obtain ⟨hq₁, hq₂⟩ := decode_pair_fields hq
  simp only [consistentRaw, decodeNat_eq_of_decode hp₁, decodeNat_eq_of_decode hp₂,
    decodeNat_eq_of_decode hq₁, decodeNat_eq_of_decode hq₂]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : ConjunctiveBooleanQueryInstance}
    {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : checkRaw x w = check i T := by
  obtain ⟨n, rels, l, atoms⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hR, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hL, hA⟩ := decode_pair_fields hx₂
  have en := decodeNat_eq_of_decode hN
  have el := decodeNat_eq_of_decode hL
  simp only [checkRaw, check]
  rw [allF_decode hR (fun r rel hr => relationOkRaw_eq _ r hr),
    allF_decode hA (fun a atom ha => atomOkRaw_eq _ _ _ w a hR hw ha),
    allF_decode hw (fun p y hp => by
      rw [allF_decode hw (fun q z hq => consistent_eq hp hq)]),
    en, el]
  congr 1
  congr 1
  rw [← el, ← en]
  simp only [decodeNat_eq_zero_iff, Nat.pos_iff_ne_zero, ne_eq]
  cases firstFrame (afterFrame (afterFrame x)) <;> cases firstFrame x <;> simp

private theorem verify_of_decode {x w : List Bool} {i : ConjunctiveBooleanQueryInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := ConjunctiveBooleanQueryInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hTup : IsPolyTime fun s => tupleOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameCountEq (hF.comp hA) hA)
      (polyAllF (P := fun N e => decide (decodeNat e < decodeNat N)) (polyNatLt hA hF)
        (hF.comp hF) hA)
  have hRel : IsPolyTime fun s => relationOkRaw (firstFrame s) (afterFrame s) :=
    polyAllF hTup (polyPack hF (hA.comp hF)) (hA.comp hA)
  have hTerm : IsPolyTime fun s => termOkRaw (firstFrame s) (afterFrame s) :=
    polyIteB (polyHead (hA.comp hF)) (polyNatLt (hA.comp hA) (hF.comp hA))
      (polyNatLt (hA.comp hA) (hF.comp hF))
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hTakes : IsPolyTime fun s => termTakesRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB (polyHead ((hA.comp hF).comp hF))
      (polyAnyF hPair (polyPack ((hA.comp hF).comp hA) (hA.comp hA)) hF)
      (polyNatEq ((hA.comp hF).comp hA) (hA.comp hA))
  have hArgs : IsPolyTime fun s => argsTakeRaw (firstFrame s) (afterFrame s) :=
    polyAll2 hTakes (hF.comp hF) (hF.comp hA) hA
  have hR : IsPolyTime fun s => firstFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hF
  have hr := polyFrameAt (hA.comp hF) hR
  have hAtom : IsPolyTime fun s => atomOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyFrameLt (hA.comp hF) hR)
      (polyFrameCountEq (hr.comp hF) (hA.comp hA)))
      (polyAllF hTerm (polyPack (hF.comp hF) (((hF.comp hA).comp hA).comp hF)) (hA.comp hA)))
      (polyAnyF hArgs (polyPack (((hF.comp hA).comp hA).comp hA) (hA.comp hA)) (hr.comp hA))
  have hCons : IsPolyTime fun s => consistentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (hF.comp hF) (hA.comp hF)))
      (polyNatEq (hF.comp hA) (hA.comp hA))
  have hRow : IsPolyTime fun s => allF consistentRaw (afterFrame s) (firstFrame s) :=
    polyAllF hCons hA hF
  have hN := hX.comp hF
  have hRs := (hX.comp hA).comp hF
  have hL := ((hX.comp hA).comp hA).comp hF
  have hAs := ((hX.comp hA).comp hA).comp hA
  have hrels := polyAllF hRel hN hRs
  have hatoms := polyAllF hAtom (polyPack hN (polyPack hRs (polyPack hL hW))) hAs
  have hnl := combine Bool.or (hL.comp polyIsEmpty) (polyNotB (hN.comp polyIsEmpty))
  have hcons := polyAllF (P := fun T p => allF consistentRaw p T) hRow hW hW
  exact combine Bool.and (combine Bool.and (combine Bool.and hrels hatoms) hnl) hcons

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable ConjunctiveBooleanQueryInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list (polyDecodable_list polyDecodable_nat))))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod
        polyDecodable_nat (polyDecodable_list (polyDecodable_prod polyDecodable_bool
          polyDecodable_nat))))))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_certificateOf_le (atoms : List (ℕ × List (Bool × ℕ))) (σ : ℕ → ℕ) :
    (certificateOf atoms σ).length ≤ (atoms.map fun a => a.2.length).sum := by
  induction atoms with
  | nil => simp [certificateOf]
  | cons a atoms ih =>
    have := List.length_filter_le (fun u : Bool × ℕ => u.1) a.2
    simp only [certificateOf, List.flatMap_cons, List.length_append, List.length_map,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem length_encode_pairs_le (T : Certificate) (a b : ℕ)
    (h : ∀ p ∈ T, p.1.size ≤ a ∧ p.2.size ≤ b) :
    (bitEncode T).length ≤ T.length * (4 * a + 2 * b + 3) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons p T ih =>
    have hp := h p (by simp)
    have hT := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode p) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- **The certificate is short.** The certificate of an assignment that keeps the variables of a
well-formed instance in `D` is at most `9 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : ConjunctiveBooleanQueryInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {σ : ℕ → ℕ}
    (hσ : ∀ v < i.2.2.1, σ v < i.1) :
    (bitEncode (certificateOf i.2.2.2 σ)).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨n, rels, l, atoms⟩ := i
  obtain ⟨Np, r₁, rfl, hNp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Rp, r₂, rfl, -, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Lp, Ap, rfl, hLp, hAp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  have en : decodeNat Np = n := Option.some.inj hNp
  have el : decodeNat Lp = l := Option.some.inj hLp
  dsimp only at hσ ⊢
  have hcount : (certificateOf atoms σ).length ≤ Ap.length :=
    (length_certificateOf_le atoms σ).trans (sum_le_of_decode (fun a => a.2.length)
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hb) hAp)
  have hsize : ∀ p ∈ certificateOf atoms σ, p.1.size ≤ l.size ∧ p.2.size ≤ n.size := by
    intro p hp
    obtain ⟨hp₂, a, ha, hu⟩ := mem_certificateOf hp
    have hv := ((hw.2 a ha).2.2 _ hu).1 rfl
    exact ⟨Nat.size_le_size hv.le, hp₂ ▸ Nat.size_le_size (hσ _ hv).le⟩
  have hl := length_encode_pairs_le _ _ _ hsize
  have hsl := size_decodeNat_le Lp
  have hsn := size_decodeNat_le Np
  rw [el] at hsl
  rw [en] at hsn
  have h₁ : (certificateOf atoms σ).length * (4 * l.size + 2 * n.size + 3) ≤
      Ap.length * (4 * (Lp.length + 1) + 2 * (Np.length + 1) + 3) :=
    Nat.mul_le_mul hcount (by omega)
  simp only [List.length_append, length_delimit]
  set X := 2 * Np.length + 1 + (2 * Rp.length + 1 + (2 * Lp.length + 1 + Ap.length))
  have h₂ : Ap.length * (4 * (Lp.length + 1) + 2 * (Np.length + 1) + 3) ≤ X * (9 * (X + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **CONJUNCTIVE BOOLEAN QUERY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem conjunctiveBooleanQuery_mem_NP :
    conjunctiveBooleanQueryDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ConjunctiveBooleanQueryInstance) x with
  | none =>
    simp [conjunctiveBooleanQueryDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [conjunctiveBooleanQueryDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hσ, hq⟩
      refine ⟨bitEncode (certificateOf i.2.2.2 σ), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hw hσ
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hσ hq
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveBooleanQuery
