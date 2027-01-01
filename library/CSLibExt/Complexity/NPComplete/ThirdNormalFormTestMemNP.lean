/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThirdNormalFormTestDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Databases.ClosureCertificates

/-!
# THIRD NORMAL FORM TEST belongs to NP

It suffices to check the given dependencies. For each nontrivial right-hand attribute `a`
of a dependency with left side `X`, a table of (attribute, rank) pairs certifies one of:

* `X` is a superkey: the table has as many rows as there are attributes and lists each of them.
  Every attribute outside `X` follows by a dependency from lower ranks.
* `a` is prime: the unlisted attributes form a closed set `C` missing `a`, and `C ∪ {a}`
  is a superkey, again by the ranks. Thus any minimal superkey inside it contains `a`.
  Conversely, take `C` to be the closure of a key containing `a` after removing `a`.

In either case only attributes occurring in the input need to be listed, even though the
universe size is given in binary. The verifier is the check `check` on the decoded instance and
the decoded list of tables, and `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` turns it
into membership in NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThirdNormalFormTest

open MetaMathlibExt BitstringEncoding
open Cslib.Databases Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open PrimeAttributeName (attrs deps mem_attrs mem_deps)

private abbrev Rules := List (List ℕ × List ℕ)
private abbrev Table := List (ℕ × ℕ)

private def has (R : Table) (a : ℕ) := R.any fun r => decide (r.1 = a)

private def closed (F : Rules) (R : Table) :=
  F.all fun p => p.1.any (has R) || p.2.all fun b => !has R b

private def follows (F : Rules) (R : Table) (r : ℕ × ℕ) :=
  F.any fun p => decide (r.1 ∈ p.2) && R.all fun s => decide (s.2 < r.2) || !decide (s.1 ∈ p.1)

private def passes (n : ℕ) (F : Rules) (X : List ℕ) (a : ℕ) (R : Table) :=
  (decide (R.length = n) && (List.range R.length).all (has R) &&
    R.all fun r => decide (r.1 ∈ X) || follows F R r) ||
  (has R a && closed F R && R.all fun r => decide (r.1 = a) || follows F R r)

private def check (i : ThirdNormalFormTestInstance) (T : List Table) :=
  i.2.all fun p => (p.1.all fun b => decide (b < i.1)) &&
    p.2.all fun a => decide (a < i.1) && (decide (a ∈ p.1) || T.any (passes i.1 i.2 p.1 a))

variable {n : ℕ} {F : List (List ℕ × List ℕ)} {R : List (ℕ × ℕ)}

private theorem has_iff {a : ℕ} : has R a = true ↔ ∃ r ∈ R, r.1 = a := by
  simp [has]

private theorem follows_iff {r : ℕ × ℕ} : follows F R r = true ↔
    ∃ p ∈ F, r.1 ∈ p.2 ∧ ∀ s ∈ R, s.1 ∈ p.1 → s.2 < r.2 := by
  simp only [follows, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, or_iff_not_imp_right, not_not]

/-! ### Soundness -/

/-- Everything outside the table is initially known. The ranks then justify every listed
attribute that was not initially known. -/
private theorem ranks_sound {B : Finset (Fin n)}
    (hmiss : ∀ b : Fin n, b ∉ B → has R b.val = true)
    (hstep : ∀ b : Fin n, b ∉ B → ∀ r ∈ R, r.1 = b.val → follows F R r = true) :
    IsSuperkey (deps n F) B := by
  apply derives_iff_subset_attrClosure.mpr
  intro b _
  by_cases hb : b ∈ B
  · exact subset_attrClosure _ _ hb
  let ranked (a : Fin n) (k : ℕ) := a ∉ B ∧ (a.val, k) ∈ R
  obtain ⟨⟨v, k⟩, hr, he⟩ := has_iff.mp (hmiss b hb)
  change v = b.val at he
  subst v
  refine mem_attrClosure_of_ranked (R := ranked) (k := k) ?_ ⟨hb, hr⟩
  rintro a d ⟨ha, hd⟩
  obtain ⟨p, hp, hright, hleft⟩ := follows_iff.mp (hstep a ha _ hd rfl)
  refine ⟨_, mem_deps.mpr ⟨p, hp, rfl⟩, mem_attrs.mpr hright, fun c hc => ?_⟩
  by_cases h : c ∈ B
  · exact Or.inl h
  obtain ⟨⟨w, e⟩, hw, he⟩ := has_iff.mp (hmiss c h)
  change w = c.val at he
  subst w
  exact Or.inr ⟨e, hleft _ hw (mem_attrs.mp hc), h, hw⟩

private theorem passes_sound (hw : WellFormed (n, F)) {X : List ℕ} {a : Fin n}
    (h : passes n F X a.val R = true) :
    IsSuperkey (deps n F) (attrs n X) ∨ IsPrime (deps n F) Finset.univ a := by
  simp only [passes, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hl, ha⟩, hs⟩ | ⟨⟨ha, hc⟩, hs⟩
  · exact .inl (ranks_sound (fun b _ => ha b (List.mem_range.mpr (hl ▸ b.isLt)))
      fun b h r hr he => (hs r hr).resolve_left fun hx => h (mem_attrs.mpr (he ▸ hx)))
  · right
    let C := Finset.univ.filter fun b : Fin n => has R b.val ≠ true
    have hC (b : Fin n) : b ∈ C ↔ has R b.val ≠ true := by simp [C]
    have hclosed : attrClosure (deps n F) C ⊆ C := by
      refine attrClosure_subset_of_closed (Finset.Subset.refl _) ?_
      intro g hg hl
      obtain ⟨p, hp, rfl⟩ := mem_deps.mp hg
      have ht := List.all_eq_true.mp hc p hp
      rcases Bool.or_eq_true_iff.mp ht with hm | hm
      · obtain ⟨b, hb, hr⟩ := List.any_eq_true.mp hm
        let u : Fin n := ⟨b, (hw p hp).1 b hb⟩
        exact False.elim ((hC u).mp (hl (mem_attrs.mpr hb)) hr)
      · intro b hb
        exact (hC b).mpr (by simpa using List.all_eq_true.mp hm _ (mem_attrs.mp hb))
    have hkey : IsSuperkey (deps n F) (insert a C) := by
      refine ranks_sound (R := R) ?_ ?_
      · intro b hb
        by_contra h
        exact hb (Finset.mem_insert_of_mem ((hC b).mpr h))
      · intro b hb r hr he
        exact (hs r hr).resolve_left fun he' => hb (Finset.mem_insert.mpr
          (Or.inl (Fin.ext (he.symm.trans he'))))
    obtain ⟨K, hsub, hK⟩ := exists_isCandidateKey_subset hkey
    refine ⟨K, isSchemeKey_univ_iff.mpr hK, ?_⟩
    by_contra hak
    have hkC : K ⊆ C := fun b hb => (Finset.mem_insert.mp (hsub hb)).resolve_left
      fun hba => hak (hba ▸ hb)
    exact (hC a).mp (hclosed (derives_iff_subset_attrClosure.mp (hK.1.mono hkC)
      (Finset.mem_univ a))) ha

/-- A violation on the closure would already occur on one of the input rules: otherwise
removing the offending attribute from the closure leaves a closed set. -/
private theorem check_sound {T : List Table} (h : check (n, F) T = true) :
    WellFormed (n, F) ∧ ThirdNormalFormTestFeasible (n, F) := by
  simp only [check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.any_eq_true] at h
  have hw : WellFormed (n, F) := fun p hp => ⟨(h p hp).1, fun a ha => ((h p hp).2 a ha).1⟩
  refine ⟨hw, ?_⟩
  intro X _ a _ ha hd
  by_contra! hno
  let C := (attrClosure (deps n F) X).erase a
  have hc : attrClosure (deps n F) X ⊆ C := by
    refine attrClosure_subset_of_closed (fun b hb => Finset.mem_erase.mpr
      ⟨fun he => ha (he ▸ hb), subset_attrClosure _ _ hb⟩) ?_
    intro g hg hl b hb
    have gl : g.lhs ⊆ attrClosure (deps n F) X := hl.trans (Finset.erase_subset _ _)
    refine Finset.mem_erase.mpr ⟨?_, rhs_subset_attrClosure hg gl hb⟩
    rintro rfl
    obtain ⟨p, hp, rfl⟩ := mem_deps.mp hg
    rcases ((h p hp).2 _ (mem_attrs.mp hb)).2 with hm | ⟨R, -, hr⟩
    · exact Finset.notMem_erase _ _ (hl (mem_attrs.mpr hm))
    · rcases passes_sound hw (a := b) hr with hk | hk
      · exact hno.1 (.trans (derives_iff_subset_attrClosure.mpr gl) hk)
      · exact hno.2 hk
  exact Finset.notMem_erase _ _ (hc (derives_iff_subset_attrClosure.mp hd (by simp)))

/-! ### Constructing short tables -/

private def names (F : Rules) := F.flatMap fun p => p.1 ++ p.2

private def Short (n : ℕ) (F : Rules) (R : Table) : Prop :=
  R.length ≤ (names F).length ∧ ∀ r ∈ R, r.1 < n ∧ r.2 ≤ n

/-- List a subset `M` of the universe, charging each row to a distinct input name. Only
members of the initial superkey need not carry a derivation from smaller ranks. -/
private theorem make_table {B M : Finset (Fin n)} (hk : IsSuperkey (deps n F) B)
    (hs : ∀ b ∈ M, b ∈ B → b.val ∈ names F) :
    ∃ R : Table, Short n F R ∧ R.length = M.card ∧ (∀ b : Fin n, has R b.val = true ↔ b ∈ M) ∧
      ∀ r ∈ R, ∃ b ∈ M, r.1 = b.val ∧ (b ∈ B ∨ follows F R r = true) := by
  obtain ⟨d, hd, hs'⟩ := exists_attrClosure_rank (deps n F) B
  simp only [isSuperkey_iff_attrClosure.mp hk, Finset.mem_univ, true_and, forall_const] at hs'
  let R : Table := M.toList.map fun b => (b.val, d b)
  have hr : ∀ r ∈ R, ∃ b ∈ M, (b.val, d b) = r := by simp [R]
  have hl : R.length = M.card := by simp [R]
  have hp : (R.map Prod.fst).Nodup := by
    simpa [R, Function.comp_def] using M.nodup_toList.map Fin.val_injective
  have hnames : R.map Prod.fst ⊆ names F := by
    intro v hv
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hv
    obtain ⟨b, hb, rfl⟩ := hr r hr'
    by_cases hbB : b ∈ B
    · exact hs b hb hbB
    obtain ⟨g, hg, hbg, -⟩ := hs' b hbB
    obtain ⟨p, hp', rfl⟩ := mem_deps.mp hg
    exact List.mem_flatMap.mpr ⟨p, hp', List.mem_append_right _ (mem_attrs.mp hbg)⟩
  refine ⟨R, ⟨?_, ?_⟩, hl, ?_, ?_⟩
  · simpa using (List.subperm_of_subset hp hnames).length_le
  · intro r h
    obtain ⟨b, -, rfl⟩ := hr r h
    exact ⟨b.isLt, by simpa using hd b⟩
  · intro b
    rw [has_iff, ← List.mem_map (f := Prod.fst)]
    simp [R, Function.comp_def, Fin.val_inj]
  · intro r h
    obtain ⟨b, hb, rfl⟩ := hr r h
    refine ⟨b, hb, rfl, or_iff_not_imp_left.mpr fun hbB => follows_iff.mpr ?_⟩
    obtain ⟨g, hg, hbg, hg'⟩ := hs' b hbB
    obtain ⟨p, hp', rfl⟩ := mem_deps.mp hg
    refine ⟨p, hp', mem_attrs.mp hbg, fun s hmem => ?_⟩
    obtain ⟨c, -, rfl⟩ := hr s hmem
    exact fun hcl => hg' c (mem_attrs.mpr hcl)

private theorem table_complete (hw : WellFormed (n, F)) (hf : ThirdNormalFormTestFeasible (n, F))
    {p : List ℕ × List ℕ} (hp : p ∈ F) {a : ℕ} (ha : a ∈ p.2) (hx : a ∉ p.1) :
    ∃ R, Short n F R ∧ passes n F p.1 a R = true := by
  let v : Fin n := ⟨a, (hw p hp).2 a ha⟩
  have hder : Derives (deps n F) ⟨attrs n p.1, {v}⟩ :=
    (Derives.mem (mem_deps.mpr ⟨p, hp, rfl⟩)).decompose (Finset.singleton_subset_iff.mpr
      (mem_attrs.mpr ha))
  simp only [passes, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  rcases hf _ (Finset.subset_univ _) v (Finset.mem_univ _) (mt mem_attrs.mp hx) hder with
    hk | ⟨K, hK, hv⟩
  · obtain ⟨R, hs, hl, hh, hr⟩ := make_table (M := Finset.univ) hk
      (fun _ _ h => List.mem_flatMap.mpr ⟨p, hp, List.mem_append_left _ (mem_attrs.mp h)⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at hl
    refine ⟨R, hs, Or.inl ⟨⟨hl, fun b hb => (hh ⟨b, hl ▸ List.mem_range.mp hb⟩).mpr
      (Finset.mem_univ _)⟩, fun r h => ?_⟩⟩
    obtain ⟨b, -, he, hb⟩ := hr r h
    exact hb.imp_left fun hb' => he.symm ▸ mem_attrs.mp hb'
  · let C := attrClosure (deps n F) (K.erase v)
    have hC : v ∉ C := by
      intro h
      apply hK.2.2 _ (Finset.erase_ssubset hv)
      refine .trans (derives_iff_subset_attrClosure.mpr ?_) hK.2.1
      intro b hb
      by_cases he : b = v
      · exact he.symm ▸ h
      exact subset_attrClosure _ _ (Finset.mem_erase.mpr ⟨he, hb⟩)
    obtain ⟨R, hs, -, hh, hr⟩ := make_table (M := Cᶜ) (isSchemeKey_univ_iff.mp hK).1
      (by
        intro b hb hbk
        have he : b = v := by
          by_contra hne
          exact Finset.mem_compl.mp hb (subset_attrClosure _ _ (Finset.mem_erase.mpr ⟨hne, hbk⟩))
        exact he.symm ▸ List.mem_flatMap.mpr ⟨p, hp, List.mem_append_right _ ha⟩)
    refine ⟨R, hs, Or.inr ⟨⟨(hh v).mpr (Finset.mem_compl.mpr hC), ?_⟩, ?_⟩⟩
    · apply List.all_eq_true.mpr
      intro q hq
      apply Bool.or_eq_true_iff.mpr
      by_cases hqC : attrs n q.1 ⊆ C
      · right
        refine List.all_eq_true.mpr fun b hb => ?_
        let u : Fin n := ⟨b, (hw q hq).2 b hb⟩
        have hu : u ∈ C := rhs_subset_attrClosure (mem_deps.mpr ⟨q, hq, rfl⟩) hqC
          (mem_attrs.mpr hb)
        have hn : has R b ≠ true := fun hm => Finset.mem_compl.mp ((hh u).mp hm) hu
        simpa using hn
      · obtain ⟨u, hu, huc⟩ := Finset.not_subset.mp hqC
        exact Or.inl (List.any_eq_true.mpr ⟨u.val, mem_attrs.mp hu,
          (hh u).mpr (Finset.mem_compl.mpr huc)⟩)
    · intro r h
      obtain ⟨b, hb, he, hb'⟩ := hr r h
      refine hb'.imp_left fun hbk => he.trans (congrArg Fin.val (show b = v from ?_))
      by_contra hne
      exact Finset.mem_compl.mp hb (subset_attrClosure _ _ (Finset.mem_erase.mpr ⟨hne, hbk⟩))

/-- The rules encode in at least as many bits as they have names, counted with repetition. -/
private theorem length_names_le (F : Rules) : (names F).length ≤ (bitEncode F).length := by
  induction F with
  | nil => simp [names]
  | cons p F ih =>
    have h₁ := PolyRaw.length_le_encode_list p.1
    have h₂ := PolyRaw.length_le_encode_list p.2
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, PolyRaw.length_encode_prod]
    simp only [names, List.flatMap_cons, List.length_append] at ih ⊢
    omega

/-- A well-formed instance in third normal form whose encoding has `N` bits has an accepted list
of tables that encodes in at most `12 N³ + 6 N² + N` bits. The proof builds one table per
right-hand occurrence: at most `N` tables, each with at most `N` rows, in which every attribute
number and every rank has at most `N` bits. -/
private theorem check_complete (hw : WellFormed (n, F))
    (hf : ThirdNormalFormTestFeasible (n, F)) : ∃ T, check (n, F) T = true ∧
      (bitEncode T).length ≤ (.X * (2 * (.X * (2 * (3 * .X + 1) + 1)) + 1) : Polynomial ℕ).eval
        (bitEncode ((n, F) : ThirdNormalFormTestInstance)).length := by
  classical
  have h : ∀ (p : List ℕ × List ℕ) (a : ℕ), ∃ R, Short n F R ∧
      (p ∈ F → a ∈ p.2 → a ∉ p.1 → passes n F p.1 a R = true) := by
    intro p a
    by_cases h : p ∈ F ∧ a ∈ p.2 ∧ a ∉ p.1
    · obtain ⟨R, hs, hr⟩ := table_complete hw hf h.1 h.2.1 h.2.2
      exact ⟨R, hs, fun _ _ _ => hr⟩
    exact ⟨[], by simp [Short], fun hp ha ha' => False.elim (h ⟨hp, ha, ha'⟩)⟩
  choose t ht hpass using h
  let T := F.flatMap fun p => p.2.map (t p)
  refine ⟨T, ?_, ?_⟩
  · simp only [check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      List.any_eq_true]
    intro p hp
    refine ⟨(hw p hp).1, fun a ha => ⟨(hw p hp).2 a ha, or_iff_not_imp_left.mpr fun hnot => ?_⟩⟩
    exact ⟨t p a, List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨a, ha, rfl⟩⟩,
      hpass p a hp ha hnot⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  generalize hN : (bitEncode ((n, F) : ThirdNormalFormTestInstance)).length = N
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at hN
  have hnames := length_names_le F
  have hT : T.length ≤ (names F).length := by
    simp only [T, names, List.length_flatMap, List.length_map, List.length_append]
    exact List.sum_le_sum fun p _ => Nat.le_add_left _ _
  refine (PolyRaw.length_encode_list_le T _ fun R hR => ?_).trans
    (Nat.mul_le_mul_right _ (hT.trans (by omega)))
  obtain ⟨p, -, hm⟩ := List.mem_flatMap.mp hR
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hm
  refine (PolyRaw.length_encode_list_le _ _ fun r hr => ?_).trans
    (Nat.mul_le_mul_right _ ((ht p a).1.trans (by omega)))
  have h₁ := Nat.size_le_size ((ht p a).2 r hr).1.le
  have h₂ := Nat.size_le_size ((ht p a).2 r hr).2
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

/-! ### Membership in NP -/

private theorem polyRaw_check :
    PolyRaw fun z : ThirdNormalFormTestInstance × List Table => check z.1 z.2 := by
  unfold check passes closed follows has
  fun_prop

/-- **THIRD NORMAL FORM TEST belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem thirdNormalFormTest_mem_NP :
    thirdNormalFormTestDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cl cl)))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dl dl)))
    (polyCanonical_list (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod dn dn)))
    (P := fun i => WellFormed i ∧ ThirdNormalFormTestFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound) _ fun _ h => check_complete h.1 h.2
  unfold thirdNormalFormTestDec
  cases bitDecode (α := ThirdNormalFormTestInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.ThirdNormalFormTest
