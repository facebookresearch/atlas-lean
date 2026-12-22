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
import CSLibExt.Databases.ClosureCertificates
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort

/-!
# THIRD NORMAL FORM TEST belongs to NP

It suffices to check the given dependencies. For each nontrivial right-hand attribute `a`
of a dependency with left side `X`, a table of (attribute, rank) pairs certifies one of:

* `X` is a superkey: the table lists the whole universe, in increasing attribute order.
  Every attribute outside `X` follows by a dependency from lower ranks.
* `a` is prime: the unlisted attributes form a closed set `C` missing `a`, and `C ∪ {a}`
  is a superkey, again by the ranks. Thus any minimal superkey inside it contains `a`.
  Conversely, take `C` to be the closure of a key containing `a` after removing `a`.

In either case only attributes occurring in the input need to be listed, even though the
universe size is given in binary. The verifier compares decoded numbers, not their raw codes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThirdNormalFormTest

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Databases Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open PrimeAttributeName (attrs deps mem_attrs mem_deps)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw fstEqRaw anyF_fstEqRaw_eq
  polyFstEqRaw)

private abbrev Rules := List (List ℕ × List ℕ)
private abbrev Table := List (ℕ × ℕ)

private def has (R : Table) (a : ℕ) := R.any fun r => decide (r.1 = a)

private def closed (F : Rules) (R : Table) :=
  F.all fun p => p.1.any (has R) || p.2.all fun b => !has R b

private def follows (F : Rules) (R : Table) (r : ℕ × ℕ) :=
  F.any fun p => decide (r.1 ∈ p.2) && R.all fun s => decide (s.2 < r.2) || !decide (s.1 ∈ p.1)

private def passes (n : ℕ) (F : Rules) (X : List ℕ) (a : ℕ) (R : Table) :=
  (decide (R.length = n) && decide (R ≠ [] ∧ (R.map Prod.fst ++ [n]).Pairwise (· < ·)) &&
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
  · obtain ⟨hp, -, hb⟩ := List.pairwise_append.mp ha.2
    have he : (R.map Prod.fst).toFinset = Finset.range n := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        exact Finset.mem_range.mpr (hb v (List.mem_toFinset.mp hv) n (by simp))
      · rw [List.toFinset_card_of_nodup (hp.imp ne_of_lt), List.length_map, hl, Finset.card_range]
    left
    refine ranks_sound (R := R) (fun b _ => ?_) ?_
    · rw [has_iff, ← List.mem_map (f := Prod.fst), ← List.mem_toFinset, he]
      exact Finset.mem_range.mpr b.isLt
    · intro b h r hr he
      exact (hs r hr).resolve_left fun hx => h (mem_attrs.mpr (he ▸ hx))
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
    ∃ R : Table, Short n F R ∧ R.length = M.card ∧ (R.map Prod.fst).Pairwise (· < ·) ∧
      (∀ b : Fin n, has R b.val = true ↔ b ∈ M) ∧
      ∀ r ∈ R, ∃ b ∈ M, r.1 = b.val ∧ (b ∈ B ∨ follows F R r = true) := by
  obtain ⟨d, hd, hs'⟩ := exists_attrClosure_rank (deps n F) B
  simp only [isSuperkey_iff_attrClosure.mp hk, Finset.mem_univ, true_and, forall_const] at hs'
  let R : Table := M.sort.map fun b => (b.val, d b)
  have hr : ∀ r ∈ R, ∃ b ∈ M, (b.val, d b) = r := by simp [R]
  have hl : R.length = M.card := by simp [R]
  have hp : (R.map Prod.fst).Pairwise (· < ·) := by
    rw [show R.map Prod.fst = M.sort.map Fin.val by simp [R, Function.comp_def],
      List.pairwise_map]
    exact M.sortedLT_sort.pairwise
  have hnames : R.map Prod.fst ⊆ names F := by
    intro v hv
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hv
    obtain ⟨b, hb, rfl⟩ := hr r hr'
    by_cases hbB : b ∈ B
    · exact hs b hb hbB
    obtain ⟨g, hg, hbg, -⟩ := hs' b hbB
    obtain ⟨p, hp', rfl⟩ := mem_deps.mp hg
    exact List.mem_flatMap.mpr ⟨p, hp', List.mem_append_right _ (mem_attrs.mp hbg)⟩
  refine ⟨R, ⟨?_, ?_⟩, hl, hp, ?_, ?_⟩
  · simpa using (List.subperm_of_subset (hp.imp ne_of_lt) hnames).length_le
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
  · obtain ⟨R, hs, hl, hpw, -, hr⟩ := make_table (M := Finset.univ) hk
      (fun _ _ h => List.mem_flatMap.mpr ⟨p, hp, List.mem_append_left _ (mem_attrs.mp h)⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at hl
    have hp' : (R.map Prod.fst ++ [n]).Pairwise (· < ·) := by
      refine List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, ?_⟩
      simpa only [List.forall_mem_map, List.mem_singleton, forall_eq] using
        (show ∀ r ∈ R, r.1 < n from fun r h => (hs.2 r h).1)
    refine ⟨R, hs, Or.inl ⟨⟨hl, ?_, hp'⟩, ?_⟩⟩
    · have := v.isLt
      intro he
      simp [he] at hl
      omega
    · intro r h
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
    obtain ⟨R, hs, -, -, hh, hr⟩ := make_table (M := Cᶜ) (isSchemeKey_univ_iff.mp hK).1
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

/-- Bound the framed length by the number of entries times a uniform frame budget. -/
private theorem framed_length_le {α : Type} [BitstringEncoding α] (l : List α) {B : ℕ}
    (h : ∀ a ∈ l, (bitEncode a).length ≤ B) : (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  change ((l.map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten]
  have bound := List.sum_le_length_nsmul (((l.map bitEncode).map delimit).map List.length)
    (2 * B + 1) (by
      simp only [List.forall_mem_map, length_delimit]
      exact fun a ha => Nat.add_le_add_right (Nat.mul_le_mul_left _ (h a ha)) _)
  simpa only [List.length_map, smul_eq_mul] using bound

/-- One table per right-hand occurrence suffices. Each attribute number and each rank fits
in the bit width of the universe size. Each table has at most the input length many rows. -/
private theorem check_complete {x : List Bool} (hx : bitDecode x = some (n, F))
    (hw : WellFormed (n, F)) (hf : ThirdNormalFormTestFeasible (n, F)) :
    ∃ T, check (n, F) T = true ∧ (bitEncode T).length ≤ 32 * (x.length + 1) ^ 3 := by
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
  obtain ⟨N, S, he, hn, hS⟩ := decoded_pair_parts hx
  have hlen := congrArg List.length he
  rw [List.length_append, length_delimit] at hlen
  have hn' : decodeNat N = n := Option.some.inj hn
  have hs : n.size ≤ x.length + 1 := by
    rw [← hn', ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le N).trans (by omega)
  have hnames : (names F).length ≤ x.length := by
    rw [names, List.length_flatMap]
    refine (sum_le_of_decode _ ?_ hS).trans (by omega)
    rintro b ⟨l, r⟩ hb
    obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts hb
    have := decoded_list_length_le hu
    have := decoded_list_length_le hv
    simp only [List.length_append, length_delimit]
    omega
  have hT : T.length ≤ x.length := by
    simp only [T, List.length_flatMap, List.length_map]
    exact (sum_le_of_decode _ (fun _ _ hb => decoded_snd_list_length_le hb) hS).trans (by omega)
  have hrow : ∀ R ∈ T, (bitEncode R).length ≤ x.length * (2 * (3 * (x.length + 1) + 1) + 1) := by
    intro R hr
    obtain ⟨p, -, hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hm
    refine (framed_length_le _ (B := 3 * (x.length + 1) + 1) ?_).trans
      (Nat.mul_le_mul_right _ ((ht p a).1.trans hnames))
    intro r hr'
    obtain ⟨h₁, h₂⟩ := (ht p a).2 r hr'
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := (Nat.size_le_size h₁.le).trans hs
    have := (Nat.size_le_size h₂).trans hs
    omega
  exact (framed_length_le T hrow).trans ((Nat.mul_le_mul_right _ hT).trans
    (by nlinarith [Nat.zero_le (x.length ^ 3)]))

/-! ### The verifier on raw bit strings

Each nested scan gets its parameters as a string of delimited fields followed by a final
undelimited payload. In order from the outermost scan inwards, the context `c` carries:

* `dependencyRaw`: the instance and certificate; `rightRaw` prepends the left side.
* `passesRaw`: the instance, the left side and the right-hand attribute under test.
* `superRow` and `primeRow`: the left side or the prime attribute, the table and the rules.
* `followsRaw`: the table and the rules; `ruleRaw`: the current row and the table.
* `earlierRaw`: the current rank and a proposed rule's left side.

All comparisons allow noncanonical encodings. -/

private abbrev Bits := List Bool

private def hasRaw (R a : Bits) := anyF fstEqRaw a R

private def closedRaw (R p : Bits) :=
  anyF hasRaw R (firstFrame p) || allF (fun t b => !hasRaw t b) R (afterFrame p)

private def earlierRaw (c s : Bits) :=
  decide (decodeNat (afterFrame s) < decodeNat (firstFrame c)) ||
    !natMemRaw (afterFrame c) (firstFrame s)

private def ruleRaw (c p : Bits) :=
  natMemRaw (afterFrame p) (firstFrame (firstFrame c)) &&
    allF earlierRaw (delimit (afterFrame (firstFrame c)) ++ firstFrame p) (afterFrame c)

private def followsRaw (c r : Bits) := anyF ruleRaw (delimit r ++ firstFrame c) (afterFrame c)

private def superRow (c r : Bits) :=
  natMemRaw (firstFrame c) (firstFrame r) || followsRaw (afterFrame c) r

private def primeRow (c r : Bits) :=
  fstEqRaw (firstFrame c) r || followsRaw (afterFrame c) r

private def increasingRaw (_c r s : Bits) :=
  decide (decodeNat (firstFrame r) < decodeNat (firstFrame s))

private def passesRaw (c R : Bits) :=
  let N := firstFrame (firstFrame c)
  let S := afterFrame (firstFrame c)
  let X := firstFrame (afterFrame c)
  let a := afterFrame (afterFrame c)
  (frameCountEq N R && all2 increasingRaw [] R (afterFrame R ++ delimit (delimit N ++ [])) &&
    allF superRow (delimit X ++ (delimit R ++ S)) R) ||
  (hasRaw R a && allF closedRaw R S && allF primeRow (delimit a ++ (delimit R ++ S)) R)

private def belowRaw (N a : Bits) := decide (decodeNat a < decodeNat N)

private def rightRaw (c a : Bits) :=
  let X := firstFrame c
  let x := firstFrame (afterFrame c)
  belowRaw (firstFrame x) a &&
    (natMemRaw X a ||
      anyF passesRaw (delimit x ++ (delimit X ++ a)) (afterFrame (afterFrame c)))

private def dependencyRaw (c p : Bits) :=
  allF belowRaw (firstFrame (firstFrame c)) (firstFrame p) &&
    allF rightRaw (delimit (firstFrame p) ++ c) (afterFrame p)

private def checkRaw (x w : Bits) := allF dependencyRaw (delimit x ++ w) (afterFrame x)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := ThirdNormalFormTestInstance) q.1).isSome &&
    (bitDecode (α := List Table) q.2).isSome && checkRaw q.1 q.2

/-! ### Agreement on every successful decoding -/

private theorem memRaw_eq {X a : Bits} {l : List ℕ} {v : ℕ}
    (hX : bitDecode X = some l) (ha : bitDecode a = some v) :
    natMemRaw X a = decide (v ∈ l) := by
  rw [natMemRaw_eq hX, (Option.some.inj ha : decodeNat a = v), Bool.eq_iff_iff]
  simp

private theorem hasRaw_eq {W a : Bits} {v : ℕ} (hW : bitDecode W = some R)
    (ha : bitDecode a = some v) : hasRaw W a = has R v := by
  rw [hasRaw, anyF_fstEqRaw_eq a hW, (Option.some.inj ha : decodeNat a = v)]
  rfl

private theorem closedRaw_eq {W S : Bits} (hW : bitDecode W = some R) (hS : bitDecode S = some F) :
    allF closedRaw W S = closed F R := by
  refine allF_decode hS fun p ⟨l, r⟩ hp => ?_
  obtain ⟨hl, hr⟩ := decode_pair_fields hp
  unfold closedRaw
  congr 1
  · exact anyF_decode hl fun b u hb => hasRaw_eq hW hb
  · exact allF_decode hr fun b u hb => congrArg (!·) (hasRaw_eq hW hb)

private theorem followsRaw_eq {W S r : Bits} {z : ℕ × ℕ} (hW : bitDecode W = some R)
    (hS : bitDecode S = some F) (hr : bitDecode r = some z) :
    followsRaw (delimit W ++ S) r = follows F R z := by
  obtain ⟨u, d⟩ := z
  obtain ⟨hu, hd⟩ := decode_pair_fields hr
  simp only [followsRaw, firstFrame_delimit, afterFrame_delimit]
  refine anyF_decode hS fun p ⟨l, t⟩ hp => ?_
  obtain ⟨hl, ht⟩ := decode_pair_fields hp
  simp only [ruleRaw, firstFrame_delimit, afterFrame_delimit, memRaw_eq ht hu]
  congr 1
  refine allF_decode hW fun s ⟨v, e⟩ hs => ?_
  obtain ⟨hv, he⟩ := decode_pair_fields hs
  simp only [earlierRaw, firstFrame_delimit, afterFrame_delimit, memRaw_eq hl hv,
    Option.some.inj he, Option.some.inj hd]

/-- Compare consecutive attribute numbers, ending with the upper bound as a sentinel. -/
private theorem increasingRaw_eq {W N : Bits} (hW : bitDecode W = some R)
    (hN : bitDecode N = some n) :
    all2 increasingRaw [] W (afterFrame W ++ delimit (delimit N ++ [])) =
      decide (R ≠ [] ∧ (R.map Prod.fst ++ [n]).Pairwise (· < ·)) := by
  have hshift : bitDecode (α := Table) (afterFrame W ++ delimit (delimit N ++ [])) =
      some (R.tail ++ [(n, 0)]) := by
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hW
    have htail : afterFrame W = (bs.tail.map delimit).flatten := by
      rw [blocks_decode_sound hb]
      cases bs <;> simp
    have hv : bitDecode (α := ℕ × ℕ) (delimit N ++ []) = some (n, 0) := by
      change (match undelimit (delimit N ++ []) with
        | none => none
        | some (p, q) => match bitDecode (α := ℕ) p, bitDecode (α := ℕ) q with
          | some a, some b => some (a, b)
          | _, _ => none) = _
      simp only [undelimit_delimit, hN]
      rfl
    have hrel := List.forall₂_drop 1 (List.mapM_eq_some_iff_forall₂.mp hm)
    have hrels := List.rel_append hrel (List.Forall₂.cons hv List.Forall₂.nil)
    have he : afterFrame W ++ delimit (delimit N ++ []) =
        ((bs.drop 1 ++ [delimit N ++ []]).map delimit).flatten := by simp [htail]
    rw [he]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    simpa using List.mapM_eq_some_iff_forall₂.mpr hrels
  have lt (r s : Bits) (a b : ℕ × ℕ) (hr : bitDecode r = some a) (hs : bitDecode s = some b) :
      increasingRaw [] r s = decide (a.1 < b.1) := by
    obtain ⟨a, d⟩ := a
    obtain ⟨b, e⟩ := b
    simp only [increasingRaw, Option.some.inj (decode_pair_fields hr).1,
      Option.some.inj (decode_pair_fields hs).1]
  rw [all2_decode (Q := fun a b : ℕ × ℕ => decide (a.1 < b.1)) hW hshift lt, Bool.eq_iff_iff]
  cases R with
  | nil => simp
  | cons r rs =>
    have he : (r :: rs).map Prod.fst ++ [n] = ((r :: rs) ++ [(n, 0)]).map Prod.fst := by simp
    rw [decide_eq_true_eq, he, ← List.isChain_iff_pairwise, List.isChain_map,
      List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    simp

private theorem passesRaw_eq {x W X a : Bits} {l : List ℕ} {v : ℕ}
    (hx : bitDecode x = some (n, F)) (hW : bitDecode W = some R)
    (hX : bitDecode X = some l) (ha : bitDecode a = some v) :
    passesRaw (delimit x ++ (delimit X ++ a)) W = passes n F l v R := by
  obtain ⟨hN, hF⟩ := decode_pair_fields hx
  simp only [passesRaw, passes, firstFrame_delimit, afterFrame_delimit, frameCountEq_decode hW,
    Option.some.inj hN, increasingRaw_eq hW hN, hasRaw_eq hW ha, closedRaw_eq hW hF]
  congr 1
  · congr 1
    refine allF_decode hW fun r ⟨u, d⟩ hr => ?_
    simp only [superRow, firstFrame_delimit, afterFrame_delimit,
      memRaw_eq hX (decode_pair_fields hr).1, followsRaw_eq hW hF hr]
  · congr 1
    refine allF_decode hW fun r ⟨u, d⟩ hr => ?_
    simp only [primeRow, firstFrame_delimit, afterFrame_delimit, fstEqRaw, Option.some.inj ha,
      Option.some.inj (decode_pair_fields hr).1, followsRaw_eq hW hF hr]

private theorem checkRaw_eq {x w : Bits} {T : List Table}
    (hx : bitDecode x = some (n, F)) (hw : bitDecode w = some T) :
    checkRaw x w = check (n, F) T := by
  obtain ⟨hN, hF⟩ := decode_pair_fields hx
  refine allF_decode hF fun p ⟨l, r⟩ hp => ?_
  obtain ⟨hl, hr⟩ := decode_pair_fields hp
  simp only [dependencyRaw, firstFrame_delimit]
  congr 1
  · refine allF_decode hl fun b u hb => ?_
    simp only [belowRaw, Option.some.inj hb, Option.some.inj hN]
  · refine allF_decode hr fun a v ha => ?_
    simp only [rightRaw, firstFrame_delimit, afterFrame_delimit, belowRaw, Option.some.inj ha,
      Option.some.inj hN, memRaw_eq hl ha]
    rw [anyF_decode hw fun W R hW => passesRaw_eq hx hW hl ha]

/-! ### Polynomial time on all bit strings -/

private theorem polyHas {R a : Bits → Bits} (hR : IsPolyTime R) (ha : IsPolyTime a) :
    IsPolyTime fun s => hasRaw (R s) (a s) :=
  polyAnyF (P := fstEqRaw) (polyFstEqRaw polyFirstFrame polyAfterFrame) ha hR

private theorem polyPasses : IsPolyTime fun s => passesRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hclosed : IsPolyTime fun s => closedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyAnyF (P := hasRaw) (polyHas f g) f (g.comp f))
      (polyAllF (P := fun t b => !hasRaw t b) (polyNotB (polyHas f g)) f (g.comp g))
  have hearlier : IsPolyTime fun s => earlierRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatLt (g.comp g) (f.comp f))
      (polyNotB (polyNatMemRaw (f.comp g) (g.comp f)))
  have hrule : IsPolyTime fun s => ruleRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatMemRaw (g.comp g) ((f.comp f).comp f))
      (polyAllF hearlier (polyPack ((f.comp f).comp g) (g.comp f)) (f.comp g))
  have hstep : IsPolyTime fun s => followsRaw (afterFrame (firstFrame s)) (afterFrame s) :=
    polyAnyF hrule (polyPack g ((f.comp g).comp f)) ((f.comp g).comp g)
  have hsuper : IsPolyTime fun s => superRow (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatMemRaw (f.comp f) (g.comp f)) hstep
  have hprime : IsPolyTime fun s => primeRow (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyFstEqRaw (f.comp f) g) hstep
  have hinc : IsPolyTime fun s => increasingRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt ((g.comp f).comp f) ((g.comp g).comp f)
  have hN := (f.comp f).comp f
  have hS := (f.comp f).comp g
  have hX := (f.comp g).comp f
  have ha := (f.comp g).comp g
  have hnil := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hshift := StreamScan.polyAppend (g.comp g)
    ((polyPack hN hnil).comp StreamScan.polyDelimit)
  exact combine Bool.or
    (combine Bool.and (combine Bool.and (polyFrameCountEq hN g) (polyAll2 hinc hnil g hshift))
      (polyAllF hsuper (polyPack hX (polyPack g hS)) g))
    (combine Bool.and (combine Bool.and (polyHas g ha) (polyAllF hclosed g hS))
      (polyAllF hprime (polyPack ha (polyPack g hS)) g))

private theorem polyCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkRaw (X s) (W s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hbelow : IsPolyTime fun s => belowRaw (firstFrame s) (afterFrame s) := polyNatLt g f
  have hright : IsPolyTime fun s => rightRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt g (((f.comp g).comp f).comp f))
      (combine Bool.or (polyNatMemRaw (f.comp f) g)
        (polyAnyF polyPasses (polyPack ((f.comp g).comp f) (polyPack (f.comp f) g))
          ((f.comp g).comp g)))
  have hdep : IsPolyTime fun s => dependencyRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAllF hbelow ((f.comp f).comp f) (g.comp f))
      (polyAllF hright (polyPack (g.comp f) f) (g.comp g))
  exact polyAllF hdep (polyPack hx hw) (hx.comp g)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hnames := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable ThirdNormalFormTestInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod hnames hnames))
  have ht : PolyDecodable (List Table) := polyDecodable_list (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (ht _ hw)) (polyCheck hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **THIRD NORMAL FORM TEST belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem thirdNormalFormTest_mem_NP :
    thirdNormalFormTestDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ThirdNormalFormTestInstance) x with
  | none => simp [thirdNormalFormTestDec, verify, hx]
  | some i =>
    obtain ⟨n, F⟩ := i
    simp only [thirdNormalFormTestDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨T, hT, hlen⟩ := check_complete hx hw hf
      exact ⟨bitEncode T, by simpa using hlen, by
        simp [verify, hx, checkRaw_eq hx (bitDecode_bitEncode T), hT]⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Table) w with
      | none => simp [verify, hw] at hv
      | some T => exact check_sound (T := T) (by simpa [verify, hx, hw, checkRaw_eq hx hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.ThirdNormalFormTest
