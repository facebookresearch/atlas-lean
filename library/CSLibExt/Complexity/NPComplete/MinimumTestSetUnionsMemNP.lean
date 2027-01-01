/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumTestSetUnionsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM TEST SET with unions of tests belongs to NP

A certificate for an instance `(n, C, K)` gives three lists:

* the elements `0, …, n - 1`, in any order: when the instance is feasible, at most one element
  lies in no test of `C` (two such elements would lie in no union of tests), so `n` is at most the
  number of entries of `C` plus one, although `n` is written in binary;
* for each test `s` of `C`, one bit per test `t` of `C`, `true` when `t` lists the same elements
  as `s`;
* for each test of the collection, one bit per test of `C`, `true` for the tests whose union it
  is.

`check` requires each test to list distinct elements below `n` and `0 < K ≤ C.length`.
It checks that the equality rows match the tests and each have at most one `true` bit, so the
tests are distinct as sets. The first list must have `n` distinct entries below `n`, so it
lists every element. At most `K` selection masks are allowed, each with one bit per test,
and for each pair of distinct listed elements some selected union must tell them apart.

`check_sound` shows that a passing certificate gives a well-formed instance and at most `K`
unions of sublists of `C` that distinguish every pair of distinct elements. Conversely, given
such a collection for a well-formed instance, `check_complete` and `length_certOf_le` show that
`certOf` builds a passing certificate with at most `32 (|x| + 1)²` bits, where `x` is the
canonical encoding of the instance. `mem_NP_of_polyRaw` lifts the polynomial-time check on
decoded values to a verifier on bit strings.

The layout of `check` and the proof of `length_certOf_le`
follow `ConjunctiveBooleanQueryMemNP`; `keepOf`, `keepOf_sublist` and `exists_mask` follow
`Cslib.Complexity.Karp.SSVerify.pick`, `pick_sublist` and `exists_pick`, which are stated for lists
of numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTestSetUnions

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumTestSet (MinimumTestSetInstance)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### Masks -/

-- The entries of `as` whose bit in `bs` is `true`.
private def keepOf {α : Type} : List α → List Bool → List α
  | a :: as, b :: bs => if b then a :: keepOf as bs else keepOf as bs
  | _, _ => []

private theorem keepOf_sublist {α : Type} :
    ∀ (as : List α) (bs : List Bool), (keepOf as bs).Sublist as
  | [], _ => by simp [keepOf]
  | _ :: _, [] => by simp [keepOf]
  | a :: as, b :: bs => by
    cases b
    · simpa [keepOf] using (keepOf_sublist as bs).cons a
    · simpa [keepOf] using (keepOf_sublist as bs).cons_cons a

private theorem mem_keepOf_iff {α : Type} {e : α} :
    ∀ {as : List α} {bs : List Bool}, e ∈ keepOf as bs ↔ (e, true) ∈ as.zip bs
  | [], _ => by simp [keepOf]
  | _ :: _, [] => by simp [keepOf]
  | a :: as, b :: bs => by
    rw [List.zip_cons_cons, List.mem_cons, ← mem_keepOf_iff]
    cases b <;> simp [keepOf]

-- Every sublist is selected by a mask with one bit per entry.
private theorem exists_mask {α : Type} {t l : List α} (h : t.Sublist l) :
    ∃ m : List Bool, m.length = l.length ∧ keepOf l m = t := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨m, hm, hk⟩ := ih
    exact ⟨false :: m, by simp [hm], by simp [keepOf, hk]⟩
  | cons_cons a _ ih =>
    obtain ⟨m, hm, hk⟩ := ih
    exact ⟨true :: m, by simp [hm], by simp [keepOf, hk]⟩

-- A list of bits that agrees, pair by pair, with the values of `f` on a list of the same length.
-- The private `map_eq_of_zip` of `ConjunctiveBooleanQueryMemNP` states the same fact.
private theorem eq_map_of_zip {α : Type} (f : α → Bool) {l : List α} {d : List Bool}
    (h : l.length = d.length) (hz : ((l.zip d).all fun p => p.2 == f p.1) = true) :
    d = l.map f := by
  have hf : List.Forall₂ (fun a b => f a = b) l d :=
    List.forall₂_iff_zip.mpr ⟨h, fun hp => by
      have hb := List.all_eq_true.mp hz _ hp
      simp only [beq_iff_eq] at hb
      exact hb.symm⟩
  have hm := (List.forall₂_map_left_iff (R := (· = ·))).mpr hf
  rw [List.forall₂_eq_eq_eq] at hm
  exact hm.symm

/-! ### The check on decoded instances -/

-- A certificate: the elements, for each test the tests with the same elements, and the selection
-- masks of the tests of the collection.
private abbrev Certificate := List ℕ × List (List Bool) × List (List Bool)

-- `t` lists every element of `s`.
private def subB (s t : List ℕ) : Bool := s.all fun x => t.any fun y => decide (y = x)

-- `s` and `t` list the same elements.
private def sameB (s t : List ℕ) : Bool := subB s t && subB t s

-- The row of bits `d` of the test `s` matches its definition and has at most one `true` bit.
private def rowB (C : List (List ℕ)) (s : List ℕ) (d : List Bool) : Bool :=
  (decide (C.length = d.length) && (C.zip d).all fun p => p.2 == sameB s p.1) &&
    !decide (1 < (d.filter fun b => b).length)

-- The element `a` lies in the union of the tests selected by `m`.
private def unionB (C : List (List ℕ)) (a : ℕ) (m : List Bool) : Bool :=
  !(decide (C.length = m.length) &&
    (C.zip m).all fun p => !p.2 || !(p.1.any fun y => decide (y = a)))

-- The check of a certificate against a decoded instance.
private def check (i : MinimumTestSetInstance) (c : Certificate) : Bool :=
  i.2.1.all (fun s => s.all fun v => decide (v < i.1)) && i.2.1.all (fun s => decide s.Nodup) &&
    (decide (i.2.1.length = c.2.1.length) && (i.2.1.zip c.2.1).all fun p => rowB i.2.1 p.1 p.2) &&
    decide (0 < i.2.2) && decide (i.2.2 < i.2.1.length + 1) &&
    decide (c.1.length = i.1) && c.1.all (fun u => decide (u < i.1)) && decide c.1.Nodup &&
    !decide (i.2.2 < c.2.2.length) &&
    c.2.2.all (fun m => decide (i.2.1.length = m.length)) &&
    c.1.all fun a => c.1.all fun b =>
      decide (a = b) || c.2.2.any fun m => unionB i.2.1 a m != unionB i.2.1 b m

private theorem subB_iff {s t : List ℕ} : subB s t = true ↔ ∀ x ∈ s, x ∈ t := by
  simp [subB]

private theorem sameB_iff {s t : List ℕ} : sameB s t = true ↔ s.toFinset = t.toFinset := by
  rw [sameB, Bool.and_eq_true, subB_iff, subB_iff, Finset.ext_iff]
  simp only [List.mem_toFinset]
  exact ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩

private theorem unionB_iff {C : List (List ℕ)} {a : ℕ} {m : List Bool}
    (h : C.length = m.length) : unionB C a m = true ↔ ∃ s ∈ keepOf C m, a ∈ s := by
  have hl : decide (C.length = m.length) = true := decide_eq_true h
  rw [unionB, hl, Bool.true_and, Bool.not_eq_true', List.all_eq_false]
  constructor
  · rintro ⟨⟨s, b⟩, hp, hne⟩
    cases b
    · simp at hne
    · exact ⟨s, mem_keepOf_iff.mpr hp, by simpa using hne⟩
  · rintro ⟨s, hs, ha⟩
    exact ⟨(s, true), mem_keepOf_iff.mp hs, by simpa using ha⟩

-- The number of `true` bits of the values of `f` on `l`.
private theorem length_filter_map {α : Type} (f : α → Bool) (l : List α) :
    ((l.map f).filter fun b => b).length = l.countP f := by
  rw [List.filter_map, List.length_map, List.countP_eq_length_filter]
  rfl

-- The number of tests with the same elements as `s` is the number of copies of its set.
private theorem countP_sameB {C : List (List ℕ)} (s : List ℕ) :
    C.countP (sameB s) = (C.map List.toFinset).count s.toFinset := by
  rw [List.count_eq_countP, List.countP_map]
  refine List.countP_congr fun t _ => ?_
  rw [sameB_iff]
  simp only [Function.comp_apply, beq_iff_eq]
  exact eq_comm

-- A list of `n` numbers below `n` without repetitions contains every number below `n`.
private theorem mem_of_nodup {U : List ℕ} {n : ℕ} (hlen : U.length = n) (hlt : ∀ u ∈ U, u < n)
    (hnd : U.Nodup) {a : ℕ} (ha : a < n) : a ∈ U := by
  have hsub : U ⊆ List.range n := fun u hu => List.mem_range.mpr (hlt u hu)
  have hperm := (hnd.subperm hsub).perm_of_length_le (by simp [hlen])
  exact hperm.mem_iff.mpr (List.mem_range.mpr ha)

-- A passing certificate gives a well-formed instance with at most `K` unions of sublists of `C`
-- that distinguish every pair.
private theorem check_sound {i : MinimumTestSetInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MinimumTestSetUnionsFeasible i := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨U, D, T⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hent, hnd⟩, hDlen, hrows⟩, hK0⟩, hKC⟩, hUlen⟩, hU⟩, hUnd⟩, hTK⟩, hTlen⟩,
    hsep⟩ := h
  have hnd' : ∀ s ∈ C, s.Nodup := fun s hs => by simpa using hnd s hs
  have hUnd' : U.Nodup := by simpa using hUnd
  refine ⟨⟨fun s hs => ⟨hnd' s hs, fun v hv => hent s hs v hv⟩, ?_, hK0,
    Nat.lt_succ_iff.mp hKC⟩, ?_⟩
  · rw [List.nodup_iff_count_le_one]
    intro F
    by_cases hF : F ∈ C.map List.toFinset
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hF
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      have hpair : (C[k], D[k]'(hDlen ▸ hk)) ∈ C.zip D := by
        rw [List.mem_iff_getElem]
        exact ⟨k, by simp [hk, ← hDlen], by simp⟩
      have hrow := hrows _ hpair
      simp only [rowB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt] at hrow
      obtain ⟨⟨hlen, hz⟩, hcount⟩ := hrow
      rw [eq_map_of_zip _ hlen hz, length_filter_map] at hcount
      rw [← countP_sameB]
      exact hcount
    · rw [List.count_eq_zero_of_not_mem hF]
      exact Nat.zero_le _
  · refine ⟨T.map (keepOf C), fun t ht => ?_, by simpa using hTK, fun a ha b hb hab => ?_⟩
    · obtain ⟨m, -, rfl⟩ := List.mem_map.mp ht
      exact keepOf_sublist C m
    · rcases hsep a (mem_of_nodup hUlen hU hUnd' ha) b (mem_of_nodup hUlen hU hUnd' hb) with
        h | ⟨m, hm, hne⟩
      · exact absurd h hab
      · refine ⟨keepOf C m, List.mem_map_of_mem hm, ?_⟩
        have hlen := hTlen m hm
        have ha' := unionB_iff (a := a) hlen
        have hb' := unionB_iff (a := b) hlen
        cases hua : unionB C a m <;> cases hub : unionB C b m <;> simp_all

-- The mask of a sublist of `C`, and the empty list for anything else.
private noncomputable def maskOf (C t : List (List ℕ)) : List Bool :=
  open Classical in if h : t.Sublist C then Classical.choose (exists_mask h) else []

private theorem maskOf_spec {C t : List (List ℕ)} (h : t.Sublist C) :
    (maskOf C t).length = C.length ∧ keepOf C (maskOf C t) = t := by
  simp only [maskOf, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_mask h)

-- The certificate of a collection `T` of unions of sublists of `C`.
private noncomputable def certOf (n : ℕ) (C : List (List ℕ)) (T : List (List (List ℕ))) :
    Certificate :=
  (List.range n, C.map (fun s => C.map (sameB s)), T.map (maskOf C))

-- A well-formed yes-instance passes the certificate of its collection.
private theorem check_complete {i : MinimumTestSetInstance} (hw : WellFormed i)
    {T : List (List (List ℕ))} (hT : ∀ t ∈ T, t.Sublist i.2.1) (hTK : T.length ≤ i.2.2)
    (hsep : ∀ a < i.1, ∀ b < i.1, a ≠ b →
      ∃ t ∈ T, ((∃ s ∈ t, a ∈ s) ∧ ¬ ∃ s ∈ t, b ∈ s) ∨ (¬ (∃ s ∈ t, a ∈ s) ∧ ∃ s ∈ t, b ∈ s)) :
    check i (certOf i.1 i.2.1 T) = true := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨hwf, hdist, hK0, hKC⟩ := hw
  dsimp only at hT hTK hsep hwf hdist hK0 hKC
  have hunion : ∀ t ∈ T, ∀ x, unionB C x (maskOf C t) = true ↔ ∃ s ∈ t, x ∈ s := by
    intro t ht x
    obtain ⟨hlen, hkeep⟩ := maskOf_spec (hT t ht)
    rw [unionB_iff hlen.symm, hkeep]
  simp only [check, certOf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    bne_iff_ne, ne_eq, List.length_map, List.length_range, List.mem_range, List.mem_map]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fun s hs v hv => (hwf s hs).2 v hv, fun s hs => by simpa using (hwf s hs).1⟩,
    trivial, fun p hp => ?_⟩, hK0⟩, by omega⟩, trivial⟩, fun u hu => hu⟩,
    decide_eq_true List.nodup_range⟩, hTK⟩, ?_⟩, fun a ha b hb => ?_⟩
  · rw [← List.map_prod_left_eq_zip, List.mem_map] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    simp only [rowB, List.length_map, decide_true, Bool.true_and, Bool.and_eq_true,
      List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [← List.map_prod_left_eq_zip, List.mem_map] at hp
      obtain ⟨t, -, rfl⟩ := hp
      simp
    · rw [length_filter_map, countP_sameB]
      exact List.nodup_iff_count_le_one.mp hdist _
  · rintro _ ⟨t, ht, rfl⟩
    exact (maskOf_spec (hT t ht)).1.symm
  · by_cases hab : a = b
    · exact Or.inl hab
    · right
      obtain ⟨t, ht, hx⟩ := hsep a ha b hb hab
      refine ⟨_, ⟨t, ht, rfl⟩, fun heq => ?_⟩
      have ha' := hunion t ht a
      have hb' := hunion t ht b
      rcases hx with ⟨hax, hbx⟩ | ⟨hax, hbx⟩
      · exact hbx (hb'.mp (heq ▸ ha'.mpr hax))
      · exact hax (ha'.mp (heq.symm ▸ hb'.mpr hbx))

/-! ### Polynomial time and the length of the witness built by `certOf` -/

attribute [local fun_prop] PolyRaw.zip

private theorem polyCheck : PolyRaw (fun z : MinimumTestSetInstance × Certificate =>
    check z.1 z.2) := by
  have nodup (l : List ℕ) : decide l.Nodup = decide (l.dedup = l) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, List.dedup_eq_self]
  simp only [check, rowB, sameB, subB, unionB, nodup, bne_eq, Bool.beq_eq_decide_eq]
  fun_prop

-- In a feasible instance at most one element lies in no test, so `n` is at most the number of
-- entries of the tests plus one.
private theorem le_entries_of_feasible {i : MinimumTestSetInstance}
    (hf : MinimumTestSetUnionsFeasible i) : i.1 ≤ i.2.1.flatten.length + 1 := by
  classical
  obtain ⟨T, hT, -, hsep⟩ := hf
  set V := i.2.1.flatten
  have h₁ := List.length_eq_countP_add_countP (fun a => decide (a ∈ V)) (l := List.range i.1)
  have h₂ : (List.range i.1).countP (fun a => decide (a ∈ V)) ≤ V.length := by
    rw [List.countP_eq_length_filter]
    refine ((List.nodup_range.filter _).subperm fun a ha => ?_).length_le
    simpa using (List.mem_filter.mp ha).2
  have h₃ : (List.range i.1).countP (fun a => decide ¬decide (a ∈ V) = true) ≤ 1 := by
    rw [List.countP_eq_length_filter]
    have hnd := (List.nodup_range (n := i.1)).filter (fun a => decide ¬decide (a ∈ V) = true)
    have hmem : ∀ a ∈ (List.range i.1).filter (fun a => decide ¬decide (a ∈ V) = true),
        a < i.1 ∧ a ∉ V := by
      intro a ha
      simpa using List.mem_filter.mp ha
    generalize (List.range i.1).filter (fun a => decide ¬decide (a ∈ V) = true) = L at hnd hmem
    match L, hnd, hmem with
    | [], _, _ => simp
    | [_], _, _ => simp
    | a :: b :: L, hnd, hmem =>
      exfalso
      have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
      obtain ⟨ha, haV⟩ := hmem a List.mem_cons_self
      obtain ⟨hb, hbV⟩ := hmem b (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨t, ht, hx⟩ := hsep a ha b hb hab
      have hV : ∀ x, (∃ s ∈ t, x ∈ s) → x ∈ V := fun x ⟨s, hs, hx⟩ =>
        List.mem_flatten.mpr ⟨s, (hT t ht).subset hs, hx⟩
      rcases hx with ⟨hax, -⟩ | ⟨-, hbx⟩
      · exact haV (hV a hax)
      · exact hbV (hV b hbx)
  simp only [List.length_range] at h₁
  omega

private theorem length_certOf_le {i : MinimumTestSetInstance}
    (hw : WellFormed i) (hf : MinimumTestSetUnionsFeasible i)
    {T : List (List (List ℕ))} (hT : ∀ t ∈ T, t.Sublist i.2.1) (hTK : T.length ≤ i.2.2) :
    (bitEncode (certOf i.1 i.2.1 T)).length ≤ 32 * ((bitEncode i).length + 1) ^ 2 := by
  have hn := le_entries_of_feasible hf
  obtain ⟨n, C, K⟩ := i
  obtain ⟨-, -, -, hKC⟩ := hw
  dsimp only at hn hT hTK hKC ⊢
  set X := (bitEncode (n, C, K)).length
  have hC : (bitEncode C).length ≤ X :=
    (PolyRaw.length_encode_fst_le (C, K)).trans (PolyRaw.length_encode_snd_le (n, C, K))
  have hCl := (PolyRaw.length_le_encode_list C).trans hC
  rw [List.length_flatten] at hn
  have hsum := sum_le_of_decode List.length (fun _ _ hb => decoded_list_length_le hb)
    (bitDecode_bitEncode C)
  have hU := bounded_nat_list_encode_length_le (List.range n) n (by simp)
    fun _ ha => List.mem_range.mp ha
  have hD := PolyRaw.length_encode_list_le (C.map fun s => C.map (sameB s)) (3 * C.length)
      fun row hrow => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hrow
    rw [length_bitEncode_bits, List.length_map]
  have hM := PolyRaw.length_encode_list_le (T.map (maskOf C)) (3 * C.length) fun m hm => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    rw [length_bitEncode_bits, (maskOf_spec (hT t ht)).1]
  simp only [List.length_map] at hD hM
  simp only [certOf, PolyRaw.length_encode_prod]
  have h₁ : n * (2 * n + 1) ≤ (X + 1) * (2 * (X + 1) + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₂ : C.length * (2 * (3 * C.length) + 1) ≤ X * (6 * X + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₃ : T.length * (2 * (3 * C.length) + 1) ≤ X * (6 * X + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **MINIMUM TEST SET with unions of tests belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minimumTestSetUnions_mem_NP :
    minimumTestSetUnionsDec ∈ Cslib.Complexity.NP := by
  have rows := polyCanonical_list (polyCanonical_list polyCanonical_bool)
  have decodeRows := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_nat)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat))
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) (polyCanonical_prod rows rows))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod decodeRows decodeRows))
    (P := fun i => WellFormed i ∧ MinimumTestSetUnionsFeasible i)
    (fun x => ?_) polyCheck (fun _ _ h => check_sound h)
    (Polynomial.C 32 * (Polynomial.X + 1) ^ 2) (fun i h => ?_)
  · unfold minimumTestSetUnionsDec
    cases bitDecode (α := MinimumTestSetInstance) x <;> simp
  · obtain ⟨T, hT, hTK, hsep⟩ := h.2
    exact ⟨certOf i.1 i.2.1 T, check_complete h.1 hT hTK hsep,
      by simpa using length_certOf_le h.1 h.2 hT hTK⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumTestSetUnions
