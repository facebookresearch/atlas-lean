/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HospitalsResidentsWithCouplesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Hospitals/residents with couples belongs to NP

The witness built from an MM-stable matching of a well-formed market lists one hospital index
per resident in `residents` order, using the number of hospitals for an unassigned resident.
The verifier reads the first occurrence of each resident. It checks well-formedness, matching
and the absence of all three kinds of blocking on the decoded market and list of indices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HospitalsResidentsWithCouples

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Market := HospitalsResidentsWithCouplesInstance
private abbrev Couple := (ℕ × ℕ) × List (ℕ × ℕ)

-- The list of hospital indices is in resident order. An absent entry or an index outside
-- the market denotes an unassigned resident.
private def code (i : Market) (w : List ℕ) (r : ℕ) :=
  w.getD ((residents i).idxOf r) i.1.length

private def placement (i : Market) (w : List ℕ) (r : ℕ) : Option ℕ :=
  if code i w r < i.1.length then some (code i w r) else none

/-! ### Checks on the decoded market and assignment -/

private def wellFormedB (i : Market) : Bool :=
  i.1.all (fun h => decide (0 < h.1) && decide (h.2.dedup = h.2)) &&
  i.2.1.all (fun s => decide (s.2.dedup = s.2) && s.2.all fun h => decide (h < i.1.length)) &&
  i.2.2.all (fun c => !decide (c.1.1 = c.1.2) && decide (c.2.dedup = c.2) &&
    c.2.all fun p => decide (p.1 < i.1.length ∧ p.2 < i.1.length)) &&
  decide ((residents i).dedup = residents i) &&
  (List.range i.1.length).all (fun h => (hospitalPrefs i h).all fun r =>
    i.2.1.any (fun s => decide (s.1 = r ∧ h ∈ s.2)) ||
    i.2.2.any fun c =>
      (decide (c.1.1 = r) && c.2.any fun p => decide (p.1 = h)) ||
      (decide (c.1.2 = r) && c.2.any fun p => decide (p.2 = h))) &&
  i.2.1.all (fun s => s.2.all fun h => decide (s.1 ∈ hospitalPrefs i h)) &&
  i.2.2.all fun c => c.2.all fun p =>
    decide (c.1.1 ∈ hospitalPrefs i p.1 ∧ c.1.2 ∈ hospitalPrefs i p.2)

private theorem wellFormedB_iff (i : Market) : wellFormedB i = true ↔ WellFormed i := by
  simp only [wellFormedB, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.any_eq_true, List.mem_range, List.dedup_eq_self, decide_eq_true_eq,
    decide_eq_false_iff_not, and_assoc, ne_eq]

private def matchingB (i : Market) (w : List ℕ) : Bool :=
  let M := placement i w
  i.2.1.all (fun s => (M s.1).elim true fun h => decide (h ∈ s.2)) &&
  i.2.2.all (fun c => (decide (M c.1.1 = none) && decide (M c.1.2 = none)) ||
    c.2.any fun p => decide (M c.1.1 = some p.1) && decide (M c.1.2 = some p.2)) &&
  (List.range i.1.length).all fun h => decide ((assigned i M h).length ≤ capacity i h)

private theorem matchingB_iff (i : Market) (w : List ℕ) :
    matchingB i w = true ↔ IsMatching i (placement i w) := by
  simp only [matchingB, IsMatching, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, List.mem_range, decide_eq_true_eq, and_assoc]
  refine and_congr_left' (forall_congr' fun s => imp_congr_right fun _ => ?_)
  cases placement i w s.1 <;> simp

private def prefersB {α : Type} [DecidableEq α] (l : List α) (x y : α) : Bool :=
  decide (x ∈ l ∧ y ∈ l ∧ l.idxOf x < l.idxOf y)

private def prefersToSomeB (i : Market) (h r : ℕ) (rs : List ℕ) : Bool :=
  rs.any fun t => prefersB (hospitalPrefs i h) r t

private def vacancy (i : Market) (w : List ℕ) (h : ℕ) : Bool :=
  decide ((assigned i (placement i w) h).length < capacity i h)

private def blockSingle (i : Market) (w : List ℕ) : Bool :=
  i.2.1.any fun s => s.2.any fun h =>
    (placement i w s.1).elim true (prefersB s.2 h) &&
    (vacancy i w h || prefersToSomeB i h s.1 (assigned i (placement i w) h))

private theorem blockSingle_iff (i : Market) (w : List ℕ) :
    blockSingle i w = true ↔ BlockedBySingle i (placement i w) := by
  simp only [blockSingle, BlockedBySingle, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    vacancy, Undersubscribed, prefersToSomeB, PrefersToSome, prefersB, Prefers, decide_eq_true_eq]
  refine exists_congr fun s => and_congr_right fun _ => exists_congr fun h =>
    and_congr_right fun _ => and_congr_left' ?_
  cases placement i w s.1 <;> simp [prefersB]

-- A missing assignment rules out blocking with one hospital, but makes every listed pair
-- preferable when testing whether the couple can block with a pair of hospitals.
private def joint (i : Market) (w : List ℕ) (c : Couple) (missing : Bool)
    (both : ℕ → ℕ → Bool) : Bool :=
  (placement i w c.1.1).elim missing fun a => (placement i w c.1.2).elim missing (both a)

private def blockHospital (i : Market) (w : List ℕ) : Bool :=
  let roster := assigned i (placement i w)
  i.2.2.any fun c => joint i w c false fun a b =>
    c.2.any (fun p => decide (p.2 = b) && prefersB c.2 p (a, b) &&
      (vacancy i w p.1 || prefersToSomeB i p.1 c.1.1 ((roster p.1).filter (· ≠ c.1.2)))) ||
    c.2.any fun p => decide (p.1 = a) && prefersB c.2 p (a, b) &&
      (vacancy i w p.2 || prefersToSomeB i p.2 c.1.2 ((roster p.2).filter (· ≠ c.1.1)))

private theorem blockHospital_iff (i : Market) (w : List ℕ) :
    blockHospital i w = true ↔ BlockedByCoupleAndHospital i (placement i w) := by
  rw [blockHospital, List.any_eq_true, BlockedByCoupleAndHospital]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  unfold joint
  cases placement i w c.1.1 <;> cases placement i w c.1.2 <;>
    simp only [Option.elim, Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true, vacancy, Undersubscribed, prefersToSomeB, PrefersToSome, prefersB,
      Prefers, decide_eq_true_eq, and_assoc]

private def couplePrefersB (i : Market) (w : List ℕ) (c : Couple) (p : ℕ × ℕ) : Bool :=
  joint i w c (decide (p ∈ c.2)) fun a b => prefersB c.2 p (a, b)

private theorem couplePrefersB_iff (i : Market) (w : List ℕ) (c : Couple) (p : ℕ × ℕ) :
    couplePrefersB i w c p = true ↔ CouplePrefers (placement i w) c p := by
  unfold couplePrefersB joint CouplePrefers
  cases placement i w c.1.1 <;> cases placement i w c.1.2 <;> simp [prefersB, Prefers]

private def blockPair (i : Market) (w : List ℕ) : Bool :=
  let M := placement i w
  i.2.2.any fun c => c.2.any fun p =>
    let xs := assigned i M p.1
    let ys := assigned i M p.2
    let same := decide (p.1 = p.2)
    let first := prefersToSomeB i p.1 c.1.1 xs
    let second := prefersToSomeB i p.1 c.1.2 xs
    !decide (M c.1.1 = some p.1) && !decide (M c.1.2 = some p.2) && couplePrefersB i w c p &&
      ((!same && (vacancy i w p.1 || first) &&
        (vacancy i w p.2 || prefersToSomeB i p.2 c.1.2 ys)) ||
      (same && decide (xs.length + 2 ≤ capacity i p.1)) ||
      (same && decide (xs.length + 1 = capacity i p.1) && (first || second)) ||
      (same && decide (xs.length = capacity i p.1) && xs.any fun r =>
        prefersB (hospitalPrefs i p.1) c.1.1 r && prefersToSomeB i p.1 c.1.2 (xs.filter (· ≠ r))))

private theorem blockPair_iff (i : Market) (w : List ℕ) :
    blockPair i w = true ↔ BlockedByCoupleAndPair i (placement i w) := by
  simp only [blockPair, BlockedByCoupleAndPair, List.any_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    couplePrefersB_iff, vacancy, Undersubscribed, prefersToSomeB, PrefersToSome, prefersB,
    Prefers, and_assoc, or_assoc, ne_eq]

private def check (i : Market) (w : List ℕ) : Bool :=
  wellFormedB i && matchingB i w && !blockSingle i w && !blockHospital i w && !blockPair i w

private def accepts (i : Market) (w : List ℕ) : Prop :=
  WellFormed i ∧ IsMatching i (placement i w) ∧ IsMMStable i (placement i w)

private theorem check_iff (i : Market) (w : List ℕ) : check i w = true ↔ accepts i w := by
  simp only [check, accepts, IsMMStable, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    wellFormedB_iff, matchingB_iff, blockSingle_iff, blockHospital_iff, blockPair_iff, and_assoc]

/-! ### Polynomial time -/

attribute [local fun_prop] PolyRaw.le

-- The default for a missing entry depends on the market. Check the index first so the
-- lookup itself can use a fixed default.
@[local fun_prop]
private theorem polyCode {Γ : Type} [BitstringEncoding Γ] {i : Γ → Market} {w : Γ → List ℕ}
    {r : Γ → ℕ} (hi : PolyRaw i) (hw : PolyRaw w) (hr : PolyRaw r) :
    PolyRaw (fun z => code (i z) (w z) (r z)) := by
  have hp : PolyRaw (fun z => if (residents (i z)).idxOf (r z) < (w z).length then
      (w z).getD ((residents (i z)).idxOf (r z)) 0 else (i z).1.length) := by
    unfold residents
    fun_prop
  refine hp.congr fun z => ?_
  unfold code
  split
  · rename_i hl; rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl]
  · rename_i hl; rw [List.getD_eq_default _ _ (le_of_not_gt hl)]

private theorem post_eq (i : Market) (w : List ℕ) (r h : ℕ) :
    decide (placement i w r = some h) = decide (code i w r < i.1.length ∧ code i w r = h) := by
  by_cases hr : code i w r < i.1.length <;> simp [placement, hr]

private theorem free_eq (i : Market) (w : List ℕ) (r : ℕ) :
    decide (placement i w r = none) = !decide (code i w r < i.1.length) := by
  by_cases hr : code i w r < i.1.length <;> simp [placement, hr]

private theorem elim_eq (i : Market) (w : List ℕ) (r : ℕ) (d : Bool) (p : ℕ → Bool) :
    (placement i w r).elim d p = if code i w r < i.1.length then p (code i w r) else d := by
  unfold placement
  split <;> rfl

private theorem polyCheck : PolyRaw (fun z : Market × List ℕ => check z.1 z.2) := by
  simp only [check, wellFormedB, matchingB, blockSingle, blockHospital, blockPair,
    couplePrefersB, joint, vacancy, prefersToSomeB, prefersB, capacity, hospitalPrefs,
    assigned, residents, elim_eq, free_eq, post_eq, ne_eq, decide_not]
  fun_prop

/-! ### A short witness from an MM-stable matching of a well-formed market -/

private def witness (a : Market) (M : ℕ → Option ℕ) :=
  (residents a).map fun u => (M u).getD a.1.length

private theorem postBound {a : Market} {M : ℕ → Option ℕ} (hf : WellFormed a)
    (hm : IsMatching a M) {u : ℕ} (hu : u ∈ residents a) {j : ℕ} (hj : M u = some j) :
    j < a.1.length := by
  rcases List.mem_append.mp hu with hs | hc
  · obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hs
    have h := hm.1 s hs'
    rw [hj] at h
    exact (hf.2.1 s hs').2 j h
  · obtain ⟨c, hc, hu⟩ := List.mem_flatMap.mp hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hm.2.1 c hc with ⟨h₁, h₂⟩ | ⟨p, hp, h₁, h₂⟩
    · rcases hu with rfl | rfl <;> simp [h₁, h₂] at hj
    · obtain ⟨ha, hb⟩ := (hf.2.2.1 c hc).2.2 p hp
      rcases hu with rfl | rfl
      · rw [h₁] at hj; exact Option.some.inj hj ▸ ha
      · rw [h₂] at hj; exact Option.some.inj hj ▸ hb

private theorem short {a : Market} {M : ℕ → Option ℕ} (hf : WellFormed a) (hm : IsMatching a M) :
    (bitEncode (witness a M)).length ≤
      2 * (bitEncode a).length * (2 * (2 * (bitEncode a).length) + 1) := by
  have hh := PolyRaw.length_le_encode_list a.1
  have hs := PolyRaw.length_le_encode_list a.2.1
  have hc := PolyRaw.length_le_encode_list a.2.2
  rw [PolyRaw.length_encode_prod a, PolyRaw.length_encode_prod a.2]
  apply bounded_nat_list_encode_length_le
  · simp only [witness, residents, List.length_map, List.length_append, List.length_flatMap,
      List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  · intro j hj
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hj
    cases e : M u with
    | none => simp only [Option.getD_none]; omega
    | some k =>
      have := postBound hf hm hu e
      change k < _
      omega

-- Only listed residents are queried. In particular, reconstructing the assignment need not
-- preserve the arbitrary values of `M` on numbers that do not name a resident.
private theorem complete {a : Market} {M : ℕ → Option ℕ} (hf : WellFormed a)
    (hm : IsMatching a M) (hs : IsMMStable a M) : accepts a (witness a M) := by
  let N := placement a (witness a M)
  have agree (u : ℕ) (hu : u ∈ residents a) : N u = M u := by
    simp only [N, placement, code, witness, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_idxOf hu, Option.map_some, Option.getD_some]
    cases e : M u with
    | none => simp
    | some k => simp [postBound hf hm hu e]
  have roster (h : ℕ) : assigned a N h = assigned a M h := by
    apply List.filter_congr
    intro u hu
    rw [agree u hu]
  have single (s) (he : s ∈ a.2.1) : N s.1 = M s.1 :=
    agree _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, he, rfl⟩))
  have first (c) (he : c ∈ a.2.2) : N c.1.1 = M c.1.1 :=
    agree _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, he, by simp⟩))
  have second (c) (he : c ∈ a.2.2) : N c.1.2 = M c.1.2 :=
    agree _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, he, by simp⟩))
  change WellFormed a ∧ IsMatching a N ∧ IsMMStable a N
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · simpa +contextual only [IsMatching, single, first, second, roster] using hm
  · rintro ⟨s, he, j, hj, h⟩
    apply hs.1
    refine ⟨s, he, j, hj, ?_⟩
    simpa only [single s he, Undersubscribed, roster] using h
  · rintro ⟨c, he, h⟩
    apply hs.2.1
    refine ⟨c, he, ?_⟩
    simpa only [first c he, second c he, Undersubscribed, roster] using h
  · rintro ⟨c, he, p, hp, h⟩
    apply hs.2.2
    refine ⟨c, he, p, hp, ?_⟩
    simpa only [CouplePrefers, first c he,
      second c he, Undersubscribed, roster] using h

/-- **HOSPITALS/RESIDENTS WITH COUPLES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem hospitalsResidentsWithCouples_mem_NP :
    hospitalsResidentsWithCouplesDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have cp := polyCanonical_prod cn cn
  have cs := polyCanonical_list (polyCanonical_prod cn cl)
  have cM : PolyCanonical Market := polyCanonical_prod cs (polyCanonical_prod cs
    (polyCanonical_list (polyCanonical_prod cp (polyCanonical_list cp))))
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hp := polyDecodable_prod hn hn
  have hs := polyDecodable_list (polyDecodable_prod hn hl)
  have hM : PolyDecodable Market := polyDecodable_prod hs (polyDecodable_prod hs
    (polyDecodable_list (polyDecodable_prod hp (polyDecodable_list hp))))
  let p : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ HospitalsResidentsWithCouplesFeasible i)
    cM hM cl hl (fun x => ?_) polyCheck (fun i w h => ?_) (p * (Polynomial.C 2 * p + 1)) ?_
  · cases hx : bitDecode (α := Market) x <;> simp [hospitalsResidentsWithCouplesDec, hx]
  · obtain ⟨hf, hm, hs⟩ := (check_iff i w).mp h
    exact ⟨hf, placement i w, hm, hs⟩
  · rintro a ⟨hf, M, hm, hs⟩
    exact ⟨witness a M, (check_iff _ _).mpr (complete hf hm hs), by simpa [p] using short hf hm⟩

end MetaMathlibExt.Complexity.NPComplete.HospitalsResidentsWithCouples
