/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BanksWinnerDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# BANKS WINNER belongs to NP

A certificate for an instance `(n, E, c)` is a pair `(U, X)` of lists of vertices: `U` lists every
vertex, and `X` lists the members of a maximal transitive set whose top vertex is `c`. The check
`check i (U, X)` asks that

* the instance is well formed: the arc list `E` has no repeated arc, each arc joins two distinct
  vertices below `n` and its reverse is not an arc, `c < n`, and any two distinct entries of `U`
  are joined by an arc;
* `U` lists `0, …, n - 1` in some order: it has `n` entries, all distinct and below `n`;
* the entries of `X` are below `n`, and the arcs are transitive on them;
* for each entry `v` of `U` that is not in `X`, the arcs are not transitive on `X` together with
  `v`;
* `c` is in `X`, and there is an arc from `c` to every other entry of `X`.

A transitive set that contains `X` and a vertex `v` outside `X` contains `X` together with `v`, on
which the arcs are then transitive too; so the fourth item makes the set of entries of `X`
maximal.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance in which `c`
  is a Banks winner, and a well-formed instance in which `c` tops a maximal transitive set passes
  the certificate that lists all vertices and that set; for an instance with encoding `x`, that
  certificate has at most `10 (|x| + 1)²` bits (`length_certificate_le`), as a well-formed instance
  has at most one vertex more than it has arcs.
* `polyRaw_check`: the check is polynomial-time on decoded instances and certificates.
* `banksWinner_mem_NP`: BANKS WINNER belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.

The file also gives two polynomial-time tests on raw bit strings:

* `arcRaw`: when a raw list decodes as a list of pairs of naturals, whether that list contains the
  pair of the values of two raw naturals (`arcRaw_eq`, `polyArcRaw`);
* `nodupRaw`: when a raw list decodes as a list of naturals, or of pairs of naturals, whether that
  list has no repeated entry (`nodupRaw_nat`, `nodupRaw_pair`, `polyNodupRaw`). It runs the
  multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on the entries
  written in canonical form (`countCheck_canon`), since the input may write one number in several
  ways: the decoder reads a missing most significant bit as `1`. `polyNodupNatList` combines this
  test for lists of naturals with the test that the raw list decodes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BanksWinner

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

-- The certificate: a list `U` of the vertices and the list `X` of the members of a maximal
-- transitive set.
private abbrev Certificate := List ℕ × List ℕ

/-- Tests whether the arcs of `E` are transitive on the entries of `L`. -/
def transOk (E : List (ℕ × ℕ)) (L : List ℕ) : Bool :=
  L.all fun a => L.all fun b => L.all fun d =>
    !E.contains (a, b) || !E.contains (b, d) || E.contains (a, d)

/-- Tests whether `e` joins distinct vertices below `n` and its reverse is absent from `E`. -/
def arcOk (n : ℕ) (E : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) && !E.contains (e.2, e.1)

-- The check of a certificate `(U, X)` against a decoded instance `(n, E, c)`.
private def check (i : BanksWinnerInstance) (T : Certificate) : Bool :=
  decide i.2.1.Nodup && i.2.1.all (arcOk i.1 i.2.1) && decide (i.2.2 < i.1) &&
    decide T.1.Nodup && decide (T.1.length = i.1) && T.1.all (fun a => decide (a < i.1)) &&
    T.1.all (fun a => T.1.all fun b =>
      decide (a = b) || i.2.1.contains (a, b) || i.2.1.contains (b, a)) &&
    T.2.all (fun a => decide (a < i.1)) && transOk i.2.1 T.2 &&
    T.1.all (fun v => T.2.any (fun a => decide (a = v)) || !transOk i.2.1 (v :: T.2)) &&
    T.2.any (fun a => decide (a = i.2.2)) &&
    T.2.all (fun v => decide (v = i.2.2) || i.2.1.contains (i.2.2, v))

/-- `transOk E L` holds exactly when `E` is transitive on triples of entries of `L`. -/
theorem transOk_iff {E : List (ℕ × ℕ)} {L : List ℕ} :
    transOk E L = true ↔
      ∀ a ∈ L, ∀ b ∈ L, ∀ d ∈ L, (a, b) ∈ E → (b, d) ∈ E → (a, d) ∈ E := by
  simp [transOk, imp_iff_not_or, or_assoc]

-- Soundness: a passing certificate gives a well-formed instance in which `c` is a Banks winner.
private theorem check_sound {i : BanksWinnerInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ BanksWinnerFeasible i := by
  obtain ⟨n, E, c⟩ := i
  obtain ⟨U, X⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hE, harcs, hc, hU, hUl, hUb, hcomp, hXb, htr, hmax, hcX, htop⟩ := h
  have hUb' : ∀ a ∈ U, a < n := fun a ha => by
    simpa using List.all_eq_true.mp hUb a ha
  have hXb' : ∀ a ∈ X, a < n := fun a ha => by
    simpa using List.all_eq_true.mp hXb a ha
  -- `U` has `n` distinct entries below `n`, so it lists every vertex.
  have hUall : ∀ a < n, a ∈ U := fun a ha =>
    ((List.subperm_of_subset hU fun x hx => List.mem_range.mpr (hUb' x hx)).perm_of_length_le
      (by simp [hUl])).mem_iff.mpr (List.mem_range.mpr ha)
  have hwf : WellFormed (n, E, c) := by
    refine ⟨hE, fun e he => ?_, fun a ha b hb hab => ?_, hc⟩
    · have he' := List.all_eq_true.mp harcs e he
      simp only [arcOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at he'
      obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := he'
      exact ⟨h₁, h₂, h₃, fun h => absurd (List.contains_iff_mem.mpr h) (by rw [h₄]; decide)⟩
    · have hab' := List.all_eq_true.mp (List.all_eq_true.mp hcomp a (hUall a ha)) b (hUall b hb)
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hab'
      rcases hab' with (hab' | hab') | hab'
      · exact absurd hab' hab
      · exact Or.inl hab'
      · exact Or.inr hab'
  refine ⟨hwf, ?_⟩
  let Xs : Finset (Fin n) := Finset.univ.filter fun v => (v : ℕ) ∈ X
  have hmem : ∀ v : Fin n, v ∈ Xs ↔ (v : ℕ) ∈ X := fun v => by simp [Xs]
  have htrans := transOk_iff.mp htr
  have hXt : IsTransitiveSet (n, E, c) Xs := fun a ha b hb d hd hab hbd =>
    htrans a ((hmem a).mp ha) b ((hmem b).mp hb) d ((hmem d).mp hd) hab hbd
  have hmaxl : Maximal (IsTransitiveSet (n, E, c)) Xs := by
    refine ⟨hXt, ?_⟩
    intro Y hY hXY y hy
    by_contra hyX
    have hm := List.all_eq_true.mp hmax (y : ℕ) (hUall y y.isLt)
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hm
    rcases hm with ⟨a, ha, hay⟩ | hm
    · exact hyX ((hmem y).mpr (hay ▸ ha))
    · have hlift : ∀ a ∈ (y : ℕ) :: X, ∃ v ∈ Y, (v : ℕ) = a := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨y, hy, rfl⟩
        · exact ⟨⟨a, hXb' a ha⟩, hXY ((hmem _).mpr ha), rfl⟩
      have hT : transOk E ((y : ℕ) :: X) = true := by
        rw [transOk_iff]
        intro a ha b hb d hd hab hbd
        obtain ⟨va, hva, rfl⟩ := hlift a ha
        obtain ⟨vb, hvb, rfl⟩ := hlift b hb
        obtain ⟨vd, hvd, rfl⟩ := hlift d hd
        exact hY va hva vb hvb vd hvd hab hbd
      rw [hT] at hm
      exact Bool.noConfusion hm
  have hcX' : c ∈ X := by
    obtain ⟨a, ha, hac⟩ := List.any_eq_true.mp hcX
    simpa [of_decide_eq_true hac] using ha
  refine ⟨Xs, hmaxl, ⟨c, hc⟩, (hmem _).mpr hcX', rfl, fun v hv hne => ?_⟩
  have hv' := List.all_eq_true.mp htop (v : ℕ) ((hmem v).mp hv)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hv'
  rcases hv' with hv' | hv'
  · exact absurd (Fin.ext hv') hne
  · exact hv'

-- Completeness: a well-formed instance in which `c` tops a maximal transitive set `X₀` passes the
-- certificate that lists every vertex and the members of `X₀`.
private theorem check_complete {i : BanksWinnerInstance} (hw : WellFormed i)
    {X₀ : Finset (Fin i.1)} (hX : Maximal (IsTransitiveSet i) X₀) {c₀ : Fin i.1}
    (hc₀ : c₀ ∈ X₀) (hcv : (c₀ : ℕ) = i.2.2) (htop : ∀ v ∈ X₀, v ≠ c₀ → Dominates i c₀ v) :
    check i (List.range i.1, X₀.toList.map Fin.val) = true := by
  obtain ⟨n, E, c⟩ := i
  obtain ⟨hE, harcs, hcomp, hc⟩ := hw
  dsimp only at harcs hcomp hc hcv
  have mem_members {a : ℕ} : a ∈ X₀.toList.map Fin.val ↔ ∃ v ∈ X₀, (v : ℕ) = a := by simp
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine ⟨hE, ?_, hc, List.nodup_range, List.length_range, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.all_eq_true.mpr fun e he => ?_
    obtain ⟨h₁, h₂, h₃, h₄⟩ := harcs e he
    simp [arcOk, h₁, h₂, h₃, h₄]
  · exact List.all_eq_true.mpr fun a ha => decide_eq_true (List.mem_range.mp ha)
  · refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb => ?_
    by_cases hab : a = b
    · simp [hab]
    · rcases hcomp a (List.mem_range.mp ha) b (List.mem_range.mp hb) hab with h | h
      · simp [h]
      · simp [h]
  · refine List.all_eq_true.mpr fun a ha => decide_eq_true ?_
    obtain ⟨v, -, rfl⟩ := mem_members.mp ha
    exact v.isLt
  · refine transOk_iff.mpr fun a ha b hb d hd hab hbd => ?_
    obtain ⟨va, hva, rfl⟩ := mem_members.mp ha
    obtain ⟨vb, hvb, rfl⟩ := mem_members.mp hb
    obtain ⟨vd, hvd, rfl⟩ := mem_members.mp hd
    exact hX.1 va hva vb hvb vd hvd hab hbd
  · refine List.all_eq_true.mpr fun v hv => ?_
    by_cases hvX : v ∈ X₀.toList.map Fin.val
    · simp only [Bool.or_eq_true]
      exact Or.inl (List.any_eq_true.mpr ⟨v, hvX, decide_eq_true rfl⟩)
    · cases ht : transOk E (v :: X₀.toList.map Fin.val)
      · simp
      · exfalso
        let w : Fin n := ⟨v, List.mem_range.mp hv⟩
        have hl : ∀ u ∈ insert w X₀, (u : ℕ) ∈ v :: X₀.toList.map Fin.val := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact List.mem_cons.mpr (Or.inl rfl)
          · exact List.mem_cons.mpr (Or.inr (mem_members.mpr ⟨u, hu, rfl⟩))
        have hY : IsTransitiveSet (n, E, c) (insert w X₀) := by
          intro a ha b hb d hd hab hbd
          exact (transOk_iff.mp ht) _ (hl a ha) _ (hl b hb) _ (hl d hd) hab hbd
        have hw := hX.2 hY (Finset.subset_insert w X₀) (Finset.mem_insert_self w X₀)
        exact hvX (mem_members.mpr ⟨w, hw, rfl⟩)
  · exact List.any_eq_true.mpr ⟨c, mem_members.mpr ⟨c₀, hc₀, hcv⟩, decide_eq_true rfl⟩
  · refine List.all_eq_true.mpr fun v hv => ?_
    obtain ⟨u, hu, rfl⟩ := mem_members.mp hv
    by_cases huc : u = c₀
    · subst huc
      simp [hcv]
    · have hd : ((c₀ : ℕ), (u : ℕ)) ∈ E := htop u hu huc
      rw [hcv] at hd
      simp [hd]

/-! ### The length of the certificate that completeness builds -/

-- The vertex `0` is joined by a different arc to each other vertex.
/-- A well-formed instance has at most one more vertex than arcs. -/
theorem vertices_le_arcs {i : BanksWinnerInstance} (hw : WellFormed i) :
    i.1 ≤ i.2.1.length + 1 := by
  obtain ⟨n, E, c⟩ := i
  obtain ⟨-, -, hcomp, -⟩ := hw
  dsimp only at hcomp ⊢
  let f : ℕ → ℕ × ℕ := fun b => if (0, b) ∈ E then (0, b) else (b, 0)
  have hmaps : ∀ b ∈ Finset.Ico 1 n, f b ∈ E.toFinset := by
    intro b hb
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hb
    rw [List.mem_toFinset]
    by_cases h : (0, b) ∈ E
    · simp [f, h]
    · simpa [f, h] using (hcomp 0 (by omega) b h₂ (by omega)).resolve_left h
  have hinj : Set.InjOn f (Finset.Ico 1 n) := by
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    simp only [f] at hab
    split_ifs at hab <;> simp only [Prod.mk.injEq] at hab <;> omega
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Nat.card_Ico] at hcard
  have := List.toFinset_card_le E
  omega

-- For a well-formed instance `i`, the certificate that lists every vertex and the members of a set
-- of vertices is at most `10 (|e(i)| + 1)²` bits long, where `e(i)` is the encoding of `i`.
private theorem length_certificate_le {i : BanksWinnerInstance} (hw : WellFormed i)
    (X₀ : Finset (Fin i.1)) :
    (bitEncode ((List.range i.1, X₀.toList.map Fin.val) : Certificate)).length ≤
      10 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨n, E, c⟩ := i
  have hn := vertices_le_arcs hw
  have hE := decoded_middle_list_length_le (bitDecode_bitEncode (n, E, c))
  dsimp only at hn
  have hU := bounded_nat_list_encode_length_le (List.range n) n (by simp)
    (fun a ha => List.mem_range.mp ha)
  have hX := bounded_nat_list_encode_length_le (X₀.toList.map Fin.val) n
    (by simpa using X₀.card_le_univ) (fun a ha => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
      exact v.isLt)
  change (delimit (bitEncode (List.range n)) ++ bitEncode (X₀.toList.map Fin.val)).length ≤ _
  simp only [List.length_append, length_delimit]
  have hsq := Nat.mul_le_mul (hn.trans (Nat.add_le_add_right hE 1))
    (show 2 * n + 1 ≤ 2 * ((bitEncode (n, E, c)).length + 1) + 1 by omega)
  nlinarith

/-! ### Canonical codes of naturals and arcs -/

-- The bit that ends the canonical code of a binary natural whose last bit read is `l`: the decoder
-- reads a missing most significant bit as `1`.
def closeBit (l : Option Bool) : List Bool := if l = some false then [true] else []

-- The scan that writes binary naturals in canonical form. A state `(true, _, l)` copies bits, `l`
-- being the last bit read, and at the end writes `closeBit l`. A state `(false, p, l)` reads the
-- first frame of a pair of naturals, `p` saying that a payload bit is due, and copies its payload
-- bits framed; at the bit `false` that closes that frame, it writes `delimit (closeBit l)`, which
-- ends the payload written so far and closes its frame. The membership proof of k-ANONYMITY
-- carries a similar private scan for naturals; one shared scan could serve both.
def canonStep :
    Bool × Bool × Option Bool → Bool → (Bool × Bool × Option Bool) × List Bool
  | (true, _, _), b => ((true, false, some b), [b])
  | (false, true, _), b => ((false, false, some b), [true, b])
  | (false, false, l), true => ((false, true, l), [])
  | (false, false, l), false => ((true, false, none), delimit (closeBit l))

def canonFinish : Bool × Bool × Option Bool → List Bool
  | (true, _, l) => closeBit l
  | (false, _, _) => []

-- In a copying state, the scan writes the bits it reads and then the bit that ends a canonical
-- code.
private theorem scan_canon_rest (r : List Bool) (p : Bool) (l : Option Bool) :
    scan canonStep canonFinish (true, p, l) r = r ++ closeBit (r.getLast?.or l) := by
  induction r generalizing p l with
  | nil => simp [scan, canonFinish]
  | cons b r ih =>
    simp only [scan, canonStep, ih, List.cons_append, List.nil_append, List.getLast?_cons,
      Option.some_or, Option.or_some]

-- On a complete first frame `q`, the scan writes that frame with the bit that ends a canonical
-- code appended to `q`, and then copies.
private theorem scan_canon_frame (q r : List Bool) (l : Option Bool) :
    scan canonStep canonFinish (false, false, l) (delimit q ++ r) =
      delimit (q ++ closeBit (q.getLast?.or l)) ++
        scan canonStep canonFinish (true, false, none) r := by
  induction q generalizing l with
  | nil => simp [delimit, scan, canonStep]
  | cons b q ih =>
    simp only [delimit, List.cons_append, scan, canonStep, List.nil_append, ih,
      List.getLast?_cons, Option.some_or, Option.or_some]

-- Appending the bit that ends a canonical code writes a binary natural in canonical form.
theorem append_closeBit (p : List Bool) :
    p ++ closeBit p.getLast? = bitEncode (decodeNat p) := by
  rw [BinaryNatEncoding.bitEncode_nat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, closeBit,
    Cslib.Complexity.FramedCNF.normalizeNat]
  split_ifs <;> simp

-- From a copying state, the scan writes the canonical code of the natural it decodes.
private theorem scan_canon_nat (p : List Bool) :
    scan canonStep canonFinish (true, false, none) p = bitEncode (decodeNat p) := by
  rw [scan_canon_rest, Option.or_none, append_closeBit]

-- From its first-frame state, the scan writes the canonical code of a decoded pair of naturals.
private theorem scan_canon_pair {p : List Bool} {e : ℕ × ℕ} (h : bitDecode p = some e) :
    scan canonStep canonFinish (false, false, none) p = bitEncode e := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨q, r, rfl, hq, hr⟩ := decoded_pair_parts h
  have h₁ : decodeNat q = e₁ := Option.some.inj hq
  have h₂ : decodeNat r = e₂ := Option.some.inj hr
  rw [scan_canon_frame, scan_canon_nat, Option.or_none, append_closeBit, h₁, h₂]
  rfl

-- A decoded list has no repeated entry exactly when the multiplicity check passes on the
-- canonical codes of its entries, which a scan writes frame by frame. The membership proof of
-- k-ANONYMITY makes the same argument privately for its table rows; one shared lemma could serve
-- both.
private theorem countCheck_canon {α : Type} [BitstringEncoding α] [DecidableEq α]
    {q₀ : Bool × Bool × Option Bool}
    (hs : ∀ p a, bitDecode (α := α) p = some a → scan canonStep canonFinish q₀ p = bitEncode a)
    {r : List Bool} {as : List α} (h : bitDecode r = some as) :
    FrameCount.countCheck false (frameMap canonStep canonFinish q₀ r) [true, true] =
      decide as.Nodup := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [blocks_decode_sound hps, frameMap_frames]
  have hmap : (ps.map fun p => delimit (scan canonStep canonFinish q₀ p)) =
      (as.map bitEncode).map delimit := by
    clear h hps hm
    induction hf with
    | nil => rfl
    | cons ha _ ih => simp [hs _ _ ha, ih]
  have hinj : Function.Injective (bitEncode (α := α)) := fun a b hab => by
    simpa using congrArg (bitDecode (α := α)) hab
  rw [hmap]
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro hall s
    by_cases hs : s ∈ as.map bitEncode
    · have := hall s hs
      omega
    · rw [List.count_eq_zero_of_not_mem hs]
      omega
  · intro hc s _
    have := hc s
    omega

/-! ### Testing for a pair of naturals on raw bit strings -/

/-- Test equality of the decoded binary naturals in two payloads. -/
def natEqRaw (v x : List Bool) : Bool := decide (decodeNat x = decodeNat v)

/-- Compare the endpoint values of two encoded arcs, allowing noncanonical binary names. -/
def arcEqRaw (k q : List Bool) : Bool :=
  decide (decodeNat (firstFrame q) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame q) = decodeNat (afterFrame k))

/-- Test for a pair in a list of pairs of naturals, comparing decoded endpoint values.
The arguments are the raw list and the two binary payloads, respectively. -/
def arcRaw (E a b : List Bool) : Bool := anyF arcEqRaw (delimit a ++ b) E

/-- On a decodable list, `arcRaw` checks membership of the pair of decoded naturals. -/
theorem arcRaw_eq {Er : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Er = some E)
    (a b : List Bool) : arcRaw Er a b = E.contains (decodeNat a, decodeNat b) := by
  rw [arcRaw, ← List.any_beq', anyF_decode hE]
  intro q e hq
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hq
  rw [arcEqRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁,
    Option.some.inj h₂, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]

/-- Checking for a pair takes polynomial time given polynomial-time inputs. -/
theorem polyArcRaw {e a b : List Bool → List Bool} (he : IsPolyTime e)
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime fun s => arcRaw (e s) (a s) (b s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEq : IsPolyTime fun s => arcEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  exact polyAnyF hEq (polyPack ha hb) he

/-! ### Testing that entries are distinct on raw bit strings -/

private theorem polyCountCheck {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => FrameCount.countCheck false (f s) [true, true] :=
  (polyPair hf (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)

/-- Given a polynomial-time map to bit strings, checking that the result decodes to a list of
pairwise distinct naturals takes polynomial time. This compares decoded numbers, even when the
input uses different binary representations of the same number. -/
theorem polyNodupNatList {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => (bitDecode (α := List ℕ) (f s)).any fun l => decide l.Nodup := by
  have hd := polyDecodable_list polyDecodable_nat _ hf
  have hc := polyCountCheck (hf.comp (polyFrameMap canonStep canonFinish (true, false, none)))
  convert combine Bool.and hd hc using 1
  funext s
  cases h : bitDecode (α := List ℕ) (f s) with
  | none => simp
  | some l =>
    have he := countCheck_canon (fun p a hp => by rw [scan_canon_nat, Option.some.inj hp]) h
    simp [he]
/-- Test distinctness after canonicalising each frame: a single natural when `single` is
`true`, a pair of naturals otherwise. The list must be checked separately for decodability. -/
@[no_expose] def nodupRaw (single : Bool) (r : List Bool) : Bool :=
  FrameCount.countCheck false (frameMap canonStep canonFinish (single, false, none) r) [true, true]

/-- On a decoded list of naturals the single-name test checks `Nodup`. -/
theorem nodupRaw_nat {r : List Bool} {L : List ℕ} (h : bitDecode r = some L) :
    nodupRaw true r = decide L.Nodup :=
  countCheck_canon (fun p a hp => by rw [scan_canon_nat, Option.some.inj hp]) h

/-- On a decoded list of pairs of naturals the pair test checks `Nodup`. -/
theorem nodupRaw_pair {r : List Bool} {L : List (ℕ × ℕ)} (h : bitDecode r = some L) :
    nodupRaw false r = decide L.Nodup :=
  countCheck_canon (fun _ _ hp => scan_canon_pair hp) h

/-- Distinctness of names or pairs of names can be checked in polynomial time. -/
theorem polyNodupRaw (single : Bool) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => nodupRaw single (f s) :=
  polyCountCheck (hf.comp (polyFrameMap canonStep canonFinish (single, false, none)))
/-- Given a polynomial-time bit-string function `f`, it takes polynomial time to check that
`f x` decodes as a list of distinct natural numbers. Distinctness is tested on the numbers,
not their possibly noncanonical encodings. -/
public theorem polyNodupNat {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun x => (bitDecode (α := List ℕ) (f x)).any fun l => decide l.Nodup :=
  polyNodupNatList hf

/-! ### Membership -/

-- The check is polynomial-time on pairs of a decoded instance and a decoded certificate.
private theorem polyRaw_check :
    PolyRaw fun z : BanksWinnerInstance × Certificate => check z.1 z.2 := by
  unfold check arcOk transOk
  simp only [← List.dedup_eq_self, List.contains_eq_mem]
  fun_prop

/-- **BANKS WINNER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem banksWinner_mem_NP :
    banksWinnerDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ BanksWinnerFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound) (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) ?_
  · unfold banksWinnerDec
    cases bitDecode (α := BanksWinnerInstance) x <;> simp
  · rintro i ⟨hw, X₀, hX, c₀, hc₀, hcv, htop⟩
    exact ⟨_, check_complete hw hX hc₀ hcv htop, by simpa using length_certificate_le hw X₀⟩

end MetaMathlibExt.Complexity.NPComplete.BanksWinner
