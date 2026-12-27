/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLengthGeneratorSequenceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.BottleneckTravelingSalesmanDistancesOneTwoMemNP
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MINIMUM LENGTH GENERATOR SEQUENCE belongs to NP

A certificate is a triple `(b, A, Z)`: a number `b`, a list `A` of steps `(j, Q)`, one for each
letter `j` of a sequence `w` of generator indices, and a list `Z`. The map `Q` of the `k`-th step
lists the values at `0, …, n - 1` of the product of the letters of `w` from the `k`-th on, and `Z`
lists the values of the empty product, the identity. The check `check i c` asks that the instance
`(n, g, P, K)` is well formed apart from `P` being a product of the generators (every generator
and `P` list `n` distinct values below `n`, and `K` is a nonempty list of `true`), that
`|w| ≤ b = |K|`, that every letter is a generator index and every map has `n` entries, that `Z` is
the identity of `0, …, n - 1`, that each map is the generator of its step applied to the next
map (or to `Z` after the last step), and that the first map (or `Z` when `w` is empty) is `P`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  sequence `w` of at most `K` generators whose product is `P` (`chain_sound`), and such an
  instance passes the certificate of the maps of the suffixes of `w` (`stepsOf`).
* `length_certificate_le`: when the generators and the target are permutations of `0, …, n - 1`,
  the certificate of a sequence of at most `|K|` generator indices has at most `40 (|x| + 1)³`
  bits on an encoding `x` of the instance.
* `checkRaw`: the check on bit strings, read with the polynomial-time loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`, comparing numbers by the values of their binary
  payloads. The values of a permutation are tested for repeats with `BanksWinner.nodupRaw true`,
  which compares the decoded numbers even when their payloads are not canonical
  (`BanksWinner.nodupRaw_nat`, `BanksWinner.polyNodupRaw`). The steps are read in lockstep with
  the steps after them, the list `A` followed by the frame of `(0, Z)` with its first frame
  dropped. `checkRaw_eq` relates it to `check`, `polyCheckRaw` makes it polynomial-time, and the
  generic `DirectedTwoDisjointConnectingPaths.mem_NP_of_check` turns the two into a verifier.
* `minimumLengthGeneratorSequence_mem_NP`: MINIMUM LENGTH GENERATOR SEQUENCE belongs to NP.

Entries of decoded lists are read with `BottleneckTravelingSalesmanDistancesOneTwo.decode_at`,
decoded lists are split and extended with `KAnonymity.bitDecode_list_iff`, and the encoded steps
are bounded with `MinimumEquivalentDigraph.length_encode_list_le`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLengthGeneratorSequence

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open BanksWinner (nodupRaw nodupRaw_nat polyNodupRaw)
open BottleneckTravelingSalesmanDistancesOneTwo (decode_at)

/-! ### The check on decoded instances -/

/-- The certificate: a bound `b`, the steps `(j, Q)` of a sequence of generators with the map `Q`
of each step, and the identity map `Z`. -/
private abbrev Certificate := ℕ × List (ℕ × List ℕ) × List ℕ

/-- `l` lists `n` distinct values below `n`. -/
private def isPerm (n : ℕ) (l : List ℕ) : Bool :=
  decide (l.length = n) && decide l.Nodup && l.all fun v => decide (v < n)

/-- A step `(j, Q)` followed by the map `Q'`: `Q` and `Q'` have the same length, and each entry of
`Q` is generator `j` applied to the entry of `Q'` at the same position. -/
private def stepOk (gens : List (List ℕ)) (a : ℕ × List ℕ) (Q' : List ℕ) : Bool :=
  decide (a.2.length = Q'.length) &&
    (a.2.zip Q').all fun p => decide (p.1 = apply (gens.getD a.1 []) p.2)

/-- The check of a certificate `(b, A, Z)` against a decoded instance `(n, g, P, K)`. The steps
after the steps of `A` are the steps of `A ++ [(0, Z)]` from the second on. -/
private def check (i : MinimumLengthGeneratorSequenceInstance) (c : Certificate) : Bool :=
  i.2.1.all (isPerm i.1) && isPerm i.1 i.2.2.1 && decide (0 < i.2.2.2.length) &&
    i.2.2.2.all (fun b => b) && decide (i.2.2.2.length = c.1) &&
    !decide (c.1 < c.2.1.length) &&
    c.2.1.all (fun e => decide (e.1 < i.2.1.length) && decide (e.2.length = i.1)) &&
    isPerm i.1 c.2.2 && c.2.2.all (fun v => decide (c.2.2.getD v 0 = v)) &&
    (decide (c.2.1.length = (c.2.1 ++ [(0, c.2.2)]).tail.length) &&
      (c.2.1.zip (c.2.1 ++ [(0, c.2.2)]).tail).all fun p => stepOk i.2.1 p.1 p.2.2) &&
    (decide (((c.2.1 ++ [(0, c.2.2)]).headD (0, [])).2.length = i.2.2.1.length) &&
      (((c.2.1 ++ [(0, c.2.2)]).headD (0, [])).2.zip i.2.2.1).all fun p => decide (p.1 = p.2))

/-! ### Soundness -/

private theorem isPerm_iff (n : ℕ) (l : List ℕ) : isPerm n l = true ↔ l.Perm (List.range n) := by
  classical
  simp only [isPerm, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hlen, hnd⟩, hlt⟩
    refine List.perm_of_nodup_nodup_toFinset_eq hnd List.nodup_range ?_
    have hsub : l.toFinset ⊆ (List.range n).toFinset := fun v hv => by
      simpa using hlt v (List.mem_toFinset.mp hv)
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup List.nodup_range,
      List.length_range, hlen]
  · intro h
    refine ⟨⟨by simpa using h.length_eq, h.nodup_iff.mpr List.nodup_range⟩, fun v hv => ?_⟩
    simpa using h.mem_iff.mp hv

-- Two lists whose entries agree in lockstep agree at every position below their length.
private theorem zip_all_getElem {l₁ l₂ : List ℕ} {f : ℕ × ℕ → Bool}
    (h : (l₁.zip l₂).all f = true) {k : ℕ} (h₁ : k < l₁.length) (h₂ : k < l₂.length) :
    f (l₁[k], l₂[k]) = true := by
  refine List.all_eq_true.mp h _ ?_
  rw [List.mem_iff_getElem]
  exact ⟨k, by simp [h₁, h₂], by simp⟩

/-- **The chain of maps.** If the maps of the steps of `A` have `n` entries, the identity `Z` fixes
every point below `n`, and each step's map is its generator applied to the next map, then the first
map of `A ++ [(0, Z)]` lists the values at the points below `n` of the product of the letters of
`A`. -/
private theorem chain_sound (gens : List (List ℕ)) (n : ℕ) (Z : List ℕ)
    (hZ : ∀ x < n, Z.getD x 0 = x) (hZlen : Z.length = n) :
    ∀ A : List (ℕ × List ℕ), (∀ e ∈ A, e.2.length = n) →
      ((A.zip (A ++ [(0, Z)]).tail).all fun p => stepOk gens p.1 p.2.2) = true →
      ∀ x < n, ((A ++ [(0, Z)]).headD (0, [])).2.getD x 0 =
        (A.map Prod.fst).foldr (fun j y => apply (gens.getD j []) y) x
  | [], _, _, x, hx => by simpa using hZ x hx
  | a :: A, hlen, hall, x, hx => by
    obtain ⟨b, rest, hbr⟩ : ∃ b rest, A ++ [(0, Z)] = b :: rest :=
      List.exists_cons_of_ne_nil (by simp)
    have htail : ((a :: A) ++ [(0, Z)]).tail = b :: rest := by simpa using hbr
    rw [htail] at hall
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hstep, hrest⟩ := hall
    have hbl : b.2.length = n := by
      rcases List.mem_append.mp (hbr ▸ List.mem_cons_self : b ∈ A ++ [(0, Z)]) with hb | hb
      · exact hlen b (List.mem_cons_of_mem a hb)
      · simp only [List.mem_singleton] at hb
        rw [hb]
        exact hZlen
    have ih := chain_sound gens n Z hZ hZlen A (fun e he => hlen e (List.mem_cons_of_mem a he))
      (by rw [hbr]; exact hrest) x hx
    rw [hbr] at ih
    simp only [List.headD_cons] at ih
    simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hstep
    have hal : a.2.length = n := hlen a List.mem_cons_self
    have hpt := zip_all_getElem hstep.2 (k := x) (by omega) (by omega)
    simp only [decide_eq_true_eq] at hpt
    simp only [List.cons_append, List.headD_cons, List.map_cons, List.foldr_cons]
    rw [List.getD_eq_getElem a.2 0 (show x < a.2.length by omega), hpt, ← ih,
      List.getD_eq_getElem b.2 0 (show x < b.2.length by omega)]

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : MinimumLengthGeneratorSequenceInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MinimumLengthGeneratorSequenceFeasible i := by
  obtain ⟨n, gens, P, K⟩ := i
  obtain ⟨b, A, Z⟩ := c
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgens, hP⟩, hK0⟩, hKt⟩, hKb⟩, hbA⟩, hent⟩, hZ⟩, hZfix⟩, ⟨-, hchain⟩⟩,
    ⟨hlen0, hzip0⟩⟩ := h
  have hgp : ∀ g ∈ gens, g.Perm (List.range n) := fun g hg =>
    (isPerm_iff n g).mp (List.all_eq_true.mp hgens g hg)
  have hPp := (isPerm_iff n P).mp hP
  have hZp := (isPerm_iff n Z).mp hZ
  have hPlen : P.length = n := by simpa using hPp.length_eq
  have hZlen : Z.length = n := by simpa using hZp.length_eq
  have hZid : ∀ x < n, Z.getD x 0 = x := by
    intro x hx
    have hxZ : x ∈ Z := hZp.mem_iff.mpr (List.mem_range.mpr hx)
    simpa using List.all_eq_true.mp hZfix x hxZ
  have hentl : ∀ e ∈ A, e.1 < gens.length ∧ e.2.length = n := by
    intro e he
    simpa using List.all_eq_true.mp hent e he
  have hc := chain_sound gens n Z hZid hZlen A (fun e he => (hentl e he).2) hchain
  have hgen : Generates (n, gens, P, K) (A.map Prod.fst) := by
    refine ⟨fun j hj => ?_, fun x hx => ?_⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
      exact (hentl e he).1
    · have h0 := hc x hx
      simp only [decide_eq_true_eq] at hlen0
      have hx₀ : x < ((A ++ [(0, Z)]).headD (0, [])).2.length := by omega
      have hpt := zip_all_getElem hzip0 hx₀ (by omega)
      simp only [decide_eq_true_eq] at hpt
      change (A.map Prod.fst).foldr (fun j y => apply (gens.getD j []) y) x = P.getD x x
      rw [← h0, List.getD_eq_getElem _ _ hx₀, hpt, List.getD_eq_getElem _ _ (by omega)]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hK0 hKb hbA
  refine ⟨⟨hgp, hPp, ⟨_, hgen⟩, ?_, fun x hx => by simpa using List.all_eq_true.mp hKt x hx⟩,
    A.map Prod.fst, ?_, hgen⟩
  · exact List.ne_nil_of_length_pos hK0
  · simp only [List.length_map]
    omega

/-! ### Completeness -/

/-- The steps of a sequence `u` of generator indices: for each suffix `j :: v` of `u`, the step
`(j, Q)` with `Q` the values at `0, …, n - 1` of the product of `j :: v`. -/
private def stepsOf (i : MinimumLengthGeneratorSequenceInstance) :
    List ℕ → List (ℕ × List ℕ)
  | [] => []
  | j :: v => (j, (List.range i.1).map (product i (j :: v))) :: stepsOf i v

private theorem map_fst_stepsOf (i : MinimumLengthGeneratorSequenceInstance) :
    ∀ u, (stepsOf i u).map Prod.fst = u
  | [] => rfl
  | j :: v => by simp [stepsOf, map_fst_stepsOf i v]

private theorem mem_stepsOf {i : MinimumLengthGeneratorSequenceInstance} :
    ∀ {u : List ℕ} {e : ℕ × List ℕ}, e ∈ stepsOf i u →
      e.1 ∈ u ∧ ∃ v, e.2 = (List.range i.1).map (product i v)
  | [], _, h => by simp [stepsOf] at h
  | j :: v, e, h => by
    simp only [stepsOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self, _, rfl⟩
    · obtain ⟨h1, h2⟩ := mem_stepsOf h
      exact ⟨List.mem_cons_of_mem j h1, h2⟩

-- The first map of the steps of `u` followed by `(0, 0, …, n - 1)` lists the product of `u`.
private theorem headD_stepsOf (i : MinimumLengthGeneratorSequenceInstance) (u : List ℕ) :
    ((stepsOf i u ++ [(0, List.range i.1)]).headD (0, [])).2 =
      (List.range i.1).map (product i u) := by
  cases u with
  | nil =>
    simp only [stepsOf, List.nil_append, List.headD_cons]
    refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
    simp [product]
  | cons j v => simp [stepsOf]

private theorem chain_stepsOf (i : MinimumLengthGeneratorSequenceInstance) :
    ∀ u, ((stepsOf i u).zip (stepsOf i u ++ [(0, List.range i.1)]).tail).all
      (fun p => stepOk i.2.1 p.1 p.2.2) = true
  | [] => rfl
  | j :: v => by
    obtain ⟨b, rest, hbr⟩ : ∃ b rest, stepsOf i v ++ [(0, List.range i.1)] = b :: rest :=
      List.exists_cons_of_ne_nil (by simp)
    have hb : b.2 = (List.range i.1).map (product i v) := by
      have := headD_stepsOf i v
      rw [hbr] at this
      simpa using this
    have htail : (stepsOf i (j :: v) ++ [(0, List.range i.1)]).tail = b :: rest := by
      simpa [stepsOf] using hbr
    rw [htail]
    simp only [stepsOf, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · simp only [stepOk, hb, List.length_map, Bool.and_eq_true, decide_eq_true_eq, true_and,
        List.all_eq_true]
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zip, List.length_map, List.length_range, min_self] at hk
      simp [product, List.getElem_zip]
    · have := chain_stepsOf i v
      rw [hbr] at this
      simpa using this

private theorem apply_lt {gens : List (List ℕ)} {n : ℕ}
    (hgp : ∀ g ∈ gens, g.Perm (List.range n)) (j : ℕ) {y : ℕ} (hy : y < n) :
    apply (gens.getD j []) y < n := by
  by_cases hj : j < gens.length
  · rw [List.getD_eq_getElem _ _ hj]
    have hp := hgp _ (List.getElem_mem hj)
    have hl : gens[j].length = n := by simpa using hp.length_eq
    have hy' : y < gens[j].length := by omega
    simp only [apply, List.getD_eq_getElem _ _ hy']
    simpa using hp.mem_iff.mp (List.getElem_mem hy')
  · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
    simpa [apply] using hy

private theorem product_lt {i : MinimumLengthGeneratorSequenceInstance}
    (hgp : ∀ g ∈ i.2.1, g.Perm (List.range i.1)) :
    ∀ (v : List ℕ) {x : ℕ}, x < i.1 → product i v x < i.1
  | [], _, hx => hx
  | j :: v, _, hx => apply_lt hgp j (product_lt hgp v hx)

/-- **Completeness.** A well-formed feasible instance passes the certificate of the steps of a
sequence `w` of at most `K` generators whose product is `P`, with the identity
`(0, 1, …, n - 1)`. -/
private theorem check_complete {i : MinimumLengthGeneratorSequenceInstance} (hw : WellFormed i)
    (hf : MinimumLengthGeneratorSequenceFeasible i) :
    ∃ w : List ℕ, w.length ≤ i.2.2.2.length ∧ (∀ j ∈ w, j < i.2.1.length) ∧
      check i (i.2.2.2.length, stepsOf i w, List.range i.1) = true := by
  obtain ⟨hgp, hPp, -, hK0, hKt⟩ := hw
  obtain ⟨w, hwl, hj, hx⟩ := hf
  refine ⟨w, hwl, hj, ?_⟩
  have hlen : (stepsOf i w).length = w.length := by
    simpa using congrArg List.length (map_fst_stepsOf i w)
  have hPlen : i.2.2.1.length = i.1 := by simpa using hPp.length_eq
  simp only [check, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact List.all_eq_true.mpr fun g hg => (isPerm_iff _ g).mpr (hgp g hg)
  · exact (isPerm_iff _ _).mpr hPp
  · simpa using List.length_pos_of_ne_nil hK0
  · exact List.all_eq_true.mpr fun b hb => hKt b hb
  · simp
  · simp only [hlen, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact hwl
  · refine List.all_eq_true.mpr fun e he => ?_
    obtain ⟨h1, v, h2⟩ := mem_stepsOf he
    simp [hj _ h1, h2]
  · exact (isPerm_iff _ _).mpr (List.Perm.refl _)
  · refine List.all_eq_true.mpr fun v hv => ?_
    have hv' : v < (List.range i.1).length := by simpa using hv
    rw [decide_eq_true_eq, List.getD_eq_getElem _ _ hv', List.getElem_range]
  · simp
  · exact chain_stepsOf i w
  · rw [headD_stepsOf]
    simp [hPlen]
  · rw [headD_stepsOf]
    refine List.all_eq_true.mpr fun p hp => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, List.length_map, List.length_range] at hk
    have hk₁ : k < i.1 := by omega
    have hk₂ : k < i.2.2.1.length := by omega
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range, decide_eq_true_eq]
    rw [hx k hk₁, apply, List.getD_eq_getElem _ _ hk₂]

/-! ### The certificate is short -/

-- Steps whose indices are below `G` and whose maps have at most `n` entries below `n` have at most
-- `4 G + 2 n (2 n + 1) + 3` bits each.
private theorem length_encode_steps_le (A : List (ℕ × List ℕ)) (G n : ℕ)
    (h : ∀ e ∈ A, e.1 < G ∧ e.2.length ≤ n ∧ ∀ v ∈ e.2, v < n) :
    (bitEncode A).length ≤ A.length * (4 * G + 2 * (n * (2 * n + 1)) + 3) := by
  have hA := MinimumEquivalentDigraph.length_encode_list_le A (2 * G + 1 + n * (2 * n + 1))
    fun e he => by
      obtain ⟨h₁, h₂, h₃⟩ := h e he
      have s₁ : (bitEncode e.1).length ≤ G := by
        have q : (bitEncode e.1).length = (e.1).size := BinaryNatEncoding.length_encodeNat e.1
        rw [q]
        exact Nat.size_le.mpr (h₁.trans Nat.lt_two_pow_self)
      have s₂ := bounded_nat_list_encode_length_le e.2 n h₂ h₃
      change (delimit (bitEncode e.1) ++ bitEncode e.2).length ≤ _
      simp only [List.length_append, length_delimit]
      omega
  calc _ ≤ _ := hA
    _ = _ := by ring

/-- **The certificate is short.** On an encoding `x` of a well-formed instance `(n, g, P, K)`, the
certificate of a sequence `w` of at most `K` generator indices has at most `40 (|x| + 1)³` bits. -/
private theorem length_certificate_le {x : List Bool} {i : MinimumLengthGeneratorSequenceInstance}
    (hx : bitDecode x = some i) (hgp : ∀ g ∈ i.2.1, g.Perm (List.range i.1))
    (hPp : i.2.2.1.Perm (List.range i.1)) {w : List ℕ} (hw : w.length ≤ i.2.2.2.length)
    (hj : ∀ j ∈ w, j < i.2.1.length) :
    (bitEncode ((i.2.2.2.length, stepsOf i w, List.range i.1) : Certificate)).length ≤
      40 * (x.length + 1) ^ 3 := by
  have hlen : (stepsOf i w).length = w.length := by
    simpa using congrArg List.length (map_fst_stepsOf i w)
  have hstep : ∀ e ∈ stepsOf i w,
      e.1 < i.2.1.length ∧ e.2.length ≤ i.1 ∧ ∀ v ∈ e.2, v < i.1 := by
    intro e he
    obtain ⟨h1, v, h2⟩ := mem_stepsOf he
    refine ⟨hj _ h1, by simp [h2], fun y hy => ?_⟩
    rw [h2] at hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact product_lt hgp v (List.mem_range.mp hz)
  have eA := length_encode_steps_le (stepsOf i w) _ _ hstep
  have eZ := bounded_nat_list_encode_length_le (List.range i.1) i.1 (by simp) (by simp)
  have eb : (bitEncode i.2.2.2.length).length ≤ i.2.2.2.length := by
    have q : (bitEncode i.2.2.2.length).length = (i.2.2.2.length).size :=
      BinaryNatEncoding.length_encodeNat _
    rw [q]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  obtain ⟨n, gens, P, K⟩ := i
  dsimp only at hgp hPp hw hj hlen eA eZ eb ⊢
  obtain ⟨Np, r, rfl, -, hr⟩ := decoded_pair_parts hx
  have hG : gens.length ≤ r.length := decoded_fst_list_length_le hr
  have hPl : P.length ≤ r.length := decoded_middle_list_length_le hr
  obtain ⟨Gp, r2, rfl, -, hr2⟩ := decoded_pair_parts hr
  have hK : K.length ≤ r2.length := decoded_snd_list_length_le hr2
  have hn : n = P.length := by simpa using hPp.length_eq.symm
  change (delimit (bitEncode K.length) ++ (delimit (bitEncode (stepsOf (n, gens, P, K) w)) ++
    bitEncode (List.range n))).length ≤ _
  simp only [List.length_append, length_delimit] at hG hPl hK ⊢
  set X := (2 * Np.length + 1 + (2 * Gp.length + 1 + r2.length)) + 1
  have hnX : n ≤ X := by omega
  have hGX : gens.length ≤ X := by omega
  have hKX : K.length ≤ X := by omega
  have hAX : (stepsOf (n, gens, P, K) w).length ≤ X := by omega
  have e₁ : (stepsOf (n, gens, P, K) w).length * (4 * gens.length + 2 * (n * (2 * n + 1)) + 3) ≤
      X * (4 * X + 2 * (X * (2 * X + 1)) + 3) :=
    Nat.mul_le_mul hAX (by have := Nat.mul_le_mul hnX (show 2 * n + 1 ≤ 2 * X + 1 by omega); omega)
  have e₂ : n * (2 * n + 1) ≤ X * (2 * X + 1) := Nat.mul_le_mul hnX (by omega)
  have hX1 : 1 ≤ X := by omega
  have key : 2 * X + 1 + (2 * (X * (4 * X + 2 * (X * (2 * X + 1)) + 3)) + 1 + X * (2 * X + 1)) ≤
      40 * X ^ 3 := by nlinarith
  have hXeq : X = 2 * Np.length + 1 + (2 * Gp.length + 1 + r2.length) + 1 := rfl
  calc _ ≤ 2 * X + 1 + (2 * (X * (4 * X + 2 * (X * (2 * X + 1)) + 3)) + 1 + X * (2 * X + 1)) := by
        omega
    _ ≤ 40 * X ^ 3 := key

/-! ### The check on raw bit strings -/

/-- A value `v` below `n`, read on `n` and `v`. -/
private def ltRaw (n v : List Bool) : Bool := decide (decodeNat v < decodeNat n)

/-- A list `l` of `n` distinct values below `n`, read on `n` and `l`. -/
private def permRaw (n l : List Bool) : Bool :=
  frameCountEq n l && nodupRaw true l && allF ltRaw n l

/-- A Boolean payload `p` of value `1`, that is, `true`. -/
private def trueRaw (_ p : List Bool) : Bool := decide (decodeNat p = decodeNat [true])

/-- A step `e = (j, Q)` with `j` below the number of generators and `n` entries in `Q`, read on
`delimit G ++ n` and `e`. -/
private def entryRaw (c e : List Bool) : Bool :=
  frameLt (firstFrame e) (firstFrame c) && frameCountEq (afterFrame c) (afterFrame e)

/-- A value `v` of the list `Z` with `Z_v = v`, read on `Z` and `v`. -/
private def fixRaw (Z v : List Bool) : Bool := decide (decodeNat (frameAt v Z) = decodeNat v)

/-- The entry `a` is the generator `g` applied to the entry `b`, read on `g`, `a` and `b`. -/
private def pointRaw (g a b : List Bool) : Bool :=
  (frameLt b g && decide (decodeNat a = decodeNat (frameAt b g))) ||
    (!frameLt b g && decide (decodeNat a = decodeNat b))

/-- A step `a = (j, Q)` followed by a step `b = (j', Q')`: in lockstep, the entries of `Q` are
generator `j` applied to those of `Q'`; read on the generators `G`, `a` and `b`. -/
private def stepRaw (G a b : List Bool) : Bool :=
  all2 pointRaw (frameAt (firstFrame a) G) (afterFrame a) (afterFrame b)

/-- The raw steps `A` followed by the frame of `(0, Z)`. -/
private def withLastRaw (A Z : List Bool) : List Bool := A ++ delimit (delimit [] ++ Z)

/-- The check on a raw instance `x = delimit n ++ delimit G ++ delimit P ++ K` and a raw
certificate `w = delimit b ++ delimit A ++ Z`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF permRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    permRaw (firstFrame x) (firstFrame (afterFrame (afterFrame x))) &&
    frameLt [] (afterFrame (afterFrame (afterFrame x))) &&
    allF trueRaw [] (afterFrame (afterFrame (afterFrame x))) &&
    frameCountEq (firstFrame w) (afterFrame (afterFrame (afterFrame x))) &&
    !frameLt (firstFrame w) (firstFrame (afterFrame w)) &&
    allF entryRaw (delimit (firstFrame (afterFrame x)) ++ firstFrame x)
      (firstFrame (afterFrame w)) &&
    permRaw (firstFrame x) (afterFrame (afterFrame w)) &&
    allF fixRaw (afterFrame (afterFrame w)) (afterFrame (afterFrame w)) &&
    all2 stepRaw (firstFrame (afterFrame x)) (firstFrame (afterFrame w))
      (afterFrame (withLastRaw (firstFrame (afterFrame w)) (afterFrame (afterFrame w)))) &&
    all2 (fun _ a b => decide (decodeNat a = decodeNat b)) []
      (afterFrame (firstFrame (withLastRaw (firstFrame (afterFrame w))
      (afterFrame (afterFrame w))))) (firstFrame (afterFrame (afterFrame x)))

/-! ### The raw check reads the decoded instance -/

-- A raw list followed by one more frame decodes as the list followed by one more entry.
private theorem decode_append_frame {α : Type} [BitstringEncoding α] {r s : List Bool}
    {as : List α} {a : α} (hr : bitDecode (α := List α) r = some as)
    (hs : bitDecode (α := α) s = some a) :
    bitDecode (α := List α) (r ++ delimit s) = some (as ++ [a]) := by
  obtain ⟨bs, rfl, hf⟩ := (KAnonymity.bitDecode_list_iff r as).mp hr
  exact (KAnonymity.bitDecode_list_iff _ _).mpr
    ⟨bs ++ [s], by simp, List.rel_append hf (List.Forall₂.cons hs List.Forall₂.nil)⟩

-- The first frame and the rest of a raw nonempty list decode as its head and its tail.
private theorem first_after_decode {α : Type} [BitstringEncoding α] {r : List Bool} {a : α}
    {as : List α} (h : bitDecode (α := List α) r = some (a :: as)) :
    bitDecode (firstFrame r) = some a ∧ bitDecode (α := List α) (afterFrame r) = some as := by
  obtain ⟨bs, rfl, hf⟩ := (KAnonymity.bitDecode_list_iff r (a :: as)).mp h
  cases hf with
  | cons hp hrest =>
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit]
    exact ⟨hp, (KAnonymity.bitDecode_list_iff _ _).mpr ⟨_, rfl, hrest⟩⟩

private theorem permRaw_eq {nr lr : List Bool} {n : ℕ} {l : List ℕ}
    (hn : bitDecode nr = some n) (hl : bitDecode lr = some l) : permRaw nr lr = isPerm n l := by
  have hall : allF ltRaw nr lr = l.all fun v => decide (v < n) := by
    refine allF_decode hl fun p v hp => ?_
    rw [ltRaw, Option.some.inj hp, Option.some.inj hn]
  simp only [permRaw, isPerm, frameCountEq_decode hl, Option.some.inj hn, nodupRaw_nat hl, hall]

private theorem pointRaw_eq {g a b : List Bool} {gl : List ℕ} {av bv : ℕ}
    (hg : bitDecode g = some gl) (ha : bitDecode a = some av) (hb : bitDecode b = some bv) :
    pointRaw g a b = decide (av = apply gl bv) := by
  rw [pointRaw, frameLt_decode hg, Option.some.inj (decode_at (d := 0) rfl hg b),
    Option.some.inj ha, Option.some.inj hb]
  by_cases h : bv < gl.length
  · simp [h, apply]
  · simp [h, apply]

private theorem stepRaw_eq {G a b : List Bool} {gens : List (List ℕ)} {av bv : ℕ × List ℕ}
    (hG : bitDecode G = some gens) (ha : bitDecode a = some av) (hb : bitDecode b = some bv) :
    stepRaw G a b = stepOk gens av bv.2 := by
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨-, hb₂⟩ := decode_pair_fields hb
  have hg := decode_at (d := []) rfl hG (firstFrame a)
  rw [Option.some.inj ha₁] at hg
  rw [stepRaw, all2_decode (Q := fun p q => decide (p = apply (gens.getD av.1 []) q)) ha₂ hb₂
    fun x y p q hx hy => pointRaw_eq hg hx hy]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MinimumLengthGeneratorSequenceInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, gens, P, K⟩ := i
  obtain ⟨b, A, Z⟩ := c
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨hgens, hPK⟩ := decode_pair_fields hrest
  obtain ⟨hP, hK⟩ := decode_pair_fields hPK
  obtain ⟨hb, hAZ⟩ := decode_pair_fields hw
  obtain ⟨hA, hZ⟩ := decode_pair_fields hAZ
  have hz : decodeNat [] = 0 := (decodeNat_eq_zero_iff []).mpr rfl
  have hs :
      bitDecode (α := ℕ × List ℕ) (delimit [] ++ afterFrame (afterFrame w)) = some (0, Z) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    have h0 : bitDecode (α := ℕ) [] = some 0 := by
      change some (decodeNat []) = some 0
      rw [hz]
    simp [h0, hZ]
  have hL := decode_append_frame hA hs
  obtain ⟨L₀, Lt, hLeq⟩ : ∃ L₀ Lt, A ++ [(0, Z)] = L₀ :: Lt := List.exists_cons_of_ne_nil (by simp)
  rw [hLeq] at hL
  obtain ⟨hL₀, hLt⟩ := first_after_decode hL
  obtain ⟨-, hQ₀⟩ := decode_pair_fields hL₀
  have e1 : allF permRaw (firstFrame x) (firstFrame (afterFrame x)) = gens.all (isPerm n) :=
    allF_decode hgens fun g gl hg => permRaw_eq hn hg
  have e2 := permRaw_eq hn hP
  have e3 : frameLt [] (afterFrame (afterFrame (afterFrame x))) = decide (0 < K.length) := by
    rw [frameLt_decode hK, hz]
  have e4 : allF trueRaw [] (afterFrame (afterFrame (afterFrame x))) = K.all fun b => b := by
    refine allF_decode hK fun p bv hp => ?_
    rw [trueRaw, bool_eq_of_decode hp]
    cases bv <;> rfl
  have e5 : frameCountEq (firstFrame w) (afterFrame (afterFrame (afterFrame x))) =
      decide (K.length = b) := by
    rw [frameCountEq_decode hK, Option.some.inj hb]
  have e6 : frameLt (firstFrame w) (firstFrame (afterFrame w)) = decide (b < A.length) := by
    rw [frameLt_decode hA, Option.some.inj hb]
  have e7 : allF entryRaw (delimit (firstFrame (afterFrame x)) ++ firstFrame x)
      (firstFrame (afterFrame w)) =
      A.all fun e => decide (e.1 < gens.length) && decide (e.2.length = n) := by
    refine allF_decode hA fun p e hp => ?_
    obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
    rw [entryRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode hgens,
      frameCountEq_decode hp₂, Option.some.inj hp₁, Option.some.inj hn]
  have e8 := permRaw_eq hn hZ
  have e9 : allF fixRaw (afterFrame (afterFrame w)) (afterFrame (afterFrame w)) =
      Z.all fun v => decide (Z.getD v 0 = v) := by
    refine allF_decode hZ fun p v hp => ?_
    rw [fixRaw, Option.some.inj (decode_at (d := 0) rfl hZ p), Option.some.inj hp]
  have e10 : all2 stepRaw (firstFrame (afterFrame x)) (firstFrame (afterFrame w))
      (afterFrame (withLastRaw (firstFrame (afterFrame w)) (afterFrame (afterFrame w)))) =
      (decide (A.length = Lt.length) && (A.zip Lt).all fun p => stepOk gens p.1 p.2.2) :=
    all2_decode (Q := fun a b => stepOk gens a b.2) hA hLt
      fun a' b' av bv ha hb => stepRaw_eq hgens ha hb
  have e11 : all2 (fun _ a b => decide (decodeNat a = decodeNat b)) []
      (afterFrame (firstFrame (withLastRaw (firstFrame (afterFrame w))
      (afterFrame (afterFrame w))))) (firstFrame (afterFrame (afterFrame x))) =
      (decide (L₀.2.length = P.length) && (L₀.2.zip P).all fun p => decide (p.1 = p.2)) := by
    refine all2_decode (Q := fun a b => decide (a = b)) hQ₀ hP fun a' b' av bv ha hb => ?_
    rw [Option.some.inj ha, Option.some.inj hb]
  simp only [checkRaw, check, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, hLeq, List.tail_cons,
    List.headD_cons]

/-! ### The verifier is polynomial-time -/

private theorem polyPermRaw {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => permRaw (f s) (g s) := by
  have hLt : IsPolyTime fun s => ltRaw (firstFrame s) (afterFrame s) :=
    polyNatLt polyAfterFrame polyFirstFrame
  exact combine Bool.and (combine Bool.and (polyFrameCountEq hf hg)
    (polyNodupRaw true hg)) (polyAllF hLt hf hg)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hnil := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hN := hX.comp hF
  have hG := (hX.comp hA).comp hF
  have hP := ((hX.comp hA).comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hA
  have hB := hW.comp hF
  have hAr := (hW.comp hA).comp hF
  have hZ := (hW.comp hA).comp hA
  have hL : IsPolyTime fun s => withLastRaw (firstFrame (afterFrame (W s)))
      (afterFrame (afterFrame (W s))) :=
    polyAppend hAr ((polyPack hnil hZ).comp polyDelimit)
  have hTrue : IsPolyTime fun s => trueRaw (firstFrame s) (afterFrame s) :=
    polyNatEq hA (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true])
  have hEntry : IsPolyTime fun s => entryRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt (hA.comp hF) (hF.comp hF))
      (polyFrameCountEq (hF.comp hA) (hA.comp hA))
  have hFix : IsPolyTime fun s => fixRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (polyFrameAt hA hF) hA
  have hPoint : IsPolyTime fun s =>
      pointRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or
      (combine Bool.and (polyFrameLt (hA.comp hA) hF)
        (polyNatEq (hA.comp hF) (polyFrameAt (hA.comp hA) hF)))
      (combine Bool.and (polyNotB (polyFrameLt (hA.comp hA) hF))
        (polyNatEq (hA.comp hF) (hA.comp hA)))
  have hStep : IsPolyTime fun s =>
      stepRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAll2 hPoint (polyFrameAt ((hA.comp hF).comp hF) hF) ((hA.comp hF).comp hA)
      ((hA.comp hA).comp hA)
  have hEq : IsPolyTime fun s => (fun (_ a b : List Bool) => decide (decodeNat a = decodeNat b))
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq (hA.comp hF) (hA.comp hA)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyAllF (polyPermRaw hF hA) hN hG) (polyPermRaw hN hP)) (polyFrameLt hnil hK))
      (polyAllF hTrue hnil hK)) (polyFrameCountEq hB hK)) (polyNotB (polyFrameLt hB hAr)))
      (polyAllF hEntry (polyPack hG hN) hAr)) (polyPermRaw hN hZ)) (polyAllF hFix hZ hZ))
      (polyAll2 hStep hG hAr (hL.comp hA))) (polyAll2 hEq hnil ((hL.comp hF).comp hA) hP)

/-! ### Membership in NP -/

/-- **MINIMUM LENGTH GENERATOR SEQUENCE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumLengthGeneratorSequence_mem_NP :
    minimumLengthGeneratorSequenceDec ∈ Cslib.Complexity.NP := by
  classical
  have hinst : PolyDecodable MinimumLengthGeneratorSequenceInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list polyDecodable_bool)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list polyDecodable_nat))) (polyDecodable_list polyDecodable_nat))
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ MinimumLengthGeneratorSequenceFeasible i) (fun x => ?_)
    (check := check) (R := checkRaw) (fun hx hw => checkRaw_eq hx hw) hinst hcert
    (fun hX hW => polyCheckRaw hX hW) (Polynomial.C 40 * (Polynomial.X + 1) ^ 3)
    (fun _ _ h => check_sound h) fun x i hx hP => ?_
  · unfold minimumLengthGeneratorSequenceDec
    cases bitDecode (α := MinimumLengthGeneratorSequenceInstance) x <;> simp
  · obtain ⟨w, hwl, hj, hc⟩ := check_complete hP.1 hP.2
    exact ⟨_, hc, by simpa using length_certificate_le hx hP.1.1 hP.1.2.1 hwl hj⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumLengthGeneratorSequence
