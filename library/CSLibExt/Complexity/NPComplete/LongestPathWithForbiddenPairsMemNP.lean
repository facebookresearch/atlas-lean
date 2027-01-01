/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LongestPathWithForbiddenPairsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# LONGEST PATH WITH FORBIDDEN PAIRS belongs to NP

A certificate is a list `p` of vertices: the path. The check `check i p` asks that the instance
`(n, E, C, K)` is well formed, that `p` has more than `K` entries, that its entries are distinct
and below `n`, that every two consecutive entries are joined by an edge of `E`, and that no pair
of `C` has two different entries that both occur in `p`.

* `check_iff`: the check passes exactly on a well-formed instance and a list that witnesses its
  feasibility.
* `length_encode_path_le`: a list of at least two distinct entries below `n` in which consecutive
  entries are joined by an edge of `E` has an encoding of at most `4 (|x| + 1)²` bits when `x`
  decodes to the instance `(n, E, C, K)`.
* `checkPoly`: polynomial-time tests on decoded lists check distinctness by value and read
  consecutive entries of `p` in lockstep with the list `p.tail ++ [n]`.
* `longestPathWithForbiddenPairs_mem_NP`: LONGEST PATH WITH FORBIDDEN PAIRS belongs to NP.

The certificate type follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LongestPathWithForbiddenPairs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.DecodedInputTests

/-! ### The check on decoded instances -/

/-- The certificate: the vertices of a path, in order. -/
private abbrev Certificate := List ℕ

/-- `edgeIn E u v`: `(u, v)` or `(v, u)` is an entry of the edge list `E`. -/
private def edgeIn (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

/-- `edgeOk n E e`: the edge `e` has endpoints below `n`, distinct endpoints, and a reversal that
is not an entry of `E`. -/
private def edgeOk (n : ℕ) (E : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
    !E.any fun f => decide (f.1 = e.2) && decide (f.2 = e.1)

/-- `pairOk n c`: both entries of the pair `c` are below `n`. -/
private def pairOk (n : ℕ) (c : ℕ × ℕ) : Bool :=
  decide (c.1 < n) && decide (c.2 < n)

/-- `avoids p c`: the pair `c` has equal entries, or one of its entries is not an entry of `p`. -/
private def avoids (p : Certificate) (c : ℕ × ℕ) : Bool :=
  decide (c.1 = c.2) || !(p.contains c.1 && p.contains c.2)

-- The lists `p` and `p.tail ++ [n]` have the same length exactly when `p` is nonempty. The last
-- entry of `p` is paired with the vertex count `n`, which is no vertex, and such a pair passes.
/-- `chainOk n E p`: the lists `p` and `p.tail ++ [n]` have the same length, and for each position
the entry `u` of `p` and the entry `v` of `p.tail ++ [n]` there satisfy `edgeIn E u v` or
`v = n`. -/
private def chainOk (n : ℕ) (E : List (ℕ × ℕ)) (p : Certificate) : Bool :=
  decide (p.length = (p.tail ++ [n]).length) &&
    (p.zip (p.tail ++ [n])).all fun q => edgeIn E q.1 q.2 || decide (q.2 = n)

/-- The check of a certificate `p` against a decoded instance `(n, E, C, K)`. -/
private def check (i : LongestPathWithForbiddenPairsInstance) (p : Certificate) : Bool :=
  decide i.2.1.Nodup && i.2.1.all (edgeOk i.1 i.2.1) && i.2.2.1.all (pairOk i.1) &&
    decide (0 < i.2.2.2) && decide (i.2.2.2 < p.length) && decide p.Nodup &&
    p.all (fun v => decide (v < i.1)) && chainOk i.1 i.2.1 p && i.2.2.1.all (avoids p)

-- Evaluate the same check on raw examples, rejecting either failed decode.
private def checkRaw (i : LongestPathWithForbiddenPairsInstance) (w : List Bool) : Bool :=
  (bitDecode w).any (check i)

private def verify (c : LongestPathWithForbiddenPairsInstance → List Bool → Bool)
    (q : List Bool × List Bool) : Bool :=
  (bitDecode q.1).any fun i => c i q.2

private theorem edgeIn_iff (E : List (ℕ × ℕ)) (u v : ℕ) :
    edgeIn E u v = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp only [edgeIn, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e₁, e₂⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h | h)
    · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩

private theorem edgeOk_iff (n : ℕ) (E : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    edgeOk n E e = true ↔ e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := by
  simp only [edgeOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.any_eq_false, not_and, and_assoc]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁, h₂, h₃, fun h => h₄ _ h rfl rfl⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁, h₂, h₃, fun f hf hf₁ hf₂ => h₄ (by rw [← hf₁, ← hf₂]; exact hf)⟩

private theorem avoids_iff (p : Certificate) (c : ℕ × ℕ) :
    avoids p c = true ↔ (c.1 ∈ p → c.2 ∈ p → c.1 = c.2) := by
  rw [avoids, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    ← Bool.not_eq_true, ← Bool.not_eq_true, List.contains_iff_mem, List.contains_iff_mem]
  tauto

/-- Pairing each entry of a list `l` with the entry after it, and the last entry with a value `s`
that is not an entry of `l`: the pairs whose second component is not `s` all satisfy `R` exactly
when consecutive entries of `l` satisfy `R`. -/
private theorem forall_zip_tail_iff {X : Type} (R : X → X → Prop) {s : X} :
    ∀ {l : List X}, s ∉ l →
      ((∀ q ∈ l.zip (l.tail ++ [s]), R q.1 q.2 ∨ q.2 = s) ↔ l.IsChain R)
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, hs => by
    have hb : b ≠ s := fun h => hs (h ▸ by simp)
    have ih := forall_zip_tail_iff R (l := b :: t) (fun h => hs (List.mem_cons_of_mem a h))
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.mem_cons,
      forall_eq_or_imp, List.isChain_cons_cons] at ih ⊢
    rw [← ih, or_iff_left hb]

/-- For a nonempty list `p` of numbers below `n`, `chainOk n E p` holds exactly when consecutive
entries of `p` are joined by an edge of `E`. -/
private theorem chainOk_iff {n : ℕ} {E : List (ℕ × ℕ)} {p : Certificate}
    (hp : ∀ v ∈ p, v < n) (hne : p ≠ []) :
    chainOk n E p = true ↔ p.IsChain fun u v => (u, v) ∈ E ∨ (v, u) ∈ E := by
  have hs : n ∉ p := fun h => Nat.lt_irrefl n (hp n h)
  have hlen : p.length = (p.tail ++ [n]).length := by
    cases p with
    | nil => exact absurd rfl hne
    | cons a t => simp
  simp only [chainOk, hlen, decide_true, Bool.true_and, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, edgeIn_iff]
  exact forall_zip_tail_iff (fun u v => (u, v) ∈ E ∨ (v, u) ∈ E) hs

/-- **The check.** The check passes exactly on a well-formed instance `(n, E, C, K)` and a list
`p` that witnesses its feasibility: `p` has at least `K + 1` entries, distinct and below `n`,
consecutive entries are joined by an edge of `E`, and a pair of `C` whose entries both occur in
`p` has equal entries. -/
private theorem check_iff {i : LongestPathWithForbiddenPairsInstance} {p : Certificate} :
    check i p = true ↔ WellFormed i ∧ i.2.2.2 + 1 ≤ p.length ∧ p.Nodup ∧ (∀ v ∈ p, v < i.1) ∧
      p.IsChain (fun u v => (u, v) ∈ i.2.1 ∨ (v, u) ∈ i.2.1) ∧
        ∀ c ∈ i.2.2.1, c.1 ∈ p → c.2 ∈ p → c.1 = c.2 := by
  obtain ⟨n, E, C, K⟩ := i
  simp only [check, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    edgeOk_iff, pairOk, avoids_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hnd, hE⟩, hC⟩, hK⟩, hKp⟩, hpnd⟩, hlt⟩, hch⟩, hav⟩
    have hne : p ≠ [] := by rintro rfl; simp at hKp
    exact ⟨⟨hnd, hE, hC, hK⟩, by omega, hpnd, hlt, (chainOk_iff hlt hne).mp hch, hav⟩
  · rintro ⟨⟨hnd, hE, hC, hK⟩, hKp, hpnd, hlt, hch, hav⟩
    have hne : p ≠ [] := by rintro rfl; simp at hKp
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hnd, hE⟩, hC⟩, hK⟩, by omega⟩, hpnd⟩, hlt⟩, (chainOk_iff hlt hne).mpr hch⟩,
      hav⟩

/-! ### The certificate is short -/

/-- A list with at least two entries in which consecutive entries are joined by an edge of `E`
has all its entries among the endpoints of the edges of `E`. -/
private theorem mem_ends_of_isChain {E : List (ℕ × ℕ)} :
    ∀ {p : List ℕ}, p.IsChain (fun u v => (u, v) ∈ E ∨ (v, u) ∈ E) → 2 ≤ p.length →
      ∀ v ∈ p, v ∈ E.flatMap fun e => [e.1, e.2]
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: t, hc, _ => by
    rw [List.isChain_cons_cons] at hc
    have hab : a ∈ E.flatMap (fun e => [e.1, e.2]) ∧ b ∈ E.flatMap (fun e => [e.1, e.2]) := by
      rcases hc.1 with h | h
      · exact ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩
      · exact ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hab.1
    · cases t with
      | nil =>
        rw [List.mem_singleton] at hv
        exact hv ▸ hab.2
      | cons c t => exact mem_ends_of_isChain hc.2 (by simp) v hv

/-- **The certificate is short.** Let the bit string `x` decode to an instance `(n, E, C, K)`. A
list `p` of distinct entries below `n`, with at least two entries, in which consecutive entries
are joined by an edge of `E`, has an encoding of at most `4 (|x| + 1)²` bits. -/
private theorem length_encode_path_le {x : List Bool} {i : LongestPathWithForbiddenPairsInstance}
    (hx : bitDecode x = some i) {p : Certificate} (hnd : p.Nodup) (hlt : ∀ v ∈ p, v < i.1)
    (hc : p.IsChain fun u v => (u, v) ∈ i.2.1 ∨ (v, u) ∈ i.2.1) (h2 : 2 ≤ p.length) :
    (bitEncode p).length ≤ 4 * (x.length + 1) ^ 2 := by
  -- The hypothesis `h2` holds for a list that witnesses the feasibility of a well-formed instance:
  -- it has at least `K + 1 ≥ 2` entries, since `0 < K`.
  obtain ⟨n, E, C, K⟩ := i
  have hE : E.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  obtain ⟨Np, r, rfl, hNp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have en : decodeNat Np = n := Option.some.inj hNp
  dsimp only at hlt hc
  -- Every entry is among the endpoints of the edges of `E`, so there are at most `2 |E|` entries.
  have hcount : p.length ≤ 2 * E.length := by
    have hsub : p ⊆ E.flatMap fun e => [e.1, e.2] := fun v hv => mem_ends_of_isChain hc h2 v hv
    simpa [List.length_flatMap, mul_comm] using (hnd.subperm hsub).length_le
  have hsize : ∀ v ∈ p, v.size ≤ Np.length + 1 := by
    intro v hv
    have := MinimumEquivalentDigraph.size_decodeNat_le Np
    rw [en] at this
    exact (Nat.size_le_size (hlt v hv).le).trans this
  have hl := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le p _ hsize
  simp only [List.length_append, length_delimit] at hE ⊢
  have h₁ : p.length * (2 * (Np.length + 1) + 1) ≤
      (2 * (2 * Np.length + 1 + r.length)) * (2 * (2 * Np.length + 1 + r.length) + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-! ### Polynomial-time tests on decoded inputs -/

private theorem checksChain {α : Type} [BitstringEncoding α] {n : α → ℕ}
    {E : α → List (ℕ × ℕ)} {p : α → Certificate} (hn : Reads n) (hE : Reads E) (hp : Reads p) :
    Checks (fun x => chainOk (n x) (E x) (p x) = true) := by
  have hshift : Reads (fun x => (p x).tail ++ [n x]) := by
    obtain ⟨_, hP, eP⟩ := hp
    obtain ⟨_, hN, eN⟩ := hn
    exact ⟨_, StreamScan.polyAppend (hP.comp polyAfterFrame) (hN.comp StreamScan.polyDelimit),
      fun h => MaximumLeafSpanningTree.decode_shift (eP h) (eN h)⟩
  have huv := (Reads.self (α := α × ℕ × ℕ)).snd
  have hzip := BusRouting.Reads.zip hp hshift
    (p := fun x u v => ((u, v) ∈ E x ∨ (v, u) ∈ E x) ∨ v = n x)
    (((Checks.edge hE.lift huv.fst huv.snd).or (Checks.edge hE.lift huv.snd huv.fst)).or
      (Checks.eq huv.snd hn.lift))
  simpa only [chainOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    edgeIn_iff, List.forall₂_iff_zip, Prod.forall] using! hzip

private theorem checkPoly : Checks (fun z : LongestPathWithForbiddenPairsInstance × Certificate =>
    check z.1 z.2 = true) := by
  have h : Reads (fun z : LongestPathWithForbiddenPairsInstance × Certificate => z) := Reads.self
  have hn := h.fst.fst
  have hE := h.fst.snd.fst
  have hC := h.fst.snd.snd.fst
  have hK := h.fst.snd.snd.snd
  have hp := h.snd
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, edgeOk_iff, pairOk,
    avoids_iff, and_assoc]
  apply Checks.and
  · obtain ⟨_, hF, eF⟩ := hE
    obtain ⟨_, ht, et⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
    exact ⟨_, hF.comp ht, fun h => et _ _ (eF h)⟩
  apply Checks.and
  · apply Checks.all hE
    apply Checks.and (Checks.lt Reads.self.snd.fst hn.lift)
    apply Checks.and (Checks.lt Reads.self.snd.snd hn.lift)
    exact (Checks.eq Reads.self.snd.fst Reads.self.snd.snd).not.and
      (Checks.edge hE.lift Reads.self.snd.snd Reads.self.snd.fst).not
  apply Checks.and
  · apply Checks.all hC
    exact (Checks.lt Reads.self.snd.fst hn.lift).and (Checks.lt Reads.self.snd.snd hn.lift)
  apply Checks.and (Checks.lt (Reads.const 0) hK)
  apply Checks.and
  · simpa only [not_le] using (Checks.lengthLe hp hK).not
  apply Checks.and
  · obtain ⟨_, hP, eP⟩ := hp
    exact ⟨_, BanksWinner.polyNodupNat hP, fun h => by simp [eP h]⟩
  apply Checks.and (Checks.all hp (Checks.lt Reads.self.snd hn.lift))
  apply Checks.and (checksChain hn hE hp)
  apply Checks.all hC
  exact (Checks.mem Reads.self.snd.fst hp.lift).imp ((Checks.mem Reads.self.snd.snd hp.lift).imp
    (Checks.eq Reads.self.snd.fst Reads.self.snd.snd))

/-! ### Membership in NP -/

/-- **LONGEST PATH WITH FORBIDDEN PAIRS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem longestPathWithForbiddenPairs_mem_NP :
    longestPathWithForbiddenPairsDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hE := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable LongestPathWithForbiddenPairsInstance :=
    polyDecodable_prod hn (polyDecodable_prod hE (polyDecodable_prod hE hn))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ LongestPathWithForbiddenPairsFeasible i)
    (check := fun i p => check i p = true) hi (polyDecodable_list hn)
    (Polynomial.C 4 * (Polynomial.X + 1) ^ 2) (fun x => ?_) checkPoly
    (fun i p h => ?_) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := LongestPathWithForbiddenPairsInstance) x <;>
      simp [longestPathWithForbiddenPairsDec, hx]
  · obtain ⟨hw, hp⟩ := check_iff.mp h
    exact ⟨hw, p, hp⟩
  · obtain ⟨hw, p, hlen, hnd, hlt, hc, hf⟩ := h
    have h2 : 2 ≤ p.length := by
      have := hw.2.2.2
      omega
    exact ⟨p, check_iff.mpr ⟨hw, hlen, hnd, hlt, hc, hf⟩,
      by simpa using length_encode_path_le hx hnd hlt hc h2⟩

end MetaMathlibExt.Complexity.NPComplete.LongestPathWithForbiddenPairs
