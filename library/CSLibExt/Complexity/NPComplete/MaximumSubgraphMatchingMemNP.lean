/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM SUBGRAPH MATCHING belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT50] MAXIMUM
SUBGRAPH MATCHING (attributed there to Garey and Johnson, unpublished;
transformation from CLIQUE).
-/
module

public import CSLibExt.Complexity.NPComplete.MaximumSubgraphMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MAXIMUM SUBGRAPH MATCHING belongs to NP

The vertex counts `n₁`, `n₂` and the bound `K` are written in binary, so a relation with at least
`K` pairs can be exponentially longer than the input: with no arcs and `K = n₁ n₂`, the only such
relation is `V₁ × V₂`. A certificate therefore describes a relation `S ∪ X₁ × X₂`, where `S` is a
list of pairs and `X₁` and `X₂` are the vertices of `G` and `H` outside lists `M₁` and `M₂`.

The certificate is `(M₁, M₂, S)`. The check `check i c` asks that the instance is
well formed and that
* every arc of `G` has an endpoint in `M₁` and every arc of `H` has an endpoint in `M₂`, so that no
  arc joins two vertices of `X₁` or two vertices of `X₂`;
* `S` has no repeated pair, and each pair `(u, u')` of `S` has `u < n₁`, `u' < n₂`, `u ∈ M₁` or
  `u' ∈ M₂` (so `S` and `X₁ × X₂` are disjoint), every arc of `G` from or into `u` has its other
  endpoint in `M₁`, every arc of `H` from or into `u'` has its other endpoint in `M₂`, and for each
  pair `(v, v')` of `S`, `(u, v)` is an arc of `G` exactly when `(u', v')` is an arc of `H`;
* `K ≤ |S| + (n₁ - |M₁|) (n₂ - |M₂|)`, with subtraction truncated at zero.

* `check_sound`: on a passing certificate, `X₁` has at least `n₁ - |M₁|` vertices and `X₂` at
  least `n₂ - |M₂|`, even if `M₁` or `M₂` repeats labels or lists out-of-range labels. Hence the
  disjoint union `S ∪ X₁ × X₂` has at least `K` pairs. It satisfies the condition of the
  problem: on two pairs of `S` by the check, and on any other two pairs `p`, `q` because neither
  `(p.1, q.1)` is an arc of `G` nor `(p.2, q.2)` an arc of `H`.
* `check_complete`: for a well-formed instance and a relation `R` with at least `K` pairs that
  satisfies the condition, let `X₁` be the vertices of `G` on no arc or paired in `R` with a vertex
  of `H` on no arc, `X₂` likewise, `S = R \ X₁ × X₂`, and `M₁`, `M₂` the vertices outside `X₁`,
  `X₂`. Then `R` is contained in `S ∪ X₁ × X₂`, and the certificate passes. Its three lists
  have no repeated entries and use only vertices on arcs. For an instance whose canonical
  encoding has length `L`, they take at most `2 (L + 1)³` bits (`length_certificate_le`).
* `maximumSubgraphMatching_mem_NP`: `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`
  handles decoding and canonicalization. The check uses polynomial-time list operations and
  binary arithmetic on the decoded data.
-/

-- Credits for the former raw verifier, grouped by the shared operations that replace its helpers.
-- The private names in these credits refer to the source module.
--
-- Pair membership (`PolyRaw.decide_mem`):
-- Copy of the private `pairEqRaw` of `ConjunctiveBooleanQueryMemNP.lean`.
--
-- Encoding lengths (`PolyRaw.length_encode_mem_le`, `PolyRaw.length_encode_list_le`):
-- Copy of the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
-- Copy of the private `length_encode_pairs_le` of `ConjunctiveBooleanQueryMemNP.lean`.
--
-- Verification and decoding (`mem_NP_of_polyRaw`):
-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`, with the raw check
-- `R` as a parameter.
-- Adapted from the private `verify_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
-- Adapted from the private `verify_of_decode_none_left` of `ConjunctiveBooleanQueryMemNP.lean`.
-- Adapted from the private `verify_of_decode_none_right` of `ConjunctiveBooleanQueryMemNP.lean`.
-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumSubgraphMatching

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The certificate `(M₁, M₂, S)`: two lists of vertex labels and a list of pairs of labels. -/
private abbrev Certificate := List ℕ × List ℕ × List (ℕ × ℕ)

/-! ### The check on decoded instances -/

/-- An arc `e` with distinct endpoints below `n`, at least one of them in `M`. -/
private def arcOk (n : ℕ) (M : List ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
    (M.contains e.1 || M.contains e.2)

/-- Every arc of `A` from `v` ends in `M`, and every arc of `A` into `v` starts in `M`. -/
private def sepOk (A : List (ℕ × ℕ)) (M : List ℕ) (v : ℕ) : Bool :=
  A.all fun e => (!decide (e.1 = v) || M.contains e.2) && (!decide (e.2 = v) || M.contains e.1)

/-- The conditions on a pair `p = (u, u')` of the list `S` of a certificate for the instance
`i = (n₁, A₁, n₂, A₂, K)`: `u < n₁` and `u' < n₂`; `u ∈ M₁` or `u' ∈ M₂`; `sepOk A₁ M₁ u` and
`sepOk A₂ M₂ u'`; and for each pair `(v, v')` of `S`, `(u, v) ∈ A₁` exactly when `(u', v') ∈ A₂`. -/
private def pairOk (i : MaximumSubgraphMatchingInstance) (M₁ M₂ : List ℕ) (S : List (ℕ × ℕ))
    (p : ℕ × ℕ) : Bool :=
  decide (p.1 < i.1) && decide (p.2 < i.2.2.1) && (M₁.contains p.1 || M₂.contains p.2) &&
    sepOk i.2.1 M₁ p.1 && sepOk i.2.2.2.1 M₂ p.2 &&
    S.all fun q => i.2.1.contains (p.1, q.1) == i.2.2.2.1.contains (p.2, q.2)

/-- The check of a certificate `(M₁, M₂, S)` against a decoded instance `i = (n₁, A₁, n₂, A₂, K)`:
`A₁` and `A₂` have no repeated arc, the arcs of `A₁` pass `arcOk n₁ M₁` and those of `A₂` pass
`arcOk n₂ M₂`, `0 < K`, `S` has no repeated pair and its pairs pass `pairOk i M₁ M₂ S`, and
`K ≤ |S| + (n₁ - |M₁|) (n₂ - |M₂|)` with truncated subtraction. -/
private def check (i : MaximumSubgraphMatchingInstance) (c : Certificate) : Bool :=
  decide i.2.1.Nodup && i.2.1.all (arcOk i.1 c.1) && decide i.2.2.2.1.Nodup &&
    i.2.2.2.1.all (arcOk i.2.2.1 c.2.1) && decide (0 < i.2.2.2.2) && decide c.2.2.Nodup &&
    c.2.2.all (pairOk i c.1 c.2.1 c.2.2) &&
    decide (i.2.2.2.2 ≤ c.2.2.length + (i.1 - c.1.length) * (i.2.2.1 - c.2.1.length))

/-! ### Soundness and completeness of the check -/

private theorem arcOk_iff {n : ℕ} {M : List ℕ} {e : ℕ × ℕ} :
    arcOk n M e = true ↔ e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.1 ∈ M ∨ e.2 ∈ M) := by
  simp [arcOk, and_assoc]

private theorem sepOk_iff {A : List (ℕ × ℕ)} {M : List ℕ} {v : ℕ} :
    sepOk A M v = true ↔ ∀ e ∈ A, (e.1 = v → e.2 ∈ M) ∧ (e.2 = v → e.1 ∈ M) := by
  simp [sepOk, imp_iff_not_or]

private theorem contains_eq_contains_iff {A B : List (ℕ × ℕ)} {a b : ℕ × ℕ} :
    A.contains a = B.contains b ↔ (a ∈ A ↔ b ∈ B) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]

private theorem pairOk_iff {i : MaximumSubgraphMatchingInstance} {M₁ M₂ : List ℕ}
    {S : List (ℕ × ℕ)} {p : ℕ × ℕ} :
    pairOk i M₁ M₂ S p = true ↔ p.1 < i.1 ∧ p.2 < i.2.2.1 ∧ (p.1 ∈ M₁ ∨ p.2 ∈ M₂) ∧
      (∀ e ∈ i.2.1, (e.1 = p.1 → e.2 ∈ M₁) ∧ (e.2 = p.1 → e.1 ∈ M₁)) ∧
      (∀ e ∈ i.2.2.2.1, (e.1 = p.2 → e.2 ∈ M₂) ∧ (e.2 = p.2 → e.1 ∈ M₂)) ∧
      ∀ q ∈ S, ((p.1, q.1) ∈ i.2.1 ↔ (p.2, q.2) ∈ i.2.2.2.1) := by
  simp only [pairOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.contains_iff_mem, sepOk_iff, List.all_eq_true, beq_iff_eq, contains_eq_contains_iff,
    and_assoc]

/-- At most `|M|` vertices of `Fin n` have their value in `M`. -/
private theorem card_filter_mem_le (n : ℕ) (M : List ℕ) :
    (Finset.univ.filter fun v : Fin n => (v : ℕ) ∈ M).card ≤ M.length := by
  classical
  calc (Finset.univ.filter fun v : Fin n => (v : ℕ) ∈ M).card
      = ((Finset.univ.filter fun v : Fin n => (v : ℕ) ∈ M).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ M.toFinset.card := Finset.card_le_card fun x hx => by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact List.mem_toFinset.mpr ha
    _ ≤ M.length := List.toFinset_card_le M

/-- At least `n - |M|` vertices of `Fin n` have their value outside `M`. -/
private theorem le_card_filter_not_mem (n : ℕ) (M : List ℕ) :
    n - M.length ≤ (Finset.univ.filter fun v : Fin n => (v : ℕ) ∉ M).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun v : Fin n => (v : ℕ) ∈ M)
  have h2 := card_filter_mem_le n M
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The pairs of `Fin n₁ × Fin n₂` whose values are in a list `S` without repetition and with
entries in range are as many as the entries of `S`. -/
private theorem card_filter_pairs {n₁ n₂ : ℕ} {S : List (ℕ × ℕ)} (hS : S.Nodup)
    (hr : ∀ p ∈ S, p.1 < n₁ ∧ p.2 < n₂) :
    (Finset.univ.filter fun p : Fin n₁ × Fin n₂ => ((p.1 : ℕ), (p.2 : ℕ)) ∈ S).card =
      S.length := by
  classical
  rw [← List.toFinset_card_of_nodup hS]
  have hf : Function.Injective fun p : Fin n₁ × Fin n₂ => ((p.1 : ℕ), (p.2 : ℕ)) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  rw [← Finset.card_image_of_injective _ hf]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨p, hp, he⟩
    rw [← he]
    exact hp
  · intro h
    obtain ⟨ha, hb⟩ := hr _ h
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), h, rfl⟩

/-- **Soundness.** A passing certificate gives a well-formed instance with a relation of at
least `K` pairs that satisfies the condition of the problem: the pairs of `S` together with all
pairs of vertices outside `M₁` and `M₂`. -/
private theorem check_sound {i : MaximumSubgraphMatchingInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MaximumSubgraphMatchingFeasible i := by
  classical
  obtain ⟨n₁, A₁, n₂, A₂, K⟩ := i
  obtain ⟨M₁, M₂, S⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, arcOk_iff, pairOk_iff,
    and_assoc] at h
  obtain ⟨hA₁, harc₁, hA₂, harc₂, hK, hS, hpair, hsize⟩ := h
  refine ⟨⟨⟨hA₁, fun e he => ⟨(harc₁ e he).1, (harc₁ e he).2.1, (harc₁ e he).2.2.1⟩⟩,
    ⟨hA₂, fun e he => ⟨(harc₂ e he).1, (harc₂ e he).2.1, (harc₂ e he).2.2.1⟩⟩, hK⟩, ?_⟩
  let X₁ : Finset (Fin n₁) := Finset.univ.filter fun v => (v : ℕ) ∉ M₁
  let X₂ : Finset (Fin n₂) := Finset.univ.filter fun v => (v : ℕ) ∉ M₂
  let SF : Finset (Fin n₁ × Fin n₂) :=
    Finset.univ.filter fun p => ((p.1 : ℕ), (p.2 : ℕ)) ∈ S
  have hdisj : Disjoint SF (X₁ ×ˢ X₂) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [SF, X₁, X₂, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product] at hp hp'
    rcases (hpair _ hp).2.2.1 with h | h
    · exact hp'.1 h
    · exact hp'.2 h
  refine ⟨SF ∪ X₁ ×ˢ X₂, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_product,
      card_filter_pairs hS fun p hp => ⟨(hpair p hp).1, (hpair p hp).2.1⟩]
    have h1 : n₁ - M₁.length ≤ X₁.card := le_card_filter_not_mem n₁ M₁
    have h2 : n₂ - M₂.length ≤ X₂.card := le_card_filter_not_mem n₂ M₂
    exact hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul h1 h2) _)
  · intro p hp q hq
    change ((p.1 : ℕ), (q.1 : ℕ)) ∈ A₁ ↔ ((p.2 : ℕ), (q.2 : ℕ)) ∈ A₂
    simp only [SF, X₁, X₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product] at hp hq
    rcases hp with hp | ⟨hp₁, hp₂⟩ <;> rcases hq with hq | ⟨hq₁, hq₂⟩
    · exact (hpair _ hp).2.2.2.2.2 _ hq
    · exact iff_of_false (fun h => hq₁ (((hpair _ hp).2.2.2.1 _ h).1 rfl))
        (fun h => hq₂ (((hpair _ hp).2.2.2.2.1 _ h).1 rfl))
    · exact iff_of_false (fun h => hp₁ (((hpair _ hq).2.2.2.1 _ h).2 rfl))
        (fun h => hp₂ (((hpair _ hq).2.2.2.2.1 _ h).2 rfl))
    · exact iff_of_false (fun h => ((harc₁ _ h).2.2.2).elim hp₁ hq₁)
        (fun h => ((harc₂ _ h).2.2.2).elim hp₂ hq₂)

/-- **Completeness.** A well-formed instance with a relation of at least `K` pairs that satisfies
the condition of the problem passes a certificate whose lists `M₁`, `M₂` and `S` have no repeated
entry and use only vertices on arcs. -/
private theorem check_complete {i : MaximumSubgraphMatchingInstance} (hw : WellFormed i)
    (hf : MaximumSubgraphMatchingFeasible i) :
    ∃ c : Certificate, check i c = true ∧
      (c.1.Nodup ∧ ∀ v ∈ c.1, ∃ e ∈ i.2.1, e.1 = v ∨ e.2 = v) ∧
      (c.2.1.Nodup ∧ ∀ v ∈ c.2.1, ∃ e ∈ i.2.2.2.1, e.1 = v ∨ e.2 = v) ∧
      (c.2.2.Nodup ∧ ∀ p ∈ c.2.2,
        (∃ e ∈ i.2.1, e.1 = p.1 ∨ e.2 = p.1) ∧ ∃ e ∈ i.2.2.2.1, e.1 = p.2 ∨ e.2 = p.2) := by
  classical
  obtain ⟨n₁, A₁, n₂, A₂, K⟩ := i
  obtain ⟨⟨hA₁, harc₁⟩, ⟨hA₂, harc₂⟩, hK⟩ := hw
  obtain ⟨R, hRK, hR⟩ := hf
  have hR' : ∀ p ∈ R, ∀ q ∈ R,
      (((p.1 : ℕ), (q.1 : ℕ)) ∈ A₁ ↔ ((p.2 : ℕ), (q.2 : ℕ)) ∈ A₂) := hR
  dsimp only at harc₁ harc₂ hK hRK
  -- `I₁ v`: no arc of `G` has the endpoint `v`; `I₂ v` likewise for `H`.
  let I₁ : ℕ → Prop := fun v => ∀ e ∈ A₁, e.1 ≠ v ∧ e.2 ≠ v
  let I₂ : ℕ → Prop := fun v => ∀ e ∈ A₂, e.1 ≠ v ∧ e.2 ≠ v
  let X₁ : Finset (Fin n₁) :=
    Finset.univ.filter fun u => I₁ u ∨ ∃ w : Fin n₂, I₂ w ∧ (u, w) ∈ R
  let X₂ : Finset (Fin n₂) :=
    Finset.univ.filter fun u => I₂ u ∨ ∃ w : Fin n₁, I₁ w ∧ (w, u) ∈ R
  let M₁ : List ℕ := (Finset.univ.filter fun u => u ∉ X₁).toList.map Fin.val
  let M₂ : List ℕ := (Finset.univ.filter fun u => u ∉ X₂).toList.map Fin.val
  let S : List (ℕ × ℕ) := (R \ X₁ ×ˢ X₂).toList.map fun p => ((p.1 : ℕ), (p.2 : ℕ))
  have hmem₁ : ∀ u : Fin n₁, (u : ℕ) ∈ M₁ ↔ u ∉ X₁ := by
    intro u
    simp only [M₁, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨v, hv, he⟩ => (Fin.ext he : v = u) ▸ hv, fun h => ⟨u, h, rfl⟩⟩
  have hmem₂ : ∀ u : Fin n₂, (u : ℕ) ∈ M₂ ↔ u ∉ X₂ := by
    intro u
    simp only [M₂, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨v, hv, he⟩ => (Fin.ext he : v = u) ▸ hv, fun h => ⟨u, h, rfl⟩⟩
  have hX₁ : ∀ u : Fin n₁, u ∈ X₁ ↔ I₁ u ∨ ∃ w : Fin n₂, I₂ w ∧ (u, w) ∈ R := by
    intro u
    simp [X₁]
  have hX₂ : ∀ u : Fin n₂, u ∈ X₂ ↔ I₂ u ∨ ∃ w : Fin n₁, I₁ w ∧ (w, u) ∈ R := by
    intro u
    simp [X₂]
  -- An endpoint of an arc of `G` in `X₁` is paired in `R` with an isolated vertex of `H`.
  have hpart₁ : ∀ e ∈ A₁, ∀ u : Fin n₁, ((u : ℕ) = e.1 ∨ (u : ℕ) = e.2) → u ∈ X₁ →
      ∃ w : Fin n₂, I₂ w ∧ (u, w) ∈ R := by
    intro e he u hu hX
    rcases (hX₁ u).1 hX with hI | hw
    · rcases hu with hu | hu
      · exact absurd hu.symm (hI e he).1
      · exact absurd hu.symm (hI e he).2
    · exact hw
  have hpart₂ : ∀ e ∈ A₂, ∀ u : Fin n₂, ((u : ℕ) = e.1 ∨ (u : ℕ) = e.2) → u ∈ X₂ →
      ∃ w : Fin n₁, I₁ w ∧ (w, u) ∈ R := by
    intro e he u hu hX
    rcases (hX₂ u).1 hX with hI | hw
    · rcases hu with hu | hu
      · exact absurd hu.symm (hI e he).1
      · exact absurd hu.symm (hI e he).2
    · exact hw
  have hnot₂ : ∀ w : Fin n₂, I₂ w → ∀ v : ℕ, (v, (w : ℕ)) ∉ A₂ ∧ ((w : ℕ), v) ∉ A₂ :=
    fun w hw v => ⟨fun h => (hw _ h).2 rfl, fun h => (hw _ h).1 rfl⟩
  have hnot₁ : ∀ w : Fin n₁, I₁ w → ∀ v : ℕ, (v, (w : ℕ)) ∉ A₁ ∧ ((w : ℕ), v) ∉ A₁ :=
    fun w hw v => ⟨fun h => (hw _ h).2 rfl, fun h => (hw _ h).1 rfl⟩
  have hmemS : ∀ p : ℕ × ℕ, p ∈ S ↔ ∃ q ∈ R, q ∉ X₁ ×ˢ X₂ ∧ ((q.1 : ℕ), (q.2 : ℕ)) = p := by
    intro p
    simp only [S, List.mem_map, Finset.mem_toList, Finset.mem_sdiff]
    exact ⟨fun ⟨q, ⟨h₁, h₂⟩, he⟩ => ⟨q, h₁, h₂, he⟩, fun ⟨q, h₁, h₂, he⟩ => ⟨q, ⟨h₁, h₂⟩, he⟩⟩
  have hlen₁ : M₁.length + X₁.card = n₁ := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n₁)))
      (fun u => u ∉ X₁)
    simp only [Finset.card_univ, Fintype.card_fin, not_not, Finset.filter_mem_eq_inter,
      Finset.univ_inter] at h
    simpa [M₁] using h
  have hlen₂ : M₂.length + X₂.card = n₂ := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n₂)))
      (fun u => u ∉ X₂)
    simp only [Finset.card_univ, Fintype.card_fin, not_not, Finset.filter_mem_eq_inter,
      Finset.univ_inter] at h
    simpa [M₂] using h
  have hlenS : S.length = (R \ X₁ ×ˢ X₂).card := by simp [S]
  have hSnd : S.Nodup := by
    refine (Finset.nodup_toList _).map ?_
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hsize : K ≤ S.length + (n₁ - M₁.length) * (n₂ - M₂.length) := by
    rw [show n₁ - M₁.length = X₁.card by omega, show n₂ - M₂.length = X₂.card by omega,
      hlenS, ← Finset.card_product]
    exact hRK.trans Finset.card_le_card_sdiff_add_card
  refine ⟨(M₁, M₂, S), ?_, ?_, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, arcOk_iff, pairOk_iff,
      and_assoc]
    refine ⟨hA₁, fun e he => ⟨(harc₁ e he).1, (harc₁ e he).2.1, (harc₁ e he).2.2, ?_⟩,
      hA₂, fun e he => ⟨(harc₂ e he).1, (harc₂ e he).2.1, (harc₂ e he).2.2, ?_⟩,
      hK, hSnd, ?_, hsize⟩
    · -- An arc of `G` has an endpoint in `M₁`.
      by_contra hne
      push Not at hne
      obtain ⟨hn₁, hn₂⟩ := hne
      have h1 : (⟨e.1, (harc₁ e he).1⟩ : Fin n₁) ∈ X₁ := by
        by_contra h; exact hn₁ ((hmem₁ ⟨e.1, (harc₁ e he).1⟩).2 h)
      have h2 : (⟨e.2, (harc₁ e he).2.1⟩ : Fin n₁) ∈ X₁ := by
        by_contra h; exact hn₂ ((hmem₁ ⟨e.2, (harc₁ e he).2.1⟩).2 h)
      obtain ⟨w, hw, hwR⟩ := hpart₁ e he _ (Or.inl rfl) h1
      obtain ⟨w', -, hw'R⟩ := hpart₁ e he _ (Or.inr rfl) h2
      have := (hR' _ hwR _ hw'R).1 he
      exact (hnot₂ w hw _).2 this
    · -- An arc of `H` has an endpoint in `M₂`.
      by_contra hne
      push Not at hne
      obtain ⟨hn₁, hn₂⟩ := hne
      have h1 : (⟨e.1, (harc₂ e he).1⟩ : Fin n₂) ∈ X₂ := by
        by_contra h; exact hn₁ ((hmem₂ ⟨e.1, (harc₂ e he).1⟩).2 h)
      have h2 : (⟨e.2, (harc₂ e he).2.1⟩ : Fin n₂) ∈ X₂ := by
        by_contra h; exact hn₂ ((hmem₂ ⟨e.2, (harc₂ e he).2.1⟩).2 h)
      obtain ⟨w, hw, hwR⟩ := hpart₂ e he _ (Or.inl rfl) h1
      obtain ⟨w', -, hw'R⟩ := hpart₂ e he _ (Or.inr rfl) h2
      have := (hR' _ hwR _ hw'R).2 he
      exact (hnot₁ w hw _).2 this
    · -- The pairs of `S`.
      intro p hp
      obtain ⟨⟨a, b⟩, hab, hX, rfl⟩ := (hmemS p).1 hp
      simp only [Finset.mem_product, not_and_or] at hX
      dsimp only
      refine ⟨a.2, b.2, ?_, ?_, ?_, ?_⟩
      · rcases hX with h | h
        · exact Or.inl ((hmem₁ a).2 h)
        · exact Or.inr ((hmem₂ b).2 h)
      · intro e he
        refine ⟨fun h1 => ?_, fun h2 => ?_⟩
        · by_contra hn
          have hc : (⟨e.2, (harc₁ e he).2.1⟩ : Fin n₁) ∈ X₁ := by
            by_contra h; exact hn ((hmem₁ ⟨e.2, (harc₁ e he).2.1⟩).2 h)
          obtain ⟨w, hw, hwR⟩ := hpart₁ e he _ (Or.inr rfl) hc
          have := (hR' _ hab _ hwR).1 (by rw [← h1]; exact he)
          exact (hnot₂ w hw _).1 this
        · by_contra hn
          have hc : (⟨e.1, (harc₁ e he).1⟩ : Fin n₁) ∈ X₁ := by
            by_contra h; exact hn ((hmem₁ ⟨e.1, (harc₁ e he).1⟩).2 h)
          obtain ⟨w, hw, hwR⟩ := hpart₁ e he _ (Or.inl rfl) hc
          have := (hR' _ hwR _ hab).1 (by rw [← h2]; exact he)
          exact (hnot₂ w hw _).2 this
      · intro e he
        refine ⟨fun h1 => ?_, fun h2 => ?_⟩
        · by_contra hn
          have hc : (⟨e.2, (harc₂ e he).2.1⟩ : Fin n₂) ∈ X₂ := by
            by_contra h; exact hn ((hmem₂ ⟨e.2, (harc₂ e he).2.1⟩).2 h)
          obtain ⟨w, hw, hwR⟩ := hpart₂ e he _ (Or.inr rfl) hc
          have := (hR' _ hab _ hwR).2 (by rw [← h1]; exact he)
          exact (hnot₁ w hw _).1 this
        · by_contra hn
          have hc : (⟨e.1, (harc₂ e he).1⟩ : Fin n₂) ∈ X₂ := by
            by_contra h; exact hn ((hmem₂ ⟨e.1, (harc₂ e he).1⟩).2 h)
          obtain ⟨w, hw, hwR⟩ := hpart₂ e he _ (Or.inl rfl) hc
          have := (hR' _ hwR _ hab).2 (by rw [← h2]; exact he)
          exact (hnot₁ w hw _).2 this
      · intro q hq
        obtain ⟨⟨c, d⟩, hcd, -, rfl⟩ := (hmemS q).1 hq
        exact hR' _ hab _ hcd
  · -- `M₁`.
    refine ⟨(Finset.nodup_toList _).map Fin.val_injective, fun v hv => ?_⟩
    simp only [M₁, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    have hI : ¬ I₁ u := fun h => hu ((hX₁ u).2 (Or.inl h))
    simp only [I₁, not_forall, not_and_or, not_not] at hI
    obtain ⟨e, he, h⟩ := hI
    exact ⟨e, he, h⟩
  · -- `M₂`.
    refine ⟨(Finset.nodup_toList _).map Fin.val_injective, fun v hv => ?_⟩
    simp only [M₂, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    have hI : ¬ I₂ u := fun h => hu ((hX₂ u).2 (Or.inl h))
    simp only [I₂, not_forall, not_and_or, not_not] at hI
    obtain ⟨e, he, h⟩ := hI
    exact ⟨e, he, h⟩
  · -- `S`.
    refine ⟨hSnd, fun p hp => ?_⟩
    obtain ⟨⟨a, b⟩, hab, hX, rfl⟩ := (hmemS p).1 hp
    simp only [Finset.mem_product, not_and_or] at hX
    have ha : ¬ I₁ a := by
      intro h
      rcases hX with hX | hX
      · exact hX ((hX₁ a).2 (Or.inl h))
      · exact hX ((hX₂ b).2 (Or.inr ⟨a, h, hab⟩))
    have hb : ¬ I₂ b := by
      intro h
      rcases hX with hX | hX
      · exact hX ((hX₁ a).2 (Or.inr ⟨b, h, hab⟩))
      · exact hX ((hX₂ b).2 (Or.inl h))
    simp only [I₁, I₂, not_forall, not_and_or, not_not] at ha hb
    obtain ⟨e, he, h⟩ := ha
    obtain ⟨e', he', h'⟩ := hb
    exact ⟨⟨e, he, h⟩, e', he', h'⟩

/-! ### The certificate is short -/

/-- A list without repeated entries whose entries are endpoints of arcs of `A` has at most `2 |A|`
entries. -/
private theorem length_le_of_endpoints {A : List (ℕ × ℕ)} {M : List ℕ} (hM : M.Nodup)
    (h : ∀ v ∈ M, ∃ e ∈ A, e.1 = v ∨ e.2 = v) : M.length ≤ 2 * A.length := by
  have hsub : M ⊆ A.map Prod.fst ++ A.map Prod.snd := by
    intro v hv
    obtain ⟨e, he, h | h⟩ := h v hv
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, h⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h⟩)
  simpa only [List.length_append, List.length_map, two_mul] using (hM.subperm hsub).length_le

/-- A list of pairs without repeated entries whose components are endpoints of arcs of `A₁` and
`A₂` has at most `4 |A₁| |A₂|` entries. -/
private theorem length_le_of_endpoint_pairs {A₁ A₂ : List (ℕ × ℕ)} {S : List (ℕ × ℕ)}
    (hS : S.Nodup)
    (h : ∀ p ∈ S, (∃ e ∈ A₁, e.1 = p.1 ∨ e.2 = p.1) ∧ ∃ e ∈ A₂, e.1 = p.2 ∨ e.2 = p.2) :
    S.length ≤ (2 * A₁.length) * (2 * A₂.length) := by
  let E₁ := A₁.map Prod.fst ++ A₁.map Prod.snd
  let E₂ := A₂.map Prod.fst ++ A₂.map Prod.snd
  have hsub : S ⊆ E₁ ×ˢ E₂ := by
    rintro ⟨u, v⟩ hp
    obtain ⟨⟨e, he, h₁⟩, e', he', h₂⟩ := h _ hp
    simp only [List.mem_product, E₁, E₂, List.mem_append, List.mem_map]
    exact ⟨h₁.elim (fun h => Or.inl ⟨e, he, h⟩) (fun h => Or.inr ⟨e, he, h⟩),
      h₂.elim (fun h => Or.inl ⟨e', he', h⟩) (fun h => Or.inr ⟨e', he', h⟩)⟩
  simpa only [List.length_product, E₁, E₂, List.length_append, List.length_map, two_mul]
    using (hS.subperm hsub).length_le

open PolyRaw in
/-- If each of the three lists has no repeated entry and uses only endpoints of arcs of the
corresponding graph, the certificate takes at most `2 (L + 1)³` bits, where `L` is the length
of the canonical instance encoding. -/
private theorem length_certificate_le {i : MaximumSubgraphMatchingInstance} {c : Certificate}
    (hM₁ : c.1.Nodup ∧ ∀ v ∈ c.1, ∃ e ∈ i.2.1, e.1 = v ∨ e.2 = v)
    (hM₂ : c.2.1.Nodup ∧ ∀ v ∈ c.2.1, ∃ e ∈ i.2.2.2.1, e.1 = v ∨ e.2 = v)
    (hS : c.2.2.Nodup ∧ ∀ p ∈ c.2.2,
      (∃ e ∈ i.2.1, e.1 = p.1 ∨ e.2 = p.1) ∧ ∃ e ∈ i.2.2.2.1, e.1 = p.2 ∨ e.2 = p.2) :
    (bitEncode c).length ≤ 2 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨n₁, A₁, n₂, A₂, K⟩ := i
  obtain ⟨M₁, M₂, S⟩ := c
  dsimp only at hM₁ hM₂ hS
  set L := (bitEncode (n₁, A₁, n₂, A₂, K)).length with hL
  simp only [length_encode_prod] at hL
  have ha₁ := length_le_encode_list A₁
  have ha₂ := length_le_encode_list A₂
  have hm : M₁.length + M₂.length ≤ L := by
    have hm₁ := length_le_of_endpoints hM₁.1 hM₁.2
    have hm₂ := length_le_of_endpoints hM₂.1 hM₂.2
    omega
  have hs : S.length ≤ L * L :=
    (length_le_of_endpoint_pairs hS.1 hS.2).trans (Nat.mul_le_mul (by omega) (by omega))
  have vertex {A : List (ℕ × ℕ)} {v : ℕ} (hv : ∃ e ∈ A, e.1 = v ∨ e.2 = v) :
      (bitEncode v).length ≤ (bitEncode A).length := by
    obtain ⟨e, he, rfl | rfl⟩ := hv
    · exact (length_encode_fst_le e).trans (length_encode_mem_le he)
    · exact (length_encode_snd_le e).trans (length_encode_mem_le he)
  have e₁ := length_encode_list_le M₁ L fun v hv => (vertex (hM₁.2 v hv)).trans (by omega)
  have e₂ := length_encode_list_le M₂ L fun v hv => (vertex (hM₂.2 v hv)).trans (by omega)
  have e₃ := length_encode_list_le S L fun p hp => by
    rw [length_encode_prod]
    have hu := vertex (hS.2 p hp).1
    have hv := vertex (hS.2 p hp).2
    omega
  simp only [length_encode_prod]
  have hm' := Nat.mul_le_mul_right (2 * L + 1) hm
  have hs' := Nat.mul_le_mul_right (2 * L + 1) hs
  linarith only [e₁, e₂, e₃, hm', hs', Nat.zero_le L, Nat.zero_le (L * L)]

attribute [local fun_prop] PolyRaw.le

/-- **MAXIMUM SUBGRAPH MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maximumSubgraphMatching_mem_NP :
    maximumSubgraphMatchingDec ∈ Cslib.Complexity.NP := by
  have hV : PolyRaw (fun z : MaximumSubgraphMatchingInstance × Certificate => check z.1 z.2) := by
    unfold check
    delta arcOk pairOk
    simp only [sepOk, ← List.dedup_eq_self, List.contains_eq_mem, Bool.beq_eq_decide_eq]
    fun_prop
  have canonPairs := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have decodePairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have canonInst : PolyCanonical MaximumSubgraphMatchingInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod canonPairs
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod canonPairs polyCanonical_nat)))
  have decodeInst : PolyDecodable MaximumSubgraphMatchingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod decodePairs
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod decodePairs polyDecodable_nat)))
  have canonCert : PolyCanonical Certificate :=
    polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) canonPairs)
  have decodeCert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) decodePairs)
  refine mem_NP_of_polyRaw canonInst decodeInst canonCert decodeCert
    (P := fun i => WellFormed i ∧ MaximumSubgraphMatchingFeasible i)
    (fun x => ?_) hV (fun _ _ h => check_sound h) (Polynomial.C 2 * (Polynomial.X + 1) ^ 3) ?_
  · cases hx : bitDecode (α := MaximumSubgraphMatchingInstance) x <;>
      simp [maximumSubgraphMatchingDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, hM₁, hM₂, hS⟩ := check_complete hw hf
    exact ⟨c, hc, by simpa using length_certificate_le (i := i) (c := c) hM₁ hM₂ hS⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumSubgraphMatching
