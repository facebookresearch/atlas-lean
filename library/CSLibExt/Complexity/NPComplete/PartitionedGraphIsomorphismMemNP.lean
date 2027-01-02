/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionedGraphIsomorphismDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Logic.Equiv.Fintype

/-!
# PARTITIONED GRAPH ISOMORPHISM belongs to NP

The vertex counts and number of parts are binary. Listing a permutation of all vertices for
all parts could take exponentially many bits. Instead, for each edge of the first graph we
record its part and its image, in both orientations. Within a part, the first endpoints must
have the same equality pattern on the two sides. Reversal gives the same guarantee for every
endpoint. `Equiv.Perm.exists_extending_pair` then extends this correspondence to the isolated
vertices, even in an empty part. We check the vertex counts separately.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionedGraphIsomorphism

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Edge := ℕ × ℕ
private abbrev Row := ℕ × Edge × Edge
private abbrev src (r : Row) := r.2.1
private abbrev tgt (r : Row) := r.2.2
private def rev (r : Row) : Row := (r.1, (src r).swap, (tgt r).swap)

private def compatible (r s : Row) : Bool :=
  if decide (r.1 = s.1) then
    decide ((src r).1 = (src s).1) == decide ((tgt r).1 = (tgt s).1)
  else !(decide (src r = src s) || decide (tgt r = tgt s))

private theorem compatible_iff (r s : Row) : compatible r s = true ↔
    ((src r = src s ∨ tgt r = tgt s) → r.1 = s.1) ∧
      (r.1 = s.1 → ((src r).1 = (src s).1 ↔ (tgt r).1 = (tgt s).1)) := by
  by_cases h : r.1 = s.1
  · simp only [compatible, h, decide_true, ↓reduceIte, beq_iff_eq, implies_true, true_and,
      true_implies]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  · simp [compatible, h, not_or]

private def side (f : Row → Edge) (E : List Edge) (L : List Row) : Bool :=
  E.all (fun e => L.any fun r => decide (f r = e)) &&
    L.all fun r => E.any fun e => decide (f r = e) || decide (f r = e.swap)

private def check (E F : List Edge) (K : ℕ) (L : List Row) : Bool :=
  side src E L && side tgt F L && L.all (fun r => decide (r.1 < K)) &&
    L.all (fun r => L.any fun s => decide (s = rev r)) &&
    L.all fun r => L.all (compatible r)

private theorem side_iff (f : Row → Edge) (E : List Edge) (L : List Row) :
    side f E L = true ↔ (∀ e ∈ E, ∃ r ∈ L, f r = e) ∧
      ∀ r ∈ L, f r ∈ E ∨ (f r).swap ∈ E := by
  simp only [side, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  refine and_congr_right fun _ => forall_congr' fun r => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨e, he, h | h⟩ <;> simp [h, he]
  · rintro (h | h)
    · exact ⟨_, h, .inl rfl⟩
    · exact ⟨_, h, .inr (Prod.swap_swap _).symm⟩

private theorem check_iff (E F : List Edge) (K : ℕ) (L : List Row) :
    check E F K L = true ↔ side src E L = true ∧ side tgt F L = true ∧
      (∀ r ∈ L, r.1 < K) ∧ (∀ r ∈ L, rev r ∈ L) ∧
      ∀ r ∈ L, ∀ s ∈ L, compatible r s = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    exists_eq_right, and_assoc]

/-! ## Reconstructing the spanning subgraphs -/

private def part (n : ℕ) (L : List Row) (f : Row → Edge) (k : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => ∃ r ∈ L, r.1 = k ∧ f r = (x.val, y.val)

private theorem part_adj {n : ℕ} {L : List Row} (hr : ∀ r ∈ L, rev r ∈ L)
    {f : Row → Edge} (hs : ∀ r, f (rev r) = (f r).swap) {k : ℕ} {x y : Fin n} :
    (part n L f k).Adj x y ↔ x ≠ y ∧ ∃ r ∈ L, r.1 = k ∧ f r = (x.val, y.val) := by
  rw [part, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ => ⟨?_, Or.inl⟩
  rintro (h | ⟨r, h, hk, he⟩)
  · exact h
  · exact ⟨rev r, hr r h, hk, by rw [hs, he]; rfl⟩

private theorem partition {n K : ℕ} {E : List Edge} {L : List Row} {f : Row → Edge}
    (hs : ∀ r, f (rev r) = (f r).swap) (h : side f E L = true)
    (hk : ∀ r ∈ L, r.1 < K) (hr : ∀ r ∈ L, rev r ∈ L)
    (hu : ∀ r ∈ L, ∀ s ∈ L, f r = f s → r.1 = s.1) :
    (Pairwise fun k l : Fin K => Disjoint (part n L f k) (part n L f l)) ∧
      (⨆ k : Fin K, part n L f k) = Cslib.Complexity.Karp.edgeGraph n E := by
  obtain ⟨hc, he⟩ := (side_iff ..).mp h
  constructor
  · intro k l hne
    rw [SimpleGraph.disjoint_left]
    intro x y hxy hyx
    obtain ⟨-, r, h₁, hkr, hxr⟩ := (part_adj hr hs).mp hxy
    obtain ⟨-, s, h₂, hls, hxs⟩ := (part_adj hr hs).mp hyx
    exact hne (Fin.ext (hkr.symm.trans ((hu r h₁ s h₂ (hxr.trans hxs.symm)).trans hls)))
  · ext x y
    rw [SimpleGraph.iSup_adj, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨k, hxy⟩
      obtain ⟨hne, r, h₁, -, hxr⟩ := (part_adj hr hs).mp hxy
      exact ⟨hne, by simpa only [hxr, Prod.swap_prod_mk] using he r h₁⟩
    · rintro ⟨hne, hxy | hyx⟩
      · obtain ⟨r, h₁, hxr⟩ := hc _ hxy
        exact ⟨⟨r.1, hk r h₁⟩, (part_adj hr hs).mpr ⟨hne, r, h₁, rfl, hxr⟩⟩
      · obtain ⟨r, h₁, hyr⟩ := hc _ hyx
        exact ⟨⟨r.1, hk r h₁⟩, ((part_adj hr hs).mpr ⟨hne.symm, r, h₁, rfl, hyr⟩).symm⟩

private theorem bounds_of_side {n : ℕ} {E : List Edge} {L : List Row} {f : Row → Edge}
    (hw : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (h : side f E L = true) {r : Row} (hr : r ∈ L) :
    (f r).1 < n ∧ (f r).2 < n := by
  rcases ((side_iff ..).mp h).2 r hr with he | he
  · exact hw _ he
  · exact (hw _ he).symm

private theorem check_sound {n K : ℕ} {E F : List Edge} {L : List Row}
    (hw : WellFormed (n, E, n, F, K)) (h : check E F K L = true) :
    PartitionedGraphIsomorphismFeasible (n, E, n, F, K) := by
  obtain ⟨hG, hH, hk, hr, hc⟩ := (check_iff ..).mp h
  have hpair := fun r h₁ s h₂ => (compatible_iff r s).mp (hc r h₁ s h₂)
  obtain ⟨hd, hu⟩ := partition (n := n) (fun _ => rfl) hG hk hr
    (fun r h₁ s h₂ he => (hpair r h₁ s h₂).1 (.inl he))
  obtain ⟨hd', hu'⟩ := partition (n := n) (fun _ => rfl) hH hk hr
    (fun r h₁ s h₂ he => (hpair r h₁ s h₂).1 (.inr he))
  refine ⟨fun k => part n L src k, fun k => part n L tgt k, hd, hu, hd', hu', ?_⟩
  intro k
  let D := {p : Fin n × Fin n // ∃ r ∈ L, r.1 = k.val ∧
    (src r).1 = p.1.val ∧ (tgt r).1 = p.2.val}
  have key (a b : D) : a.val.1 = b.val.1 ↔ a.val.2 = b.val.2 := by
    obtain ⟨r, h₁, hkr, hr₁, hr₂⟩ := a.property
    obtain ⟨s, h₂, hks, hs₁, hs₂⟩ := b.property
    rw [← Fin.val_inj, ← Fin.val_inj (a := a.val.2), ← hr₁, ← hr₂, ← hs₁, ← hs₂]
    exact (hpair r h₁ s h₂).2 (hkr.trans hks.symm)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun p : D => p.val.1) (fun p => p.val.2)
    (fun a b ha => Subtype.ext (Prod.ext ha ((key a b).mp ha)))
    (fun a b ha => Subtype.ext (Prod.ext ((key a b).mpr ha) ha))
  have image (r : Row) (h₁ : r ∈ L) (hkr : r.1 = k.val) (x : Fin n) (hx : (src r).1 = x.val) :
      (tgt r).1 = (σ x).val := by
    have hb := (bounds_of_side (n := n) (fun e he => (hw.2.1.2 e he).imp_right And.left) hH h₁).1
    exact congrArg Fin.val (hσ ⟨(x, ⟨(tgt r).1, hb⟩), r, h₁, hkr, hx, rfl⟩).symm
  refine ⟨⟨σ, ?_⟩⟩
  intro x y
  change (part n L tgt k).Adj (σ x) (σ y) ↔ (part n L src k).Adj x y
  rw [part_adj hr (fun _ => rfl), part_adj hr (fun _ => rfl), σ.injective.ne_iff]
  refine and_congr_right fun _ => exists_congr fun r => and_congr_right fun h₁ =>
    and_congr_right fun hkr => ?_
  obtain ⟨ha, hb⟩ := bounds_of_side (n := n) (fun e he => (hw.1.2 e he).imp_right And.left) hG h₁
  let a : Fin n := ⟨(src r).1, ha⟩
  let b : Fin n := ⟨(src r).2, hb⟩
  have he : tgt r = ((σ a).val, (σ b).val) :=
    Prod.ext (image r h₁ hkr a rfl) (image (rev r) (hr _ h₁) hkr b rfl)
  rw [he]
  change _ ↔ (a.val, b.val) = (x.val, y.val)
  simp only [Prod.mk.injEq, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]

/-! ## A short list of rows from a partition -/

private theorem listed_adj {n : ℕ} {E : List Edge} {e : Edge} (he : e ∈ E)
    (hx : e.1 < n) (hy : e.2 < n) (hne : e.1 ≠ e.2) :
    ∃ x y : Fin n, (x.val, y.val) = e ∧ (Cslib.Complexity.Karp.edgeGraph n E).Adj x y :=
  ⟨⟨e.1, hx⟩, ⟨e.2, hy⟩, rfl, fun h => hne (congrArg Fin.val h), Or.inl he⟩

private theorem check_complete {n K : ℕ} {E F : List Edge}
    (hw : WellFormed (n, E, n, F, K)) (hf : PartitionedGraphIsomorphismFeasible (n, E, n, F, K)) :
    ∃ L : List Row, L.length = 2 * E.length ∧ check E F K L = true := by
  classical
  obtain ⟨G, H, hd, hu, hd', hu', hi⟩ := hf
  change (⨆ k : Fin K, G k) = Cslib.Complexity.Karp.edgeGraph n E at hu
  change (⨆ k : Fin K, H k) = Cslib.Complexity.Karp.edgeGraph n F at hu'
  let σ : ∀ k : Fin K, G k ≃g H k := fun k => (hi k).some
  let row (k : Fin K) (x y : Fin n) : Row := (k.val, (x.val, y.val), ((σ k x).val, (σ k y).val))
  let good (r : Row) := ∃ (k : Fin K) (x y : Fin n), (G k).Adj x y ∧ r = row k x y
  have pick (e : {e // e ∈ E}) : ∃ r, good r ∧ src r = e.val := by
    obtain ⟨hx, hy, hne, -⟩ := hw.1.2 _ e.property
    obtain ⟨x, y, he, hxy⟩ := listed_adj e.property hx hy hne
    rw [← hu, SimpleGraph.iSup_adj] at hxy
    obtain ⟨k, h⟩ := hxy
    exact ⟨row k x y, ⟨k, x, y, h, rfl⟩, he⟩
  choose f hgood hsrc using pick
  let A := E.attach.map f
  let L := A ++ A.map rev
  have hrev (r : Row) (hr : r ∈ L) : rev r ∈ L := by
    rcases List.mem_append.mp hr with ha | ha
    · exact List.mem_append_right _ (List.mem_map_of_mem ha)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      exact List.mem_append_left _ hs
  have valid (r : Row) (hr : r ∈ L) : good r := by
    rcases List.mem_append.mp hr with ha | ha
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp ha
      exact hgood e
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs
      obtain ⟨k, x, y, h, he⟩ := hgood e
      exact ⟨k, y, x, h.symm, by rw [he]; rfl⟩
  have covers (e : Edge) (he : e ∈ E) : ∃ r ∈ L, src r = e :=
    ⟨f ⟨e, he⟩, List.mem_append_left _ (List.mem_map_of_mem (List.mem_attach _ _)), hsrc _⟩
  have unique {k l : Fin K} {x y : Fin n} (h : (G k).Adj x y) (h' : (G l).Adj x y) : k = l :=
    Classical.byContradiction fun hne => SimpleGraph.disjoint_left.mp (hd hne) x y h h'
  have allRows (k : Fin K) (x y : Fin n) (h : (G k).Adj x y) : row k x y ∈ L := by
    have ha := (le_iSup G k : G k ≤ ⨆ l, G l) h
    rw [hu, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at ha
    have hex : ∃ r ∈ L, src r = (x.val, y.val) := by
      rcases ha.2 with he | he
      · exact covers _ he
      · obtain ⟨r, hr, he'⟩ := covers _ he
        exact ⟨rev r, hrev _ hr, by change (src r).swap = _; rw [he']; rfl⟩
    obtain ⟨r, hr, he⟩ := hex
    obtain ⟨l, a, b, hab, rfl⟩ := valid r hr
    simp only [src, row, Prod.mk.injEq, Fin.val_inj] at he
    obtain ⟨rfl, rfl⟩ := he
    rwa [unique h hab]
  refine ⟨L, by simp [L, A, two_mul], (check_iff ..).mpr
    ⟨(side_iff ..).mpr ⟨covers, ?_⟩, (side_iff ..).mpr ⟨?_, ?_⟩, ?_, hrev, ?_⟩⟩
  · intro r hr
    obtain ⟨k, x, y, h, rfl⟩ := valid r hr
    have ha := (le_iSup G k : G k ≤ ⨆ l, G l) h
    rw [hu, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at ha
    exact ha.2
  · intro e he
    obtain ⟨hx, hy, hne, -⟩ := hw.2.1.2 e he
    obtain ⟨u, v, huv, h⟩ := listed_adj he hx hy hne
    rw [← hu', SimpleGraph.iSup_adj] at h
    obtain ⟨k, hk⟩ := h
    obtain ⟨x, rfl⟩ := (σ k).surjective u
    obtain ⟨y, rfl⟩ := (σ k).surjective v
    exact ⟨_, allRows k x y ((σ k).map_adj_iff.mp hk), huv⟩
  · intro r hr
    obtain ⟨k, x, y, h, rfl⟩ := valid r hr
    have ha := (le_iSup H k : H k ≤ ⨆ l, H l) ((σ k).map_adj_iff.mpr h)
    rw [hu', Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at ha
    exact ha.2
  · intro r hr
    obtain ⟨k, x, y, -, rfl⟩ := valid r hr
    exact k.isLt
  · intro r hr s hs
    obtain ⟨k, x, y, h, rfl⟩ := valid r hr
    obtain ⟨l, a, b, h', rfl⟩ := valid s hs
    rw [compatible_iff]
    simp only [src, tgt, row, Prod.mk.injEq, Fin.val_inj]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hx, hy⟩)
      · exact unique h h'
      · by_contra hne
        have hh := (σ k).map_adj_iff.mpr h
        rw [hx, hy] at hh
        exact SimpleGraph.disjoint_left.mp (hd' hne) _ _ hh ((σ l).map_adj_iff.mpr h')
    · rintro rfl
      exact (σ k).injective.eq_iff.symm

/-! ## Verification on decoded instances and rows -/

private def verify (z : PartitionedGraphIsomorphismInstance × List Row) : Bool :=
  letI : Decidable (WellFormed z.1) := by unfold WellFormed; infer_instance
  decide (WellFormed z.1) && decide (z.1.1 = z.1.2.2.1) &&
    check z.1.2.1 z.1.2.2.2.1 z.1.2.2.2.2 z.2

private theorem polyVerify : PolyRaw verify := by
  unfold verify check compatible
  simp only [WellFormed, Bool.decide_and, List.decide_forall_mem, ← List.dedup_eq_self,
    ne_eq, decide_not, side, rev, src, tgt, Prod.swap, beq_eq_decide, decide_eq_true_eq]
  fun_prop

-- If a yes-instance has canonical encoding length M, `check_complete` gives at most
-- M rows (two per edge of the first graph), each encodable in at most 3M bits.
private theorem short {n K : ℕ} {E F : List Edge} {L : List Row}
    (hw : WellFormed (n, E, n, F, K)) (hl : L.length = 2 * E.length) (hc : check E F K L = true) :
    (bitEncode L).length ≤ (Polynomial.X * (Polynomial.C 6 * Polynomial.X + 1)).eval
      (bitEncode (n, E, n, F, K)).length := by
  obtain ⟨hg, hh, hK, -⟩ := (check_iff ..).mp hc
  refine (PolyRaw.length_encode_list_le L (3 * (bitEncode (n, E, n, F, K)).length) ?_).trans ?_
  · intro r hr
    obtain ⟨ha, hb⟩ := bounds_of_side (n := n)
      (fun e he => (hw.1.2 e he).imp_right And.left) hg hr
    obtain ⟨hu, hv⟩ := bounds_of_side (n := n)
      (fun e he => (hw.2.1.2 e he).imp_right And.left) hh hr
    unfold src at ha hb
    unfold tgt at hu hv
    have := PolyRaw.length_encode_nat_mono (hK r hr).le
    have := PolyRaw.length_encode_nat_mono ha.le
    have := PolyRaw.length_encode_nat_mono hb.le
    have := PolyRaw.length_encode_nat_mono hu.le
    have := PolyRaw.length_encode_nat_mono hv.le
    simp only [PolyRaw.length_encode_prod]
    omega
  · simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_one, ← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have := PolyRaw.length_le_encode_list E
    simp only [PolyRaw.length_encode_prod]
    omega

/-- **PARTITIONED GRAPH ISOMORPHISM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partitionedGraphIsomorphism_mem_NP :
    partitionedGraphIsomorphismDec ∈ Cslib.Complexity.NP := by
  have ce := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have de := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cl := polyCanonical_list ce
  have dl := polyDecodable_list de
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PartitionedGraphIsomorphismFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cl
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cl polyCanonical_nat))))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dl
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dl polyDecodable_nat))))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat (polyCanonical_prod ce ce)))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod de de)))
    ?_ polyVerify ?_ (Polynomial.X * (Polynomial.C 6 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := PartitionedGraphIsomorphismInstance) x <;>
      simp [partitionedGraphIsomorphismDec, hx]
  · rintro ⟨n, E, m, F, K⟩ L h
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hw, rfl⟩, hc⟩ := h
    exact ⟨hw, check_sound hw hc⟩
  · rintro ⟨n, E, m, F, K⟩ ⟨hw, hf⟩
    have he : n = m := by
      obtain ⟨G, H, -, -, -, -, hi⟩ := hf
      obtain ⟨σ⟩ := hi ⟨0, hw.2.2⟩
      exact Fin.equiv_iff_eq.mp ⟨σ.toEquiv⟩
    subst m
    obtain ⟨L, hl, hc⟩ := check_complete hw hf
    exact ⟨L, by simp [verify, hw, hc], short hw hl hc⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionedGraphIsomorphism
