/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoringFourKOneNetFreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.EquivFin

/-!
# GRAPH K-COLORABILITY on (4K₁, net)-free graphs belongs to NP

The net has no isolated vertices, so the standard endpoint search suffices for it. For an
independent set we must also consider vertices absent from the edge list. The vertex count is
binary, so we cannot simply enumerate the vertices. Instead we choose them in increasing order.
The least possible next choice is either the lower bound or the successor of an edge endpoint:
otherwise we could decrease it by one, landing on an isolated vertex. Thus each of the four
levels needs just a scan over the edge list and a test at the lower bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringFourKOneNetFree

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open GraphColoring (GraphColoringInstance Graph)
open GraphColoringTwoKTwoNetFree (net)

private abbrev Edges := List (ℕ × ℕ)

private def Apart (es : Edges) (x y : ℕ) : Prop := (x, y) ∉ es ∧ (y, x) ∉ es

-- `P` excludes neighbours of vertices already chosen, and `lo` keeps choices increasing.
private def CanPick (k n : ℕ) (es : Edges) (lo : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ S : Finset ℕ, S.card = k ∧ (∀ x ∈ S, lo ≤ x ∧ x < n ∧ P x) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Apart es x y

private def Start (k n : ℕ) (es : Edges) (lo : ℕ) (P : ℕ → Prop) (x : ℕ) : Prop :=
  lo ≤ x ∧ x < n ∧ P x ∧ CanPick k n es (x + 1) (fun y => P y ∧ Apart es x y)

private theorem pick_succ (k n : ℕ) (es : Edges) (lo : ℕ) (P : ℕ → Prop) :
    CanPick (k + 1) n es lo P ↔ ∃ x, Start k n es lo P x := by
  constructor
  · rintro ⟨S, hc, hv, ha⟩
    obtain ⟨x, hx, hmin⟩ := S.exists_min_image id (Finset.card_pos.mp (by omega))
    obtain ⟨hl, hn, hp⟩ := hv x hx
    refine ⟨x, hl, hn, hp, S.erase x, by rw [Finset.card_erase_of_mem hx, hc, Nat.add_sub_cancel],
      ?_, fun a h b g => ha a (Finset.mem_erase.mp h).2 b (Finset.mem_erase.mp g).2⟩
    intro y hy
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hy
    exact ⟨lt_of_le_of_ne (hmin y hmem) hne.symm, (hv y hmem).2.1, (hv y hmem).2.2,
      ha x hx y hmem hne.symm⟩
  · rintro ⟨x, hl, hn, hp, S, hc, hv, ha⟩
    have hx : x ∉ S := fun h => Nat.lt_irrefl x (hv x h).1
    refine ⟨insert x S, by rw [Finset.card_insert_of_notMem hx, hc], ?_, ?_⟩
    · rw [Finset.forall_mem_insert]
      exact ⟨⟨hl, hn, hp⟩, fun y hy => ⟨hl.trans (Nat.le_of_lt (hv y hy).1),
        (hv y hy).2.1, (hv y hy).2.2.1⟩⟩
    · intro a h b g hne
      rcases Finset.mem_insert.mp h with rfl | haS <;> rcases Finset.mem_insert.mp g with rfl | hbS
      · exact (hne rfl).elim
      · exact (hv b hbS).2.2.2
      · exact And.symm (hv a haS).2.2.2
      · exact ha a haS b hbS hne

private theorem pick_candidates (k n : ℕ) (es : Edges) (lo : ℕ) (P : ℕ → Prop)
    (hP : ∀ v, (∀ w, Apart es v w) → P v) :
    CanPick (k + 1) n es lo P ↔ Start k n es lo P lo ∨
      ∃ e ∈ es, Start k n es lo P (e.1 + 1) ∨ Start k n es lo P (e.2 + 1) := by
  classical
  rw [pick_succ]
  constructor
  · intro h
    have hs := Nat.find_spec h
    by_cases he : Nat.find h = lo
    · rw [he] at hs
      exact Or.inl hs
    right
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find h ≠ 0 by
      have := hs.1
      omega)
    rw [hx] at hs
    by_cases ha : ∀ w, Apart es x w
    · apply (Nat.find_min h (show x < Nat.find h by omega) ?_).elim
      obtain ⟨hl, hn, -, S, hc, hv, hi⟩ := hs
      refine ⟨by omega, by omega, hP x ha, S, hc, ?_, hi⟩
      intro y hy
      obtain ⟨hy₁, hy₂, hy₃, -⟩ := hv y hy
      exact ⟨by omega, hy₂, hy₃, ha y⟩
    · obtain ⟨y, hy⟩ := not_forall.mp ha
      by_cases hxy : (x, y) ∈ es
      · exact ⟨(x, y), hxy, Or.inl hs⟩
      · exact ⟨(y, x), by_contra fun h => hy ⟨hxy, h⟩, Or.inr hs⟩
  · rintro (h | ⟨e, -, h | h⟩) <;> exact ⟨_, h⟩

private theorem pick_iff (i : GraphColoringInstance) (k : ℕ) :
    CanPick k i.1 i.2.1 0 (fun _ => True) ↔ (⊥ : SimpleGraph (Fin k)).IsIndContained (Graph i) := by
  constructor
  · rintro ⟨S, hc, hv, hi⟩
    let f := (Finset.equivFinOfCardEq hc).symm
    let g : Fin k → Fin i.1 := fun a => ⟨f a, (hv _ (f a).property).2.1⟩
    refine ⟨⟨⟨g, fun _ _ h => f.injective (Subtype.ext (congrArg Fin.val h))⟩, ?_⟩⟩
    intro a b
    change (Graph i).Adj (g a) (g b) ↔ (⊥ : SimpleGraph (Fin k)).Adj a b
    rw [SimpleGraph.bot_adj, iff_false]
    intro hab
    have hne : (f a).val ≠ (f b).val := fun h => hab.ne (Fin.ext h)
    have hn := hi _ (f a).property _ (f b).property hne
    exact hab.2.elim hn.1 hn.2
  · rintro ⟨g⟩
    let f := fun a => (g a).val
    have hf : Function.Injective f := fun _ _ h => g.injective (Fin.ext h)
    refine ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf]; simp, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨Nat.zero_le _, (g a).isLt, trivial⟩
    · intro x hx y hy hne
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
      have hn : ¬ (Graph i).Adj (g a) (g b) := by rw [g.map_adj_iff]; simp
      have hne' : g a ≠ g b := fun h => hne (congrArg Fin.val h)
      exact ⟨fun h => hn ⟨hne', .inl h⟩, fun h => hn ⟨hne', .inr h⟩⟩

/-! ## Scanning for independent sets -/

-- Give the search a total edge list even on malformed strings. The coloring verifier
-- independently checks decoding, so only the agreement on successful decodes matters.
private def readPair (b : Bits) := (decodeNat (firstFrame b), decodeNat (afterFrame b))

private def readEdges (b : Bits) : Edges := ((undelimitBlocks b).getD []).map readPair

private theorem readEdges_of_decode {b : Bits} {es : Edges} (hd : bitDecode b = some es) :
    readEdges b = es := by
  change (undelimitBlocks b).bind (List.mapM bitDecode) = some es at hd
  obtain ⟨bs, hb, h⟩ := Option.bind_eq_some_iff.mp hd
  simp only [readEdges, hb, Option.getD_some]
  clear hb hd
  rw [List.mapM_eq_some_iff_forall₂] at h
  induction h with
  | nil => rfl
  | @cons b e _ _ he _ ih =>
    obtain ⟨hu, hv⟩ := decode_pair_fields he
    have hpair : readPair b = e := Prod.ext (Option.some.inj hu) (Option.some.inj hv)
    rw [List.map_cons, hpair, ih]

private noncomputable def answer (p : Prop) : Bool := @decide p (Classical.propDecidable p)

private def Fast (P : Bits → Prop) : Prop := IsPolyTime fun s => answer (P s)

variable {P Q : Bits → Prop} {E X Y : Bits → Bits}

private theorem Fast.of_test {t : Bits → Bool} (ht : IsPolyTime t)
    (h : ∀ s, t s = true ↔ P s) : Fast P := by
  have he : t = fun s => answer (P s) := funext fun s => Bool.eq_iff_iff.mpr (by
    simp only [h s, answer, decide_eq_true_eq])
  unfold Fast
  rwa [← he]

private theorem Fast.conj (hp : Fast P) (hq : Fast Q) : Fast fun s => P s ∧ Q s :=
  Fast.of_test (IsPolyTime.combine Bool.and hp hq) fun s => by simp [answer]

private theorem Fast.disj (hp : Fast P) (hq : Fast Q) : Fast fun s => P s ∨ Q s :=
  Fast.of_test (IsPolyTime.combine Bool.or hp hq) fun s => by simp [answer]

private theorem Fast.neg (hp : Fast P) : Fast fun s => ¬ P s :=
  Fast.of_test (polyNotB hp) fun s => by simp [answer]

private theorem fast_edge (hE : IsPolyTime E) (R : Bits → ℕ → ℕ → Prop)
    (h : Fast fun s => R (firstFrame s) (readPair (afterFrame s)).1 (readPair (afterFrame s)).2) :
    Fast fun s => ∃ e ∈ readEdges (E s), R s e.1 e.2 := by
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine Fast.of_test (polyAnyF
    (P := fun c b => answer (R c (readPair b).1 (readPair b).2)) h hid hE) ?_
  intro s
  cases hb : undelimitBlocks (E s) <;> simp [anyF, readEdges, hb, List.any_eq_true, answer]

private theorem fast_mem (hE : IsPolyTime E) (hx : IsPolyTime X) (hy : IsPolyTime Y) :
    Fast fun s => (decodeNat (X s), decodeNat (Y s)) ∈ readEdges (E s) := by
  have h := fast_edge hE (fun s x y => x = decodeNat (X s) ∧ y = decodeNat (Y s))
    (Fast.of_test (IsPolyTime.combine Bool.and
      (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp hx))
      (polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp hy)))
      fun s => by simp [readPair])
  simpa only [Prod.exists, exists_and_right, exists_eq_right, exists_eq_right_right] using h

private theorem poly_next (hx : IsPolyTime X) :
    IsPolyTime fun s => encodeNat (decodeNat (X s) + 1) := by
  simpa using polyEncodeAdd hx (polyConst (encodeNat 1))

-- The predicate on previously chosen vertices must remain testable after a new edge frame
-- has been added to the input. `c` projects back to the old input and `v` supplies a vertex.
private theorem fast_pick (k : ℕ) {N L : Bits → Bits} (hE : IsPolyTime E) (hn : IsPolyTime N)
    (hl : IsPolyTime L) (A : Bits → ℕ → Prop)
    (ha : ∀ s x, (∀ y, Apart (readEdges (E s)) x y) → A s x)
    (ht : ∀ {c v : Bits → Bits}, IsPolyTime c → IsPolyTime v →
      Fast fun t => A (c t) (decodeNat (v t))) :
    Fast fun s => CanPick k (decodeNat (N s)) (readEdges (E s)) (decodeNat (L s)) (A s) := by
  induction k generalizing N L E A with
  | zero =>
    refine Fast.of_test (polyNatEq hl hl) fun s => iff_of_true (by simp) ?_
    exact ⟨∅, by simp⟩
  | succ k ih =>
    let R (s : Bits) := Start k (decodeNat (N s)) (readEdges (E s)) (decodeNat (L s)) (A s)
    have step {c v : Bits → Bits} (hc : IsPolyTime c) (hv : IsPolyTime v) :
        Fast fun t => R (c t) (decodeNat (v t)) := by
      have lower : Fast fun t => decodeNat (L (c t)) ≤ decodeNat (v t) :=
        Fast.of_test (polyNotB (polyNatLt hv (hc.comp hl))) fun t => by simp
      have upper : Fast fun t => decodeNat (v t) < decodeNat (N (c t)) :=
        Fast.of_test (polyNatLt hv (hc.comp hn)) fun t => by simp
      refine lower.conj (upper.conj ((ht hc hv).conj ?_))
      let B := fun t y => A (c t) y ∧ Apart (readEdges (E (c t))) (decodeNat (v t)) y
      have hb : ∀ t x, (∀ y, Apart (readEdges (E (c t))) x y) → B t x :=
        fun t x h => ⟨ha _ _ h, And.symm (h _)⟩
      have hB : ∀ {d w : Bits → Bits}, IsPolyTime d → IsPolyTime w →
          Fast fun t => B (d t) (decodeNat (w t)) := by
        intro d w hd hw
        have he := hd.comp (hc.comp hE)
        have hx := hd.comp hv
        exact (ht (hd.comp hc) hw).conj
          ((fast_mem he hx hw).neg.conj (fast_mem he hw hx).neg)
      simpa only [Function.comp_apply, decode_encodeNat] using
        ih (hc.comp hE) (hc.comp hn) (poly_next hv) B hb hB
    have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
    have hscan := fast_edge hE (fun s x y => R s (x + 1) ∨ R s (y + 1)) (by
      have h₁ := step polyFirstFrame (poly_next (polyAfterFrame.comp polyFirstFrame))
      have h₂ := step polyFirstFrame (poly_next (polyAfterFrame.comp polyAfterFrame))
      simpa only [readPair, Function.comp_apply, decode_encodeNat] using h₁.disj h₂)
    refine Fast.of_test ((step hid hl).disj hscan) fun s => ?_
    simp only [answer, decide_eq_true_eq]
    exact (pick_candidates _ _ _ _ _ (ha s)).symm

private theorem independent_test (k : ℕ) :
    ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ x (i : GraphColoringInstance), bitDecode x = some i →
      (t x = true ↔ (⊥ : SimpleGraph (Fin k)).IsIndContained (Graph i)) := by
  have h := fast_pick k (polyAfterFrame.comp polyFirstFrame) polyFirstFrame (polyConst [])
    (fun _ _ => True) (fun _ _ _ => trivial)
    (fun _ hv => Fast.of_test (polyNatEq hv hv) fun _ => by simp)
  refine ⟨_, h, fun x i hd => ?_⟩
  obtain ⟨hn, hr⟩ := decode_pair_fields hd
  have hsize : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  have hes := readEdges_of_decode (decode_pair_fields hr).1
  simp only [answer, decide_eq_true_eq, Function.comp_apply, hsize, hes]
  exact pick_iff i k

/-! ## Adding the tests to the sparse coloring certificate -/

private theorem extra_checks :
    ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ x, graphColoringFourKOneNetFreeDec x = true ↔
      GraphColoring.graphColoringDec x = true ∧ t x = true := by
  obtain ⟨indep, hi, hi_spec⟩ := independent_test 4
  obtain ⟨hasNet, hg, hg_spec⟩ := GraphColoring.exists_isPolyTime_isIndContained net (by
    simp only [net, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide)
  have hk := polyAfterFrame.comp polyAfterFrame
  have hb := IsPolyTime.combine Bool.and (polyNatLt (polyConst []) hk)
    (polyNotB (polyNatLt polyFirstFrame hk))
  have hr := IsPolyTime.combine Bool.and hb (polyNotB (IsPolyTime.combine Bool.or hi hg))
  refine ⟨_, hr, fun x => ?_⟩
  simp only [Function.comp_apply, Bool.and_eq_true]
  unfold graphColoringFourKOneNetFreeDec GraphColoring.graphColoringDec
  cases hd : bitDecode (α := GraphColoringInstance) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq]
    by_cases hw : GraphColoring.WellFormed i
    · obtain ⟨hn, hrest⟩ := decode_pair_fields hd
      have hn' : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
      have hk' : decodeNat (afterFrame (afterFrame x)) = i.2.2 :=
        Option.some.inj (decode_pair_fields hrest).2
      simp only [decide_eq_true_eq, WellFormed, hw, true_and, hn', hk',
        show decodeNat [] = 0 from rfl, Bool.not_eq_true', ← Bool.not_eq_true,
        Bool.or_eq_true, hi_spec x i hd, hg_spec x i hd hw, not_lt]
      tauto
    · simp [WellFormed, hw]

/-- **GRAPH K-COLORABILITY ON (4K₁, NET)-FREE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem graphColoringFourKOneNetFree_mem_NP :
    graphColoringFourKOneNetFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, V, hv, hv_spec⟩ := GraphColoring.Verification.graphColoringDec_mem_NP
  obtain ⟨t, ht, ht_spec⟩ := extra_checks
  refine ⟨p, fun q => V q && t q.1, ?_, fun x => ?_⟩
  · exact Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair hv
      (Cslib.Complexity.isPolyTime_fst.comp ht)
  · rw [ht_spec, hv_spec]
    simp only [Bool.and_eq_true, ← and_assoc, exists_and_right]

end MetaMathlibExt.Complexity.NPComplete.GraphColoringFourKOneNetFree
