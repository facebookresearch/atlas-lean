/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartiteDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# FEEDBACK VERTEX SET on bipartite graphs belongs to NP

The certificate contains a GRAPH COLORING witness for two colors, a list of deleted vertices,
and records `(v, p, d)` orienting each surviving edge from child `v` to parent `p` at child
depth `d`. A child has at most one parent and depth decreases along successive records. On a
cycle a vertex of greatest recorded depth would have to point to both its neighbors.

Conversely, root each component of the remaining forest and use distances to the root. Only
edge endpoints need to be listed, even in the deletion list. The binary vertex count may be
exponentially larger than the input; we bound the bit lengths of labels and depths, not their
values, by the input length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory FeedbackVertexSet
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- A child label, its parent label and the depth of the child. -/
public abbrev Arc := ℕ × ℕ × ℕ
private abbrev Certificate := List (ℕ × ℕ) × List ℕ × List Arc

/-- The endpoints of the edge agree with the child and parent in either order. -/
@[expose] public def represents (e : ℕ × ℕ) (r : Arc) : Bool :=
  (decide (e.1 = r.1) && decide (e.2 = r.2.1)) ||
    (decide (e.2 = r.1) && decide (e.1 = r.2.1))

/-- Records with the same child must give the same parent. If the parent in `r` is the
child in `s`, the depth in `s` must be strictly smaller than the depth in `r`. -/
@[expose] public def agree (r s : Arc) : Bool :=
  (!decide (r.1 = s.1) || decide (r.2.1 = s.2.1)) &&
    (!decide (r.2.1 = s.1) || decide (s.2.2 < r.2.2))

private def hit (e : ℕ × ℕ) (v : ℕ) : Bool := decide (e.1 = v) || decide (e.2 = v)

private def check (i : FeedbackVertexSetInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 2 i.2.1 c.1 &&
    !decide (i.2.2 < c.2.1.length) &&
    (i.2.1.all fun e => c.2.1.any (hit e) || c.2.2.any (represents e)) &&
    c.2.2.all fun r => c.2.2.all (agree r)

/-! ## Soundness of the forest certificate -/

/-- A graph whose edges are covered by consistent parent records on injective vertex labels
is a forest. Extra records are allowed. -/
public theorem forest_of_arcs {V : Type} {G : SimpleGraph V} (f : V → ℕ)
    (hf : Function.Injective f) (R : List Arc)
    (hedge : ∀ u v, G.Adj u v → ∃ r ∈ R, represents (f u, f v) r = true)
    (hp : ∀ r ∈ R, ∀ s ∈ R, agree r s = true) : G.IsAcyclic := by
  classical
  intro x c hc
  let A := R.toFinset.filter fun r => ∃ u ∈ c.support, f u = r.1
  have mem (r : Arc) : r ∈ A ↔ r ∈ R ∧ ∃ u ∈ c.support, f u = r.1 := by simp [A]
  have hne : A.Nonempty := by
    obtain ⟨r, hr, he⟩ := hedge _ _ (c.adj_snd hc.not_nil)
    refine ⟨r, (mem r).2 ⟨hr, ?_⟩⟩
    simp only [represents, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with h | h
    · exact ⟨x, c.start_mem_support, h.1⟩
    · exact ⟨c.snd, c.getVert_mem_support _, h.1⟩
  obtain ⟨r, hr, hmax⟩ := A.exists_max_image (fun r => r.2.2) hne
  obtain ⟨hrR, u, hu, hru⟩ := (mem r).1 hr
  let p := c.rotate u hu
  have hcycle : p.IsCycle := hc.rotate hu
  have parent (v : V) (hv : v ∈ p.support) (hadj : G.Adj u v) : f v = r.2.1 := by
    obtain ⟨s, hs, he⟩ := hedge u v hadj
    simp only [represents, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    simp only [agree, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, or_iff_not_imp_left, not_not] at hp
    rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hb.trans ((hp r hrR s hs).1 (hru.symm.trans ha)).symm
    · have h := (hp s hs r hrR).2 (hb.symm.trans hru)
      exact absurd (hmax s ((mem s).2 ⟨hs, v, (c.mem_support_rotate_iff u hu).1 hv, ha⟩))
        (not_le_of_gt h)
  exact hcycle.snd_ne_penultimate (hf ((parent p.snd (p.getVert_mem_support _)
    (p.adj_snd hcycle.not_nil)).trans (parent p.penultimate (p.getVert_mem_support _)
      (p.adj_penultimate hcycle.not_nil).symm).symm))

private theorem check_sound {i : FeedbackVertexSetInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ FeedbackVertexSetFeasible i := by
  classical
  obtain ⟨n, es, K⟩ := i
  obtain ⟨C, L, R⟩ := c
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨hc, hl⟩, he⟩, hp⟩ := h
  let S := Finset.univ.filter fun v : Fin n => v.val ∈ L
  have hS : S.card ≤ L.toFinset.card := Finset.card_le_card_of_injOn Fin.val
    (fun _ hv => List.mem_toFinset.2 (Finset.mem_filter.1 hv).2) Fin.val_injective.injOn
  refine ⟨GraphColoring.Verification.sound hc, S, hS.trans ((List.toFinset_card_le _).trans hl),
    forest_of_arcs (fun v => v.val.val) (Fin.val_injective.comp Subtype.val_injective) R ?_ hp⟩
  have notin (u : (↑Sᶜ : Set (Fin n))) : u.val.val ∉ L := by
    simpa [S] using u.property
  intro u v huv
  have aux (a b : (↑Sᶜ : Set (Fin n))) (hab : (a.val.val, b.val.val) ∈ es) :
      ∃ r ∈ R, represents (a.val.val, b.val.val) r = true := by
    rcases he _ hab with ⟨z, hz, hh⟩ | h
    · simp only [hit, Bool.or_eq_true, decide_eq_true_eq] at hh
      exact (hh.elim (fun ha => notin a (ha ▸ hz)) (fun hb => notin b (hb ▸ hz))).elim
    · exact h
  change (Cslib.Complexity.Karp.edgeGraph n es).Adj u.val v.val at huv
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at huv
  rcases huv.2 with h | h
  · exact aux u v h
  · obtain ⟨r, hr, ha⟩ := aux v u h
    exact ⟨r, hr, by simpa [represents, Bool.or_comm] using ha⟩

/-! ## Rooting the surviving forest -/

/-- A finite forest admits depths below its order, unequal across edges, with at most one
strictly shallower neighbour at each vertex. -/
public theorem forest_depth {V : Type} [Fintype V] {G : SimpleGraph V} (hg : G.IsAcyclic) :
    ∃ d : V → ℕ, (∀ v, d v < Fintype.card V) ∧ (∀ v w, G.Adj v w → d v ≠ d w) ∧
      ∀ v w z, G.Adj v w → G.Adj v z → d w < d v → d z < d v → w = z := by
  classical
  let root (v : V) := (G.connectedComponentMk v).nonempty_supp.some
  have reach (v : V) : G.Reachable (root v) v :=
    SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk v).nonempty_supp.some_mem
  have same {v w : V} (h : G.Adj v w) : root v = root w := by
    unfold root
    rw [SimpleGraph.ConnectedComponent.sound h.reachable]
  refine ⟨fun v => G.dist (root v) v, fun v => ?_, fun v w h => ?_, ?_⟩
  · obtain ⟨p, hp, hl⟩ := (reach v).exists_path_of_dist
    simpa only [hl] using hp.length_lt
  · dsimp only
    rw [← same h]
    exact hg.dist_ne_of_adj h (reach v)
  · intro v w z hw hz lw lz
    obtain ⟨p, hp, hl⟩ := (reach v).exists_path_of_dist
    have lower (u : V) (h : G.Adj v u) (lt : G.dist (root u) u < G.dist (root v) v) :
        u = p.penultimate := by
      apply hg.eq_penultimate_of_adj_end hp h
      by_contra hn
      obtain ⟨q, hq, hlen⟩ := ((reach v).trans h.reachable).exists_path_of_dist
      have hm := hg.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp h.symm hn
      rw [hg.path_concat hp hq h hm, SimpleGraph.Walk.length_concat, hl] at hlen
      rw [← same h] at lt
      omega
    exact (lower w hw lw).trans (lower z hz lz).symm

/-- Collect at most one deletion or arc per edge, deduplicating the deletions. -/
private theorem collect (es : List (ℕ × ℕ)) (D : Finset ℕ) (good : Arc → Prop) (B : ℕ)
    (hb : ∀ r, good r → (bitEncode r).length ≤ B)
    (h : ∀ e ∈ es, (∃ v ∈ D, hit e v = true) ∨ ∃ r, good r ∧ represents e r = true) :
    ∃ L : Finset ℕ, ∃ R : List Arc, L ⊆ D ∧ L.card ≤ es.length ∧
      (bitEncode R).length ≤ es.length * (2 * B + 1) ∧ (∀ r ∈ R, good r) ∧
      ∀ e ∈ es, (∃ v ∈ L, hit e v = true) ∨ ∃ r ∈ R, represents e r = true := by
  induction es with
  | nil => exact ⟨∅, [], by simp, by simp, Nat.zero_le _, by simp, by simp⟩
  | cons e es ih =>
    obtain ⟨L, R, hL, hl, hr, hg, he⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    rcases h e List.mem_cons_self with ⟨v, hv, hh⟩ | ⟨r, hr', hh⟩
    · refine ⟨insert v L, R, Finset.insert_subset hv hL, (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ hl), hr.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), hg, ?_⟩
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact Or.inl ⟨v, Finset.mem_insert_self .., hh⟩
      · exact (he a ha).imp_left fun ⟨w, hw, hw'⟩ => ⟨w, Finset.mem_insert_of_mem hw, hw'⟩
    · refine ⟨L, r :: R, hL, hl.trans (Nat.le_succ _), ?_, List.forall_mem_cons.2 ⟨hr', hg⟩, ?_⟩
      · have := hb _ hr'
        change (delimit (bitEncode r) ++ bitEncode R).length ≤ _
        simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
        omega
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact Or.inr ⟨r, List.mem_cons_self, hh⟩
        · exact (he a ha).imp_right fun ⟨s, hs, hs'⟩ => ⟨s, List.mem_cons_of_mem _ hs, hs'⟩

private theorem check_complete {n K : ℕ} {es : List (ℕ × ℕ)} {x : List Bool}
    (hx : bitDecode x = some ((n, es, K) : FeedbackVertexSetInstance))
    (hw : WellFormed (n, es, K)) (hf : FeedbackVertexSetFeasible (n, es, K)) :
    ∃ c : Certificate, check (n, es, K) c = true ∧
      (bitEncode c).length ≤ 64 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨C, hc, hcl, hcb⟩ := GraphColoring.Verification.complete (n := n) (es := es)
    (K := 2) hw.1 hw.2
  obtain ⟨S, hk, hforest⟩ := hf
  let V := (↑Sᶜ : Set (Fin n))
  let G := (Graph (n, es, K)).induce V
  let f : V → ℕ := fun u => u.val.val
  have hinj : Function.Injective f := Fin.val_injective.comp Subtype.val_injective
  obtain ⟨d, hd, hne, huniq⟩ := forest_depth (G := G) hforest
  let good (r : Arc) := ∃ u v : V, G.Adj u v ∧ d v < d u ∧ r = (f u, f v, d u)
  let D := S.map Fin.valEmbedding
  have bits (r : Arc) (hr : good r) : (bitEncode r).length ≤ 5 * n.size + 2 := by
    obtain ⟨u, v, -, -, rfl⟩ := hr
    have hcard : Fintype.card V ≤ n := by
      simpa using Fintype.card_le_of_injective (fun a : V => a.val) Subtype.val_injective
    have h₁ := Nat.size_le_size (show f u ≤ n from u.val.isLt.le)
    have h₂ := Nat.size_le_size (show f v ≤ n from v.val.isLt.le)
    have h₃ := Nat.size_le_size ((hd u).le.trans hcard)
    change (delimit (bitEncode (f u)) ++ bitEncode (f v, d u)).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    dsimp only
    omega
  have cover : ∀ e ∈ es, (∃ v ∈ D, hit e v = true) ∨ ∃ r, good r ∧ represents e r = true := by
    rintro ⟨a, b⟩ he
    obtain ⟨ha, hb, hab, -⟩ := hw.1.2 _ he
    dsimp only at ha hb hab
    by_cases h₁ : (⟨a, ha⟩ : Fin n) ∈ S
    · exact Or.inl ⟨a, Finset.mem_map.2 ⟨_, h₁, rfl⟩, by simp [hit]⟩
    by_cases h₂ : (⟨b, hb⟩ : Fin n) ∈ S
    · exact Or.inl ⟨b, Finset.mem_map.2 ⟨_, h₂, rfl⟩, by simp [hit]⟩
    let u : V := ⟨⟨a, ha⟩, by simpa [V] using h₁⟩
    let v : V := ⟨⟨b, hb⟩, by simpa [V] using h₂⟩
    have adj : G.Adj u v := by
      change (Cslib.Complexity.Karp.edgeGraph n es).Adj ⟨a, ha⟩ ⟨b, hb⟩
      rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => hab (congrArg Fin.val h), Or.inl he⟩
    right
    rcases (hne u v adj).lt_or_gt with h | h
    · exact ⟨_, ⟨v, u, adj.symm, h, rfl⟩, by simp [represents, f, u, v]⟩
    · exact ⟨_, ⟨u, v, adj, h, rfl⟩, by simp [represents, f, u, v]⟩
  obtain ⟨L, R, hL, hl, hr, hg, he⟩ := collect es D good _ bits cover
  refine ⟨(C, L.toList, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      List.all_eq_true, Bool.or_eq_true, List.any_eq_true, Finset.mem_toList, Finset.length_toList]
    have hD : D.card = S.card := Finset.card_map _
    refine ⟨⟨⟨hc, (Finset.card_le_card hL).trans (hD.le.trans hk)⟩, he⟩, ?_⟩
    intro r hr s hs
    obtain ⟨u, v, huv, hv, rfl⟩ := hg r hr
    obtain ⟨w, z, hwz, hz, rfl⟩ := hg s hs
    simp only [agree, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, or_iff_not_imp_left, not_not]
    constructor
    · intro h
      have := hinj h
      subst w
      exact congrArg f (huniq _ _ _ huv hwz hv hz)
    · intro h
      exact hinj h ▸ hv
  · have hsize : n.size ≤ x.length := by
      obtain ⟨p, t, rfl, h, -⟩ := decoded_pair_parts hx
      rw [← (show decodeNat p = n from Option.some.inj h), ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, List.length_append,
        length_delimit]
      have := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
      omega
    have hes := decoded_middle_list_length_le hx
    have hcol := GraphColoring.Verification.witness_length_le C (2 * es.length) hcb
    rw [hcl] at hcol
    have hdel := list_nat_encode_length_le L.toList n.size fun v hv => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 (hL (Finset.mem_toList.1 hv))
      exact Nat.size_le_size a.isLt.le
    rw [Finset.length_toList] at hdel
    change (delimit (bitEncode C) ++ (delimit (bitEncode L.toList) ++ bitEncode R)).length ≤ _
    simp only [List.length_append, length_delimit]
    have h₁ := Nat.mul_le_mul hes (show 6 * (2 * es.length) + 3 ≤ 12 * x.length + 3 by omega)
    have h₂ := Nat.mul_le_mul (hl.trans hes) (show 2 * n.size + 1 ≤ 2 * x.length + 1 by omega)
    have h₃ := Nat.mul_le_mul hes (show 2 * (5 * n.size + 2) + 1 ≤ 10 * x.length + 5 by omega)
    nlinarith

/-! ## Polynomial-time verification on raw inputs -/

private def readEdge (e : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame e), decodeNat (afterFrame e))

private def readArc (r : List Bool) : Arc := (decodeNat (firstFrame r), readEdge (afterFrame r))

private def hitRaw (e v : List Bool) : Bool := hit (readEdge e) (decodeNat v)

private def representsRaw (e r : List Bool) : Bool := represents (readEdge e) (readArc r)

private def agreeRaw (r s : List Bool) : Bool := agree (readArc r) (readArc s)

private def edgeRaw (lr e : List Bool) : Bool :=
  anyF hitRaw e (firstFrame lr) || anyF representsRaw e (afterFrame lr)

private def colorInput (n es : List Bool) : List Bool :=
  delimit n ++ (delimit es ++ bitEncode (2 : ℕ))

private def raw (x w : List Bool) : Bool :=
  let es := firstFrame (afterFrame x)
  let lr := afterFrame w
  let rs := afterFrame lr
  GraphColoring.Verification.gcCheck (colorInput (firstFrame x) es) (firstFrame w) &&
    !frameLt (afterFrame (afterFrame x)) (firstFrame lr) && allF edgeRaw lr es &&
    allF (fun t r => allF agreeRaw r t) rs rs

/-- Both raw strings must decode, including the frames not examined by the local tests. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := FeedbackVertexSetInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && raw q.1 q.2

private theorem readEdge_eq {e : List Bool} {a : ℕ × ℕ} (h : bitDecode e = some a) :
    readEdge e = a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private theorem readArc_eq {r : List Bool} {a : Arc} (h : bitDecode r = some a) :
    readArc r = a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (readEdge_eq h₂)

private theorem colorInput_decode {N E : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hn : bitDecode (α := ℕ) N = some n) (he : bitDecode E = some es) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (colorInput N E) = some (n, es, 2) := by
  simp only [colorInput, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hn, he, bitDecode_bitEncode, Option.map_some]

private theorem verify_eq {x w : List Bool} {i : FeedbackVertexSetInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨C, L, R⟩ := c
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  obtain ⟨hc, hlr⟩ := decode_pair_fields hw
  obtain ⟨hl, hr⟩ := decode_pair_fields hlr
  have hcolor : GraphColoring.Verification.gcCheck
      (colorInput (firstFrame x) (firstFrame (afterFrame x))) (firstFrame w) =
      GraphColoring.Verification.ok n 2 es C := by
    rw [GraphColoring.Verification.gcCheck, colorInput_decode hn he, hc]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, raw, check, hcolor,
    frameLt_decode hl, Option.some.inj hk]
  congr 1
  · congr 1
    refine allF_decode he fun e a ha => ?_
    unfold edgeRaw
    congr 1
    · refine anyF_decode hl fun v b hb => ?_
      simp only [hitRaw, readEdge_eq ha, Option.some.inj hb]
    · refine anyF_decode hr fun r b hb => ?_
      simp only [representsRaw, readEdge_eq ha, readArc_eq hb]
  · refine allF_decode hr fun r a ha => allF_decode hr fun s b hb => ?_
    simp only [agreeRaw, readArc_eq ha, readArc_eq hb]

private theorem polyRaw {X W : List Bool → List Bool} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => raw (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have child := F.comp F
  have parent := (F.comp A).comp F
  have child' := A.comp F
  have parent' := (A.comp A).comp F
  have hhit : IsPolyTime fun s => hitRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq child A) (polyNatEq (F.comp A) A)
  have hrep : IsPolyTime fun s => representsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.and (polyNatEq child child') (polyNatEq (F.comp A) parent'))
      (combine Bool.and (polyNatEq (F.comp A) child') (polyNatEq child parent'))
  have hagree : IsPolyTime fun s => agreeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.or (polyNotB (polyNatEq child child'))
      (polyNatEq parent parent')) (combine Bool.or (polyNotB (polyNatEq parent child'))
        (polyNatLt ((A.comp A).comp A) ((F.comp A).comp A)))
  have hedge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyAnyF hhit A (F.comp F)) (polyAnyF hrep A (F.comp A))
  have hrow : IsPolyTime fun s => allF agreeRaw (afterFrame s) (firstFrame s) :=
    polyAllF hagree A F
  have hE := (hx.comp A).comp F
  have hR := (hw.comp A).comp A
  have htwo := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (bitEncode (2 : ℕ))
  have hcolor := (StreamScan.polyPair (polyPack (hx.comp F) (polyPack hE htwo))
    (hw.comp F)).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hbudget := polyNotB (polyFrameLt ((hx.comp A).comp A) ((hw.comp A).comp F))
  exact combine Bool.and (combine Bool.and (combine Bool.and hcolor hbudget)
    (polyAllF hedge (hw.comp A) hE)) (polyAllF (P := fun t r => allF agreeRaw r t) hrow hR hR)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hes := polyDecodable_list hp
  have hi : PolyDecodable FeedbackVertexSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hes polyDecodable_nat)
  have harcs := polyDecodable_list (polyDecodable_prod polyDecodable_nat hp)
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod hes (polyDecodable_prod (polyDecodable_list polyDecodable_nat) harcs)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyRaw hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have pair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- Bipartite feedback vertex set has a quadratic witness bound and a polynomial-time verifier
that is sound even on longer witnesses. -/
public theorem exists_verifier :
    ∃ V : List Bool × List Bool → Bool, IsPolyTime V ∧
      (∀ x, feedbackVertexSetBipartiteDec x →
        ∃ w : List Bool, w.length ≤ 64 * (x.length + 1) ^ 2 ∧ V (x, w)) ∧
      ∀ x w, V (x, w) → feedbackVertexSetBipartiteDec x := by
  classical
  refine ⟨verify, polyVerify, ?_, ?_⟩
  · intro x h
    cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
    | none => simp [feedbackVertexSetBipartiteDec, hx] at h
    | some i =>
      obtain ⟨n, es, K⟩ := i
      simp only [feedbackVertexSetBipartiteDec, hx, decide_eq_true_eq] at h
      obtain ⟨c, hc, hlen⟩ := check_complete hx h.1 h.2
      exact ⟨bitEncode c, hlen, (verify_eq hx (bitDecode_bitEncode c)).trans hc⟩
  · intro x w h
    cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
    | none => simp [verify, hx] at h
    | some i =>
      simp only [feedbackVertexSetBipartiteDec, hx, decide_eq_true_eq]
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some c => exact check_sound ((verify_eq hx hw).symm.trans h)

/-- **FEEDBACK VERTEX SET on bipartite graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetBipartite_mem_NP :
    feedbackVertexSetBipartiteDec ∈ Cslib.Complexity.NP := by
  obtain ⟨V, hp, hc, hs⟩ := exists_verifier
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, V, hp, fun x => ⟨?_, ?_⟩⟩
  · simpa using hc x
  · exact fun ⟨w, _, h⟩ => hs x w h

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
