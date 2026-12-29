/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DomaticNumberCircularArcDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Finset.Sort

/-!
# DOMATIC NUMBER of circular-arc graphs belongs to NP

The binary vertex count can be exponential in the input length. The certificate lists arcs
only for edge endpoints. If some vertex is missing, it is isolated, so the threshold must be
one. Its arc leaves a gap in the listed family: the verifier checks such a gap, which can be
stretched to accommodate arbitrarily many isolated vertices. Ranks of the listed endpoints
and the gap suffice, since two closed arcs meet exactly when one contains the other's start.

In the full case we certify enumerations of vertices and colours by stars: the edges `(j,t)`
for `j < t` form a simple graph with `t` edges. This lets the same GRAPH COLORING verifier
check both input simplicity and the absence of duplicate enumeration entries.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DomaticNumberCircularArc

open DomaticNumber (DomaticNumberInstance Graph DomaticNumberFeasible)
open CircularArcColoring (OnArc)
open GraphColoring.Verification
open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)
open DecodedInputTests

private abbrev Edges := List (ℕ × ℕ)

private def Simple (n : ℕ) (es : Edges) := GraphColoring.WellFormed (n, es, n)

-- The edge list itself supplies the colours of its endpoints under the identity colouring.
private theorem simple_iff (n : ℕ) (es : Edges) : ok n n es es = true ↔ Simple n es := by
  refine ⟨fun h => (sound h).1, fun ⟨hd, he⟩ => ?_⟩
  have hr : recs es es = es.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using recs_map es id
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, single_iff, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, em _⟩, fun e h => ?_⟩, hd.imp_of_mem fun {e f} h h' hne => ?_⟩
  · obtain ⟨ha, hb, hc, -⟩ := he e h
    exact ⟨ha, hb, ha, hb, hc, hc⟩
  · rw [pairOk_iff]
    exact ⟨fun h => hne (Prod.ext h.1 h.2), fun p => (he e h).2.2.2
      ((Prod.ext p.2 p.1 : (e.2, e.1) = f).symm ▸ h'), id, id, id, id⟩

/-! ### The certificate relation -/

private abbrev Row := (ℕ × ℕ) × ℕ × ℕ
private abbrev Cert := ℕ × ℕ × Edges × Edges × List Row

private def Star (t B : ℕ) (S : Edges) : Prop :=
  Simple B S ∧ S.length = t ∧ ∀ e ∈ S, e.1 < t ∧ e.2 = t

private def Seen (R : List Row) (u : ℕ) : Prop := ∃ r ∈ R, r.1.1 = u

private def Link (E : Edges) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

private def Hit (a b : ℕ × ℕ) : Prop := OnArc a b.1 ∨ OnArc b a.1

private def Valid (n : ℕ) (E : Edges) (K B gap : ℕ) (V J : Edges) (R : List Row) : Prop :=
  Simple n E ∧ 0 < K ∧ K ≤ n ∧
  (∀ e ∈ E, Seen R e.1 ∧ Seen R e.2) ∧
  (∀ r ∈ R, r.1.1 < n ∧ r.1.2 < K) ∧
  (∀ r ∈ R, ∀ s ∈ R,
    (r.1.1 = s.1.1 → r.1.2 = s.1.2) ∧
    (r.1.1 ≠ s.1.1 → (Link E r.1.1 s.1.1 ↔ Hit r.2 s.2))) ∧
  ((K = 1 ∧ ∀ r ∈ R, ¬ OnArc r.2 gap) ∨
    (Star n B V ∧ Star K B J ∧ (∀ e ∈ V, Seen R e.1) ∧
      ∀ r ∈ R, ∀ j ∈ J, ∃ s ∈ R, s.1.2 = j.1 ∧ (s.1.1 = r.1.1 ∨ Link E s.1.1 r.1.1)))

private def Accept (i : DomaticNumberInstance) (w : Cert) : Prop :=
  Valid i.1 i.2.1 i.2.2 w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2

/-! ### Checking formulas on the decoded fields

A field reader need not canonicalise a payload. Under a bounded quantifier the context
is extended with the raw payload of one element, as a framed pair. -/

private theorem testArc {A : Type} [BitstringEncoding A] {a : A → ℕ × ℕ} {u : A → ℕ}
    (ha : Reads a) (hu : Reads u) : Checks (fun x => OnArc (a x) (u x)) := by
  have l := (Checks.lt hu ha.fst).not
  have r := (Checks.lt ha.snd hu).not
  have d := (Checks.lt ha.snd ha.fst).not
  simpa only [OnArc, ite_prop_iff_and, not_lt] using (d.imp (l.and r)).and (d.not.imp (l.or r))

private theorem testAccept : Checks (fun z : DomaticNumberInstance × Cert => Accept z.1 z.2) := by
  simp only [Accept, Valid, Star, Seen, Link, Hit, ← simple_iff, ne_eq, ← not_lt,
    iff_iff_implies_and_implies]
  repeat' first
    | exact Reads.self
    | exact Reads.const (0 : ℕ)
    | exact Reads.const (1 : ℕ)
    | apply Reads.fst
    | apply Reads.snd
    | apply Checks.colour
    | apply Checks.lengthEq
    | apply Checks.all
    | apply Checks.any
    | apply Checks.edge
    | apply testArc
    | apply Checks.eq
    | apply Checks.lt
    | apply Checks.and
    | apply Checks.or
    | apply Checks.not
    | apply Checks.imp

/-! ### Reconstructing the graph -/

private theorem star_mem {t B : ℕ} {S : Edges} (h : Star t B S) {j : ℕ} (hj : j < t) :
    (j, t) ∈ S := by
  have hd : (S.map Prod.fst).Nodup := h.1.1.map_on fun x hx y hy he =>
    Prod.ext he ((h.2.2 x hx).2.trans (h.2.2 y hy).2.symm)
  have he : (S.map Prod.fst).toFinset = Finset.range t := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact Finset.mem_range.mpr (h.2.2 e he).1
    · rw [List.toFinset_card_of_nodup hd, List.length_map, h.2.1, Finset.card_range]
  have hm := Finset.mem_range.mpr hj
  rw [← he] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rwa [← (h.2.2 e he).2, Prod.mk.eta]

private theorem start_on (a : ℕ × ℕ) : OnArc a a.1 := by
  unfold OnArc
  split <;> omega

private theorem hit_iff {L : ℕ} {a b : ℕ × ℕ} (ha : a.1 < L) (hb : b.1 < L) :
    Hit a b ↔ ∃ p < L, OnArc a p ∧ OnArc b p := by
  constructor
  · rintro (h | h)
    · exact ⟨_, hb, h, start_on b⟩
    · exact ⟨_, ha, start_on a, h⟩
  · rintro ⟨p, -, h, k⟩
    unfold Hit OnArc at *
    split_ifs at * <;> omega

private theorem model_iff {i : DomaticNumberInstance} : IsCircularArcGraph i ↔
    ∃ a : Fin i.1 → ℕ × ℕ, ∀ u v : Fin i.1, u ≠ v → (Link i.2.1 u v ↔ Hit (a u) (a v)) := by
  constructor
  · rintro ⟨L, a, h, e⟩
    refine ⟨a, fun u v huv => ?_⟩
    rw [hit_iff (h u).1 (h v).1, ← e u v huv]
    exact ⟨fun l => ⟨huv, l⟩, fun l => l.2⟩
  · rintro ⟨a, e⟩
    let f := fun v => max (a v).1 (a v).2
    let L := Finset.univ.sup f + 1
    have h : ∀ v, (a v).1 < L ∧ (a v).2 < L := by
      intro v
      have h : f v < L := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ v))
      exact max_lt_iff.mp h
    refine ⟨L, a, h, fun u v huv => ?_⟩
    rw [← hit_iff (h u).1 (h v).1, ← e u v huv]
    exact ⟨fun l => l.2, fun l => ⟨huv, l⟩⟩

-- Insert a block of fresh points immediately before g, keeping the old cyclic order.
private def stretch (g n : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  (if a.1 < g then a.1 else a.1 + n, if a.2 < g then a.2 else a.2 + n)

private theorem hit_stretch (g n : ℕ) (a b : ℕ × ℕ) :
    Hit (stretch g n a) (stretch g n b) ↔ Hit a b := by
  have h (a b : ℕ × ℕ) : OnArc (stretch g n a) (stretch g n b).1 ↔ OnArc a b.1 := by
    simp only [stretch, OnArc]
    split_ifs <;> omega
  exact or_congr (h a b) (h b a)

private theorem miss_stretch {g n : ℕ} {a : ℕ × ℕ} (h : ¬ OnArc a g) (v : Fin n) :
    ¬ Hit (stretch g n a) (g + v.val, g + v.val) := by
  simp only [Hit, stretch, OnArc] at *
  split_ifs at * <;> omega

private theorem checked_sound {n K B g : ℕ} {E V J : Edges} {R : List Row}
    (h : Valid n E K B g V J R) :
    WellFormed (n, E, K) ∧ DomaticNumberFeasible (n, E, K) := by
  classical
  obtain ⟨he, hk, hkn, hc, hr, hp, mode⟩ := h
  have hseen {u v : ℕ} (hl : Link E u v) : Seen R u ∧ Seen R v := by
    rcases hl with h | h
    · exact hc _ h
    · exact (hc _ h).symm
  have hfull (hs : Star n B V) (hv : ∀ e ∈ V, Seen R e.1) (v : Fin n) : Seen R v :=
    hv _ (star_mem hs v.isLt)
  have hgap (v : Fin n) (hv : ¬ Seen R v) : ∀ r ∈ R, ¬ OnArc r.2 g := by
    rcases mode with h | h
    · exact h.2
    · exact absurd (hfull h.1 h.2.2.1 v) hv
  have pick (v : Fin n) : ∃ r : Row, Seen R v → r ∈ R ∧ r.1.1 = v := by
    by_cases hv : Seen R v
    · obtain ⟨r, hm, he⟩ := hv
      exact ⟨r, fun _ => ⟨hm, he⟩⟩
    · exact ⟨default, fun h => absurd h hv⟩
  choose row hrow using pick
  refine ⟨⟨⟨he, hk, hkn⟩, model_iff.mpr ?_⟩, ?_⟩
  · let a := fun v : Fin n => if Seen R v then stretch g n (row v).2 else (g + v.val, g + v.val)
    refine ⟨a, fun (u v : Fin n) huv => ?_⟩
    change Link E u v ↔ Hit (a u) (a v)
    have ne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    by_cases hu : Seen R u <;> by_cases hv : Seen R v
    · obtain ⟨mu, eu⟩ := hrow u hu
      obtain ⟨mv, ev⟩ := hrow v hv
      simp only [a, hu, hv, ↓reduceIte, hit_stretch]
      exact eu ▸ ev ▸ (hp _ mu _ mv).2 (by rwa [eu, ev])
    · simp only [a, hu, hv, ↓reduceIte]
      exact iff_of_false (fun l => hv (hseen l).2)
        (miss_stretch (hgap v hv _ (hrow u hu).1) v)
    · simp only [a, hu, hv, ↓reduceIte]
      exact iff_of_false (fun l => hu (hseen l).1)
        (fun l => miss_stretch (hgap u hu _ (hrow v hv).1) u (Or.symm l))
    · refine iff_of_false (fun l => hu (hseen l).1) ?_
      simp only [a, hu, hv, ↓reduceIte, Hit, OnArc]
      split_ifs <;> omega
  · rcases mode with ⟨rfl, -⟩ | ⟨hs, hj, hv, hd⟩
    · exact ⟨1, le_rfl, fun _ => 0, fun j _ => Or.inl (Subsingleton.elim _ j)⟩
    · have hm (v : Fin n) := hrow v (hfull hs hv v)
      let c := fun v : Fin n => (⟨(row v).1.2, (hr _ (hm v).1).2⟩ : Fin K)
      refine ⟨K, le_rfl, c, fun j v => ?_⟩
      obtain ⟨s, hms, ec, link⟩ := hd _ (hm v).1 _ (star_mem hj j.isLt)
      let u : Fin n := ⟨s.1.1, (hr s hms).1⟩
      have hcol : c u = j := Fin.ext (((hp _ (hm u).1 s hms).1 (hm u).2).trans ec)
      by_cases huv : u = v
      · exact Or.inl (huv ▸ hcol)
      · rw [(hm v).2] at link
        exact Or.inr ⟨u, hcol, huv, link.resolve_left (fun h => huv (Fin.ext h))⟩

/-! ### Building a certificate -/

private def spokes (t : ℕ) : Edges := (List.range t).map fun j => (j, t)

private theorem star_spokes {t B : ℕ} (ht : t < B) : Star t B (spokes t) := by
  have h (e : ℕ × ℕ) (he : e ∈ spokes t) : e.1 < t ∧ e.2 = t := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    exact ⟨List.mem_range.mp hj, rfl⟩
  refine ⟨⟨List.nodup_range.map (fun _ _ he => (Prod.mk.inj he).1), fun e he => ?_⟩,
    by simp [spokes], h⟩
  obtain ⟨hl, r⟩ := h e he
  exact ⟨hl.trans ht, r.symm ▸ ht, hl.ne.trans_eq r.symm, fun hr =>
    hl.ne (h (e.2, e.1) hr).2⟩

-- Only the order of the endpoints and one extra point p will be tested.
private theorem compress {n : ℕ} (D : Finset (Fin n)) (a : Fin n → ℕ × ℕ) (p : ℕ) :
    ∃ b : Fin n → ℕ × ℕ, ∃ g : ℕ, g ≤ 2 * D.card ∧
      (∀ v ∈ D, (b v).1 ≤ 2 * D.card ∧ (b v).2 ≤ 2 * D.card) ∧
      (∀ v ∈ D, OnArc (b v) g ↔ OnArc (a v) p) ∧
      ∀ u ∈ D, ∀ v ∈ D, Hit (b u) (b v) ↔ Hit (a u) (a v) := by
  let S := insert p (D.image (fun v => (a v).1) ∪ D.image (fun v => (a v).2))
  have hc : S.card ≤ 2 * D.card + 1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
      Finset.card_image_le)
  have hp : p ∈ S := Finset.mem_insert_self _ _
  have l (v) (hv : v ∈ D) : (a v).1 ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))
  have r (v) (hv : v ∈ D) : (a v).2 ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))
  let e := (S.orderIsoOfFin rfl).symm
  let rank := fun x => if hx : x ∈ S then (e ⟨x, hx⟩).val else 0
  have small (x) (hx : x ∈ S) : rank x ≤ 2 * D.card := by
    rw [show rank x = (e ⟨x, hx⟩).val from dite_eq_left hx]
    exact Nat.le_of_lt_succ ((e ⟨x, hx⟩).isLt.trans_le hc)
  have cmp {x y} (hx : x ∈ S) (hy : y ∈ S) : rank x ≤ rank y ↔ x ≤ y := by
    simp only [rank, dite_eq_left hx, dite_eq_left hy]
    exact e.le_iff_le
  let b := fun v => (rank (a v).1, rank (a v).2)
  have arc (v) (hv : v ∈ D) (x) (hx : x ∈ S) : OnArc (b v) (rank x) ↔ OnArc (a v) x := by
    simp only [b, OnArc, cmp (l v hv) (r v hv), cmp (l v hv) hx, cmp hx (r v hv)]
  exact ⟨b, rank p, small p hp, fun v hv => ⟨small _ (l v hv), small _ (r v hv)⟩,
    fun v hv => arc v hv p hp, fun u hu v hv =>
      or_congr (arc u hu _ (l v hv)) (arc v hv _ (l u hu))⟩

-- Merge any surplus blocks into the first block.
private theorem colours {n K : ℕ} {E : Edges} (hk : 0 < K)
    (h : DomaticNumberFeasible (n, E, K)) :
    ∃ c : Fin n → Fin K, ∀ v j, ∃ u, c u = j ∧ (u = v ∨ Link E u v) := by
  obtain ⟨k, hle, f, h⟩ := h
  let c := fun v => if hv : (f v).val < K then (⟨(f v).val, hv⟩ : Fin K) else ⟨0, hk⟩
  refine ⟨c, fun v j => ?_⟩
  let j' : Fin k := ⟨j.val, j.isLt.trans_le hle⟩
  have eq (u) (hu : f u = j') : c u = j := by simp [c, hu, j', j.isLt]
  rcases h j' v with hv | ⟨u, hu, adj⟩
  · exact ⟨v, eq v hv, Or.inl rfl⟩
  · exact ⟨u, eq u hu, Or.inr adj.2⟩

private theorem build_cert {n K : ℕ} {E : Edges} (hw : WellFormed (n, E, K))
    (hf : DomaticNumberFeasible (n, E, K)) :
    ∃ B g v j R, Valid n E K B g (spokes v) (spokes j) R ∧
      B ≤ 2 * E.length + 1 ∧ g ≤ 4 * E.length ∧ v ≤ 2 * E.length ∧ j ≤ 2 * E.length ∧
      R.length ≤ 2 * E.length ∧ ∀ r ∈ R,
        r.1.1 < n ∧ r.1.2 < n ∧ r.2.1 ≤ 4 * E.length ∧ r.2.2 ≤ 4 * E.length := by
  classical
  obtain ⟨⟨he, hk, hkn⟩, ha⟩ := hw
  change Simple n E at he
  change 0 < K at hk
  change K ≤ n at hkn
  obtain ⟨a, ha⟩ := model_iff.mp ha
  change Fin n → ℕ × ℕ at a
  change ∀ u v : Fin n, u ≠ v → (Link E u v ↔ Hit (a u) (a v)) at ha
  obtain ⟨c, hc⟩ := colours hk hf
  let ends := (E.map Prod.fst ++ E.map Prod.snd).toFinset
  let D := Finset.univ.filter (fun v : Fin n => v.val ∈ ends)
  have bound : D.card ≤ 2 * E.length := by
    have sub : D.image Fin.val ⊆ ends := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hu).2
    rw [← Finset.card_image_of_injective D Fin.val_injective]
    exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans
      (by simp [two_mul]))
  have edge (e) (h : e ∈ E) :
      (⟨e.1, (he.2 e h).1⟩ : Fin n) ∈ D ∧ (⟨e.2, (he.2 e h).2.1⟩ : Fin n) ∈ D := by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, ends, List.mem_toFinset,
      List.mem_append]
    exact ⟨Or.inl (List.mem_map.mpr ⟨e, h, rfl⟩), Or.inr (List.mem_map.mpr ⟨e, h, rfl⟩)⟩
  have mode : ∃ p, (K = 1 ∧ ∀ v ∈ D, ¬ OnArc (a v) p) ∨ ∀ v, v ∈ D := by
    by_cases h : ∀ v, v ∈ D
    · exact ⟨0, Or.inr h⟩
    obtain ⟨w, hw⟩ := not_forall.mp h
    have isolated (u : Fin n) : ¬ Link E u w := by
      rintro (h | h)
      · exact hw (edge _ h).2
      · exact hw (edge _ h).1
    have unique (j : Fin K) : c w = j := by
      obtain ⟨u, hu, h | h⟩ := hc w j
      · exact h ▸ hu
      · exact absurd h (isolated u)
    refine ⟨(a w).1, Or.inl ⟨?_, fun v hv h => isolated v
      ((ha v w (fun e => hw (e ▸ hv))).mpr (Or.inl h))⟩⟩
    by_contra! hne
    have e := (unique ⟨0, hk⟩).symm.trans (unique ⟨1, by omega⟩)
    exact zero_ne_one (congrArg Fin.val e)
  obtain ⟨p, mode⟩ := mode
  obtain ⟨b, g, hg, hb, hgap, hit⟩ := compress D a p
  let row : Fin n → Row := fun u => ((u.val, (c u).val), b u)
  let R := D.toList.map row
  have mem (u) (hu : u ∈ D) : row u ∈ R :=
    List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩
  have rows {r} (hr : r ∈ R) : ∃ u ∈ D, row u = r := by
    simpa only [R, List.mem_map, Finset.mem_toList] using hr
  refine ⟨D.card + 1, g, D.card, min K D.card, R, ⟨he, hk, hkn, ?_, ?_, ?_, ?_⟩,
    by omega, by omega, bound, le_trans (min_le_right _ _) bound, by simpa [R] using bound, ?_⟩
  · intro e h
    obtain ⟨hu, hv⟩ := edge e h
    exact ⟨⟨_, mem _ hu, rfl⟩, ⟨_, mem _ hv, rfl⟩⟩
  · intro r h
    obtain ⟨u, -, rfl⟩ := rows h
    exact ⟨u.isLt, (c u).isLt⟩
  · intro r hr s hs
    obtain ⟨u, hu, rfl⟩ := rows hr
    obtain ⟨v, hv, rfl⟩ := rows hs
    refine ⟨fun h => congrArg (fun w => (c w).val) (Fin.ext h), fun h => ?_⟩
    exact (ha u v (fun e => h (congrArg Fin.val e))).trans (hit u hu v hv).symm
  · rcases mode with ⟨hk, miss⟩ | full
    · refine Or.inl ⟨hk, fun r hr => ?_⟩
      obtain ⟨u, hu, rfl⟩ := rows hr
      exact fun h => miss u hu ((hgap u hu).mp h)
    · have hd : D.card = n := by
        rw [Finset.eq_univ_of_forall full, Finset.card_univ, Fintype.card_fin]
      rw [hd, min_eq_left hkn]
      have hv := star_spokes (Nat.lt_succ_self n)
      have hj := star_spokes (Nat.lt_succ_of_le hkn)
      refine Or.inr ⟨hv, hj, fun e he => ?_, fun r hr j h => ?_⟩
      · exact ⟨row ⟨e.1, (hv.2.2 e he).1⟩, mem _ (full _), rfl⟩
      · obtain ⟨u, -, rfl⟩ := rows hr
        obtain ⟨v, eq, hv⟩ := hc u ⟨j.1, (hj.2.2 j h).1⟩
        exact ⟨row v, mem v (full v), congrArg Fin.val eq, hv.imp_left (congrArg Fin.val)⟩
  · intro r h
    obtain ⟨u, hu, rfl⟩ := rows h
    obtain ⟨hl, hr⟩ := hb u hu
    exact ⟨u.isLt, (c u).isLt.trans_le hkn, hl.trans (by omega), hr.trans (by omega)⟩

/-! ### Size on the actual bit string -/

private theorem bounded_cert {x : List Bool} {n K : ℕ} {E : Edges}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hf : DomaticNumberFeasible (n, E, K)) :
    ∃ w, Accept (n, E, K) w ∧ (bitEncode w).length ≤ 200 * (x.length + 1) ^ 2 := by
  have hm : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      show decodeNat p = n from Option.some.inj hp, BinaryNatEncoding.length_encodeNat] at h
    rw [List.length_append, length_delimit]
    omega
  obtain ⟨B, g, v, j, R, valid, hB, hg, hv, hj, hR, rows⟩ := build_cert hw hf
  refine ⟨(B, g, spokes v, spokes j, R), valid, ?_⟩
  have stars (t : ℕ) (ht : t ≤ 2 * E.length) :
      (bitEncode (spokes t)).length ≤ 2 * x.length * (12 * x.length + 9) := by
    refine (length_bitEncode_list_le (m := 6 * x.length + 4) ?_).trans ?_
    · intro e h
      obtain ⟨hl, he⟩ := (star_spokes (Nat.lt_succ_self t)).2.2 e h
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have := size_le_self e.1
      have := size_le_self e.2
      omega
    · rw [show (spokes t).length = t by simp [spokes]]
      exact Nat.mul_le_mul (by omega) (by omega)
  have br : (bitEncode R).length ≤ 2 * x.length * (2 * (18 * x.length + 10) + 1) := by
    refine (length_bitEncode_list_le (m := 18 * x.length + 10) ?_).trans
      (Nat.mul_le_mul_right _ (hR.trans (Nat.mul_le_mul_left 2 hm)))
    intro r hr
    obtain ⟨hu, hc, ha, hb⟩ := rows r hr
    have := Nat.size_le_size hu.le
    have := Nat.size_le_size hc.le
    have := size_le_self r.2.1
    have := size_le_self r.2.2
    rw [length_bitEncode_prod, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have bv := stars v hv
  have bj := stars j hj
  have bB := size_le_self B
  have bg := size_le_self g
  change (delimit (bitEncode B) ++ (delimit (bitEncode g) ++ (delimit (bitEncode (spokes v)) ++
    (delimit (bitEncode (spokes j)) ++ bitEncode R)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **DOMATIC NUMBER of circular-arc graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem domaticNumberCircularArc_mem_NP :
    domaticNumberCircularArcDec ∈ Cslib.Complexity.NP := by
  have pn := polyDecodable_nat
  have pp := polyDecodable_prod pn pn
  have pe := polyDecodable_list pp
  have pi : PolyDecodable DomaticNumberInstance := polyDecodable_prod pn (polyDecodable_prod pe pn)
  have pc : PolyDecodable Cert := polyDecodable_prod pn (polyDecodable_prod pn
    (polyDecodable_prod pe (polyDecodable_prod pe (polyDecodable_list (polyDecodable_prod pp pp)))))
  refine mem_NP_of_checks (check := Accept)
    (good := fun i => WellFormed i ∧ DomaticNumberFeasible i)
    pi pc (Polynomial.C 200 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    testAccept (fun i c h => ?_) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := DomaticNumberInstance) x <;> simp [domaticNumberCircularArcDec, hx]
  · obtain ⟨n, E, K⟩ := i
    obtain ⟨B, g, V, J, R⟩ := c
    exact checked_sound (B := B) (g := g) (V := V) (J := J) (R := R) h
  · obtain ⟨n, E, K⟩ := i
    simpa using bounded_cert hx h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.DomaticNumberCircularArc
