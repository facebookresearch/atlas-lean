/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthCocomparabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# TREEWIDTH OF COCOMPARABILITY GRAPHS belongs to NP

The vertex count is in binary, so we construct certificates using only endpoints of input edges.
Every other vertex is isolated. There is one row per endpoint: its label, rank and
other bag members, as in `Treewidth.treewidthAtMost_of_rankedBags`. A list of ordered pairs of
endpoints orients the non-adjacent pairs of endpoints transitively. The orientation extends to
all vertices by putting the isolated vertices above every endpoint, in their natural order, so
the complement is a comparability graph. The graph colouring verifier with one colour per vertex
checks the input edge list. The verifier loops only over supplied lists.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCocomparability

open Treewidth MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MaximumLeafSpanningTree (ascending ascending_iff length_encode_list_le)
open GraphColoring.Verification (ok)
open DecodedInputTests

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × List ℕ
private abbrev Cert := Pairs × List Row × Pairs

private def keyed (R : List Row) (v : ℕ) : Prop :=
  ∃ r ∈ R, r.1 = v

private def rowCheck (k : ℕ) (E : Pairs) (R : List Row) (r : Row) : Prop :=
  r.2.2.length ≤ k ∧
  (∀ s ∈ R, joins E r.1 s.1 → s.1 ∈ r.2.2 ∨ r.1 ∈ s.2.2) ∧
  (r.2.2.length = 0 ∨ ∃ p ∈ R, p.2.1 < r.2.1 ∧ ∀ a ∈ r.2.2, a = p.1 ∨ a ∈ p.2.2)

private def orientCheck (E : Pairs) (R : List Row) (P : Pairs) : Prop :=
  (∀ e ∈ P, (e.1 < e.2 ∨ e.2 < e.1) ∧ ¬ joins E e.1 e.2) ∧
  (∀ e ∈ P, ∀ f ∈ P, e.2 = f.1 → (e.1, f.2) ∈ P) ∧
  ∀ r ∈ R, ∀ s ∈ R, r.1 < s.1 → joins E r.1 s.1 ∨ (r.1, s.1) ∈ P ∨ (s.1, r.1) ∈ P

private def check (i : TreewidthInstance) (c : Cert) : Prop :=
  ok i.1 i.1 i.2.1 c.1 = true ∧
  (c.2.1.length = 0 ∨ ascending Prod.fst c.2.1 (i.1, 0, []) = true) ∧
  (∀ e ∈ i.2.1, keyed c.2.1 e.1 ∧ keyed c.2.1 e.2) ∧
  (∀ r ∈ c.2.1, rowCheck i.2.2 i.2.1 c.2.1 r) ∧
  orientCheck i.2.1 c.2.1 c.2.2

variable {n k : ℕ} {E : Pairs}

private theorem joins_comm {a b : ℕ} : joins E a b ↔ joins E b a := by
  unfold joins
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨Ne.symm h, h'.symm⟩

/-! ### Soundness -/

private theorem sound {c : Cert} (h : check (n, E, k) c) :
    CocomparabilityWellFormed (n, E, k) ∧ TreewidthFeasible (n, E, k) := by
  classical
  obtain ⟨C, R, P⟩ := c
  obtain ⟨hgc, hasc, hcov, rows, hP₁, hP₂, hP₃⟩ := h
  dsimp only at hasc hcov rows hP₁ hP₂ hP₃
  have keys : (R.map Prod.fst).Pairwise (· < ·) ∧ ∀ r ∈ R, r.1 < n := by
    rcases hasc with h0 | ha
    · simp [List.length_eq_zero_iff.mp h0]
    · exact (ascending_iff.mp ha).2
  let G := Cslib.Complexity.Karp.edgeGraph n E
  let S (v : Fin n) : Prop := keyed R v.val
  have ends (u v : Fin n) (huv : G.Adj u v) : S u ∧ S v := by
    obtain ⟨-, he | he⟩ := (joins_iff u v).mpr huv
    · exact ⟨(hcov _ he).1, (hcov _ he).2⟩
    · exact ⟨(hcov _ he).2, (hcov _ he).1⟩
  have cov (v : Fin n) : ∃ r : Row, r.1 = v.val ∧ (S v → r ∈ R) ∧ (¬ S v → r.2.2 = []) := by
    by_cases hv : S v
    · obtain ⟨r, hr, hk⟩ := hv
      exact ⟨r, hk, fun _ => hr, fun h => (h ⟨r, hr, hk⟩).elim⟩
    · exact ⟨(v.val, 0, []), rfl, fun h => (hv h).elim, fun _ => rfl⟩
  choose row hkey hrow hempty using cov
  have fromRow (p : Row) (hp : p ∈ R) : ∃ v, S v ∧ row v = p := by
    let v : Fin n := ⟨p.1, keys.2 p hp⟩
    have hv : S v := ⟨p, hp, rfl⟩
    exact ⟨v, hv, List.inj_on_of_nodup_map (keys.1.imp ne_of_lt) (hrow v hv) hp (hkey v)⟩
  refine ⟨⟨(GraphColoring.Verification.sound hgc).1, ?_⟩, ?_⟩
  · -- The certificate orders the keyed vertices. All unkeyed vertices are isolated;
    -- put them above the keyed ones, in increasing order.
    let r (u v : Fin n) : Prop :=
      (S u ∧ S v ∧ (u.val, v.val) ∈ P) ∨ (S u ∧ ¬ S v) ∨ (¬ S u ∧ ¬ S v ∧ u < v)
    have hirr (u : Fin n) : ¬ r u u := by
      rintro (⟨-, -, h⟩ | ⟨h, h'⟩ | ⟨-, -, h⟩)
      · have := (hP₁ _ h).1
        omega
      · exact h' h
      · exact lt_irrefl _ h
    have htrans (a b c : Fin n) (hab : r a b) (hbc : r b c) : r a c := by
      rcases hab with ⟨ha, hb, hab⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hab⟩ <;>
        rcases hbc with ⟨hb', hc, hbc⟩ | ⟨hb', hc⟩ | ⟨hb', hc, hbc⟩
      · exact Or.inl ⟨ha, hc, hP₂ _ hab _ hbc rfl⟩
      · exact Or.inr (Or.inl ⟨ha, hc⟩)
      · exact absurd hb hb'
      · exact absurd hb' hb
      · exact absurd hb' hb
      · exact Or.inr (Or.inl ⟨ha, hc⟩)
      · exact absurd hb' hb
      · exact absurd hb' hb
      · exact Or.inr (Or.inr ⟨ha, hc, hab.trans hbc⟩)
    refine ⟨r, { irrefl := hirr, trans := htrans }, fun u v => ?_⟩
    change Gᶜ.Adj u v ↔ _
    rw [SimpleGraph.compl_adj]
    by_cases hu : S u <;> by_cases hv : S v
    · have hpair : (u ≠ v ∧ ¬ G.Adj u v) ↔ (u.val, v.val) ∈ P ∨ (v.val, u.val) ∈ P := by
        rw [← joins_iff]
        constructor
        · rintro ⟨hne, hj⟩
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · have h := hP₃ _ (hrow u hu) _ (hrow v hv) (by rw [hkey, hkey]; exact hlt)
            rw [hkey, hkey] at h
            exact h.resolve_left hj
          · have h := hP₃ _ (hrow v hv) _ (hrow u hu) (by rw [hkey, hkey]; exact hlt)
            rw [hkey, hkey] at h
            exact (h.resolve_left fun h' => hj (joins_comm.mp h')).symm
        · rintro (h | h)
          · obtain ⟨hlt, hj⟩ := hP₁ _ h
            exact ⟨fun e => by rw [e] at hlt; omega, hj⟩
          · obtain ⟨hlt, hj⟩ := hP₁ _ h
            exact ⟨fun e => by rw [e] at hlt; omega, fun h' => hj (joins_comm.mp h')⟩
      rw [hpair]
      simp only [r, hu, hv, not_true_eq_false, false_and, and_false, or_false, true_and]
    · have hne : u ≠ v := fun e => hv (e ▸ hu)
      exact ⟨fun _ => Or.inl (Or.inr (Or.inl ⟨hu, hv⟩)),
        fun _ => ⟨hne, fun h => hv (ends u v h).2⟩⟩
    · have hne : u ≠ v := fun e => hu (e ▸ hv)
      exact ⟨fun _ => Or.inr (Or.inr (Or.inl ⟨hv, hu⟩)),
        fun _ => ⟨hne, fun h => hu (ends u v h).1⟩⟩
    · simp only [r, hu, hv, false_and, not_false_eq_true, true_and, false_or]
      constructor
      · rintro ⟨hne, -⟩
        exact lt_or_gt_of_ne hne
      · rintro (h | h)
        · exact ⟨ne_of_lt h, fun h' => hu (ends u v h').1⟩
        · exact ⟨ne_of_gt h, fun h' => hu (ends u v h').1⟩
  · let B (v : Fin n) := Finset.univ.filter fun w : Fin n => w.val ∈ (row v).2.2
    have mem (v w : Fin n) : w ∈ B v ↔ w.val ∈ (row v).2.2 := by simp [B]
    refine treewidthAtMost_of_rankedBags (fun v => (row v).2.1) B ?_ ?_ ?_
    · intro v
      have hs : (B v).map Fin.valEmbedding ⊆ (row v).2.2.toFinset := by
        intro a ha
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp ha
        exact List.mem_toFinset.mpr ((mem v w).mp hw)
      have hcard := Finset.card_le_card hs
      rw [Finset.card_map] at hcard
      refine hcard.trans ((List.toFinset_card_le _).trans ?_)
      by_cases hv : S v
      · exact (rows _ (hrow v hv)).1
      · simp [hempty v hv]
    · intro u v huv
      obtain ⟨hu, hv⟩ := ends u v huv
      have hs := (rows _ (hrow u hu)).2.1 _ (hrow v hv)
      rw [hkey, hkey] at hs
      exact (hs ((joins_iff u v).mpr huv)).imp (mem u v).mpr (mem v u).mpr
    · intro v
      by_cases hv : S v
      swap
      · left
        simp [B, hempty v hv]
      rcases (rows _ (hrow v hv)).2.2 with h0 | ⟨p, hp, hlt, hs⟩
      · left
        simp [B, List.length_eq_zero_iff.mp h0]
      obtain ⟨u, -, rfl⟩ := fromRow p hp
      refine Or.inr ⟨u, hlt, fun w hw => Finset.mem_insert.mpr ?_⟩
      exact (hs _ ((mem v w).mp hw)).imp (fun e => Fin.ext (e.trans (hkey u))) (mem u w).mpr

/-! ### Completeness -/

-- If a nonempty subset of S lies in the bag of w (including w), then it also lies in the
-- restricted bag of some vertex of S whose rank is at most that of w.
private theorem restrict_parent (d : Fin n → ℕ) (B : Fin n → Finset (Fin n))
    (S : Finset (Fin n)) (hp : ∀ u, B u = ∅ ∨ ∃ p, d p < d u ∧ B u ⊆ insert p (B p))
    (w : Fin n) (X : Finset (Fin n)) (hXS : X ⊆ S) (hX : X ⊆ insert w (B w)) :
    X = ∅ ∨ ∃ q ∈ S, d q ≤ d w ∧ X ⊆ insert q ((B q).filter (· ∈ S)) := by
  classical
  suffices H : ∀ m, ∀ w, d w = m → X ⊆ insert w (B w) →
      X = ∅ ∨ ∃ q ∈ S, d q ≤ d w ∧ X ⊆ insert q ((B q).filter (· ∈ S)) from H _ w rfl hX
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w hm hX
  by_cases hwS : w ∈ S
  · refine Or.inr ⟨w, hwS, le_rfl, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp (hX hx) with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨h, hXS hx⟩))
  have hXB : X ⊆ B w := fun x hx => by
    rcases Finset.mem_insert.mp (hX hx) with h | h
    · exact absurd (h ▸ hXS hx) hwS
    · exact h
  rcases hp w with h0 | ⟨p, hlt, hsub⟩
  · exact Or.inl (Finset.subset_empty.mp (h0 ▸ hXB))
  · rcases ih (d p) (by omega) p rfl (hXB.trans hsub) with h | ⟨q, hq, hle, hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, by omega, hs⟩

private theorem pair_bound {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α} {b : β} {A B : ℕ} (ha : (bitEncode a).length ≤ A) (hb : (bitEncode b).length ≤ B) :
    (bitEncode (a, b)).length ≤ 2 * A + 1 + B := by
  change (delimit (bitEncode a) ++ bitEncode b).length ≤ _
  rw [List.length_append, length_delimit]
  omega

private theorem list_bound {α : Type} [BitstringEncoding α] {l : List α} {m B : ℕ}
    (hl : l.length ≤ m) (h : ∀ a ∈ l, (bitEncode a).length ≤ B) :
    (bitEncode l).length ≤ m * (2 * B + 1) :=
  (length_encode_list_le l h).trans (Nat.mul_le_mul_right _ hl)

private theorem small_nat {a M : ℕ} (h : a ≤ M) : (bitEncode a).length ≤ M := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.mpr (h.trans_lt Nat.lt_two_pow_self)

private theorem complete {x : List Bool} (hx : bitDecode x = some (n, E, k))
    (hw : CocomparabilityWellFormed (n, E, k)) (hf : TreewidthFeasible (n, E, k)) :
    ∃ c : Cert, check (n, E, k) c ∧ (bitEncode c).length ≤ 400 * (x.length + 1) ^ 3 := by
  classical
  let M := 2 * (x.length + 1)
  have hE := decoded_middle_list_length_le hx
  have hn : n.size ≤ M := by
    have hn : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
    rw [← hn, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    have := length_frames x
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (by unfold M; omega)
  have hsmall {a : ℕ} (ha : a ≤ n) : (bitEncode a).length ≤ M := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size ha).trans hn
  let G := Cslib.Complexity.Karp.edgeGraph n E
  obtain ⟨hwf, ord, hord, hcomp⟩ := hw
  have hcomp' (u v : Fin n) : (u ≠ v ∧ ¬ G.Adj u v) ↔ ord u v ∨ ord v u := by
    rw [← SimpleGraph.compl_adj]
    exact hcomp u v
  -- The colouring witness.
  have hg : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n E).colorable_of_fintype
  obtain ⟨C, hgc, hC, hb⟩ := GraphColoring.Verification.complete (K := n) hwf hg
  -- The endpoints of the input edges.
  let S : Finset (Fin n) := Finset.univ.filter fun v => ∃ e ∈ E, e.1 = v.val ∨ e.2 = v.val
  have hS (e : ℕ × ℕ) (he : e ∈ E) :
      (∃ v ∈ S, v.val = e.1) ∧ ∃ v ∈ S, v.val = e.2 := by
    have h := hwf.2 e he
    exact ⟨⟨⟨e.1, h.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inl rfl⟩, rfl⟩,
      ⟨⟨e.2, h.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inr rfl⟩, rfl⟩⟩
  have hSadj (u v : Fin n) (h : G.Adj u v) : u ∈ S ∧ v ∈ S := by
    obtain ⟨-, he | he⟩ := (joins_iff u v).mpr h
    · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, he, Or.inl rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, he, Or.inr rfl⟩⟩
    · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, he, Or.inr rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, he, Or.inl rfl⟩⟩
  have hScard : S.card ≤ 2 * E.length := by
    have hsub : S.map Fin.valEmbedding ⊆ (E.map Prod.fst ++ E.map Prod.snd).toFinset := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨-, e, he, h | h⟩ := Finset.mem_filter.mp hv
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, h⟩))
      · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h⟩))
    have := Finset.card_le_card hsub
    rw [Finset.card_map] at this
    exact this.trans ((List.toFinset_card_le _).trans (by simp [two_mul]))
  -- Ranked bags, cut down to the endpoints.
  obtain ⟨d, B, hd, hsize, hedge, hpar⟩ := TreewidthAtMost.rankedBags hf
  let B' (v : Fin n) := (B v).filter (· ∈ S)
  let L (v : Fin n) := (B' v).toList.map Fin.val
  let row (v : Fin n) : Row := (v.val, d v, L v)
  let V := (List.finRange n).filter (· ∈ S)
  let R := V.map row
  have hV (v : Fin n) : v ∈ V ↔ v ∈ S := by simp [V]
  have hR (v) (h : v ∈ S) : row v ∈ R := List.mem_map.mpr ⟨v, (hV v).mpr h, rfl⟩
  have hRlen : R.length ≤ M := by
    have hVlen : V.length = S.card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
      congr 1
      ext v
      simp
    simp only [R, List.length_map, hVlen]
    unfold M
    omega
  have listed (u v) (h : v ∈ B u) (hv : v ∈ S) : v.val ∈ L u :=
    List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨h, hv⟩), rfl⟩
  have unlisted (u : Fin n) (a : ℕ) (ha : a ∈ L u) : ∃ v ∈ B' u, v.val = a := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact ⟨v, Finset.mem_toList.mp hv, rfl⟩
  -- The orientation of the non-adjacent pairs of endpoints.
  let P : Pairs := ((S ×ˢ S).filter fun p => ord p.1 p.2).toList.map fun p => (p.1.val, p.2.val)
  have memP (u v : Fin n) (hu : u ∈ S) (hv : v ∈ S) (h : ord u v) : (u.val, v.val) ∈ P :=
    List.mem_map.mpr ⟨(u, v), Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, h⟩), rfl⟩
  have ofP (e) (he : e ∈ P) : ∃ u ∈ S, ∃ v ∈ S, ord u v ∧ e = (u.val, v.val) := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    obtain ⟨hp, ho⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
    exact ⟨p.1, hu, p.2, hv, ho, rfl⟩
  have hPlen : P.length ≤ M * M := by
    have h1 : P.length ≤ (S ×ˢ S).card := by
      simp only [P, List.length_map, Finset.length_toList]
      exact Finset.card_filter_le _ _
    rw [Finset.card_product] at h1
    have h2 : S.card * S.card ≤ M * M := Nat.mul_le_mul (by unfold M; omega) (by unfold M; omega)
    omega
  refine ⟨(C, R, P), ⟨hgc, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- The rows ascend.
    by_cases h : R.length = 0
    · exact Or.inl h
    refine Or.inr (ascending_iff.mpr ⟨fun e => h (List.length_eq_zero_iff.mpr e), ?_, ?_⟩)
    · change (R.map Prod.fst).Pairwise (· < ·)
      rw [List.pairwise_map, List.pairwise_map]
      exact (List.pairwise_lt_finRange n).filter _
    · intro s hs
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hs
      exact v.isLt
  · -- Every endpoint has a row.
    intro e he
    obtain ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := hS e he
    exact ⟨⟨row u, hR u hu, hu'⟩, ⟨row v, hR v hv, hv'⟩⟩
  · -- The rows.
    intro s hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    have hu : u ∈ S := (hV u).mp hu
    refine ⟨?_, ?_, ?_⟩
    · change (L u).length ≤ k
      simp only [L, List.length_map, Finset.length_toList]
      exact (Finset.card_filter_le _ _).trans (hsize u)
    · intro t ht hj
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      have hv : v ∈ S := (hV v).mp hv
      exact (hedge u v ((joins_iff u v).mp hj)).imp (fun h => listed u v h hv)
        (fun h => listed v u h hu)
    · rcases hpar u with h0 | ⟨p, hlt, hsub⟩
      · left
        simp [row, L, B', h0]
      have hsub' : B' u ⊆ insert p (B p) := (Finset.filter_subset _ _).trans hsub
      rcases restrict_parent d B S hpar p (B' u) (fun v hv => (Finset.mem_filter.mp hv).2)
          hsub' with h0 | ⟨q, hq, hle, hs⟩
      · left
        simp [row, L, h0]
      refine Or.inr ⟨row q, hR q hq, by change d q < d u; omega, fun a ha => ?_⟩
      obtain ⟨v, hv, rfl⟩ := unlisted u a ha
      rcases Finset.mem_insert.mp (hs hv) with h | h
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr h, rfl⟩)
  · -- The orientation is irreflexive and avoids edges.
    intro e he
    obtain ⟨u, -, v, -, ho, rfl⟩ := ofP e he
    have hne : u ≠ v := fun h => (hord.irrefl u) (h ▸ ho)
    have h := (hcomp' u v).mpr (Or.inl ho)
    refine ⟨lt_or_gt_of_ne (Fin.val_ne_of_ne hne), fun hj => h.2 ((joins_iff u v).mp hj)⟩
  · -- The orientation is transitive.
    intro e he f hf hef
    obtain ⟨u, hu, v, -, huv, rfl⟩ := ofP e he
    obtain ⟨v', -, w, hw, hvw, rfl⟩ := ofP f hf
    have : v = v' := Fin.ext hef
    subst this
    exact memP u w hu hw (hord.trans _ _ _ huv hvw)
  · -- Every non-adjacent pair of endpoints is oriented.
    intro s hs t ht hlt
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    have hu : u ∈ S := (hV u).mp hu
    have hv : v ∈ S := (hV v).mp hv
    by_cases hj : joins E u v
    · exact Or.inl hj
    have hne : u ≠ v := fun h => by subst h; exact lt_irrefl _ hlt
    rcases (hcomp' u v).mp ⟨hne, fun h => hj ((joins_iff u v).mpr h)⟩ with h | h
    · exact Or.inr (Or.inl (memP u v hu hv h))
    · exact Or.inr (Or.inr (memP v u hv hu h))
  · -- The size of the certificate.
    have heM : 2 * E.length ≤ M := by unfold M; omega
    have hC' := list_bound (l := C) (m := M) (by unfold M; omega) fun a ha =>
      pair_bound (small_nat ((hb a ha).1.le.trans heM)) (small_nat ((hb a ha).2.le.trans heM))
    have hR' : (bitEncode R).length ≤
        M * (2 * (2 * M + 1 + (2 * M + 1 + M * (2 * M + 1))) + 1) := by
      refine list_bound hRlen fun s hs => ?_
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hs
      refine pair_bound (hsmall v.isLt.le) (pair_bound (hsmall (hd v)) (list_bound ?_ ?_))
      · simp only [L, List.length_map, Finset.length_toList]
        have h1 : (B' v).card ≤ S.card :=
          Finset.card_le_card fun w hw => (Finset.mem_filter.mp hw).2
        unfold M
        omega
      · intro a ha
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp ha
        exact hsmall w.isLt.le
    have hP' : (bitEncode P).length ≤ M * M * (2 * (2 * M + 1 + M) + 1) := by
      refine list_bound hPlen fun e he => ?_
      obtain ⟨u, -, v, -, -, rfl⟩ := ofP e he
      exact pair_bound (hsmall u.isLt.le) (hsmall v.isLt.le)
    have hall := pair_bound hC' (pair_bound hR' hP')
    refine hall.trans ?_
    unfold M
    nlinarith [Nat.zero_le (x.length ^ 3), Nat.zero_le (x.length ^ 2), Nat.zero_le x.length]

/-! ### Polynomial-time check -/

private theorem checkPoly : Checks (fun z : TreewidthInstance × Cert => check z.1 z.2) := by
  have h : Reads (fun z : TreewidthInstance × Cert => z) := Reads.self
  have hi := h.fst
  have hc := h.snd
  unfold check
  apply Checks.and (Checks.colour hi.fst hi.snd.fst hc.fst)
  apply Checks.and ((Checks.lengthEq hc.snd.fst (Reads.const 0)).or
    (Checks.ordered (d := ((0 : ℕ), ([] : List ℕ))) hc.snd.fst hi.fst))
  apply Checks.and
  · apply Checks.all hi.snd.fst
    unfold keyed
    exact (Checks.any hc.snd.fst.lift (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst)).and
      (Checks.any hc.snd.fst.lift (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.snd))
  apply Checks.and
  · apply Checks.all hc.snd.fst
    unfold rowCheck
    apply Checks.and (Checks.lengthLe Reads.self.snd.snd.snd hi.snd.snd.lift)
    apply Checks.and
    · apply Checks.all hc.snd.fst.lift
      apply Checks.imp (Checks.joins hi.snd.fst.lift.lift Reads.self.fst.snd.fst
        Reads.self.snd.fst)
      exact (Checks.mem Reads.self.snd.fst Reads.self.fst.snd.snd.snd).or
        (Checks.mem Reads.self.fst.snd.fst Reads.self.snd.snd.snd)
    · apply Checks.or (Checks.lengthEq Reads.self.snd.snd.snd (Reads.const 0))
      apply Checks.any hc.snd.fst.lift
      apply Checks.and (Checks.lt Reads.self.snd.snd.fst Reads.self.fst.snd.snd.fst)
      apply Checks.all Reads.self.fst.snd.snd.snd
      exact (Checks.eq Reads.self.snd Reads.self.fst.snd.fst).or
        (Checks.mem Reads.self.snd Reads.self.fst.snd.snd.snd)
  · unfold orientCheck
    apply Checks.and
    · apply Checks.all hc.snd.snd
      exact ((Checks.lt Reads.self.snd.fst Reads.self.snd.snd).or
        (Checks.lt Reads.self.snd.snd Reads.self.snd.fst)).and
        (Checks.joins hi.snd.fst.lift Reads.self.snd.fst Reads.self.snd.snd).not
    apply Checks.and
    · apply Checks.all hc.snd.snd
      apply Checks.all hc.snd.snd.lift
      exact (Checks.eq Reads.self.fst.snd.snd Reads.self.snd.fst).imp
        (Checks.edge hc.snd.snd.lift.lift Reads.self.fst.snd.fst Reads.self.snd.snd)
    · apply Checks.all hc.snd.fst
      apply Checks.all hc.snd.fst.lift
      apply Checks.imp (Checks.lt Reads.self.fst.snd.fst Reads.self.snd.fst)
      exact (Checks.joins hi.snd.fst.lift.lift Reads.self.fst.snd.fst Reads.self.snd.fst).or
        ((Checks.edge hc.snd.snd.lift.lift Reads.self.fst.snd.fst Reads.self.snd.fst).or
          (Checks.edge hc.snd.snd.lift.lift Reads.self.snd.fst Reads.self.fst.snd.fst))

/-- **TREEWIDTH OF COCOMPARABILITY GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem treewidthCocomparability_mem_NP :
    treewidthCocomparabilityDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hE := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable TreewidthInstance := polyDecodable_prod hn (polyDecodable_prod hE hn)
  have hr : PolyDecodable Row :=
    polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_list hn))
  have hc : PolyDecodable Cert := polyDecodable_prod hE (polyDecodable_prod
    (polyDecodable_list hr) hE)
  refine mem_NP_of_checks (good := fun i => CocomparabilityWellFormed i ∧ TreewidthFeasible i)
    hi hc (Polynomial.C 400 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    checkPoly (fun i c h => ?_) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := TreewidthInstance) x with
    | none => simp [treewidthCocomparabilityDec, hx]
    | some i => simp [treewidthCocomparabilityDec, hx]
  · obtain ⟨n, E, k⟩ := i
    exact sound h
  · obtain ⟨n, E, k⟩ := i
    obtain ⟨c, hc, hlen⟩ := complete hx hg.1 hg.2
    exact ⟨c, hc, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.TreewidthCocomparability
