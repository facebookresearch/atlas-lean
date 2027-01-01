/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Membership of B_k-VPG recognition in NP

The certificate records grid paths for the vertices incident to edges. For the size bound,
retain the endpoint and bend coordinates and the coordinates of one witness per edge.
Ranking the retained coordinates in each axis gives a polynomial-size grid.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

/-! ### Compressing the grid while preserving bends and intersections -/

private def turn (a b c : ℕ × ℕ) : Prop :=
  (a.2 = b.2 ∧ b.2 ≠ c.2) ∨ (a.2 ≠ b.2 ∧ b.2 = c.2)

private instance instDecTurn (a b c : ℕ × ℕ) : Decidable (turn a b c) := by
  unfold turn
  infer_instance

private theorem bends_cons_cons_cons (a b c : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    bends (a :: b :: c :: ps) = (if turn a b c then 1 else 0) + bends (b :: c :: ps) := by
  simp only [bends, List.tail_cons, List.zip_cons_cons, List.countP_cons]
  simp [turn, Nat.add_comm]

private def direction (a b : ℕ × ℕ) : Bool × Bool :=
  (a.2 == b.2, if a.2 = b.2 then decide (a.1 < b.1) else decide (a.2 < b.2))

private def varying (d : Bool × Bool) (p : ℕ × ℕ) : ℕ := if d.1 then p.1 else p.2

private def fixed (d : Bool × Bool) (p : ℕ × ℕ) : ℕ := if d.1 then p.2 else p.1

private def along (d : Bool × Bool) (a b : ℕ × ℕ) : Prop :=
  fixed d a = fixed d b ∧
    (if d.2 then varying d a < varying d b else varying d b < varying d a)

private theorem direction_of_along {d : Bool × Bool} {a b : ℕ × ℕ} (h : along d a b) :
    direction a b = d := by
  rcases d with ⟨x, y⟩
  cases x <;> cases y <;> simp [along, fixed, varying] at h <;>
    simp [direction, h.1, Nat.ne_of_lt, Nat.ne_of_gt, h.2, Nat.not_lt_of_ge (Nat.le_of_lt h.2)]

private theorem adjacent_along {a b : ℕ × ℕ} (h : GridAdj a b) :
    along (direction a b) a b ∧
      (varying (direction a b) a + 1 = varying (direction a b) b ∨
        varying (direction a b) b + 1 = varying (direction a b) a) := by
  rcases h with ⟨he, hs | hs⟩ | ⟨he, hs | hs⟩
  · have hlt : a.2 < b.2 := by omega
    simp [along, varying, fixed, direction, he, hs, hlt, hlt.ne]
  · have hlt : b.2 < a.2 := by omega
    simp [along, varying, fixed, direction, he, hs, hlt, hlt.ne', hlt.not_gt]
  · have hlt : a.1 < b.1 := by omega
    simp [along, varying, fixed, direction, he, hs, hlt]
  · have hlt : b.1 < a.1 := by omega
    simp [along, varying, fixed, direction, he, hs, hlt, hlt.not_gt]

private theorem same_direction {a b c : ℕ × ℕ} (hab : GridAdj a b) (hbc : GridAdj b c)
    (hac : a ≠ c) (h : ¬ turn a b c) : direction a b = direction b c := by
  have he : a.2 = b.2 ↔ b.2 = c.2 := by
    unfold turn at h
    tauto
  have hprod : ¬ (a.1 = c.1 ∧ a.2 = c.2) := fun e => hac (Prod.ext e.1 e.2)
  unfold GridAdj at hab hbc
  by_cases hy : a.2 = b.2
  · have hz := he.mp hy
    have hd : a.1 < b.1 ↔ b.1 < c.1 := by omega
    simp [direction, hy, hz, hd]
  · have hz := mt he.mpr hy
    have hd : a.2 < b.2 ↔ b.2 < c.2 := by omega
    have ey : (a.2 == b.2) = false := Bool.eq_false_iff.mpr (by simpa using hy)
    have ez : (b.2 == c.2) = false := Bool.eq_false_iff.mpr (by simpa using hz)
    simp [direction, hy, hz, ey, ez, hd]

private theorem horizontal_iff {a b c e : ℕ × ℕ} (h : direction a b = direction c e) :
    a.2 = b.2 ↔ c.2 = e.2 := by
  simpa only [direction, Prod.fst, beq_iff_eq] using
    (congrArg (fun p : Bool × Bool => p.1 = true) h).to_iff

private def innerCorners (a b : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [b]
  | c :: ps => (if turn a b c then [b] else []) ++ innerCorners b c ps

private def corners : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | [a] => [a]
  | a :: b :: ps => a :: innerCorners a b ps

private theorem innerCorners_length (a b : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    (innerCorners a b ps).length = bends (a :: b :: ps) + 1 := by
  induction ps generalizing a b with
  | nil => rfl
  | cons c ps ih =>
    rw [innerCorners, bends_cons_cons_cons, List.length_append, ih]
    by_cases h : turn a b c <;> simp [h, Nat.add_assoc]

private theorem corners_length (ps : List (ℕ × ℕ)) : (corners ps).length ≤ bends ps + 2 := by
  match ps with
  | [] => decide
  | [_] => simp [corners, bends]
  | a :: b :: ps => simp [corners, innerCorners_length, Nat.add_assoc]

private def projection (S : Finset ℕ) (x : ℕ) : ℕ := (S.filter (· < x)).card

private theorem projection_le (S : Finset ℕ) (x : ℕ) : projection S x ≤ S.card :=
  Finset.card_filter_le _ _

private theorem projection_lt {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hxy : x < y) :
    projection S x < projection S y := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨hz, hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz, lt_trans hzx hxy⟩
  intro he
  have hm : x ∈ S.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
  rw [← he] at hm
  exact (Finset.mem_filter.mp hm).2.false

private theorem projection_succ {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hxy : x < y)
    (hg : ∀ z ∈ S, x < z → z < y → False) :
    projection S x + 1 = projection S y := by
  have he : S.filter (· < y) = insert x (S.filter (· < x)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hz, hzy⟩
      rcases lt_trichotomy z x with h | rfl | h
      · exact Or.inr ⟨hz, h⟩
      · exact Or.inl rfl
      · exact (hg z hz h hzy).elim
    · rintro (rfl | ⟨hz, hzx⟩)
      · exact ⟨hx, hxy⟩
      · exact ⟨hz, hzx.trans hxy⟩
  unfold projection
  rw [he, Finset.card_insert_of_notMem (by simp)]

private def kept (X Y : Finset ℕ) (p : ℕ × ℕ) : Prop := p.1 ∈ X ∧ p.2 ∈ Y

private instance instDecKept (X Y : Finset ℕ) (p : ℕ × ℕ) : Decidable (kept X Y p) := by
  unfold kept
  infer_instance

private def compress (X Y : Finset ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (projection X p.1, projection Y p.2)

private theorem compress_inj {X Y : Finset ℕ} {a b : ℕ × ℕ} (ha : kept X Y a)
    (hb : kept X Y b) (h : compress X Y a = compress X Y b) : a = b := by
  have eqCoord (S : Finset ℕ) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
      (he : projection S x = projection S y) : x = y := by
    rcases lt_trichotomy x y with hxy | hxy | hyx
    · exact ((projection_lt hx hxy).ne he).elim
    · exact hxy
    · exact ((projection_lt hy hyx).ne he.symm).elim
  exact Prod.ext (eqCoord X ha.1 hb.1 (congrArg Prod.fst h))
    (eqCoord Y ha.2 hb.2 (congrArg Prod.snd h))

-- The open interval between these two points contains no retained coordinate along their axis.
private def gap (X Y : Finset ℕ) (a b : ℕ × ℕ) : Prop :=
  let d := direction a b
  along d a b ∧ ∀ z ∈ (if d.1 then X else Y),
    min (varying d a) (varying d b) < z → z < max (varying d a) (varying d b) → False

private theorem unit_gap (X Y : Finset ℕ) {a b : ℕ × ℕ} (h : GridAdj a b) : gap X Y a b := by
  obtain ⟨ha, hs⟩ := adjacent_along h
  exact ⟨ha, fun z _ hl hu => by omega⟩

private theorem gap_merge {X Y : Finset ℕ} {a b c : ℕ × ℕ}
    (ha : kept X Y a) (hb : ¬ kept X Y b) (hab : gap X Y a b) (hbc : gap X Y b c)
    (hd : direction a b = direction b c) :
    gap X Y a c ∧ direction a c = direction a b := by
  unfold gap at hab hbc ⊢
  dsimp only at hab hbc ⊢
  rw [← hd] at hbc
  generalize hdab : direction a b = d at hab hbc ⊢
  have hdir : along d a c := by
    refine ⟨hab.1.1.trans hbc.1.1, ?_⟩
    have h₁ := hab.1.2
    have h₂ := hbc.1.2
    by_cases hs : d.2 = true <;> simp [hs] at h₁ h₂ ⊢ <;> omega
  have he := direction_of_along hdir
  refine ⟨?_, he⟩
  rw [he]
  refine ⟨hdir, fun z hz hl hu => ?_⟩
  have hm : varying d b ∉ (if d.1 then X else Y) := by
    intro h
    have hfix := hab.1.1
    apply hb
    cases hh : d.1
    · have heq : a.1 = b.1 := by simpa [fixed, hh] using hfix
      exact ⟨heq ▸ ha.1, by simpa [varying, hh] using h⟩
    · have heq : a.2 = b.2 := by simpa [fixed, hh] using hfix
      exact ⟨by simpa [varying, hh] using h, heq ▸ ha.2⟩
  have h₁ := hab.1.2
  have h₂ := hbc.1.2
  by_cases h : d.2 = true
  · simp [h] at h₁ h₂
    rcases lt_trichotomy z (varying d b) with hs | rfl | hs
    · exact hab.2 z hz (by omega) (by omega)
    · exact hm hz
    · exact hbc.2 z hz (by omega) (by omega)
  · simp [h] at h₁ h₂
    rcases lt_trichotomy z (varying d b) with hs | rfl | hs
    · exact hbc.2 z hz (by omega) (by omega)
    · exact hm hz
    · exact hab.2 z hz (by omega) (by omega)

private theorem gap_compress {X Y : Finset ℕ} {a b : ℕ × ℕ}
    (ha : kept X Y a) (hb : kept X Y b) (hg : gap X Y a b) :
    GridAdj (compress X Y a) (compress X Y b) ∧
      direction (compress X Y a) (compress X Y b) = direction a b := by
  let d := direction a b
  have hf : fixed d a = fixed d b := hg.1.1
  have hl := hg.1.2
  have hgap := hg.2
  have haux (S : Finset ℕ) (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S)
      (hl : if d.2 then x < y else y < x)
      (hg : ∀ z ∈ S, min x y < z → z < max x y → False) :
      if d.2 then projection S x + 1 = projection S y
      else projection S y + 1 = projection S x := by
    by_cases hs : d.2 = true
    · rw [ite_eq_left hs] at hl ⊢
      refine projection_succ hx hl fun z hz h₁ h₂ => hg z hz ?_ ?_ <;> omega
    · rw [ite_eq_right hs] at hl ⊢
      refine projection_succ hy hl fun z hz h₁ h₂ => hg z hz ?_ ?_ <;> omega
  change (∀ z ∈ (if d.1 then X else Y),
    min (varying d a) (varying d b) < z → z < max (varying d a) (varying d b) → False) at hgap
  have hm (p : ℕ × ℕ) (hp : kept X Y p) : varying d p ∈ (if d.1 then X else Y) := by
    cases h : d.1
    · simpa [varying, h] using hp.2
    · simpa [varying, h] using hp.1
  have hk := haux _ _ _ (hm a ha) (hm b hb) hl hgap
  refine ⟨?_, direction_of_along (d := d) ?_⟩
  · cases h : d.1 <;> cases hs : d.2 <;>
      simp [h, hs, varying, fixed] at hf hk <;> simp [GridAdj, compress, hf, hk]
  · cases h : d.1 <;> cases hs : d.2 <;>
      simp [h, hs, varying, fixed] at hf hk <;>
      simp [along, compress, fixed, varying, hf, h, hs] <;> omega

private def smooth (X Y : Finset ℕ) (a b : ℕ × ℕ) : List (ℕ × ℕ) → Prop
  | [] => kept X Y b
  | c :: ps => (kept X Y b ∨ direction a b = direction b c) ∧ smooth X Y b c ps

private theorem smooth_of_corners (X Y : Finset ℕ) (a b : ℕ × ℕ) (ps : List (ℕ × ℕ))
    (hn : (a :: b :: ps).Nodup) (hc : (a :: b :: ps).IsChain GridAdj)
    (hm : ∀ p ∈ innerCorners a b ps, kept X Y p) : smooth X Y a b ps := by
  induction ps generalizing a b with
  | nil => exact hm b (by simp [innerCorners])
  | cons c ps ih =>
    obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨hbc, _⟩ := List.isChain_cons_cons.mp ht
    refine ⟨?_, ih b c hn.of_cons ht ?_⟩
    · by_cases h : turn a b c
      · exact Or.inl (hm b (by simp [innerCorners, h]))
      · exact Or.inr (same_direction hab hbc (fun he =>
          (List.nodup_cons.mp hn).1 (by simp [he])) h)
    · intro p hp
      exact hm p (by simp [innerCorners, hp])

private def reduced (X Y : Finset ℕ) (ps : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (ps.filter (fun p => decide (kept X Y p))).map (compress X Y)

private theorem reduced_cons (X Y : Finset ℕ) (a b : ℕ × ℕ) (ps : List (ℕ × ℕ))
    (ha : kept X Y a) (hs : smooth X Y a b ps) (hc : (a :: b :: ps).IsChain (gap X Y)) :
    ∃ q qs, reduced X Y (a :: b :: ps) = compress X Y a :: q :: qs ∧
      (compress X Y a :: q :: qs).IsChain GridAdj ∧
      direction (compress X Y a) q = direction a b ∧
      bends (compress X Y a :: q :: qs) = bends (a :: b :: ps) := by
  induction ps generalizing a b with
  | nil =>
    have hb : kept X Y b := hs
    obtain ⟨he, hd⟩ := gap_compress ha hb (List.isChain_cons_cons.mp hc).1
    exact ⟨compress X Y b, [], by simp [reduced, ha, hb], by simpa using he, hd, rfl⟩
  | cons c ps ih =>
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨hbc, hps⟩ := List.isChain_cons_cons.mp htail
    obtain ⟨hh, ht⟩ := hs
    by_cases hb : kept X Y b
    · obtain ⟨q, qs, he, hq, hdir, hbend⟩ := ih b c hb ht htail
      obtain ⟨hstep, hbd⟩ := gap_compress ha hb hab
      refine ⟨compress X Y b, q :: qs, ?_, List.isChain_cons_cons.mpr ⟨hstep, hq⟩, hbd, ?_⟩
      · simpa [reduced, ha] using congrArg (compress X Y a :: ·) he
      · rw [bends_cons_cons_cons, bends_cons_cons_cons, hbend]
        simp only [turn, ne_eq, horizontal_iff hbd, horizontal_iff hdir]
    · have hd := hh.resolve_left hb
      obtain ⟨hac, he⟩ := gap_merge ha hb hab hbc hd
      have hsm : smooth X Y a c ps := by
        cases ps with
        | nil => exact ht
        | cons e ps =>
          change (kept X Y c ∨ direction a c = direction c e) ∧ _
          exact ⟨by simpa [he, hd] using ht.1, ht.2⟩
      obtain ⟨q, qs, hmap, hchain, hq, hnum⟩ :=
        ih a c ha hsm (List.isChain_cons_cons.mpr ⟨hac, hps⟩)
      refine ⟨q, qs, ?_, hchain, hq.trans he, hnum.trans ?_⟩
      · simpa [reduced, ha, hb] using hmap
      · have ht₀ : ¬ turn a b c := by simp [turn, horizontal_iff hd]
        rw [bends_cons_cons_cons, ite_eq_right ht₀, Nat.zero_add]
        cases ps with
        | nil => rfl
        | cons e ps =>
          rw [bends_cons_cons_cons, bends_cons_cons_cons]
          simp only [turn, ne_eq, horizontal_iff (he.trans hd)]

private theorem reduced_path (X Y : Finset ℕ) {ps : List (ℕ × ℕ)} (hp : IsGridPath ps)
    (hk : ∀ p ∈ corners ps, kept X Y p) :
    IsGridPath (reduced X Y ps) ∧ bends (reduced X Y ps) = bends ps := by
  have hn : (reduced X Y ps).Nodup := by
    unfold reduced
    apply List.Nodup.map_on ?_ (hp.2.1.filter _)
    intro a ha b hb e
    exact compress_inj (by simpa using (List.mem_filter.mp ha).2)
      (by simpa using (List.mem_filter.mp hb).2) e
  match ps with
  | [] => exact (hp.1 rfl).elim
  | [a] =>
    have ha : kept X Y a := hk a (by simp [corners])
    simp [reduced, ha, IsGridPath, bends]
  | a :: b :: ps =>
    have ha : kept X Y a := hk a (by simp [corners])
    have hs := smooth_of_corners X Y a b ps hp.2.1 hp.2.2
      (fun p h => hk p (by simp [corners, h]))
    obtain ⟨q, qs, he, hc, _, hb⟩ :=
      reduced_cons X Y a b ps ha hs (hp.2.2.imp fun _ _ => unit_gap X Y)
    exact ⟨⟨by simp [he], hn, he ▸ hc⟩, he ▸ hb⟩

private theorem reduced_mem {X Y : Finset ℕ} {p : ℕ × ℕ} {ps : List (ℕ × ℕ)}
    (hp : p ∈ ps) (hk : kept X Y p) : compress X Y p ∈ reduced X Y ps :=
  List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hk]⟩, rfl⟩

private theorem reduced_source {X Y : Finset ℕ} {q : ℕ × ℕ} {ps : List (ℕ × ℕ)}
    (h : q ∈ reduced X Y ps) :
    ∃ p ∈ ps, kept X Y p ∧ compress X Y p = q := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp h
  exact ⟨p, (List.mem_filter.mp hp).1, by simpa using (List.mem_filter.mp hp).2, he⟩

private theorem reduced_length (X Y : Finset ℕ) {ps : List (ℕ × ℕ)} (hn : ps.Nodup) :
    (reduced X Y ps).length ≤ (X.card + 1) * (Y.card + 1) := by
  rw [reduced, List.length_map, ← List.toFinset_card_of_nodup (hn.filter _)]
  have hs : (ps.filter (fun p => decide (kept X Y p))).toFinset ⊆ X ×ˢ Y := by
    intro p hp
    simpa [kept] using (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
  have h := Finset.card_le_card hs
  rw [Finset.card_product] at h
  exact h.trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))

/-! ### Certificates for vertices incident to edges -/

private def support (i : BkVPGInstance) : List ℕ := i.2.flatMap fun e => [e.1, e.2]

private theorem support_length (i : BkVPGInstance) : (support i).length = 2 * i.2.length := by
  rcases i with ⟨n, es⟩
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (support (n, es)).length + 1 + 1 = 2 * (es.length + 1)
    rw [ih]
    change 2 * es.length + 1 + 1 = 2 * (es.length + 1)
    omega

private theorem in_support {i : BkVPGInstance} {e : ℕ × ℕ} (he : e ∈ i.2) :
    e.1 ∈ support i ∧ e.2 ∈ support i :=
  ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩

private theorem support_lt {i : BkVPGInstance} (hw : WellFormed i) {j : ℕ}
    (hj : j ∈ support i) : j < i.1 := by
  obtain ⟨e, he, h⟩ := List.mem_flatMap.mp hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact (hw.2 e he).1
  · exact (hw.2 e he).2.1

private theorem graph_adj {i : BkVPGInstance} (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2) := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

private def touch (p q : List (ℕ × ℕ)) : Prop := ∃ z ∈ p, z ∈ q

private abbrev Certificate := List (ℕ × List (ℕ × ℕ))

private def validCertificate (k : ℕ) (i : BkVPGInstance) (w : Certificate) : Prop :=
  (∀ r ∈ w, r.1 < i.1 ∧ IsGridPath r.2 ∧ bends r.2 ≤ k) ∧
  (∀ e ∈ i.2, (∃ r ∈ w, r.1 = e.1) ∧ (∃ r ∈ w, r.1 = e.2)) ∧
  ∀ r ∈ w, ∀ s ∈ w, r.1 ≠ s.1 →
    (((r.1, s.1) ∈ i.2 ∨ (s.1, r.1) ∈ i.2) ↔ touch r.2 s.2)

open scoped Classical in
private theorem certificate_sound {k : ℕ} {i : BkVPGInstance} {w : Certificate}
    (hw : validCertificate k i w) : IsBkVPG k (Graph i) := by
  let cap := ((w.flatMap Prod.snd).map Prod.fst).sum
  have hb (r : ℕ × List (ℕ × ℕ)) (hr : r ∈ w) (p : ℕ × ℕ) (hp : p ∈ r.2) : p.1 ≤ cap :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨p, List.mem_flatMap.mpr ⟨r, hr, hp⟩, rfl⟩)
  let covered (v : Fin i.1) := ∃ r ∈ w, r.1 = v.val
  let P (v : Fin i.1) : List (ℕ × ℕ) :=
    if h : covered v then (Classical.choose h).2 else [(cap + 1, v.val)]
  refine ⟨P, ?_, ?_⟩
  · intro v
    by_cases h : covered v
    · have hh := hw.1 _ (Classical.choose_spec h).1
      simpa [P, h] using hh.2
    · simp [P, h, IsGridPath, bends]
  · intro u v huv
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    have he (h : (Graph i).Adj u v) : covered u ∧ covered v := by
      rcases ((graph_adj u v).mp h).2 with h | h
      · exact hw.2.1 _ h
      · exact (hw.2.1 _ h).symm
    change (Graph i).Adj u v ↔ touch (P u) (P v)
    by_cases hu : covered u <;> by_cases hv : covered v
    · have hcu := Classical.choose_spec hu
      have hcv := Classical.choose_spec hv
      simpa [P, hu, hv, graph_adj, huv, hcu.2, hcv.2] using
        hw.2.2 _ hcu.1 _ hcv.1 (by simpa [hcu.2, hcv.2] using hne)
    · refine ⟨fun h => (hv (he h).2).elim, ?_⟩
      simp only [P, dite_eq_left hu, dite_eq_right hv, touch, List.mem_singleton]
      rintro ⟨p, hp, rfl⟩
      have := hb _ (Classical.choose_spec hu).1 _ hp
      omega
    · refine ⟨fun h => (hu (he h).1).elim, ?_⟩
      simp only [P, dite_eq_right hu, dite_eq_left hv, touch, List.mem_singleton]
      rintro ⟨p, rfl, hp⟩
      have := hb _ (Classical.choose_spec hv).1 _ hp
      omega
    · have hno : ¬ (Graph i).Adj u v := fun h => hu (he h).1
      simp [P, hu, hv, hno, touch, hne]

private theorem length_flatMap_bound {α β : Type} (xs : List α) (f : α → List β) (b : ℕ)
    (h : ∀ a ∈ xs, (f a).length ≤ b) : (xs.flatMap f).length ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simpa [Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (h a (by simp)) (ih fun a ha => h a (by simp [ha]))

open scoped Classical in
private theorem certificate_complete {k : ℕ} {i : BkVPGInstance}
    (hw : WellFormed i) (hG : IsBkVPG k (Graph i)) :
    let b := (2 * (k + 2) + 1) * i.2.length
    ∃ w, validCertificate k i w ∧ w.length = 2 * i.2.length ∧
      ∀ r ∈ w, r.1 < i.1 ∧ r.2.length ≤ (b + 1) ^ 2 ∧
        ∀ p ∈ r.2, p.1 ≤ b ∧ p.2 ≤ b := by
  dsimp
  obtain ⟨P, hp, hG⟩ := hG
  let lookup (n : ℕ) := if h : n < i.1 then P ⟨n, h⟩ else []
  have lookup_fin (v : Fin i.1) : lookup v.val = P v := by simp [lookup, v.isLt]
  let meetExists (e : {e // e ∈ i.2}) :
      ∃ p ∈ lookup e.val.1, p ∈ lookup e.val.2 := by
    have he := hw.2 e.val e.property
    let u : Fin i.1 := ⟨e.val.1, he.1⟩
    let v : Fin i.1 := ⟨e.val.2, he.2.1⟩
    have hne : u ≠ v := fun h => he.2.2.1 (congrArg Fin.val h)
    have h := (hG u v hne).mp ((graph_adj u v).mpr ⟨hne, Or.inl e.property⟩)
    simpa only [← lookup_fin u, ← lookup_fin v] using h
  let witness (e : {e // e ∈ i.2}) := Classical.choose (meetExists e)
  let marked := (support i).flatMap (fun n => corners (lookup n)) ++ i.2.attach.map witness
  let X := (marked.map Prod.fst).toFinset
  let Y := (marked.map Prod.snd).toFinset
  have hk (p : ℕ × ℕ) (h : p ∈ marked) : kept X Y p :=
    ⟨List.mem_toFinset.mpr (List.mem_map_of_mem h), List.mem_toFinset.mpr (List.mem_map_of_mem h)⟩
  have hlen : marked.length ≤ (2 * (k + 2) + 1) * i.2.length := by
    have hc := length_flatMap_bound (support i) (fun n => corners (lookup n)) (k + 2)
      (fun j hj => (corners_length (lookup j)).trans
        (Nat.add_le_add_right (by
          simpa [lookup, support_lt hw hj] using (hp ⟨j, support_lt hw hj⟩).2) 2))
    rw [support_length] at hc
    simp only [marked, List.length_append, List.length_map, List.length_attach]
    calc
      _ ≤ (2 * i.2.length) * (k + 2) + i.2.length := Nat.add_le_add_right hc _
      _ = _ := by ring
  have hX : X.card ≤ (2 * (k + 2) + 1) * i.2.length :=
    (List.toFinset_card_le _).trans (by simpa using hlen)
  have hY : Y.card ≤ (2 * (k + 2) + 1) * i.2.length :=
    (List.toFinset_card_le _).trans (by simpa using hlen)
  let w := (support i).map (fun j => (j, reduced X Y (lookup j)))
  refine ⟨w, ⟨?_, ?_, ?_⟩, by simp [w, support_length], ?_⟩
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have h := support_lt hw hj
    obtain ⟨hpath, hbend⟩ := reduced_path X Y
      (by simpa [lookup, h] using (hp ⟨j, h⟩).1)
      (fun p h => hk p (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, hj, h⟩)))
    exact ⟨h, hpath, hbend.le.trans (by simpa [lookup, h] using (hp ⟨j, h⟩).2)⟩
  · intro e he
    exact ⟨⟨_, List.mem_map_of_mem (in_support he).1, rfl⟩,
      ⟨_, List.mem_map_of_mem (in_support he).2, rfl⟩⟩
  · intro r hr s hs hne
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
    change j ≠ l at hne
    change ((j, l) ∈ i.2 ∨ (l, j) ∈ i.2) ↔
      touch (reduced X Y (lookup j)) (reduced X Y (lookup l))
    constructor
    · rintro (he | he)
      · let e : {e // e ∈ i.2} := ⟨(j, l), he⟩
        have hm := hk (witness e) (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_attach _ _)))
        have h := Classical.choose_spec (meetExists e)
        exact ⟨_, reduced_mem h.1 hm, reduced_mem h.2 hm⟩
      · let e : {e // e ∈ i.2} := ⟨(l, j), he⟩
        have hm := hk (witness e) (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_attach _ _)))
        have h := Classical.choose_spec (meetExists e)
        exact ⟨_, reduced_mem h.2 hm, reduced_mem h.1 hm⟩
    · rintro ⟨p, h₁, h₂⟩
      obtain ⟨p₁, hp₁, hk₁, he₁⟩ := reduced_source h₁
      obtain ⟨p₂, hp₂, hk₂, he₂⟩ := reduced_source h₂
      obtain rfl := compress_inj hk₁ hk₂ (he₁.trans he₂.symm)
      let u : Fin i.1 := ⟨j, support_lt hw hj⟩
      let v : Fin i.1 := ⟨l, support_lt hw hl⟩
      have ha := (hG u v (fun e => hne (congrArg Fin.val e))).mpr
        ⟨p₁, by rw [← lookup_fin u]; exact hp₁, by rw [← lookup_fin v]; exact hp₂⟩
      exact ((graph_adj u v).mp ha).2
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have h := support_lt hw hj
    have hn : (lookup j).Nodup := by simpa [lookup, h] using (hp ⟨j, h⟩).1.2.1
    refine ⟨h, (reduced_length X Y hn).trans ?_, ?_⟩
    · simpa [pow_two] using Nat.mul_le_mul (Nat.succ_le_succ hX) (Nat.succ_le_succ hY)
    · intro p hp
      obtain ⟨z, _, _, rfl⟩ := reduced_source hp
      exact ⟨(projection_le X z.1).trans hX, (projection_le Y z.2).trans hY⟩

/-! ### A polynomial-time check on decoded certificates -/

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

-- The decoded form of `WellFormed z.1 ∧ validCertificate k z.1 z.2`, by `check_iff` below.
private def check (k : ℕ) (z : BkVPGInstance × Certificate) : Bool :=
  let es := z.1.2
  let listed (u : ℕ) := z.2.any fun r => decide (r.1 = u)
  decide (es.dedup = es) &&
  (es.all fun e => decide (e.1 < z.1.1 ∧ e.2 < z.1.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es)) &&
  (z.2.all fun r => decide (r.1 < z.1.1) && !r.2.isEmpty && decide (r.2.dedup = r.2) &&
    ((r.2.zip r.2.tail).all fun e =>
      @decide (GridAdj e.1 e.2) (by unfold GridAdj; infer_instance)) &&
    decide (bends r.2 ≤ k)) &&
  (es.all fun e => listed e.1 && listed e.2) &&
  z.2.all fun r => z.2.all fun s => decide (r.1 = s.1) ||
    decide (((r.1, s.1) ∈ es ∨ (s.1, r.1) ∈ es) ↔ (r.2.any fun p => decide (p ∈ s.2)) = true)

private theorem chain_iff {α : Type} {R : α → α → Prop} (l : List α) :
    l.IsChain R ↔ ∀ e ∈ l.zip l.tail, R e.1 e.2 := by
  induction l with
  | nil => simp
  | cons a l ih => cases l <;> simp_all

private theorem check_iff (k : ℕ) (i : BkVPGInstance) (w : Certificate) :
    check k (i, w) = true ↔ WellFormed i ∧ validCertificate k i w := by
  simp only [check, WellFormed, validCertificate, IsGridPath, touch, chain_iff, Bool.and_eq_true,
    Bool.or_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, List.dedup_eq_self,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, and_assoc, or_iff_not_imp_left, ne_eq]

attribute [local fun_prop] PolyRaw.le PolyRaw.tail PolyRaw.zip

private theorem polyRaw_check (k : ℕ) : PolyRaw (check k) := by
  unfold check GridAdj bends
  simp only [ne_eq, Bool.decide_and, Bool.decide_or, Bool.decide_iff_dist, Bool.decide_eq_true,
    Bool.beq_eq_decide_eq, decide_not, List.countP_eq_length_filter]
  fun_prop

/-! ### Bounding the encoded certificate -/

-- A well-formed `B_k`-VPG instance has a certificate that passes `check` and has at most this
-- encoded length, a polynomial in the length `n` of the canonical instance encoding for fixed `k`.
private theorem exists_check {k : ℕ} {i : BkVPGInstance} (hw : WellFormed i)
    (hG : IsBkVPG k (Graph i)) :
    let n := (bitEncode i).length
    let b := (2 * (k + 2) + 1) * n
    ∃ w, check k (i, w) = true ∧
      (bitEncode w).length ≤ 2 * n * (4 * n + 2 * ((b + 1) ^ 2 * (6 * b + 3)) + 3) := by
  intro n b
  have hi := PolyRaw.length_encode_prod i
  rw [BinaryNatEncoding.length_bitEncode] at hi
  have hm := PolyRaw.length_le_encode_list i.2
  obtain ⟨w, hv, hl, hrows⟩ := certificate_complete hw hG
  have hb : (2 * (k + 2) + 1) * i.2.length ≤ b := Nat.mul_le_mul_left _ (by omega)
  refine ⟨w, (check_iff k i w).2 ⟨hw, hv⟩,
    (PolyRaw.length_encode_list_le w (2 * n + (b + 1) ^ 2 * (6 * b + 3) + 1) fun r hr => ?_).trans
      (Nat.mul_le_mul (by omega) (by omega))⟩
  obtain ⟨hidx, hlen, hpts⟩ := hrows r hr
  have hu := Nat.size_le_size hidx.le
  have hpath := (PolyRaw.length_encode_list_le r.2 (3 * b + 1) fun p hp => by
    obtain ⟨h₁, h₂⟩ := hpts p hp
    have hx : p.1.size ≤ p.1 := Nat.size_le.2 Nat.lt_two_pow_self
    have hy : p.2.size ≤ p.2 := Nat.size_le.2 Nat.lt_two_pow_self
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega).trans (Nat.mul_le_mul_right _
      (hlen.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) 2)))
  rw [show 2 * (3 * b + 1) + 1 = 6 * b + 3 by omega] at hpath
  rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

/-- **RECOGNITION OF B_k-VPG graphs belongs to NP for every fixed `k`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem bkVPGRecognition_mem_NP (k : ℕ) :
    bkVPGRecognitionDec k ∈ Cslib.Complexity.NP := by
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  let b : Polynomial ℕ := Polynomial.C (2 * (k + 2) + 1) * Polynomial.X
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ IsBkVPG k (Graph i))
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list cp))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list dp))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat (polyCanonical_list cp)))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_list dp)))
    (fun x => ?_) (polyRaw_check k)
    (fun i w h => ((check_iff k i w).1 h).imp_right certificate_sound)
    (2 * Polynomial.X * (4 * Polynomial.X + 2 * ((b + 1) ^ 2 * (6 * b + 3)) + 3))
    fun i hi => ?_
  · unfold bkVPGRecognitionDec
    cases bitDecode (α := BkVPGInstance) x <;> simp
  · simpa [b] using exists_check hi.1 hi.2

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition
