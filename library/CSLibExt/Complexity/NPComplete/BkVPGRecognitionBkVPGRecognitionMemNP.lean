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
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Logics.Propositional.CookReckhowProperties
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import MathlibExt.Computability.TuringMachine.Iteration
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

/-! ### Polynomial-time checks on framed bit strings -/

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity (isPolyTime_id)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)

-- A raw verifier operates on the original bits, which can contain noncanonical naturals.
private def Realizes {α σ : Type} [BitstringEncoding α] [BitstringEncoding σ]
    (spec : α → σ → Prop) : Prop :=
  ∃ run : Bits → σ, IsPolyTime run ∧
    ∀ {s a}, bitDecode s = some a → spec a (run s)

private abbrev Reads {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) :=
  Realizes (fun a t => bitDecode t = some (f a))

private abbrev Checks {α : Type} [BitstringEncoding α] (P : α → Prop) :=
  Realizes (fun a (b : Bool) => b = true ↔ P a)

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem decode_packed_iff {s t : Bits} {a : α} {b : β} :
    bitDecode (delimit s ++ t) = some (a, b) ↔ bitDecode s = some a ∧ bitDecode t = some b := by
  constructor
  · intro h
    simpa using decode_pair_fields h
  · rintro ⟨hs, ht⟩
    unfold bitDecode BitstringEncoding.instProd
    simp only [undelimit_delimit, hs, ht]

private theorem list_frame {s : Bits} {as : List α}
    (h : bitDecode s = some as) :
    (as = [] → s = []) ∧
    (∀ a bs, as = a :: bs → s ≠ [] ∧ bitDecode s = some (a, bs)) := by
  have hf := h
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some as at hf
  obtain ⟨bs, hb, hd⟩ := Option.bind_eq_some_iff.mp hf
  have hs := blocks_decode_sound hb
  cases List.mapM_eq_some_iff_forall₂.mp hd with
  | nil => simp [hs]
  | @cons b a bs as hba hbts =>
    refine ⟨by simp, ?_⟩
    intro x xs h
    cases h
    rw [hs]
    simp only [List.map_cons, List.flatten_cons]
    refine ⟨by cases b <;> simp [delimit], decode_packed_iff.mpr ⟨hba, ?_⟩⟩
    change (undelimitBlocks ((bs.map delimit).flatten)).bind (List.mapM bitDecode) = some as
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr hbts

private theorem read_id : Reads (id : α → α) :=
  ⟨id, isPolyTime_id, fun h => h⟩

private theorem read_const (b : β) : Reads (fun _ : α => b) :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode b⟩

private theorem pullback {σ : Type} [BitstringEncoding σ] {f : α → β}
    {spec : β → σ → Prop} (hf : Reads f) (hr : Realizes spec) :
    Realizes (fun a t => spec (f a) t) := by
  obtain ⟨read, hread, decode⟩ := hf
  obtain ⟨run, hrun, correct⟩ := hr
  exact ⟨run ∘ read, hread.comp hrun, fun h => correct (decode h)⟩

private theorem Reads.fst {f : α → β × γ} (hf : Reads f) : Reads (Prod.fst ∘ f) :=
  pullback (spec := fun p t => bitDecode t = some p.1) hf
    ⟨firstFrame, polyFirstFrame, fun h => (decode_pair_fields h).1⟩

private theorem Reads.snd {f : α → β × γ} (hf : Reads f) : Reads (Prod.snd ∘ f) :=
  pullback (spec := fun p t => bitDecode t = some p.2) hf
    ⟨afterFrame, polyAfterFrame, fun h => (decode_pair_fields h).2⟩

private theorem check_pullback {P : β → Prop} {f : α → β}
    (hf : Reads f) (hp : Checks P) : Checks (fun a => P (f a)) :=
  pullback hf hp

private theorem check_congr {P Q : α → Prop} (e : ∀ a, P a ↔ Q a) (h : Checks P) :
    Checks Q := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g, hg, fun ha => (he ha).trans (e _)⟩

private theorem check_and {P Q : α → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a ∧ Q a) := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hp hq, fun h => by simp [ep h, eq h]⟩

private theorem check_or {P Q : α → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a ∨ Q a) := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or hp hq, fun h => by simp [ep h, eq h]⟩

private theorem check_not {P : α → Prop} (hp : Checks P) : Checks (fun a => ¬ P a) := by
  obtain ⟨p, hp, ep⟩ := hp
  exact ⟨_, polyNotB hp, fun h => by simp [Bool.eq_false_iff, ep h]⟩

private theorem check_iff {P Q : α → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a ↔ Q a) :=
  check_congr (fun _ => by tauto)
    (check_and (check_or (check_not hp) hq) (check_or (check_not hq) hp))

private theorem check_forall {f : α → List β} {P : α → β → Prop} (hf : Reads f)
    (hp : Checks (fun p : α × β => P p.1 p.2)) : Checks (fun a => ∀ b ∈ f a, P a b) := by
  classical
  obtain ⟨g, hg, he⟩ := hf
  obtain ⟨q, hq, eq⟩ := hp
  let test := fun s t => q (delimit s ++ t)
  have htest : IsPolyTime (fun s => test (firstFrame s) (afterFrame s)) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hq
  refine ⟨_, polyAllF htest isPolyTime_id hg, ?_⟩
  intro s a hs
  have hr := allF_decode (P := test) (c := s) (he hs)
    (Q := fun b => decide (P a b)) fun t b ht => by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using eq (decode_packed_iff.mpr ⟨hs, ht⟩)
  simpa [List.all_eq_true] using congrArg (· = true) hr |>.to_iff

private theorem check_exists {f : α → List β} {P : α → β → Prop} (hf : Reads f)
    (hp : Checks (fun p : α × β => P p.1 p.2)) : Checks (fun a => ∃ b ∈ f a, P a b) :=
  check_congr (P := fun a => ¬ ∀ b ∈ f a, ¬ P a b) (fun _ => by simp)
    (check_not (check_forall (P := fun a b => ¬ P a b) hf (check_not hp)))

private theorem check_empty {f : α → List β} (hf : Reads f) : Checks (fun a => f a = []) := by
  obtain ⟨g, hg, he⟩ := hf
  refine ⟨_, hg.comp polyIsEmpty, ?_⟩
  intro s a h
  have hlist := list_frame (he h)
  cases e : f a with
  | nil => simp [Function.comp_apply, hlist.1 e, e]
  | cons b bs => simp [Function.comp_apply, (hlist.2 b bs e).1, e]

-- A conditional test on the first cell and remaining cells of a nonempty framed list.
private theorem check_cons {f : α → List β} {P : α → β → List β → Prop}
    (hf : Reads f) (hp : Checks (fun p : α × (β × List β) => P p.1 p.2.1 p.2.2)) :
    Checks (fun a => match f a with | [] => True | b :: bs => P a b bs) := by
  obtain ⟨g, hg, he⟩ := hf
  obtain ⟨q, hq, eq⟩ := hp
  let test := fun s => (g s).isEmpty || q (delimit s ++ g s)
  refine ⟨test, IsPolyTime.combine Bool.or (hg.comp polyIsEmpty)
    ((polyPack isPolyTime_id hg).comp hq), ?_⟩
  intro s a h
  have hlist := list_frame (he h)
  cases e : f a with
  | nil => simp [test, hlist.1 e, e]
  | cons b bs =>
    obtain ⟨hn, hb⟩ := hlist.2 b bs e
    simpa [test, hn, e] using eq (decode_packed_iff.mpr ⟨h, hb⟩)
end

private theorem read_add {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : Reads f) (hg : Reads g) : Reads (fun a => f a + g a) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  refine ⟨_, polyEncodeAdd hp hq, ?_⟩
  intro s a h
  have h₁ : decodeNat (p s) = f a := Option.some.inj (ep h)
  have h₂ : decodeNat (q s) = g a := Option.some.inj (eq h)
  rw [h₁, h₂]
  exact bitDecode_bitEncode _

private theorem check_eq_nat {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : Reads f) (hg : Reads g) : Checks (fun a => f a = g a) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨_, polyNatEq hp hq, fun h => by
    simp [(Option.some.inj (ep h) : decodeNat _ = f _),
      (Option.some.inj (eq h) : decodeNat _ = g _)]⟩

private theorem check_lt_nat {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : Reads f) (hg : Reads g) : Checks (fun a => f a < g a) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨_, polyNatLt hp hq, fun h => by
    simp [(Option.some.inj (ep h) : decodeNat _ = f _),
      (Option.some.inj (eq h) : decodeNat _ = g _)]⟩

private theorem check_eq_point {α : Type} [BitstringEncoding α] {f g : α → ℕ × ℕ}
    (hf : Reads f) (hg : Reads g) : Checks (fun a => f a = g a) :=
  check_congr (fun _ => Prod.ext_iff.symm)
    (check_and (check_eq_nat hf.fst hg.fst)
      (check_eq_nat hf.snd hg.snd))

private def eachSuffix {α : Type} (P : List α → Prop) : List α → Prop
  | [] => True
  | a :: as => P (a :: as) ∧ eachSuffix P as

-- The leading bit keeps the empty successful suffix distinct from a failed run.
private def advance (q : Bits → Bool) (s : Bits) : Bits :=
  if !s.isEmpty && (s.tail.isEmpty || q s.tail) then true :: afterFrame s.tail else []

private theorem advance_poly {q : Bits → Bool} (hq : IsPolyTime q) : IsPolyTime (advance q) :=
  polyIte (IsPolyTime.combine Bool.and (polyNotB polyIsEmpty)
    (IsPolyTime.combine Bool.or (polyTail.comp polyIsEmpty) (polyTail.comp hq)))
    (polyAppend (polyConst [true]) (polyTail.comp polyAfterFrame)) (polyConst [])

private theorem advance_length (q : Bits → Bool) (s : Bits) :
    (bitEncode (advance q s)).length ≤ (bitEncode s).length := by
  cases s with
  | nil => rfl
  | cons b s =>
    have h := length_afterFrame_le s
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold advance
    split <;> simp
    omega

private theorem advance_spec {α : Type} [BitstringEncoding α] {P : List α → Prop}
    {q : Bits → Bool} (hq : ∀ {s a}, bitDecode s = some a → (q s = true ↔ P a))
    (fuel : ℕ) {s : Bits} {as : List α} (hs : bitDecode s = some as)
    (hlen : as.length ≤ fuel) :
    (!((advance q)^[fuel] (true :: s)).isEmpty) = true ↔ eachSuffix P as := by
  induction fuel generalizing as s with
  | zero =>
    have he : as = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [he, eachSuffix]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases as with
    | nil =>
      have he := (list_frame hs).1 rfl
      subst s
      simpa [advance, afterFrame_nil] using ih hs (Nat.zero_le n)
    | cons a as =>
      obtain ⟨hn, ha⟩ := (list_frame hs).2 a as rfl
      have ht := (decode_pair_fields ha).2
      have hb : as.length ≤ n := by simpa using hlen
      have hzero : ∀ m, (advance q)^[m] [] = [] := by
        intro m
        induction m with
        | zero => rfl
        | succ j hj => simp [Function.iterate_succ_apply, advance, hj]
      cases h : q s
      · have hnP : ¬ P (a :: as) := fun e => (by simpa [h] using (hq hs).mpr e : False)
        simp [advance, hn, h, hzero, eachSuffix, hnP]
      · simpa [advance, hn, h, eachSuffix, (hq hs).mp h] using ih ht hb

private theorem check_suffixes {α : Type} [BitstringEncoding α] {P : List α → Prop}
    (hp : Checks P) : Checks (eachSuffix P) := by
  obtain ⟨q, hq, eq⟩ := hp
  have hiter := (advance_poly hq).iterate 0 (fun s => by simpa using advance_length q s)
  refine ⟨_, ((polyAppend (polyConst [true]) isPolyTime_id).comp hiter).comp
    (polyNotB polyIsEmpty), ?_⟩
  intro s a hs
  exact advance_spec eq _ hs ((decoded_list_length_le hs).trans (by
    rw [length_bitEncode_bits]
    change s.length ≤ 3 * (s.length + 1) + 1
    omega))

private theorem read_prod {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : α → γ} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => (f a, g a)) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨_, polyPack hp hq, fun h => decode_packed_iff.mpr ⟨ep h, eq h⟩⟩

private theorem read_tail {α : Type} [BitstringEncoding α] :
    Reads (List.tail : List α → List α) := by
  refine ⟨afterFrame, polyAfterFrame, ?_⟩
  intro s a hs
  cases a with
  | nil =>
    have he := (list_frame hs).1 rfl
    simpa [he, afterFrame_nil] using hs
  | cons b bs => exact (decode_pair_fields ((list_frame hs).2 b bs rfl).2).2

private theorem check_mem_point {α : Type} [BitstringEncoding α] {f : α → ℕ × ℕ}
    {g : α → List (ℕ × ℕ)} (hf : Reads f) (hg : Reads g) : Checks (fun a => f a ∈ g a) := by
  apply check_congr (P := fun a => ∃ b ∈ g a, f a = b)
  · intro a
    simp
  · apply check_exists hg
    exact check_eq_point (by
      obtain ⟨p, hp, he⟩ := hf
      exact ⟨_, polyFirstFrame.comp hp, fun h => he (decode_pair_fields h).1⟩)
      read_id.snd

private theorem check_gridAdj : Checks (fun p : (ℕ × ℕ) × (ℕ × ℕ) => GridAdj p.1 p.2) := by
  have x₁ : Reads (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) := read_id.fst.fst
  have x₂ : Reads (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) := read_id.snd.fst
  have y₁ : Reads (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) := read_id.fst.snd
  have y₂ : Reads (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) := read_id.snd.snd
  exact check_or
    (check_and (check_eq_nat x₁ x₂) (check_or
      (check_eq_nat (read_add y₁ (read_const 1)) y₂)
      (check_eq_nat (read_add y₂ (read_const 1)) y₁)))
    (check_and (check_eq_nat y₁ y₂) (check_or
      (check_eq_nat (read_add x₁ (read_const 1)) x₂)
      (check_eq_nat (read_add x₂ (read_const 1)) x₁)))

private def firstPair {α : Type} (R : α → α → Prop) : List α → Prop
  | a :: b :: _ => R a b
  | _ => True

private theorem check_chain {α : Type} [BitstringEncoding α] {R : α → α → Prop}
    (hR : Checks (fun p : α × α => R p.1 p.2)) : Checks (List.IsChain R) := by
  apply check_congr (P := eachSuffix (firstPair R))
  · intro as
    induction as with
    | nil => simp [eachSuffix]
    | cons a as ih =>
      cases as with
      | nil => simp [eachSuffix, firstPair]
      | cons b bs => simp [eachSuffix, firstPair, ← ih, List.isChain_cons_cons]
  · apply check_suffixes
    apply check_congr (P := fun as : List α =>
      match as with
      | [] => True
      | a :: bs => match bs with | [] => True | b :: _ => R a b)
    · intro as
      rcases as with _ | ⟨a, _ | ⟨b, bs⟩⟩ <;> rfl
    · apply check_cons (f := id) read_id
      apply check_cons (f := fun p : List α × (α × List α) => p.2.2)
        read_id.snd.snd
      exact check_pullback
        (read_prod read_id.fst.snd.fst read_id.snd.fst) hR

private theorem check_nodup_point : Checks (List.Nodup : List (ℕ × ℕ) → Prop) := by
  let firstFresh (as : List (ℕ × ℕ)) : Prop := match as with
    | [] => True
    | a :: bs => a ∉ bs
  apply check_congr (P := eachSuffix firstFresh)
  · intro as
    induction as with
    | nil => simp [eachSuffix]
    | cons a as ih => simp only [eachSuffix, firstFresh, List.nodup_cons, ih]
  · apply check_suffixes
    refine check_congr ?_ (check_cons (f := (id : List (ℕ × ℕ) → _))
      (P := fun _ a bs => a ∉ bs) read_id ?_)
    · intro ps
      cases ps <;> rfl
    · exact check_not (check_mem_point read_id.snd.fst read_id.snd.snd)

private def startsWithTurn : List (ℕ × ℕ) → Prop
  | a :: b :: c :: _ => turn a b c
  | _ => False

private theorem check_noTurn : Checks (fun as => ¬ startsWithTurn as) := by
  let third (a b : ℕ × ℕ) (cs : List (ℕ × ℕ)) := match cs with
    | [] => True
    | c :: _ => ¬ turn a b c
  let second (a : ℕ × ℕ) (bs : List (ℕ × ℕ)) := match bs with
    | [] => True
    | b :: cs => third a b cs
  apply check_congr (P := fun as => match as with | [] => True | a :: bs => second a bs)
  · intro as
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp [startsWithTurn, second, third]
  · let cell := (ℕ × ℕ) × List (ℕ × ℕ)
    let ctx := List (ℕ × ℕ) × cell
    refine check_congr ?_ (check_cons (f := (id : List (ℕ × ℕ) → _))
      (P := fun _ a bs => second a bs) read_id ?_)
    · intro ps
      cases ps <;> rfl
    refine check_congr ?_ (check_cons (f := fun p : ctx => p.2.2)
      (P := fun p b cs => third p.2.1 b cs) read_id.snd.snd ?_)
    · rintro ⟨_, a, bs⟩
      cases bs <;> rfl
    refine check_congr ?_ (check_cons (f := fun p : ctx × cell => p.2.2)
      (P := fun p c _ => ¬ turn p.1.2.1 p.2.1 c) read_id.snd.snd ?_)
    · rintro ⟨_, b, cs⟩
      cases cs <;> rfl
    apply check_not
    apply check_or <;> apply check_and
    · exact check_eq_nat
        read_id.fst.fst.snd.fst.snd
        read_id.fst.snd.fst.snd
    · exact check_not (check_eq_nat read_id.fst.snd.fst.snd
        read_id.snd.fst.snd)
    · exact check_not (check_eq_nat
        read_id.fst.fst.snd.fst.snd
        read_id.fst.snd.fst.snd)
    · exact check_eq_nat read_id.fst.snd.fst.snd
        read_id.snd.fst.snd

private theorem bends_zero_iff (ps : List (ℕ × ℕ)) :
    eachSuffix (fun l => ¬ startsWithTurn l) ps ↔ bends ps ≤ 0 := by
  induction ps with
  | nil => simp [bends, eachSuffix]
  | cons a ps ih =>
    rcases ps with _ | ⟨b, _ | ⟨c, ps⟩⟩
    · simp [bends, startsWithTurn, eachSuffix]
    · simp [bends, startsWithTurn, eachSuffix]
    · change (¬ turn a b c ∧ _) ↔ _
      rw [ih, bends_cons_cons_cons]
      by_cases h : turn a b c <;> simp [h]

-- At every bend, the remaining suffix must fit within the smaller bend budget.
private theorem bends_succ_iff (k : ℕ) (ps : List (ℕ × ℕ)) :
    eachSuffix (fun l => ¬ startsWithTurn l ∨ bends l.tail ≤ k) ps ↔ bends ps ≤ k + 1 := by
  induction ps with
  | nil => simp [bends, eachSuffix]
  | cons a ps ih =>
    rcases ps with _ | ⟨b, _ | ⟨c, ps⟩⟩
    · simp [bends, startsWithTurn, eachSuffix]
    · simp [bends, startsWithTurn, eachSuffix]
    · change ((¬ turn a b c ∨ bends (b :: c :: ps) ≤ k) ∧ _) ↔ _
      rw [ih, bends_cons_cons_cons]
      by_cases h : turn a b c <;> simp [h]
      omega

private theorem check_bends (k : ℕ) : Checks (fun ps => bends ps ≤ k) := by
  induction k with
  | zero => exact check_congr bends_zero_iff (check_suffixes check_noTurn)
  | succ k ih =>
    exact check_congr (bends_succ_iff k)
      (check_suffixes (check_or check_noTurn (check_pullback read_tail ih)))

private theorem check_path (k : ℕ) : Checks (fun ps => IsGridPath ps ∧ bends ps ≤ k) :=
  check_and (check_and (check_not (check_empty read_id))
    (check_and check_nodup_point (check_chain check_gridAdj))) (check_bends k)

private theorem check_edge : Checks (fun p : BkVPGInstance × (ℕ × ℕ) =>
    p.2.1 < p.1.1 ∧ p.2.2 < p.1.1 ∧ p.2.1 ≠ p.2.2 ∧ (p.2.2, p.2.1) ∉ p.1.2) := by
  let input := BkVPGInstance × (ℕ × ℕ)
  have coords := (read_id (α := input)).snd
  have n := (read_id (α := input)).fst.fst
  have es := (read_id (α := input)).fst.snd
  exact check_and (check_lt_nat coords.fst n) (check_and (check_lt_nat coords.snd n)
    (check_and (check_not (check_eq_nat coords.fst coords.snd))
      (check_not (check_mem_point (read_prod coords.snd coords.fst) es))))

private theorem check_touch : Checks (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => touch p.1 p.2) := by
  apply check_exists (f := Prod.fst) read_id.fst
  exact check_mem_point read_id.snd read_id.fst.snd

private theorem check_certificate (k : ℕ) :
    Checks (fun p : BkVPGInstance × Certificate => validCertificate k p.1 p.2) := by
  apply check_and
  · apply check_forall (f := Prod.snd) read_id.snd
    exact check_and (check_lt_nat read_id.snd.fst
      read_id.fst.fst.fst)
      (check_pullback read_id.snd.snd (check_path k))
  · apply check_and
    · apply check_forall (f := fun p : BkVPGInstance × Certificate => p.1.2)
        read_id.fst.snd
      apply check_and <;>
        apply check_exists (f := fun p : (BkVPGInstance × Certificate) × (ℕ × ℕ) => p.1.2)
          read_id.fst.snd
      · exact check_eq_nat read_id.snd.fst
          read_id.fst.snd.fst
      · exact check_eq_nat read_id.snd.fst
          read_id.fst.snd.snd
    · apply check_forall (f := Prod.snd) read_id.snd
      apply check_forall (f := fun p : (BkVPGInstance × Certificate) × _ => p.1.2)
        read_id.fst.snd
      have guard {a b : ℕ} {H : Prop} : a = b ∨ H ↔ (a ≠ b → H) := by tauto
      apply check_congr (fun _ => guard)
      apply check_or
      · exact check_eq_nat read_id.fst.snd.fst read_id.snd.fst
      · apply check_iff
        · have edges : Reads (fun p : ((BkVPGInstance × Certificate) × (ℕ × List (ℕ × ℕ))) ×
              (ℕ × List (ℕ × ℕ)) => p.1.1.1.2) := read_id.fst.fst.fst.snd
          apply check_or
          · exact check_mem_point
              (read_prod read_id.fst.snd.fst read_id.snd.fst)
              edges
          · exact check_mem_point
              (read_prod read_id.snd.fst read_id.fst.snd.fst)
              edges
        · exact check_pullback (P := fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => touch p.1 p.2)
            (read_prod read_id.fst.snd.snd read_id.snd.snd)
            check_touch

private theorem verifier (k : ℕ) : ∃ R : Bits × Bits → Bool, IsPolyTime R ∧
    ∀ x w, R (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧
      WellFormed i ∧ validCertificate k i c := by
  let checkType := BkVPGInstance × Certificate
  have hn : PolyDecodable ℕ := polyDecodable_nat
  have hpt : PolyDecodable (ℕ × ℕ) := polyDecodable_prod hn hn
  have htype : PolyDecodable checkType :=
    polyDecodable_prod (polyDecodable_prod hn (polyDecodable_list hpt))
      (polyDecodable_list (polyDecodable_prod hn (polyDecodable_list hpt)))
  have wellFormed : Checks WellFormed := check_and
    (check_pullback read_id.snd check_nodup_point)
    (check_forall (f := Prod.snd) read_id.snd check_edge)
  obtain ⟨q, hq, he⟩ := check_and
    (check_pullback (read_id (α := checkType)).fst wellFormed) (check_certificate k)
  let F := fun s => (bitDecode (α := checkType) s).isSome && q s
  have hF : IsPolyTime F := IsPolyTime.combine Bool.and (htype id isPolyTime_id) hq
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hg := (polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp hF
  refine ⟨fun p => F (delimit p.1 ++ p.2), polyFromRaw hg ?_, ?_⟩
  · rintro ⟨x, w⟩
    change F (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
    simp [unframeBits_encode]
  · intro x w
    change ((bitDecode (α := checkType) (delimit x ++ w)).isSome && q (delimit x ++ w)) =
      true ↔ _
    constructor
    · intro accepted
      obtain ⟨hd, hq⟩ := Bool.and_eq_true_iff.mp accepted
      obtain ⟨⟨i, c⟩, h⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨hx, hw⟩ := decode_packed_iff.mp h
      exact ⟨i, c, hx, hw, (he h).mp hq⟩
    · rintro ⟨i, c, hx, hw, hi, hc⟩
      have h := decode_packed_iff.mpr ⟨hx, hw⟩
      exact Bool.and_eq_true_iff.mpr ⟨by rw [h]; rfl, (he h).mpr ⟨hi, hc⟩⟩

/-! ### Bounding the encoded certificate -/

private theorem encode_list_bound {α : Type} [BitstringEncoding α] (as : List α) (b : ℕ)
    (hb : ∀ a ∈ as, (bitEncode a).length ≤ b) :
    (bitEncode as).length ≤ as.length * (2 * b + 1) := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    rw [List.length_append, length_delimit,
      List.length_cons, Nat.succ_mul as.length (2 * b + 1)]
    have h₁ := hb a (by simp)
    have h₂ := ih fun a ha => hb a (by simp [ha])
    omega

private theorem input_bounds {x : Bits} {i : BkVPGInstance} (h : bitDecode x = some i) :
    i.2.length ≤ x.length ∧ i.1.size ≤ x.length + 1 := by
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts h
  have h₁ := decoded_list_length_le hr
  have hp' : decodeNat p = i.1 := Option.some.inj hp
  have h₂ := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hp',
    BinaryNatEncoding.length_encodeNat] at h₂
  simp only [List.length_append, length_delimit]
  omega

private theorem certificate_length {k : ℕ} {x : Bits} {i : BkVPGInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hG : IsBkVPG k (Graph i)) :
    let b := (2 * (k + 2) + 1) * x.length
    ∃ w, validCertificate k i w ∧
      (bitEncode w).length ≤ 2 * x.length *
        (4 * (x.length + 1) + 2 * ((b + 1) ^ 2 * (6 * b + 3)) + 3) := by
  dsimp
  let b := (2 * (k + 2) + 1) * x.length
  obtain ⟨hm, hn⟩ := input_bounds hx
  obtain ⟨w, hv, hl, hrows⟩ := certificate_complete hw hG
  have hb : (2 * (k + 2) + 1) * i.2.length ≤ b := Nat.mul_le_mul_left _ hm
  have hrow (r : ℕ × List (ℕ × ℕ)) (hr : r ∈ w) :
      (bitEncode r).length ≤ 2 * (x.length + 1) + (b + 1) ^ 2 * (6 * b + 3) + 1 := by
    obtain ⟨hidx, hlen, hpts⟩ := hrows r hr
    have hi := (Nat.size_le_size hidx.le).trans hn
    have hpts' (p : ℕ × ℕ) (hp : p ∈ r.2) : (bitEncode p).length ≤ 3 * b + 1 := by
      obtain ⟨h₁, h₂⟩ := hpts p hp
      have hx : p.1.size ≤ b := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (h₁.trans hb)
      have hy : p.2.size ≤ b := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (h₂.trans hb)
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    have hlen' : r.2.length ≤ (b + 1) ^ 2 :=
      hlen.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hb) 2)
    have hpath := (encode_list_bound r.2 (3 * b + 1) hpts').trans
      (Nat.mul_le_mul_right _ hlen')
    have he : 2 * (3 * b + 1) + 1 = 6 * b + 3 := by omega
    rw [he] at hpath
    change (delimit (bitEncode r.1) ++ bitEncode r.2).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hsize := (encode_list_bound w _ hrow).trans (Nat.mul_le_mul_right _
    (hl.le.trans (Nat.mul_le_mul_left 2 hm)))
  refine ⟨w, hv, ?_⟩
  change (bitEncode w).length ≤ 2 * x.length *
    (4 * (x.length + 1) + 2 * ((b + 1) ^ 2 * (6 * b + 3)) + 3)
  exact hsize.trans (Nat.mul_le_mul_left _ (by omega))

/-- **RECOGNITION OF B_k-VPG graphs belongs to NP for every fixed `k`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem bkVPGRecognition_mem_NP (k : ℕ) :
    bkVPGRecognitionDec k ∈ Cslib.Complexity.NP := by
  obtain ⟨R, hR, hspec⟩ := verifier k
  let b : Polynomial ℕ := Polynomial.C (2 * (k + 2) + 1) * Polynomial.X
  let p : Polynomial ℕ := 2 * Polynomial.X *
    (4 * (Polynomial.X + 1) + 2 * ((b + 1) ^ 2 * (6 * b + 3)) + 3)
  refine ⟨p, R, hR, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    cases hi : bitDecode (α := BkVPGInstance) x with
    | none => simp [bkVPGRecognitionDec, hi] at hx
    | some i =>
      obtain ⟨hw, hG⟩ : WellFormed i ∧ IsBkVPG k (Graph i) := by
        simpa [bkVPGRecognitionDec, hi] using hx
      obtain ⟨w, hv, hl⟩ := certificate_length hi hw hG
      refine ⟨bitEncode w, ?_, (hspec x _).mpr ⟨i, w, hi, bitDecode_bitEncode w, hw, hv⟩⟩
      simpa [p, b] using hl
  · rintro ⟨w, _, h⟩
    obtain ⟨i, c, hi, _, hw, hc⟩ := (hspec x w).mp h
    simp [bkVPGRecognitionDec, hi, hw, certificate_sound hc]

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition
