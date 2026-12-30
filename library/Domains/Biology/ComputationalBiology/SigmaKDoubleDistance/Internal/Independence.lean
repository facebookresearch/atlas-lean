/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.CompletedNetwork
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent sets and polygons that share no port

Take the network of a cubic graph for polygons of `N ≥ 4` switches. In each copy, polygons no two of
which share an odd port are an independent set of the graph in which each edge of the cubic graph
becomes a path through its twelve windows. So the largest such family has, in each copy, exactly `6`
polygons per edge more than the largest independent set of the cubic graph has vertices.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance.Internal.Gadget

/-- `S` is a set of vertices of `G`, and no edge has both its ends in `S`. -/
def Cubic.Indep (G : Cubic) (S : Finset ℕ) : Prop :=
  (∀ v ∈ S, v < G.nv) ∧ ∀ e < G.ne, ¬ (G.ends e 0 ∈ S ∧ G.ends e 1 ∈ S)

/-- No two polygons of `F` leave a common switch by the same out-slot. -/
private def Cubic.NoSharedPort (G : Cubic) (m : ℕ) (F : Finset (Fin 2 × Fin G.nv × Fin 19)) :
    Prop :=
  ∀ P ∈ F, ∀ P' ∈ F, P ≠ P' → ∀ j j',
    (G.csqs m P j, G.coutc m P j) ≠ (G.csqs m P' j', G.coutc m P' j')

section Shares

variable {G : Cubic} {m : ℕ}

private theorem NoSharedPort.no_conf (hm : 3 ≤ m) {F : Finset (Fin 2 × Fin G.nv × Fin 19)}
    (hF : G.NoSharedPort m F)
    {P P' : Fin 2 × Fin G.nv × Fin 19} (hP : P ∈ F) (hP' : P' ∈ F) (he : P.1 = P'.1)
    (hc : G.Conf P.2.1 P.2.2 P'.2.1 P'.2.2) : False := by
  obtain ⟨j, hj, j', hj', h1, h2⟩ := conf_shares (by omega : 4 ≤ m + 1) hc
  have hne : P ≠ P' := by
    rintro rfl
    rcases hc with ⟨-, h0, s, -, h1⟩ | ⟨-, h0, s, -, h1⟩ | ⟨-, s, -, i, -, h | h⟩ |
      ⟨h, -⟩ <;> omega
  apply hF P hP P' hP' hne ⟨j, by omega⟩ ⟨j', by omega⟩
  simp only [Cubic.csqs, Cubic.coutc, he, h1, h2]

end Shares

section Extract

variable {G : Cubic} {m : ℕ}

/-- The slot of the chain on which polygon `q ≥ 1` is a window. -/
private def slotOf (q : ℕ) : ℕ := (q - 1) / 6

/-- The index of polygon `q ≥ 1` among the windows of its chain. -/
private def winOf (q : ℕ) : ℕ := (q - 1) % 6

/-- The edge of the chain on which a polygon with `P.2.2 ≠ 0` is a window. -/
private def Cubic.edgeOf (G : Cubic) (P : Fin 2 × Fin G.nv × Fin 19) : ℕ :=
  G.inc P.2.1 (slotOf P.2.2)

/-- The index of a window among the six pairs of consecutive windows along the path of an edge. -/
private def Cubic.pairIdx (G : Cubic) (P : Fin 2 × Fin G.nv × Fin 19) : ℕ :=
  if G.side P.2.1 (slotOf P.2.2) = 0 then winOf P.2.2 / 2 else 3 + (5 - winOf P.2.2) / 2

/-- The index of a window among five pairs of consecutive windows along the path of an edge, when
the first windows of its two chains are left out. -/
private def Cubic.pairIdx' (G : Cubic) (P : Fin 2 × Fin G.nv × Fin 19) : ℕ :=
  if G.side P.2.1 (slotOf P.2.2) = 0 then (winOf P.2.2 - 1) / 2
  else if winOf P.2.2 = 5 then 2 else 3 + (4 - winOf P.2.2) / 2

private theorem same_side_eq (hG : G.Ok) {P P' : Fin 2 × Fin G.nv × Fin 19}
    (hE : G.edgeOf P = G.edgeOf P')
    (hd : G.side P.2.1 (slotOf P.2.2) = G.side P'.2.1 (slotOf P'.2.2)) :
    P.2.1 = P'.2.1 ∧ slotOf P.2.2 = slotOf P'.2.2 := by
  have hs : slotOf P.2.2 < 3 := by unfold slotOf; omega
  have hs' : slotOf P'.2.2 < 3 := by unfold slotOf; omega
  have h1 := hG.ends_side P.2.1.isLt hs
  have h2 := hG.ends_side P'.2.1.isLt hs'
  have h3 := hG.slotAt_side P.2.1.isLt hs
  have h4 := hG.slotAt_side P'.2.1.isLt hs'
  unfold Cubic.edgeOf at hE
  rw [hE, hd] at h1 h3
  exact ⟨Fin.ext (h1.symm.trans h2), h3.symm.trans h4⟩

private theorem eq_of_parts {P P' : Fin 2 × Fin G.nv × Fin 19}
    (he : P.1 = P'.1) (hv : P.2.1 = P'.2.1)
    (hq : P.2.2.val ≠ 0) (hq' : P'.2.2.val ≠ 0) (hs : slotOf P.2.2 = slotOf P'.2.2)
    (hi : winOf P.2.2 = winOf P'.2.2) : P = P' := by
  obtain ⟨a, b, c⟩ := P
  obtain ⟨a', b', c'⟩ := P'
  simp only at he hv hq hq' hs hi
  subst he hv
  unfold slotOf at hs
  unfold winOf at hi
  have : c = c' := Fin.ext (by omega)
  subst this
  rfl

private theorem conf_of_win {P P' : Fin 2 × Fin G.nv × Fin 19} (hq : P.2.2.val ≠ 0)
    (hq' : P'.2.2.val ≠ 0) (hv : P.2.1 = P'.2.1) (hs : slotOf P.2.2 = slotOf P'.2.2)
    (hi : winOf P.2.2 + 1 = winOf P'.2.2) : G.Conf P.2.1 P.2.2 P'.2.1 P'.2.2 := by
  have h19 := P.2.2.isLt
  have h19' := P'.2.2.isLt
  unfold slotOf at hs
  unfold winOf at hi
  refine .inr (.inr (.inl ⟨congrArg Fin.val hv, (P.2.2.val - 1) / 6, by omega,
    (P.2.2.val - 1) % 6, by omega, .inl ⟨by omega, by omega⟩⟩))

private theorem conf_merge (hG : G.Ok) {P P' : Fin 2 × Fin G.nv × Fin 19} (hq : P.2.2.val ≠ 0)
    (hq' : P'.2.2.val ≠ 0) (hE : G.edgeOf P = G.edgeOf P')
    (hd : G.side P.2.1 (slotOf P.2.2) ≠ G.side P'.2.1 (slotOf P'.2.2))
    (hi : winOf P.2.2 = 5) (hi' : winOf P'.2.2 = 5) : G.Conf P.2.1 P.2.2 P'.2.1 P'.2.2 := by
  have hpos := Nat.pos_of_ne_zero hq
  have hpos' := Nat.pos_of_ne_zero hq'
  have hs : slotOf P.2.2 < 3 := by unfold slotOf; omega
  have hs' : slotOf P'.2.2 < 3 := by unfold slotOf; omega
  have h1 := hG.ends_side P.2.1.isLt hs
  have h2 := hG.ends_side P'.2.1.isLt hs'
  unfold Cubic.edgeOf at hE
  have hne : P.2.1.val ≠ P'.2.1.val := by
    intro h
    have he := hG.inc_lt _ _ P.2.1.isLt hs
    have hsd := Cubic.side_lt (G := G) (v := P.2.1) (s := slotOf P.2.2)
    have hsd' := Cubic.side_lt (G := G) (v := P'.2.1) (s := slotOf P'.2.2)
    have hn := hG.ends_ne _ he
    rw [hE] at h1 hn
    have : G.side P.2.1 (slotOf P.2.2) = 0 ∨ G.side P.2.1 (slotOf P.2.2) = 1 := by omega
    rcases this with h0 | h0 <;> rw [h0] at h1
    · have : G.side P'.2.1 (slotOf P'.2.2) = 1 := by omega
      rw [this] at h2; exact hn (h1.trans (h.trans h2.symm))
    · have : G.side P'.2.1 (slotOf P'.2.2) = 0 := by omega
      rw [this] at h2; exact hn (h2.trans (h.symm.trans h1.symm))
  unfold slotOf winOf at *
  refine .inr (.inr (.inr ⟨hne, (P.2.2.val - 1) / 6, hs, (P'.2.2.val - 1) / 6, hs', by omega,
    by omega, hE⟩))

/-- **At most six windows of an edge.** For `m ≥ 3` and consistent tables, polygons that share no
odd port include, in each copy, at most six windows of the chains of an edge. -/
private theorem edge_bound (hm : 3 ≤ m) (hG : G.Ok) {F : Finset (Fin 2 × Fin G.nv × Fin 19)}
    (hF : G.NoSharedPort m F) (e : Fin 2) (E : ℕ) :
    (F.filter fun P => P.1 = e ∧ P.2.2.val ≠ 0 ∧ G.edgeOf P = E).card ≤ 6 := by
  classical
  have key := Finset.card_le_card_of_injOn (G.pairIdx) (t := Finset.range 6)
    (s := F.filter fun P => P.1 = e ∧ P.2.2.val ≠ 0 ∧ G.edgeOf P = E) ?_ ?_
  · simpa using key
  · intro P hP
    simp only [Finset.coe_range, Set.mem_Iio]
    unfold Cubic.pairIdx winOf
    split_ifs <;> omega
  · intro P hP P' hP' hidx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hP hP'
    obtain ⟨hPF, he, hq, hE⟩ := hP
    obtain ⟨hPF', he', hq', hE'⟩ := hP'
    by_contra hne
    have hsd := Cubic.side_lt (G := G) (v := P.2.1) (s := slotOf P.2.2)
    have hsd' := Cubic.side_lt (G := G) (v := P'.2.1) (s := slotOf P'.2.2)
    have hside : G.side P.2.1 (slotOf P.2.2) = G.side P'.2.1 (slotOf P'.2.2) := by
      unfold Cubic.pairIdx winOf at hidx
      split_ifs at hidx <;> omega
    obtain ⟨hv, hs⟩ := same_side_eq hG (hE.trans hE'.symm) hside
    have hw : winOf P.2.2 ≠ winOf P'.2.2 := fun h =>
      hne (eq_of_parts (he.trans he'.symm) hv hq hq' hs h)
    have h6 : winOf P.2.2 < 6 := by unfold winOf; omega
    have h6' : winOf P'.2.2 < 6 := by unfold winOf; omega
    unfold Cubic.pairIdx at hidx
    rw [hside] at hidx
    have hcons : winOf P.2.2 + 1 = winOf P'.2.2 ∨ winOf P'.2.2 + 1 = winOf P.2.2 := by
      split_ifs at hidx <;> omega
    rcases hcons with h | h
    · exact NoSharedPort.no_conf hm hF hPF hPF' (he.trans he'.symm) (conf_of_win hq hq' hv hs h)
    · exact NoSharedPort.no_conf hm hF hPF' hPF (he'.trans he.symm)
        (conf_of_win hq' hq hv.symm hs.symm h)

private theorem end_of_chain (hG : G.Ok) (P : Fin 2 × Fin G.nv × Fin 19) :
    G.ends (G.edgeOf P) (G.side P.2.1 (slotOf P.2.2)) = P.2.1 :=
  hG.ends_side P.2.1.isLt (by unfold slotOf; omega)

/-- **At most five windows of an edge whose ends are both taken.** For `m ≥ 3` and consistent
tables, let polygons share no odd port, and let the junction polygons of both ends of an edge in one
copy be among them. Then at most five of them are windows of the chains of this edge in this
copy. -/
private theorem edge_bound5 (hm : 3 ≤ m) (hG : G.Ok) {F : Finset (Fin 2 × Fin G.nv × Fin 19)}
    (hF : G.NoSharedPort m F) (e : Fin 2) (E : ℕ)
    (ha : ∀ v : Fin G.nv, v.val = G.ends E 0 → (e, v, (0 : Fin 19)) ∈ F)
    (hb : ∀ v : Fin G.nv, v.val = G.ends E 1 → (e, v, (0 : Fin 19)) ∈ F) :
    (F.filter fun P => P.1 = e ∧ P.2.2.val ≠ 0 ∧ G.edgeOf P = E).card ≤ 5 := by
  classical
  have hw1 : ∀ P ∈ F.filter (fun P => P.1 = e ∧ P.2.2.val ≠ 0 ∧ G.edgeOf P = E),
      1 ≤ winOf P.2.2 := by
    intro P hP
    simp only [Finset.mem_filter] at hP
    obtain ⟨hPF, he, hq, hE⟩ := hP
    by_contra h0
    have hw0 : winOf P.2.2 = 0 := by omega
    have hend := end_of_chain hG P
    rw [hE] at hend
    have hsd := Cubic.side_lt (G := G) (v := P.2.1) (s := slotOf P.2.2)
    have hJ : (e, P.2.1, (0 : Fin 19)) ∈ F := by
      rcases (show G.side P.2.1 (slotOf P.2.2) = 0 ∨ G.side P.2.1 (slotOf P.2.2) = 1 by omega)
        with h | h <;> rw [h] at hend
      · exact ha _ hend.symm
      · exact hb _ hend.symm
    apply NoSharedPort.no_conf hm hF hJ hPF he.symm
    unfold winOf at hw0
    exact .inl ⟨rfl, rfl, slotOf P.2.2, by unfold slotOf; omega, by unfold slotOf; omega⟩
  have key := Finset.card_le_card_of_injOn (G.pairIdx') (t := Finset.range 5)
    (s := F.filter fun P => P.1 = e ∧ P.2.2.val ≠ 0 ∧ G.edgeOf P = E) ?_ ?_
  · simpa using key
  · intro P hP
    have := hw1 P hP
    simp only [Finset.coe_range, Set.mem_Iio]
    have h6 : winOf P.2.2 < 6 := by unfold winOf; omega
    unfold Cubic.pairIdx'
    split_ifs <;> omega
  · intro P hP P' hP' hidx
    have h1 := hw1 P hP
    have h1' := hw1 P' hP'
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hP hP'
    obtain ⟨hPF, he, hq, hE⟩ := hP
    obtain ⟨hPF', he', hq', hE'⟩ := hP'
    by_contra hne
    have h6 : winOf P.2.2 < 6 := by unfold winOf; omega
    have h6' : winOf P'.2.2 < 6 := by unfold winOf; omega
    have hsd := Cubic.side_lt (G := G) (v := P.2.1) (s := slotOf P.2.2)
    have hsd' := Cubic.side_lt (G := G) (v := P'.2.1) (s := slotOf P'.2.2)
    by_cases hside : G.side P.2.1 (slotOf P.2.2) = G.side P'.2.1 (slotOf P'.2.2)
    · obtain ⟨hv, hs⟩ := same_side_eq hG (hE.trans hE'.symm) hside
      have hw : winOf P.2.2 ≠ winOf P'.2.2 := fun h =>
        hne (eq_of_parts (he.trans he'.symm) hv hq hq' hs h)
      unfold Cubic.pairIdx' at hidx
      rw [hside] at hidx
      have hcons : winOf P.2.2 + 1 = winOf P'.2.2 ∨ winOf P'.2.2 + 1 = winOf P.2.2 := by
        split_ifs at hidx <;> omega
      rcases hcons with h | h
      · exact NoSharedPort.no_conf hm hF hPF hPF' (he.trans he'.symm) (conf_of_win hq hq' hv hs h)
      · exact NoSharedPort.no_conf hm hF hPF' hPF (he'.trans he.symm)
          (conf_of_win hq' hq hv.symm hs.symm h)
    · have h55 : winOf P.2.2 = 5 ∧ winOf P'.2.2 = 5 := by
        unfold Cubic.pairIdx' at hidx
        split_ifs at hidx <;> omega
      exact NoSharedPort.no_conf hm hF hPF hPF' (he.trans he'.symm)
        (conf_merge hG hq hq' (hE.trans hE'.symm) hside h55.1 h55.2)

/-- **From polygons to independent sets.** For `m ≥ 3` and consistent tables, let the polygons of
`F` share no odd port. For each copy `e` there is an independent set `S` such that at most
`|S| + 6 ne` polygons of `F` lie in copy `e`. -/
private theorem exists_indep (hm : 3 ≤ m) (hG : G.Ok) {F : Finset (Fin 2 × Fin G.nv × Fin 19)}
    (hF : G.NoSharedPort m F) (e : Fin 2) :
    ∃ S, G.Indep S ∧ (F.filter fun P => P.1 = e).card ≤ S.card + 6 * G.ne := by
  classical
  set F1 := F.filter fun P => P.1 = e
  set J := F1.filter fun P => P.2.2.val = 0
  set C := F1.filter fun P => P.2.2.val ≠ 0
  have hsplit : F1.card = J.card + C.card :=
    (Finset.card_filter_add_card_filter_not (s := F1) (fun P => P.2.2.val = 0)).symm
  set jset := J.image fun P => P.2.1.val
  have hjcard : jset.card = J.card := by
    apply Finset.card_image_of_injOn
    intro P hP P' hP' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, F1, J, Finset.mem_filter] at hP hP'
    obtain ⟨a, b, c⟩ := P
    obtain ⟨a', b', c'⟩ := P'
    simp only at hP hP' h
    have h1 : a = a' := hP.1.2.trans hP'.1.2.symm
    have h2 : b = b' := Fin.ext h
    have h3 : c = c' := Fin.ext (hP.2.trans hP'.2.symm)
    subst h1 h2 h3; rfl
  set bad := (Finset.range G.ne).filter fun E => G.ends E 0 ∈ jset ∧ G.ends E 1 ∈ jset
  refine ⟨jset \ bad.image (fun E => G.ends E 0), ⟨?_, ?_⟩, ?_⟩
  · intro v hv
    simp only [Finset.mem_sdiff, jset, Finset.mem_image] at hv
    obtain ⟨⟨P, -, rfl⟩, -⟩ := hv
    exact P.2.1.isLt
  · intro E hE ⟨h0, h1⟩
    simp only [Finset.mem_sdiff] at h0 h1
    apply h0.2
    exact Finset.mem_image.mpr ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hE, h0.1, h1.1⟩,
      rfl⟩
  · have hmaps : ∀ P ∈ C, G.edgeOf P ∈ Finset.range G.ne := by
      intro P hP
      simp only [C, Finset.mem_filter] at hP
      exact Finset.mem_range.mpr (hG.inc_lt _ _ P.2.1.isLt (by unfold slotOf; omega))
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    have hper : ∀ E ∈ Finset.range G.ne, (C.filter fun P => G.edgeOf P = E).card +
        (if E ∈ bad then 1 else 0) ≤ 6 := by
      intro E hE
      have hCE : (C.filter fun P => G.edgeOf P = E) =
          F.filter fun P => P.1 = e ∧ P.2.2.val ≠ 0 ∧ G.edgeOf P = E := by
        ext P; simp only [C, F1, Finset.mem_filter]; tauto
      rw [hCE]
      split_ifs with hb
      · have hb' := (Finset.mem_filter.mp hb).2
        have h5 := edge_bound5 hm hG hF e E (fun v hv => ?_) (fun v hv => ?_)
        · omega
        · obtain ⟨P, hP, hPv⟩ := Finset.mem_image.mp hb'.1
          simp only [J, F1, Finset.mem_filter] at hP
          have : P = (e, v, 0) := by
            obtain ⟨a, b, c⟩ := P
            simp only at hP hPv
            rw [hP.1.2]; congr 1; congr 1
            · exact Fin.ext (hPv.trans hv.symm)
            · exact Fin.ext hP.2
          rw [← this]; exact hP.1.1
        · obtain ⟨P, hP, hPv⟩ := Finset.mem_image.mp hb'.2
          simp only [J, F1, Finset.mem_filter] at hP
          have : P = (e, v, 0) := by
            obtain ⟨a, b, c⟩ := P
            simp only at hP hPv
            rw [hP.1.2]; congr 1; congr 1
            · exact Fin.ext (hPv.trans hv.symm)
            · exact Fin.ext hP.2
          rw [← this]; exact hP.1.1
      · have := edge_bound hm hG hF e E; omega
    have hsum2 := Finset.sum_le_sum hper
    rw [Finset.sum_add_distrib, ← hsum, Finset.sum_const, Finset.card_range,
      smul_eq_mul] at hsum2
    have hbad : (∑ E ∈ Finset.range G.ne, if E ∈ bad then 1 else 0) = bad.card := by
      rw [Finset.sum_boole, Nat.cast_id]
      apply congrArg Finset.card
      ext E
      simp only [Finset.mem_filter, Finset.mem_range, bad]
      tauto
    rw [hbad] at hsum2
    have hsd := Finset.le_card_sdiff (bad.image fun E => G.ends E 0) jset
    have him := Finset.card_image_le (s := bad) (f := fun E => G.ends E 0)
    omega

end Extract

section Build

variable {G : Cubic} {m : ℕ}

/-- The parity of the windows chosen on the chain of a polygon. At the first end of an edge it is
`1` when that end is in `S`; at the second end it is `1` when the first end is not in `S`. -/
private def Cubic.par (G : Cubic) (S : Finset ℕ) (P : Fin 2 × Fin G.nv × Fin 19) : ℕ :=
  if G.side P.2.1 (slotOf P.2.2) = 0 then (if G.ends (G.edgeOf P) 0 ∈ S then 1 else 0)
  else (if G.ends (G.edgeOf P) 0 ∈ S then 0 else 1)

/-- The polygons chosen for `S`: the junction polygons of its vertices, and on each chain the
windows whose index has the parity `par`. -/
private def Cubic.chosen (G : Cubic) (S : Finset ℕ) (P : Fin 2 × Fin G.nv × Fin 19) : Prop :=
  (P.2.2.val = 0 ∧ P.2.1.val ∈ S) ∨ (P.2.2.val ≠ 0 ∧ winOf P.2.2 % 2 = G.par S P)

private instance instDecidableChosen (S : Finset ℕ) : DecidablePred (G.chosen S) := fun P => by
  unfold Cubic.chosen; infer_instance

private theorem chosen_pd (hm : 3 ≤ m) (hG : G.Ok) {S : Finset ℕ} (hS : G.Indep S) :
    G.NoSharedPort m (Finset.univ.filter fun P => G.chosen S P) := by
  classical
  intro P hP P' hP' hne j j' hsh
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hP'
  simp only [Cubic.csqs, Cubic.coutc, Prod.mk.injEq, CNode.real.injEq] at hsh
  obtain ⟨⟨he, hsq⟩, hout⟩ := hsh
  rcases shares_conf (by omega : 4 ≤ m + 1) hG P.2.1.isLt P.2.2.isLt P'.2.2.isLt j.isLt j'.isLt
    hsq hout with ⟨hv, hq⟩ | hc
  · apply hne
    obtain ⟨a, b, c⟩ := P
    obtain ⟨a', b', c'⟩ := P'
    simp only at he hv hq
    rw [Fin.ext he, Fin.ext hv, Fin.ext hq]
  · -- every way of being joined contradicts the choice
    have hsd := Cubic.side_lt (G := G) (v := P.2.1) (s := slotOf P.2.2)
    have hsd' := Cubic.side_lt (G := G) (v := P'.2.1) (s := slotOf P'.2.2)
    rcases hc with ⟨hv, hq, s, hs, hq'⟩ | ⟨hv, hq', s, hs, hq⟩ |
      ⟨hv, s, hs, i, hi, ⟨hq, hq'⟩ | ⟨hq', hq⟩⟩ | ⟨hv, s, hs, s', hs', hq, hq', hinc⟩
    · -- junction and first window
      rcases hP with ⟨-, hvS⟩ | ⟨h0, -⟩
      · rcases hP' with ⟨h0', -⟩ | ⟨-, hpar⟩
        · omega
        · have hsl : slotOf P'.2.2 = s := by unfold slotOf; omega
          have hw : winOf P'.2.2 = 0 := by unfold winOf; omega
          rw [hw] at hpar
          unfold Cubic.par at hpar
          have hend := end_of_chain hG P'
          rw [hsl] at hend hpar
          have hE : G.edgeOf P' < G.ne := hG.inc_lt _ _ P'.2.1.isLt (by unfold slotOf; omega)
          have hsds := Cubic.side_lt (G := G) (v := P'.2.1) (s := s)
          split_ifs at hpar with h1 h2 h2 <;> first
            | (simp at hpar; done)
            | exact absurd (by rw [h1] at hend; rw [hend, ← hv]; exact hvS) h2
            | exact hS.2 _ hE ⟨h2, by
                rw [show G.side P'.2.1 s = 1 by omega] at hend; rw [hend, ← hv]; exact hvS⟩
      · omega
    · rcases hP' with ⟨-, hvS⟩ | ⟨h0, -⟩
      · rcases hP with ⟨h0', -⟩ | ⟨-, hpar⟩
        · omega
        · have hsl : slotOf P.2.2 = s := by unfold slotOf; omega
          have hw : winOf P.2.2 = 0 := by unfold winOf; omega
          rw [hw] at hpar
          unfold Cubic.par at hpar
          have hend := end_of_chain hG P
          rw [hsl] at hend hpar
          have hE : G.edgeOf P < G.ne := hG.inc_lt _ _ P.2.1.isLt (by unfold slotOf; omega)
          have hsds := Cubic.side_lt (G := G) (v := P.2.1) (s := s)
          split_ifs at hpar with h1 h2 h2 <;> first
            | (simp at hpar; done)
            | exact absurd (by rw [h1] at hend; rw [hend, hv]; exact hvS) h2
            | exact hS.2 _ hE ⟨h2, by
                rw [show G.side P.2.1 s = 1 by omega] at hend; rw [hend, hv]; exact hvS⟩
      · omega
    · -- consecutive windows of a chain
      rcases hP with ⟨h0, -⟩ | ⟨-, hpar⟩
      · omega
      rcases hP' with ⟨h0', -⟩ | ⟨-, hpar'⟩
      · omega
      have hsl : slotOf P.2.2 = slotOf P'.2.2 := by unfold slotOf; omega
      have hvv : P.2.1 = P'.2.1 := Fin.ext hv
      have hpp : G.par S P = G.par S P' := by
        unfold Cubic.par Cubic.edgeOf; rw [hsl, hvv]
      unfold winOf at hpar hpar'
      omega
    · rcases hP with ⟨h0, -⟩ | ⟨-, hpar⟩
      · omega
      rcases hP' with ⟨h0', -⟩ | ⟨-, hpar'⟩
      · omega
      have hsl : slotOf P.2.2 = slotOf P'.2.2 := by unfold slotOf; omega
      have hvv : P.2.1 = P'.2.1 := Fin.ext hv
      have hpp : G.par S P = G.par S P' := by
        unfold Cubic.par Cubic.edgeOf; rw [hsl, hvv]
      unfold winOf at hpar hpar'
      omega
    · -- the last windows at the two ends of an edge
      rcases hP with ⟨h0, -⟩ | ⟨-, hpar⟩
      · omega
      rcases hP' with ⟨h0', -⟩ | ⟨-, hpar'⟩
      · omega
      have hsl : slotOf P.2.2 = s := by unfold slotOf; omega
      have hsl' : slotOf P'.2.2 = s' := by unfold slotOf; omega
      have hw : winOf P.2.2 = 5 := by unfold winOf; omega
      have hw' : winOf P'.2.2 = 5 := by unfold winOf; omega
      have hE : G.edgeOf P = G.edgeOf P' := by unfold Cubic.edgeOf; rw [hsl, hsl']; exact hinc
      have hside : G.side P.2.1 (slotOf P.2.2) ≠ G.side P'.2.1 (slotOf P'.2.2) := by
        intro h
        have := (same_side_eq hG (P := P) (P' := P') hE h).1
        exact hv (congrArg Fin.val this)
      rw [hw] at hpar
      rw [hw'] at hpar'
      unfold Cubic.par at hpar hpar'
      rw [← hE] at hpar'
      split_ifs at hpar hpar' <;> omega

/-- The parity `par` for the chain at end `d` of the edge `e`. -/
private def Cubic.parE (G : Cubic) (S : Finset ℕ) (e d : ℕ) : ℕ :=
  if d = 0 then (if G.ends e 0 ∈ S then 1 else 0) else (if G.ends e 0 ∈ S then 0 else 1)

private theorem parE_lt {S : Finset ℕ} {e d : ℕ} : G.parE S e d < 2 := by
  unfold Cubic.parE; split_ifs <;> omega

/-- The `k`-th window chosen on the chain at end `d` of the edge `e`, in copy `x`. -/
private def Cubic.takenW (G : Cubic) (hG : G.Ok) (S : Finset ℕ) (x : Fin 2) (e d k : ℕ)
    (he : e < G.ne)
    (hd : d < 2) (hk : k < 3) : Fin 2 × Fin G.nv × Fin 19 :=
  (x, ⟨G.ends e d, hG.ends_lt e d he hd⟩, ⟨1 + 6 * G.slotAt e d + (2 * k + G.parE S e d), by
    have := Cubic.slotAt_lt (G := G) (e := e) (d := d)
    have := parE_lt (G := G) (S := S) (e := e) (d := d); omega⟩)

private theorem takenW_chosen (hG : G.Ok) {S : Finset ℕ} (x : Fin 2) {e d k : ℕ} (he : e < G.ne)
    (hd : d < 2) (hk : k < 3) : G.chosen S (G.takenW hG S x e d k he hd hk) := by
  right
  have hs := Cubic.slotAt_lt (G := G) (e := e) (d := d)
  have hp := parE_lt (G := G) (S := S) (e := e) (d := d)
  simp only [Cubic.takenW]
  refine ⟨by omega, ?_⟩
  have hsl : slotOf (1 + 6 * G.slotAt e d + (2 * k + G.parE S e d)) = G.slotAt e d := by
    unfold slotOf; omega
  have hw : winOf (1 + 6 * G.slotAt e d + (2 * k + G.parE S e d)) = 2 * k + G.parE S e d := by
    unfold winOf; omega
  simp only [Cubic.par, Cubic.edgeOf, hsl, hw, hG.inc_slotAt he hd, hG.side_slotAt he hd]
  unfold Cubic.parE
  split_ifs <;> omega

/-- **From independent sets to polygons.** For `m ≥ 3` and consistent tables, an independent set `S`
gives a family of at least `2 (|S| + 6 ne)` polygons that share no odd port. -/
private theorem exists_family (hm : 3 ≤ m) (hG : G.Ok) {S : Finset ℕ} (hS : G.Indep S) :
    ∃ F, G.NoSharedPort m F ∧ 2 * (S.card + 6 * G.ne) ≤ F.card := by
  classical
  refine ⟨Finset.univ.filter fun P => G.chosen S P, chosen_pd hm hG hS, ?_⟩
  set A : Finset (Fin 2 × Fin G.nv × Fin 19) :=
    ((Finset.univ : Finset (Fin 2)) ×ˢ S.attach).image fun z =>
      (z.1, ⟨z.2.1, hS.1 _ z.2.2⟩, (0 : Fin 19))
  set B : Finset (Fin 2 × Fin G.nv × Fin 19) :=
    ((Finset.univ : Finset (Fin 2)) ×ˢ ((Finset.range G.ne).attach ×ˢ
      ((Finset.range 2).attach ×ˢ (Finset.range 3).attach))).image fun z =>
      G.takenW hG S z.1 z.2.1.1 z.2.2.1.1 z.2.2.2.1 (Finset.mem_range.mp z.2.1.2)
        (Finset.mem_range.mp z.2.2.1.2) (Finset.mem_range.mp z.2.2.2.2)
  have hA : A.card = 2 * S.card := by
    rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Finset.card_attach]
    rintro ⟨x, v, hv⟩ ⟨x', v', hv'⟩ h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    rfl
  have hB : B.card = 2 * (6 * G.ne) := by
    rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_product,
      Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_attach,
      Finset.card_attach, Finset.card_attach, Finset.card_range, Finset.card_range,
      Finset.card_range]
    · ring
    rintro ⟨x, ⟨e, he⟩, ⟨d, hd⟩, ⟨k, hk⟩⟩ ⟨x', ⟨e', he'⟩, ⟨d', hd'⟩, ⟨k', hk'⟩⟩ h
    simp only [Cubic.takenW, Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    have he2 := Finset.mem_range.mp he
    have he2' := Finset.mem_range.mp he'
    have hd2 := Finset.mem_range.mp hd
    have hd2' := Finset.mem_range.mp hd'
    have hk2 := Finset.mem_range.mp hk
    have hk2' := Finset.mem_range.mp hk'
    have hs := Cubic.slotAt_lt (G := G) (e := e) (d := d)
    have hs' := Cubic.slotAt_lt (G := G) (e := e') (d := d')
    have hp := parE_lt (G := G) (S := S) (e := e) (d := d)
    have hp' := parE_lt (G := G) (S := S) (e := e') (d := d')
    have hsl : G.slotAt e d = G.slotAt e' d' := by omega
    have hee : e = e' := by
      have h3 := hG.inc_slotAt he2 hd2
      have h4 := hG.inc_slotAt he2' hd2'
      rw [h1, hsl] at h3
      exact h3.symm.trans h4
    subst hee
    have hdd : d = d' := by
      by_contra hne
      have := hG.ends_ne e he2
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;>
        rcases (show d' = 0 ∨ d' = 1 by omega) with rfl | rfl
      · exact hne rfl
      · exact this h1
      · exact this h1.symm
      · exact hne rfl
    subst hdd
    have hkk : k = k' := by omega
    subst hkk
    rfl
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro P hPA hPB
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hPA
    obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hPB
    have := congrArg (fun P : Fin 2 × Fin G.nv × Fin 19 => P.2.2.val) hw
    simp only [Cubic.takenW] at this
    omega
  have hsub : A ∪ B ⊆ Finset.univ.filter fun P => G.chosen S P := by
    intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hP with h | h
    · obtain ⟨⟨x, v, hv⟩, -, rfl⟩ := Finset.mem_image.mp h
      exact .inl ⟨rfl, hv⟩
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp h
      exact takenW_chosen hG _ _ _ _
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hA, hB] at this
  omega

end Build

section Core

variable {G : Cubic} {m : ℕ}

/-- **Independent sets and costs.** Let `m ≥ 3` and let the tables of `G` be consistent. Then `G`
has an independent set of at least `K` vertices exactly when the circular instance of its completed
network has a resolution of cost at most `4 n - 4 (K + 6 ne)` at cutoff `.finite m`, where `n` is
the number of switches of the completed network and `ne` the number of edges of `G`. -/
theorem core_iff (hm : 3 ≤ m) (hG : G.Ok) (K : ℕ) :
    (∃ S, G.Indep S ∧ K ≤ S.card) ↔
      ∃ c, resolutionCost (.finite m) (portInstance (G.cnodes (m + 1)).length
        (nxL (G.cnodes (m + 1)) (.fill 0 0) (G.cnx (m + 1)))) c ≤
          4 * ((G.cnodes (m + 1)).length : ℤ) - 4 * (K + 6 * G.ne) := by
  classical
  rw [(polySystemL hm hG).cost_iff]
  constructor
  · rintro ⟨S, hS, hK⟩
    obtain ⟨F, hF, hcard⟩ := exists_family hm hG hS
    refine ⟨F, hF, ?_⟩
    have : (2 * (K + 6 * G.ne) : ℤ) ≤ F.card := by
      exact_mod_cast (by omega : 2 * (K + 6 * G.ne) ≤ F.card)
    linarith
  · rintro ⟨F, hF, hb⟩
    have hF2 : 2 * (K + 6 * G.ne) ≤ F.card := by
      have : (2 * (K + 6 * G.ne) : ℤ) ≤ F.card := by linarith
      exact_mod_cast this
    have hsplit : F.card = (F.filter fun P => P.1 = 0).card + (F.filter fun P => P.1 = 1).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext P
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h
          rcases Fin.exists_fin_two.mp ⟨P.1, rfl⟩ with h0 | h1
          · exact .inl ⟨h, h0⟩
          · exact .inr ⟨h, h1⟩
        · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · rw [Finset.disjoint_left]
        intro P h0 h1
        simp only [Finset.mem_filter] at h0 h1
        rw [h0.2] at h1; exact absurd h1.2 (by decide)
    rcases Nat.lt_or_ge (F.filter fun P => P.1 = 0).card (K + 6 * G.ne) with h | h
    · obtain ⟨S, hS, hcard⟩ := exists_indep hm hG hF 1
      exact ⟨S, hS, by omega⟩
    · obtain ⟨S, hS, hcard⟩ := exists_indep hm hG hF 0
      exact ⟨S, hS, by omega⟩

end Core

end Cslib.Bioinformatics.SigmaKDoubleDistance.Internal.Gadget
