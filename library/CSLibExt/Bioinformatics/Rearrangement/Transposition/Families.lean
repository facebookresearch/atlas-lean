/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.Transposition.Triples
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.Lifting
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.Coverage
import Mathlib.Data.List.Sort

/-!
# Encoding a family of crossing triples

Consider two or three disjoint backward triples in a framed permutation. If each gap of the
distinguished triple is crossed by another triple in the family, their relative order admits a
checked three-cut plan. Its lift is legal and gains four odd cycles.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph

open Equiv Equiv.Perm

private theorem idx_order {w : List ℕ} (key : ℕ → ℕ) (hs : w.Pairwise (fun i j => key i ≤ key j))
    {a b : ℕ} (ha : a ∈ w) (hb : b ∈ w) (hne : key a = key b → a = b) :
    key a < key b ↔ w.idxOf a < w.idxOf b := by
  have compare {x y : ℕ} (hx : x ∈ w) (hy : y ∈ w) (h : w.idxOf x < w.idxOf y) : key x ≤ key y := by
    have v := List.pairwise_iff_getElem.1 hs _ _ (List.idxOf_lt_length_iff.2 hx)
        (List.idxOf_lt_length_iff.2 hy) h
    simpa only [List.getElem_idxOf] using v
  constructor
  · intro h
    by_contra! e
    rcases e.eq_or_lt with eq | lt
    · have he : w.getD (w.idxOf b) 0 = w.getD (w.idxOf a) 0 := congrArg (w.getD · 0) eq
      rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hb),
          List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 ha), List.getElem_idxOf,
          List.getElem_idxOf] at he
      exact h.ne (congrArg key he.symm)
    · exact h.not_ge (compare hb ha lt)
  · intro h
    exact lt_of_le_of_ne (compare ha hb h) (fun e => h.ne (congrArg (w.idxOf ·) (hne e)))

private theorem pairwise_merge_key {s t : List ℕ} (key : ℕ → ℕ)
    (h : s.Pairwise fun x y => key x ≤ key y)
    (h' : t.Pairwise fun x y => key x ≤ key y) :
    (s.merge t fun x y => key x ≤ key y).Pairwise fun x y => key x ≤ key y := by
  have tr : ∀ (a b c : ℕ), decide (key a ≤ key b) = true → decide (key b ≤ key c) = true →
      decide (key a ≤ key c) = true := by
    simp only [decide_eq_true_eq]; intro; exact fun _ _ => Nat.le_trans
  have tot : ∀ (a b : ℕ), (decide (key a ≤ key b) || decide (key b ≤ key a)) = true := by
    simp [Nat.le_total]
  simpa only [decide_eq_true_eq] using List.pairwise_merge (le :=
    fun a b => decide (key a ≤ key b)) tr tot s t
    (by simpa only [decide_eq_true_eq] using h) (by simpa only [decide_eq_true_eq] using h')

private theorem group_orders (k : ℕ) (key : ℕ → ℕ) (hk : k = 6 ∨ k = 9)
    (hkey : ∀ x y, x < y → y < k → x / 3 = y / 3 → key x < key y) :
    ∃ ord, ((k = 6 ∧ ord ∈ MarkedEdges.sixOrders) ∨ (k = 9 ∧ ord ∈ MarkedEdges.nineOrders)) ∧
      ord.Perm (List.range k) ∧ ord.Pairwise (fun x y => key x ≤ key y) := by
  have three (a : ℕ) (h : a + 2 < k) (hm : a % 3 = 0) :
      [a, a+1, a+2].Pairwise (fun x y => key x ≤ key y) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, forall_false, implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨(hkey _ _ (by omega) (by omega) (by omega)).le, (hkey _ _ (by omega) h (by omega)).le⟩,
      (hkey _ _ (by omega) h (by omega)).le⟩
  let leq (x y : ℕ) := decide (key x ≤ key y)
  let ab := List.merge [0, 1, 2] [3, 4, 5] leq
  have sortab : ab.Pairwise (fun x y => key x ≤ key y) :=
    pairwise_merge_key key (three 0 (by omega) (by decide)) (three 3 (by omega) (by decide))
  have abmem : ab ∈ MarkedEdges.sixOrders := MarkedEdges.merge_is_weave key _ _
  have perm6 : ab.Perm (List.range 6) :=
    (List.merge_perm_append (le := leq) (xs := [0, 1, 2]) (ys := [3, 4, 5]))
  rcases hk with rfl | rfl
  · exact ⟨ab, .inl ⟨rfl, abmem⟩, perm6, sortab⟩
  · let ord := List.merge ab [6, 7, 8] leq
    refine ⟨ord, .inr ⟨rfl, List.mem_flatMap.2 ⟨ab, abmem, MarkedEdges.merge_is_weave key _ _⟩⟩, ?_,
        pairwise_merge_key key sortab (three 6 (by decide) (by decide))⟩
    exact (List.merge_perm_append (le := leq)).trans (perm6.append_right [6, 7, 8])


open Equiv Equiv.Perm

/-- Pairwise disjoint backward triples on the same framed permutation. -/
structure Family {n : ℕ} {p : List ℕ} (h : Framed n p) (g : ℕ) where
  /-- Triples in the family, indexed with the distinguished triple at zero. -/
  group : Fin (g + 1) → BackTriple h.cyc
  /-- Distinct groups index distinct alternating cycles. -/
  sep : ∀ i j, i ≠ j → ¬ h.cyc.SameCycle (group i).a (group j).a

noncomputable section

namespace Family
variable {n g : ℕ} {p : List ℕ} {h : Framed n p}

private abbrev K (g : ℕ) := (g + 1) * 3

private def gid (u : Fin (K g)) : Fin
    (g + 1) := ⟨u.val / 3, by have hh := u.isLt; unfold K at hh; omega⟩

private def ix (i : Fin (g + 1)) (a : Fin 3) : Fin (K g) := ⟨3 * i.val + a.val, by unfold K; omega⟩

private def atLabel (F : Family h g) (u : Fin (K g)) := (F.group (gid u)).pt (u.val % 3)

private theorem at_ix (F : Family h g) (i : Fin (g + 1)) (a : Fin 3) :
    atLabel F (ix i a) = (F.group i).pt a := by
  have ge : gid (ix i a) = i := Fin.ext (by change (3*i.val+a.val)/3 = i.val; omega)
  rw [atLabel, ge]
  congr 1
  change (3*i.val+a.val)%3 = a.val
  omega

private theorem same_gid (F : Family h g) {u v : Fin (K g)}
    (he : atLabel F u = atLabel F v) : gid u = gid v := by
  by_contra ne
  have hu := (F.group (gid u)).pt_mem (u.val%3)
  have hv := (F.group (gid v)).pt_mem (v.val%3)
  change h.cyc.SameCycle _ (atLabel F u) at hu
  exact F.sep _ _ ne ((he ▸ hu : h.cyc.SameCycle (F.group (gid u)).a (atLabel F v)).trans hv.symm)

private def emb (F : Family h g) : Fin (K g) ↪ Fin (n + 2) where
  toFun := atLabel F
  inj' := by
    intro u v he
    have eq := F.same_gid he
    unfold atLabel at he
    rw [eq] at he
    have rem := (F.group (gid v)).pt_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) he
    have dv : u.val / 3 = v.val / 3 := congrArg Fin.val eq
    exact Fin.ext (by omega)

private def prevFin (u : Fin (K g)) : Fin (K g) := ⟨MarkedEdges.prev u.val, by
  have l := u.isLt
  unfold MarkedEdges.prev K at *
  omega⟩

private theorem action (F : Family h g) (u : Fin (K g)) : h.cyc (F.emb u) = F.emb (prevFin u) := by
  have div : gid (prevFin u) = gid u :=
    Fin.ext (by change (3 * (u.val/3) + (u.val+2)%3)/3 = u.val/3; omega)
  change h.cyc ((F.group (gid u)).pt (u.val % 3)) =
      (F.group (gid (prevFin u))).pt ((prevFin u).val % 3)
  rw [div, BackTriple.pt_back _ _ (Nat.mod_lt _ (by decide))]
  congr 1
  change (u.val % 3 + 2) % 3 = (3 * (u.val/3) + (u.val+2)%3)%3
  omega

private noncomputable def perm (F : Family h g) : Perm (Fin (K g)) := Equiv.ofBijective prevFin
  (Finite.injective_iff_bijective.1 fun u v he => F.emb.injective (h.cyc.injective
    ((F.action u).trans ((congrArg F.emb he).trans (F.action v).symm))))

private def key (F : Family h g) (u : ℕ) : ℕ := if hu : u < K g then (F.emb ⟨u, hu⟩).val else 0

private theorem key_val (F : Family h g) (u : Fin (K g)) : F.key u.val = (F.emb u).val := by
  simp [key, u.isLt]

private theorem ordered (F : Family h g) (x y : ℕ) (lt : x < y) (hy : y < K g)
    (div : x / 3 = y / 3) : F.key x < F.key y := by
  have hx := lt.trans hy
  have ge : gid (⟨x, hx⟩ : Fin (K g)) = gid ⟨y, hy⟩ := Fin.ext div
  simp only [key, hx, hy, ↓reduceDIte]
  change (F.group (gid (⟨x, hx⟩ : Fin (K g)))).pt (x%3) < (F.group (gid ⟨y, hy⟩)).pt (y%3)
  rw [ge]
  exact BackTriple.pt_ord _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega)

private theorem positive (F : Family h g) (u : Fin (K g)) : 0 < (F.emb u).val := by
  let T := F.group (gid u)
  have ht : T.a ≠ 0 := by
    intro he
    have hc : h.cyc T.a = T.a := he ▸ h.cyc_apply_zero
    exact (T.ab.trans T.bc).ne (hc.symm.trans T.fa)
  have pos := Nat.pos_of_ne_zero (show T.a.val ≠ 0 from fun e => ht (Fin.ext e))
  change 0 < (T.pt (u.val%3)).val
  unfold BackTriple.pt
  split_ifs <;> first | exact pos | exact lt_trans pos T.ab | exact lt_trans pos (T.ab.trans T.bc)

private theorem model (F : Family h g) {ord : List ℕ} (hp : ord.Perm (List.range (K g)))
    (sorted : ord.Pairwise fun x y => F.key x ≤ F.key y) :
    Nonempty (MarkModel h (K g) (MarkedEdges.groupState (K g) ord)) := by
  refine ⟨⟨F.emb, F.perm, hp, ?_, ?_, F.action, F.positive, ?_⟩⟩
  · simp [MarkedEdges.groupState]
  · intro u
    change ((List.range (K g)).map MarkedEdges.prev).getD u.val 0 = MarkedEdges.prev u.val
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using u.isLt),
        List.getElem_map, List.getElem_range]
  · intro a b
    rw [← F.key_val a, ← F.key_val b]
    exact idx_order F.key sorted (hp.mem_iff.2 (List.mem_range.2 a.isLt))
        (hp.mem_iff.2 (List.mem_range.2 b.isLt))
      (fun e => congrArg Fin.val (F.emb.injective (Fin.ext (by simpa only [F.key_val] using e))))

/-- A triple other than the distinguished one crosses each of its three open arcs. -/
def HitsAll (F : Family h g) : Prop :=
  ∀ r : Fin 3, ∃ j : Fin (g + 1), j ≠ 0 ∧ ∃ x y : Fin (n + 2),
    h.cyc.SameCycle (F.group j).a x ∧ h.cyc.SameCycle (F.group j).a y ∧
    sector (F.group 0).a (F.group 0).b (F.group 0).c x = r ∧
        sector (F.group 0).a (F.group 0).b (F.group 0).c y ≠ r

private lemma sectors_agree (F : Family h g) {ord : List ℕ} (hp : ord.Perm (List.range (K g)))
    (sorted : ord.Pairwise fun x y => F.key x ≤ F.key y) (v : Fin (K g)) :
    MarkedEdges.localSector ord v.val = (sector (F.group 0).a (F.group 0).b (F.group 0).c (F.emb
        v)).val := by
  have ordEq (i j : Fin (K g)) : ord.idxOf i.val < ord.idxOf j.val ↔ F.emb i < F.emb j := by
    change _ ↔ (F.emb i).val < (F.emb j).val
    rw [← F.key_val i, ← F.key_val j]
    exact (idx_order F.key sorted (hp.mem_iff.2 (List.mem_range.2 i.isLt))
        (hp.mem_iff.2 (List.mem_range.2 j.isLt))
      (fun e => congrArg Fin.val (F.emb.injective (Fin.ext (by simpa only [F.key_val]
          using e))))).symm
  have zidx (a : Fin 3) : (ix (0 : Fin (g+1)) a).val = a.val := by simp [ix]
  have p0 : F.emb (ix 0 0) = (F.group 0).a := F.at_ix 0 0
  have p1 : F.emb (ix 0 1) = (F.group 0).b := F.at_ix 0 1
  have p2 : F.emb (ix 0 2) = (F.group 0).c := F.at_ix 0 2
  have left : ord.idxOf 0 < ord.idxOf v.val ↔ (F.group 0).a < F.emb v := by
    simpa only [zidx, p0, show (0 : Fin 3).val = 0 by decide] using ordEq (ix 0 0) v
  have mid1 : ord.idxOf v.val < ord.idxOf 1 ↔ F.emb v < (F.group 0).b := by
    simpa only [zidx, p1, show (1 : Fin 3).val = 1 by decide] using ordEq v (ix 0 1)
  have mid2 : ord.idxOf 1 < ord.idxOf v.val ↔ (F.group 0).b < F.emb v := by
    simpa only [zidx, p1, show (1 : Fin 3).val = 1 by decide] using ordEq (ix 0 1) v
  have right : ord.idxOf v.val < ord.idxOf 2 ↔ F.emb v < (F.group 0).c := by
    simpa only [zidx, p2, show (2 : Fin 3).val = 2 by decide] using ordEq v (ix 0 2)
  simp only [MarkedEdges.localSector, sector, Bool.and_eq_true, decide_eq_true_eq, left, mid1, mid2,
      right]
  split_ifs <;> rfl

private lemma needed_of_hits (F : Family h g) (cover : F.HitsAll) {ord : List ℕ} (hp : ord.Perm
    (List.range (K g)))
    (sorted : ord.Pairwise fun x y => F.key x ≤ F.key y) : MarkedEdges.needed (K g) ord = true := by
  refine List.all_eq_true.2 fun r hr => ?_
  let R : Fin 3 := ⟨r, List.mem_range.1 hr⟩
  obtain ⟨j, hj, x, y, hx, hy, inside, outside⟩ := cover R
  obtain ⟨u, hu, rfl⟩ := (F.group j).of_mem hx
  obtain ⟨v, hv, rfl⟩ := (F.group j).of_mem hy
  let i := ix j ⟨u, hu⟩
  let k := ix j ⟨v, hv⟩
  have pi : F.emb i = (F.group j).pt u := F.at_ix j ⟨u, hu⟩
  have pk : F.emb k = (F.group j).pt v := F.at_ix j ⟨v, hv⟩
  have jpos : j.val ≠ 0 := fun e => hj (Fin.ext e)
  have i3 : 3 ≤ i.val := by change 3 ≤ 3*j.val + u; omega
  have grp : i.val / 3 = k.val / 3 := by change (3*j.val+u)/3 = (3*j.val+v)/3; omega
  refine List.any_eq_true.2 ⟨i.val, List.mem_range.2 i.isLt, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true, bne_iff_ne]
  refine ⟨⟨i3, ?_⟩, k.val, List.mem_range.2 k.isLt, grp, ?_⟩
  · rw [F.sectors_agree hp sorted, pi]
    exact congrArg Fin.val inside
  · rw [F.sectors_agree hp sorted, pk]
    exact fun e => outside (Fin.ext e)

/-- Two or three crossing triples covering the three gaps yield an efficient sequence of legal
cuts. -/
lemma improve (F : Family h g) (count : g = 1 ∨ g = 2)
    (cover : F.HitsAll) : HasImprovement n p := by
  have hk : K g = 6 ∨ K g = 9 := by rcases count with rfl | rfl <;> decide
  obtain ⟨ord, ho, hp, hs⟩ := group_orders _ F.key hk F.ordered
  obtain ⟨M⟩ := F.model hp hs
  obtain ⟨a, b, c, ok⟩ := MarkedEdges.find_checked_plan ho (F.needed_of_hits cover hp hs)
  exact improve_of_certificate M ok

end Family
end

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph
