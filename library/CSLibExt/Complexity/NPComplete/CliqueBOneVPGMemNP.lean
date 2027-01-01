/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueBOneVPGDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Nat.Count

/-!
# Certifying CLIQUE on one-bend grid intersection graphs

The certificate gives a clique and a table of labelled paths covering the endpoints of the
edges. Only vertices on edges need paths: the remaining vertices can have fresh singleton
paths. Two paths with at most one bend trace the same points exactly when each contains the
endpoints and the corner of the other. So replacing the coordinates of the table by their
ranks keeps both the intersection pattern and the distinctions between paths. With one path
for each vertex on an edge, the number of ranks is linear in the number of edges.

`accept` states the test on the decoded instance and certificate, `polyRaw_accept` shows that
it runs in polynomial time, and `mem_NP_of_polyRaw` deduces membership in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueBOneVPG

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)

/-! ### Geometry expressed by coordinate comparisons -/

abbrev Point := ℕ × ℕ

def overlap (a b c d : ℕ) : Prop := min a b ≤ max c d ∧ min c d ≤ max a b

def crosses (a b c d : Point) : Prop :=
  overlap a.1 b.1 c.1 d.1 ∧ overlap a.2 b.2 c.2 d.2

def hit (p q : BendPath) : Prop :=
  (crosses p.1 p.2.1 q.1 q.2.1 ∨ crosses p.1 p.2.1 q.2.1 q.2.2) ∨
  (crosses p.2.1 p.2.2 q.1 q.2.1 ∨ crosses p.2.1 p.2.2 q.2.1 q.2.2)

theorem legPoints_eq (a b : Point) : legPoints a b = Set.uIcc a b := by
  ext r
  simp only [legPoints, Set.uIcc, Set.mem_ofPred_eq, Set.mem_Icc, Prod.le_def, Prod.fst_inf,
    Prod.snd_inf, Prod.fst_sup, Prod.snd_sup]
  tauto

theorem crosses_iff (a b c d : Point) : crosses a b c d ↔
    (legPoints a b ∩ legPoints c d).Nonempty := by
  simp only [crosses, overlap, legPoints_eq, Set.uIcc, Set.Icc_inter_Icc, Set.nonempty_Icc,
    sup_le_iff, le_inf_iff, inf_le_sup, true_and, and_true, Prod.le_def, Prod.fst_inf,
    Prod.snd_inf, Prod.fst_sup, Prod.snd_sup]
  tauto

theorem hit_iff (p q : BendPath) : hit p q ↔ (pathPoints p ∩ pathPoints q).Nonempty := by
  simp only [hit, crosses_iff, pathPoints, Set.union_inter_distrib_right,
    Set.inter_union_distrib_left, Set.union_nonempty]
  tauto

-- The endpoints and the corner of `p` lie on `q`.
def covered (p q : BendPath) : Prop :=
  p.1 ∈ pathPoints q ∧ p.2.1 ∈ pathPoints q ∧ p.2.2 ∈ pathPoints q

-- An endpoint or the corner of one path is not on the other path.
def separated (p q : BendPath) : Prop := ¬(covered p q ∧ covered q p)

theorem covered_of_eq {p q : BendPath} (h : pathPoints p = pathPoints q) :
    covered p q ∧ covered q p := by
  have self (r : BendPath) : covered r r := by simp [covered, pathPoints, legPoints_eq]
  exact ⟨by simpa only [covered, h] using self p, by simpa only [covered, ← h] using self q⟩

theorem subset_of_covered {p q : BendPath} (hp : IsBendPath p) (h : covered p q) :
    pathPoints p ⊆ pathPoints q := by
  have leg {a b : Point} (hab : a.1 = b.1 ∨ a.2 = b.2) (ha : a ∈ pathPoints q)
      (hb : b ∈ pathPoints q) : legPoints a b ⊆ pathPoints q := by
    intro t ht
    simp only [pathPoints, legPoints, Set.mem_union, Set.mem_ofPred_eq] at ha hb ht ⊢
    grind
  exact Set.union_subset (leg hp.1 h.1 h.2.1) (leg hp.2 h.2.1 h.2.2)

/-! ### The certificate predicate -/

abbrev Row := ℕ × BendPath
abbrev Cert := List ℕ × List Row

def linked (es : List Point) (x y : ℕ) : Prop := (x, y) ∈ es ∨ (y, x) ∈ es

def seen (rs : List Row) (x : ℕ) : Prop := ∃ r ∈ rs, r.1 = x

-- The first list is the clique and the second is the table of paths. A label may occur in
-- several rows: the checks hold for every choice of a row.
def accept (i : CliqueBOneVPGInstance) (w : Cert) : Prop :=
  (0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧ i.2.1.Nodup ∧
    ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1 ∧
      seen w.2 e.1 ∧ seen w.2 e.2) ∧
  (i.2.2 ≤ w.1.length ∧ w.1.Nodup ∧ (∀ x ∈ w.1, x < i.1) ∧
    ∀ x ∈ w.1, ∀ y ∈ w.1, x = y ∨ linked i.2.1 x y) ∧
  (∀ r ∈ w.2, IsBendPath r.2) ∧
  (∀ r ∈ w.2, ∀ s ∈ w.2, r.1 = s.1 ∨
    separated r.2 s.2 ∧ (linked i.2.1 r.1 s.1 ↔ hit r.2 s.2))

open Classical in
attribute [local fun_prop] PolyRaw.le in
theorem polyRaw_accept :
    PolyRaw fun z : CliqueBOneVPGInstance × Cert => decide (accept z.1 z.2) := by
  simp only [accept, seen, linked, separated, covered, hit, crosses, overlap, IsBendPath,
    pathPoints, legPoints, Set.mem_union, Set.mem_ofPred_eq, min_le_iff, le_max_iff,
    ← List.dedup_eq_self, ← decide_eq_decide (p := _ ∨ _), List.decide_forall_mem,
    List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-! ### Extending the path table to isolated vertices -/

def dot (j : ℕ) : BendPath := ((j, 0), (j, 0), (j, 0))

theorem dot_points (j : ℕ) : pathPoints (dot j) = {(j, 0)} := by
  simp [pathPoints, dot, legPoints_eq]

theorem inhabited_path (p : BendPath) : (pathPoints p).Nonempty :=
  ⟨p.1, by simp [pathPoints, legPoints_eq]⟩

theorem model_of_rows {i : CliqueBOneVPGInstance} {rs : List Row}
    (cover : ∀ e ∈ i.2.1, seen rs e.1 ∧ seen rs e.2)
    (valid : ∀ r ∈ rs, IsBendPath r.2)
    (pairs : ∀ r ∈ rs, ∀ s ∈ rs, r.1 = s.1 ∨
      separated r.2 s.2 ∧ (linked i.2.1 r.1 s.1 ↔ hit r.2 s.2)) : IsBOneVPG (Graph i) := by
  classical
  let M := rs.toFinset.sup fun r => max (max r.2.1.1 r.2.2.1.1) r.2.2.2.1
  let idx (x : Fin i.1) := M + 1 + x.val
  have fresh (x : Fin i.1) (r : Row) (hr : r ∈ rs) : (idx x, 0) ∉ pathPoints r.2 := by
    have hb : max (max r.2.1.1 r.2.2.1.1) r.2.2.2.1 ≤ M :=
      Finset.le_sup (f := fun r : Row => max (max r.2.1.1 r.2.2.1.1) r.2.2.2.1)
        (List.mem_toFinset.mpr hr)
    simp only [idx, pathPoints, Set.mem_union, legPoints, Set.mem_ofPred_eq]
    omega
  have choosePath (x : Fin i.1) : ∃ p, IsBendPath p ∧
      ((x.val, p) ∈ rs ∨ (¬seen rs x.val ∧ p = dot (idx x))) := by
    by_cases h : seen rs x.val
    · obtain ⟨⟨j, p⟩, hr, rfl⟩ := h
      exact ⟨p, valid _ hr, .inl hr⟩
    · exact ⟨_, by simp [IsBendPath, dot], .inr ⟨h, rfl⟩⟩
  choose p hp ht using choosePath
  have isolated (x y : Fin i.1) (hne : x ≠ y) (hx : ¬seen rs x.val) (he : p x = dot (idx x)) :
      ¬(Graph i).Adj x y ∧ ¬(pathPoints (p x) ∩ pathPoints (p y)).Nonempty := by
    constructor
    · rintro ⟨_, h | h⟩
      · exact hx (cover _ h).1
      · exact hx (cover _ h).2
    · rw [he, dot_points, Set.singleton_inter_nonempty]
      rcases ht y with h | ⟨_, h⟩
      · exact fresh x _ h
      · rw [h, dot_points, Set.mem_singleton_iff]
        exact fun hxy => hne (Fin.ext (Nat.add_left_cancel (congrArg Prod.fst hxy)))
  have pair (x y : Fin i.1) (hne : x ≠ y) :
      pathPoints (p x) ≠ pathPoints (p y) ∧
      ((Graph i).Adj x y ↔ (pathPoints (p x) ∩ pathPoints (p y)).Nonempty) := by
    have sep {x y : Fin i.1} (h : ¬(pathPoints (p x) ∩ pathPoints (p y)).Nonempty) :
        pathPoints (p x) ≠ pathPoints (p y) := by
      intro he
      rw [he, Set.inter_self] at h
      exact h (inhabited_path _)
    rcases ht x with hx | ⟨hx, he⟩
    · rcases ht y with hy | ⟨hy, he⟩
      · obtain ⟨hd, h⟩ := (pairs _ hx _ hy).resolve_left (hne ∘ Fin.ext)
        exact ⟨fun e => hd (covered_of_eq e),
          (and_iff_right hne).trans (h.trans (hit_iff _ _))⟩
      · obtain ⟨ha, hb⟩ := isolated y x hne.symm hy he
        rw [Set.inter_comm, SimpleGraph.adj_comm]
        exact ⟨(sep hb).symm, iff_of_false ha hb⟩
    · obtain ⟨ha, hb⟩ := isolated x y hne hx he
      exact ⟨sep hb, iff_of_false ha hb⟩
  exact ⟨p, hp, fun x y e => Classical.byContradiction fun h => (pair x y h).1 e,
    fun x y h => (pair x y h).2⟩

theorem sound {i : CliqueBOneVPGInstance} {w : Cert} (h : accept i w) :
    WellFormed i ∧ CliqueBOneVPGFeasible i := by
  obtain ⟨⟨hk, hkn, hn, he⟩, ⟨hc, hd, hb, hcl⟩, hv, hp⟩ := h
  refine ⟨⟨⟨hn, fun e h => ?_⟩, hk, hkn, model_of_rows (fun e h => (he e h).2.2.2.2) hv hp⟩,
    w.1.toFinset.attachFin fun x hx => hb x (List.mem_toFinset.mp hx), ?_, ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄, _⟩ := he e h
    exact ⟨h₁, h₂, h₃, h₄⟩
  · rwa [Finset.card_attachFin, List.toFinset_card_of_nodup hd]
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_attachFin, List.mem_toFinset] at hx hy
    exact ⟨hxy, (hcl _ hx _ hy).resolve_left (hxy ∘ Fin.ext)⟩

/-! ### Coordinate compression

Ranks in a finite set that holds every coordinate of two paths compare as the coordinates do.
So replacing the coordinates by their ranks changes neither `separated` nor `hit`.
-/

def coords (p : BendPath) : Finset ℕ :=
  {p.1.1, p.1.2, p.2.1.1, p.2.1.2, p.2.2.1, p.2.2.2}

def rank (C : Finset ℕ) (x : ℕ) : ℕ := Nat.count (· ∈ C) x

def shrink (C : Finset ℕ) (a : Point) : Point := (rank C a.1, rank C a.2)

def compress (C : Finset ℕ) (p : BendPath) : BendPath :=
  (shrink C p.1, shrink C p.2.1, shrink C p.2.2)

variable {C : Finset ℕ}

theorem rank_le_iff {y : ℕ} (hy : y ∈ C) (x : ℕ) : rank C x ≤ rank C y ↔ x ≤ y :=
  ⟨fun h => le_of_not_gt fun hlt => h.not_gt (Nat.count_strict_mono hy hlt),
    fun h => Nat.count_monotone _ h⟩

theorem compress_iff {p q : BendPath} (hp : coords p ⊆ C) (hq : coords q ⊆ C) :
    (separated (compress C p) (compress C q) ↔ separated p q) ∧
      (hit (compress C p) (compress C q) ↔ hit p q) := by
  simp only [coords, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hp hq
  simp only [separated, covered, hit, crosses, overlap, pathPoints, legPoints, Set.mem_union,
    Set.mem_ofPred_eq, compress, shrink, min_le_iff, le_max_iff, rank_le_iff, hp, hq, and_self]

theorem compress_valid {p : BendPath} (h : IsBendPath p) (C : Finset ℕ) :
    IsBendPath (compress C p) :=
  ⟨h.1.imp (congrArg (rank C)) (congrArg (rank C)),
    h.2.imp (congrArg (rank C)) (congrArg (rank C))⟩

/-! ### Producing a certificate -/

-- For a well-formed feasible instance of encoded length `m`, the certificate built here has
-- encoded length at most `188 * m ^ 2 + 19 * m + 1`.
theorem complete {i : CliqueBOneVPGInstance} (hw : WellFormed i) (hf : CliqueBOneVPGFeasible i) :
    ∃ w : Cert, accept i w ∧
      (bitEncode w).length ≤ 188 * (bitEncode i).length ^ 2 + 19 * (bitEncode i).length + 1 := by
  classical
  obtain ⟨⟨hn, he⟩, hk, hkn, p, valid, inj, adj⟩ := hw
  obtain ⟨S, hS, hc⟩ := hf
  -- The vertices on edges, the coordinates of their paths and the table.
  let T := Finset.univ.filter fun v : Fin i.1 => v.val ∈ i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  let C := T.biUnion fun v => coords (p v)
  let row (v : Fin i.1) : Row := (v.val, compress C (p v))
  have memT {v : Fin i.1} {e : Point} (h : e ∈ i.2.1) (hv : e.1 = v.val ∨ e.2 = v.val) : v ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_append.mpr ?_⟩
    exact hv.imp (fun h' => List.mem_map.mpr ⟨e, h, h'⟩) fun h' => List.mem_map.mpr ⟨e, h, h'⟩
  have lookup {v : Fin i.1} (hv : v ∈ T) : seen (T.toList.map row) v.val :=
    ⟨row v, List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩, rfl⟩
  have supp {v : Fin i.1} (hv : v ∈ T) : coords (p v) ⊆ C :=
    Finset.subset_biUnion_of_mem (fun v => coords (p v)) hv
  refine ⟨(S.toList.map Fin.val, T.toList.map row), ⟨⟨hk, hkn, hn, fun e h => ?_⟩,
    ⟨by simpa, S.nodup_toList.map Fin.val_injective, by simp, ?_⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨ha, hb, ne, rev⟩ := he e h
    exact ⟨ha, hb, ne, rev, lookup (v := ⟨_, ha⟩) (memT h (.inl rfl)),
      lookup (v := ⟨_, hb⟩) (memT h (.inr rfl))⟩
  · simp only [List.forall_mem_map, Finset.mem_toList]
    exact fun u hu v hv => or_iff_not_imp_left.mpr fun h => (hc hu hv (h ∘ congrArg Fin.val)).2
  · simp only [List.forall_mem_map]
    exact fun v _ => compress_valid (valid v) C
  · simp only [List.forall_mem_map, Finset.mem_toList]
    intro u hu v hv
    refine or_iff_not_imp_left.mpr fun h => ?_
    have ne : u ≠ v := h ∘ congrArg Fin.val
    obtain ⟨hs, hh⟩ := compress_iff (supp hu) (supp hv)
    refine ⟨hs.mpr fun ⟨h₁, h₂⟩ => ne (inj ?_), ?_⟩
    · exact (subset_of_covered (valid u) h₁).antisymm (subset_of_covered (valid v) h₂)
    · exact (and_iff_right ne).symm.trans ((adj u v ne).trans ((hit_iff _ _).symm.trans hh.symm))
  · generalize hm : (bitEncode i).length = m
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hm
    have hE := PolyRaw.length_le_encode_list i.2.1
    have hT : T.card ≤ 2 * i.2.1.length := by
      rw [← Finset.card_image_of_injective T Fin.val_injective]
      refine (Finset.card_le_card (t := (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd).toFinset)
        fun a ha => ?_).trans ((List.toFinset_card_le _).trans (by simp [two_mul]))
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    have hSc : S.card ≤ T.card + 1 := by
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (hk.trans_le hS)
      refine (Finset.card_le_card (t := insert s T) fun u hu => ?_).trans
        (Finset.card_insert_le _ _)
      refine Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun ne => ?_)
      exact (hc hu hs ne).2.elim (memT · (.inl rfl)) (memT · (.inr rfl))
    have hr (x : ℕ) : (rank C x).size ≤ 6 * m := by
      have hC : C.card ≤ T.card * 6 :=
        Finset.card_biUnion_le_card_mul _ _ _ fun v _ => Finset.card_le_six
      have : rank C x ≤ C.card := by
        simpa [rank] using Nat.count_le_card C.finite_toSet x
      exact (size_le_self _).trans (this.trans (by omega))
    have hv (v : Fin i.1) : v.val.size ≤ m := (Nat.size_le_size v.isLt.le).trans (by omega)
    have h₁ : (bitEncode (S.toList.map Fin.val)).length ≤ m * (2 * m + 1) := by
      refine (length_bitEncode_list_le (m := m) ?_).trans
        (Nat.mul_le_mul_right _ (by simp; omega))
      simpa [BinaryNatEncoding.length_bitEncode] using fun v _ => hv v
    have h₂ : (bitEncode (T.toList.map row)).length ≤ m * (2 * (92 * m + 8) + 1) := by
      refine (length_bitEncode_list_le (m := 92 * m + 8) ?_).trans
        (Nat.mul_le_mul_right _ (by simp; omega))
      simp only [List.forall_mem_map]
      intro v _
      have := hv v
      have := hr (p v).1.1
      have := hr (p v).1.2
      have := hr (p v).2.1.1
      have := hr (p v).2.1.2
      have := hr (p v).2.2.1
      have := hr (p v).2.2.2
      simp only [row, compress, shrink, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    rw [length_bitEncode_prod]
    linarith

/-- **CLIQUE on `B₁-VPG` graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cliqueBOneVPG_mem_NP :
    cliqueBOneVPGDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CliqueBOneVPGFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list
      (polyCanonical_prod cn (polyCanonical_prod cp (polyCanonical_prod cp cp)))))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list
      (polyDecodable_prod dn (polyDecodable_prod dp (polyDecodable_prod dp dp)))))
    (fun x => ?_) polyRaw_accept (fun _ _ h => sound (of_decide_eq_true h))
    (.C 188 * .X ^ 2 + .C 19 * .X + 1) fun i ⟨hw, hf⟩ => ?_
  · cases hx : bitDecode (α := CliqueBOneVPGInstance) x <;> simp [cliqueBOneVPGDec, hx]
  · simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.CliqueBOneVPG
