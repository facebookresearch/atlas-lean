/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Compact
public import CSLibExt.Complexity.NPComplete.HPFolding.Strips
import Mathlib.Tactic

/-!
# Adjacencies and contacts in a folding of a lattice string
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open StatMech.Lattice LatticeSets Finset

variable {s : List Bool}

def sites (s : List Bool) (f : Fin s.length → Site 2) :=
  (univ.filter fun i => s.get i = true).image f

def bonds (s : List Bool) :=
  ((range s.length).filter fun i => s.getD i false = true ∧ s.getD (i + 1) false = true).card

theorem score {f : Fin s.length → Site 2} (hf : IsFolding 2 s f) :
    (contacts 2 s f).card + bonds s = hEdges (sites s f) + vEdges (sites s f) := by
  classical
  let p := fun i : Fin s.length => s.get i = true
  let adj := (hypercubicLattice 2).Adj
  let F (a b : Site 2) := b = right a ∨ b = up a
  have xy (x y : Site 2) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
    refine ⟨fun h => ⟨congrFun h _, congrFun h _⟩, fun ⟨h₀, h₁⟩ => ?_⟩
    funext i
    fin_cases i <;> assumption
  have orient (x y : Site 2) : adj x y ↔ F x y ∨ F y x := by
    simp only [adj, hypercubicLattice_adj, Fin.sum_univ_two, F, xy, right, up,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  have asymm (x y : Site 2) (h : F x y) : ¬F y x := by
    simp only [F, xy, right, up, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at *
    omega
  let E := (univ : Finset (Fin s.length × Fin s.length)).filter fun q =>
    q.1 < q.2 ∧ p q.1 ∧ p q.2 ∧ adj (f q.1) (f q.2)
  let B := (univ : Finset (Fin s.length × Fin s.length)).filter fun q =>
    q.1.val + 1 = q.2.val ∧ p q.1 ∧ p q.2
  have hB : B.card = bonds s := by
    apply card_bij (fun q _ => q.1.val)
    · rintro ⟨i, j⟩ h
      obtain ⟨he, hi, hj⟩ := (mem_filter.mp h).2
      change i.val + 1 = j.val at he
      exact mem_filter.mpr ⟨mem_range.mpr i.isLt, by
        change s.getD i.val false = true ∧ s.getD (i.val + 1) false = true
        rw [he]
        simpa only [p, List.getD, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt,
          Option.getD_some, List.get_eq_getElem] using And.intro hi hj⟩
    · intro x hx y hy h
      have h₁ := (mem_filter.mp hx).2.1
      have h₂ := (mem_filter.mp hy).2.1
      exact Prod.ext (Fin.ext h) (Fin.ext (h₁.symm.trans ((congrArg (· + 1) h).trans h₂)))
    · intro i hi
      obtain ⟨hm, hh⟩ := mem_filter.mp hi
      have hi' := mem_range.mp hm
      have hj : i + 1 < s.length := by
        by_contra! h
        simp [List.getD, List.getElem?_eq_none h] at hh
      refine ⟨(⟨i, hi'⟩, ⟨i + 1, hj⟩), mem_filter.mpr ⟨mem_univ _, rfl, ?_⟩, rfl⟩
      simpa only [p, List.getD, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj,
        Option.getD_some, List.get_eq_getElem] using hh
  have hE : E = contacts 2 s f ∪ B := by
    ext q
    simp only [E, contacts, B, mem_union, mem_filter, mem_univ, true_and, p, adj, Fin.lt_def]
    constructor
    · rintro ⟨h, h₁, h₂, h₃⟩
      by_cases hr : q.1.val + 1 < q.2.val
      · exact .inl ⟨hr, h₁, h₂, h₃⟩
      · exact .inr ⟨by omega, h₁, h₂⟩
    · rintro (⟨h, h₁, h₂, h₃⟩ | ⟨h, h₁, h₂⟩)
      · exact ⟨by omega, h₁, h₂, h₃⟩
      · exact ⟨by omega, h₁, h₂, hf.2 _ _ h.symm⟩
  have hd : Disjoint (contacts 2 s f) B := by
    refine disjoint_left.mpr fun q h h' => ?_
    exact (ne_of_lt (mem_filter.mp h).2.1) (mem_filter.mp h').2.1
  let S := sites s f
  let H := (S.filter fun x => right x ∈ S).image fun x => (x, right x)
  let V := (S.filter fun x => up x ∈ S).image fun x => (x, up x)
  have hm (x y : Site 2) : (x, y) ∈ H ∪ V ↔ x ∈ S ∧ y ∈ S ∧ F x y := by
    simp only [H, V, mem_union, mem_image, mem_filter, Prod.mk.injEq, F]
    constructor
    · rintro (⟨t, ⟨ht, hu⟩, rfl, rfl⟩ | ⟨t, ⟨ht, hu⟩, rfl, rfl⟩)
      · exact ⟨ht, hu, .inl rfl⟩
      · exact ⟨ht, hu, .inr rfl⟩
    · rintro ⟨hx, hy, rfl | rfl⟩
      · exact .inl ⟨_, ⟨hx, hy⟩, rfl, rfl⟩
      · exact .inr ⟨_, ⟨hx, hy⟩, rfl, rfl⟩
  have hv : Disjoint H V := by
    rw [disjoint_left]
    rintro q h k
    obtain ⟨x, -, rfl⟩ := mem_image.mp h
    obtain ⟨y, -, he⟩ := mem_image.mp k
    obtain ⟨rfl, he⟩ := Prod.mk.inj he
    have := congrFun he 0
    simp [right, up] at this
  have hcard : (H ∪ V).card = hEdges S + vEdges S := by
    rw [card_union_of_disjoint hv, show H.card = hEdges S from
      card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), show V.card = vEdges S from
      card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  rw [← hB, ← card_union_of_disjoint hd, ← hE, ← hcard]
  let sort (q : Fin s.length × Fin s.length) :=
    if F (f q.1) (f q.2) then (f q.1, f q.2) else (f q.2, f q.1)
  have occ (i : Fin s.length) (hi : p i) : f i ∈ S :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hi⟩)
  apply card_bij (fun q _ => sort q)
  · intro q h
    obtain ⟨-, h₁, h₂, ha⟩ := (mem_filter.mp h).2
    unfold sort
    split_ifs with hs
    · exact (hm _ _).mpr ⟨occ _ h₁, occ _ h₂, hs⟩
    · exact (hm _ _).mpr ⟨occ _ h₂, occ _ h₁, (orient _ _ |>.mp ha).resolve_left hs⟩
  · intro x hx y hy he
    have h₁ := (mem_filter.mp hx).2.1
    have h₂ := (mem_filter.mp hy).2.1
    unfold sort at he
    split_ifs at he <;> obtain ⟨h, k⟩ := Prod.mk.inj he <;>
      have e := hf.1 h <;> have e' := hf.1 k <;>
      first | exact Prod.ext e e' | exact Prod.ext e' e | omega
  · rintro ⟨x, y⟩ h
    obtain ⟨hx, hy, hxy⟩ := (hm x y).mp h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    have hn := asymm _ _ hxy
    have ha := (orient _ _).mpr (.inl hxy)
    rcases lt_trichotomy i j with h | rfl | h
    · exact ⟨(i, j), mem_filter.mpr ⟨mem_univ _, h, (mem_filter.mp hi).2,
        (mem_filter.mp hj).2, ha⟩, by simp only [sort, ite_eq_left hxy]⟩
    · exact (hn hxy).elim
    · exact ⟨(j, i), mem_filter.mpr ⟨mem_univ _, h, (mem_filter.mp hj).2,
        (mem_filter.mp hi).2, (orient _ _).mpr (.inr hxy)⟩, by simp only [sort, ite_eq_right hn]⟩

structure Dimensions (d : Data) : Prop where
  minWidth : 5 ≤ d.width
  odd : d.width % 2 = 1
  rows : 2 + d.frame.length + d.payload.length = d.width
  positive : ∀ k ∈ d.frame ++ d.payload, 2 ≤ k

theorem dimensions (d : Data) : Dimensions d := by
  have hcore : 20 ≤ d.core := by unfold Data.core; omega
  have hb : 1 ≤ d.bins := by unfold Data.bins; omega
  have hw : 5 ≤ d.width := by
    have := Nat.mul_le_mul_right d.core hb
    unfold Data.width
    omega
  have hf (bs : List ℕ) : (bs.flatMap fun b => [2, d.roof b]).length = 2 * bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
  have hs (xs : List ℕ) : (xs.flatMap d.tour).sum % 2 = 0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.flatMap_cons, List.sum_append]
      simp only [Data.tour, List.sum_append, List.sum_replicate, smul_zero, List.sum_singleton,
        Data.weight, Data.scale, mul_assoc]
      omega
  have he : (d.bins * d.core) % 2 = 0 := by
    rw [Data.core, ← mul_assoc, mul_comm d.bins, mul_assoc]
    omega
  have hl (xs : List ℕ) (i : ℕ) :
      ((xs.zipIdx i).flatMap fun t => d.layer t.1 t.2).length = 2 * xs.length + xs.sum := by
    induction xs generalizing i with
    | nil => rfl
    | cons a xs ih =>
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, ih]
      simp only [Data.layer, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil, List.sum_cons]
      omega
  have hc (bs : List ℕ) : (bs.flatMap d.centre).length = bs.length * d.core := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
      simp only [Data.centre, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil]
      omega
  refine ⟨hw, ?_, ?_, ?_⟩
  · have h : d.waves.sum % 2 = 0 := hs d.items
    rw [Data.width, Data.frame, List.length_append, hf]
    simp only [List.length_cons, List.length_nil]
    omega
  · rw [Data.width, Data.payload, List.length_append, hl, hc, List.length_range]
    omega
  · have hs' (t : ℕ) : 2 ≤ d.bridge t := by
      unfold Data.bridge
      nlinarith
    have hr (b : ℕ) : 2 ≤ d.roof b := by unfold Data.roof; omega
    have hj : 2 ≤ d.jump := by unfold Data.jump; omega
    intro k hk
    simp only [Data.frame, Data.payload, List.mem_append, List.mem_flatMap,
      Data.layer, Data.centre, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hk
    rcases hk with ((⟨b, -, rfl | rfl⟩ | rfl) | ⟨t, -, (rfl | ⟨-, rfl⟩) | rfl⟩ |
      ⟨b, -, rfl | ⟨-, rfl⟩⟩) <;> first | exact hs' _ | exact hr _ | omega

theorem totals (d : Data) {f : Fin d.chain.length → Site 2} (hf : IsFolding 2 d.chain f) :
    (sites d.chain f).card = d.width * d.width ∧
    bonds d.chain + d.problem.2 + 2 * d.width = 2 * (d.width * d.width) := by
  have hw := (dimensions d).minWidth
  have hm := (dimensions d).rows
  have hc (l : List Bool) : (univ.filter fun i : Fin l.length => l.get i = true).card =
      l.count true := by
    have h : (∑ i : Fin l.length, if l.get i = true then 1 else 0) = l.count true := by
      induction l with
      | nil => simp
      | cons a l ih =>
        change (∑ i : Fin (l.length + 1), if (a :: l).get i = true then 1 else 0) = _
        have ht (i : Fin l.length) : (a :: l).get i.succ = l.get i := rfl
        rw [Fin.sum_univ_succ]
        simp only [ht, ih, List.get_cons_zero]
        cases a <;> simp [add_comm]
    rwa [← sum_filter, sum_const, smul_eq_mul, mul_one] at h
  have hn (ns : List ℕ) : (d.body ns).count true = ns.length * d.width := by
    induction ns with
    | nil => simp [Data.body]
    | cons n ns ih =>
      change ((List.replicate n false ++ List.replicate d.width true) ++ d.body ns).count true = _
      rw [List.count_append, ih]
      simp [Nat.succ_mul, add_comm, List.count_eq_zero_of_not_mem (show true ∉
        List.replicate n false by simp)]
  have hcap : d.cap.count true = d.width := by
    simp [Data.cap]; omega
  constructor
  · rw [sites, card_image_of_injective _ hf.1, hc, Data.chain]
    simp only [List.count_append, hn, hcap]
    simp only [List.count_cons, List.count_nil, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add,
      beq_iff_eq]
    nlinarith
  have bc (l : List Bool) : bonds l = ∑ i ∈ range l.length,
      if l.getD i false = true ∧ l.getD (i + 1) false = true then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; rfl
  have cons (a : Bool) (l : List Bool) : bonds (a :: l) =
      (if a = true ∧ l.getD 0 false = true then 1 else 0) + bonds l := by
    rw [bc, bc, List.length_cons, sum_range_succ', add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
  have pol (l : List Bool) : bonds (false :: l) = bonds l := by simp [cons]
  have ps (n : ℕ) (l : List Bool) : bonds (List.replicate n false ++ l) = bonds l := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.cons_append, pol, ih]
  have hs (n : ℕ) (l : List Bool) (hl : l.getD 0 false = false) :
      bonds (List.replicate n true ++ l) = n - 1 + bonds l := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, cons, ih]
      cases n with
      | zero => simp only [List.replicate_zero, List.nil_append, hl]; simp
      | succ n => simp [List.replicate_succ, add_assoc, add_comm, add_left_comm]
  have body (ns : List ℕ) (l : List Bool) (hl : l.getD 0 false = false)
      (hn : ∀ n ∈ ns, 2 ≤ n) :
      (d.body ns ++ l).getD 0 false = false ∧
      bonds (d.body ns ++ l) = ns.length * (d.width - 1) + bonds l := by
    induction ns with
    | nil => exact ⟨hl, by simp [Data.body]⟩
    | cons n ns ih =>
      obtain ⟨h₁, h₂⟩ := ih (fun k hk => hn k (.tail _ hk))
      change (((List.replicate n false ++ List.replicate d.width true) ++ d.body ns) ++ l).getD
        0 false = false ∧ bonds (((List.replicate n false ++ List.replicate d.width true) ++
          d.body ns) ++ l) = _
      simp only [List.append_assoc, ps, hs _ _ h₁, h₂, List.length_cons, Nat.succ_mul]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by
        have := hn n (.head _); omega)
      simp only [List.replicate_succ, List.cons_append, List.getD_cons_zero]
      exact ⟨trivial, by omega⟩
  have cap (l : List Bool) (hl : l.getD 0 false = false) :
      bonds (d.cap ++ l) = d.width - 3 + bonds l := by
    simp only [Data.cap, List.append_assoc, List.cons_append, List.nil_append]
    rw [cons, pol, pol, hs _ _ (by rfl), pol, pol, cons]
    rw [hl]
    simp only [List.getD_cons_zero, Bool.false_eq_true, and_false, ↓reduceIte, zero_add]
    omega
  have hp := body d.payload [false] rfl (fun k hk => (dimensions d).positive _
    (List.mem_append_right _ hk))
  have hq := body d.frame ([false, false] ++ (d.cap ++ (d.body d.payload ++ [false]))) rfl
    (fun k hk => (dimensions d).positive _ (List.mem_append_left _ hk))
  simp only [Data.problem, Data.chain, List.append_assoc]
  rw [List.singleton_append, pol, cap _ hq.1, hq.2, List.cons_append, List.singleton_append,
    pol, pol, cap _ hp.1, hp.2, pol, show bonds [] = 0 by simp [bonds]]
  have hu := congrArg (· * (d.width - 1)) hm
  rw [Nat.mul_sub_left_distrib, mul_one] at hu
  nlinarith [Nat.sub_add_cancel (show 1 ≤ d.width by omega),
    Nat.sub_add_cancel (show 3 ≤ d.width by omega)]

def InBox (m : ℕ) (a b : ℤ) (x : Site 2) : Prop :=
  a ≤ x 0 ∧ x 0 < a + m ∧ b ≤ x 1 ∧ x 1 < b + m

theorem criterion (d : Data) {f : Fin d.chain.length → Site 2} (hf : IsFolding 2 d.chain f) :
    d.problem.2 ≤ (contacts 2 d.chain f).card ↔
    ∃ a b : ℤ, ∀ i, d.chain.get i = true ↔ InBox d.width a b (f i) := by
  have ⟨hcard, hsum⟩ := totals d hf
  have he := score hf
  let S := sites d.chain f
  have occ (i) : f i ∈ S ↔ d.chain.get i = true := by
    simp only [S, sites, mem_image, hf.1.eq_iff, mem_filter, mem_univ, true_and,
      exists_eq_right]
  have pair (x : Site 2) : (![x 0, x 1] : Site 2) = x := by funext j; fin_cases j <;> rfl
  have mem (a b : ℤ) (x : Site 2) : x ∈ square a b d.width ↔ InBox d.width a b x := by
    constructor
    · intro h
      obtain ⟨⟨i, j⟩, hp, rfl⟩ := mem_image.mp h
      rw [mem_product, mem_Ico, mem_Ico] at hp
      exact ⟨hp.1.1, hp.1.2, hp.2⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact mem_image.mpr ⟨(x 0, x 1), mem_product.mpr ⟨mem_Ico.mpr ⟨h₁, h₂⟩,
        mem_Ico.mpr ⟨h₃, h₄⟩⟩, pair x⟩
  constructor
  · intro hk
    obtain ⟨a, b, hab⟩ := eq_square _ _ hcard (by omega)
    exact ⟨a, b, fun i => (occ i).symm.trans (by unfold S; rw [hab, mem])⟩
  · rintro ⟨a, b, h⟩
    let rect (u v : ℕ) := Ico a (a + u) ×ˢ Ico b (b + v)
    let pt (p : ℤ × ℤ) : Site 2 := ![p.1, p.2]
    have inj : Function.Injective pt := by
      intro p q h
      exact Prod.ext (congrFun h 0) (congrFun h 1)
    have size (u v : ℕ) : ((rect u v).image pt).card = u * v := by
      rw [card_image_of_injective _ inj, card_product, Int.card_Ico, Int.card_Ico]
      simp
    have hs : S = (rect d.width d.width).image pt := by
      refine eq_of_subset_of_card_le ?_ (by rw [size]; exact hcard.ge)
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact (mem a b _).mpr ((h i).mp (mem_filter.mp hi).2)
    have go (x : Site 2) : InBox d.width a b x → x ∈ S := by rw [hs]; exact (mem a b x).mpr
    have hh : (d.width - 1) * d.width ≤ hEdges S := by
      rw [← size, hEdges]
      apply card_le_card
      intro x hx
      obtain ⟨⟨i, j⟩, hq, rfl⟩ := mem_image.mp hx
      simp only [rect, mem_product, mem_Ico] at hq
      refine mem_filter.mpr ⟨go _ ?_, go _ ?_⟩ <;>
        simp only [InBox, pt, right, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] <;> omega
    have hv : d.width * (d.width - 1) ≤ vEdges S := by
      rw [← size, vEdges]
      apply card_le_card
      intro x hx
      obtain ⟨⟨i, j⟩, hq, rfl⟩ := mem_image.mp hx
      simp only [rect, mem_product, mem_Ico] at hq
      refine mem_filter.mpr ⟨go _ ?_, go _ ?_⟩ <;>
        simp only [InBox, pt, up, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] <;> omega
    have hpos := (dimensions d).minWidth
    change (contacts _ _ _).card + _ = hEdges S + vEdges S at he
    nlinarith [Nat.sub_add_cancel (show 1 ≤ d.width by omega)]

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
