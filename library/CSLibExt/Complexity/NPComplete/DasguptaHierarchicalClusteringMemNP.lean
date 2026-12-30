/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DasguptaHierarchicalClusteringDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Perm.Subperm

/-!
# Hierarchical clustering with Dasgupta's cost belongs to NP

We prove NP membership by certifying the clusters on the edge endpoints and vertex zero.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DasguptaHierarchicalClustering

open Cslib.Bioinformatics.Clustering.OptimalLeafOrdering
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := DasguptaHierarchicalClusteringInstance
private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Charge := Edge × ℕ
private abbrev Row := List ℕ
private abbrev Cert := List Row × List ℕ

/-! ### The verifier on decoded data -/

-- Each edge comes with an upper bound on its LCA leaf count.
private def Both (p : Row) (z : Charge) : Prop := z.1.1 ∈ p ∧ z.1.2.1 ∈ p

-- A split that separates the endpoints must respect their bound at this very row.
private def Step (zs : List Charge) (rows : List Row) (p : Row) : Prop :=
  p.length = 1 ∨ ∃ a ∈ rows, ∃ b ∈ rows, 0 < a.length ∧ 0 < b.length ∧ p = a ++ b ∧
    ∀ z ∈ zs, Both p z → Both a z ∨ Both b z ∨ p.length ≤ z.2

private def Accept (i : Inst) (c : Cert) : Prop :=
  let zs := i.2.1.zip c.2
  WellFormed i ∧ i.2.1.length = c.2.length ∧
    (zs.map fun z => z.1.2.2 * z.2).sum ≤ i.2.2 ∧
    (∀ p ∈ c.1, Step zs c.1 p) ∧
    ∃ p ∈ c.1, p.Nodup ∧ (∀ v ∈ p, v < i.1) ∧ ∀ z ∈ zs, Both p z

private def Within (zs : List Charge) (t : Dendrogram ℕ) : Prop :=
  ∀ z ∈ zs, Both t.leaves z → lcaLeafCount t z.1.1 z.1.2.1 ≤ z.2

/-! ### Soundness -/

-- The table need not be ordered: both rows of a split are strictly shorter.
private theorem realize {zs : List Charge} {rows : List Row}
    (hne : ∀ z ∈ zs, z.1.1 ≠ z.1.2.1) (hs : ∀ p ∈ rows, Step zs rows p)
    (p : Row) (hp : p ∈ rows) : ∃ t : Dendrogram ℕ, t.leaves = p ∧ Within zs t := by
  rcases hs p hp with h | ⟨a, ha, b, hb, la, lb, eq, cut⟩
  · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h
    refine ⟨.leaf v, rfl, fun z hz h => ?_⟩
    simp only [Both, Dendrogram.leaves, List.mem_singleton] at h
    exact (hne z hz (h.1.trans h.2.symm)).elim
  · obtain ⟨l, hl, wl⟩ := realize hne hs a ha
    obtain ⟨r, hr, wr⟩ := realize hne hs b hb
    subst p
    refine ⟨.node l r, by rw [Dendrogram.leaves, hl, hr], fun z hz h => ?_⟩
    rw [Dendrogram.leaves, hl, hr] at h
    rw [lcaLeafCount]
    split
    · exact wl z hz (by assumption)
    split
    · exact wr z hz (by assumption)
    · rename_i h₁ h₂
      rw [Dendrogram.leaves, hl, hr]
      rw [hl] at h₁
      rw [hr] at h₂
      exact ((cut z hz h).resolve_left h₁).resolve_left h₂
termination_by p.length
decreasing_by all_goals rw [eq, List.length_append]; omega

-- Reinstating unused vertices above the certified root preserves all charged LCAs.
private theorem extendTree (t : Dendrogram ℕ) (extra : Row) :
    ∃ u : Dendrogram ℕ, u.leaves = t.leaves ++ extra ∧
      ∀ x ∈ t.leaves, ∀ y ∈ t.leaves, lcaLeafCount u x y = lcaLeafCount t x y := by
  induction extra generalizing t with
  | nil => exact ⟨t, by simp, fun _ _ _ _ => rfl⟩
  | cons a extra ih =>
    obtain ⟨u, hu, he⟩ := ih (.node t (.leaf a))
    refine ⟨u, by simp [hu, Dendrogram.leaves], fun x hx y hy => ?_⟩
    rw [he x (by simp [Dendrogram.leaves, hx]) y (by simp [Dendrogram.leaves, hy])]
    simp [lcaLeafCount, hx, hy]

private theorem sound {i : Inst} {c : Cert} (h : Accept i c) :
    WellFormed i ∧ DasguptaHierarchicalClusteringFeasible i := by
  obtain ⟨hw, hl, hsum, hs, p, hp, nd, hv, hroot⟩ := h
  have hne : ∀ z ∈ i.2.1.zip c.2, z.1.1 ≠ z.1.2.1 := fun z hz =>
    (hw.2.2 z.1 (List.of_mem_zip hz).1).2.2.1
  obtain ⟨t, ht, wt⟩ := realize hne hs p hp
  have hsub : p.Subperm (List.range i.1) :=
    nd.subperm fun v hm => List.mem_range.mpr (hv v hm)
  obtain ⟨q, hq, hinc⟩ := List.subperm_iff.mp hsub
  obtain ⟨extra, hex⟩ := hinc.exists_perm_append
  obtain ⟨u, hu, he⟩ := extendTree t extra
  refine ⟨hw, u, by rw [hu, ht]; exact hex.symm.trans hq, ?_⟩
  unfold cost
  rw [← List.map_fst_zip hl.le, List.map_map]
  apply le_trans _ hsum
  apply List.sum_le_sum
  intro z hz
  have hz' : Both t.leaves z := ht.symm ▸ hroot z hz
  apply Nat.mul_le_mul_left
  rw [he _ hz'.1 _ hz'.2]
  exact wt z hz hz'

/-! ### Compressing a feasible tree -/

private theorem Step.mono {zs : List Charge} {a b : List Row} {p : Row}
    (h : Step zs a p) (hab : a ⊆ b) : Step zs b p := by
  rcases h with h | ⟨l, hl, r, hr, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨l, hab hl, r, hab hr, h⟩

private def Small (zs : List Charge) (p : Row) : Prop :=
  ∃ rows : List Row, p ∈ rows ∧ rows.length + 1 ≤ 2 * p.length ∧
    (∀ q ∈ rows, q.Sublist p) ∧ ∀ q ∈ rows, Step zs rows q

private theorem joinSmall {zs : List Charge} {a b : Row} (la : 0 < a.length) (lb : 0 < b.length)
    (ha : Small zs a) (hb : Small zs b)
    (cut : ∀ z ∈ zs, Both (a ++ b) z → Both a z ∨ Both b z ∨ (a ++ b).length ≤ z.2) :
    Small zs (a ++ b) := by
  obtain ⟨A, ma, na, sa, ha⟩ := ha
  obtain ⟨B, mb, nb, sb, hb⟩ := hb
  let rows := (a ++ b) :: (A ++ B)
  have hA : A ⊆ rows := fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have hB : B ⊆ rows := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  refine ⟨rows, List.mem_cons_self, ?_, ?_, ?_⟩
  · simp only [rows, List.length_cons, List.length_append]; omega
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact List.Sublist.refl _
    rcases List.mem_append.mp hq with h | h
    · exact (sa q h).trans (List.sublist_append_left _ _)
    · exact (sb q h).trans (List.sublist_append_right _ _)
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Or.inr ⟨a, hA ma, b, hB mb, la, lb, rfl, cut⟩
    rcases List.mem_append.mp hq with h | h
    · exact (ha q h).mono hA
    · exact (hb q h).mono hB

-- Filtering out leaves can collapse an entire child. In that case its parent costs no row.
private theorem compress (keep : ℕ → Bool) (zs : List Charge) (t : Dendrogram ℕ)
    (nd : t.leaves.Nodup) (wt : Within zs t) (pos : 0 < (t.leaves.filter keep).length) :
    Small zs (t.leaves.filter keep) := by
  induction t with
  | leaf v =>
    have hl : (List.filter keep [v]).length = 1 := by
      rw [Dendrogram.leaves] at pos
      have := List.length_filter_le keep [v]
      simp only [List.length_cons, List.length_nil] at this
      omega
    refine ⟨[List.filter keep [v]], by simp [Dendrogram.leaves], ?_, ?_, ?_⟩
    · simp [Dendrogram.leaves, hl]
    · simpa only [List.forall_mem_singleton, Dendrogram.leaves] using
        List.Sublist.refl (List.filter keep [v])
    · rw [List.forall_mem_singleton]; exact Or.inl hl
  | node l r il ir =>
    rw [Dendrogram.leaves, List.nodup_append] at nd
    rw [Dendrogram.leaves, List.filter_append] at pos ⊢
    have wl : Within zs l := by
      intro z hz h
      have h' := wt z hz ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2⟩
      unfold Both at h
      rwa [lcaLeafCount, ite_eq_left h] at h'
    have wr : Within zs r := by
      intro z hz h
      have h' := wt z hz ⟨List.mem_append_right _ h.1, List.mem_append_right _ h.2⟩
      have hn : ¬Both l.leaves z := fun hl => nd.2.2 _ hl.1 _ h.1 rfl
      unfold Both at hn h
      rwa [lcaLeafCount, ite_eq_right hn, ite_eq_left h] at h'
    by_cases ha : l.leaves.filter keep = []
    · rw [ha, List.nil_append] at pos ⊢
      exact ir nd.2.1 wr pos
    by_cases hb : r.leaves.filter keep = []
    · rw [hb, List.append_nil] at pos ⊢
      exact il nd.1 wl pos
    have la := List.length_pos_iff.mpr ha
    have lb := List.length_pos_iff.mpr hb
    refine joinSmall la lb (il nd.1 wl la) (ir nd.2.1 wr lb) ?_
    intro z hz h
    rw [← List.filter_append] at h
    obtain ⟨mx, kx⟩ := List.mem_filter.mp h.1
    obtain ⟨my, ky⟩ := List.mem_filter.mp h.2
    have hbnd := wt z hz ⟨mx, my⟩
    rw [lcaLeafCount] at hbnd
    split at hbnd
    · rename_i hleft
      exact Or.inl ⟨List.mem_filter.mpr ⟨hleft.1, kx⟩, List.mem_filter.mpr ⟨hleft.2, ky⟩⟩
    split at hbnd
    · rename_i hright
      exact Or.inr (Or.inl ⟨List.mem_filter.mpr ⟨hright.1, kx⟩,
        List.mem_filter.mpr ⟨hright.2, ky⟩⟩)
    · rw [← List.filter_append]
      exact Or.inr (Or.inr ((List.length_filter_le keep _).trans hbnd))

private theorem lca_le_length (t : Dendrogram ℕ) (x y : ℕ) :
    lcaLeafCount t x y ≤ t.leaves.length := by
  induction t with
  | leaf => exact le_rfl
  | node l r il ir =>
    rw [lcaLeafCount, Dendrogram.leaves, List.length_append]
    split
    · exact il.trans (Nat.le_add_right _ _)
    split
    · exact ir.trans (Nat.le_add_left _ _)
    · exact le_rfl

/-! ### Certificate size on the canonical instance encoding -/

private noncomputable def bound : Polynomial ℕ := Polynomial.C 16 * (Polynomial.X + 1) ^ 3

private theorem short {i : Inst} {rows : List Row} {bs : List ℕ}
    (nr : rows.length ≤ 2 * (1 + 2 * i.2.1.length))
    (hr : ∀ q ∈ rows, q.length ≤ 1 + 2 * i.2.1.length ∧ ∀ v ∈ q, v < i.1)
    (nb : bs.length = i.2.1.length) (hb : ∀ b ∈ bs, b ≤ i.1) :
    (bitEncode (rows, bs)).length ≤ bound.eval (bitEncode i).length := by
  let m := (bitEncode i).length
  have ne : 1 + 2 * i.2.1.length ≤ m := by
    have := PolyRaw.length_le_encode_list i.2.1
    simp only [m, PolyRaw.length_encode_prod]
    omega
  have hn (v : ℕ) (hv : v ≤ i.1) : (bitEncode v).length ≤ m :=
    (PolyRaw.length_encode_nat_mono hv).trans (PolyRaw.length_encode_fst_le i)
  have br : (bitEncode rows).length ≤ 2 * m * (2 * (m * (2 * m + 1)) + 1) := by
    apply (PolyRaw.length_encode_list_le rows (m * (2 * m + 1)) ?_).trans
    · exact Nat.mul_le_mul_right _ (nr.trans (Nat.mul_le_mul_left _ ne))
    intro q hq
    obtain ⟨nq, hv⟩ := hr q hq
    exact (PolyRaw.length_encode_list_le q m fun v h => hn v (hv v h).le).trans
      (Nat.mul_le_mul_right _ (nq.trans ne))
  have bb : (bitEncode bs).length ≤ m * (2 * m + 1) :=
    (PolyRaw.length_encode_list_le bs m fun b h => hn b (hb b h)).trans
      (Nat.mul_le_mul_right _ (by omega))
  rw [PolyRaw.length_encode_prod]
  simp only [bound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : DasguptaHierarchicalClusteringFeasible i) :
    ∃ c : Cert, (bitEncode c).length ≤ bound.eval (bitEncode i).length ∧ Accept i c := by
  obtain ⟨t, ht, hc⟩ := hf
  let active := 0 :: (i.2.1.map Prod.fst ++ i.2.1.map fun e => e.2.1)
  let keep := fun v => decide (v ∈ active)
  let p := t.leaves.filter keep
  have mem (v : ℕ) : v ∈ p ↔ v < i.1 ∧ v ∈ active := by
    simp only [p, List.mem_filter, ht.mem_iff, List.mem_range, keep, decide_eq_true_eq]
  have pos : 0 < p.length := List.length_pos_of_mem ((mem 0).mpr ⟨hw.1, List.mem_cons_self⟩)
  have nd := ht.symm.nodup List.nodup_range
  have pn : p.Nodup := nd.filter keep
  have pl : p.length ≤ 1 + 2 * i.2.1.length := by
    have h : p ⊆ active := fun v hv => ((mem v).mp hv).2
    have := (pn.subperm h).length_le
    simp only [active, List.length_cons, List.length_append, List.length_map] at this
    omega
  let f := fun e : Edge => lcaLeafCount t e.1 e.2.1
  let bs := i.2.1.map f
  have zip : i.2.1.zip bs = i.2.1.map fun e => (e, f e) := by
    symm
    apply List.zip_of_prod <;> simp [Function.comp_def, bs]
  have wt : Within (i.2.1.zip bs) t := by
    rw [zip]
    intro z hz _
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
    exact le_rfl
  obtain ⟨rows, hp, nr, hr, hs⟩ := compress keep _ t nd wt pos
  change rows.length + 1 ≤ 2 * p.length at nr
  have nb : bs.length = i.2.1.length := List.length_map f
  refine ⟨(rows, bs), short (i := i) (by omega) ?_ nb ?_,
    hw, nb.symm, ?_, hs, p, hp, pn, fun v h => ((mem v).mp h).1, ?_⟩
  · intro q hq
    have h : q.Sublist p := hr q hq
    exact ⟨h.length_le.trans pl, fun v hv => ((mem v).mp (h.subset hv)).1⟩
  · intro b hb
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb
    exact (lca_le_length t _ _).trans (by rw [ht.length_eq, List.length_range])
  · change ((i.2.1.zip bs).map fun z => z.1.2.2 * z.2).sum ≤ i.2.2
    rw [zip, List.map_map]
    exact hc
  · change ∀ z ∈ i.2.1.zip bs, Both p z
    rw [zip, List.forall_mem_map]
    intro e he
    have h := hw.2.2 e he
    exact ⟨(mem _).mpr ⟨h.1, List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map_of_mem he))⟩, (mem _).mpr ⟨h.2.1, List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map_of_mem he))⟩⟩

/-! ### Running time of the cluster verifier -/

attribute [local fun_prop] PolyRaw.listSum PolyRaw.le PolyRaw.zip

open Classical in
private theorem testAccept : PolyRaw (fun z : Inst × Cert => decide (Accept z.1 z.2)) := by
  simp only [Accept, WellFormed, Step, Both, ← List.dedup_eq_self, ne_eq,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or,
    decide_not, decide_implies, dite_eq_ite]
  fun_prop

/-- **HIERARCHICAL CLUSTERING with Dasgupta's cost belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem dasguptaHierarchicalClustering_mem_NP :
    dasguptaHierarchicalClusteringDec ∈ Cslib.Complexity.NP := by
  classical
  have n := polyCanonical_nat
  have d := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DasguptaHierarchicalClusteringFeasible i)
    (polyCanonical_prod n (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod n (polyCanonical_prod n n))) n))
    (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod d (polyDecodable_prod d d))) d))
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list n)) (polyCanonical_list n))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list d)) (polyDecodable_list d))
    ?_ testAccept (fun _ _ h => sound (of_decide_eq_true h)) bound ?_
  · intro x
    unfold dasguptaHierarchicalClusteringDec
    cases bitDecode (α := Inst) x <;> simp
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, ha⟩ := complete hw hf
    exact ⟨c, decide_eq_true ha, hc⟩

end MetaMathlibExt.Complexity.NPComplete.DasguptaHierarchicalClustering
