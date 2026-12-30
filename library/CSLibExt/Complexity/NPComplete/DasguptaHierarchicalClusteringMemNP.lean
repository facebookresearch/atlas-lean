/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DasguptaHierarchicalClusteringDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.List.Perm.Subperm

/-!
# Hierarchical clustering with Dasgupta's cost belongs to NP

We prove NP membership by certifying the clusters on the edge endpoints and vertex zero.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DasguptaHierarchicalClustering

open Cslib.Bioinformatics.Clustering.OptimalLeafOrdering
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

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

/-! ### Size on the original, possibly noncanonical input -/

private noncomputable def bound : Polynomial ℕ := Polynomial.C 128 * (Polynomial.X + 1) ^ 3

private theorem short {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    {rows : List Row} {bs : List ℕ} (nr : rows.length ≤ 2 * (1 + 2 * i.2.1.length))
    (hr : ∀ q ∈ rows, q.length ≤ 1 + 2 * i.2.1.length ∧ ∀ v ∈ q, v < i.1)
    (nb : bs.length = i.2.1.length) (hb : ∀ b ∈ bs, b ≤ i.1) :
    (bitEncode (rows, bs)).length ≤ bound.eval x.length := by
  let m := x.length + 1
  have ne : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : i.1.size ≤ m := by
    obtain ⟨u, v, hx', hu, _⟩ := decoded_pair_parts hx
    have hn' : decodeNat u = i.1 := Option.some.inj hu
    rw [← hn']
    apply (MinimumEquivalentDigraph.size_decodeNat_le u).trans
    simp only [m, hx', List.length_append, length_delimit]
    omega
  have br : (bitEncode rows).length ≤ 4 * m * (2 * (2 * m * (2 * m + 1)) + 1) := by
    apply (MinimumEquivalentDigraph.length_encode_list_le rows (2 * m * (2 * m + 1)) ?_).trans
    · exact Nat.mul_le_mul_right _ (by unfold m; omega)
    intro q hq
    obtain ⟨nq, hv⟩ := hr q hq
    apply (list_nat_encode_length_le q m ?_).trans
    · exact Nat.mul_le_mul_right _ (by unfold m; omega)
    exact fun v h => (Nat.size_le_size (hv v h).le).trans hn
  have bb : (bitEncode bs).length ≤ m * (2 * m + 1) := by
    apply (list_nat_encode_length_le bs m (fun b h => (Nat.size_le_size (hb b h)).trans hn)).trans
    exact Nat.mul_le_mul_right _ (by unfold m; omega)
  rw [PolyRaw.encode_pair, List.length_append, length_delimit]
  simp only [bound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  unfold m at br bb
  nlinarith [Nat.zero_le (x.length ^ 3)]

private theorem complete {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : DasguptaHierarchicalClusteringFeasible i) :
    ∃ c : Cert, (bitEncode c).length ≤ bound.eval x.length ∧ Accept i c := by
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
  refine ⟨(rows, bs), short hx (by omega) ?_ nb ?_,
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

/-! ### Polynomial-time tests on canonically encoded data -/

section Tests

variable {Γ α : Type} [encΓ : BitstringEncoding Γ] [encα : BitstringEncoding α]

open Classical in
private def Test (P : Γ → Prop) : Prop := PolyRaw (fun x => decide (P x))

variable {P Q : Γ → Prop}

private theorem Test.congr (hp : Test P) (h : ∀ x, P x ↔ Q x) : Test Q := by
  rwa [show Q = P from funext fun x => propext (h x).symm]

private theorem Test.and (hp : Test P) (hq : Test Q) : Test fun x => P x ∧ Q x := by
  unfold Test at *
  exact (PolyRaw.boolOp Bool.and hp hq).congr fun x => Bool.eq_iff_iff.mpr (by simp)

private theorem Test.or (hp : Test P) (hq : Test Q) : Test fun x => P x ∨ Q x := by
  unfold Test at *
  exact (PolyRaw.boolOp Bool.or hp hq).congr fun x => Bool.eq_iff_iff.mpr (by simp)

private theorem Test.not (hp : Test P) : Test fun x => ¬P x := by
  unfold Test at *
  exact (hp.ite (.const false) (.const true)).congr fun x => Bool.eq_iff_iff.mpr (by simp)

private theorem Test.imp (hp : Test P) (hq : Test Q) : Test fun x => P x → Q x :=
  (hp.not.or hq).congr fun _ => or_iff_not_imp_left.trans (by simp)

private theorem Test.eqNat {a b : Γ → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    Test fun x => a x = b x := by
  unfold Test
  exact ((ha.pair hb).comp PolyRaw.natEq).congr fun x => Bool.eq_iff_iff.mpr (by simp)

private theorem Test.lt {a b : Γ → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    Test fun x => a x < b x := by
  unfold Test
  exact ((ha.pair hb).comp PolyRaw.natLt).congr fun x => Bool.eq_iff_iff.mpr (by simp)

private theorem Test.le {a b : Γ → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    Test fun x => a x ≤ b x := (Test.lt hb ha).not.congr fun _ => not_lt

-- Emit one marker per failing entry, then test for an empty list of markers.
private theorem Test.all {l : Γ → List α} {R : Γ → α → Prop} (hl : PolyRaw l)
    (hr : Test fun y : Γ × α => R y.1 y.2) : Test fun x => ∀ a ∈ l x, R x a := by
  classical
  unfold Test at hr
  have hm := hl.listFlatMap (f := fun x a => if decide (R x a) then [] else [false])
    (hr.ite .nil (.const [false]))
  apply (Test.eqNat (hm.comp PolyRaw.length) (.const 0)).congr
  intro x
  rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  simp

private theorem Test.any {l : Γ → List α} {R : Γ → α → Prop} (hl : PolyRaw l)
    (hr : Test fun y : Γ × α => R y.1 y.2) : Test fun x => ∃ a ∈ l x, R x a := by
  apply (Test.all (R := fun x a => ¬R x a) hl hr.not).not.congr
  intro x
  simp

private theorem Test.mem {v : Γ → ℕ} {l : Γ → Row} (hv : PolyRaw v) (hl : PolyRaw l) :
    Test fun x => v x ∈ l x := by
  apply (Test.any (R := fun x a => a = v x) hl (Test.eqNat .snd (.comp .fst hv))).congr
  intro x
  simp

private theorem Test.listEq {l r : Γ → Row} (hl : PolyRaw l) (hr : PolyRaw r) :
    Test fun x => l x = r x := by
  have he := Test.eqNat (hl.comp PolyRaw.length) (hr.comp PolyRaw.length)
  have hz := Test.all (R := fun _ z => z.1 = z.2) ((hl.pair hr).comp PolyRaw.zip)
    (Test.eqNat (.comp .snd .fst) (.comp .snd .snd))
  apply (he.and hz).congr
  intro x
  conv_rhs => rw [← List.forall₂_eq_eq_eq, List.forall₂_iff_zip]
  simp [Prod.forall]

private theorem Test.nodupPairs {l : Γ → List (ℕ × ℕ)} (hl : PolyRaw l) :
    Test fun x => (l x).Nodup := by
  obtain ⟨f, hf, he⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
  unfold Test
  apply hl.comp (g := fun ps => @decide ps.Nodup (Classical.propDecidable _))
  refine ⟨fun s => bitEncode (f s), hf.comp Complexity.KeyTheorems.PHCollapse.polyEncode,
    fun ps => congrArg bitEncode (Bool.eq_iff_iff.mpr ?_)⟩
  simpa only [decide_eq_true_eq] using he _ _ (bitDecode_bitEncode ps)

private theorem Test.nodup {l : Γ → Row} (hl : PolyRaw l) : Test fun x => (l x).Nodup := by
  have h := hl.listMap (f := fun _ v => (v, v)) (.pair .snd .snd)
  apply (Test.nodupPairs h).congr
  intro x
  exact ⟨List.Nodup.of_map _, List.Nodup.map (fun _ _ e => congrArg Prod.fst e)⟩

end Tests

-- The carry bit of each addition fits in the delimiter of the next summand.
private theorem rawSum : PolyRaw (fun l : List ℕ => l.sum) := by
  have h (c : ℕ) (l : List ℕ) : (bitEncode (l.foldl (· + ·) c)).length ≤
      (bitEncode c).length + (bitEncode l).length := by
    induction l generalizing c with
    | nil => simp
    | cons a l ih =>
      have step := Cslib.Complexity.Karp.SSVerify.length_addB false (encodeNat c) (encodeNat a)
      rw [Cslib.Complexity.Karp.SSVerify.addB_encodeNat, Bool.toNat_false, Nat.add_zero] at step
      rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append, length_delimit]
      apply (ih (c + a)).trans
      simp only [PolyRaw.encode_nat]
      omega
  have add : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := PolyRaw.fst.natAdd .snd
  have fold := PolyRaw.foldl add Polynomial.X (fun c l => by
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
    exact (h c l).trans (by omega))
  exact (((PolyRaw.const 0).pair PolyRaw.id).comp fold).congr fun _ => List.sum_eq_foldl.symm

/-! ### Running time of the cluster verifier -/

section Verifier

variable {Γ : Type} [encΓ : BitstringEncoding Γ]

private theorem Test.wellFormed {i : Γ → Inst} (hi : PolyRaw i) :
    Test fun x => WellFormed (i x) := by
  have hn := hi.comp PolyRaw.fst
  have he := (hi.comp PolyRaw.snd).comp PolyRaw.fst
  have pairs := he.listMap (f := fun _ e => (e.1, e.2.1))
    (.pair (.comp .snd .fst) (.comp (.comp .snd .snd) .fst))
  unfold WellFormed
  refine Test.and (Test.lt (.const 0) hn) ((Test.nodupPairs pairs).and (Test.all he ?_))
  have u : PolyRaw (fun y : Γ × Edge => y.2.1) := .comp .snd .fst
  have v : PolyRaw (fun y : Γ × Edge => y.2.2.1) := .comp (.comp .snd .snd) .fst
  have n : PolyRaw (fun y : Γ × Edge => (i y.1).1) := .comp (.comp .fst hi) .fst
  refine Test.and (Test.lt u n) (Test.and (Test.lt v n)
    (Test.and (Test.eqNat u v).not (Test.and (Test.lt (.const 0) (.comp (.comp .snd .snd) .snd))
      ?_)))
  simp only [List.mem_map, Prod.mk.injEq]
  have edges := (PolyRaw.fst (β := Edge)).comp he
  refine Test.not (Test.any edges ?_)
  have parent : PolyRaw (fun y : (Γ × Edge) × Edge => y.1) := .fst
  have vx := parent.comp v
  have ux := parent.comp u
  exact Test.and (Test.eqNat (.comp .snd .fst) vx)
    (Test.eqNat (.comp (.comp .snd .snd) .fst) ux)

private theorem Test.both {p : Γ → Row} {z : Γ → Charge} (hp : PolyRaw p) (hz : PolyRaw z) :
    Test fun x => Both (p x) (z x) :=
  (Test.mem ((hz.comp .fst).comp .fst) hp).and (Test.mem (((hz.comp .fst).comp .snd).comp .fst) hp)

private theorem Test.cut {zs : Γ → List Charge} {p a b : Γ → Row} (hz : PolyRaw zs)
    (hp : PolyRaw p) (ha : PolyRaw a) (hb : PolyRaw b) :
    Test fun x => ∀ z ∈ zs x, Both (p x) z → Both (a x) z ∨ Both (b x) z ∨ (p x).length ≤ z.2 := by
  refine Test.all hz ?_
  have z : PolyRaw (fun y : Γ × Charge => y.2) := .snd
  exact (Test.both (.comp .fst hp) z).imp ((Test.both (.comp .fst ha) z).or
    ((Test.both (.comp .fst hb) z).or (Test.le (.comp (.comp .fst hp) .length) (z.comp .snd))))

private theorem Test.step {zs : Γ → List Charge} {rows : Γ → List Row} {p : Γ → Row}
    (hz : PolyRaw zs) (hr : PolyRaw rows) (hp : PolyRaw p) :
    Test fun x => Step (zs x) (rows x) (p x) := by
  unfold Step
  refine Test.or (Test.eqNat (hp.comp .length) (.const 1))
    (Test.any hr (Test.any (.comp .fst hr) ?_))
  have ctx : PolyRaw (fun y : (Γ × Row) × Row => y.1.1) := .comp .fst .fst
  have a : PolyRaw (fun y : (Γ × Row) × Row => y.1.2) := .comp .fst .snd
  have b : PolyRaw (fun y : (Γ × Row) × Row => y.2) := .snd
  exact Test.and (Test.lt (.const 0) (a.comp .length)) (Test.and (Test.lt (.const 0)
    (b.comp .length)) (Test.and (Test.listEq (ctx.comp hp) (a.append b))
      (Test.cut (ctx.comp hz) (ctx.comp hp) a b)))

private theorem testAccept : Test fun y : Inst × Cert => Accept y.1 y.2 := by
  have i : PolyRaw (fun y : Inst × Cert => y.1) := .fst
  have rows : PolyRaw (fun y : Inst × Cert => y.2.1) := .comp .snd .fst
  have bs : PolyRaw (fun y : Inst × Cert => y.2.2) := .comp .snd .snd
  have es := (i.comp PolyRaw.snd).comp PolyRaw.fst
  have zs := (es.pair bs).comp PolyRaw.zip
  have ws := zs.listMap (f := fun _ z => z.1.2.2 * z.2)
    (.natMul (.comp (.comp (.comp .snd .fst) .snd) .snd) (.comp .snd .snd))
  refine Test.and (Test.wellFormed i) (Test.and (Test.eqNat (es.comp .length) (bs.comp .length))
    (Test.and (Test.le (ws.comp rawSum) ((i.comp .snd).comp .snd))
      (Test.and (Test.all rows ?_) (Test.any rows ?_))))
  · exact Test.step (.comp .fst zs) (.comp (.comp .fst .snd) .fst) .snd
  · exact Test.and (Test.nodup .snd) (Test.and (Test.all .snd
      (Test.lt .snd (.comp (.comp (.comp .fst .fst) .fst) .fst)))
      (Test.all (.comp .fst zs) (Test.both (.comp .fst .snd) .snd)))

end Verifier

open Classical in
private noncomputable def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Inst × Cert) (delimit q.1 ++ q.2)).elim false fun y => decide (Accept y.1 y.2)

private theorem polyVerify : IsPolyTime verify := by
  have n := polyCanonical_nat
  have d := polyDecodable_nat
  have hc : PolyCanonical (Inst × Cert) := polyCanonical_prod
    (polyCanonical_prod n (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod n (polyCanonical_prod n n))) n))
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list n)) (polyCanonical_list n))
  have hd : PolyDecodable (Inst × Cert) := polyDecodable_prod
    (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod d (polyDecodable_prod d d))) d))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list d)) (polyDecodable_list d))
  have pack : PolyRaw (fun q : List Bool × List Bool => delimit q.1 ++ q.2) :=
    (.comp .fst (.of_bits polyDelimit) : PolyRaw (fun q : List Bool × List Bool =>
      delimit q.1)).append .snd
  exact pack.isPolyTime.comp (PolyRaw.decodeElim hc hd testAccept false)

private theorem verify_iff (x w : List Bool) : verify (x, w) = true ↔
    ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept i c := by
  unfold verify
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some]
  cases hi : bitDecode (α := Inst) x <;> cases hc : bitDecode (α := Cert) w <;> simp

/-- **HIERARCHICAL CLUSTERING with Dasgupta's cost belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem dasguptaHierarchicalClustering_mem_NP :
    dasguptaHierarchicalClusteringDec ∈ Cslib.Complexity.NP := by
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  simp only [verify_iff, dasguptaHierarchicalClusteringDec]
  cases hx : bitDecode (α := Inst) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq, Option.some.injEq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, ha⟩ := complete hx hw hf
      exact ⟨bitEncode c, hc, i, c, rfl, bitDecode_bitEncode c, ha⟩
    · rintro ⟨w, _, j, c, rfl, _, ha⟩
      exact sound ha

end MetaMathlibExt.Complexity.NPComplete.DasguptaHierarchicalClustering
