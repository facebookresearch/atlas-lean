/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LInfinitySteinerTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# GEOMETRIC STEINER TREE in the L∞ metric belongs to NP

Every feasible instance has a spanning tree on `P ∪ Q` of at most `max 1 (2 * |P|)` vertices whose
coordinates lie in the coordinate bounding box of `P` (or at `(0, 0)` when `P = ∅`):

* Pruning Steiner vertices of degree `1` or `2` (replacing a degree-`2` Steiner vertex by the direct
  edge between its two neighbours, which does not increase `L∞` weight by the triangle inequality)
  leaves every remaining Steiner vertex with degree at least `3`, so the degree-sum formula bounds
  the number of Steiner vertices by `|P| - 2`.
* Clamping every coordinate to the `[min, max]` interval of the corresponding coordinates of `P` is
  `1`-Lipschitz for the `L∞` metric and fixes `P`, so taking a spanning tree of the clamped image
  graph preserves feasibility and bounds every coordinate by the coordinates already appearing in
  the input.

Ordering the vertices by graph distance from a root gives a certificate listing each vertex with
its index, signed integer coordinates, parent index (strictly smaller than its own index) and
running sum of `L∞` edge weights. The verifier checks these conditions directly on raw framed bit
strings using binary addition and comparison, without decoding into unary or calling an external
graph checker.

The problem definition is in `CSLibExt.Complexity.NPComplete.LInfinitySteinerTreeDefs` (Garey and
Johnson, 1979, problem [ND13], comment, p. 209 (not read; unverified); Garey and Johnson, 1977
(not read; unverified)). The certificate construction and polynomial-time verification are derived
here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LInfinitySteinerTree

open RectilinearSteinerTree (RectilinearSteinerTreeInstance WellFormed points toInt)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Pt := (ℕ × ℕ) × (ℕ × ℕ)

/-- A certificate record `(idx, v, par, s)`: vertex index, encoded lattice point, parent index and
running upper bound on the sum of edge weights. -/
private abbrev Rec := ℕ × Pt × ℕ × ℕ

/-- A certificate `(r₀, tail)` represents the nonempty list `r₀ :: tail` of vertex records. -/
private abbrev Cert := Rec × List Rec

private def pt (a : Pt) : ℤ × ℤ := (toInt a.1, toInt a.2)

private def encodePt (p : ℤ × ℤ) : Pt :=
  ((p.1.toNat, (-p.1).toNat), (p.2.toNat, (-p.2).toNat))

private theorem pt_encodePt (p : ℤ × ℤ) : pt (encodePt p) = p := by
  ext <;> simp only [pt, encodePt, toInt] <;> omega

private def sentinelRec : Rec := (0, ((0, 0), (0, 0)), 0, 0)

/-! ### Decoded certificate specification -/

private def stepSpec (K : ℕ) (L : List Rec) (a b : Rec) : Bool :=
  if b.1 = 0 then decide (a.2.2.2 ≤ K)
  else
    decide (b.1 = a.1 + 1) && decide (b.2.2.1 < b.1) &&
    match L[b.2.2.1]? with
    | some u => decide ((a.2.2.2 : ℤ) + chebyshev (pt b.2.1) (pt u.2.1) ≤ b.2.2.2)
    | none => false

private def Accept (i : RectilinearSteinerTreeInstance) (c : Cert) : Prop :=
  let L := c.1 :: c.2
  0 < i.2 ∧ c.1.1 = 0 ∧ c.1.2.2.2 = 0 ∧ (∀ r ∈ c.2, r.1 ≠ 0) ∧
  (∀ r ∈ L, ∀ r' ∈ L, r.1 = r'.1 ∨ pt r.2.1 ≠ pt r'.2.1) ∧
  (∀ p ∈ i.1, ∃ r ∈ L, pt p = pt r.2.1) ∧
  ∀ p ∈ L.zip (c.2 ++ [sentinelRec]), stepSpec i.2 L p.1 p.2 = true

/-! ### Basic graph-weight properties -/

private theorem totalWeight_eq_sum {V : Finset (ℤ × ℤ)} (T : SimpleGraph ↥V) [DecidableRel T.Adj] :
    totalWeight T = ∑ e ∈ T.edgeFinset, edgeWeight e := by
  unfold totalWeight
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  congr 1
  ext e
  simp [SimpleGraph.mem_edgeFinset]

private theorem totalWeight_mono {V : Finset (ℤ × ℤ)} {T₁ T₂ : SimpleGraph ↥V}
    (hle : T₁ ≤ T₂) : totalWeight T₁ ≤ totalWeight T₂ := by
  classical
  rw [totalWeight_eq_sum, totalWeight_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (SimpleGraph.edgeFinset_mono hle)
    fun e _ _ => edgeWeight_nonneg e

/-! ### Soundness -/

private theorem accept_sound {i : RectilinearSteinerTreeInstance} {c : Cert}
    (h : Accept i c) : WellFormed i ∧ LInfinitySteinerTreeFeasible i := by
  classical
  obtain ⟨hK, hr0Idx, hr0Sum, hTailNe, hDist, hCov, hSteps⟩ := h
  let L := c.1 :: c.2
  let m := L.length
  have hm : 0 < m := List.length_pos_of_ne_nil (List.cons_ne_nil _ _)
  let R := c.2 ++ [sentinelRec]
  have hRlen : R.length = m := by simp [R, m, L]
  have hzip (k : ℕ) (hk : k < m) : (L[k], R[k]'(by omega)) ∈ L.zip R := by
    have hk' : k < (L.zip R).length := by simp [hRlen, hk, m]
    have heq : (L.zip R)[k]'hk' = (L[k], R[k]'(by omega)) := List.getElem_zip
    rw [← heq]
    exact List.getElem_mem hk'
  have hRget (k : ℕ) (hk : k + 1 < m) : R[k]'(by omega) = L[k + 1] := by
    have hk' : k < c.2.length := by simpa [m, L] using hk
    change (c.2 ++ [sentinelRec])[k]'(by simp; omega) = (c.1 :: c.2)[k + 1]
    rw [List.getElem_append_left hk', List.getElem_cons_succ]
  have hRlast : R[m - 1]'(by omega) = sentinelRec := by
    have heq : m - 1 = c.2.length := by simp [m, L]
    change (c.2 ++ [sentinelRec])[m - 1]'(by simp; omega) = sentinelRec
    simp only [heq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
  have hstep_succ (k : ℕ) (hk : k + 1 < m) :
      L[k + 1].1 = L[k].1 + 1 ∧ L[k + 1].2.2.1 < L[k + 1].1 ∧
      ∃ u, L[L[k + 1].2.2.1]? = some u ∧
        (L[k].2.2.2 : ℤ) + chebyshev (pt L[k + 1].2.1) (pt u.2.1) ≤ L[k + 1].2.2.2 := by
    have hs := hSteps _ (hzip k (by omega))
    rw [hRget k hk] at hs
    have hmem : L[k + 1] ∈ c.2 := List.getElem_mem (by simpa [m, L] using hk)
    have hne : L[k + 1].1 ≠ 0 := hTailNe _ hmem
    simp only [stepSpec, hne, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    cases hu : (c.1 :: c.2)[L[k + 1].2.2.1]? with
    | none => simp [hu] at h3
    | some u =>
      simp only [hu, decide_eq_true_eq] at h3
      exact ⟨h1, h2, u, rfl, h3⟩
  have hidx : ∀ k (hk : k < m), L[k].1 = k := by
    intro k
    induction k with
    | zero => intro _; exact hr0Idx
    | succ k ih =>
      intro hk
      rw [(hstep_succ k hk).1, ih (by omega)]
  have hpar : ∀ (a : Fin m), 0 < a.val → L[a.val].2.2.1 < a.val := by
    intro a ha
    have h1 := (hstep_succ (a.val - 1) (by omega)).2.1
    have h2 : a.val - 1 + 1 = a.val := by omega
    simp only [h2, hidx a.val a.isLt] at h1
    exact h1
  let parFin : Fin m → Fin m := fun a =>
    if ha : 0 < a.val then ⟨L[a.val].2.2.1, (hpar a ha).trans a.isLt⟩ else a
  have hparFin_val : ∀ a : Fin m, 0 < a.val → (parFin a).val = L[a.val].2.2.1 := fun a ha => by
    dsimp only [parFin]
    rw [dite_eq_left ha]
  have hparFin_lt : ∀ a : Fin m, 0 < a.val → (parFin a).val < a.val := fun a ha => by
    rw [hparFin_val a ha]
    exact hpar a ha
  have hwt_step : ∀ (k : ℕ) (hk : k + 1 < m),
      (L[k].2.2.2 : ℤ) +
        chebyshev (pt L[k + 1].2.1) (pt L[(parFin ⟨k + 1, hk⟩).val].2.1) ≤ L[k + 1].2.2.2 := by
    intro k hk
    obtain ⟨-, -, u, hu, hle⟩ := hstep_succ k hk
    have hlt : L[k + 1].2.2.1 < m := (hpar ⟨k + 1, hk⟩ (Nat.succ_pos _)).trans hk
    rw [List.getElem?_eq_getElem hlt] at hu
    cases hu
    simpa only [hparFin_val ⟨k + 1, hk⟩ (Nat.succ_pos _)] using hle
  have hlast_le : L[m - 1].2.2.2 ≤ i.2 := by
    have hs := hSteps _ (hzip (m - 1) (by omega))
    rw [hRlast] at hs
    simpa [stepSpec, sentinelRec] using hs
  -- The decoded points are pairwise distinct, giving a bijection `Fin m ≃ ↥V`.
  let f : Fin m → ℤ × ℤ := fun a => pt L[a.val].2.1
  have hfinj : Function.Injective f := by
    intro a b hab
    have h1 := hDist _ (List.getElem_mem a.isLt) _ (List.getElem_mem b.isLt)
    rcases h1 with heq | hne
    · rw [hidx a.val a.isLt, hidx b.val b.isLt] at heq
      exact Fin.ext heq
    · exact absurd hab hne
  let V : Finset (ℤ × ℤ) := Finset.univ.image f
  have hPsub : points i ⊆ V := by
    intro z hz
    simp only [points, List.mem_toFinset, List.mem_map] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    obtain ⟨r, hr, hpr⟩ := hCov p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    exact Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hpr.symm⟩
  have hUV : points i ∪ V = V := Finset.union_eq_right.mpr hPsub
  -- Build the parent-pointer tree on `Fin m`.
  let G : SimpleGraph (Fin m) := {
    Adj := fun a b => (0 < a.val ∧ parFin a = b) ∨ (0 < b.val ∧ parFin b = a)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun a h => by
      rcases h with ⟨ha, he⟩ | ⟨ha, he⟩ <;>
        exact (Nat.ne_of_lt (hparFin_lt a ha)) (congrArg Fin.val he)⟩ }
  have hGconn : G.Connected := by
    let root : Fin m := ⟨0, hm⟩
    have hreach : ∀ k (hk : k < m), G.Reachable root ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        cases k with
        | zero => exact SimpleGraph.Reachable.refl _
        | succ k' =>
          let ak : Fin m := ⟨k' + 1, hk⟩
          have hlt := hparFin_lt ak (Nat.succ_pos _)
          have hadj : G.Adj (parFin ak) ak := Or.inr ⟨Nat.succ_pos _, rfl⟩
          exact (ih (parFin ak).val hlt (parFin ak).isLt).trans hadj.reachable
    have : Nonempty (Fin m) := ⟨root⟩
    exact ⟨fun u v => (hreach u.val u.isLt).symm.trans (hreach v.val v.isLt)⟩
  let nonroot := Finset.univ.filter fun a : Fin m => 0 < a.val
  let edgeOf : Fin m → Sym2 (Fin m) := fun a => s(a, parFin a)
  have hbij_mem : ∀ a ∈ nonroot, edgeOf a ∈ G.edgeFinset := by
    intro a ha
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact Or.inl ⟨(Finset.mem_filter.mp ha).2, rfl⟩
  have hbij_inj : ∀ a ∈ nonroot, ∀ b ∈ nonroot, edgeOf a = edgeOf b → a = b := by
    intro a ha b hb heq
    have ha' := hparFin_lt a (Finset.mem_filter.mp ha).2
    have hb' := hparFin_lt b (Finset.mem_filter.mp hb).2
    simp only [edgeOf, Sym2.eq_iff, Fin.ext_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext h1
    · omega
  have hbij_surj : ∀ e ∈ G.edgeFinset, ∃ a, ∃ (_ : a ∈ nonroot), edgeOf a = e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨hu, huv⟩ | ⟨hv, hvu⟩
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, by simp [edgeOf, huv]⟩
      · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
          by simp [edgeOf, hvu, Sym2.eq_swap]⟩
  have hcard_nonroot : nonroot.card + 1 = m := by
    have hcomp : nonroot = Finset.univ.erase ⟨0, hm⟩ := by
      ext a
      simp only [nonroot, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Fin.ext_iff, ne_eq, Nat.pos_iff_ne_zero, and_true]
    rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hcard_edges : Nat.card G.edgeSet + 1 = Nat.card (Fin m) := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      ← Finset.card_bij (fun a _ => edgeOf a) hbij_mem hbij_inj hbij_surj,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hcard_nonroot
  have hGtree : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hGconn, hcard_edges⟩
  -- Transfer `G` to `↥(points i ∪ V)`.
  let toV : Fin m → ↥(points i ∪ V) := fun a =>
    ⟨f a, Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ a))⟩
  have htoV_bij : Function.Bijective toV := by
    refine ⟨fun a b h => hfinj (congrArg Subtype.val h), fun ⟨z, hz⟩ => ?_⟩
    rw [hUV] at hz
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨a, rfl⟩
  let eqV : Fin m ≃ ↥(points i ∪ V) := Equiv.ofBijective toV htoV_bij
  let T : SimpleGraph ↥(points i ∪ V) := G.comap eqV.symm
  let iso : G ≃g T := {
    toEquiv := eqV
    map_rel_iff' := fun {a b} => by simp [T] }
  have hTtree : T.IsTree := iso.isTree_iff.mp hGtree
  -- Bound the total weight of `T`.
  have hsum_step : ∀ k (hk : k < m),
      ∑ a ∈ nonroot.filter (fun a : Fin m => a.val ≤ k), chebyshev (f a) (f (parFin a)) ≤
        (L[k].2.2.2 : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hemp : nonroot.filter (fun a : Fin m => a.val ≤ 0) = ∅ := by
        ext a; simp [nonroot]; omega
      rw [hemp, Finset.sum_empty]
      exact Int.natCast_nonneg _
    | succ k ih =>
      intro hk
      let ak : Fin m := ⟨k + 1, hk⟩
      have hsplit : nonroot.filter (fun a : Fin m => a.val ≤ k + 1) =
          insert ak (nonroot.filter (fun a : Fin m => a.val ≤ k)) := by
        ext a
        simp only [Finset.mem_filter, nonroot, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, ak]
        omega
      have hnotmem : ak ∉ nonroot.filter (fun a : Fin m => a.val ≤ k) := by
        simp [ak]
      rw [hsplit, Finset.sum_insert hnotmem]
      have h1 := ih (by omega)
      have h2 := hwt_step k hk
      dsimp only [ak, f]
      linarith
  have hTweight : totalWeight T ≤ i.2 := by
    rw [totalWeight_eq_sum]
    let mapE : Fin m → Sym2 ↥(points i ∪ V) := fun a => (edgeOf a).map eqV
    have hmap_mem : ∀ a ∈ nonroot, mapE a ∈ T.edgeFinset := by
      intro a ha
      have h1 := hbij_mem a ha
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h1
      change s(eqV a, eqV (parFin a)) ∈ T.edgeFinset
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact iso.map_rel_iff.mpr h1
    have hmap_inj : ∀ a ∈ nonroot, ∀ b ∈ nonroot, mapE a = mapE b → a = b := by
      intro a ha b hb heq
      exact hbij_inj a ha b hb ((Sym2.map.injective eqV.injective) heq)
    have hmap_surj : ∀ e ∈ T.edgeFinset, ∃ a, ∃ (_ : a ∈ nonroot), mapE a = e := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have he' : s(eqV.symm u, eqV.symm v) ∈ G.edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact he
        obtain ⟨a, ha, hEq⟩ := hbij_surj _ he'
        refine ⟨a, ha, ?_⟩
        change (edgeOf a).map eqV = s(u, v)
        rw [hEq]
        simp
    have hsum_eq : ∑ e ∈ T.edgeFinset, edgeWeight e =
        ∑ a ∈ nonroot, chebyshev (f a) (f (parFin a)) := by
      symm
      exact Finset.sum_bij (fun a _ => mapE a) hmap_mem hmap_inj hmap_surj fun _ _ => rfl
    rw [hsum_eq]
    have hall : nonroot = nonroot.filter (fun a : Fin m => a.val ≤ m - 1) := by
      ext a
      simp only [Finset.mem_filter, nonroot, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h, Nat.le_sub_one_of_lt a.isLt⟩, fun h => h.1⟩
    have hbound := hsum_step (m - 1) (by omega)
    rw [← hall] at hbound
    have hlast' : (L[m - 1].2.2.2 : ℤ) ≤ (i.2 : ℤ) := Int.ofNat_le.mpr hlast_le
    linarith
  exact ⟨hK, V, T, hTtree, hTweight⟩

/-! ### Reducing a Steiner tree to small size and bounded coordinates -/

private theorem prune_steiner {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    {Q : Finset (ℤ × ℤ)} (hdisj : Disjoint P Q)
    {T : SimpleGraph ↥(P ∪ Q)} (hT : T.IsTree) :
    ∃ Q' : Finset (ℤ × ℤ), Disjoint P Q' ∧
      ∃ T' : SimpleGraph ↥(P ∪ Q'), T'.IsTree ∧
        totalWeight T' ≤ totalWeight T ∧ (P ∪ Q').card ≤ 2 * P.card := by
  classical
  induction hn : Q.card using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
    by_cases hlow : ∃ q : ↥(P ∪ Q), q.1 ∈ Q ∧ T.degree q ≤ 2
    · obtain ⟨q, hqQ, hdeg⟩ := hlow
      have hqnotP : q.1 ∉ P := Finset.disjoint_right.mp hdisj hqQ
      let Q₁ := Q.erase q.1
      have hdisj₁ : Disjoint P Q₁ := hdisj.mono_right (Finset.erase_subset _ _)
      have hcard₁ : Q₁.card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem hqQ
      have hunion : P ∪ Q₁ = (P ∪ Q).erase q.1 := by
        ext x
        simp only [Q₁, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (h | ⟨hne, h⟩)
          · exact ⟨fun hx => hqnotP (hx ▸ h), Or.inl h⟩
          · exact ⟨hne, Or.inr h⟩
        · rintro ⟨hne, h | h⟩
          · exact Or.inl h
          · exact Or.inr ⟨hne, h⟩
      have hsub : ∀ v : ↥(P ∪ Q₁), v.1 ∈ P ∪ Q ∧ v.1 ≠ q.1 := by
        rintro ⟨x, hx⟩
        rw [hunion, Finset.mem_erase] at hx
        exact ⟨hx.2, hx.1⟩
      let ι : ↥(P ∪ Q₁) → ↥(P ∪ Q) := fun v => ⟨v.1, (hsub v).1⟩
      have hι_inj : Function.Injective ι := fun a b h =>
        Subtype.ext (congrArg (Subtype.val : ↥(P ∪ Q) → ℤ × ℤ) h)
      have hι_ne : ∀ v : ↥(P ∪ Q₁), ι v ≠ q := fun v h =>
        (hsub v).2 (congrArg (Subtype.val : ↥(P ∪ Q) → ℤ × ℤ) h)
      have hV₁_ne : Nonempty ↥(P ∪ Q₁) :=
        ⟨⟨hP.choose, Finset.mem_union_left _ hP.choose_spec⟩⟩
      have hnt : Nontrivial ↥(P ∪ Q) :=
        ⟨⟨hP.choose, Finset.mem_union_left _ hP.choose_spec⟩, q,
          fun h => hqnotP (congrArg Subtype.val h ▸ hP.choose_spec)⟩
      have hdeg_pos : 1 ≤ T.degree q := by
        obtain ⟨w, hw⟩ := hT.connected.preconnected.exists_adj_of_nontrivial q
        exact Finset.card_pos.mpr ⟨w, (T.mem_neighborFinset q w).mpr hw⟩
      have hdeg_cases : T.degree q = 1 ∨ T.degree q = 2 := by omega
      rcases hdeg_cases with hdeg1 | hdeg2
      · -- Degree 1: remove the Steiner leaf `q`.
        let G' : SimpleGraph ↥(P ∪ Q₁) := T.comap ι
        have hG'_conn : G'.Connected := by
          have h1 := hT.connected.induce_compl_singleton_of_degree_eq_one hdeg1
          let e : ↥(P ∪ Q₁) ≃ ↥(({q} : Set ↥(P ∪ Q))ᶜ) := {
            toFun := fun v => ⟨ι v, by simpa using hι_ne v⟩
            invFun := fun v => ⟨v.1.1, by
              rw [hunion, Finset.mem_erase]
              exact ⟨fun h => v.2 (Subtype.ext h), v.1.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
          let iso : G' ≃g T.induce ({q}ᶜ) := ⟨e, fun {_ _} => Iff.rfl⟩
          exact iso.connected_iff.mpr h1
        have hG'_wt : totalWeight G' ≤ totalWeight T := by
          rw [totalWeight_eq_sum, totalWeight_eq_sum]
          have hsum_eq : ∑ e ∈ G'.edgeFinset, edgeWeight e =
              ∑ e ∈ G'.edgeFinset.image (Sym2.map ι), edgeWeight e := by
            rw [Finset.sum_image (fun a _ b _ h => Sym2.map.injective hι_inj h)]
            refine Finset.sum_congr rfl fun e _ => ?_
            induction e using Sym2.ind with
            | _ a b => rfl
          rw [hsum_eq]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_)
            (fun e _ _ => edgeWeight_nonneg e)
          obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
          induction e' using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
            change s(ι a, ι b) ∈ T.edgeFinset
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            exact he'
        obtain ⟨T₁, hle, hT₁⟩ := hG'_conn.exists_isTree_le
        obtain ⟨Q', hQ'd, T', hT', hW', hC'⟩ := ih Q₁.card hcard₁ hdisj₁ hT₁ rfl
        exact ⟨Q', hQ'd, T', hT', hW'.trans ((totalWeight_mono hle).trans hG'_wt), hC'⟩
      · -- Degree 2: shortcut `q` by adding the edge between its two neighbours `u` and `v`.
        rw [SimpleGraph.degree, Finset.card_eq_two] at hdeg2
        obtain ⟨u, v, huv, hnbr⟩ := hdeg2
        have hqu : T.Adj q u := (T.mem_neighborFinset q u).mp (hnbr ▸ by simp)
        have hqv : T.Adj q v := (T.mem_neighborFinset q v).mp (hnbr ▸ by simp)
        have hu' : u.1 ∈ P ∪ Q₁ := by
          rw [hunion, Finset.mem_erase]
          exact ⟨fun h => hqu.ne' (Subtype.ext h), u.2⟩
        have hv' : v.1 ∈ P ∪ Q₁ := by
          rw [hunion, Finset.mem_erase]
          exact ⟨fun h => hqv.ne' (Subtype.ext h), v.2⟩
        let u₁ : ↥(P ∪ Q₁) := ⟨u.1, hu'⟩
        let v₁ : ↥(P ∪ Q₁) := ⟨v.1, hv'⟩
        have huv₁ : u₁ ≠ v₁ := fun h =>
          huv (Subtype.ext (congrArg (Subtype.val : ↥(P ∪ Q₁) → ℤ × ℤ) h))
        let G' : SimpleGraph ↥(P ∪ Q₁) := {
          Adj := fun a b => T.Adj (ι a) (ι b) ∨ (a = u₁ ∧ b = v₁) ∨ (a = v₁ ∧ b = u₁)
          symm := ⟨fun _ _ h => by
            rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          loopless := ⟨fun _ h => by
            rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
            · exact h.ne rfl
            · exact huv₁ h
            · exact huv₁ h.symm⟩ }
        have hG'_conn : G'.Connected := by
          have hreach_walk : ∀ l, ∀ (x y : ↥(P ∪ Q₁)) (a b : ↥(P ∪ Q))
              (ha : ι x = a) (hb : ι y = b) (w : T.Walk a b),
              w.length = l → G'.Reachable x y := by
            intro l
            induction l using Nat.strong_induction_on with
            | _ l ihl =>
              intro x y a b ha hb w hwl
              cases w with
              | nil =>
                have : x = y := hι_inj (ha.trans hb.symm)
                subst this
                exact SimpleGraph.Reachable.refl _
              | @cons a z b hxz w₁ =>
                by_cases hzq : z = q
                · subst z
                  cases w₁ with
                  | nil => exact absurd hb (hι_ne y)
                  | @cons _ z₂ _ hqz₂ w₂ =>
                    have hz₂ne : z₂ ≠ q := hqz₂.ne'
                    have hz₂mem : z₂.1 ∈ P ∪ Q₁ := by
                      rw [hunion, Finset.mem_erase]
                      exact ⟨fun h => hz₂ne (Subtype.ext h), z₂.2⟩
                    let z₂' : ↥(P ∪ Q₁) := ⟨z₂.1, hz₂mem⟩
                    have hrest : G'.Reachable z₂' y :=
                      ihl w₂.length (by simp [← hwl]) z₂' y z₂ b rfl hb w₂ rfl
                    have hx_in : ι x = u ∨ ι x = v := by
                      have : ι x ∈ T.neighborFinset q :=
                        (T.mem_neighborFinset q _).mpr (ha ▸ hxz).symm
                      rw [hnbr] at this
                      simpa using this
                    have hz₂_in : z₂ = u ∨ z₂ = v := by
                      have : z₂ ∈ T.neighborFinset q := (T.mem_neighborFinset q _).mpr hqz₂
                      rw [hnbr] at this
                      simpa using this
                    rcases hx_in with hxu | hxv <;> rcases hz₂_in with hz₂u | hz₂v
                    · have : x = z₂' := hι_inj (hxu.trans hz₂u.symm)
                      rwa [this]
                    · have h1 : x = u₁ := hι_inj hxu
                      have h2 : z₂' = v₁ := hι_inj hz₂v
                      have hadj : G'.Adj x z₂' := Or.inr (Or.inl ⟨h1, h2⟩)
                      exact hadj.reachable.trans hrest
                    · have h1 : x = v₁ := hι_inj hxv
                      have h2 : z₂' = u₁ := hι_inj hz₂u
                      have hadj : G'.Adj x z₂' := Or.inr (Or.inr ⟨h1, h2⟩)
                      exact hadj.reachable.trans hrest
                    · have : x = z₂' := hι_inj (hxv.trans hz₂v.symm)
                      rwa [this]
                · have hzmem : z.1 ∈ P ∪ Q₁ := by
                    rw [hunion, Finset.mem_erase]
                    exact ⟨fun h => hzq (Subtype.ext h), z.2⟩
                  let z' : ↥(P ∪ Q₁) := ⟨z.1, hzmem⟩
                  have hadj : G'.Adj x z' := Or.inl (show T.Adj (ι x) (ι z') by rw [ha]; exact hxz)
                  exact hadj.reachable.trans
                    (ihl w₁.length (by simp [← hwl]) z' y z b rfl hb w₁ rfl)
          exact ⟨fun x y => by
            obtain ⟨w⟩ := hT.connected (ι x) (ι y)
            exact hreach_walk w.length x y (ι x) (ι y) rfl rfl w rfl⟩
        have hG'_wt : totalWeight G' ≤ totalWeight T := by
          rw [totalWeight_eq_sum (T := G'), totalWeight_eq_sum (T := T)]
          let euv : Sym2 ↥(P ∪ Q₁) := s(u₁, v₁)
          have heuv_mem : euv ∈ G'.edgeFinset := by
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          have hsplitG : ∑ e ∈ G'.edgeFinset, edgeWeight e =
              edgeWeight euv + ∑ e ∈ G'.edgeFinset.erase euv, edgeWeight e :=
            (Finset.add_sum_erase G'.edgeFinset edgeWeight heuv_mem).symm
          have hqu_mem : s(q, u) ∈ T.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hqu
          have hqv_mem : s(q, v) ∈ T.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hqv
          have hne_edges : s(q, v) ≠ s(q, u) := by
            intro h
            simp only [Sym2.eq_iff] at h
            rcases h with ⟨_, hvu⟩ | ⟨hqu_eq, _⟩
            · exact huv hvu.symm
            · exact hqu.ne hqu_eq
          have hqv_mem' : s(q, v) ∈ T.edgeFinset.erase s(q, u) :=
            Finset.mem_erase.mpr ⟨hne_edges, hqv_mem⟩
          have hsplitT : ∑ e ∈ T.edgeFinset, edgeWeight e =
              edgeWeight s(q, u) + (edgeWeight s(q, v) +
                ∑ e ∈ (T.edgeFinset.erase s(q, u)).erase s(q, v), edgeWeight e) := by
            rw [← Finset.add_sum_erase T.edgeFinset edgeWeight hqu_mem,
              ← Finset.add_sum_erase (T.edgeFinset.erase s(q, u)) edgeWeight hqv_mem']
          have htri : edgeWeight euv ≤ edgeWeight s(q, u) + edgeWeight s(q, v) := by
            change chebyshev u.1 v.1 ≤ chebyshev q.1 u.1 + chebyshev q.1 v.1
            have hsym : chebyshev u.1 q.1 = chebyshev q.1 u.1 := by
              simp [chebyshev, abs_sub_comm]
            linarith [chebyshev_triangle u.1 q.1 v.1]
          have hrest : ∑ e ∈ G'.edgeFinset.erase euv, edgeWeight e ≤
              ∑ e ∈ (T.edgeFinset.erase s(q, u)).erase s(q, v), edgeWeight e := by
            have hsum_eq : ∑ e ∈ G'.edgeFinset.erase euv, edgeWeight e =
                ∑ e ∈ (G'.edgeFinset.erase euv).image (Sym2.map ι), edgeWeight e := by
              rw [Finset.sum_image (fun a _ b _ h => Sym2.map.injective hι_inj h)]
              refine Finset.sum_congr rfl fun e _ => ?_
              induction e using Sym2.ind with
              | _ a b => rfl
            rw [hsum_eq]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_)
              (fun e _ _ => edgeWeight_nonneg e)
            obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
            obtain ⟨hne_euv, he'_mem⟩ := Finset.mem_erase.mp he'
            induction e' using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'_mem
              have hadjT : T.Adj (ι a) (ι b) := by
                rcases he'_mem with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact h
                · exact absurd rfl hne_euv
                · exact absurd Sym2.eq_swap hne_euv
              change s(ι a, ι b) ∈ (T.edgeFinset.erase s(q, u)).erase s(q, v)
              rw [Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_edgeFinset,
                SimpleGraph.mem_edgeSet]
              refine ⟨?_, ?_, hadjT⟩
              · intro h
                have : q ∈ s(ι a, ι b) := h ▸ by simp
                simp only [Sym2.mem_iff] at this
                rcases this with h1 | h1 <;> exact hι_ne _ h1.symm
              · intro h
                have : q ∈ s(ι a, ι b) := h ▸ by simp
                simp only [Sym2.mem_iff] at this
                rcases this with h1 | h1 <;> exact hι_ne _ h1.symm
          rw [hsplitG, hsplitT]
          linarith
        obtain ⟨T₁, hle, hT₁⟩ := hG'_conn.exists_isTree_le
        obtain ⟨Q', hQ'd, T', hT', hW', hC'⟩ := ih Q₁.card hcard₁ hdisj₁ hT₁ rfl
        exact ⟨Q', hQ'd, T', hT', hW'.trans ((totalWeight_mono hle).trans hG'_wt), hC'⟩
    · -- No Steiner vertex has degree ≤ 2: apply the degree-sum formula.
      push Not at hlow
      refine ⟨Q, hdisj, T, hT, le_rfl, ?_⟩
      rcases Q.eq_empty_or_nonempty with rfl | hQne
      · simp; omega
      have hnt : Nontrivial ↥(P ∪ Q) :=
        ⟨⟨hP.choose, Finset.mem_union_left _ hP.choose_spec⟩,
         ⟨hQne.choose, Finset.mem_union_right _ hQne.choose_spec⟩,
         fun h => by
           have heq : hP.choose = hQne.choose := congrArg Subtype.val h
           exact Finset.disjoint_left.mp hdisj hP.choose_spec (heq ▸ hQne.choose_spec)⟩
      let SP : Finset ↥(P ∪ Q) := Finset.univ.filter fun v => v.1 ∈ P
      let SQ : Finset ↥(P ∪ Q) := Finset.univ.filter fun v => v.1 ∈ Q
      have hSP_card : SP.card = P.card := by
        refine Finset.card_bij (fun v _ => v.1) (fun v hv => (Finset.mem_filter.mp hv).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun p hp =>
            ⟨⟨p, Finset.mem_union_left _ hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩)
      have hSQ_card : SQ.card = Q.card := by
        refine Finset.card_bij (fun v _ => v.1) (fun v hv => (Finset.mem_filter.mp hv).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun q hq =>
            ⟨⟨q, Finset.mem_union_right _ hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩)
      have hdisjS : Disjoint SP SQ := Finset.disjoint_left.mpr fun v hvP hvQ =>
        Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hvP).2 (Finset.mem_filter.mp hvQ).2
      have hunionS : SP ∪ SQ = Finset.univ := by
        ext v
        simp only [SP, SQ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Finset.mem_union.mp v.2
      have hsumP : P.card ≤ ∑ v ∈ SP, T.degree v := by
        calc P.card = ∑ _ ∈ SP, 1 := by simp [hSP_card]
          _ ≤ ∑ v ∈ SP, T.degree v := Finset.sum_le_sum fun v _ => by
            obtain ⟨w, hw⟩ := hT.connected.preconnected.exists_adj_of_nontrivial v
            exact Finset.card_pos.mpr ⟨w, (T.mem_neighborFinset v w).mpr hw⟩
      have hsumQ : 3 * Q.card ≤ ∑ v ∈ SQ, T.degree v := by
        calc 3 * Q.card = ∑ _ ∈ SQ, 3 := by simp [hSQ_card, mul_comm]
          _ ≤ ∑ v ∈ SQ, T.degree v := Finset.sum_le_sum fun v hv =>
            hlow v (Finset.mem_filter.mp hv).2
      have hhand := T.sum_degrees_eq_twice_card_edges
      have htree := hT.card_edgeFinset
      have hcardV : Fintype.card ↥(P ∪ Q) = P.card + Q.card := by
        rw [Fintype.card_coe, Finset.card_union_of_disjoint hdisj]
      rw [← hunionS, Finset.sum_union hdisjS] at hhand
      rw [Finset.card_union_of_disjoint hdisj]
      omega

private def clamp1 (lo hi z : ℤ) : ℤ := min (max z lo) hi

private theorem clamp_steiner {P V : Finset (ℤ × ℤ)} (hP : P.Nonempty) (hPV : P ⊆ V)
    {T : SimpleGraph ↥V} (hT : T.IsTree) :
    ∃ V' : Finset (ℤ × ℤ), P ⊆ V' ∧ V'.card ≤ V.card ∧
      (∀ v ∈ V', (∃ p ∈ P, p.1 ≤ v.1) ∧ (∃ p ∈ P, v.1 ≤ p.1) ∧
        (∃ p ∈ P, p.2 ≤ v.2) ∧ (∃ p ∈ P, v.2 ≤ p.2)) ∧
      ∃ T' : SimpleGraph ↥V', T'.IsTree ∧ totalWeight T' ≤ totalWeight T := by
  classical
  let xs := P.image Prod.fst
  let ys := P.image Prod.snd
  have hxs : xs.Nonempty := hP.image _
  have hys : ys.Nonempty := hP.image _
  let xmin := xs.min' hxs
  let xmax := xs.max' hxs
  let ymin := ys.min' hys
  let ymax := ys.max' hys
  have hxle : xmin ≤ xmax := Finset.min'_le _ _ (Finset.max'_mem _ hxs)
  have hyle : ymin ≤ ymax := Finset.min'_le _ _ (Finset.max'_mem _ hys)
  let clamp : ℤ × ℤ → ℤ × ℤ := fun p => (clamp1 xmin xmax p.1, clamp1 ymin ymax p.2)
  have hclampP : ∀ p ∈ P, clamp p = p := by
    intro p hp
    have h1 : xmin ≤ p.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
    have h2 : p.1 ≤ xmax := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
    have h3 : ymin ≤ p.2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
    have h4 : p.2 ≤ ymax := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
    ext <;> simp only [clamp, clamp1] <;> omega
  have hclamp_lip : ∀ a b : ℤ × ℤ, chebyshev (clamp a) (clamp b) ≤ chebyshev a b := by
    intro a b
    have h1 (lo hi x y : ℤ) : |clamp1 lo hi x - clamp1 lo hi y| ≤ |x - y| :=
      (abs_min_sub_min_le_max (max x lo) hi (max y lo) hi).trans
        (max_le (abs_max_sub_max_le_abs x y lo) (by simp))
    exact max_le_max (h1 xmin xmax a.1 b.1) (h1 ymin ymax a.2 b.2)
  let V' := V.image clamp
  have hPV' : P ⊆ V' := fun p hp =>
    Finset.mem_image.mpr ⟨p, hPV hp, hclampP p hp⟩
  let φ : ↥V → ↥V' := fun a => ⟨clamp a.1, Finset.mem_image_of_mem clamp a.2⟩
  let G' : SimpleGraph ↥V' := {
    Adj := fun u v => u ≠ v ∧ ∃ a b : ↥V, T.Adj a b ∧ φ a = u ∧ φ b = v
    symm := ⟨fun _ _ ⟨hne, a, b, hab, ha, hb⟩ => ⟨hne.symm, b, a, hab.symm, hb, ha⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hG'_conn : G'.Connected := by
    have : Nonempty ↥V' := ⟨⟨hP.choose, hPV' hP.choose_spec⟩⟩
    have hwalk : ∀ {x y : ↥V}, T.Walk x y → G'.Reachable (φ x) (φ y) := by
      intro x y w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        by_cases heq : φ x = φ y
        · rwa [heq]
        · exact (show G'.Adj (φ x) (φ y) from ⟨heq, x, y, hxy, rfl, rfl⟩).reachable.trans ih
    refine ⟨fun u v => ?_⟩
    obtain ⟨a, ha, hau⟩ := Finset.mem_image.mp u.2
    obtain ⟨b, hb, hbv⟩ := Finset.mem_image.mp v.2
    have hφa : φ ⟨a, ha⟩ = u := Subtype.ext hau
    have hφb : φ ⟨b, hb⟩ = v := Subtype.ext hbv
    obtain ⟨w⟩ := hT.connected ⟨a, ha⟩ ⟨b, hb⟩
    rw [← hφa, ← hφb]
    exact hwalk w
  have hG'_wt : totalWeight G' ≤ totalWeight T := by
    rw [totalWeight_eq_sum, totalWeight_eq_sum]
    have hpre : ∀ e' ∈ G'.edgeFinset, ∃ e ∈ T.edgeFinset, e.map φ = e' := by
      intro e' he'
      induction e' using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
        obtain ⟨_, a, b, hab, ha, hb⟩ := he'
        exact ⟨s(a, b), (SimpleGraph.mem_edgeFinset).mpr hab, by simp [ha, hb]⟩
    choose ψ hψmem hψeq using hpre
    let g : ↥G'.edgeFinset → Sym2 ↥V := fun e' => ψ e'.1 e'.2
    have hginj : Function.Injective g := fun x y h => Subtype.ext <| by
      change ψ x.1 x.2 = ψ y.1 y.2 at h
      rw [← hψeq x.1 x.2, ← hψeq y.1 y.2, h]
    have hstep : ∀ e' : ↥G'.edgeFinset, edgeWeight e'.1 ≤ edgeWeight (g e') := by
      intro e'
      have heq : (g e').map φ = e'.1 := hψeq e'.1 e'.2
      generalize hge : g e' = e at heq ⊢
      induction e using Sym2.ind with
      | _ a b =>
        change s(φ a, φ b) = e'.1 at heq
        rw [← heq]
        exact hclamp_lip a.1 b.1
    calc ∑ e' ∈ G'.edgeFinset, edgeWeight e'
        = ∑ e' ∈ G'.edgeFinset.attach, edgeWeight e'.1 := (Finset.sum_attach _ _).symm
      _ ≤ ∑ e' ∈ G'.edgeFinset.attach, edgeWeight (g e') := Finset.sum_le_sum fun e' _ => hstep e'
      _ = ∑ e ∈ G'.edgeFinset.attach.image g, edgeWeight e :=
          (Finset.sum_image (fun x _ y _ h => hginj h)).symm
      _ ≤ ∑ e ∈ T.edgeFinset, edgeWeight e :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
            obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
            exact hψmem e'.1 e'.2) (fun e _ _ => edgeWeight_nonneg e)
  obtain ⟨T', hle, hT'⟩ := hG'_conn.exists_isTree_le
  obtain ⟨pmin_x, hpmin_x, hxmin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem xs hxs)
  obtain ⟨pmax_x, hpmax_x, hxmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem xs hxs)
  obtain ⟨pmin_y, hpmin_y, hymin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ys hys)
  obtain ⟨pmax_y, hpmax_y, hymax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem ys hys)
  refine ⟨V', hPV', Finset.card_image_le, fun v hv => ?_, T', hT',
    (totalWeight_mono hle).trans hG'_wt⟩
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
  refine ⟨⟨pmin_x, hpmin_x, ?_⟩, ⟨pmax_x, hpmax_x, ?_⟩,
    ⟨pmin_y, hpmin_y, ?_⟩, ⟨pmax_y, hpmax_y, ?_⟩⟩ <;>
    simp only [clamp, clamp1, hxmin_eq, hxmax_eq, hymin_eq, hymax_eq] <;> omega

/-! ### Converting a reduced tree to a short certificate -/

private theorem tree_to_cert {i : RectilinearSteinerTreeInstance}
    (hK : WellFormed i) {V : Finset (ℤ × ℤ)} (hPV : points i ⊆ V)
    {T : SimpleGraph ↥V} (hT : T.IsTree) (hW : totalWeight T ≤ i.2) :
    ∃ c : Cert, Accept i c ∧ (c.1 :: c.2).length = V.card ∧
      (∀ r ∈ c.1 :: c.2, r.1 < V.card ∧ r.2.2.1 < V.card ∧ r.2.2.2 ≤ i.2 ∧
        ∃ v ∈ V, r.2.1 = encodePt v) := by
  classical
  let root : ↥V := hT.connected.nonempty.some
  let le : ↥V → ↥V → Bool := fun u v => decide (T.dist root u ≤ T.dist root v)
  let vs : List ↥V := (Finset.univ : Finset ↥V).toList.mergeSort le
  have hperm : vs.Perm (Finset.univ : Finset ↥V).toList := List.mergeSort_perm _ _
  have hnd : vs.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hvs_inj : ∀ {a b : ℕ} (ha : a < vs.length) (hb : b < vs.length),
      vs[a] = vs[b] → a = b := fun {a b} ha hb heq =>
    congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq)
  have hmem : ∀ v : ↥V, v ∈ vs := fun v =>
    hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ v))
  have hlen : vs.length = V.card := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ, Fintype.card_coe]
  have hm : 0 < vs.length := by
    rw [hlen]
    exact Finset.card_pos.mpr ⟨root.1, root.2⟩
  have hpw : vs.Pairwise (fun u v => T.dist root u ≤ T.dist root v) := by
    have h1 := List.pairwise_mergeSort (le := le)
      (by intro a b c hab hbc; simp only [le, decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega)
      (Finset.univ : Finset ↥V).toList
    exact h1.imp fun h => of_decide_eq_true h
  have hlt_idx : ∀ {a b : ℕ} (ha : a < vs.length) (hb : b < vs.length),
      T.dist root vs[a] < T.dist root vs[b] → a < b := by
    intro a b ha hb hdist
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact lt_irrefl _ hdist
    · have hle := List.pairwise_iff_getElem.mp hpw b a hb ha hlt
      omega
  have hvs0 : vs[0] = root := by
    obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp (hmem root)
    have hd : T.dist root vs[0] = 0 := by
      cases k with
      | zero => rw [hkr]; exact SimpleGraph.dist_self
      | succ k' =>
        have hle := List.pairwise_iff_getElem.mp hpw 0 (k' + 1) hm hk (Nat.succ_pos _)
        rw [hkr, SimpleGraph.dist_self] at hle
        omega
    exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd).resolve_right
      (not_not.mpr (hT.connected root vs[0]))).symm
  have hpar_ex : ∀ (j : ℕ) (hj : j < vs.length), 0 < j →
      ∃ p, ∃ hp : p < j, T.Adj vs[j] (vs[p]'(hp.trans hj)) := by
    intro j hj hj0
    have hne : vs[j] ≠ root := by
      rw [← hvs0]
      intro h
      have := hvs_inj hj hm h
      omega
    obtain ⟨u, hadj, hdist⟩ := SimpleGraph.exists_parent hT.connected hne
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp (hmem u)
    exact ⟨p, hlt_idx hp hj (by omega), hadj⟩
  let par : ℕ → ℕ := fun j =>
    if h : j < vs.length ∧ 0 < j then (hpar_ex j h.1 h.2).choose else 0
  have hpar_lt : ∀ j (hj : j < vs.length), 0 < j → par j < j := by
    intro j hj hj0
    simp only [par, dite_eq_left (And.intro hj hj0)]
    exact (hpar_ex j hj hj0).choose_spec.choose
  have hpar_adj : ∀ j (hj : j < vs.length) (hj0 : 0 < j),
      T.Adj vs[j] (vs[par j]'((hpar_lt j hj hj0).trans hj)) := by
    intro j hj hj0
    simp only [par, dite_eq_left (And.intro hj hj0)]
    exact (hpar_ex j hj hj0).choose_spec.choose_spec
  let wEdge : ℕ → ℕ := fun j =>
    if h : j < vs.length ∧ 0 < j then
      (chebyshev (vs[j]'h.1).1 (vs[par j]'((hpar_lt j h.1 h.2).trans h.1)).1).toNat
    else 0
  have hwEdge_cast : ∀ j (hj : j < vs.length) (hj0 : 0 < j),
      (wEdge j : ℤ) = chebyshev vs[j].1 (vs[par j]'((hpar_lt j hj hj0).trans hj)).1 := by
    intro j hj hj0
    simp only [wEdge, dite_eq_left (And.intro hj hj0)]
    exact Int.toNat_of_nonneg (le_max_of_le_left (abs_nonneg _))
  -- Total of `wEdge j` over `1 ≤ j < vs.length` equals `totalWeight T`.
  have hsum_total : ∑ j ∈ Finset.Ico 1 vs.length, (wEdge j : ℤ) = totalWeight T := by
    rw [totalWeight_eq_sum]
    let eOf : ∀ j ∈ Finset.Ico 1 vs.length, Sym2 ↥V := fun j hj =>
      s(vs[j]'(Finset.mem_Ico.mp hj).2,
        vs[par j]'((hpar_lt j (Finset.mem_Ico.mp hj).2 (Finset.mem_Ico.mp hj).1).trans
          (Finset.mem_Ico.mp hj).2))
    have heOf_mem : ∀ j (hj : j ∈ Finset.Ico 1 vs.length), eOf j hj ∈ T.edgeFinset := fun j hj => by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact hpar_adj j (Finset.mem_Ico.mp hj).2 (Finset.mem_Ico.mp hj).1
    have heOf_inj : ∀ a (ha : a ∈ Finset.Ico 1 vs.length) b (hb : b ∈ Finset.Ico 1 vs.length),
        eOf a ha = eOf b hb → a = b := by
      intro a ha b hb heq
      have ha1 := (Finset.mem_Ico.mp ha).1
      have ha2 := (Finset.mem_Ico.mp ha).2
      have hb1 := (Finset.mem_Ico.mp hb).1
      have hb2 := (Finset.mem_Ico.mp hb).2
      have hpa := hpar_lt a ha2 ha1
      have hpb := hpar_lt b hb2 hb1
      simp only [eOf, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hvs_inj ha2 hb2 h1
      · have e1 := hvs_inj ha2 (hpb.trans hb2) h1
        have e2 := hvs_inj (hpa.trans ha2) hb2 h2
        omega
    let E' := (Finset.Ico 1 vs.length).attach.image fun j => eOf j.1 j.2
    have hE'sub : E' ⊆ T.edgeFinset := fun e he => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      exact heOf_mem j.1 j.2
    have hE'card : E'.card = T.edgeFinset.card := by
      rw [Finset.card_image_of_injective _ (fun x y h => Subtype.ext (heOf_inj x.1 x.2 y.1 y.2 h)),
        Finset.card_attach, Nat.card_Ico]
      have := hT.card_edgeFinset
      rw [Fintype.card_coe, ← hlen] at this
      omega
    have hE'eq : E' = T.edgeFinset := Finset.eq_of_subset_of_card_le hE'sub hE'card.ge
    rw [← hE'eq, Finset.sum_image (fun x _ y _ h => Subtype.ext (heOf_inj x.1 x.2 y.1 y.2 h)),
      ← Finset.sum_attach (Finset.Ico 1 vs.length)]
    refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => ?_
    exact hwEdge_cast j (Finset.mem_Ico.mp hj).2 (Finset.mem_Ico.mp hj).1
  let runSum : ℕ → ℕ := fun k => ∑ j ∈ Finset.Ico 1 (k + 1), wEdge j
  have hrun_zero : runSum 0 = 0 := by simp [runSum]
  have hrun_succ : ∀ k, runSum (k + 1) = runSum k + wEdge (k + 1) := fun k => by
    unfold runSum
    rw [show Finset.Ico 1 (k + 1 + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    omega
  have hrun_le : ∀ k < vs.length, runSum k ≤ i.2 := by
    intro k hk
    have hsub : Finset.Ico 1 (k + 1) ⊆ Finset.Ico 1 vs.length :=
      Finset.Ico_subset_Ico_right (by omega)
    have h1 : (runSum k : ℤ) ≤ totalWeight T := by
      rw [← hsum_total]
      push_cast [runSum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Int.natCast_nonneg _
    exact Int.ofNat_le.mp (h1.trans hW)
  let mkRec : ℕ → Rec := fun j =>
    if hj : j < vs.length then (j, encodePt vs[j].1, par j, runSum j) else sentinelRec
  let L : List Rec := (List.range vs.length).map mkRec
  have hLlen : L.length = vs.length := by simp [L]
  have hLget : ∀ j (hj : j < vs.length),
      L[j]'(by omega) = (j, encodePt vs[j].1, par j, runSum j) := by
    intro j hj
    simp [L, mkRec, hj]
  have hLne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  cases hL : L with
  | nil => exact absurd hL hLne
  | cons r0 tail =>
    have hr0_eq : r0 = (0, encodePt vs[0].1, par 0, runSum 0) := by
      have := hLget 0 hm
      simpa [hL] using this
    have htail_mem : ∀ r ∈ tail, ∃ j, ∃ (_ : j < vs.length), 0 < j ∧
        r = (j, encodePt vs[j].1, par j, runSum j) := by
      intro r hr
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
      have hk1 : k + 1 < vs.length := by
        have : (r0 :: tail).length = vs.length := hL ▸ hLlen
        simp only [List.length_cons] at this
        omega
      refine ⟨k + 1, hk1, Nat.succ_pos _, ?_⟩
      have := hLget (k + 1) hk1
      simpa [hL] using this
    refine ⟨(r0, tail), ⟨hK, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp [hr0_eq]
    · simp [hr0_eq, hrun_zero]
    · intro r hr
      obtain ⟨j, _, hj0, rfl⟩ := htail_mem r hr
      omega
    · intro r hr r' hr'
      rw [← hL] at hr hr'
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hr
      obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hr'
      rw [hLget a (by omega), hLget b (by omega)]
      by_cases hab : a = b
      · exact Or.inl hab
      · right
        rw [pt_encodePt, pt_encodePt]
        intro heq
        exact hab (hvs_inj (by omega) (by omega) (Subtype.ext heq))
    · intro p hp
      have hpV : pt p ∈ V :=
        hPV (by simp only [points, List.mem_toFinset, List.mem_map]; exact ⟨p, hp, rfl⟩)
      obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp (hmem ⟨pt p, hpV⟩)
      refine ⟨L[j]'(by omega), ?_, ?_⟩
      · rw [← hL]
        exact List.getElem_mem (by omega)
      · rw [hLget j hj, pt_encodePt]
        exact (congrArg Subtype.val hjp).symm
    · intro pair hpair
      rw [← hL] at hpair
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hpair
      have hkm : k < vs.length := by
        have hlenR : (tail ++ [sentinelRec]).length = vs.length := by
          have : (r0 :: tail).length = vs.length := hL ▸ hLlen
          simp only [List.length_cons] at this
          simp [this]
        simp only [List.length_zip, hLlen, hlenR, min_self] at hk
        exact hk
      rw [List.getElem_zip] at heq
      rw [← heq]
      by_cases hlast : k + 1 < vs.length
      · have htk : k < tail.length := by
          have : (r0 :: tail).length = vs.length := hL ▸ hLlen
          simp only [List.length_cons] at this
          omega
        have hR : (tail ++ [sentinelRec])[k]'(by simp; omega) = L[k + 1]'(by omega) := by
          rw [List.getElem_append_left htk]
          have : L[k + 1]'(by omega) = tail[k]'htk := by simp [hL]
          exact this.symm
        rw [hR, hLget k hkm, hLget (k + 1) hlast]
        have hpl := hpar_lt (k + 1) hlast (Nat.succ_pos _)
        have hlookup : (r0 :: tail)[par (k + 1)]? = some (L[par (k + 1)]'(by omega)) := by
          rw [← hL, List.getElem?_eq_getElem (by omega)]
        simp only [stepSpec, Nat.add_one_ne_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          hpl, true_and, hlookup]
        rw [hLget (par (k + 1)) (hpl.trans hlast), pt_encodePt, pt_encodePt,
          hrun_succ k, Int.natCast_add, hwEdge_cast (k + 1) hlast (Nat.succ_pos _)]
      · have hkeq : k = tail.length := by
          have : (r0 :: tail).length = vs.length := hL ▸ hLlen
          simp only [List.length_cons] at this
          omega
        have hR : (tail ++ [sentinelRec])[k]'(by simp; omega) = sentinelRec := by
          simp [hkeq]
        rw [hR, hLget k hkm]
        simpa [stepSpec, sentinelRec] using hrun_le k hkm
    · rw [← hL, hLlen, hlen]
    · intro r hr
      rw [← hL] at hr
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
      rw [hLget j (by omega)]
      refine ⟨by omega, ?_, hrun_le j (by omega), vs[j]'(by omega), (vs[j]'(by omega)).2, rfl⟩
      by_cases hj0 : 0 < j
      · exact (hpar_lt j (by omega) hj0).trans (by omega)
      · have : j = 0 := by omega
        subst this
        have hpar0 : par 0 = 0 := by simp [par]
        change par 0 < V.card
        rw [hpar0, ← hlen]
        exact hm

/-! ### Bounding the certificate size -/

private theorem nat_size_of_decode {s : Bits} {m : ℕ} (h : bitDecode s = some m) :
    m.size ≤ s.length + 1 := by
  change some (decodeNat s) = some m at h
  rw [← Option.some.inj h, ← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le s

private theorem pt_coords_size_le {x : Bits} {i : RectilinearSteinerTreeInstance}
    (hx : bitDecode x = some i) {p : Pt} (hp : p ∈ i.1) :
    p.1.1.size ≤ x.length + 1 ∧ p.1.2.size ≤ x.length + 1 ∧
      p.2.1.size ≤ x.length + 1 ∧ p.2.2.size ≤ x.length + 1 := by
  have hps := (decode_pair_fields hx).1
  have hlenF : (firstFrame x).length ≤ x.length := by have := length_frames x; omega
  have hsingle (f : Pt → ℕ) (hf : ∀ w q, bitDecode w = some q → f q ≤ w.length + 1) :
      f p ≤ x.length + 1 := by
    have hsum := sum_le_of_decode (fun q => f q - 1)
      (fun w q hq => Nat.sub_le_iff_le_add.mpr (hf w q hq)) hps
    have hmem := List.le_sum_of_mem (List.mem_map_of_mem (f := fun q => f q - 1) hp)
    omega
  refine ⟨hsingle (fun q => q.1.1.size) ?_, hsingle (fun q => q.1.2.size) ?_,
    hsingle (fun q => q.2.1.size) ?_, hsingle (fun q => q.2.2.size) ?_⟩
  · intro w ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hq
    have h1 := nat_size_of_decode (decode_pair_fields (decode_pair_fields hq).1).1
    have := length_frames w; have := length_frames (firstFrame w); dsimp only; omega
  · intro w ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hq
    have h1 := nat_size_of_decode (decode_pair_fields (decode_pair_fields hq).1).2
    have := length_frames w; have := length_frames (firstFrame w); dsimp only; omega
  · intro w ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hq
    have h1 := nat_size_of_decode (decode_pair_fields (decode_pair_fields hq).2).1
    have := length_frames w; have := length_frames (afterFrame w); dsimp only; omega
  · intro w ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hq
    have h1 := nat_size_of_decode (decode_pair_fields (decode_pair_fields hq).2).2
    have := length_frames w; have := length_frames (afterFrame w); dsimp only; omega

private theorem encode_rec_length_le {r : Rec} {M : ℕ}
    (h1 : r.1.size ≤ 2 * M) (h2 : r.2.2.1.size ≤ 2 * M) (h3 : r.2.2.2.size ≤ M)
    (hx1 : r.2.1.1.1.size ≤ M) (hx2 : r.2.1.1.2.size ≤ M)
    (hy1 : r.2.1.2.1.size ≤ M) (hy2 : r.2.1.2.2.size ≤ M) :
    (bitEncode r).length ≤ 27 * M + 11 := by
  change (delimit (bitEncode r.1) ++
    (delimit (delimit (delimit (bitEncode r.2.1.1.1) ++ bitEncode r.2.1.1.2) ++
      (delimit (bitEncode r.2.1.2.1) ++ bitEncode r.2.1.2.2)) ++
    (delimit (bitEncode r.2.2.1) ++ bitEncode r.2.2.2))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem accept_complete {x : Bits} {i : RectilinearSteinerTreeInstance}
    (hx : bitDecode x = some i) (hK : WellFormed i) (hf : LInfinitySteinerTreeFeasible i) :
    ∃ c : Cert, Accept i c ∧ (bitEncode c).length ≤ 250 * (x.length + 1) ^ 2 := by
  classical
  let M := x.length + 1
  have hKsize : i.2.size ≤ M := by
    have h1 := nat_size_of_decode (decode_pair_fields hx).2
    have := length_frames x
    omega
  have hlenP : (points i).card ≤ x.length :=
    (List.toFinset_card_le _).trans (by rw [List.length_map]; exact decoded_fst_list_length_le hx)
  -- Helper to bound `bitEncode c` from bounds on records.
  have finish : ∀ (V : Finset (ℤ × ℤ)), points i ⊆ V → V.card ≤ 2 * M →
      (∀ v ∈ V, v.1.toNat.size ≤ M ∧ (-v.1).toNat.size ≤ M ∧
        v.2.toNat.size ≤ M ∧ (-v.2).toNat.size ≤ M) →
      (∃ T : SimpleGraph ↥V, T.IsTree ∧ totalWeight T ≤ i.2) →
      ∃ c : Cert, Accept i c ∧ (bitEncode c).length ≤ 250 * M ^ 2 := by
    intro V hPV hVcard hVsize ⟨T, hT, hW⟩
    obtain ⟨c, hacc, hclen, hcrec⟩ := tree_to_cert hK hPV hT hW
    have hrec_len : ∀ r ∈ c.1 :: c.2, (bitEncode r).length ≤ 27 * M + 11 := by
      intro r hr
      obtain ⟨h1, h2, h3, v, hv, hvEq⟩ := hcrec r hr
      have h1' : r.1.size ≤ 2 * M :=
        Nat.size_le.mpr ((h1.trans_le hVcard).trans Nat.lt_two_pow_self)
      have h2' : r.2.2.1.size ≤ 2 * M :=
        Nat.size_le.mpr ((h2.trans_le hVcard).trans Nat.lt_two_pow_self)
      have h3' : r.2.2.2.size ≤ M := (Nat.size_le_size h3).trans hKsize
      obtain ⟨hx1, hx2, hy1, hy2⟩ := hVsize v hv
      exact encode_rec_length_le h1' h2' h3'
        (by rw [hvEq]; exact hx1) (by rw [hvEq]; exact hx2)
        (by rw [hvEq]; exact hy1) (by rw [hvEq]; exact hy2)
    have htail_len : (bitEncode c.2).length ≤ c.2.length * (2 * (27 * M + 11) + 1) := by
      have hmem : ∀ r ∈ c.2, (bitEncode r).length ≤ 27 * M + 11 :=
        fun r hr => hrec_len r (List.mem_cons_of_mem _ hr)
      generalize c.2 = l at hmem ⊢
      induction l with
      | nil => simp; rfl
      | cons a l ih =>
        have ha := hmem a List.mem_cons_self
        have hl := ih fun b hb => hmem b (List.mem_cons_of_mem _ hb)
        change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
        simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
    have hr0_len := hrec_len c.1 List.mem_cons_self
    have hc2_len : c.2.length ≤ 2 * M := by
      simp only [List.length_cons] at hclen
      omega
    refine ⟨c, hacc, ?_⟩
    change (delimit (bitEncode c.1) ++ bitEncode c.2).length ≤ 250 * M ^ 2
    simp only [List.length_append, length_delimit]
    have h1 : c.2.length * (2 * (27 * M + 11) + 1) ≤ (2 * M) * (2 * (27 * M + 11) + 1) :=
      Nat.mul_le_mul_right _ hc2_len
    have hM : 1 ≤ M := by omega
    nlinarith
  rcases (points i).eq_empty_or_nonempty with hPemp | hPne
  · -- Empty terminal set: use the single vertex `(0, 0)`.
    refine finish {(0, 0)} (by simp [hPemp]) (by simp [M]; omega) (by simp [M]) ?_
    refine ⟨⊥, SimpleGraph.IsTree.of_subsingleton, ?_⟩
    simp [totalWeight]
  · -- Nonempty terminal set: prune degree ≤ 2 Steiner points, then clamp to the bounding box.
    obtain ⟨Q, T, hT, hW⟩ := hf
    let Q₀ := Q \ points i
    have hdisj₀ : Disjoint (points i) Q₀ := Finset.disjoint_sdiff
    have hunion₀ : points i ∪ Q₀ = points i ∪ Q := Finset.union_sdiff_self_eq_union
    let castV : ↥(points i ∪ Q₀) ≃ ↥(points i ∪ Q) :=
      Equiv.subtypeEquivRight fun z => by rw [hunion₀]
    let T₀ : SimpleGraph ↥(points i ∪ Q₀) := T.comap castV
    have hT₀ : T₀.IsTree := (SimpleGraph.Iso.isTree_iff ⟨castV, fun {_ _} => Iff.rfl⟩).mpr hT
    have hW₀ : totalWeight T₀ ≤ totalWeight T := by
      rw [totalWeight_eq_sum, totalWeight_eq_sum]
      refine le_of_eq <| Finset.sum_bij
        (fun e _ => e.map castV)
        (fun e he => by
          induction e using Sym2.ind with
          | _ a b => simpa [T₀] using he)
        (fun a _ b _ h => Sym2.map.injective castV.injective h)
        (fun e he => by
          induction e using Sym2.ind with
          | _ a b =>
            refine ⟨s(castV.symm a, castV.symm b), ?_, by simp⟩
            simpa [T₀] using he)
        (fun e _ => by
          induction e using Sym2.ind with
          | _ a b => rfl)
    obtain ⟨Q₁, _, T₁, hT₁, hW₁, hC₁⟩ := prune_steiner hPne hdisj₀ hT₀
    obtain ⟨V', hPV', hV'card, hV'box, T', hT', hW'⟩ :=
      clamp_steiner hPne Finset.subset_union_left hT₁
    refine finish V' hPV' (hV'card.trans (hC₁.trans (by omega))) (fun v hv => ?_)
      ⟨T', hT', hW'.trans (hW₁.trans (hW₀.trans hW))⟩
    obtain ⟨⟨p₁, hp₁, h1⟩, ⟨p₂, hp₂, h2⟩, ⟨p₃, hp₃, h3⟩, ⟨p₄, hp₄, h4⟩⟩ := hV'box v hv
    have coord_in : ∀ p ∈ points i, ∃ q ∈ i.1, pt q = p := fun p hp => by
      simp only [points, List.mem_toFinset, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨q, hq, rfl⟩
    obtain ⟨q₁, hq₁, hq₁e⟩ := coord_in p₁ hp₁
    obtain ⟨q₂, hq₂, hq₂e⟩ := coord_in p₂ hp₂
    obtain ⟨q₃, hq₃, hq₃e⟩ := coord_in p₃ hp₃
    obtain ⟨q₄, hq₄, hq₄e⟩ := coord_in p₄ hp₄
    have s1 := pt_coords_size_le hx hq₁
    have s2 := pt_coords_size_le hx hq₂
    have s3 := pt_coords_size_le hx hq₃
    have s4 := pt_coords_size_le hx hq₄
    rw [← hq₁e] at h1; rw [← hq₂e] at h2; rw [← hq₃e] at h3; rw [← hq₄e] at h4
    simp only [pt, toInt] at h1 h2 h3 h4
    refine ⟨(Nat.size_le_size (by omega : v.1.toNat ≤ q₂.1.1)).trans s2.1,
            (Nat.size_le_size (by omega : (-v.1).toNat ≤ q₁.1.2)).trans s1.2.1,
            (Nat.size_le_size (by omega : v.2.toNat ≤ q₄.2.1)).trans s4.2.2.1,
            (Nat.size_le_size (by omega : (-v.2).toNat ≤ q₃.2.2)).trans s3.2.2.2⟩

/-! ### Raw framed verifier and polynomial-time proof -/

private def addRaw (a b : Bits) : Bits := encodeNat (decodeNat a + decodeNat b)

private def rIdx (r : Bits) : Bits := firstFrame r
private def rPt (r : Bits) : Bits := firstFrame (afterFrame r)
private def rPar (r : Bits) : Bits := firstFrame (afterFrame (afterFrame r))
private def rSum (r : Bits) : Bits := afterFrame (afterFrame (afterFrame r))

private def ptEqRaw (p q : Bits) : Bool :=
  let px := firstFrame p
  let py := afterFrame p
  let qx := firstFrame q
  let qy := afterFrame q
  decide (decodeNat (addRaw (firstFrame px) (afterFrame qx)) =
      decodeNat (addRaw (firstFrame qx) (afterFrame px))) &&
  decide (decodeNat (addRaw (firstFrame py) (afterFrame qy)) =
      decodeNat (addRaw (firstFrame qy) (afterFrame py)))

private def coordDiffLeRaw (sPrev sCurr u v : Bits) : Bool :=
  !decide (decodeNat (addRaw (addRaw sCurr (afterFrame u)) (firstFrame v)) <
    decodeNat (addRaw (addRaw sPrev (firstFrame u)) (afterFrame v)))

private def stepLeRaw (sPrev sCurr p q : Bits) : Bool :=
  coordDiffLeRaw sPrev sCurr (firstFrame p) (firstFrame q) &&
  coordDiffLeRaw sPrev sCurr (firstFrame q) (firstFrame p) &&
  coordDiffLeRaw sPrev sCurr (afterFrame p) (afterFrame q) &&
  coordDiffLeRaw sPrev sCurr (afterFrame q) (afterFrame p)

private def distPair (r r' : Bits) : Bool :=
  decide (decodeNat (rIdx r) = decodeNat (rIdx r')) || !ptEqRaw (rPt r) (rPt r')

private def distRow (w r : Bits) : Bool := allF distPair r w

private def coverRow (w p : Bits) : Bool := anyF (fun p' r => ptEqRaw p' (rPt r)) p w

private def stepRaw (c a b : Bits) : Bool :=
  if (rIdx b).isEmpty then
    !decide (decodeNat (firstFrame c) < decodeNat (rSum a))
  else
    decide (decodeNat (rIdx b) = decodeNat (addRaw (rIdx a) [true])) &&
    decide (decodeNat (rPar b) < decodeNat (rIdx b)) &&
    frameLt (rPar b) (afterFrame c) &&
    stepLeRaw (rSum a) (rSum b) (rPt b) (rPt (frameAt (rPar b) (afterFrame c)))

private def sentinelBits : Bits := bitEncode sentinelRec

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := RectilinearSteinerTreeInstance) x).isSome &&
    (bitDecode (α := Cert) w).isSome &&
    !(afterFrame x).isEmpty &&
    (rIdx (firstFrame w)).isEmpty &&
    (rSum (firstFrame w)).isEmpty &&
    allF (fun _ r => !(rIdx r).isEmpty) [] (afterFrame w) &&
    allF distRow w w &&
    allF coverRow w (firstFrame x) &&
    all2 stepRaw (delimit (afterFrame x) ++ w) w (afterFrame w ++ delimit sentinelBits)

private theorem polyPtEq {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => ptEqRaw (p s) (q s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have px := hp.comp f; have py := hp.comp g
  have qx := hq.comp f; have qy := hq.comp g
  exact combine Bool.and
    (polyNatEq (polyEncodeAdd (px.comp f) (qx.comp g)) (polyEncodeAdd (qx.comp f) (px.comp g)))
    (polyNatEq (polyEncodeAdd (py.comp f) (qy.comp g)) (polyEncodeAdd (qy.comp f) (py.comp g)))

private theorem polyCoordDiffLe {sPrev sCurr u v : Bits → Bits}
    (hPrev : IsPolyTime sPrev) (hCurr : IsPolyTime sCurr)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => coordDiffLeRaw (sPrev s) (sCurr s) (u s) (v s) :=
  polyNotB (polyNatLt
    (polyEncodeAdd (polyEncodeAdd hCurr (hu.comp polyAfterFrame)) (hv.comp polyFirstFrame))
    (polyEncodeAdd (polyEncodeAdd hPrev (hu.comp polyFirstFrame)) (hv.comp polyAfterFrame)))

private theorem polyStepLe {sPrev sCurr p q : Bits → Bits}
    (hPrev : IsPolyTime sPrev) (hCurr : IsPolyTime sCurr)
    (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => stepLeRaw (sPrev s) (sCurr s) (p s) (q s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (polyCoordDiffLe hPrev hCurr (hp.comp f) (hq.comp f))
        (polyCoordDiffLe hPrev hCurr (hq.comp f) (hp.comp f)))
      (polyCoordDiffLe hPrev hCurr (hp.comp g) (hq.comp g)))
    (polyCoordDiffLe hPrev hCurr (hq.comp g) (hp.comp g))

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := f.comp hu
  have hw := g.comp hu
  have hPt : PolyDecodable Pt :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hInst : PolyDecodable RectilinearSteinerTreeInstance :=
    polyDecodable_prod (polyDecodable_list hPt) polyDecodable_nat
  have hRec : PolyDecodable Rec :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hPt (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hCert : PolyDecodable Cert := polyDecodable_prod hRec (polyDecodable_list hRec)
  have hDistPair : IsPolyTime fun s => distPair (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (f.comp f) (g.comp f))
      (polyNotB (polyPtEq ((f.comp g).comp f) ((g.comp g).comp f)))
  have hDistRow : IsPolyTime fun s => distRow (firstFrame s) (afterFrame s) :=
    polyAllF hDistPair g f
  have hCoverPred : IsPolyTime fun s => ptEqRaw (firstFrame s) (rPt (afterFrame s)) :=
    polyPtEq f ((g.comp g).comp f)
  have hCoverRow : IsPolyTime fun s => coverRow (firstFrame s) (afterFrame s) :=
    polyAnyF hCoverPred g f
  have hStepRaw : IsPolyTime fun s =>
      stepRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have c := f
    have a := g.comp f
    have b := g.comp g
    have haIdx := a.comp f
    have haSum := ((a.comp g).comp g).comp g
    have hbIdx := b.comp f
    have hbPt := (b.comp g).comp f
    have hbPar := ((b.comp g).comp g).comp f
    have hbSum := ((b.comp g).comp g).comp g
    have hparRec := polyFrameAt hbPar (c.comp g)
    have hparPt := (hparRec.comp g).comp f
    exact polyIteB (hbIdx.comp polyIsEmpty)
      (polyNotB (polyNatLt (c.comp f) haSum))
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (polyNatEq hbIdx (polyEncodeAdd haIdx (polyConst [true])))
            (polyNatLt hbPar hbIdx))
          (polyFrameLt hbPar (c.comp g)))
        (polyStepLe haSum hbSum hbPt hparPt))
  have h1 := combine Bool.and (hInst _ hx) (hCert _ hw)
  have h2 := combine Bool.and (combine Bool.and h1 (polyNotB ((hx.comp g).comp polyIsEmpty)))
    (((hw.comp f).comp f).comp polyIsEmpty)
  have h3 := combine Bool.and (combine Bool.and h2
    (((((hw.comp f).comp g).comp g).comp g).comp polyIsEmpty))
    (polyAllF (P := fun _ r => !(rIdx r).isEmpty) (polyNotB ((g.comp f).comp polyIsEmpty))
      (polyConst []) (hw.comp g))
  have h4 := combine Bool.and (combine Bool.and h3 (polyAllF hDistRow hw hw))
    (polyAllF hCoverRow hw (hx.comp f))
  have h5 := combine Bool.and h4
    (polyAll2 hStepRaw (polyPack (hx.comp g) hw) hw
      (polyAppend (hw.comp g) (polyConst (delimit sentinelBits))))
  refine polyFromRaw h5 fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, rIdx, rSum]

/-! ### Relating the raw verifier to `Accept` -/

private theorem ptEqRaw_decode {p q : Bits} {a b : Pt}
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    ptEqRaw p q = decide (pt a = pt b) := by
  obtain ⟨hpx, hpy⟩ := decode_pair_fields hp
  obtain ⟨hqx, hqy⟩ := decode_pair_fields hq
  obtain ⟨hpx1, hpx2⟩ := decode_pair_fields hpx
  obtain ⟨hpy1, hpy2⟩ := decode_pair_fields hpy
  obtain ⟨hqx1, hqx2⟩ := decode_pair_fields hqx
  obtain ⟨hqy1, hqy2⟩ := decode_pair_fields hqy
  change some (decodeNat _) = some a.1.1 at hpx1
  change some (decodeNat _) = some a.1.2 at hpx2
  change some (decodeNat _) = some a.2.1 at hpy1
  change some (decodeNat _) = some a.2.2 at hpy2
  change some (decodeNat _) = some b.1.1 at hqx1
  change some (decodeNat _) = some b.1.2 at hqx2
  change some (decodeNat _) = some b.2.1 at hqy1
  change some (decodeNat _) = some b.2.2 at hqy2
  simp only [ptEqRaw, addRaw, decode_encodeNat, Option.some.inj hpx1, Option.some.inj hpx2,
    Option.some.inj hpy1, Option.some.inj hpy2, Option.some.inj hqx1, Option.some.inj hqx2,
    Option.some.inj hqy1, Option.some.inj hqy2]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, pt, Prod.ext_iff, toInt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

private theorem stepLeRaw_decode {sp sc p q : Bits} {sPrev sCurr : ℕ} {a b : Pt}
    (hsp : bitDecode sp = some sPrev) (hsc : bitDecode sc = some sCurr)
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    stepLeRaw sp sc p q = decide ((sPrev : ℤ) + chebyshev (pt a) (pt b) ≤ sCurr) := by
  obtain ⟨hpx, hpy⟩ := decode_pair_fields hp
  obtain ⟨hqx, hqy⟩ := decode_pair_fields hq
  obtain ⟨hpx1, hpx2⟩ := decode_pair_fields hpx
  obtain ⟨hpy1, hpy2⟩ := decode_pair_fields hpy
  obtain ⟨hqx1, hqx2⟩ := decode_pair_fields hqx
  obtain ⟨hqy1, hqy2⟩ := decode_pair_fields hqy
  change some (decodeNat _) = some sPrev at hsp
  change some (decodeNat _) = some sCurr at hsc
  change some (decodeNat _) = some a.1.1 at hpx1
  change some (decodeNat _) = some a.1.2 at hpx2
  change some (decodeNat _) = some a.2.1 at hpy1
  change some (decodeNat _) = some a.2.2 at hpy2
  change some (decodeNat _) = some b.1.1 at hqx1
  change some (decodeNat _) = some b.1.2 at hqx2
  change some (decodeNat _) = some b.2.1 at hqy1
  change some (decodeNat _) = some b.2.2 at hqy2
  simp only [stepLeRaw, coordDiffLeRaw, addRaw, decode_encodeNat,
    Option.some.inj hsp, Option.some.inj hsc, Option.some.inj hpx1, Option.some.inj hpx2,
    Option.some.inj hpy1, Option.some.inj hpy2, Option.some.inj hqx1, Option.some.inj hqx2,
    Option.some.inj hqy1, Option.some.inj hqy2]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, chebyshev, pt, toInt]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hx : |(a.1.1 : ℤ) - a.1.2 - ((b.1.1 : ℤ) - b.1.2)| ≤ (sCurr : ℤ) - sPrev :=
      abs_le.mpr ⟨by omega, by omega⟩
    have hy : |(a.2.1 : ℤ) - a.2.2 - ((b.2.1 : ℤ) - b.2.2)| ≤ (sCurr : ℤ) - sPrev :=
      abs_le.mpr ⟨by omega, by omega⟩
    have hmax := max_le hx hy
    linarith
  · intro h
    have hx : |(a.1.1 : ℤ) - a.1.2 - ((b.1.1 : ℤ) - b.1.2)| ≤ (sCurr : ℤ) - sPrev := by
      linarith [le_max_left |(a.1.1 : ℤ) - a.1.2 - ((b.1.1 : ℤ) - b.1.2)|
        |(a.2.1 : ℤ) - a.2.2 - ((b.2.1 : ℤ) - b.2.2)|]
    have hy : |(a.2.1 : ℤ) - a.2.2 - ((b.2.1 : ℤ) - b.2.2)| ≤ (sCurr : ℤ) - sPrev := by
      linarith [le_max_right |(a.1.1 : ℤ) - a.1.2 - ((b.1.1 : ℤ) - b.1.2)|
        |(a.2.1 : ℤ) - a.2.2 - ((b.2.1 : ℤ) - b.2.2)|]
    have ⟨h1, h2⟩ := abs_le.mp hx
    have ⟨h3, h4⟩ := abs_le.mp hy
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩

private theorem decode_tail_snoc {t : Bits} {tail : List Rec}
    (ht : bitDecode t = some tail) :
    bitDecode (t ++ delimit sentinelBits) = some (tail ++ [sentinelRec]) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp ht
  have he : t ++ delimit sentinelBits = ((bs ++ [sentinelBits]).map delimit).flatten := by
    simp [blocks_decode_sound hb]
  change (undelimitBlocks (t ++ delimit sentinelBits)).bind (List.mapM bitDecode) = _
  rw [he, undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr
    (List.rel_append (List.mapM_eq_some_iff_forall₂.mp hm)
      (.cons (bitDecode_bitEncode sentinelRec) .nil))

private theorem decode_cert_as_list {w : Bits} {c : Cert}
    (hw : bitDecode w = some c) : bitDecode (α := List Rec) w = some (c.1 :: c.2) := by
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hw
  rw [decode_list_delimit, hp, Option.bind_some, hr, Option.map_some]

private theorem verify_decode {x w : Bits} {i : RectilinearSteinerTreeInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ Accept i c := by
  obtain ⟨hP, hK⟩ := decode_pair_fields hx
  obtain ⟨hr0, htail⟩ := decode_pair_fields hw
  obtain ⟨hr0Idx, hr0Rest⟩ := decode_pair_fields hr0
  obtain ⟨_, hr0Rest2⟩ := decode_pair_fields hr0Rest
  obtain ⟨_, hr0Sum⟩ := decode_pair_fields hr0Rest2
  have hwL : bitDecode (α := List Rec) w = some (c.1 :: c.2) := decode_cert_as_list hw
  have hKpos : (afterFrame x).isEmpty = false ↔ 0 < i.2 := by
    rw [List.isEmpty_eq_false_iff, ← Option.some.inj hK, Nat.pos_iff_ne_zero]
    exact not_congr (decodeNat_eq_zero_iff _).symm
  have hr0Idx0 : (rIdx (firstFrame w)).isEmpty = true ↔ c.1.1 = 0 := by
    rw [List.isEmpty_iff, ← Option.some.inj hr0Idx]
    exact (decodeNat_eq_zero_iff _).symm
  have hr0Sum0 : (rSum (firstFrame w)).isEmpty = true ↔ c.1.2.2.2 = 0 := by
    rw [List.isEmpty_iff, ← Option.some.inj hr0Sum]
    exact (decodeNat_eq_zero_iff _).symm
  have htailNz : allF (fun _ r => !(rIdx r).isEmpty) [] (afterFrame w) =
      c.2.all fun r => !decide (r.1 = 0) := by
    refine allF_decode htail fun b r hb => ?_
    have hi := (decode_pair_fields hb).1
    congr 1
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← Option.some.inj hi]
    exact (decodeNat_eq_zero_iff _).symm
  have hdistEq : allF distRow w w =
      (c.1 :: c.2).all fun r => (c.1 :: c.2).all fun r' =>
        decide (r.1 = r'.1) || !decide (pt r.2.1 = pt r'.2.1) := by
    refine allF_decode hwL fun b r hb => ?_
    refine allF_decode hwL fun b' r' hb' => ?_
    obtain ⟨hbi, hbr⟩ := decode_pair_fields hb
    obtain ⟨hbi', hbr'⟩ := decode_pair_fields hb'
    simp only [distPair, rIdx, rPt, Option.some.inj hbi, Option.some.inj hbi',
      ptEqRaw_decode (decode_pair_fields hbr).1 (decode_pair_fields hbr').1]
  have hcovEq : allF coverRow w (firstFrame x) =
      i.1.all fun p => (c.1 :: c.2).any fun r => decide (pt p = pt r.2.1) := by
    refine allF_decode hP fun b p hb => ?_
    refine anyF_decode hwL fun b' r hb' => ?_
    exact ptEqRaw_decode hb (decode_pair_fields (decode_pair_fields hb').2).1
  have hstepEq :
      all2 stepRaw (delimit (afterFrame x) ++ w) w (afterFrame w ++ delimit sentinelBits) =
        (decide ((c.1 :: c.2).length = (c.2 ++ [sentinelRec]).length) &&
          ((c.1 :: c.2).zip (c.2 ++ [sentinelRec])).all fun p =>
            stepSpec i.2 (c.1 :: c.2) p.1 p.2) := by
    refine all2_decode hwL (decode_tail_snoc htail) fun ab bb a b ha hb => ?_
    obtain ⟨hai, ha1⟩ := decode_pair_fields ha
    obtain ⟨_, ha2⟩ := decode_pair_fields ha1
    obtain ⟨_, haSum⟩ := decode_pair_fields ha2
    obtain ⟨hbi, hb1⟩ := decode_pair_fields hb
    obtain ⟨hbPt, hb2⟩ := decode_pair_fields hb1
    obtain ⟨hbPar, hbSum⟩ := decode_pair_fields hb2
    change some (decodeNat (rIdx ab)) = some a.1 at hai
    change some (decodeNat (rSum ab)) = some a.2.2.2 at haSum
    change some (decodeNat (rIdx bb)) = some b.1 at hbi
    change some (decodeNat (rPar bb)) = some b.2.2.1 at hbPar
    change some (decodeNat (rSum bb)) = some b.2.2.2 at hbSum
    have hb0 : (rIdx bb).isEmpty = decide (b.1 = 0) := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← Option.some.inj hbi]
      exact (decodeNat_eq_zero_iff _).symm
    simp only [stepRaw, stepSpec, firstFrame_delimit, afterFrame_delimit, hb0]
    by_cases hbz : b.1 = 0
    · simp only [hbz, decide_true, ↓reduceIte, Option.some.inj hK, Option.some.inj haSum]
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
    · simp only [hbz, decide_false, Bool.false_eq_true, ↓reduceIte, addRaw, decode_encodeNat,
        Option.some.inj hai, Option.some.inj hbi, Option.some.inj hbPar,
        frameLt_decode hwL, show decodeNat [true] = 1 by rfl]
      by_cases hlt : b.2.2.1 < (c.1 :: c.2).length
      · have hfat := frameAt_decode hwL (j := rPar bb) (by rw [Option.some.inj hbPar]; exact hlt)
        simp only [Option.some.inj hbPar] at hfat
        have hfatPt := (decode_pair_fields (decode_pair_fields hfat).2).1
        simp only [hlt, decide_true, Bool.and_true, List.getElem?_eq_getElem hlt]
        congr 1
        exact stepLeRaw_decode haSum hbSum hbPt hfatPt
      · simp only [hlt, decide_false, Bool.and_false, Bool.false_and,
          List.getElem?_eq_none (not_lt.mp hlt)]
  simp only [verify, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and, Bool.not_eq_true',
    hKpos, hr0Idx0, hr0Sum0, htailNz, hdistEq, hcovEq, hstepEq, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_append, List.length_nil, Accept, and_assoc]

/-- **GEOMETRIC STEINER TREE in the `L∞` metric belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem lInfinitySteinerTree_mem_NP :
    lInfinitySteinerTreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 250 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := RectilinearSteinerTreeInstance) x with
  | none => simp [lInfinitySteinerTreeDec, hx, verify]
  | some i =>
    simp only [lInfinitySteinerTreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := accept_complete hx hw hf
      exact ⟨bitEncode c, by simpa using hlen,
        (verify_decode hx (bitDecode_bitEncode _)).mpr hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c => exact accept_sound ((verify_decode hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.LInfinitySteinerTree
