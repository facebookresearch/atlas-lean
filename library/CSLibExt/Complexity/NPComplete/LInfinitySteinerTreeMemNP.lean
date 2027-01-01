/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LInfinitySteinerTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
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

A certificate is a starting point and a list of edges, stored newest first, each from a newly
listed point to one listed before it. The verifier `check` works on the decoded instance and
certificate. It checks that the bound `K` is positive, that every edge ends at the starting
point or at the first point of an earlier edge, that every terminal is one of these points, and that
the `L∞` lengths of the listed edges sum to at most `K`. The points of an accepted certificate span
a connected graph of total weight at most `K`, so any spanning tree of it shows feasibility.
Conversely, for a feasible instance with positive `K`, listing the edges of a spanning tree as above
while it grows from one of its vertices gives an accepted certificate. Membership in NP then follows
from `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.

The problem definition is in `CSLibExt.Complexity.NPComplete.LInfinitySteinerTreeDefs` (Garey and
Johnson, 1979, problem [ND13], comment, p. 209 (not read; unverified); Garey and Johnson, 1977
(not read; unverified)). The certificate construction and polynomial-time verification are derived
here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LInfinitySteinerTree

open RectilinearSteinerTree (RectilinearSteinerTreeInstance WellFormed points toInt)
open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-- A lattice point, each coordinate written as a difference of two natural numbers. -/
private abbrev Pt := (ℕ × ℕ) × (ℕ × ℕ)

/-- A certificate `(r, L)`: a starting point `r` and a list `L` of edges, newest first, each from a
newly listed point to an earlier one. -/
private abbrev Cert := Pt × List (Pt × Pt)

private def pt (a : Pt) : ℤ × ℤ := (toInt a.1, toInt a.2)

private def encodePt (p : ℤ × ℤ) : Pt :=
  ((p.1.toNat, (-p.1).toNat), (p.2.toNat, (-p.2).toNat))

private theorem pt_encodePt (p : ℤ × ℤ) : pt (encodePt p) = p := by
  ext <;> simp only [pt, encodePt, toInt] <;> omega

/-! ### The verifier -/

private def coordDist (x y : ℕ × ℕ) : ℕ :=
  (x.1 + y.2 - (y.1 + x.2)) + (y.1 + x.2 - (x.1 + y.2))

/-- The `L∞` distance between the points of `a` and `b`, in natural-number arithmetic. -/
private def natDist (a b : Pt) : ℕ :=
  coordDist a.1 b.1 + (coordDist a.2 b.2 - coordDist a.1 b.1)

private theorem natDist_eq (a b : Pt) : (natDist a b : ℤ) = chebyshev (pt a) (pt b) := by
  simp only [natDist, coordDist, chebyshev, pt, toInt, Int.abs_eq_natAbs]
  omega

private theorem natDist_eq_zero {a b : Pt} : natDist a b = 0 ↔ pt a = pt b := by
  simp only [natDist, coordDist, pt, toInt, Prod.ext_iff]
  omega

/-- The second entry of every pair in `L` is `r` or the first entry of a pair after it in `L`. -/
private def Chain {α : Type} (r : α) : List (α × α) → Prop
  | [] => True
  | e :: L => e.2 ∈ r :: L.map Prod.fst ∧ Chain r L

private theorem Chain.snd_mem {α : Type} {r : α} {L : List (α × α)} (h : Chain r L) :
    ∀ e ∈ L, e.2 ∈ r :: L.map Prod.fst := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have := ih h.2
    have := h.1
    simp only [List.mem_cons, List.map_cons] at *
    grind

private theorem Chain.map {α β : Type} (f : α → β) {r : α} {L : List (α × α)} (h : Chain r L) :
    Chain (f r) (L.map fun e => (f e.1, f e.2)) := by
  induction L with
  | nil => trivial
  | cons a L ih => exact ⟨by simpa using List.mem_map_of_mem (f := f) h.1, ih h.2⟩

private theorem chain_iff {α : Type} {r : α} {L : List (α × α)} :
    (∀ p ∈ L.zipIdx, p.1.2 ∈ r :: (L.drop (p.2 + 1)).map Prod.fst) ↔ Chain r L := by
  induction L with
  | nil => simp [Chain]
  | cons a L ih =>
    rw [Chain, ← ih, List.zipIdx_cons, List.forall_mem_cons, List.zipIdx_succ, List.forall_mem_map]
    rfl

/-- The verifier: `K` is positive, the edges form a chain, every terminal is a listed point, and the
edge lengths sum to at most `K`. -/
private def check (z : RectilinearSteinerTreeInstance × Cert) : Bool :=
  decide (0 < z.1.2) &&
  (z.2.2.zipIdx.all fun p =>
    decide (p.1.2 ∈ z.2.1 :: (z.2.2.drop (p.2 + 1)).map Prod.fst)) &&
  (z.1.1.all fun p => (z.2.1 :: z.2.2.map Prod.fst).any fun q => decide (natDist p q = 0)) &&
  decide ((z.2.2.map fun e => natDist e.1 e.2).sum ≤ z.1.2)

private theorem check_iff {i : RectilinearSteinerTreeInstance} {c : Cert} :
    check (i, c) = true ↔ WellFormed i ∧ Chain c.1 c.2 ∧
      (∀ p ∈ i.1, ∃ q ∈ c.1 :: c.2.map Prod.fst, pt p = pt q) ∧
      (c.2.map fun e => natDist e.1 e.2).sum ≤ i.2 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    chain_iff, natDist_eq_zero, WellFormed, and_assoc]

private theorem polyRaw_check : PolyRaw check := by
  unfold check natDist coordDist
  fun_prop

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

private theorem check_sound {i : RectilinearSteinerTreeInstance} {c : Cert}
    (h : check (i, c) = true) : WellFormed i ∧ LInfinitySteinerTreeFeasible i := by
  classical
  obtain ⟨r, L⟩ := c
  obtain ⟨hK, hL, hcov, hsum⟩ := check_iff.mp h
  dsimp only at hL hcov hsum
  let Q : Finset (ℤ × ℤ) := ((r :: L.map Prod.fst).map pt).toFinset
  have hmem {q : Pt} (hq : q ∈ r :: L.map Prod.fst) : pt q ∈ points i ∪ Q :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hq))
  have hcover (v : ↥(points i ∪ Q)) : ∃ q ∈ r :: L.map Prod.fst, pt q = v.1 := by
    rcases Finset.mem_union.mp v.2 with hv | hv
    · obtain ⟨p, hp, hpv⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      obtain ⟨q, hq, hpq⟩ := hcov p hp
      exact ⟨q, hq, hpq.symm.trans hpv⟩
    · exact List.mem_map.mp (List.mem_toFinset.mp hv)
  let G : SimpleGraph ↥(points i ∪ Q) :=
    SimpleGraph.fromRel fun u v => ∃ e ∈ L, pt e.1 = u.1 ∧ pt e.2 = v.1
  let root : ↥(points i ∪ Q) := ⟨pt r, hmem List.mem_cons_self⟩
  -- Every listed point is reachable from the starting point, by induction along the chain.
  have hreach : ∀ M : List (Pt × Pt), M ⊆ L → Chain r M → ∀ v : ↥(points i ∪ Q),
      (∃ q ∈ r :: M.map Prod.fst, pt q = v.1) → G.Reachable root v := by
    intro M
    induction M with
    | nil =>
      rintro - - v ⟨q, hq, hqv⟩
      rw [List.map_nil, List.mem_singleton] at hq
      rw [show root = v from Subtype.ext ((congrArg pt hq).symm.trans hqv)]
    | cons e M ih =>
      rintro hM ⟨he, hc⟩ v ⟨q, hq, hqv⟩
      have hML := (List.cons_subset.mp hM).2
      have heL := (List.cons_subset.mp hM).1
      rw [List.map_cons, List.mem_cons, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact ih hML hc v ⟨q, hq ▸ List.mem_cons_self, hqv⟩
      · let u : ↥(points i ∪ Q) := ⟨pt e.2, hmem (hL.snd_mem e heL)⟩
        have hu := ih hML hc u ⟨_, he, rfl⟩
        by_cases huv : u = v
        · exact huv ▸ hu
        · exact hu.trans (show G.Adj u v from
            (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huv, .inr ⟨e, heL, hqv, rfl⟩⟩).reachable
      · exact ih hML hc v ⟨q, List.mem_cons_of_mem _ hq, hqv⟩
  have hG : G.Connected :=
    have : Nonempty ↥(points i ∪ Q) := ⟨root⟩
    ⟨fun u v => (hreach L (List.Subset.refl L) hL u (hcover u)).symm.trans
      (hreach L (List.Subset.refl L) hL v (hcover v))⟩
  obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
  refine ⟨hK, Q, T, hT, (totalWeight_mono hle).trans ?_⟩
  -- Each edge of the graph comes from a listed edge of the same length.
  have hpre : ∀ f ∈ G.edgeFinset, ∃ e ∈ L.toFinset,
      f.map Subtype.val = s(pt e.1, pt e.2) ∧ edgeWeight f = natDist e.1 e.2 := by
    intro f hf
    induction f using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at hf
      rcases hf.2 with ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩
      · refine ⟨e, List.mem_toFinset.mpr he, by simp [h1, h2], ?_⟩
        rw [natDist_eq, h1, h2]
        rfl
      · refine ⟨e, List.mem_toFinset.mpr he, by simp [h1, h2, Sym2.eq_swap], ?_⟩
        rw [natDist_eq, h1, h2, Sym2.eq_swap]
        rfl
  choose! g hgL hgf hgw using hpre
  have hinj : Set.InjOn g G.edgeFinset := fun a ha b hb hab =>
    Sym2.map.injective Subtype.val_injective (by rw [hgf a ha, hgf b hb, hab])
  have hlist : ∑ e ∈ L.toFinset, natDist e.1 e.2 ≤ (L.map fun e => natDist e.1 e.2).sum := by
    rw [← List.toFinset_dedup, List.sum_toFinset _ L.nodup_dedup]
    exact (L.dedup_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _
  rw [totalWeight_eq_sum, Finset.sum_congr rfl hgw, ← Nat.cast_sum]
  refine Int.ofNat_le.mpr (le_trans ?_ (hlist.trans hsum))
  rw [← Finset.sum_image (f := fun e : Pt × Pt => natDist e.1 e.2) hinj]
  exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hgL)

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

/-! ### Converting a reduced tree to a certificate -/

/-- For a connected graph `T` on a finite set `V` of points there are a vertex `r` and a chain of
fewer than `|V|` pairs of vertices from `r` that lists every vertex and whose `L∞` lengths sum to at
most the total weight of `T`. -/
private theorem exists_chain {V : Finset (ℤ × ℤ)} {T : SimpleGraph ↥V} (hT : T.Connected) :
    ∃ (r : ↥V) (L : List (↥V × ↥V)), Chain r L ∧ L.length < V.card ∧
      (∀ v, v ∈ r :: L.map Prod.fst) ∧
      (L.map fun e => chebyshev e.1 e.2).sum ≤ totalWeight T := by
  classical
  obtain ⟨r⟩ := hT.nonempty
  have hgrow : ∀ n < V.card, ∃ L : List (↥V × ↥V), L.length = n ∧ Chain r L ∧
      (r :: L.map Prod.fst).Nodup ∧ (∀ e ∈ L, T.Adj e.1 e.2) ∧
      (L.map fun e => s(e.1, e.2)).Nodup := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨[], by simp [Chain]⟩
    | succ n ih =>
      intro hn
      obtain ⟨L, hlen, hL, hnd, hadj, hed⟩ := ih (by omega)
      obtain ⟨v, hv⟩ : ∃ v, v ∉ r :: L.map Prod.fst := by
        by_contra! h
        have h1 : Finset.univ ⊆ (r :: L.map Prod.fst).toFinset :=
          fun v _ => List.mem_toFinset.mpr (h v)
        have h2 := (Finset.card_le_card h1).trans (List.toFinset_card_le _)
        rw [Finset.card_univ, Fintype.card_coe, List.length_cons, List.length_map] at h2
        omega
      obtain ⟨w⟩ := hT r v
      obtain ⟨d, -, hd1, hd2⟩ :=
        w.exists_boundary_dart {x | x ∈ r :: L.map Prod.fst} List.mem_cons_self hv
      rw [Set.mem_ofPred_eq] at hd1 hd2
      refine ⟨(d.snd, d.fst) :: L, by simp [hlen], ⟨hd1, hL⟩, ?_, ?_, ?_⟩
      · rw [List.map_cons]
        exact (List.Perm.swap _ _ _).nodup_iff.mp (List.nodup_cons.mpr ⟨hd2, hnd⟩)
      · exact List.forall_mem_cons.mpr ⟨d.adj.symm, hadj⟩
      · refine List.nodup_cons.mpr ⟨fun h => ?_, hed⟩
        obtain ⟨e, he, heq⟩ := List.mem_map.mp h
        have h1 : e.1 ∈ r :: L.map Prod.fst := List.mem_cons_of_mem _ (List.mem_map_of_mem he)
        rcases Sym2.eq_iff.mp heq with ⟨h2 : e.1 = d.snd, -⟩ | ⟨-, h2 : e.2 = d.snd⟩
        · exact hd2 (h2 ▸ h1)
        · exact hd2 (h2 ▸ hL.snd_mem e he)
  have hpos : 0 < V.card := Finset.card_pos.mpr ⟨r.1, r.2⟩
  obtain ⟨L, hlen, hL, hnd, hadj, hed⟩ := hgrow (V.card - 1) (by omega)
  refine ⟨r, L, hL, by omega, fun v => ?_, ?_⟩
  · have h : (r :: L.map Prod.fst).toFinset = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, List.toFinset_card_of_nodup hnd, Fintype.card_coe,
        List.length_cons, List.length_map]
      omega
    exact List.mem_toFinset.mp (h ▸ Finset.mem_univ v)
  · have h := List.sum_toFinset (edgeWeight (V := V)) hed
    rw [List.map_map] at h
    rw [totalWeight_eq_sum]
    refine h.symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_)
      fun e _ _ => edgeWeight_nonneg e)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact SimpleGraph.mem_edgeFinset.mpr (hadj a ha)

private theorem length_encodePt_le {v : ℤ × ℤ} {N : ℕ} (h : v.1.toNat.size ≤ N ∧
    (-v.1).toNat.size ≤ N ∧ v.2.toNat.size ≤ N ∧ (-v.2).toNat.size ≤ N) :
    (bitEncode (encodePt v)).length ≤ 9 * N + 4 := by
  simp only [encodePt, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

/-- If a well-formed instance has a tree of total weight at most `K` on a set of at most `2 * N`
points that contains the terminals, and the absolute values of all coordinates of these points have
at most `N` bits, then the instance has an accepted certificate of encoded length at most
`108 * N ^ 2 + 72 * N + 9`. -/
private theorem check_complete_of_tree {i : RectilinearSteinerTreeInstance} {N : ℕ}
    (hK : WellFormed i) {V : Finset (ℤ × ℤ)} (hPV : points i ⊆ V) (hVcard : V.card ≤ 2 * N)
    (hVsize : ∀ v ∈ V, v.1.toNat.size ≤ N ∧ (-v.1).toNat.size ≤ N ∧
      v.2.toNat.size ≤ N ∧ (-v.2).toNat.size ≤ N)
    {T : SimpleGraph ↥V} (hT : T.IsTree) (hW : totalWeight T ≤ i.2) :
    ∃ c : Cert, check (i, c) = true ∧ (bitEncode c).length ≤ 108 * N ^ 2 + 72 * N + 9 := by
  obtain ⟨r, L, hL, hlen, hcov, hsum⟩ := exists_chain hT.connected
  let f : ↥V → Pt := fun v => encodePt v.1
  have hf (v : ↥V) : (bitEncode (f v)).length ≤ 9 * N + 4 := length_encodePt_le (hVsize v v.2)
  refine ⟨(f r, L.map fun e => (f e.1, f e.2)), check_iff.mpr ⟨hK, hL.map f, ?_, ?_⟩, ?_⟩
  · intro p hp
    have hpV : pt p ∈ V := hPV (List.mem_toFinset.mpr (List.mem_map_of_mem hp))
    refine ⟨f ⟨pt p, hpV⟩, ?_, (pt_encodePt _).symm⟩
    simpa [Function.comp_def] using List.mem_map_of_mem (f := f) (hcov ⟨pt p, hpV⟩)
  · refine Int.ofNat_le.mp (le_trans (le_of_eq ?_) (hsum.trans hW))
    simp [Nat.cast_list_sum, Function.comp_def, natDist_eq, f, pt_encodePt]
  · have hbound := PolyRaw.length_encode_list_le (L.map fun e => (f e.1, f e.2)) (27 * N + 13)
      fun x hx => by
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
        have h1 := hf e.1
        have h2 := hf e.2
        rw [PolyRaw.length_encode_prod]
        dsimp only
        omega
    have hmul := Nat.mul_le_mul_right (2 * (27 * N + 13) + 1) (hlen.le.trans hVcard)
    have hr := hf r
    rw [List.length_map] at hbound
    rw [PolyRaw.length_encode_prod]
    dsimp only
    nlinarith

/-! ### Bounding the certificate size -/

private theorem pt_coords_size_le {i : RectilinearSteinerTreeInstance} {p : Pt} (hp : p ∈ i.1) :
    p.1.1.size ≤ (bitEncode i).length ∧ p.1.2.size ≤ (bitEncode i).length ∧
      p.2.1.size ≤ (bitEncode i).length ∧ p.2.2.size ≤ (bitEncode i).length := by
  have h := (PolyRaw.length_encode_mem_le hp).trans (PolyRaw.length_encode_fst_le i)
  simp only [PolyRaw.length_encode_prod p, PolyRaw.length_encode_prod p.1,
    PolyRaw.length_encode_prod p.2, BinaryNatEncoding.length_bitEncode] at h
  omega

/-- A well-formed feasible instance has an accepted certificate of encoded length at most
`108 * N ^ 2 + 72 * N + 9`, where `N` is the length of the canonical encoding of the instance. -/
private theorem check_complete {i : RectilinearSteinerTreeInstance}
    (hK : WellFormed i) (hf : LInfinitySteinerTreeFeasible i) :
    ∃ c : Cert, check (i, c) = true ∧
      (bitEncode c).length ≤ 108 * (bitEncode i).length ^ 2 + 72 * (bitEncode i).length + 9 := by
  classical
  have hN : 0 < (bitEncode i).length := by rw [PolyRaw.length_encode_prod]; omega
  have hlenP : (points i).card ≤ (bitEncode i).length :=
    (List.toFinset_card_le _).trans (by
      rw [List.length_map]
      exact (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i))
  rcases (points i).eq_empty_or_nonempty with hPemp | hPne
  · -- Empty terminal set: use the single vertex `(0, 0)`.
    exact check_complete_of_tree hK (V := {(0, 0)}) (by simp [hPemp]) (by simp; omega) (by simp)
      (T := ⊥) SimpleGraph.IsTree.of_subsingleton (by simp [totalWeight])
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
    refine check_complete_of_tree hK hPV' (hV'card.trans (hC₁.trans (by omega)))
      (fun v hv => ?_) hT' (hW'.trans (hW₁.trans (hW₀.trans hW)))
    obtain ⟨⟨p₁, hp₁, h1⟩, ⟨p₂, hp₂, h2⟩, ⟨p₃, hp₃, h3⟩, ⟨p₄, hp₄, h4⟩⟩ := hV'box v hv
    have coord_in : ∀ p ∈ points i, ∃ q ∈ i.1, pt q = p := fun p hp => by
      simp only [points, List.mem_toFinset, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨q, hq, rfl⟩
    obtain ⟨q₁, hq₁, hq₁e⟩ := coord_in p₁ hp₁
    obtain ⟨q₂, hq₂, hq₂e⟩ := coord_in p₂ hp₂
    obtain ⟨q₃, hq₃, hq₃e⟩ := coord_in p₃ hp₃
    obtain ⟨q₄, hq₄, hq₄e⟩ := coord_in p₄ hp₄
    have s1 := pt_coords_size_le hq₁
    have s2 := pt_coords_size_le hq₂
    have s3 := pt_coords_size_le hq₃
    have s4 := pt_coords_size_le hq₄
    rw [← hq₁e] at h1; rw [← hq₂e] at h2; rw [← hq₃e] at h3; rw [← hq₄e] at h4
    simp only [pt, toInt] at h1 h2 h3 h4
    exact ⟨(Nat.size_le_size (by omega : v.1.toNat ≤ q₂.1.1)).trans s2.1,
      (Nat.size_le_size (by omega : (-v.1).toNat ≤ q₁.1.2)).trans s1.2.1,
      (Nat.size_le_size (by omega : v.2.toNat ≤ q₄.2.1)).trans s4.2.2.1,
      (Nat.size_le_size (by omega : (-v.2).toNat ≤ q₃.2.2)).trans s3.2.2.2⟩

/-- **GEOMETRIC STEINER TREE in the `L∞` metric belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem lInfinitySteinerTree_mem_NP :
    lInfinitySteinerTreeDec ∈ Cslib.Complexity.NP := by
  have cn : PolyCanonical ℕ := polyCanonical_nat
  have dn : PolyDecodable ℕ := polyDecodable_nat
  have cp : PolyCanonical Pt :=
    polyCanonical_prod (polyCanonical_prod cn cn) (polyCanonical_prod cn cn)
  have dp : PolyDecodable Pt :=
    polyDecodable_prod (polyDecodable_prod dn dn) (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod (polyCanonical_list cp) cn)
    (polyDecodable_prod (polyDecodable_list dp) dn)
    (polyCanonical_prod cp (polyCanonical_list (polyCanonical_prod cp cp)))
    (polyDecodable_prod dp (polyDecodable_list (polyDecodable_prod dp dp)))
    (P := fun i => WellFormed i ∧ LInfinitySteinerTreeFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound) (108 * Polynomial.X ^ 2 + 72 * Polynomial.X + 9) (fun i hi => ?_)
  · unfold lInfinitySteinerTreeDec
    cases bitDecode (α := RectilinearSteinerTreeInstance) x <;> simp
  · obtain ⟨c, hc, hlen⟩ := check_complete hi.1 hi.2
    exact ⟨c, hc, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.LInfinitySteinerTree
