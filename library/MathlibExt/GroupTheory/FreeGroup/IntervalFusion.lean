/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.OrderCarrier
public import MathlibExt.GroupTheory.UltrafilterIntervalGame
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Finite refinements and branches through every ultrafilter class

Fix a prefix cylinder and a nonprincipal ultrafilter on the natural numbers. If each finite
family of cylinders inside it can be refined simultaneously so that distinct refinements are
separated by a relation, there is a tree inside the cylinder meeting every ultrafilter class of
generator sequences, with the relation holding between all distinct branches.

## References

* [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
  (proof of Theorem 2.5 after Lemma 2.4, pp. 393–394)][hollandMeklerShelah1985].
-/

open Filter Set
namespace MathlibExt.GroupTheory.FreeGroupOrderCarrier

open PiNat (cylinder)

private abbrev Targets := (n : ℕ) → Fin (n + 1)
private abbrev Plans := (ℕ → Bool) × Targets

private structure Level (m : ℕ) (root : Carrier) where
  height : ℕ
  ge : m ≤ height
  node : Plans → Carrier
  finite : (range node).Finite
  rooted : ∀ p, node p ∈ cylinder root m

private def Split (m : ℕ) (root : Carrier) (D : Carrier → Carrier → Prop) :=
  ∀ n ≥ m, ∀ s : Set Carrier, s.Finite → (∀ a ∈ s, a ∈ cylinder root m) →
    ∃ k > n, ∃ e : Carrier → Carrier, (∀ a ∈ s, e a ∈ cylinder a n) ∧
      ∀ a ∈ s, ∀ b ∈ s, b ∉ cylinder a n → ∀ x y,
        x ∈ cylinder (e a) k → y ∈ cylinder (e b) k → D x y

private structure Next {m : ℕ} {root : Carrier} (D : Carrier → Carrier → Prop) (n : ℕ)
    (p q : Level m root) : Prop where
  higher : p.height < q.height
  keep : ∀ h, q.node h ∈ cylinder (p.node h) p.height
  free : ∀ h : Plans, h.1 n = false → ∀ j, p.height ≤ j → j < q.height →
    q.node h j = FreeGroup.of (h.2 j)
  separate : ∀ a b : Plans, a.1 n = true → b.1 n = true → p.node b ∉ cylinder (p.node a) p.height →
    ∀ x y, x ∈ cylinder (q.node a) q.height → y ∈ cylinder (q.node b) q.height → D x y

private theorem extend_level {m : ℕ} {root : Carrier} {D : Carrier → Carrier → Prop}
    (splitter : Split m root D) (n : ℕ) (p : Level m root) : ∃ q, Next D n p q := by
  classical
  obtain ⟨k, hk, e, he, hsep⟩ := splitter p.height p.ge (range p.node) p.finite
    (fun _ ⟨i, ei⟩ ↦ ei ▸ p.rooted i)
  let fill (x : Carrier) (v : (i : Fin k) → Fin (i.val + 1)) (j : ℕ) : FreeGroup (Fin (j+1)) :=
    if j < p.height then x j else if h : j < k then FreeGroup.of (v ⟨j,h⟩) else 1
  let newNode (h : Plans) := if h.1 n then e (p.node h) else fill (p.node h) (fun i ↦ h.2 i.val)
  have hfin : (range newNode).Finite := by
    apply ((p.finite.image e).union (Set.Finite.image2 fill p.finite (finite_univ))).subset
    rintro _ ⟨u, rfl⟩
    by_cases h : u.1 n = true
    · exact Or.inl ⟨p.node u, mem_range_self u, by simp [newNode, h]⟩
    · exact Or.inr ⟨p.node u, mem_range_self u, (fun i ↦ u.2 i.val), mem_univ _,
        by simp [newNode, h]⟩
  have keep (h : Plans) : newNode h ∈ cylinder (p.node h) p.height := by
    intro j hj
    by_cases heq : h.1 n = true
    · simpa [newNode, heq] using he (p.node h) (mem_range_self _) j hj
    · simp [newNode, fill, heq, hj]
  let q : Level m root := ⟨k, p.ge.trans hk.le, newNode, hfin,
    fun h j hj ↦ (keep h j (hj.trans_le p.ge)).trans (p.rooted h j hj)⟩
  refine ⟨q, hk, keep, ?_, ?_⟩
  · intro h hh j hj hj'
    change j < k at hj'
    simp [q, newNode, hh, fill, hj.not_gt, hj']
  · intro a b ha hb hn x y hx hy
    exact hsep _ (mem_range_self a) _ (mem_range_self b) hn x y
      (by simpa [q, newNode, ha] using hx) (by simpa [q, newNode, hb] using hy)

private theorem choose_stages {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    {h : ℕ → ℕ} (hh : StrictMono h) : ∃ (use : ℕ → Bool) (idx : ℕ → ℕ),
      (∀ b, ∃ n ≥ b, use n = true) ∧
      ∀ᶠ j in (U : Filter ℕ), use (idx j) = false ∧ h (idx j) ≤ j ∧ j < h (idx j + 1) := by
  classical
  have hun (j : ℕ) : ∃ n, j < h (n + 1) := ⟨j, (Nat.lt_succ_self j).trans_le hh.le_apply⟩
  let idx (j : ℕ) := Nat.find (hun j)
  have hupp (j : ℕ) : j < h (idx j + 1) := Nat.find_spec (hun j)
  have hlow (j : ℕ) (hj : h 0 ≤ j) : h (idx j) ≤ j := by
    cases hi : idx j with
    | zero => exact hj
    | succ n => exact le_of_not_gt (Nat.find_min (hun j) (show n < idx j by omega))
  have ht : Tendsto idx atTop atTop := tendsto_atTop_atTop.mpr fun n ↦
    ⟨h n, fun j hj ↦ by have he := hh.lt_iff_lt.mp (hj.trans_lt (hupp j)); omega⟩
  let V := U.map idx
  have hv : (V : Filter ℕ) ≤ cofinite := by
    rw [Nat.cofinite_eq_atTop] at hU ⊢
    exact (map_mono hU).trans ht
  let f (s : Finset ℕ) := s.sup id + 1
  obtain ⟨r, hr, _, _, hbad⟩ := UltrafilterIntervalGame.exists_play_not_mem hv f
  have hsmall : range r ∉ V := by
    intro hmem
    apply hbad (mem_of_superset hmem _)
    rintro _ ⟨n,rfl⟩
    right
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change r n ≤ r n ∧ r n < f ((Finset.range (n+1)).image r)
    exact ⟨le_rfl, Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_image_of_mem r (show n ∈ Finset.range (n+1) by simp)))⟩
  have hfree : ∀ᶠ j in (U : Filter ℕ), idx j ∉ range r :=
    Ultrafilter.mem_map.mp (Ultrafilter.compl_mem_iff_notMem.mpr hsmall)
  refine ⟨fun n ↦ decide (n ∈ range r), idx, fun b ↦ ⟨r b, hr.le_apply, by simp⟩, ?_⟩
  have hl0 : ∀ᶠ j in (U : Filter ℕ), h 0 ≤ j := hU (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop _)
  filter_upwards [hfree, hl0] with j hj h0 using ⟨by simp [hj], hlow j h0, hupp j⟩

/-- **Branches described by finite fronts.** A point lies in the coded tree when at each listed
level its prefix agrees with at least one of the finitely many nodes in that front. -/
@[expose] public def treeSet (T : ℕ → ℕ × Finset Carrier) : Set Carrier :=
  {x | ∀ n, ∃ p ∈ (T n).2, x ∈ cylinder p (T n).1}

/-- **A separating tree through all ultrafilter classes of basis sequences.** Fix a nonprincipal
ultrafilter on the natural numbers, a prefix cylinder, and a relation $D$ on the product of free
groups. Suppose any finite family of
length-$n$ cylinders in the fixed cylinder admits simultaneous refinements of some common
length greater than $n$, so points in the refinements of *distinct* cylinders are related by
$D$. Then for every sequence of basis letters there is a branch in the fixed cylinder agreeing
with it on an ultrafilter-large set of coordinates. Any two distinct resulting branches are
related by $D$.

Source: [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
(proof of Theorem 2.5 after Lemma 2.4, pp. 393–394)][hollandMeklerShelah1985]. -/
public theorem exists_separated_branches (m : ℕ) (root : Carrier) (D : Carrier → Carrier → Prop)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (hs : ∀ n ≥ m, ∀ s : Set Carrier, s.Finite → (∀ a ∈ s, a ∈ cylinder root m) →
      ∃ k > n, ∃ e : Carrier → Carrier, (∀ a ∈ s, e a ∈ cylinder a n) ∧
        ∀ a ∈ s, ∀ b ∈ s, b ∉ cylinder a n → ∀ x y,
          x ∈ cylinder (e a) k → y ∈ cylinder (e b) k → D x y) :
    ∃ T : ℕ → ℕ × Finset Carrier,
      (∀ r : (n : ℕ) → Fin (n+1), ∃ b ∈ treeSet T,
        ∀ᶠ j in (U : Filter ℕ), b j = FreeGroup.of (r j)) ∧
      (∀ b ∈ treeSet T, b ∈ cylinder root m) ∧
      ∀ x ∈ treeSet T, ∀ y ∈ treeSet T, x ≠ y → D x y := by
  classical
  let init : Level m root := ⟨m, le_rfl, fun _ ↦ root, (finite_singleton root).subset
    (fun _ ⟨_, he⟩ ↦ he.symm), fun _ _ _ ↦ rfl⟩
  let S : ℕ → Level m root := Nat.rec init (fun n p ↦ (extend_level hs n p).choose)
  have adj (n : ℕ) : Next D n (S n) (S (n+1)) := (extend_level hs n (S n)).choose_spec
  have grow : StrictMono (fun n ↦ (S n).height) := strictMono_nat_of_lt_succ fun n ↦ (adj n).higher
  have stable (a b : ℕ) (hab : a ≤ b) (p : Plans) :
      (S b).node p ∈ cylinder ((S a).node p) (S a).height := by
    induction b, hab using Nat.le_induction with
    | base => exact fun _ _ ↦ rfl
    | succ n h ih =>
      exact fun j hj ↦ ((adj n).keep p j (hj.trans_le (grow.monotone h))).trans (ih j hj)
  obtain ⟨sch, idx, forced, free⟩ := choose_stages hU grow
  let eval (r : Targets) (j : ℕ) := (S (j+1)).node (sch,r) j
  have agrees (r : Targets) (n : ℕ) : eval r ∈ cylinder ((S n).node (sch,r)) (S n).height := by
    intro j hj
    have hj' : j < (S (j+1)).height := (Nat.lt_succ_self _).trans_le grow.le_apply
    rcases le_total n (j+1) with h | h
    · exact stable n _ h _ j hj
    · exact (stable _ n h _ j hj').symm
  let front (n : ℕ) := range (fun r : Targets ↦ (S n).node (sch,r))
  have hfin (n : ℕ) : (front n).Finite := (S n).finite.subset (fun _ ⟨r,hr⟩ ↦ ⟨(sch,r),hr⟩)
  let T (n : ℕ) := ((S n).height, (hfin n).toFinset)
  have nodes {x : Carrier} (hx : x ∈ treeSet T) (n : ℕ) :
      ∃ r, x ∈ cylinder ((S n).node (sch,r)) (S n).height := by
    obtain ⟨p, hp, he⟩ := hx n
    obtain ⟨r,rfl⟩ := (hfin n).mem_toFinset.mp hp
    exact ⟨r,he⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · intro r
    refine ⟨eval r, fun n ↦ ⟨_, (hfin n).mem_toFinset.mpr ⟨r,rfl⟩, agrees r n⟩, ?_⟩
    filter_upwards [free] with j hj
    exact ((agrees r (idx j + 1)) j hj.2.2).trans
      ((adj (idx j)).free (sch,r) hj.1 j hj.2.1 hj.2.2)
  · intro x hx
    obtain ⟨r, hr⟩ := nodes hx 0
    exact hr
  · intro x hx y hy hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    obtain ⟨n, hn, hforce⟩ := forced (j+1)
    have hpos : j < (S n).height := (Nat.lt_succ_self _).trans_le (hn.trans grow.le_apply)
    obtain ⟨r,hr⟩ := nodes hx (n+1)
    obtain ⟨s,hs'⟩ := nodes hy (n+1)
    apply (adj n).separate (sch,r) (sch,s) hforce hforce _ x y hr hs'
    intro he
    have ex := (hr j (hpos.trans (adj n).higher)).trans ((adj n).keep (sch,r) j hpos)
    have ey := (hs' j (hpos.trans (adj n).higher)).trans ((adj n).keep (sch,s) j hpos)
    exact hj (ex.trans ((he j hpos).symm.trans ey.symm))

end MathlibExt.GroupTheory.FreeGroupOrderCarrier
