/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MonotonePlanarInterconnectionGridDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds

/-!
# PLANAR INTERCONNECTION ON A GRID with horizontally monotone paths belongs to NP

The certificate is a list of *steps*, each labelled with the pair of the instance whose path it
belongs to. The step from `(x₀, y₀)` to `(x₁, y₁)`, where `x₀ ≤ x₁`, consists of the grid points of
row `y₀` between the columns `x₀` and `x₁` and those of column `x₁` between the rows `y₀` and `y₁`.
Coordinates are written in binary, as in the instance. The verifier checks that

* no pair is repeated, and the two points of each pair are distinct;
* the steps labelled with a pair lead from one of its points to the other;
* steps with different labels share no grid point.

A yes-instance with `n` pairs has a certificate with at most `n + 2 * n ^ 2 * (n + 1)` steps, and
one of length at most `1134 * (L + 1) ^ 4` when its encoding has length `L`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MonotonePlanarInterconnectionGrid

open PlanarInterconnectionGrid (EncodedPoint PlanarInterconnectionGridInstance toSite WellFormed)
open StatMech.Lattice (Site hypercubicLattice)

/-! ### The certificate -/

/-- The step from the first point to the second: along the row of the first point, then along the
column of the second. -/
private abbrev Step := EncodedPoint × EncodedPoint

/-- A pair of the instance and a step labelled with it. -/
private abbrev Row := Step × Step

/-- The integer that a coordinate stands for. -/
private def val (u : ℕ × ℕ) : ℤ := (u.1 : ℤ) - u.2

/-- `p` and `q` stand for the same grid point. -/
private def Same (p q : EncodedPoint) : Prop := val p.1 = val q.1 ∧ val p.2 = val q.2

/-- The steps labelled `l` lead from `p` to `q`, never to the left. -/
private def Follows (T : List Row) (l : Step) (p q : EncodedPoint) : Prop :=
  (∃ r ∈ T, r.1 = l ∧ Same r.2.1 p) ∧
  ∀ r ∈ T, r.1 = l → val r.2.1.1 ≤ val r.2.2.1 ∧ val r.2.2.1 ≤ val q.1 ∧
    (Same r.2.2 q ∨ ∃ t ∈ T, t.1 = l ∧ Same r.2.2 t.2.1 ∧ val t.2.1.1 < val t.2.2.1)

/-- The integers between `p` and `q` all lie below, or all lie above, those between `r` and `s`. -/
private def Sep (p q r s : ℤ) : Prop :=
  (p < r ∧ p < s ∧ q < r ∧ q < s) ∨ (r < p ∧ r < q ∧ s < p ∧ s < q)

/-- The two parts of the step `s`, in a row and in a column, are disjoint from those of `t`. -/
private def Apart (s t : Step) : Prop :=
  ((Sep (val s.1.1) (val s.2.1) (val t.1.1) (val t.2.1) ∨
      Sep (val s.1.2) (val s.1.2) (val t.1.2) (val t.1.2)) ∧
    (Sep (val s.2.1) (val s.2.1) (val t.1.1) (val t.2.1) ∨
      Sep (val s.1.2) (val s.2.2) (val t.1.2) (val t.1.2))) ∧
  ((Sep (val s.1.1) (val s.2.1) (val t.2.1) (val t.2.1) ∨
      Sep (val s.1.2) (val s.1.2) (val t.1.2) (val t.2.2)) ∧
    (Sep (val s.2.1) (val s.2.1) (val t.2.1) (val t.2.1) ∨
      Sep (val s.1.2) (val s.2.2) (val t.1.2) (val t.2.2)))

/-- The verifier accepts the certificate `T` for the instance `i`. -/
private def Accept (i : PlanarInterconnectionGridInstance) (T : List Row) : Prop :=
  i.Pairwise (· ≠ ·) ∧
  (∀ l ∈ i, ¬ Same l.1 l.2 ∧ (Follows T l l.1 l.2 ∨ Follows T l l.2 l.1)) ∧
  ∀ r ∈ T, ∀ t ∈ T, r.1 = t.1 ∨ Apart r.2 t.2

private theorem same_iff {p q : EncodedPoint} : Same p q ↔ toSite p = toSite q := by
  simp [Same, toSite, val, Matrix.vecCons_inj]

/-- `y` lies between `p` and `q`, in either order. -/
private def Between (p q y : ℤ) : Prop := p ≤ y ∧ y ≤ q ∨ q ≤ y ∧ y ≤ p

private theorem sep_iff {p q r s : ℤ} : Sep p q r s ↔ ∀ y, ¬(Between p q y ∧ Between r s y) := by
  unfold Sep Between
  refine ⟨fun h y => by omega, fun h => ?_⟩
  have := h (max (min p q) (min r s))
  omega

/-- The grid point `(x, y)` lies on the step from `(x₀, y₀)` to `(x₁, y₁)`. -/
private def OnStep (x₀ y₀ x₁ y₁ x y : ℤ) : Prop :=
  Between x₀ x₁ x ∧ Between y₀ y₀ y ∨ Between x₁ x₁ x ∧ Between y₀ y₁ y

/-- The grid point `(x, y)` lies on the step of `r`. -/
private abbrev OnRow (r : Row) : ℤ → ℤ → Prop :=
  OnStep (val r.2.1.1) (val r.2.1.2) (val r.2.2.1) (val r.2.2.2)

/-- Two steps are apart exactly when they share no grid point. -/
private theorem apart_iff {r t : Row} : Apart r.2 t.2 ↔ ∀ x y, ¬(OnRow r x y ∧ OnRow t x y) := by
  have clear {x x' y y' u u' v v' : ℤ} : Sep x x' u u' ∨ Sep y y' v v' ↔ ∀ c d,
      ¬((Between x x' c ∧ Between y y' d) ∧ Between u u' c ∧ Between v v' d) := by
    rw [sep_iff, sep_iff]
    constructor
    · rintro (h | h) c d ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      · exact h c ⟨h₁, h₃⟩
      · exact h d ⟨h₂, h₄⟩
    · intro h
      by_contra! ⟨⟨c, hc⟩, d, hd⟩
      exact h c d ⟨⟨hc.1, hd.1⟩, hc.2, hd.2⟩
  simp only [Apart, clear, OnStep, or_and_right, and_or_left, not_or, forall_and, and_assoc]

/-! ### Monotone walks -/

/-- The walk never steps left. -/
private def Rightward {p q : Site 2} (w : (hypercubicLattice 2).Walk p q) : Prop :=
  w.support.Pairwise fun z z' => z 0 ≤ z' 0

private theorem isHorizontallyMonotone_iff {p q : Site 2} (w : (hypercubicLattice 2).Walk p q) :
    IsHorizontallyMonotone w ↔ Rightward w ∨ Rightward w.reverse := by
  have key {β : Type} [Preorder β] (f : Site 2 → β) :
      Monotone (fun k => f (w.getVert k)) ↔ w.support.Pairwise fun z z' => f z ≤ f z' := by
    rw [List.pairwise_iff_getElem]
    refine ⟨fun h i j hi hj hij => ?_, fun h => monotone_nat_of_le_succ fun k => ?_⟩
    · simpa only [SimpleGraph.Walk.support_getElem_eq_getVert] using h hij.le
    · by_cases hk : k < w.length
      · have := h k (k + 1) (by simp; omega) (by simpa) (by omega)
        simpa only [SimpleGraph.Walk.support_getElem_eq_getVert] using this
      · rw [w.getVert_of_length_le (by omega), w.getVert_of_length_le (by omega)]
  rw [IsHorizontallyMonotone, Rightward, Rightward, SimpleGraph.Walk.support_reverse,
    List.pairwise_reverse, ← key (· 0), ← monotone_toDual_comp_iff]
  exact or_congr_right (key fun z => OrderDual.toDual (z 0))

private theorem site_ext {z z' : Site 2} (h₀ : z 0 = z' 0) (h₁ : z 1 = z' 1) : z = z' :=
  funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)

/-- The height at which a walk that never steps left leaves column `x`; to the left of the walk,
the height of its first point. -/
private def level : ∀ {p q : Site 2}, (hypercubicLattice 2).Walk p q → ℤ → ℤ
  | p, _, .nil, _ => p 1
  | p, _, .cons _ w, x => if x < p 0 then p 1 else level w x

private theorem level_spec {p q : Site 2} (w : (hypercubicLattice 2).Walk p q)
    (hw : Rightward w) :
    p 0 ≤ q 0 ∧ (∀ x < p 0, level w x = p 1) ∧ (∀ x, q 0 ≤ x → level w x = q 1) ∧
      ∀ z : Site 2, p 0 ≤ z 0 → z 0 ≤ q 0 →
        Between (level w (z 0 - 1)) (level w (z 0)) (z 1) → z ∈ w.support := by
  induction w with
  | nil =>
    refine ⟨le_rfl, fun _ _ => rfl, fun _ _ => rfl, fun z h₁ h₂ h => ?_⟩
    simp only [level, Between] at h
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact site_ext (by omega) (by omega)
  | @cons p r q hadj w ih =>
    rw [Rightward, SimpleGraph.Walk.support_cons, List.pairwise_cons] at hw
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih hw.2
    have hr := hw.1 r w.start_mem_support
    have hs : (p 0 - r 0).natAbs + (p 1 - r 1).natAbs = 1 := by
      simpa [Fin.sum_univ_two] using hadj
    refine ⟨by omega, fun x hx => by simp [level, hx], fun x hx => ?_, fun z hz hz' h => ?_⟩
    · rw [level, ite_eq_right (by omega), h₃ x hx]
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    by_cases hzp : z 0 = p 0 ∧ z 1 = p 1
    · exact Or.inl (site_ext hzp.1 hzp.2)
    have e₁ := h₂ (z 0 - 1)
    have e₂ := h₂ (z 0)
    refine Or.inr (h₄ z ?_ hz' ?_) <;> simp only [level, Between] at h ⊢ <;> omega

/-- A walk inside `R` that never steps left. -/
private def Route (R : ℤ → ℤ → Prop) (p q : Site 2) : Prop :=
  ∃ w : (hypercubicLattice 2).Walk p q, Rightward w ∧ ∀ z ∈ w.support, R (z 0) (z 1)

private theorem Route.prepend {R : ℤ → ℤ → Prop} {p r q : Site 2} (hpr : p 0 ≤ r 0)
    (hR : ∀ x y, OnStep (p 0) (p 1) (r 0) (r 1) x y → R x y) (h : Route R r q) : Route R p q := by
  induction hn : (r 0 - p 0).toNat + (r 1 - p 1).natAbs generalizing p with
  | zero => exact site_ext (z := p) (z' := r) (by omega) (by omega) ▸ h
  | succ n ih =>
    obtain ⟨u, v, hadj, hu, hur, hs, hn'⟩ : ∃ u v : ℤ, (p 0 - u).natAbs + (p 1 - v).natAbs = 1 ∧
        p 0 ≤ u ∧ u ≤ r 0 ∧
        (∀ x y, OnStep u v (r 0) (r 1) x y → OnStep (p 0) (p 1) (r 0) (r 1) x y) ∧
        (r 0 - u).toNat + (r 1 - v).natAbs = n := by
      unfold OnStep Between
      by_cases h₀ : p 0 < r 0
      · exact ⟨p 0 + 1, p 1, by omega, by omega, h₀, fun x y => by omega, by omega⟩
      · by_cases h₁ : p 1 < r 1
        · exact ⟨p 0, p 1 + 1, by omega, le_rfl, hpr, fun x y => by omega, by omega⟩
        · exact ⟨p 0, p 1 - 1, by omega, le_rfl, hpr, fun x y => by omega, by omega⟩
    obtain ⟨w, hw, hwR⟩ := ih (p := ![u, v]) hur (fun x y h => hR x y (hs x y h)) hn'
    refine ⟨.cons (by simpa [Fin.sum_univ_two] using hadj) w, ?_, ?_⟩
    · rw [Rightward, SimpleGraph.Walk.support_cons, List.pairwise_cons]
      refine ⟨fun z hz => hu.trans ?_, hw⟩
      rw [Rightward, ← w.cons_tail_support, List.pairwise_cons] at hw
      rw [← w.cons_tail_support, List.mem_cons] at hz
      exact hz.elim (fun h => h ▸ le_rfl) (hw.1 z)
    · rw [SimpleGraph.Walk.support_cons]
      refine List.forall_mem_cons.2 ⟨hR _ _ ?_, hwR⟩
      unfold OnStep Between
      omega

/-! ### Accepted certificates give disjoint monotone paths -/

/-- The grid point `(x, y)` lies on a step labelled `l`. -/
private def Region (T : List Row) (l : Step) (x y : ℤ) : Prop := ∃ r ∈ T, r.1 = l ∧ OnRow r x y

private theorem Follows.route {T : List Row} {l : Step} {p q : EncodedPoint}
    (h : Follows T l p q) : Route (Region T l) (toSite p) (toSite q) := by
  obtain ⟨⟨r, hr, hl, hp⟩, hT⟩ := h
  suffices Route (Region T l) (toSite r.2.1) (toSite q) from same_iff.1 hp ▸ this
  clear hp
  induction hn : (val q.1 - val r.2.2.1).toNat using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    obtain ⟨h₁, h₂, h₃⟩ := hT r hr hl
    refine Route.prepend (r := toSite r.2.2) h₁ (fun x y hz => ⟨r, hr, hl, hz⟩) ?_
    rcases h₃ with hq | ⟨t, ht, htl, hs, hlt⟩
    · rw [← same_iff.1 hq]
      refine ⟨.nil, List.pairwise_singleton _ _, List.forall_mem_singleton.2 ⟨r, hr, hl, ?_⟩⟩
      change OnStep _ _ (val r.2.2.1) (val r.2.2.2) (val r.2.2.1) (val r.2.2.2)
      unfold OnStep Between
      omega
    · have := (hT t ht htl).2.1
      have := hs.1
      exact same_iff.1 hs ▸ ih _ (by omega) t ht htl rfl

/-- An accepted instance is a yes-instance. -/
private theorem sound {i : PlanarInterconnectionGridInstance} {T : List Row} (h : Accept i T) :
    WellFormed i ∧ MonotonePlanarInterconnectionGridFeasible i := by
  obtain ⟨hi, hT, hd⟩ := h
  have path (l : Step) (hl : l ∈ i) :
      ∃ w : (hypercubicLattice 2).Walk (toSite l.1) (toSite l.2),
        (w.IsPath ∧ IsHorizontallyMonotone w) ∧ ∀ z ∈ w.support, Region T l (z 0) (z 1) := by
    simp only [isHorizontallyMonotone_iff]
    rcases (hT l hl).2 with h | h
    · obtain ⟨w, hw, hR⟩ := h.route
      exact ⟨w.bypass, ⟨w.bypass_isPath, .inl (hw.sublist w.support_bypass_sublist_support)⟩,
        fun z hz => hR z (w.support_bypass_subset_support hz)⟩
    · obtain ⟨w, hw, hR⟩ := h.route
      refine ⟨w.bypass.reverse, ⟨w.bypass_isPath.reverse, .inr ?_⟩,
        fun z hz => hR z (w.support_bypass_subset_support (by simpa using hz))⟩
      rw [SimpleGraph.Walk.reverse_reverse]
      exact hw.sublist w.support_bypass_sublist_support
  have disj {l m : Step} (hlm : l ≠ m) (z : Site 2) (h₁ : Region T l (z 0) (z 1))
      (h₂ : Region T m (z 0) (z 1)) : False := by
    obtain ⟨r, hr, rfl, hz⟩ := h₁
    obtain ⟨t, ht, rfl, hz'⟩ := h₂
    exact apart_iff.1 ((hd r hr t ht).resolve_left hlm) _ _ ⟨hz, hz'⟩
  have ends (l : Step) (hl : l ∈ i) : ∀ z ∈ [toSite l.1, toSite l.2], Region T l (z 0) (z 1) := by
    obtain ⟨w, -, hw⟩ := path l hl
    simpa using ⟨hw _ w.start_mem_support, hw _ w.end_mem_support⟩
  refine ⟨List.nodup_flatMap.2 ⟨fun l hl => by simpa [same_iff] using (hT l hl).1,
    hi.imp_of_mem fun hl hm h z hz hz' => disj h z (ends _ hl z hz) (ends _ hm z hz')⟩, ?_⟩
  choose w hw hR using fun j : Fin i.length => path (i.get j) (i.get_mem j)
  exact ⟨w, hw, fun j l hjl z hz hz' => disj
    (fun he => hjl (List.nodup_iff_injective_get.1 hi he)) z (hR j z hz) (hR l z hz')⟩

/-! ### Rerouting -/

section

private theorem card_filter_lt {α : Type} {S : Finset α} {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ m, p m → q m) {t : α} (ht : t ∈ S) (hq : q t) (hp : ¬ p t) :
    (S.filter p).card < (S.filter q).card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset
    (Finset.monotone_filter_right S fun m _ => h m)).2
      ⟨t, Finset.mem_filter.2 ⟨ht, hq⟩, fun hm => hp (Finset.mem_filter.1 hm).2⟩)

variable {ι : Type} [Fintype ι] {a b : ι → ℤ × ℤ} {H : ℤ → ι → ℤ}

/-- Disjoint paths: path `j` runs from `a j` to `b j` without stepping left, and `H x j` is its
height between the columns `x` and `x + 1`. -/
private structure Wiring (a b : ι → ℤ × ℤ) (H : ℤ → ι → ℤ) : Prop where
  start : ∀ j, ∀ x < (a j).1, H x j = (a j).2
  stop : ∀ j x, (b j).1 ≤ x → H x j = (b j).2
  sep : ∀ j l, j ≠ l → ∀ x, (a j).1 ≤ x → x ≤ (b j).1 → (a l).1 ≤ x → x ≤ (b l).1 →
    Sep (H (x - 1) j) (H x j) (H (x - 1) l) (H x l)

/-- When `e + card ι < f` and no path starts or ends strictly between the columns `e` and `f`, the
paths can be rerouted there so as to bend only in the first `card ι` columns after `e`. -/
private theorem Wiring.reroute (W : Wiring a b H) {e f : ℤ} (hef : e + Fintype.card ι < f)
    (ha : ∀ j, (a j).1 ≤ e ∨ f ≤ (a j).1) (hb : ∀ j, (b j).1 ≤ e ∨ f ≤ (b j).1) :
    ∃ H', Wiring a b H' ∧ (∀ x, x ≤ e ∨ f - 1 ≤ x → H' x = H x) ∧
      ∀ x, e + Fintype.card ι < x → x < f → H' x = H' (x - 1) := by
  classical
  -- `l` crosses the region, bends in the same direction as `j`, and is ahead of `j`.
  let ahead (j l : ι) : Prop := ((a l).1 ≤ e ∧ f ≤ (b l).1) ∧
    (H e j < H (f - 1) j ∧ H e l < H (f - 1) l ∧ H e j < H e l ∨
      H (f - 1) j < H e j ∧ H (f - 1) l < H e l ∧ H e l < H e j)
  have irrefl (j : ι) : ¬ ahead j j := fun h => by have := h.2; omega
  let rank (j : ι) : ℕ := (Finset.univ.filter (ahead j)).card
  have hrank (j : ι) : rank j < Fintype.card ι :=
    Finset.card_lt_univ_of_notMem (x := j) (by simp [irrefl])
  let H' (x : ℤ) (j : ι) : ℤ :=
    if e ≤ x ∧ x < f then if x ≤ e + rank j then H e j else H (f - 1) j else H x j
  have same (x : ℤ) (hx : x ≤ e ∨ f - 1 ≤ x) : H' x = H x := by
    funext j
    have := hrank j
    dsimp only [H']
    split_ifs
    · rw [show x = e by omega]
    · rw [show x = f - 1 by omega]
    · rfl
  refine ⟨H', ⟨fun j x hx => ?_, fun j x hx => ?_, fun j l hjl x h₁ h₂ h₃ h₄ => ?_⟩, same,
    fun x hx hxf => ?_⟩
  · have := ha j
    dsimp only [H']
    split_ifs <;> exact W.start j _ (by omega)
  · have := hb j
    dsimp only [H']
    split_ifs <;> exact W.stop j _ (by omega)
  · by_cases hz : e < x ∧ x < f
    · have main {j l : ι} (hjl : j ≠ l) (hj : (a j).1 ≤ e ∧ f ≤ (b j).1)
          (hl : (a l).1 ≤ e ∧ f ≤ (b l).1) (h : H e j < H e l) :
          Sep (H' (x - 1) j) (H' x j) (H' (x - 1) l) (H' x l) := by
        have h' : ∀ y, e ≤ y → y < f → H y j < H y l := by
          intro y hy
          induction y, hy using Int.leInduction with
          | base => exact fun _ => h
          | succ y hy ih =>
            intro hyf
            have := ih (by omega)
            have := W.sep j l hjl (y + 1) (by omega) (by omega) (by omega) (by omega)
            rw [add_sub_cancel_right] at this
            unfold Sep at this
            omega
        replace h' := h' (f - 1) (by omega) (by omega)
        have up : H (f - 1) j < H e l ∨ rank l < rank j := or_iff_not_imp_left.2 fun _ =>
          card_filter_lt (fun m hm => ⟨hm.1, by have := hm.2; omega⟩) (Finset.mem_univ l)
            ⟨hl, by omega⟩ (irrefl l)
        have down : H e j < H (f - 1) l ∨ rank j < rank l := or_iff_not_imp_left.2 fun _ =>
          card_filter_lt (fun m hm => ⟨hm.1, by have := hm.2; omega⟩) (Finset.mem_univ j)
            ⟨hj, by omega⟩ (irrefl j)
        refine Or.inl ?_
        dsimp only [H']
        split_ifs <;> omega
      have hj : (a j).1 ≤ e ∧ f ≤ (b j).1 := by have := ha j; have := hb j; omega
      have hl : (a l).1 ≤ e ∧ f ≤ (b l).1 := by have := ha l; have := hb l; omega
      have h := W.sep j l hjl (e + 1) (by omega) (by omega) (by omega) (by omega)
      rw [add_sub_cancel_right] at h
      rcases h with h | h
      · exact main hjl hj hl h.1
      · exact Or.symm (main hjl.symm hl hj h.1)
    · rw [same x (by omega), same (x - 1) (by omega)]
      exact W.sep j l hjl x h₁ h₂ h₃ h₄
  · funext j
    have := hrank j
    dsimp only [H']
    split_ifs <;> first | rfl | omega

/-- The paths can be rerouted so that all bends lie in the columns of a set of quadratic size. -/
private theorem Wiring.fewBends (W : Wiring a b H) :
    ∃ (X : Finset ℤ) (H' : ℤ → ι → ℤ), X.card ≤ 2 * Fintype.card ι * (Fintype.card ι + 1) ∧
      (∀ j, (a j).1 ∈ X ∧ (b j).1 ∈ X) ∧ Wiring a b H' ∧ ∀ x ∉ X, H' x = H' (x - 1) := by
  classical
  let E := Finset.univ.image (fun j => (a j).1) ∪ Finset.univ.image fun j => (b j).1
  have ha (j : ι) : (a j).1 ∈ E := by simp [E]
  have hb (j : ι) : (b j).1 ∈ E := by simp [E]
  have tidy (D : Finset ℤ) (hD : D ⊆ E) : ∃ H', Wiring a b H' ∧ ∀ e ∈ D, ∀ x,
      e + Fintype.card ι < x → (∀ z ∈ E, z ≤ e ∨ x < z) → H' x = H' (x - 1) := by
    induction D using Finset.induction_on with
    | empty => exact ⟨H, W, by simp⟩
    | @insert e D he ih =>
      obtain ⟨heE, hD⟩ := Finset.insert_subset_iff.1 hD
      obtain ⟨H₁, W₁, h₁⟩ := ih hD
      by_cases hn : ∃ f ∈ E, e < f
      · obtain ⟨f, hf, hef, hmin⟩ := Finset.exists_next_right hn
        by_cases hlong : e + Fintype.card ι < f
        · obtain ⟨H₂, W₂, same, flat⟩ := W₁.reroute hlong
            (fun j => (le_or_gt _ _).imp_right (hmin _ (ha j)))
            fun j => (le_or_gt _ _).imp_right (hmin _ (hb j))
          refine ⟨H₂, W₂, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun x hx hE => ?_,
            fun d hd x hx hE => ?_⟩⟩
          · exact flat x hx (by have := hE f hf; omega)
          · have : d ≠ e := fun h => he (h ▸ hd)
            have := hE e heE
            have := hmin d (hD hd)
            rw [same x (by omega), same (x - 1) (by omega)]
            exact h₁ d hd x hx hE
        · exact ⟨H₁, W₁, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun x hx hE => by
            have := hE f hf; omega, h₁⟩⟩
      · refine ⟨H₁, W₁, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun x hx hE => funext fun j => ?_, h₁⟩⟩
        have : (b j).1 ≤ e := not_lt.1 fun h => hn ⟨_, hb j, h⟩
        rw [W₁.stop j x (by omega), W₁.stop j (x - 1) (by omega)]
  obtain ⟨H', W', h'⟩ := tidy E subset_rfl
  let X := (E ×ˢ Finset.range (Fintype.card ι + 1)).image fun p => p.1 + (p.2 : ℤ)
  have hX (e : ℤ) (he : e ∈ E) (t : ℕ) (ht : t ≤ Fintype.card ι) : e + t ∈ X :=
    Finset.mem_image.2 ⟨(e, t), by simp [he]; omega, rfl⟩
  refine ⟨X, H', ?_, fun j => ⟨by simpa using hX _ (ha j) 0 (by omega),
    by simpa using hX _ (hb j) 0 (by omega)⟩, W', fun x hx => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, two_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  · by_cases hn : ∃ e ∈ E, e < x + 1
    · obtain ⟨e, he, hex, hmax⟩ := Finset.exists_next_left hn
      refine h' e he x ?_ fun z hz => ?_
      · by_contra hlt
        have := hX e he (x - e).toNat (by omega)
        rw [show e + ((x - e).toNat : ℤ) = x by omega] at this
        exact hx this
      · exact (le_or_gt z x).imp_left fun h => hmax z hz (by omega)
    · funext j
      have : ¬ (a j).1 < x + 1 := fun h => hn ⟨_, ha j, h⟩
      rw [W'.start j x (by omega), W'.start j (x - 1) (by omega)]

/-- The paths can be rerouted with bounded heights and without new bends. -/
private theorem Wiring.bounded (W : Wiring a b H) {B : ℕ}
    (ha : ∀ j, |(a j).1| ≤ B ∧ |(a j).2| ≤ B) (hb : ∀ j, |(b j).1| ≤ B ∧ |(b j).2| ≤ B) :
    ∃ H', Wiring a b H' ∧ (∀ x y, H x = H y → H' x = H' y) ∧
      ∀ x j, |H' x j| ≤ B + (2 * B + 2) * Fintype.card ι := by
  classical
  let S := (Finset.Icc (-(B : ℤ) - 1) B ×ˢ Finset.univ).image fun p => H p.1 p.2
  have hS : S.card ≤ (2 * B + 2) * Fintype.card ι := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Int.card_Icc, Finset.card_univ]
    exact Nat.mul_le_mul_right _ (by omega)
  have mem (x : ℤ) (j : ι) (hx : -(B : ℤ) - 1 ≤ x) (hx' : x ≤ B) : H x j ∈ S :=
    Finset.mem_image.2 ⟨(x, j), by simp [hx, hx'], rfl⟩
  -- Move the heights outside `[-B, B]` as close to it as their order allows.
  let up (h : ℤ) : ℕ := (S.filter fun s => (B : ℤ) < s ∧ s ≤ h).card
  let down (h : ℤ) : ℕ := (S.filter fun s => h ≤ s ∧ s < -(B : ℤ)).card
  let φ (h : ℤ) : ℤ := if (B : ℤ) < h then B + up h else if h < -B then -B - down h else h
  have fix (h : ℤ) (hh : |h| ≤ B) : φ h = h := by
    have := abs_le.1 hh
    dsimp only [φ]
    split_ifs <;> omega
  have mono (s t : ℤ) (hs : s ∈ S) (ht : t ∈ S) (h : s < t) : φ s < φ t := by
    have h₁ : t ≤ B ∨ up s < up t := or_iff_not_imp_left.2 fun _ =>
      card_filter_lt (fun m hm => by omega) ht (by omega) (by omega)
    have h₂ : -(B : ℤ) ≤ s ∨ down t < down s := or_iff_not_imp_left.2 fun _ =>
      card_filter_lt (fun m hm => by omega) hs (by omega) (by omega)
    dsimp only [φ]
    split_ifs <;> omega
  refine ⟨fun x j => φ (H x j), ⟨fun j x hx => ?_, fun j x hx => ?_,
    fun j l hjl x h₁ h₂ h₃ h₄ => ?_⟩, fun x y h => by simp only [h], fun x j => ?_⟩
  · rw [W.start j x hx, fix _ (ha j).2]
  · rw [W.stop j x hx, fix _ (hb j).2]
  · have hx := abs_le.1 (ha j).1
    have hx' := abs_le.1 (hb j).1
    have m₁ := mem (x - 1) j (by omega) (by omega)
    have m₂ := mem x j (by omega) (by omega)
    have m₃ := mem (x - 1) l (by omega) (by omega)
    have m₄ := mem x l (by omega) (by omega)
    exact (W.sep j l hjl x h₁ h₂ h₃ h₄).imp
      (.imp (mono _ _ m₁ m₃) (.imp (mono _ _ m₁ m₄) (.imp (mono _ _ m₂ m₃) (mono _ _ m₂ m₄))))
      (.imp (mono _ _ m₃ m₁) (.imp (mono _ _ m₃ m₂) (.imp (mono _ _ m₄ m₁) (mono _ _ m₄ m₂))))
  · have h₁ : up (H x j) ≤ S.card := Finset.card_filter_le _ _
    have h₂ : down (H x j) ≤ S.card := Finset.card_filter_le _ _
    zify at hS h₁ h₂
    rw [abs_le]
    dsimp only [φ]
    split_ifs <;> constructor <;> linarith

end

/-! ### Every yes-instance has a short certificate -/

/-- A coordinate that stands for `z`. -/
private def enc (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)

private theorem val_enc (z : ℤ) : val (enc z) = z := Int.toNat_sub_toNat_neg z

/-- A yes-instance whose coordinates are at most `B` in absolute value has a certificate with
polynomially many steps and coordinates bounded in terms of `B`. -/
private theorem complete {i : PlanarInterconnectionGridInstance} (hw : WellFormed i)
    (hf : MonotonePlanarInterconnectionGridFeasible i) {B : ℕ}
    (hB : ∀ l ∈ i, (|val l.1.1| ≤ B ∧ |val l.1.2| ≤ B) ∧ |val l.2.1| ≤ B ∧ |val l.2.2| ≤ B) :
    ∃ T : List Row, Accept i T ∧
      T.length ≤ i.length + i.length * (2 * i.length * (i.length + 1)) ∧
      ∀ r ∈ T, r.1 ∈ i ∧ ∃ x y x' y', r.2 = ((enc x, enc y), enc x', enc y') ∧
        ∀ z ∈ [x, y, x', y'], |z| ≤ B + (2 * B + 2) * i.length := by
  classical
  obtain ⟨hne, hdis⟩ := List.nodup_flatMap.1 hw
  have hi : i.Nodup := hdis.imp fun {l m} h he => h (a := toSite l.1) (by simp) (by simp [he])
  have inj := List.nodup_iff_injective_get.1 hi
  obtain ⟨paths, hp, hd⟩ := hf
  -- Read every path from its left end `a j` to its right end `b j`.
  have ends (j : Fin i.length) : ∃ (p q : EncodedPoint) (h : ℤ → ℤ),
      (p = (i.get j).1 ∧ q = (i.get j).2 ∨ p = (i.get j).2 ∧ q = (i.get j).1) ∧
      val p.1 ≤ val q.1 ∧ (∀ x < val p.1, h x = val p.2) ∧ (∀ x, val q.1 ≤ x → h x = val q.2) ∧
      ∀ z : Site 2, val p.1 ≤ z 0 → z 0 ≤ val q.1 → Between (h (z 0 - 1)) (h (z 0)) (z 1) →
        z ∈ (paths j).support := by
    rcases (isHorizontallyMonotone_iff _).1 (hp j).2 with h | h
    · exact ⟨_, _, level (paths j), .inl ⟨rfl, rfl⟩, level_spec _ h⟩
    · have h := level_spec _ h
      simp only [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
      exact ⟨_, _, level (paths j).reverse, .inr ⟨rfl, rfl⟩, h⟩
  choose p q h hpq hle hstart hstop hmem using ends
  let a (j : Fin i.length) : ℤ × ℤ := (val (p j).1, val (p j).2)
  let b (j : Fin i.length) : ℤ × ℤ := (val (q j).1, val (q j).2)
  have W : Wiring a b fun x j => h j x := ⟨hstart, hstop, fun j l hjl x h₁ h₂ h₃ h₄ =>
    sep_iff.2 fun y hy => hd j l hjl (hmem j ![x, y] h₁ h₂ hy.1) (hmem l ![x, y] h₃ h₄ hy.2)⟩
  have hab (j : Fin i.length) :
      (|(a j).1| ≤ B ∧ |(a j).2| ≤ B) ∧ |(b j).1| ≤ B ∧ |(b j).2| ≤ B := by
    have := hB _ (i.get_mem j)
    rcases hpq j with ⟨e, e'⟩ | ⟨e, e'⟩
    · simpa only [a, b, e, e'] using this
    · simpa only [a, b, e, e'] using this.symm
  obtain ⟨X, H₁, hX, hends, W₁, flat₁⟩ := W.fewBends
  obtain ⟨H, W₂, hH, hbound⟩ := W₁.bounded (fun j => (hab j).1) fun j => (hab j).2
  rw [Fintype.card_fin] at hX hbound
  -- The column of `X` after `x`; the heights do not change before it.
  have next (x : ℤ) : ∃ x', (∃ z ∈ X, x < z) → (x' ∈ X ∧ x < x' ∧ ∀ z ∈ X, x < z → x' ≤ z) ∧
      ∀ c, x ≤ c → c < x' → H c = H x := by
    by_cases hx : ∃ z ∈ X, x < z
    · obtain ⟨x', hx', hlt, hmin⟩ := Finset.exists_next_right hx
      refine ⟨x', fun _ => ⟨⟨hx', hlt, hmin⟩, fun c hc => ?_⟩⟩
      induction c, hc using Int.leInduction with
      | base => exact fun _ => rfl
      | succ c hc ih =>
        intro hlt'
        rw [hH _ _ (flat₁ (c + 1) fun hm => by have := hmin _ hm (by omega); omega),
          add_sub_cancel_right]
        exact ih (by omega)
    · exact ⟨x, fun h => (hx h).elim⟩
  choose nx hnx using next
  -- The step of path `j` that reaches the column `x'` from the column `x`.
  let row (j : Fin i.length) (x x' : ℤ) : Row :=
    (i.get j, (enc x, enc (H (x' - 1) j)), enc x', enc (H x' j))
  let F := Finset.univ.image (fun j => row j (a j).1 (a j).1) ∪
    ((Finset.univ ×ˢ X).filter fun p => (a p.1).1 ≤ p.2 ∧ p.2 < (b p.1).1).image
      fun p => row p.1 p.2 (nx p.2)
  have mem (r : Row) : r ∈ F.toList ↔ (∃ j, row j (a j).1 (a j).1 = r) ∨
      ∃ j x, (x ∈ X ∧ (a j).1 ≤ x ∧ x < (b j).1) ∧ row j x (nx x) = r := by
    simp [F]
  have form (r : Row) (hr : r ∈ F.toList) : ∃ j x x', r = row j x x' ∧ x ≤ x' ∧ x' ∈ X ∧
      ((a j).1 ≤ x ∧ x' ≤ (b j).1) ∧ ∀ c, x ≤ c → c < x' → H c j = H (x' - 1) j := by
    rcases (mem r).1 hr with ⟨j, rfl⟩ | ⟨j, x, ⟨hx, h₁, h₂⟩, rfl⟩
    · exact ⟨j, _, _, rfl, le_rfl, (hends j).1, ⟨le_rfl, hle j⟩, fun c h₁ h₂ => by omega⟩
    · obtain ⟨⟨m, hlt, hmin⟩, hc⟩ := hnx x ⟨_, (hends j).2, h₂⟩
      exact ⟨j, x, _, rfl, hlt.le, m, ⟨h₁, hmin _ (hends j).2 h₂⟩, fun c h₁ h₂ => by
        rw [hc c h₁ h₂, hc (nx x - 1) (by omega) (by omega)]⟩
  have follows (j : Fin i.length) : Follows F.toList (i.get j) (p j) (q j) := by
    refine ⟨⟨_, (mem _).2 (.inl ⟨j, rfl⟩), rfl, val_enc _, ?_⟩, fun r hr hrl => ?_⟩
    · exact (val_enc _).trans (W₂.start j _ (by omega))
    · obtain ⟨l, x, x', rfl, hxx, hx', ⟨h₁, h₂⟩, -⟩ := form r hr
      obtain rfl := inj hrl
      simp only [row, val_enc, Same]
      refine ⟨hxx, h₂, h₂.eq_or_lt.imp (fun he => ⟨he, W₂.stop l _ he.ge⟩) fun hlt => ?_⟩
      obtain ⟨⟨m, hlt', hmin⟩, hc⟩ := hnx x' ⟨_, (hends l).2, hlt⟩
      refine ⟨_, (mem _).2 (.inr ⟨l, x', ⟨hx', h₁.trans hxx, hlt⟩, rfl⟩), rfl, ?_⟩
      simp only [row, val_enc, true_and]
      exact ⟨by rw [hc (nx x' - 1) (by omega) (by omega)], hlt'⟩
  have inside (j : Fin i.length) {x x' : ℤ} (hj : (a j).1 ≤ x ∧ x' ≤ (b j).1) (hxx : x ≤ x')
      (hc : ∀ c, x ≤ c → c < x' → H c j = H (x' - 1) j) {c d : ℤ} (h : OnRow (row j x x') c d) :
      ((a j).1 ≤ c ∧ c ≤ (b j).1) ∧ Between (H (c - 1) j) (H c j) d := by
    simp only [OnRow, OnStep, row, val_enc, Between] at h ⊢
    have := hc c
    rcases eq_or_ne c x' with rfl | hne <;> omega
  refine ⟨F.toList, ⟨hi, fun l hl => ⟨?_, ?_⟩, fun r hr t ht => ?_⟩, ?_, fun r hr => ?_⟩
  · simpa [same_iff] using hne l hl
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hl
    have := follows j
    rcases hpq j with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] at this
    · exact Or.inl this
    · exact Or.inr this
  · obtain ⟨j, x, x', rfl, hxx, -, hj, hc⟩ := form r hr
    obtain ⟨l, u, u', rfl, huu, -, hl, hc'⟩ := form t ht
    refine or_iff_not_imp_left.2 fun hjl => apart_iff.2 fun c d ⟨h₁, h₂⟩ => ?_
    obtain ⟨hj', h₁⟩ := inside j hj hxx hc h₁
    obtain ⟨hl', h₂⟩ := inside l hl huu hc' h₂
    exact sep_iff.1 (W₂.sep j l (fun h => hjl (congrArg i.get h)) c hj'.1 hj'.2 hl'.1 hl'.2) _
      ⟨h₁, h₂⟩
  · rw [Finset.length_toList]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by simp)
    · refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ hX
  · obtain ⟨j, x, x', rfl, hxx, -, hj, -⟩ := form r hr
    have h₁ := abs_le.1 (hab j).1.1
    have h₂ := abs_le.1 (hab j).2.1
    have hle : (B : ℤ) ≤ B + (2 * B + 2) * i.length := le_add_of_nonneg_right (by positivity)
    have hx (c : ℤ) (h₃ : (a j).1 ≤ c) (h₄ : c ≤ (b j).1) :
        |c| ≤ B + (2 * B + 2) * i.length := (abs_le.2 ⟨by omega, by omega⟩).trans hle
    refine ⟨i.get_mem j, x, _, x', _, rfl, ?_⟩
    simpa using ⟨hx x hj.1 (hxx.trans hj.2), hbound _ j, hx x' (hj.1.trans hxx) hj.2, hbound _ j⟩

/-! ### The verifier -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.ComplexityTheory.PolyTime (len_pair)
open MinimumSpanningTreeDeletingKEdges (Bits Reads Tests pack_ok)
open MaximumWeightConnectedSubgraph (length_encode_list_le size_decodeNat_le)

section

variable {A : Type} [BitstringEncoding A] {u v : A → ℕ × ℕ} {p q : A → EncodedPoint}
  {s t : A → Step}

private theorem testOr {P Q : A → Prop} (h : Tests P) (k : Tests Q) : Tests fun a => P a ∨ Q a :=
  (h.neg.and k.neg).neg.congr fun _ => by tauto

private theorem testLt (hu : Reads u) (hv : Reads v) : Tests fun a => val (u a) < val (v a) := by
  have add {f g : A → ℕ} (hf : Reads f) (hg : Reads g) : Reads fun a => f a + g a := by
    obtain ⟨_, hF, h⟩ := hf
    obtain ⟨_, hG, k⟩ := hg
    refine ⟨_, polyEncodeAdd hF hG, fun hx => ?_⟩
    rw [Option.some.inj (h hx), Option.some.inj (k hx)]
    exact bitDecode_bitEncode _
  exact ((add hu.fst hv.snd).lt (add hv.fst hu.snd)).congr fun _ => by unfold val; omega

private theorem testLe (hu : Reads u) (hv : Reads v) : Tests fun a => val (u a) ≤ val (v a) :=
  (testLt hv hu).neg.congr fun _ => not_lt

private theorem testSame (hp : Reads p) (hq : Reads q) : Tests fun a => Same (p a) (q a) :=
  (((testLe hp.fst hq.fst).and (testLe hq.fst hp.fst)).and
    ((testLe hp.snd hq.snd).and (testLe hq.snd hp.snd))).congr fun _ => by unfold Same; omega

private theorem testEq (hs : Reads s) (ht : Reads t) : Tests fun a => s a = t a := by
  have nat {u v : A → ℕ × ℕ} (hu : Reads u) (hv : Reads v) : Tests fun a => u a = v a :=
    ((hu.fst.eq hv.fst).and (hu.snd.eq hv.snd)).congr fun _ => Prod.ext_iff.symm
  have point {p q : A → EncodedPoint} (hp : Reads p) (hq : Reads q) : Tests fun a => p a = q a :=
    ((nat hp.fst hq.fst).and (nat hp.snd hq.snd)).congr fun _ => Prod.ext_iff.symm
  exact ((point hs.fst ht.fst).and (point hs.snd ht.snd)).congr fun _ => Prod.ext_iff.symm

private theorem testApart (hs : Reads s) (ht : Reads t) : Tests fun a => Apart (s a) (t a) := by
  have sep {u v u' v' : A → ℕ × ℕ} (hu : Reads u) (hv : Reads v) (hu' : Reads u')
      (hv' : Reads v') : Tests fun a => Sep (val (u a)) (val (v a)) (val (u' a)) (val (v' a)) :=
    testOr ((testLt hu hu').and ((testLt hu hv').and ((testLt hv hu').and (testLt hv hv'))))
      ((testLt hu' hu).and ((testLt hu' hv).and ((testLt hv' hu).and (testLt hv' hv))))
  have x₀ := hs.fst.fst
  have y₀ := hs.fst.snd
  have x₁ := hs.snd.fst
  have y₁ := hs.snd.snd
  have u₀ := ht.fst.fst
  have v₀ := ht.fst.snd
  have u₁ := ht.snd.fst
  have v₁ := ht.snd.snd
  exact ((testOr (sep x₀ x₁ u₀ u₁) (sep y₀ y₀ v₀ v₀)).and
      (testOr (sep x₁ x₁ u₀ u₁) (sep y₀ y₁ v₀ v₀))).and
    ((testOr (sep x₀ x₁ u₁ u₁) (sep y₀ y₀ v₀ v₁)).and
      (testOr (sep x₁ x₁ u₁ u₁) (sep y₀ y₁ v₀ v₁)))

private theorem testFollows {T : A → List Row} (hT : Reads T) (hs : Reads s) (hp : Reads p)
    (hq : Reads q) : Tests fun a => Follows (T a) (s a) (p a) (q a) := by
  have r : Reads fun x : A × Row => x.2 := Reads.input.snd
  have t : Reads fun x : (A × Row) × Row => x.2 := Reads.input.snd
  have next := hT.pre.existsMem (r := fun (x : A × Row) t =>
      t.1 = s x.1 ∧ Same x.2.2.2 t.2.1 ∧ val t.2.1.1 < val t.2.2.1)
    ((testEq t.fst hs.pre.pre).and ((testSame r.pre.snd.snd t.snd.fst).and
      (testLt t.snd.fst.fst t.snd.snd.fst)))
  exact (hT.existsMem (r := fun a r => r.1 = s a ∧ Same r.2.1 (p a))
    ((testEq r.fst hs.pre).and (testSame r.snd.fst hp.pre))).and
    (hT.all (r := fun a r => r.1 = s a → val r.2.1.1 ≤ val r.2.2.1 ∧ val r.2.2.1 ≤ val (q a).1 ∧
        (Same r.2.2 (q a) ∨ ∃ t ∈ T a, t.1 = s a ∧ Same r.2.2 t.2.1 ∧ val t.2.1.1 < val t.2.2.1))
      ((testOr (testEq r.fst hs.pre).neg ((testLe r.snd.fst.fst r.snd.snd.fst).and
        ((testLe r.snd.snd.fst hq.pre.fst).and (testOr (testSame r.snd.snd hq.pre) next)))).congr
          fun _ => imp_iff_not_or.symm))

private theorem testAccept :
    Tests fun x : PlanarInterconnectionGridInstance × List Row => Accept x.1 x.2 := by
  have x : Reads fun x : PlanarInterconnectionGridInstance × List Row => x := Reads.input
  have l : Reads fun x : (PlanarInterconnectionGridInstance × List Row) × Step => x.2 :=
    Reads.input.snd
  have r : Reads fun x : (PlanarInterconnectionGridInstance × List Row) × Row => x.2 :=
    Reads.input.snd
  have t : Reads fun x : ((PlanarInterconnectionGridInstance × List Row) × Row) × Row => x.2 :=
    Reads.input.snd
  exact (x.fst.pairwise (testEq Reads.input.fst Reads.input.snd).neg).and
    ((x.fst.all (r := fun x l => ¬ Same l.1 l.2 ∧ (Follows x.2 l l.1 l.2 ∨ Follows x.2 l l.2 l.1))
      ((testSame l.fst l.snd).neg.and
        (testOr (testFollows x.pre.snd l l.fst l.snd) (testFollows x.pre.snd l l.snd l.fst)))).and
    (x.snd.all (r := fun x r => ∀ t ∈ x.2, r.1 = t.1 ∨ Apart r.2 t.2)
      (x.pre.snd.all (r := fun x t => x.2.1 = t.1 ∨ Apart x.2.2 t.2)
        (testOr (testEq r.pre.fst t.fst) (testApart r.pre.snd t.snd)))))

end

/-! ### The length of the certificate -/

/-- The largest number of binary digits among the four numbers of an encoded point. -/
private def digits (p : EncodedPoint) : ℕ :=
  max (max p.1.1.size p.1.2.size) (max p.2.1.size p.2.2.size)

private theorem digits_le_of_decode {x : Bits} {i : PlanarInterconnectionGridInstance}
    (hx : bitDecode x = some i) {l : Step} (hl : l ∈ i) :
    digits l.1 ≤ x.length + 1 ∧ digits l.2 ≤ x.length + 1 := by
  have pair {y : Bits} {u : ℕ × ℕ} (h : bitDecode y = some u) :
      u.1.size ≤ y.length + 1 ∧ u.2.size ≤ y.length + 1 := by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := u.1) (b := u.2) h
    have l₁ := size_decodeNat_le (firstFrame y)
    have l₂ := size_decodeNat_le (afterFrame y)
    rw [Option.some.inj h₁] at l₁
    rw [Option.some.inj h₂] at l₂
    have := length_frames y
    omega
  have point {y : Bits} {p : EncodedPoint} (h : bitDecode y = some p) :
      digits p ≤ y.length + 1 := by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := p.1) (b := p.2) h
    have := pair h₁
    have := pair h₂
    have := length_frames y
    unfold digits
    omega
  have h := sum_le_of_decode (fun l : Step => max (digits l.1) (digits l.2) - 1) (fun y l h => by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := l.1) (b := l.2) h
    have := point h₁
    have := point h₂
    have := length_frames y
    omega) hx
  have := (List.le_sum_of_mem (List.mem_map_of_mem hl)).trans h
  omega

private theorem length_step (s : Step) :
    (bitEncode s).length ≤ 27 * max (digits s.1) (digits s.2) + 13 := by
  have point (p : EncodedPoint) : (bitEncode p).length ≤ 9 * digits p + 4 := by
    unfold digits
    rw [len_pair p.1 p.2, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have := point s.1
  have := point s.2
  rw [len_pair s.1 s.2]
  omega

/-- A yes-instance has a certificate of polynomial length. -/
private theorem short {x : Bits} {i : PlanarInterconnectionGridInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : MonotonePlanarInterconnectionGridFeasible i) :
    ∃ T : List Row, Accept i T ∧ (bitEncode T).length ≤ 1134 * (x.length + 1) ^ 4 := by
  have hn : i.length ≤ x.length := decoded_list_length_le hx
  have small {u : ℕ × ℕ} (h : u.1.size ≤ x.length + 1 ∧ u.2.size ≤ x.length + 1) :
      |val u| ≤ (2 ^ (x.length + 1) : ℕ) := by
    simp only [Nat.size_le] at h
    rw [val, abs_le]
    omega
  obtain ⟨T, hT, hlen, hrow⟩ := complete hw hf (B := 2 ^ (x.length + 1)) fun l hl => by
    obtain ⟨h₁, h₂⟩ := digits_le_of_decode hx hl
    unfold digits at h₁ h₂
    exact ⟨⟨small (by omega), small (by omega)⟩, small (by omega), small (by omega)⟩
  have size {z : ℤ}
      (hz : |z| ≤ (2 ^ (x.length + 1) : ℕ) + (2 * (2 ^ (x.length + 1) : ℕ) + 2) * i.length) :
      (enc z).1.size ≤ 2 * x.length + 3 ∧ (enc z).2.size ≤ 2 * x.length + 3 := by
    have h₁ : i.length < 2 ^ x.length := hn.trans_lt x.length.lt_two_pow_self
    have h₂ : 2 ^ (x.length + 1) + (2 * 2 ^ (x.length + 1) + 2) * i.length <
        2 ^ (2 * x.length + 3) := by
      rw [show 2 ^ (2 * x.length + 3) = 8 * (2 ^ x.length * 2 ^ x.length) by ring, pow_succ]
      generalize 2 ^ x.length = P at h₁
      nlinarith
    have h₃ := abs_le.1 hz
    simp only [Nat.size_le, enc]
    zify at h₂ ⊢
    push_cast at h₃ ⊢
    omega
  refine ⟨T, hT, (length_encode_list_le (162 * x.length + 283) T fun r hr => ?_).trans ?_⟩
  · obtain ⟨hl, x₀, y₀, x₁, y₁, he, hz⟩ := hrow r hr
    simp only [List.forall_mem_cons] at hz
    have h₁ := digits_le_of_decode hx hl
    have h₂ : max (digits r.2.1) (digits r.2.2) ≤ 2 * x.length + 3 := by
      have := size hz.1
      have := size hz.2.1
      have := size hz.2.2.1
      have := size hz.2.2.2.1
      simp only [he, digits]
      omega
    have h₃ := length_step r.1
    have h₄ := length_step r.2
    rw [len_pair r.1 r.2]
    omega
  · generalize x.length = L at *
    have h₁ : T.length ≤ 2 * (L + 1) ^ 3 := by
      refine hlen.trans ?_
      have : i.length * (2 * i.length * (i.length + 1)) ≤ L * (2 * L * (L + 1)) := by gcongr
      nlinarith [sq_nonneg L]
    calc T.length * (2 * (162 * L + 283) + 1)
        ≤ 2 * (L + 1) ^ 3 * (567 * (L + 1)) := Nat.mul_le_mul h₁ (by omega)
      _ = 1134 * (L + 1) ^ 4 := by ring

/-- **PLANAR INTERCONNECTION ON A GRID with horizontally monotone paths belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem monotonePlanarInterconnectionGrid_mem_NP :
    monotonePlanarInterconnectionGridDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨F, hF, spec⟩ := testAccept
  let verify (q : Bits × Bits) := (bitDecode (α := PlanarInterconnectionGridInstance) q.1).isSome &&
    (bitDecode (α := List Row) q.2).isSome && F (delimit q.1 ++ q.2)
  have poly : IsPolyTime verify := by
    have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
    have step := polyDecodable_prod (polyDecodable_prod pair pair) (polyDecodable_prod pair pair)
    have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    refine polyFromRaw (combine Bool.and (combine Bool.and (polyDecodable_list step _ hx)
      (polyDecodable_list (polyDecodable_prod step step) _ hw)) ((polyPack hx hw).comp hF)) ?_
    rintro ⟨x, w⟩
    simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
      Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
      verify]
  refine ⟨Polynomial.C 1134 * (Polynomial.X + 1) ^ 4, verify, poly, fun x => ?_⟩
  cases hx : bitDecode (α := PlanarInterconnectionGridInstance) x with
  | none => simp [monotonePlanarInterconnectionGridDec, hx, verify]
  | some i =>
    simp only [monotonePlanarInterconnectionGridDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨T, hT, hl⟩ := short hx hw hf
      refine ⟨bitEncode T, by simpa using hl, ?_⟩
      simpa [verify, hx] using (spec (pack_ok hx (bitDecode_bitEncode T))).2 hT
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some T => exact sound ((spec (pack_ok hx hw)).1 (by simpa [verify, hx, hw] using hv))

end MetaMathlibExt.Complexity.NPComplete.MonotonePlanarInterconnectionGrid
