/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivisionDefs
public import CSLibExt.Complexity.NPComplete.TwoSubdivisionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Combinatorics.SimpleGraph.EdgeSubdivision
import MathlibExt.Combinatorics.SimpleGraph.ForestLeafSubsets
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to feedback vertex set on planar 2-subdivisions

Subdivide one edge at a time. The hereditary leaf criterion for forests lets us transfer
feedback sets without constructing walks. In the drawing choose a fresh point on the edge:
even an isolated vertex may occupy its midpoint. Apply the step twice to each edge of a
well-formed output of the planar bipartite reduction. The output is planar even on
no-instances, so the same map also reduces SAT to the problem without the planarity test.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivisionPlanar

open FeedbackVertexSet (FeedbackVertexSetInstance Graph FeedbackVertexSetFeasible)
open MinimumCutLinearArrangementTwoSubdivisionPlanar (IsTwoSubdivision twoSubdivisionEdges)
open SimpleGraph

/-- Well-formedness of an instance: a well-formed FEEDBACK VERTEX SET instance with
`0 < K ≤ |V|` whose graph is a 2-subdivision and planar. -/
@[expose] public def WellFormed (i : FeedbackVertexSetInstance) : Prop :=
  FeedbackVertexSet.WellFormed i ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧ IsTwoSubdivision (Graph i) ∧
    (Graph i).IsPlanar

open Classical in
/-- FEEDBACK VERTEX SET on 2-subdivision ∩ planar graphs as a decision problem over
bitstrings. -/
@[expose] public noncomputable def feedbackVertexSetTwoSubdivisionPlanarDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := FeedbackVertexSetInstance) x with
  | some i => decide (WellFormed i ∧ FeedbackVertexSetFeasible i)
  | none => false

section Forest

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {i : V → W}

-- State the hereditary leaf test in the ambient type rather than the surviving subtype.
private theorem forest_iff [fv : Fintype V] [dv : DecidableEq V] (S : Finset V) :
    (G.induce (↑Sᶜ : Set V)).IsAcyclic ↔
      ∀ P : V → Prop, (∀ x, P x → x ∉ S) → (∃ x, P x) →
        ∃ x, P x ∧ ∀ y z, P y → P z → G.Adj x y → G.Adj x z → y = z := by
  classical
  let U := (↑Sᶜ : Set V)
  rw [isAcyclic_iff_leafSubsets]
  constructor
  · rintro h P hout ⟨x, hx⟩
    let A := Finset.univ.filter (fun u : U => P u.val)
    have mem (u : U) : u ∈ A ↔ P u.val := by simp [A]
    obtain ⟨a, ha, one⟩ := h A (Finset.subset_univ _)
      ⟨⟨x, Finset.mem_compl.mpr (hout x hx)⟩, (mem _).mpr hx⟩
    refine ⟨a.val, (mem a).mp ha, fun y z hy hz ay az => ?_⟩
    exact congrArg Subtype.val (one ⟨y, Finset.mem_compl.mpr (hout y hy)⟩ ((mem _).mpr hy)
      ⟨z, Finset.mem_compl.mpr (hout z hz)⟩ ((mem _).mpr hz) ay az)
  · rintro h A _ ⟨x, hx⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, one⟩ := h (fun v => ∃ u ∈ A, u.val = v)
      (by rintro _ ⟨u, _, rfl⟩; exact Finset.mem_compl.mp u.property) ⟨_, x, hx, rfl⟩
    exact ⟨a, ha, fun b hb c hc ab ac =>
      Subtype.ext (one _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ ab ac)⟩

-- In a subset without a leaf, the new vertex, if present, must see both endpoints.
private theorem lift_forest [fv : Fintype V] [dv : DecidableEq V] [fw : Fintype W]
    [dw : DecidableEq W] (step : IsSubdivisionStep G H i) {S : Finset V}
    (h : (G.induce (↑Sᶜ : Set V)).IsAcyclic) :
    (H.induce (↑(S.image i)ᶜ : Set W)).IsAcyclic := by
  obtain ⟨inj, u, v, z, uv, ran, old, fresh⟩ := step
  have ends {w} (hw : H.Adj z w) : w = i u ∨ w = i v := by
    obtain ⟨b, rfl⟩ := (ran w).mpr hw.ne.symm
    exact ((fresh b).mp hw).imp (congrArg i) (congrArg i)
  rw [forest_iff]
  intro P out ne
  by_cases ht : P z → P (i u) ∧ P (i v)
  · have nonempty : ∃ a, P (i a) := by
      obtain ⟨w, hw⟩ := ne
      by_cases e : w = z
      · exact ⟨u, (ht (e ▸ hw)).1⟩
      obtain ⟨a, rfl⟩ := (ran w).mpr e
      exact ⟨a, hw⟩
    obtain ⟨a, ha, one⟩ := (forest_iff S).mp h (fun a => P (i a))
      (fun a hp hmem => out _ hp (Finset.mem_image_of_mem i hmem)) nonempty
    have project (w) (hw : P w) (aw : H.Adj (i a) w) :
        ∃ b, P (i b) ∧ G.Adj a b ∧ (w = z ↔ s(a, b) = s(u, v)) ∧ (w ≠ z → w = i b) := by
      by_cases e : w = z
      · subst w
        rcases (fresh a).mp aw.symm with rfl | rfl
        · exact ⟨v, (ht hw).2, uv, by simp, by simp⟩
        · exact ⟨u, (ht hw).1, uv.symm, by simp [Sym2.eq_swap], by simp⟩
      obtain ⟨b, rfl⟩ := (ran w).mpr e
      obtain ⟨ab, diff⟩ := (old _ _).mp aw
      exact ⟨b, hw, ab, iff_of_false e diff, fun _ => rfl⟩
    refine ⟨i a, ha, fun y w hy hw ay aw => ?_⟩
    obtain ⟨b, hb, ab, ey, iy⟩ := project y hy ay
    obtain ⟨c, hc, ac, ew, iw⟩ := project w hw aw
    obtain rfl := one _ _ hb hc ab ac
    grind
  · push Not at ht
    refine ⟨z, ht.1, fun y w hy hw zy zw => ?_⟩
    have := ends zy
    have := ends zw
    grind

-- Charge a deleted subdivision vertex to one original endpoint. When testing a subset
-- of the surviving old vertices, include the new vertex exactly if both endpoints occur.
private theorem lower_forest [fv : Fintype V] [dv : DecidableEq V] [fw : Fintype W]
    [dw : DecidableEq W] (step : IsSubdivisionStep G H i) {T : Finset W}
    (h : (H.induce (↑Tᶜ : Set W)).IsAcyclic) :
    ∃ S : Finset V, S.card ≤ T.card ∧ (G.induce (↑Sᶜ : Set V)).IsAcyclic := by
  classical
  obtain ⟨inj, u, v, z, uv, ran, old, fresh⟩ := step
  have miss : z ∉ Set.range i := fun hz => (ran _).mp hz rfl
  let charge := Function.extend i id (fun _ => u)
  have ch (a : V) : charge (i a) = a := inj.extend_apply _ _ _
  have cz : charge z = u := Function.extend_apply' _ _ _ miss
  refine ⟨T.image charge, Finset.card_image_le, (forest_iff _).mpr ?_⟩
  rintro P out ⟨x, hx⟩
  let Q := Function.extend i P (fun _ => P u ∧ P v)
  have qi (a : V) : Q (i a) = P a := inj.extend_apply _ _ _
  have qz : Q z = (P u ∧ P v) := Function.extend_apply' _ _ _ miss
  have safe (w) (hw : Q w) : w ∉ T := by
    intro hwT
    have m := Finset.mem_image_of_mem charge hwT
    by_cases e : w = z
    · subst w
      rw [cz] at m
      exact out _ (qz ▸ hw : P u ∧ P v).1 m
    obtain ⟨a, rfl⟩ := (ran w).mpr e
    rw [ch] at m
    exact out a ((qi a).mp hw) m
  obtain ⟨w, hw, one⟩ := (forest_iff T).mp h Q safe ⟨i x, (qi x).mpr hx⟩
  have wz : w ≠ z := by
    rintro rfl
    rw [qz] at hw
    exact uv.ne (inj (one _ _ ((qi u).mpr hw.1) ((qi v).mpr hw.2)
      ((fresh u).mpr (.inl rfl)) ((fresh v).mpr (.inr rfl))))
  obtain ⟨a, rfl⟩ := (ran w).mpr wz
  have neighbor (b) (hb : P b) (ab : G.Adj a b) :
      ∃ y, Q y ∧ H.Adj (i a) y ∧ (y = z ∧ s(a, b) = s(u, v) ∨ y = i b) := by
    by_cases eq : s(a, b) = s(u, v)
    · refine ⟨z, ?_, ?_, .inl ⟨rfl, eq⟩⟩
      · rw [qz]
        have ha := (qi a).mp hw
        rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ha, hb⟩
        · exact ⟨hb, ha⟩
      · exact ((fresh a).mpr ((Sym2.eq_iff.mp eq).imp And.left And.left)).symm
    exact ⟨i b, (qi b).mpr hb, (old _ _).mpr ⟨ab, eq⟩, .inr rfl⟩
  refine ⟨a, (qi a).mp hw, fun b c hb hc ab ac => ?_⟩
  obtain ⟨y, hy, ay, ey⟩ := neighbor b hb ab
  obtain ⟨t, ht, at', et⟩ := neighbor c hc ac
  obtain rfl := one _ _ hy ht ay at'
  have nb : i b ≠ z := (ran _).mp ⟨b, rfl⟩
  have nc : i c ≠ z := (ran _).mp ⟨c, rfl⟩
  rcases ey with ⟨rfl, eb⟩ | rfl <;> rcases et with ⟨e, ec⟩ | e
  · exact Sym2.congr_right.mp (eb.trans ec.symm)
  · exact (nc e.symm).elim
  · exact (nb e).elim
  · exact inj e

end Forest

section Drawing

private abbrev Point := ℝ × ℝ

-- Split a closed segment at a point outside a prescribed finite set. Each piece
-- contains just its own original endpoint and the pieces meet only at the cut.
private theorem cut {a b : Point} (ne : a ≠ b) {F : Set Point} (fin : F.Finite) :
    ∃ q ∉ F, (∀ p ∈ Segment a q, p ∈ Segment a b ∧ p ≠ b) ∧
      (∀ p ∈ Segment b q, p ∈ Segment a b ∧ p ≠ a) ∧
      ∀ p ∈ Segment a q, p ∈ Segment b q → p = q := by
  let line (t : ℝ) : Point := (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))
  have inj : Function.Injective line := by
    intro r s h
    by_contra rs
    apply ne
    have e := Prod.mk.inj h
    have first : (r - s) * (b.1 - a.1) = 0 := by linarith [e.1]
    have second : (r - s) * (b.2 - a.2) = 0 := by linarith [e.2]
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp first).resolve_left (sub_ne_zero.mpr rs))).symm
      (sub_eq_zero.mp ((mul_eq_zero.mp second).resolve_left (sub_ne_zero.mpr rs))).symm
  obtain ⟨t, ⟨ht, ht'⟩, fresh⟩ :=
    (Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).exists_notMem_finite (fin.preimage inj.injOn)
  have left (p) (h : p ∈ Segment a (line t)) : ∃ r, 0 ≤ r ∧ r ≤ t ∧ p = line r := by
    obtain ⟨s, hs, hs', h₁, h₂⟩ := h
    refine ⟨s * t, mul_nonneg hs ht.le, mul_le_of_le_one_left ht.le hs', ?_⟩
    apply Prod.ext <;> simp only [line] at h₁ h₂ ⊢ <;> linarith
  have right (p) (h : p ∈ Segment b (line t)) : ∃ r, t ≤ r ∧ r ≤ 1 ∧ p = line r := by
    obtain ⟨s, hs, hs', h₁, h₂⟩ := h
    refine ⟨1 - s * (1 - t), ?_, ?_, ?_⟩
    · linarith [mul_le_of_le_one_left (sub_nonneg.mpr ht'.le) hs']
    · exact sub_le_self _ (mul_nonneg hs (sub_nonneg.mpr ht'.le))
    · apply Prod.ext <;> simp only [line] at h₁ h₂ ⊢ <;> linarith
  refine ⟨line t, fresh, fun p h => ?_, fun p h => ?_, fun p h k => ?_⟩
  · obtain ⟨r, hr, hr', rfl⟩ := left p h
    exact ⟨⟨r, hr, hr'.trans ht'.le, rfl, rfl⟩, fun e => (hr'.trans_lt ht').ne
      (inj (e.trans (by simp [line] : b = line 1)))⟩
  · obtain ⟨r, hr, hr', rfl⟩ := right p h
    exact ⟨⟨r, ht.le.trans hr, hr', rfl, rfl⟩, fun e => (ht.trans_le hr).ne'
      (inj (e.trans (by simp [line] : a = line 0)))⟩
  · obtain ⟨r, _, hr, er⟩ := left p h
    obtain ⟨s, hs, _, es⟩ := right p k
    have eq := inj (er.symm.trans es)
    exact er.trans (congrArg line (le_antisymm hr (hs.trans_eq eq.symm)))

private theorem step_planar {V W : Type} [fv : Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    {i : V → W} (step : IsSubdivisionStep G H i) (planar : G.IsPlanar) : H.IsPlanar := by
  classical
  obtain ⟨inj, u, v, z, uv, ran, old, fresh⟩ := step
  obtain empty | ⟨f, hf, _, meet⟩ := planar
  · exact (empty ⟨u⟩).elim
  obtain ⟨q, hq, left, right, both⟩ := cut (hf.ne uv.ne) (Set.finite_range f)
  let g := Function.extend i f (fun _ => q)
  have gi (a) : g (i a) = f a := inj.extend_apply _ _ _
  have gz : g z = q := Function.extend_apply' _ _ _ (fun h => (ran _).mp h rfl)
  have cases' (x : W) : x = z ∨ ∃ a, i a = x := or_iff_not_imp_left.mpr (ran _).mpr
  have hg : Function.Injective g := by
    intro x y e
    rcases cases' x with rfl | ⟨a, rfl⟩ <;> rcases cases' y with rfl | ⟨b, rfl⟩
    · rfl
    · rw [gz, gi] at e
      exact (hq ⟨b, e.symm⟩).elim
    · rw [gi, gz] at e
      exact (hq ⟨a, e⟩).elim
    · rw [gi, gi] at e
      exact congrArg i (hf e)
  refine .inr ⟨g, hg, fun _ _ h => hg.ne h.ne, ?_⟩
  intro a b c d ab cd ne p hp
  have diff : ({g a, g b} : Set Point) ≠ {g c, g d} := by
    rw [← Set.image_pair, ← Set.image_pair]
    exact (Set.image_injective.mpr hg).ne ne
  let newPart (E : Set Point) :=
    (E = {f u, q} ∧ p ∈ Segment (f u) q) ∨ (E = {f v, q} ∧ p ∈ Segment (f v) q)
  have classify (x y) (xy : H.Adj x y) (onSeg : p ∈ Segment (g x) (g y)) :
      (∃ r s, G.Adj r s ∧ ({r, s} : Set V) ≠ {u, v} ∧
        ({g x, g y} : Set Point) = {f r, f s} ∧ p ∈ Segment (f r) (f s)) ∨ newPart {g x, g y} := by
    have arm (r) (h : H.Adj z (i r)) (onArm : p ∈ Segment (f r) q) : newPart {f r, q} := by
      rcases (fresh _).mp h with rfl | rfl
      · exact .inl ⟨rfl, onArm⟩
      · exact .inr ⟨rfl, onArm⟩
    rcases cases' x with rfl | ⟨r, rfl⟩
    · obtain ⟨s, rfl⟩ := (ran y).mpr xy.ne.symm
      rw [gz, gi] at onSeg
      rw [gz, gi, Set.pair_comm q]
      refine Or.inr (arm s xy ?_)
      obtain ⟨t, ht, ht', hx, hy⟩ := onSeg
      exact ⟨1 - t, by linarith, by linarith, by linarith, by linarith⟩
    · rcases cases' y with rfl | ⟨s, rfl⟩
      · rw [gi, gz] at onSeg ⊢
        exact .inr (arm r xy.symm onSeg)
      · obtain ⟨rs, other⟩ := (old r s).mp xy
        rw [gi, gi] at onSeg ⊢
        exact .inl ⟨r, s, rs, by simpa only [Ne, Set.pair_eq_pair_iff, Sym2.eq_iff] using other,
          rfl, onSeg⟩
  have mixed {r s} (rs : G.Adj r s) (other : ({r, s} : Set V) ≠ {u, v})
      (onSeg : p ∈ Segment (f r) (f s)) {E} (h : newPart E) : p ∈ ({f r, f s} : Set Point) ∩ E := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · obtain ⟨hp', hn⟩ := left p h
      obtain ⟨fst, snd⟩ := meet rs uv other ⟨onSeg, hp'⟩
      exact ⟨fst, .inl (Or.resolve_right snd hn)⟩
    · obtain ⟨hp', hn⟩ := right p h
      obtain ⟨fst, snd⟩ := meet rs uv other ⟨onSeg, hp'⟩
      exact ⟨fst, .inl (Or.resolve_left snd hn)⟩
  rcases classify a b ab hp.1 with ⟨r, s, rs, other, e, h⟩ | h <;>
    rcases classify c d cd hp.2 with ⟨t, w, tw, other', e', k⟩ | k
  · rw [e, e'] at diff ⊢
    apply meet rs tw _ ⟨h, k⟩
    intro eq
    exact diff (by rw [← Set.image_pair, ← Set.image_pair, eq])
  · rw [e]
    exact mixed rs other h k
  · rw [e', Set.inter_comm]
    exact mixed tw other' k h
  · rcases h with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases k with ⟨e', k⟩ | ⟨e', k⟩
    · exact (diff (e.trans e'.symm)).elim
    · simp [e, e', both p h k]
    · simp [e, e', both p k h]
    · exact (diff (e.trans e'.symm)).elim

end Drawing

private abbrev Edges := List (ℕ × ℕ)

-- Insert the vertex numbered n in one listed edge. Simplicity rules out a second
-- copy (in either direction) that would keep the old endpoints adjacent.
private theorem insert_vertex {n a b k : ℕ} {l r : Edges}
    (good : FeedbackVertexSet.WellFormed (n, l ++ (a, b) :: r, k)) :
    FeedbackVertexSet.WellFormed (n + 1, l ++ (a, n) :: (n, b) :: r, k) ∧
      IsSubdivisionStep (Graph (n, l ++ (a, b) :: r, k))
        (Graph (n + 1, l ++ (a, n) :: (n, b) :: r, k)) Fin.castSucc := by
  have before (e) : e ∈ l ++ (a, b) :: r ↔ e = (a, b) ∨ e ∈ l ++ r := by
    rw [List.mem_append, List.mem_cons, List.mem_append]; tauto
  have after (e) : e ∈ l ++ (a, n) :: (n, b) :: r ↔
      e = (a, n) ∨ e = (n, b) ∨ e ∈ l ++ r := by
    rw [List.mem_append, List.mem_cons, List.mem_cons, List.mem_append]; tauto
  obtain ⟨nd, bounds⟩ := good
  obtain ⟨ha, hb, ab, ba⟩ := bounds (a, b) ((before _).mpr (.inl rfl))
  change a < n at ha
  change b < n at hb
  change a ≠ b at ab
  have noRev : (b, a) ∉ l ++ r := fun h => ba ((before _).mpr (.inr h))
  obtain ⟨noDup, nd'⟩ := List.nodup_cons.mp (List.nodup_middle.mp nd)
  have rest {x y} (h : (x, y) ∈ l ++ r) : x < n ∧ y < n ∧ x ≠ y ∧ (y, x) ∉ l ++ r := by
    obtain ⟨hx, hy, hne, hrev⟩ := bounds _ ((before _).mpr (.inr h))
    exact ⟨hx, hy, hne, fun he => hrev ((before _).mpr (.inr he))⟩
  have outL (x) : (n, x) ∉ l ++ r := fun h => (rest h).1.false
  have outR (x) : (x, n) ∉ l ++ r := fun h => (rest h).2.1.false
  constructor
  · constructor
    · change (l ++ (a, n) :: (n, b) :: r).Nodup
      rw [List.nodup_middle, List.nodup_cons, List.nodup_middle, List.nodup_cons]
      refine ⟨?_, outL b, nd'⟩
      intro h
      apply outR a
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      rcases List.mem_cons.mp h with e | h
      · exact (ha.ne (Prod.mk.inj e).1).elim
      exact List.mem_append_right _ h
    · rintro ⟨x, y⟩ he
      change x < n + 1 ∧ y < n + 1 ∧ x ≠ y ∧ (y, x) ∉ l ++ (a, n) :: (n, b) :: r
      rw [after, Prod.mk.injEq, Prod.mk.injEq]
      rcases (after _).mp he with h | h | h
      · cases h
        simp [ha.ne, ha.ne', ab, outL, Nat.lt_succ_of_lt ha]
      · cases h
        simp [hb.ne, hb.ne', ab.symm, outR, Nat.lt_succ_of_lt hb]
      · obtain ⟨hx, hy, ne, rev⟩ := rest h
        exact ⟨by omega, by omega, ne, by simp [hx.ne, hy.ne, rev]⟩
  · refine ⟨Fin.castSucc_injective n, ⟨a, ha⟩, ⟨b, hb⟩, Fin.last n,
      ⟨fun e => ab (congrArg Fin.val e), .inl ((before _).mpr (.inl rfl))⟩, ?_, ?_, ?_⟩
    · intro x
      rw [Fin.range_castSucc, Set.mem_ofPred, Ne, Fin.ext_iff, Fin.val_last]
      omega
    · intro x y
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, Fin.val_castSucc,
        ne_eq, Fin.ext_iff, Sym2.eq_iff, before, after, Prod.mk.injEq]
      have hx := x.isLt.ne
      have hy := y.isLt.ne
      grind
    · intro x
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, ne_eq, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_last, after, Prod.mk.injEq, outL, outR]
      grind

-- The invariant includes feasibility in both directions for the original budget.
private theorem one_step {n a b k : ℕ} {l r : Edges}
    (good : FeedbackVertexSet.WellFormed (n, l ++ (a, b) :: r, k))
    (planar : (Graph (n, l ++ (a, b) :: r, k)).IsPlanar) :
    let j : FeedbackVertexSetInstance := (n + 1, l ++ (a, n) :: (n, b) :: r, k)
    FeedbackVertexSet.WellFormed j ∧ (Graph j).IsPlanar ∧
      (FeedbackVertexSetFeasible j ↔ FeedbackVertexSetFeasible (n, l ++ (a, b) :: r, k)) := by
  obtain ⟨formed, step⟩ := insert_vertex good
  refine ⟨formed, step_planar step planar, ?_, ?_⟩
  · rintro ⟨T, hT, ac⟩
    obtain ⟨S, hs, forest⟩ := lower_forest step ac
    exact ⟨S, hs.trans hT, forest⟩
  · rintro ⟨S, hs, ac⟩
    exact ⟨_, Finset.card_image_le.trans hs, lift_forest step ac⟩

private theorem subdivide_prefix (n k : ℕ) (l r : Edges)
    (good : FeedbackVertexSet.WellFormed (n, l ++ r, k))
    (planar : (Graph (n, l ++ r, k)).IsPlanar) :
    let j : FeedbackVertexSetInstance := (n + 2 * l.length, twoSubdivisionEdges n l ++ r, k)
    FeedbackVertexSet.WellFormed j ∧ (Graph j).IsPlanar ∧
      (FeedbackVertexSetFeasible j ↔ FeedbackVertexSetFeasible (n, l ++ r, k)) := by
  induction l using List.reverseRecOn generalizing r with
  | nil => exact ⟨good, planar, Iff.rfl⟩
  | append_singleton l e ih =>
    obtain ⟨a, b⟩ := e
    rw [List.append_assoc, List.singleton_append] at good planar ⊢
    obtain ⟨h₀, p₀, eq₀⟩ := ih ((a, b) :: r) good planar
    obtain ⟨h₁, p₁, eq₁⟩ := one_step h₀ p₀
    let m := n + 2 * l.length
    let s := twoSubdivisionEdges n l ++ [(a, m)]
    have shape : s ++ (m, b) :: r = twoSubdivisionEdges n l ++ (a, m) :: (m, b) :: r := by
      simp [s]
    obtain ⟨h₂, p₂, eq₂⟩ := one_step (n := m + 1) (a := m) (b := b) (l := s) (r := r) (k := k)
      (by rw [shape]; exact h₁) (by rw [shape]; exact p₁)
    rw [shape] at eq₂
    have split : twoSubdivisionEdges n (l ++ [(a, b)]) =
        s ++ [(m, m + 1), (m + 1, b)] := by
      simp [s, m, twoSubdivisionEdges, List.zipIdx_append]
    rw [split, List.append_assoc, List.length_append]
    exact ⟨h₂, p₂, eq₂.trans (eq₁.trans eq₀)⟩

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding

-- The only zero-budget output of the first reduction is the empty graph. Replace it
-- by a one-vertex yes-instance to meet the strict positivity condition.
private def transform (i : FeedbackVertexSetInstance) : FeedbackVertexSetInstance :=
  if decide (i.2.2 = 0) then (1, [], 1)
  else (i.1 + 2 * i.2.1.length, twoSubdivisionEdges i.1 i.2.1, i.2.2)

/-- The indexed flat-map proof follows `IndependentSetTwoSubdivisionPlanarHardness`,
here retaining the budget rather than increasing it by the number of edges. -/
private theorem poly_transform : IsPolyTime transform := by
  have n : PolyRaw (fun i : FeedbackVertexSetInstance => i.1) := .fst
  have es : PolyRaw (fun i : FeedbackVertexSetInstance => i.2.1) := .snd_fst
  have k : PolyRaw (fun i : FeedbackVertexSetInstance => i.2.2) := .snd_snd
  have paths : PolyRaw (fun i : FeedbackVertexSetInstance => twoSubdivisionEdges i.1 i.2.1) := by
    unfold twoSubdivisionEdges
    apply PolyRaw.listFlatMapIdx es
    have j : PolyRaw (fun p : FeedbackVertexSetInstance × ((ℕ × ℕ) × ℕ) => p.2.2) := .snd_snd
    have x := (PolyRaw.fst.comp n).natAdd ((PolyRaw.const 2).natMul j)
    have y := x.comp PolyRaw.succ
    exact .cons ((PolyRaw.snd_fst.comp .fst).pair x)
      (.cons (x.pair y) (.singleton (y.pair (PolyRaw.snd_fst.comp .snd))))
  have size := n.natAdd ((PolyRaw.const 2).natMul (es.comp .length))
  exact (((k.pair (.const 0)).comp .natEq).ite (.const (1, [], 1))
    (size.pair (paths.pair k))).isPolyTime

private theorem singleton_yes : WellFormed (1, [], 1) ∧ FeedbackVertexSetFeasible (1, [], 1) := by
  refine ⟨⟨by simp [FeedbackVertexSet.WellFormed], by decide, by decide,
    ⟨1, [], by simp, ⟨SimpleGraph.Iso.refl⟩⟩, ?_⟩, ∅, by simp, ?_⟩
  · exact .inr ⟨fun _ => (0, 0), fun _ _ _ => Subsingleton.elim _ _,
      fun _ _ h => (h.ne (Subsingleton.elim _ _)).elim,
      fun _ _ _ _ h => (h.ne (Subsingleton.elim _ _)).elim⟩
  · exact (forest_iff _).mpr fun _ _ ⟨x, hx⟩ => ⟨x, hx, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩

private theorem correct (i : FeedbackVertexSetInstance)
    (good : FeedbackVertexSetBipartitePlanar.WellFormed i) (size : i.1 = 8 * i.2.2) :
    WellFormed (transform i) ∧
      FeedbackVertexSetBipartitePlanar.feedbackVertexSetBipartitePlanarDec (bitEncode i) =
        feedbackVertexSetTwoSubdivisionPlanarDec (bitEncode (transform i)) := by
  rw [Bool.eq_iff_iff]
  simp only [FeedbackVertexSetBipartitePlanar.feedbackVertexSetBipartitePlanarDec,
    feedbackVertexSetTwoSubdivisionPlanarDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right good]
  obtain ⟨n, es, k⟩ := i
  change n = 8 * k at size
  by_cases hk : k = 0
  · subst k
    have hn : n = 0 := by omega
    subst n
    exact ⟨singleton_yes.1, iff_of_true ⟨∅, by simp, fun x => Fin.elim0 x.val⟩ singleton_yes⟩
  · have h := subdivide_prefix n k es []
    rw [List.append_nil, List.append_nil] at h
    obtain ⟨formed, planar, eq⟩ := h good.1.1 good.2
    rw [transform, ite_eq_right (by simpa using hk)]
    have wf : WellFormed (n + 2 * es.length, twoSubdivisionEdges n es, k) :=
      ⟨formed, Nat.pos_of_ne_zero hk, by dsimp; omega, ⟨n, es, good.1.1, ⟨SimpleGraph.Iso.refl⟩⟩,
        planar⟩
    exact ⟨wf, ((and_iff_right wf).trans eq).symm⟩

private theorem exists_satDec_reduction_wellFormed :
    ∃ f : List Bool → FeedbackVertexSetInstance, IsPolyTime f ∧ ∀ x,
      WellFormed (f x) ∧
        Cslib.CookLevin.satDec x = feedbackVertexSetTwoSubdivisionPlanarDec (bitEncode (f x)) := by
  obtain ⟨f, hf, spec⟩ := FeedbackVertexSetBipartitePlanar.exists_satDec_reduction_wellFormed
  refine ⟨transform ∘ f, hf.comp poly_transform, fun x => ?_⟩
  obtain ⟨good, size, eq⟩ := spec x
  obtain ⟨wf, h⟩ := correct (f x) good size
  exact ⟨wf, eq.trans h⟩

/-- **SAT reduces to FEEDBACK VERTEX SET on 2-subdivision ∩ planar graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: per ISGCI (graphclasses.org, class gc_675, 2-subdivision ∩
planar), Feedback vertex set is NP-complete, citing its reference note 1648 (a graph has a feedback
vertex set of size $k$ if and only if its 2-subdivision does, and the reduction preserves
planarity). -/
public theorem satDec_polyManyOneRed_feedbackVertexSetTwoSubdivisionPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetTwoSubdivisionPlanarDec := by
  obtain ⟨f, hf, spec⟩ := exists_satDec_reduction_wellFormed
  exact ⟨fun x => bitEncode (f x),
    hf.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => (spec x).2⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivisionPlanar

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivision

open FeedbackVertexSetTwoSubdivisionPlanar BitstringEncoding

/-- **SAT reduces to FEEDBACK VERTEX SET on 2-subdivision graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT7], comment; ISGCI (`gc_472`,
note 1648). -/
public theorem satDec_polyManyOneRed_feedbackVertexSetTwoSubdivision :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetTwoSubdivisionDec := by
  classical
  obtain ⟨f, hf, spec⟩ := exists_satDec_reduction_wellFormed
  refine ⟨fun x => bitEncode (f x),
    hf.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  obtain ⟨wf, eq⟩ := spec x
  rw [eq, Bool.eq_iff_iff]
  simp only [feedbackVertexSetTwoSubdivisionPlanarDec, feedbackVertexSetTwoSubdivisionDec,
    bitDecode_bitEncode]
  rw [decide_eq_true_eq, decide_eq_true_eq]
  simp only [FeedbackVertexSetTwoSubdivisionPlanar.WellFormed, WellFormed, and_iff_left wf.2.2.2.2]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivision
