/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CUT COVER is NP-complete

Source:
R. Motwani and J. Naor, "On exact and approximate cut covers of graphs", Technical Note
STAN-CS-TN-94-11, Department of Computer Science, Stanford University (1994), Theorem 2.1;
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000),
MINIMUM CUT COVER (citing Motwani and Naor);
R. Loulou, "Minimal cut cover of a graph with an application to the testing of electronic
boards", Operations Research Letters 12 (1992), 301-305, doi:10.1016/0167-6377(92)90089-L
(introduces the problem).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import CSLibExt.Complexity.NPComplete.CutCoverCutCoverMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import Mathlib.Data.List.TakeWhile

/-!
# SAT reduces to CUT COVER

This module proves `MetaMathlibExt.Complexity.NPComplete.CutCover.satDec_polyManyOneRed_cutCover`:
SAT has a polynomial-time many-one reduction to CUT COVER. Together with membership in NP
and the Cook–Levin theorem, this gives `cutCover_npComplete`.

A graph has a cover by at most `K` cuts exactly when it is `2 ^ K`-colorable: give each vertex
the bit vector recording which cuts contain it. The reduction therefore goes through
3-colorability. It first applies the SAT to 3-COLOR reduction `Cslib.Complexity.Karp.reduceCol`.
A streaming transducer then replaces every edge `(u, v)` by 21 edges on 8 fresh vertices
`c, ..., c + 7`:

* `c, c + 1, c + 2, c + 3` form a `K₄`, `u` is joined to `c, c + 1, c + 2`, and `c + 3` to `v`.
  In a 4-coloring, `c + 3` must have the color of `u`, so `u` and `v` get different colors.
* `c + 4` is joined to `u` and `v`. The triangle `c + 5, c + 6, c + 7` is joined to `c + 4` and
  to `c + 12`, the vertex `c + 4` of the next gadget, so these two get the same color.

Along the chain, every vertex `c + 4` has one common color, and no endpoint of a source edge can
use it. So the new graph is 4-colorable exactly when the source graph is 3-colorable. Each new
edge `(a, b)` has `b < a`, and one fresh endpoint fixes the gadget it belongs to, so the edge list
is well formed. The output instance has `K = 2`.

The transducer is a multi-stack Turing machine. It follows the GRAPH COLORING edge-gadget
transducer and reuses that transducer's stacks, configurations and unary-to-binary converter.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CutCover

open GraphColoring (GraphColoringInstance Graph WellFormed)

section Helpers

namespace Gadget

open Cslib.Complexity.Karp

/-- Offset of the first component of gadget pair `k` above the vertex counter. -/
private def fstOff : ℕ → ℕ
  | 0 | 7 => 1
  | 1 | 2 => 2
  | 3 | 4 | 5 | 9 => 3
  | 6 => 0
  | 8 => 2
  | 10 | 11 => 4
  | 12 | 16 => 6
  | 13 | 14 | 17 => 7
  | 15 => 5
  | 18 | 19 | 20 => 12
  | _ => 0

/-- Source of the second component of gadget pair `k`. -/
private def sndSrc : ℕ → GraphColoring.Transducer.Src
  | 6 | 7 | 8 | 10 => .u
  | 9 | 11 => .v
  | _ => .c

/-- Offset of the second component of gadget pair `k`. -/
private def sndOff : ℕ → ℕ
  | 2 | 4 => 1
  | 5 => 2
  | 12 | 13 | 18 => 5
  | 14 | 19 => 6
  | 15 | 16 | 17 => 4
  | 20 => 7
  | _ => 0

/-- Gadget edge `k` for the edge `(u, v)` with fresh vertices from `c`. -/
private def gadgetF (u v c k : ℕ) : ℕ × ℕ := (c + fstOff k, (sndSrc k).val c u v + sndOff k)

/-- The 21 edges that replace an edge `(u, v)`, on the fresh vertices `c, ..., c + 7`, together
with three edges to the vertex `c + 12` of the next gadget. -/
private def gadget (u v c : ℕ) : List (ℕ × ℕ) := (List.range' 0 21).map (gadgetF u v c)

private theorem gadget_eq (u v c : ℕ) : gadget u v c =
    [(c + 1, c), (c + 2, c), (c + 2, c + 1), (c + 3, c), (c + 3, c + 1), (c + 3, c + 2),
      (c, u), (c + 1, u), (c + 2, u), (c + 3, v), (c + 4, u), (c + 4, v),
      (c + 6, c + 5), (c + 7, c + 5), (c + 7, c + 6), (c + 5, c + 4), (c + 6, c + 4),
      (c + 7, c + 4), (c + 12, c + 5), (c + 12, c + 6), (c + 12, c + 7)] := by
  simp [gadget, gadgetF, List.range', fstOff, sndSrc, sndOff, GraphColoring.Transducer.Src.val]

/-- The gadgets of an edge list, eight fresh vertices per edge, from `c` on. -/
private def gad : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | c, (u, v) :: es => gadget u v c ++ gad (c + 8) es

/-- The CUT COVER instance produced from a graph `(n, es)`. -/
private def target (n : ℕ) (es : List (ℕ × ℕ)) : GraphColoringInstance :=
  (n + 8 * es.length + 5, gad n es, 2)

private theorem gadget_props {n u v c : ℕ} (hc : n ≤ c) (hu : u < n) (hv : v < n) :
    ∀ e ∈ gadget u v c, e.2 < e.1 ∧ e.1 < c + 13 ∧ (c ≤ e.2 ∨ (e.2 < n ∧ c ≤ e.1)) ∧
      e.2 < c + 8 ∧ (e.2 < n → e.1 < c + 8) := by
  simp only [gadget_eq, List.forall_mem_cons]
  and_intros <;> first | omega | exact fun _ h => nomatch h

/-- Structural invariant of the gadget list. -/
private theorem gad_good (n : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ), n ≤ c → (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
      (gad c es).Nodup ∧ ∀ e ∈ gad c es, e.2 < e.1 ∧ e.1 < c + 8 * es.length + 5 ∧
        (c ≤ e.2 ∨ (e.2 < n ∧ c ≤ e.1))
  | [], c, _, _ => by simp [gad]
  | (u, v) :: es, c, hc, hb => by
    have huv := hb (u, v) (by simp)
    simp only at huv
    obtain ⟨ihn, ihm⟩ := gad_good n es (c + 8) (by omega)
      (fun e he => hb e (List.mem_cons_of_mem _ he))
    have hp := gadget_props hc huv.1 huv.2.1
    refine ⟨?_, fun e he => ?_⟩
    · rw [gad, List.nodup_append]
      refine ⟨?_, ihn, fun a ha b hb' hab => ?_⟩
      · simp only [gadget_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, not_or, List.nodup_nil, not_false_eq_true, and_true]
        and_intros <;> omega
      · subst hab
        have h1 := (ihm a hb').2.2
        have h2 := hp a ha
        omega
    · rw [gad, List.mem_append] at he
      simp only [List.length_cons]
      rcases he with he | he
      · have := hp e he
        omega
      · obtain ⟨h1, h2, h3⟩ := ihm e he
        exact ⟨h1, by omega, by omega⟩

/-- The produced instance is well formed. -/
private theorem wellFormed_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) : WellFormed (target n es) := by
  obtain ⟨hn, hm⟩ := gad_good n es n le_rfl hb
  refine ⟨hn, fun e he => ?_⟩
  obtain ⟨h1, h2, -⟩ := hm e he
  have hT : (target n es).1 = n + 8 * es.length + 5 := rfl
  rw [hT]
  refine ⟨by omega, by omega, by omega, fun hr => ?_⟩
  have := (hm _ hr).1
  simp only at this
  omega

/-- Extend a coloring of the old vertices to the gadget vertices. -/
private def ext (f : ℕ → Fin 4) : ℕ → List (ℕ × ℕ) → ℕ → Fin 4
  | c, [] => fun x => if x = c + 4 then 3 else f x
  | c, (u, _) :: es => fun x =>
      if x = c then f u + 1 else if x = c + 1 then f u + 2 else if x = c + 2 then f u + 3
      else if x = c + 3 then f u else if x = c + 4 then 3 else if x = c + 5 then 0
      else if x = c + 6 then 1 else if x = c + 7 then 2 else ext f (c + 8) es x

private theorem ext_old (f : ℕ → Fin 4) :
    ∀ (es : List (ℕ × ℕ)) (c x : ℕ), x < c → ext f c es x = f x
  | [], c, x, hx => by simp [ext, show ¬ x = c + 4 by omega]
  | (u, v) :: es, c, x, hx => by
    simp only [ext, show ¬ x = c by omega, show ¬ x = c + 1 by omega,
      show ¬ x = c + 2 by omega, show ¬ x = c + 3 by omega, show ¬ x = c + 4 by omega,
      show ¬ x = c + 5 by omega, show ¬ x = c + 6 by omega, show ¬ x = c + 7 by omega,
      ite_false]
    exact ext_old f es (c + 8) x (by omega)

private theorem ext_z (f : ℕ → Fin 4) : ∀ (es : List (ℕ × ℕ)) (c : ℕ), ext f c es (c + 4) = 3
  | [], c => by simp [ext]
  | (u, v) :: es, c => by simp [ext]

private theorem fin4_shift : ∀ a : Fin 4, a + 2 ≠ a + 1 ∧ a + 3 ≠ a + 1 ∧ a + 3 ≠ a + 2 ∧
    a ≠ a + 1 ∧ a ≠ a + 2 ∧ a ≠ a + 3 ∧ a + 1 ≠ a ∧ a + 2 ≠ a ∧ a + 3 ≠ a := by
  decide

private theorem ext_proper (f : ℕ → Fin 4) (n : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ), n ≤ c → (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
      (∀ e ∈ es, f e.1 ≠ f e.2 ∧ f e.1 ≠ 3 ∧ f e.2 ≠ 3) →
      ∀ e ∈ gad c es, ext f c es e.1 ≠ ext f c es e.2
  | [], _, _, _, _ => by simp [gad]
  | (u, v) :: es, c, hc, hb, hf => by
    have huv := hb (u, v) (by simp)
    simp only at huv
    obtain ⟨hfuv, hfu, hfv⟩ := hf (u, v) (by simp)
    simp only at hfuv hfu hfv
    have ih := ext_proper f n es (c + 8) (by omega)
      (fun e he => hb e (List.mem_cons_of_mem _ he))
      (fun e he => hf e (List.mem_cons_of_mem _ he))
    have hold : ∀ x, x < c → ext f c ((u, v) :: es) x = f x :=
      fun x hx => ext_old f _ c x hx
    have htail : ∀ x, c + 8 ≤ x → ext f c ((u, v) :: es) x = ext f (c + 8) es x := by
      intro x hx
      simp only [ext, show ¬ x = c by omega, show ¬ x = c + 1 by omega,
        show ¬ x = c + 2 by omega, show ¬ x = c + 3 by omega, show ¬ x = c + 4 by omega,
        show ¬ x = c + 5 by omega, show ¬ x = c + 6 by omega, show ¬ x = c + 7 by omega,
        ite_false]
    have h0 : ext f c ((u, v) :: es) c = f u + 1 := by simp [ext]
    have h1 : ext f c ((u, v) :: es) (c + 1) = f u + 2 := by simp [ext]
    have h2 : ext f c ((u, v) :: es) (c + 2) = f u + 3 := by simp [ext]
    have h3 : ext f c ((u, v) :: es) (c + 3) = f u := by simp [ext]
    have h4 : ext f c ((u, v) :: es) (c + 4) = 3 := by simp [ext]
    have h5 : ext f c ((u, v) :: es) (c + 5) = 0 := by simp [ext]
    have h6 : ext f c ((u, v) :: es) (c + 6) = 1 := by simp [ext]
    have h7 : ext f c ((u, v) :: es) (c + 7) = 2 := by simp [ext]
    have h12 : ext f c ((u, v) :: es) (c + 12) = 3 := by
      rw [htail _ (by omega)]
      have := ext_z f es (c + 8)
      rwa [show c + 8 + 4 = c + 12 by omega] at this
    have hu := hold u (by omega)
    have hv := hold v (by omega)
    intro e he
    rw [gad, List.mem_append] at he
    rcases he with he | he
    · have key : ∀ e ∈ gadget u v c, ext f c ((u, v) :: es) e.1 ≠ ext f c ((u, v) :: es) e.2 := by
        obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := fin4_shift (f u)
        simp only [gadget_eq, List.forall_mem_cons, h0, h1, h2, h3, h4, h5, h6, h7, h12, hu, hv]
        and_intros <;> first | assumption | exact hfu.symm | exact hfv.symm | decide |
          exact fun _ h => nomatch h
      exact key e he
    · obtain ⟨h1, -, h3⟩ := (gad_good n es (c + 8) (by omega)
        (fun e he => hb e (List.mem_cons_of_mem _ he))).2 e he
      have hpt : ∀ x, (x < n ∨ c + 8 ≤ x) →
          ext f c ((u, v) :: es) x = ext f (c + 8) es x := by
        rintro x (hx | hx)
        · rw [hold x (by omega), ext_old f es (c + 8) x (by omega)]
        · exact htail x hx
      rw [hpt e.1 (by omega), hpt e.2 (by omega)]
      exact ih e he

private theorem fin4_forced : ∀ a b d x y : Fin 4, a ≠ b → a ≠ d → b ≠ d → x ≠ a → x ≠ b →
    x ≠ d → y ≠ a → y ≠ b → y ≠ d → x = y := by
  decide

private theorem proper_of_gad (g : ℕ → Fin 4) :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ), (∀ e ∈ gad c es, g e.1 ≠ g e.2) →
      ∀ e ∈ es, g e.1 ≠ g e.2 ∧ g e.1 ≠ g (c + 4) ∧ g e.2 ≠ g (c + 4)
  | [], _, _ => by simp
  | (u, v) :: es, c, hg => by
    have hg' : ∀ e ∈ gadget u v c, g e.1 ≠ g e.2 := fun e he =>
      hg e (by rw [gad]; exact List.mem_append_left _ he)
    have e0 := hg' (c + 1, c) (by simp [gadget_eq])
    have e1 := hg' (c + 2, c) (by simp [gadget_eq])
    have e2 := hg' (c + 2, c + 1) (by simp [gadget_eq])
    have e3 := hg' (c + 3, c) (by simp [gadget_eq])
    have e4 := hg' (c + 3, c + 1) (by simp [gadget_eq])
    have e5 := hg' (c + 3, c + 2) (by simp [gadget_eq])
    have e6 := hg' (c, u) (by simp [gadget_eq])
    have e7 := hg' (c + 1, u) (by simp [gadget_eq])
    have e8 := hg' (c + 2, u) (by simp [gadget_eq])
    have e9 := hg' (c + 3, v) (by simp [gadget_eq])
    have e10 := hg' (c + 4, u) (by simp [gadget_eq])
    have e11 := hg' (c + 4, v) (by simp [gadget_eq])
    have e12 := hg' (c + 6, c + 5) (by simp [gadget_eq])
    have e13 := hg' (c + 7, c + 5) (by simp [gadget_eq])
    have e14 := hg' (c + 7, c + 6) (by simp [gadget_eq])
    have e15 := hg' (c + 5, c + 4) (by simp [gadget_eq])
    have e16 := hg' (c + 6, c + 4) (by simp [gadget_eq])
    have e17 := hg' (c + 7, c + 4) (by simp [gadget_eq])
    have e18 := hg' (c + 12, c + 5) (by simp [gadget_eq])
    have e19 := hg' (c + 12, c + 6) (by simp [gadget_eq])
    have e20 := hg' (c + 12, c + 7) (by simp [gadget_eq])
    have hw : g (c + 3) = g u := fin4_forced _ _ _ _ _ (Ne.symm e0) (Ne.symm e1) (Ne.symm e2)
      e3 e4 e5 (Ne.symm e6) (Ne.symm e7) (Ne.symm e8)
    have hz : g (c + 12) = g (c + 4) := fin4_forced _ _ _ _ _ (Ne.symm e12) (Ne.symm e13)
      (Ne.symm e14) e18 e19 e20 (Ne.symm e15) (Ne.symm e16) (Ne.symm e17)
    have ih := proper_of_gad g es (c + 8)
      (fun e he => hg e (by rw [gad]; exact List.mem_append_right _ he))
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · refine ⟨?_, Ne.symm e10, Ne.symm e11⟩
      rw [← hw]
      exact e9
    · obtain ⟨a, b, d⟩ := ih e he
      rw [show c + 8 + 4 = c + 12 by omega, hz] at b d
      exact ⟨a, b, d⟩

private theorem colorable_iff (k : ℕ) [NeZero k] {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (edgeGraph n es).Colorable k ↔ ∃ c : ℕ → Fin k, ∀ e ∈ es, c e.1 ≠ c e.2 := by
  constructor
  · rintro ⟨C⟩
    refine ⟨fun k => if h : k < n then C ⟨k, h⟩ else 0, fun e he => ?_⟩
    obtain ⟨h1, h2, hne⟩ := hb e he
    simp only [h1, h2, dite_true]
    exact C.valid ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩)
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun i => c i) fun {i j} h => ?_⟩
    obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
    · exact hc _ h
    · exact (hc _ h).symm

/-- Merge the three colors other than `d` into `Fin 3`. -/
private def squash (d y : Fin 4) : Fin 3 :=
  if h : y.val < d.val then ⟨y.val, by have := d.isLt; omega⟩
  else ⟨y.val - 1, by have := y.isLt; omega⟩

private theorem squash_ne : ∀ d x y : Fin 4, x ≠ d → y ≠ d → x ≠ y → squash d x ≠ squash d y := by
  decide

/-- The produced graph is 4-colorable exactly when the source graph is 3-colorable. -/
private theorem colorable_target_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (edgeGraph (n + 8 * es.length + 5) (gad n es)).Colorable 4 ↔
      (edgeGraph n es).Colorable 3 := by
  obtain ⟨-, hm⟩ := gad_good n es n le_rfl hb
  have ht : ∀ e ∈ gad n es, e.1 < n + 8 * es.length + 5 ∧ e.2 < n + 8 * es.length + 5 ∧
      e.1 ≠ e.2 := fun e he => by
    have := hm e he
    omega
  rw [colorable_iff 4 ht, colorable_iff 3 hb]
  constructor
  · rintro ⟨g, hg⟩
    have h := proper_of_gad g es n hg
    exact ⟨fun x => squash (g (n + 4)) (g x), fun e he => by
      obtain ⟨h1, h2, h3⟩ := h e he
      exact squash_ne _ _ _ h2 h3 h1⟩
  · rintro ⟨f, hf⟩
    let F : ℕ → Fin 4 := fun x => ⟨(f x).val, by have := (f x).isLt; omega⟩
    have hF3 : ∀ x, F x ≠ 3 := by
      intro x h
      have h' := congrArg Fin.val h
      have := (f x).isLt
      simp only [F] at h'
      omega
    have hF : ∀ e ∈ es, F e.1 ≠ F e.2 ∧ F e.1 ≠ 3 ∧ F e.2 ≠ 3 := fun e he =>
      ⟨fun h => hf e he (Fin.ext (by have h' := congrArg Fin.val h; exact h')), hF3 _, hF3 _⟩
    exact ⟨ext F n es, ext_proper F n es n le_rfl hb hF⟩

private theorem feasible_iff_colorable (i : GraphColoringInstance) :
    CutCoverFeasible i ↔ (Graph i).Colorable (2 ^ i.2.2) := by
  classical
  constructor
  · rintro ⟨m, hm, V, hV⟩
    let c : (Graph i).Coloring (Fin m → Bool) := SimpleGraph.Coloring.mk
      (fun u j => decide (u ∈ V j)) (by
        intro u v huv he
        obtain ⟨j, hj⟩ := hV u v huv
        have he' := congrFun he j
        rcases hj with hj | hj <;> simp [hj.1, hj.2] at he')
    have hc := c.colorable
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
    exact hc.mono (Nat.pow_le_pow_right (by decide) hm)
  · rintro ⟨c⟩
    have hcard : Fintype.card (Fin i.2.2 → Bool) = 2 ^ i.2.2 := by simp
    let e : (Fin i.2.2 → Bool) ≃ Fin (2 ^ i.2.2) :=
      (Fintype.equivFin (Fin i.2.2 → Bool)).trans (finCongr hcard)
    let V : Fin i.2.2 → Finset (Fin i.1) :=
      fun j => Finset.univ.filter fun u => e.symm (c u) j = true
    refine ⟨i.2.2, le_rfl, V, fun u v huv => ?_⟩
    have hne : e.symm (c u) ≠ e.symm (c v) := fun h => c.valid huv (e.symm.injective h)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    refine ⟨j, ?_⟩
    cases hu : e.symm (c u) j <;> cases hv : e.symm (c v) j <;>
      simp_all [V]

/-- CUT COVER on the produced instance agrees with 3-COLOR on the source graph. -/
private theorem cutCoverDec_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    cutCoverDec (BitstringEncoding.bitEncode (target n es)) = col3Dec (encodeE n es) := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  simp only [cutCoverDec, BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq]
  rw [feasible_iff_colorable]
  change WellFormed (target n es) ∧
      (edgeGraph (n + 8 * es.length + 5) (gad n es)).Colorable (2 ^ 2) ↔ _
  rw [show (2 : ℕ) ^ 2 = 4 from rfl, colorable_target_iff hb]
  exact ⟨fun h => ⟨hb', h.2⟩, fun h => ⟨wellFormed_target hb, h.2⟩⟩

end Gadget

namespace Transducer

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open GraphColoring.Transducer (K Own Γ Src emb dOne cfg cfg_src cfg_ext cfg_ss_ne
  cfg_update_inp cfg_update_cnt cfg_update_O isBitBlock_ones ones ones_split ends_dropWhile
  head_false length_split pairBits pairBits_length_le)

/-- The source stack of call site `j`: sites `2 k` and `2 k + 1` write the second and the first
component of gadget pair `k`, and site `42` writes the vertex count. -/
private def src (j : ℕ) : Src :=
  if j = 42 then .c else if j % 2 = 0 then Gadget.sndSrc (j / 2) else .c

/-- The offset added at call site `j`. -/
private def offs (j : ℕ) : ℕ :=
  if j = 42 then 5 else if j % 2 = 0 then Gadget.sndOff (j / 2) else Gadget.fstOff (j / 2)

/-- Whether call site `j` writes a framed number. -/
private def framed (j : ℕ) : Bool := j % 2 == 1 || j == 42

/-- Labels. -/
private inductive Lab
  | rdN | popN | top | rdU | popU | rdV | popV
  | cp1 (j : Fin 43) | cp2 (j : Fin 43) | off (j : Fin 43) | un (j : Fin 43) (l : UnaryNat.Lab)
  | fr (k : Fin 21) | clU | clV | inc | f1 | f2 | f3 | f4 | done
  deriving DecidableEq

/-- Label after a call site. -/
private def next (j : Fin 43) : Lab :=
  if _ : j.val = 42 then .done
  else if _ : j.val % 2 = 1 then .fr ⟨j.val / 2, by have := j.isLt; omega⟩
  else .cp1 ⟨j.val + 1, by have := j.isLt; omega⟩

/-- Label after framing a pair. -/
private def nextFr (k : Fin 21) : Lab :=
  if _ : k.val = 20 then .clU else .cp1 ⟨2 * k.val + 2, by have := k.isLt; omega⟩

private def unLabel (j : Fin 43) (l : UnaryNat.Lab) : Lab :=
  if l = .done then next j else .un j l

private def prog : Lab → TM2.Stmt Γ Lab Bool
  | .rdN => moveB (.own .inp) (.own .cnt) dOne (fun _ => true) .rdN .popN
  | .popN => .pop (.own .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .top) (.goto fun _ => .done)
  | .top => .peek (.own .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .rdU) (.goto fun _ => .f1)
  | .rdU => moveB (.own .inp) (.own .uu) dOne (fun _ => true) .rdU .popU
  | .popU => .pop (.own .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .rdV) (.goto fun _ => .done)
  | .rdV => moveB (.own .inp) (.own .vv) dOne (fun _ => true) .rdV .popV
  | .popV => .pop (.own .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .cp1 0) (.goto fun _ => .done)
  | .cp1 j => moveB (.own (src j).stack) (.own .tmp) some id (.cp1 j) (.cp2 j)
  | .cp2 j => splitB (.own .tmp) (.own (src j).stack) (.ss .A) some id (fun _ => EmitSS.U)
      (.cp2 j) (.off j)
  | .off j => emitR (.ss .A) (cnt EmitSS.U (offs j)) (.un j (.emit .hv))
  | .un j l => mapS emb (unLabel j) (UnaryNat.prog (framed j) l)
  | .fr k => emitFrame (.ss .O) (.own .acc) some id (.fr k) (nextFr k)
  | .clU => moveB (.own .uu) (.own .gb) some id .clU .clV
  | .clV => moveB (.own .vv) (.own .gb) some id .clV .inc
  | .inc => .push (.own .cnt) (fun _ => true) <| .push (.own .cnt) (fun _ => true) <|
      .push (.own .cnt) (fun _ => true) <| .push (.own .cnt) (fun _ => true) <|
      .push (.own .cnt) (fun _ => true) <| .push (.own .cnt) (fun _ => true) <|
      .push (.own .cnt) (fun _ => true) <| .push (.own .cnt) (fun _ => true) <|
      .goto fun _ => .top
  | .f1 => emitR (.ss .O) (Computability.encodeNat 2) .f2
  | .f2 => moveB (.own .acc) (.own .pay) some id .f2 .f3
  | .f3 => emitFrame (.own .pay) (.own .acc) some id .f3 .f4
  | .f4 => moveB (.own .acc) (.ss .O) some id .f4 (.cp1 42)
  | .done => .halt

private theorem unLabel_of_ne {j : Fin 43} {l : UnaryNat.Lab} (h : l ≠ .done) :
    unLabel j l = .un j l := by
  simp [unLabel, h]

private theorem prog_un (j : Fin 43) (l : UnaryNat.Lab) :
    prog (.un j l) = mapS emb (unLabel j) (UnaryNat.prog (framed j) l) := rfl

private theorem unaryNat_done (b : Bool) : UnaryNat.prog b .done = .halt := rfl

private theorem embeds (j : Fin 43) :
    Embeds emb (unLabel j) (UnaryNat.prog (framed j)) prog := by
  intro l
  by_cases h : l = .done
  · subst h
    exact Or.inr (unaryNat_done _)
  · rw [unLabel_of_ne h]
    exact Or.inl (prog_un j l)

/-- The number written at call site `j`. -/
private def siteVal (j c u v : ℕ) : ℕ := (src j).val c u v + offs j

/-- The bits written at call site `j` above the current output. -/
private def siteOut (j c u v : ℕ) : List Bool :=
  if framed j then delimit (Computability.encodeNat (siteVal j c u v))
  else Computability.encodeNat (siteVal j c u v)

/-- One call site: copy the source count into the converter, add the offset, and convert. -/
private theorem site_run (j : Fin 43) (x : List Bool) (c u v : ℕ) (o acc g : List Bool)
    (w : Bool) :
    ∃ w', RunLe prog (720 * siteVal j c u v + 400)
      ⟨some (.cp1 j), w, cfg x c u v o acc [] g⟩
      ⟨some (next j), w', cfg x c u v (siteOut j c u v ++ o) acc [] g⟩ := by
  set s := (src j).val c u v with hs
  have hsrc : (src j).stack ≠ Own.tmp := by cases src j <;> decide
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := prog) (self := Lab.cp1 j)
    (next := .cp2 j) (a := K.own (src j).stack) (b := .own .tmp) (d := some) (g := id) rfl
    (by simp [hsrc]) (List.replicate s true) (List.replicate s true) [] w
    (cfg x c u v o acc [] g) (by rw [cfg_src]; simp [hs]) (by simp [IsBitBlock]) rfl
  obtain ⟨S₂, r₂, h2a, h2b, h2c, h2f⟩ := splitB_run (M := prog) (self := Lab.cp2 j)
    (next := .off j) (a := K.own .tmp) (b := .own (src j).stack) (c := .ss .A) (d := some)
    (gb := id) (gc := fun _ => EmitSS.U) rfl (by simp [Ne.symm hsrc]) (by simp) (by simp)
    id (fun _ => rfl) (List.replicate s true) [] w₁ S₁ rfl (by simpa [cfg] using h1b)
  have r₃ := emitR_run (M := prog) (self := Lab.off j) (next := .un j (.emit .hv))
    (k := K.ss .A) (ys := cnt EmitSS.U (offs j)) rfl false S₂
  set S₃ := update S₂ (K.ss .A) (cnt EmitSS.U (offs j) ++ S₂ (K.ss .A)) with hS₃
  have hA3 : S₃ (.ss .A) = cnt EmitSS.U (siteVal j c u v) := by
    rw [hS₃, update_self, h2c, h1f _ (by simp) (by simp)]
    simp only [cfg, List.map_replicate, List.reverse_replicate, List.append_nil, cnt,
      List.replicate_append_replicate, siteVal]
    congr 1
    omega
  have hss3 : ∀ k, k ≠ EmitSS.K.A → S₃ (.ss k) = cfg x c u v o acc [] g (.ss k) := by
    intro k hk
    rw [hS₃, update_of_ne (by simpa using hk), h2f _ (by simp) (by simp) (by simpa using hk),
      h1f _ (by simp) (by simp)]
  have hown3 : ∀ q, S₃ (.own q) = cfg x c u v o acc [] g (.own q) := by
    intro q
    rw [hS₃, update_of_ne (by simp)]
    by_cases hq : q = Own.tmp
    · subst hq; rw [h2a]; rfl
    by_cases hq' : q = (src j).stack
    · subst hq'; rw [h2b, h1a, cfg_src]; simp [hs]
    · rw [h2f _ (by simpa using hq) (by simpa using hq') (by simp),
        h1f _ (by simpa using hq') (by simpa using hq)]
  let Si : ∀ k, List (EmitSS.Γ k) := fun k => S₃ (.ss k)
  have hag : Agree emb Si S₃ := fun k => by change S₃ (.ss k) = (S₃ (.ss k)).map id; simp
  have hstart : unLabel j (.emit .hv) = .un j (.emit .hv) := unLabel_of_ne (by simp)
  have hdone : unLabel j .done = next j := by simp [unLabel]
  have finish : ∀ (w₂ : Bool) (U : ∀ k, List (EmitSS.Γ k)) (B : ℕ),
      RunLe (UnaryNat.prog (framed j)) B ⟨some (.emit .hv), false, Si⟩
        ⟨some .done, w₂, U⟩ →
      U .O = siteOut j c u v ++ o → (∀ k, k ≠ EmitSS.K.O → U k = []) →
      B ≤ 710 * siteVal j c u v + 306 →
      ∃ w', RunLe prog (720 * siteVal j c u v + 400)
        ⟨some (.cp1 j), w, cfg x c u v o acc [] g⟩
        ⟨some (next j), w', cfg x c u v (siteOut j c u v ++ o) acc [] g⟩ := by
    intro w₂ U B hr hUO hU hB
    obtain ⟨T, hT, hTa, hTf⟩ := runLe_embed (unLabel j) (embeds j) hr hag
    rw [hstart, hdone] at hT
    have hTss : ∀ k, T (.ss k) = U k := fun k => by
      have := hTa k; change T (.ss k) = (U k).map id at this; simpa using this
    have hTeq : T = cfg x c u v (siteOut j c u v ++ o) acc [] g := by
      apply cfg_ext
      · intro k hk; rw [hTss, hU k hk]
      · rw [hTss, hUO]
      all_goals first
        | (rw [hTf _ (fun k => by simp [emb])]; exact hown3 _)
    subst hTeq
    refine ⟨w₂, ((((r₁.trans r₂).trans r₃).le le_rfl).trans hT).mono ?_⟩
    have : s ≤ siteVal j c u v := by simp [siteVal, hs]
    simp only [List.length_replicate]
    omega
  cases hf : framed j
  · obtain ⟨w₂, U, hr, hUO, hUA, hUH, hUT, hUX, hUf⟩ := UnaryNat.run_raw (siteVal j c u v) o
      false Si hA3 ((hss3 .H (by decide)).trans rfl)
      ((hss3 .T (by decide)).trans rfl) ((hss3 .O (by decide)).trans rfl)
      ((hss3 .X (by decide)).trans rfl)
    rw [hf] at finish
    refine finish w₂ U _ hr (by simp [hUO, siteOut, hf]) (fun k hk => ?_) le_rfl
    by_cases hkA : k = .A; · subst hkA; exact hUA
    by_cases hkH : k = .H; · subst hkH; exact hUH
    by_cases hkT : k = .T; · subst hkT; exact hUT
    by_cases hkX : k = .X; · subst hkX; exact hUX
    rw [hUf k hkA hkH hkT hk hkX]
    exact (hss3 k hkA).trans (by cases k <;> first | rfl | exact absurd rfl hk)
  · obtain ⟨U, hr, hUO, hUA, hUH, hUT, hUf⟩ := UnaryNat.run_framed (siteVal j c u v) o
      false Si hA3 ((hss3 .H (by decide)).trans rfl)
      ((hss3 .T (by decide)).trans rfl) ((hss3 .O (by decide)).trans rfl)
    rw [hf] at finish
    refine finish false U _ hr (by simp [hUO, siteOut, hf]) (fun k hk => ?_) (by omega)
    by_cases hkA : k = .A; · subst hkA; exact hUA
    by_cases hkH : k = .H; · subst hkH; exact hUH
    by_cases hkT : k = .T; · subst hkT; exact hUT
    rw [hUf k hkA hkH hkT hk]
    exact (hss3 k hkA).trans (by cases k <;> first | rfl | exact absurd rfl hk)

private theorem next_even (k : ℕ) (hk : k < 21) :
    next ⟨2 * k, by omega⟩ = .cp1 ⟨2 * k + 1, by omega⟩ := by
  simp only [next]
  split_ifs <;> first | omega | rfl

private theorem next_odd (k : ℕ) (hk : k < 21) : next ⟨2 * k + 1, by omega⟩ = .fr ⟨k, hk⟩ := by
  simp only [next]
  split_ifs <;> first | omega | (congr 1; ext; simp only; omega)

/-- The bits of gadget pair `k`. -/
private def pairOut (c u v k : ℕ) : List Bool :=
  delimit (siteOut (2 * k + 1) c u v ++ siteOut (2 * k) c u v)

/-- One gadget pair: write its second component raw, then its first component framed, and frame
the pair onto the reversed accumulator. -/
private theorem pair_run (k : ℕ) (hk : k < 21) (x : List Bool) (c u v : ℕ) (acc g : List Bool)
    (w : Bool) :
    ∃ w', RunLe prog (720 * siteVal (2 * k) c u v + 720 * siteVal (2 * k + 1) c u v + 801 +
        (siteOut (2 * k + 1) c u v ++ siteOut (2 * k) c u v).length)
      ⟨some (.cp1 ⟨2 * k, by omega⟩), w, cfg x c u v [] acc [] g⟩
      ⟨some (nextFr ⟨k, hk⟩), w', cfg x c u v [] ((pairOut c u v k).reverse ++ acc) [] g⟩ := by
  obtain ⟨w₁, r₁⟩ := site_run ⟨2 * k, by omega⟩ x c u v [] acc g w
  rw [next_even k hk] at r₁
  obtain ⟨w₂, r₂⟩ := site_run ⟨2 * k + 1, by omega⟩ x c u v
    (siteOut (2 * k) c u v ++ []) acc g w₁
  rw [next_odd k hk] at r₂
  dsimp only at r₁ r₂
  set P := siteOut (2 * k + 1) c u v ++ siteOut (2 * k) c u v
  obtain ⟨S, r₃, h3a, h3b, h3f⟩ := emitFrame_run (M := prog) (self := Lab.fr ⟨k, hk⟩)
    (next := nextFr ⟨k, hk⟩) (a := K.ss .O) (b := .own .acc) (d := some) (g := id) rfl
    (by simp) id (fun _ => rfl) P [] w₂ (cfg x c u v (siteOut (2 * k + 1) c u v ++
      (siteOut (2 * k) c u v ++ [])) acc [] g) rfl (by simp [cfg, P])
  have hS : S = cfg x c u v [] ((pairOut c u v k).reverse ++ acc) [] g := by
    apply cfg_ext
    · intro k hk
      rw [h3f _ (by simpa using hk) (by simp)]
      exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk
    · exact h3a
    all_goals first
      | (rw [h3f _ (by simp) (by simp)]; rfl)
      | (rw [h3b]; simp [cfg, pairOut, P])
  subst hS
  refine ⟨false, ((r₁.trans r₂).trans (r₃.le le_rfl)).mono ?_⟩
  omega

private theorem offs_le (j : ℕ) : offs j ≤ 12 := by
  have h1 : ∀ k, Gadget.fstOff k ≤ 12 := fun k => by unfold Gadget.fstOff; split <;> omega
  have h2 : ∀ k, Gadget.sndOff k ≤ 12 := fun k => by unfold Gadget.sndOff; split <;> omega
  unfold offs
  split_ifs
  · omega
  · exact h2 _
  · exact h1 _

private theorem siteVal_le (j c u v : ℕ) : siteVal j c u v ≤ c + u + v + 12 := by
  have h1 := offs_le j
  have h2 : (src j).val c u v ≤ c + u + v := by
    cases src j <;> simp [GraphColoring.Transducer.Src.val] <;> omega
  unfold siteVal
  omega

private theorem siteOut_length_le (j c u v : ℕ) :
    (siteOut j c u v).length ≤ 2 * siteVal j c u v + 1 := by
  have h := EmitSS.encodeNat_length_le (siteVal j c u v)
  unfold siteOut
  split
  · simp only [length_delimit]; omega
  · omega

private theorem pair_run' (k : ℕ) (hk : k < 21) (x : List Bool) (c u v : ℕ)
    (acc g : List Bool) (w : Bool) :
    ∃ w', RunLe prog (1450 * (c + u + v + 12) + 810)
      ⟨some (.cp1 ⟨2 * k, by omega⟩), w, cfg x c u v [] acc [] g⟩
      ⟨some (nextFr ⟨k, hk⟩), w', cfg x c u v [] ((pairOut c u v k).reverse ++ acc) [] g⟩ := by
  obtain ⟨w', r⟩ := pair_run k hk x c u v acc g w
  refine ⟨w', r.mono ?_⟩
  have h1 := siteVal_le (2 * k) c u v
  have h2 := siteVal_le (2 * k + 1) c u v
  have h3 := siteOut_length_le (2 * k) c u v
  have h4 := siteOut_length_le (2 * k + 1) c u v
  simp only [List.length_append]
  omega

/-- The label that starts gadget pair `k`, or `clU` after the last pair. -/
private def pairLab (k : ℕ) : Lab := if h : k < 21 then .cp1 ⟨2 * k, by omega⟩ else .clU

private theorem nextFr_eq (k : ℕ) (hk : k < 21) : nextFr ⟨k, hk⟩ = pairLab (k + 1) := by
  by_cases h : k = 20
  · subst h
    rfl
  · have h' : k + 1 < 21 := by omega
    simp [nextFr, pairLab, h, h']
    omega

private theorem pairs_from (x : List Bool) (c u v : ℕ) (g : List Bool) :
    ∀ m k, k + m = 21 → ∀ (acc : List Bool) (w : Bool),
      ∃ w', RunLe prog (m * (1450 * (c + u + v + 12) + 810))
        ⟨some (pairLab k), w, cfg x c u v [] acc [] g⟩
        ⟨some .clU, w', cfg x c u v []
          (((List.range' k m).map (pairOut c u v)).flatten.reverse ++ acc) [] g⟩
  | 0, k, hk, acc, w => by
    have hk' : ¬ k < 21 := by omega
    have hl : pairLab k = .clU := by simp [pairLab, hk']
    refine ⟨w, ?_⟩
    rw [hl]
    simpa using RunLe.refl (M := prog) 0 ⟨some Lab.clU, w, cfg x c u v [] acc [] g⟩
  | m + 1, k, hk, acc, w => by
    have hk' : k < 21 := by omega
    obtain ⟨w₁, r₁⟩ := pair_run' k hk' x c u v acc g w
    rw [nextFr_eq] at r₁
    obtain ⟨w₂, r₂⟩ := pairs_from x c u v g m (k + 1) (by omega)
      ((pairOut c u v k).reverse ++ acc) w₁
    have hl : pairLab k = .cp1 ⟨2 * k, by omega⟩ := by simp [pairLab, hk']
    refine ⟨w₂, ?_⟩
    rw [hl, List.range'_succ, List.map_cons, List.flatten_cons, List.reverse_append,
      List.append_assoc]
    exact (r₁.trans r₂).mono (le_of_eq (by ring))

/-- The bits of the 21 gadget edges for an edge `(u, v)` with gadget vertices from `c`. -/
private def gadBits (u v c : ℕ) : List Bool :=
  (Gadget.gadget u v c).flatMap fun e => pairBits e.1 e.2

private theorem pairOut_eq (c u v k : ℕ) (hk : k < 21) :
    pairOut c u v k = pairBits (Gadget.gadgetF u v c k).1 (Gadget.gadgetF u v c k).2 := by
  have e1 : (2 * k + 1) % 2 = 1 := by omega
  have e2 : (2 * k) % 2 = 0 := by omega
  have e3 : (2 * k + 1) / 2 = k := by omega
  have e4 : (2 * k) / 2 = k := by omega
  have e5 : 2 * k + 1 ≠ 42 := by omega
  have e6 : 2 * k ≠ 42 := by omega
  simp [pairOut, pairBits, siteOut, siteVal, framed, src, offs, Gadget.gadgetF, e1, e2, e3, e4,
    e5, e6, GraphColoring.Transducer.Src.val]

private theorem pairs_eq (c u v : ℕ) :
    ((List.range' 0 21).map (pairOut c u v)).flatten = gadBits u v c := by
  have h : ∀ l : List ℕ, (∀ k ∈ l, k < 21) → (l.map (pairOut c u v)).flatten =
      (l.map (Gadget.gadgetF u v c)).flatMap (fun e => pairBits e.1 e.2) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons k l ih =>
      intro hl
      rw [List.map_cons, List.flatten_cons, List.map_cons, List.flatMap_cons,
        ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)), pairOut_eq c u v k (hl k (by simp))]
  exact h _ (fun k hk => by simp at hk; omega)

/-- The 21 gadget pairs of one edge. -/
private theorem pairs_run (x : List Bool) (c u v : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w', RunLe prog (21 * (1450 * (c + u + v + 12) + 810))
      ⟨some (.cp1 0), w, cfg x c u v [] acc [] g⟩
      ⟨some .clU, w', cfg x c u v [] ((gadBits u v c).reverse ++ acc) [] g⟩ := by
  obtain ⟨w', r⟩ := pairs_from x c u v g 21 0 rfl acc w
  rw [pairs_eq] at r
  have hl : pairLab 0 = .cp1 0 := rfl
  rw [hl] at r
  exact ⟨w', r⟩

private theorem pop_step (self yes : Lab) (hp : prog self = .pop (.own .inp) (fun _ o => o.isSome)
      (.branch id (.goto fun _ => yes) (.goto fun _ => .done)))
    (x : List Bool) (c u v : ℕ) (o acc pay g : List Bool) (w b : Bool) (rest : List Bool)
    (hx : x = b :: rest) :
    Run prog 1 ⟨some self, w, cfg x c u v o acc pay g⟩
      ⟨some yes, true, cfg rest c u v o acc pay g⟩ := by
  apply Run.single
  subst hx
  rw [← cfg_update_inp (b :: rest) rest]
  simp only [hp, TM2.stepAux]
  rw [show cfg (b :: rest) c u v o acc pay g (.own .inp) = b :: rest from rfl]
  simp

private theorem pop_fail (self yes : Lab) (hp : prog self = .pop (.own .inp) (fun _ o => o.isSome)
      (.branch id (.goto fun _ => yes) (.goto fun _ => .done)))
    (c u v : ℕ) (o acc pay g : List Bool) (w : Bool) :
    Run prog 1 ⟨some self, w, cfg [] c u v o acc pay g⟩
      ⟨some .done, false, cfg [] c u v o acc pay g⟩ := by
  apply Run.single
  conv_rhs => rw [← cfg_update_inp [] []]
  simp only [hp, TM2.stepAux]
  rw [show cfg [] c u v o acc pay g (.own .inp) = [] from rfl]
  simp

private theorem top_step (x : List Bool) (hx : x ≠ []) (c u v : ℕ) (o acc pay g : List Bool)
    (w : Bool) :
    Run prog 1 ⟨some .top, w, cfg x c u v o acc pay g⟩
      ⟨some .rdU, true, cfg x c u v o acc pay g⟩ := by
  obtain ⟨b, r, rfl⟩ := List.exists_cons_of_ne_nil hx
  exact Run.single (by simp [prog, TM2.stepAux, cfg])

private theorem top_empty (c u v : ℕ) (o acc pay g : List Bool) (w : Bool) :
    Run prog 1 ⟨some .top, w, cfg [] c u v o acc pay g⟩
      ⟨some .f1, false, cfg [] c u v o acc pay g⟩ :=
  Run.single (by simp [prog, TM2.stepAux, cfg])

private theorem rdU_run (n : ℕ) (rest : List Bool) (hr : EndsBitBlock dOne rest) (c : ℕ)
    (acc g : List Bool) (w : Bool) :
    ∃ w', Run prog (n + 1) ⟨some .rdU, w, cfg (List.replicate n true ++ rest) c 0 0 [] acc [] g⟩
      ⟨some .popU, w', cfg rest c n 0 [] acc [] g⟩ := by
  obtain ⟨w', S, r, ha, hb, hf⟩ := moveB_run (M := prog) (self := Lab.rdU) (next := .popU)
    (a := K.own .inp) (b := .own .uu) (d := dOne) (g := fun _ => true) rfl (by simp)
    (List.replicate n true) (List.replicate n true) rest w
    (cfg (List.replicate n true ++ rest) c 0 0 [] acc [] g) rfl (isBitBlock_ones n) hr
  have e : S = cfg rest c n 0 [] acc [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using ha)
      | (simpa [cfg] using hb)
      | (rw [hf _ (by simp) (by simp)]; rfl)
  subst e
  exact ⟨w', r.of_eq (by simp)⟩

private theorem rdV_run (n : ℕ) (rest : List Bool) (hr : EndsBitBlock dOne rest) (c u : ℕ)
    (acc g : List Bool) (w : Bool) :
    ∃ w', Run prog (n + 1) ⟨some .rdV, w, cfg (List.replicate n true ++ rest) c u 0 [] acc [] g⟩
      ⟨some .popV, w', cfg rest c u n [] acc [] g⟩ := by
  obtain ⟨w', S, r, ha, hb, hf⟩ := moveB_run (M := prog) (self := Lab.rdV) (next := .popV)
    (a := K.own .inp) (b := .own .vv) (d := dOne) (g := fun _ => true) rfl (by simp)
    (List.replicate n true) (List.replicate n true) rest w
    (cfg (List.replicate n true ++ rest) c u 0 [] acc [] g) rfl (isBitBlock_ones n) hr
  have e : S = cfg rest c u n [] acc [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using ha)
      | (simpa [cfg] using hb)
      | (rw [hf _ (by simp) (by simp)]; rfl)
  subst e
  exact ⟨w', r.of_eq (by simp)⟩

private theorem rdN_run (n : ℕ) (rest : List Bool) (hr : EndsBitBlock dOne rest) (w : Bool) :
    ∃ w', Run prog (n + 1) ⟨some .rdN, w, cfg (List.replicate n true ++ rest) 0 0 0 [] [] [] []⟩
      ⟨some .popN, w', cfg rest n 0 0 [] [] [] []⟩ := by
  obtain ⟨w', S, r, ha, hb, hf⟩ := moveB_run (M := prog) (self := Lab.rdN) (next := .popN)
    (a := K.own .inp) (b := .own .cnt) (d := dOne) (g := fun _ => true) rfl (by simp)
    (List.replicate n true) (List.replicate n true) rest w
    (cfg (List.replicate n true ++ rest) 0 0 0 [] [] [] []) rfl (isBitBlock_ones n) hr
  have e : S = cfg rest n 0 0 [] [] [] [] := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using ha)
      | (simpa [cfg] using hb)
      | (rw [hf _ (by simp) (by simp)]; rfl)
  subst e
  exact ⟨w', r.of_eq (by simp)⟩

/-- Discard the endpoints and advance the vertex counter by eight. -/
private theorem clean_run (x : List Bool) (c u v : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w', Run prog (u + v + 3) ⟨some .clU, w, cfg x c u v [] acc [] g⟩
      ⟨some .top, w', cfg x (c + 8) 0 0 [] acc []
        (List.replicate v true ++ (List.replicate u true ++ g))⟩ := by
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := prog) (self := Lab.clU) (next := .clV)
    (a := K.own .uu) (b := .own .gb) (d := some) (g := id) rfl (by simp)
    (List.replicate u true) (List.replicate u true) [] w (cfg x c u v [] acc [] g)
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₁ : S₁ = cfg x c 0 v [] acc [] (List.replicate u true ++ g) := by
    apply cfg_ext
    · intro k hk; rw [h1f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk
    · rw [h1f _ (by simp) (by simp)]; rfl
    all_goals first
      | (simpa [cfg] using h1a)
      | (simpa [cfg] using h1b)
      | (rw [h1f _ (by simp) (by simp)]; rfl)
  subst e₁
  obtain ⟨w₂, S₂, r₂, h2a, h2b, h2f⟩ := moveB_run (M := prog) (self := Lab.clV) (next := .inc)
    (a := K.own .vv) (b := .own .gb) (d := some) (g := id) rfl (by simp)
    (List.replicate v true) (List.replicate v true) [] w₁
    (cfg x c 0 v [] acc [] (List.replicate u true ++ g))
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₂ : S₂ = cfg x c 0 0 [] acc [] (List.replicate v true ++ (List.replicate u true ++ g)) := by
    apply cfg_ext
    · intro k hk; rw [h2f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk
    · rw [h2f _ (by simp) (by simp)]; rfl
    all_goals first
      | (simpa [cfg] using h2a)
      | (simpa [cfg] using h2b)
      | (rw [h2f _ (by simp) (by simp)]; rfl)
  subst e₂
  have r₃ : Run prog 1
      ⟨some .inc, w₂, cfg x c 0 0 [] acc [] (List.replicate v true ++ (List.replicate u true ++ g))⟩
      ⟨some .top, w₂, cfg x (c + 8) 0 0 [] acc []
        (List.replicate v true ++ (List.replicate u true ++ g))⟩ := by
    apply Run.single
    simp only [prog, TM2.stepAux]
    rw [show cfg x c 0 0 [] acc [] (List.replicate v true ++ (List.replicate u true ++ g))
      (.own .cnt) = List.replicate c true from rfl]
    simp only [update_idem, update_self]
    rw [show (true :: true :: true :: true :: true :: true :: true :: true ::
      List.replicate c true) = List.replicate (c + 8) true by
      simp [List.replicate_succ], cfg_update_cnt]
  exact ⟨w₂, ((r₁.trans r₂).trans r₃).of_eq (by simp; omega)⟩

/-- One complete edge `(u, v)` of the input. -/
private theorem edge_run (u v : ℕ) (r : List Bool) (c : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' g', RunLe prog (30450 * (c + u + v + 12) + 17010 + 2 * u + 2 * v + 8)
      ⟨some .top, w, cfg (List.replicate u true ++ false :: (List.replicate v true ++ false :: r))
        c 0 0 [] acc [] g⟩
      ⟨some .top, w', cfg r (c + 8) 0 0 [] ((gadBits u v c).reverse ++ acc) [] g'⟩ := by
  have r₀ := top_step (List.replicate u true ++ false :: (List.replicate v true ++ false :: r))
    (by simp) c 0 0 [] acc [] g w
  obtain ⟨w₁, r₁⟩ := rdU_run u (false :: (List.replicate v true ++ false :: r)) rfl c acc g true
  have r₂ := pop_step .popU .rdV rfl (false :: (List.replicate v true ++ false :: r)) c u 0 [] acc
    [] g w₁ false _ rfl
  obtain ⟨w₃, r₃⟩ := rdV_run v (false :: r) rfl c u acc g true
  have r₄ := pop_step .popV (.cp1 0) rfl (false :: r) c u v [] acc [] g w₃ false _ rfl
  obtain ⟨w₅, r₅⟩ := pairs_run r c u v acc g true
  obtain ⟨w₆, r₆⟩ := clean_run r c u v ((gadBits u v c).reverse ++ acc) g w₅
  refine ⟨w₆, _, ((((r₀.trans r₁).trans r₂).trans r₃).trans r₄).le le_rfl |>.trans r₅ |>.trans
    (r₆.le le_rfl) |>.mono ?_⟩
  omega

/-- The end of the input: write `K = 2`, frame the accumulated edge list, and write the vertex
count. -/
private theorem final_run (c : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' T, RunLe prog (4 * acc.length + 720 * (c + 5) + 410)
      ⟨some .top, w, cfg [] c 0 0 [] acc [] g⟩ ⟨some .done, w', T⟩ ∧
      T (.ss .O) = delimit (Computability.encodeNat (c + 5)) ++ delimit acc.reverse ++
        Computability.encodeNat 2 := by
  have r₀ := top_empty c 0 0 [] acc [] g w
  have r₁ := emitR_run (M := prog) (self := Lab.f1) (next := .f2) (k := K.ss .O)
    (ys := Computability.encodeNat 2) rfl false (cfg [] c 0 0 [] acc [] g)
  rw [cfg_update_O] at r₁
  obtain ⟨w₂, S₂, r₂, h2a, h2b, h2f⟩ := moveB_run (M := prog) (self := Lab.f2) (next := .f3)
    (a := K.own .acc) (b := .own .pay) (d := some) (g := id) rfl (by simp) acc acc [] false
    (cfg [] c 0 0 (Computability.encodeNat 2 ++ []) acc [] g) (by simp [cfg])
    (by simp [IsBitBlock]) rfl
  have e₂ : S₂ = cfg [] c 0 0 (Computability.encodeNat 2) [] acc.reverse g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [h2f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using h2a)
      | (simpa [cfg] using h2b)
      | (rw [h2f _ (by simp) (by simp)]; simp [cfg])
  subst e₂
  obtain ⟨S₃, r₃, h3a, h3b, h3f⟩ := emitFrame_run (M := prog) (self := Lab.f3) (next := .f4)
    (a := K.own .pay) (b := .own .acc) (d := some) (g := id) rfl (by simp) id (fun _ => rfl)
    acc.reverse [] w₂ (cfg [] c 0 0 (Computability.encodeNat 2) [] acc.reverse g) rfl
    (by simp [cfg])
  have e₃ : S₃ = cfg [] c 0 0 (Computability.encodeNat 2) (delimit acc.reverse).reverse [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [h3f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using h3a)
      | (simpa [cfg] using h3b)
      | (rw [h3f _ (by simp) (by simp)]; simp [cfg])
  subst e₃
  obtain ⟨w₄, S₄, r₄, h4a, h4b, h4f⟩ := moveB_run (M := prog) (self := Lab.f4) (next := .cp1 42)
    (a := K.own .acc) (b := .ss .O) (d := some) (g := id) rfl (by simp)
    (delimit acc.reverse).reverse (delimit acc.reverse).reverse [] false
    (cfg [] c 0 0 (Computability.encodeNat 2) (delimit acc.reverse).reverse [] g)
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₄ : S₄ = cfg [] c 0 0 (delimit acc.reverse ++ Computability.encodeNat 2) [] [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [h4f _ (by simp) (by simpa using hk)];
         exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using h4a)
      | (simpa [cfg] using h4b)
      | (rw [h4f _ (by simp) (by simp)]; simp [cfg])
  subst e₄
  obtain ⟨w₅, r₅⟩ := site_run 42 [] c 0 0 (delimit acc.reverse ++ Computability.encodeNat 2)
    [] g w₄
  have hn : next 42 = .done := rfl
  rw [hn] at r₅
  refine ⟨w₅, _, ((((r₀.trans r₁).trans r₂).trans r₃).trans r₄).le le_rfl |>.trans r₅ |>.mono ?_,
    ?_⟩
  · have : siteVal ((42 : Fin 43) : ℕ) c 0 0 = c + 5 := rfl
    simp only [List.length_reverse, length_delimit, this]
    omega
  · have : siteOut 42 c 0 0 = delimit (Computability.encodeNat (c + 5)) := rfl
    simp [cfg, this]

/-! ### The function the transducer computes -/

/-- The edge loop as a function: the final vertex counter and the gadget bits, or `none` when the
input ends inside an edge. -/
private def edgesF (c : ℕ) (x : List Bool) : Option (ℕ × List Bool) :=
  if x = [] then some (c, []) else
  match h₁ : x.dropWhile id with
  | [] => none
  | _ :: r =>
    match h₂ : r.dropWhile id with
    | [] => none
    | _ :: t =>
      have : t.length < x.length := by
        have a := List.length_dropWhile_le id x
        have b := List.length_dropWhile_le id r
        rw [h₁] at a; rw [h₂] at b
        simp only [List.length_cons] at a b
        omega
      (edgesF (c + 8) t).map fun p => (p.1, gadBits (ones x) (ones r) c ++ p.2)
termination_by x.length

private theorem edgesF_nil {c : ℕ} : edgesF c [] = some (c, []) := by
  rw [edgesF]; simp

private theorem edgesF_none₁ {c : ℕ} {x : List Bool} (hx : x ≠ []) (h₁ : x.dropWhile id = []) :
    edgesF c x = none := by
  rw [edgesF]; simp only [hx, ite_false]
  split
  · rfl
  · rename_i h; rw [h₁] at h; cases h

private theorem edgesF_none₂ {c : ℕ} {x r : List Bool} {b : Bool} (hx : x ≠ [])
    (h₁ : x.dropWhile id = b :: r) (h₂ : r.dropWhile id = []) : edgesF c x = none := by
  rw [edgesF]; simp only [hx, ite_false]
  split
  · rfl
  · rename_i r' h
    rw [h₁] at h
    obtain ⟨-, rfl⟩ := List.cons.inj h
    split
    · rfl
    · rename_i h'; rw [h₂] at h'; cases h'

private theorem edgesF_cons {c : ℕ} {x r t : List Bool} {b b' : Bool} (hx : x ≠ [])
    (h₁ : x.dropWhile id = b :: r) (h₂ : r.dropWhile id = b' :: t) :
    edgesF c x = (edgesF (c + 8) t).map fun p => (p.1, gadBits (ones x) (ones r) c ++ p.2) := by
  rw [edgesF]; simp only [hx, ite_false]
  split
  · rename_i h; rw [h₁] at h; cases h
  · rename_i r' h
    rw [h₁] at h
    obtain ⟨-, rfl⟩ := List.cons.inj h
    split
    · rename_i h'; rw [h₂] at h'; cases h'
    · rename_i t' h'
      rw [h₂] at h'
      obtain ⟨-, rfl⟩ := List.cons.inj h'
      rfl

/-- The output of the edge loop started with counter `c` and accumulator `acc`. -/
private def loopOut (c : ℕ) (acc x : List Bool) : List Bool :=
  match edgesF c x with
  | none => []
  | some (N, be) => delimit (Computability.encodeNat (N + 5)) ++ delimit (acc.reverse ++ be) ++
      Computability.encodeNat 2

/-- The transducer's function on all bit strings. -/
private def convF (x : List Bool) : List Bool :=
  match x.dropWhile id with
  | [] => []
  | _ :: r => loopOut (ones x) [] r

private theorem gadBits_length_le (u v c : ℕ) :
    (gadBits u v c).length ≤ 130 * (c + u + v + 13) := by
  have hall : ∀ e ∈ Gadget.gadget u v c,
      (pairBits e.1 e.2).length ≤ 6 * (c + u + v + 13) := by
    rw [Gadget.gadget_eq]
    simp only [List.forall_mem_cons]
    and_intros <;> first
      | exact fun _ h => nomatch h
      | exact (pairBits_length_le _ _).trans (by omega)
  have hlen : ∀ l : List (ℕ × ℕ), (∀ e ∈ l, (pairBits e.1 e.2).length ≤ 6 * (c + u + v + 13)) →
      (l.flatMap fun e => pairBits e.1 e.2).length ≤ 6 * (c + u + v + 13) * l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons e l ih =>
      intro hl
      have h1 := hl e (by simp)
      have h2 := ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      omega
  have h := hlen _ hall
  have hl : (Gadget.gadget u v c).length = 21 := by simp [Gadget.gadget]
  rw [hl] at h
  exact h.trans (by omega)

/-- The step bound of the edge loop. -/
private def bnd (c L A : ℕ) : ℕ := 40000 * (c + 8 * L + 13) * (L + 1) + 4 * A + 5000

private theorem bnd_step (c u v L A G : ℕ) (hG : G ≤ 130 * (c + u + v + 13)) :
    30450 * (c + u + v + 12) + 17010 + 2 * u + 2 * v + 8 + bnd (c + 8) L (G + A) ≤
      bnd c (L + u + v + 2) A := by
  unfold bnd
  have q1 : (c + 8 + 8 * L + 13) * (L + 1) ≤ (c + 8 * (L + u + v + 2) + 13) * (L + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have q2 : (c + 8 * (L + u + v + 2) + 13) * (L + u + v + 2 + 1) =
      (c + 8 * (L + u + v + 2) + 13) * (L + 1) +
        (c + 8 * (L + u + v + 2) + 13) * (u + v + 2) := by ring
  have q3 : (c + u + v + 29) * 2 ≤ (c + 8 * (L + u + v + 2) + 13) * (u + v + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e1 : 40000 * (c + 8 * (L + u + v + 2) + 13) * (L + u + v + 2 + 1) =
      40000 * ((c + 8 * (L + u + v + 2) + 13) * (L + 1)) +
        40000 * ((c + 8 * (L + u + v + 2) + 13) * (u + v + 2)) := by
    rw [Nat.mul_assoc, q2, Nat.mul_add]
  have e0 : 40000 * (c + 8 + 8 * L + 13) * (L + 1) =
      40000 * ((c + 8 + 8 * L + 13) * (L + 1)) :=
    Nat.mul_assoc _ _ _
  rw [e0, e1]
  omega

private theorem loop_run (x : List Bool) (c : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' T, RunLe prog (bnd c x.length acc.length)
      ⟨some .top, w, cfg x c 0 0 [] acc [] g⟩ ⟨some .done, w', T⟩ ∧
      T (.ss .O) = loopOut c acc x := by
  by_cases hx : x = []
  · subst hx
    obtain ⟨w', T, r, hT⟩ := final_run c acc g w
    refine ⟨w', T, r.mono ?_, ?_⟩
    · simp only [bnd, List.length_nil]; nlinarith
    · rw [hT, loopOut, edgesF_nil]; simp
  have hsplit := ones_split x
  have r₀ := top_step x hx c 0 0 [] acc [] g w
  cases h₁ : x.dropWhile id with
  | nil =>
    rw [h₁, List.append_nil] at hsplit
    obtain ⟨w₁, r₁⟩ := rdU_run (ones x) [] rfl c acc g true
    rw [List.append_nil, ← hsplit] at r₁
    have r₂ := pop_fail .popU .rdV rfl c (ones x) 0 [] acc [] g w₁
    refine ⟨false, _, ((r₀.trans r₁).trans r₂).le le_rfl |>.mono ?_, ?_⟩
    · have : ones x ≤ x.length := by rw [length_split x]; omega
      simp only [bnd]; nlinarith
    · simp [loopOut, edgesF_none₁ hx h₁, cfg]
  | cons b r =>
    have hb := head_false h₁
    subst hb
    rw [h₁] at hsplit
    have hsplit' := ones_split r
    obtain ⟨w₁, r₁⟩ := rdU_run (ones x) (false :: r) rfl c acc g true
    rw [← hsplit] at r₁
    have r₂ := pop_step .popU .rdV rfl (false :: r) c (ones x) 0 [] acc [] g w₁ false r rfl
    cases h₂ : r.dropWhile id with
    | nil =>
      rw [h₂, List.append_nil] at hsplit'
      obtain ⟨w₃, r₃⟩ := rdV_run (ones r) [] rfl c (ones x) acc g true
      rw [List.append_nil, ← hsplit'] at r₃
      have r₄ := pop_fail .popV (.cp1 0) rfl c (ones x) (ones r) [] acc [] g w₃
      refine ⟨false, _, ((((r₀.trans r₁).trans r₂).trans r₃).trans r₄).le le_rfl |>.mono ?_, ?_⟩
      · have h1 : ones x + 1 + r.length ≤ x.length := by
          rw [length_split x, h₁, List.length_cons]; omega
        have h2 : ones r ≤ r.length := by rw [length_split r]; omega
        simp only [bnd]; nlinarith
      · simp [loopOut, edgesF_none₂ hx h₁ h₂, cfg]
    | cons b' t =>
      have hb' := head_false h₂
      subst hb'
      rw [h₂] at hsplit'
      have hx' : x = List.replicate (ones x) true ++ false ::
          (List.replicate (ones r) true ++ false :: t) := by
        have h := hsplit
        rw [hsplit'] at h
        exact h
      obtain ⟨w₁, g₁, re⟩ := edge_run (ones x) (ones r) t c acc g w
      rw [← hx'] at re
      have hlt : t.length + ones x + ones r + 2 = x.length := by
        rw [length_split x, h₁, List.length_cons, length_split r, h₂, List.length_cons]; omega
      obtain ⟨w₂, T, rl, hT⟩ := loop_run t (c + 8) ((gadBits (ones x) (ones r) c).reverse ++ acc)
        g₁ w₁
      refine ⟨w₂, T, (re.trans rl).mono ?_, ?_⟩
      · have hg := gadBits_length_le (ones x) (ones r) c
        have hb := bnd_step c (ones x) (ones r) t.length acc.length _ hg
        simp only [List.length_append, List.length_reverse]
        rw [← hlt]
        convert hb using 2
      · rw [hT]
        unfold loopOut
        rw [edgesF_cons hx h₁ h₂]
        cases edgesF (c + 8) t with
        | none => rfl
        | some p => simp [List.reverse_append, List.append_assoc]
termination_by x.length
decreasing_by omega

private theorem start_run (x : List Bool) :
    ∃ w' T, RunLe prog (600000 * (x.length + 1) ^ 2)
      ⟨some .rdN, false, cfg x 0 0 0 [] [] [] []⟩ ⟨some .done, w', T⟩ ∧
      T (.ss .O) = convF x := by
  obtain ⟨w₁, r₁⟩ := rdN_run (ones x) (x.dropWhile id) (ends_dropWhile x) false
  rw [← ones_split x] at r₁
  have hlen := length_split x
  cases h : x.dropWhile id with
  | nil =>
    rw [h] at r₁
    have r₂ := pop_fail .popN .top rfl (ones x) 0 0 [] [] [] [] w₁
    refine ⟨false, _, (r₁.trans r₂).le le_rfl |>.mono ?_, ?_⟩
    · rw [h] at hlen
      simp only [List.length_nil, Nat.add_zero] at hlen
      nlinarith
    · simp [convF, h, cfg]
  | cons b r =>
    rw [h] at r₁
    have r₂ := pop_step .popN .top rfl (b :: r) (ones x) 0 0 [] [] [] [] w₁ b r rfl
    obtain ⟨w₃, T, r₃, hT⟩ := loop_run r (ones x) [] [] true
    refine ⟨w₃, T, ((r₁.trans r₂).le le_rfl).trans r₃ |>.mono ?_, ?_⟩
    · rw [h, List.length_cons] at hlen
      simp only [bnd, List.length_nil]
      nlinarith
    · rw [hT]; simp [convF, h]

private noncomputable instance : Fintype Lab := Fintype.ofList
  ([.rdN, .popN, .top, .rdU, .popU, .rdV, .popV, .clU, .clV, .inc, .f1, .f2, .f3, .f4, .done] ++
    (List.finRange 43).map .cp1 ++ (List.finRange 43).map .cp2 ++ (List.finRange 43).map .off ++
    (List.finRange 21).map .fr ++
    ((List.finRange 43).flatMap fun j => (Finset.univ : Finset UnaryNat.Lab).toList.map (.un j)))
  (by intro l; cases l <;> simp)

/-- The transducer as a host component. -/
private noncomputable abbrev comp : Host.Comp where
  K := K
  Γ := Γ
  L := Lab
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := by simp

private theorem init_eq (x : List Bool) :
    update (β := fun k => List (Γ k)) (fun _ => []) (K.own .inp) (x.map id) =
      cfg x 0 0 0 [] [] [] [] := by
  funext k
  rcases k with k | q
  · rw [update_of_ne (by simp)]; cases k <;> rfl
  · cases q <;> simp [cfg]

/-- The gadget transducer runs in polynomial time. -/
private theorem isPolyTime_convF : ComplexityTheory.IsPolyTime convF := by
  apply Host.isPolyTime_reduction (c := comp) (cX := K.own .inp) (cO := K.ss .O)
    (gX := id) (start := Lab.rdN) (done := Lab.done) (Equiv.refl Bool) convF
    (Polynomial.C 600000 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  obtain ⟨w, T, r, hT⟩ := start_run x
  refine ⟨w, T, ?_, ?_⟩
  · rw [init_eq]
    simpa using r
  · change T (.ss .O) = (convF x).map id
    simpa using hT

/-! ### The transducer on graph encodings -/

private theorem bitEncode_edges (l : List (ℕ × ℕ)) :
    bitEncode l = l.flatMap fun e => pairBits e.1 e.2 := by
  change (l.map bitEncode |>.map delimit).flatten = _
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.map_cons, List.flatten_cons, ih, List.flatMap_cons]
    congr 1

private theorem edgesF_edgeBits :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ),
      edgesF c (edgeBits es) = some (c + 8 * es.length, bitEncode (Gadget.gad c es))
  | [], c => by simp [edgeBits, edgesF_nil, Gadget.gad]; rfl
  | (u, v) :: es, c => by
    have hx : edgeBits ((u, v) :: es) =
        List.replicate u true ++ false :: (List.replicate v true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    rw [hx, edgesF_cons (by simp) (GraphColoring.Hardness.dropWhile_unary _ _)
      (GraphColoring.Hardness.dropWhile_unary _ _), edgesF_edgeBits es (c + 8),
      GraphColoring.Hardness.ones_unary, GraphColoring.Hardness.ones_unary]
    simp only [Option.map_some, Gadget.gad, bitEncode_edges, List.flatMap_append, gadBits,
      List.length_cons]
    congr 2
    omega

/-- On graph encodings the transducer outputs the encoded CUT COVER instance. -/
private theorem convF_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    convF (encodeE n es) = bitEncode (Gadget.target n es) := by
  rw [encodeE_eq, convF, GraphColoring.Hardness.dropWhile_unary]
  simp only [loopOut, GraphColoring.Hardness.ones_unary, edgesF_edgeBits, List.reverse_nil,
    List.nil_append, List.append_assoc]
  unfold Gadget.target
  rw [show bitEncode ((n + 8 * es.length + 5, Gadget.gad n es, 2) : GraphColoringInstance) =
    delimit (bitEncode (n + 8 * es.length + 5)) ++ (delimit (bitEncode (Gadget.gad n es)) ++
      bitEncode (2 : ℕ)) from rfl]
  simp only [BinaryNatEncoding.bitEncode_nat]

end Transducer

end Helpers

/-- **SAT reduces to CUT COVER.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Motwani and Naor (1994), Theorem 2.1; Crescenzi and Kann,
MINIMUM CUT COVER. -/
public theorem satDec_polyManyOneRed_cutCover :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cutCoverDec
    := by
  refine ⟨Transducer.convF ∘ Cslib.Complexity.Karp.reduceCol,
    MetaMathlibExt.ComplexityTheory.IsPolyTime.comp Cslib.Complexity.Karp.isPolyTime_reduceCol
      Transducer.isPolyTime_convF, fun x => ?_⟩
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, h, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [h, Transducer.convF_encodeE]
  exact (Gadget.cutCoverDec_target hb).symm

/-- **CUT COVER is NP-complete.** Decode a bitstring as a triple $(n,E,K)$ using the canonical
bitstring encoding. Here $n$ and $K$ are natural numbers and $E$ is a list of pairs of natural
numbers. Reject decoding failures, endpoints outside $[0,n)$, loops and repeated edges
(in either orientation). Accept a well-formed triple exactly when there is a family of at most
$K$ vertex subsets such that for each edge some subset contains exactly one endpoint. The
vertex set and the family of cuts may both be empty.

This decision problem belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: The decision result for this encoding is derived here. For NP-completeness, see
[R. Motwani and J. Naor, *On exact and approximate cut covers of graphs* (Stanford technical
note STAN-CS-TN-94-11, 1994, Theorem 2.1)][motwani1994cutcovers] (not read; unverified).
For the optimization problem, see [P. Crescenzi and V. Kann (eds.), *A compendium of NP
optimization problems* (web edition, 2000, MINIMUM CUT COVER)][crescenzi2000compendium]
(not read; unverified) and [R. Loulou, *Minimal cut cover of a graph with an application
to the testing of electronic boards* (Operations Research Letters 12, 1992,
pp. 301-305)][loulou1992cutcover] (not read; unverified). -/
public theorem cutCover_npComplete : Cslib.Complexity.NPComplete cutCoverDec :=
  Cslib.Complexity.NPComplete.mk cutCover_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_cutCover)

end MetaMathlibExt.Complexity.NPComplete.CutCover
