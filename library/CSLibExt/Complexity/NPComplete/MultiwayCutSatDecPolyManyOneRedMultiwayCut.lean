/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiwayCutDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to MULTIWAY CUT

`MetaMathlibExt.Complexity.NPComplete.MultiwayCut.satDec_polyManyOneRed_multiwayCut`
uses the reduction to three-colorability and replaces each source edge with a gadget
whose minimum cut cost detects whether its endpoints have different colors.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCut

section Helpers

open Cslib.Complexity.Karp BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

private abbrev Color := Fin 3
private abbrev Site := Fin 41

private def permutations : List (Color × Color × Color) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

private def terminals (i : Fin 6) : Color × Color × Color :=
  permutations[i.val]'(by simp [permutations])

private def site (i j : Fin 6) : Site := ⟨5 + 6 * i + j, by omega⟩

private def pin (a : Color) : Site := ⟨a, by omega⟩

-- Each allowed color has an edge to its terminal and a second connection
-- through a private subdivision vertex.
private def arm (i : Fin 6) : List (Site × Site) :=
  let (a, b, c) := terminals i
  let x := site i 0
  let y := site i 1
  let p := site i 2
  let q := site i 3
  let r := site i 4
  let s := site i 5
  [(x, 3), (y, 4), (y, x),
    (x, pin a), (x, pin b), (p, x), (p, pin a), (q, x), (q, pin b),
    (y, pin b), (y, pin c), (r, y), (r, pin b), (s, y), (s, pin c)]

private def template : List (Site × Site) := (List.finRange 6).flatMap arm

private theorem template_nodup : template.Nodup := by decide

private theorem template_order :
    ∀ e ∈ template, 5 ≤ e.1.val ∧ e.2.val < e.1.val := by
  intro e he
  have h : template.all (fun p => decide (5 ≤ p.1.val ∧ p.2.val < p.1.val)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

private def mismatch (a b : Color) : ℕ := if a = b then 0 else 1

private theorem mismatch_triangle (a b c : Color) :
    mismatch a c ≤ mismatch b a + mismatch b c := by
  by_cases h₁ : b = a <;> by_cases h₂ : b = c <;> by_cases h₃ : a = c <;>
    simp_all [mismatch]

private def cost {α : Type} (f : α → Color) (es : List (α × α)) : ℕ :=
  (es.map fun e => mismatch (f e.1) (f e.2)).sum

private theorem cost_append {α : Type} (f : α → Color) (es fs : List (α × α)) :
    cost f (es ++ fs) = cost f es + cost f fs := by simp [cost]

private theorem cost_map {α β : Type} (f : β → Color) (g : α → β)
    (es : List (α × α)) :
    cost f (es.map fun e => (g e.1, g e.2)) = cost (f ∘ g) es := by
  simp [cost, Function.comp_def]

private theorem cost_congr {α : Type} {f g : α → Color} {es : List (α × α)}
    (h : ∀ e ∈ es, f e.1 = g e.1 ∧ f e.2 = g e.2) : cost f es = cost g es := by
  unfold cost
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  rw [(h e he).1, (h e he).2]

private def weighted (a b c u v x y : Color) : ℕ :=
  mismatch x u + mismatch y v + mismatch y x +
    2 * (mismatch x a + mismatch x b + mismatch y b + mismatch y c)

private def optimum (a b c u v : Color) : ℕ :=
  if u = b ∧ v = b then 4
  else if u = v ∨ (u = c ∧ v = a) then 6 else 5

private theorem weighted_spec (i : Fin 6) :
    let (a, b, c) := terminals i
    ∀ u v, (∀ x y, optimum a b c u v ≤ weighted a b c u v x y) ∧
      ∃ x y, weighted a b c u v x y = optimum a b c u v := by
  revert i
  decide

set_option maxHeartbeats 1000000 in
-- Check the six permutations for each pair of endpoint colors.
private theorem optimum_sum (u v : Color) :
    ((List.finRange 6).map fun i =>
      let (a, b, c) := terminals i
      optimum a b c u v).sum = if u = v then 32 else 31 := by
  revert u v
  decide

set_option maxHeartbeats 1000000 in
-- Expand the fifteen edges before summing the four path inequalities.
private theorem arm_ge (f : Site → Color) (hf : ∀ a, f (pin a) = a) (i : Fin 6) :
    (let (a, b, c) := terminals i; optimum a b c (f 3) (f 4)) ≤ cost f (arm i) := by
  cases ht : terminals i with
  | mk a bc =>
    obtain ⟨b, c⟩ := bc
    have h := weighted_spec i
    rw [ht] at h
    have hlo := (h (f 3) (f 4)).1 (f (site i 0)) (f (site i 1))
    have h₁ := mismatch_triangle (f (site i 0)) (f (site i 2)) a
    have h₂ := mismatch_triangle (f (site i 0)) (f (site i 3)) b
    have h₃ := mismatch_triangle (f (site i 1)) (f (site i 4)) b
    have h₄ := mismatch_triangle (f (site i 1)) (f (site i 5)) c
    simp only [arm, ht, cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hf]
    unfold weighted at hlo
    omega

private theorem sum_cost {α β : Type} (f : α → Color) (g : β → List (α × α)) (l : List β) :
    cost f (l.flatMap g) = (l.map fun i => cost f (g i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [cost_append, ih]

private theorem sum_le_sum {α : Type} (l : List α) {f g : α → ℕ}
    (h : ∀ i ∈ l, f i ≤ g i) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem template_ge (f : Site → Color) (hf : ∀ a, f (pin a) = a) :
    (if f 3 = f 4 then 32 else 31) ≤ cost f template := by
  rw [← optimum_sum (f 3) (f 4), template, sum_cost]
  exact sum_le_sum _ fun i _ => arm_ge f hf i

set_option maxHeartbeats 2000000 in
-- Elaborating the local coloring also evaluates the six sites in each arm.
private theorem template_attain (u v : Color) :
    ∃ f : Site → Color, (∀ a, f (pin a) = a) ∧ f 3 = u ∧ f 4 = v ∧
      cost f template = if u = v then 32 else 31 := by
  classical
  have h (i : Fin 6) : ∃ x y,
      let (a, b, c) := terminals i
      weighted a b c u v x y = optimum a b c u v := by
    cases ht : terminals i with
    | mk a bc =>
      obtain ⟨b, c⟩ := bc
      have hs := weighted_spec i
      rw [ht] at hs
      exact (hs u v).2
  choose x y hxy using h
  let f (s : Site) : Color :=
    if hs : s.val < 3 then ⟨s.val, hs⟩
    else if s.val = 3 then u
    else if s.val = 4 then v
    else
      let i : Fin 6 := ⟨(s.val - 5) / 6, by omega⟩
      if (s.val - 5) % 6 = 1 ∨ 4 ≤ (s.val - 5) % 6 then y i else x i
  have fp (a : Color) : f (pin a) = a := by simp [f, pin, a.isLt]
  have f3 : f 3 = u := by simp [f]
  have f4 : f 4 = v := by simp [f]
  have fs (i j : Fin 6) :
      f (site i j) = if j.val = 1 ∨ 4 ≤ j.val then y i else x i := by
    have hi : (5 + 6 * i.val + j.val - 5) / 6 = i.val := by omega
    have hj : (5 + 6 * i.val + j.val - 5) % 6 = j.val := by omega
    have h₁ : ¬5 + 6 * i.val + j.val < 3 := by omega
    have h₂ : 5 + 6 * i.val + j.val ≠ 3 := by omega
    have h₃ : 5 + 6 * i.val + j.val ≠ 4 := by omega
    simp [f, site, h₁, h₂, h₃, hi, hj]
  refine ⟨f, fp, f3, f4, ?_⟩
  rw [← optimum_sum u v, template, sum_cost]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have hopt := hxy i
  cases ht : terminals i with
  | mk a bc =>
    obtain ⟨b, c⟩ := bc
    rw [ht] at hopt
    have hx₀ : f (site i 0) = x i := fs i 0
    have hx₂ : f (site i 2) = x i := fs i 2
    have hx₃ : f (site i 3) = x i := fs i 3
    have hy₁ : f (site i 1) = y i := fs i 1
    have hy₄ : f (site i 4) = y i := fs i 4
    have hy₅ : f (site i 5) = y i := fs i 5
    have hz (a : Color) : mismatch a a = 0 := by simp [mismatch]
    simp only [arm, ht, cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      fp, f3, f4, hx₀, hx₂, hx₃, hy₁, hy₄, hy₅, hz]
    unfold weighted at hopt
    omega

private def resolve (k u v : ℕ) (s : Site) : ℕ :=
  if s.val < 3 then s.val
  else if s.val = 3 then u
  else if s.val = 4 then v
  else k + (s.val - 5)

private def block (k : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  template.map fun p => (resolve k e.1 e.2 p.1, resolve k e.1 e.2 p.2)

private def edges (k : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (u, v) :: es => block k (u + 3, v + 3) ++ edges (k + 36) es

private def graphInstance (n : ℕ) (es : List (ℕ × ℕ)) : MultiwayCutInstance :=
  (n + 3 + 36 * es.length, edges (n + 3) es, [0, 1, 2], 31 * es.length)

private theorem resolve_injective {k u v : ℕ}
    (hu : 3 ≤ u) (hv : 3 ≤ v) (huk : u < k) (hvk : v < k) (hne : u ≠ v) :
    Function.Injective (resolve k u v) := by
  intro a b h
  apply Fin.ext
  unfold resolve at h
  split at h <;> split at h <;> try omega
  all_goals split at h <;> try omega
  all_goals split at h <;> try omega
  all_goals split at h <;> try omega
  all_goals split at h <;> omega

private theorem resolve_order {k u v : ℕ} (hk : 3 ≤ k) (hu : u < k) (hv : v < k)
    {a b : Site} (ha : 5 ≤ a.val) (hb : b.val < a.val) :
    k ≤ resolve k u v a ∧ resolve k u v a < k + 36 ∧
      resolve k u v b < resolve k u v a := by
  have h₁ : ¬a.val < 3 := by omega
  have h₂ : a.val ≠ 3 := by omega
  have h₃ : a.val ≠ 4 := by omega
  simp only [resolve, h₁, h₂, h₃, ite_false]
  split <;> try omega
  split <;> try omega
  split <;> omega

private theorem block_order {k u v : ℕ} (hk : 3 ≤ k) (hu : u < k) (hv : v < k) :
    ∀ e ∈ block k (u, v), k ≤ e.1 ∧ e.1 < k + 36 ∧ e.2 < e.1 := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  exact resolve_order hk hu hv (template_order p hp).1 (template_order p hp).2

private theorem edges_good {n k : ℕ} {es : List (ℕ × ℕ)} (hk : n + 3 ≤ k)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (edges k es).Nodup ∧
      ∀ e ∈ edges k es, k ≤ e.1 ∧ e.1 < k + 36 * es.length ∧ e.2 < e.1 := by
  induction es generalizing k with
  | nil => simp [edges]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    obtain ⟨hu, hv, huv⟩ := he (u, v) (by simp)
    have horder := block_order (k := k) (u := u + 3) (v := v + 3)
      (by omega) (by omega) (by omega)
    have hinj := resolve_injective (k := k) (u := u + 3) (v := v + 3)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hnodup : (block k (u + 3, v + 3)).Nodup := by
      apply template_nodup.map
      intro x y h
      exact Prod.ext (hinj (congrArg Prod.fst h)) (hinj (congrArg Prod.snd h))
    obtain ⟨hn, ht⟩ := ih (k := k + 36) (by omega) fun e he' => he e (by simp [he'])
    simp only [edges, List.nodup_append, List.mem_append, List.length_cons]
    refine ⟨⟨hnodup, hn, ?_⟩, ?_⟩
    · intro e h₁ e' h₂ hEq
      subst e'
      have := (horder e h₁).2.1
      have := (ht e h₂).1
      omega
    · intro e h
      rcases h with h | h
      · obtain ⟨h₁, h₂, h₃⟩ := horder e h
        exact ⟨h₁, by omega, h₃⟩
      · obtain ⟨h₁, h₂, h₃⟩ := ht e h
        exact ⟨by omega, by omega, h₃⟩

private theorem graph_wellFormed {n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (graphInstance n es) := by
  obtain ⟨hn, ho⟩ := edges_good (k := n + 3) le_rfl he
  refine ⟨hn, ?_, show [0, 1, 2].Nodup by decide, ?_⟩
  · intro e h
    obtain ⟨_, hlt, hdesc⟩ := ho e h
    refine ⟨hlt, by change _ < n + 3 + 36 * es.length; omega, by omega, ?_⟩
    intro hr
    have := (ho (e.2, e.1) hr).2.2
    simp only at this
    omega
  · intro t ht
    simp [graphInstance] at ht ⊢
    omega

private theorem cost_edges_ge {g : ℕ → Color} (hg : ∀ a : Color, g a.val = a)
    {n k : ℕ} {es : List (ℕ × ℕ)} (hk : n + 3 ≤ k)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    31 * es.length ≤ cost g (edges k es) ∧
      (cost g (edges k es) ≤ 31 * es.length →
        ∀ e ∈ es, g (e.1 + 3) ≠ g (e.2 + 3)) := by
  induction es generalizing k with
  | nil => simp [edges, cost]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    obtain ⟨hlo, ht⟩ := ih (k := k + 36) (by omega) fun e h => he e (by simp [h])
    have hp (a : Color) : (g ∘ resolve k (u + 3) (v + 3)) (pin a) = a := by
      simpa [Function.comp_def, resolve, pin, a.isLt] using hg a
    have hblock := template_ge _ hp
    change (if g (u + 3) = g (v + 3) then 32 else 31) ≤
      cost (g ∘ resolve k (u + 3) (v + 3)) template at hblock
    have hcost : cost g (block k (u + 3, v + 3)) =
        cost (g ∘ resolve k (u + 3) (v + 3)) template := cost_map ..
    rw [← hcost] at hblock
    simp only [edges, cost_append, List.length_cons]
    refine ⟨by split at hblock <;> omega, ?_⟩
    intro h
    have hn : g (u + 3) ≠ g (v + 3) := by
      intro hh
      rw [ite_eq_left hh] at hblock
      omega
    intro e hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hn
    · rw [ite_eq_right hn] at hblock
      exact ht (by omega) e hmem

private theorem cost_edges_attain {base : ℕ → Color}
    (hp : ∀ a : Color, base a.val = a) {n k : ℕ} {es : List (ℕ × ℕ)}
    (hk : n + 3 ≤ k) (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hc : ∀ e ∈ es, base (e.1 + 3) ≠ base (e.2 + 3)) :
    ∃ g : ℕ → Color, (∀ i < k, g i = base i) ∧ cost g (edges k es) = 31 * es.length := by
  induction es generalizing k base with
  | nil => exact ⟨base, fun _ _ => rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    obtain ⟨hu, hv, _⟩ := he (u, v) (by simp)
    have hd := hc (u, v) (by simp)
    obtain ⟨f, hf, hfu, hfv, hfc⟩ := template_attain (base (u + 3)) (base (v + 3))
    rw [ite_eq_right hd] at hfc
    let paint (i : ℕ) : Color :=
      if h : k ≤ i ∧ i < k + 36 then f ⟨5 + (i - k), by omega⟩ else base i
    have paint_old (i : ℕ) (hi : i < k) : paint i = base i :=
      dite_eq_right fun h => (Nat.not_le_of_gt hi) h.1
    have paint_frame (s : Site) :
        paint (resolve k (u + 3) (v + 3) s) = f s := by
      unfold resolve
      split
      · rename_i hs
        have hpin : pin ⟨s.val, hs⟩ = s := rfl
        rw [paint_old _ (by omega), hp ⟨s.val, hs⟩, ← hf ⟨s.val, hs⟩, hpin]
      · split
        · rename_i hs
          have hs' : s = 3 := Fin.ext hs
          rw [hs', paint_old _ (by omega), hfu]
        · split
          · rename_i hs
            have hs' : s = 4 := Fin.ext hs
            rw [hs', paint_old _ (by omega), hfv]
          · have h : k ≤ k + (s.val - 5) ∧ k + (s.val - 5) < k + 36 := by omega
            simp only [paint, dite_eq_left h]
            apply congrArg f
            exact Fin.ext (by rw [Fin.val_mk]; omega)
    obtain ⟨g, hg, hgc⟩ := ih (base := paint) (k := k + 36)
      (fun a => (paint_old _ (by omega)).trans (hp a)) (by omega)
      (fun e hm => he e (by simp [hm])) (fun e hm => by
        have hmem : e ∈ (u, v) :: es := by simp [hm]
        have hh := he e hmem
        rw [paint_old _ (by omega), paint_old _ (by omega)]
        exact hc e hmem)
    refine ⟨g, fun i hi => (hg i (by omega)).trans (paint_old i hi), ?_⟩
    have hblock : cost g (block k (u + 3, v + 3)) = 31 := by
      unfold block
      rw [cost_map, ← hfc]
      apply cost_congr
      intro e hmem
      have ho := template_order e hmem
      obtain ⟨_, hb₁, hb₂⟩ := resolve_order
        (k := k) (u := u + 3) (v := v + 3) (by omega) (by omega) (by omega) ho.1 ho.2
      change g (resolve k (u + 3) (v + 3) e.1) = f e.1 ∧
        g (resolve k (u + 3) (v + 3) e.2) = f e.2
      exact ⟨(hg _ hb₁).trans (paint_frame _), (hg _ (by omega)).trans (paint_frame _)⟩
    simp only [edges, cost_append, hblock, hgc, List.length_cons]
    omega

private theorem cost_eq_filter (g : ℕ → Color) (es : List (ℕ × ℕ)) :
    cost g es = (es.filter fun e => decide (g e.1 ≠ g e.2)).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : g e.1 = g e.2 <;>
      simp_all [cost, mismatch, Nat.add_comm]

private theorem no_long_cut_iff (g : ℕ → Color) (es : List (ℕ × ℕ)) (K : ℕ) :
    (¬ ∃ cut : List (ℕ × ℕ), cut.Sublist es ∧ cut.length = K + 1 ∧
      ∀ e ∈ cut, g e.1 ≠ g e.2) ↔ cost g es ≤ K := by
  rw [cost_eq_filter]
  let good (e : ℕ × ℕ) : Bool := decide (g e.1 ≠ g e.2)
  change _ ↔ (es.filter good).length ≤ K
  constructor
  · intro h
    by_contra! hlt
    apply h
    refine ⟨(es.filter good).take (K + 1),
      (List.take_sublist ..).trans (List.filter_sublist ..), ?_, ?_⟩
    · rw [List.length_take, min_eq_left (by omega)]
    · intro e hm
      have hp := (List.mem_filter.mp ((List.take_sublist ..).subset hm)).2
      exact of_decide_eq_true hp
  · rintro h ⟨cut, hsub, hlen, hc⟩
    have hf : cut.filter good = cut := List.filter_eq_self.mpr
      (fun e he => decide_eq_true (hc e he))
    have hs := (hsub.filter good).length_le
    rw [hf, hlen] at hs
    omega

private theorem pin_index (a : Color) : [0, 1, 2].getD a.val 0 = a.val := by
  revert a
  decide

private theorem graph_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    MultiwayCutFeasible (graphInstance n es) ↔ ∃ c, ColProper c es := by
  let N := n + 3 + 36 * es.length
  constructor
  · rintro ⟨assign, _, hbounded, hpins, hcut⟩
    change ∀ i < N, assign.getD i 0 < 3 at hbounded
    let g (i : ℕ) : Color :=
      if h : i < N then ⟨assign.getD i 0, hbounded i h⟩ else 0
    have hg (i : ℕ) (hi : i < N) : (g i).val = assign.getD i 0 := by simp [g, hi]
    have hp (a : Color) : g a.val = a := by
      apply Fin.ext
      rw [hg _ (by dsimp [N]; omega)]
      have hh := hpins a.val (show a.val < 3 from a.isLt)
      change assign.getD ([0, 1, 2].getD a.val 0) 0 = a.val at hh
      simpa only [pin_index] using hh
    have hc : cost g (edges (n + 3) es) ≤ 31 * es.length := by
      apply (no_long_cut_iff ..).mp
      rintro ⟨cut, hsub, hl, hne⟩
      apply hcut
      refine ⟨cut, hsub, hl, ?_⟩
      intro e hm hEq
      obtain ⟨_, hlt, hdesc⟩ := (edges_good (k := n + 3) le_rfl he).2 e (hsub.subset hm)
      exact hne e hm (Fin.ext ((hg _ hlt).trans (hEq.trans (hg _ (by omega)).symm)))
    exact ⟨fun i => g (i + 3), (cost_edges_ge hp le_rfl he).2 hc⟩
  · rintro ⟨c, hc⟩
    let base (i : ℕ) : Color := if h : i < 3 then ⟨i, h⟩ else c (i - 3)
    have hp (a : Color) : base a.val = a := by simp [base, a.isLt]
    have hb (i : ℕ) : base (i + 3) = c i := by
      have hi : ¬ i + 3 < 3 := by omega
      simp [base, hi]
    obtain ⟨g, hg, hcost⟩ := cost_edges_attain hp (k := n + 3) le_rfl he
      (fun e hm => by rw [hb, hb]; exact hc e hm)
    let assign := (List.range N).map fun i => (g i).val
    have ha (i : ℕ) (hi : i < N) : assign.getD i 0 = (g i).val := by
      simp [assign, List.getD_eq_getElem?_getD, hi]
    refine ⟨assign, by simp [assign, N, graphInstance], ?_, ?_, ?_⟩
    · intro i hi
      change assign.getD i 0 < 3
      exact (ha i hi).symm ▸ (g i).isLt
    · intro i hi
      have hi' : i < 3 := hi
      let a : Color := ⟨i, hi'⟩
      change assign.getD ([0, 1, 2].getD a.val 0) 0 = a.val
      rw [pin_index, ha _ (by dsimp [N]; omega), hg _ (by omega), hp]
    · rintro ⟨cut, hsub, hl, hne⟩
      apply (no_long_cut_iff g _ _).2 hcost.le
      refine ⟨cut, hsub, hl, ?_⟩
      intro e hm hEq
      obtain ⟨_, hlt, hdesc⟩ := (edges_good (k := n + 3) le_rfl he).2 e (hsub.subset hm)
      apply hne e hm
      rw [ha _ hlt, ha _ (by omega), hEq]

open ComplexityTheory Cslib.Complexity Cslib.Complexity.PolynomialEncoding.FrameLoop
open Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polyLengthLe polySize)

private abbrev Bits := List Bool

private theorem poly_id : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode

private def pack (x y : Bits) : Bits := delimit x ++ y

private theorem pack_length (x y : Bits) : (pack x y).length = 2 * x.length + 1 + y.length := by
  simp [pack, length_delimit]

@[simp] private theorem first_pack (x y : Bits) : firstFrame (pack x y) = x := by
  simp [pack]

@[simp] private theorem after_pack (x y : Bits) : afterFrame (pack x y) = y := by
  simp [pack]

@[simp] private theorem pack_isEmpty (x y : Bits) : (pack x y).isEmpty = false := by
  cases x <;> rfl

open Turing Function TM2Program in
private theorem poly_length_word :
    IsPolyTime (fun x : Bits => delimit (Computability.encodeNat x.length)) := by
  let c := UnaryNat.component true
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨U, hr, ho, _⟩ := UnaryNat.run_framed x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨false, U, by simpa [c, S, UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private theorem poly_length_bits :
    IsPolyTime (fun x : Bits => Computability.encodeNat x.length) := by
  have he : (fun x : Bits => Computability.encodeNat x.length) =
      firstFrame ∘ (fun x : Bits => delimit (Computability.encodeNat x.length)) := by
    funext x
    simpa [Function.comp_def, pack] using (first_pack (Computability.encodeNat x.length) []).symm
  rw [he]
  exact poly_length_word.comp polyFirstFrame

private def dropStep (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else pack (firstFrame s).tail (afterFrame s).tail

private theorem dropStep_poly : IsPolyTime dropStep :=
  polyIte (polyFirstFrame.comp polyIsEmpty) poly_id
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))

private theorem dropStep_length (s : Bits) : (dropStep s).length ≤ s.length + 1 := by
  unfold dropStep
  split
  · omega
  · rw [pack_length]
    have h₁ := length_frames s
    have h₂ := List.length_tail (l := firstFrame s)
    have h₃ := List.length_tail (l := afterFrame s)
    omega

private def dropBy (x y : Bits) : Bits :=
  let s := pack x y
  afterFrame (dropStep^[(bitEncode s).length + 1] s)

private theorem dropBy_poly {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => dropBy (f s) (g s)) :=
  ((polyPack hf hg).comp (dropStep_poly.iterate 3 (fun s => by
    simp only [length_bitEncode_bits]
    have := dropStep_length s
    omega))).comp polyAfterFrame

private theorem drop_iterate (x y : Bits) (j : ℕ) (h : x.length ≤ j) :
    dropStep^[j] (pack x y) = pack [] (y.drop x.length) := by
  induction j generalizing x y with
  | zero =>
    have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hx]
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases x with
    | nil =>
      rw [show dropStep (pack [] y) = pack [] y by simp [dropStep]]
      exact ih [] y (by simp)
    | cons b x =>
      have h' : x.length ≤ j := by simp only [List.length_cons] at h; omega
      rw [show dropStep (pack (b :: x) y) = pack x y.tail by simp [dropStep],
        ih x y.tail h']
      cases y <;> simp

private theorem dropBy_eq (x y : Bits) : dropBy x y = y.drop x.length := by
  have h : x.length ≤ (bitEncode (pack x y)).length + 1 := by
    simp only [length_bitEncode_bits, pack_length]
    omega
  simp only [dropBy, drop_iterate x y _ h, after_pack]

private def wordSite (k u v : Bits) (s : Site) : Bits :=
  if s.val < 3 then List.replicate s.val true
  else if s.val = 3 then u ++ [true, true, true]
  else if s.val = 4 then v ++ [true, true, true]
  else k ++ List.replicate (s.val - 5) true

private theorem wordSite_length (k u v : Bits) (s : Site) :
    (wordSite k u v s).length = resolve k.length (u.length + 3) (v.length + 3) s := by
  simp only [wordSite, resolve]
  split
  · exact List.length_replicate
  · split
    · simp
    · split <;> simp

private theorem wordSite_poly {k u v : Bits → Bits}
    (hk : IsPolyTime k) (hu : IsPolyTime u) (hv : IsPolyTime v) (s : Site) :
    IsPolyTime (fun x => wordSite (k x) (u x) (v x) s) := by
  unfold wordSite
  split
  · exact polyConst _
  · split
    · exact polyAppend hu (polyConst _)
    · split
      · exact polyAppend hv (polyConst _)
      · exact polyAppend hk (polyConst _)

private def wordEdges (k u v : Bits) : Bits :=
  template.flatMap fun p => delimit (pack
    (Computability.encodeNat (wordSite k u v p.1).length)
    (Computability.encodeNat (wordSite k u v p.2).length))

private theorem encode_list {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap (fun a => delimit (bitEncode a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change delimit (bitEncode a) ++ bitEncode l = _
    simp [ih]

private theorem encode_append {α : Type} [BitstringEncoding α] (l r : List α) :
    bitEncode (l ++ r) = bitEncode l ++ bitEncode r := by
  simp [encode_list]

private theorem wordEdges_eq (k u v : Bits) :
    wordEdges k u v = bitEncode (block k.length (u.length + 3, v.length + 3)) := by
  simp only [wordEdges, block, encode_list, List.flatMap_map, wordSite_length]
  rfl

private theorem wordEdges_poly {k u v : Bits → Bits}
    (hk : IsPolyTime k) (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun x => wordEdges (k x) (u x) (v x)) := by
  have h (l : List (Site × Site)) : IsPolyTime (fun x => l.flatMap fun p =>
      delimit (pack (Computability.encodeNat (wordSite (k x) (u x) (v x) p.1).length)
        (Computability.encodeNat (wordSite (k x) (u x) (v x) p.2).length))) := by
    induction l with
    | nil => exact polyConst []
    | cons p l ih =>
      exact polyAppend ((polyPack ((wordSite_poly hk hu hv p.1).comp poly_length_bits)
        ((wordSite_poly hk hu hv p.2).comp poly_length_bits)).comp polyDelimit) ih
  exact h template

private def edgeFrames : List (ℕ × ℕ) → Bits
  | [] => []
  | (u, v) :: es => pack (List.replicate u true) (pack (List.replicate v true) (edgeFrames es))

private def frameUnary : Bits → Bits :=
  scan (fun (_ : Unit) b => ((), if b then [true, true] else [false])) (fun _ => []) ()

private theorem frameUnary_run (n : ℕ) (r : Bits) :
    frameUnary (List.replicate n true ++ false :: r) =
      pack (List.replicate n true) (frameUnary r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    change true :: true :: frameUnary (List.replicate n true ++ false :: r) = _
    rw [ih]
    rfl

private theorem edgeBits_cons (u v : ℕ) (es : List (ℕ × ℕ)) :
    edgeBits ((u, v) :: es) =
      List.replicate u true ++ false :: (List.replicate v true ++ false :: edgeBits es) := by
  simp [edgeBits, List.append_assoc]

private theorem edgeBits_length (es : List (ℕ × ℕ)) : es.length ≤ (edgeBits es).length := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    rw [edgeBits_cons]
    simp only [List.length_cons, List.length_append, List.length_replicate]
    omega

private theorem edgeFrames_length (es : List (ℕ × ℕ)) :
    es.length ≤ (edgeFrames es).length := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    simp only [edgeFrames, List.length_cons, pack_length, List.length_replicate]
    omega

private theorem frameUnary_edges (es : List (ℕ × ℕ)) :
    frameUnary (edgeBits es) = edgeFrames es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    rw [edgeBits_cons, frameUnary_run, frameUnary_run, ih, edgeFrames]

private def budgetStep : Fin 3 → Bool → Fin 3 × Bits
  | q, true => (q, [])
  | 0, false => (1, [])
  | 1, false => (2, [])
  | _, false => (1, List.replicate 31 false)

private def budgetUnary : Bits → Bits := scan budgetStep (fun _ => []) 0

private theorem budget_skip (n : ℕ) (r : Bits) (q : Fin 3) :
    scan budgetStep (fun _ => []) q (List.replicate n true ++ r) =
      scan budgetStep (fun _ => []) q r := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, List.cons_append, scan, budgetStep,
      List.nil_append] using ih

private theorem budget_edges (es : List (ℕ × ℕ)) :
    scan budgetStep (fun _ => []) 1 (edgeBits es) = List.replicate (31 * es.length) false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    rw [edgeBits_cons, budget_skip]
    change scan budgetStep (fun _ => []) 2
      (List.replicate v true ++ false :: edgeBits es) = _
    rw [budget_skip]
    change List.replicate 31 false ++ scan budgetStep (fun _ => []) 1 (edgeBits es) = _
    rw [ih, ← List.replicate_add]
    congr 1
    simp only [List.length_cons]
    omega

private theorem budget_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    budgetUnary (encodeE n es) = List.replicate (31 * es.length) false := by
  rw [encodeE_eq, budgetUnary, budget_skip]
  exact budget_edges es

-- The loop keeps a reserve of bits and discards one reserve bit for each
-- bit emitted. This bounds the growth of each step by a constant.
private def state (rest k pad out : Bits) : Bits := pack rest (pack k (pack pad out))

private def loopStep (s : Bits) : Bits :=
  let rest := firstFrame s
  let tail := afterFrame s
  let k := firstFrame tail
  let pad := firstFrame (afterFrame tail)
  let out := afterFrame (afterFrame tail)
  let next := afterFrame rest
  let new := wordEdges k (firstFrame rest) (firstFrame next)
  if !rest.isEmpty && decide (new.length ≤ pad.length) then
    state (afterFrame next) (k ++ List.replicate 36 true) (dropBy new pad) (out ++ new)
  else s

private theorem loopStep_poly : IsPolyTime loopStep := by
  have hr := polyFirstFrame
  have ht := polyAfterFrame
  have hk := ht.comp hr
  have hp := (ht.comp ht).comp hr
  have ho := (ht.comp ht).comp ht
  have hn := wordEdges_poly hk (hr.comp hr) ((hr.comp ht).comp hr)
  have hl := (polyPair hp hn).comp polyLengthLe
  have hguard := IsPolyTime.combine Bool.and (polyNotB (hr.comp polyIsEmpty)) hl
  exact polyIte hguard
    (polyPack ((hr.comp ht).comp ht) (polyPack (polyAppend hk (polyConst _))
      (polyPack (dropBy_poly hn hp) (polyAppend ho hn)))) poly_id

private theorem loopStep_length (s : Bits) : (loopStep s).length ≤ s.length + 75 := by
  dsimp only [loopStep]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := h.2
    rw [state, pack_length, pack_length, pack_length, dropBy_eq, List.length_drop]
    simp only [List.length_append, List.length_replicate]
    have h₁ := length_frames s
    have h₂ := length_frames (afterFrame s)
    have h₃ := length_frames (afterFrame (afterFrame s))
    have h₄ := length_afterFrame_le (firstFrame s)
    have h₅ := length_afterFrame_le (afterFrame (firstFrame s))
    omega
  · omega

private def padding (x : Bits) : Bits :=
  List.replicate (30000 * (x.length + 1) ^ 2) false

private theorem padding_poly : IsPolyTime padding := by
  have he : padding = fun x : Bits =>
      List.replicate ((Polynomial.C 30000 * (Polynomial.X + 1) ^ 2).eval x.length) false := by
    funext x
    simp [padding]
  rw [he]
  exact polySize _

private def startLoop (x : Bits) : Bits :=
  state (afterFrame (frameUnary x))
    (firstFrame (frameUnary x) ++ [true, true, true]) (padding x) []

private theorem startLoop_poly : IsPolyTime startLoop := by
  have hf : IsPolyTime frameUnary := polyScan _ _ _
  exact polyPack (hf.comp polyAfterFrame)
    (polyPack (polyAppend (hf.comp polyFirstFrame) (polyConst _))
      (polyPack padding_poly (polyConst [])))

private def runLoop (s : Bits) : Bits := loopStep^[(bitEncode s).length + 1] s

private theorem runLoop_poly : IsPolyTime runLoop := loopStep_poly.iterate 225 (fun s => by
  simp only [length_bitEncode_bits]
  have := loopStep_length s
  omega)

private def finish (s : Bits) (b : Bits) : Bits :=
  let tail := afterFrame s
  let k := firstFrame tail
  let out := afterFrame (afterFrame tail)
  pack (Computability.encodeNat k.length)
    (pack out (pack (bitEncode ([0, 1, 2] : List ℕ)) (Computability.encodeNat b.length)))

private def graphReduce (x : Bits) : Bits :=
  finish (runLoop (startLoop x)) (budgetUnary x)

private theorem graphReduce_poly : IsPolyTime graphReduce := by
  have hr := startLoop_poly.comp runLoop_poly
  have hb : IsPolyTime budgetUnary := polyScan _ _ _
  have hk := (hr.comp (polyAfterFrame.comp polyFirstFrame)).comp poly_length_bits
  have ho := hr.comp (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame))
  exact polyPack hk (polyPack ho (polyPack (polyConst _) (hb.comp poly_length_bits)))

private theorem block_length {k u v C : ℕ} (hk : k + 36 ≤ C) (hu : u + 3 < k)
    (hv : v + 3 < k) (h : 3 ≤ k) :
    (bitEncode (block k (u + 3, v + 3))).length ≤ 90 * (6 * C + 3) := by
  have hbound (e : ℕ × ℕ) (he : e ∈ block k (u + 3, v + 3)) :
      (delimit (bitEncode e)).length ≤ 6 * C + 3 := by
    obtain ⟨_, h₁, h₂⟩ := block_order h hu hv e he
    rw [length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
    have h₃ : e.1.size ≤ e.1 := by
      rw [← BinaryNatEncoding.length_encodeNat]
      exact EmitSS.encodeNat_length_le _
    have h₄ : e.2.size ≤ e.2 := by
      rw [← BinaryNatEncoding.length_encodeNat]
      exact EmitSS.encodeNat_length_le _
    omega
  have hlen : (block k (u + 3, v + 3)).length = 90 := by
    rw [block, List.length_map]
    decide
  rw [encode_list, List.length_flatMap]
  have hb := sum_le_sum (g := Function.const _ (6 * C + 3)) (block k (u + 3, v + 3)) hbound
  simpa only [List.map_const, List.sum_replicate, hlen, smul_eq_mul] using hb

private theorem loop_correct {C n : ℕ} (es : List (ℕ × ℕ)) (k j : ℕ) (pad out : Bits)
    (hk : n + 3 ≤ k) (hC : k + 36 * es.length ≤ C) (hj : es.length ≤ j)
    (hp : 90 * (6 * C + 3) * es.length ≤ pad.length)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∃ p, loopStep^[j] (state (edgeFrames es) (List.replicate k true) pad out) =
      state [] (List.replicate (k + 36 * es.length) true) p (out ++ bitEncode (edges k es)) := by
  induction es generalizing k j pad out with
  | nil =>
    have hfix : loopStep (state [] (List.replicate k true) pad out) =
        state [] (List.replicate k true) pad out := by simp [loopStep, state]
    refine ⟨pad, ?_⟩
    simpa only [edgeFrames, edges, List.length_nil, Nat.mul_zero, Nat.add_zero,
      show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl, List.append_nil] using
      Function.iterate_fixed hfix j
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    obtain ⟨hu, hv⟩ := he (u, v) (by simp)
    have hb := block_length (C := C) (k := k) (u := u) (v := v) (by
      simp only [List.length_cons, Nat.mul_succ] at hC; omega) (by omega) (by omega) (by omega)
    let new := bitEncode (block k (u + 3, v + 3))
    have hnew : new.length ≤ 90 * (6 * C + 3) := hb
    rw [List.length_cons, Nat.mul_succ (90 * (6 * C + 3)) es.length] at hp
    have hpad : new.length ≤ pad.length := by omega
    have hstep : loopStep (state (edgeFrames ((u, v) :: es))
        (List.replicate k true) pad out) =
        state (edgeFrames es) (List.replicate (k + 36) true)
          (pad.drop new.length) (out ++ new) := by
      unfold loopStep
      simp only [state, edgeFrames, first_pack, after_pack, wordEdges_eq, List.length_replicate,
        dropBy_eq, ← List.replicate_add, pack_isEmpty, Bool.not_false, Bool.true_and]
      rw [ite_eq_left (decide_eq_true hpad)]
    cases j with
    | zero => simp at hj
    | succ j =>
      rw [Function.iterate_succ_apply, hstep]
      simp only [List.length_cons, Nat.mul_succ] at hC hj
      obtain ⟨p, hh⟩ := ih (k + 36) j (pad.drop new.length) (out ++ new)
        (by omega) (by omega) (by omega) (by rw [List.length_drop]; omega)
        (fun e hm => he e (by simp [hm]))
      refine ⟨p, ?_⟩
      rw [hh, edges, encode_append]
      simp only [List.length_cons, Nat.mul_succ, List.append_assoc, new]
      rw [show k + 36 + 36 * es.length = k + (36 * es.length + 36) by omega]

private theorem graphReduce_correct (n : ℕ) (es : List (ℕ × ℕ))
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    graphReduce (encodeE n es) = bitEncode (graphInstance n es) := by
  let x := encodeE n es
  let C := 40 * (x.length + 1)
  have hf : frameUnary x = pack (List.replicate n true) (edgeFrames es) := by
    change frameUnary (encodeE n es) = _
    rw [encodeE_eq, frameUnary_run, frameUnary_edges]
  have helen := edgeBits_length es
  have hxlen : x.length = n + 1 + (edgeBits es).length := by
    simp only [x, encodeE_eq, List.length_append, List.length_cons, List.length_replicate]
    omega
  have hc : n + 3 + 36 * es.length ≤ C := by dsimp [C]; omega
  have hin : startLoop x =
      state (edgeFrames es) (List.replicate (n + 3) true) (padding x) [] := by
    simp [startLoop, hf, List.replicate_add]
  have hframes := edgeFrames_length es
  have hpad : 90 * (6 * C + 3) * es.length ≤ (padding x).length := by
    rw [padding, List.length_replicate]
    have hb : 90 * (6 * C + 3) ≤ 30000 * (x.length + 1) := by dsimp [C]; omega
    calc
      _ ≤ (30000 * (x.length + 1)) * (x.length + 1) :=
        Nat.mul_le_mul hb (by omega)
      _ = _ := by rw [pow_two, Nat.mul_assoc]
  have hj : es.length ≤ (bitEncode (startLoop x)).length + 1 := by
    rw [hin, length_bitEncode_bits, state, pack_length]
    omega
  obtain ⟨p, hp⟩ := loop_correct es (n + 3) ((bitEncode (startLoop x)).length + 1)
    (padding x) [] le_rfl hc hj hpad he
  have hr : runLoop (startLoop x) =
      state [] (List.replicate (n + 3 + 36 * es.length) true) p
        (bitEncode (edges (n + 3) es)) := by
    unfold runLoop
    simpa only [hin, List.nil_append] using hp
  change finish (runLoop (startLoop x)) (budgetUnary x) = _
  rw [hr]
  simp only [x, budget_encode, finish, state, first_pack, after_pack, List.length_replicate]
  rfl

private theorem graphReduce_preserves (n : ℕ) (es : List (ℕ × ℕ))
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = multiwayCutDec (graphReduce (encodeE n es)) := by
  classical
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true,
    graphReduce_correct n es (fun e hm => ⟨(he e hm).1, (he e hm).2.1⟩)]
  simp only [multiwayCutDec, bitDecode_bitEncode, decide_eq_true_eq, graph_wellFormed he,
    true_and, graph_feasible he, colorable_iff_exists_colProper he,
    and_iff_right (show ∀ e ∈ es, e.1 < n ∧ e.2 < n from
      fun e hm => ⟨(he e hm).1, (he e hm).2.1⟩)]

end Helpers

/-- **SAT reduces to MULTIWAY CUT.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MULTIWAY CUT; E. Dahlhaus et al., "The complexity of multiterminal cuts"
(1994). -/
public theorem satDec_polyManyOneRed_multiwayCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiwayCutDec
    := by
  refine ⟨graphReduce ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp graphReduce_poly, ?_⟩
  intro x
  apply (Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, Cslib.Complexity.Karp.reduceCol, hd,
      Cslib.Complexity.Karp.toCol]
    apply graphReduce_preserves
    intro e he
    exact (Cslib.Complexity.Karp.colGood_colSt φ).em_lt e (List.mem_reverse.1 he)
  | none =>
    simp only [Function.comp_apply, Cslib.Complexity.Karp.reduceCol, hd,
      Cslib.Complexity.Karp.noCol]
    apply graphReduce_preserves
    decide

end MetaMathlibExt.Complexity.NPComplete.MultiwayCut
