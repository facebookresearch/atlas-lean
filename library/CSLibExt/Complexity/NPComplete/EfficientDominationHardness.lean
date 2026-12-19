/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EfficientDominationDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.VerifierSpec
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to efficient domination

Start with the loop-free graph produced by the reduction to 3-COLOR. Each vertex gets a
triangle, whose selected vertex records its color. To forbid selecting both `a` and `b`,
attach a fresh path `x-y-z`, joining `x` to both. Exactly one of `y, z` must cover `z`, so
`x` cannot be selected. If neither endpoint is selected choose `y`; if one is selected choose
`z`. Repeating this for each edge and each color works even for repeated input edges.

The reduction processes the unary 3-COLOR encoding one record at a time, keeping a unary
counter for fresh vertices but emitting the canonical binary edge list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EfficientDomination

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

private abbrev G := EfficientDominationInstance
private abbrev Edges := List (ℕ × ℕ)

private def Near (g : G) (u v : ℕ) : Prop := u = v ∨ (u, v) ∈ g.2 ∨ (v, u) ∈ g.2

private def Code (g : G) (S : ℕ → Prop) : Prop :=
  ∀ v < g.1, ∃! u, S u ∧ Near g u v

private theorem near_lt {g : G} (hg : WellFormed g) {u v : ℕ} (hv : v < g.1)
    (h : Near g u v) : u < g.1 := by
  rcases h with rfl | h | h
  · exact hv
  · exact (hg.2 _ h).1
  · exact (hg.2 _ h).2.1

private theorem feasible_iff {g : G} (hg : WellFormed g) :
    EfficientDominationFeasible g ↔ ∃ S, Code g S := by
  classical
  have hn (u v : Fin g.1) : u = v ∨ (Graph g).Adj u v ↔ Near g u v := by
    simp only [Graph, edgeGraph, SimpleGraph.fromRel_adj, Near, Fin.ext_iff]
    tauto
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun i => ∃ u ∈ A, (u : Fin g.1).val = i, fun v hv => ?_⟩
    obtain ⟨u, ⟨hu, h⟩, he⟩ := hA ⟨v, hv⟩
    refine ⟨u.val, ⟨⟨u, hu, rfl⟩, (hn _ _).mp h⟩, ?_⟩
    rintro _ ⟨⟨w, hw, rfl⟩, hw'⟩
    exact congrArg Fin.val (he w ⟨hw, (hn w _).mpr hw'⟩)
  · rintro ⟨S, hS⟩
    refine ⟨Finset.univ.filter (fun u => S u.val), fun v => ?_⟩
    obtain ⟨u, ⟨hu, h⟩, he⟩ := hS v v.isLt
    refine ⟨⟨u, near_lt hg v.isLt h⟩, ⟨by simp [hu], (hn _ _).mpr h⟩, ?_⟩
    rintro w ⟨hw, hw'⟩
    exact Fin.ext (he w ⟨(Finset.mem_filter.mp hw).2, (hn _ _).mp hw'⟩)

-- Extend a well-formed graph by edges that touch the fresh interval.
private theorem grow_wf {g : G} (hg : WellFormed g) (es : Edges) (hd : es.Nodup)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ g.1 ≤ e.2 ∧ e.2 < g.1 + 3) :
    WellFormed (g.1 + 3, g.2 ++ es) := by
  have dis : List.Disjoint g.2 es := fun e h h' =>
    (Nat.not_le_of_lt (hg.2 e h).2.1) (he e h').2.1
  refine ⟨List.nodup_append.mpr ⟨hg.1, hd, fun a h b h' e => dis h (e.symm ▸ h')⟩, fun e h => ?_⟩
  change e ∈ g.2 ++ es at h
  change e.1 < g.1 + 3 ∧ e.2 < g.1 + 3 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ g.2 ++ es
  rcases List.mem_append.mp h with h | h
  · obtain ⟨ha, hb, hn, hr⟩ := hg.2 e h
    refine ⟨by omega, by omega, hn, fun h' => ?_⟩
    exact (List.mem_append.mp h').elim hr fun h'' => (Nat.not_le_of_lt ha) (he _ h'').2.1
  · obtain ⟨ha, hb, hc⟩ := he e h
    refine ⟨by omega, hc, ha.ne, fun h' => ?_⟩
    exact (List.mem_append.mp h').elim (fun h'' => (Nat.not_le_of_lt (hg.2 _ h'').1) hb)
      fun h'' => ha.not_ge (he _ h'').1.le

private def triangle (m : ℕ) : Edges := [(m, m + 1), (m, m + 2), (m + 1, m + 2)]

private def triangles : ℕ → G
  | 0 => (0, [])
  | n + 1 => (3 * n + 3, (triangles n).2 ++ triangle (3 * n))

@[simp] private theorem triangles_size (n : ℕ) : (triangles n).1 = 3 * n := by
  cases n <;> simp [triangles, Nat.mul_succ]

private theorem triangles_wf (n : ℕ) : WellFormed (triangles n) := by
  induction n with
  | zero => simp [triangles, WellFormed]
  | succ n ih =>
    rw [triangles, ← triangles_size n]
    apply grow_wf ih
    · simp [triangle]
    · simp [triangle]

private theorem triangle_near (n u v : ℕ) (hv : v < 3 * n) :
    Near (triangles n) u v ↔ u / 3 = v / 3 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h : Near (triangles (n + 1)) u v ↔ Near (triangles n) u v ∨
        (u, v) ∈ triangle (3 * n) ∨ (v, u) ∈ triangle (3 * n) := by
      simp only [Near, triangles, List.mem_append]; tauto
    rw [h]
    by_cases h' : v < 3 * n
    · rw [ih h']
      simp only [triangle, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      constructor <;> intro hmem <;> omega
    · have he : Near (triangles n) u v ↔ u = v := by
        constructor
        · rintro (h | h | h)
          · exact h
          · exact (h' (triangles_size n ▸ ((triangles_wf n).2 _ h).2.1)).elim
          · exact (h' (triangles_size n ▸ ((triangles_wf n).2 _ h).1)).elim
        · exact Or.inl
      rw [he]
      simp only [triangle, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      constructor <;> intro hmem <;> omega

private def Colors (n : ℕ) (S : ℕ → Prop) := ∀ i < n, ∃! k : Fin 3, S (3 * i + k.val)

private theorem triangles_code (n : ℕ) (S : ℕ → Prop) : Code (triangles n) S ↔ Colors n S := by
  simp only [Code, triangles_size]
  constructor
  · intro h i hi
    obtain ⟨u, ⟨hu, he⟩, huniq⟩ := h (3 * i) (by omega)
    rw [triangle_near _ _ _ (by omega)] at he
    refine ⟨⟨u % 3, by omega⟩, ?_, fun k hk => ?_⟩
    · change S (3 * i + u % 3); rwa [show 3 * i + u % 3 = u by omega]
    · have := huniq (3 * i + k.val) ⟨hk, (triangle_near _ _ _ (by omega)).mpr (by omega)⟩
      apply Fin.ext; dsimp; omega
  · intro h v hv
    obtain ⟨k, hk, he⟩ := h (v/3) (by omega)
    refine ⟨_, ⟨hk, (triangle_near _ _ _ hv).mpr (by omega)⟩, ?_⟩
    rintro u ⟨hu, hnear⟩
    rw [triangle_near _ _ _ hv] at hnear
    have := he ⟨u % 3, by omega⟩ (by
      change S (3 * (v/3) + u % 3); rwa [show 3 * (v/3) + u % 3 = u by omega])
    simp only [Fin.ext_iff] at this
    omega

private def path (x a b : ℕ) : Edges := [(a, x), (b, x), (x, x + 1), (x + 1, x + 2)]

private def forbid (g : G) (a b : ℕ) : G := (g.1 + 3, g.2 ++ path g.1 a b)

private theorem forbid_wf {g : G} (hg : WellFormed g) {a b : ℕ} (ha : a < g.1)
    (hb : b < g.1) (hne : a ≠ b) : WellFormed (forbid g a b) := by
  apply grow_wf hg
  · simp [path, hne, ha.ne, hb.ne]
  · simp [path, ha, hb]

-- A path attachment leaves the selection on old vertices unchanged. A code is described
-- by a predicate on naturals, so only its restriction below the old size must agree.
private theorem forbid_code {g : G} (hg : WellFormed g) {a b : ℕ} (ha : a < g.1)
    (hb : b < g.1) (hne : a ≠ b) (S : ℕ → Prop) :
    (∃ T, Code (forbid g a b) T ∧ ∀ i < g.1, T i ↔ S i) ↔ Code g S ∧ ¬(S a ∧ S b) := by
  have fresh (u v : ℕ) (hv : g.1 ≤ v) : Near (forbid g a b) u v ↔
      u = v ∨ (u, v) ∈ path g.1 a b ∨ (v, u) ∈ path g.1 a b := by
    have h₁ : (u, v) ∉ g.2 := fun h => (Nat.not_lt_of_ge hv) (hg.2 _ h).2.1
    have h₂ : (v, u) ∉ g.2 := fun h => (Nat.not_lt_of_ge hv) (hg.2 _ h).1
    simp [Near, forbid, h₁, h₂]
  have hx (u : ℕ) : Near (forbid g a b) u g.1 ↔
      u = g.1 ∨ u = a ∨ u = b ∨ u = g.1 + 1 := by
    rw [fresh _ _ le_rfl]; simp [path, ha.ne.symm, hb.ne.symm, or_assoc]
  have hy (u : ℕ) : Near (forbid g a b) u (g.1 + 1) ↔
      u = g.1 + 1 ∨ u = g.1 ∨ u = g.1 + 2 := by
    rw [fresh _ _ (by omega)]; simp [path, show g.1 + 1 ≠ a by omega, show g.1 + 1 ≠ b by omega]
  have hz (u : ℕ) : Near (forbid g a b) u (g.1 + 2) ↔ u = g.1 + 2 ∨ u = g.1 + 1 := by
    rw [fresh _ _ (by omega)]; simp [path, show g.1 + 2 ≠ a by omega, show g.1 + 2 ≠ b by omega]
  have old (T : ℕ → Prop) (he : ∀ i < g.1, T i ↔ S i) (ht : ¬ T g.1) (v : ℕ) (hv : v < g.1) :
      (∃! u, T u ∧ Near (forbid g a b) u v) ↔ ∃! u, S u ∧ Near g u v := by
    apply (Equiv.refl ℕ).existsUnique_congr
    intro u
    simp only [Equiv.refl_apply]
    have hh : Near (forbid g a b) u v ↔ Near g u v ∨
        (u, v) ∈ path g.1 a b ∨ (v, u) ∈ path g.1 a b := by
      simp only [Near, forbid, List.mem_append]; tauto
    rw [hh]
    constructor
    · rintro ⟨hu, h | h⟩
      · exact ⟨(he u (near_lt hg hv h)).mp hu, h⟩
      · have hne' : u ≠ g.1 := fun e => ht (e ▸ hu)
        simp [path] at h
        omega
    · exact fun ⟨hu, h⟩ => ⟨(he u (near_lt hg hv h)).mpr hu, Or.inl h⟩
  constructor
  · rintro ⟨T, hT, he⟩
    have hn : ¬ T g.1 := by
      intro ht
      obtain ⟨w, ⟨hw, hn⟩, -⟩ := hT (g.1 + 2) (by simp [forbid])
      rw [hz] at hn
      have heq := (hT (g.1 + 1) (by simp [forbid])).unique
        (show T g.1 ∧ _ from ⟨ht, (hy _).mpr (by simp)⟩) ⟨hw, (hy _).mpr (by omega)⟩
      omega
    refine ⟨fun v hv => (old T he hn v hv).mp (hT v (by simp [forbid]; omega)), ?_⟩
    rintro ⟨h₁, h₂⟩
    exact hne ((hT g.1 (by simp [forbid])).unique
      ⟨(he a ha).mpr h₁, (hx _).mpr (by simp)⟩ ⟨(he b hb).mpr h₂, (hx _).mpr (by simp)⟩)
  · rintro ⟨hs, hnot⟩
    let T (u : ℕ) := (u < g.1 ∧ S u) ∨ (u = g.1 + 1 ∧ ¬(S a ∨ S b)) ∨
      (u = g.1 + 2 ∧ (S a ∨ S b))
    have he (i : ℕ) (hi : i < g.1) : T i ↔ S i := by
      simp [T, hi, show i ≠ g.1 + 1 by omega, show i ≠ g.1 + 2 by omega]
    have ht : ¬ T g.1 := by simp [T]
    have ty : T (g.1 + 1) ↔ ¬(S a ∨ S b) := by simp [T]
    have tz : T (g.1 + 2) ↔ S a ∨ S b := by simp [T]
    refine ⟨T, fun v hv => ?_, he⟩
    change v < g.1 + 3 at hv
    have at_eq (w u : ℕ) : T u ∧ u = w ↔ T w ∧ u = w := by
      constructor <;> rintro ⟨hu, rfl⟩ <;> exact ⟨hu, rfl⟩
    have one (w : ℕ) : ∃! u, u = w := ⟨w, rfl, fun _ h => h⟩
    rcases show v < g.1 ∨ v = g.1 ∨ v = g.1 + 1 ∨ v = g.1 + 2 by omega with h | rfl | rfl | rfl
    · exact (old T he ht v h).mpr (hs v h)
    all_goals
      simp only [hx, hy, hz, and_or_left]
      simp only [at_eq g.1, at_eq (g.1 + 1), at_eq (g.1 + 2), at_eq a, at_eq b]
      by_cases h₁ : S a <;> by_cases h₂ : S b <;>
        first | exact (hnot ⟨h₁, h₂⟩).elim | simp [ht, ty, tz, he a ha, he b hb, h₁, h₂, one]

-- Keep track of the prescribed choices on the original triangles only.
private def Extends (m : ℕ) (g : G) (S : ℕ → Prop) :=
  ∃ T, Code g T ∧ ∀ i < m, T i ↔ S i

private theorem extends_forbid {m : ℕ} {g : G} (hg : WellFormed g) (hm : m ≤ g.1)
    {a b : ℕ} (ha : a < m) (hb : b < m) (hne : a ≠ b) (S : ℕ → Prop) :
    Extends m (forbid g a b) S ↔ Extends m g S ∧ ¬(S a ∧ S b) := by
  have h := forbid_code hg (ha.trans_le hm) (hb.trans_le hm) hne
  constructor
  · rintro ⟨T, ht, he⟩
    obtain ⟨hc, hn⟩ := (h T).mp ⟨T, ht, fun _ _ => Iff.rfl⟩
    exact ⟨⟨T, hc, he⟩, fun ⟨h₁, h₂⟩ => hn ⟨(he _ ha).mpr h₁, (he _ hb).mpr h₂⟩⟩
  · rintro ⟨⟨T, ht, he⟩, hn⟩
    obtain ⟨U, hu, hu'⟩ := (h T).mpr ⟨ht, fun ⟨h₁, h₂⟩ => hn ⟨(he _ ha).mp h₁, (he _ hb).mp h₂⟩⟩
    exact ⟨U, hu, fun i hi => (hu' i (hi.trans_le hm)).trans (he i hi)⟩

private def putEdge (g : G) (e : ℕ × ℕ) : G :=
  let g₀ := forbid g (3 * e.1) (3 * e.2)
  let g₁ := forbid g₀ (3 * e.1 + 1) (3 * e.2 + 1)
  forbid g₁ (3 * e.1 + 2) (3 * e.2 + 2)

private def Avoid (S : ℕ → Prop) (e : ℕ × ℕ) :=
  ∀ k : Fin 3, ¬(S (3 * e.1 + k.val) ∧ S (3 * e.2 + k.val))

private theorem edge_spec {n : ℕ} {g : G} (hg : WellFormed g) (hm : 3 * n ≤ g.1)
    (e : ℕ × ℕ) (he : e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (putEdge g e) ∧ 3 * n ≤ (putEdge g e).1 ∧
      ∀ S, Extends (3 * n) (putEdge g e) S ↔ Extends (3 * n) g S ∧ Avoid S e := by
  let g₀ := forbid g (3 * e.1) (3 * e.2)
  let g₁ := forbid g₀ (3 * e.1 + 1) (3 * e.2 + 1)
  have h₀ : WellFormed g₀ := forbid_wf hg (by omega) (by omega) (by omega)
  have m₀ : 3 * n ≤ g₀.1 := by dsimp [g₀, forbid]; omega
  have h₁ : WellFormed g₁ := forbid_wf h₀ (by omega) (by omega) (by omega)
  have m₁ : 3 * n ≤ g₁.1 := by dsimp only [g₁, forbid]; omega
  refine ⟨forbid_wf h₁ (by omega) (by omega) (by omega), by dsimp [putEdge, forbid]; omega,
    fun S => ?_⟩
  change Extends _ (forbid g₁ _ _) _ ↔ _
  rw [extends_forbid h₁ m₁ (by omega) (by omega) (by omega)]
  unfold g₁
  rw [extends_forbid h₀ m₀ (by omega) (by omega) (by omega)]
  unfold g₀
  rw [extends_forbid hg hm (by omega) (by omega) (by omega)]
  constructor
  · rintro ⟨⟨⟨h, h₀'⟩, h₁'⟩, h₂'⟩
    refine ⟨h, fun k => ?_⟩
    fin_cases k
    · exact h₀'
    · exact h₁'
    · exact h₂'
  · exact fun ⟨h, h'⟩ => ⟨⟨⟨h, h' 0⟩, h' 1⟩, h' 2⟩

private theorem fold_spec {n : ℕ} (es : Edges) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (g : G) (hg : WellFormed g) (hm : 3 * n ≤ g.1) :
    WellFormed (es.foldl putEdge g) ∧ ∀ S,
      Extends (3 * n) (es.foldl putEdge g) S ↔ Extends (3 * n) g S ∧ ∀ e ∈ es, Avoid S e := by
  induction es generalizing g with
  | nil => simp [hg]
  | cons e es ih =>
    obtain ⟨hw, hm', he⟩ := edge_spec hg hm e (hb _ (by simp))
    obtain ⟨hw', hs⟩ := ih (fun e' h => hb e' (List.mem_cons_of_mem _ h)) _ hw hm'
    exact ⟨hw', fun S => by simp [hs, he, and_assoc]⟩

private def target (n : ℕ) (es : Edges) : G := es.foldl putEdge (triangles n)

private theorem target_correct {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    efficientDominationDec (bitEncode (target n es)) = col3Dec (encodeE n es) := by
  obtain ⟨hw, hs⟩ := fold_spec es hb _ (triangles_wf n) (by simp)
  have hwb : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  apply Bool.eq_iff_iff.mpr
  simp only [efficientDominationDec, bitDecode_bitEncode, decide_eq_true_eq, target, hw,
    true_and, feasible_iff hw, col3Dec_encodeE_eq_true, and_iff_right hwb,
    colorable_iff_exists_colProper hb]
  constructor
  · rintro ⟨T, ht⟩
    obtain ⟨⟨U, hu, he⟩, havoid⟩ := (hs T).mp ⟨T, ht, fun _ _ => Iff.rfl⟩
    have hc := (triangles_code n U).mp hu
    let c (i : ℕ) := if h : i < n then (hc i h).choose else (0 : Fin 3)
    have hsel (i : ℕ) (hi : i < n) : T (3 * i + (c i).val) := by
      apply (he _ (by omega)).mp
      simpa [c, hi] using (hc i hi).choose_spec.1
    refine ⟨c, fun e h hsame => havoid e h (c e.1) ⟨hsel _ (hb e h).1, ?_⟩⟩
    rw [hsame]; exact hsel _ (hb e h).2.1
  · rintro ⟨c, hc⟩
    let S (i : ℕ) := i % 3 = (c (i/3)).val
    have sel (i : ℕ) (k : Fin 3) : S (3 * i + k.val) ↔ k = c i := by
      simp only [S, show (3 * i + k.val) / 3 = i by omega, Fin.ext_iff]; omega
    have ht : Code (triangles n) S := (triangles_code n S).mpr fun i _ =>
      ⟨c i, (sel _ _).mpr rfl, fun k h => (sel i k).mp h⟩
    have ha : ∀ e ∈ es, Avoid S e := by
      rintro e he k ⟨h₁, h₂⟩
      exact hc e he (((sel _ _).mp h₁).symm.trans ((sel _ _).mp h₂))
    obtain ⟨T, hT, -⟩ := (hs S).mpr ⟨⟨S, ht, fun _ _ => Iff.rfl⟩, ha⟩
    exact ⟨T, hT⟩

/-! ### Emitting a record -/

open MetaMathlibExt.ComplexityTheory Computability Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize)

private def unary (n : ℕ) := List.replicate n false

private theorem polyBinary : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  apply Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := EmitSS.K.A)
    (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
    (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let input := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (x.map fun _ => EmitSS.U)
  obtain ⟨w, out, run, result, -⟩ := UnaryNat.run_raw x.length [] false input
    (by simp [input, TM2Program.cnt]) (by simp [input]) (by simp [input]) (by simp [input])
    (by simp [input])
  refine ⟨w, out, ?_, ?_⟩
  · simpa [UnaryNat.component, input] using run
  · simpa [UnaryNat.component] using result

private def PN (f : Bits → ℕ) := IsPolyTime (fun s => unary (f s))

private theorem pn_len {f : Bits → Bits} (hf : IsPolyTime f) : PN (fun s => (f s).length) := by
  have h : IsPolyTime (fun s : Bits => unary s.length) := by
    simpa [unary] using polySize Polynomial.X
  exact hf.comp h

private theorem PN.add {f g : Bits → ℕ} (hf : PN f) (hg : PN g) : PN (fun s => f s + g s) := by
  unfold PN unary at *
  simpa only [List.replicate_add] using polyAppend hf hg

private theorem PN.bump {f : Bits → ℕ} (hf : PN f) (k : ℕ) : PN (fun s => f s + k) :=
  hf.add (g := fun _ => k) (polyConst (unary k))

private theorem PN.triple {f : Bits → ℕ} (hf : PN f) : PN (fun s => 3 * f s) := by
  convert (hf.add hf).add hf using 1
  funext s; omega

private theorem PN.bin {f : Bits → ℕ} (hf : PN f) : IsPolyTime (fun s => encodeNat (f s)) := by
  unfold PN at hf
  simpa [Function.comp_def, unary] using hf.comp polyBinary

open Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.WireSemantics
  renaming encode_append → enc_append

private def PE (f : Bits → Edges) := IsPolyTime (fun s => bitEncode (f s))

private theorem pe_cons {a b : Bits → ℕ} {es : Bits → Edges} (ha : PN a) (hb : PN b)
    (he : PE es) : PE (fun s => (a s, b s) :: es s) :=
  polyPack (polyPack ha.bin hb.bin) he

private theorem pe_nil : PE (fun _ => []) := polyConst []

private theorem pe_triangle {f : Bits → ℕ} (hf : PN f) : PE (fun s => triangle (f s)) :=
  pe_cons hf (hf.bump 1) (pe_cons hf (hf.bump 2) (pe_cons (hf.bump 1) (hf.bump 2) pe_nil))

private theorem pe_path {x a b : Bits → ℕ} (hx : PN x) (ha : PN a) (hb : PN b) :
    PE (fun s => path (x s) (a s) (b s)) :=
  pe_cons ha hx (pe_cons hb hx (pe_cons hx (hx.bump 1) (pe_cons (hx.bump 1) (hx.bump 2) pe_nil)))

-- Empty records allocate triangles. Nonempty records contain the two unary endpoint
-- fields of an edge, the first framed, and allocate three paths.
private def endpoints (r : Bits) : ℕ × ℕ := ((firstFrame r).length, (afterFrame r).length)

private def chunk (m : ℕ) (r : Bits) : Edges :=
  if r.isEmpty then triangle m else (putEdge (m, []) (endpoints r)).2

private def inc (r : Bits) := if r.isEmpty then 3 else 9

private def advance (g : G) (r : Bits) : G := (g.1 + inc r, g.2 ++ chunk g.1 r)

private def emit (s : Bits) := bitEncode (chunk (firstFrame s).length (afterFrame s))

private theorem polyEmit : IsPolyTime emit := by
  have m := pn_len polyFirstFrame
  have a := (pn_len (polyAfterFrame.comp polyFirstFrame)).triple
  have b := (pn_len (polyAfterFrame.comp polyAfterFrame)).triple
  have h₀ := pe_path m a b
  have h₁ := pe_path (m.bump 3) (a.bump 1) (b.bump 1)
  have h₂ := pe_path ((m.bump 3).bump 3) (a.bump 2) (b.bump 2)
  have ht := pe_triangle m
  unfold PE at h₀ h₁ h₂ ht
  convert polyIte (polyAfterFrame.comp polyIsEmpty) ht (polyAppend (polyAppend h₀ h₁) h₂) using 1
  funext s
  simp only [emit, chunk, Function.comp_apply, endpoints, putEdge, forbid, List.nil_append,
    enc_append, apply_ite (bitEncode (α := Edges))]

-- The input scan switches from counting vertices to reading the first and second
-- endpoint of each edge. Each record carries its own delimiter.
private def parse : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [false])
  | 0, false => (1, [])
  | 1, true => (1, [true, true, true, false])
  | 1, false => (2, [true, false])
  | 2, true => (2, [true, false])
  | 2, false => (1, [false])

private def records (rs : List Bits) := rs.flatMap delimit
private def record (e : ℕ × ℕ) := delimit (unary e.1) ++ unary e.2
private def rows (n : ℕ) (es : Edges) := List.replicate n ([] : Bits) ++ es.map record

private theorem parsed (n : ℕ) (es : Edges) :
    scan parse (fun _ => []) 0 (encodeE n es) = records (rows n es) := by
  have second (v : ℕ) (s : Bits) : scan parse (fun _ => []) 2
      (List.replicate v true ++ false :: s) =
        delimit (unary v) ++ scan parse (fun _ => []) 1 s := by
    induction v with
    | zero => rfl
    | succ v ih => simpa [scan, parse, unary, List.replicate_succ, delimit] using ih
  have first (u v : ℕ) (s : Bits) : scan parse (fun _ => []) 1
      (List.replicate u true ++ false :: (List.replicate v true ++ false :: s)) =
      delimit (record (u, v)) ++ scan parse (fun _ => []) 1 s := by
    induction u with
    | zero => simp [scan, parse, second, record, unary, delimit]
    | succ u ih => simpa [scan, parse, record, unary, List.replicate_succ, delimit] using ih
  induction n with
  | zero =>
    change scan parse (fun _ => []) 1 (edgeBits es) = records (es.map record)
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
        records, List.map_cons] at ih ⊢
      rw [first, ih]
  | succ n ih =>
    simp only [encodeE, List.replicate_succ, List.cons_append, scan, parse, rows, records,
      List.flatMap_cons] at ih ⊢
    exact congrArg (List.cons false) ih

private theorem advance_record (g : G) (e : ℕ × ℕ) : advance g (record e) = putEdge g e := by
  have hn : (record e).isEmpty = false := by
    unfold record
    cases unary e.1 <;> rfl
  have he : endpoints (record e) = e := by simp [endpoints, record, unary]
  simp [advance, chunk, inc, hn, he, putEdge, forbid, List.append_assoc, Nat.add_assoc]

private theorem rows_target (n : ℕ) (es : Edges) :
    (rows n es).foldl advance (0, []) = target n es := by
  have hv : (List.replicate n ([] : Bits)).foldl advance (0, []) = triangles n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ', List.foldl_append, ih]
      simp [advance, chunk, inc, triangles]
  rw [rows, List.foldl_append, hv, List.foldl_map]
  simp only [advance_record, target]

/-! ### Iterating the emitter in polynomial space and time -/

-- The remaining records and the unary counter are framed. The final field is the
-- edge list, already in its output encoding, so writing a chunk just appends bits.
private def state (rs : List Bits) (g : G) :=
  delimit (records rs) ++ (delimit (unary g.1) ++ bitEncode g.2)

private def step (s : Bits) : Bits :=
  let rest := firstFrame s
  let r := firstFrame rest
  let m := firstFrame (afterFrame s)
  let acc := afterFrame (afterFrame s)
  if rest.isEmpty then s else
    delimit (afterFrame rest) ++ (delimit (m ++ unary (inc r)) ++ (acc ++ emit (delimit m ++ r)))

private theorem step_cons (r : Bits) (rs : List Bits) (g : G) :
    step (state (r :: rs) g) = state rs (advance g r) := by
  have hn : (delimit r ++ records rs).isEmpty = false := by cases r <;> rfl
  have hr : records (r :: rs) = delimit r ++ records rs := rfl
  simp only [state, step, hr, firstFrame_delimit, afterFrame_delimit, hn, Bool.false_eq_true,
    ite_false, emit, advance, enc_append, unary, List.length_replicate, List.replicate_add]

private theorem step_nil (g : G) : step (state [] g) = state [] g := by
  simp [state, step, records]

private theorem polyStep : IsPolyTime step := by
  have hId : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hr : IsPolyTime (fun s => firstFrame (firstFrame s)) := polyFirstFrame.comp polyFirstFrame
  have hm := polyAfterFrame.comp polyFirstFrame
  have hi : IsPolyTime (fun s => unary (inc (firstFrame (firstFrame s)))) := by
    convert polyIte (hr.comp polyIsEmpty) (polyConst (unary 3)) (polyConst (unary 9)) using 1
    funext s; simp [inc, apply_ite unary]
  exact polyIte (polyFirstFrame.comp polyIsEmpty) hId
    (polyPack (polyFirstFrame.comp polyAfterFrame) (polyPack (polyAppend hm hi)
      (polyAppend (polyAfterFrame.comp polyAfterFrame) ((polyPack hm hr).comp polyEmit))))

private def finish (s : Bits) := delimit (encodeNat (firstFrame (afterFrame s)).length) ++
  afterFrame (afterFrame s)

private theorem finish_state (g : G) : finish (state [] g) = bitEncode g := by
  simp only [finish, state, afterFrame_delimit, firstFrame_delimit, unary, List.length_replicate]
  rfl

-- Iteration requires a length bound even on junk states. Keep a fixed-size tape,
-- reading its first frame and truncating the new frame and its padding to that size.
private def tick (s : Bits) : Bits := (delimit (step (firstFrame s)) ++ s).take s.length

private theorem tick_length (s : Bits) : (tick s).length = s.length := by
  simp [tick]

private theorem polyTick : IsPolyTime tick := by
  have hz : IsPolyTime (fun s : Bits => unary s.length) := by
    simpa [unary] using polySize Polynomial.X
  have hId : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have h := (polyPair hz (polyPack (polyFirstFrame.comp polyStep) hId)).comp
    ZipXor.isPolyTime_zipWith_xor
  have zip (n : ℕ) (s : Bits) : List.zipWith xor (unary n) s = s.take n := by
    induction n generalizing s with
    | zero => simp [unary]
    | succ n ih =>
      cases s with
      | nil => simp
      | cons b s => simpa [unary, List.replicate_succ] using ih s
  unfold tick
  simpa only [Function.comp_def, zip] using h

private theorem read_ticks (s : Bits) (k : ℕ)
    (h : ∀ j, (delimit (step^[j] (firstFrame s))).length ≤ s.length) :
    (tick^[k] s).length = s.length ∧ firstFrame (tick^[k] s) = step^[k] (firstFrame s) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', tick_length]
    refine ⟨ih.1, ?_⟩
    have h' := h (k + 1)
    rw [Function.iterate_succ_apply'] at h'
    rw [tick, ih.1, ih.2, List.take_append, List.take_of_length_le h', firstFrame_delimit]

noncomputable section

private def budget (q : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 50 * (Polynomial.X + 1) + Polynomial.C 2 * Polynomial.X *
    q.comp (Polynomial.C 19 * Polynomial.X + 1)

private theorem count_le (rs : List Bits) : rs.length ≤ (records rs).length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [records, List.flatMap_cons, List.length_append, List.length_cons, length_delimit]
      at ih ⊢
    omega

-- For N input bits there are at most N rows. Each increments the counter by at most
-- nine, and `emit` sees at most 19N + 1 bits (a framed counter and a single row).
private theorem loop (q : Polynomial ℕ) (hq : ∀ x, (emit x).length ≤ q.eval x.length)
    (N : ℕ) (rs : List Bits) (g : G) (hr : (records rs).length ≤ N)
    (hm : g.1 + 9 * rs.length ≤ 9 * N)
    (ho : (bitEncode g.2).length + rs.length * q.eval (19 * N + 1) ≤ N * q.eval (19 * N + 1))
    (k : ℕ) :
    (delimit (step^[k] (state rs g))).length ≤ (budget q).eval N ∧
      (rs.length ≤ k → step^[k] (state rs g) = state [] (rs.foldl advance g)) := by
  induction k generalizing rs g with
  | zero =>
    have bound : (delimit (state rs g)).length ≤ (budget q).eval N := by
      simp only [state, length_delimit, unary, List.length_replicate, List.length_append, budget,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_comp, Polynomial.eval_one]
      rw [Nat.mul_assoc]
      omega
    refine ⟨bound, fun h => ?_⟩
    simp only [Nat.le_zero, List.length_eq_zero_iff] at h
    subst rs; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases rs with
    | nil =>
      rw [step_nil]
      have h := ih [] g hr hm ho
      exact ⟨h.1, fun _ => h.2 (by simp)⟩
    | cons r rs =>
      rw [step_cons]
      have hrec : records (r :: rs) = delimit r ++ records rs := rfl
      rw [hrec, List.length_append, length_delimit] at hr
      rw [List.length_cons] at hm
      rw [List.length_cons, Nat.succ_mul] at ho
      have hi : inc r ≤ 9 := by unfold inc; split <;> decide
      have hout := (hq (delimit (unary g.1) ++ r)).trans
        (TM2Composition.eval_mono q (show (delimit (unary g.1) ++ r).length ≤ 19 * N + 1 by
          simp only [List.length_append, length_delimit, unary, List.length_replicate]; omega))
      simp only [emit, firstFrame_delimit, afterFrame_delimit, unary, List.length_replicate] at hout
      have hm' : (advance g r).1 + 9 * rs.length ≤ 9 * N := by dsimp [advance]; omega
      have ho' : (bitEncode (advance g r).2).length + rs.length * q.eval (19 * N + 1) ≤
          N * q.eval (19 * N + 1) := by
        rw [advance, enc_append, List.length_append]; omega
      have h := ih rs (advance g r) (by omega) hm' ho'
      exact ⟨h.1, fun hk => h.2 (Nat.le_of_succ_le_succ hk)⟩

private def tape (q : Polynomial ℕ) (s : Bits) :=
  delimit (delimit s ++ [false]) ++ unary ((budget q).eval s.length)

private def run (q : Polynomial ℕ) (s : Bits) :=
  finish (firstFrame (tick^[(bitEncode (tape q s)).length + 1] (tape q s)))

private theorem polyRun (q : Polynomial ℕ) : IsPolyTime (run q) := by
  have hId : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have ht : IsPolyTime (tape q) := polyPack (polyPack hId (polyConst [false])) (polySize (budget q))
  have hf : IsPolyTime finish := polyPack ((polyAfterFrame.comp polyFirstFrame).comp polyBinary)
    (polyAfterFrame.comp polyAfterFrame)
  have hi := polyTick.iterate 0 (fun s => by simp [length_bitEncode_bits, tick_length])
  exact ((ht.comp hi).comp polyFirstFrame).comp hf

private theorem run_records (q : Polynomial ℕ) (hq : ∀ x, (emit x).length ≤ q.eval x.length)
    (rs : List Bits) : run q (records rs) = bitEncode (rs.foldl advance ((0, []) : G)) := by
  let s := tape q (records rs)
  have hstart : firstFrame s = state rs (0, []) := by
    unfold s tape
    rw [firstFrame_delimit]
    rfl
  have hsize : (budget q).eval (records rs).length ≤ s.length := by
    simp [s, tape, unary]
  have hcount : rs.length ≤ (bitEncode s).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [s, tape, List.length_append, length_delimit]
    have := count_le rs
    omega
  have h := loop q hq (records rs).length rs (0, []) le_rfl (by
    simp only [zero_add]; exact Nat.mul_le_mul_left 9 (count_le rs)) (by
      change 0 + _ ≤ _; rw [zero_add]; exact Nat.mul_le_mul_right _ (count_le rs))
  have hr := read_ticks s ((bitEncode s).length + 1) (fun j => by
    rw [hstart]; exact (h j).1.trans hsize)
  unfold run
  rw [hr.2, hstart, (h _).2 hcount, finish_state]

/-- **SAT reduces to EFFICIENT DOMINATION (PERFECT CODE).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), EFFICIENT DOMINATION; D. G. Corneil and Y. Perl, "Clustering and
domination in perfect graphs" (1984) and the perfect-code literature. -/
public theorem satDec_polyManyOneRed_efficientDomination :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec efficientDominationDec := by
  obtain ⟨q, hq⟩ := polyEmit.length_bound
  refine ⟨run q ∘ scan parse (fun _ => []) 0 ∘ reduceCol,
    (isPolyTime_reduceCol.comp (polyScan _ _ _)).comp (polyRun q), fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he, parsed,
    run_records q hq, rows_target, target_correct hb]

end

end MetaMathlibExt.Complexity.NPComplete.EfficientDomination
