/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# SAT reduces to POLARITY OF (2K₂, C₅)-FREE GRAPHS

`satDec_polyManyOneRed_polarityTwoKTwoCFiveFree` is a polynomial-time many-one reduction from SAT
(`Cslib.CookLevin.satDec`) to POLARITY OF (2K₂, C₅)-FREE GRAPHS (`polarityTwoKTwoCFiveFreeDec`):
given a graph with no induced `2K₂` and no induced `C₅`, can its vertex set be partitioned into a
part inducing a complete multipartite graph and a part inducing a disjoint union of cliques?

Source: derived here. For the underlying NP-hardness result: V. B. Le and R. Nevries, "Complexity
and algorithms for recognizing polar and monopolar graphs", Theoretical Computer Science 528
(2014), 1-11, doi:10.1016/j.tcs.2014.01.032 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding FrameLoop
open GraphColoring.Hardness GraphColoring.Transducer
open PolarityTriangleFree (IsPolar)

/-! ### The gadget graph -/

/-- A vertex of the gadget graph of a source graph: row `s < 3` and color `c < 3` of the block of
the ordered pair `(a, b)` of source vertices. -/
@[ext] private structure Cell where
  a : ℕ
  b : ℕ
  s : ℕ
  c : ℕ

/-- The edges of the gadget graph, in one orientation, for the source edges `E`. In a block
`(a, a)`, row `0` is matched to row `1`, which is a path, and row `2` is isolated. In a block
`(a, b)` with `a ≠ b`, the three vertices of each color form a triangle; if `(a, b)` is a source
edge, rows `0` and `1` are also matched to row `0` of the blocks `(a, a)` and `(b, b)`. -/
private def Arc (E : List (ℕ × ℕ)) (p q : Cell) : Prop :=
  p.a = q.a ∧ p.b = q.b ∧ p.a = p.b ∧ q.s = 1 ∧
      (p.s = 0 ∧ p.c = q.c ∨ p.s = 1 ∧ p.c + 1 = q.c) ∨
    p.a = q.a ∧ p.b = q.b ∧ p.a ≠ p.b ∧ p.s < q.s ∧ p.c = q.c ∨
    p.a = p.b ∧ p.s = 0 ∧ q.a ≠ q.b ∧ (q.a, q.b) ∈ E ∧ p.c = q.c ∧
      (q.s = 0 ∧ q.a = p.a ∨ q.s = 1 ∧ q.b = p.a)

private instance instDecidableArc (E : List (ℕ × ℕ)) (p q : Cell) : Decidable (Arc E p q) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Adjacency in the gadget graph. -/
private def Joined (E : List (ℕ × ℕ)) (p q : Cell) : Prop := Arc E p q ∨ Arc E q p

private instance instDecidableJoined (E : List (ℕ × ℕ)) (p q : Cell) :
    Decidable (Joined E p q) := inferInstanceAs (Decidable (_ ∨ _))

/-- The vertices in row `0` of a block `(a, a)`. Every edge between two blocks has such an end. -/
private def Hub (p : Cell) : Prop := p.a = p.b ∧ p.s = 0

/-- For a proper coloring `f` of the source graph, an independent set of the gadget graph whose
removal leaves a disjoint union of cliques. -/
private def Picked (E : List (ℕ × ℕ)) (f : ℕ → Fin 3) (p : Cell) : Prop :=
  p.a = p.b ∧ (p.s = 0 ∧ p.c ≠ f p.a ∨ p.s = 1 ∧ p.c = f p.a) ∨
    p.a ≠ p.b ∧ (p.a, p.b) ∈ E ∧ (p.s = 0 ∧ p.c = f p.a ∨ p.s = 1 ∧ p.c = f p.b)

section Cells

variable {E : List (ℕ × ℕ)} {p q r t u : Cell} {M : ℕ} {f : ℕ → Fin 3}

private theorem Joined.symm (h : Joined E p q) : Joined E q p := Or.symm h

private theorem not_joined_self : ¬Joined E p p := by
  grind [Joined, Arc]

private theorem not_joined_of_hub (hp : Hub p) (hq : Hub q) : ¬Joined E p q := by
  grind [Joined, Arc, Hub]

private theorem hub_unique (hp : Hub p) (hq : Hub q) (h₁ : Joined E p r) (h₂ : Joined E q r) :
    p = q := by
  grind (splits := 20) [Joined, Arc, Hub, Cell.ext_iff]

private theorem eq_of_joined_hub (hp : Hub p) (h₁ : Joined E p q) (h₂ : Joined E p r)
    (ha : q.a = r.a) (hb : q.b = r.b) : q = r := by
  grind (splits := 20) [Joined, Arc, Hub, Cell.ext_iff]

private theorem joined_of_not_hub (hp : ¬Hub p) (hq : ¬Hub q) (h : Joined E p q) :
    p.a = q.a ∧ p.b = q.b ∧ (p.a = p.b ∧ p.s = 1 ∧ q.s = 1 ∧ (p.c + 1 = q.c ∨ q.c + 1 = p.c) ∨
      p.a ≠ p.b ∧ p.c = q.c ∧ p.s ≠ q.s) := by
  grind [Joined, Arc, Hub]

/-! ### No cycle of length four or five -/

private theorem four_hub (hp : Hub p) (h₁ : Joined E p q) (h₂ : Joined E q r) (h₃ : Joined E r t)
    (h₄ : Joined E t p) (hpr : p ≠ r) (hqt : q ≠ t) : False := by
  grind [Joined.symm, not_joined_of_hub, hub_unique, eq_of_joined_hub, joined_of_not_hub]

private theorem four_cycle (hs : p.s < 3 ∧ q.s < 3 ∧ r.s < 3 ∧ t.s < 3) (h₁ : Joined E p q)
    (h₂ : Joined E q r) (h₃ : Joined E r t) (h₄ : Joined E t p) (hpr : p ≠ r) (hqt : q ≠ t) :
    False := by
  have hp : ¬Hub p := fun h => four_hub h h₁ h₂ h₃ h₄ hpr hqt
  have hq : ¬Hub q := fun h => four_hub h h₂ h₃ h₄ h₁ hqt hpr.symm
  have hr : ¬Hub r := fun h => four_hub h h₃ h₄ h₁ h₂ hpr.symm hqt.symm
  have ht : ¬Hub t := fun h => four_hub h h₄ h₁ h₂ h₃ hqt.symm hpr
  have := joined_of_not_hub hp hq h₁
  have := joined_of_not_hub hq hr h₂
  have := joined_of_not_hub hr ht h₃
  have := joined_of_not_hub ht hp h₄
  rw [ne_eq, Cell.ext_iff] at hpr hqt
  omega

private theorem five_hub (hp : Hub p) (h₁ : Joined E p q) (h₂ : Joined E q r) (h₃ : Joined E r t)
    (h₄ : Joined E t u) (h₅ : Joined E u p) (hpr : p ≠ r) (hpt : p ≠ t) (hqu : q ≠ u) :
    False := by
  grind [Joined.symm, not_joined_of_hub, hub_unique, eq_of_joined_hub, joined_of_not_hub]

private theorem five_cycle (hs : p.s < 3 ∧ q.s < 3 ∧ r.s < 3 ∧ t.s < 3) (h₁ : Joined E p q)
    (h₂ : Joined E q r) (h₃ : Joined E r t) (h₄ : Joined E t u) (h₅ : Joined E u p)
    (hpr : p ≠ r) (hpt : p ≠ t) (hqt : q ≠ t) (hqu : q ≠ u) (hru : r ≠ u) : False := by
  have hp : ¬Hub p := fun h => five_hub h h₁ h₂ h₃ h₄ h₅ hpr hpt hqu
  have hq : ¬Hub q := fun h => five_hub h h₂ h₃ h₄ h₅ h₁ hqt hqu hpr.symm
  have hr : ¬Hub r := fun h => five_hub h h₃ h₄ h₅ h₁ h₂ hru hpr.symm hqt.symm
  have ht : ¬Hub t := fun h => five_hub h h₄ h₅ h₁ h₂ h₃ hpt.symm hqt.symm hru.symm
  have hu : ¬Hub u := fun h => five_hub h h₅ h₁ h₂ h₃ h₄ hqu.symm hru.symm hpt
  have := joined_of_not_hub hp hq h₁
  have := joined_of_not_hub hq hr h₂
  have := joined_of_not_hub hr ht h₃
  have := joined_of_not_hub ht hu h₄
  have := joined_of_not_hub hu hp h₅
  rw [ne_eq, Cell.ext_iff] at hpr hpt hqt
  omega

/-! ### The two sides of a polar partition -/

private theorem picked_apart (hf : ColProper f E) (hp : Picked E f p) (hq : Picked E f q) :
    ¬Joined E p q := by
  have (e) (he : e ∈ E) : (f e.1).val ≠ f e.2 := Fin.val_ne_of_ne (hf e he)
  grind [Picked, Joined, Arc]

private theorem not_hub_of_not_picked (hp : ¬Picked E f p) (hq : ¬Picked E f q)
    (h : Joined E p q) : ¬Hub p ∧ ¬Hub q := by
  grind (splits := 20) [Picked, Joined, Arc, Hub]

private theorem not_picked_trans (hp : ¬Picked E f p) (hq : ¬Picked E f q) (hr : ¬Picked E f r)
    (hc : p.c < 3 ∧ q.c < 3 ∧ r.c < 3) (h₁ : Joined E p q) (h₂ : Joined E q r) (hpr : p ≠ r) :
    Joined E p r := by
  have h := not_hub_of_not_picked hp hq h₁
  have h' := not_hub_of_not_picked hq hr h₂
  have := joined_of_not_hub h.1 h.2 h₁
  have := joined_of_not_hub h'.1 h'.2 h₂
  grind [Picked, Joined, Arc, Cell.ext_iff]

private theorem block_of_joined (hE : ∀ e ∈ E, e.1 + 2 < M ∧ e.2 + 2 < M ∧ e.1 ≠ e.2)
    (h : Joined E p q) (hp : p.a = p.b) (hM : M ≤ p.a + 2) : q.a = p.a ∧ q.b = p.a := by
  grind [Joined, Arc]

private theorem block_of_near (hE : ∀ e ∈ E, e.1 + 2 < M ∧ e.2 + 2 < M ∧ e.1 ≠ e.2)
    (h : Joined E p q) (hr : r.a = r.b) (hM : M ≤ r.a + 2)
    (hn : r = p ∨ r = q ∨ Joined E r p ∨ Joined E r q) : p.a = r.a := by
  rcases hn with rfl | rfl | hn | hn
  · rfl
  · exact (block_of_joined hE h.symm hr hM).1
  · exact (block_of_joined hE hn hr hM).1
  · have hq := block_of_joined hE hn hr hM
    have := block_of_joined hE h.symm (by omega) (by omega)
    omega

end Cells

section Graph

variable {E : List (ℕ × ℕ)} {V : Type*} {κ : V → Cell} {G : SimpleGraph V}

private theorem joined_of_embedding (hG : ∀ v w, G.Adj v w ↔ v ≠ w ∧ ¬Joined E (κ v) (κ w))
    {W : Type*} {F : SimpleGraph W} (f : F ↪g G) {x y : W} (hxy : x ≠ y) (h : ¬F.Adj x y) :
    Joined E (κ (f x)) (κ (f y)) := by
  by_contra hj
  exact h (f.map_rel_iff.mp ((hG _ _).mpr ⟨f.injective.ne hxy, hj⟩))

private theorem two_edges_free (hκ : κ.Injective) (hs : ∀ v, (κ v).s < 3)
    (hG : ∀ v w, G.Adj v w ↔ v ≠ w ∧ ¬Joined E (κ v) (κ w)) :
    ¬(SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 2).IsIndContained G := by
  rintro ⟨f⟩
  have adj {x y} := joined_of_embedding hG f (x := x) (y := y)
  exact four_cycle (p := κ (f (.inl 0))) (q := κ (f (.inr 0))) (r := κ (f (.inl 1)))
    (t := κ (f (.inr 1))) ⟨hs _, hs _, hs _, hs _⟩ (adj (by simp) (by simp))
    (adj (by simp) (by simp)) (adj (by simp) (by simp)) (adj (by simp) (by simp))
    (hκ.ne (f.injective.ne (by simp))) (hκ.ne (f.injective.ne (by simp)))

private theorem five_cycle_free (hκ : κ.Injective) (hs : ∀ v, (κ v).s < 3)
    (hG : ∀ v w, G.Adj v w ↔ v ≠ w ∧ ¬Joined E (κ v) (κ w)) :
    ¬(SimpleGraph.cycleGraph 5).IsIndContained G := by
  rintro ⟨f⟩
  have adj {x y} := joined_of_embedding hG f (x := x) (y := y)
  have ne {x y : Fin 5} (hxy : x ≠ y) : κ (f x) ≠ κ (f y) := hκ.ne (f.injective.ne hxy)
  exact five_cycle (p := κ (f 0)) (q := κ (f 2)) (r := κ (f 4)) (t := κ (f 1)) (u := κ (f 3))
    ⟨hs _, hs _, hs _, hs _⟩ (adj (by decide) (by decide)) (adj (by decide) (by decide))
    (adj (by decide) (by decide)) (adj (by decide) (by decide)) (adj (by decide) (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))

private theorem polar_of_coloring (hκ : κ.Injective) (hc : ∀ v, (κ v).c < 3)
    (hG : ∀ v w, G.Adj v w ↔ v ≠ w ∧ ¬Joined E (κ v) (κ w)) {f : ℕ → Fin 3}
    (hf : ColProper f E) : IsPolar G := by
  refine ⟨{v | ¬Picked E f (κ v)}, ⟨fun u v w huv hvw huw => ?_⟩, fun u v huv _ => ?_⟩
  · simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, hG] at huv hvw huw
    have := not_picked_trans u.2 v.2 w.2 ⟨hc _, hc _, hc _⟩
    grind
  · exact (hG _ _).mpr ⟨fun h => huv (Subtype.ext h),
      picked_apart hf (not_not.mp u.2) (not_not.mp v.2)⟩

private theorem coloring_of_polar {M : ℕ}
    (hG : ∀ v w, G.Adj v w ↔ v ≠ w ∧ ¬Joined E (κ v) (κ w))
    (hv : ∀ a b s c, a < M → b < M → s < 3 → c < 3 → ∃ v, κ v = ⟨a, b, s, c⟩) (hM : 2 ≤ M)
    (hE : ∀ e ∈ E, e.1 + 2 < M ∧ e.2 + 2 < M ∧ e.1 ≠ e.2) (h : IsPolar G) :
    ∃ f : ℕ → Fin 3, ColProper f E := by
  -- In the gadget graph, `A` induces a disjoint union of cliques and `Aᶜ` a complete multipartite
  -- graph.
  obtain ⟨A, hA, hB⟩ := h
  have inside {u v w : V} (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (huw : κ u ≠ κ w)
      (h₁ : Joined E (κ u) (κ v)) (h₂ : Joined E (κ v) (κ w)) : Joined E (κ u) (κ w) := by
    by_contra h₃
    exact hA.trans ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ (fun h => ((hG _ _).mp h).2 h₁)
      (fun h => ((hG _ _).mp h).2 h₂) ((hG _ _).mpr ⟨fun h => huw (congrArg κ h), h₃⟩)
  -- Row `1` of a diagonal block is a path, so it is not contained in `A`.
  have row (a) (ha : a < M) : ∃ c < 3, ∃ v ∉ A, κ v = ⟨a, a, 1, c⟩ := by
    by_contra! hn
    obtain ⟨x, hx⟩ := hv a a 1 0 ha ha (by omega) (by omega)
    obtain ⟨y, hy⟩ := hv a a 1 1 ha ha (by omega) (by omega)
    obtain ⟨z, hz⟩ := hv a a 1 2 ha ha (by omega) (by omega)
    have h := inside (by_contra fun h => hn 0 (by omega) x h hx)
      (by_contra fun h => hn 1 (by omega) y h hy) (by_contra fun h => hn 2 (by omega) z h hz)
    simp [hx, hy, hz, Joined, Arc] at h
  -- The last two diagonal blocks are components that meet `Aᶜ`, so `Aᶜ` contains no edge.
  have apart {u v : V} (hu : u ∉ A) (hv' : v ∉ A) : ¬Joined E (κ u) (κ v) := by
    intro h
    have near (a) (ha : a < M) (hMa : M ≤ a + 2) : (κ u).a = a := by
      obtain ⟨c, -, w, hw, hκw⟩ := row a ha
      have hj : w = u ∨ w = v ∨ Joined E (κ w) (κ u) ∨ Joined E (κ w) (κ v) := by
        by_contra! hn
        have h₁ : (G.induce Aᶜ).Adj ⟨u, hu⟩ ⟨w, hw⟩ :=
          (hG _ _).mpr ⟨hn.1.symm, fun h => hn.2.2.1 h.symm⟩
        have h₂ : (G.induce Aᶜ).Adj ⟨w, hw⟩ ⟨v, hv'⟩ := (hG _ _).mpr ⟨hn.2.1, hn.2.2.2⟩
        refine ((hG _ _).mp (hB ⟨u, hu⟩ ⟨v, hv'⟩ ?_ (h₁.reachable.trans h₂.reachable))).2 h
        rintro ⟨rfl⟩
        exact not_joined_self h
      have := block_of_near (r := κ w) hE h (by rw [hκw]) (by rw [hκw]; exact hMa)
        (hj.imp (congrArg κ) (Or.imp_left (congrArg κ)))
      rwa [hκw] at this
    have h₁ := near (M - 1) (by omega) (by omega)
    have h₂ := near (M - 2) (by omega) (by omega)
    omega
  have : Nonempty V := (hv 0 0 0 0 (by omega) (by omega) (by omega) (by omega)).nonempty
  choose! f hf x hx hκx using row
  have hub {a : ℕ} (ha : a < M) {v : V} (hv : κ v = ⟨a, a, 0, f a⟩) : v ∈ A := by
    by_contra hvA
    exact apart hvA (hx a ha) (by simp [hv, hκx a ha, Joined, Arc])
  refine ⟨fun a => Fin.ofNat 3 (f a), fun e he hc => ?_⟩
  obtain ⟨h₁, h₂, hne⟩ := hE e he
  have hl := hf e.1 (by omega)
  replace hc : f e.1 = f e.2 := by
    simpa [Fin.ext_iff, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (hf e.2 (by omega))] using hc
  -- Now the hubs `y` and `z` of the common color lie in `A`, and so do two vertices of the triangle
  -- `t₀ t₁ t₂`, although `y` is joined to `t₀` only and `z` to `t₁` only.
  obtain ⟨y, hy⟩ := hv e.1 e.1 0 (f e.1) (by omega) (by omega) (by omega) hl
  obtain ⟨z, hz⟩ := hv e.2 e.2 0 (f e.1) (by omega) (by omega) (by omega) hl
  obtain ⟨t₀, ht₀⟩ := hv e.1 e.2 0 (f e.1) (by omega) (by omega) (by omega) hl
  obtain ⟨t₁, ht₁⟩ := hv e.1 e.2 1 (f e.1) (by omega) (by omega) (by omega) hl
  obtain ⟨t₂, ht₂⟩ := hv e.1 e.2 2 (f e.1) (by omega) (by omega) (by omega) hl
  have hy' : y ∈ A := hub (by omega) hy
  have hz' : z ∈ A := hub (by omega) (hc ▸ hz)
  have h₀₁ : t₀ ∈ A ∨ t₁ ∈ A := by
    by_contra! h
    exact apart h.1 h.2 (by simp [ht₀, ht₁, Joined, Arc, hne])
  have h₀₂ : t₀ ∈ A ∨ t₂ ∈ A := by
    by_contra! h
    exact apart h.1 h.2 (by simp [ht₀, ht₂, Joined, Arc, hne])
  have h₁₂ : t₁ ∈ A ∨ t₂ ∈ A := by
    by_contra! h
    exact apart h.1 h.2 (by simp [ht₁, ht₂, Joined, Arc, hne])
  have n₀₁ (m₀ : t₀ ∈ A) (m₁ : t₁ ∈ A) : False := by
    have := inside hy' m₀ m₁
    simp [hy, ht₀, ht₁, Joined, Arc, hne, hne.symm, he] at this
  have n₀₂ (m₀ : t₀ ∈ A) (m₂ : t₂ ∈ A) : False := by
    have := inside hy' m₀ m₂
    simp [hy, ht₀, ht₂, Joined, Arc, hne, he] at this
  have n₁₂ (m₁ : t₁ ∈ A) (m₂ : t₂ ∈ A) : False := by
    have := inside hz' m₁ m₂
    simp [hz, ht₁, ht₂, Joined, Arc, hne, he] at this
  tauto

end Graph

/-! ### The edge list of the complement -/

/-- The vertex with number `i < 9 M²` of the gadget graph of a source graph on `M` vertices. -/
private def cell (M i : ℕ) : Cell := ⟨i / 9 / M, i / 9 % M, i % 9 / 3, i % 3⟩

private theorem cell_injective (M : ℕ) : (cell M).Injective := by
  intro i j h
  simp only [cell, Cell.mk.injEq] at h
  have hq : i / 9 = j / 9 := by
    rw [← Nat.div_add_mod (i / 9) M, ← Nat.div_add_mod (j / 9) M, h.1, h.2.1]
  omega

private theorem exists_cell {M a b s c : ℕ} (ha : a < M) (hb : b < M) (hs : s < 3) (hc : c < 3) :
    ∃ i < 9 * (M * M), cell M i = ⟨a, b, s, c⟩ := by
  have h := Nat.mul_le_mul_left M (Nat.succ_le_of_lt ha)
  rw [Nat.mul_succ] at h
  have hd : (9 * (M * a + b) + (3 * s + c)) / 9 = M * a + b := by omega
  refine ⟨9 * (M * a + b) + (3 * s + c), by omega, ?_⟩
  simp only [cell, Cell.mk.injEq, hd]
  refine ⟨?_, ?_, by omega, by omega⟩
  · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- The edges of the complement of the gadget graph among its first `N` vertices, each listed once,
with the larger endpoint first. -/
private def coEdges (M N : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun i => (List.range N).flatMap fun j =>
    if j < i ∧ ¬Joined E (cell M i) (cell M j) then [(i, j)] else []

section Complement

variable {M N : ℕ} {E : List (ℕ × ℕ)}

private theorem mem_coEdges {i j : ℕ} :
    (i, j) ∈ coEdges M N E ↔ i < N ∧ j < i ∧ ¬Joined E (cell M i) (cell M j) := by
  simp only [coEdges, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right,
    List.mem_singleton, Prod.mk.injEq]
  grind

private theorem nodup_coEdges : (coEdges M N E).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_flatMap.mpr
    ⟨fun j _ => by split <;> simp, List.nodup_range.imp ?_⟩, List.nodup_range.imp ?_⟩ <;>
  · intro x y h e
    simp only [List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton]
    grind

private theorem adj_coEdges (v w : Fin N) :
    (edgeGraph N (coEdges M N E)).Adj v w ↔ v ≠ w ∧ ¬Joined E (cell M v) (cell M w) := by
  have hs : Joined E (cell M w) (cell M v) ↔ Joined E (cell M v) (cell M w) :=
    ⟨Joined.symm, Joined.symm⟩
  rw [edgeGraph, SimpleGraph.fromRel_adj, mem_coEdges, mem_coEdges, hs]
  have := v.isLt
  have := w.isLt
  grind [Fin.ext_iff]

private theorem wellFormed_coEdges : WellFormed (N, coEdges M N E) := by
  have hκ : (fun v : Fin N => cell M v).Injective := (cell_injective M).comp Fin.val_injective
  have hs (v : Fin N) : (cell M v).s < 3 := by
    simp only [cell]
    omega
  refine ⟨⟨nodup_coEdges, ?_⟩, two_edges_free hκ hs adj_coEdges,
    five_cycle_free hκ hs adj_coEdges⟩
  rintro ⟨i, j⟩ he
  obtain ⟨hi, hj, -⟩ := mem_coEdges.mp he
  exact ⟨hi, hj.trans hi, hj.ne', fun h => hj.asymm (mem_coEdges.mp h).2.1⟩

private theorem feasible_coEdges (hM : 2 ≤ M)
    (hE : ∀ e ∈ E, e.1 + 2 < M ∧ e.2 + 2 < M ∧ e.1 ≠ e.2) :
    PolarityTwoKTwoCFiveFreeFeasible (9 * (M * M), coEdges M (9 * (M * M)) E) ↔
      ∃ f : ℕ → Fin 3, ColProper f E := by
  let κ (v : Fin (9 * (M * M))) : Cell := cell M v
  constructor
  · refine coloring_of_polar (κ := κ) adj_coEdges (fun a b s c ha hb hs hc => ?_) hM hE
    obtain ⟨i, hi, h⟩ := exists_cell ha hb hs hc
    exact ⟨⟨i, hi⟩, h⟩
  · rintro ⟨f, hf⟩
    exact polar_of_coloring (κ := κ) ((cell_injective M).comp Fin.val_injective)
      (fun v => Nat.mod_lt _ (by omega)) adj_coEdges hf

end Complement

/-! ### Polynomial time -/

section Raw

variable {α : Type} [BitstringEncoding α]

/-- The truth value of a decidable property of encoded data is a raw polynomial-time map. -/
private def Test (P : α → Prop) [DecidablePred P] : Prop := PolyRaw fun z => decide (P z)

variable {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] {m n : α → ℕ}

private theorem Test.and (hP : Test P) (hQ : Test Q) : Test fun z => P z ∧ Q z :=
  (hP.boolOp Bool.and hQ).congr fun _ => (Bool.decide_and _ _).symm

private theorem Test.or (hP : Test P) (hQ : Test Q) : Test fun z => P z ∨ Q z :=
  (hP.boolOp Bool.or hQ).congr fun _ => (Bool.decide_or _ _).symm

private theorem Test.not (hP : Test P) : Test fun z => ¬P z :=
  (hP.boolOp (fun a _ => !a) hP).congr fun _ => decide_not.symm

private theorem testEq (hm : PolyRaw m) (hn : PolyRaw n) : Test fun z => m z = n z :=
  (hm.pair hn).comp PolyRaw.natEq

private theorem testLt (hm : PolyRaw m) (hn : PolyRaw n) : Test fun z => m z < n z :=
  (hm.pair hn).comp PolyRaw.natLt

private theorem testMem {E : α → List (ℕ × ℕ)} (hE : PolyRaw E) (hm : PolyRaw m)
    (hn : PolyRaw n) : Test fun z => (m z, n z) ∈ E z := by
  have hit := (testEq (α := α × ℕ × ℕ) (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp hm)).and
    (testEq (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.fst.comp hn))
  have hits := PolyRaw.listFlatMap
    (f := fun z e => if decide (e.1 = m z ∧ e.2 = n z) then [true] else []) hE
    (hit.ite (PolyRaw.const [true]) PolyRaw.nil)
  refine (((PolyRaw.const 0).pair (hits.comp .length)).comp .natLt).congr fun z => ?_
  rw [decide_eq_decide, List.length_pos_iff_exists_mem]
  simp only [List.mem_flatMap, List.mem_ite_nil_right, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨u, v⟩, he, ⟨rfl, rfl⟩, -⟩
    exact he
  · exact fun h => ⟨true, _, h, ⟨rfl, rfl⟩, by simp⟩

private theorem testJoined {E : α → List (ℕ × ℕ)} {M i j : α → ℕ} (hE : PolyRaw E)
    (hM : PolyRaw M) (hi : PolyRaw i) (hj : PolyRaw j) :
    Test fun z => Joined (E z) (cell (M z) (i z)) (cell (M z) (j z)) := by
  have mod : PolyRaw fun p : ℕ × ℕ => p.1 % p.2 := BinaryNatArith.natMod_raw
  have coords {k : α → ℕ} (hk : PolyRaw k) : PolyRaw (fun z => (cell (M z) (k z)).a) ∧
      PolyRaw (fun z => (cell (M z) (k z)).b) ∧ PolyRaw (fun z => (cell (M z) (k z)).s) ∧
        PolyRaw (fun z => (cell (M z) (k z)).c) :=
    have hq := hk.natDiv (.const 9)
    ⟨hq.natDiv hM, (hq.pair hM).comp mod, ((hk.pair (.const 9)).comp mod).natDiv (.const 3),
      (hk.pair (.const 3)).comp mod⟩
  have arc {k l : α → ℕ} (hk : PolyRaw k) (hl : PolyRaw l) :
      Test fun z => Arc (E z) (cell (M z) (k z)) (cell (M z) (l z)) := by
    obtain ⟨a, b, s, c⟩ := coords hk
    obtain ⟨a', b', s', c'⟩ := coords hl
    have ha := testEq a a'
    have hb := testEq b b'
    have hc := testEq c c'
    have hd := testEq a b
    have hs := testEq s (.const 0)
    have hs₀ := testEq s' (.const 0)
    have hs₁ := testEq s' (.const 1)
    have path := (testEq s (.const 1)).and (testEq (c.comp .succ) c')
    have ends := (hs₀.and (testEq a' a)).or (hs₁.and (testEq b' a))
    exact (ha.and (hb.and (hd.and (hs₁.and ((hs.and hc).or path))))).or
      ((ha.and (hb.and (hd.not.and ((testLt s s').and hc)))).or
        (hd.and (hs.and ((testEq a' b').not.and ((testMem hE a' b').and (hc.and ends))))))
  exact (arc hi hj).or (arc hj hi)

end Raw

/-- The complement of the gadget graph of the source edges `z.2`, on `3 |z.1| + 2` source vertices.
In the reduction, `z.1` is so long that the last two source vertices are isolated. -/
private def output (z : List Bool × List (ℕ × ℕ)) : PolarityTwoKTwoCFiveFreeInstance :=
  let M := 3 * z.1.length + 2
  (9 * (M * M), coEdges M (9 * (M * M)) z.2)

private theorem polyOutput : PolyRaw output := by
  have hM : PolyRaw fun z : List Bool × List (ℕ × ℕ) => 3 * z.1.length + 2 :=
    ((PolyRaw.const 3).natMul (PolyRaw.fst.comp .length)).natAdd (.const 2)
  have hN := (PolyRaw.const 9).natMul (hM.natMul hM)
  have rows := PolyRaw.range hN (9 * ((3 * Polynomial.X + 2) * (3 * Polynomial.X + 2)))
    fun z => by
      have h : z.1.length ≤ (bitEncode z).length := by
        have := PolyRaw.length_le_encode_list z.1
        rw [PolyRaw.encode_prod, List.length_append, length_delimit]
        omega
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
        Polynomial.eval_X]
      gcongr
  refine hN.pair (PolyRaw.listFlatMap rows (PolyRaw.listFlatMap (PolyRaw.fst.comp rows) ?_))
  have hz := (PolyRaw.fst (α := (List Bool × List (ℕ × ℕ)) × ℕ) (β := ℕ)).comp PolyRaw.fst
  have hi := (PolyRaw.fst (α := (List Bool × List (ℕ × ℕ)) × ℕ) (β := ℕ)).comp PolyRaw.snd
  have hj := PolyRaw.snd (α := (List Bool × List (ℕ × ℕ)) × ℕ) (β := ℕ)
  have test := (testLt hj hi).and (testJoined (hz.comp PolyRaw.snd) (hz.comp hM) hi hj).not
  exact (test.ite (hi.pair hj).singleton .nil).congr fun _ => if_congr decide_eq_true_iff rfl rfl

/-! ### The reduction -/

private theorem output_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    polarityTwoKTwoCFiveFreeDec (bitEncode (output (encodeE n es, gad n es))) =
      col3Dec (encodeE n es) := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hl (es : List (ℕ × ℕ)) : es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  have hn : n + 3 * es.length ≤ 3 * (encodeE n es).length := by
    have := hl es
    rw [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hg (e) (he : e ∈ gad n es) :
      e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    obtain ⟨-, h₁, h₂, h₃, -⟩ := (gad_good n es n le_rfl hb').2 e he
    exact ⟨h₁, h₂, h₃⟩
  have hp : PolarityTwoKTwoCFiveFreeFeasible (output (encodeE n es, gad n es)) ↔ _ :=
    feasible_coEdges (M := 3 * (encodeE n es).length + 2) (by omega) fun e he => by
      have := hg e he
      omega
  rw [← graphColoringDec_target hb]
  apply Bool.eq_iff_iff.mpr
  simp only [polarityTwoKTwoCFiveFreeDec, GraphColoring.graphColoringDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  have hc := hp.trans (colorable_iff_exists_colProper hg).symm
  exact ⟨fun h => ⟨wellFormed_target hb', hc.mp h.2⟩, fun h => ⟨wellFormed_coEdges, hc.mpr h.2⟩⟩

/-- **SAT reduces to POLARITY OF (2K₂, C₅)-FREE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Le and Nevries (2014). -/
public theorem satDec_polyManyOneRed_polarityTwoKTwoCFiveFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec polarityTwoKTwoCFiveFreeDec := by
  obtain ⟨F, hF, hFe⟩ := polyOutput
  have hpack : IsPolyTime fun x => delimit (bitEncode x) ++ firstFrame (afterFrame (convF x)) :=
    polyPack KeyTheorems.PHCollapse.polyEncode
      ((isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame)
  refine ⟨_, (isPolyTime_reduceCol.comp hpack).comp hF, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  have hp : delimit (bitEncode (encodeE n es)) ++
      firstFrame (afterFrame (convF (encodeE n es))) = bitEncode (encodeE n es, gad n es) := by
    rw [convF_encodeE, target, PolyRaw.encode_pair, PolyRaw.encode_pair, PolyRaw.encode_pair,
      afterFrame_delimit, firstFrame_delimit]
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he, hp, hFe,
    output_correct hb]

end MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree
