/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticIndexRegularComparabilityDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ChromaticIndexRegularHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.List.Enum
import Mathlib.Data.List.Sigma
import Mathlib.Data.ZMod.Basic
import MathlibExt.Computability.TuringMachine.Composition

/-!
# CHROMATIC INDEX of k-regular comparability graphs is NP-hard

For every fixed `k ≥ 3`, SAT has a polynomial-time many-one reduction to the problem whether the
edges of a `k`-regular comparability graph can be colored with `k` colors so that edges sharing an
endpoint get different colors (`satDec_polyManyOneRed_chromaticIndexRegularComparability`). It
preserves the answer on every bit string, including those that encode no formula.

The hardness result is due to L. Cai and J. A. Ellis, *NP-completeness of edge-colouring some
restricted graphs*, Discrete Applied Mathematics 30(1) (1991), 15-27,
doi:10.1016/0166-218X(91)90010-T. E. Galby, P. T. Lima, D. Paulusma and B. Ries, *Classifying
k-edge colouring for H-free graphs*, Information Processing Letters 146 (2019), 39-43,
doi:10.1016/j.ipl.2019.02.006 (arXiv:1810.04379), Section 1, restate it. This formalisation makes
no claim of independence or priority.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegularComparability

/-! ### Regular graphs and their edge colorings -/

section Partners

variable {V C : Type*} {G : SimpleGraph V}

-- The neighbors of every vertex `v` are the distinct vertices `σ c v`, one for each color `c`.
private def Lists (G : SimpleGraph V) (σ : C → V → V) : Prop :=
  (∀ v, Function.Injective fun c => σ c v) ∧ ∀ u v, G.Adj u v ↔ ∃ c, σ c u = v

private theorem regular_iff [Fintype C] [G.LocallyFinite] :
    G.IsRegularOfDegree (Fintype.card C) ↔ ∃ σ : C → V → V, Lists G σ := by
  constructor
  · intro h
    let e (v : V) : C ≃ G.neighborSet v :=
      Fintype.equivOfCardEq (by rw [G.card_neighborSet_eq_degree, h v])
    exact ⟨fun c v => e v c, fun v => Subtype.val_injective.comp (e v).injective, fun u v =>
      ⟨fun h => ⟨(e u).symm ⟨v, h⟩, by simp⟩, by rintro ⟨c, rfl⟩; exact (e u c).property⟩⟩
  · rintro ⟨σ, hσ, h⟩ v
    rw [← G.card_neighborSet_eq_degree]
    refine (Fintype.card_congr (Equiv.ofBijective
      (fun c => (⟨σ c v, (h v _).mpr ⟨c, rfl⟩⟩ : G.neighborSet v)) ⟨fun c d hc => ?_, ?_⟩)).symm
    · exact hσ v (congrArg Subtype.val hc)
    · rintro ⟨w, hw⟩
      obtain ⟨c, rfl⟩ := (h v w).mp hw
      exact ⟨c, rfl⟩

-- In a regular graph with an edge coloring, `σ c v` can be the other end of the edge of color `c`
-- at `v`.
private theorem regular_colorable_iff [Fintype C] [G.LocallyFinite] :
    G.IsRegularOfDegree (Fintype.card C) ∧ G.lineGraph.Colorable (Fintype.card C) ↔
      ∃ σ : C → V → V, Lists G σ ∧ ∀ c, Function.Involutive (σ c) := by
  classical
  constructor
  · rintro ⟨hr, hc⟩
    let χ : G.lineGraph.Coloring C := hc.toColoring le_rfl
    have hb (v : V) : Function.Bijective fun w : G.neighborSet v => χ ⟨s(v, w), w.property⟩ := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun w w' h => ?_, by rw [G.card_neighborSet_eq_degree, hr v]⟩
      by_contra hne
      refine χ.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨fun he => hne ?_, v, ?_, ?_⟩) h
      · exact Subtype.ext (Sym2.congr_right.mp (congrArg Subtype.val he))
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_left _ _
    let e (v : V) := Equiv.ofBijective _ (hb v)
    have he {c : C} {v w : V} : ((e v).symm c).val = w ↔ ∃ h : G.Adj v w, χ ⟨s(v, w), h⟩ = c := by
      constructor
      · rintro rfl
        exact ⟨((e v).symm c).property, (e v).apply_symm_apply c⟩
      · rintro ⟨h, rfl⟩
        exact congrArg Subtype.val ((e v).symm_apply_apply ⟨w, h⟩)
    refine ⟨fun c v => (e v).symm c, ⟨fun v => Subtype.val_injective.comp (e v).symm.injective,
      fun u v => ⟨fun h => ⟨_, he.mpr ⟨h, rfl⟩⟩, fun ⟨c, h⟩ => (he.mp h).1⟩⟩, fun c v => ?_⟩
    obtain ⟨h, hc⟩ := he.mp (rfl : ((e v).symm c).val = _)
    exact he.mpr ⟨h.symm, (congrArg χ (Subtype.ext Sym2.eq_swap)).trans hc⟩
  · rintro ⟨σ, hσ, hi⟩
    refine ⟨regular_iff.mpr ⟨σ, hσ⟩, ?_⟩
    have h (e : G.edgeSet) : ∃ c, ∀ u v, e.val = s(u, v) → σ c u = v := by
      obtain ⟨e, he⟩ := e
      induction e with | _ a b
      obtain ⟨c, rfl⟩ := (hσ.2 a b).mp he
      refine ⟨c, fun u v h => ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact hi c a
    choose col hcol using h
    refine (SimpleGraph.Coloring.mk col fun {e f} hef hc => ?_).colorable
    obtain ⟨hne, v, he, hf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hef
    obtain ⟨u, he⟩ := Sym2.mem_iff_exists.mp he
    obtain ⟨w, hf⟩ := Sym2.mem_iff_exists.mp hf
    refine hne (Subtype.ext ?_)
    rw [he, hf, ← hcol e v u he, ← hcol f v w hf, hc]

end Partners

/-! ### Replacing every edge by a gadget -/

section Replace

variable {V E W C : Type*}

-- The gadget is an order `r` on `W` with two maximal elements, the ports `p false` and `p true`.
-- Its comparable pairs and the pair of ports are the edges of a graph with an edge coloring:
-- `ρ c w` is the other end of the edge of color `c` at `w`, and the edge between the ports has the
-- color `o`.
private structure IsGadget (r : W → W → Prop) (p : Bool → W) (o : C) (ρ : C → W → W) : Prop where
  strict : IsStrictOrder W r
  not_lt : ∀ b w, ¬ r (p b) w
  injective_port : Function.Injective p
  apply_port : ∀ b, ρ o (p b) = p (!b)
  injective : ∀ w, Function.Injective fun c => ρ c w
  involutive : ∀ c, Function.Involutive (ρ c)
  adj : ∀ w w', r w w' ∨ r w' w ↔ ∃ c, ρ c w = w' ∧ ¬ (c = o ∧ ∃ b, p b = w)

-- `G` is the graph whose edges are the elements `e` of `E`, with the ends `s (e, b)`.
private structure IsGraphOf (s : E × Bool → V) (G : SimpleGraph V) : Prop where
  adj : ∀ u v, G.Adj u v ↔ ∃ a, s a = u ∧ s (a.1, !a.2) = v
  inj : ∀ {a a'}, s a = s a' → s (a.1, !a.2) = s (a'.1, !a'.2) → a = a'

-- Every edge `e` becomes a copy `(e, w)`, `w : W`, of the gadget, and its ends lie below the ports.
private def Below (s : E × Bool → V) (r : W → W → Prop) (p : Bool → W) :
    V ⊕ E × W → V ⊕ E × W → Prop
  | .inl v, .inr (e, w) => ∃ b, p b = w ∧ s (e, b) = v
  | .inr (e, w), .inr (f, w') => e = f ∧ r w w'
  | _, .inl _ => False

variable {s : E × Bool → V} {r : W → W → Prop} {p : Bool → W} {o : C} {ρ : C → W → W}
  {G : SimpleGraph V} {H : SimpleGraph (V ⊕ E × W)}

private theorem isStrictOrder_below (hg : IsGadget r p o ρ) : IsStrictOrder _ (Below s r p) := by
  have := hg.strict
  refine { irrefl := ?_, trans := ?_ }
  · rintro (v | ⟨e, w⟩) h
    · exact h
    · exact irrefl w h.2
  · rintro (u | ⟨e, a⟩) (v | ⟨f, b⟩) (w | ⟨g, c⟩) h h'
    · exact h
    · exact h.elim
    · exact h'
    · obtain ⟨b, rfl, -⟩ := h
      exact (hg.not_lt b _ h'.2).elim
    · exact h
    · exact h.elim
    · exact h'
    · exact ⟨h.1.trans h'.1, _root_.trans h.2 h'.2⟩

-- The neighbors in the new graph `H`, from those in `G`. If `σ` comes from an edge coloring of `G`
-- in which `e` has the color `d e`, the result comes from an edge coloring of `H`. In the copy for
-- `e`, the colors `o` and `d e` are exchanged.
private theorem exists_lists_replace (hg : IsGadget r p o ρ) (hG : IsGraphOf s G)
    (hH : ∀ x y, H.Adj x y ↔ Below s r p x y ∨ Below s r p y x) {σ : C → V → V}
    (hσ : Lists G σ) (d : E → C) : ∃ τ : C → V ⊕ E × W → V ⊕ E × W, Lists H τ ∧
      ((∀ c, Function.Involutive (σ c)) → (∀ e, σ (d e) (s (e, false)) = s (e, true)) →
        ∀ c, Function.Involutive (τ c)) := by
  classical
  choose a ha ha' using fun c v => (hG.adj v _).mp ((hσ.2 v _).mpr ⟨c, rfl⟩)
  let τ (c : C) : V ⊕ E × W → V ⊕ E × W
    | .inl v => .inr ((a c v).1, p (a c v).2)
    | .inr (e, w) => if h : d e = c ∧ ∃ b, p b = w then .inl (s (e, h.2.choose)) else
        .inr (e, ρ (Equiv.swap o (d e) c) w)
  have hτ (e : E) (b : Bool) : τ (d e) (.inr (e, p b)) = .inl (s (e, b)) := by
    have h : d e = d e ∧ ∃ b', p b' = p b := ⟨rfl, b, rfl⟩
    exact (dite_eq_left h).trans (by rw [hg.injective_port h.2.choose_spec])
  have hτ' {c : C} {e : E} {w : W} (h : ¬ (d e = c ∧ ∃ b, p b = w)) :
      τ c (.inr (e, w)) = .inr (e, ρ (Equiv.swap o (d e) c) w) := dite_eq_right h
  have hc (e : E) (c : C) : Equiv.swap o (d e) c = o ↔ d e = c := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm]
  refine ⟨τ, ⟨?_, ?_⟩, fun hi hd c => ?_⟩
  · rintro (v | ⟨e, w⟩) c c' h <;> dsimp only at h
    · have h := Prod.ext_iff.mp (Sum.inr_injective h)
      have h : a c v = a c' v := Prod.ext h.1 (hg.injective_port h.2)
      exact hσ.1 v ((ha' c v).symm.trans (h ▸ ha' c' v))
    · by_cases h₁ : d e = c ∧ ∃ b, p b = w <;> by_cases h₂ : d e = c' ∧ ∃ b, p b = w
      · exact h₁.1.symm.trans h₂.1
      · obtain ⟨rfl, b, rfl⟩ := h₁
        rw [hτ, hτ' h₂] at h
        cases h
      · obtain ⟨rfl, b, rfl⟩ := h₂
        rw [hτ, hτ' h₁] at h
        cases h
      · rw [hτ' h₁, hτ' h₂] at h
        exact (Equiv.swap o (d e)).injective
          (hg.injective w (congrArg Prod.snd (Sum.inr_injective h)))
  · rintro (u | ⟨e, w⟩) y <;> rw [hH]
    · constructor
      · rcases y with v | ⟨e, w⟩ <;> rintro (h | h)
        any_goals exact h.elim
        obtain ⟨b, rfl, rfl⟩ := h
        obtain ⟨c, hc⟩ := (hσ.2 _ _).mp ((hG.adj _ _).mpr ⟨(e, b), rfl, rfl⟩)
        refine ⟨c, ?_⟩
        have : a c (s (e, b)) = (e, b) := hG.inj (ha _ _) ((ha' _ _).trans hc)
        simp only [τ, this]
      · rintro ⟨c, rfl⟩
        exact .inl ⟨_, rfl, ha c u⟩
    · constructor
      · intro hy
        rcases y with v | ⟨f, w'⟩
        · obtain ⟨b, rfl, rfl⟩ := hy.resolve_left id
          exact ⟨d e, hτ e b⟩
        · obtain ⟨rfl, h⟩ : e = f ∧ (r w w' ∨ r w' w) :=
            hy.elim (fun h => ⟨h.1, .inl h.2⟩) fun h => ⟨h.1.symm, .inr h.2⟩
          obtain ⟨c, rfl, h⟩ := (hg.adj w w').mp h
          refine ⟨Equiv.swap o (d e) c, ?_⟩
          rw [hτ' (by rwa [← hc, Equiv.swap_apply_self]), Equiv.swap_apply_self]
      · rintro ⟨c, rfl⟩
        by_cases h : d e = c ∧ ∃ b, p b = w
        · obtain ⟨rfl, b, rfl⟩ := h
          exact .inr (by rw [hτ]; exact ⟨b, rfl, rfl⟩)
        · rw [hτ' h]
          exact ((hg.adj w _).mpr ⟨_, rfl, by rwa [hc]⟩).imp (⟨rfl, ·⟩) (⟨rfl, ·⟩)
  · have hs (e : E) (b : Bool) : σ (d e) (s (e, b)) = s (e, !b) := by
      cases b
      · exact hd e
      · rw [← hd e, hi, Bool.not_true]
    rintro (v | ⟨e, w⟩)
    · have h : d (a c v).1 = c := hσ.1 v (by
        have := hs (a c v).1 (a c v).2
        rwa [ha' c v, ha c v] at this)
      have := hτ (a c v).1 (a c v).2
      rw [h] at this
      exact this.trans (congrArg Sum.inl (ha c v))
    · by_cases h : d e = c ∧ ∃ b, p b = w
      · obtain ⟨rfl, b, rfl⟩ := h
        have : a (d e) (s (e, b)) = (e, b) := hG.inj (ha _ _) ((ha' _ _).trans (hs e b))
        rw [hτ]
        simp only [τ, this]
      · have h' : ¬ (d e = c ∧ ∃ b, p b = ρ (Equiv.swap o (d e) c) w) := by
          rintro ⟨rfl, b, hb⟩
          rw [Equiv.swap_apply_right] at hb
          exact h ⟨rfl, !b, by rw [← hg.apply_port, hb, hg.involutive]⟩
        rw [hτ' h, hτ' h', hg.involutive]

-- The gadget has an even number of vertices, so both edges that attach a copy have the same color.
private theorem exists_other_port [Fintype W] (hW : Even (Fintype.card W))
    (hH : ∀ x y, H.Adj x y ↔ Below s r p x y ∨ Below s r p y x)
    {τ : C → V ⊕ E × W → V ⊕ E × W} (hτ : Lists H τ) (hi : ∀ c, Function.Involutive (τ c))
    {c : C} {e : E} {b : Bool} {v : V} (h : τ c (.inl v) = .inr (e, p b)) :
    ∃ u, τ c (.inl u) = .inr (e, p (!b)) := by
  classical
  by_contra! hn
  have ha (x) : H.Adj x (τ c x) := (hτ.2 x _).mpr ⟨c, rfl⟩
  -- The edges of color `c` match the vertices of the copy other than the port at `v`.
  let M : (⊤ : SimpleGraph W).Subgraph :=
    { verts := {w | w ≠ p b}
      Adj w w' := τ c (.inr (e, w)) = .inr (e, w')
      adj_sub := fun {w w'} hw => by
        rintro rfl
        exact (ha (.inr (e, w))).ne hw.symm
      edge_vert := fun {w w'} hw => by
        rintro rfl
        rw [← h, hi] at hw
        cases hw
      symm := ⟨fun w w' hw => by rw [← hw, hi]⟩ }
  have hM : M.IsMatching := by
    intro w hw
    rcases hy : τ c (.inr (e, w)) with u | ⟨f, w'⟩ <;> have hy' := ha (.inr (e, w)) <;>
      rw [hy, hH] at hy'
    · obtain ⟨b', rfl, rfl⟩ := hy'.resolve_left id
      obtain rfl : b' = !b := by
        rw [Bool.eq_not]
        rintro rfl
        exact hw rfl
      exact (hn _ (by rw [← hy, hi])).elim
    · obtain rfl : e = f := hy'.elim And.left fun h => h.1.symm
      exact ⟨w', hy, fun x (hx : τ c _ = _) =>
        congrArg Prod.snd (Sum.inr_injective (hx.symm.trans hy))⟩
  have hc := hM.even_card
  rw [show M.verts.toFinset = Finset.univ.erase (p b) by ext; simp [M], Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ] at hc
  have := Fintype.card_pos_iff.mpr ⟨p b⟩
  grind

-- An edge coloring of `H` gives one of `G`, in which every edge has the color of the edges that
-- attach its copy.
private theorem exists_lists_of_replace [Fintype W] (hW : Even (Fintype.card W))
    (hg : IsGadget r p o ρ) (hG : IsGraphOf s G)
    (hH : ∀ x y, H.Adj x y ↔ Below s r p x y ∨ Below s r p y x)
    {τ : C → V ⊕ E × W → V ⊕ E × W} (hτ : Lists H τ) (hi : ∀ c, Function.Involutive (τ c)) :
    ∃ σ : C → V → V, Lists G σ ∧ ∀ c, Function.Involutive (σ c) := by
  -- Some edge has the ends `u` and `v`, and the edges that attach its copy have the color `c`.
  let Joins (c : C) (u v : V) : Prop := ∃ a : E × Bool,
    (τ c (.inl u) = .inr (a.1, p a.2) ∧ s a = u) ∧
      τ c (.inl v) = .inr (a.1, p (!a.2)) ∧ s (a.1, !a.2) = v
  have ha (c : C) (u : V) : ∃ a : E × Bool, τ c (.inl u) = .inr (a.1, p a.2) ∧ s a = u := by
    have h := (hτ.2 (.inl u) _).mpr ⟨c, rfl⟩
    rcases hy : τ c (.inl u) with v | ⟨e, w⟩ <;> rw [hy, hH] at h
    · exact (h.elim id id).elim
    · obtain ⟨b, rfl, rfl⟩ := h.resolve_right id
      exact ⟨(e, b), rfl, rfl⟩
  have hp {a a' : E × Bool} (h : (.inr (a.1, p a.2) : V ⊕ E × W) = .inr (a'.1, p a'.2)) :
      a = a' := by
    have h := Prod.ext_iff.mp (Sum.inr_injective h)
    exact Prod.ext h.1 (hg.injective_port h.2)
  have hj (c : C) (u : V) : ∃ v, Joins c u v := by
    obtain ⟨a, h, hs⟩ := ha c u
    obtain ⟨v, hv⟩ := exists_other_port hW hH hτ hi h
    obtain ⟨a', h', hs'⟩ := ha c v
    exact ⟨v, a, ⟨h, hs⟩, hv, by rw [← hs', hp (a' := (a.1, !a.2)) (h'.symm.trans hv)]⟩
  choose σ hσ using hj
  have hu {c : C} {u v v' : V} (h : Joins c u v) (h' : Joins c u v') : v = v' := by
    obtain ⟨a, ⟨h, -⟩, -, rfl⟩ := h
    obtain ⟨a', ⟨h', -⟩, -, rfl⟩ := h'
    rw [hp (h.symm.trans h')]
  refine ⟨σ, ⟨fun u c c' h => hτ.1 (.inl u) ?_, fun u v => ⟨fun h => ?_, ?_⟩⟩, fun c u => ?_⟩
  · obtain ⟨a, ⟨h₁, h₂⟩, -, h₃⟩ := hσ c u
    obtain ⟨a', ⟨h₁', h₂'⟩, -, h₃'⟩ := hσ c' u
    dsimp only
    rw [h₁, h₁', hG.inj (h₂.trans h₂'.symm) (h₃.trans (h.trans h₃'.symm))]
  · obtain ⟨a, rfl, rfl⟩ := (hG.adj u v).mp h
    obtain ⟨c, hc⟩ := (hτ.2 _ _).mp ((hH (.inl (s a)) (.inr (a.1, p a.2))).mpr
      (.inl ⟨a.2, rfl, rfl⟩))
    obtain ⟨a', ⟨h', -⟩, -, h⟩ := hσ c (s a)
    exact ⟨c, by rw [← h, hp (h'.symm.trans hc)]⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨a, ⟨-, h⟩, -, h'⟩ := hσ c u
    exact (hG.adj _ _).mpr ⟨a, h, h'⟩
  · obtain ⟨a, h, h'⟩ := hσ c u
    exact hu (hσ c (σ c u)) ⟨(a.1, !a.2), h', by simpa using h⟩

end Replace

/-! ### A gadget for every number of colors -/

section Gadget

variable (m : ℕ)

-- The vertices of two copies of `K_{m,m}`: `(a, b, x)` is number `x` on the lower side (`a = true`)
-- or on the upper side (`a = false`) of copy `b`.
private abbrev Cell := Bool × Bool × ZMod m

-- The edges of color `some c` join numbers with the sum `c` on the two sides of a copy. Those of
-- color `none` join equal numbers on the lower side of one copy and the upper side of the other,
-- except that `0` and `1` are joined to each other on the lower side of copy `false` and on the
-- upper side of copy `true`.
private def mate : Option (ZMod m) → Cell m → Cell m
  | some c, (a, b, x) => (!a, b, c - x)
  | none, (a, b, x) => if a ≠ b ∧ (x = 0 ∨ x = 1) then (a, b, 1 - x) else (!a, !b, x)

-- The end of an edge on a lower side is below the end on an upper side, and `0` is below `1` on the
-- lower side of copy `false`.
private def CellLt : Cell m → Cell m → Prop
  | (a, b, x), (a', b', y) => a = true ∧
      (a' = false ∧ (b = b' ∨ x = y ∧ (b = true ∨ x ≠ 0 ∧ x ≠ 1)) ∨
        a' = true ∧ b = false ∧ b' = false ∧ x = 0 ∧ y = 1)

-- The ports are the numbers `0` and `1` on the upper side of copy `true`.
private def port (b : Bool) : Cell m := (false, true, if b then 1 else 0)

private theorem isGadget_cellLt {m : ℕ} (hm : 2 ≤ m) :
    IsGadget (CellLt m) (port m) none (mate m) := by
  have : Fact (1 < m) := ⟨hm⟩
  have h01 : (0 : ZMod m) ≠ 1 := zero_ne_one
  refine ⟨{ irrefl := ?_, trans := ?_ }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, x⟩
    cases a <;> simp [CellLt]
    grind
  · rintro ⟨a, b, x⟩ ⟨a', b', y⟩ ⟨a'', b'', z⟩ h h'
    simp only [CellLt] at h h' ⊢
    grind
  · rintro b ⟨a, b', x⟩
    simp [CellLt, port]
  · rintro (_ | _) (_ | _) h <;> simp_all [port]
  · rintro (_ | _) <;> simp [mate, port]
  · rintro ⟨a, b, x⟩ (_ | c) (_ | d) h
    · rfl
    · simp only [mate] at h
      grind
    · simp only [mate] at h
      grind
    · simpa [mate] using h
  · rintro (_ | c) ⟨a, b, x⟩
    · by_cases h : a ≠ b ∧ (x = 0 ∨ x = 1)
      · rw [show mate m none (a, b, x) = (a, b, 1 - x) from ite_eq_left h]
        exact (ite_eq_left ⟨h.1, by grind⟩).trans (by rw [sub_sub_cancel])
      · rw [show mate m none (a, b, x) = (!a, !b, x) from ite_eq_right h]
        exact (ite_eq_right (by simpa using h)).trans (by simp)
    · simp [mate]
  · rintro ⟨a, b, x⟩ ⟨a', b', y⟩
    have : (∃ c, mate m (some c) (a, b, x) = (a', b', y) ∧
        ¬ (some c = none ∧ ∃ b', port m b' = (a, b, x))) ↔ a' = !a ∧ b = b' := by
      constructor
      · rintro ⟨c, h, -⟩
        simp only [mate, Prod.mk.injEq] at h
        exact ⟨h.1.symm, h.2.1⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨x + y, by simp [mate]⟩
    rw [Option.exists, this]
    simp only [CellLt, mate, port, Bool.exists_bool]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp <;> grind

end Gadget

/-! ### The new graph as an edge list -/

section EdgeList

open Cslib.Complexity.Karp (edgeGraph)
open ChromaticIndexRegular (ChromaticIndexRegularFeasible)

variable {W : Type} [Fintype W] (r : W → W → Prop) (p : Bool → W)

private noncomputable def number (w : W) : ℕ := (Fintype.equivFin W w).val

-- The numbers of the vertices of the new graph for `n` vertices and `m` edges: the old vertices
-- come first, then the copies of the gadget in the order of the edges.
private noncomputable def place (n m : ℕ) (W : Type) [Fintype W] :
    Fin n ⊕ Fin m × W ≃ Fin (n + m * Fintype.card W) :=
  ((Equiv.refl _).sumCongr
    (((Equiv.refl _).prodCongr (Fintype.equivFin W)).trans finProdFinEquiv)).trans finSumFinEquiv

open Classical in
private noncomputable def pairs : List (ℕ × ℕ) :=
  (Finset.univ.filter fun x : W × W => r x.1 x.2).toList.map fun x => (number x.1, number x.2)

-- The entries of the new list for the entry `a.1` at position `a.2` of the old one.
private noncomputable def replaceEntry (n : ℕ) (a : (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) :=
  (a.1.1, n + (number (p false) + Fintype.card W * a.2)) ::
    (a.1.2, n + (number (p true) + Fintype.card W * a.2)) ::
      (pairs r).map fun x => (n + (x.1 + Fintype.card W * a.2), n + (x.2 + Fintype.card W * a.2))

private noncomputable def replace (i : ℕ × List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) :=
  (i.1 + i.2.length * Fintype.card W, i.2.zipIdx.flatMap (replaceEntry r p i.1))

variable {r p} {n : ℕ} {es : List (ℕ × ℕ)}

private theorem number_lt (w : W) : number w < Fintype.card W := (Fintype.equivFin W w).isLt

private theorem number_inj {w w' : W} : number w = number w' ↔ w = w' :=
  Fin.val_inj.trans (Fintype.equivFin W).injective.eq_iff

private theorem mem_pairs {x : ℕ × ℕ} :
    x ∈ pairs r ↔ ∃ w w', r w w' ∧ (number w, number w') = x := by
  classical
  simp [pairs]

-- The ends of the edges.
private def ends (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : Fin es.length × Bool → Fin n
  | (i, false) => ⟨es[i].1, (hb _ (List.getElem_mem i.isLt)).1⟩
  | (i, true) => ⟨es[i].2, (hb _ (List.getElem_mem i.isLt)).2⟩

private theorem mem_replace (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {a : ℕ × ℕ} :
    a ∈ (replace r p (n, es)).2 ↔ ∃ x y, Below (ends hb) r p x y ∧
      ((place n es.length W x).val, (place n es.length W y).val) = a := by
  simp only [replace, List.mem_flatMap, List.exists_mem_zipIdx', replaceEntry, List.mem_cons,
    List.mem_map, mem_pairs]
  constructor
  · rintro ⟨i, hi, rfl | rfl | ⟨_, ⟨w, w', h, rfl⟩, rfl⟩⟩
    · exact ⟨.inl _, .inr (⟨i, hi⟩, _), ⟨false, rfl, rfl⟩, rfl⟩
    · exact ⟨.inl _, .inr (⟨i, hi⟩, _), ⟨true, rfl, rfl⟩, rfl⟩
    · exact ⟨.inr (⟨i, hi⟩, w), .inr (⟨i, hi⟩, w'), ⟨rfl, h⟩, rfl⟩
  · rintro ⟨x | ⟨i, w⟩, y | ⟨j, w'⟩, h, rfl⟩
    · exact h.elim
    · obtain ⟨_ | _, rfl, rfl⟩ := h
      · exact ⟨j, j.isLt, .inl rfl⟩
      · exact ⟨j, j.isLt, .inr (.inl rfl)⟩
    · exact h.elim
    · obtain ⟨rfl, h⟩ := h
      exact ⟨i, i.isLt, .inr (.inr ⟨_, ⟨w, w', h, rfl⟩, rfl⟩)⟩

private theorem nodup_replace (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hp : Function.Injective p) :
    (replace r p (n, es)).2.Nodup := by
  classical
  -- The larger end of a new entry lies in the copy for its old entry.
  have hd {a : (ℕ × ℕ) × ℕ} {x : ℕ × ℕ} (hx : x ∈ replaceEntry r p n a) :
      (x.2 - n) / Fintype.card W = a.2 := by
    have (w : W) : (number w + Fintype.card W * a.2) / Fintype.card W = a.2 := by
      rw [Nat.add_mul_div_left _ _ (Fintype.card_pos_iff.mpr ⟨w⟩),
        Nat.div_eq_of_lt (number_lt w), zero_add]
    simp only [replaceEntry, List.mem_cons, List.mem_map, mem_pairs] at hx
    rcases hx with rfl | rfl | ⟨_, ⟨w, w', -, rfl⟩, rfl⟩ <;> simp [this]
  refine List.nodup_flatMap.mpr ⟨fun ⟨e, i⟩ he => ?_,
    (List.pairwise_map.mp (List.nodup_zipIdx_map_snd es)).imp fun hne =>
      List.disjoint_left.mpr fun x hx hx' => hne ((hd hx).symm.trans (hd hx'))⟩
  have he' := hb e (List.fst_mem_of_mem_zipIdx he)
  simp only [replaceEntry, List.nodup_cons, List.mem_cons, List.mem_map, Prod.mk.injEq]
  refine ⟨?_, ?_, (Finset.nodup_toList _).map ?_ |>.map ?_⟩
  · rintro (⟨-, h⟩ | ⟨x, -, h, -⟩)
    · exact Bool.false_ne_true (hp (number_inj.mp (by omega)))
    · omega
  · rintro ⟨x, -, h, -⟩
    omega
  · exact fun x y h => Prod.ext (number_inj.mp (Prod.mk.inj h).1) (number_inj.mp (Prod.mk.inj h).2)
  · intro x y h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)

private theorem isGraphOf_edgeGraph (hd : es.Nodup) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hs : ∀ e ∈ es, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) : IsGraphOf (ends hb) (edgeGraph n es) where
  adj u v := by
    rw [edgeGraph, SimpleGraph.fromRel_adj, List.mem_iff_getElem, List.mem_iff_getElem]
    constructor
    · rintro ⟨-, ⟨i, hi, h⟩ | ⟨i, hi, h⟩⟩
      · exact ⟨(⟨i, hi⟩, false), by simp [ends, h], by simp [ends, h]⟩
      · exact ⟨(⟨i, hi⟩, true), by simp [ends, h], by simp [ends, h]⟩
    · rintro ⟨⟨i, _ | _⟩, rfl, rfl⟩ <;> have h := (hs _ (List.getElem_mem i.isLt)).1
      · exact ⟨fun h' => h (congrArg Fin.val h'), .inl ⟨i, i.isLt, rfl⟩⟩
      · exact ⟨fun h' => h (congrArg Fin.val h').symm, .inr ⟨i, i.isLt, rfl⟩⟩
  inj := by
    rintro ⟨i, b⟩ ⟨j, b'⟩ h h'
    have h := congrArg Fin.val h
    have h' := congrArg Fin.val h'
    have h₁ (h : es[i] = es[j]) : i = j := Fin.ext (hd.getElem_inj_iff.mp h)
    have h₂ (h : es[i] = (es[j].2, es[j].1)) : False :=
      (hs _ (List.getElem_mem j.isLt)).2 (h ▸ List.getElem_mem i.isLt)
    cases b <;> cases b'
    · rw [h₁ (Prod.ext h h')]
    · exact (h₂ (Prod.ext h h')).elim
    · exact (h₂ (Prod.ext h' h)).elim
    · rw [h₁ (Prod.ext h' h)]

private theorem replace_spec {C : Type} [Fintype C] {o : C} {ρ : C → W → W}
    (hg : IsGadget r p o ρ) (hW : Even (Fintype.card W)) (hd : es.Nodup)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) :
    (ChromaticIndexRegular.WellFormed (Fintype.card C) (n, es) →
      WellFormed (Fintype.card C) (replace r p (n, es))) ∧
    (WellFormed (Fintype.card C) (replace r p (n, es)) ∧
        ChromaticIndexRegularFeasible (Fintype.card C) (replace r p (n, es)) ↔
      ChromaticIndexRegular.WellFormed (Fintype.card C) (n, es) ∧
        ChromaticIndexRegularFeasible (Fintype.card C) (n, es)) := by
  classical
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(he e h).1, (he e h).2.1⟩
  have hG := isGraphOf_edgeGraph hd hb fun e h => (he e h).2.2
  let R := Below (ends hb) r p
  have hR : IsStrictOrder _ R := isStrictOrder_below hg
  let φ := place n es.length W
  have hL (x y) : ((φ x).val, (φ y).val) ∈ (replace r p (n, es)).2 ↔ R x y := by
    rw [mem_replace hb]
    constructor
    · rintro ⟨x', y', h, h'⟩
      rwa [φ.injective (Fin.ext (congrArg Prod.fst h')),
        φ.injective (Fin.ext (congrArg Prod.snd h'))] at h
    · exact fun h => ⟨x, y, h, rfl⟩
  let K := edgeGraph (n + es.length * Fintype.card W) (replace r p (n, es)).2
  let ψ : K.comap φ ≃g K := SimpleGraph.Iso.comap φ K
  have hH (x y) : (K.comap φ).Adj x y ↔ R x y ∨ R y x := by
    change (edgeGraph _ _).Adj (φ x) (φ y) ↔ _
    rw [edgeGraph, SimpleGraph.fromRel_adj, hL, hL, and_iff_right_iff_imp]
    intro h hxy
    rw [φ.injective hxy, or_self] at h
    exact irrefl _ h
  have hK : WellFormed (Fintype.card C) (replace r p (n, es)) ↔
      (K.comap φ).IsRegularOfDegree (Fintype.card C) := by
    refine ⟨fun h x => (ψ.degree_eq x).symm.trans (h.1.2 _), fun h =>
      ⟨⟨⟨nodup_replace hb hg.injective_port, fun e h => ?_⟩, fun a => ?_⟩, ?_⟩⟩
    · obtain ⟨x, y, hx, rfl⟩ := (mem_replace hb).mp h
      refine ⟨(φ x).isLt, (φ y).isLt, fun hxy => ?_, fun h' => asymm hx ((hL y x).mp h')⟩
      rw [φ.injective (Fin.ext hxy)] at hx
      exact irrefl _ hx
    · rw [← ψ.apply_symm_apply a]
      exact (ψ.degree_eq _).trans (h _)
    · exact ⟨fun a b => R (ψ.symm a) (ψ.symm b),
        { irrefl := fun a => irrefl _, trans := fun a b c => _root_.trans },
        fun a b => ψ.symm.map_adj_iff.symm.trans (hH _ _)⟩
  have hK' : ChromaticIndexRegularFeasible (Fintype.card C) (replace r p (n, es)) ↔
      (K.comap φ).lineGraph.Colorable (Fintype.card C) :=
    (SimpleGraph.colorable_congr ψ.lineGraph).symm
  have hw : ChromaticIndexRegular.WellFormed (Fintype.card C) (n, es) ↔
      (edgeGraph n es).IsRegularOfDegree (Fintype.card C) :=
    ⟨And.right, fun h => ⟨⟨hd, he⟩, h⟩⟩
  rw [hK, hK', hw]
  change _ ∧ (_ ↔ _ ∧ (edgeGraph n es).lineGraph.Colorable _)
  rw [regular_colorable_iff, regular_colorable_iff, regular_iff, regular_iff]
  refine ⟨fun ⟨σ, hσ⟩ => ?_, fun ⟨τ, hτ, hi⟩ => exists_lists_of_replace hW hg hG hH hτ hi,
    fun ⟨σ, hσ, hi⟩ => ?_⟩
  · obtain ⟨τ, hτ, -⟩ := exists_lists_replace hg hG hH hσ fun _ => o
    exact ⟨τ, hτ⟩
  · choose d hd using fun i => (hσ.2 _ _).mp ((hG.adj _ _).mpr ⟨(i, false), rfl, rfl⟩)
    obtain ⟨τ, hτ, h⟩ := exists_lists_replace hg hG hH hσ d
    exact ⟨τ, hτ, h hi hd⟩

end EdgeList

/-! ### The map on encoded instances -/

section Poly

open Cslib.Complexity.PolynomialEncoding PolyRaw

private theorem polyRaw_replace {W : Type} [Fintype W] (r : W → W → Prop) (p : Bool → W) :
    PolyRaw (replace r p) := by
  have hv {X : Type} [BitstringEncoding X] {n x i : X → ℕ} (hn : PolyRaw n) (hx : PolyRaw x)
      (hi : PolyRaw i) : PolyRaw fun a => n a + (x a + Fintype.card W * i a) :=
    hn.natAdd (hx.natAdd ((const _).natMul hi))
  have hn : PolyRaw fun a : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) × ℕ => a.1.1 := fst.comp fst
  have he : PolyRaw fun a : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) × ℕ => a.2.1 := snd.comp fst
  have hi : PolyRaw fun a : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) × ℕ => a.2.2 := snd.comp snd
  refine (fst.natAdd ((snd.comp length).natMul (const _))).pair
    (listFlatMapIdx (f := fun i => replaceEntry r p i.1) snd ?_)
  exact ((he.comp fst).pair (hv hn (const _) hi)).cons
    (((he.comp snd).pair (hv hn (const _) hi)).cons (listMap (const (pairs r))
      ((hv (fst.comp hn) (snd.comp fst) (fst.comp hi)).pair
        (hv (fst.comp hn) (snd.comp snd) (fst.comp hi)))))

-- The entry `a.1` at position `a.2` has an end that is not a vertex, or it reverses the entry `b.1`
-- or repeats it at another position.
private def clash (n : ℕ) (a b : (ℕ × ℕ) × ℕ) : Bool :=
  !(decide (a.1.1 < n) && decide (a.1.2 < n)) || decide (a.1.1 = b.1.2) && decide (a.1.2 = b.1.1) ||
    decide (a.1.1 = b.1.1) && decide (a.1.2 = b.1.2) && !decide (a.2 = b.2)

-- The list is the edge list of a simple graph on the given number of vertices.
private def isSimple (i : ℕ × List (ℕ × ℕ)) : Bool :=
  decide ((i.2.zipIdx.flatMap fun a => i.2.zipIdx.flatMap fun b =>
    if clash i.1 a b then [0] else []).length = 0)

private theorem isSimple_iff {n : ℕ} {es : List (ℕ × ℕ)} : isSimple (n, es) = true ↔
    es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := by
  have hc (a b : (ℕ × ℕ) × ℕ) : (if clash n a b then [0] else []) = [] ↔
      a.1.1 < n ∧ a.1.2 < n ∧ (a.1.2, a.1.1) ≠ b.1 ∧ (a.1 = b.1 → a.2 = b.2) := by
    simp [clash, Prod.ext_iff]
    grind
  rw [isSimple, decide_eq_true_eq, List.length_eq_zero_iff]
  simp only [List.flatMap_eq_nil_iff, List.forall_mem_zipIdx', hc]
  constructor
  · intro h
    refine ⟨List.pairwise_iff_getElem.mpr fun i j hi hj hij he => ?_, fun e he => ?_⟩
    · exact hij.ne ((h i hi j hj).2.2.2 he)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have h' := h i hi i hi
      refine ⟨h'.1, h'.2.1, fun h₁ => h'.2.2.1 (Prod.ext h₁.symm h₁), fun h₁ => ?_⟩
      obtain ⟨j, hj, h₂⟩ := List.getElem_of_mem h₁
      exact (h i hi j hj).2.2.1 h₂.symm
  · rintro ⟨hd, he⟩ i hi j hj
    have h := he _ (List.getElem_mem hi)
    exact ⟨h.1, h.2.1, fun h' => h.2.2.2 (h' ▸ List.getElem_mem hj), hd.getElem_inj_iff.mp⟩

private theorem polyRaw_isSimple : PolyRaw isSimple := by
  have eq {X : Type} [BitstringEncoding X] {f g : X → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp natEq
  have lt {X : Type} [BitstringEncoding X] {f g : X → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp natLt
  let X := ((ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ
  have hn : PolyRaw fun x : X => x.1.1.1 := (fst.comp fst).comp fst
  have ha : PolyRaw fun x : X => x.1.2 := fst.comp snd
  have hb : PolyRaw fun x : X => x.2 := snd
  have ha₁ := (ha.comp fst).comp fst
  have ha₂ := (ha.comp fst).comp snd
  have hb₁ := (hb.comp fst).comp fst
  have hb₂ := (hb.comp fst).comp snd
  have hc : PolyRaw fun x : X => clash x.1.1.1 x.1.2 x.2 :=
    ((boolOp (fun s t => !(s && t)) (lt ha₁ hn) (lt ha₂ hn)).boolOp (· || ·)
      (boolOp (· && ·) (eq ha₁ hb₂) (eq ha₂ hb₁))).boolOp (· || ·)
        (boolOp (fun s t => s && !t) (boolOp (· && ·) (eq ha₁ hb₁) (eq ha₂ hb₂))
          (eq (ha.comp snd) (hb.comp snd)))
  exact eq ((listFlatMap (snd.comp zipIdx) (listFlatMap ((fst.comp snd).comp zipIdx)
    (hc.ite (const 0).singleton nil))).comp length) (const 0)

end Poly

/-! ### The reduction -/

open ChromaticIndexRegular (ChromaticIndexRegularInstance ChromaticIndexRegularFeasible)
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode)

private theorem not_wellFormed_loop (k : ℕ) : ¬ WellFormed k (0, [(0, 0)]) := fun h =>
  absurd (h.1.1.2 (0, 0) (List.mem_singleton_self _)).1 (lt_irrefl 0)

/-- For `k ≥ 3`, a polynomial-time map `g` sends every well-formed instance of edge coloring
`k`-regular graphs with `k` colors to a well-formed instance on a `k`-regular comparability graph,
and `g i` is such a well-formed instance with an edge coloring with `k` colors exactly when `i` is
a well-formed instance with one. -/
public theorem exists_polyRaw_comparability (k : ℕ) (hk : 3 ≤ k) :
    ∃ g : ChromaticIndexRegularInstance → ChromaticIndexRegularInstance, PolyRaw g ∧ ∀ i,
      (ChromaticIndexRegular.WellFormed k i → WellFormed k (g i)) ∧
        (WellFormed k (g i) ∧ ChromaticIndexRegularFeasible k (g i) ↔
          ChromaticIndexRegular.WellFormed k i ∧ ChromaticIndexRegularFeasible k i) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  have hC : Fintype.card (Option (ZMod m)) = m + 1 := by simp [ZMod.card]
  have hW : Even (Fintype.card (Cell m)) := by simp [Cell]
  refine ⟨fun i => if isSimple i then replace (CellLt m) (port m) i else (0, [(0, 0)]),
    polyRaw_isSimple.ite (polyRaw_replace _ _) (.const _), fun ⟨n, es⟩ => ?_⟩
  by_cases h : isSimple (n, es) = true
  · obtain ⟨hd, he⟩ := isSimple_iff.mp h
    simp only [h, ite_true]
    exact hC ▸ replace_spec (isGadget_cellLt (by omega)) hW hd he
  · have hw : ¬ ChromaticIndexRegular.WellFormed (m + 1) (n, es) :=
      fun hw => h (isSimple_iff.mpr hw.1)
    simp [h, hw, not_wellFormed_loop]

/-- **SAT reduces to CHROMATIC INDEX of k-regular comparability graphs for every fixed `k ≥ 3`.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Cai and Ellis (1991); Galby, Lima, Paulusma and Ries
(2019). -/
public theorem satDec_polyManyOneRed_chromaticIndexRegularComparability (k : ℕ)
    (_hk : 3 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (chromaticIndexRegularComparabilityDec k) := by
  obtain ⟨f, hf, hs⟩ := ChromaticIndexRegular.satDec_polyManyOneRed_chromaticIndexRegular k _hk
  obtain ⟨g, hg, hi⟩ := exists_polyRaw_comparability k _hk
  have hG : PolyRaw fun x => (bitDecode (f x)).elim (0, [(0, 0)]) g :=
    (PolyRaw.of_bits hf).comp (.of_bits (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)))
            hg _))
  refine ⟨_, hG.isPolyTime.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
    fun x => ?_⟩
  rw [hs, ChromaticIndexRegular.chromaticIndexRegularDec, chromaticIndexRegularComparabilityDec]
  simp only [Function.comp_apply, bitDecode_bitEncode]
  cases bitDecode (α := ChromaticIndexRegularInstance) (f x) with
  | none => simp [not_wellFormed_loop]
  | some i => exact decide_eq_decide.mpr (hi i).2.symm

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegularComparability
