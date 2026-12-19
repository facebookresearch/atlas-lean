/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.GameTheory.GraphColoring
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Excess colors at strict equilibria on crown graphs

The game is `GraphColoring.game` on the crown graph, with its $2k$ vertices numbered by
`crownEquiv`. Each color has a side bit and an index, so the palette has exactly as many labels as
the board has vertices. Efficiency here refers to the number of colors in a proper coloring.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.CrownColoring

open Finset SimpleGraph
open MathlibExt.GameTheory.GraphColoring (game)

/-- **A crown graph with two sides of equal size.**
For a natural number $k$, use a left and a right vertex at each of $k$ indices. Two vertices
are joined exactly when they are on opposite sides and have different indices. The graph
therefore has $2k$ vertices; $k=0$ gives the empty graph.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.22, p. 98, asks for an inefficient coloring
equilibrium. The crown graphs are a construction used here, not specified by the exercise. -/
def crown (k : ℕ) : SimpleGraph (Bool × Fin k) where
  Adj v w := v.1 ≠ w.1 ∧ v.2 ≠ w.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private abbrev V (k : ℕ) := Bool × Fin k

/-- **Numbering the crown's vertices.** For a natural number $k$, the vertex with side bit $b$
and index $i<k$ gets the number $i$ if $b$ is false and $k+i$ if $b$ is true. This identifies the
$2k$ vertices of the crown with `Fin (2 * k)`, the vertex type of `GraphColoring.game`.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Example 4.4.9, p. 89, numbers the players of the graph
coloring game. This numbering of the crown's vertices is chosen here. -/
def crownEquiv (k : ℕ) : Bool × Fin k ≃ Fin (2 * k) :=
  (finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv

-- The payoff of `GraphColoring.game` on the numbered crown, read on `Bool × Fin k`; see
-- `pay_eq` below.
private def pay {k : ℕ} (v : V k) (f : V k → V k) : ℝ := by
  classical exact if ∃ w, (crown k).Adj v w ∧ f w = f v then 0
    else ((univ.filter fun w => f w = f v).card : ℝ)

/-- **Coloring a matched pair alike.**
In the crown graph with $k$ vertices on either side, for any natural $k$, give both vertices
of index $i$ the label $(\mathrm{false},i)$. This is a proper coloring from the full palette
of $2k$ labels: adjacent vertices have different indices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.22, p. 98, asks for an example. This particular
proper coloring is constructed here. -/
def paired (k : ℕ) : (crown k).Coloring (Bool × Fin k) :=
  .mk (fun v => (false, v.2)) fun h he => h.2 (Prod.mk.inj he).2

private lemma paired_apply {k : ℕ} (v : V k) : paired k v = (false, v.2) := rfl

private lemma paired_card (k : ℕ) : (univ.image (paired k)).card = k := by
  have he : univ.image (paired k) = univ.image (fun j : Fin k => (false, j)) := by
    ext c; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨v.2, hv⟩, fun ⟨j, hj⟩ => ⟨(false, j), hj⟩⟩
  rw [he, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]; simp

private lemma paired_pay {k} (v : V k) : pay v (paired k) = 2 := by
  classical
  have h : ¬ ∃ w, (crown k).Adj v w ∧ paired k w = paired k v :=
    fun ⟨_, ha, he⟩ => (paired k).valid ha he.symm
  simp only [pay, ite_eq_right h]
  have he : (univ.filter fun w => paired k w = paired k v) = {(false, v.2), (true, v.2)} := by
    ext ⟨b, j⟩; cases b <;> simp [paired_apply]
  rw [he]; simp

private lemma fresh_pay {k} (f : V k → V k) (v c : V k) (hf : ∀ w, f w ≠ c) :
    pay v (Function.update f v c) = 1 := by
  classical
  let g := Function.update f v c
  have hs (w : V k) : g w = g v ↔ w = v := by
    dsimp [g]; rw [Function.update_self]; by_cases hw : w = v
    · simp [hw]
    · simp [hw, hf]
  have noConflict : ¬ ∃ w, (crown k).Adj v w ∧ g w = g v := by
    rintro ⟨w, ha, he⟩; exact ha.ne ((hs w).mp he).symm
  have single : (univ.filter fun w => g w = g v) = {v} := by ext; simp [hs]
  change pay v g = 1
  simp only [pay, ite_eq_right noConflict, single, card_singleton, Nat.cast_one]

private lemma blocked_pay {k} (f : V k → V k) (v w : V k) (ha : (crown k).Adj v w) :
    pay v (Function.update f v (f w)) = 0 := by
  classical
  apply ite_eq_left
  exact ⟨w, ha, by rw [Function.update_self, Function.update_of_ne ha.ne.symm]⟩

private lemma paired_dev {k : ℕ} (v c : Bool × Fin k) (hc : c ≠ paired k v) :
    pay v (paired k) = 2 ∧
      pay v (Function.update (paired k) v c) = if c.1 then 1 else 0 := by
  refine ⟨paired_pay v, ?_⟩
  obtain ⟨b, j⟩ := c; cases b with
  | true => exact fresh_pay _ _ _ fun _ he => Bool.noConfusion (congrArg Prod.fst he)
  | false =>
    let w : V k := (!v.1, j)
    have ha : (crown k).Adj v w := ⟨(Bool.not_ne_self _).symm, fun hj =>
      hc (Prod.ext rfl (show v.2 = j from hj).symm)⟩
    exact blocked_pay (paired k) v w ha

private lemma paired_nash (k : ℕ) : ∀ v c, pay v (Function.update (paired k) v c) ≤
    pay v (paired k) := by
  intro v c
  by_cases he : c = paired k v
  · simp [he]
  · obtain ⟨h₁, h₂⟩ := paired_dev v c he
    rw [h₁, h₂]; cases c.1 <;> norm_num

/-- **Coloring the two sides differently.**
For a crown with natural side size $k$ and a chosen index $a$ among its $k$ indices, use only
labels $(\mathrm{false},a)$ and $(\mathrm{true},a)$, choosing the label with the vertex's own
side bit. This proper coloring is feasible in the same $2k$-label game as the paired coloring.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.22, p. 98, asks for a comparison with the
chromatic number. This proper two-color profile is constructed here. -/
def sides {k : ℕ} (a : Fin k) : (crown k).Coloring (Bool × Fin k) :=
  .mk (fun v => (v.1, a)) fun h he => h.1 (Prod.mk.inj he).1

private lemma side_card {k} (a : Fin k) : (univ.image (sides a)).card = 2 := by
  have eq : univ.image (sides a) = univ.image (fun b : Bool => (b, a)) := by
    ext c; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨v.1, hv⟩, fun ⟨b, hb⟩ => ⟨(b, a), hb⟩⟩
  rw [eq, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]; simp

private lemma side_pay {k : ℕ} (a : Fin k) (v : V k) : pay v (sides a) = k := by
  classical
  have h : ¬ ∃ w, (crown k).Adj v w ∧ sides a w = sides a v :=
    fun ⟨_, ha, he⟩ => (sides a).valid ha he.symm
  simp only [pay, ite_eq_right h]; congr 1
  change (univ.filter fun w : V k => (w.1, a) = (v.1, a)).card = k
  rw [card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  cases v.1 <;> simp

private lemma side_nash {k : ℕ} (hk : 2 ≤ k) (a : Fin k) :
    ∀ v c, pay v (Function.update (sides a) v c) ≤ pay v (sides a) := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  intro v c
  by_cases hc : c = sides a v
  · simp [hc]
  rw [side_pay]
  by_cases hj : c.2 = a
  · obtain ⟨j, hj'⟩ := exists_ne v.2
    let w : V k := (c.1, j)
    have ha : (crown k).Adj v w := ⟨fun he => hc (Prod.ext he.symm hj), hj'.symm⟩
    have hcol : sides a w = c := Prod.ext rfl hj.symm
    rw [← hcol, blocked_pay _ v w ha]; positivity
  · have hf (w : V k) : sides a w ≠ c := fun he => hj (congrArg Prod.snd he).symm
    rw [fresh_pay _ v c hf]; exact_mod_cast (by omega : 1 ≤ k)

private lemma chi_two {k : ℕ} (hk : 2 ≤ k) : (crown k).chromaticNumber = 2 := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  have adj : (crown k).Adj (false, a) (true, b) :=
    ⟨Bool.false_ne_true, fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)⟩
  let C : (crown k).Coloring Bool := .mk Prod.fst fun h => h.1
  exact le_antisymm (by simpa using C.colorable.chromaticNumber_le)
    (two_le_chromaticNumber_of_adj adj)

-- `GraphColoring.game` on the numbered crown, with a profile read through `crownEquiv`, has the
-- payoffs `pay`.
private lemma pay_eq {k : ℕ} (f : V k → V k) (v : V k) :
    (game ((crown k).map (crownEquiv k))).payoff (crownEquiv k v)
      (crownEquiv k ∘ f ∘ (crownEquiv k).symm) = pay v f := by
  classical
  let e := crownEquiv k
  let I := Iso.map e (crown k)
  have hadj : (∀ w, ((crown k).map e).Adj (e v) w →
      (e ∘ f ∘ e.symm) (e v) ≠ (e ∘ f ∘ e.symm) w) ↔ ¬ ∃ w, (crown k).Adj v w ∧ f w = f v := by
    constructor
    · rintro h ⟨w, hw, hfw⟩
      exact h (e w) (I.map_adj_iff.mpr hw) (by simp [hfw])
    · rintro h w hw hfw
      obtain ⟨w, rfl⟩ := e.surjective w
      exact h ⟨w, I.map_adj_iff.mp hw, by simpa using hfw.symm⟩
  have hcard : (univ.filter fun w => (e ∘ f ∘ e.symm) w = (e ∘ f ∘ e.symm) (e v)).card =
      (univ.filter fun w => f w = f v).card := by
    refine card_bij (fun w _ => e.symm w) ?_ ?_ ?_
    · intro w hw; simpa using hw
    · intro a _ b _ h; exact e.symm.injective h
    · intro w hw; exact ⟨e w, by simpa using hw, by simp⟩
  dsimp only [GraphColoring.game, pay]
  split_ifs with h1 h2 h2
  · exact absurd h2 (hadj.mp h1)
  · exact congrArg _ hcard
  · rfl
  · exact absurd (hadj.mpr h2) h1

private lemma update_eq {k : ℕ} (f : V k → V k) (v c : V k) :
    Function.update (crownEquiv k ∘ f ∘ (crownEquiv k).symm) (crownEquiv k v) (crownEquiv k c) =
      crownEquiv k ∘ Function.update f v c ∘ (crownEquiv k).symm := by
  funext x
  obtain ⟨x, rfl⟩ := (crownEquiv k).surjective x
  by_cases hx : x = v
  · subst hx; simp
  · simp [Function.update_of_ne hx, Function.update_of_ne ((crownEquiv k).injective.ne hx)]

private lemma isNash_iff {k : ℕ} (f : V k → V k) :
    (game ((crown k).map (crownEquiv k))).IsNash (crownEquiv k ∘ f ∘ (crownEquiv k).symm) ↔
      ∀ v c, pay v (Function.update f v c) ≤ pay v f := by
  rw [StrategicGame.isNash_iff_update_le]
  constructor
  · intro h v c
    have := h (crownEquiv k v) (crownEquiv k c)
    rwa [update_eq, pay_eq, pay_eq] at this
  · intro h i t
    obtain ⟨v, rfl⟩ := (crownEquiv k).surjective i
    obtain ⟨c, rfl⟩ := (crownEquiv k).surjective t
    rw [update_eq, pay_eq, pay_eq]
    exact h v c

private lemma card_image_eq {k : ℕ} (f : V k → V k) :
    (univ.image (crownEquiv k ∘ f ∘ (crownEquiv k).symm)).card = (univ.image f).card := by
  rw [← image_image, card_image_of_injective _ (crownEquiv k).injective, ← image_image,
    image_univ_equiv]

private lemma chi_map (k : ℕ) :
    ((crown k).map (crownEquiv k)).chromaticNumber = (crown k).chromaticNumber :=
  le_antisymm
    (chromaticNumber_mono_of_hom (Iso.map (crownEquiv k) (crown k)).symm.toEmbedding.toHom)
    (chromaticNumber_mono_of_hom (Iso.map (crownEquiv k) (crown k)).toEmbedding.toHom)

/-- **Every genuine deviation from the paired coloring is strictly worse.**
In `GraphColoring.game` on the crown with natural side size $k$, numbered by `crownEquiv`, fix a
vertex $v$ and a label different from its paired color. Under the index coloring each vertex earns
two. Changing just $v$'s color to a label
not used by the pairing pays one; changing to a different used label pays zero. In particular
no deviation by one vertex can gain, even with all $2k$ colors available.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.22, p. 98, asks for an inefficient equilibrium
in the game of Example 4.4.9. The strict deviation calculation is proved here. -/
theorem paired_deviation {k : ℕ} (v c : Bool × Fin k) (hc : c ≠ paired k v) :
    let e := crownEquiv k
    let s := e ∘ paired k ∘ e.symm
    (game ((crown k).map e)).payoff (e v) s = 2 ∧
      (game ((crown k).map e)).payoff (e v) (Function.update s (e v) (e c)) =
        if c.1 then 1 else 0 := by
  intro e s
  rw [update_eq, pay_eq, pay_eq]
  exact paired_dev v c hc

/-- **Equilibrium color counts are unbounded even at chromatic number two.**
For every integer $k\ge2$, the crown on $2k$ vertices has chromatic number two. Coloring by
side uses exactly two colors, minimizes this count and is itself a pure equilibrium. Coloring
by index is a pure Nash equilibrium using exactly $k$ of the same $2k$ labels.
Thus for $k\ge3$ it uses more colors than necessary. The game is `GraphColoring.game` on the
crown with its vertices numbered by `crownEquiv`, and each coloring is read through that
numbering; payoffs use full color-class sizes at conflict-free vertices, zero otherwise.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.22, p. 98, asks for one example for the game
in Example 4.4.9, p. 89. The entire family and its exact counts are proved here. -/
theorem crown_color_counts {k : ℕ} (hk : 2 ≤ k) :
    let e := crownEquiv k
    ((crown k).map e).chromaticNumber = 2 ∧
    (∃ a : Fin k, (univ.image (e ∘ sides a ∘ e.symm)).card = 2 ∧
      (game ((crown k).map e)).IsNash (e ∘ sides a ∘ e.symm)) ∧
    (game ((crown k).map e)).IsNash (e ∘ paired k ∘ e.symm) ∧
    (univ.image (e ∘ paired k ∘ e.symm)).card = k := by
  intro e
  refine ⟨(chi_map k).trans (chi_two hk), ⟨⟨0, by omega⟩, ?_, ?_⟩, ?_, ?_⟩
  · rw [card_image_eq]; exact side_card _
  · exact (isNash_iff _).mpr (side_nash hk _)
  · exact (isNash_iff _).mpr (paired_nash k)
  · rw [card_image_eq]; exact paired_card k

/-- **No constant factor bounds equilibrium color use on bipartite graphs.**
Given any nonnegative integer $m$, some finite crown graph with chromatic number two has a
proper pure Nash coloring using strictly more than $m$ times its chromatic number of colors.
The game is `GraphColoring.game` on the crown numbered by `crownEquiv`, so the palette has one
label per vertex. A vertex gets zero in a conflict, and otherwise gets one point per vertex of its
color, itself included.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.22, p. 98, asks for a single inefficient
example. The unbounded-factor strengthening for the displayed payoff on p. 89 is proved here. -/
theorem unbounded_color_factor (m : ℕ) : ∃ k : ℕ,
    ((crown k).map (crownEquiv k)).chromaticNumber = 2 ∧
    (game ((crown k).map (crownEquiv k))).IsNash
      (crownEquiv k ∘ paired k ∘ (crownEquiv k).symm) ∧
    m * ((crown k).map (crownEquiv k)).chromaticNumber.toNat <
      (univ.image (crownEquiv k ∘ paired k ∘ (crownEquiv k).symm)).card := by
  let k := 2 * m + 3
  obtain ⟨hc, _, hn, hp⟩ := crown_color_counts (k := k) (by dsimp [k]; omega)
  refine ⟨k, hc, hn, ?_⟩
  rw [hc, hp]; change m * 2 < 2 * m + 3; omega

end MathlibExt.GameTheory.CrownColoring
