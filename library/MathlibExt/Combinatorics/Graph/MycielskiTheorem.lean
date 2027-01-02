/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace MetaMathlibExt

open scoped SimpleGraph

/-- The Mycielskian of the simple graph `G`: `some (v, false)` is a copy of the vertex `v`,
`some (v, true)` is its shadow and `none` is the apex. Two non-apex vertices over `v` and `u` are
adjacent exactly when `v` and `u` are adjacent in `G` and the two are not both shadows, and the apex
is adjacent exactly to the shadows. -/
private def myGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option (V × Bool)) where
  Adj
    | some (v, i), some (u, j) => G.Adj v u ∧ ¬(i = true ∧ j = true)
    | some (_, i), none | none, some (_, i) => i = true
    | none, none => False
  symm := ⟨by rintro (_ | ⟨v, i⟩) (_ | ⟨u, j⟩) <;> simp +contextual [G.adj_comm, and_comm]⟩
  loopless := ⟨by rintro (_ | ⟨v, i⟩) <;> simp⟩

private theorem myColorable_up {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (c : G.Coloring (Fin m)) : (myGraph G).Colorable (m + 1) := by
  refine ⟨.mk (fun | some (v, _) => (c v).castSucc | none => Fin.last m) ?_⟩
  rintro (_ | ⟨v, i⟩) (_ | ⟨u, j⟩) h
  · exact h.elim
  · exact (Fin.castSucc_ne_last _).symm
  · exact Fin.castSucc_ne_last _
  · exact mt Fin.castSucc_inj.mp (c.valid h.1)

private theorem myColorable_down {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (d : (myGraph G).Coloring (Fin (k + 1))) : G.Colorable k := by
  let r (v : V) := if d (some (v, false)) = d none then d (some (v, true)) else d (some (v, false))
  have hr (v : V) : r v ≠ d none := by
    dsimp only [r]
    split_ifs with h
    · exact d.valid (by simp [myGraph])
    · exact h
  refine ⟨.mk (fun v => (finSuccAboveEquiv (d none)).symm ⟨r v, hr v⟩) fun {u v} huv => ?_⟩
  rw [Ne, Equiv.apply_eq_iff_eq, Subtype.mk.injEq]
  dsimp only [r]
  split_ifs with hu hv
  · exact (d.valid (v := some (u, false)) (w := some (v, false)) (by simp [myGraph, huv])
      (hu.trans hv.symm)).elim
  all_goals exact d.valid (by simp [myGraph, huv])

private theorem myCliqueFree {V : Type*} (G : SimpleGraph V)
    (hG : G.CliqueFree 3) : (myGraph G).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs
  rcases a with _ | ⟨a, i⟩ <;> rcases b with _ | ⟨b, j⟩ <;> rcases c with _ | ⟨c, k⟩
  on_goal 8 => exact hG {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab.1, hac.1, hbc.1⟩)
  all_goals simp_all [myGraph]

/-- If the chromatic number of the simple graph `G` is finite, the chromatic number of the
Mycielskian of `G` is one larger. -/
private theorem myChromaticNumber {V : Type*} (G : SimpleGraph V) (hG : G.chromaticNumber ≠ ⊤) :
    (myGraph G).chromaticNumber = G.chromaticNumber + 1 := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hG
  obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hn.ge
  rw [← hn, ← Nat.cast_add_one]
  refine le_antisymm (myColorable_up G c).chromaticNumber_le
    (SimpleGraph.le_chromaticNumber_iff_colorable.mpr ?_)
  rintro (_ | m) ⟨d⟩
  · exact (d none).elim0
  · exact Nat.succ_le_succ (Nat.cast_le.mp (hn.trans_le (myColorable_down G d).chromaticNumber_le))

private theorem myStepU.{u_1, u_2} {V : Type u_1} [Fintype V] (G : SimpleGraph V) :
    ∃ (W : Type u_2) (_ : Fintype W) (H : SimpleGraph W),
      G ⊑ H ∧
        Fintype.card V < Fintype.card W ∧
          (G.CliqueFree 3 → H.CliqueFree 3) ∧
          (G.chromaticNumber ≠ ⊤ → H.chromaticNumber = G.chromaticNumber + 1) := by
  have hcopy : G ⊑ myGraph G :=
    ⟨⟨fun v => some (v, false), by simp [myGraph]⟩, fun v u h => by simpa using h⟩
  let f := SimpleGraph.Iso.map ((Fintype.equivFin _).trans Equiv.ulift.{u_2}.symm) (myGraph G)
  refine ⟨_, inferInstance, _, hcopy.trans f.isContained, ?_,
    fun hG => (myCliqueFree G hG).comap f.isContained',
    fun hG => (SimpleGraph.chromaticNumber_congr f).symm.trans (myChromaticNumber G hG)⟩
  simp only [Fintype.card_ulift, Fintype.card_fin, Fintype.card_option, Fintype.card_prod,
    Fintype.card_bool]
  omega

private theorem myKey.{u} (n : ℕ) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W),
      H.CliqueFree 3 ∧ H.chromaticNumber = ↑n := by
  induction n with
  | zero => exact ⟨PEmpty, inferInstance, ⊥, SimpleGraph.cliqueFree_of_card_lt (by simp), by simp⟩
  | succ n ih =>
    obtain ⟨V, _, G, hfree, hchi⟩ := ih
    obtain ⟨W, hW, H, _, _, hfreeH, hchiH⟩ := myStepU G
    exact ⟨W, hW, H, hfreeH hfree, by simp [hchiH, hchi]⟩

/-- **Mycielski's theorem.** Write $\chi(G)$ for the chromatic number of a simple graph $G$. For
every simple graph $G$ on a finite vertex set there is a simple graph $H$ on a finite vertex set
with strictly more vertices than $G$ that contains a subgraph isomorphic to $G$, such that $H$ is
triangle-free whenever $G$ is, and such that $\chi(H) = \chi(G) + 1$ whenever $\chi(G)$ is
finite. Moreover, for every natural number $k$ there is a triangle-free simple graph $H$ on a
finite vertex set with $\chi(H) \ge k$.

The explicit Mycielski construction is abstracted here to the existence of such a graph $H$.

Proves `Wanted` entry `mycielski_theorem`.

Source: J. Mycielski, "Sur le coloriage des graphes" (1955),
https://doi.org/10.4064/cm-3-2-161-162 (statement ID `mycielski-theorem-s1`).
-/
theorem mycielski_theorem :
    (∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
      ∃ (W : Type*) (_ : Fintype W) (H : SimpleGraph W),
        G ⊑ H ∧
          Fintype.card V < Fintype.card W ∧
              (G.CliqueFree 3 → H.CliqueFree 3) ∧
                (G.chromaticNumber ≠ ⊤ → H.chromaticNumber = G.chromaticNumber + 1)) ∧
    ∀ (k : ℕ), ∃ (W : Type*) (_ : Fintype W) (H : SimpleGraph W),
      H.CliqueFree 3 ∧ (↑k ≤ H.chromaticNumber) := by
  constructor
  · intro V hV G
    exact myStepU G
  · intro k
    obtain ⟨W, hW, H, hfree, hchi⟩ := myKey k
    exact ⟨W, hW, H, hfree, hchi.ge⟩

end MetaMathlibExt
