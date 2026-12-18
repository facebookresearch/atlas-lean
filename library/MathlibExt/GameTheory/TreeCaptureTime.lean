/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.TreeMetric

/-!
# One-cop capture time on a finite tree

The two tokens are visible. The first token chooses its initial vertex before the second.
Initial placement does not consume a round. We use the original cop-first turn order of §1.
-/

@[expose] public section

namespace MathlibExt.GameTheory.TreeCapture

open SimpleGraph Finset

variable {V : Type*} (G : SimpleGraph V)

/-- **Capture within a round budget.**
On a simple undirected graph, let $c,r$ be the cop and robber vertices, and $t$ a nonnegative
integer budget. Coincident tokens are captured immediately, even with no rounds left. In a
new round the cop stays or moves along one edge, seeing the current robber vertex. Unless
that move captures, the robber then stays or moves along one edge. A winning cop choice must
succeed against every such reply, including a reply onto the cop.

Source: Abbas Mehrabian, [*The capture time of grids*](https://arxiv.org/pdf/1008.4424v2),
arXiv:1008.4424v2, 31 October 2010, §1, initial placement and the cop-first rules. -/
def Within : ℕ → V → V → Prop
  | 0, c, r => c = r
  | t + 1, c, r => c = r ∨ ∃ c', (c' = c ∨ G.Adj c c') ∧
      (c' = r ∨ ∀ r', (r' = r ∨ G.Adj r r') → Within t c' r')

private lemma caught (t : ℕ) (c : V) : Within G t c c := by cases t <;> simp [Within]

private lemma step_le {a b : V} (h : b = a ∨ G.Adj a b) : G.dist a b ≤ 1 := by
  rcases h with rfl | h
  · simp
  · exact (dist_eq_one_iff_adj.mpr h).le

-- A stationary second token makes the initial separation a lower bound on the number of rounds.
private lemma dist_le_of_within {G : SimpleGraph V} (hc : G.Connected) {t c r}
    (h : Within G t c r) : G.dist c r ≤ t := by
  induction t generalizing c r with
  | zero => change c = r at h; simp [h]
  | succ t ih =>
    rcases h with rfl | ⟨u, hu, hcap | hgo⟩
    · simp
    · subst r; have := step_le G hu; omega
    · have hrem := ih (hgo r (.inl rfl))
      have htri : G.dist c r ≤ G.dist c u + G.dist u r := hc.dist_triangle
      have := step_le G hu; omega

-- Reuse the four-point inequality on main, with unit edge weights. Relabeling with `Fin`
-- realizes a tree metric for a finite vertex type in any universe.
private lemma four {G : SimpleGraph V} [Finite V] (T : G.IsTree) (a b c d : V) :
    G.dist a c + G.dist b d ≤ max (G.dist a b + G.dist c d) (G.dist a d + G.dist b c) := by
  classical
  let _ := Fintype.ofFinite V
  let e := Fintype.equivFin V
  let H := G.map e
  let f : G ≃g H := Iso.map e G
  have ht := f.isTree_iff.mp T
  have hm : MathlibExt.Biology.Phylogenetics.Buneman.IsTreeMetric
      (fun x y => (G.dist x y : ℝ)) := by
    refine ⟨Fin (Fintype.card V), inferInstance, H, ht, fun _ => 1, f, fun _ _ => zero_lt_one, ?_⟩
    intro x y w hw
    obtain ⟨p, hpath, hp⟩ := ht.connected.exists_path_of_dist (f x) (f y)
    have ep : w = p := (ht.existsUnique_path _ _).unique hw hpath
    simp only [ep, List.map_const', List.sum_replicate, Walk.length_edges, nsmul_eq_mul, mul_one,
      hp, f.dist_eq]
  rw [dist_comm (u := b) (v := c)]
  exact_mod_cast hm.fourPointCondition a c b d

private lemma advance {G : SimpleGraph V} (hc : G.Connected) {c r : V} (hne : c ≠ r) :
    ∃ u, G.Adj c u ∧ G.dist c r = G.dist u r + 1 := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist c r
  cases p with
  | nil => exact (hne rfl).elim
  | @cons c u r h p =>
    refine ⟨u, h, ?_⟩
    have htri : G.dist c r ≤ G.dist c u + G.dist u r := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr h] at htri
    have := dist_le p; simp only [Walk.length_cons] at hp; omega

-- A cop on the geodesic from the root to the robber advances one level along it. A single
-- reply cannot break this separation unless it lands on the cop, which is already capture.
private lemma sweep {G : SimpleGraph V} [Finite V] (T : G.IsTree) (o : V) (t : ℕ) (c r : V)
    (hpath : G.dist o r = G.dist o c + G.dist c r)
    (hbound : ∀ z, G.dist o z ≤ G.dist o c + t) : Within G t c r := by
  induction t generalizing c r with
  | zero =>
    exact T.connected.dist_eq_zero_iff.mp (by have := hbound r; omega)
  | succ t ih =>
    by_cases h : c = r
    · exact .inl h
    obtain ⟨u, hu, hcr⟩ := advance T.connected h
    have h₁ : G.dist o r ≤ G.dist o u + G.dist u r := T.connected.dist_triangle
    have h₂ : G.dist o u ≤ G.dist o c + G.dist c u := T.connected.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hu] at h₂
    have depth : G.dist o u = G.dist o c + 1 := by omega
    refine .inr ⟨u, .inr hu, ?_⟩
    by_cases hur : u = r
    · exact .inl hur
    right; intro s hs
    by_cases hus : u = s
    · subst s; exact caught G t u
    apply ih u s _ (fun z => by have := hbound z; omega)
    have hfour := four T o u r s
    have hd := step_le G hs
    have hpos₁ := T.connected.pos_dist_of_ne hur
    have hpos₂ := T.connected.pos_dist_of_ne hus
    have htri : G.dist o s ≤ G.dist o u + G.dist u s := T.connected.dist_triangle
    omega

/-- **Exact deadline from a fixed opening vertex.**
On a finite undirected tree, fix a first-token opening vertex $c$ and a natural round budget
$t$. After seeing $c$, the second token may choose any vertex. The cop can force capture by
$t$ for every choice exactly when every vertex is within graph distance $t$ of $c$. Thus the
least deadline from $c$ is its eccentricity, the maximum of those distances. Both players
may stay put and initial coincidence costs zero rounds.

Source: Abbas Mehrabian, [*The capture time of grids*](https://arxiv.org/pdf/1008.4424v2),
arXiv:1008.4424v2, 31 October 2010, §2, Theorem 1; fixed-opening refinement proved here. -/
theorem fixed_start_iff {G : SimpleGraph V} [Finite V] (T : G.IsTree) (c : V) (t : ℕ) :
    (∀ r, Within G t c r) ↔ ∀ v, G.dist c v ≤ t := by
  refine ⟨fun h v => dist_le_of_within T.connected (h v), fun h r => ?_⟩
  apply sweep T c t c r <;> simp [h]

/-- **Least worst-case capture time at a vertex.**
For a finite undirected tree and a fixed cop opening $c$, the eccentricity of $c$ is the
least natural number of rounds that guarantees capture against all robber openings and moves.
Eccentricity is the maximum graph distance from $c$; it is finite since the tree is connected.
Initial placement is round zero and each later round starts with a cop move.

Source: Abbas Mehrabian, [*The capture time of grids*](https://arxiv.org/pdf/1008.4424v2),
arXiv:1008.4424v2, 31 October 2010, §2, proof of Theorem 1; fixed-vertex version proved here. -/
theorem isLeast_eccentricity {G : SimpleGraph V} [Finite V] (T : G.IsTree) (c : V) :
    IsLeast {t : ℕ | ∀ r, Within G t c r} (G.eccent c).toNat := by
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite c
  have hn : G.eccent c ≠ ⊤ := hv ▸ edist_ne_top_iff_reachable.mpr (T.connected c v)
  refine ⟨(fixed_start_iff T c _).mpr (fun r => ENat.toNat_le_toNat edist_le_eccent hn), ?_⟩
  intro t ht
  rw [← hv]
  exact (fixed_start_iff T c t).mp ht v

private lemma midpoint {G : SimpleGraph V} [Finite V] (T : G.IsTree) (hD : 0 < G.diam) :
    ∃ c, ∀ v, G.dist c v ≤ (G.diam + 1) / 2 := by
  have := T.connected.nonempty
  obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := T.connected.exists_walk_length_eq_dist a b
  let i := G.diam / 2
  let c := p.getVert i
  have hleft : G.dist a c ≤ i := (dist_le (p.take i)).trans (by simp [Walk.take_length])
  have hright : G.dist c b ≤ G.diam - i := by
    simpa [Walk.drop_length, hp, hab, c] using dist_le (p.drop i)
  refine ⟨c, fun v => ?_⟩
  have f := four T a c b v
  have htop := G.ediam_ne_top_of_diam_ne_zero hD.ne'
  have hbnd : G.dist b v ≤ G.diam := G.dist_le_diam htop
  have habnd : G.dist a v ≤ G.diam := G.dist_le_diam htop
  dsimp [i] at hleft hright
  omega

/-- **Optimal one-cop capture time on a tree.**
Let $G$ be a finite undirected tree of positive diameter $D$, measured in edges. For a
nonnegative integer $t$, one cop can choose an opening before the robber is placed and force
capture by round $t$ against every legal play exactly when $\lceil D/2\rceil\le t$. Round
zero consists only of placement; in each later round the cop moves first, and each token may
stay or move to an adjacent vertex. Capture is immediate when the tokens coincide.

Source: Abbas Mehrabian, [*The capture time of grids*](https://arxiv.org/pdf/1008.4424v2),
arXiv:1008.4424v2, 31 October 2010, §2, Theorem 1, one cop on a tree, not the grid result. -/
theorem capture_time_iff {G : SimpleGraph V} [Finite V] (T : G.IsTree) (hD : 0 < G.diam) (t : ℕ) :
    (∃ c, ∀ r, Within G t c r) ↔ (G.diam + 1) / 2 ≤ t := by
  have := T.connected.nonempty
  constructor
  · rintro ⟨c, hc⟩
    have hall := (fixed_start_iff T c t).mp hc
    obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
    have htri : G.dist a b ≤ G.dist a c + G.dist c b := T.connected.dist_triangle
    rw [dist_comm (u := a) (v := c)] at htri
    have := hall a; have := hall b; omega
  · obtain ⟨c, hc⟩ := midpoint T hD
    exact fun ht => ⟨c, (fixed_start_iff T c t).mpr fun v => (hc v).trans ht⟩

end MathlibExt.GameTheory.TreeCapture
