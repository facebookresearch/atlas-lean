/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Lights Out on a finite simple graph

Pressing a vertex adds one to its lamp and to all adjacent lamps, modulo two. Orthogonality
to the quiet press patterns is a complete reachability test. The all-on pattern is always
reachable from all-off, even when not every target is reachable.
-/

@[expose] public section

open Matrix

namespace Matrix.IsSymm

variable {ι K : Type*} [Fintype ι] [Field K]

private theorem dual_as_dot [DecidableEq ι] (φ : Module.Dual K (ι → K)) (x : ι → K) :
    φ x = (fun i => φ (Pi.single i 1)) ⬝ᵥ x := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc φ (Pi.single i (x i)) = φ (x i • Pi.single i 1) := by rw [← Pi.single_smul]; simp
       _ = _ := by simp [mul_comm]

/-- **Image of a symmetric matrix by orthogonality.** For a symmetric matrix $A$ over a
field, $b$ belongs to the column space of $A$ exactly when $b$ has zero dot product with
every vector killed by $A$. The finite coordinate set need not be nonempty.

Source: Minevich, [§2, pp. 1–2](https://arxiv.org/pdf/1206.2973v1#page=2), uses the
null-space/column-space identity over the binary field; the field version is proved here. -/
theorem exists_mulVec_iff_orthogonal_ker {A : Matrix ι ι K} (hA : A.IsSymm) (b : ι → K) :
    (∃ p, A *ᵥ p = b) ↔ ∀ q, A *ᵥ q = 0 → q ⬝ᵥ b = 0 := by
  classical
  constructor
  · rintro ⟨p, rfl⟩ q hq
    rw [hA.dotProduct_mulVec_comm, hq, dotProduct_zero]
  · intro hb
    change b ∈ LinearMap.range A.mulVecLin
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    let q := fun i => φ (Pi.single i 1)
    have hq : A *ᵥ q = 0 := by
      apply dotProduct_eq_zero
      intro x
      rw [dotProduct_comm, hA.dotProduct_mulVec_comm]
      exact (dual_as_dot φ _).symm.trans ((Submodule.mem_dualAnnihilator φ).mp hφ _ ⟨x, rfl⟩)
    exact (dual_as_dot φ b).trans (hb q hq)

private theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a

/-- **The diagonal of a symmetric binary matrix lies in its image.** Some binary vector
of coefficients selects columns whose sum is the diagonal vector, without any hypothesis
on rank or diagonal entries.

Source: Igor Minevich, [§2, Theorem, pp. 1–2](https://arxiv.org/pdf/1206.2973v1#page=1). -/
theorem exists_mulVec_eq_diag_zmod_two {A : Matrix ι ι (ZMod 2)} (hA : A.IsSymm) :
    ∃ p, A *ᵥ p = A.diag := by
  classical
  apply (hA.exists_mulVec_iff_orthogonal_ker _).mpr
  intro q hq
  have quadratic (x : ι → ZMod 2) : x ⬝ᵥ A *ᵥ x = x ⬝ᵥ A.diag := by
    rw [← Finset.univ_sum_single x]
    apply Finset.sum_induction _ (fun v => v ⬝ᵥ A *ᵥ v = v ⬝ᵥ A.diag)
    · intro u v hu hv
      simp only [mulVec_add, add_dotProduct, dotProduct_add, hu, hv]
      rw [hA.dotProduct_mulVec_comm (x := v) (y := u)]
      rw [show ∀ a b c : ZMod 2, a + b + (b + c) = a + c by decide]
    · simp
    · intro i _
      rcases bit_cases (x i) with z | o
      · simp [z]
      · simp [o, single_dotProduct, Matrix.diag, Matrix.col]
  simpa [hq] using (quadratic q).symm

end Matrix.IsSymm

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]

/-- **Closed-neighborhood press matrix.** Over the binary field this is the adjacency
matrix plus the identity: its column at $v$ records the lamps toggled by pressing $v$.

Source: Minevich, [§3, Corollary and proof, pp. 2–3](https://arxiv.org/pdf/1206.2973v1#page=2),
with every vertex affecting itself. -/
def lightsMatrix : Matrix V V (ZMod 2) := 1 + G.adjMatrix (ZMod 2)

/-- **Press one vertex in Lights Out.** Add one at the vertex and its neighbors, and
leave all other lamps alone. A press is allowed regardless of the current lamp state.

Source: Minevich, [§1, p. 1](https://arxiv.org/pdf/1206.2973v1#page=1), for the toggle rule. -/
def pressLight (s : V → ZMod 2) (v : V) : V → ZMod 2 :=
  fun w => s w + if w = v ∨ G.Adj w v then 1 else 0

private theorem pressLight_eq_col (s : V → ZMod 2) (v : V) :
    G.pressLight s v = s + G.lightsMatrix.col v := by
  funext w
  change s w + _ = s w + ((1 : Matrix V V (ZMod 2)) w v + G.adjMatrix (ZMod 2) w v)
  rw [Matrix.one_apply, adjMatrix_apply]
  by_cases hv : w = v
  · subst w; simp
  · by_cases he : G.Adj w v <;> simp [hv, he]

/-- **Lights Out reachability as actual play.** A position can reach another if a finite
sequence of vertex presses, executed in order, takes the first to the second. Repeated
presses are allowed, and the empty sequence leaves the position unchanged.

Source: Minevich, [§§1, 3, pp. 1–3](https://arxiv.org/pdf/1206.2973v1#page=2), for play by
vertex clicks. The sequence formulation here also permits repeated clicks. -/
def LightsReachable (s t : V → ZMod 2) : Prop := ∃ l : List V, l.foldl G.pressLight s = t

/-- **A finite sequence of presses adds the press matrix applied to the sum of the unit vectors of
the pressed vertices.** On a finite simple graph, for lamps $s$ and a list of vertices pressed in
order, the lamps become $s + (I + A) \sum_v e_v$ over the binary field, where the sum is over the
list with repetitions, $e_v$ is the unit vector of $v$ and $A$ is the adjacency matrix.

Source: derived here. -/
theorem fold_press [Fintype V] (l : List V) (s : V → ZMod 2) :
    l.foldl G.pressLight s = s + G.lightsMatrix *ᵥ (l.map (fun v => Pi.single v 1)).sum := by
  induction l generalizing s with
  | nil => simp
  | cons v l ih => simp [ih, pressLight_eq_col, mulVec_add, add_assoc]

private theorem bit_sum_list [Finite V] (x : V → ZMod 2) :
    ∃ l : List V, l.Nodup ∧ (l.map (fun i => Pi.single i 1)).sum = x := by
  classical
  let _ := Fintype.ofFinite V
  let S := Finset.univ.filter (fun i => x i = 1)
  refine ⟨S.toList, S.nodup_toList, ?_⟩
  rw [← List.sum_toFinset _ S.nodup_toList, Finset.toList_toFinset, Finset.sum_filter]
  rw [← Finset.univ_sum_single x]
  apply Finset.sum_congr rfl
  intro i _
  rcases Matrix.IsSymm.bit_cases (x i) with z | o <;> simp [*]

/-- **Press sequences and binary matrix solutions agree.** On a finite simple graph a
sequence reaches $t$ from $s$ precisely when a binary press vector has matrix image $t-s$.

Source: Minevich, [§3, proof of the Corollary, pp. 2–3](https://arxiv.org/pdf/1206.2973v1#page=2),
for addition of press columns. -/
theorem lightsReachable_iff_exists_mulVec [Fintype V] (s t : V → ZMod 2) :
    G.LightsReachable s t ↔ ∃ p, G.lightsMatrix *ᵥ p = t - s := by
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨_, by rw [fold_press, add_sub_cancel_left]⟩
  · rintro ⟨p, hp⟩
    obtain ⟨l, _, hl⟩ := bit_sum_list p
    exact ⟨l, by rw [fold_press, hl, hp, add_sub_cancel]⟩

/-- **A reachable position has a play with no repeated press.** From any starting position
on a finite simple graph, every reachable position can be obtained by pressing each vertex
at most once.

Source: Minevich, [§3, pp. 2–3](https://arxiv.org/pdf/1206.2973v1#page=2), for the subset
of presses represented by a binary solution. -/
theorem lightsReachable_iff_nodup [Finite V] (s t : V → ZMod 2) :
    G.LightsReachable s t ↔ ∃ l : List V, l.Nodup ∧ l.foldl G.pressLight s = t := by
  let _ := Fintype.ofFinite V
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (G.lightsReachable_iff_exists_mulVec s t).mp h
    obtain ⟨l, nd, hl⟩ := bit_sum_list p
    exact ⟨l, nd, by rw [fold_press, hl, hp, add_sub_cancel]⟩
  · rintro ⟨l, _, hl⟩; exact ⟨l, hl⟩

/-- **Quiet press patterns are complete parity invariants.** On a finite simple graph, a target is
reachable if and only if its difference from the starting position has zero binary dot
product with every pattern of presses that changes no lamp.

Source: Minevich, [§2 and §3, pp. 2–3](https://arxiv.org/pdf/1206.2973v1#page=2), for the
symmetric null-space/column-space identity and the press matrix interpretation. -/
theorem lightsReachable_iff_quiet [Fintype V] (s t : V → ZMod 2) :
    G.LightsReachable s t ↔ ∀ q, G.lightsMatrix *ᵥ q = 0 → q ⬝ᵥ (t - s) = 0 := by
  have hs : G.lightsMatrix.IsSymm := isSymm_one.add G.isSymm_adjMatrix
  exact (G.lightsReachable_iff_exists_mulVec s t).trans (hs.exists_mulVec_iff_orthogonal_ker _)

private def bits (S : Finset V) : V → ZMod 2 := fun v => if v ∈ S then 1 else 0

omit [DecidableEq V] in
private theorem even_sum_iff (S : Finset V) (p : V → Prop) [DecidablePred p] :
    (∑ v ∈ S, (if p v then 1 else 0 : ZMod 2)) = 0 ↔ Even (S.filter p).card := by
  rw [Finset.sum_boole, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private theorem quiet_bits [Fintype V] (S : Finset V) :
    G.lightsMatrix *ᵥ bits S = 0 ↔ ∀ v, Even (S.filter (fun w => v = w ∨ G.Adj v w)).card := by
  rw [funext_iff]; apply forall_congr'; intro v
  rw [← even_sum_iff]
  change (∑ w, G.lightsMatrix v w * bits S w) = 0 ↔ _
  have sub : Finset.univ.filter (fun w => w ∈ S) = S := by ext; simp
  conv_rhs => rw [← sub, Finset.sum_filter]
  apply Eq.congr_left
  apply Finset.sum_congr rfl
  intro w _
  by_cases mem : w ∈ S <;> by_cases eq : v = w <;> by_cases adj : G.Adj v w <;>
    simp_all [lightsMatrix, adjMatrix_apply, bits]

private theorem bits_orthogonal (S : Finset V) [Fintype V] (s t : V → ZMod 2) :
    bits S ⬝ᵥ (t - s) = 0 ↔ Even (S.filter (fun v => s v ≠ t v)).card := by
  rw [← even_sum_iff]
  have sub : Finset.univ.filter (fun w => w ∈ S) = S := by ext; simp
  conv_rhs => rw [← sub, Finset.sum_filter]
  apply Eq.congr_left
  apply Finset.sum_congr rfl
  intro v _
  have bit : ∀ a b : ZMod 2, b - a = if a ≠ b then 1 else 0 := by decide
  by_cases hv : v ∈ S <;> simp [bits, hv, bit]

/-- **A graph-only test for Lights Out reachability.** On a finite simple graph, compare the
two positions on each set $S$ meeting every closed neighborhood in an even number of vertices.
The target is reachable exactly when the positions disagree at an even number of vertices in
every such $S$.

Source: Minevich, [§§2–3, pp. 2–3](https://arxiv.org/pdf/1206.2973v1#page=2), for the binary
matrix argument; the even-intersection formulation for two positions is derived here. -/
theorem lightsReachable_iff_even_intersections [Finite V] (s t : V → ZMod 2) :
    G.LightsReachable s t ↔ ∀ S : Finset V,
      (∀ v, Even (S.filter (fun w => v = w ∨ G.Adj v w)).card) →
        Even (S.filter (fun v => s v ≠ t v)).card := by
  let _ := Fintype.ofFinite V
  rw [G.lightsReachable_iff_quiet]
  constructor
  · intro h S hs
    exact (bits_orthogonal S s t).mp (h _ ((G.quiet_bits S).mpr hs))
  · intro h q hq
    let S := Finset.univ.filter (fun i => q i = 1)
    have recover : bits S = q := by
      funext i
      rcases Matrix.IsSymm.bit_cases (q i) with z | o <;> simp [bits, S, *]
    rw [← recover] at hq ⊢
    exact (bits_orthogonal S s t).mpr (h _ ((G.quiet_bits S).mp hq))

/-- **All lamps can be switched on, even on disconnected graphs.** On every finite simple graph,
a sequence of distinct presses takes the all-zero position to the all-one position.
This does not assert that every target can be reached.

Source: Minevich, [§3, Corollary, pp. 2–3](https://arxiv.org/pdf/1206.2973v1#page=2), with
all vertices toggling themselves. -/
theorem exists_nodup_presses_all_on [Finite V] :
    ∃ l : List V, l.Nodup ∧ l.foldl G.pressLight 0 = 1 := by
  let _ := Fintype.ofFinite V
  have symm : G.lightsMatrix.IsSymm := isSymm_one.add G.isSymm_adjMatrix
  obtain ⟨p, hp⟩ := symm.exists_mulVec_eq_diag_zmod_two
  obtain ⟨l, nd, hl⟩ := bit_sum_list p
  refine ⟨l, nd, ?_⟩
  rw [fold_press, hl, hp, zero_add, lightsMatrix, diag_add, diag_one, diag_adjMatrix, add_zero]

end SimpleGraph
