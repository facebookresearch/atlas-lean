/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# A finite absolute spectral gap from two-step paths

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4, Theorem 2.53, p. 38. Vadhan states an order-of-magnitude lower bound on the absolute gap of
a connected nonbipartite undirected regular graph. The proof here gives an explicit constant for
finite simple graphs and a weighted version using a connected spanning graph of edges of weight at
least one. Neither the best constant nor a hitting-time complexity result is asserted.
-/

public section

namespace MathlibExt.Combinatorics.OddWalkGap

open SimpleGraph Finset Matrix SpectralExpander

variable {V : Type*}

/-- **Two-step support graph.**
For a simple undirected graph $G$, connect distinct vertices if they share a neighbor in $G$.
Loops from immediate backtracking are omitted in this support graph; they are still counted
in the square of the adjacency matrix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.9(3)–(6), p. 44, asks for spectral bounds including negative eigenvalues. This
auxiliary two-step support graph is defined here. -/
@[expose] def twoStep (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ z, G.Adj u z ∧ G.Adj z v
  symm := ⟨fun _ _ h ↦ ⟨Ne.symm h.1, h.2.imp fun _ hz ↦ ⟨hz.2.symm, hz.1.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma compress {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (h : Even w.length) :
    (twoStep G).Reachable u v := by
  cases w with
  | nil => exact .refl _
  | @cons u z v a rest =>
    cases rest with
    | nil => simp at h
    | @cons _ y _ b tail =>
      have hz : Even tail.length := by simpa [Nat.even_add_one] using h
      have h₁ : (twoStep G).Reachable u y := by
        by_cases eq : u = y
        · subst y; exact .refl _
        · exact (show (twoStep G).Adj u y from ⟨eq, z, a, b⟩).reachable
      exact h₁.trans (compress tail hz)
termination_by w.length

/-- **Odd detours connect the two-step support.**
If a simple undirected graph $G$ is connected and not bipartite, any two vertices are connected
in its two-step support. A walk through a fixed vertex on an odd closed walk can include or
omit that closed walk to achieve even length. This controls parity without an added loop.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.9(3),(5), p. 44, asks about bipartiteness, periodicity and absolute eigenvalues.
The two-step connectivity lemma is proved here. -/
theorem connected_twoStep (G : SimpleGraph V) (hc : G.Connected) (hb : ¬G.IsBipartite) :
    (twoStep G).Connected := by
  have h : ¬∀ (v : V) (p : G.Walk v v), Even p.length :=
    fun hall ↦ hb (isBipartite_iff_forall_walk_even_length.mpr hall)
  obtain ⟨z, hz⟩ := not_forall.mp h
  obtain ⟨loop, ho⟩ := not_forall.mp hz
  have := hc.nonempty
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hc.preconnected u z
  obtain ⟨q⟩ := hc.preconnected z v
  by_cases even : Even (p.append q).length
  · exact compress _ even
  · apply compress ((p.append loop).append q)
    simp only [Walk.length_append] at even ⊢
    simpa only [add_right_comm] using
      (Nat.not_even_iff_odd.mp even).add_odd (Nat.not_even_iff_odd.mp ho)

variable [Fintype V] [DecidableEq V]

private abbrev energy (Q : Matrix V V ℝ) (x : V → ℝ) := ∑ u, ∑ v, Q u v * (x u - x v) ^ 2

-- Along a simple path each departing vertex is charged only once, even if it has many neighbors.
omit [DecidableEq V] in
private lemma path_cost {H : SimpleGraph V} (Q : Matrix V V ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (hE : ∀ i j, H.Adj i j → 1 ≤ Q i j) {u v : V} (w : H.Walk u v) (hp : w.IsPath) (x : V → ℝ) :
    (x u - x v) ^ 2 ≤ (Fintype.card V : ℝ) * energy Q x := by
  classical
  let f (i : ℕ) := x (w.getVert i)
  let g (i : ℕ) := f i - f (i + 1)
  let row (i : V) := ∑ j, Q i j * (x i - x j) ^ 2
  have hrow i : 0 ≤ row i := sum_nonneg fun j _ ↦ mul_nonneg (hQ i j) (sq_nonneg _)
  have tel : ∑ i ∈ range w.length, g i = x u - x v := by
    simpa [f, g] using sum_range_sub' f w.length
  have cs := sum_mul_sq_le_sq_mul_sq (range w.length) (fun _ ↦ (1 : ℝ)) g
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, tel] at cs
  refine cs.trans (mul_le_mul (Nat.cast_le.mpr hp.length_lt.le) ?_
    (sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))
  apply sum_le_sum_of_injOn (g := row) w.getVert
  · exact hp.getVert_injOn.mono (fun i hi ↦ (mem_range.mp hi).le)
  · exact subset_univ _
  · intro i hi
    have ha := hE _ _ (w.adj_getVert_succ (mem_range.mp hi))
    calc _ ≤ Q (w.getVert i) (w.getVert (i + 1)) * g i ^ 2 := le_mul_of_one_le_left (sq_nonneg _) ha
         _ ≤ row (w.getVert i) := single_le_sum (f := fun j ↦
           Q (w.getVert i) j * (x (w.getVert i) - x j) ^ 2)
           (fun j _ ↦ mul_nonneg (hQ _ j) (sq_nonneg _)) (mem_univ (w.getVert (i + 1)))
  · exact fun a _ _ ↦ hrow a

omit [DecidableEq V] in
private lemma two_energy (A : Matrix V V ℝ) (d : ℝ) (hsym : Aᵀ = A)
    (hreg : A *ᵥ (1 : V → ℝ) = d • (1 : V → ℝ)) (x : V → ℝ) :
    energy (A * A) x = 2 * (d ^ 2 * (x ⬝ᵥ x) - (A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
  let Q := A * A
  have hrow i : ∑ j, Q i j = (d : ℝ) ^ 2 := by
    have he : Q *ᵥ (1 : V → ℝ) = (d : ℝ) ^ 2 • (1 : V → ℝ) := by
      rw [show Q = A * A from rfl, ← mulVec_mulVec, hreg, mulVec_smul, hreg, smul_smul, sq]
    simpa [mulVec, dotProduct] using congrFun he i
  have hqs : Qᵀ = Q := by simp [Q, transpose_mul, hsym]
  have hcol j : ∑ i, Q i j = (d : ℝ) ^ 2 := by
    rw [← hrow j]; exact sum_congr rfl fun i _ ↦ congrFun (congrFun hqs j) i
  have he i j : Q i j * (x i - x j) ^ 2 = Q i j * x i ^ 2 + Q i j * x j ^ 2 -
      2 * (x i * (Q i j * x j)) := by ring
  have h1 : (∑ i, ∑ j, Q i j * x i ^ 2) = (d : ℝ) ^ 2 * (x ⬝ᵥ x) := by
    simp only [← sum_mul, hrow, ← mul_sum, dotProduct, sq]
  have h2 : (∑ i, ∑ j, Q i j * x j ^ 2) = (d : ℝ) ^ 2 * (x ⬝ᵥ x) := by
    rw [sum_comm]; simp only [← sum_mul, hcol, ← mul_sum, dotProduct, sq]
  have h3 : (∑ i, ∑ j, 2 * (x i * (Q i j * x j))) = 2 * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
    have eq : x ⬝ᵥ (Q *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [show Q = A * A from rfl, ← mulVec_mulVec, dotProduct_mulVec x A, ← mulVec_transpose, hsym]
    rw [← eq]; simp only [mulVec, dotProduct, mul_sum]
  change energy Q x = _
  simp only [energy, he, sum_sub_distrib, sum_add_distrib, h1, h2, h3]; ring

omit [Fintype V] [DecidableEq V] in
private lemma loop_connects {G H : SimpleGraph V} {z : V} (hc : G.Connected)
    (hsub : twoStep G ≤ H) (hloop : ∀ y, G.Adj z y → H.Adj z y) : H.Connected := by
  have hz (y : V) : H.Reachable z y := by
    obtain ⟨p⟩ := hc.preconnected z y
    by_cases h : Even p.length
    · exact Reachable.mono hsub (compress p h)
    cases p with
    | nil => simp at h
    | cons a q =>
      have he : Even q.length := by simpa [Nat.even_add_one] using h
      exact (hloop _ a).reachable.trans (Reachable.mono hsub (compress q he))
  have := hc.nonempty
  exact ⟨fun u v ↦ (hz u).symm.trans (hz v)⟩

omit [DecidableEq V] in
/-- **Absolute contraction for symmetric edge weights with a unit-weight backbone.**
Let $A$ be a nonnegative symmetric real weight matrix on $n$ vertices, with every row summing
to $d\ge1$. Suppose the edges of a connected spanning simple graph $G$ have weight at least one.
Assume either $G$ is nonbipartite or at least one vertex has diagonal weight at least one.
Then $A/d$ contracts the norm of every real mean-zero vector by a factor at most
$1-1/(2(dn)^2)$. Thus integer edge multiplicities, including diagonal holding counts,
are allowed, with $d$ their common row sum; other entries may be fractional.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Theorem 2.53, p. 38, states an absolute gap of order at least $1/(dn)^2$ for connected
nonbipartite regular undirected graphs. Problem 2.9, pp. 43–44, allows loops and parallel edges.
The explicit constant and weighted spanning-graph version are proved here by taking two steps,
not by adding loops to the original walk. -/
theorem weighted_absolute_gap (A : Matrix V V ℝ) {d : ℝ} (hd : 1 ≤ d) (hs : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∑ j, A i j = d) (G : SimpleGraph V)
    (hc : G.Connected) (he : ∀ i j, G.Adj i j → 1 ≤ A i j)
    (hb : ¬G.IsBipartite ∨ ∃ z, 1 ≤ A z z) :
    IsSpectralBound A (d * (1 - 1 / (2 * (d * Fintype.card V) ^ 2))) := by
  classical
  let n : ℝ := Fintype.card V
  let Q := A * A
  have hn : 1 ≤ n := by
    have := hc.nonempty; change (1 : ℝ) ≤ Fintype.card V
    exact_mod_cast (Fintype.card_pos (α := V) : 1 ≤ Fintype.card V)
  have hn0 : 0 < n := by linarith
  have hd0 : 0 < d := by linarith
  have hreg : A *ᵥ (1 : V → ℝ) = d • (1 : V → ℝ) := by
    ext i; simpa [mulVec, dotProduct] using hr i
  have hQ i j : 0 ≤ Q i j := sum_nonneg fun z _ ↦ mul_nonneg (hnn i z) (hnn z j)
  have hqs : Q.IsSymm := by change (A * A)ᵀ = _; rw [transpose_mul, hs.eq]
  let H : SimpleGraph V := {
    Adj := fun i j ↦ i ≠ j ∧ 1 ≤ Q i j
    symm := ⟨fun i j h ↦ ⟨h.1.symm, (hqs.apply i j).symm ▸ h.2⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have bridge i z j (hi : 1 ≤ A i z) (hj : 1 ≤ A z j) : 1 ≤ Q i j :=
    (one_le_mul_of_one_le_of_one_le hi hj).trans (single_le_sum
      (f := fun k ↦ A i k * A k j) (fun k _ ↦ mul_nonneg (hnn _ k) (hnn k _)) (mem_univ z))
  have hsub : twoStep G ≤ H := fun _ _ ⟨hne, z, a, b⟩ ↦ ⟨hne, bridge _ z _ (he _ _ a) (he _ _ b)⟩
  have htwo : H.Connected := by
    rcases hb with hb | ⟨z, hz⟩
    · exact (connected_twoStep G hc hb).mono hsub
    · exact loop_connects hc hsub (z := z) fun y a ↦ ⟨a.ne, bridge z z y hz (he z y a)⟩
  intro x hx
  have hp (u v : V) : (x u - x v) ^ 2 ≤ n * energy Q x := by
    obtain ⟨w⟩ := htwo.preconnected u v
    exact path_cost Q hQ (fun _ _ (h : H.Adj _ _) ↦ h.2) w.toPath.val w.toPath.property x
  have hdiff : (∑ u, ∑ v, (x u - x v) ^ 2) = 2 * n * (x ⬝ᵥ x) := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hx, mul_zero,
      sub_zero, sum_const, card_univ, nsmul_eq_mul, dotProduct, ← sq]; dsimp [n]; ring
  have hav := sum_le_sum (s := univ) fun u _ ↦ sum_le_sum (s := univ) fun v _ ↦ hp u v
  rw [hdiff] at hav
  simp only [sum_const, card_univ, nsmul_eq_mul] at hav
  change 2 * n * (x ⬝ᵥ x) ≤ n * (n * (n * energy Q x)) at hav
  have he := two_energy A d hs.eq hreg x
  change energy Q x = _ at he
  let z := x ⬝ᵥ x
  let w := (A *ᵥ x) ⬝ᵥ (A *ᵥ x)
  change energy Q x = 2 * ((d : ℝ) ^ 2 * z - w) at he
  change w ≤ ((d : ℝ) * (1 - 1 / (2 * ((d : ℝ) * n) ^ 2))) ^ 2 * z
  have hgap : z ≤ n ^ 2 * ((d : ℝ) ^ 2 * z - w) := by
    rw [he] at hav
    change 2 * n * z ≤ _ at hav
    apply (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hn0)).mp
    linarith only [hav]
  have hz : 0 ≤ z := sum_nonneg fun i _ ↦ mul_self_nonneg _
  field_simp
  have hfinal := mul_le_mul_of_nonneg_right hgap (mul_nonneg (sq_nonneg (d : ℝ)) (sq_nonneg n))
  nlinarith only [hfinal, hz]

omit [DecidableEq V] in
/-- **An explicit inverse-polynomial absolute gap without laziness.**
Let $G$ be a connected nonbipartite undirected simple graph on $n$ finite vertices with
positive common degree $d$ and decidable adjacency. On real mean-zero
functions the normalized adjacency $A/d$ contracts Euclidean norm by at most
$1-1/(2(dn)^2)$, not merely in the positive eigendirections. In particular its absolute
spectral gap is at least $1/(2(dn)^2)$. No self-loops are added to make the walk lazy.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Theorem 2.53, p. 38, states $Ω(1/(dn)^2)$ for a connected nonbipartite regular graph,
allowing multiple edges and loops in §2.5, Problem 2.9, pp. 43–44. The explicit factor $1/2$ for
simple graphs and this two-step proof are supplied here. -/
theorem absolute_gap (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d)
    (hr : G.IsRegularOfDegree d) (hc : G.Connected) (hb : ¬G.IsBipartite) :
    IsSpectralExpander G d (1 - 1 / (2 * ((d : ℝ) * Fintype.card V) ^ 2)) := by
  have hn : 0 < Fintype.card V := @Fintype.card_pos _ _ hc.nonempty
  have hdn : (1 : ℝ) ≤ d * (Fintype.card V : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' hn.ne'))
  refine ⟨hr, ?_, ?_⟩
  · rw [sub_nonneg, div_le_one (by positivity)]; linarith [one_le_pow₀ hdn (n := 2)]
  apply weighted_absolute_gap _ (by exact_mod_cast hd) G.transpose_adjMatrix
      (fun i j ↦ by simp only [adjMatrix_apply]; positivity) _ G hc _ (Or.inl hb)
  · intro i
    have h := G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) (v := i) hr
    simpa [mulVec, dotProduct] using h
  · intro i j a; simp [adjMatrix_apply, a]

end MathlibExt.Combinatorics.OddWalkGap
