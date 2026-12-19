/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapExpansion
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# A sharp diameter bound for signed spectral expansion

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.9(4),(6), pp. 43–44. The exercise asks for the inverse-degree-diameter-size order
for the upper end of the nontrivial spectrum. The inequality with the constant four is
B. Mohar, "Eigenvalues, diameter, and mean distance in graphs", *Graphs and Combinatorics* 7
(1991), 53–64, Theorem 4.2, inequality (4.1), attributed there to B. McKay
(not read; unverified). A padded path gives an upper bound of the same order. The
results give no bound on the absolute values of the eigenvalues.
-/

public section

namespace MathlibExt.Combinatorics.DiameterPoincare

open Matrix Finset RotationMap SimpleGraph
open scoped BigOperators

variable {V K : Type*} (G : RotationMap V K)

/-- **Support used to measure distance.**
Forget labels, identify parallel adjacencies and discard loops for the purpose of shortest
paths. The rotation involution supplies a reverse port for every oriented support edge.
The walk operator still uses every port, including the loops.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.9, pp. 43–44, allows loops and multiple edges. This simple support supplies the
diameter in part (6) without changing the walk itself. -/
@[expose] def portGraph : SimpleGraph V := fromRel (fun u v ↦ ∃ k, (G.rot (u, k)).1 = v)

private lemma forward {u v} (hu : (portGraph G).Adj u v) : ∃ k, (G.rot (u, k)).1 = v := by
  rcases hu.2 with h | ⟨k, hk⟩
  · exact h
  · use (G.rot (v, k)).2; rw [← hk]; exact congrArg Prod.fst (G.rot_rot _)

variable [Fintype V] [Fintype K]
private noncomputable abbrev drop (a b : ℝ) := max (a - b) 0
private noncomputable abbrev E (f : V → ℝ) := ∑ u, ∑ k, drop (f u) (f (G.rot (u, k)).1) ^ 2

-- The reverse orientation contributes zero to a strictly downhill dart's positive - drop charge.
private lemma energy_eq (f : V → ℝ) : E G f = Fintype.card K *
    ((∑ u, f u ^ 2) - ∑ u, f u * G.normalizedWalk f u) := by
  let d : ℝ := Fintype.card K
  by_cases hd : d = 0
  · change (Fintype.card K : ℝ) = 0 at hd
    have : IsEmpty K := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hd)
    simp [E, Fintype.card_eq_zero]
  have turn (g : V × K → ℝ) := Equiv.sum_comp (Function.Involutive.toPerm G.rot G.rot_rot) g
  have rev : (∑ u, ∑ k, drop (f (G.rot (u, k)).1) (f u) ^ 2) = E G f := by
    have h := turn (fun p ↦ drop (f p.1) (f (G.rot p).1) ^ 2)
    change (∑ p : V × K, drop (f (G.rot p).1) (f (G.rot (G.rot p)).1) ^ 2) = _ at h
    simpa only [G.rot_rot, Fintype.sum_prod_type] using h
  have dst : (∑ u, ∑ k, f (G.rot (u, k)).1 ^ 2) = d * ∑ u, f u ^ 2 := by
    have h := turn (fun p ↦ f p.1 ^ 2)
    change (∑ p : V × K, f (G.rot p).1 ^ 2) = _ at h
    simpa only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] using h
  have parts (a b : ℝ) : drop a b ^ 2 + drop b a ^ 2 = (a - b) ^ 2 := by
    rcases le_total a b with h | h
    · rw [drop, drop, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [drop, drop, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  have total : 2 * E G f = ∑ u, ∑ k, (f u - f (G.rot (u, k)).1) ^ 2 := by
    rw [two_mul]; nth_rw 2 [← rev]; simp only [E, ← sum_add_distrib, parts]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, dst, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum] at total
  change E G f = d * _
  have ident : d * (∑ u, f u * G.normalizedWalk f u) = ∑ u, f u * ∑ k, f (G.rot (u, k)).1 := by
    rw [mul_sum]; apply sum_congr rfl; intro u _; change d * (f u * (d⁻¹ * _)) = _; field_simp
  simp_rw [mul_assoc, ← mul_sum] at total
  rw [mul_sub, ident]; linarith only [total]

private lemma path_drop (f : V → ℝ) {u v} (p : (portGraph G).Walk u v) (hp : p.IsPath)
    (h : f v ≤ f u) : (f u - f v) ^ 2 ≤ (p.length : ℝ) * E G f := by
  classical
  let a (i : ℕ) := f (p.getVert i)
  let g (i : ℕ) := drop (a i) (a (i + 1))
  have tel := sum_range_sub' a p.length
  simp only [a, Walk.getVert_zero, Walk.getVert_length] at tel
  have le : f u - f v ≤ ∑ i ∈ range p.length, g i := by
    rw [← tel]; exact sum_le_sum fun i _ ↦ le_max_left _ _
  have cs := sq_sum_le_card_mul_sum_sq (s := range p.length) (f := g)
  rw [card_range] at cs
  refine (pow_le_pow_left₀ (sub_nonneg.mpr h) le 2).trans (cs.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum_of_injOn (g := fun w ↦ ∑ k, drop (f w) (f (G.rot (w, k)).1) ^ 2) p.getVert
  · exact hp.getVert_injOn.mono (fun i hi ↦ (mem_range.mp hi).le)
  · exact subset_univ _
  · intro i hi; obtain ⟨k, hk⟩ := forward G (p.adj_getVert_succ (mem_range.mp hi))
    have hb := single_le_sum (s := univ) (f := fun l ↦ drop (f (p.getVert i))
      (f (G.rot (p.getVert i, l)).1) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ k)
    simpa [hk, g, a] using hb
  · exact fun w _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Potential drop between two reachable vertices.**
For any real signal on a finite undirected rotation with $d$ labels per vertex, if $u$ can
reach $v$ and $f(u)\ge f(v)$, the squared drop is at most their support distance times
$d(\|f\|^2-\langle f,Pf\rangle)$. Centering and connectivity outside this component are unnecessary.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.9(4),(6), p. 44, asks for a spectral estimate. This estimate along a shortest
path is step (4.4), with the sum over the path bounded by the sum over all edges as in (4.5),
of the proof of Theorem 4.2 in B. Mohar, "Eigenvalues, diameter, and mean distance in graphs",
*Graphs and Combinatorics* 7 (1991), 53–64 (not read; unverified). -/
theorem drop_le_dist (f : V → ℝ) {u v : V} (hr : (portGraph G).Reachable u v) (h : f v ≤ f u) :
    (f u - f v) ^ 2 ≤ (portGraph G).dist u v * ((Fintype.card K : ℝ) *
      ((∑ i, f i ^ 2) - ∑ i, f i * G.normalizedWalk f i)) := by
  obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
  simpa only [hlen, energy_eq] using path_drop G f p hp h

private lemma variance (f : V → ℝ) (hm : ∑ u, f u = 0) {a b : ℝ}
    (low : ∀ u, a ≤ f u) (high : ∀ u, f u ≤ b) :
    4 * (∑ u, f u ^ 2) ≤ (Fintype.card V : ℝ) * (b - a) ^ 2 := by
  have h := sum_nonneg (s := univ) fun u _ ↦ mul_nonneg (sub_nonneg.mpr (low u))
    (sub_nonneg.mpr (high u))
  have iden (u : V) : (f u - a) * (b - f u) = (a + b) * f u - f u ^ 2 - a * b := by ring
  simp only [iden, sum_sub_distrib, ← mul_sum, hm, mul_zero, zero_sub, sum_const, card_univ,
    nsmul_eq_mul] at h
  nlinarith only [h, mul_nonneg (Nat.cast_nonneg (Fintype.card V) (α := ℝ)) (sq_nonneg (b + a))]

/-- **Diameter Poincaré inequality with explicit constant four.**
For a connected undirected port graph on $N$ finite vertices with $d$ labels at every vertex,
let $D$ be the diameter of the simple support and $P$ the port walk (positive degree for a
stochastic interpretation). For every real function $f$ summing to zero, four times its
squared Euclidean norm is at most $NdD(\|f\|^2-\langle f,Pf\rangle)$. The formulation
without division includes the constant zero signal and the one-vertex case.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.9(4),(6), p. 44, asks for the ordinary spectral gap of order $1/(dDN)$. This
inequality, with the constant four, is the Laplacian form of B. Mohar, "Eigenvalues, diameter,
and mean distance in graphs", *Graphs and Combinatorics* 7 (1991), 53–64, Theorem 4.2,
inequality (4.1), attributed there to B. McKay (not read; unverified). -/
theorem poincare (conn : (portGraph G).Connected) (f : V → ℝ) (hm : ∑ u, f u = 0) :
    4 * (∑ u, f u ^ 2) ≤ (Fintype.card V : ℝ) * Fintype.card K * (portGraph G).diam *
      ((∑ u, f u ^ 2) - ∑ u, f u * G.normalizedWalk f u) := by
  have := conn.nonempty
  obtain ⟨u, high⟩ := Finite.exists_max f
  obtain ⟨v, low⟩ := Finite.exists_min f
  obtain ⟨p, hp, hlen⟩ := conn.exists_path_of_dist u v
  have hD := path_drop G f p hp (low u)
  have hpos : 0 ≤ E G f := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdist : p.length ≤ (portGraph G).diam :=
    hlen.trans_le (dist_le_diam (connected_iff_ediam_ne_top.mp conn))
  have hbound := hD.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdist) hpos)
  have hh := (variance f hm low high).trans (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _))
  rw [energy_eq] at hh; linarith only [hh]

private lemma quotient_eq [Nonempty V] (f : V → ℝ) : G.walkRayleigh f =
    (∑ u, f u * G.normalizedWalk f u) / ∑ u, f u ^ 2 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp only [walkRayleigh, Fintype.expect_eq_sum_div_card]; field_simp

/-- **Signed second eigenvalue bounded using support diameter.**
For a finite connected undirected port graph on $N\ge2$ vertices, with positive label degree
$d$ and support diameter $D$, the signed centered Rayleigh supremum satisfies
$\lambda_2\le1-4/(NdD)$. This bounds $\lambda_2$ from above only; it gives no bound on the
absolute values of the other eigenvalues. Self-loops count toward $d$ but do not shorten $D$.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.9(4),(6), pp. 43–44, asks for a tight order on the nonabsolute second eigenvalue.
The bound with the constant four is B. Mohar, "Eigenvalues, diameter, and mean distance in
graphs", *Graphs and Combinatorics* 7 (1991), 53–64, Theorem 4.2, inequality (4.1), attributed
there to B. McKay (not read; unverified). No nonbipartiteness assumption or absolute
contraction conclusion is used. -/
theorem signed_bound [Nontrivial V] [Nonempty K] (conn : (portGraph G).Connected) :
    G.lambdaTwo ≤ 1 - 4 / ((Fintype.card V : ℝ) * Fintype.card K * (portGraph G).diam) := by
  classical
  let N : ℝ := Fintype.card V
  let C := N * Fintype.card K * ((portGraph G).diam : ℝ)
  have hn : 0 < N := by dsimp [N]; positivity
  have ha := (portGraph G).connected_iff_diam_ne_zero.mp conn
  have hC : 0 < C := by dsimp [C]; positivity
  have hN : 1 < Fintype.card V := Fintype.one_lt_card
  rw [lambdaTwo, ite_eq_right (not_le.mpr hN)]
  let S := {r : ℝ | ∃ f : V → ℝ, (𝔼 v, f v) = 0 ∧ f ≠ 0 ∧ r = G.walkRayleigh f}
  change sSup S ≤ 1 - 4 / C
  have ne : S.Nonempty := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    let f : V → ℝ := Pi.single u 1 - Pi.single v 1
    refine ⟨_, f, ?_, ?_, rfl⟩
    · simp [f, Fintype.expect_eq_sum_div_card, sum_sub_distrib]
    · intro e; have he := congrFun e u; simp [f, huv] at he
  apply csSup_le ne; rintro _ ⟨f, hm, hf, rfl⟩
  have hzero : ∑ u, f u = 0 := by
    rw [Fintype.expect_eq_sum_div_card] at hm; exact (div_eq_zero_iff.mp hm).resolve_right hn.ne'
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by simpa [funext_iff] using hf
  have hz := (sum_pos_iff_of_nonneg (s := univ) (fun u _ ↦ sq_nonneg (f u))).mpr
    ⟨u, mem_univ _, sq_pos_of_ne_zero hu⟩
  rw [quotient_eq, div_le_iff₀ hz]; apply (mul_le_mul_iff_right₀ hC).mp
  have hp := poincare G conn f hzero
  change 4 * _ ≤ C * _ at hp
  field_simp; linarith only [hp]

/-- **Regular port model obtained by holding on nonedges.**
For a simple graph $H$ with decidable adjacency, label every vertex by the whole vertex type.
At port $(u,v)$ swap the two coordinates if $u$ and $v$ are adjacent, and fix the port
otherwise. On $N$ vertices this gives degree $N$, using holding moves for the missing neighbors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.9(6), p. 44, asks for a tight order bound. This explicit padding is used here to
give a matching-order example, not a printed construction. -/
@[expose] def padded {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] : RotationMap V V where
  rot p := if H.Adj p.1 p.2 then (p.2, p.1) else p
  rot_rot := by
    rintro ⟨u, v⟩; by_cases h : H.Adj u v
    · simp [h, h.symm]
    · simp [h]

private lemma support_pad {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] :
    portGraph (padded H) = H := by
  ext u v; constructor
  · intro adj; obtain ⟨k, hk⟩ := forward _ adj
    change (if H.Adj u k then (k, u) else (u, k)).1 = v at hk
    split at hk <;> simp only at hk
    · simpa [← hk] using ‹H.Adj u k›
    · exact (adj.ne hk).elim
  · intro h; exact ⟨h.ne, Or.inl ⟨v, by simp [padded, h]⟩⟩

private lemma path_diam (n : ℕ) : (pathGraph (n + 2)).diam = n + 1 := by
  let H := pathGraph (n + 2)
  have conn : H.Connected := connected_pathGraph_add_one _
  have far {i j : Fin (n + 2)} (p : H.Walk i j) : i.val ≤ j.val + p.length := by
    induction p with
    | nil => simp
    | @cons u v _ a p ih => have e := pathGraph_adj.mp a; rw [Walk.length_cons]; omega
  have ⟨p, _, plen⟩ := conn.exists_path_of_dist (Fin.last (n + 1)) 0
  have lb := far p
  simp only [Fin.val_last, Fin.val_zero, zero_add, plen] at lb
  apply le_antisymm _ (lb.trans (dist_le_diam (connected_iff_ediam_ne_top.mp conn)))
  obtain ⟨u, v, huv⟩ := H.exists_dist_eq_diam
  obtain ⟨q, hq, heq⟩ := conn.exists_path_of_dist u v
  have hlen := hq.length_lt; simp only [Fintype.card_fin] at hlen; omega

private lemma moments (N : ℕ) :
    2 * (∑ i ∈ range N, (i : ℝ)) = N * ((N : ℝ) - 1) ∧
    6 * (∑ i ∈ range N, (i : ℝ) ^ 2) = N * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b⟩ := ih; simp only [sum_range_succ, Nat.cast_succ]; constructor <;> linarith

private lemma ramp_energy (N : ℕ) (c : ℝ) [NeZero N] :
    E (padded (pathGraph N)) (fun i ↦ (i.val : ℝ) - c) = (N : ℝ) - 1 := by
  classical
  let H := pathGraph N
  have term (u v : Fin N) : drop ((u.val : ℝ) - c)
      ((((padded H).rot (u, v)).1.val : ℝ) - c) ^ 2 = if v.val + 1 = u.val then 1 else 0 := by
    by_cases ha : H.Adj u v
    · simp only [padded, ha, ite_true, drop]; rcases pathGraph_adj.mp ha with eq | eq
      · have hne : v.val + 1 ≠ u.val := by omega
        rw [ite_eq_right hne, ← eq]; push_cast; rw [max_eq_right (by linarith)]; norm_num
      · rw [ite_eq_left eq, ← eq]; push_cast; rw [max_eq_left (by linarith)]; ring
    · have hne : v.val + 1 ≠ u.val := fun e ↦ ha (pathGraph_adj.mpr (.inr e))
      simp [padded, ha, hne, drop]
  have row (u : Fin N) : (∑ v : Fin N, if v.val + 1 = u.val then (1 : ℝ) else 0) =
      if u = 0 then 0 else 1 := by
    by_cases hu : u = 0
    · subst u; simp
    · let v : Fin N := ⟨u.val - 1, by omega⟩
      have hp : u.val ≠ 0 := by simpa using hu
      have eq (j : Fin N) : j.val + 1 = u.val ↔ j = v := by
        rw [Fin.ext_iff]; dsimp [v]; omega
      simp [eq, hu]
  dsimp only [H] at term
  simp only [E, term, row]; rw [sum_ite]
  simp only [sum_const_zero, sum_const, nsmul_eq_mul, mul_one, zero_add]
  have filt : (univ.filter fun x : Fin N ↦ ¬x = 0) = univ.erase 0 := by ext; simp
  rw [filt, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    Nat.cast_sub (NeZero.pos N)]
  norm_num

/-- **The padded path attains the inverse-diameter order.**
For $N=n+2$ vertices on a path, use each neighbor once and fill the other ports with loops
so the degree is $d=N$. Its simple diameter is $N-1$ and the ordinary spectral gap lies
between $4/(dN(N-1))$ and $12/(dN(N+1))$. The centered linear coordinate is a Rayleigh witness,
not asserted to be an eigenfunction. This gives the $1/(dDN)$ order along a family whose
size, degree, and diameter all grow.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.9(6), p. 44, asks for the tight order for the signed gap. The padded path family
and this explicit upper constant are derived here. -/
theorem padded_path (n : ℕ) : let N := n + 2; let G := padded (pathGraph N)
    (portGraph G).diam = n + 1 ∧ 1 - 12 / ((N : ℝ) ^ 2 * (N + 1)) ≤ G.lambdaTwo ∧
      G.lambdaTwo ≤ 1 - 4 / ((N : ℝ) ^ 2 * (N - 1)) := by
  intro N G
  have dia : (portGraph G).diam = n + 1 := by rw [support_pad]; exact path_diam n
  have conn : (portGraph G).Connected := by rw [support_pad]; exact connected_pathGraph_add_one _
  refine ⟨dia, ?_, ?_⟩
  swap
  · have upper := signed_bound G conn
    rw [dia, Fintype.card_fin] at upper; convert upper using 1; dsimp [N]; push_cast; ring
  let m : ℝ := N
  let c := (m - 1) / 2
  let f (i : Fin N) : ℝ := i.val - c
  have hm : 2 ≤ m := by dsimp [m, N]; push_cast; linarith
  have a := (moments N).1; have b := (moments N).2
  rw [← Fin.sum_univ_eq_sum_range] at a b
  have mean : ∑ i, f i = 0 := by
    simp only [f, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, c]
    change (∑ i : Fin N, (i.val : ℝ)) - m * ((m - 1) / 2) = 0; linarith only [a]
  have var : 12 * (∑ i, f i ^ 2) = m * (m ^ 2 - 1) := by
    simp only [f, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, c]
    dsimp [m]; nlinarith only [a, b, congrArg (· * (N : ℝ)) a]
  have pos : 0 < ∑ i, f i ^ 2 := by
    nlinarith only [var, hm, mul_nonneg (by linarith : 0 ≤ m - 2) (sq_nonneg (m + 1))]
  have hf : f ≠ 0 := by intro h; simp [h] at pos
  have he := energy_eq G f; rw [show E G f = m - 1 from ramp_energy N c, Fintype.card_fin] at he
  have hq : G.walkRayleigh f = 1 - 12 / (m ^ 2 * (m + 1)) := by
    rw [quotient_eq]; field_simp; nlinarith only [he, var, congrArg (· * m) var,
      congrArg (· * (m * (m + 1))) he]
  change 1 - 12 / (m ^ 2 * (m + 1)) ≤ _; rw [← hq, lambdaTwo, ite_eq_right (by simp [N])]
  apply le_csSup
  · refine ⟨1, ?_⟩; rintro r ⟨g, hg, _, rfl⟩
    exact (G.walkRayleigh_bounds_of_isWalkBound G.isWalkBound_one g hg).2
  · exact ⟨f, by simp [Fintype.expect_eq_sum_div_card, mean], hf, rfl⟩

end MathlibExt.Combinatorics.DiameterPoincare
