/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Analysis.Matrix.Spectrum
import MathlibExt.LinearAlgebra.Matrix.TraceDispersion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Upper bounds for degree moments

For each vertex, compare the values of a function on its neighbors with the values on its
nonneighbors other than itself. The difference never exceeds the range of the function.
Summing the slack gives both Cioabă's inequality and its equality condition.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Degree power sum.** For a real exponent $k$, put $P_k=\sum_v d(v)^k$ on a finite simple
graph. An isolated vertex contributes one at $k=0$ and zero otherwise. The bound below assumes
$k>0$.

Source: S. M. Cioabă, *Sums of powers of the degrees of a graph*,
[§1, p. 1959](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/06DM_DegSeq_jversion-2nls6sz.pdf#page=1),
for the degree power sum only. The value assigned to an isolated vertex at negative exponents
is a convention of this definition. -/
@[expose] public noncomputable def degreePowerSum (k : ℝ) : ℝ := ∑ v, (G.degree v : ℝ) ^ k

private lemma neighbor_sum (f : V → ℝ) :
    ∑ u, ∑ v ∈ G.neighborFinset u, f v = ∑ v, (G.degree v : ℝ) * f v := by
  classical
  simp_rw [neighborFinset_eq_filter, sum_filter]; rw [sum_comm]; apply sum_congr rfl
  intro v _; simp_rw [G.adj_comm _ v]; rw [← sum_filter, ← neighborFinset_eq_filter]; simp

private def slack [DecidableEq V] (f : V → ℝ) (a b : ℝ) (u : V) : ℝ :=
  ∑ v ∈ G.neighborFinset u, ∑ w ∈ Gᶜ.neighborFinset u, (b - f v + (f w - a))

private lemma row [DecidableEq V] (f : V → ℝ) (a b : ℝ) (u : V) :
    G.slack f a b u = (G.degree u : ℝ) * (∑ v, f v) - G.degree u * f u -
      ((Fintype.card V : ℝ) - 1) * (∑ v ∈ G.neighborFinset u, f v) +
      (G.degree u * ((Fintype.card V : ℝ) - 1) - (G.degree u : ℝ) ^ 2) * (b - a) := by
  classical
  let N := G.neighborFinset u
  let M := Gᶜ.neighborFinset u
  have total : ∑ v, f v = f u + ((∑ v ∈ N, f v) + ∑ v ∈ M, f v) := by
    have hu : u ∈ Nᶜ := by simp [N]
    have hm : M = Nᶜ.erase u := by simp [M, N, neighborFinset_compl, sdiff_singleton_eq_erase]
    have h := sum_erase_add (s := Nᶜ) f hu
    rw [hm, ← sum_add_sum_compl N]; linarith
  have du := G.degree_lt_card_verts u
  have cardM : (M.card : ℝ) = (Fintype.card V : ℝ) - 1 - G.degree u := by
    rw [show M.card = Gᶜ.degree u from card_neighborFinset_eq_degree .., degree_compl,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have cardN : (N.card : ℝ) = G.degree u := by
    rw [show N.card = _ from G.card_neighborFinset_eq_degree u]
  change (∑ v ∈ N, ∑ w ∈ M, (b - f v + (f w - a))) = _
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, cardN, cardM]
  rw [total]; change _ = _ - _ - _ * (∑ v ∈ N, f v) + _; ring

private lemma total_slack [DecidableEq V] (f : V → ℝ) (a b : ℝ) :
    (∑ u, G.slack f a b u) = (2 * G.edgeFinset.card : ℝ) *
        ((∑ v, f v) + (Fintype.card V - 1 : ℝ) * (b - a)) -
      (Fintype.card V : ℝ) * (∑ u, G.degree u * f u) -
      (b - a) * ∑ u, (G.degree u : ℝ) ^ 2 := by
  have sumd : ∑ v, (G.degree v : ℝ) = 2 * G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp_rw [row, sub_mul]; simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sumd, neighbor_sum]; ring

private lemma slack_nonneg [DecidableEq V] {f : V → ℝ} {a b : ℝ}
    (lo : ∀ i, a ≤ f i) (hi : ∀ i, f i ≤ b) (u : V) : 0 ≤ G.slack f a b u :=
  sum_nonneg fun v _ => sum_nonneg fun w _ =>
    add_nonneg (sub_nonneg.mpr (hi v)) (sub_nonneg.mpr (lo w))

private noncomputable def momentBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) : ℝ :=
  let s := (G.maxDegree : ℝ) ^ k - (G.minDegree : ℝ) ^ k
  (2 * G.edgeFinset.card / (Fintype.card V : ℝ)) *
    (G.degreePowerSum k + (Fintype.card V - 1 : ℝ) * s) -
      s / (Fintype.card V : ℝ) * G.degreePowerSum 2

private lemma balance [DecidableEq V] (k : ℝ) (hk : 0 < k) :
    (∑ u, G.slack (fun v => (G.degree v : ℝ) ^ k) ((G.minDegree : ℝ) ^ k)
      ((G.maxDegree : ℝ) ^ k) u) =
      (Fintype.card V : ℝ) * (momentBound G k - G.degreePowerSum (k + 1)) := by
  cases isEmpty_or_nonempty V with
  | inl h => simp [momentBound, degreePowerSum]
  | inr h =>
    have nz : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    rw [total_slack]; simp only [momentBound, degreePowerSum, Real.rpow_two]
    simp_rw [Real.rpow_add_one' (Nat.cast_nonneg _) (by linarith : k + 1 ≠ 0),
      mul_comm (_ ^ k) (_ : ℝ)]
    field_simp; ring

private lemma pow_lo (k : ℝ) (hk : 0 < k) (u : V) : (G.minDegree : ℝ) ^ k ≤ (G.degree u : ℝ) ^ k :=
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast G.minDegree_le_degree u) hk.le

private lemma pow_hi (k : ℝ) (hk : 0 < k) (u : V) : (G.degree u : ℝ) ^ k ≤ (G.maxDegree : ℝ) ^ k :=
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast G.degree_le_maxDegree u) hk.le

private lemma bound_le [Nonempty V] (k : ℝ) (hk : 0 < k) :
    G.degreePowerSum (k + 1) ≤ G.momentBound k := by
  classical
  have pos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have eq := G.balance k hk
  have nn := sum_nonneg (s := univ) (fun u _ => G.slack_nonneg (G.pow_lo k hk) (G.pow_hi k hk) u)
  rw [eq] at nn; exact sub_nonneg.mp (nonneg_of_mul_nonneg_right nn pos)

private def extreme : Prop := ∀ u v w, G.Adj u v → Gᶜ.Adj u w →
    G.degree v = G.maxDegree ∧ G.degree w = G.minDegree

private lemma eq_iff_extreme [Nonempty V] (k : ℝ) (hk : 0 < k) :
    G.degreePowerSum (k + 1) = G.momentBound k ↔ G.extreme := by
  classical
  have pos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  let f (u : V) := (G.degree u : ℝ) ^ k
  let a := (G.minDegree : ℝ) ^ k
  let b := (G.maxDegree : ℝ) ^ k
  have split (u) : G.slack f a b u = 0 ↔ ∀ v, G.Adj u v → ∀ w, Gᶜ.Adj u w →
      G.degree v = G.maxDegree ∧ G.degree w = G.minDegree := by
    unfold slack
    rw [sum_eq_zero_iff_of_nonneg (fun v _ => sum_nonneg fun w _ =>
      add_nonneg (sub_nonneg.mpr (G.pow_hi k hk v)) (sub_nonneg.mpr (G.pow_lo k hk w)))]
    simp_rw [sum_eq_zero_iff_of_nonneg (fun w _ => add_nonneg (sub_nonneg.mpr (G.pow_hi k hk _))
      (sub_nonneg.mpr (G.pow_lo k hk w))), mem_neighborFinset]
    constructor
    · intro h v hv w hw
      have zero := h v hv w hw
      have upper : f v ≤ b := G.pow_hi k hk v
      have lower : a ≤ f w := G.pow_lo k hk w
      have hv' : f v = b := by linarith
      have hw' : f w = a := by linarith
      exact ⟨by exact_mod_cast (Real.rpow_left_inj (by positivity) (by positivity) hk.ne').mp hv',
        by exact_mod_cast (Real.rpow_left_inj (by positivity) (by positivity) hk.ne').mp hw'⟩
    · intro h v hv w hw; obtain ⟨ev, ew⟩ := h v hv w hw; simp [ev, ew]
  have eq := G.balance k hk
  change (∑ u, G.slack f a b u) = _ at eq
  constructor
  · intro hit; rw [← hit, sub_self, mul_zero] at eq
    have all := (sum_eq_zero_iff_of_nonneg (fun u _ =>
      G.slack_nonneg (G.pow_lo k hk) (G.pow_hi k hk) u)).mp eq
    exact fun u v w hv hw => (split u).mp (all u (mem_univ _)) v hv w hw
  · intro rule
    have nz (u) : G.slack f a b u = 0 := (split u).mpr fun v hv w hw => rule u v w hv hw
    rw [sum_eq_zero (fun u _ => nz u)] at eq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left pos.ne')).symm

private lemma classify (con : G.Connected) : G.extreme ↔
    (∃ r, G.IsRegularOfDegree r) ∨ ∃ S : Finset V, S.Nonempty ∧
      (∀ v ∈ S, G.IsUniversal v) ∧ G.IsIndepSet ((S : Set V)ᶜ) := by
  classical
  have := con.nonempty
  obtain ⟨low, hl⟩ := G.exists_minimal_degree_vertex
  obtain ⟨high, hh⟩ := G.exists_maximal_degree_vertex
  have regular (eq : G.minDegree = G.maxDegree) : G.IsRegularOfDegree G.maxDegree := by
    intro v; exact (G.degree_le_maxDegree v).antisymm (eq ▸ G.minDegree_le_degree v)
  constructor
  · intro rule
    by_cases eq : G.minDegree = G.maxDegree
    · exact Or.inl ⟨_, regular eq⟩
    have : Nontrivial V := ⟨low, high, by rintro rfl; exact eq (hl.trans hh.symm)⟩
    have neigh {u v : V} (non : ¬G.IsUniversal u) (adj : G.Adj u v) : G.degree v = G.maxDegree := by
      obtain ⟨w, ne, miss⟩ : ∃ w, u ≠ w ∧ ¬G.Adj u w := by simpa [IsUniversal] using non
      exact (rule u v w adj ⟨ne, miss⟩).1
    have ulow : ¬ G.IsUniversal low := by
      intro h; have maxle := G.degree_lt_card_verts high
      have bound := G.minDegree_le_degree high
      have eql := (G.degree_eq_card_sub_one _).mpr h
      exact eq (by omega)
    -- A neighbor of a minimum - degree vertex must attain the maximum. If it were
    -- nonuniversal, its minimum - degree neighbor would also have to attain the maximum.
    obtain ⟨v, adj⟩ := con.preconnected.exists_adj_of_nontrivial low
    have uv : G.IsUniversal v := by
      by_contra non
      exact eq (hl.trans (neigh non adj.symm))
    have full : G.maxDegree = Fintype.card V - 1 :=
      (neigh ulow adj).symm.trans ((G.degree_eq_card_sub_one v).mpr uv)
    let S := univ.filter G.IsUniversal
    refine Or.inr ⟨S, ⟨v, mem_filter.mpr ⟨mem_univ _, uv⟩⟩, fun u hu => (mem_filter.mp hu).2, ?_⟩
    intro x hx y hy _ hxy
    have nx : ¬G.IsUniversal x := fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact hy (mem_filter.mpr ⟨mem_univ _,
      (G.degree_eq_card_sub_one y).mp ((neigh nx hxy).trans full)⟩)
  · rintro (⟨r, reg⟩ | ⟨S, _, univS, ind⟩)
    · exact fun _ v w _ _ => ⟨(reg v).trans ((reg high).symm.trans hh.symm),
        (reg w).trans ((reg low).symm.trans hl.symm)⟩
    have outside {v : V} (hv : v ∉ S) : G.degree v = S.card := by
      rw [← card_neighborFinset_eq_degree]; congr 1; ext w; rw [mem_neighborFinset]
      exact ⟨fun adj => by by_contra hw; exact ind hv hw adj.ne adj,
        fun hw => (univS w hw (show w ≠ v by rintro rfl; exact hv hw)).symm⟩
    intro u v w adj no
    have hu : u ∉ S := fun h => no.2 (univS u h no.1)
    have hw : w ∉ S := fun h => no.2 (univS w h no.1.symm).symm
    have hv : v ∈ S := by by_contra h; exact ind hu h adj.ne adj
    have vd := (G.degree_eq_card_sub_one v).mpr (univS v hv)
    have wd := outside hw
    refine ⟨(G.degree_le_maxDegree v).antisymm (by have := G.degree_lt_card_verts high; omega), ?_⟩
    by_cases h : low ∈ S
    · have ld := (G.degree_eq_card_sub_one low).mpr (univS low h)
      have := G.minDegree_le_degree w; have := G.degree_lt_card_verts w; omega
    · exact wd.trans ((outside h).symm.trans hl.symm)

/-- **Cioabă's upper bound for degree power sums, with equality.** Let $G$ be a connected
finite simple graph of order $n$ with $m$ edges, maximum degree $D$ and minimum degree $d$.
For real $k>0$ write $s=D^k-d^k$ and $P_j=\sum_v d(v)^j$. Then
$P_{k+1}\le (2m/n)(P_k+(n-1)s)-(s/n)P_2$. Equality holds exactly when $G$ is regular or
there is a nonempty set of universal vertices whose complement is independent.

Source: S. M. Cioabă, *Sums of powers of the degrees of a graph*,
[§3, Theorem 3, eq. (6), pp. 1960–1961](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/06DM_DegSeq_jversion-2nls6sz.pdf#page=2),
with the graphs $B_{n,t}$ defined at the start of §2. -/
public theorem Connected.degreePowerSum_le_with_equality (con : G.Connected) (k : ℝ) (hk : 0 < k) :
    let n : ℝ := Fintype.card V
    let m : ℝ := G.edgeFinset.card
    let s := (G.maxDegree : ℝ) ^ k - (G.minDegree : ℝ) ^ k
    let B := 2 * m / n * (G.degreePowerSum k + (n - 1) * s) - s / n * G.degreePowerSum 2
    G.degreePowerSum (k + 1) ≤ B ∧ (G.degreePowerSum (k + 1) = B ↔
      (∃ r, G.IsRegularOfDegree r) ∨ ∃ S : Finset V, S.Nonempty ∧
        (∀ v ∈ S, G.IsUniversal v) ∧ G.IsIndepSet (S : Set V)ᶜ) := by
  classical
  have := con.nonempty
  exact ⟨G.bound_le k hk, (G.eq_iff_extreme k hk).trans (G.classify con)⟩

private lemma spread_le (hn : 2 ≤ Fintype.card V) :
    G.maxDegree ≤ G.minDegree + Fintype.card V - 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have cap := G.degree_lt_card_verts u
  by_contra! large
  have fu : G.degree u = Fintype.card V - 1 := by omega
  have zero : G.degree v = 0 := by omega
  have ne : u ≠ v := by rintro rfl; omega
  have edge := (G.degree_eq_card_sub_one u).mp fu ne
  exact (G.degree_eq_zero v).mp zero u edge.symm

/-- **De Caen's degree-square inequality.** For any simple graph on $n\ge2$ vertices with
$m$ edges, the sum of the squared vertex degrees is at most $m(2m/(n-1)+n-2)$.

Source: D. de Caen, as stated in S. M. Cioabă, *Sums of powers of the degrees of a graph*,
[§1, eq. (2), p. 1959](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/06DM_DegSeq_jversion-2nls6sz.pdf#page=1). -/
public theorem deCaen_sum_degree_sq_le (hn : 2 ≤ Fintype.card V) :
    (∑ v, (G.degree v : ℝ) ^ 2) ≤ G.edgeFinset.card *
      (2 * G.edgeFinset.card / (Fintype.card V - 1 : ℝ) + Fintype.card V - 2) := by
  classical
  let n : ℝ := Fintype.card V
  let m : ℝ := G.edgeFinset.card
  let d (v : V) : ℝ := G.degree v
  let low : ℝ := G.minDegree
  have delta := G.spread_le hn
  have spread : G.maxDegree + 2 ≤ G.minDegree + Fintype.card V := by omega
  have high (v : V) : d v ≤ low + (n - 2) := by
    have h : G.degree v + 2 ≤ G.minDegree + Fintype.card V := by
      have := G.degree_le_maxDegree v; omega
    have hr : (G.degree v : ℝ) + 2 ≤ (G.minDegree : ℝ) + Fintype.card V := by exact_mod_cast h
    dsimp [d, low, n]; linarith
  -- Widen the degree range to width n - 2 even if the graph has isolated vertices.
  have nn := sum_nonneg (s := univ) (fun u _ => G.slack_nonneg (a := low)
    (fun v => by dsimp [low, d]; exact_mod_cast G.minDegree_le_degree v) high u)
  rw [total_slack] at nn
  have sumd : ∑ v, d v = 2 * m := by dsimp [d, m]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  change 0 ≤ (2 * m) * ((∑ v, d v) + (n - 1) * (low + (n - 2) - low)) -
    n * (∑ v, d v * d v) - (low + (n - 2) - low) * ∑ v, d v ^ 2 at nn
  rw [sumd] at nn; simp only [← sq] at nn
  have hn' : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn
  have pos : 0 < n - 1 := by linarith
  change (∑ v, d v ^ 2) ≤ m * (2 * m / (n - 1) + n - 2)
  apply (mul_le_mul_iff_left₀ pos).mp
  have cancel := div_mul_cancel₀ (2 * m) pos.ne'
  nlinarith only [nn, congrArg (m * ·) cancel]

/-- **Das's degree-square bound with Cioabă's equality cases.** For a connected finite simple
graph of order $n$, size $m$ and degree spread $s=\Delta-\delta$, one has
$\sum_v d(v)^2\le 2m(2m+(n-1)s)/(n+s)$. Equality holds exactly for regular graphs and for
graphs with a nonempty set of universal vertices whose complement is independent.

Source: S. M. Cioabă, *Sums of powers of the degrees of a graph*,
[§3, Remark 5, eq. (9), p. 1961](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/06DM_DegSeq_jversion-2nls6sz.pdf#page=3),
crediting the inequality to K. Ch. Das and correcting the equality claim using Theorem 3. -/
public theorem Connected.sum_degree_sq_le_with_equality (con : G.Connected) :
    let n : ℝ := Fintype.card V
    let m : ℝ := G.edgeFinset.card
    let s : ℝ := G.maxDegree - (G.minDegree : ℝ)
    let B := 2 * m * (2 * m + (n - 1) * s) / (n + s)
    (∑ v, (G.degree v : ℝ) ^ 2) ≤ B ∧ ((∑ v, (G.degree v : ℝ) ^ 2) = B ↔
      (∃ r, G.IsRegularOfDegree r) ∨ ∃ S : Finset V, S.Nonempty ∧
        (∀ v ∈ S, G.IsUniversal v) ∧ G.IsIndepSet (S : Set V)ᶜ) := by
  have := con.nonempty
  let n : ℝ := Fintype.card V
  let m : ℝ := G.edgeFinset.card
  let s : ℝ := G.maxDegree - (G.minDegree : ℝ)
  let q := ∑ v, (G.degree v : ℝ) ^ 2
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have ss : 0 ≤ s := sub_nonneg.mpr (by exact_mod_cast hv.trans_le (G.degree_le_maxDegree v))
  have np : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hp := add_pos_of_pos_of_nonneg np ss
  have t := con.degreePowerSum_le_with_equality G 1 (by norm_num)
  have h1 : G.degreePowerSum 1 = 2 * m := by
    simp only [degreePowerSum, Real.rpow_one, m]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp only [one_add_one_eq_two, Real.rpow_one, h1] at t
  have h2 : G.degreePowerSum 2 = q := by simp [degreePowerSum, q]
  rw [h2] at t
  change q ≤ (2 * m / n) * (2 * m + (n - 1) * s) - s / n * q ∧ (q = _ ↔ _) at t
  change q ≤ _ / (n + s) ∧ (q = _ / (n + s) ↔ _)
  rw [le_div_iff₀ hp, eq_div_iff hp.ne']
  let t₀ := 2 * m + (n - 1) * s
  have ident : n * (2 * m / n * t₀ - s / n * q - q) = 2 * m * t₀ - q * (n + s) := by
    field_simp; ring
  dsimp only [t₀] at ident
  constructor
  · have := mul_nonneg np.le (sub_nonneg.mpr t.1); linarith only [ident, this]
  · rw [← t.2]; constructor
    · intro h
      have hz : n * (2 * m / n * t₀ - s / n * q - q) = 0 := by
        dsimp only [t₀]; linarith only [h, ident]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left np.ne')).symm
    · intro h; rw [← h, sub_self, mul_zero] at ident; linarith only [ident]

open Matrix in
private lemma lap_spectrum_sum_sq [DecidableEq V] :
    (∑ i, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) =
      (∑ v, (G.degree v : ℝ) ^ 2) + 2 * G.edgeFinset.card := by
  classical
  have sm : ∑ v, (G.degree v : ℝ) = 2 * G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [← (G.isHermitian_lapMatrix ℝ).trace_sq_eq_sum_sq_eigenvalues, sq, lapMatrix,
    sub_mul, mul_sub, mul_sub]
  simp [trace, degMatrix, -SimpleGraph.mul_adjMatrix_apply, -SimpleGraph.adjMatrix_mul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, G.adjMatrix_mul_self_apply_self, sq,
    Finset.sum_add_distrib, sm]

open Matrix in
/-- **Second Laplacian spectral moment from degree squares.** For a finite simple graph of
order $n\ge2$ with $m$ edges, the sum of the squares of the eigenvalues of its unnormalized
Laplacian $D-A$, counted with multiplicities, is $2m+\sum_v d(v)^2$ and is at most
$m(2m/(n-1)+n)$.

Source: S. M. Cioabă, *Sums of powers of the degrees of a graph*,
[§1, eq. (2), p. 1959](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/06DM_DegSeq_jversion-2nls6sz.pdf#page=1),
for de Caen's degree-square inequality. The trace identity and spectral-moment bound are
not stated in the source and are proved here. -/
public theorem sum_sq_lapMatrix_eigenvalues_eq_and_le [DecidableEq V] (hn : 2 ≤ Fintype.card V) :
    let T := ∑ i, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2
    T = (∑ v, (G.degree v : ℝ) ^ 2) + 2 * G.edgeFinset.card ∧
      T ≤ G.edgeFinset.card *
        (2 * G.edgeFinset.card / (Fintype.card V - 1 : ℝ) + Fintype.card V) := by
  refine ⟨G.lap_spectrum_sum_sq, ?_⟩
  rw [lap_spectrum_sum_sq]; linarith [G.deCaen_sum_degree_sq_le hn]

end SimpleGraph
