/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Moore
public import MathlibExt.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.IntervalCases

/-!
# Necessary degrees of diameter-two Moore graphs

The diameter and girth assumptions force the common-neighbor numbers and regularity. On the
nonprincipal adjacency spectrum the equation is `x²+x=k−1`. Counting the two roots with
their multiplicities gives the Hoffman–Singleton restriction, not an existence criterion.

The short credits below refer to: P. Stankovski Wagner, *Less is Moore*, arXiv:2610.04815v1
(2026); S. Eberhard, V. Taranchuk and C. Timmons, *Examples of diameter-2 graphs with no triangle
or K₂,ₜ*, arXiv:2508.19646v1 (2025); and A. J. Hoffman and R. R. Singleton, *On Moore graphs with
diameters 2 and 3*, IBM J. Res. Develop. 4 (1960), 497–504 (not read; unverified).
-/
namespace SimpleGraph.MooreDegrees
open Finset Matrix
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
private lemma girth_five (h : MetaMathlibExt.IsMooreGraph G 2) : G.girth = 5 := h.2
private lemma no_three (h : MetaMathlibExt.IsMooreGraph G 2) {a b c : V} (ab : G.Adj a b) (bc :
    G.Adj b c) (ca : G.Adj c a) : False := by
  let w : G.Walk a a := .cons ab (.cons bc (.cons ca .nil))
  have cyc : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr; refine ⟨Walk.IsPath.mk' ?_, by simp [w]⟩
    change [b, c, a].Nodup; simp [bc.ne, ca.ne, ab.ne.symm]
  have bound := cyc.girth_le_length; rw [girth_five h] at bound; exact (by decide : ¬5 ≤ 3) bound
private lemma no_four (h : MetaMathlibExt.IsMooreGraph G 2) {a b c d : V} (ab : G.Adj a b) (bc :
    G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a) (ac : a ≠ c) (bd : b ≠ d) : False := by
  let w : G.Walk a a := .cons ab (.cons bc (.cons cd (.cons da .nil)))
  have cyc : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr; refine ⟨Walk.IsPath.mk' ?_, by simp [w]⟩
    change [b, c, d, a].Nodup; simp [bc.ne, cd.ne, da.ne, ab.ne.symm, ac.symm, bd]
  have bound := cyc.girth_le_length; rw [girth_five h] at bound; exact (by decide : ¬5 ≤ 4) bound

/-- **The unique two-step route.** Adjacent vertices in a diameter-two Moore graph have no
common neighbor, while distinct nonadjacent vertices have exactly one. This follows from the
metric definition, with no regularity assumption.

Source: A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3*, IBM J. Res.
Develop. 4 (1960), 497–504 (not read; unverified); Stankovski Wagner, [*Less is Moore*, §1, p.
1](https://arxiv.org/pdf/2610.04815v1#page=1) (2026), local Moore parameters. -/
public theorem local_routes (h : MetaMathlibExt.IsMooreGraph G 2) {a b : V} (ne : a ≠ b) :
    (G.Adj a b → G.commonNeighbors a b = ∅) ∧ (¬G.Adj a b → ∃! c, c ∈ G.commonNeighbors a b) := by
  constructor
  · intro adj
    apply Set.eq_empty_iff_forall_notMem.mpr; intro c cm; exact no_three h adj cm.2 cm.1.symm
  · intro no
    have diam : G.diam = 2 := h.1; have finite := ediam_ne_top_of_diam_ne_zero (G := G) (by omega)
    have le : G.edist a b ≤ 2 := by
      have bnd := edist_le_ediam (G := G) (u := a) (v := b)
      rw [← natCast_diam_eq_ediam_iff.mpr finite, diam] at bnd; exact bnd
    have non : (G.commonNeighbors a b).Nonempty := by
      by_contra! empty; exact le.not_gt (two_lt_edist_iff.mpr ⟨ne, no, empty⟩)
    obtain ⟨c, cm⟩ := non; refine ⟨c, cm, ?_⟩; intro d dm; by_contra dc
    exact no_four h dm.1 dm.2.symm cm.2 cm.1.symm ne dc

private lemma counts [DecidableRel G.Adj] (h : MetaMathlibExt.IsMooreGraph G 2) {u v : V} (ne :
    u ≠ v) : Fintype.card (G.commonNeighbors u v) = if G.Adj u v then 0 else 1 := by
  classical
  have facts := local_routes h ne; split
  · rename_i ed
    exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨a, m⟩ => Set.notMem_empty a (facts.1 ed ▸ m)⟩
  · rename_i no; obtain ⟨x, xm, only⟩ := facts.2 no
    exact Fintype.card_eq_one_iff.mpr ⟨⟨x, xm⟩, fun y => Subtype.ext (only y.val y.prop)⟩

private lemma square_entries [DecidableEq V] [DecidableRel G.Adj] (h :
    MetaMathlibExt.IsMooreGraph G 2) :
    (G.adjMatrix ℤ) ^ 2 = Matrix.diagonal (fun x => (G.degree x : ℤ)) + Gᶜ.adjMatrix ℤ := by
  classical
  ext u v; obtain rfl | ne := eq_or_ne u v
  · simp [pow_two, G.adjMatrix_mul_self_apply_self]
  · rw [G.adjMatrix_pow_apply_eq_card_walk, @Fintype.card_congr _ _
      (G.fintypeSetWalkLength u v 2) _ (G.walkLengthTwoEquivCommonNeighbors u v), counts h ne]
    simp [Matrix.diagonal, ne, adjMatrix_apply, compl_adj]
private lemma nonadj_degree [DecidableRel G.Adj] (h : MetaMathlibExt.IsMooreGraph G 2) {u v :
    V} (no : ¬G.Adj u v) : G.degree u = G.degree v := by
  classical
  let A := G.adjMatrix ℤ
  let J := Matrix.of (fun _ _ : V => (1 : ℤ)); let D := Matrix.diagonal (fun x => (G.degree x : ℤ))
  have eq : D + J = A ^ 2 + A + 1 := by
    change D + J = (G.adjMatrix ℤ) ^ 2 + G.adjMatrix ℤ + 1
    rw [square_entries h]
    have j := G.one_add_adjMatrix_add_compl_adjMatrix_eq_of_one ℤ
    rw [G.compl_adjMatrix_eq_adjMatrix_compl ℤ] at j
    change _ = J at j; rw [← j]; dsimp only [D]; abel
  -- Since D+J is a polynomial in the adjacency matrix, it commutes with A.
  -- At a nonedge both diagonal-matrix terms vanish, leaving the two degrees.
  have commute : A * (D + J) = (D + J) * A := by rw [eq]; noncomm_ring
  have same := congrArg (fun M : Matrix V V ℤ => M u v) commute
  simp only [mul_add, add_mul, Matrix.add_apply] at same
  change (A * D) u v + (A * J) u v = (D * A) u v + (J * A) u v at same
  have e0 : A u v = 0 := by simp [A, adjMatrix_apply, no]
  have z1 : (A * D) u v = 0 := by rw [Matrix.mul_diagonal]; simp [e0]
  have z2 : (D * A) u v = 0 := by rw [Matrix.diagonal_mul]; simp [e0]
  rw [z1, z2] at same; simpa [A, J] using same

private lemma pentagon (h : MetaMathlibExt.IsMooreGraph G 2) : cycleGraph 5 ⊑ G := by
  have non : ¬G.IsAcyclic := fun ac => by have := ac.girth_eq_zero; have := girth_five h; omega
  obtain ⟨a, w, cyc, len⟩ := exists_girth_eq_length.mpr non
  exact (cycleGraph_isContained_iff (by decide : 2 < 5)).mpr ⟨a, w, cyc, len.symm.trans
    (girth_five h)⟩

/-- **Strongly regular parameters forced by the Moore definition.** A finite graph with
diameter two and girth five is regular of a degree `k≥2`, has `k²+1` vertices, and has
common-neighbor parameters zero and one. Regularity is a conclusion, not a hypothesis.

Source: Eberhard, Taranchuk and Timmons, [§1, p. 1](https://arxiv.org/pdf/2508.19646v1#page=1)
(2025); Stankovski Wagner, [§1, p. 1, Eq. (1.1)](https://arxiv.org/pdf/2610.04815v1#page=1) (2026);
regularity derived here from the metric and girth. -/
public theorem parameters [DecidableRel G.Adj] (h : MetaMathlibExt.IsMooreGraph G 2) :
    ∃ k : ℕ, 2 ≤ k ∧ G.IsSRGWith (k ^ 2 + 1) k 0 1 := by
  classical
  obtain ⟨f⟩ := pentagon h; let k := G.degree (f 0)
  have d {i j : Fin 5} (ne : i ≠ j) (no : ¬(cycleGraph 5).Adj i j) : G.degree (f i) =
    G.degree (f j) := by
    apply nonadj_degree h; intro ed
    have mid : ∀ i j : Fin 5, i ≠ j → ¬(cycleGraph 5).Adj i j → ∃ a, (cycleGraph 5).Adj i a ∧
      (cycleGraph 5).Adj j a := by
      decide +kernel
    obtain ⟨a, ia, ja⟩ := mid i j ne no
    exact no_three h ed (f.toHom.map_rel ja) (f.toHom.map_rel ia).symm
  -- Distance-two pairs on the pentagon connect all five degree values.
  have eqDeg (i : Fin 5) : G.degree (f i) = k := by
    have link : ∀ i : Fin 5, i = 0 ∨ (i ≠ 0 ∧ ¬(cycleGraph 5).Adj i 0) ∨ ∃ j, i ≠ j ∧
      ¬(cycleGraph 5).Adj i j ∧ j ≠ 0 ∧ ¬(cycleGraph 5).Adj j 0 := by
      decide +kernel
    rcases link i with rfl | ⟨ne, no⟩ | ⟨j, ij, ni, j0, nj⟩; · rfl
    · exact d ne no
    · exact (d ij ni).trans (d j0 nj)
  have reg : G.IsRegularOfDegree k := by
    intro v; by_cases adj : G.Adj v (f 0)
    · have no : ¬G.Adj v (f 1) := fun other => no_three h adj (f.toHom.map_rel (by decide :
        (cycleGraph 5).Adj 0 1)) other.symm
      exact (nonadj_degree h no).trans (eqDeg 1)
    · exact nonadj_degree h adj
  have two : 2 ≤ k := by
    have sub : ({f 1, f 4} : Finset V) ⊆ G.neighborFinset (f 0) := by
      intro x m; rcases mem_insert.mp m with rfl | m
      · exact (G.mem_neighborFinset ..).mpr (f.toHom.map_rel (by decide : (cycleGraph 5).Adj 0 1))
      · obtain rfl := mem_singleton.mp m
        exact (G.mem_neighborFinset ..).mpr (f.toHom.map_rel (by decide : (cycleGraph 5).Adj 0 4))
    have neq : f 1 ≠ f 4 := f.injective.ne (by decide : (1 : Fin 5) ≠ 4)
    have bound := card_le_card sub; rw [card_pair neq] at bound; exact bound
  have sr : G.IsSRGWith (Fintype.card V) k 0 1 := ⟨rfl, reg, fun a b ed =>
    by rw [counts h ed.ne]; simp [ed], fun _ _ ne no => by rw [counts h ne]; simp [no]⟩
  have positive := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨f 0⟩)
  have par := sr.param_eq G positive; have lt := G.degree_lt_card_verts (f 0); change k < _ at lt
  have pr : k * (k - 1) = Fintype.card V - k - 1 := by simpa using par
  have add : k - 1 + 1 = k := by omega
  have mul := congrArg (k * ·) add; rw [Nat.mul_add, Nat.mul_one] at mul
  have num : Fintype.card V = k ^ 2 + 1 := by rw [pow_two]; omega
  exact ⟨k, two, num ▸ sr⟩

/-- **The two possible nonprincipal eigenvalues.** For a Moore degree `k≥2`, the two signs
give the distinct real roots of `x²+x=k−1`. The formula is defined for every natural `k`,
but at `k=0` the discriminant is negative and it does not give roots of that quadratic.

Source: Stankovski Wagner, [§1, p. 1](https://arxiv.org/pdf/2610.04815v1#page=1) (2026), strongly
regular parameters; the roots are derived from the adjacency equation. -/
@[expose] public noncomputable def root (k : ℕ) (plus : Bool) : ℝ :=
  (-1 + (if plus then 1 else -1) * Real.sqrt (4 * (k : ℝ) - 3)) / 2
private lemma root_quad {k : ℕ} (two : 2 ≤ k) (b : Bool) : (root k b) ^ 2 + root k b =
    (k : ℝ) - 1 := by
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast two
  have h := Real.sq_sqrt (show 0 ≤ 4 * (k : ℝ) - 3 by linarith)
  cases b <;> simp [root] <;> nlinarith
private lemma roots {x : ℝ} {k : ℕ} (two : 2 ≤ k) (quad : x ^ 2 + x = k - 1) :
    x = root k true ∨ x = root k false := by
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast two
  have h := Real.sq_sqrt (show 0 ≤ 4 * (k : ℝ) - 3 by linarith)
  have prod : (x - root k true) * (x - root k false) = 0 := by
    change (x - (-1 + 1 * Real.sqrt (4 * (k : ℝ) - 3)) / 2) * (x - (-1 + (-1) * Real.sqrt (4 *
      (k : ℝ) - 3)) / 2) = 0
    linear_combination quad - h / 4
  exact (mul_eq_zero.mp prod).imp sub_eq_zero.mp sub_eq_zero.mp
private lemma trace_square [DecidableEq V] {A : Matrix V V ℂ} (h : A.IsHermitian) :
    (A ^ 2).trace = ∑ i, (h.eigenvalues i : ℂ) ^ 2 := by
  classical
  conv_lhs => rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  rfl
private lemma tally {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (x : ℝ) :
    (∑ i : α, if P i then x else 0) = ((univ.filter P).card : ℝ) * x := by rw [← sum_filter]; simp
private noncomputable def factor (x : ℝ) : Polynomial ℂ := Polynomial.X - Polynomial.C (x : ℂ)

/-- **Actual adjacency spectrum and its trace constraint.** For the Moore parameters, the
principal eigenvalue `k` has multiplicity one. The characteristic polynomial factors with
the two nonprincipal roots, whose multiplicities `f,g` add to `k²` and satisfy the indicated
signed square-root equation. All multiplicities come from the graph, not from an assumed
parameter-feasibility certificate.

Source: A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3*, IBM J. Res.
Develop. 4 (1960), 497–504 (not read; unverified); Stankovski Wagner, [§1, p.
1](https://arxiv.org/pdf/2610.04815v1#page=1) (2026), spectral consequences derived from the
parameters. -/
public theorem spectrum [DecidableRel G.Adj] [DecidableEq V] {k : ℕ} (two : 2 ≤ k)
    (s : G.IsSRGWith (k ^ 2 + 1) k 0 1) : ∃ f g : ℕ,
    f + g = k ^ 2 ∧ ((f : ℝ) - g) * Real.sqrt (4 * (k : ℝ) - 3) = (k : ℝ) * (k - 2) ∧
    (G.adjMatrix ℂ).charpoly = (Polynomial.X - Polynomial.C (k : ℂ)) *
      (Polynomial.X - Polynomial.C (root k true : ℂ)) ^ f *
      (Polynomial.X - Polynomial.C (root k false : ℂ)) ^ g := by
  classical
  let A := G.adjMatrix ℂ
  let h : A.IsHermitian := G.isHermitian_adjMatrix ℂ; let ev := h.eigenvalues
  have quad (i : V) (ne : ev i ≠ k) : (ev i) ^ 2 + ev i = (k : ℝ) - 1 := by
    have eig : Module.End.HasEigenvalue A.toLin' (ev i : ℂ) := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', h.charpoly_eq,
        Polynomial.IsRoot.def, Polynomial.eval_prod]
      apply prod_eq_zero (mem_univ i); simp [ev]
    have e := s.nonprincipal_eigenvalue_quadratic (x := (ev i : ℂ)) (by exact_mod_cast ne) eig
    norm_num at e; have realEq : (ev i) ^ 2 = -ev i + (k : ℝ) - 1 := by
      exact_mod_cast (by linear_combination e : (ev i : ℂ) ^ 2 = -(ev i : ℂ) + (k : ℂ) - 1)
    linarith
  have sum₁ : ∑ i, ev i = 0 := by
    have eq : A.trace = ∑ i, (ev i : ℂ) := by
      change A.trace = ∑ i, (h.eigenvalues i : ℂ)
      conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
        Unitary.coe_star_mul_self, one_mul, trace_diagonal]
      rfl
    rw [show A.trace = 0 from G.trace_adjMatrix ℂ] at eq
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_zero] using eq.symm
  have sum₂ : ∑ i, (ev i) ^ 2 = (Fintype.card V : ℝ) * k := by
    have eq := trace_square h; have lhs : (A ^ 2).trace = (Fintype.card V : ℂ) * k := by
      simp only [A, Matrix.trace, pow_two, Matrix.diag_apply, G.adjMatrix_mul_self_apply_self,
        s.regular.degree_eq, sum_const, card_univ, nsmul_eq_mul]
    rw [lhs] at eq
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_natCast] using eq.symm
  let P (i : V) := ev i = (k : ℝ)
  let U (i : V) := ¬P i ∧ ev i = root k true; let L (i : V) := ¬P i ∧ ev i ≠ root k true
  let p := (univ.filter P).card; let f := (univ.filter U).card; let g := (univ.filter L).card
  have splitReal (F : ℝ → ℝ) : ∑ i, F (ev i) = (p : ℝ) * F k + (f : ℝ) * F (root k true) +
    (g : ℝ) * F
    (root k false) := by
    unfold p f g; simp only [← tally, ← sum_add_distrib]; apply sum_congr rfl; intro i _
    by_cases m : P i
    · simp [U, L, m, show ev i = (k : ℝ) from m]
    · rcases roots two (quad i m) with u | l
      · simp [U, L, m, u]
      · by_cases u : ev i = root k true
        · simp [U, L, m, u]
        · have n := u; rw [l] at n; simp [U, L, m, l, n]
  have nR : (Fintype.card V : ℝ) = (k : ℝ) ^ 2 + 1 := by exact_mod_cast s.card
  have cnt := splitReal (fun _ => 1); simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at cnt
  have t₁ := splitReal id; simp only [id_eq] at t₁; rw [sum₁] at t₁
  have t₂ := splitReal (fun z => z ^ 2); rw [sum₂] at t₂
  have qp := root_quad two true; have qm := root_quad two false
  -- Sum x²+x−(k−1) across the spectrum. It vanishes at both restricted
  -- roots, and equals k²+1 at the principal eigenvalue.
  have one : (p : ℝ) * ((k : ℝ) ^ 2 + 1) = (k : ℝ) ^ 2 + 1 := by
    linear_combination t₁.symm + t₂.symm - (k - 1 : ℝ) * cnt.symm - (f : ℝ) * qp - (g : ℝ) * qm + nR
  have p_one : p = 1 := by
    have e : (p : ℝ) = 1 := by
      apply mul_right_cancel₀ (show (k : ℝ) ^ 2 + 1 ≠ 0 by positivity); simpa using one
    exact_mod_cast e
  rw [p_one] at cnt t₁; push_cast at cnt t₁; have totalR : (f : ℝ) + g = (k : ℝ) ^ 2 := by linarith
  have total : f + g = k ^ 2 := by exact_mod_cast totalR
  refine ⟨f, g, total, ?_, ?_⟩
  · simp [root] at t₁; nlinarith
  · have char := h.charpoly_eq; change A.charpoly = ∏ i, factor (ev i) at char; rw [char]
    have term (i : V) : factor (ev i) = (if P i then factor k else 1) * (if U i then factor
      (root k true) else 1) * (if L i then factor (root k false) else 1) := by
      by_cases m : P i
      · simp [U, L, m, show ev i = (k : ℝ) from m]
      · rcases roots two (quad i m) with u | l
        · simp [U, L, m, u]
        · by_cases u : ev i = root k true
          · simp [U, L, m, u]
          · have n := u; rw [l] at n; simp [U, L, m, l, n]
    simp only [term, prod_mul_distrib, ← prod_filter, prod_const]
    change factor k ^ p * factor (root k true) ^ f * factor (root k false) ^ g = _
    rw [p_one, pow_one]; rfl

/-- **An integral spectral gap divides fifteen.** Except at degree two, the multiplicity
imbalance is nonzero. The trace therefore makes the square root of `4k−3` rational, hence an
integer. The resulting positive integer divides 15; merely being a square discriminant is
not enough.

Source: A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3*, IBM J. Res.
Develop. 4 (1960), 497–504 (not read; unverified); Stankovski Wagner, [§1, p.
1](https://arxiv.org/pdf/2610.04815v1#page=1) (2026), arithmetic obstruction derived from the degree
theorem's spectral equations. -/
public theorem gap_dvd_fifteen {k f g : ℕ} (large : 2 < k)
    (tr : ((f : ℝ) - g) * Real.sqrt (4 * (k : ℝ) - 3) = (k : ℝ) * (k - 2)) :
    ∃ a : ℕ, 0 < a ∧ a ^ 2 + 3 = 4 * k ∧ a ∣ 15 := by
  let d := 4 * k - 3; have dr : (d : ℝ) = 4 * (k : ℝ) - 3 := by
    dsimp [d]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have pos : 0 < (k : ℝ) * ((k : ℝ) - 2) := by
    have gt : (2 : ℝ) < k := by exact_mod_cast large
    exact mul_pos (by linarith) (by linarith)
  have nz : (f : ℝ) - (g : ℝ) ≠ 0 := by intro z; rw [z, zero_mul] at tr; linarith
  let q : ℚ := (k : ℚ) * (k - 2) / ((f : ℚ) - g)
  have rat : Real.sqrt (d : ℝ) = (q : ℝ) := by
    dsimp [q]; push_cast; apply (eq_div_iff nz).mpr; rw [dr, mul_comm]; exact tr
  have square : IsSquare d := by
    by_contra no; exact (irrational_sqrt_natCast_iff.mpr no) ⟨q, rat.symm⟩
  obtain ⟨a, ha⟩ := square; have sq : a ^ 2 + 3 = 4 * k := by dsimp [d] at ha; rw [pow_two]; omega
  have sr : Real.sqrt (4 * (k : ℝ) - 3) = a := by
    rw [← dr, ha, Nat.cast_mul, ← pow_two, Real.sqrt_sq (by positivity)]
  rw [sr] at tr
  have z : ((f : ℤ) - g) * a = (k : ℤ) * (k - 2) := by exact_mod_cast tr
  have az : (a : ℤ) ^ 2 = 4 * (k : ℤ) - 3 := by
    have e : (a : ℤ) ^ 2 + 3 = 4 * (k : ℤ) := by exact_mod_cast sq
    omega
  -- With a²=4k−3, the identity (a²+3)(a²−5)=16k(k−2) leaves
  -- residue −15 modulo a. The trace makes the right side divisible by a.
  have dv : (a : ℤ) ∣ 15 := by
    refine ⟨(a : ℤ) * (a ^ 2 - 2) - 16 * ((f : ℤ) - g), ?_⟩
    calc (15 : ℤ) = (a : ℤ) ^ 2 * (a ^ 2 - 2) - 16 * ((k : ℤ) * (k - 2)) := by rw [az]; ring
         _ = _ := by rw [← z]; ring
  have ap : 0 < a := by
    by_contra! zero; have e : a = 0 := by omega
    rw [e] at sq; simp at sq; omega
  exact ⟨a, ap, sq, by exact_mod_cast dv⟩

/-- **Hoffman–Singleton arithmetic sieve.** The trace equation with natural multiplicities
allows only degrees `2,3,7,57`. At degree two the two irrational roots have equal multiplicity;
the other cases come from the positive divisors of 15. The sieve is necessary only.

Source: A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3*, IBM J. Res.
Develop. 4 (1960), 497–504 (not read; unverified); Stankovski Wagner, [§1, p.
1](https://arxiv.org/pdf/2610.04815v1#page=1) (2026). -/
public theorem degree_sieve {k f g : ℕ} (two : 2 ≤ k)
    (tr : ((f : ℝ) - g) * Real.sqrt (4 * (k : ℝ) - 3) = (k : ℝ) * (k - 2)) :
    k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57 := by
  by_cases e : k = 2; · exact Or.inl e
  obtain ⟨a, _, sq, dv⟩ := gap_dvd_fifteen (show 2 < k by omega) tr
  have bound := Nat.le_of_dvd (by decide : 0 < 15) dv
  interval_cases a <;> norm_num at sq dv <;> omega

/-- **Hoffman–Singleton theorem for diameter two.** A finite simple graph of diameter two
and girth five has strongly regular parameters `(k²+1,k,0,1)`, and `k` must be one of 2, 3,
7 or 57. This is an implication from a graph; no realization of the parameter sets is claimed.

Source: A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3*, IBM J. Res.
Develop. 4 (1960), 497–504 (not read; unverified); S. Eberhard, V. Taranchuk and C. Timmons,
[*Examples of diameter-2 graphs with no triangle or K₂,ₜ*, §1, p.
1](https://arxiv.org/pdf/2508.19646v1#page=1) (2025); P. Stankovski Wagner, [*Less is Moore*, §1, p.
1](https://arxiv.org/pdf/2610.04815v1#page=1) (2026). -/
public theorem hoffman_singleton [DecidableRel G.Adj] (h : MetaMathlibExt.IsMooreGraph G 2) :
    ∃ k : ℕ, G.IsSRGWith (k ^ 2 + 1) k 0 1 ∧ (k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57) := by
  classical
  obtain ⟨k, two, s⟩ := parameters h
  obtain ⟨f, g, _, tr, _⟩ := spectrum two s; exact ⟨k, s, degree_sieve two tr⟩

/-- **Only four spectral multiplicity profiles survive.** The tuple consists of the degree
and the multiplicities of the larger and smaller restricted eigenvalues. In particular, if
a degree-57 graph met the hypotheses, its two restricted multiplicities would be 1729 and
1520. No graph is constructed or assumed to exist for that row.

Source: Stankovski Wagner, [§1, p. 1](https://arxiv.org/pdf/2610.04815v1#page=1) (2026);
multiplicities derived from the trace and order for the necessary Hoffman–Singleton degrees. -/
public theorem profiles {k f g : ℕ} (two : 2 ≤ k) (total : f + g = k ^ 2)
    (tr : ((f : ℝ) - g) * Real.sqrt (4 * (k : ℝ) - 3) = (k : ℝ) * (k - 2)) :
    (k, f, g) ∈ ([(2, 2, 2), (3, 5, 4), (7, 28, 21), (57, 1729, 1520)] : List (ℕ × ℕ × ℕ)) := by
  rcases degree_sieve two tr with rfl | rfl | rfl | rfl
  · norm_num at tr total
    have same : f = g := by exact_mod_cast (sub_eq_zero.mp tr)
    have ef : f = 2 := by omega
    have eg : g = 2 := by omega
    simp [ef, eg]
  · norm_num at tr total
    rw [show Real.sqrt 9 = 3 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr
      (by norm_num)] at tr
    have diff : (f : ℤ) - g = 1 := by exact_mod_cast (by linarith : (f : ℝ) - g = 1)
    have ef : f = 5 := by omega
    have eg : g = 4 := by omega
    simp [ef, eg]
  · norm_num at tr total
    rw [show Real.sqrt 25 = 5 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr
      (by norm_num)] at tr
    have diff : (f : ℤ) - g = 7 := by exact_mod_cast (by linarith : (f : ℝ) - g = 7)
    have ef : f = 28 := by omega
    have eg : g = 21 := by omega
    simp [ef, eg]
  · norm_num at tr total
    rw [show Real.sqrt 225 = 15 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num)
      (by norm_num)).mpr (by norm_num)] at tr
    have diff : (f : ℤ) - g = 209 := by exact_mod_cast (by linarith : (f : ℝ) - g = 209)
    have ef : f = 1729 := by omega
    have eg : g = 1520 := by omega
    simp [ef, eg]

/-- **Integer-only multiplicity check.** Test the total multiplicity and the squared trace
equation, retaining the sign of the imbalance. A passing row describes spectral arithmetic,
not a graph. No floating-point eigenvalue or square-root calculation is used.

Source: Eberhard, Taranchuk and Timmons, [§1, p. 1](https://arxiv.org/pdf/2508.19646v1#page=1)
(2025), necessary-degree theorem; integer certificate derived here. -/
@[expose] public def check (k f g : ℕ) := decide (2 ≤ k ∧ f + g = k ^ 2 ∧ g ≤ f ∧
  (f - g) ^ 2 * (4 * k - 3) = (k * (k - 2)) ^ 2)

/-- **The integer certificate preserves the unsquared trace equation.** The sign check
prevents interchanging unequal multiplicities after squaring. This equivalence concerns only
the numerical equations, never their sufficiency for graph realization.

Source: Stankovski Wagner, [§1, p. 1](https://arxiv.org/pdf/2610.04815v1#page=1) (2026), arithmetic
form of the necessary spectral restrictions. -/
public theorem check_iff (k f g : ℕ) : check k f g = true ↔ 2 ≤ k ∧ f + g = k ^ 2 ∧
    ((f : ℝ) - g) * Real.sqrt (4 * (k : ℝ) - 3) = (k : ℝ) * (k - 2) := by
  rw [check, decide_eq_true_eq]; constructor
  · rintro ⟨two, t, le, eq⟩; refine ⟨two, t, ?_⟩
    have pos : 0 ≤ 4 * (k : ℝ) - 3 := by
      have b : (2 : ℝ) ≤ k := by exact_mod_cast two
      linarith
    have cast := congrArg (fun x : ℕ => (x : ℝ)) eq
    push_cast [Nat.cast_sub le, Nat.cast_sub two, Nat.cast_sub (show 3 ≤ 4 * k by omega)] at cast
    have eql : (((f : ℝ) - g) * Real.sqrt (4 * (k : ℝ) - 3)) ^ 2 = ((k : ℝ) * (k - 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt pos]; exact cast
    have l : (0 : ℝ) ≤ (f : ℝ) - g := by exact sub_nonneg.mpr (by exact_mod_cast le)
    have r : (0 : ℝ) ≤ (k : ℝ) - 2 := by exact sub_nonneg.mpr (by exact_mod_cast two)
    exact (sq_eq_sq₀ (mul_nonneg l (Real.sqrt_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) r)).mp eql
  · rintro ⟨two, t, tr⟩
    have more := profiles two t tr
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at more
    rcases more with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl,
      rfl⟩ <;> decide

/-- **Certified characteristic-polynomial profile for a Moore graph.** Starting with the
metric and girth assumptions, obtain the actual strongly regular parameters and the complete
factorization, together with an integer-checkable witness for the multiplicities. The index
triple only certifies necessary conditions.

Source: Eberhard–Taranchuk–Timmons, [§1, p. 1](https://arxiv.org/pdf/2508.19646v1#page=1) (2025);
conditional spectral profile derived here. -/
public theorem certified_profile [DecidableRel G.Adj] [DecidableEq V] (h :
    MetaMathlibExt.IsMooreGraph G 2) : ∃ k f g : ℕ,
    G.IsSRGWith (k ^ 2 + 1) k 0 1 ∧ check k f g = true ∧
    (G.adjMatrix ℂ).charpoly = (Polynomial.X - Polynomial.C (k : ℂ)) * (Polynomial.X - Polynomial.C
      (root k true : ℂ)) ^ f * (Polynomial.X - Polynomial.C (root k false : ℂ)) ^ g := by
  obtain ⟨k, two, s⟩ := parameters h; obtain ⟨f, g, t, tr, c⟩ := spectrum two s
  exact ⟨k, f, g, s, (check_iff ..).mpr ⟨two, t, tr⟩, c⟩

end SimpleGraph.MooreDegrees
