/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.MeyerWallachEntanglement
public import QuantumInfo.States.Mixed.MState
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Finset.Max

/-!
# Polygon inequalities for one-qubit reduced states

## i. One-qubit reductions and the polygon inequalities

A finite nonempty family of qubit density matrices can be obtained as the one-site marginals of a single pure
state exactly when no smaller eigenvalue exceeds the sum of the others.

## ii. Proof

The necessity argument here uses a finite union bound in local eigenbases: the probability of
all other sites giving their dominant outcome is at most the larger eigenvalue at the chosen site.
For the converse, lay out intervals of lengths twice the proposed eigenvalues so every active
site has a partner. The endpoints give a finite table on even-parity bitstrings, with the desired
one-site populations. Square roots of the probabilities are amplitudes of a single pure state:
a one-bit change reverses parity, so each local coherence is zero. Local changes of basis then
recover specified density matrices, including in the degenerate cases.
-/

noncomputable section
open Matrix WithLp
open scoped Matrix ComplexOrder
namespace PhyslibExt.QuantumInfo.MarginalPolygons

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Computational strings of the qubits. -/
private abbrev Bits (ι : Type*) := ι → Fin 2
/-- Strings off the distinguished site. -/
private abbrev Rest (i : ι) := {j : ι // j ≠ i} → Fin 2
/-- Restore the distinguished coordinate. -/
private abbrev join (i : ι) (a : Fin 2) (r : Rest i) := (Equiv.funSplitAt i (Fin 2)).symm (a, r)
/-- The two-row matrix of amplitudes across the cut at $i$. -/
private def cut (v : Bits ι → ℂ) (i : ι) : Matrix (Fin 2) (Rest i) ℂ := of fun a r ↦ v (join i a r)

/-- **One-qubit reduced state.** Retain site $i$ of a pure many-qubit state and trace out all
other sites. The index $i$ need not be the first qubit.

Source: A. Higuchi, A. Sudbery and J. Szulc, *One-qubit reduced states of a pure many-qubit
state: polygon inequalities*, Phys. Rev. Lett. 90 (2003), 107902,
[DOI](https://doi.org/10.1103/PhysRevLett.90.107902), read in arXiv:quant-ph/0209085v2,
[Eq. (2), p. 1](https://arxiv.org/pdf/quant-ph/0209085v2#page=1). -/
public abbrev marginal (ψ : Ket (ι → Fin 2)) (i : ι) : MState (Fin 2) :=
  MeyerWallach.oneSiteStateOfSplit ψ (Equiv.funSplitAt i (Fin 2)).symm

private lemma marginal_mat (ψ : Ket (Bits ι)) (i : ι) :
    (marginal ψ i).m = cut ψ.vec i * (cut ψ.vec i)ᴴ := by
  ext a b; change (∑ r : Rest i, (MState.pure ψ).m (join i a r) (join i b r)) = _
  simp [cut, Matrix.mul_apply, MState.pure_apply, Ket.apply]

private lemma split_sum {α : Type*} [AddCommMonoid α] (i : ι) (f : Bits ι → α) :
    ∑ b, f b = ∑ a, ∑ r : Rest i, f (join i a r) := by
  rw [← Fintype.sum_prod_type (fun p : Fin 2 × Rest i ↦ f (join i p.1 p.2))]
  exact (Equiv.sum_comp (Equiv.funSplitAt i (Fin 2)).symm f).symm

omit [Fintype ι] in
private lemma here (i : ι) (a : Fin 2) (r : Rest i) : join i a r i = a := by simp [join]
omit [Fintype ι] in
private lemma away (i : ι) (a : Fin 2) (r : Rest i) (j : {k // k ≠ i}) :
    join i a r j = r j := by simp [join, j.2]

/-- Diagonal qubit matrix with smaller population in the second position. -/
private def D (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1 - (x : ℂ), (x : ℂ)]

/-- **Smaller eigenvalue of a qubit state.** Take the minimum of its two Hermitian eigenvalues,
counted with multiplicity, so a maximally mixed qubit has value $1/2$.

Source: A. Higuchi, A. Sudbery and J. Szulc, *One-qubit reduced states of a pure many-qubit
state: polygon inequalities*, Phys. Rev. Lett. 90 (2003), 107902,
[DOI](https://doi.org/10.1103/PhysRevLett.90.107902), read in arXiv:quant-ph/0209085v2,
[Eq. (2), p. 1](https://arxiv.org/pdf/quant-ph/0209085v2#page=1). -/
@[expose] public def smaller (ρ : MState (Fin 2)) : ℝ :=
  min (ρ.M.H.eigenvalues 0) (ρ.M.H.eigenvalues 1)

private lemma eigen_sum (ρ : MState (Fin 2)) : ρ.M.H.eigenvalues 0 + ρ.M.H.eigenvalues 1 = 1 := by
  have e := congrArg Complex.re ρ.M.H.trace_eq_sum_eigenvalues
  rw [Fin.sum_univ_two] at e; simpa [ρ.tr'] using e.symm

private lemma smaller_diag (ρ : MState (Fin 2)) (x : ℝ) (hx : x ≤ 1 / 2) (h : ρ.m = D x) :
    smaller ρ = x := by
  have t := eigen_sum ρ
  have e := ρ.M.H.det_eq_prod_eigenvalues
  change ρ.m.det = _ at e; rw [h, D, det_diagonal, Fin.prod_univ_two, Fin.prod_univ_two] at e
  change (1 - (x : ℂ)) * x = _ at e
  have prod : (1 - x) * x = ρ.M.H.eigenvalues 0 * ρ.M.H.eigenvalues 1 := by
    apply Complex.ofReal_injective; push_cast; exact e
  have z : (ρ.M.H.eigenvalues 0 - x) * (ρ.M.H.eigenvalues 1 - x) = 0 := by nlinarith
  unfold smaller; rcases mul_eq_zero.mp z with a | a <;> rw [min_def] <;> split_ifs <;> linarith

private lemma basis (ρ : MState (Fin 2)) : ∃ U : unitaryGroup (Fin 2) ℂ,
    U.val * ρ.m * U.valᴴ = D (smaller ρ) := by
  let V := ρ.M.H.eigenvectorUnitary
  have diag : V.valᴴ * ρ.m * V.val = diagonal (fun i ↦ (ρ.M.H.eigenvalues i : ℂ)) :=
    by
      have e := ρ.M.H.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at e; exact e
  let u := ρ.M.H.eigenvalues 0; let v := ρ.M.H.eigenvalues 1
  have sum : u + v = 1 := eigen_sum ρ
  by_cases hv : v ≤ u
  · refine ⟨star V, ?_⟩; change V.valᴴ * ρ.m * V.valᴴᴴ = _; rw [conjTranspose_conjTranspose, diag]
    change diagonal _ = D (min u v); rw [min_eq_right hv]; unfold D; congr 1; funext i; fin_cases i
    · change (u : ℂ) = 1 - (v : ℂ); exact_mod_cast (show u = 1 - v by linarith)
    · rfl
  · let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    have xx : X ∈ unitaryGroup (Fin 2) ℂ := by
      rw [mem_unitaryGroup_iff]; ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    refine ⟨(⟨X, xx⟩ : unitaryGroup (Fin 2) ℂ) * star V, ?_⟩
    change X * V.valᴴ * ρ.m * (X * V.valᴴ)ᴴ = D (min u v)
    have e : X * V.valᴴ * ρ.m * (X * V.valᴴ)ᴴ = X * (V.valᴴ * ρ.m * V.val) * Xᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    have ev : (ρ.M.H.eigenvalues 1 : ℂ) = 1 - (u : ℂ) := by
      exact_mod_cast (show v = 1 - u by linarith)
    rw [e, diag, min_eq_left (le_of_not_ge hv)]; ext i j; fin_cases i <;> fin_cases j
    all_goals first
      | solve | simp [X, D, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply,
          vecMul, dotProduct, u]
      | simpa [X, D, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct]
          using ev

/-- Tensor product of finite local coordinate changes. -/
private def tensor (U : ι → unitaryGroup (Fin 2) ℂ) : unitaryGroup (Bits ι) ℂ :=
  ⟨of fun x y ↦ ∏ i, (U i).val (x i) (y i), by
    rw [mem_unitaryGroup_iff]; ext x y
    have row (i) : ∑ z, (U i).val (x i) z * star ((U i).val (y i) z) =
        if x i = y i then 1 else 0 := congrFun₂ (mem_unitaryGroup_iff.mp (U i).2) (x i) (y i)
    simp only [Matrix.mul_apply, Matrix.star_apply, of_apply, star_prod, ← Finset.prod_mul_distrib,
      Matrix.one_apply, funext_iff]
    rw [← Fintype.prod_sum (fun i z ↦ (U i).val (x i) z * star ((U i).val (y i) z))]
    simp_rw [row]; exact Fintype.prod_boole⟩

private lemma local_cut (U : ι → unitaryGroup (Fin 2) ℂ) (v : Bits ι → ℂ) (i : ι) :
    cut ((tensor U).val *ᵥ v) i =
      (U i).val * cut v i * (tensor (fun k : {j // j ≠ i} ↦ U k)).valᵀ := by
  ext a r; change ∑ b, (∏ j, (U j).val (join i a r j) (b j)) * v b = _
  let f (b : Bits ι) := (∏ j, (U j).val (join i a r j) (b j)) * v b
  change ∑ b, f b = _; rw [split_sum i f]
  have term (b : Fin 2) (p : Rest i) : f (join i b p) =
      (U i).val a b * (∏ j : {j // j ≠ i}, (U j.val).val (r j) (p j)) * v (join i b p) := by
    unfold f; rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]; simp_rw [here, away]
  simp_rw [term]; simp [cut, tensor, Matrix.mul_apply, mul_comm, mul_assoc]
  simp [Function.swap, mul_add, Finset.sum_add_distrib, mul_left_comm]

private lemma rotate (U : ι → unitaryGroup (Fin 2) ℂ) (ψ : Ket (Bits ι)) :
    ∃ φ : Ket (Bits ι), ∀ i, (marginal φ i).m = (U i).val * (marginal ψ i).m * (U i).valᴴ := by
  let W := (tensor U).val; let v := W *ᵥ ψ.vec
  have norm : ∑ b, ‖v b‖ ^ 2 = 1 := by
    have ip (x : Bits ι → ℂ) : star x ⬝ᵥ x = ((∑ b, ‖x b‖ ^ 2 : ℝ) : ℂ) := by
      simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
    apply Complex.ofReal_injective; rw [← ip]; change star (W *ᵥ ψ.vec) ⬝ᵥ W *ᵥ ψ.vec = _
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul,
      show Wᴴ * W = 1 from mem_unitaryGroup_iff'.mp (tensor U).2,
      vecMul_one, ip, ψ.normalized', Complex.ofReal_one]
  refine ⟨⟨v, norm⟩, fun i ↦ ?_⟩; rw [marginal_mat, marginal_mat]
  change cut ((tensor U).val *ᵥ ψ.vec) i * (cut ((tensor U).val *ᵥ ψ.vec) i)ᴴ = _
  let T := (tensor (fun k : {j // j ≠ i} ↦ U k)).valᵀ
  have hT : T * Tᴴ = 1 := mem_unitaryGroup_iff.mp (transpose_mem_unitaryGroup_iff.mpr (tensor _).2)
  rw [local_cut]; change ((U i).val * cut ψ.vec i * T) * ((U i).val * cut ψ.vec i * T)ᴴ = _
  rw [conjTranspose_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc T Tᴴ _, hT, Matrix.one_mul]

private lemma energy {κ : Type*} [Fintype κ] (v : κ → ℂ) :
    star v ⬝ᵥ v = ((∑ b, ‖v b‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]

-- In a local eigenbasis the chosen column has squared norm bounded by the larger eigenvalue.
private lemma column_le {κ : Type*} [Fintype κ] (A : Matrix (Fin 2) κ ℂ) (x : ℝ) (hx : x ≤ 1 / 2)
    (h : A * Aᴴ = D x) (k : κ) : (∑ a, ‖A a k‖ ^ 2) ≤ 1 - x := by
  let c := A.col k; let q := ∑ a, ‖c a‖ ^ 2
  have sq : (Aᴴ *ᵥ c) k = (q : ℂ) := energy c
  have eq : star (Aᴴ *ᵥ c) ⬝ᵥ (Aᴴ *ᵥ c) = star c ⬝ᵥ (D x *ᵥ c) := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, conjTranspose_conjTranspose, h,
      ← dotProduct_mulVec]
  have e := congrArg Complex.re eq; rw [energy] at e
  have terms : ∑ i, ‖(Aᴴ *ᵥ c) i‖ ^ 2 = (1 - x) * ‖c 0‖ ^ 2 + x * ‖c 1‖ ^ 2 := by
    change (∑ b, ‖(Aᴴ *ᵥ c) b‖ ^ 2) = _ at e
    rw [e]
    simp [D, mulVec, dotProduct, Fin.sum_univ_two, diagonal_apply, Complex.mul_re, Complex.mul_im,
      Complex.sq_norm, Complex.normSq_apply]; ring
  have one := Finset.single_le_sum (s := Finset.univ) (f := fun i ↦ ‖(Aᴴ *ᵥ c) i‖ ^ 2)
    (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k)
  rw [sq, Complex.norm_real, Real.norm_eq_abs, sq_abs, terms] at one
  change q ≤ 1 - x; have qv : q = ‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 := Fin.sum_univ_two _
  have bound : q * q ≤ (1 - x) * q := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * x by linarith) (sq_nonneg ‖c 1‖)]
  by_cases pos : 0 < q
  · exact le_of_mul_le_mul_right bound pos
  · linarith

private lemma mass (ψ : Ket (Bits ι)) (i : ι) (a : Fin 2) :
    (∑ b, if b i = a then ‖ψ b‖ ^ 2 else 0) = ((marginal ψ i).m a a).re := by
  rw [marginal_mat, split_sum i (fun b ↦ if b i = a then ‖ψ b‖ ^ 2 else 0)]
  simp [Finset.sum_ite_irrel, Matrix.mul_apply, cut, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Ket.apply, -Complex.ofReal_pow]

private lemma necessary (ψ : Ket (Bits ι)) (x : ι → ℝ) (hx : ∀ i, x i ≤ 1 / 2)
    (eq : ∀ i, smaller (marginal ψ i) = x i) (i : ι) : x i ≤ ∑ j ∈ Finset.univ.erase i, x j := by
  classical
  choose U hU using fun j ↦ basis (marginal ψ j)
  obtain ⟨φ, hφ⟩ := rotate U ψ
  have diag (j) : (marginal φ j).m = D (x j) := (hφ j).trans ((hU j).trans (congrArg D (eq j)))
  let p (b : Bits ι) := ‖φ b‖ ^ 2
  let good (b : Bits ι) := ∀ j, j ≠ i → b j = 0
  let q := ∑ b, if good b then p b else 0
  have col : q = ∑ a, ‖cut φ.vec i a 0‖ ^ 2 := by
    have g (a : Fin 2) (r : Rest i) : good (join i a r) ↔ r = 0 := by
      constructor
      · intro h; funext j; exact (away i a r j).symm.trans (h _ j.2)
      · rintro rfl j hj; exact away i a 0 ⟨j, hj⟩
    rw [show q = ∑ b, if good b then p b else 0 from rfl,
      split_sum i (fun b ↦ if good b then p b else 0)]
    simp [g, p, cut, Ket.apply]
  have bound : q ≤ 1 - x i := by
    rw [col]; exact column_le _ _ (hx i) ((marginal_mat φ i).symm.trans (diag i)) 0
  have single (j) : (∑ b, if b j = 1 then p b else 0) = x j := by
    simpa [diag, D] using mass φ j 1
  have cover (b) : p b - (if good b then p b else 0) ≤
      ∑ j ∈ Finset.univ.erase i, if b j = 1 then p b else 0 := by
    have np : 0 ≤ p b := sq_nonneg _
    by_cases g : good b
    · simpa [g] using Finset.sum_nonneg (s := Finset.univ.erase i)
        (f := fun j ↦ if b j = 1 then p b else 0)
        (fun _ _ ↦ by split_ifs <;> positivity)
    · change ¬∀ j, j ≠ i → b j = 0 at g; push Not at g
      obtain ⟨j, hj, ne⟩ := g; have one : b j = 1 := by omega
      have fail : ¬good b := fun h ↦ ne (h j hj)
      simp only [fail, ite_false, sub_zero];
      exact (show p b = if b j = 1 then p b else 0 by simp [one]).trans_le
        (Finset.single_le_sum (f := fun k ↦ if b k = 1 then p b else 0)
          (fun k _ ↦ by split_ifs <;> positivity)
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩))
  have union := Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ cover b)
  rw [Finset.sum_sub_distrib, show ∑ b, p b = 1 from φ.normalized',
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ.erase i)] at union
  simp_rw [single] at union; change 1 - q ≤ _ at union; linarith

-- A finite quadrature rule exact at each specified endpoint: its atoms give the lengths of
-- successive cells. The empty grid costs no special normalization.
private lemma grid_weights (s : Finset ℝ) (nonneg : ∀ c ∈ s, 0 ≤ c) :
    ∃ w : ℝ → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ c ∈ s, ∑ t ∈ s, (if t ≤ c then w t else 0) = c := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0, fun _ ↦ le_rfl, by simp⟩
  | insert a s gt ih =>
    have na : a ∉ s := fun h ↦ (lt_irrefl a) (gt a h)
    obtain ⟨w, hw, old⟩ := ih (fun c hc ↦ nonneg c (Finset.mem_insert_of_mem hc))
    let total := ∑ t ∈ s, w t
    have le : total ≤ a := by
      by_cases hs : s.Nonempty
      · let m := s.max' hs; have hm : m ∈ s := s.max'_mem hs
        have eq : total = m := by
          rw [← old m hm]; apply Finset.sum_congr rfl
          intro t ht; simp [show t ≤ m from s.le_max' t ht]
        rw [eq]; exact (gt m hm).le
      · simp [Finset.not_nonempty_iff_eq_empty.mp hs, total, nonneg a (Finset.mem_insert_self ..)]
    let W (t : ℝ) := if t = a then a - total else w t
    have same (c : ℝ) : ∑ t ∈ s, (if t ≤ c then W t else 0) =
        ∑ t ∈ s, (if t ≤ c then w t else 0) := by
      apply Finset.sum_congr rfl; intro t ht; simp [W, (gt t ht).ne]
    have posW (t) : 0 ≤ W t := by
      dsimp [W]; split_ifs
      · exact sub_nonneg.mpr le
      · exact hw t
    refine ⟨W, posW, ?_⟩
    intro c hc; rw [Finset.sum_insert na, same]; rcases Finset.mem_insert.mp hc with ca | hc
    · subst c
      have e : ∑ t ∈ s, (if t ≤ a then w t else 0) = total := by
        apply Finset.sum_congr rfl; intro t ht; simp [(gt t ht).le]
      simp [e, W]
    · simp [not_le.mpr (gt c hc), old c hc]

-- Place successive intervals to fill a prefix of length min(L,total). If the new interval
-- would run beyond L, slide it left just far enough for its right endpoint to be L.
omit [Fintype ι] [DecidableEq ι] in
private lemma cover_intervals (s : Finset ι) (x : ι → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ L) : ∃ l : ι → ℝ,
    (∀ j ∈ s, 0 ≤ l j ∧ l j + x j ≤ L) ∧ ∀ t, 0 < t → t ≤ min L (∑ j ∈ s, x j) →
      ∃ j ∈ s, l j < t ∧ t ≤ l j + x j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp [min_eq_right hL]⟩
  | @insert a s na ih =>
    obtain ⟨l, bounds, covered⟩ := ih
    let z := ∑ j ∈ s, x j; let start := min z (L - x a)
    have pos : 0 ≤ start := le_min (Finset.sum_nonneg fun j _ ↦ (hx j).1) (sub_nonneg.mpr (hx a).2)
    have endpt : start + x a = min L (x a + z) := by
      dsimp [start]
      rw [← min_add_add_right, sub_add_cancel, min_comm, add_comm z]
    refine ⟨Function.update l a start, ?_, ?_⟩
    · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [pos, endpt]
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj na)] using bounds j hj
    · intro t ht hu; rw [Finset.sum_insert na] at hu
      by_cases low : t ≤ min L z
      · obtain ⟨j, hj, m⟩ := covered t ht low
        exact ⟨j, Finset.mem_insert_of_mem hj,
          by simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj na)] using m⟩
      · have tz : z < t := by
          have := hu.trans (min_le_left ..)
          exact lt_of_not_ge (fun e ↦ low (le_min this e))
        exact ⟨a, Finset.mem_insert_self .., by
          rw [Function.update_self, endpt]
          exact ⟨(min_le_left ..).trans_lt tz, hu⟩⟩

-- The uniform table of even strings supported on a cell's active sites. Two simultaneous
-- bit flips preserve parity and pair off the strings contributing to either value of a bit.
private lemma cell (A : Finset ι) (pairs : ∀ i ∈ A, ∃ j ∈ A, j ≠ i) :
    ∃ p : Bits ι → ℝ, (∀ b, 0 ≤ p b) ∧ (∑ b, p b) = 1 ∧
      (∀ b, (∑ j, b j) ≠ 0 → p b = 0) ∧ ∀ i, (∑ b, if b i = 1 then p b else 0) =
        if i ∈ A then 1 / 2 else 0 := by
  classical
  let good (b : Bits ι) := (∑ j, b j) = 0 ∧ ∀ j, j ∉ A → b j = 0
  let w (b : Bits ι) : ℝ := if good b then 1 else 0
  let N := ∑ b, w b
  have hw (b) : 0 ≤ w b := by dsimp [w]; split_ifs <;> norm_num
  have nz : 0 < N := Finset.sum_pos' (fun b _ ↦ hw b) ⟨0, Finset.mem_univ _, by simp [w, good]⟩
  refine ⟨fun b ↦ w b / N, fun b ↦ div_nonneg (hw b) nz.le, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]; exact div_self nz.ne'
  · intro b hb; simp [w, good, hb]
  · intro i; by_cases hi : i ∈ A
    · obtain ⟨j, hj, ne⟩ := pairs i hi
      let v : Bits ι := Pi.single i 1 + Pi.single j 1
      have vi : v i = 1 := by simp [v, Ne.symm ne]
      have sv : ∑ a, v a = 0 := by simp [v, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]
      have outside (k) (hk : k ∉ A) : v k = 0 := by
        have hki : k ≠ i := fun e ↦ hk (e ▸ hi); have hkj : k ≠ j := fun e ↦ hk (e ▸ hj)
        simp [v, hki, hkj]
      have shift (b : Bits ι) : w (b + v) = w b := by
        have iff : good (b + v) ↔ good b := by
          simp only [good, Pi.add_apply, Finset.sum_add_distrib, sv, add_zero];
          constructor <;> rintro ⟨h, h'⟩ <;> refine ⟨h, fun k hk ↦ ?_⟩
          · simpa [outside k hk] using h' k hk
          · simp [h' k hk, outside k hk]
        simp [w, iff]
      let m := ∑ b, if b i = 1 then w b else 0
      have e : (∑ b, if b i = 0 then w b else 0) = m := by
        have flip (b : Bits ι) : (b + v) i = 1 ↔ b i = 0 := by simp [Pi.add_apply, vi]
        calc _ = ∑ b, if (b + v) i = 1 then w (b + v) else 0 := by simp_rw [flip, shift]
             _ = m := Equiv.sum_comp (Equiv.addRight v) (fun b ↦ if b i = 1 then w b else 0)
      have eq : N = m + m := by
        conv_rhs => lhs; rw [← e]
        dsimp only [m, N]; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b _
        rcases (show b i = 0 ∨ b i = 1 by omega) with h | h <;> simp [h]
      simp only [hi, ite_true]
      have move (b : Bits ι) :
          (if b i = 1 then w b / N else 0) = (if b i = 1 then w b else 0) / N := by
        split_ifs <;> simp
      simp_rw [move]; rw [← Finset.sum_div]
      change m / N = 1 / 2; apply (div_eq_iff nz.ne').mpr; linarith
    · simp only [hi, ite_false]; apply Finset.sum_eq_zero; intro b _; split_ifs with h
      · have bad : ¬good b := fun g ↦ (by have := g.2 i hi; omega)
        simp [w, bad]
      · rfl

private lemma distribution [Nonempty ι] (xval : ι → ℝ) (bounds : ∀ j, 0 ≤ xval j ∧ xval j ≤ 1 / 2)
    (polygon : ∀ j, xval j ≤ ∑ k ∈ Finset.univ.erase j, xval k) :
    ∃ p : Bits ι → ℝ, (∀ b, 0 ≤ p b) ∧ (∑ b, p b) = 1 ∧ (∀ b, (∑ j, b j) ≠ 0 → p b = 0) ∧
      ∀ j, (∑ b, if b j = 1 then p b else 0) = xval j := by
  classical
  let x (j) := 2 * xval j
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  let L := x i
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (bounds i).1
  have L1 : L ≤ 1 := by dsimp [L, x]; linarith [(bounds i).2]
  have bx (j) : 0 ≤ x j ∧ x j ≤ L :=
    ⟨mul_nonneg (by norm_num) (bounds j).1, hmax j (Finset.mem_univ _)⟩
  have low : L ≤ ∑ j ∈ Finset.univ.erase i, x j := by
    dsimp [L, x]; rw [← Finset.mul_sum]; linarith [polygon i]
  obtain ⟨l, bl, cover⟩ := cover_intervals (Finset.univ.erase i) x L hL bx
  let a := Function.update l i 0; let b (j) := a j + x j
  have left (j) : 0 ≤ a j := by by_cases e : j = i <;> simp [a, e, bl, Finset.mem_erase]
  have right (j) : b j ≤ L := by
    by_cases e : j = i
    · subst j; simp [b, a, L]
    · simpa [a, b, e] using (bl j (Finset.mem_erase.mpr ⟨e, Finset.mem_univ _⟩)).2
  have ab (j) : a j ≤ b j := le_add_of_nonneg_right (bx j).1
  let grid := insert (1 : ℝ) (Finset.univ.image a ∪ Finset.univ.image b)
  have ends (j) : a j ∈ grid ∧ b j ∈ grid := by simp [grid]
  have bounded (t) (ht : t ∈ grid) : 0 ≤ t ∧ t ≤ 1 := by
    simp only [grid, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at ht
    rcases ht with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · norm_num
    · exact ⟨left _, (ab _).trans ((right _).trans L1)⟩
    · exact ⟨(left _).trans (ab _), (right _).trans L1⟩
  obtain ⟨w, hw, prefixMass⟩ := grid_weights grid (fun t ht ↦ (bounded t ht).1)
  have whole : ∑ t ∈ grid, w t = 1 := by
    rw [← prefixMass 1 (Finset.mem_insert_self ..)]
    apply Finset.sum_congr rfl; intro t ht; simp [(bounded t ht).2]
  let A (t : ℝ) := Finset.univ.filter (fun j ↦ a j < t ∧ t ≤ b j)
  have active (t j) : j ∈ A t ↔ a j < t ∧ t ≤ b j := by simp [A]
  have pair (t) (j) (h : j ∈ A t) : ∃ k ∈ A t, k ≠ j := by
    obtain ⟨lo, up⟩ := (active ..).mp h
    have t0 := (left j).trans_lt lo; have tL := up.trans (right j)
    have mem : i ∈ A t := (active ..).mpr (by simpa [a, b, L] using And.intro t0 tL)
    by_cases e : j = i
    · subst j; obtain ⟨k, hk, ok⟩ := cover t t0 (le_min tL (tL.trans low))
      have ne := (Finset.mem_erase.mp hk).1
      exact ⟨k, (active ..).mpr (by simpa [a, b, ne] using ok), ne⟩
    · exact ⟨i, mem, Ne.symm e⟩
  choose q hq norm support marg using fun t ↦ cell (A t) (pair t)
  have length (j) : (∑ t ∈ grid, if j ∈ A t then w t else 0) = x j := by
    calc _ = ∑ t ∈ grid, ((if t ≤ b j then w t else 0) - (if t ≤ a j then w t else 0)) := by
               apply Finset.sum_congr rfl; intro t _
               by_cases low : t ≤ a j
               · have out : j ∉ A t := fun hj ↦ (not_lt_of_ge low) ((active t j).mp hj).1
                 simp [out, low, low.trans (ab j)]
               · by_cases high : t ≤ b j
                 · have inside := (active t j).mpr ⟨lt_of_not_ge low, high⟩
                   simp [inside, low, high]
                 · have out : j ∉ A t := fun hj ↦ high ((active t j).mp hj).2
                   simp [out, low, high]
         _ = _ := by
           rw [Finset.sum_sub_distrib, prefixMass _ (ends _).2, prefixMass _ (ends _).1]
           dsimp [b]; ring
  let p (z : Bits ι) := ∑ t ∈ grid, w t * q t z
  refine ⟨p, fun z ↦ Finset.sum_nonneg fun t _ ↦ mul_nonneg (hw _) (hq t z), ?_, ?_, ?_⟩
  · dsimp [p]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, norm, mul_one]; exact whole
  · intro z hz; simp [p, fun t ↦ support t z hz]
  · intro j
    calc (∑ z, if z j = 1 then p z else 0) =
        ∑ t ∈ grid, w t * (∑ z, if z j = 1 then q t z else 0) := by
           simp only [p, Finset.mul_sum, mul_ite, mul_zero]; rw [Finset.sum_comm];
           apply Finset.sum_congr rfl; intro z _; split_ifs <;> simp
         _ = (∑ t ∈ grid, if j ∈ A t then w t else 0) / 2 := by
           simp_rw [marg]; rw [Finset.sum_div]; apply Finset.sum_congr rfl
           intro t _; split_ifs <;> ring
         _ = xval j := by rw [length]; dsimp [x]; ring

private lemma diagonal_witness [Nonempty ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / 2)
    (h : ∀ i, x i ≤ ∑ j ∈ Finset.univ.erase i, x j) : ∃ ψ : Ket (Bits ι),
      ∀ i, (marginal ψ i).m = D (x i) := by
  obtain ⟨p, hp, hn, par, hm⟩ := distribution x hx h
  let v (b : Bits ι) := (↑(Real.sqrt (p b)) : ℂ)
  have prob (b) : ‖v b‖ ^ 2 = p b := by simp [v, Real.sq_sqrt (hp b)]
  let ψ : Ket (Bits ι) := ⟨v, by simpa only [prob] using hn⟩
  refine ⟨ψ, fun i ↦ ?_⟩
  have on : ((marginal ψ i).m 1 1).re = x i := by
    rw [← mass]; change (∑ b, if b i = 1 then ‖v b‖ ^ 2 else 0) = _; simp_rw [prob]; exact hm i
  have one : (marginal ψ i).m 1 1 = (x i : ℂ) := by
    have real := congrFun₂ (marginal ψ i).M.H.eq 1 1
    change (starRingEnd ℂ) ((marginal ψ i).m 1 1) = (marginal ψ i).m 1 1 at real
    exact (Complex.conj_eq_iff_re.mp real).symm.trans (congrArg Complex.ofReal on)
  have zero : (marginal ψ i).m 0 0 = 1 - (x i : ℂ) := by
    have t := (marginal ψ i).tr'; change ∑ a, (marginal ψ i).m a a = 1 at t
    rw [Fin.sum_univ_two, one] at t; linear_combination t
  have off (a b : Fin 2) (ne : a ≠ b) : (marginal ψ i).m a b = 0 := by
    rw [marginal_mat, Matrix.mul_apply]; apply Finset.sum_eq_zero; intro r _
    have bits (c) : ∑ j, join i c r j = c + ∑ j, r j := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i, here]; simp_rw [away]
    have no : (∑ j, join i a r j) ≠ 0 ∨ (∑ j, join i b r j) ≠ 0 := by
      rw [bits, bits]; by_contra! z; exact ne (add_right_cancel (z.1.trans z.2.symm))
    change v (join i a r) * star (v (join i b r)) = 0
    rcases no with n | n
    · simp [v, par _ n]
    · simp [v, par _ n]
  ext a b; fin_cases a <;> fin_cases b <;>
    first | exact zero | exact one | exact off _ _ (by decide)

/-- **Polygon criterion for one-qubit marginal spectra.** A finite nonempty family of numbers
$x_i$ in $[0,1/2]$ occurs as
the smaller eigenvalues of the single-qubit reduced states of one pure state if and only if
each $x_i$ is at most the sum of all the other $x_j$. The criterion includes equality and zero.

Source: A. Higuchi, A. Sudbery and J. Szulc, *One-qubit reduced states of a pure many-qubit
state: polygon inequalities*, Phys. Rev. Lett. 90 (2003), 107902,
[DOI](https://doi.org/10.1103/PhysRevLett.90.107902), read in arXiv:quant-ph/0209085v2,
[Eq. (2), p. 1](https://arxiv.org/pdf/quant-ph/0209085v2#page=1). The authors prove necessity
in (3)–(11), p. 2, and construct states in (12)–(19), p. 2, and by induction on p. 3, from the
base case $n=3$. Necessity and sufficiency, including $n=1,2$, are proved here by different
arguments. -/
public theorem exists_pure_iff [Nonempty ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / 2) :
    (∃ ψ : Ket (ι → Fin 2), ∀ i, smaller (marginal ψ i) = x i) ↔
      ∀ i, x i ≤ ∑ j ∈ Finset.univ.erase i, x j := by
  constructor
  · rintro ⟨ψ, e⟩; exact necessary ψ x (fun i ↦ (hx i).2) e
  · intro h; obtain ⟨ψ, e⟩ := diagonal_witness x hx h
    exact ⟨ψ, fun i ↦ smaller_diag _ _ (hx i).2 (e i)⟩

/-- **Compatibility of prescribed qubit states.** A finite nonempty family of one-qubit
density matrices is the
family of reductions of a single pure state precisely when its smaller eigenvalues satisfy the
polygon inequalities. That is, each smaller eigenvalue is no greater than
the sum of the others. The density matrices themselves, not just their spectra, are recovered.

Source: A. Higuchi, A. Sudbery and J. Szulc, *One-qubit reduced states of a pure many-qubit
state: polygon inequalities*, Phys. Rev. Lett. 90 (2003), 107902,
[DOI](https://doi.org/10.1103/PhysRevLett.90.107902), read in arXiv:quant-ph/0209085v2,
[abstract and Eq. (2), p. 1](https://arxiv.org/pdf/quant-ph/0209085v2#page=1). -/
public theorem exists_pure_marginals_iff [Nonempty ι] (ρ : ι → MState (Fin 2)) :
    (∃ ψ : Ket (ι → Fin 2), ∀ i, marginal ψ i = ρ i) ↔
      ∀ i, smaller (ρ i) ≤ ∑ j ∈ Finset.univ.erase i, smaller (ρ j) := by
  let x i := smaller (ρ i)
  have bounds (i) : 0 ≤ x i ∧ x i ≤ 1 / 2 := by
    have h := eigen_sum (ρ i); change 0 ≤ min _ _ ∧ min _ _ ≤ _
    exact ⟨le_min ((ρ i).psd.eigenvalues_nonneg _) ((ρ i).psd.eigenvalues_nonneg _),
      by rw [min_def]; split_ifs <;> linarith⟩
  constructor
  · rintro ⟨ψ, h⟩; exact necessary ψ x (fun i ↦ (bounds i).2) (fun i ↦ congrArg smaller (h i))
  · intro h; obtain ⟨ψ, e⟩ := diagonal_witness x bounds h
    choose U hU using fun i ↦ basis (ρ i)
    obtain ⟨φ, act⟩ := rotate (fun i ↦ star (U i)) ψ
    refine ⟨φ, fun i ↦ MState.ext_m ?_⟩; rw [act, e]
    change (U i).valᴴ * D (smaller (ρ i)) * (U i).valᴴᴴ = _
    rw [← hU i, conjTranspose_conjTranspose]
    have inv : (U i).valᴴ * (U i).val = 1 := mem_unitaryGroup_iff'.mp (U i).2
    calc _ = ((U i).valᴴ * (U i).val) * (ρ i).m * ((U i).valᴴ * (U i).val) := by
               simp only [Matrix.mul_assoc]
         _ = _ := by rw [inv, one_mul, mul_one]

end PhyslibExt.QuantumInfo.MarginalPolygons
