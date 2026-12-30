/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.Geometry.Euclidean.BarJointRigidity
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import MathlibExt.Algebra.MvPolynomial.PDerivAeval
import MathlibExt.Analysis.Normed.Module.RankLowerSemicontinuous
import MathlibExt.Geometry.Manifold.Sard
import MathlibExt.LinearAlgebra.Matrix.RankMinors

/-!
# Generic global rigidity and the stress matrix

We use squared distances on ordered vertex pairs. Polynomial relations among the edge
measurements give stresses that are shared by all realizations in a fiber. For the converse
we restrict measurements to the kernel of a maximal stress. Projecting away one measurement
and minimizing it on a regular fiber detects a drop in the rank of the complete distance map.
The regular fiber argument follows `MathlibExt.Geometry.BarJointRigidityEdgeCount`, with the
projection taken in the measurement range rather than by deleting an edge. The rank drops
by exactly one, which the dimension calculation excludes unless the stress has full rank.

## References

* S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
  reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
  Theorem 4.5 (not read; unverified).
* R. Connelly, *Generic global rigidity*, Discrete Comput. Geom. **33** (2005), 549–563
  (not read; unverified).
* S. J. Gortler, A. D. Healy and D. P. Thurston, *Characterizing generic global rigidity*,
  Amer. J. Math. **132** (2010), 897–939 (not read; unverified).
-/

open MathlibExt.Geometry.Rigidity
open Matrix Filter Topology Set Module
open scoped Matrix.Norms.Elementwise

namespace MathlibExt.Geometry.BarJointRigidityWanted

noncomputable section

private abbrev Points (V : Type*) (d : ℕ) := V → EuclideanSpace ℝ (Fin d)
private abbrev Pairs (V : Type*) := V × V → ℝ

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} {G : SimpleGraph V}

private def coords (p : Points V d) (t : V × Fin d) : ℝ := p t.1 t.2

private def lengths (p : Points V d) (ij : V × V) : ℝ := dist (p ij.1) (p ij.2) ^ 2

private def edges (G : SimpleGraph V) : Pairs V →ₗ[ℝ] Pairs V := by
  classical
  exact { toFun := fun y e ↦ if G.Adj e.1 e.2 then y e else 0
          map_add' := by intros; ext e; by_cases h : G.Adj e.1 e.2 <;> simp [h]
          map_smul' := by intros; ext e; by_cases h : G.Adj e.1 e.2 <;> simp [h] }

omit [Fintype V] [DecidableEq V] in
private theorem edge_eq_iff (G : SimpleGraph V) (p q : Points V d) :
    edges G (lengths q) = edges G (lengths p) ↔ IsEquivalentFramework G p q := by
  classical
  constructor
  · intro h i j hij
    apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp
    simpa [edges, lengths, hij] using congrFun h (i, j)
  · intro h
    ext ⟨i, j⟩
    by_cases hij : G.Adj i j
    · simp [edges, lengths, hij, h hij]
    · simp [edges, hij]

section Relations

open MvPolynomial

universe u

variable {σ ι : Type u} {x : σ → ℝ}

private def grad (x : σ → ℝ) (p : MvPolynomial σ ℚ) (i : σ) := aeval x (pderiv i p)

private theorem relation_grad [Fintype ι] (P : ι → MvPolynomial σ ℚ) {q : MvPolynomial ι ℚ}
    (hq : aeval P q = 0) (x : σ → ℝ) :
    ∑ i, aeval x (aeval P (pderiv i q)) • grad x (P i) = 0 := by
  funext j
  have h := congrArg (aeval x) (congrArg (pderiv j) hq)
  rw [pderiv_aeval] at h
  simpa [grad, Finset.sum_apply] using h

private theorem minimal_relation (P : ι → MvPolynomial σ ℚ) (hx : AlgebraicIndependent ℚ x)
    (hP : ¬AlgebraicIndependent ℚ P) :
    ∃ q : MvPolynomial ι ℚ, q ≠ 0 ∧ aeval P q = 0 ∧
      ∀ i, aeval x (aeval P (pderiv i q)) = 0 → pderiv i q = 0 := by
  classical
  rw [algebraicIndependent_iff] at hP
  push Not at hP
  have hex : ∃ n : ℕ, ∃ q : MvPolynomial ι ℚ, q ≠ 0 ∧ aeval P q = 0 ∧ q.totalDegree = n := by
    obtain ⟨q, hq, hn⟩ := hP
    exact ⟨_, q, hn, hq, rfl⟩
  obtain ⟨q, hq, hr, hd⟩ := Nat.find_spec hex
  refine ⟨q, hq, hr, fun i hi ↦ ?_⟩
  by_contra hne
  apply (totalDegree_pderiv_lt q i hne).not_ge
  rw [hd]
  exact Nat.find_min' hex ⟨_, hne, hx.eq_zero_of_aeval_eq_zero _ hi, rfl⟩

private theorem absent_of_pderiv_zero {q : MvPolynomial ι ℚ} {i : ι} (h : pderiv i q = 0) :
    i ∉ q.vars := by
  classical
  intro hi
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  have he : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmi)))
  have hv := coeff_pderiv (i := i) q (m - Finsupp.single i 1)
  rw [h, he] at hv
  exact mul_ne_zero (mem_support_iff.mp hm) (by positivity) hv.symm

-- A new gradient outside the old span can be adjoined without introducing relations.
private theorem adjoin_gradient [Finite ι] (hx : AlgebraicIndependent ℚ x)
    (P : Option ι → MvPolynomial σ ℚ) (hP : AlgebraicIndependent ℚ (P ∘ some))
    (hn : grad x (P none) ∉ Submodule.span ℝ (Set.range fun i ↦ grad x (P (some i)))) :
    AlgebraicIndependent ℚ P := by
  classical
  let _ := Fintype.ofFinite ι
  by_contra he
  obtain ⟨q, hq, hr, hm⟩ := minimal_relation P hx he
  have hz : pderiv none q = 0 := by
    refine hm _ ?_
    by_contra h
    apply hn
    rw [← Submodule.smul_mem_iff _ h]
    have hsum := relation_grad P hr x
    rw [Fintype.sum_option, add_eq_zero_iff_eq_neg] at hsum
    rw [hsum]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hsub : (q.vars : Set (Option ι)) ⊆ Set.range some := by
    rintro (_ | i) hi
    · exact (absent_of_pderiv_zero hz hi).elim
    · exact ⟨i, rfl⟩
  obtain ⟨r, hr'⟩ := exists_rename_eq_of_vars_subset_range q some (Option.some_injective _) hsub
  rw [← hr', aeval_rename] at hr
  exact hq (by rw [← hr', hP.eq_zero_of_aeval_eq_zero r hr, map_zero])

private theorem independent_gradients [Fintype σ] (hx : AlgebraicIndependent ℚ x)
    (n : ℕ) {I : Type u} [Fintype I] (P : I → MvPolynomial σ ℚ)
    (hn : Fintype.card σ < Fintype.card I + n) (hP : AlgebraicIndependent ℚ P) :
    LinearIndependent ℝ (fun i ↦ grad x (P i)) := by
  classical
  have bound {J : Type u} [Fintype J] {Q : J → MvPolynomial σ ℚ}
      (hQ : AlgebraicIndependent ℚ Q) : Fintype.card J ≤ Fintype.card σ := by
    simpa [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype] using hQ.cardinalMk_le_trdeg
  induction n generalizing I with
  | zero => have := bound hP; omega
  | succ n ih =>
    have hc := bound hP
    let W := Submodule.span ℝ (Set.range fun i ↦ grad x (P i))
    by_cases h : ⊤ ≤ W
    · exact linearIndependent_of_top_le_span_of_card_le_finrank h (by simpa using hc)
    obtain ⟨j, hj⟩ : ∃ j, grad x (X j) ∉ W := by
      by_contra! he
      apply h
      rw [← (Pi.basisFun ℝ σ).span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have heq : grad x (X i) = Pi.single i 1 := by
        funext k
        simp [grad, Pi.single_apply, eq_comm]
      rw [Pi.basisFun_apply, ← heq]
      exact he i
    let Q : Option I → MvPolynomial σ ℚ := fun i ↦ Option.elim i (X j) P
    have hQ : AlgebraicIndependent ℚ Q := adjoin_gradient hx Q hP hj
    exact (ih Q (by rw [Fintype.card_option]; omega) hQ).comp some (Option.some_injective _)

private def dependence [Fintype ι] (P : ι → MvPolynomial σ ℚ) (x : σ → ℝ)
    (c : ι → ℝ) : Prop := ∑ i, c i • grad x (P i) = 0

private def uniformRel [Fintype ι] (P : ι → MvPolynomial σ ℚ) (r : ι → MvPolynomial σ ℚ) : Prop :=
  (∀ y, dependence P y (fun i ↦ aeval y (r i))) ∧ ∀ y z : σ → ℝ,
    (∀ i, aeval y (P i) = aeval z (P i)) → ∀ i, aeval y (r i) = aeval z (r i)

private theorem support_sum {A : Type*} [AddCommMonoid A] [Fintype ι] (s : Finset ι)
    (f : ι → A) (h : ∀ i, i ∉ s → f i = 0) : ∑ i, f i = ∑ i : s, f i.val := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ ↦ h i)]
  exact Finset.sum_subtype s (fun _ ↦ Iff.rfl) f

-- Eliminate a nonzero coefficient, keeping support inside that of the original relation.
private theorem dependences_generated [Fintype ι] [Finite σ] (hx : AlgebraicIndependent ℚ x)
    (P : ι → MvPolynomial σ ℚ) (T : Submodule ℝ (ι → ℝ))
    (hT : ∀ r, uniformRel P r → (fun i ↦ aeval x (r i)) ∈ T)
    (c : ι → ℝ) (hc : dependence P x c) : c ∈ T := by
  classical
  let _ := Fintype.ofFinite σ
  suffices ∀ s : Finset ι, ∀ b, dependence P x b → (∀ i, i ∉ s → b i = 0) → b ∈ T from
    this Finset.univ c hc (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro b hb hs
    let Q : s → MvPolynomial σ ℚ := fun i ↦ P i.val
    by_cases hind : AlgebraicIndependent ℚ Q
    · have hli := independent_gradients hx (Fintype.card σ + 1) Q (by omega) hind
      have h0 : ∑ i : s, b i.val • grad x (Q i) = 0 := by
        rw [dependence, support_sum s _ (fun i hi ↦ by simp [hs i hi])] at hb
        exact hb
      have heq : b = 0 := by
        funext i
        by_cases hi : i ∈ s
        · exact Fintype.linearIndependent_iff.mp hli (fun j ↦ b j.val) h0 ⟨i, hi⟩
        · exact hs i hi
      rw [heq]
      exact T.zero_mem
    obtain ⟨q, hq, hr, hm⟩ := minimal_relation Q hx hind
    obtain ⟨j, hj⟩ : ∃ j, aeval x (aeval Q (pderiv j q)) ≠ 0 := by
      by_contra! hn
      have he := (pderiv_all_eq_zero_iff q).mp fun j ↦ hm j (hn j)
      rw [he] at hr
      apply hq
      rw [he]
      simpa using hr
    let r (i : ι) := if hi : i ∈ s then aeval Q (pderiv ⟨i, hi⟩ q) else 0
    have hu : uniformRel P r := by
      constructor
      · intro y
        rw [dependence, support_sum s _ (fun i hi ↦ by simp [r, hi])]
        simpa [r, Q] using relation_grad Q hr y
      · intro y z he i
        by_cases hi : i ∈ s
        · have heq : (fun a ↦ aeval y (Q a)) = (fun a ↦ aeval z (Q a)) :=
            funext fun a ↦ he a.val
          simp only [r, dite_eq_left hi, comp_aeval_apply, heq]
        · simp [r, hi]
    let v : ι → ℝ := fun i ↦ aeval x (r i)
    let a := b j.val / v j.val
    have hv : v j.val ≠ 0 := by simpa [v, r] using hj
    have hnew : dependence P x (b - a • v) := by
      simp only [dependence, Pi.sub_apply, Pi.smul_apply, sub_smul, smul_assoc,
        Finset.sum_sub_distrib, ← Finset.smul_sum, show ∑ i, b i • grad x (P i) = 0 from hb,
        show ∑ i, v i • grad x (P i) = 0 from hu.1 x, smul_zero, sub_zero]
    have hs' (i) (hi : i ∉ s.erase j.val) : (b - a • v) i = 0 := by
      by_cases he : i = j.val
      · subst i
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ hv).symm
      · have hn : i ∉ s := fun h ↦ hi (Finset.mem_erase.mpr ⟨he, h⟩)
        simp [v, r, hs i hn, hn]
    have ht := T.add_mem (ih _ (Finset.erase_ssubset j.property) _ hnew hs')
      (T.smul_mem a (hT r hu))
    exact sub_add_cancel b (a • v) ▸ (show b - a • v + a • v ∈ T from ht)

private theorem dense_dependences [Fintype ι] [Finite σ] (hx : AlgebraicIndependent ℚ x)
    (P : ι → MvPolynomial σ ℚ) (c : ι → ℝ) (hc : dependence P x c) :
    c ∈ closure {b | ∃ r, uniformRel P r ∧ (fun i ↦ aeval x (r i)) = b} := by
  let A : Submodule ℚ (ι → ℝ) :=
    { carrier := {b | ∃ r, uniformRel P r ∧ (fun i ↦ aeval x (r i)) = b}
      zero_mem' := ⟨0, by simp [uniformRel, dependence], by ext; simp⟩
      add_mem' := by
        rintro _ _ ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
        refine ⟨r + s, ⟨fun y ↦ ?_, fun y z h i ↦ ?_⟩, by ext; simp⟩
        · simp only [dependence, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
          rw [show ∑ i, aeval y (r i) • grad y (P i) = 0 from hr.1 y,
            show ∑ i, aeval y (s i) • grad y (P i) = 0 from hs.1 y, add_zero]
        · simp only [Pi.add_apply, map_add, hr.2 y z h, hs.2 y z h]
      smul_mem' := by
        rintro a _ ⟨r, hr, rfl⟩
        refine ⟨fun i ↦ C a * r i, ⟨fun y ↦ ?_, fun y z h i ↦ ?_⟩, ?_⟩
        · have h := hr.1 y
          unfold dependence at h ⊢
          simp only [map_mul, ← smul_smul, ← Finset.smul_sum, h, smul_zero]
        · simp only [map_mul, aeval_C, hr.2 y z h]
        · ext i
          simp [← Rat.cast_smul_eq_qsmul ℝ] }
  let T : Submodule ℝ (ι → ℝ) :=
    { carrier := A.topologicalClosure
      zero_mem' := A.topologicalClosure.zero_mem
      add_mem' := A.topologicalClosure.add_mem
      smul_mem' := by
        intro a z hz
        refine Rat.denseRange_cast.induction_on (p := fun t : ℝ ↦ t • z ∈ A.topologicalClosure) a
          (A.isClosed_topologicalClosure.preimage (continuous_id.smul continuous_const)) ?_
        intro b
        rw [Rat.cast_smul_eq_qsmul]
        exact A.topologicalClosure.smul_mem b hz }
  exact dependences_generated hx P T (fun r hr ↦ subset_closure (show _ ∈ A from ⟨r, hr, rfl⟩)) c hc

end Relations

-- Approximation allows rational coefficients even when the stress itself is real.
private def polynomialStress (G : SimpleGraph V) (d : ℕ)
    (w : Points V d → V → V → ℝ) : Prop :=
  (∀ i j, ∃ r : MvPolynomial (V × Fin d) ℚ, ∀ p, w p i j = MvPolynomial.aeval (coords p) r) ∧
    (∀ p, IsEquilibriumStress G p (w p)) ∧
    ∀ p q, IsEquivalentFramework G p q → w q = w p

section EdgePolynomials

open MvPolynomial

private def edgePoly (G : SimpleGraph V) (d : ℕ) (e : V × V) : MvPolynomial (V × Fin d) ℚ := by
  classical
  exact if G.Adj e.1 e.2 then ∑ k : Fin d, (X (e.1, k) - X (e.2, k)) ^ 2 else 0

private def weights (G : SimpleGraph V) (c : Pairs V) (i j : V) :=
  (edges G c (i, j) + edges G c (j, i)) / 2

omit [Fintype V] [DecidableEq V] in
private theorem edgePoly_eval (G : SimpleGraph V) (p : Points V d) (e : V × V) :
    aeval (coords p) (edgePoly G d e) = edges G (lengths p) e := by
  classical
  by_cases h : G.Adj e.1 e.2 <;>
    simp [edgePoly, edges, h, lengths, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, coords]

omit [Fintype V] in
private theorem edgePoly_grad (G : SimpleGraph V) (p : Points V d) (c : Pairs V) (i j a : V)
    (k : Fin d) : c (i, j) * grad (coords p) (edgePoly G d (i, j)) (a, k) =
      (if i = a then 2 * edges G c (i, j) * (p i k - p j k) else 0) -
      (if j = a then 2 * edges G c (i, j) * (p i k - p j k) else 0) := by
  classical
  by_cases h : G.Adj i j
  · simp only [grad, edgePoly, h, ↓reduceIte, map_sum, pderiv_pow, map_sub, pderiv_X]
    rw [Finset.sum_eq_single k]
    · have he : edges G c (i, j) = c (i, j) := by simp [edges, h]
      rw [he]
      by_cases hi : i = a <;> by_cases hj : j = a <;> simp [coords, hi, hj] <;> ring
    · intro l _ hl
      simp [hl]
    · simp
  · simp [grad, edgePoly, h, edges]

omit [Fintype V] [DecidableEq V] in
private theorem weights_symm (G : SimpleGraph V) (c : Pairs V) (i j : V) :
    weights G c i j = weights G c j i := by simp [weights, add_comm]

omit [Fintype V] [DecidableEq V] in
private theorem weights_off (G : SimpleGraph V) (c : Pairs V) (i j : V) (h : ¬G.Adj i j) :
    weights G c i j = 0 := by
  classical
  simp [weights, edges, h, show ¬G.Adj j i from fun e ↦ h e.symm]

omit [DecidableEq V] in
private theorem weights_iff (G : SimpleGraph V) (p : Points V d) (c : Pairs V) :
    dependence (edgePoly G d) (coords p) c ↔ IsEquilibriumStress G p (weights G c) := by
  classical
  have key (a : V) (k : Fin d) :
      (∑ e, c e • grad (coords p) (edgePoly G d e)) (a, k) =
        -4 * (∑ j, weights G c a j • (p j -ᵥ p a)) k := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      edgePoly_grad, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ if i = a then
      2 * edges G c (i, j) * (p i k - p j k) else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vsub_eq_sub]
    simp only [← Finset.sum_sub_distrib, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold weights
    ring
  constructor
  · intro h
    refine ⟨weights_symm G c, weights_off G c, fun i ↦ ?_⟩
    ext k
    have he := key i k
    unfold dependence at h
    rw [h] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
  · intro h
    funext ⟨i, k⟩
    rw [key, h.2.2 i]
    simp

end EdgePolynomials

omit [DecidableEq V] in
private theorem stress_closure {p : Points V d} (hp : IsGenericConfiguration p)
    {ω : V → V → ℝ} (hω : IsEquilibriumStress G p ω) :
    ω ∈ closure {u | ∃ w, polynomialStress G d w ∧ w p = u} := by
  classical
  let c : Pairs V := fun e ↦ ω e.1 e.2
  have he (i j : V) : edges G c (i, j) = ω i j := by
    by_cases h : G.Adj i j
    · simp [edges, c, h]
    · simp [edges, h, hω.2.1 i j h]
  have hc : weights G c = ω := by
    ext i j
    rw [weights, he, he, hω.1 j i]
    ring
  have hd : dependence (edgePoly G d) (coords p) c :=
    (weights_iff G p c).mpr (hc.symm ▸ hω)
  have hct : Continuous (weights G) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have hlin := (edges G).continuous_of_finiteDimensional
    exact (((continuous_apply (i, j)).comp hlin).add
      ((continuous_apply (j, i)).comp hlin)).div_const _
  have hm := image_closure_subset_closure_image hct
    ⟨c, dense_dependences hp (edgePoly G d) c hd, hc⟩
  refine closure_mono ?_ hm
  rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  let w (a : Points V d) := weights G (fun e ↦ MvPolynomial.aeval (coords a) (r e))
  refine ⟨w, ⟨?_, fun a ↦ (weights_iff _ _ _).mp (hr.1 _), ?_⟩, rfl⟩
  · intro i j
    by_cases h : G.Adj i j
    · refine ⟨MvPolynomial.C (1 / 2 : ℚ) * (r (i, j) + r (j, i)), fun a ↦ ?_⟩
      simp [w, weights, edges, h, h.symm]
      ring
    · exact ⟨0, fun a ↦ by simp [w, weights_off _ _ i j h]⟩
  · intro a b hab
    exact congrArg (weights G) (funext (hr.2 (coords b) (coords a) fun e ↦ by
      rw [edgePoly_eval, edgePoly_eval, (edge_eq_iff G a b).mpr hab]))

private theorem rank_specialize {p : Points V d} (hp : IsGenericConfiguration p)
    {w : Points V d → V → V → ℝ} (hw : polynomialStress G d w) (q : Points V d) :
    (stressMatrix (w q)).rank ≤ (stressMatrix (w p)).rank := by
  classical
  choose r hr using hw.1
  obtain ⟨s, t, hst⟩ := (Matrix.isGreatest_rank_minors (stressMatrix (w q))).1
  let A := Matrix.of fun i j ↦ if i = j then ∑ k, r i k else -r i j
  have hev (a : Points V d) : MvPolynomial.aeval (coords a) (A.submatrix s t).det =
      ((stressMatrix (w a)).submatrix s t).det := by
    refine ((MvPolynomial.aeval (coords a) : MvPolynomial (V × Fin d) ℚ →ₐ[ℚ] ℝ).toRingHom.map_det
      (A.submatrix s t)).trans (congrArg Matrix.det ?_)
    ext i j
    change MvPolynomial.aeval (coords a) (A (s i) (t j)) = stressMatrix (w a) (s i) (t j)
    simp only [A, stressMatrix, Matrix.of_apply]
    split <;> simp [hr]
  refine Matrix.le_rank_of_det_submatrix_ne_zero _ s t ?_
  rw [← hev]
  intro h
  apply hst
  rw [← hev, hp.eq_zero_of_aeval_eq_zero _ h, map_zero]

private theorem maximal_stress (G : SimpleGraph V) {p : Points V d}
    (hp : IsGenericConfiguration p) :
    ∃ w, polynomialStress G d w ∧ ∀ q : Points V d, IsGenericConfiguration q →
      ∀ ω, IsEquilibriumStress G q ω → (stressMatrix ω).rank ≤ (stressMatrix (w p)).rank := by
  classical
  let S := {n | ∃ w, polynomialStress G d w ∧ (stressMatrix (w p)).rank = n}
  have hfin : S.Finite := (Set.finite_Iic (Fintype.card V)).subset (by
    rintro _ ⟨w, _, rfl⟩
    exact Matrix.rank_le_card_width _)
  have hz : polynomialStress G d 0 := by
    refine ⟨fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩, fun _ ↦ ?_, fun _ _ _ ↦ rfl⟩
    simp [IsEquilibriumStress]
  obtain ⟨_, ⟨w, hw, rfl⟩, hm⟩ := Set.exists_max_image S id hfin ⟨_, 0, hz, rfl⟩
  refine ⟨w, hw, fun q hq ω hω ↦ ?_⟩
  have hc : Continuous (stressMatrix (V := V)) := by
    apply continuous_matrix
    intro i j
    by_cases h : i = j <;> simp only [stressMatrix, Matrix.of_apply, h, ↓reduceIte] <;> fun_prop
  have ho := (Matrix.RankManifold.isOpen_setOf_le_rank (stressMatrix ω).rank).preimage hc
  obtain ⟨_, hle, u, hu, rfl⟩ := mem_closure_iff.mp (stress_closure hq hω) _ ho
    (show (stressMatrix ω).rank ≤ (stressMatrix ω).rank from le_rfl)
  exact (show (stressMatrix ω).rank ≤ (stressMatrix (u q)).rank from hle).trans
    ((rank_specialize hp hu q).trans (hm _ ⟨u, hu, rfl⟩))

private def nullSpace (ω : V → V → ℝ) := LinearMap.ker (stressMatrix ω).mulVecLin

private theorem stress_nullity (ω : V → V → ℝ) :
    (stressMatrix ω).rank + finrank ℝ (nullSpace ω) = Fintype.card V := by
  simpa [nullSpace, Matrix.rank] using! (stressMatrix ω).mulVecLin.finrank_range_add_finrank_ker

private theorem laplacian_apply {ω : V → V → ℝ} (hz : ∀ i, ω i i = 0)
    (v : V → ℝ) (i : V) : (stressMatrix ω *ᵥ v) i = ∑ j, ω i j * (v i - v j) := by
  have h (j : V) : stressMatrix ω i j * v j =
      (if i = j then (∑ k, ω i k) * v j else 0) - ω i j * v j := by
    by_cases hij : i = j <;> simp [stressMatrix, hij, hz]
  simp only [Matrix.mulVec, dotProduct, h, mul_sub, Finset.sum_sub_distrib]
  simp [Finset.sum_mul]

private theorem constant_mem_nullSpace {p : Points V d} {ω : V → V → ℝ}
    (hω : IsEquilibriumStress G p ω) : (1 : V → ℝ) ∈ nullSpace ω := by
  change stressMatrix ω *ᵥ (1 : V → ℝ) = 0
  funext i
  rw [laplacian_apply (fun j ↦ hω.2.1 j j (G.loopless.irrefl j))]
  simp

private theorem coord_mem_nullSpace {p : Points V d} {ω : V → V → ℝ}
    (hω : IsEquilibriumStress G p ω) (k : Fin d) : (fun i ↦ p i k) ∈ nullSpace ω := by
  change stressMatrix ω *ᵥ _ = 0
  funext i
  rw [laplacian_apply (fun j ↦ hω.2.1 j j (G.loopless.irrefl j))]
  have h := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) (hω.2.2 i)
  simp [vsub_eq_sub, mul_sub, Finset.sum_sub_distrib] at h ⊢
  linarith

omit [Fintype V] [DecidableEq V] in
private theorem dual_coefficients {I : Type*} [Fintype I] [DecidableEq I]
    (l : Dual ℝ (I → ℝ)) (z : I → ℝ) :
    l z = ∑ i, l (Pi.single i 1) * z i := by
  have he : z = ∑ i, z i • (Pi.single i 1 : I → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = l (∑ i, z i • (Pi.single i 1 : I → ℝ)) := congrArg l he
    _ = _ := by simp [mul_comm]

private def restrictValues (K : Submodule ℝ (V → ℝ)) (s : Finset V) :
    K →ₗ[ℝ] (s → ℝ) :=
  LinearMap.pi fun i ↦ (LinearMap.proj i.val).comp K.subtype

omit [Fintype V] [DecidableEq V] in
private theorem interpolateValues {p : Points V d} (hp : IsGenericConfiguration p)
    {K : Submodule ℝ (V → ℝ)} (h1 : (1 : V → ℝ) ∈ K) (hc : ∀ k, (fun i ↦ p i k) ∈ K)
    {s : Finset V} (hs : s.card = d + 1) : Function.Surjective (restrictValues K s) := by
  classical
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)
  have ha : AffineIndependent ℝ (fun i : s ↦ p i.val) := by
    have h := affineIndependent_of_isGenericConfiguration hp
      (f := fun i ↦ (e.symm i).val) (Subtype.val_injective.comp e.symm.injective)
    simpa [Function.comp_def] using h.comp_embedding e.toEmbedding
  intro z
  change z ∈ LinearMap.range (restrictValues K s)
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro l hl
  have h (x : V → ℝ) (hx : x ∈ K) : ∑ i : s, l (Pi.single i 1) * x i.val = 0 := by
    rw [← dual_coefficients l (fun i : s ↦ x i.val)]
    exact (Submodule.mem_dualAnnihilator _).mp hl _ ⟨⟨x, hx⟩, rfl⟩
  have hsum : ∑ i : s, l (Pi.single i 1) = 0 := by
    simpa using h 1 h1
  have hzero : ∀ i : s, l (Pi.single i 1) = 0 := by
    apply (affineIndependent_iff_of_fintype ℝ _).mp ha _ hsum
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum 0,
      Finset.weightedVSubOfPoint_apply]
    ext k
    simpa [vsub_eq_sub] using h _ (hc k)
  rw [dual_coefficients]
  simp [hzero]

private theorem interpolate {p : Points V d} (hp : IsGenericConfiguration p)
    {ω : V → V → ℝ} (hω : IsEquilibriumStress G p ω) {s : Finset V} (hs : s.card = d + 1) :
    Function.Surjective (restrictValues (nullSpace ω) s) :=
  interpolateValues hp (constant_mem_nullSpace hω) (coord_mem_nullSpace hω) hs

private theorem generic_nullity (hV : d + 2 ≤ Fintype.card V) {p : Points V d}
    (hp : IsGenericConfiguration p) {ω : V → V → ℝ} (hω : IsEquilibriumStress G p ω) :
    d + 1 ≤ finrank ℝ (nullSpace ω) := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (show d + 1 ≤ (Finset.univ : Finset V).card by rw [Finset.card_univ]; omega)
  simpa [hs] using LinearMap.finrank_le_finrank_of_surjective (interpolate hp hω hs)

private theorem null_eq_zero (hV : d + 2 ≤ Fintype.card V) {p : Points V d}
    (hp : IsGenericConfiguration p) {ω : V → V → ℝ} (hω : IsEquilibriumStress G p ω)
    (hr : finrank ℝ (nullSpace ω) ≤ d + 1) {s : Finset V} (hs : s.card = d + 1)
    {z : V → ℝ} (hz : z ∈ nullSpace ω) (he : ∀ i ∈ s, z i = 0) : z = 0 := by
  have hd : finrank ℝ (nullSpace ω) = finrank ℝ (s → ℝ) := by
    simpa [hs] using le_antisymm hr (generic_nullity hV hp hω)
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr
    (interpolate hp hω hs)
  have heq : restrictValues (nullSpace ω) s ⟨z, hz⟩ = restrictValues (nullSpace ω) s 0 := by
    funext i
    exact he i i.property
  exact congrArg Subtype.val (hinj heq)

-- A nonzero null vector cannot vanish on a vertex and its neighbors. Otherwise the
-- corresponding stress row would be supported on an affinely independent set.
private theorem zero_of_star (hV : d + 2 ≤ Fintype.card V) {p : Points V d}
    (hp : IsGenericConfiguration p) {ω : V → V → ℝ} (hω : IsEquilibriumStress G p ω)
    (hr : finrank ℝ (nullSpace ω) ≤ d + 1) {z : V → ℝ} (hz : z ∈ nullSpace ω)
    (i : V) (hi : z i = 0) (hn : ∀ j, G.Adj i j → z j = 0) : z = 0 := by
  classical
  let s := Finset.univ.filter fun j ↦ z j = 0
  by_cases hc : d + 1 ≤ s.card
  · obtain ⟨t, ht, ht'⟩ := Finset.exists_subset_card_eq hc
    exact null_eq_zero hV hp hω hr ht' hz fun j hj ↦ (Finset.mem_filter.mp (ht hj)).2
  obtain ⟨t, ht, ht'⟩ := Finset.exists_superset_card_eq (le_of_not_ge hc)
    (by omega : d + 1 ≤ Fintype.card V)
  have hoff (j) (hj : j ∉ t) : stressMatrix ω i j = 0 := by
    have hne : z j ≠ 0 := fun h ↦ hj (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hij : i ≠ j := fun he ↦ hne (he ▸ hi)
    simp [stressMatrix, hij, hω.2.1 i j (fun h ↦ hne (hn j h))]
  have hrow (j) : stressMatrix ω i j = 0 := by
    obtain ⟨v, hv⟩ := interpolate hp hω ht' (fun a ↦ (Pi.single j 1 : V → ℝ) a.val)
    have he : (stressMatrix ω *ᵥ Pi.single j 1) i = (stressMatrix ω *ᵥ v.val) i := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k ∈ t
      · exact congrArg (stressMatrix ω i k * ·) (congrFun hv ⟨k, hk⟩).symm
      · simp [hoff k hk]
    rw [Matrix.mulVec_single_one, show stressMatrix ω *ᵥ v.val = 0 from v.property] at he
    exact he
  have hsingle : Pi.single i 1 ∈ nullSpace ω := by
    change stressMatrix ω *ᵥ Pi.single i 1 = 0
    rw [Matrix.mulVec_single_one]
    funext j
    change stressMatrix ω j i = 0
    by_cases hij : i = j
    · subst j; exact hrow i
    · simpa [stressMatrix, hij, Ne.symm hij, hω.1 j i] using hrow j
  obtain ⟨u, hu, hu'⟩ := Finset.exists_subset_card_eq (show d + 1 ≤
      ((Finset.univ : Finset V).erase i).card by simp; omega)
  have hz' := null_eq_zero hV hp hω hr hu' hsingle fun j hj ↦ by
    simp [(Finset.mem_erase.mp (hu hj)).1]
  simpa using congrFun hz' i

private theorem stress_lengths {p : Points V d} {ω : V → V → ℝ}
    (hω : IsEquilibriumStress G p ω) (i j : V) :
    (stressMatrix ω *ᵥ (fun k ↦ dist (p k) (p j) ^ 2)) i =
      -∑ k, ω i k * dist (p k) (p i) ^ 2 := by
  rw [laplacian_apply (fun k ↦ hω.2.1 k k (G.loopless.irrefl k))]
  have h := congrArg (fun u ↦ inner ℝ u (p j - p i)) (hω.2.2 i)
  simp only [vsub_eq_sub, sum_inner, real_inner_smul_left, inner_zero_left] at h
  rw [← add_zero (-∑ k, ω i k * dist (p k) (p i) ^ 2), ← mul_zero (2 : ℝ), ← h,
    Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [dist_comm (p i) (p j), dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show p k - p j = p k - p i - (p j - p i) by abel, norm_sub_sq_real (p k - p i)]
  ring

private theorem full_stress_rigid (hV : d + 2 ≤ Fintype.card V) {p : Points V d}
    (hp : IsGenericConfiguration p) {w : Points V d → V → V → ℝ}
    (hw : polynomialStress G d w) (hr : finrank ℝ (nullSpace (w p)) ≤ d + 1) :
    IsGloballyRigid G p := by
  intro q he
  have hω := hw.2.1 p
  have hq := hw.2.1 q
  rw [hw.2.2 p q he] at hq
  apply congruent_iff_dist_eq.mpr
  intro i j
  let z := fun k ↦ dist (q k) (q j) ^ 2 - dist (p k) (p j) ^ 2
  have hz : z ∈ nullSpace (w p) := by
    change stressMatrix (w p) *ᵥ ((fun k ↦ dist (q k) (q j) ^ 2) -
      (fun k ↦ dist (p k) (p j) ^ 2)) = 0
    rw [Matrix.mulVec_sub, sub_eq_zero]
    funext a
    rw [stress_lengths hq, stress_lengths hω]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    by_cases hab : G.Adj a b
    · rw [he hab.symm]
    · simp [hω.2.1 a b hab]
  have h0 := zero_of_star hV hp hω hr hz j (by simp [z])
    (fun k hjk ↦ by simp [z, he hjk.symm])
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp (sub_eq_zero.mp (congrFun h0 i))

-- The maximal-rank condition makes the derivative span all measurements on the kernel.
private def realize {K : Submodule ℝ (V → ℝ)} (x : Fin d → K) : Points V d :=
  fun i ↦ WithLp.toLp 2 fun k ↦ (x k).val i

private def completeMap (K : Submodule ℝ (V → ℝ)) (d : ℕ) (x : Fin d → K) :=
  lengths (realize x)

private def edgeMap (G : SimpleGraph V) (K : Submodule ℝ (V → ℝ)) (d : ℕ) (x : Fin d → K) :=
  edges G (completeMap K d x)

omit [DecidableEq V] in
private theorem stress_direction {A : ℝ → Matrix V V ℝ} {B : Matrix V V ℝ}
    (ha : HasDerivAt A B 0) (hr : ∀ t : ℝ, (A t).rank ≤ (A 0).rank)
    (u v : V → ℝ) (hu : u ᵥ* A 0 = 0) (hv : A 0 *ᵥ v = 0) :
    u ⬝ᵥ (B *ᵥ v) = 0 := by
  have h : B ∈ tangentConeAt ℝ {M : Matrix V V ℝ | M.rank ≤ (A 0).rank} (A 0) := by
    refine mem_tangentConeAt_of_seq (𝓝[≠] (0 : ℝ)) (fun t : ℝ ↦ t⁻¹)
      (fun t ↦ A t - A 0) ?_ ?_ ?_
    · simpa using! ((ha.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))).sub_const (A 0))
    · exact Filter.Eventually.of_forall fun t ↦ by simpa using hr t
    · have he : slope A 0 = fun t ↦ t⁻¹ • (A t - A 0) := by
        funext t
        rw [slope_def_module, sub_zero]
      rw [← he]
      exact hasDerivAt_iff_tendsto_slope.mp ha
  rw [Matrix.RankManifold.tangentConeAt_setOf_rank_le _ rfl] at h
  exact h u v hu hv

private def lap : (V → V → ℝ) →ₗ[ℝ] Matrix V V ℝ where
  toFun := stressMatrix
  map_add' a b := by
    ext i j
    by_cases h : i = j <;> simp [stressMatrix, h, Finset.sum_add_distrib, add_comm]
  map_smul' a b := by
    ext i j
    by_cases h : i = j <;> simp [stressMatrix, h, Finset.mul_sum]

private theorem stress_of_annihilates {p : Points V d} {ω : V → V → ℝ}
    (hs : ∀ i j, ω i j = ω j i) (he : ∀ i j, ¬ G.Adj i j → ω i j = 0)
    (hk : ∀ k, stressMatrix ω *ᵥ (fun i ↦ p i k) = 0) : IsEquilibriumStress G p ω := by
  refine ⟨hs, he, fun i ↦ ?_⟩
  ext k
  have h := congrFun (hk k) i
  rw [laplacian_apply (fun j ↦ he j j (G.loopless.irrefl j))] at h
  simp [vsub_eq_sub, mul_sub, Finset.sum_sub_distrib] at h ⊢
  linarith

private theorem vec_null {p : Points V d} {ω : V → V → ℝ}
    (hω : IsEquilibriumStress G p ω) {z : V → ℝ} (hz : z ∈ nullSpace ω) :
    z ᵥ* stressMatrix ω = 0 := by
  have he : (stressMatrix ω)ᵀ = stressMatrix ω := by
    ext i j
    by_cases h : i = j
    · subst j; rfl
    · simp [stressMatrix, h, Ne.symm h, hω.1 j i]
  rw [← mulVec_transpose, he]
  exact hz

private theorem stress_solve {p : Points V d} {ω : V → V → ℝ}
    (hω : IsEquilibriumStress G p ω) (b : V → ℝ)
    (hb : ∀ z ∈ nullSpace ω, z ⬝ᵥ b = 0) : ∃ u, stressMatrix ω *ᵥ u = b := by
  change b ∈ LinearMap.range (stressMatrix ω).mulVecLin
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro l hl
  let z := fun i ↦ l (Pi.single i 1)
  have hz : z ∈ nullSpace ω := by
    change stressMatrix ω *ᵥ z = 0
    funext i
    have hi := (Submodule.mem_dualAnnihilator _).mp hl _
      (LinearMap.mem_range_self (stressMatrix ω).mulVecLin (Pi.single i 1))
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, dual_coefficients] at hi
    change ∑ j, stressMatrix ω i j * z j = 0
    rw [← hi]
    apply Finset.sum_congr rfl
    intro j _
    change stressMatrix ω i j * z j = z j * stressMatrix ω j i
    rw [mul_comm]
    by_cases h : i = j
    · subst j; rfl
    · simp [stressMatrix, h, Ne.symm h, hω.1 j i]
  rw [dual_coefficients]
  exact hb _ hz

omit [Fintype V] [DecidableEq V] in
private theorem polynomial_path (p : Points V d) (u : Fin d → V → ℝ)
    (r : MvPolynomial (V × Fin d) ℚ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ MvPolynomial.aeval
      (fun e : V × Fin d ↦ p e.1 e.2 + t * u e.2 e.1) r) 0 := by
  induction r using MvPolynomial.induction_on with
  | C c => simp
  | add r s hr hs => simp only [map_add]; exact hr.add hs
  | mul_X r i hr =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hr.mul (by fun_prop)

-- Differentiating the equilibrium equations along a prescribed motion gives the stress
-- variation modulo stresses of the original framework.
private theorem stress_variation {p : Points V d} {w : Points V d → V → V → ℝ}
    (hw : polynomialStress G d w) (u : Fin d → V → ℝ) :
    ∃ b : V → V → ℝ, (∀ i j, b i j = b j i) ∧ (∀ i j, ¬G.Adj i j → b i j = 0) ∧
      (∀ k, stressMatrix b *ᵥ (fun i ↦ p i k) + stressMatrix (w p) *ᵥ u k = 0) ∧
      ∃ A : ℝ → Matrix V V ℝ, A 0 = stressMatrix (w p) ∧ HasDerivAt A (stressMatrix b) 0 ∧
        ∀ t, ∃ q, A t = stressMatrix (w q) := by
  let q : ℝ → Points V d := fun t i ↦ WithLp.toLp 2 fun k ↦ p i k + t * u k i
  have hq : q 0 = p := by ext; simp [q]
  let b (i j : V) := deriv (fun t ↦ w (q t) i j) 0
  have hb (i j : V) : HasDerivAt (fun t ↦ w (q t) i j) (b i j) 0 := by
    apply DifferentiableAt.hasDerivAt
    obtain ⟨r, hr⟩ := hw.1 i j
    simp_rw [hr]
    exact polynomial_path p u r
  let A := fun t ↦ stressMatrix (w (q t))
  have ha : HasDerivAt A (stressMatrix b) 0 := by
    have hw' : HasDerivAt (fun t ↦ w (q t)) b 0 :=
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr (hb i)
    exact (lap (V := V)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hw'
  refine ⟨b, ?_, ?_, ?_, A, by simp [A, hq], ha, fun t ↦ ⟨q t, rfl⟩⟩
  · intro i j
    unfold b
    rw [show (fun t ↦ w (q t) i j) = (fun t ↦ w (q t) j i) from
      funext fun t ↦ (hw.2.1 (q t)).1 i j]
  · intro i j h
    unfold b
    simp_rw [fun t ↦ (hw.2.1 (q t)).2.1 i j h]
    simp
  · intro k
    funext i
    have hentry (j : V) : HasDerivAt (fun t ↦ A t i j) (stressMatrix b i j) 0 := by
      by_cases h : i = j
      · subst j
        simp only [A, stressMatrix, Matrix.of_apply, ↓reduceIte]
        exact HasDerivAt.fun_sum fun j _ ↦ hb i j
      · simp only [A, stressMatrix, Matrix.of_apply, h, ↓reduceIte]
        exact (hb i j).neg
    have hvel (j : V) : HasDerivAt (fun t ↦ q t j k) (u k j) 0 := by
      simpa [q] using (((hasDerivAt_id' (0 : ℝ)).mul_const (u k j)).const_add (p j k))
    have hz (t : ℝ) : ∑ j, A t i j * q t j k = 0 := by
      have h : stressMatrix (w (q t)) *ᵥ (fun j ↦ q t j k) = 0 :=
        coord_mem_nullSpace (hw.2.1 _) k
      exact congrFun h i
    have hder := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hentry j).fun_mul (hvel j)
    simp only [hz] at hder
    have h0 := hder.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    simpa [Matrix.mulVec, dotProduct, A, hq, Finset.sum_add_distrib] using h0

private theorem maximal_direction {p : Points V d} (hp : IsGenericConfiguration p)
    {w : Points V d → V → V → ℝ} (hw : polynomialStress G d w)
    (hm : ∀ ω, IsEquilibriumStress G p ω → (stressMatrix ω).rank ≤ (stressMatrix (w p)).rank)
    (c : Pairs V) (hc : ∀ k : Fin d, ∀ z ∈ nullSpace (w p),
      z ⬝ᵥ (stressMatrix (weights G c) *ᵥ (fun i ↦ p i k)) = 0)
    (v : V → ℝ) (hv : v ∈ nullSpace (w p)) : v ⬝ᵥ (stressMatrix (weights G c) *ᵥ v) = 0 := by
  let W := w p
  let m := weights G c
  have hW := hw.2.1 p
  choose u hu using fun k ↦ stress_solve hW _ (hc k)
  obtain ⟨b, bs, be, hb, A, ha, hd, hr⟩ := stress_variation (p := p) hw (-u)
  have hv' := vec_null hW hv
  have hB : v ⬝ᵥ (stressMatrix b *ᵥ v) = 0 := by
    refine stress_direction hd ?_ _ _ (by rw [ha]; exact hv') (by rw [ha]; exact hv)
    intro t
    obtain ⟨q, hq⟩ := hr t
    rw [ha, hq]
    exact rank_specialize hp hw q
  let D := m - b
  have hD : IsEquilibriumStress G p D := by
    refine stress_of_annihilates ?_ ?_ ?_
    · intro i j
      simp only [D, m, Pi.sub_apply, weights_symm G c i j, bs i j]
    · intro i j h
      simp [D, m, weights_off G c i j h, be i j h]
    · intro k
      have h := hb k
      rw [Pi.neg_apply, Matrix.mulVec_neg, hu k, ← sub_eq_add_neg, sub_eq_zero] at h
      change lap (m - b) *ᵥ _ = _
      rw [map_sub, Matrix.sub_mulVec, sub_eq_zero]
      exact h.symm
  have hline (t : ℝ) : IsEquilibriumStress G p (W + t • D) := by
    refine stress_of_annihilates ?_ ?_ ?_
    · intro i j
      simp only [Pi.add_apply, Pi.smul_apply, W, hW.1 i j, hD.1 i j]
    · intro i j h
      simp [W, hW.2.1 i j h, hD.2.1 i j h]
    · intro k
      change lap (W + t • D) *ᵥ _ = _
      rw [map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
        show lap W *ᵥ (fun i ↦ p i k) = 0 from coord_mem_nullSpace hW k,
        show lap D *ᵥ (fun i ↦ p i k) = 0 from coord_mem_nullSpace hD k, smul_zero, add_zero]
  let L := fun t : ℝ ↦ lap W + t • lap D
  have hL : L 0 = stressMatrix (w p) := by simp [L, W]; rfl
  have hdL : HasDerivAt L (lap D) 0 := by
    simpa only [L, one_smul] using!
      (((hasDerivAt_id' (0 : ℝ)).smul_const (lap D)).const_add (lap W))
  have hrL : ∀ t, (L t).rank ≤ (L 0).rank := by
    intro t
    rw [hL, show L t = lap (W + t • D) by simp [L]]
    exact hm _ (hline t)
  have h := stress_direction hdL hrL v v (by rw [hL]; exact hv') (by rw [hL]; exact hv)
  rw [show lap D = stressMatrix m - stressMatrix b from map_sub lap m b,
    Matrix.sub_mulVec, dotProduct_sub, hB, sub_zero] at h
  exact h

private def pairForm (z v : V → ℝ) (e : V × V) :=
  (z e.1 - z e.2) * (v e.1 - v e.2)

omit [Fintype V] [DecidableEq V] in
private theorem complete_eq {K : Submodule ℝ (V → ℝ)} (x : Fin d → K) :
    completeMap K d x = ∑ k, pairForm (x k).val (x k).val := by
  ext e
  simp only [completeMap, lengths, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp [realize, Finset.sum_apply, pairForm, pow_two]

omit [DecidableEq V] in
private theorem smooth_complete (K : Submodule ℝ (V → ℝ)) (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (completeMap K d) := by
  apply contDiff_pi.mpr
  intro e
  simp_rw [complete_eq, Finset.sum_apply, pairForm]
  have h (k : Fin d) (i : V) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin d → K ↦ (x k).val i) :=
    ((LinearMap.proj i).comp (K.subtype.comp (LinearMap.proj k)) :
      (Fin d → K) →ₗ[ℝ] ℝ).toContinuousLinearMap.contDiff
  exact ContDiff.sum fun k _ ↦ (h k e.1 |>.sub (h k e.2)).mul ((h k e.1).sub (h k e.2))

omit [DecidableEq V] in
private theorem smooth_edges (G : SimpleGraph V) (K : Submodule ℝ (V → ℝ)) (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (edgeMap G K d) :=
  (edges G).toContinuousLinearMap.contDiff.comp (smooth_complete K d)

omit [Fintype V] [DecidableEq V] in
private theorem complete_deriv [Finite V] {K : Submodule ℝ (V → ℝ)} (x z : Fin d → K) :
    fderiv ℝ (completeMap K d) x z = (2 : ℝ) • ∑ k, pairForm (z k).val (x k).val := by
  let _ := Fintype.ofFinite V
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • z) z 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add x)
  have hf := ((smooth_complete K d).differentiable (by simp) x).hasFDerivAt
  apply (hf.comp_hasDerivAt_of_eq 0 hline (by simp)).unique
  apply hasDerivAt_pi.mpr
  intro e
  simp only [Function.comp_apply, complete_eq, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Finset.mul_sum, pairForm, Pi.add_apply, Submodule.coe_add, Submodule.coe_smul_of_tower]
  apply HasDerivAt.fun_sum
  intro k _
  have h (i : V) : HasDerivAt (fun t : ℝ ↦ (x k).val i + t * (z k).val i) ((z k).val i) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const ((z k).val i)).const_add ((x k).val i))
  have hu := (h e.1).fun_sub (h e.2)
  convert hu.fun_mul hu using 1
  simp
  ring

omit [Fintype V] [DecidableEq V] in
private theorem edge_deriv [Finite V] (G : SimpleGraph V) {K : Submodule ℝ (V → ℝ)}
    (x z : Fin d → K) :
    fderiv ℝ (edgeMap G K d) x z = edges G (fderiv ℝ (completeMap K d) x z) := by
  let _ := Fintype.ofFinite V
  have h := (edges G).toContinuousLinearMap.hasFDerivAt.comp x
    ((smooth_complete K d).differentiable (by simp) x).hasFDerivAt
  exact DFunLike.congr_fun h.fderiv z

private theorem weighted_pair (G : SimpleGraph V) (l : Dual ℝ (Pairs V)) (z v : V → ℝ) :
    l (edges G (pairForm z v)) =
      2 * (z ⬝ᵥ (stressMatrix (weights G (fun e ↦ l (Pi.single e 1))) *ᵥ v)) := by
  classical
  let c : Pairs V := fun e ↦ l (Pi.single e 1)
  let b := edges G c
  let w := weights G c
  have hs (i j : V) : l (Pi.single (i, j) 1) * edges G (pairForm z v) (i, j) =
      b (i, j) * (z i - z j) * (v i - v j) := by
    by_cases h : G.Adj i j <;> simp [b, c, edges, pairForm, h, mul_assoc]
  rw [dual_coefficients, Fintype.sum_prod_type]
  have hz (i : V) := weights_off G c i i (G.loopless.irrefl i)
  simp only [hs, dotProduct, Finset.mul_sum]
  let F := fun i j ↦ b (i, j) * z i * (v i - v j)
  let R := fun i j ↦ b (i, j) * z j * (v j - v i)
  calc
    _ = ∑ i, ∑ j, (F i j + R i j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold F R
      ring
    _ = ∑ i, ∑ j, (F i j + R j i) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := R)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [laplacian_apply hz, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change F i j + R j i = 2 * (z i * (w i j * (v i - v j)))
      unfold F R w weights b
      ring

private theorem restricted_range {p : Points V d} (hp : IsGenericConfiguration p)
    {w : Points V d → V → V → ℝ} (hw : polynomialStress G d w)
    (hm : ∀ ω, IsEquilibriumStress G p ω → (stressMatrix ω).rank ≤ (stressMatrix (w p)).rank) :
    let K := nullSpace (w p)
    ∃ x : Fin d → K, realize x = p ∧
      ∀ y : Fin d → K, edgeMap G K d y ∈ (fderiv ℝ (edgeMap G K d) x).range := by
  let K := nullSpace (w p)
  let x : Fin d → K := fun k ↦ ⟨_, coord_mem_nullSpace (hw.2.1 p) k⟩
  refine ⟨x, rfl, fun y ↦ ?_⟩
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro l hl
  let c := fun e ↦ l (Pi.single e 1)
  have hc (k : Fin d) (z : V → ℝ) (hz : z ∈ K) :
      z ⬝ᵥ (stressMatrix (weights G c) *ᵥ (fun i ↦ p i k)) = 0 := by
    let v : Fin d → K := Pi.single k ⟨z, hz⟩
    have hv := (Submodule.mem_dualAnnihilator _).mp hl _
      (LinearMap.mem_range_self (fderiv ℝ (edgeMap G K d) x).toLinearMap v)
    change l (fderiv ℝ (edgeMap G K d) x v) = 0 at hv
    rw [edge_deriv, complete_deriv, Finset.sum_eq_single k] at hv
    · rw [map_smul, map_smul, smul_eq_mul, weighted_pair] at hv
      simpa [x, v, c] using hv
    · intro j _ hj
      ext e
      simp [v, hj, pairForm]
    · simp
  unfold edgeMap
  rw [complete_eq, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [weighted_pair, maximal_direction hp hw hm c hc _ (y k).property, mul_zero]

private def diffRank {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (x : X) :=
  finrank ℝ (LinearMap.range (fderiv ℝ f x : X →ₗ[ℝ] Y))

section GramRank

open Submodule

private def gramRange (A K : Submodule ℝ (V → ℝ)) : Submodule ℝ (Pairs V) :=
  span ℝ {p | ∃ u ∈ A, ∃ v ∈ K, pairForm u v = p}

private def pairRight (u : V → ℝ) (K : Submodule ℝ (V → ℝ)) : K →ₗ[ℝ] Pairs V where
  toFun v := pairForm u v.val
  map_add' := by intros; ext; simp [pairForm]; ring
  map_smul' := by intros; ext; simp [pairForm]; ring

omit [Fintype V] [DecidableEq V] in
private theorem pair_comm (u v : V → ℝ) : pairForm u v = pairForm v u := by
  ext; simp [pairForm, mul_comm]

omit [Fintype V] [DecidableEq V] in
private theorem gram_insert (A K : Submodule ℝ (V → ℝ)) (u : V → ℝ) :
    gramRange (A ⊔ span ℝ {u}) K = gramRange A K ⊔ (pairRight u K).range := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨a, ha, v, hv, rfl⟩
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_sup.mp ha
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hc
    refine mem_sup.mpr ⟨_, subset_span ⟨b, hb, v, hv, rfl⟩, _,
      LinearMap.mem_range_self (pairRight u K) (r • (⟨v, hv⟩ : K)), ?_⟩
    ext e
    simp [pairRight, pairForm]
    ring
  · refine sup_le (span_le.mpr ?_) ?_
    · rintro _ ⟨a, ha, v, hv, rfl⟩
      exact subset_span ⟨a, mem_sup_left ha, v, hv, rfl⟩
    · rintro _ ⟨v, rfl⟩
      exact subset_span ⟨u, mem_sup_right (subset_span (mem_singleton _)), v.val, v.property, rfl⟩

-- Testing a distance matrix against two linear functionals that vanish on constants
-- eliminates both diagonal terms of its polarization.
private def testPair (f g : Dual ℝ (V → ℝ)) : Dual ℝ (Pairs V) :=
  f.comp (LinearMap.pi fun i ↦ g.comp (LinearMap.pi fun j ↦ LinearMap.proj (i, j)))

omit [Fintype V] [DecidableEq V] in
private theorem test_pair_apply (f g : Dual ℝ (V → ℝ)) (hf : f 1 = 0) (hg : g 1 = 0)
    (u v : V → ℝ) : testPair f g (pairForm u v) = -(f u * g v + f v * g u) := by
  change f (fun i ↦ g (fun j ↦ pairForm u v (i, j))) = _
  have he : (fun i ↦ g (fun j ↦ pairForm u v (i, j))) =
      g (u * v) • (1 : V → ℝ) - g v • u - g u • v := by
    funext i
    have hr : (fun j ↦ pairForm u v (i, j)) =
        (u i * v i) • (1 : V → ℝ) - u i • v - v i • u + u * v := by
      ext j
      simp [pairForm]
      ring
    rw [hr]
    simp [hg]
    ring
  rw [he]
  simp [hf]
  ring

omit [Fintype V] [DecidableEq V] in
private theorem new_pair_mem {A K : Submodule ℝ (V → ℝ)} (h1 : 1 ∈ A) {u : V → ℝ}
    (hu : u ∉ A) (huK : u ∈ K) (v : V → ℝ) : pairForm u v ∈ gramRange A K ↔ v ∈ A := by
  classical
  refine ⟨fun hv ↦ ?_, fun hv ↦ subset_span ⟨v, hv, u, huK, pair_comm v u⟩⟩
  have test (f g : Dual ℝ (V → ℝ)) (hf : f ∈ A.dualAnnihilator) (hg : g ∈ A.dualAnnihilator) :
      f u * g v + f v * g u = 0 := by
    have hf' := (mem_dualAnnihilator _).mp hf
    have hg' := (mem_dualAnnihilator _).mp hg
    have he := test_pair_apply f g (hf' _ h1) (hg' _ h1)
    have hh : gramRange A K ≤ LinearMap.ker (testPair f g) := by
      apply span_le.mpr
      rintro _ ⟨a, ha, b, _, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, he, hf' a ha, hg' a ha]
      simp
    have hz := LinearMap.mem_ker.mp (hh hv)
    rwa [he, neg_eq_zero] at hz
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hu ⊢
  push Not at hu
  obtain ⟨f, hf, hfu⟩ := hu
  have hz : f v = 0 := by
    have h := test f f hf hf
    apply (mul_eq_zero.mp (show f u * f v = 0 by linarith)).resolve_left hfu
  intro g hg
  have h := test f g hf hg
  rw [hz, zero_mul, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hfu

private theorem add_range_rank {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (A : Submodule ℝ F) (f : E →ₗ[ℝ] F) :
    finrank ℝ (A ⊔ f.range : Submodule ℝ F) + finrank ℝ (LinearMap.ker (A.mkQ.comp f)) =
      finrank ℝ A + finrank ℝ E := by
  let B := A ⊔ f.range
  let g := A.mkQ.domRestrict B
  have hg : g.range = (A.mkQ.comp f).range := by
    rw [LinearMap.range_comp, LinearMap.range_domRestrict, show B = A ⊔ f.range from rfl,
      Submodule.map_sup]
    have ha : A.map A.mkQ = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨v, hv, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero A).mpr hv
    rw [ha, bot_sup_eq]
  have hk : g.ker.map B.subtype = A := by
    rw [show g = A.mkQ.comp B.subtype from rfl, LinearMap.ker_comp, Submodule.map_comap_eq,
      Submodule.range_subtype, ker_mkQ, inf_eq_right.mpr (show A ≤ B from le_sup_left)]
  have hh := g.finrank_range_add_finrank_ker
  rw [hg, ← B.finrank_map_subtype_eq g.ker, hk] at hh
  change finrank ℝ B + _ = _
  have := (A.mkQ.comp f).finrank_range_add_finrank_ker
  omega

omit [Fintype V] [DecidableEq V] in
private theorem gram_growth [Finite V] {A K : Submodule ℝ (V → ℝ)} (h1 : 1 ∈ A) (ha : A ≤ K)
    {u : V → ℝ} (hu : u ∉ A) (huK : u ∈ K) :
    finrank ℝ (gramRange (A ⊔ span ℝ {u}) K) + finrank ℝ A =
      finrank ℝ (gramRange A K) + finrank ℝ K := by
  let f := (gramRange A K).mkQ.comp (pairRight u K)
  have hker (v : K) : v ∈ f.ker ↔ v.val ∈ A := by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact new_pair_mem h1 hu huK v.val
  have he : f.ker.map K.subtype = A := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hker z).mp hz
    · intro hv
      exact ⟨⟨v, ha hv⟩, (hker _).mpr hv, rfl⟩
  have ht := add_range_rank (gramRange A K) (pairRight u K)
  rw [gram_insert, ← ht, ← K.finrank_map_subtype_eq f.ker, he]

private def columnSpan {K : Submodule ℝ (V → ℝ)} (x : Fin d → K) (s : Finset (Fin d)) :=
  span ℝ (insert (1 : V → ℝ) ((fun i ↦ (x i).val) '' (s : Set (Fin d))))

omit [Fintype V] [DecidableEq V] in
private theorem one_mem_columns {K : Submodule ℝ (V → ℝ)} (x : Fin d → K) (s : Finset (Fin d)) :
    1 ∈ columnSpan x s := subset_span (mem_insert _ _)

omit [Fintype V] [DecidableEq V] in
private theorem columns_le {K : Submodule ℝ (V → ℝ)} (h1 : 1 ∈ K) (x : Fin d → K)
    (s : Finset (Fin d)) : columnSpan x s ≤ K := by
  apply span_le.mpr
  rintro _ (rfl | ⟨i, -, rfl⟩)
  · exact h1
  · exact (x i).property

omit [Fintype V] [DecidableEq V] in
private theorem gram_dimension [Finite V] [Nonempty V] {K : Submodule ℝ (V → ℝ)} (h1 : 1 ∈ K)
    (x : Fin d → K) (s : Finset (Fin d)) :
    let A := columnSpan x s
    finrank ℝ A ≤ s.card + 1 ∧
      2 * finrank ℝ (gramRange A K) + finrank ℝ A ^ 2 + 2 * finrank ℝ K =
        2 * finrank ℝ A * finrank ℝ K + finrank ℝ A := by
  induction s using Finset.induction_on with
  | empty =>
    have he : columnSpan x ∅ = span ℝ {1} := by simp [columnSpan]
    have hz : gramRange (columnSpan x ∅) K = ⊥ := by
      rw [he]
      apply eq_bot_iff.mpr
      apply span_le.mpr
      rintro _ ⟨a, ha, v, _, rfl⟩
      obtain ⟨r, rfl⟩ := mem_span_singleton.mp ha
      rw [SetLike.mem_coe, Submodule.mem_bot]
      ext e; simp [pairForm]
    dsimp only
    rw [hz, he, finrank_span_singleton one_ne_zero]
    simp
    omega
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    have he : columnSpan x (insert i s) = columnSpan x s ⊔ span ℝ {(x i).val} := by
      rw [columnSpan, columnSpan, ← span_union, Finset.coe_insert, Set.image_insert_eq]
      congr 1
      ext v
      simp [or_left_comm]
    rw [he, Finset.card_insert_of_notMem hi]
    by_cases h : (x i).val ∈ columnSpan x s
    · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h)]
      exact ⟨by omega, ih.2⟩
    · have hg := gram_growth (one_mem_columns x s) (columns_le h1 x s) h (x i).property
      rw [finrank_sup_span_singleton h]
      exact ⟨by omega, by nlinarith [ih.2]⟩

omit [Fintype V] [DecidableEq V] in
private theorem range_complete [Finite V] {K : Submodule ℝ (V → ℝ)} (x : Fin d → K) :
    (fderiv ℝ (completeMap K d) x).range = gramRange (columnSpan x Finset.univ) K := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    change fderiv ℝ (completeMap K d) x z ∈ _
    rw [complete_deriv]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro k _
    exact subset_span ⟨(x k).val, subset_span (Or.inr ⟨k, Finset.mem_univ k, rfl⟩),
      (z k).val, (z k).property, pair_comm _ _⟩
  · apply span_le.mpr
    rintro _ ⟨a, ha, v, hv, rfl⟩
    let f := (fderiv ℝ (completeMap K d) x).toLinearMap
    rw [SetLike.mem_coe, pair_comm]
    let g := pairRight v (⊤ : Submodule ℝ (V → ℝ))
    let L : (V → ℝ) →ₗ[ℝ] Pairs V := g.comp (LinearMap.id.codRestrict ⊤ fun _ ↦ trivial)
    change L a ∈ f.range
    suffices columnSpan x Finset.univ ≤ f.range.comap L from this ha
    apply span_le.mpr
    rintro _ (rfl | ⟨k, -, rfl⟩)
    · change L 1 ∈ f.range
      rw [show L 1 = 0 by change pairForm v (1 : V → ℝ) = 0; ext; simp [pairForm]]
      exact f.range.zero_mem
    · change pairForm v (x k).val ∈ f.range
      rw [← Submodule.smul_mem_iff _ (show (2 : ℝ) ≠ 0 by norm_num)]
      refine ⟨Pi.single k ⟨v, hv⟩, ?_⟩
      change fderiv ℝ (completeMap K d) x _ = _
      rw [complete_deriv, Finset.sum_eq_single k]
      · simp
      · intro j _ hj; ext; simp [hj, pairForm]
      · simp

end GramRank

-- A deficient configuration loses at least two independent Gram coordinates.
omit [DecidableEq V] in
private theorem rank_gap {K : Submodule ℝ (V → ℝ)} (h1 : (1 : V → ℝ) ∈ K)
    (hk : d + 1 < finrank ℝ K) {x : Fin d → K} (hx : IsGenericConfiguration (realize x))
    (a : Fin d → K) :
    diffRank (completeMap K d) a + 1 ≠ diffRank (completeMap K d) x := by
  have hv : d + 1 < Fintype.card V := by simpa using hk.trans_le K.finrank_le
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have form (b : Fin d → K) :
      let r := finrank ℝ (columnSpan b Finset.univ)
      r ≤ d + 1 ∧ 2 * diffRank (completeMap K d) b + r ^ 2 + 2 * finrank ℝ K =
        2 * r * finrank ℝ K + r := by
    have hr : diffRank (completeMap K d) b = finrank ℝ (gramRange (columnSpan b Finset.univ) K) :=
      congrArg (fun B : Submodule ℝ (Pairs V) ↦ finrank ℝ B) (range_complete b)
    rw [hr]
    simpa only [Finset.card_univ, Fintype.card_fin] using gram_dimension h1 b Finset.univ
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (show d + 1 ≤ (Finset.univ : Finset V).card by simpa using hv.le)
  have hl : d + 1 ≤ finrank ℝ (columnSpan x Finset.univ) := by
    have he := interpolateValues hx (one_mem_columns x Finset.univ)
      (fun i ↦ Submodule.subset_span (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)) hs
    simpa [hs] using LinearMap.finrank_le_finrank_of_surjective he
  obtain ⟨ha, hda⟩ := form a
  obtain ⟨hxx, hdx⟩ := form x
  rw [le_antisymm hxx hl] at hdx
  intro h
  by_cases he : finrank ℝ (columnSpan a Finset.univ) = d + 1
  · rw [he] at hda; omega
  let r := finrank ℝ (columnSpan a Finset.univ)
  have hr : r + 1 ≤ d + 1 := by dsimp [r]; omega
  have hgap : 4 ≤ (d + 1 - r) * (2 * finrank ℝ K + 1 - (d + 1) - r) := by
    exact Nat.le_trans (by decide : 4 ≤ 1 * 4) (Nat.mul_le_mul (by omega) (by omega))
  change 2 * _ + r ^ 2 + _ = 2 * r * _ + r at hda
  zify [show r ≤ d + 1 by omega, show d + 1 ≤ 2 * finrank ℝ K + 1 by omega,
    show r ≤ 2 * finrank ℝ K + 1 - (d + 1) by omega] at hgap h hda hdx
  nlinarith

open MeasureTheory TopologicalSpace

-- Choose the regular value in the target. Avoiding the frontiers of these open images
-- ensures that every dense open condition remains dense on the entire fiber.
private theorem regular_slice {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (g : X → Y) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (S : Set X) (hS : S ∈ residual X)
    (x₀ : X) (hsub : Function.Surjective (fderiv ℝ g x₀)) :
    ∃ x : X, (∀ z, g z = g x → Function.Surjective (fderiv ℝ g z)) ∧
      Dense {z : {z : X // g z = g x} | z.val ∈ S} := by
  classical
  let _ := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let μ : Measure Y := Measure.addHaar
  let R := {x : X | Function.Surjective (fderiv ℝ g x)}
  have hR : IsOpen R := ContinuousLinearMap.isOpen_surjective.preimage
    (hg.continuous_fderiv (by simp))
  have hopen {U : Set X} (ho : IsOpen U) (hu : U ⊆ R) : IsOpen (g '' U) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [← (hg.hasStrictFDerivAt (x := x) (by simp)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.mpr (hu hx))]
    exact image_mem_map (ho.mem_nhds hx)
  have hnull : μ (g '' Rᶜ) = 0 := by
    simpa [R] using! MathlibExt.Geometry.Manifold.SardWanted.sard_euclidean_open
      X Y μ univ isOpen_univ g hg.contDiffOn
  obtain ⟨C, hC, he⟩ := (isSigmaCompact_univ.of_isClosed_subset hR.isClosed_compl
    (subset_univ _)).image hg.continuous
  have hreg (n : ℕ) : ∀ᶠ y in residual Y, y ∉ C n := by
    refine residual_of_dense_open (hC n).isClosed.isOpen_compl (dense_iff_inter_open.mpr ?_)
    intro U ho hne
    by_contra hm
    have hle : U ⊆ C n := by
      intro y hy
      by_contra hn
      exact hm ⟨y, hy, hn⟩
    exact (ho.measure_pos μ hne).ne' (measure_mono_null (hle.trans (he ▸ subset_iUnion C n)) hnull)
  obtain ⟨D, hDo, hDd, hDc, hDS⟩ := mem_residual_iff.mp hS
  have : Countable D := hDc.to_subtype
  let W (b : countableBasis X) (s : D) := g '' ((b.val ∩ R) ∩ s.val)
  have hav (b : countableBasis X) (s : D) : ∀ᶠ y in residual Y, y ∉ frontier (W b s) := by
    have hw := hopen (((isOpen_of_mem_countableBasis b.2).inter hR).inter (hDo _ s.2))
      (fun _ h ↦ h.1.2)
    apply residual_of_dense_open isClosed_frontier.isOpen_compl
    apply interior_eq_empty_iff_dense_compl.mp
    rw [← frontier_compl]
    exact interior_frontier hw.isClosed_compl
  have ha := eventually_countable_forall.mpr fun b ↦ eventually_countable_forall.mpr (hav b)
  have hb := (eventually_countable_forall.mpr hreg).and ha
  obtain ⟨_, ⟨x, -, rfl⟩, hx, hx'⟩ := (dense_of_mem_residual hb).inter_open_nonempty _
    (hopen hR (Set.Subset.refl R)) ⟨_, x₀, hsub, rfl⟩
  have hr (z) (hz : g z = g x) : z ∈ R := by
    by_contra hn
    have hmem : g x ∈ ⋃ n, C n := he ▸ ⟨z, hn, hz⟩
    obtain ⟨n, hn'⟩ := mem_iUnion.mp hmem
    exact hx n hn'
  refine ⟨x, hr, ?_⟩
  let Z := {z : X // g z = g x}
  have : CompleteSpace Z :=
    (isClosed_eq hg.continuous (continuous_const (y := g x))).completeSpace_coe
  have each (s : D) : ∀ᶠ z : Z in residual Z, z.val ∈ s.val := by
    apply residual_of_dense_open ((hDo _ s.2).preimage continuous_subtype_val)
    apply dense_iff_inter_open.mpr
    intro U hU hne
    obtain ⟨A, hA, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨z, hz⟩ := hne
    obtain ⟨b, hb', hzb, hbA⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hz hA
    let B : countableBasis X := ⟨b, hb'⟩
    have hzR : z.val ∈ b ∩ R := ⟨hzb, hr _ z.property⟩
    have hcl : z.val ∈ closure ((b ∩ R) ∩ s.val) := by
      apply mem_closure_iff.mpr
      intro J hJ hzJ
      obtain ⟨j, ⟨hj, hj'⟩, hjs⟩ := (hDd _ s.2).inter_open_nonempty (J ∩ (b ∩ R))
        (hJ.inter ((isOpen_of_mem_countableBasis hb').inter hR)) ⟨_, hzJ, hzR⟩
      exact ⟨j, hj, hj', hjs⟩
    have hy : g x ∈ closure (W B s) :=
      z.property ▸ image_closure_subset_closure_image hg.continuous ⟨_, hcl, rfl⟩
    have hw : g x ∈ W B s := by
      by_contra hn
      exact hx' B s ⟨hy, fun hi ↦ hn (interior_subset hi)⟩
    obtain ⟨z', ⟨⟨hz'b, _⟩, hz's⟩, hz'⟩ := hw
    exact ⟨⟨z', hz'⟩, hbA hz'b, hz's⟩
  apply dense_of_mem_residual
  filter_upwards [eventually_countable_forall.mpr each] with z hz
  exact hDS fun s hs ↦ hz ⟨s, hs⟩

private theorem slice_minimum {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (g : X → Y) (φ h : X → ℝ) (hφ : Continuous φ) (hh : Continuous h) (a : X)
    (hdiff : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (g z, h z)))
    (hsur : Function.Surjective (fderiv ℝ (fun z ↦ (g z, h z)) a))
    (S : Set X) (hS : Dense {z : {z : X // g z = g a} | z.val ∈ S})
    (hmin : ∀ z, g z = g a → φ a ≤ φ z)
    (hu : ∀ z ∈ S, ∀ w, g w = g z → φ w = φ z → h w = h z) : False := by
  have := FiniteDimensional.completeSpace ℝ X
  have := FiniteDimensional.completeSpace ℝ Y
  let A := fun z ↦ (g z, h z)
  have hA := hdiff.hasStrictFDerivAt (x := a) (by simp)
  have hs : (fderiv ℝ A a).range = ⊤ := LinearMap.range_eq_top.mpr hsur
  have hop : Filter.map A (𝓝 a) = 𝓝 (A a) := hA.map_nhds_eq_of_surj hs
  have side (U : Set X) (ho : IsOpen U) (ha : a ∈ U) (J : Set ℝ) (hj : IsOpen J)
      (hc : h a ∈ closure J) : ∃ z ∈ U, g z = g a ∧ z ∈ S ∧ h z ∈ J := by
    have him : A '' U ∈ 𝓝 (A a) := hop ▸ image_mem_map (ho.mem_nhds ha)
    have hn : (fun t : ℝ ↦ (g a, t)) ⁻¹' (A '' U) ∈ 𝓝 (h a) :=
      (continuous_const.prodMk continuous_id).continuousAt him
    obtain ⟨t, ⟨z, hz, he⟩, ht⟩ := mem_closure_iff_nhds.mp hc _ hn
    have hg : g z = g a := congrArg Prod.fst he
    have hh' : h z = t := congrArg Prod.snd he
    let Z := {z : X // g z = g a}
    have hZ : IsOpen {w : Z | w.val ∈ U ∧ h w.val ∈ J} :=
      (ho.preimage continuous_subtype_val).inter (hj.preimage (hh.comp continuous_subtype_val))
    obtain ⟨w, ⟨hw, hw'⟩, hmem⟩ := hS.inter_open_nonempty _ hZ
      ⟨⟨z, hg⟩, hz, hh'.symm ▸ ht⟩
    exact ⟨w, hw, w.property, hmem, hw'⟩
  let e := hA.implicitToOpenPartialHomeomorph A (fderiv ℝ A a) hs
  have he (z : X) : (e z).1 = A z := hA.implicitToOpenPartialHomeomorph_fst hs z
  have ha : a ∈ e.source := hA.mem_implicitToOpenPartialHomeomorph_source hs
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp e.open_target (e a) (e.map_source ha)
  let B := Metric.ball (e a) δ
  have haB : e a ∈ B := Metric.mem_ball_self hδ
  have ho := e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hb
  obtain ⟨b, ⟨u, huB, rfl⟩, hgb, hbS, hba⟩ := side _ ho ⟨e a, haB, e.left_inv ha⟩
    (Iio (h a)) isOpen_Iio (by simp)
  change h (e.symm u) < h a at hba
  have hbig := lt_of_le_of_ne (hmin _ hgb) fun heq ↦ hba.ne' (hu _ hbS a hgb.symm heq)
  obtain ⟨c, hc, hgc, hcS, hca⟩ := side {z | φ z < φ (e.symm u)}
    (isOpen_lt hφ continuous_const) hbig (Ioi (h a)) isOpen_Ioi (by simp)
  let L := AffineMap.lineMap (k := ℝ) (e a) u
  have hL : Continuous L := by
    change Continuous (fun t : ℝ ↦ AffineMap.lineMap (e a) u t)
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have hLB (t : ℝ) (ht : t ∈ Icc 0 1) : L t ∈ B := (convex_ball _ _).lineMap_mem haB huB ht
  let w := fun t : ℝ ↦ e.symm (L t)
  have hw : ContinuousOn w (Icc 0 1) :=
    e.continuousOn_symm.comp hL.continuousOn (fun t ht ↦ hb (hLB t ht))
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc zero_le_one
    (hφ.continuousOn.comp hw (mapsTo_univ ..))
    (show φ c ∈ Icc (φ (w 0)) (φ (w 1)) by
      simpa [w, L, e.left_inv ha] using And.intro (hmin _ hgc) (show φ c ≤ φ (e.symm u) from hc.le))
  have hcoord : A (w t) = (L t).1 :=
    (he _).symm.trans (congrArg Prod.fst (e.right_inv (hb (hLB t ht))))
  have hu' : u.1 = A (e.symm u) := (congrArg Prod.fst (e.right_inv (hb huB))).symm.trans (he _)
  have hgwt := congrArg Prod.fst hcoord
  have hhwt := congrArg Prod.snd hcoord
  change g (w t) = t • (u.1.1 - (e a).1.1) + (e a).1.1 at hgwt
  change h (w t) = t * (u.1.2 - (e a).1.2) + (e a).1.2 at hhwt
  simp only [he, hu', A, hgb, sub_self, smul_zero, zero_add] at hgwt
  simp only [he, hu', A] at hhwt
  have hEq := hu c hcS (w t) (hgwt.trans hgc.symm) ht'
  change h a < h c at hca
  linarith [mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr hba.le)]

section RankComparison

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ Y] in
private theorem rank_comparison (D : X → Z) (hD : ContDiff ℝ (⊤ : ℕ∞) D) (L : Z →L[ℝ] Y)
    (a : X) (hs : Function.Surjective (fderiv ℝ (L ∘ D) a))
    (hno : ∀ h : Z →L[ℝ] ℝ, ¬Function.Surjective
      (fderiv ℝ (fun z ↦ (L (D z), h (D z))) a)) : diffRank D a = finrank ℝ Y := by
  let f := fderiv ℝ D a
  let g := fderiv ℝ (L ∘ D) a
  have hd := (hD.differentiable (by simp) a).hasFDerivAt
  have he : g = L.comp f := (L.hasFDerivAt.comp a hd).fderiv
  have hk : g.ker = f.ker := by
    ext v
    change g v = 0 ↔ f v = 0
    refine ⟨fun hv ↦ ?_, fun h ↦ by rw [he, ContinuousLinearMap.comp_apply, h, map_zero]⟩
    by_contra hne
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℝ hne
    let h := l.toContinuousLinearMap
    apply hno h
    have hg := ((L.contDiff.comp hD).differentiable (by simp) a).hasFDerivAt
    change Function.Surjective (fderiv ℝ (fun z ↦ ((L ∘ D) z, (h ∘ D) z)) a)
    rw [(hg.prodMk (h.hasFDerivAt.comp a hd)).fderiv]
    rintro ⟨y, t⟩
    obtain ⟨u, hu⟩ := hs y
    change g u = y at hu
    refine ⟨u + ((t - h (f u)) / h (f v)) • v, Prod.ext ?_ ?_⟩
    · change g _ = y
      simp [hv, hu]
    · change h (f _) = t
      have hne' : h (f v) ≠ 0 := hl
      simp [hne']
  have hr : g.range = ⊤ := LinearMap.range_eq_top.mpr hs
  have hf := f.toLinearMap.finrank_range_add_finrank_ker
  have hg := g.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ g.range + finrank ℝ g.ker = finrank ℝ X at hg
  rw [hr, hk, finrank_top] at hg
  change finrank ℝ f.range + finrank ℝ f.ker = finrank ℝ X at hf
  change finrank ℝ f.range = _
  omega

private theorem rank_of_unique (D : X → Z) (hD : ContDiff ℝ (⊤ : ℕ∞) D) (L : Z →L[ℝ] Y)
    (x : X) (hs : Function.Surjective (fderiv ℝ (L ∘ D) x))
    (hu : ∀ z, L (D z) = L (D x) → D z = D x) : diffRank D x = finrank ℝ Y := by
  apply rank_comparison D hD L x hs
  intro h hh
  let A := fun z ↦ (L (D z), h (D z))
  have hA : ContDiff ℝ (⊤ : ℕ∞) A := (L.contDiff.comp hD).prodMk (h.contDiff.comp hD)
  have hop := (hA.hasStrictFDerivAt (x := x) (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr hh)
  have him : Set.range A ∈ 𝓝 (A x) := by rw [← hop]; exact Filter.range_mem_map
  have hn : (fun t : ℝ ↦ (L (D x), t)) ⁻¹' Set.range A ∈ 𝓝 (h (D x)) :=
    (continuous_const.prodMk continuous_id).continuousAt him
  obtain ⟨t, ⟨z, hz⟩, ht⟩ := mem_closure_iff_nhds.mp
    (show h (D x) ∈ closure (Ioi (h (D x))) by simp) _ hn
  have he := hu z (congrArg Prod.fst hz)
  have ht' : h (D z) = t := congrArg Prod.snd hz
  exact ht.ne (he ▸ ht')

end RankComparison

omit [Fintype V] [DecidableEq V] in
private theorem residual_generic [Finite V] {K : Submodule ℝ (V → ℝ)} {x : Fin d → K}
    (hx : IsGenericConfiguration (realize x)) :
    {y : Fin d → K | IsGenericConfiguration (realize y)} ∈ residual _ := by
  classical
  let _ := Fintype.ofFinite V
  let I := V × Fin d
  let X := Fin d → K
  let c (e : I) : X →L[ℝ] ℝ :=
    ((LinearMap.proj e.1).comp (K.subtype.comp (LinearMap.proj e.2)) :
      X →ₗ[ℝ] ℝ).toContinuousLinearMap
  have each (f : {f : MvPolynomial I ℚ // f ≠ 0}) :
      ∀ᶠ y in residual X, MvPolynomial.aeval (coords (realize y)) f.1 ≠ 0 := by
    let g (y : X) : ℝ := MvPolynomial.aeval (coords (realize y)) f.1
    have ha : AnalyticOnNhd ℝ g Set.univ := by
      intro y _
      change AnalyticAt ℝ (fun z : X ↦ MvPolynomial.aeval (coords (realize z)) f.1) y
      simp_rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
      exact (AnalyticOnNhd.eval_continuousLinearMap' c
        (MvPolynomial.map (algebraMap ℚ ℝ) f.1)) y (mem_univ _)
    have hg : Continuous g := continuous_iff_continuousAt.mpr fun y ↦
      (ha y (mem_univ _)).continuousAt
    refine residual_of_dense_open (isOpen_ne_fun hg continuous_const) (dense_iff_inter_open.mpr ?_)
    intro U ho hne
    by_contra hn
    obtain ⟨y, hy⟩ := hne
    have hz : g =ᶠ[𝓝 y] 0 := by
      filter_upwards [ho.mem_nhds hy] with z hz
      by_contra h
      exact hn ⟨z, hz, h⟩
    have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ y) hz
    exact f.2 (hx.eq_zero_of_aeval_eq_zero _ (he (mem_univ x)))
  filter_upwards [eventually_countable_forall.mpr each] with y hy
  apply algebraicIndependent_iff.mpr
  intro f hf
  exact by_contradiction fun h ↦ hy ⟨f, h⟩ hf

omit [Fintype V] [DecidableEq V] in
private theorem connected_of_generic {p : Points V d} (hp : IsGenericConfiguration p)
    (hg : IsGloballyRigid G p) (k : Fin d) : G.Preconnected := by
  classical
  intro u v
  by_contra hn
  let q := fun i ↦ if G.Reachable u i then p i + (p v - p u) else p i
  have he : IsEquivalentFramework G p q := by
    intro i j hij
    have hr : G.Reachable u i ↔ G.Reachable u j :=
      ⟨fun h ↦ h.trans hij.reachable, fun h ↦ h.trans hij.symm.reachable⟩
    by_cases h : G.Reachable u i
    · simp [q, h, hr.mp h]
    · simp [q, h, mt hr.mpr h]
  have h := congruent_iff_dist_eq.mp (hg q he) u v
  have huv : p u = p v := dist_eq_zero.mp (by simpa [q, hn, add_comm] using h.symm)
  have heq : u = v := congrArg Prod.fst (hp.injective (a₁ := (u, k)) (a₂ := (v, k))
    (congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) huv))
  exact hn (heq ▸ SimpleGraph.Reachable.rfl)

omit [Fintype V] [DecidableEq V] in
private theorem length_bound (p : Points V d) {a b : V} (w : G.Walk a b) :
    ∃ R : ℝ, ∀ q : Points V d, edges G (lengths q) ≤ edges G (lengths p) →
      dist (q a) (q b) ≤ R := by
  classical
  induction w with
  | nil => exact ⟨0, fun q _ ↦ (dist_self _).le⟩
  | @cons a i b hai _ ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨dist (p a) (p i) + R, fun q hq ↦ (dist_triangle (q a) (q i) (q b)).trans
      (add_le_add ?_ (hR q hq))⟩
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    simpa [edges, lengths, hai] using hq (a, i)

omit [Fintype V] [DecidableEq V] in
private theorem pinned_minimum [Finite V] {K : Submodule ℝ (V → ℝ)} (h1 : (1 : V → ℝ) ∈ K)
    (hc : G.Preconnected) (o : V) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (g : (Fin d → K) → Y) (φ : (Fin d → K) → ℝ) (hg : Continuous g) (hφ : Continuous φ)
    (he : ∀ z w, edgeMap G K d z = edgeMap G K d w → g z = g w ∧ φ z = φ w)
    (hle : ∀ z w, g z = g w → φ z ≤ φ w → edgeMap G K d z ≤ edgeMap G K d w)
    (y : Fin d → K) : ∃ a, g a = g y ∧ ∀ z, g z = g a → φ a ≤ φ z := by
  classical
  let _ := Fintype.ofFinite V
  choose R hR using fun i ↦ length_bound (realize y) (hc i o).some
  let B := ∑ i, |R i|
  have hb : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  let pin (z : Fin d → K) : Fin d → K := fun k ↦ z k - (z k).val o • (⟨1, h1⟩ : K)
  have hp (z : Fin d → K) : realize (pin z) = fun i ↦ realize z i - realize z o := by
    ext i k
    simp [realize, pin]
  have hinv (z) : g (pin z) = g z ∧ φ (pin z) = φ z := by
    apply he
    unfold edgeMap completeMap
    apply congrArg (edges G)
    ext e
    simp [lengths, hp]
  have hnorm (z) (hz : g z = g y) (hl : φ z ≤ φ y) : pin z ∈ Metric.closedBall 0 B := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hb]
    intro k
    change ‖(pin z k).val‖ ≤ B
    rw [pi_norm_le_iff_of_nonneg hb]
    intro i
    have hi := hR i (realize (pin z)) (hle _ _ ((hinv z).1.trans hz) ((hinv z).2.le.trans hl))
    rw [hp] at hi
    simp only [sub_self, dist_zero_right] at hi
    have hbound := (le_abs_self (R i)).trans (Finset.single_le_sum
      (f := fun j ↦ |R j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))
    have hsum := Finset.single_le_sum (f := fun j ↦ (realize z i - realize z o) j ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
    rw [← EuclideanSpace.real_norm_sq_eq] at hsum
    have hcoord := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
      (le_trans (sq_abs _).le hsum)
    simpa [pin, realize] using hcoord.trans (hi.trans hbound)
  have hcompact := (isCompact_closedBall (0 : Fin d → K) B).inter_right
    (isClosed_eq hg (continuous_const (y := g y)))
  obtain ⟨a, ha, hm⟩ := hcompact.exists_isMinOn
    ⟨pin y, hnorm y rfl le_rfl, (hinv y).1⟩ hφ.continuousOn
  have hay : g a = g y := ha.2
  refine ⟨a, hay, fun z hz ↦ ?_⟩
  by_cases hl : φ z ≤ φ y
  · have hh := hz.trans hay
    exact (hm ⟨hnorm z hh hl, (hinv z).1.trans hh⟩).trans (hinv z).2.le
  · exact (hm ⟨hnorm y rfl le_rfl, (hinv y).1⟩).trans ((hinv y).2.le.trans (le_of_not_ge hl))

-- Quotient the measurement range by the line through the original edge vector. On each
-- fiber of this projection, minimizing a positive edge minimizes all the edges together.
omit [DecidableEq V] in
private theorem rank_loss (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V)
    (hG : IsGenericallyGloballyRigid d G) {K : Submodule ℝ (V → ℝ)} (h1 : (1 : V → ℝ) ∈ K)
    {x : Fin d → K} (hx : IsGenericConfiguration (realize x))
    (hr : ∀ y : Fin d → K, edgeMap G K d y ∈ (fderiv ℝ (edgeMap G K d) x).range) :
    ∃ a, diffRank (completeMap K d) a + 1 = diffRank (completeMap K d) x := by
  classical
  let D := completeMap K d
  let F := edgeMap G K d
  let W := (fderiv ℝ F x).range
  obtain ⟨π, hπ⟩ := (LinearMap.id : W →ₗ[ℝ] W).exists_extend
  let L := (π.comp (edges G)).toContinuousLinearMap
  have hD := smooth_complete K d
  have hv (z : Fin d → K) : (L (D z)).val = F z := by
    exact congrArg Subtype.val (DFunLike.congr_fun hπ ⟨F z, hr z⟩)
  have hsur : Function.Surjective (fderiv ℝ (L ∘ D) x) := by
    have h := π.toContinuousLinearMap.hasFDerivAt.comp x
      ((smooth_edges G K d).differentiable (by simp) x).hasFDerivAt
    change Function.Surjective (fderiv ℝ (π.toContinuousLinearMap ∘ F) x)
    rw [h.fderiv]
    rintro ⟨y, v, rfl⟩
    exact ⟨v, DFunLike.congr_fun hπ ⟨_, LinearMap.mem_range_self _ v⟩⟩
  let S := {z : Fin d → K | IsGenericConfiguration (realize z)}
  have hun (z) (hz : z ∈ S) (b) (hb : F b = F z) : D b = D z := by
    have hc := hG _ hz (realize b) ((edge_eq_iff G _ _).mp hb)
    exact funext fun e ↦ congrArg (· ^ 2) (congruent_iff_dist_eq.mp hc e.1 e.2)
  have hdim := rank_of_unique D hD L x hsur fun z hz ↦
    hun x hx z ((hv z).symm.trans ((congrArg Subtype.val hz).trans (hv x)))
  have hc := connected_of_generic hx (hG _ hx) ⟨0, hd⟩
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) o
  obtain ⟨i, hi⟩ := (hc o j).nonempty_neighborSet_left hj.symm
  have hai : G.Adj o i := hi
  have hne : realize x o ≠ realize x i := by
    intro he
    let k : Fin d := ⟨0, hd⟩
    exact hai.ne (congrArg Prod.fst (hx.injective (a₁ := (o, k)) (a₂ := (i, k))
      (congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) he)))
  have hpos : 0 < F x (o, i) := by
    simpa [F, edgeMap, edges, completeMap, lengths, hai] using
      pow_pos (dist_pos.mpr hne) 2
  have hnn (e) : 0 ≤ F x e := by
    simp only [F, edgeMap, edges, LinearMap.coe_mk, AddHom.coe_mk, completeMap, lengths]
    split <;> positivity
  let T := Submodule.span ℝ {L (D x)}
  have ht : finrank ℝ T = 1 := by
    apply finrank_span_singleton
    intro h
    have hz := hv x
    rw [h] at hz
    exact hpos.ne' (congrFun hz.symm (o, i))
  let E := (Module.finBasis ℝ (W ⧸ T)).equivFun
  let Q := (E.toLinearMap.comp T.mkQ).toContinuousLinearMap
  let M := Q.comp L
  let g := M ∘ D
  let φ := fun z ↦ F z (o, i)
  have hφ : Continuous φ := (continuous_apply _).comp (smooth_edges G K d).continuous
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
    have hM : ContDiff ℝ (⊤ : ℕ∞) M := ContinuousLinearMap.contDiff M
    exact hM.comp hD
  have hs : Function.Surjective (fderiv ℝ g x) := by
    have h := Q.hasFDerivAt.comp x
      ((L.contDiff.comp hD).differentiable (by simp) x).hasFDerivAt
    change Function.Surjective (fderiv ℝ (Q ∘ (L ∘ D)) x)
    rw [h.fderiv]
    exact (E.surjective.comp T.mkQ_surjective).comp hsur
  have he (z w) (hw : F z = F w) : g z = g w ∧ φ z = φ w :=
    ⟨congrArg (fun y ↦ Q (π y)) hw, congrFun hw _⟩
  have hle (z w) (hz : g z = g w) (hl : φ z ≤ φ w) : F z ≤ F w := by
    have heq : T.mkQ (L (D z)) = T.mkQ (L (D w)) := E.injective hz
    obtain ⟨t, ht'⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq T).mp heq)
    have hj' := congrArg Subtype.val ht'
    change t • (L (D x)).val = (L (D z)).val - (L (D w)).val at hj'
    rw [hv, hv, hv] at hj'
    have hneg : t ≤ 0 := by
      apply nonpos_of_mul_nonpos_left _ hpos
      exact (congrFun hj' (o, i)).trans_le (sub_nonpos.mpr hl)
    intro e
    exact sub_nonpos.mp ((congrFun hj' e).symm.trans_le
      (mul_nonpos_of_nonpos_of_nonneg hneg (hnn e)))
  obtain ⟨y, hreg, hdense⟩ := regular_slice g hg S (residual_generic hx) x hs
  obtain ⟨a, ha, hmin⟩ := pinned_minimum h1 hc o g φ hg.continuous hφ he hle y
  have hra : diffRank D a = finrank ℝ (W ⧸ T) := by
    rw [E.finrank_eq]
    refine rank_comparison D hD M a (hreg _ ha) ?_
    intro h hsur'
    rw [← ha] at hdense
    refine slice_minimum g φ (h ∘ D) hφ (h.continuous.comp hD.continuous) a
      (hg.prodMk (h.contDiff.comp hD)) hsur' S hdense hmin ?_
    intro z hz b hb heq
    exact congrArg h (hun z hz b (le_antisymm (hle _ _ hb heq.le) (hle _ _ hb.symm heq.ge)))
  refine ⟨a, ?_⟩
  change diffRank D a + 1 = diffRank D x
  rw [hra, hdim, ← ht]
  exact T.finrank_quotient_add_finrank

private theorem necessary (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V)
    (hG : IsGenericallyGloballyRigid d G) (p : Points V d) (hp : IsGenericConfiguration p) :
    ∃ ω, IsEquilibriumStress G p ω ∧ (stressMatrix ω).rank = Fintype.card V - d - 1 := by
  obtain ⟨w, hw, hm⟩ := maximal_stress G hp
  refine ⟨w p, hw.2.1 p, ?_⟩
  have hlow := generic_nullity hV hp (hw.2.1 p)
  have hdim := stress_nullity (w p)
  by_contra h
  have hk : d + 1 < finrank ℝ (nullSpace (w p)) := by omega
  obtain ⟨x, hx, hr⟩ := restricted_range hp hw (hm p hp)
  have hxg : IsGenericConfiguration (realize x) := hx.symm ▸ hp
  have h1 := constant_mem_nullSpace (hw.2.1 p)
  obtain ⟨a, ha⟩ := rank_loss hd hV hG h1 hxg hr
  exact rank_gap h1 hk hxg a ha

private theorem sufficient (hV : d + 2 ≤ Fintype.card V) {q : Points V d}
    (hq : IsGenericConfiguration q) {ω : V → V → ℝ} (hω : IsEquilibriumStress G q ω)
    (hr : (stressMatrix ω).rank = Fintype.card V - d - 1) : IsGenericallyGloballyRigid d G := by
  intro p hp
  obtain ⟨w, hw, hm⟩ := maximal_stress G hp
  apply full_stress_rigid hV hp hw
  have := hm q hq ω hω
  have := stress_nullity (w p)
  omega

end

/-- **Stress-matrix characterization of generic global rigidity.** Let `d ≥ 1` and let `G` be
a graph on a finite vertex type `V` with at least `d + 2` vertices. Then `G` is generically
globally `d`-rigid exactly when some generic configuration `ρ : V → ℝ^d` has an equilibrium
stress `ω` whose stress matrix has rank `|V| - d - 1`, and also exactly when every generic
configuration has such an equilibrium stress.

Source: R. Connelly, *Generic global rigidity*, Discrete Comput. Geom. **33** (2005),
549–563, and S. J. Gortler, A. D. Healy and D. P. Thurston, *Characterizing generic global
rigidity*, Amer. J. Math. **132** (2010), 897–939, as stated in S. Dewar, G. Grasegger,
K. Kubjas, F. Mohammadi and A. Nixon, arXiv:2407.10700 (2024), Theorem 4.5. -/
public theorem isGenericallyGloballyRigid_iff_exists_stress {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} (G : SimpleGraph V) (hd : 1 ≤ d)
    (hV : d + 2 ≤ Fintype.card V) :
    (IsGenericallyGloballyRigid d G ↔
      ∃ ρ : V → EuclideanSpace ℝ (Fin d), IsGenericConfiguration ρ ∧
        ∃ ω : V → V → ℝ, IsEquilibriumStress G ρ ω ∧
          (stressMatrix ω).rank = Fintype.card V - d - 1) ∧
    (IsGenericallyGloballyRigid d G ↔
      ∀ ρ : V → EuclideanSpace ℝ (Fin d), IsGenericConfiguration ρ →
        ∃ ω : V → V → ℝ, IsEquilibriumStress G ρ ω ∧
          (stressMatrix ω).rank = Fintype.card V - d - 1) := by
  obtain ⟨p, hp⟩ := exists_isGenericConfiguration (V := V) d
  refine ⟨⟨fun hg ↦ ⟨p, hp, necessary hd hV hg p hp⟩, ?_⟩, ⟨necessary hd hV, ?_⟩⟩
  · rintro ⟨q, hq, ω, hω, hr⟩
    exact sufficient hV hq hω hr
  · intro h
    obtain ⟨ω, hω, hr⟩ := h p hp
    exact sufficient hV hp hω hr

end MathlibExt.Geometry.BarJointRigidityWanted
