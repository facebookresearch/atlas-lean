/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LasserreHierarchy
public import CSLibExt.Logics.SumsOfSquares
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sum-of-squares certificates above the relaxation value

This module proves `Cslib.Logic.LasserreHierarchy.exists_mixedDerivation_of_sosValue_lt`.
-/

@[expose] public section

namespace Cslib.Logic.LasserreHierarchy

open MvPolynomial

local notation "P[" n "]" => MvPolynomial (Fin n) ℝ

section Helpers

open Set

-- Separate in the span of the cone when the target belongs to that span.
private theorem separateCone {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (K : PointedCone ℝ V) {z : V} (hz : z ∉ K) :
    ∃ L : V →ₗ[ℝ] ℝ, (∀ w ∈ K, 0 ≤ L w) ∧ L z ≤ 0 ∧
      (L z < 0 ∨ ∃ w ∈ K, 0 < L w) := by
  let W := Submodule.span ℝ (K : Set V)
  by_cases hzW : z ∈ W
  · let T := K.comap W.subtype
    let A := Fin (Module.finrank ℝ W) → ℝ
    let e : W ≃ₗ[ℝ] A := (Module.finBasis ℝ W).equivFun
    let S := T.map e.toLinearMap
    let zW : W := ⟨z, hzW⟩
    have memS (w : W) : e w ∈ S ↔ (w : V) ∈ K := by
      constructor
      · rintro ⟨u, hu, he⟩
        exact e.injective he ▸ hu
      · exact fun hw => ⟨w, hw, rfl⟩
    have hspan : Submodule.span ℝ (S : Set A) = ⊤ := by
      have hr : Set.range (K.inclusionSpan ℝ) = (T : Set W) := by
        ext w
        exact ⟨fun ⟨k, hk⟩ => hk ▸ k.property, fun hw => ⟨⟨w, hw⟩, Subtype.ext rfl⟩⟩
      change Submodule.span ℝ (e.toLinearMap '' (T : Set W)) = ⊤
      rw [← Submodule.map_span, ← hr, Submodule.span_range_inclusionSpan, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr e.surjective
    have hconv : Convex ℝ (S : Set A) := S.convex
    have hint : (interior (S : Set A)).Nonempty := by
      apply hconv.interior_nonempty_iff_affineSpan_eq_top.mpr
      rw [affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ S.zero_mem), hspan]
      rfl
    obtain ⟨l, hstrict⟩ := geometric_hahn_banach_point_open hconv.interior isOpen_interior
      (fun h => hz ((memS zW).1 (interior_subset h)))
    -- Continuity extends the inequality from the interior to the entire cone.
    have hweak (w : A) (hw : w ∈ S) : l (e zW) ≤ l w := by
      have hclosed : IsClosed {v : A | l (e zW) ≤ l v} := isClosed_le continuous_const l.continuous
      apply closure_minimal (fun v hv => (hstrict v hv).le) hclosed
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure hw
    have hzle : l (e zW) ≤ 0 := by simpa using hweak 0 S.zero_mem
    have hnonneg (w : A) (hw : w ∈ S) : 0 ≤ l w := by
      by_contra! h
      let a := (l (e zW) - 1) / l w
      have ha : 0 ≤ a := div_nonneg_of_nonpos (by linarith) h.le
      have hbad := hweak (a • w) (S.smul_mem ha hw)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne] at hbad
      linarith
    obtain ⟨L, hL⟩ := (l.toLinearMap.comp e.toLinearMap).exists_extend
    have happly (w : W) : L w = l (e w) := DFunLike.congr_fun hL w
    refine ⟨L, fun w hw => ?_, (happly zW).trans_le hzle, ?_⟩
    · let wW : W := ⟨w, Submodule.subset_span hw⟩
      rw [happly wW]
      exact hnonneg (e wW) ((memS wW).2 hw)
    · obtain h | h := lt_or_eq_of_le hzle
      · exact Or.inl ((happly zW).trans_lt h)
      · obtain ⟨v, hv⟩ := hint
        let w := e.symm v
        have he : e w = v := e.apply_symm_apply v
        refine Or.inr ⟨w, (memS w).1 (he.symm ▸ interior_subset hv), ?_⟩
        rw [happly w, he, ← h]
        exact hstrict v hv
  · obtain ⟨L, hL, hzL⟩ :=
      LinearMap.exists_extend_of_notMem (0 : W →ₗ[ℝ] ℝ) hzW (-1)
    refine ⟨L, ?_, by rw [hzL]; norm_num, Or.inl (by rw [hzL]; norm_num)⟩
    intro w hw
    have hl : L w = 0 := DFunLike.congr_fun hL (⟨w, Submodule.subset_span hw⟩ : W)
    rw [hl]

variable {n m d : ℕ} {ι : Type*}

local notation "V[" n "," d "]" => restrictTotalDegree (Fin n) ℝ d

private def generators (f : ι → P[n]) (d : ℕ) : Set P[n] :=
  {p | ∃ r : P[n], 2 * r.totalDegree ≤ d ∧ p = r ^ 2} ∪
    {p | ∃ i r, p.totalDegree ≤ d ∧ p = r * f i}

private theorem square_mem_generators (f : ι → P[n]) {r : P[n]}
    (hr : 2 * r.totalDegree ≤ d) : r ^ 2 ∈ generators f d :=
  Or.inl ⟨r, hr, rfl⟩

private theorem product_mem_generators (f : ι → P[n]) (i : ι) {r : P[n]}
    (hr : (r * f i).totalDegree ≤ d) : r * f i ∈ generators f d :=
  Or.inr ⟨i, r, hr, rfl⟩

private theorem generators_degree (f : ι → P[n]) :
    generators f d ⊆ V[n,d] := by
  rintro p (⟨r, hr, rfl⟩ | ⟨i, r, hr, rfl⟩)
  · exact pow_mem_restrictTotalDegree hr
  · exact (mem_restrictTotalDegree _ _ _).2 hr

private theorem separateGenerators (f : ι → P[n]) {z : P[n]} (hzd : z ∈ V[n,d])
    (hz : z ∉ PointedCone.hull ℝ (generators f d)) :
    ∃ L : P[n] →ₗ[ℝ] ℝ, (∀ w ∈ generators f d, 0 ≤ L w) ∧ L z ≤ 0 ∧
      (L z < 0 ∨ ∃ w ∈ generators f d, 0 < L w) := by
  let K := PointedCone.hull ℝ (generators f d)
  let V := V[n,d]
  have hK : K ≤ PointedCone.ofSubmodule V :=
    Submodule.span_le.mpr (generators_degree f)
  obtain ⟨l, hnonneg, hzle, hsep⟩ := separateCone (K.comap V.subtype)
    (z := ⟨z, hzd⟩) (fun h => hz h)
  obtain ⟨L, hL⟩ := l.exists_extend
  have happly (w : V) : L w = l w := DFunLike.congr_fun hL w
  refine ⟨L, fun w hw => ?_, (happly ⟨z, hzd⟩).trans_le hzle, ?_⟩
  · have hwK : w ∈ K := PointedCone.subset_hull hw
    rw [happly ⟨w, hK hwK⟩]
    exact hnonneg ⟨w, hK hwK⟩ hwK
  · rcases hsep with h | ⟨w, hw, hwpos⟩
    · exact Or.inl ((happly ⟨z, hzd⟩).trans_lt h)
    · apply Or.inr
      by_contra! h
      have hk : K ≤ (PointedCone.positive ℝ ℝ).comap (-L) := by
        apply Submodule.span_le.mpr
        intro a ha
        simpa using h a ha
      have hwle : L w ≤ 0 := by simpa using hk (show (w : P[n]) ∈ K from hw)
      exact (not_lt_of_ge hwle) (by rw [happly w]; exact hwpos)

private theorem map_product_zero (f : ι → P[n]) (L : P[n] →ₗ[ℝ] ℝ)
    (hL : ∀ w ∈ generators f d, 0 ≤ L w) (i : ι) {r : P[n]}
    (hr : (r * f i).totalDegree ≤ d) : L (r * f i) = 0 := by
  have hp := hL _ (product_mem_generators f i hr)
  have hn := hL _ (product_mem_generators f i (r := -r) (by simpa only [neg_mul,
    totalDegree_neg] using hr))
  rw [neg_mul, map_neg] at hn
  linarith

-- A positive functional of zero mass vanishes on the squares of bounded degree.
private theorem map_square_zero {L : P[n] →ₗ[ℝ] ℝ} (h₁ : L 1 = 0)
    (hpos : ∀ r : P[n], 2 * r.totalDegree ≤ d → 0 ≤ L (r ^ 2))
    (hbool : ∀ (i : Fin n) (r : P[n]), r.totalDegree + 2 ≤ d →
      L (r * booleanAxiom ℝ i) = 0) {r : P[n]} (hr : 2 * r.totalDegree ≤ d) :
    L (r ^ 2) = 0 := by
  classical
  have hstep (i : Fin n) (a : P[n]) (ha : 2 * (a.totalDegree + 1) ≤ d)
      (hz : L (a ^ 2) = 0) : L ((X i * a) ^ 2) = 0 := by
    have hX : (X i : P[n]).totalDegree = 1 := totalDegree_X i
    have hx := hpos (X i * a) (by have := totalDegree_mul (X i) a; omega)
    have hy := hpos ((1 - X i) * a) (by
      have hsub := totalDegree_sub (1 : P[n]) (X i)
      have hmul := totalDegree_mul (1 - X i) a
      simp only [totalDegree_one, hX, zero_max] at hsub
      omega)
    have hb := hbool i (a ^ 2) (by have := totalDegree_pow a 2; omega)
    have heq : (X i * a) ^ 2 + ((1 - X i) * a) ^ 2 =
        a ^ 2 + 2 • (a ^ 2 * booleanAxiom ℝ i) := by
      rw [two_nsmul, booleanAxiom]
      ring
    have hh := congrArg L heq
    simp only [map_add, map_nsmul, hb, nsmul_zero, hz, add_zero] at hh
    linarith
  have hmonomial (s : Fin n →₀ ℕ) (hs : 2 * s.sum (fun _ => id) ≤ d) :
      L ((monomial s (1 : ℝ)) ^ 2) = 0 := by
    rw [← Finsupp.toMultiset_toFinsupp s] at hs ⊢
    generalize s.toMultiset = t at hs ⊢
    rw [Multiset.toFinsupp_sum_eq] at hs
    induction t using Multiset.induction_on with
    | empty => simpa using h₁
    | cons i t ih =>
      let a : P[n] := monomial t.toFinsupp 1
      have ha : a.totalDegree = t.card := by
        dsimp [a]
        rw [totalDegree_monomial _ one_ne_zero]
        exact Multiset.toFinsupp_sum_eq t
      have hcons : monomial (i ::ₘ t).toFinsupp (1 : ℝ) = X i * a := by
        rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
          X, monomial_mul_monomial, one_mul]
      rw [Multiset.card_cons] at hs
      rw [hcons]
      exact hstep i a (by omega) (ih (by omega))
  have hadd (a b : P[n]) (ha : 2 * a.totalDegree ≤ d) (hb : 2 * b.totalDegree ≤ d)
      (hza : L (a ^ 2) = 0) (hzb : L (b ^ 2) = 0) : L ((a + b) ^ 2) = 0 := by
    have hp := hpos (a + b) (by have := totalDegree_add a b; omega)
    have hm := hpos (a - b) (by have := totalDegree_sub a b; omega)
    have heq : (a + b) ^ 2 + (a - b) ^ 2 = 2 • (a ^ 2 + b ^ 2) := by
      rw [two_nsmul]
      ring
    have hh := congrArg L heq
    simp only [map_add, map_nsmul, hza, hzb, add_zero, nsmul_zero] at hh
    linarith
  rw [r.as_sum]
  have hdeg (s : Fin n →₀ ℕ) (hs : s ∈ r.support) : 2 * s.sum (fun _ => id) ≤ d := by
    have hb : s.sum (fun _ => id) ≤ r.totalDegree := le_totalDegree hs
    omega
  have hsum (t : Finset (Fin n →₀ ℕ)) (ht : t ⊆ r.support) :
      L ((∑ s ∈ t, monomial s (r.coeff s)) ^ 2) = 0 := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert s t hs ih =>
      have hsr := ht (Finset.mem_insert_self _ _)
      have htr : t ⊆ r.support := fun _ hi => ht (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert hs]
      refine hadd _ _ (le_trans (Nat.mul_le_mul_left _ (totalDegree_monomial_le _ _))
        (hdeg s hsr)) ?_ ?_ (ih htr)
      · have hb : (∑ v ∈ t, monomial v (r.coeff v)).totalDegree ≤ d / 2 :=
          totalDegree_finsetSum_le fun v hv =>
            (totalDegree_monomial_le _ _).trans (by have := hdeg v (htr hv); omega)
        omega
      · have heq : monomial s (r.coeff s) = r.coeff s • monomial s (1 : ℝ) := by
          rw [smul_monomial, smul_eq_mul, mul_one]
        rw [heq, smul_pow, map_smul, hmonomial s (hdeg s hsr), smul_zero]
  exact hsum _ (fun _ h => h)

private noncomputable def certificateCone [Fintype ι] (f : ι → P[n]) (d : ℕ) :
    PointedCone ℝ P[n] where
  carrier := {p | ∃ (s : P[n]) (g : ι → P[n]),
    IsSumSq s ∧ s ∈ V[n,d] ∧ (∀ i, g i * f i ∈ V[n,d]) ∧ p = s + ∑ i, g i * f i}
  zero_mem' := ⟨0, 0, IsSumSq.zero, Submodule.zero_mem _, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨s, g, hs, hsd, hg, rfl⟩ ⟨t, k, ht, htd, hk, rfl⟩
    refine ⟨s + t, g + k, hs.add ht, Submodule.add_mem _ hsd htd, ?_, ?_⟩
    · intro i
      simpa only [Pi.add_apply, add_mul] using Submodule.add_mem V[n,d] (hg i) (hk i)
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      abel
  smul_mem' := by
    rintro a _ ⟨s, g, hs, hsd, hg, rfl⟩
    refine ⟨(a : ℝ) • s, (a : ℝ) • g, ?_, Submodule.smul_mem _ _ hsd, ?_, ?_⟩
    · rw [smul_eq_C_mul]
      apply IsSumSq.mul _ hs
      rw [← Real.sq_sqrt a.property, map_pow, pow_two]
      exact IsSumSq.mul_self _
    · intro i
      simpa only [Pi.smul_apply, smul_mul_assoc] using Submodule.smul_mem V[n,d] (a : ℝ) (hg i)
    · change (a : ℝ) • (s + ∑ i, g i * f i) = _
      simp only [smul_add, Finset.smul_sum, Pi.smul_apply, smul_mul_assoc]

private theorem generators_certificate [Fintype ι] (f : ι → P[n]) :
    PointedCone.hull ℝ (generators f d) ≤ certificateCone f d := by
  classical
  apply Submodule.span_le.mpr
  rintro p (⟨r, hr, rfl⟩ | ⟨i, r, hr, rfl⟩)
  · exact ⟨r ^ 2, 0, pow_two r ▸ IsSumSq.mul_self r, pow_mem_restrictTotalDegree hr,
      by simp, by simp⟩
  · refine ⟨0, Pi.single i r, IsSumSq.zero, Submodule.zero_mem _, ?_, ?_⟩
    · intro j
      by_cases e : j = i
      · subst j
        simpa using (mem_restrictTotalDegree _ _ _).2 hr
      · simp [Pi.single_eq_of_ne e]
    · rw [zero_add, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp

private theorem certificate_above_value (p : P[n]) (q : Fin m → P[n])
    (hF : (feasibleSet q).Nonempty) (hd : Admissible p q d) (c : ℝ)
    (hc : sosValue p q d hd < (c : EReal)) :
    C c - multilinearize p ∈ certificateCone
      (Sum.elim (fun j => multilinearize (q j)) (booleanAxiom ℝ)) d := by
  let f : Fin m ⊕ Fin n → P[n] :=
    Sum.elim (fun j => multilinearize (q j)) (booleanAxiom ℝ)
  let z : P[n] := C c - multilinearize p
  have hz : z ∈ V[n,d] := Submodule.sub_mem _ ((mem_restrictTotalDegree _ _ _).2
    (by simp)) hd.multilinearize_mem_restrictTotalDegree
  apply generators_certificate f
  by_contra h
  obtain ⟨L, hL, hzL, hsep⟩ := separateGenerators f hz h
  have map_boolean_zero (l : P[n] →ₗ[ℝ] ℝ) (hl : ∀ w ∈ generators f d, 0 ≤ l w)
      (i : Fin n) (r : P[n]) (hr : r.totalDegree + 2 ≤ d) :
      l (r * booleanAxiom ℝ i) = 0 :=
    map_product_zero f l hl (.inr i) ((mem_restrictTotalDegree _ _ _).1 (by
      change r * booleanAxiom ℝ i ∈ V[n,d]
      rw [mul_comm]
      exact booleanAxiom_mul_mem_restrictTotalDegree i hr))
  have positive_target (l : P[n] →ₗ[ℝ] ℝ) (hl : ∀ w ∈ generators f d, 0 ≤ l w)
      (hl₁ : 0 < l 1) : 0 < l z := by
    let E : PseudoExpectation (fun j => multilinearize (q j)) d := {
      toLinearMap := (l 1)⁻¹ • (l.comp V[n,d].subtype)
      map_one := by simp [hl₁.ne']
      map_booleanAxiom_mul i r hr := by
        simpa [mul_comm r] using congrArg ((l 1)⁻¹ * ·) (map_boolean_zero l hl i r hr)
      map_constraint_mul j r hr := by
        have he := map_product_zero f l hl (.inl j) (r := r)
          ((totalDegree_mul _ _).trans (by simpa [f, add_comm] using hr))
        simpa [f, mul_comm r] using congrArg ((l 1)⁻¹ * ·) he
      map_sq_nonneg s hs := mul_nonneg (inv_nonneg.mpr hl₁.le)
        (hl _ (square_mem_generators f hs)) }
    have he := EReal.coe_lt_coe_iff.mp ((le_iSup _ E).trans_lt hc)
    change (l 1)⁻¹ * l (multilinearize p) < c at he
    have hp : l (multilinearize p) < c * l 1 := by
      rw [← div_eq_inv_mul] at he
      exact (div_lt_iff₀ hl₁).mp he
    have hC : (C c : P[n]) = c • 1 := by simp [smul_eq_C_mul]
    rw [show z = C c - multilinearize p from rfl, hC, map_sub, map_smul, smul_eq_mul]
    linarith
  have h₁ : 0 ≤ L 1 := by
    simpa using hL _ (square_mem_generators f (r := 1) (by simp))
  by_cases hp : 0 < L 1
  · exact (not_lt_of_ge hzL) (positive_target L hL hp)
  have hzero : L 1 = 0 := le_antisymm (le_of_not_gt hp) h₁
  have hzneg : L z < 0 := by
    rcases hsep with hlt | ⟨w, hw, hwpos⟩
    · exact hlt
    · exfalso
      have hsq (r : P[n]) (hr : 2 * r.totalDegree ≤ d) : L (r ^ 2) = 0 :=
        map_square_zero hzero (fun s hs => hL _ (square_mem_generators f hs))
          (map_boolean_zero L hL) hr
      rcases hw with ⟨r, hr, rfl⟩ | ⟨i, r, hr, rfl⟩
      · exact (hsq r hr).not_gt hwpos
      · exact (map_product_zero f L hL i hr).not_gt hwpos
  -- Add point evaluation, which preserves nonnegativity and supplies unit mass.
  obtain ⟨x, hx⟩ := hF
  let ev : P[n] →ₗ[ℝ] ℝ := (aeval (fun i => bit ℝ (x i)) : P[n] →ₐ[ℝ] ℝ).toLinearMap
  have hev (w : P[n]) (hw : w ∈ generators f d) : 0 ≤ ev w := by
    change 0 ≤ eval (fun i => bit ℝ (x i)) w
    rcases hw with ⟨r, _, rfl⟩ | ⟨i, r, _, rfl⟩
    · rw [map_pow]
      exact sq_nonneg _
    · cases i with
      | inl j => simp [f, eval_multilinearize, hx j]
      | inr i => simp [f]
  let a := (|ev z| + 1) / (-L z)
  have ha : 0 ≤ a := div_nonneg (by positivity) (neg_nonneg.mpr hzL)
  let l := a • L + ev
  have hl (w : P[n]) (hw : w ∈ generators f d) : 0 ≤ l w :=
    add_nonneg (mul_nonneg ha (hL w hw)) (hev w hw)
  have hl₁ : 0 < l 1 := by
    change 0 < a * L 1 + eval (fun i => bit ℝ (x i)) 1
    simp [hzero]
  have hbad := positive_target l hl hl₁
  change 0 < a * L z + ev z at hbad
  have haz : a * L z = -(|ev z| + 1) := by
    dsimp [a]
    field_simp [hzneg.ne]
  rw [haz] at hbad
  linarith [le_abs_self (ev z)]

end Helpers

/-- **Sum-of-squares certificates above the relaxation value.** For real polynomials
$p, q_1, \dots, q_m$ in $n$ variables with a nonempty feasible set $F$, an admissible
degree $d$ and a real number $c$ above the value of the degree-$d$ relaxation,
$\mathrm{SoS}_d < c$, there are real polynomials $s$,
$g_1, \dots, g_m$ and $h_1, \dots, h_n$ with

$$s + \sum_j g_j \tilde q_j + \sum_i h_i (x_i^2 - x_i) = c - \tilde p,$$

where $\tilde p$ and $\tilde q_j$ are the multilinear reductions of $p$ and $q_j$, $s$ is a sum
of squares of polynomials, and $s$ and every product $g_j \tilde q_j$ and $h_i (x_i^2 - x_i)$
have total degree at most $d$. This is a degree-$d$ sum-of-squares derivation of
$-\tilde p \ge -c$ from no inequalities and the equations $\tilde q_j = 0$.

Source: N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm
design", Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106
revision 3 (June 13, 2020), Theorem 3.62 in Section 3.2.3.1, proved through Theorem 3.70
in Section 3.3.1.1. Fleming, Kothari and Pitassi state this duality for systems of polynomial
inequalities with the certificate side attained, as a maximum; the statement here asks for
$\mathrm{SoS}_d < c$ and does not claim attainment. -/
public theorem exists_mixedDerivation_of_sosValue_lt {n m : ℕ} (p : P[n])
    (q : Fin m → P[n]) (hF : (feasibleSet q).Nonempty) (d : ℕ) (hd : Admissible p q d) (c : ℝ)
    (hc : sosValue p q d hd < (c : EReal)) :
    ∃ (s : P[n]) (g : Fin m → P[n]) (h : Fin n → P[n]),
      Cslib.Logic.SoS.MixedDerivation ∅ (fun j => multilinearize (q j)) d (-multilinearize p)
        (-c) s (Fin.elim0 : Fin 0 → P[n]) Fin.elim0 g h
    := by
  classical
  obtain ⟨s, k, hs, hsd, hk, heq⟩ := certificate_above_value p q hF hd c hc
  refine ⟨s, fun j => k (.inl j), fun i => k (.inr i), SoS.mixedDerivation_iff.mpr
    ⟨⟨hs, (mem_restrictTotalDegree _ _ _).1 hsd⟩, (fun i => i.elim0), ?_, ?_, ?_⟩⟩
  · intro j
    exact (mem_restrictTotalDegree _ _ _).1 (hk (.inl j))
  · intro i
    exact (mem_restrictTotalDegree _ _ _).1 (hk (.inr i))
  · rw [Fintype.sum_sum_type] at heq
    simp only [Sum.elim_inl, Sum.elim_inr, booleanAxiom] at heq
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, map_neg]
    rw [add_assoc, ← heq]
    ring

end Cslib.Logic.LasserreHierarchy
