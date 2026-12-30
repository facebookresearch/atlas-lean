/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.WilkiesConjecture.Internal.Certificates

/-!
# Polynomial eliminants for simple root counts
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter Topology MvPolynomial

noncomputable section

variable {n d D : ℕ} {F : Vec n → Vec n}

-- Vanishing of a polynomial of bounded degree can be checked at fixed finitely many points.
private theorem finite_tests (n d : ℕ) : ∃ A : Finset (Vec n), ∀ f : Vec n → ℝ, Cost ∅ d f →
    (∀ x ∈ A, f x = 0) → ∀ x, f x = 0 := by
  classical
  let V := restrictDegree (Fin n) ℝ d
  let L := fun x : Vec n => (aeval x).toLinearMap.comp V.subtype
  let K := fun A : Finset (Vec n) => ⨅ x ∈ A, LinearMap.ker (L x)
  let W := fun A => Module.finrank ℝ (K A)
  have h : ∃ k, ∃ A, W A = k := ⟨_, ∅, rfl⟩
  obtain ⟨A, hA⟩ := Nat.find_spec h
  refine ⟨A, fun f hf h₀ x => ?_⟩
  obtain ⟨p, hp, he⟩ := hf.polynomial
  let q : V := ⟨p, restrictTotalDegree_le_restrictDegree _ _ _
      ((mem_restrictTotalDegree _ _ _).mpr hp)⟩
  have hq : ∀ y, L y q = f y := by
    intro y; change aeval y p = _; rw [aeval_eq_eval]; exact he y
  have hle : K (insert x A) ≤ K A := by
    intro u hu; simp only [K, Submodule.mem_iInf] at *
    exact fun y hy => hu y (Finset.mem_insert_of_mem hy)
  have hw : W A ≤ W (insert x A) := by rw [hA]; exact Nat.find_min' h ⟨_, rfl⟩
  have heq : K (insert x A) = K A := Submodule.eq_of_le_of_finrank_le hle hw
  have hm : q ∈ K (insert x A) := by
    rw [heq]; simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, hq]; exact h₀
  simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, hq] at hm
  exact hm x (Finset.mem_insert_self _ _)

-- Monomial labels for one dependent coordinate and the values of the system.
private abbrev Label (n D : ℕ) := Fin D × Exps n D

-- The degree in the system coordinates alone.
private def weight (l : Label n D) := ∑ i, (l.2 i).val

-- One term in an eliminant evaluated at the system values and a coordinate of a root.
private def monoValue (l : Label n D) (y : Vec n) (t : ℝ) := t ^ l.1.val * feature l.2 y

-- A polynomial evaluated in the values of the system and one coordinate.
private def relationValue (c : Label n D → ℝ) (y : Vec n) (t : ℝ) := ∑ l, c l * monoValue l y t

-- The homogeneous part of the relation of a specified weight.
private def face (c : Label n D → ℝ) (k : ℕ) (b : Vec n) (t : ℝ) :=
  ∑ l ∈ Finset.univ.filter (fun l => weight l = k), c l * monoValue l b t

-- The degree needed to check a relation after substituting the system.
private def substDegree (n d D : ℕ) := D + n * (D * d)

private theorem mono_cost (hF : ∀ j, Cost ∅ d fun x => F x j) (i : Fin n) (l : Label n D) :
    Cost ∅ (substDegree n d D) fun x => monoValue l (F x) (x i) := by
  apply Cost.mul (d := D) (e := n * (D * d))
  · exact ((Cost.proj i).pow _).mono (by simp)
  · simpa only [feature, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      (Cost.prod Finset.univ (w := fun _ => D * d) (s := ∅)
        (F := fun j x => F x j ^ (l.2 j).val)
        (fun j _ => ((hF j).pow _).mono (Nat.mul_le_mul_right d (l.2 j).isLt.le)))

-- Substituting the system into a relation gives a bounded-degree polynomial.
private theorem relation_cost (hF : ∀ j, Cost ∅ d fun x => F x j) (i : Fin n) (c : Label n D → ℝ) :
    Cost ∅ (substDegree n d D) fun x => relationValue c (F x) (x i) :=
  Cost.sum _ (F := fun l x => c l * monoValue l (F x) (x i)) fun l _ =>
    (mono_cost hF i l).const_mul _

private theorem relation_size (hD : (n * d + 2) ^ n < D) :
    (substDegree n d D + 1) ^ n < Fintype.card (Label n D) := by
  have hpos : 0 < D := (Nat.zero_le _).trans_lt hD
  have hs : substDegree n d D + 1 ≤ (n * d + 2) * D := by
    unfold substDegree; nlinarith [show n * (D * d) = n * d * D by ring]
  simp only [Label, Exps, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left hs n)
  rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_right hD (pow_pos hpos _)

private theorem dependence (hF : ∀ j, Cost ∅ d fun x => F x j) (i : Fin n)
    (hD : (n * d + 2) ^ n < D) : ∃ c : Label n D → ℝ, (∀ x, relationValue c (F x) (x i) = 0) ∧
      ∃ l, c l ≠ 0 := by
  classical
  let m := substDegree n d D
  let V := restrictDegree (Fin n) ℝ m
  choose p hp he using fun l : Label n D => (mono_cost hF i l).polynomial
  let v : Label n D → V := fun l => ⟨p l, restrictTotalDegree_le_restrictDegree _ _ _
    ((mem_restrictTotalDegree _ _ _).mpr (hp l))⟩
  have hn : ¬ LinearIndependent ℝ v := fun h => (relation_size hD).not_ge
    (h.fintype_card_le_finrank.trans (degree_rank_le n m))
  obtain ⟨c, hc, hc'⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨c, fun x => ?_, hc'⟩
  let L := (aeval x).toLinearMap.comp V.subtype
  have hL : ∀ l, L (v l) = monoValue l (F x) (x i) := by
    intro l; change aeval x (p l) = _; rw [aeval_eq_eval]; exact he l x
  simpa only [map_sum, map_smul, smul_eq_mul, hL, map_zero, relationValue] using congrArg L hc

private theorem nonzero_grid {c : Exps n D → ℝ} (hc : ∃ l, c l ≠ 0) :
    ∃ z : Vec n, ∑ l, c l * feature l z ≠ 0 := by
  classical
  let a := fun i : Exps n D => Finsupp.equivFunOnFinite.symm (fun j => (i j).val)
  have ha : Function.Injective a := by
    intro i j h; funext k; exact Fin.ext (congrArg (fun v : Fin n →₀ ℕ => v k) h)
  let P := ∑ i, monomial (a i) (c i)
  by_contra! he
  have hp : P = 0 := by
    apply MvPolynomial.funext; intro x; rw [map_zero, ← he x]
    unfold P; rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]; rfl
  obtain ⟨i, hi⟩ := hc
  have h : P.coeff (a i) = 0 := by rw [hp]; rfl
  unfold P at h
  rw [coeff_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
  · exact hi (by simpa using h)
  · intro j _ hji; simp [coeff_monomial, ha.ne hji]

private theorem face_nonzero {c : Label n D → ℝ} {l : Label n D} (hc : c l ≠ 0) :
    ∃ b : Vec n, ∃ t : ℝ, face c (weight l) b t ≠ 0 := by
  classical
  let v := fun j : Exps (n + 1) D => (j 0, fun i : Fin n => j i.succ)
  let e : Exps (n + 1) D ≃ Label n D :=
    ⟨v, fun p => Fin.cons p.1 p.2, fun j => Fin.cons_self_tail j, by intro p; simp [v]⟩
  let c' := fun j => if weight (e j) = weight l then c (e j) else 0
  obtain ⟨z, hz⟩ := nonzero_grid (c := c') ⟨e.symm l, by simp [c', hc]⟩
  refine ⟨drop z, z 0, ?_⟩
  have he : face c (weight l) (drop z) (z 0) = ∑ j, c' j * feature j z := by
    unfold face; rw [Finset.sum_filter, ← Equiv.sum_comp e]; apply Finset.sum_congr rfl
    intro j _; simp only [feature, Fin.prod_univ_succ, c', ite_mul, zero_mul, monoValue]; rfl
  rwa [he]

-- For a polynomial system of degree at most `d` in `n` variables, a chosen coordinate and
-- `D > (n * d + 2) ^ n`, there is a relation whose lowest homogeneous part is nonzero at some real
-- point.
private theorem relation_exists (hF : ∀ j, Cost ∅ d fun x => F x j) (i : Fin n)
    (hD : (n * d + 2) ^ n < D) : ∃ (c : Label n D → ℝ) (l : Label n D) (b : Vec n) (t : ℝ),
      (∀ x, relationValue c (F x) (x i) = 0) ∧ (∀ j, weight j < weight l → c j = 0) ∧
        face c (weight l) b t ≠ 0 := by
  classical
  obtain ⟨c, he, j, hj⟩ := dependence hF i hD
  obtain ⟨l, hl, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun j => c j ≠ 0) weight
    ⟨j, by simp [hj]⟩
  obtain ⟨b, t, hbt⟩ := face_nonzero (Finset.mem_filter.mp hl).2
  exact ⟨c, l, b, t, he, fun j h => by_contra fun h' => h.not_ge (hm j (by simp [h'])), hbt⟩

private def scaled (c : Label n D → ℝ) (k : ℕ) (b : Vec n) (u t : ℝ) :=
  ∑ l, c l * (u ^ (weight l - k) * monoValue l b t)

private theorem scaled_eq {c : Label n D → ℝ} {k : ℕ} (hc : ∀ l, weight l < k → c l = 0)
    (b : Vec n) (u t : ℝ) : u ^ k * scaled c k b u t = relationValue c (u • b) t := by
  rw [scaled, Finset.mul_sum]; apply Finset.sum_congr rfl
  intro l _
  by_cases h : weight l < k
  · simp [hc _ h]
  have he : feature l.2 (u • b) = u ^ weight l * feature l.2 b := by
    simp only [feature, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      weight, Finset.prod_pow_eq_pow_sum]
  unfold monoValue; rw [he]
  have hu : u ^ k * u ^ (weight l - k) = u ^ weight l := by
    rw [← pow_add, Nat.add_sub_of_le (not_lt.mp h)]
  rw [← hu]; ring

-- For a continuously differentiable system satisfying a relation whose coefficients of weight below
-- `k` vanish, the part of weight `k`, in any direction, vanishes at the chosen coordinate of every
-- simple zero.
private theorem face_vanish (hF : ContDiff ℝ 1 F) (i : Fin n) {c : Label n D → ℝ} {k : ℕ}
    (he : ∀ x, relationValue c (F x) (x i) = 0) (hc : ∀ l, weight l < k → c l = 0)
    (b : Vec n) {x : Vec n} (hx : x ∈ SimpleZeros F) : face c k b (x i) = 0 := by
  obtain ⟨e, hg, hx'⟩ := local_chart hF hx.2
  let z := fun u : ℝ => e.symm (u • b)
  have hz : z 0 = x := by simp only [z, zero_smul, ← hx.1, ← hg, e.left_inv hx']
  have ht : (0 : Vec n) ∈ e.target := by rw [← hx.1, ← hg]; exact e.map_source hx'
  have hu : ContinuousAt (fun u : ℝ => u • b) 0 := by fun_prop
  have h₀ : ContinuousAt z 0 := ContinuousAt.comp (f := fun u : ℝ => u • b)
    (e.continuousAt_symm (by simpa using ht)) hu
  have hlim : ContinuousAt (fun u => scaled c k b u (z u i)) 0 := by
    unfold scaled monoValue; have hz' := (continuous_apply i).continuousAt.comp h₀
    fun_prop
  have hzero : ∀ᶠ u in 𝓝[>] (0 : ℝ), scaled c k b u (z u i) = 0 := by
    have hv : ∀ᶠ u in 𝓝 (0 : ℝ), u • b ∈ e.target :=
      (continuousAt_id.smul continuousAt_const) (e.open_target.mem_nhds (by simpa using ht))
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hv] with u hu hv
    have hfu : F (z u) = u • b := by rw [← hg]; exact e.right_inv hv
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero k (show 0 < u from hu).ne')
    rw [scaled_eq hc, ← hfu]; exact he _
  have h : scaled c k b 0 (z 0 i) = 0 := tendsto_nhds_unique
    (hlim.tendsto.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    (tendsto_const_nhds.congr' (hzero.mono fun _ hu => hu.symm))
  rw [hz, scaled] at h
  refine Eq.trans ?_ h
  rw [face, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro l _
  rcases lt_trichotomy (weight l) k with hl | hl | hl
  · simp [hc l hl]
  · simp [hl]
  · simp [hl.ne', Nat.sub_pos_of_lt hl |>.ne']

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Polynomial

noncomputable section

variable {n D : ℕ} {y : Vec D} {q : ℝ → ℝ}

-- A factorisation of the square into a constant times a product of nonnegative quadratics.
private def FactorList (q : ℝ → ℝ) (y : Vec D) :=
  ∃ (I : Finset (Fin D)) (w : Vec (D + 1)), w 0 ≠ 0 ∧
    ∀ t : ℝ, q t ^ 2 = w 0 * ∏ i ∈ I, ((t - y i) ^ 2 + w i.succ ^ 2)

-- Every zero appears among the centres of the quadratics.
private theorem FactorList.contains (h : FactorList q y) {t : ℝ} (ht : q t = 0) : t ∈ range y := by
  obtain ⟨I, w, hw, he⟩ := h
  have hzero := (he t).symm.trans (by rw [ht]; norm_num : q t ^ 2 = 0)
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hw)
  exact ⟨i, (sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hi).1)).symm⟩

private theorem of_complex {p : ℂ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ D)
    (he : ∀ t : ℝ, p.eval (t : ℂ) = (q t : ℂ)) : ∃ y : Vec D, FactorList q y := by
  classical
  let L := p.roots.toList
  have hl : L.length ≤ D := by simpa [L] using (card_roots' p).trans hd
  let e := Fin.castLEEmb hl
  let c := Function.extend e L.get (fun _ => 0)
  have hc : ∀ i, c (e i) = L.get i := fun i => e.injective.extend_apply _ _ _
  let C := Complex.normSq p.leadingCoeff
  refine ⟨fun i => (c i).re, Finset.univ.map e, prepend C (fun i => (c i).im), ?_, ?_⟩
  · simp [C, hp]
  intro t
  have hprod : (p.roots.map (fun z => (t : ℂ) - z)).prod = ∏ i, ((t : ℂ) - L.get i) := by
    rw [← Multiset.prod_map_toList]; change (L.map _).prod = _
    conv_lhs => rw [← List.ofFn_get L, List.map_ofFn, List.prod_ofFn]
    rfl
  have h := (IsAlgClosed.splits p).eval_eq_prod_roots (t : ℂ)
  rw [he, hprod] at h
  have hh := congrArg Complex.normSq h
  rw [Complex.normSq_ofReal, map_mul, map_prod] at hh
  rw [sq, hh, Finset.prod_map]; simp only [Fin.cons_zero]
  refine congrArg (C * ·) (Finset.prod_congr rfl fun j _ => ?_)
  simp only [hc, Fin.cons_succ, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

-- A homogeneous part of a relation that is nonzero at some real `t` has a factorisation of its
-- square with at most `D` centres.
private theorem face_factor {c : Label n D → ℝ} {k : ℕ} {b : Vec n} {t : ℝ}
    (h : face c k b t ≠ 0) : ∃ y : Vec D, FactorList (face c k b) y := by
  let I := Finset.univ.filter fun l : Label n D => weight l = k
  let p : ℂ[X] := ∑ l ∈ I, C ((c l * feature l.2 b : ℝ) : ℂ) * (X : ℂ[X]) ^ l.1.val
  have he : ∀ z : ℝ, p.eval (z : ℂ) = (face c k b z : ℂ) := by
    intro z; unfold p face; rw [eval_finsetSum, Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro l _
    simp [monoValue]; ring
  apply of_complex (p := p) _ _ he
  · intro hp; have ht := he t; rw [hp, eval_zero] at ht; exact h (by simpa using ht.symm)
  · apply natDegree_sum_le_of_forall_le; intro l _
    exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow, zero_add]; exact l.1.isLt.le)

private theorem face_cost (c : Label n D → ℝ) (k : ℕ) (b : Vec n) :
    Cost ∅ D (fun x : Vec 1 => face c k b (x 0)) := by
  unfold face monoValue
  apply Cost.sum (F := fun l x => c l * (x 0 ^ l.1.val * feature l.2 b))
  intro l _; apply Cost.const_mul
  simpa [mul_comm (feature l.2 b)] using
    ((((Cost.proj (s := (∅ : Finset (Fin 1))) 0).pow l.1.val).mono
      (show l.1.val * 1 ≤ D by simp)).const_mul (feature l.2 b))

private theorem factor_cost (I : Finset (Fin D)) (w : Vec (D + 1)) (y : Vec D) :
    Cost ∅ (2 * D) (fun x : Vec 1 => w 0 * ∏ i ∈ I, ((x 0 - y i) ^ 2 + w i.succ ^ 2)) := by
  apply Cost.const_mul
  apply Cost.mono (d := ∑ _i ∈ I, 2)
  · apply Cost.prod (F := fun i x => (x 0 - y i) ^ 2 + w i.succ ^ 2) (w := fun _ => 2)
    intro i _
    exact (((Cost.proj 0).sub_const (y i)).pow 2).add (Cost.constant _)
  · have hi : I.card ≤ D := by simpa using I.card_le_univ
    simp; omega

-- A fixed finite set of equalities verifies that a given list is a factorisation.
private theorem factor_tests (D : ℕ) : ∃ B : Finset (Vec 1), ∀ {n : ℕ} (c : Label n D → ℝ)
    (k : ℕ) (b : Vec n) (y : Vec D), FactorList (face c k b) y ↔
      ∃ (I : Finset (Fin D)) (w : Vec (D + 1)), w 0 ≠ 0 ∧
        ∀ x : B, face c k b (x.val 0) ^ 2 = w 0 * ∏ i ∈ I,
            ((x.val 0 - y i) ^ 2 + w i.succ ^ 2) := by
  obtain ⟨B, hB⟩ := finite_tests 1 (2 * D)
  refine ⟨B, fun {n} c k b y => ?_⟩
  constructor
  · rintro ⟨I, w, hw, he⟩; exact ⟨I, w, hw, fun x => he _⟩
  · rintro ⟨I, w, hw, he⟩
    exact ⟨I, w, hw, fun t => sub_eq_zero.mp (hB _ (((face_cost c k b).pow 2).sub
      (factor_cost I w y)) (fun x hx => sub_eq_zero.mpr (he ⟨x, hx⟩)) (fun _ => t))⟩

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {ι κ : Type} {n d D : ℕ} {F : (ι → ℝ) → Vec n → Vec n}

private theorem face_expr (c : (ι → ℝ) → Label n D → ℝ) (k : ℕ) (b : (ι → ℝ) → Vec n)
    (t : (ι → ℝ) → ℝ) (hc : ∀ l, Expr fun a => c a l) (hb : ∀ i, Expr fun a => b a i)
    (ht : Expr t) : Expr fun a => face (c a) k (b a) (t a) := by
  unfold face monoValue feature
  apply Expr.sum; intro l; apply (hc l).mul; apply (ht.pow _).mul
  apply Expr.prod; intro j; exact (hb j).pow _

private theorem factor_cert (c : (ι → ℝ) → Label n D → ℝ) (k : ℕ) (b : (ι → ℝ) → Vec n)
    (y : (ι → ℝ) → Vec D) (hc : ∀ l, Expr fun a => c a l) (hb : ∀ i, Expr fun a => b a i)
    (hy : ∀ i, Expr fun a => y a i) : Cert fun a => FactorList (face (c a) k (b a)) (y a) := by
  obtain ⟨B, hB⟩ := factor_tests D
  simp_rw [hB]
  apply Cert.any; intro I
  apply Cert.witness; apply Cert.and
  · exact (Expr.coord (Sum.inr 0 : ι ⊕ Fin (D + 1))).ne (.const 0)
  · apply Cert.all; intro x
    apply Expr.eq
    · exact ((face_expr c k b _ hc hb (.const (x.val 0))).pow 2).rename Sum.inl
    · apply (Expr.coord (Sum.inr 0 : ι ⊕ Fin (D + 1))).mul
      apply Expr.prod; intro i
      exact (((Expr.const _).sub ((hy i).rename Sum.inl)).pow 2).add
        ((Expr.coord (Sum.inr i.succ : ι ⊕ Fin (D + 1))).pow 2)

-- A list justified by an eliminant and a univariate factorisation.
private def CoordinateList (F : Vec n → Vec n) (i : Fin n) (y : Vec D) :=
  ∃ (l : Label n D) (c : Label n D → ℝ) (b : Vec n),
    (∀ x, relationValue c (F x) (x i) = 0) ∧ (∀ j, weight j < weight l → c j = 0) ∧
      FactorList (face c (weight l) b) y

-- For a continuously differentiable map, valid coordinate lists contain the indicated coordinate of
-- each simple zero.
private theorem CoordinateList.contains {f : Vec n → Vec n} (hf : ContDiff ℝ 1 f)
    {i : Fin n} {y : Vec D}
    (h : CoordinateList f i y) {x : Vec n} (hx : x ∈ SimpleZeros f) : x i ∈ range y := by
  obtain ⟨l, c, b, he, hc, hf'⟩ := h
  exact hf'.contains (face_vanish hf i he hc b hx)

-- For a polynomial system of degree at most `d` and `D > (n * d + 2) ^ n`, each coordinate has a
-- valid list of length `D`.
private theorem coordinate_exists {f : Vec n → Vec n}
    (hf : ∀ j, Cost ∅ d fun x => f x j) (i : Fin n)
    (hD : (n * d + 2) ^ n < D) : ∃ y : Vec D, CoordinateList f i y := by
  obtain ⟨c, l, b, t, he, hc, ht⟩ := relation_exists hf i hD
  obtain ⟨y, hy⟩ := face_factor ht
  exact ⟨y, l, c, b, he, hc, hy⟩

private theorem relation_cert (hF : ∀ i, Family ∅ fun a x => F a x i)
    (i : Fin n) (c : (ι → ℝ) → Label n D → ℝ) (hc : ∀ l, Expr fun a => c a l) :
    Cert fun a => ∀ x, relationValue (c a) (F a x) (x i) = 0 := by
  obtain ⟨d, hd⟩ := system_bound hF
  obtain ⟨A, hA⟩ := finite_tests n (substDegree n d D)
  have ht : Cert fun a => ∀ x : A, relationValue (c a) (F a x) (x.val i) = 0 := by
    apply Cert.all; intro x; apply Expr.eq _ (.const 0)
    unfold relationValue monoValue feature
    apply Expr.sum; intro l; apply (hc l).mul; apply (Expr.const _).mul
    apply Expr.prod; intro j; exact ((hF j).specialize x).pow _
  exact ht.congr fun a => ⟨fun ha => hA _ (relation_cost (hd a) i (c a))
    (fun x hx => ha ⟨x, hx⟩), fun ha x => ha x⟩

-- For families of polynomial systems, the validity of a list has an existential certificate.
private theorem coordinate_cert (hF : ∀ i, Family ∅ fun a x => F a x i)
    (i : Fin n) (σ : ι → κ) (τ : Fin D → κ) :
    Cert fun a : κ → ℝ => CoordinateList (F (a ∘ σ)) i (a ∘ τ) := by
  unfold CoordinateList
  apply Cert.any; intro l
  apply Cert.witness; apply Cert.witness
  let E := (κ ⊕ Label n D) ⊕ Fin n
  let σ' : ι → E := fun j => .inl (.inl (σ j))
  let c := fun a : E → ℝ => (a ∘ Sum.inl) ∘ Sum.inr
  have hc : ∀ j, Expr fun a => c a j := fun j => .coord (Sum.inl (Sum.inr j))
  apply Cert.and
  · exact relation_cert (F := fun a : E → ℝ => F (a ∘ σ')) (fun j => (hF j).rename σ') i c hc
  apply Cert.and
  · apply Cert.all; intro j
    by_cases hj : weight j < weight l
    · simpa only [hj, true_implies] using (hc j).eq (.const 0)
    · simpa only [hj, false_implies] using Cert.const (ι := E) True
  · exact factor_cert c (weight l) (fun a => a ∘ Sum.inr) (fun a => (a ∘ Sum.inl ∘ Sum.inl) ∘ τ)
      hc (fun j => .coord (Sum.inr j)) (fun j => .coord (Sum.inl (Sum.inl (τ j))))

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {ι κ : Type} {n D k : ℕ} {F : (ι → ℝ) → Vec n → Vec n}

private def scan (F : Vec n → Vec n) (y : Fin n × Fin D → ℝ) (k : ℕ) :=
  ∃ w : Fin k → Exps n D, (∀ i, (fun j => y (j, w i j)) ∈ SimpleZeros F) ∧
    ∀ i i', i = i' ∨ ∃ j, y (j, w i j) ≠ y (j, w i' j)

private theorem scan_iff {f : Vec n → Vec n} {y : Fin n × Fin D → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : (SimpleZeros f).Finite)
    (hy : ∀ j, CoordinateList f j (fun l => y (j, l))) :
    scan f y k ↔ k ≤ (SimpleZeros f).ncard := by
  classical
  let _ := hs.fintype
  have he : k ≤ (SimpleZeros f).ncard ↔ Nonempty (Fin k ↪ SimpleZeros f) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]
    rw [show (SimpleZeros f).ncard = Fintype.card (SimpleZeros f) by exact Nat.card_eq_fintype_card]
  rw [he]
  constructor
  · rintro ⟨w, hw, hh⟩
    refine ⟨⟨fun i => ⟨_, hw i⟩, fun i i' h => ?_⟩⟩
    exact (hh i i').resolve_right fun ⟨j, hj⟩ => hj (congrArg (fun z : SimpleZeros f => z.val j) h)
  · rintro ⟨e⟩
    choose w hw using fun i j => (hy j).contains hf (e i).property
    refine ⟨w, fun i => ?_, fun i i' => ?_⟩
    · have heq : (fun j => y (j, w i j)) = (e i).val := funext (hw i)
      rw [heq]; exact (e i).property
    · by_cases hh : i = i'
      · exact Or.inl hh
      · right; by_contra! h
        apply hh; apply e.injective; apply Subtype.ext; funext j
        exact (hw i j).symm.trans ((h j).trans (hw i' j))

private theorem scan_decision (hF : ∀ i, Family ∅ fun a x => F a x i) (k D : ℕ) :
    Decision fun a : ι ⊕ Fin n × Fin D → ℝ => scan (F (a ∘ Sum.inl)) (a ∘ Sum.inr) k := by
  let E := ι ⊕ Fin n × Fin D
  let τ := fun (w : Fin k → Exps n D) i j => (Sum.inr (j, w i j) : E)
  constructor
  · unfold scan; apply Cert.any; intro w; apply Cert.and
    · apply Cert.all; intro i; exact (root_decision hF Sum.inl (τ w i)).1
    · apply Cert.all; intro i; apply Cert.all; intro i'; apply Cert.or
      · exact Cert.const _
      · apply Cert.any; intro j; exact (Expr.coord (τ w i j)).ne (.coord (τ w i' j))
  · simp only [scan, not_exists, not_and_or, not_forall, not_or, ne_eq, not_not]
    apply Cert.all; intro w; apply Cert.or
    · apply Cert.any; intro i; exact (root_decision hF Sum.inl (τ w i)).2
    · apply Cert.any; intro i; apply Cert.any; intro i'; apply Cert.and
      · exact Cert.const _
      · apply Cert.all; intro j; exact (Expr.coord (τ w i j)).eq (.coord (τ w i' j))

-- For polynomial systems the exact number of simple roots has an existential certificate.
private theorem polynomial_count_cert (hF : ∀ j, Family ∅ fun a x => F a x j) (k : ℕ) :
    Cert fun a => (SimpleZeros (F a)).ncard = k := by
  obtain ⟨d, hd⟩ := system_bound hF
  let D := (n * d + 2) ^ n + 1
  have hc : Cert fun a => ∃ y : Fin n × Fin D → ℝ,
      (∀ j, CoordinateList (F a) j (fun l => y (j, l))) ∧ scan (F a) y k ∧ ¬ scan (F a) y
          (k + 1) := by
    apply Cert.witness; apply Cert.and
    · apply Cert.all; intro j; exact coordinate_cert hF j Sum.inl (fun l => Sum.inr (j, l))
    · exact (scan_decision hF k D).1.and (scan_decision hF (k + 1) D).2
  obtain ⟨N, hN⟩ := family_finite hF
  apply hc.congr; intro a
  have hf : ContDiff ℝ 1 (F a) := contDiff_pi.mpr fun i => (hd a i).smooth
  constructor
  · rintro ⟨y, hy, h₁, h₂⟩
    rw [scan_iff hf (hN a).1 hy] at h₁ h₂
    omega
  · intro ha
    choose y hy using fun j => coordinate_exists (hd a) j (show
        (n * d + 2) ^ n < D from Nat.lt_succ_self _)
    let z := fun p : Fin n × Fin D => y p.1 p.2
    have hz : ∀ j, CoordinateList (F a) j (fun l => z (j, l)) := hy
    exact ⟨z, hz, (scan_iff hf (hN a).1 hz).mpr ha.ge, mt (scan_iff hf (hN a).1 hz).mp (by omega)⟩

-- The simple-root trace theorem at exponential rank zero.
theorem polynomial_root_trace : RootTrace 0 := by
  intro ι inst n s hs F hF k
  rw [Finset.card_eq_zero.mp hs] at hF
  exact (polynomial_count_cert hF k).trace

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal
