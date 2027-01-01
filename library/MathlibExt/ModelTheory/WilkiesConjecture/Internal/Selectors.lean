/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Coding.AnchoredLineIsolation
public import MathlibExt.ModelTheory.WilkiesConjecture.Internal.RegularCurves

/-!
# Perturbations and semialgebraic root selectors
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter Topology MeasureTheory

noncomputable section

variable {n d : ℕ} {a x : Vec n} {t ε : ℝ}

private theorem stable_minimum {P : Vec n → ℝ} (hP : Continuous P) {U : Set (Vec n)} (ho : IsOpen U)
    (hsub : ∀ y, P y = 0 → y ∈ U) (hne : ∃ y, P y = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a : Vec n, sumSq a ≤ 1 →
      ∃ z ∈ U, IsLocalMin (fun y => ε * sumSq (y - a) + P y ^ 2) z := by
  obtain ⟨y, hy⟩ := hne
  let B := 2 * sumSq y + 3
  have hy₀ := sumSq_nonneg y
  have hb : 0 < B := by unfold B; positivity
  let K := {x : Vec n | sumSq x ≤ 2 * B + 2}
  have hk : IsCompact K := by
    simpa only [univ_inter] using isCompact_sumSq_le (n := n) isClosed_univ (2 * B + 2)
  have hky : y ∈ K := by change sumSq y ≤ _; unfold B; linarith
  have hδ : ∃ δ > 0, ∀ z ∈ K ∩ Uᶜ, δ ≤ P z ^ 2 := by
    rcases (K ∩ Uᶜ).eq_empty_or_nonempty with he | hn
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨z, hz, hmin⟩ := (hk.inter_right ho.isClosed_compl).exists_isMinOn hn
      (hP.pow 2).continuousOn
    exact ⟨_, sq_pos_of_ne_zero (fun h => hz.2 (hsub z h)), fun _ hx => hmin hx⟩
  obtain ⟨δ, hd, hd'⟩ := hδ
  filter_upwards [Ioo_mem_nhdsGT (div_pos hd hb)] with ε hε
  intro a ha
  let f := fun z => ε * sumSq (z - a) + P z ^ 2
  have hf : Continuous f := by unfold f; have := continuous_sumSq (n := n); fun_prop
  obtain ⟨z, hz, hmin⟩ := hk.exists_isMinOn ⟨_, hky⟩ hf.continuousOn
  have hε₀ := hε.1
  have h₁ : f z < ε * B := by
    apply lt_of_le_of_lt (hmin hky)
    simp only [f, hy, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact mul_lt_mul_of_pos_left (by unfold B; linarith [sumSq_sub_le y a]) hε₀
  have h₂ : sumSq z < 2 * B + 2 := by
    have he : ε * sumSq (z - a) ≤ f z := le_add_of_nonneg_right (sq_nonneg _)
    have hlt := (mul_lt_mul_iff_right₀ hε₀).mp (he.trans_lt h₁)
    linarith [sumSq_le_sub z a]
  refine ⟨z, ?_, ?_⟩
  · by_contra hzu
    have h₃ := hd' z ⟨hz, hzu⟩
    have h₄ : P z ^ 2 ≤ f z := le_add_of_nonneg_left (mul_nonneg hε₀.le (sumSq_nonneg _))
    exact (h₃.trans h₄).not_gt (h₁.trans ((lt_div_iff₀ hb).mp hε.2))
  · filter_upwards [(isOpen_lt continuous_sumSq continuous_const).mem_nhds h₂] with u hu
    exact hmin (show u ∈ K from le_of_lt hu)

-- For `ε > 0`, finitely many differentiable maps have a common regular value `ε • a` with `|a| ≤
-- 1`.
theorem common_regular {ι : Type} {A : Set ι} (hf : A.Finite) (Φ : ι → Vec n → Vec n)
    (hΦ : ∀ i, Differentiable ℝ (Φ i)) (hε : 0 < ε) :
    ∃ a : Vec n, sumSq a ≤ 1 ∧ ∀ i ∈ A, ∀ z, Φ i z = ε • a → (fderiv ℝ (Φ i) z).det ≠ 0 := by
  let C := fun i => Φ i '' {z | (fderiv ℝ (Φ i) z).det = 0}
  have hC : volume (⋃ i ∈ A, C i) = 0 := by
    apply (measure_biUnion_null_iff hf.countable).mpr
    intro i _
    exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun z _ => (hΦ i z).hasFDerivAt.hasFDerivWithinAt) (fun _ hz => hz)
  let B := (fun b : Vec n => ε⁻¹ • b) ⁻¹' {z | sumSq z < 1}
  have hB : IsOpen B := (isOpen_lt continuous_sumSq continuous_const).preimage (by fun_prop)
  have hb : (0 : Vec n) ∈ B := by simp [B, sumSq]
  have hpos := hB.measure_pos volume ⟨_, hb⟩
  obtain ⟨b, hb, hbc⟩ := not_subset.mp (show ¬ B ⊆ ⋃ i ∈ A, C i from
    fun h => hpos.ne' (measure_mono_null h hC))
  refine ⟨ε⁻¹ • b, le_of_lt hb, fun i hi z hz hdet => ?_⟩
  rw [smul_inv_smul₀ hε.ne'] at hz
  exact hbc (mem_biUnion hi ⟨z, hdet, hz⟩)

private theorem component_neighborhood {P : Vec n → ℝ} (hP : Cost Finset.univ d P)
    {U : Set (Vec n)} (ho : IsOpen U) {y : Vec n} (hy : P y = 0)
    (hs : connectedComponentIn {x | P x = 0} y ⊆ U) :
    ∃ V : Set (Vec n), IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ ∀ x ∈ closure V, P x = 0 → x ∈ V := by
  classical
  let Z := {x | P x = 0}
  let T := connectedComponentIn Z y
  have hZ : IsClosed Z := isClosed_eq hP.diff.continuous continuous_const
  have hyT : y ∈ T := mem_connectedComponentIn hy
  have hT : IsClosed T := by
    apply isClosed_of_closure_subset
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hyT) (closure_minimal (connectedComponentIn_subset _ _) hZ)
  obtain ⟨C, hC, hc⟩ := (simple_bound (s := (Finset.univ : Finset (Fin n))) rfl
    (max 1 (d + d))).pieces hP
  have hbad : IsClosed (Z \ T) := by
    have he : Z \ T = ⋃ j, ⋃ (_ : ¬ closure (C j) ⊆ T), closure (C j) := by
      ext z
      constructor
      · rintro ⟨hz, ht⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp (show z ∈ ⋃ j, C j by rw [← hC]; exact hz)
        exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨fun h => ht (h (subset_closure hj)),
          subset_closure hj⟩⟩
      · intro hz
        obtain ⟨j, hj⟩ := mem_iUnion.mp hz
        obtain ⟨hnot, hmem⟩ := mem_iUnion.mp hj
        have hsub : closure (C j) ⊆ Z := closure_minimal (by
          change C j ⊆ {x | P x = 0}; rw [hC]; exact subset_iUnion _ _) hZ
        refine ⟨hsub hmem, fun ht => hnot ?_⟩
        exact ((hc j).closure.subset_connectedComponentIn hmem hsub).trans
          (connectedComponentIn_eq ht).symm.subset
    rw [he]
    exact isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_closure
  obtain ⟨V, hV, hTV, hcl⟩ := normal_exists_closure_subset hT (ho.inter hbad.isOpen_compl)
    (show T ⊆ U ∩ (Z \ T)ᶜ from fun _ hx => ⟨hs hx, fun h => h.2 hx⟩)
  refine ⟨V, hV, hTV hyT, fun _ hx => (hcl (subset_closure hx)).1, fun z hz h => hTV ?_⟩
  exact of_not_not (fun he => (hcl hz).2 ⟨h, he⟩)

-- If `P` has bounded degree and the component of a zero `y` of `P` lies in an open set `U`, then
-- for all small `ε > 0` and all `a` with `|a| ≤ 1` the function `ε * |x - a|² + P(x)²` has a local
-- minimum in `U`.
theorem component_minimum {P : Vec n → ℝ} (hP : Cost Finset.univ d P)
    {U : Set (Vec n)} (ho : IsOpen U) {y : Vec n} (hy : P y = 0)
    (hs : connectedComponentIn {x | P x = 0} y ⊆ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a : Vec n, sumSq a ≤ 1 →
      ∃ z ∈ U, IsLocalMin (fun x => ε * sumSq (x - a) + P x ^ 2) z := by
  obtain ⟨V, hv, hyv, hVU, hcl⟩ := component_neighborhood hP ho hy hs
  let Q := fun x => |P x| + Metric.infDist x V
  have hc : Continuous Q := hP.diff.continuous.abs.add (Metric.continuous_infDist_pt _)
  have hz : ∀ z, Q z = 0 → z ∈ V := by
    intro z he
    have h₁ := Metric.infDist_nonneg (x := z) (s := V)
    have h₂ := abs_nonneg (P z)
    unfold Q at he
    exact hcl z ((Metric.mem_closure_iff_infDist_zero ⟨y, hyv⟩).mpr (by linarith))
      (abs_eq_zero.mp (by linarith))
  have hne : Q y = 0 := by simp [Q, hy, Metric.infDist_zero_of_mem hyv]
  filter_upwards [stable_minimum hc hv hz ⟨y, hne⟩] with ε hε
  intro a ha
  obtain ⟨z, hzv, hmin⟩ := hε a ha
  refine ⟨z, hVU hzv, hmin.congr ?_⟩
  filter_upwards [hv.mem_nhds hzv] with x hx
  simp [Q, Metric.infDist_zero_of_mem hx]

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Polynomial

noncomputable section

variable {n d : ℕ} {p : Vec n → ℝ} {x v : Vec n}

export MathlibExt.Combinatorics.Coding.AnchoredLineIsolation (point)

-- The line through a point with a prescribed direction: an abbreviation of
-- `AnchoredLineIsolation.point`.
abbrev line (x v : Vec n) (t : ℝ) : Vec n :=
  point x v t

-- A parametrised line starts at its base point (compare Mathlib's `AffineMap.lineMap_apply_zero`).
@[simp] theorem line_zero (x v : Vec n) : line x v 0 = x := by simp [point]

@[simp] private theorem line_one (x v : Vec n) : line x v 1 = x + v := by simp [point]

-- The velocity of a line is its direction (compare Mathlib's `AffineMap.hasDerivAt_lineMap`).
theorem line_deriv (x v : Vec n) (t : ℝ) : HasDerivAt (line x v) v t := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [point, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
    (((hasDerivAt_id' t).mul_const (v i)).const_add (x i))

-- Differentiation in a fixed direction: an abbreviation of `TorusCollapse.partialD`.
abbrev directional (v : Vec n) (p : Vec n → ℝ) : Vec n → ℝ :=
  partialD v p

-- Repeated differentiation in one direction preserves the polynomial degree bound.
theorem Cost.jet_cost (hp : Cost ∅ d p) (v : Vec n) (j : ℕ) : Cost ∅ d ((directional v)^[j] p) := by
  induction j with
  | zero => exact hp
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.direction v

private theorem line_poly (hp : Cost ∅ d p) (x v : Vec n) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ t, P.eval t = p (line x v t) := by
  apply hp.restrict
  intro i
  refine ⟨C (x i) + X * C (v i), (natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_mul_le.trans (by simp))), ?_⟩
  intro t; simp [point]; ring

private theorem line_poly_diff (hp : Cost ∅ d p) {P : ℝ[X]}
    (he : ∀ t, P.eval t = p (line x v t)) (j : ℕ) (t : ℝ) :
    (derivative^[j] P).eval t = ((directional v)^[j] p) (line x v t) := by
  induction j generalizing t with
  | zero => exact he t
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hd := ((hp.jet_cost v j).diff _).hasFDerivAt.comp_hasDerivAt t (line_deriv x v t)
    rw [show ((directional v)^[j] p) ∘ line x v = fun r => (derivative^[j] P).eval r from
      funext fun r => (ih r).symm] at hd
    exact ((derivative^[j] P).hasDerivAt t).unique hd

private theorem directional_vanish (hp : Cost ∅ d p) (x v : Vec n) :
    ((directional v)^[d + 1] p) x = 0 := by
  obtain ⟨P, hd, he⟩ := line_poly hp x v
  have h := line_poly_diff hp he (d + 1) 0
  rw [line_zero, iterate_derivative_eq_zero (Nat.lt_succ_of_le hd), eval_zero] at h
  exact h.symm

-- If a polynomial of degree at most `d` vanishes at `x` but not at `x + v`, some derivative of
-- order less than `d` along `v` vanishes at `x` while the next one does not.
theorem exists_regular_order (hp : Cost ∅ d p) (hx : p x = 0) (hne : p (x + v) ≠ 0) :
    ∃ j : Fin d, ((directional v)^[j.val] p) x = 0 ∧
      directional v ((directional v)^[j.val] p) x ≠ 0 := by
  classical
  obtain ⟨P, hd, he⟩ := line_poly hp x v
  have hP : P ≠ 0 := by
    intro h
    have he' := he 1
    rw [h, eval_zero, line_one] at he'
    exact hne he'.symm
  have h₀ : P.eval 0 = 0 := by rw [he, line_zero, hx]
  have hex : ∃ j < d, (derivative^[j] P).eval 0 = 0 ∧
      (derivative^[j + 1] P).eval 0 ≠ 0 := by
    clear he hp hx hne
    induction d generalizing P with
    | zero =>
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd), eval_C] at h₀
      exact (hP ((eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)).trans
        (by rw [h₀, map_zero]))).elim
    | succ d ih =>
      by_cases h : (derivative P).eval 0 = 0
      · have h' : derivative P ≠ 0 := by
          intro h₁
          have hc := eq_C_of_derivative_eq_zero h₁
          rw [hc, eval_C] at h₀
          exact hP (hc.trans (by rw [h₀, map_zero]))
        obtain ⟨j, hj, hz, hn⟩ := ih (derivative P)
          ((natDegree_derivative_le P).trans (by omega)) h' h
        refine ⟨j + 1, Nat.succ_lt_succ hj, ?_, ?_⟩
        · rw [Function.iterate_succ_apply]; exact hz
        · rw [Function.iterate_succ_apply]; exact hn
      · exact ⟨0, Nat.succ_pos _, h₀, h⟩
  obtain ⟨j, hj, hz, hn⟩ := hex
  rw [line_poly_diff hp he, line_zero] at hz hn
  rw [Function.iterate_succ_apply'] at hn
  exact ⟨⟨j, hj⟩, hz, hn⟩

-- A nonzero directional derivative gives a nonzero coordinate derivative.
theorem coordinate_nonzero (h : directional v p x ≠ 0) :
    ∃ i : Fin n, directional (Pi.single i 1) p x ≠ 0 := by
  have he := along_eq (fun _ => v) p x
  have hn : along (fun _ => v) p x ≠ 0 := h
  rw [he] at hn
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact ⟨i, right_ne_zero_of_mul hi⟩

private theorem Cost.translate (hp : Cost ∅ d p) (x : Vec n) : Cost ∅ d (fun v => p (x + v)) := by
  induction hp with
  | const => exact .const _
  | proj i => exact (Cost.constant (x i)).add (.proj i)
  | exp hi => simp at hi
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | mono _ h ih => exact ih.mono h

-- For a nonzero polynomial and a finite sample, one translation moves every sample point off the
-- zero set.
theorem generic_direction (hp : Cost ∅ d p) (hne : ∃ z, p z ≠ 0)
    {A : Set (Vec n)} (ha : A.Finite) : ∃ v, ∀ x ∈ A, p (x + v) ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := hne
  choose P _ he using fun x => (hp.translate x).polynomial
  have hP : ∀ x, P x ≠ 0 := by
    intro x h
    have hh := he x (z - x)
    rw [h, map_zero, add_sub_cancel] at hh
    exact hz hh.symm
  have hn : ∏ x ∈ ha.toFinset, P x ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ => hP x)
  by_contra! h
  apply hn
  apply MvPolynomial.funext
  intro v
  rw [map_prod, map_zero]
  obtain ⟨x, hx, hxe⟩ := h v
  exact Finset.prod_eq_zero (ha.mem_toFinset.mpr hx) ((he x v).trans hxe)

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {n d : ℕ} {x y v : Vec n} {p : Vec n → ℝ}

-- Two numbers share a weak sign, allowing zero on either side.
private def WeakSame (a b : ℝ) := (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)

private theorem weak_middle {a b c : ℝ} (hc : c ∈ uIcc a b) :
    (0 ≤ a ∧ 0 ≤ b → 0 ≤ c) ∧ (a ≤ 0 ∧ b ≤ 0 → c ≤ 0) := by
  rw [mem_uIcc] at hc
  rcases hc with h' | h' <;> constructor <;> rintro ⟨h₁, h₂⟩ <;> linarith

private theorem mon_middle {f : ℝ → ℝ}
    (h : MonotoneOn f (Icc 0 1) ∨ AntitoneOn f (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f t ∈ uIcc (f 0) (f 1) := by
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  rw [mem_uIcc]
  rcases h with h | h
  · exact Or.inl ⟨h h₀ ht ht.1, h ht h₁ ht.2⟩
  · exact Or.inr ⟨h ht h₁ ht.2, h h₀ ht ht.1⟩

private theorem mono_from_next {f g : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t, HasDerivAt f (a * g t) t) (h : WeakSame (g 0) (g 1))
    (hm : MonotoneOn g (Icc 0 1) ∨ AntitoneOn g (Icc 0 1)) :
    MonotoneOn f (Icc 0 1) ∨ AntitoneOn f (Icc 0 1) := by
  have hf : ContinuousOn f (Icc 0 1) := fun t _ => (hd t).continuousAt.continuousWithinAt
  have hd' : ∀ t ∈ interior (Icc (0 : ℝ) 1), HasDerivWithinAt f (a * g t) (interior (Icc 0 1)) t :=
    fun t _ => (hd t).hasDerivWithinAt
  have ht := fun t (ht : t ∈ interior (Icc (0 : ℝ) 1)) =>
    weak_middle (mon_middle hm (interior_subset ht))
  have h₁ := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hf hd'
  have h₂ := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hf hd'
  rcases h with h | h <;> rcases le_total 0 a with ha | ha
  · exact Or.inl (h₁ fun t h' => mul_nonneg ha ((ht t h').1 h))
  · exact Or.inr (h₂ fun t h' => mul_nonpos_of_nonpos_of_nonneg ha ((ht t h').1 h))
  · exact Or.inr (h₂ fun t h' => mul_nonpos_of_nonneg_of_nonpos ha ((ht t h').2 h))
  · exact Or.inl (h₁ fun t h' => mul_nonneg_of_nonpos_of_nonpos ha ((ht t h').2 h))

private theorem weak_sign_unique (hp : Cost ∅ d p) (hx : p x = 0) (hy : p y = 0)
    {a : ℝ} (hdir : y - x = a • v)
    (hreg : directional v p x ≠ 0)
    (hs : ∀ j : Fin (d + 1), WeakSame (((directional v)^[j.val] p) x)
      (((directional v)^[j.val] p) y)) : x = y := by
  let L := line x (a • v)
  have h₀ : L 0 = x := line_zero _ _
  have h₁ : L 1 = y := by rw [show L = line x (a • v) by rfl, line_one, ← hdir]; abel
  let J := fun j : ℕ => ((directional v)^[j] p) ∘ L
  have hder : ∀ j t, HasDerivAt (J j) (a * J (j + 1) t) t := by
    intro j t
    have h := ((hp.jet_cost v j).diff _).hasFDerivAt.comp_hasDerivAt t (line_deriv x (a • v) t)
    rw [map_smul, smul_eq_mul] at h
    simp only [J, Function.iterate_succ_apply', Function.comp_apply, partialD]
    exact h
  have hm : ∀ j ≤ d + 1, MonotoneOn (J j) (Icc 0 1) ∨ AntitoneOn (J j) (Icc 0 1) := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self =>
      left
      intro r _ s _ _
      simp only [J, Function.comp_apply, directional_vanish hp, le_refl]
    | of_succ j hj ih =>
      apply mono_from_next (hder j) _ ih
      by_cases h : j + 1 = d + 1
      · simp only [h, J, Function.comp_apply, directional_vanish hp, WeakSame, le_rfl,
          and_self, or_self]
      · have hs' := hs ⟨j + 1, by omega⟩
        simpa only [J, Function.comp_apply, h₀, h₁] using hs'
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, J 0 t = 0 := by
    intro t ht
    have H := mon_middle (hm 0 (Nat.zero_le _)) ht
    simpa [J, h₀, h₁, hx, hy] using H
  have hzero : HasDerivWithinAt (J 0) 0 (Icc (0 : ℝ) 1) 0 :=
    (hasDerivWithinAt_const 0 (Icc (0 : ℝ) 1) (0 : ℝ)).congr hconst (hconst 0 (by simp))
  have hun := uniqueDiffOn_Icc zero_lt_one (0 : ℝ) (by simp)
  have ha := ((hder 0 0).hasDerivWithinAt.derivWithin hun).symm.trans (hzero.derivWithin hun)
  have hj : J 1 0 ≠ 0 := by simpa [J, h₀] using hreg
  have := (mul_eq_zero.mp ha).resolve_right hj
  rw [this, zero_smul] at hdir
  exact (sub_eq_zero.mp hdir).symm

-- An abbreviation of `Fin.removeNth` for real tuples.
abbrev omitCoord (i : Fin (n + 1)) (x : Vec (n + 1)) : Vec n := i.removeNth x

private theorem same_fibre {x y : Vec (n + 1)} {i : Fin (n + 1)}
    (h : omitCoord i x = omitCoord i y) :
    y - x = (y i - x i) • (Pi.single i 1 : Vec (n + 1)) := by
  funext j
  by_cases he : j = i
  · subst j; simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq he
    have heq : x (i.succAbove k) = y (i.succAbove k) := congrFun h k
    simp [heq, Fin.succAbove_ne]

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set IntermediateField

noncomputable section

variable {m n d g H : ℕ} {p : Vec n → ℝ}

private theorem Cost.semialg_nonneg (hp : Cost ∅ d p) : IsSemialgebraic {x | 0 ≤ p x} := by
  obtain ⟨P, -, hP⟩ := hp.polynomial
  let Q : MvPolynomial (Fin n ⊕ Fin 1) ℝ := MvPolynomial.rename Sum.inl P -
    MvPolynomial.X (Sum.inr 0) ^ 2
  have h := (FirstOrder.Ring.mvPolynomial_zeroLocus_definable (K := ℝ) {Q}).mono (subset_univ _)
  unfold IsSemialgebraic
  convert h.exists_of_finite using 1
  ext x
  simp only [Finset.coe_singleton, MvPolynomial.zeroLocus_span, mem_singleton_iff,
    forall_eq, mem_ofPred_eq, MvPolynomial.aeval_eq_eval, Q, map_sub, map_pow,
    MvPolynomial.eval_rename, MvPolynomial.eval_X, Sum.elim_inr, Sum.elim_comp_inl, hP,
    sub_eq_zero]
  constructor
  · exact fun hx => ⟨fun _ => Real.sqrt (p x), (Real.sq_sqrt hx).symm⟩
  · rintro ⟨u, hu⟩; exact hu.symm ▸ sq_nonneg _

private theorem height_project {z : Vec n} (π : Fin m → Fin n) (h : height z ≤ H) :
    height (z ∘ π) ≤ H := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [height]
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact ciSup_le fun i => (le_ciSup (Set.finite_range
      (fun j => NumberField.absMulHeight₁ (z j))).bddAbove (π i)).trans h

private theorem degree_project {X : Set (Vec n)} {Y : Set (Vec m)} {z : Vec n}
    (π : Fin m → Fin n) (hz : z ∈ degreeHeightLE X g H) (hy : z ∘ π ∈ Y) :
    z ∘ π ∈ degreeHeightLE Y g H := by
  have hfin := adjoin_finite hz
  have hle : adjoin ℚ (range (z ∘ π)) ≤ adjoin ℚ (range z) :=
    adjoin.mono _ _ _ (Set.range_comp_subset_range _ _)
  let e := IntermediateField.inclusion hle
  exact ⟨hy, fun i => hz.2.1 (π i), (LinearMap.finrank_le_finrank_of_injective
    (f := e.toLinearMap) e.injective).trans hz.2.2.1, height_project π hz.2.2.2⟩

private theorem compact_lift {K X Y : Set (Vec n)} {π : Fin m → Fin n}
    (hk : IsCompact K) (hs : IsSemialgebraic K) (hsub : Y ⊆ X) (hyk : Y ⊆ K)
    (huniq : ∀ y ∈ Y, ∀ z ∈ K, y ∘ π = z ∘ π → y = z)
    {x : Vec n} (hx : x ∈ Y) (h : x ∈ transPart X) :
    x ∘ π ∈ transPart ((fun z => z ∘ π) '' Y) := by
  let pr := fun z : Vec n => z ∘ π
  have hc : Continuous pr := continuous_pi fun i => continuous_apply (π i)
  refine ⟨mem_image_of_mem _ hx, fun ha => h.2 ?_⟩
  obtain ⟨T, ht, hsem, hinf, hcon, hx'⟩ := mem_algPart_iff.mp ha
  let U := K ∩ pr ⁻¹' T
  have hu : U ⊆ Y := by
    intro z hz
    obtain ⟨y, hy, he⟩ := ht hz.2
    exact huniq y hy z hz.1 he ▸ hy
  have he : pr '' U = T := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz.2
    · intro hy
      obtain ⟨z, hz, rfl⟩ := ht hy
      exact ⟨z, ⟨hyk hz, hy⟩, rfl⟩
  have hini : InjOn pr U := fun y hy z hz => huniq y (hu hy) z hz.1
  let u := Function.invFunOn pr U
  have he' : u '' T = U := by rw [← he]; exact hini.leftInvOn_invFunOn.image_image
  have hcont : ContinuousOn u T := by
    refine continuousOn_iff_isClosed.mpr fun C hC =>
      ⟨pr '' (K ∩ C), ((hk.inter_right hC).image hc).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hty⟩
      obtain ⟨z, hz, rfl⟩ := (show y ∈ pr '' U by rwa [he])
      have h₀ : u (pr z) = z := hini.leftInvOn_invFunOn hz
      exact ⟨⟨z, ⟨hz.1, h₀ ▸ (show u (pr z) ∈ C from hy)⟩, rfl⟩, hty⟩
    · rintro ⟨⟨z, ⟨hz, hc'⟩, rfl⟩, hty⟩
      have h₀ : u (pr z) = z := hini.leftInvOn_invFunOn ⟨hz, hty⟩
      exact ⟨show u (pr z) ∈ C by rwa [h₀], hty⟩
  exact mem_algPart_iff.mpr ⟨U, hu.trans hsub, hs.inter (hsem.preimage_comp π),
    Infinite.of_image pr (by rwa [he]), by rw [← he']; exact hcon.image u hcont, hyk hx, hx'⟩

-- The closed coordinate box of radius `R` centred at zero, as a product of intervals (`Set.pi`).
abbrev box (n : ℕ) (R : ℝ) : Set (Vec n) := Set.pi univ fun _ => Icc (-R) R

private theorem box_compact (R : ℝ) : IsCompact (box n R) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private theorem box_semialg {R : ℝ} (hr : 0 < R) : IsSemialgebraic (box n R) := by
  rw [box, univ_pi_eq_iInter]
  exact Set.definable_iInter_of_finite fun i => semialg_interval i (by linarith)

-- A scalar with the sign selected by a Boolean.
def signed (b : Bool) (y : ℝ) := if b then y else -y

-- The bounded polynomial zero set with specified weak derivative signs.
def selector (p : Vec n → ℝ) (v : Vec n) (σ : Fin (d + 1) → Bool) (R : ℝ) :=
  box n R ∩ {x | p x = 0} ∩ ⋂ j : Fin (d + 1), {x | 0 ≤ signed (σ j)
      (((directional v)^[j.val] p) x)}

private theorem cost_signed (hp : Cost ∅ d p) (b : Bool) : Cost ∅ d (fun x => signed b (p x)) := by
  cases b
  · simpa only [signed, Bool.false_eq_true, not_false_eq_true, ite_false, neg_one_mul] using
      hp.const_mul (-1)
  · exact hp

private theorem selector_compact (hp : Cost ∅ d p) (v : Vec n) (σ : Fin (d + 1) → Bool) (R : ℝ) :
    IsCompact (selector p v σ R) :=
  ((box_compact R).inter_right (isClosed_eq hp.diff.continuous continuous_const)).inter_right
    (isClosed_iInter fun j => isClosed_le continuous_const
      (cost_signed (hp.jet_cost v j.val) (σ j)).diff.continuous)

private theorem selector_semialg (hp : Cost ∅ d p) (v : Vec n) (σ : Fin (d + 1) → Bool) {R : ℝ}
    (hr : 0 < R) : IsSemialgebraic (selector p v σ R) :=
  ((box_semialg hr).inter hp.semialg_zero).inter
    (Set.definable_iInter_of_finite fun j =>
      (cost_signed (hp.jet_cost v j.val) (σ j)).semialg_nonneg)

private theorem selector_unique {p : Vec (n + 1) → ℝ} (hp : Cost ∅ d p) (i : Fin (n + 1))
    {σ : Fin (d + 1) → Bool} {R : ℝ} {x y : Vec (n + 1)}
    (hx : x ∈ selector p (Pi.single i 1) σ R) (hy : y ∈ selector p (Pi.single i 1) σ R)
    (hreg : directional (Pi.single i 1) p x ≠ 0) (he : omitCoord i x = omitCoord i y) : x = y := by
  refine weak_sign_unique hp hx.1.2 hy.1.2 (same_fibre he) hreg ?_
  intro j
  have h₁ := mem_iInter.mp hx.2 j
  have h₂ := mem_iInter.mp hy.2 j
  cases h : σ j <;>
    simp only [mem_ofPred_eq, h, signed, Bool.false_eq_true, ite_false, ite_true,
      neg_nonneg] at h₁ h₂
  · exact Or.inr ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₁, h₂⟩

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set

noncomputable section

variable {n m e d k g H : ℕ} {ι : Type} {P : ι → Vec m → ℝ}

-- The two values have identical signs, including simultaneous vanishing; equivalently, Mathlib's
-- `SignType.sign` agrees on them.
def MatchSign (a b : ℝ) := (a = 0 ↔ b = 0) ∧ (0 ≤ a ↔ 0 ≤ b)

-- Membership is constant on the sign classes of the given tests.
def Saturated (P : ι → Vec m → ℝ) (S : Set (Vec m)) :=
  ∀ x ∈ S, ∀ y, (∀ j, MatchSign (P j x) (P j y)) → y ∈ S

-- A projection of sign classes of bounded-cost exponential polynomials.
def Format (X : Set (Vec n)) (m k e : ℕ) :=
  ∃ (ι : Type) (_ : Fintype ι) (P : ι → Vec m → ℝ) (S : Set (Vec m)) (π : Fin n → Fin m),
    Fintype.card ι = k ∧ (∀ i, Cost Finset.univ e (P i)) ∧ Saturated P S ∧
      X = (fun z => z ∘ π) '' S

-- One projected equation gives a sign format with one test.
theorem Presentation.format {X : Set (Vec n)} (hX : Presentation X m e) : Format X m 1 e := by
  obtain ⟨π, G, hg, he⟩ := hX
  exact ⟨Unit, inferInstance, fun _ => G, {x | G x = 0}, π, Fintype.card_unit,
    fun _ => hg, fun _ hx _ h => (h ()).1.mp hx, he⟩

private theorem Format.project {X : Set (Vec n)} (hX : Format X m k e) {l : ℕ} (u : Fin l → Fin n) :
    Format ((fun z => z ∘ u) '' X) m k e := by
  obtain ⟨ι, inst, P, S, π, hk, hp, hs, rfl⟩ := hX
  exact ⟨ι, inst, P, S, π ∘ u, hk, hp, hs, image_image _ _ _⟩

-- Intersecting with polynomial sign classes adds their tests to the format.
private theorem Format.inter [Fintype ι] {X Y : Set (Vec n)} (hX : Format X m k e)
    {Q : ι → Vec n → ℝ} (hq : ∀ i, Cost ∅ d (Q i)) (hy : Saturated Q Y) :
    Format (X ∩ Y) m (k + Fintype.card ι) (max e d) := by
  obtain ⟨κ, inst, P, S, π, hk, hp, hs, rfl⟩ := hX
  let pr : Vec m → Vec n := fun x => x ∘ π
  let U := S ∩ pr ⁻¹' Y
  let f := Sum.elim P (fun i => Q i ∘ pr)
  refine ⟨κ ⊕ ι, inferInstance, f, U, π, by rw [Fintype.card_sum, hk], ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact (hp i).mono (le_max_left _ _)
    · exact ((hq i).pullback π).mono (le_max_right _ _)
  · intro x hx y h
    exact ⟨hs x hx.1 y (fun i => h (.inl i)), hy _ hx.2 _ (fun i => h (.inr i))⟩
  · ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hy⟩

-- For an ordinary polynomial of degree at most `d`, at most `signCount n (d + 1) d` sign choices
-- suffice so that at every point one of them makes the signed derivatives of orders up to `d` along
-- `v` nonnegative.
theorem selector_cover {p : Vec n → ℝ} (hp : Cost ∅ d p) (v : Vec n) :
    ∃ σ : Fin (signCount n (d + 1) d) → Fin (d + 1) → Bool, ∀ x : Vec n, ∃ i,
      ∀ j, 0 ≤ signed (σ i j) (((directional v)^[j.val] p) x) := by
  let Q := fun j : Fin (d + 1) => (directional v)^[j.val] p
  have h := sign_pieces (P := Q) (fun j => (hp.jet_cost v j.val).univ)
  rw [Fintype.card_fin] at h
  obtain ⟨C, hc, hs⟩ := h
  have hu : ∀ i j, ∃ b, ∀ z ∈ C i, 0 ≤ signed b (Q j z) := by
    intro i j
    rcases (hs i).2.either j with ht | ht
    · exact ⟨false, fun z hz => neg_nonneg.mpr (ht z hz)⟩
    · exact ⟨true, ht⟩
  choose σ hσ using hu
  refine ⟨σ, fun x => ?_⟩
  obtain ⟨i, hi⟩ := hc x
  exact ⟨i, fun j => hσ i j x hi⟩

-- The regular part of a bounded root selector.
def selected (p : Vec n → ℝ) (v : Vec n) (σ : Fin (d + 1) → Bool) (R : ℝ) :=
  selector p v σ R ∩ {x | directional v p x ≠ 0}

-- Labels for the box, derivative and regularity tests of a selector.
private abbrev SelectorTest (n d : ℕ) := (Fin n ⊕ Fin n) ⊕ (Fin (d + 1) ⊕ Bool)

-- The polynomial tests defining a regular selector.
private def selectorTests (p : Vec n → ℝ) (v : Vec n) (σ : Fin (d + 1) → Bool) (R : ℝ) :
    SelectorTest n d → Vec n → ℝ
  | .inl (.inl i) => fun x => x i - (-R)
  | .inl (.inr i) => fun x => R - x i
  | .inr (.inl j) => fun x => signed (σ j) (((directional v)^[j.val] p) x)
  | .inr (.inr true) => p
  | .inr (.inr false) => directional v p

private theorem selectorTests_cost {p : Vec n → ℝ} (hp : Cost ∅ d p) (v : Vec n)
    (σ : Fin (d + 1) → Bool)
    (R : ℝ) : ∀ i, Cost ∅ (max 1 d) (selectorTests p v σ R i) := by
  rintro ((i | i) | j | (_ | _))
  · exact ((Cost.proj i).sub_const _).mono (le_max_left _ _)
  · exact ((Cost.constant R).sub (.proj i)).mono (le_max_left _ _)
  · exact (cost_signed (hp.jet_cost v j.val) (σ j)).mono (le_max_right _ _)
  · exact (hp.direction v).mono (le_max_right _ _)
  · exact hp.mono (le_max_right _ _)

private theorem selector_saturated (p : Vec n → ℝ) (v : Vec n) (σ : Fin (d + 1) → Bool) (R : ℝ) :
    Saturated (selectorTests p v σ R) (selected p v σ R) := by
  rintro x ⟨⟨⟨hx, hpx⟩, hs⟩, hd⟩ y h
  refine ⟨⟨⟨fun i _ => ?_, (h (.inr (.inr true))).1.mp hpx⟩,
    mem_iInter.mpr fun j => (h (.inr (.inl j))).2.mp (mem_iInter.mp hs j)⟩,
    fun hz => hd ((h (.inr (.inr false))).1.mpr hz)⟩
  exact ⟨sub_nonneg.mp ((h (.inl (.inl i))).2.mp (sub_nonneg.mpr (hx i trivial).1)),
    sub_nonneg.mp ((h (.inl (.inr i))).2.mp (sub_nonneg.mpr (hx i trivial).2))⟩

variable {X : Set (Vec (n + 1))} {p : Vec (n + 1) → ℝ} {R : ℝ} {i : Fin (n + 1)}

-- The projection of the intersection with a regular selector.
def descent (X : Set (Vec (n + 1))) (p : Vec (n + 1) → ℝ) (i : Fin (n + 1))
    (σ : Fin (d + 1) → Bool) (R : ℝ) :=
  omitCoord i '' (X ∩ selected p (Pi.single i 1) σ R)

-- The number of tests after adjoining a selector.
def enlarge (n k d : ℕ) := k + ((n + n) + ((d + 1) + 2))

private theorem descent_format (hX : Format X m k e) (hp : Cost ∅ d p) (σ : Fin (d + 1) → Bool) :
    Format (descent X p i σ R) m (enlarge (n + 1) k d) (max e (max 1 d)) := by
  have h := (hX.inter (selectorTests_cost hp (Pi.single i 1) σ R)
    (selector_saturated p _ _ _)).project i.succAbove
  simp only [SelectorTest, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at h
  exact h

-- For an ordinary polynomial `p` of degree at most `d` and `R > 0`, the points of degree at most
-- `g` and height at most `H` of the transcendental part of `X` on the regular selector are at most
-- as many as those of the transcendental part of the projected intersection.
theorem descent_count (hp : Cost ∅ d p) (hr : 0 < R) (σ : Fin (d + 1) → Bool) :
    (degreeHeightLE (transPart X) g H ∩ selected p (Pi.single i 1) σ R).encard ≤
      (degreeHeightLE (transPart (descent X p i σ R)) g H).encard := by
  let v : Vec (n + 1) := Pi.single i 1
  let Y := X ∩ selected p v σ R
  have hu : ∀ y ∈ Y, ∀ z ∈ selector p v σ R, y ∘ i.succAbove = z ∘ i.succAbove → y = z :=
    fun _ hy _ hz he => selector_unique hp i hy.2.1 hz hy.2.2 he
  apply encard_le_encard_of_injOn (f := omitCoord i)
  · rintro x ⟨hx, hx'⟩
    exact degree_project i.succAbove hx (compact_lift (Y := Y) (X := X) (π := i.succAbove)
      (selector_compact hp v σ R) (selector_semialg hp v σ hr) inter_subset_left
      (fun _ h => h.2.1) hu
        ⟨hx.1.1, hx'⟩ hx.1)
  · rintro x ⟨hx, hs⟩ y ⟨_, hy⟩ he
    exact hu x ⟨hx.1.1, hs⟩ y hy.1 he

-- On every finite sample, the set agrees with some set of the given format.
def SampleFormat {n : ℕ} (X : Set (Vec n)) (m k d : ℕ) :=
  ∀ A : Set (Vec n), A.Finite → ∃ Y : Set (Vec n), Format Y m k d ∧ ∀ x ∈ A, x ∈ X ↔ x ∈ Y

-- For `SampleFormat X m k e` and an ordinary polynomial `p` of degree at most `d`, the projection
-- of the intersection with a regular selector of `p` has a sample format with the enlarged number
-- of tests and degree bound `max e (max 1 d)`.
theorem SampleFormat.descent (hX : SampleFormat X m k e) (hp : Cost ∅ d p)
    (σ : Fin (d + 1) → Bool) :
    SampleFormat (Internal.descent X p i σ R) m (enlarge (n + 1) k d) (max e (max 1 d)) := by
  intro A ha
  let B := selected p (Pi.single i 1) σ R ∩ omitCoord i ⁻¹' A
  have hinj : InjOn (omitCoord i) B := fun _ hx _ hy he =>
    selector_unique hp i hx.1.1 hy.1.1 hx.1.2 he
  have hb : B.Finite := (ha.subset (show omitCoord i '' B ⊆ A by
    rintro _ ⟨y, hy, rfl⟩; exact hy.2)).of_finite_image hinj
  obtain ⟨Y, hY, he⟩ := hX B hb
  refine ⟨_, descent_format (i := i) (R := R) hY hp σ, fun z hz => ?_⟩
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨x, ⟨(he x ⟨hx', hz⟩).mp hx, hx'⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨x, ⟨(he x ⟨hx', hz⟩).mpr hx, hx'⟩, rfl⟩

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal
