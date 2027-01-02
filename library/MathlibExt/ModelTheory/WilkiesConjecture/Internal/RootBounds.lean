/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.WilkiesConjecture.Internal.CriticalPoints

/-!
# Degree bounds for simple roots and connected components
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set MvPolynomial

noncomputable section

variable {n d : ℕ} {f : Vec n → ℝ} {F : Vec n → Vec n}

-- A cost bound without exponentials gives a polynomial of bounded total degree.
theorem Cost.polynomial (hf : Cost ∅ d f) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x P = f x := by
  induction hf with
  | const c => exact ⟨C c, by simp⟩
  | proj i => exact ⟨X i, by simp⟩
  | exp hi => simp at hi
  | add _ _ ih jh =>
    obtain ⟨P, hP, hp⟩ := ih
    obtain ⟨Q, hQ, hq⟩ := jh
    exact ⟨P + Q, (totalDegree_add _ _).trans (max_le hP hQ), by simp [hp, hq]⟩
  | mul _ _ ih jh =>
    obtain ⟨P, hP, hp⟩ := ih
    obtain ⟨Q, hQ, hq⟩ := jh
    exact ⟨P * Q, (totalDegree_mul _ _).trans (Nat.add_le_add hP hQ), by simp [hp, hq]⟩
  | mono _ h ih =>
    obtain ⟨P, hP, hp⟩ := ih
    exact ⟨P, hP.trans h, hp⟩

-- Without exponentials, `f x - f a` is a combination of the `x j - a j` whose coefficients are
-- functions of `x` with the same degree bound, equal at `x = a` to the partial derivatives of `f`.
private theorem Cost.divided (hf : Cost ∅ d f) (a : Vec n) :
    ∃ Q : Fin n → Vec n → ℝ, (∀ j, Cost ∅ d (Q j)) ∧
      (∀ j, Q j a = fderiv ℝ f a (Pi.single j 1)) ∧
      ∀ x, ∑ j, Q j x * (x j - a j) = f x - f a := by
  induction hf with
  | const c => exact ⟨fun _ _ => 0, fun _ => .const _, by simp, by simp⟩
  | proj i =>
    refine ⟨fun j _ => if i = j then 1 else 0, fun _ => .constant _, ?_, ?_⟩
    · intro j
      rw [(hasFDerivAt_apply i a (𝕜 := ℝ)).fderiv]
      simp [Pi.single_apply]
    · intro x; simp [ite_mul]
  | exp hi => simp at hi
  | @add d f g hf hg ih jh =>
    obtain ⟨P, hP, hp, hp'⟩ := ih
    obtain ⟨Q, hQ, hq, hq'⟩ := jh
    refine ⟨fun j x => P j x + Q j x, fun j => (hP j).add (hQ j), ?_, ?_⟩
    · intro j
      dsimp only
      change _ = fderiv ℝ (f + g) a _
      rw [((hf.diff a).hasFDerivAt.add (hg.diff a).hasFDerivAt).fderiv, hp, hq]
      rfl
    · intro x
      simp only [add_mul, Finset.sum_add_distrib, hp', hq']
      ring
  | @mul d e f g hf hg ih jh =>
    obtain ⟨P, hP, hp, hp'⟩ := ih
    obtain ⟨Q, hQ, hq, hq'⟩ := jh
    refine ⟨fun j x => f x * Q j x + g a * P j x,
      fun j => (hf.mul (hQ j)).add (((hP j).const_mul _).mono (Nat.le_add_right _ _)), ?_, ?_⟩
    · intro j
      dsimp only
      change _ = fderiv ℝ (f * g) a _
      rw [((hf.diff a).hasFDerivAt.mul (hg.diff a).hasFDerivAt).fderiv, hp, hq]
      simp
    · intro x
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hp', hq']
      ring
  | mono _ h ih =>
    obtain ⟨P, hP, hp, hp'⟩ := ih
    exact ⟨P, fun j => (hP j).mono h, hp, hp'⟩

-- For a differentiable map, the derivative of a coordinate is that coordinate of the derivative:
-- Mathlib's `fderiv_apply`, evaluated at a vector.
theorem fderiv_coord {m : ℕ} {G : Vec n → Vec m} (hG : Differentiable ℝ G)
    (i : Fin m) (x v : Vec n) :
    fderiv ℝ (fun z => G z i) x v = fderiv ℝ G x v i := by
  have hd := (hasFDerivAt_apply i (G x) (𝕜 := ℝ)).comp x (hG x).hasFDerivAt
  exact congrArg (fun l : Vec n →L[ℝ] ℝ => l v) hd.fderiv

private theorem separator (hF : ∀ i, Cost ∅ d (fun x => F x i)) (a : SimpleZeros F) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ n * d ∧ eval a.val P ≠ 0 ∧
      ∀ b : SimpleZeros F, b ≠ a → eval b.val P = 0 := by
  choose Q hQ hQa hQx using fun i => (hF i).divided a
  let A : Vec n → Matrix (Fin n) (Fin n) ℝ := fun x => Matrix.of fun i j => Q i j x
  have hc : Cost ∅ (n * d) (fun x => (A x).det) := Cost.det (A := A) fun i j => hQ i j
  obtain ⟨P, hP, hp⟩ := hc.polynomial
  refine ⟨P, hP, ?_, ?_⟩
  · have hd : Differentiable ℝ F := differentiable_pi.2 fun i => (hF i).diff
    have hA : A a = LinearMap.toMatrix' (fderiv ℝ F a).toLinearMap := by
      ext i j
      exact (hQa i j).trans (fderiv_coord hd i a _)
    rw [hp, hA, LinearMap.det_toMatrix']
    exact a.property.2
  · intro b hba
    rw [hp, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨b.val - a.val, sub_ne_zero.mpr (fun h => hba (Subtype.ext h)), ?_⟩
    funext i
    change ∑ j, Q i j b * (b.val j - a.val j) = 0
    rw [hQx, b.property.1, a.property.1, sub_self]

private theorem bound_of_separators {S : Set (Vec n)}
    (h : ∀ a : S, ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ d ∧ eval a.val P ≠ 0 ∧
      ∀ b : S, b ≠ a → eval b.val P = 0) :
    S.encard ≤ Module.finrank ℝ (restrictDegree (Fin n) ℝ d) := by
  classical
  choose P hP hp hq using h
  let V := restrictDegree (Fin n) ℝ d
  let p : S → V := fun a => ⟨P a, restrictTotalDegree_le_restrictDegree _ _ _
    ((mem_restrictTotalDegree _ _ _).mpr (hP a))⟩
  have hi : LinearIndependent ℝ p := by
    refine linearIndependent_iff'.2 fun t c hc i hi => ?_
    let L : V →ₗ[ℝ] ℝ := (aeval i.val).toLinearMap.comp V.subtype
    have hev : ∀ j, L (p j) = eval i.val (P j) := by
      intro j
      change aeval i.val _ = _
      rw [aeval_eq_eval]
      rfl
    have h0 := congrArg L hc
    rw [map_sum, Finset.sum_eq_single_of_mem i hi, map_smul, hev, map_zero, smul_eq_mul] at h0
    · exact (mul_eq_zero.mp h0).resolve_right (hp i)
    · intro j _ hji
      rw [map_smul, hev, hq j i (Ne.symm hji), smul_zero]
  let : Finite S := hi.finite
  let := Fintype.ofFinite S
  rw [encard_eq_coe_toFinset_card, Set.toFinset_card]
  exact_mod_cast hi.fintype_card_le_finrank

-- The dimension of the bounded partial-degree space is at most the size of its exponent grid.
theorem degree_rank_le (n d : ℕ) :
    Module.finrank ℝ (restrictDegree (Fin n) ℝ d) ≤ (d + 1) ^ n := by
  classical
  let T := {v : Fin n →₀ ℕ | ∀ i, v i ≤ d}
  let j : T → Fin n → Fin (d + 1) := fun v i => ⟨v.val i, Nat.lt_succ_of_le (v.property i)⟩
  have hj : Function.Injective j := by
    intro v w hvw
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun hvw i))
  let : Fintype T := Fintype.ofInjective j hj
  change Module.finrank ℝ (restrictSupport ℝ T) ≤ _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ T)]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective j hj

private theorem polynomial_simple_bound (n d : ℕ) : SimpleBound (n := n) ∅ d ((n * d + 1) ^ n) := by
  intro F hF
  exact (bound_of_separators (separator hF)).trans (by exact_mod_cast degree_rank_le n (n * d))

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter Topology

section Parameters

variable {E : Type*} [TopologicalSpace E] [T2Space E] {S : Set E} {p : E → ℝ}

-- Local injectivity of a real parameter on a set.
private def LocalUniqueness (S : Set E) (p : E → ℝ) : Prop :=
  ∀ x ∈ S, ∃ U ∈ 𝓝 x, InjOn p (S ∩ U)

-- Two points on one continuous section of a parameter over an open interval.
private def ParameterArc (S : Set E) (p : E → ℝ) (x y : E) : Prop :=
  ∃ (I : Set ℝ) (u : ℝ → E), IsOpen I ∧ IsPreconnected I ∧ ContinuousOn u I ∧
    MapsTo u I S ∧ (∀ t ∈ I, p (u t) = t) ∧ p x ∈ I ∧ u (p x) = x ∧ p y ∈ I ∧ u (p y) = y

private theorem agree_on_interval (h : LocalUniqueness S p) {u v : ℝ → E} {I : Set ℝ}
    (hI : IsPreconnected I) (hu : ContinuousOn u I) (hv : ContinuousOn v I)
    (huS : MapsTo u I S) (hvS : MapsTo v I S) (he : ∀ t ∈ I, p (u t) = p (v t))
    {a : ℝ} (ha : a ∈ I) (h₀ : u a = v a) : EqOn u v I := by
  have loc : ∀ b ∈ I, ∀ᶠ c in 𝓝[I] b, (u b = v b ↔ u c = v c) := by
    intro b hb
    by_cases H : u b = v b
    · obtain ⟨U, hU, hinj⟩ := h _ (huS hb)
      have hV : U ∈ 𝓝 (v b) := H ▸ hU
      filter_upwards [self_mem_nhdsWithin, (hu b hb) hU, (hv b hb) hV] with c hc hc₁ hc₂
      exact iff_of_true H (hinj ⟨huS hc, hc₁⟩ ⟨hvS hc, hc₂⟩ (he c hc))
    · obtain ⟨U, V, hU, hV, hbU, hbV, hd⟩ := t2_separation H
      filter_upwards [(hu b hb) (hU.mem_nhds hbU), (hv b hb) (hV.mem_nhds hbV)] with c hc₁ hc₂
      exact iff_of_false H (fun e => Set.disjoint_left.mp hd hc₁ (e.symm ▸ (show v c ∈ V from hc₂)))
  intro b hb
  exact (hI.induction₂ (fun b c => u b = v b ↔ u c = v c) loc
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm) ha hb).mp h₀

-- Arcs with a common endpoint concatenate when the parameter is locally injective.
private theorem ParameterArc.trans {x y z : E} (hu : ParameterArc S p x y)
    (hv : ParameterArc S p y z) (h : LocalUniqueness S p) : ParameterArc S p x z := by
  classical
  obtain ⟨I, u, hI, hcI, hu, hsu, hpu, hx, hux, hy, huy⟩ := hu
  obtain ⟨J, v, hJ, hcJ, hv, hsv, hpv, hy', hvy, hz, hvz⟩ := hv
  have he : EqOn u v (I ∩ J) := agree_on_interval h
    (hcI.ordConnected.inter hcJ.ordConnected).isPreconnected
    (hu.mono inter_subset_left) (hv.mono inter_subset_right)
    (fun _ ht => hsu ht.1) (fun _ ht => hsv ht.2)
    (fun t ht => (hpu t ht.1).trans (hpv t ht.2).symm) ⟨hy, hy'⟩ (huy.trans hvy.symm)
  let w := I.piecewise u v
  have hwI : EqOn w u I := fun t ht => piecewise_eq_of_mem _ _ _ ht
  have hwJ : EqOn w v J := by
    intro t ht
    by_cases ht' : t ∈ I
    · exact (hwI ht').trans (he ⟨ht', ht⟩)
    · exact piecewise_eq_of_notMem _ _ _ ht'
  refine ⟨I ∪ J, w, hI.union hJ, IsPreconnected.union _ hy hy' hcI hcJ,
    (hu.congr hwI).union_of_isOpen (hv.congr hwJ) hI hJ, ?_, ?_, Or.inl hx, (hwI hx).trans hux,
    Or.inr hz, (hwJ hz).trans hvz⟩
  · rintro t (ht | ht)
    · rw [hwI ht]; exact hsu ht
    · rw [hwJ ht]; exact hsv ht
  · rintro t (ht | ht)
    · rw [hwI ht]; exact hpu _ ht
    · rw [hwJ ht]; exact hpv _ ht

private theorem injOn_of_local_parameter (h : LocalUniqueness S p)
    (hparam : ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, ParameterArc S p x y)
    {T : Set E} (hT : IsPreconnected T) (hTS : T ⊆ S) : InjOn p T := by
  intro x hx y hy he
  have ha := hT.induction₂ (ParameterArc S p)
    (fun z hz => (hparam z (hTS hz)).filter_mono (nhdsWithin_mono _ hTS))
    (fun _ _ _ _ _ _ hu hv => hu.trans hv h) (by
      rintro _ _ _ _ ⟨I, u, hI, hcI, hu, hsu, hpu, hx', hux, hy', huy⟩
      exact ⟨I, u, hI, hcI, hu, hsu, hpu, hy', huy, hx', hux⟩) hx hy
  obtain ⟨_, u, _, _, _, _, _, _, hux, _, huy⟩ := ha
  exact hux.symm.trans ((congrArg u he).trans huy)

end Parameters

noncomputable section

variable {n : ℕ}

-- The determinant is nonzero exactly when the kernel is trivial: a corollary of Mathlib's
-- `LinearMap.det_eq_zero_iff_ker_ne_bot`.
theorem det_ne_iff (L : Vec n →L[ℝ] Vec n) : L.det ≠ 0 ↔ ∀ v, L v = 0 → v = 0 := by
  change LinearMap.det L.toLinearMap ≠ 0 ↔ _
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']
  rfl

-- A continuously differentiable map restricts to a local chart at a point with invertible
-- derivative: a corollary of Mathlib's `HasStrictFDerivAt.toOpenPartialHomeomorph`.
theorem local_chart {G : Vec n → Vec n} (hG : ContDiff ℝ 1 G) {x : Vec n}
    (hx : (fderiv ℝ G x).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Vec n) (Vec n), (e : Vec n → Vec n) = G ∧ x ∈ e.source := by
  let L := fderiv ℝ G x
  have hk : L.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot'.mpr ((det_ne_iff L).mp hx)
  have hr : L.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk))
  let e := ContinuousLinearEquiv.ofBijective L hk hr
  have hd : HasFDerivAt G (e : Vec n →L[ℝ] Vec n) x :=
    (hG.differentiable one_ne_zero x).hasFDerivAt
  have hs := hG.contDiffAt.hasStrictFDerivAt hd one_ne_zero
  exact ⟨hs.toOpenPartialHomeomorph G, hs.toOpenPartialHomeomorph_coe,
    hs.mem_toOpenPartialHomeomorph_source⟩

-- An abbreviation of `Fin.cons` for real tuples.
abbrev prepend (t : ℝ) (x : Vec n) : Vec (n + 1) := Fin.cons t x

-- For continuous `p` and a continuously differentiable augmented map `(p, F)`, the parameter `p` is
-- injective on each preconnected part of the zero set of `F` in an open set where the augmented
-- derivative is invertible.
theorem injOn_regular_curve (p : Vec (n + 1) → ℝ) (F : Vec (n + 1) → Vec n)
    (hp : Continuous p) (hG : ContDiff ℝ 1 (fun x => prepend (p x) (F x)))
    {O T : Set (Vec (n + 1))} (hO : IsOpen O)
    (hreg : ∀ x ∈ O, (fderiv ℝ (fun x => prepend (p x) (F x)) x).det ≠ 0)
    (hT : IsPreconnected T) (hTS : T ⊆ {x | F x = 0} ∩ O) : InjOn p T := by
  let G := fun x => prepend (p x) (F x)
  let S := {x | F x = 0} ∩ O
  let l := fun t => prepend t (0 : Vec n)
  have hl : Continuous l := Continuous.finCons continuous_id continuous_const
  have hline : ∀ x ∈ S, G x = l (p x) := fun x hx => congrArg (prepend (p x)) hx.1
  have huniq : LocalUniqueness S p := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := local_chart hG (hreg x hx.2)
    refine ⟨e.source, e.open_source.mem_nhds hxe, ?_⟩
    intro y hy z hz hyz
    apply e.injOn hy.2 hz.2
    rw [he]
    exact (hline y hy.1).trans ((congrArg l hyz).trans (hline z hz.1).symm)
  refine injOn_of_local_parameter huniq ?_ hT hTS
  intro x hx
  obtain ⟨e, he, hxe⟩ := local_chart hG (hreg x hx.2)
  have he' : ∀ y ∈ S, e y = l (p y) := fun y hy => (congrFun he y).trans (hline y hy)
  have ht : l (p x) ∈ e.target := (he' _ hx) ▸ e.map_source hxe
  let u := fun t => e.symm (l t)
  have hu : u (p x) = x := by simp only [u, ← he' _ hx, e.left_inv hxe]
  have huc : ContinuousAt u (p x) := (e.continuousAt_symm ht).comp hl.continuousAt
  have hN : l ⁻¹' e.target ∩ u ⁻¹' O ∈ 𝓝 (p x) := inter_mem
    (hl.continuousAt (e.open_target.mem_nhds ht)) (huc (hO.mem_nhds (hu.symm ▸ hx.2)))
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
  have hpt : ∀ t ∈ Ioo a b, G (u t) = l t := fun t h =>
    (congrFun he (u t)).symm.trans (e.right_inv (hsub h).1)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hxe),
    mem_nhdsWithin_of_mem_nhds (hp.continuousAt (isOpen_Ioo.mem_nhds hab))] with y hy hys hyI
  refine ⟨Ioo a b, u, isOpen_Ioo, isPreconnected_Ioo,
    e.continuousOn_symm.comp hl.continuousOn (fun _ h => (hsub h).1), ?_, ?_, hab, hu,
    hyI, ?_⟩
  · intro t h
    refine ⟨?_, (hsub h).2⟩
    change F (u t) = 0
    funext i
    simpa only [G, l, Fin.cons_succ] using congrFun (hpt t h) i.succ
  · intro t h
    exact congrFun (hpt t h) 0
  · simp only [u, ← he' _ hy, e.left_inv hys]

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {n m N d : ℕ} {s : Finset (Fin n)} {f : Vec n → ℝ}

-- The derivative along a coordinate vector evaluates the corresponding partial derivative.
theorem expPoly_direction (P : MvPolynomial (Fin n ⊕ Fin n) ℝ) (x : Vec n) (i : Fin n) :
    fderiv ℝ (fun z => expPolyEval P z) x (Pi.single i 1) = expPolyEval (dX i P) x := by
  rw [(hasFDerivAt_expPolyEval P x).fderiv, Real.dotL_apply]
  simp

private theorem SimpleBound.count_distinct (h : SimpleBound s (max 1 (d + d)) N)
    (hf : Cost s d f) (p : Fin m → Vec n) (hp : ∀ i, f (p i) = 0)
    (hdis : ∀ i j, i ≠ j → p j ∉ connectedComponentIn {x | f x = 0} (p i)) : m ≤ N := by
  obtain ⟨P, hP⟩ := hf.exists_expPoly
  rw [show f = fun x => expPolyEval P x from funext hP] at hp hdis hf
  obtain ⟨G, -, ⟨ε, b, hG⟩, hcount⟩ := le_encard_nondeg P p hp hdis
  have hc : ∀ i, Cost s (max 1 (d + d)) (fun x => sysMap G x i) := by
    intro i
    have hD : Cost s d (fun x => expPolyEval (dX i P) x) := by
      simpa only [expPoly_direction] using hf.direction (Pi.single i 1)
    simp only [hG, expPolyEval_mul]
    exact (((Cost.proj i).const_mul ε).mono (le_max_left _ _) |>.add
      ((hf.mul hD).mono (le_max_right _ _))).sub_const (b i)
  exact_mod_cast hcount.trans (h _ hc)

-- Let `Cost s d f` hold and let the index type be nonempty. If no two of the zeros `u a` of `f`,
-- for `a` in `A`, lie in a common preconnected subset of the zero set, a simple-root bound `N` for
-- `s` and degree `max 1 (d + d)` bounds the number of elements of `A`.
theorem SimpleBound.charge {α : Type*} [Nonempty α] {A : Set α}
    (h : SimpleBound s (max 1 (d + d)) N)
    (hf : Cost s d f) (u : α → Vec n) (hu : ∀ a ∈ A, f (u a) = 0)
    (huniq : ∀ T ⊆ {x | f x = 0}, IsPreconnected T → ∀ a ∈ A, ∀ b ∈ A,
      u a ∈ T → u b ∈ T → a = b) : A.encard ≤ N := by
  by_contra! hlt
  have hle : (univ : Set (Fin (N + 1))).encard ≤ A.encard := by
    rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact Order.add_one_le_of_lt hlt
  obtain ⟨p, hp, hi⟩ := Set.Finite.exists_injOn_of_encard_le finite_univ hle
  have hmem : ∀ i, p i ∈ A := fun i => hp (mem_univ i)
  apply Nat.not_succ_le_self N
  apply h.count_distinct hf (u ∘ p) (fun i => hu _ (hmem i))
  intro i j hij hm
  exact hij (hi (mem_univ _) (mem_univ _) (huniq _ (connectedComponentIn_subset _ _)
    isPreconnected_connectedComponentIn _ (hmem i) _ (hmem j)
    (mem_connectedComponentIn (hu _ (hmem i))) hm))

-- The indices of the exponential variables after adjoining an initial coordinate.
def shift (s : Finset (Fin n)) := s.image Fin.succ

-- Shifting coordinate indices preserves cardinality (Mathlib's `Finset.card_image_of_injective`).
@[simp] theorem card_shift (s : Finset (Fin n)) : (shift s).card = s.card :=
  Finset.card_image_of_injective _ (Fin.succ_injective n)

-- An abbreviation of `Fin.tail` for real tuples.
abbrev drop (x : Vec (n + 1)) : Vec n := Fin.tail x

-- Ignoring a new initial coordinate preserves the degree bound with shifted indices.
theorem Cost.drop (hf : Cost s d f) : Cost (shift s) d (fun x => f (Internal.drop x)) := by
  induction hf with
  | const => exact .const _
  | proj i => exact .proj i.succ
  | @exp i hi => exact .exp (Finset.mem_image_of_mem Fin.succ hi)
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | mono _ h ih => exact ih.mono h

-- A sum of squares imposing the equations and a reciprocal constraint.
def slack (F : Vec n → Vec m) (D : Vec n → ℝ) (z : Vec (n + 1)) : ℝ :=
  (z 0 * D (drop z) - 1) ^ 2 + ∑ i, F (drop z) i ^ 2

-- The slack equation expresses the system and the reciprocal constraint.
theorem slack_eq_zero {F : Vec n → Vec m} {D : Vec n → ℝ} {z : Vec (n + 1)} :
    slack F D z = 0 ↔ F (drop z) = 0 ∧ z 0 * D (drop z) = 1 := by
  have hs : 0 ≤ ∑ i, F (drop z) i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · intro h
    unfold slack at h
    constructor
    · funext i
      have hi : F (drop z) i ^ 2 ≤ ∑ j, F (drop z) j ^ 2 :=
        Finset.single_le_sum (f := fun j => F (drop z) j ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      change F (drop z) i = 0
      nlinarith [sq_nonneg (z 0 * D (drop z) - 1)]
    · nlinarith
  · rintro ⟨h, h'⟩
    simp [slack, h, h']

-- The degree of the slack equation is bounded in terms of the input degrees.
theorem cost_slack {F : Vec n → Vec m} {D : Vec n → ℝ} {k : ℕ}
    (hF : ∀ i, Cost s d (fun z => F z i)) (hD : Cost s k D) :
    Cost (shift s) (2 * max (1 + k) d) (slack F D) := by
  unfold slack
  refine Cost.add ?_ ?_
  · exact ((((Cost.proj 0).mul hD.drop).sub_const 1).mono (le_max_left _ _)).pow 2
  · exact Cost.sum _ (F := fun i z => F (drop z) i ^ 2) fun i _ =>
      (((hF i).drop).mono (le_max_right _ _)).pow 2

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {n m d N : ℕ} {s : Finset (Fin n)}

-- The tuple extended by the exponential of its chosen coordinate.
def liftExp (i : Fin n) (x : Vec n) := prepend (Real.exp (x i)) x

-- On the graph of the exponential of one coordinate, a function of bounded degree is given by one
-- that uses an additional variable instead of that exponential.
private theorem Cost.remove {f : Vec n → ℝ} (hf : Cost s d f) (i : Fin n) :
    ∃ g : Vec (n + 1) → ℝ, Cost (shift (s.erase i)) d g ∧ ∀ x, g (liftExp i x) = f x := by
  induction hf with
  | const c => exact ⟨_, .const c, fun _ => rfl⟩
  | proj j => exact ⟨_, .proj j.succ, fun x => Fin.cons_succ _ _ _⟩
  | @exp j hj =>
    by_cases h : j = i
    · subst j; exact ⟨_, .proj 0, fun _ => rfl⟩
    · refine ⟨_, .exp (Finset.mem_image_of_mem Fin.succ (Finset.mem_erase.mpr ⟨h, hj⟩)), ?_⟩
      intro x; simp [liftExp]
  | add _ _ ih jh =>
    obtain ⟨g, hg, he⟩ := ih
    obtain ⟨g', hg', he'⟩ := jh
    exact ⟨_, hg.add hg', by simp [he, he']⟩
  | mul _ _ ih jh =>
    obtain ⟨g, hg, he⟩ := ih
    obtain ⟨g', hg', he'⟩ := jh
    exact ⟨_, hg.mul hg', by simp [he, he']⟩
  | mono _ h ih =>
    obtain ⟨g, hg, he⟩ := ih
    exact ⟨_, hg.mono h, he⟩

-- The derivative of a map with a differentiable first coordinate and a differentiable tail
-- (Mathlib's `HasFDerivAt.finCons`, evaluated at a vector).
theorem fderiv_prepend {p : Vec n → ℝ} {G : Vec n → Vec m} {x : Vec n}
    (hp : DifferentiableAt ℝ p x) (hG : DifferentiableAt ℝ G x) (v : Vec n) :
    fderiv ℝ (fun z => prepend (p z) (G z)) x v =
      prepend (fderiv ℝ p x v) (fderiv ℝ G x v) := by
  have hd := hp.hasFDerivAt.finCons (F' := fun _ : Fin (m + 1) => ℝ) hG.hasFDerivAt
  exact congrArg (fun L : Vec n →L[ℝ] Vec (m + 1) => L v) hd.fderiv

-- The exponential graph map is differentiable.
theorem diff_liftExp (i : Fin n) (x : Vec n) : DifferentiableAt ℝ (liftExp i) x :=
  ((hasFDerivAt_apply i x (𝕜 := ℝ)).exp.finCons (F' := fun _ : Fin (n + 1) => ℝ)
    (hasFDerivAt_id x)).differentiableAt

-- The derivative of the exponential graph map prepends the exponential derivative.
theorem fderiv_liftExp (i : Fin n) (x v : Vec n) :
    fderiv ℝ (liftExp i) x v = prepend (Real.exp (x i) * v i) v := by
  have hd := (hasFDerivAt_apply i x (𝕜 := ℝ)).exp.finCons (F' := fun _ : Fin (n + 1) => ℝ)
    (hasFDerivAt_id x)
  exact congrArg (fun L : Vec n →L[ℝ] Vec (n + 1) => L v) hd.fderiv

-- The ratio of the adjoined variable to the exponential of the chosen coordinate.
def level (i : Fin n) (z : Vec (n + 1)) := z 0 * Real.exp (-z i.succ)

-- The exponential graph lies at level one.
@[simp] theorem level_liftExp (i : Fin n) (x : Vec n) : level i (liftExp i x) = 1 := by
  simp [level, liftExp, Real.exp_neg, Real.exp_ne_zero]

-- The level function is continuously differentiable.
theorem level_smooth (i : Fin n) : ContDiff ℝ 1 (level i) := by unfold level; fun_prop

-- The derivative of the exponential level is a positive factor times a linear form.
theorem fderiv_level (i : Fin n) (z v : Vec (n + 1)) :
    fderiv ℝ (level i) z v = Real.exp (-z i.succ) * (v 0 - z 0 * v i.succ) := by
  unfold level
  erw [((hasFDerivAt_apply 0 z (𝕜 := ℝ)).fun_mul
    (hasFDerivAt_apply i.succ z (𝕜 := ℝ)).neg.exp).fderiv]
  simp; ring

variable (i : Fin n) {G : Vec (n + 1) → Vec n}

-- The system derivative augmented by the normalised level differential.
def augLinear (G : Vec (n + 1) → Vec n) (z : Vec (n + 1)) :
    Vec (n + 1) →L[ℝ] Vec (n + 1) :=
  ContinuousLinearMap.finCons (M := fun _ : Fin (n + 1) => ℝ)
    (ContinuousLinearMap.proj 0 - z 0 • ContinuousLinearMap.proj i.succ) (fderiv ℝ G z)

-- The augmented linear map prepends the normalised level differential.
theorem aug_apply (z v : Vec (n + 1)) :
    augLinear i G z v = prepend (v 0 - z 0 * v i.succ) (fderiv ℝ G z v) := rfl

-- The determinant of the augmented linear map.
def augDet (G : Vec (n + 1) → Vec n) (z : Vec (n + 1)) := (augLinear i G z).det

-- A nonzero augmented determinant is equivalent to a trivial common kernel.
theorem aug_ne (z : Vec (n + 1)) :
    augDet i G z ≠ 0 ↔ ∀ v : Vec (n + 1), v 0 = z 0 * v i.succ → fderiv ℝ G z v = 0 → v = 0 := by
  unfold augDet
  rw [det_ne_iff]
  simp only [aug_apply, funext_iff, Fin.forall_fin_succ, Fin.cons_zero, Pi.zero_apply,
    sub_eq_zero, Fin.cons_succ, and_imp]

-- The augmented determinant has a degree bound without an extra exponential variable.
theorem aug_cost {t : Finset (Fin (n + 1))} (hG : ∀ j, Cost t d (fun z => G z j)) :
    Cost t ((n + 1) * max 1 d) (augDet i G) := by
  let A := fun z => LinearMap.toMatrix' (augLinear i G z).toLinearMap
  have he : augDet i G = fun z => (A z).det := funext fun z =>
    (LinearMap.det_toMatrix' (augLinear i G z).toLinearMap).symm
  rw [he]
  apply Cost.det (A := A)
  have hd : Differentiable ℝ G := differentiable_pi.2 fun j => (hG j).diff
  intro j k
  let v : Vec (n + 1) := Pi.single k 1
  change Cost t _ (fun z => augLinear i G z v j)
  cases j using Fin.cases with
  | zero =>
    simp only [aug_apply, Fin.cons_zero]
    have hc := (Cost.proj (s := t) 0).const_mul (v i.succ)
    simpa only [mul_comm (v i.succ)] using
      ((Cost.constant (v 0)).sub hc).mono (le_max_left 1 d)
  | succ j =>
    simp only [aug_apply, Fin.cons_succ]
    simpa only [fderiv_coord hd] using ((hG j).direction v).mono (le_max_right 1 d)

-- For differentiable `G`, a nonzero augmented determinant makes the derivative of `(level i, G)`
-- invertible.
theorem aug_regular (hd : Differentiable ℝ G) (z : Vec (n + 1)) (hz : augDet i G z ≠ 0) :
    (fderiv ℝ (fun x => prepend (level i x) (G x)) z).det ≠ 0 := by
  refine (det_ne_iff _).mpr fun v hv => ?_
  rw [fderiv_prepend ((level_smooth i).differentiable one_ne_zero z) (hd z), fderiv_level] at hv
  have hh := congrFun hv 0
  simp only [Fin.cons_zero, Pi.zero_apply, mul_eq_zero, Real.exp_ne_zero, false_or,
    sub_eq_zero] at hh
  exact (aug_ne i z).mp hz v hh (by
    have he := congrArg drop hv
    simp only [Fin.tail_cons] at he
    exact he.trans (by funext j; rfl))

-- For differentiable `G`, a point where the derivative of `G ∘ liftExp i` is invertible lifts to a
-- point with nonzero augmented determinant.
theorem aug_lift (hd : Differentiable ℝ G) (x : Vec n)
    (hx : (fderiv ℝ (G ∘ liftExp i) x).det ≠ 0) : augDet i G (liftExp i x) ≠ 0 := by
  refine (aug_ne i _).mpr fun v hv hgv => ?_
  have he : fderiv ℝ (liftExp i) x (drop v) = v := by
    rw [fderiv_liftExp]
    change prepend (Real.exp (x i) * v i.succ) (drop v) = v
    change v 0 = Real.exp (x i) * v i.succ at hv
    rw [← hv]
    exact Fin.cons_self_tail v
  have h0 : drop v = 0 := by
    apply (det_ne_iff _).mp hx
    rw [((hd _).hasFDerivAt.comp x (diff_liftExp i x).hasFDerivAt).fderiv]
    change fderiv ℝ G _ (fderiv ℝ (liftExp i) x (drop v)) = 0
    rwa [he]
  rw [h0, map_zero] at he
  exact he.symm

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {n d r N : ℕ} {s : Finset (Fin n)}

-- Degree bound for the reciprocal constraint on a lifted system.
def liftDegree (n d : ℕ) := 2 * max (1 + (n + 1) * max 1 d) d

-- Degree bound for one reduction of the exponential rank.
def stepDegree (n d : ℕ) := max 1 (liftDegree n d + liftDegree n d)

-- The recursive root bound as a function of rank, dimension and degree.
def rootBound : ℕ → ℕ → ℕ → ℕ
  | 0, n, d => (n * d + 1) ^ n
  | r + 1, n, d => rootBound r (n + 2) (stepDegree n d)

private theorem simple_lift_bound {t : Finset (Fin (n + 1))} (i : Fin n)
    (h : SimpleBound (shift t) (stepDegree n d) N) {G : Vec (n + 1) → Vec n}
    (hG : ∀ j, Cost t d (fun z => G z j)) : (SimpleZeros (G ∘ liftExp i)).encard ≤ N := by
  let D := augDet i G
  let u := fun x => prepend (D (liftExp i x))⁻¹ (liftExp i x)
  have hd : Differentiable ℝ G := differentiable_pi.2 fun j => (hG j).diff
  have hD := aug_cost i hG
  have hc : Cost (shift t) (liftDegree n d) (slack G D) := cost_slack hG hD
  have hzero : ∀ x ∈ SimpleZeros (G ∘ liftExp i), slack G D (u x) = 0 := by
    intro x hx
    rw [slack_eq_zero]
    simp only [u, Fin.tail_cons, Fin.cons_zero]
    exact ⟨hx.1, inv_mul_cancel₀ (aug_lift i hd x hx.2)⟩
  refine h.charge hc u hzero ?_
  intro T hT hconn a _ b _ ha hb
  have hsub : drop '' T ⊆ {z | G z = 0} ∩ {z | D z ≠ 0} := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hz₁, hz₂⟩ := slack_eq_zero.mp (hT hz)
    exact ⟨hz₁, right_ne_zero_of_mul_eq_one hz₂⟩
  have openD : IsOpen {z | D z ≠ 0} := isOpen_ne_fun hD.diff.continuous continuous_const
  have hs : ContDiff ℝ 1 (fun z => prepend (level i z) (G z)) := by
    apply contDiff_pi.mpr
    intro j
    cases j using Fin.cases with
    | zero => exact level_smooth i
    | succ j => simp only [Fin.cons_succ]; exact (hG j).smooth
  have hinj := injOn_regular_curve (level i) G (level_smooth i).continuous hs openD
    (aug_regular i hd) (hconn.image drop continuous_id.finTail.continuousOn) hsub
  have hm : ∀ x, u x ∈ T → liftExp i x ∈ drop '' T :=
    fun x hx => ⟨u x, hx, Fin.tail_cons _ _⟩
  have he := hinj (hm a ha) (hm b hb) (by simp)
  simpa only [liftExp, Fin.tail_cons] using congrArg drop he

private theorem simple_step (i : Fin n)
    (h : SimpleBound (shift (shift (s.erase i))) (stepDegree n d) N) : SimpleBound s d N := by
  intro F hF
  choose g hg he using fun j => (hF j).remove i
  let G : Vec (n + 1) → Vec n := fun z j => g j z
  have hcomp : F = G ∘ liftExp i := funext fun x => funext fun j => (he j x).symm
  rw [hcomp]
  exact simple_lift_bound i h (G := G) hg

-- With exponentials at `r` coordinates, square systems of degree at most `d` have at most
-- `rootBound r n d` simple zeros.
theorem simple_bound (hr : s.card = r) (d : ℕ) : SimpleBound s d (rootBound r n d) := by
  induction r generalizing n d with
  | zero =>
    rw [Finset.card_eq_zero.mp hr]
    exact polynomial_simple_bound n d
  | succ r ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    apply simple_step i
    rw [rootBound]
    exact ih (by simp only [card_shift, Finset.card_erase_of_mem hi, hr, Nat.add_sub_cancel]) _

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal
