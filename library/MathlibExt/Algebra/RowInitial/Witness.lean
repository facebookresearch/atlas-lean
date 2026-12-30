/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.RowInitial.LinearForms
public import MathlibExt.Algebra.RowInitial.Degree
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Separating a leading monomial from the minors

For each price, choose a linear functional killing all cheaper variables and making
active rows equal and inactive rows zero. Combine the functionals using monomials
of their respective prices, then compensate for the row offsets.
-/

open MvPolynomial Finset

namespace RowInitial

variable {K : Type*} [Field K]

variable {m n : ℕ}

local notation "V" => Fin m × Fin n
local notation "P" => MvPolynomial V K

variable (L : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) K))
  (o : MonomialOrder (Fin m × Fin n)) (M : Fin m × Fin n →₀ ℕ)

private noncomputable def price (u : Fin m → o.syn) (x : V) : o.syn :=
  o.toSyn (Finsupp.single x 1) + u x.1

private lemma form_add (i : Fin m) (b c : Fin n → K) :
    form L i (b + c) = form L i b + form L i c := by
  simp [form, add_smul, sum_add_distrib]

private lemma form_smul (i : Fin m) (a : K) (b : Fin n → K) :
    form L i (a • b) = a • form L i b := by
  simp [form, smul_sum, mul_smul]

private noncomputable def relations (S : Finset (Fin m)) (u : Fin m → o.syn) (d : o.syn) :
    Submodule K P where
  carrier := {q | ∃ b : Fin m → Fin n → K, ∑ i ∈ S, b i = 0 ∧ ∀ x : V, d ≤ price o u x →
    q.coeff (Finsupp.single x 1) = (form L x.1 (b x.1)).coeff (Finsupp.single x 1)}
  zero_mem' := ⟨0, by simp, by simp [form]⟩
  add_mem' := by
    rintro f g ⟨b, hb, hf⟩ ⟨c, hc, hg⟩
    refine ⟨b + c, by simp [sum_add_distrib, hb, hc], fun x hx => ?_⟩
    simp [form_add, hf x hx, hg x hx]
  smul_mem' := by
    rintro a f ⟨b, hb, hf⟩
    refine ⟨a • b, by simp [← smul_sum, hb], fun x hx => ?_⟩
    simp [form_smul, hf x hx]

variable {L o M} {u : Fin m → o.syn} {d : o.syn} {S : Finset (Fin m)}

private lemma not_relation (h : RowLinear L) (hs : S = active L o M)
    (hf : Feasible L o M S u) {x : V} (hx : x ∈ M.support) :
    X x ∉ relations L o S u (price o u x) := by
  rintro ⟨b, hb, he⟩
  have pivot (j : Fin m) (hj : form L j (b j) ≠ 0)
      (hle : price o u x ≤ wt L o j (b j) + u j) :
      x.1 = j ∧ o.degree (form L j (b j)) = Finsupp.single x 1 := by
    obtain ⟨k, hk⟩ := h.support (o.degree_mem_support hj)
    rw [wt, hk] at hle
    have hh := he (j, k) hle
    have hc := o.coeff_degree_ne_zero_iff.mpr hj
    rw [hk, ← hh] at hc
    simp only [coeff_X, Finsupp.single_left_inj one_ne_zero] at hc
    have heq : x = (j, k) := by by_contra hne; simp [hne] at hc
    exact ⟨congrArg Prod.fst heq, by rw [heq, hk]⟩
  have hc := he x le_rfl
  rw [coeff_X, ite_eq_left rfl] at hc
  have hm : Finsupp.single x 1 ∈ (form L x.1 (b x.1)).support :=
    mem_support_iff.mpr (hc.symm ▸ one_ne_zero)
  have hn : form L x.1 (b x.1) ≠ 0 := fun hz => by simp [hz] at hm
  have hd := (pivot x.1 hn (add_le_add (o.le_degree hm) le_rfl)).2
  have hh : Hits o M x.1 (form L x.1 (b x.1)) := ⟨x.2, hx, hd⟩
  have hi : x.1 ∈ S := hs.symm ▸ mem_active.mpr ⟨_, hh⟩
  obtain ⟨j, _, hne, hw, hu⟩ := hf b hb _ hi hh
  have hj : form L j (b j) ≠ 0 := fun hz => hw (by simp [wt, hz])
  rw [wt, hd] at hu
  exact hne (pivot j hj hu).1.symm

private lemma eval_form (h : RowLinear L) (f : Module.Dual K P)
    (hf : f ∈ (relations L o S u d).dualAnnihilator)
    (b : Fin m → Fin n → K) (hb : ∑ i ∈ S, b i = 0) :
    ∑ i, f (form L i (b i)) = 0 := by
  rw [← map_sum]
  apply (Submodule.mem_dualAnnihilator f).mp hf
  refine ⟨b, hb, fun x _ => ?_⟩
  rw [coeff_sum, sum_eq_single_of_mem x.1 (mem_univ _)]
  intro j _ hj
  by_contra hc
  obtain ⟨k, hk⟩ := h.support (mem_support_iff.mpr hc)
  exact hj (congrArg Prod.fst ((Finsupp.single_left_inj one_ne_zero).mp hk).symm)

private lemma eval_entry (h : RowLinear L) (f : Module.Dual K P)
    (hf : f ∈ (relations L o S u d).dualAnnihilator) (i r : Fin m) (hr : i ∈ S → r ∈ S)
    (j : Fin n) :
    f (L i j) = if i ∈ S then f (L r j) else 0 := by
  classical
  let v : Fin n → K := Pi.single j 1
  have he (t : Fin m) : f (form L t v) = f (L t j) := by
    simp [form, v, Pi.single_apply, ite_smul]
  have he' (t k : Fin m) : f (form L t (if t = k then v else 0)) =
      if t = k then f (L t j) else 0 := by
    split
    · exact he t
    · simp [form]
  split
  next hi =>
    have hb := eval_form h f hf (fun t =>
      (if t = i then v else 0) - (if t = r then v else 0)) (by simp [sum_sub_distrib, hi, hr hi])
    have sub (t : Fin m) (x y : Fin n → K) : form L t (x - y) = form L t x - form L t y := by
      simp [form, sub_smul, sum_sub_distrib]
    simpa [sub, map_sub, he', sum_sub_distrib, sub_eq_zero] using hb
  next hi =>
    have hb := eval_form h f hf (fun t => if t = i then v else 0) (by simp [hi])
    simpa [he'] using hb

variable (o) (D : Finset o.syn) (v : o.syn → Module.Dual K (MvPolynomial (Fin m × Fin n) K))

private noncomputable def series : P →ₗ[K] P where
  toFun q := ∑ t ∈ D, monomial (o.toSyn.symm t) (v t q)
  map_add' f g := by simp [sum_add_distrib]
  map_smul' a f := by
    simp only [map_smul, RingHom.id_apply, smul_sum, smul_eq_mul]
    simp only [smul_eq_C_mul, C_mul_monomial]

private noncomputable def shift (u : Fin m → o.syn) (i : Fin m) : P :=
  monomial (o.toSyn.symm (∑ j ∈ univ.erase i, u j)) 1

private noncomputable def imageVar (u : Fin m → o.syn) (x : V) : P :=
  shift o u x.1 * series o D v (X x)

private lemma image_entry (h : RowLinear L) (i : Fin m) (j : Fin n) :
    tagged (imageVar o D v u) (L i j) =
      Polynomial.C (shift o u i * series o D v (L i j)) * Polynomial.X := by
  rw [(L i j).as_sum, map_sum (tagged _), map_sum (series _ _ _), mul_sum,
    map_sum Polynomial.C, sum_mul]
  apply sum_congr rfl
  intro e he
  obtain ⟨k, rfl⟩ := h i j e he
  rw [← C_mul_X_eq_monomial, map_mul, tagged, eval₂Hom_C, eval₂Hom_X', RingHom.comp_apply,
    ← smul_eq_C_mul, map_smul, smul_eq_C_mul, imageVar]
  simp only [map_mul, mul_assoc]
  rw [mul_left_comm]

variable {o D v}

private lemma image_minor (h : RowLinear L)
    (hv : ∀ t, v t ∈ (relations L o S u t).dualAnnihilator)
    (i r : Fin m) (j k : Fin n) :
    tagged (imageVar o D v u) (L i j * L r k - L i k * L r j) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : Fin m, ∀ t : Fin m, t ∈ S → a ∈ S := by
    by_cases hs : S.Nonempty
    · obtain ⟨a, ha⟩ := hs
      exact ⟨a, fun _ _ => ha⟩
    · exact ⟨i, fun t ht => (hs ⟨t, ht⟩).elim⟩
  have he (t : Fin m) (z : Fin n) : series o D v (L t z) =
      if t ∈ S then series o D v (L a z) else 0 := by
    simp only [series, LinearMap.coe_mk, AddHom.coe_mk, eval_entry h _ (hv _) t a (ha t) z]
    by_cases ht : t ∈ S <;> simp [ht]
  rw [map_sub, map_mul, map_mul, image_entry _ _ _ h, image_entry _ _ _ h, image_entry _ _ _ h,
    image_entry _ _ _ h, he i j, he i k, he r j, he r k, sub_eq_zero]
  split_ifs <;> simp only [mul_zero, map_zero, zero_mul, map_mul]
  ac_rfl

private lemma series_le (hv : ∀ t, v t ∈ (relations L o S u t).dualAnnihilator) (x : V) :
    o.toSyn (o.degree (series o D v (X x))) ≤ price o u x := by
  classical
  change o.toSyn (o.degree (∑ t ∈ D, monomial (o.toSyn.symm t) (v t (X x)))) ≤ _
  apply o.degree_sum_le.trans
  apply Finset.sup_le
  intro t _
  by_cases ht : t ≤ price o u x
  · exact o.degree_monomial_le _ |>.trans (by rwa [AddEquiv.apply_symm_apply])
  have hz : v t (X x) = 0 := by
    apply (Submodule.mem_dualAnnihilator _).mp (hv t)
    refine ⟨0, by simp, fun y hy => ?_⟩
    have hne : x ≠ y := fun he => ht (he.symm ▸ hy)
    simp [coeff_X, Finsupp.single_left_inj one_ne_zero, hne, form]
  rw [hz, map_zero, o.degree_zero, map_zero, ← o.bot_eq_zero]
  exact bot_le

private lemma image_bounds (hv : ∀ t, v t ∈ (relations L o S u t).dualAnnihilator)
    (x : V) :
    let q := imageVar o D v u x
    let w := o.toSyn (Finsupp.single x 1) + ∑ i, u i
    o.toSyn (o.degree q) ≤ w ∧
      (price o u x ∈ D → v (price o u x) (X x) ≠ 0 → q ≠ 0 ∧ o.toSyn (o.degree q) = w) := by
  classical
  have hs : (shift (K := K) o u x.1) ≠ 0 := by simp [shift]
  have hw : o.toSyn (o.degree (shift (K := K) o u x.1)) + price o u x =
      o.toSyn (Finsupp.single x 1) + ∑ i, u i := by
    simp only [shift, o.degree_monomial, one_ne_zero, ↓reduceIte, AddEquiv.apply_symm_apply,
      price]
    rw [← add_sum_erase univ u (mem_univ x.1)]
    ac_rfl
  have hle := series_le (D := D) hv x
  refine ⟨o.toSyn_degree_mul_le.trans ((add_le_add le_rfl hle).trans hw.le), fun hx hn => ?_⟩
  have hc : (series o D v (X x)).coeff (o.toSyn.symm (price o u x)) ≠ 0 := by
    simp only [series, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum]
    rw [sum_eq_single_of_mem _ hx]
    · simpa [coeff_monomial] using hn
    · intro t _ ht
      simp [coeff_monomial, ht]
  have nz : series o D v (X x) ≠ 0 := fun h => hc (by simp [h])
  have he := o.le_degree (mem_support_iff.mpr hc)
  rw [AddEquiv.apply_symm_apply] at he
  refine ⟨mul_ne_zero hs nz, ?_⟩
  rw [imageVar, o.degree_mul hs nz, map_add, le_antisymm hle he, hw]

/-- Over an infinite field, let `L` be row-linear and `f` a nonzero polynomial. If offsets
are feasible on the active rows for the leading exponent of `f` in the monomial order `o`,
there is a tagged substitution that kills every two-minor of `L` but not `f`. -/
public theorem exists_substitution [Infinite K] (h : RowLinear L) {f : P} (hf : f ≠ 0)
    (hu : Feasible L o (o.degree f) (active L o (o.degree f)) u) :
    ∃ B : V → P, tagged B f ≠ 0 ∧ ∀ i r j k, tagged B (L i j * L r k - L i k * L r j) = 0 := by
  classical
  let M := o.degree f
  let S := active L o M
  let D := M.support.image (price o u)
  have hs (t : o.syn) : ∃ φ ∈ (relations L o S u t).dualAnnihilator,
      ∀ x ∈ M.support.filter (fun x => price o u x = t), φ (X x) ≠ 0 := by
    let s := M.support.filter (fun x => price o u x = t)
    have hx (x : s) : ∃ φ ∈ (relations L o S u t).dualAnnihilator, φ (X x.val) ≠ 0 := by
      obtain ⟨hm, ht⟩ := mem_filter.mp x.property
      have hn := not_relation h rfl hu hm
      rw [ht, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hn
      push Not at hn
      exact hn
    obtain ⟨φ, hφ, hne⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
      (relations L o S u t).dualAnnihilator (fun x : s => Module.Dual.eval K P (X x.val)) hx
    exact ⟨φ, hφ, fun x hxs => hne ⟨x, hxs⟩⟩
  choose v hv hn using hs
  refine ⟨imageVar o D v u, tagged_ne_zero o _ hf (∑ i, u i)
    (fun x => (image_bounds (D := D) hv x).1) ?_, image_minor h hv⟩
  intro x hx
  exact (image_bounds hv x).2 (mem_image_of_mem _ hx) (hn _ x (mem_filter.mpr ⟨hx, rfl⟩))

end RowInitial
