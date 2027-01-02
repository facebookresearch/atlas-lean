/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.Reducible

/-!
# Van der Waerden's conjecture: imprimitive Galois groups

For `n ≥ 3`, the number of `p ∈ exceptional n H` with imprimitive root action is `O(H ^ (n - 1))`.
This reduces the conjecture to primitive Galois groups.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter
open MathlibExt.NumberTheory.VanDerWaerdenConjectureWanted.vanDerWaerdenConjecture (E)
open MathlibExt.NumberTheory.LehmerConstant (intMahlerMeasure)

noncomputable section
/-- The algebraic closure of `ℚ` in `ℂ`. -/
abbrev K := ↥(algebraicClosure ℚ ℂ)
/-- The automorphisms of `K` over `ℚ`. -/
abbrev G := K ≃ₐ[ℚ] K
private abbrev emb : K →+* ℂ := algebraMap K ℂ
/-- `K` is an algebraic closure of `ℚ`. -/
local instance algClosureK : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
/-- `K` is algebraically closed. -/
local instance algClosedK : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
/-- `K` is normal over `ℚ`. -/
local instance normalK : Normal ℚ K := IsAlgClosure.normal ℚ K
/-- `K` is Galois over `ℚ`. -/
local instance galoisK : IsGalois ℚ K := ⟨⟩

open scoped Pointwise ComplexConjugate
open MulAction

private theorem integral_fixed {x : K} (hx : IsIntegral ℤ x) (h : ∀ σ : G, σ x = x) :
    ∃ a : ℤ, (a : K) = x := by
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr h
  let f : ℚ →ₐ[ℤ] K := IsScalarTower.toAlgHom ℤ ℚ K
  have hy : IsIntegral ℤ y := (isIntegral_algHom_iff f f.injective).mp hx
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy
  exact ⟨a, by simp⟩

private def cc : G := (Complex.conjAe.restrictScalars ℚ).restrictNormal K

private theorem emb_cc (x : K) : emb (cc x) = conj (emb x) :=
  AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) K x

private theorem norm_emb (x : K) : ‖emb x‖ = ‖x‖ := rfl

/-- The integer polynomial `p` seen with rational coefficients. -/
abbrev qpoly (p : ℤ[X]) := p.map (algebraMap ℤ ℚ)
/-- The roots of `p` in `K`. -/
abbrev R (p : ℤ[X]) := ↥((qpoly p).rootSet K)

/-- Every rational polynomial splits over `K`. -/
local instance splitK (p : ℚ[X]) : Fact ((p.map (algebraMap ℚ K)).Splits) :=
  ⟨IsAlgClosed.splits _⟩

/-- The image of the Galois group of `p` in the permutations of its roots in `K`. -/
abbrev imageGroup (p : ℤ[X]) : Subgroup (Equiv.Perm (R p)) :=
  (Gal.galActionHom (qpoly p) K).range

private theorem transitive {p : ℤ[X]} (hp : Irreducible (qpoly p)) :
    IsPretransitive (imageGroup p) (R p) := by
  constructor
  intro x y
  obtain ⟨g, hg⟩ := (Gal.galAction_isPretransitive _ K hp).exists_smul_eq x y
  exact ⟨⟨Gal.galActionHom _ _ g, g, rfl⟩, hg⟩

/-- A polynomial of `exceptional n H` has `n` roots in `K`. -/
theorem root_card {n H : ℕ} {p : ℤ[X]} (hp : p ∈ exceptional n H) :
    Fintype.card (R p) = n := by
  rw [card_rootSet_eq_natDegree hp.2.1.separable (IsAlgClosed.splits _),
    hp.1.1.natDegree_map]
  exact natDegree_eq_of_degree_eq_some hp.1.2.1

private theorem proper {n H : ℕ} {p : ℤ[X]} (hp : p ∈ exceptional n H) :
    imageGroup p ≠ ⊤ := by
  classical
  intro he
  have hbij := Equiv.ofBijective (Gal.galActionHom (qpoly p) K)
    ⟨Gal.galActionHom_injective _ _, MonoidHom.range_eq_top.mp he⟩
  have h := hp.2.2
  change Nat.card (qpoly p).Gal < n.factorial at h
  rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_perm, root_card hp] at h
  exact lt_irrefl _ h

private def imprimitive (p : ℤ[X]) : Prop :=
  ∃ B : Set (R p), IsBlock (imageGroup p) B ∧ ¬ IsTrivialBlock B

/-- No permutation of the roots of `p` coming from its Galois group is a transposition. -/
def noSwap (p : ℤ[X]) : Prop :=
  ∀ σ ∈ imageGroup p, ¬ σ.IsSwap

private theorem dichotomy {n H : ℕ} {p : ℤ[X]} (hp : p ∈ exceptional n H) :
    imprimitive p ∨ (IsPreprimitive (imageGroup p) (R p) ∧ noSwap p) := by
  classical
  by_cases h : imprimitive p
  · exact Or.inl h
  have := transitive hp.2.1
  have hprim : IsPreprimitive (imageGroup p) (R p) := by
    refine ⟨fun {B} hB ↦ ?_⟩
    exact of_not_not (fun hn ↦ h ⟨B, hB, hn⟩)
  exact Or.inr ⟨hprim, fun g hg hs ↦ proper hp
    (Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim g hs hg)⟩

private def family {a : ℕ} (b : ℕ) (p : ℤ[X]) (g : Fin a → K[X]) : Prop :=
  Injective g ∧ (∀ i, (g i).Monic) ∧ (∀ i, (g i).natDegree = b) ∧
  (∏ i, g i) = p.map (algebraMap ℤ K) ∧
  (∀ (σ : G) i, ∃ j, (g i).map σ.toRingEquiv.toRingHom = g j) ∧
  (∀ i j, ∃ σ : G, (g i).map σ.toRingEquiv.toRingHom = g j)

/-- The permutation of the roots of `p` induced by an automorphism `σ` of `K`. -/
abbrev restrictPerm (p : ℤ[X]) (σ : G) : imageGroup p :=
  ⟨Gal.galActionHom (qpoly p) K (Gal.restrict _ _ σ), _, rfl⟩

/-- Every permutation of the roots of `p` coming from its Galois group is induced by an automorphism
of `K`. -/
theorem restrictPerm_surj (p : ℤ[X]) : Surjective (restrictPerm p) := by
  rintro ⟨_, g, rfl⟩
  obtain ⟨σ, rfl⟩ := Gal.restrict_surjective (qpoly p) K g
  exact ⟨σ, rfl⟩

/-- `restrictPerm p σ` sends a root `x` of `p` to `σ x`. -/
theorem restrictPerm_val {p : ℤ[X]} (σ : G) (x : R p) :
    ((restrictPerm p σ • x : R p) : K) = σ (x : K) := Gal.galActionHom_restrict _ _ _ _

open scoped Classical in
private def factor {p : ℤ[X]} (s : Set (R p)) : K[X] :=
  ∏ x ∈ s.toFinset, (X - C (x : K))

private theorem factor_monic {p : ℤ[X]} (s : Set (R p)) : (factor s).Monic := by
  classical
  exact monic_prod_X_sub_C _ _

private theorem factor_degree {p : ℤ[X]} (s : Set (R p)) : (factor s).natDegree = s.ncard := by
  classical
  rw [factor, natDegree_finsetProd_X_sub_C_eq_card, Set.toFinset_card, ← Nat.card_eq_fintype_card]
  rfl

private theorem factor_eval {p : ℤ[X]} (s : Set (R p)) (x : R p) :
    (factor s).eval (x : K) = 0 ↔ x ∈ s := by
  classical
  simp [factor, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, Subtype.val_inj]

private theorem factor_injective {p : ℤ[X]} : Injective (factor (p := p)) := by
  intro s t he
  ext x
  rw [← factor_eval, ← factor_eval, he]

private theorem factor_map {p : ℤ[X]} (s : Set (R p)) (σ : G) :
    (factor s).map σ.toRingEquiv.toRingHom = factor (restrictPerm p σ • s) := by
  classical
  rw [factor, factor, Polynomial.map_prod]
  refine Finset.prod_equiv (MulAction.toPerm (restrictPerm p σ)) ?_ ?_
  · intro x
    simp only [Set.mem_toFinset, MulAction.toPerm_apply, Set.smul_mem_smul_set_iff]
  · intro x _
    rw [Polynomial.map_sub, map_X, map_C, MulAction.toPerm_apply, restrictPerm_val]
    rfl

private theorem family_of_imprimitive {n H : ℕ} {p : ℤ[X]} (hp : p ∈ exceptional n H)
    (hi : imprimitive p) : ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = n ∧
      ∃ g : Fin a → K[X], family b p g := by
  classical
  have := transitive hp.2.1
  obtain ⟨B, hB, hnt⟩ := hi
  have hb : 1 < B.ncard := by
    by_contra! h
    exact hnt (.inl (Set.ncard_le_one_iff_subsingleton.mp h))
  have hne : B.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty] at hb
    omega
  let O := orbit (imageGroup p) B
  have he : O.ncard * B.ncard = n := by
    rw [mul_comm, hB.ncard_block_mul_ncard_orbit_eq hne, Nat.card_eq_fintype_card, root_card hp]
  have ha : 1 < O.ncard := by
    have hb' : B.ncard < n := by
      have hlt := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr
        (show B ≠ Set.univ from fun h ↦ hnt (.inr h)))
      rwa [Set.ncard_univ, Nat.card_eq_fintype_card, root_card hp] at hlt
    by_contra! h
    have hh := Nat.mul_le_mul_right B.ncard h
    omega
  let e : Fin O.ncard ≃ ↥O := (Fintype.equivFinOfCardEq
    (show Fintype.card ↥O = O.ncard from (Nat.card_eq_fintype_card.symm))).symm
  let g (i : Fin O.ncard) := factor (e i).val
  have hm : ∀ i, (g i).Monic := fun _ ↦ factor_monic _
  have hd : ∀ i, (g i).natDegree = B.ncard := by
    intro i
    obtain ⟨s, hs⟩ := mem_orbit_iff.mp (e i).property
    rw [show g i = _ from rfl, factor_degree, ← hs, Set.ncard_smul_set]
  refine ⟨O.ncard, B.ncard, ha, hb, he, g, ?_, hm, hd, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext (factor_injective hij))
  · have hmp := monic_prod_of_monic Finset.univ g (fun i _ ↦ hm i)
    have hdp : (∏ i, g i).degree = ↑n := by
      rw [degree_eq_natDegree hmp.ne_zero, natDegree_prod_of_monic (h := fun i _ ↦ hm i)]
      simp [hd, he]
    refine Polynomial.eq_of_degree_le_of_eval_index_eq (Finset.univ : Finset (R p))
      (v := fun x : R p ↦ (x : K)) Subtype.val_injective.injOn ?_ ?_ ?_ ?_
    · rw [hdp, Finset.card_univ, root_card hp]
    · rw [hdp, hp.1.1.degree_map, hp.1.2.1]
    · rw [hmp.leadingCoeff, (hp.1.1.map _).leadingCoeff]
    · intro x _
      obtain ⟨y, hy⟩ := hne
      obtain ⟨s, hs⟩ := exists_smul_eq (imageGroup p) y x
      obtain ⟨i, hi⟩ := e.surjective ⟨s • B, mem_orbit_iff.mpr ⟨s, rfl⟩⟩
      have hx : x ∈ (e i).val := by rw [hi]; exact Set.mem_smul_set.mpr ⟨y, hy, hs⟩
      rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) ((factor_eval _ _).mpr hx)]
      have hr := (mem_rootSet.mp x.property).2
      rw [aeval_def, ← eval_map] at hr
      unfold qpoly at hr
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hr
      exact hr.symm
  · intro σ i
    obtain ⟨s, hs⟩ := mem_orbit_iff.mp (e i).property
    let t := restrictPerm p σ * s
    obtain ⟨j, hj⟩ := e.surjective ⟨t • B, mem_orbit_iff.mpr ⟨t, rfl⟩⟩
    refine ⟨j, ?_⟩
    unfold g
    rw [factor_map, ← hs, hj, ← mul_smul]
  · intro i j
    obtain ⟨s, hs⟩ := mem_orbit_iff.mp (e i).property
    obtain ⟨t, ht⟩ := mem_orbit_iff.mp (e j).property
    obtain ⟨σ, hσ⟩ := restrictPerm_surj p (t * s⁻¹)
    refine ⟨σ, ?_⟩
    unfold g
    rw [factor_map, hσ, ← hs, ← ht, ← mul_smul, inv_mul_cancel_right]

variable {a b n H : ℕ} {g : Fin a → K[X]} {p : ℤ[X]}

private def valAt (g : Fin a → K[X]) (t : ℕ) (i : Fin a) : K := (g i).eval (t : K)

private def width (a b : ℕ) := a * b + a * a * b + 1

private def good (g : Fin a → K[X]) (t : ℕ) :=
  Injective (valAt g t) ∧ ∀ i, ∀ x ∈ (g i).roots, 1 ≤ ‖(t : K) - x‖

private lemma separated (k l : ℕ) (x : K) (hk : ‖((2 * k : ℕ) : K) - x‖ < 1)
    (hl : ‖((2 * l : ℕ) : K) - x‖ < 1) : k = l := by
  have ht := norm_sub_le_norm_sub_add_norm_sub ((2 * k : ℕ) : K) x ((2 * l : ℕ) : K)
  rw [norm_sub_rev x _] at ht
  have hu : ‖((2 * k : ℕ) : K) - ((2 * l : ℕ) : K)‖ < 2 := by linarith
  rw [← norm_emb, map_sub, map_natCast, map_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_natCast (2 * l), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_lt] at hu
  push_cast at hu
  rcases lt_trichotomy k l with h | h | h
  · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
    linarith
  · exact h
  · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith

private lemma exists_good (hg : family b p g) : ∃ t < 2 * width a b, good g t := by
  classical
  let S := Finset.range (width a b)
  let N (x : K) := S.filter fun k ↦ ‖((2 * k : ℕ) : K) - x‖ < 1
  let A (i : Fin a) := (g i).roots.toFinset.biUnion N
  let B (ij : Fin a × Fin a) := S.filter fun k ↦ ij.1 ≠ ij.2 ∧
    valAt g (2 * k) ij.1 = valAt g (2 * k) ij.2
  have hA : ∀ i, (A i).card ≤ b := by
    intro i
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _x ∈ (g i).roots.toFinset, 1 := by
        refine Finset.sum_le_sum fun x _ ↦ Finset.card_le_one.mpr ?_
        intro k hk l hl
        exact separated k l x (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2
      _ ≤ b := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, ← hg.2.2.1 i]
        exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  have hB : ∀ ij, (B ij).card ≤ b := by
    rintro ⟨i, j⟩
    by_contra! h
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < (B (i, j)).card by omega)
    have hne := (Finset.mem_filter.mp hk).2.1
    apply hne
    apply hg.1
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (B (i, j))
      (v := fun k : ℕ ↦ ((2 * k : ℕ) : K)) ?_ ?_ ?_ ?_
    · intro k _ l _ he
      change ((2 * k : ℕ) : K) = ((2 * l : ℕ) : K) at he
      have he' : 2 * k = 2 * l := Nat.cast_injective (R := K) he
      omega
    · rw [degree_eq_natDegree (hg.2.1 i).ne_zero, hg.2.2.1]; exact_mod_cast h
    · rw [degree_eq_natDegree (hg.2.1 j).ne_zero, hg.2.2.1]; exact_mod_cast h
    · exact fun _ hl ↦ (Finset.mem_filter.mp hl).2.2
  let bad := Finset.univ.biUnion A ∪ Finset.univ.biUnion B
  have hbad : bad.card < S.card := by
    have h₁ := (Finset.card_biUnion_le (s := Finset.univ) (t := A)).trans
      (Finset.sum_le_sum (fun i _ ↦ hA i))
    have h₂ := (Finset.card_biUnion_le (s := Finset.univ) (t := B)).trans
      (Finset.sum_le_sum (fun i _ ↦ hB i))
    refine lt_of_le_of_lt ((Finset.card_union_le _ _).trans (Nat.add_le_add h₁ h₂)) ?_
    simp [S, width]
  obtain ⟨k, hk, hk'⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  have hk1 := Finset.mem_range.mp hk
  refine ⟨2 * k, by omega, ?_, ?_⟩
  · intro i j h
    by_contra he
    apply hk'
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hk, he, h⟩⟩)
  · intro i x hx
    by_contra! h
    apply hk'
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨x, Multiset.mem_toFinset.mpr hx, Finset.mem_filter.mpr ⟨hk, h⟩⟩⟩)

variable {t : ℕ}

private theorem eval_int (hp : p.Monic) (hg : family b p g) (s : ℕ) (i : Fin a) :
    IsIntegral ℤ (valAt g s i) := by
  have hd : g i ∣ p.map (algebraMap ℤ K) := by
    rw [← hg.2.2.2.1]
    exact Finset.dvd_prod_of_mem g (Finset.mem_univ _)
  rw [valAt, eval_eq_sum_range]
  refine IsIntegral.sum _ fun j _ ↦
    (isIntegral_coeff_of_dvd _ _ hp (hg.2.1 i) hd j).mul ((isIntegral_natCast s).pow j)

private theorem eval_move {i j : Fin a} {σ : G}
    (he : (g i).map σ.toRingEquiv.toRingHom = g j) (s : ℕ) :
    σ (valAt g s i) = valAt g s j := by
  unfold valAt
  rw [← he]
  simp

private theorem norm_eval (f : K[X]) (hf : f.Monic) (s : ℕ) :
    ‖f.eval (s : K)‖ = (f.roots.map (fun x ↦ ‖(s : K) - x‖)).prod := by
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hf]
  generalize f.roots = m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih => simp [norm_mul, ih]

private theorem eval_large (hg : family b p g) (ht : good g t) (i : Fin a) :
    1 ≤ ‖valAt g t i‖ := by
  rw [valAt, norm_eval _ (hg.2.1 i)]
  apply Multiset.one_le_prod
  intro a ha
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
  exact ht.2 i x hx

private lemma eval_ratio (hg : family b p g) (ht : good g t) (i : Fin a) {s : ℕ} (hs : s ≤ b) :
    ‖valAt g (t + s) i / valAt g t i‖ ≤ ((b : ℝ) + 1) ^ b := by
  have hpos : 0 < ‖valAt g t i‖ := lt_of_lt_of_le zero_lt_one (eval_large hg ht i)
  rw [norm_div, div_le_iff₀ hpos, valAt, valAt, norm_eval _ (hg.2.1 i), norm_eval _ (hg.2.1 i)]
  have hcard : (g i).roots.card = b :=
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (hg.2.2.1 i)
  have hc : ((g i).roots.map fun _ ↦ (b : ℝ) + 1).prod = (b + 1 : ℝ) ^ b := by
    rw [Multiset.map_const', Multiset.prod_replicate, hcard]
  rw [← hc, ← Multiset.prod_map_mul]
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _) ?_
  intro x hx
  have hs' : ‖(s : K)‖ ≤ (b : ℝ) := by
    rw [← norm_emb, map_natCast, Complex.norm_natCast]; exact_mod_cast hs
  have he : ((↑(t + s) : K) - x) = (s : K) + ((t : K) - x) := by push_cast; ring
  rw [he, add_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add (hs'.trans
    (le_mul_of_one_le_right (by positivity) (ht.2 i x hx))) le_rfl)

private lemma valAt_prod (hg : family b p g) (s : ℕ) :
    ∏ i, valAt g s i = ((p.eval (s : ℤ) : ℤ) : K) := by
  unfold valAt
  rw [← eval_prod, hg.2.2.2.1]
  simp

private def cap (a b n : ℕ) : ℝ := (n + 1 : ℝ) * (2 * width a b + 1 : ℝ) ^ n

private lemma valAt_bound (hH : 1 ≤ H) (hp : p ∈ box n H) (hg : family b p g)
    (ht : t < 2 * width a b) : ∏ i, ‖valAt g t i‖ ≤ cap a b n * H := by
  rw [← norm_prod, valAt_prod hg, ← norm_emb, map_intCast, Complex.norm_intCast,
    eval_eq_sum_range, natDegree_eq_of_degree_eq_some hp.2.1, Int.cast_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), |((p.coeff i * (t : ℤ) ^ i : ℤ) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), (H : ℝ) * (2 * width a b + 1 : ℝ) ^ n := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      have hc : |p.coeff i| ≤ (H : ℤ) := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with h|rfl
        · exact hp.2.2 i h
        · have hn := natDegree_eq_of_degree_eq_some hp.2.1
          rw [← hn, hp.1.coeff_natDegree, abs_one]; exact_mod_cast hH
      rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ t), ← Int.cast_abs]
      have htb : (t : ℝ) ≤ 2 * width a b + 1 := by
        exact_mod_cast (show t ≤ 2 * width a b + 1 by omega)
      refine mul_le_mul (by exact_mod_cast hc) ?_ (by positivity) (by positivity)
      exact (pow_le_pow_left₀ (by positivity) htb i).trans
        (pow_le_pow_right₀ (by simp) (by omega))
    _ = _ := by simp [cap]; ring

private lemma permute (hg : family b p g) (σ : G) : ∃ τ : Equiv.Perm (Fin a),
    ∀ i, (g i).map σ.toRingEquiv.toRingHom = g (τ i) := by
  choose f hf using hg.2.2.2.2.1 σ
  have hfi : Injective f := by
    intro i j h
    apply hg.1
    apply Polynomial.map_injective σ.toRingEquiv.toRingHom σ.injective
    rw [hf, hf, h]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi, rfl⟩), hf⟩

private def resolvent (v : Fin a → K) : K[X] := ∏ i, (X - C (v i))

private lemma resolvent_int (hp : p.Monic) (hg : family b p g) (t : ℕ) :
    ∃ q : ℤ[X], q.map (algebraMap ℤ K) = resolvent (valAt g t) := by
  let r := resolvent (valAt g t)
  change r ∈ lifts (algebraMap ℤ K)
  rw [lifts_iff_coeff_lifts]
  intro j
  have hi : IsIntegral ℤ (r.coeff j) := by
    apply isIntegral_coeff_prod
    intro i _ l
    rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> simp [eval_int hp hg t i, isIntegral_one, isIntegral_zero,
      IsIntegral.sub]
  have hf : ∀ σ : G, σ (r.coeff j) = r.coeff j := by
    intro σ
    obtain ⟨τ, hτ⟩ := permute hg σ
    have hr : r.map σ.toRingEquiv.toRingHom = r := by
      unfold r resolvent
      rw [Polynomial.map_prod]
      refine Fintype.prod_equiv τ _ _ fun i ↦ ?_
      rw [Polynomial.map_sub, map_X, map_C]
      exact congrArg (fun x : K ↦ X - C x) (eval_move (hτ i) t)
    have he := congrArg (fun f : K[X] ↦ f.coeff j) hr
    rw [coeff_map] at he
    exact he
  simpa using integral_fixed hi hf

private lemma M_resolvent (hg : family b p g) (ht : good g t) {q : ℤ[X]}
    (hq : q.map (algebraMap ℤ K) = resolvent (valAt g t)) :
    intMahlerMeasure q = ∏ i, ‖valAt g t i‖ := by
  have h := congrArg (Polynomial.map emb) hq
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, resolvent, Polynomial.map_prod] at h
  change (q.map (algebraMap ℤ ℂ)).mahlerMeasure = _
  rw [h]
  generalize (Finset.univ : Finset (Fin a)) = S
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hS ih =>
    rw [Finset.prod_insert hS, Finset.prod_insert hS, mahlerMeasure_mul, ih,
      Polynomial.map_sub, map_X, map_C, mahlerMeasure_X_sub_C, norm_emb,
      max_eq_right (eval_large hg ht i)]

private lemma resolvent_in_monics (hH : 1 ≤ H) (hp : p ∈ box n H) (hg : family b p g)
    (ht : good g t) (ht' : t < 2 * width a b) {q : ℤ[X]}
    (hq : q.map (algebraMap ℤ K) = resolvent (valAt g t)) :
    q ∈ monics a (cap a b n * H) := by
  have hm : q.Monic := monic_of_injective (algebraMap ℤ K).injective_int
    (hq.symm ▸ (show (resolvent (valAt g t)).Monic from monic_prod_X_sub_C _ _))
  refine ⟨hm, ?_, (M_resolvent hg ht hq).trans_le (valAt_bound hH hp hg ht')⟩
  rw [← hm.natDegree_map (algebraMap ℤ K), hq, resolvent,
    natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]

variable {p' : ℤ[X]} {g' : Fin a → K[X]}

private lemma move_together (hg : family b p g) (hg' : family b p' g')
    (ht : good g t) (hval : valAt g t = valAt g' t) (σ : G) :
    ∃ τ : Equiv.Perm (Fin a), (∀ i, (g i).map σ.toRingEquiv.toRingHom = g (τ i)) ∧
      ∀ i, (g' i).map σ.toRingEquiv.toRingHom = g' (τ i) := by
  obtain ⟨τ, hτ⟩ := permute hg σ
  obtain ⟨τ', hτ'⟩ := permute hg' σ
  refine ⟨τ, hτ, fun i ↦ ?_⟩
  rw [hτ' i]
  congr 1
  apply ht.1
  rw [← eval_move (hτ i) t, hval, eval_move (hτ' i) t]

private lemma prod_difference (hp : p.Monic) (hp' : p'.Monic)
    (hg : family b p g) (hg' : family b p' g') (ht : good g t)
    (hval : valAt g t = valAt g' t) (s : ℕ) (hne : valAt g s ≠ valAt g' s) :
    1 ≤ ∏ i, ‖valAt g s i - valAt g' s i‖ := by
  let d (i : Fin a) := valAt g s i - valAt g' s i
  have hi : IsIntegral ℤ (∏ i, d i) := IsIntegral.prod _ fun i _ ↦
    (eval_int hp hg s i).sub (eval_int hp' hg' s i)
  have hmove (σ : G) : ∃ τ : Equiv.Perm (Fin a), (∀ i, σ (d i) = d (τ i)) ∧
      ∀ i, (g i).map σ.toRingEquiv.toRingHom = g (τ i) := by
    obtain ⟨τ, h₁, h₂⟩ := move_together hg hg' ht hval σ
    refine ⟨τ, fun i ↦ ?_, h₁⟩
    unfold d
    rw [map_sub, eval_move (h₁ i), eval_move (h₂ i)]
  have hfix (σ : G) : σ (∏ i, d i) = ∏ i, d i := by
    obtain ⟨τ, hτ, _⟩ := hmove σ
    rw [map_prod]
    exact Fintype.prod_equiv τ _ _ hτ
  have hn : ∏ i, d i ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ hi
    apply hne
    funext j
    obtain ⟨σ, hσ⟩ := hg.2.2.2.2.2 i j
    obtain ⟨τ, hτ, he⟩ := hmove σ
    have h : τ i = j := hg.1 ((he i).symm.trans hσ)
    apply sub_eq_zero.mp
    change d j = 0
    rw [← h, ← hτ, hi, map_zero]
  obtain ⟨z, hz⟩ := integral_fixed hi hfix
  have hz' : z ≠ 0 := by intro h; apply hn; rw [← hz, h, Int.cast_zero]
  change 1 ≤ ∏ i, ‖d i‖
  rw [← norm_prod, ← hz, ← norm_emb, map_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hz'

private def scale (b : ℕ) : ℝ := 2 * (b + 1 : ℝ) ^ b

private def size (a b n H : ℕ) : ℝ := scale b ^ a * (cap a b n * H)

private def pt (b t s : ℕ) (g : Fin a → K[X]) (i : Fin a) : ℂ :=
  emb (valAt g (t + s) i / valAt g t i) / (scale b : ℂ)

private lemma small (hg : family b p g) (ht : good g t) {s : ℕ} (hs : s ≤ b) (i : Fin a) :
    ‖pt b t s g i‖ ≤ 1 / 2 := by
  rw [pt, norm_div, norm_emb, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < scale b by unfold scale; positivity),
    div_le_iff₀ (by unfold scale; positivity)]
  unfold scale
  linarith [eval_ratio hg ht i hs]

private lemma prod_dist (hH : 1 ≤ H) (hp : p ∈ box n H) (hp' : p'.Monic)
    (hg : family b p g) (hg' : family b p' g') (ht : good g t) (ht' : t < 2 * width a b)
    (hval : valAt g t = valAt g' t) (s : ℕ) (hne : valAt g (t + s) ≠ valAt g' (t + s)) :
    1 ≤ (∏ i, ‖pt b t s g i - pt b t s g' i‖) * size a b n H := by
  refine (prod_difference hp.1 hp' hg hg' ht hval _ hne).trans ?_
  calc
    _ = (∏ i, ‖pt b t s g i - pt b t s g' i‖) *
        ((∏ _i : Fin a, scale b) * ∏ i, ‖valAt g t i‖) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hd : 0 < ‖valAt g t i‖ := zero_lt_one.trans_le (eval_large hg ht i)
      have hsc : 0 < scale b := by unfold scale; positivity
      rw [pt, pt, ← hval, ← sub_div, ← map_sub, ← sub_div, norm_div, norm_emb,
        norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc]
      field_simp
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, size]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (valAt_bound hH hp hg ht') (by unfold scale; positivity))
        (by positivity)

private lemma conjugate_pt (hg : family b p g) (hg' : family b p' g') (ht : good g t)
    (hval : valAt g t = valAt g' t) (s : ℕ) (i : Fin a) :
    ∃ j, conj (pt b t s g i) = pt b t s g j ∧ conj (pt b t s g' i) = pt b t s g' j := by
  obtain ⟨τ, h₁, h₂⟩ := move_together hg hg' ht hval cc
  refine ⟨τ i, ?_, ?_⟩
  · rw [pt, map_div₀, ← emb_cc, map_div₀, eval_move (h₁ i), eval_move (h₁ i),
      Complex.conj_ofReal]; rfl
  · rw [pt, map_div₀, ← emb_cc, map_div₀, eval_move (h₂ i), eval_move (h₂ i),
      Complex.conj_ofReal]; rfl

/-- The integers from `0` to `⌊4 T⌋`. -/
def strip (T : ℝ) := Finset.Icc (0 : ℤ) ⌊4 * T⌋

/-- The integer `⌊2 T (x + 1)⌋`. -/
def slot (T x : ℝ) : ℤ := ⌊2 * T * (x + 1)⌋

/-- The disjoint union of `strip T` and `strip √T × strip √T`. -/
def cells (T : ℝ) := (strip T).disjSum (strip (Real.sqrt T) ×ˢ strip (Real.sqrt T))

open scoped Classical in
/-- The cell of `z`: `Sum.inl (slot T z.re)` when `z` is real, and `Sum.inr (slot √T z.re, slot √T
z.im)` otherwise. -/
def cell (T : ℝ) (z : ℂ) : ℤ ⊕ (ℤ × ℤ) :=
  if z.im = 0 then Sum.inl (slot T z.re)
  else Sum.inr (slot (Real.sqrt T) z.re, slot (Real.sqrt T) z.im)

private lemma strip_card {T : ℝ} (hT : 1 ≤ T) : ((strip T).card : ℝ) ≤ 5 * T := by
  have h : 0 ≤ ⌊4 * T⌋ := Int.floor_nonneg.mpr (by positivity)
  rw [strip, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (4 * T)]

/-- For `T ≥ 1`, `cells T` has at most `30 T` elements. -/
lemma cells_card {T : ℝ} (hT : 1 ≤ T) : ((cells T).card : ℝ) ≤ 30 * T := by
  have hs : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr hT
  rw [cells, Finset.card_disjSum, Finset.card_product, Nat.cast_add, Nat.cast_mul]
  refine (add_le_add (strip_card hT)
    (mul_self_le_mul_self (Nat.cast_nonneg _) (strip_card hs))).trans ?_
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ T)]

private lemma slot_mem {T x : ℝ} (hT : 0 ≤ T) (hx : |x| ≤ 1) : slot T x ∈ strip T := by
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  exact Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (mul_nonneg (by positivity) (by linarith)),
    Int.floor_mono (by nlinarith)⟩

/-- For `T ≥ 0`, every complex number of absolute value at most `1` has its cell in `cells T`. -/
lemma cell_mem {T : ℝ} {z : ℂ} (hT : 0 ≤ T) (hz : ‖z‖ ≤ 1) : cell T z ∈ cells T := by
  have hr := (Complex.abs_re_le_norm z).trans hz
  have hi := (Complex.abs_im_le_norm z).trans hz
  rw [cells, cell]
  split
  · simpa using slot_mem hT hr
  · simpa using And.intro (slot_mem (Real.sqrt_nonneg T) hr) (slot_mem (Real.sqrt_nonneg T) hi)

private lemma slot_close {T x y : ℝ} (hT : 0 ≤ T) (he : slot T x = slot T y) :
    |x - y| * T < 1 / 2 := by
  unfold slot at he
  have h₁ := Int.floor_le (2 * T * (x + 1))
  have h₂ := Int.lt_floor_add_one (2 * T * (x + 1))
  rw [he] at h₁ h₂
  rw [← abs_of_nonneg hT, ← abs_mul, abs_lt]
  constructor <;> linarith [Int.floor_le (2 * T * (y + 1)), Int.lt_floor_add_one (2 * T * (y + 1))]

private lemma cell_close {T : ℝ} {x y : ℂ} (hT : 0 ≤ T) (he : cell T x = cell T y) :
    ‖x - y‖ * T < 1 ∨ (x.im ≠ 0 ∧ ‖x - y‖ ^ 2 * T < 1) := by
  have h : ‖x - y‖ ≤ |x.re - y.re| + |x.im - y.im| := by
    simpa only [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (x - y)
  by_cases hx : x.im = 0 <;> by_cases hy : y.im = 0 <;>
    simp only [cell, hx, hy, ite_true, ite_false] at he
  · left
    rw [hx, hy, sub_zero, abs_zero, add_zero] at h
    exact (mul_le_mul_of_nonneg_right h hT).trans_lt
      ((slot_close hT (Sum.inl.inj he)).trans (by norm_num))
  · contradiction
  · contradiction
  · right
    refine ⟨hx, ?_⟩
    have hr := slot_close (Real.sqrt_nonneg T) (congrArg Prod.fst (Sum.inr.inj he))
    have hi := slot_close (Real.sqrt_nonneg T) (congrArg Prod.snd (Sum.inr.inj he))
    have hb := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg T)
    rw [add_mul] at hb
    have hlt : ‖x - y‖ * Real.sqrt T < 1 := by linarith
    have hsq := pow_lt_one₀ (by positivity : 0 ≤ ‖x - y‖ * Real.sqrt T) hlt (by decide : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt hT] at hsq

/-- If `T ≥ 0`, the entries of the finite complex vectors `x` and `y` have absolute value at most `1
/ 2`, the conjugates of `x i` and `y i` are the entries of `x` and `y` at one index, and `x i` and
`y i` have the same cell, then `(∏ j, |x j - y j|) T < 1`. -/
lemma packing {ι : Type} [Fintype ι] {T : ℝ} (hT : 0 ≤ T)
    (x y : ι → ℂ) (i : ι)
    (hx : ∀ j, ‖x j‖ ≤ 1 / 2) (hy : ∀ j, ‖y j‖ ≤ 1 / 2)
    (hc : ∃ j, conj (x i) = x j ∧ conj (y i) = y j)
    (he : cell T (x i) = cell T (y i)) :
    (∏ j, ‖x j - y j‖) * T < 1 := by
  classical
  let d := fun j ↦ ‖x j - y j‖
  have hd (S : Finset ι) : ∏ j ∈ S, d j ≤ 1 := by
    have h : ∏ j ∈ S, d j ≤ ∏ _ ∈ S, (1 : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
      exact (norm_sub_le _ _).trans (by linarith [hx j, hy j])
    simpa using h
  change (∏ j, d j) * T < 1
  rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
  rcases cell_close hT he with h | ⟨hne, h⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hd _)) hT).trans_lt h
  · obtain ⟨j, hj, hj'⟩ := hc
    have hji : j ≠ i := by
      intro heq
      apply hne
      exact Complex.conj_eq_iff_im.mp (heq ▸ hj)
    have hmem := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    have heq : d j = d i := by
      unfold d
      rw [← hj, ← hj', ← map_sub, Complex.norm_conj]
    rw [← Finset.mul_prod_erase _ d hmem, heq, ← mul_assoc, ← sq]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) (hd _)) hT).trans_lt h

private lemma size_ge (hH : 1 ≤ H) (a b n : ℕ) : 1 ≤ size a b n H := by
  unfold size scale cap
  repeat' first | apply one_le_mul_of_one_le_of_one_le | apply one_le_pow₀
  all_goals first | exact_mod_cast hH | norm_num

private abbrev Bin := ℤ ⊕ (ℤ × ℤ)

private def keys (a b n H : ℕ) : Finset (Fin (b - 1) → Bin) :=
  Fintype.piFinset fun _ ↦ cells (size a b n H)

private def key (n H b t : ℕ) (g : Fin a → K[X]) (i : Fin a) (s : Fin (b - 1)) : Bin :=
  cell (size a b n H) (pt b t (s.val + 1) g i)

private lemma key_mem (hH : 1 ≤ H) (hg : family b p g) (ht : good g t) (i : Fin a) :
    key n H b t g i ∈ keys a b n H := by
  refine Fintype.mem_piFinset.mpr fun s ↦ cell_mem (zero_le_one.trans (size_ge hH a b n)) ?_
  exact (small hg ht (show s.val + 1 ≤ b by omega) i).trans (by norm_num)

private lemma recover (hH : 1 ≤ H) (hp : p ∈ box n H) (hp' : p'.Monic)
    (hg : family b p g) (hg' : family b p' g') (ht : good g t) (htg' : good g' t)
    (ht' : t < 2 * width a b) (hval : valAt g t = valAt g' t)
    {i : Fin a} (hk : key n H b t g i = key n H b t g' i) : p = p' := by
  have hEq (s : ℕ) (hs : s < b) : valAt g (t + s) = valAt g' (t + s) := by
    cases s with
    | zero => exact hval
    | succ s =>
      by_contra hne
      exact (prod_dist hH hp hp' hg hg' ht ht' hval _ hne).not_gt
        (packing (zero_le_one.trans (size_ge hH a b n)) _ _ i
          (small hg ht hs.le) (small hg' htg' hs.le) (conjugate_pt hg hg' ht hval _ i)
          (congrFun hk (⟨s, by omega⟩ : Fin (b - 1))))
  have he : g = g' := by
    funext j
    refine Polynomial.eq_of_degree_le_of_eval_index_eq (Finset.range b)
      (v := fun s : ℕ ↦ ((t + s : ℕ) : K)) ?_ ?_ ?_ ?_ ?_
    · intro k _ l _ he
      exact Nat.add_left_cancel (Nat.cast_injective (R := K) he)
    · rw [degree_eq_natDegree (hg.2.1 j).ne_zero, hg.2.2.1, Finset.card_range]
    · rw [degree_eq_natDegree (hg.2.1 j).ne_zero, degree_eq_natDegree (hg'.2.1 j).ne_zero,
        hg.2.2.1, hg'.2.2.1]
    · rw [(hg.2.1 j).leadingCoeff, (hg'.2.1 j).leadingCoeff]
    · exact fun s hs ↦ congrFun (hEq s (Finset.mem_range.mp hs)) j
  apply Polynomial.map_injective (algebraMap ℤ K) (algebraMap ℤ K).injective_int
  rw [← hg.2.2.2.1, ← hg'.2.2.2.1, he]

open scoped Classical in
private def labels (a b n H : ℕ) : Finset (Fin a → K) :=
  (monics_finite a (cap a b n * H)).toFinset.biUnion fun q ↦
    Fintype.piFinset (fun _ ↦ (q.map (algebraMap ℤ K)).roots.toFinset)

private lemma labels_mem (hH : 1 ≤ H) (hp : p ∈ box n H) (hg : family b p g)
    (ht : good g t) (ht' : t < 2 * width a b) : valAt g t ∈ labels a b n H := by
  classical
  obtain ⟨q, hq⟩ := resolvent_int hp.1 hg t
  refine Finset.mem_biUnion.mpr ⟨q, (Set.Finite.mem_toFinset _).mpr
    (resolvent_in_monics hH hp hg ht ht' hq), Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
  rw [hq, Multiset.mem_toFinset, resolvent, mem_roots (monic_prod_X_sub_C _ _).ne_zero,
    IsRoot.def, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma labels_card (a b n H : ℕ) : ((labels a b n H).card : ℝ) ≤
    boxConstant a * (cap a b n * H) ^ a * (a : ℝ) ^ a := by
  classical
  let S := (monics_finite a (cap a b n * H)).toFinset
  have h : (labels a b n H).card ≤ S.card * a ^ a := by
    refine Finset.card_biUnion_le.trans ?_
    rw [show S.card * a ^ a = ∑ _ ∈ S, a ^ a by simp]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hm : q ∈ monics a (cap a b n * H) := (Set.Finite.mem_toFinset _).mp hq
    rw [Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (natDegree_map_le.trans hm.2.1))) _
  have hc : (S.card : ℝ) ≤ boxConstant a * (cap a b n * H) ^ a := by
    rw [show S.card = (monics a (cap a b n * H)).ncard from (Set.ncard_eq_toFinset_card _ _).symm]
    exact monics_card_nonneg _ (by unfold cap; positivity)
  exact (show ((labels a b n H).card : ℝ) ≤ (S.card : ℝ) * (a : ℝ) ^ a by
    exact_mod_cast h).trans (mul_le_mul_of_nonneg_right hc (by positivity))

private def composed (a b n H : ℕ) : Set ℤ[X] :=
  {p ∈ box n H | ∃ g : Fin a → K[X], family b p g}

private lemma composed_card (ha : 2 ≤ a) (hH : 1 ≤ H) (b n : ℕ) :
    (composed a b n H).ncard ≤ (2 * width a b) *
      ((labels a b n H).card * (keys a b n H).card) := by
  classical
  let i : Fin a := ⟨0, by omega⟩
  let S := composed a b n H
  have hex : ∀ x : S, ∃ g : Fin a → K[X], family b x.val g := fun x ↦ x.property.2
  choose f hf using hex
  choose u hu hgood using fun x : S ↦ exists_good (hf x)
  let code : S → Fin (2 * width a b) × ↥(labels a b n H) × ↥(keys a b n H) :=
    fun x ↦ (⟨u x, hu x⟩, ⟨valAt (f x) (u x), labels_mem hH x.property.1 (hf x) (hgood x) (hu x)⟩,
      ⟨key n H b (u x) (f x) i, key_mem hH (hf x) (hgood x) i⟩)
  have hinj : Injective code := by
    intro x y he
    have ht : u x = u y := congrArg (fun z ↦ z.1.val) he
    have hv : valAt (f x) (u x) = valAt (f y) (u y) := congrArg (fun z ↦ z.2.1.val) he
    have hk : key n H b (u x) (f x) i = key n H b (u y) (f y) i := congrArg (fun z ↦ z.2.2.val) he
    rw [← ht] at hv hk
    exact Subtype.ext (recover hH x.property.1 y.property.1.1 (hf x) (hf y)
      (hgood x) (ht.symm ▸ hgood y) (hu x) hv hk)
  simpa [S, Set.ncard, Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective code hinj

private def composedConstant (a b n : ℕ) : ℝ :=
  (2 * width a b : ℕ) * (boxConstant a * cap a b n ^ a * (a : ℝ) ^ a *
    (30 * (scale b ^ a * cap a b n)) ^ (b - 1))

private theorem composed_bound (ha : 2 ≤ a) (hH : 1 ≤ H) (b n : ℕ) :
    ((composed a b n H).ncard : ℝ) ≤ composedConstant a b n * (H : ℝ) ^ (a + (b - 1)) := by
  have hk : ((keys a b n H).card : ℝ) ≤ (30 * size a b n H) ^ (b - 1) := by
    rw [keys, Fintype.card_piFinset_const, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (cells_card (size_ge hH a b n)) _
  have hl := labels_card a b n H
  calc
    _ ≤ ((2 * width a b : ℕ) : ℝ) *
        (((labels a b n H).card : ℝ) * (keys a b n H).card) := by
      exact_mod_cast composed_card ha hH b n
    _ ≤ ((2 * width a b : ℕ) : ℝ) *
        ((boxConstant a * (cap a b n * H) ^ a * (a : ℝ) ^ a) * (30 * size a b n H) ^ (b - 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hl hk (Nat.cast_nonneg _)
        ((Nat.cast_nonneg _).trans hl)) (Nat.cast_nonneg _)
    _ = _ := by
      unfold composedConstant size
      rw [pow_add, mul_pow (cap a b n), show 30 * (scale b ^ a * (cap a b n * H)) =
        30 * (scale b ^ a * cap a b n) * H by ring, mul_pow (30 * _)]
      ring

private def pairs (n : ℕ) := ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
  (fun z ↦ 2 ≤ z.1 ∧ 2 ≤ z.2 ∧ z.1 * z.2 = n)

private def imps (n H : ℕ) : Set ℤ[X] := {p ∈ exceptional n H | imprimitive p}

private theorem imps_cover (n H : ℕ) : imps n H ⊆ ⋃ z ∈ pairs n, composed z.1 z.2 n H := by
  rintro p ⟨hp, hi⟩
  obtain ⟨a, b, ha, hb, hab, h⟩ := family_of_imprimitive hp hi
  have ha' : a ≤ n := by nlinarith
  have hb' : b ≤ n := by nlinarith
  exact Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩,
    ha, hb, hab⟩, hp.1, h⟩

private theorem imps_bound (n : ℕ) (hH : 1 ≤ H) :
    ((imps n H).ncard : ℝ) ≤ (∑ z ∈ pairs n, composedConstant z.1 z.2 n) * (H : ℝ) ^ (n - 1) := by
  have hf : (⋃ z ∈ pairs n, composed z.1 z.2 n H).Finite := by
    refine (box_finite n H).subset ?_
    intro p hp
    obtain ⟨z, _, hz⟩ := Set.mem_iUnion₂.mp hp
    exact hz.1
  have hu := (Set.ncard_le_ncard (imps_cover n H) hf).trans
    ((pairs n).set_ncard_biUnion_le (fun z ↦ composed z.1 z.2 n H))
  rw [Finset.sum_mul]
  refine (Nat.cast_le.mpr hu).trans ?_
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum ?_
  rintro ⟨a, b⟩ hz
  obtain ⟨ha, hb, hab⟩ := (Finset.mem_filter.mp hz).2
  change 2 ≤ a at ha
  change 2 ≤ b at hb
  change a * b = n at hab
  have hab' : a + b ≤ n := by nlinarith
  refine (composed_bound ha hH b n).trans ?_
  apply mul_le_mul_of_nonneg_left
  · exact pow_le_pow_right₀ (by exact_mod_cast hH) (by omega)
  · unfold composedConstant boxConstant cap scale
    positivity

private theorem imps_isBigO (n : ℕ) : (fun H ↦ ((imps n H).ncard : ℝ)) =O[atTop]
    (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨∑ z ∈ pairs n, composedConstant z.1 z.2 n, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with H hH
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact imps_bound n hH

/-- The polynomials of `exceptional n H` whose Galois group acts primitively on the roots and
contains no transposition. -/
def primitiveExceptions (n H : ℕ) : Set ℤ[X] :=
  {p ∈ exceptional n H | IsPreprimitive (imageGroup p) (R p) ∧ noSwap p}

/-- For `n ≥ 3`, if `primitiveExceptions n H` has `O(H ^ (n - 1))` elements, then `E n H` is `O(H ^
(n - 1))`. -/
theorem of_primitive_estimate (n : ℕ) (hn : 3 ≤ n)
    (hprim : (fun H ↦ ((primitiveExceptions n H).ncard : ℝ)) =O[atTop]
      (fun H ↦ (H ^ (n - 1) : ℝ))) :
    (fun H ↦ (E n H : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  apply of_irreducible_estimate n hn
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_iff.mp (imps_isBigO n)
  obtain ⟨B, hB⟩ := Asymptotics.isBigO_iff.mp hprim
  refine Asymptotics.isBigO_iff.mpr ⟨A + B, ?_⟩
  filter_upwards [hA, hB] with H ha hb
  have hf : (imps n H ∪ primitiveExceptions n H).Finite :=
    (box_finite n H).subset (Set.union_subset (fun _ h ↦ h.1.1) (fun _ h ↦ h.1.1))
  have hsub : exceptional n H ⊆ imps n H ∪ primitiveExceptions n H := by
    intro p hp
    exact (dichotomy hp).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩)
  have hu := (Set.ncard_le_ncard hsub hf).trans (Set.ncard_union_le _ _)
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)] at ha hb ⊢
  rw [add_mul]
  exact (show ((exceptional n H).ncard : ℝ) ≤ (imps n H).ncard + (primitiveExceptions n H).ncard
    by exact_mod_cast hu).trans (add_le_add ha hb)

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
