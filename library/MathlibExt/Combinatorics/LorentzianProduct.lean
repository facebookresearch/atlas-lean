/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LorentzianPolynomials
import MathlibExt.Algebra.MvPolynomial.PDerivAeval
import MathlibExt.Combinatorics.LorentzianDirectionalDerivative
import MathlibExt.Combinatorics.Matroid.LorentzianShared
import MathlibExt.Combinatorics.StableLorentzian

/-!
# Products of Lorentzian polynomials

The product of two Lorentzian forms in the same variables is Lorentzian of degree the sum
of their degrees.

## References

* [P. Brändén and J. Huh, *Lorentzian polynomials* (v8, proof of Corollary 2.32,
  p. 24)][brandenhuh2024lorentzian].
-/

public section

namespace MathlibExt.Combinatorics.LorentzianToolboxWanted

open Finsupp MvPolynomial UpperHalfPlane
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

private lemma mul_nn {n : ℕ} {p q : MvPolynomial (Fin n) ℝ} (hp : NN p) (hq : NN q) :
    NN (p * q) := by
  intro m
  rw [coeff_mul]
  exact Finset.sum_nonneg fun t _ => mul_nonneg (hp t.1) (hq t.2)

private lemma mul_support {n : ℕ} {p q : MvPolynomial (Fin n) ℝ} (hp : NN p) (hq : NN q)
    (m : Fin n →₀ ℕ) : m ∈ (p * q).support ↔ ∃ a ∈ p.support, ∃ b ∈ q.support, a + b = m := by
  have hn (t : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) := mul_nonneg (hp t.1) (hq t.2)
  simp only [MvPolynomial.mem_support_iff, coeff_mul, ne_eq,
    Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hn t), not_forall, exists_prop,
    Finset.mem_antidiagonal, mul_eq_zero, not_or, Prod.exists]
  grind

private lemma stable_mul {n : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (hp : IsStable p) (hq : IsStable q) : IsStable (p * q) := by
  rcases hp with rfl | hp
  · exact Or.inl (zero_mul _)
  rcases hq with rfl | hq
  · exact Or.inl (mul_zero _)
  exact Or.inr fun z => (map_mul _ _ _).trans_ne (mul_ne_zero (hp z) (hq z))

private lemma mem_M_of_L {n d : ℕ} (f : H n d) (hf : f ∈ L n d) : f ∈ M n d := by
  match d with
  | 0 | 1 | 2 => exact ⟨convex_support f hf.1 hf.2, hf.2⟩
  | _ + 3 => exact hf.1

private lemma rename_coeff_sum {n m : ℕ} (u : Fin n → Fin m) (p : MvPolynomial (Fin n) ℝ)
    (b : Fin m →₀ ℕ) : (rename u p).coeff b =
      ∑ a ∈ p.support with a.mapDomain u = b, p.coeff a := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
  simp [rename_monomial, coeff_monomial, Finset.sum_filter]

private lemma rename_nn {n m : ℕ} (u : Fin n → Fin m) {p : MvPolynomial (Fin n) ℝ}
    (hp : NN p) : NN (rename u p) := by
  intro b
  exact (rename_coeff_sum u p b).symm ▸ Finset.sum_nonneg (fun a _ => hp a)

private lemma rename_support {n m : ℕ} (u : Fin n → Fin m) {p : MvPolynomial (Fin n) ℝ}
    (hp : NN p) : ((rename u p).support : Set (Fin m →₀ ℕ)) = mapDomain u '' ↑p.support := by
  classical
  ext b
  simp only [Finset.mem_coe, MvPolynomial.mem_support_iff, rename_coeff_sum, ne_eq,
    Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hp a), Finset.mem_filter,
    not_forall, exists_prop, Set.mem_image]
  grind

private lemma fiber_surplus {n m : ℕ} (u : Fin n → Fin m) (a b : Fin n →₀ ℕ) (k : Fin m)
    (h : b.mapDomain u k < a.mapDomain u k) : ∃ i, u i = k ∧ b i < a i := by
  have sum_fiber (x : Fin n →₀ ℕ) : x.mapDomain u k = ∑ i, if u i = k then x i else 0 := by
    rw [mapDomain_apply, sum_fintype _ _ (fun _ => by simp)]
    simp [single_apply]
  rw [sum_fiber, sum_fiber] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt h
  by_cases he : u i = k
  · exact ⟨i, he, by simpa only [he, ↓reduceIte] using hi⟩
  · simp only [he, ↓reduceIte, lt_irrefl] at hi

private lemma exchange_decreases {n : ℕ} (a b : Fin n →₀ ℕ) {i j : Fin n}
    (hi : b i < a i) (hj : a j < b j) :
    (a - single i 1 + single j 1 - b).degree < (a - b).degree := by
  have hij : i ≠ j := by rintro rfl; omega
  simp only [degree_eq_sum, tsub_apply, Finsupp.add_apply, single_apply]
  apply Finset.sum_lt_sum
  · intro k _
    by_cases hik : i = k <;> by_cases hjk : j = k <;> subst_vars <;> simp_all
    omega
  · exact ⟨i, Finset.mem_univ _, by simp [Ne.symm hij]; omega⟩

-- Move the extra unit along exchanges in the original support until it reaches a
-- deficient fiber. Each exchange decreases the excess over the fixed target lift b.
private lemma exchange_fiber {n m : ℕ} (u : Fin n → Fin m) {J : Set (Fin n →₀ ℕ)}
    (hJ : IsMConvex J) (b : Fin n →₀ ℕ) (hb : b ∈ J) (r : Fin m →₀ ℕ)
    (a : Fin n →₀ ℕ) (ha : a ∈ J) (k : Fin m) (hk : a.mapDomain u = r + single k 1) :
    ∃ j, r j < b.mapDomain u j ∧ r + single j 1 ∈ mapDomain u '' J := by
  by_cases hd : r k < b.mapDomain u k
  · exact ⟨k, hd, a, ha, hk⟩
  obtain ⟨i, hi, hgt⟩ := fiber_surplus u a b k (by rw [hk]; simp; omega)
  obtain ⟨l, hl, hmem⟩ := hJ _ ha _ hb i hgt
  have hsub : (a - single i 1).mapDomain u = r := by
    apply add_right_cancel (b := single k 1)
    rw [← hi, ← mapDomain_single, ← mapDomain_add, tsub_add_cancel_of_le (single_le_iff.mpr
      (show 1 ≤ a i by omega)), hk, mapDomain_single, hi]
  exact exchange_fiber u hJ b hb r _ hmem (u l) (by rw [mapDomain_add, hsub, mapDomain_single])
termination_by (a - b).degree
decreasing_by exact exchange_decreases a b hgt hl

private lemma image_mconvex {n m : ℕ} (u : Fin n → Fin m) {J : Set (Fin n →₀ ℕ)}
    (hJ : IsMConvex J) : IsMConvex (mapDomain u '' J) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ i hi
  let r := a.mapDomain u - single i 1
  have hr : r + single i 1 = a.mapDomain u := tsub_add_cancel_of_le (single_le_iff.mpr (by omega))
  obtain ⟨j, hj, hmem⟩ := exchange_fiber u hJ b hb r a ha i hr.symm
  refine ⟨j, ?_, hmem⟩
  by_cases he : i = j
  · subst j
    simp only [r, tsub_apply, single_eq_same] at hj
    omega
  · simpa [r, single_eq_of_ne (Ne.symm he)] using hj

private abbrev diagonal (n : ℕ) : Fin (n + n) → Fin n := Fin.addCases id id

private lemma blocks_ne {n : ℕ} (i j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd n j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

private lemma diagonal_partial {n : ℕ} (p : MvPolynomial (Fin (n + n)) ℝ) (i : Fin n) :
    pderiv i (rename (diagonal n) p) =
      rename (diagonal n) (pderiv (Fin.castAdd n i) p + pderiv (Fin.natAdd n i) p) := by
  rw [rename_eq_aeval, pderiv_aeval, Fin.sum_univ_add, map_add]
  simp [diagonal, Function.comp_apply, pderiv_X, Pi.single_apply, mul_ite, -Fin.natAdd_eq_addNat]

private lemma stable_rename {n m : ℕ} (u : Fin n → Fin m) {p : MvPolynomial (Fin n) ℝ}
    (hp : IsStable p) : IsStable (rename u p) := by
  rcases hp with rfl | hp
  · exact Or.inl (map_zero _)
  · exact Or.inr fun z => (aeval_rename ..).trans_ne (hp (z ∘ u))

private lemma diagonal_mem {n d : ℕ} (p : H (n + n) d) (hp : p ∈ L (n + n) d)
    (q : H n d) (hq : q.1 = rename (diagonal n) p.1) : q ∈ L n d := by
  have hn : NN q.1 := hq.symm ▸ rename_nn _ (mem_M_of_L p hp).2
  match d with
  | 0 | 1 | 2 => exact ⟨hq.symm ▸ stable_rename _ hp.1, hn⟩
  | d + 3 =>
    refine ⟨⟨?_, hn⟩, ?_⟩
    · rw [hq, rename_support _ hp.1.2]
      exact image_mconvex _ hp.1.1
    · intro i
      let t : H (n + n) (d + 2) := ⟨pderiv (Fin.castAdd n i) p.1 + pderiv (Fin.natAdd n i) p.1,
        p.2.pderiv.add p.2.pderiv⟩
      have ht : t ∈ L (n + n) (d + 2) := by
        let a (k : Fin (n + n)) : ℝ := if diagonal n k = i then 1 else 0
        apply mem_L_directional_derivative a (fun k => by dsimp [a]; split <;> norm_num) p hp t
        rw [Fin.sum_univ_add]
        simp [a, diagonal, ite_smul, t, -Fin.natAdd_eq_addNat]
      apply diagonal_mem t ht
      change pderiv i q.1 = _
      rw [hq, diagonal_partial]

private noncomputable def joinExp {n : ℕ} (a b : Fin n →₀ ℕ) : Fin (n + n) →₀ ℕ :=
  a.mapDomain (Fin.castAdd n) + b.mapDomain (Fin.natAdd n)

private lemma join_left {n : ℕ} (a b : Fin n →₀ ℕ) (i : Fin n) :
    joinExp a b (Fin.castAdd n i) = a i := by
  rw [joinExp, Finsupp.add_apply, mapDomain_apply_of_injective (Fin.castAdd_injective ..),
    mapDomain_of_notMem_image_support, add_zero]
  rintro ⟨j, -, h⟩
  exact blocks_ne i j h.symm

private lemma join_right {n : ℕ} (a b : Fin n →₀ ℕ) (i : Fin n) :
    joinExp a b (Fin.natAdd n i) = b i := by
  rw [joinExp, Finsupp.add_apply, mapDomain_apply_of_injective (Fin.natAdd_injective ..),
    mapDomain_of_notMem_image_support, zero_add]
  rintro ⟨j, -, h⟩
  exact blocks_ne j i h

private lemma join_mconvex {n : ℕ} {A B : Set (Fin n →₀ ℕ)} (hA : IsMConvex A)
    (hB : IsMConvex B) : IsMConvex (Set.image2 joinExp A B) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨a', ha', b', hb', rfl⟩ i hi
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨j, hj, hj'⟩ := hA _ ha _ ha' i (by simpa only [join_left] using hi)
    refine ⟨Fin.castAdd n j, by simpa only [join_left] using hj, _, hj', _, hb, ?_⟩
    ext k
    cases k using Fin.addCases <;> simp only [join_left, join_right, Finsupp.add_apply,
      tsub_apply, single_apply, Fin.castAdd_inj, blocks_ne, ↓reduceIte, tsub_zero, add_zero]
  | right i =>
    obtain ⟨j, hj, hj'⟩ := hB _ hb _ hb' i (by simpa only [join_right] using hi)
    refine ⟨Fin.natAdd n j, by simpa only [join_right] using hj, _, ha, _, hj', ?_⟩
    ext k
    cases k using Fin.addCases <;> simp only [join_left, join_right, Finsupp.add_apply,
      tsub_apply, single_apply, Fin.natAdd_inj, Ne.symm (blocks_ne _ _), ↓reduceIte,
      tsub_zero, add_zero]

private noncomputable abbrev separate {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :=
  rename (Fin.castAdd n) p * rename (Fin.natAdd n) q

private lemma separate_mconvex {n : ℕ} {p q : MvPolynomial (Fin n) ℝ} (hp : NN p) (hq : NN q)
    (hA : IsMConvex (p.support : Set (Fin n →₀ ℕ)))
    (hB : IsMConvex (q.support : Set (Fin n →₀ ℕ))) :
    IsMConvex ((separate p q).support : Set (Fin (n + n) →₀ ℕ)) := by
  have hs : ((separate p q).support : Set (Fin (n + n) →₀ ℕ)) =
      Set.image2 (joinExp (n := n)) ↑p.support ↑q.support := by
    ext a
    simp only [Finset.mem_coe, separate, mul_support (rename_nn _ hp) (rename_nn _ hq),
      support_rename_of_injective (Fin.castAdd_injective ..),
      support_rename_of_injective (Fin.natAdd_injective ..), Finset.mem_image, Set.mem_image2,
      joinExp]
    grind
  rw [hs]
  exact join_mconvex hA hB

private lemma partial_off_block {n m : ℕ} (u : Fin n → Fin m) (p : MvPolynomial (Fin n) ℝ)
    {j : Fin m} (hj : ∀ i, u i ≠ j) : pderiv j (rename u p) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨i, -, hij⟩ := mem_vars_rename u p h
  exact hj i hij

private lemma separate_left {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    pderiv (Fin.castAdd n i) (separate p q) = separate (pderiv i p) q := by
  rw [separate, pderiv_mul, pderiv_rename (Fin.castAdd_injective ..),
    partial_off_block _ _ (fun j => Ne.symm (blocks_ne i j)), mul_zero, add_zero]

private lemma separate_right {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    pderiv (Fin.natAdd n i) (separate p q) = separate p (pderiv i q) := by
  rw [separate, pderiv_mul, pderiv_rename (Fin.natAdd_injective ..),
    partial_off_block _ _ (fun j => blocks_ne j i), zero_mul, zero_add]

private lemma partial_mem_L {n d : ℕ} (p : H n (d + 1)) (hp : p ∈ L n (d + 1)) (i : Fin n) :
    (⟨pderiv i p.1, p.2.pderiv⟩ : H n d) ∈ L n d := by
  let a (j : Fin n) : ℝ := if j = i then 1 else 0
  apply mem_L_directional_derivative a (fun j => by dsimp [a]; split <;> norm_num) p hp
  simp [a, ite_smul]

private lemma low_stable_of_L {n d : ℕ} (p : H n d) (hp : p ∈ L n d) (hd : d ≤ 2) :
    IsStable p.1 := by
  match d with
  | 0 | 1 | 2 => exact hp.1
  | _ + 3 => omega

private lemma zero_degree_partial {n : ℕ} (p : H n 0) (i : Fin n) : pderiv i p.1 = 0 := by
  rw [totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr p.2), pderiv_C]

private lemma separate_mem {n d e k : ℕ} (hk : d + e = k) (f : H n d) (hf : f ∈ L n d)
    (g : H n e) (hg : g ∈ L n e) (p : H (n + n) k) (hp : p.1 = separate f.1 g.1) :
    p ∈ L (n + n) k := by
  induction k using Nat.strong_induction_on generalizing d e with
  | ind k ih =>
    have hF := mem_M_of_L f hf
    have hG := mem_M_of_L g hg
    have hn : NN p.1 := hp.symm ▸ mul_nn (rename_nn _ hF.2) (rename_nn _ hG.2)
    match k with
    | 0 | 1 | 2 =>
      exact ⟨hp.symm ▸ stable_mul (stable_rename _ (low_stable_of_L f hf (by omega)))
        (stable_rename _ (low_stable_of_L g hg (by omega))), hn⟩
    | k + 3 =>
      refine ⟨⟨hp.symm ▸ separate_mconvex hF.2 hG.2 hF.1 hG.1, hn⟩, ?_⟩
      intro i
      cases i using Fin.addCases with
      | left i =>
        cases d with
        | zero =>
          apply zero_mem_L
          change pderiv _ p.1 = 0
          rw [hp, separate_left, zero_degree_partial]
          simp [separate]
        | succ d =>
          apply ih (k + 2) (by omega) (d := d) (e := e) (by omega) _ (partial_mem_L f hf i) g hg
          exact (congrArg (pderiv _) hp).trans (separate_left ..)
      | right i =>
        cases e with
        | zero =>
          apply zero_mem_L
          change pderiv _ p.1 = 0
          rw [hp, separate_right, zero_degree_partial]
          simp [separate]
        | succ e =>
          apply ih (k + 2) (by omega) (d := d) (e := e) (by omega) f hf _ (partial_mem_L g hg i)
          exact (congrArg (pderiv _) hp).trans (separate_right ..)

/-- **Products of Lorentzian polynomials** (Brändén and Huh, *Lorentzian polynomials*, Ann. of
Math. 192 (2020), proof of Corollary 2.32). If `f` lies in `L n d` and `g` lies in `L n e`,
then `f g` lies in `L n (d + e)`. -/
theorem mem_L_mul {n d e : ℕ} (f : H n d) (hf : f ∈ L n d) (g : H n e) (hg : g ∈ L n e)
    (h : H n (d + e)) (hh : h.1 = f.1 * g.1) : h ∈ L n (d + e) := by
  let p : H (n + n) (d + e) := ⟨separate f.1 g.1,
    f.2.rename_isHomogeneous.mul g.2.rename_isHomogeneous⟩
  apply diagonal_mem p (separate_mem rfl f hf g hg p rfl)
  have hl : diagonal n ∘ Fin.castAdd n = id := funext fun _ => by
    simp only [Function.comp_apply, diagonal, Fin.addCases_left]
  have hr : diagonal n ∘ Fin.natAdd n = id := funext fun _ => by
    simp only [Function.comp_apply, diagonal, Fin.addCases_right]
  simpa only [p, separate, map_mul, rename_rename, hl, hr, rename_id_apply] using hh

end MathlibExt.Combinatorics.LorentzianToolboxWanted
