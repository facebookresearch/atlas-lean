/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LorentzianPolynomials
import MathlibExt.Combinatorics.LorentzianDirectionalDerivative
import MathlibExt.Combinatorics.LorentzianNonnegSubstitution
import MathlibExt.Combinatorics.Lorentzian.ClosureSubset
import MathlibExt.Combinatorics.Lorentzian.NuijHomotopy
import MathlibExt.Combinatorics.Matroid.LorentzianShared

/-!
# Products of Lorentzian polynomials

Proof of Corollary 2.32 of P. Brändén and J. Huh, *Lorentzian polynomials*, Ann. of Math. 192
(2020), 821–891 (`MathlibExt.Combinatorics.LorentzianToolboxWanted.mem_L_mul`).
For `f ∈ L n d` and `g ∈ L m e`, the external product `f(x) g(y)` in disjoint variables lies in
`L (n + m) (d + e)` by induction on `d + e`: stability holds in degree at most two, and in
higher degrees M-convexity of the product support and closure under partial derivatives yield the
step. Specializing `(x, y) ↦ (w, w)` via `mem_L_comp_nonneg` yields `f * g ∈ L n (d + e)`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Combinatorics.LorentzianToolboxWanted

open MvPolynomial Finsupp
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials
open MathlibExt.Combinatorics.Matroid.MConvex

section Helpers

private lemma coeff_nonneg_of_mem {n d : ℕ} {f : H n d} (hf : f ∈ L n d)
    (m : Fin n →₀ ℕ) : 0 ≤ f.1.coeff m := by
  match d with
  | 0 | 1 | 2 => exact hf.2 m
  | _ + 3 => exact hf.1.2 m

private lemma pderiv_mem_L_of_mem {n d : ℕ} {f : H n (d + 1)} (hf : f ∈ L n (d + 1))
    (i : Fin n) : ⟨pderiv i f.1, f.2.pderiv⟩ ∈ L n d := by
  let a : Fin n → ℝ := fun j => if j = i then 1 else 0
  refine mem_L_directional_derivative a (fun j => ?_) f hf _ ?_
  · dsimp only [a]
    split_ifs <;> norm_num
  · simp [a]

private lemma isMConvex_support_of_mem_L {n d : ℕ} {f : H n d} (hf : f ∈ L n d) :
    MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex
      (f.1.support : Set (Fin n →₀ ℕ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro _ _ _ _ i
    exact Fin.elim0 i
  · exact MathlibExt.Combinatorics.Lorentzian.isMConvex_support_of_isRayleigh f.isHomogeneous
      (MathlibExt.Combinatorics.Lorentzian.isRayleigh_of_mem_closure_strict
        (MathlibExt.Combinatorics.Lorentzian.mem_closure_strict_of_mem_L hn hf))

private lemma isHomogeneous_rename {ι κ : Type*} (f : ι → κ)
    {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) : (rename f p).IsHomogeneous d := by
  classical
  intro m hm
  have hsum : rename f p =
      ∑ c ∈ p.support, monomial (c.mapDomain f) (p.coeff c) := by
    conv_lhs => rw [p.as_sum, map_sum]
    simp [rename_monomial]
  rw [hsum, coeff_sum] at hm
  obtain ⟨c, hc, hmc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_monomial] at hmc
  split_ifs at hmc with heq
  · subst heq
    have hc' : c.degree = d := by
      simpa only [Pi.one_def, ← degree_eq_weight_one] using
        hp (MvPolynomial.mem_support_iff.mp hc)
    rw [Pi.one_def, ← degree_eq_weight_one]
    change (c.mapDomain f).sum (fun _ k => k) = d
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact hc'
  · exact absurd rfl hmc

private lemma fin_add_cases {n m : ℕ} (k : Fin (n + m)) :
    (∃ i : Fin n, k = Fin.castAdd m i) ∨ (∃ j : Fin m, k = Fin.natAdd n j) := by
  rcases lt_or_ge k.1 n with hk | hk
  · exact Or.inl ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨k.1 - n, by omega⟩, Fin.ext (by simp [Nat.add_sub_cancel' hk])⟩

private noncomputable def split₁ {n m : ℕ} (c : Fin (n + m) →₀ ℕ) : Fin n →₀ ℕ :=
  c.comapDomain (Fin.castAdd m) (Fin.castAdd_injective n m).injOn

private noncomputable def split₂ {n m : ℕ} (c : Fin (n + m) →₀ ℕ) : Fin m →₀ ℕ :=
  c.comapDomain (Fin.natAdd n) (Fin.natAdd_injective m n).injOn

@[simp]
private lemma split₁_apply {n m : ℕ} (c : Fin (n + m) →₀ ℕ) (i : Fin n) :
    split₁ c i = c (Fin.castAdd m i) :=
  rfl

@[simp]
private lemma split₂_apply {n m : ℕ} (c : Fin (n + m) →₀ ℕ) (j : Fin m) :
    split₂ c j = c (Fin.natAdd n j) :=
  rfl

private lemma mapDomain_castAdd_natAdd {n m : ℕ} (a : Fin n →₀ ℕ) (j : Fin m) :
    (a.mapDomain (Fin.castAdd m)) (Fin.natAdd n j) = 0 := by
  rw [Finsupp.mapDomain_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  dsimp only
  rw [single_eq_of_ne]
  intro h
  exact absurd (congrArg Fin.val h) (by simp; omega)

private lemma mapDomain_natAdd_castAdd {n m : ℕ} (b : Fin m →₀ ℕ) (i : Fin n) :
    (b.mapDomain (Fin.natAdd n)) (Fin.castAdd m i) = 0 := by
  rw [Finsupp.mapDomain_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  dsimp only
  rw [single_eq_of_ne]
  intro h
  exact absurd (congrArg Fin.val h) (by simp; omega)

private lemma map_split_eq {n m : ℕ} (c : Fin (n + m) →₀ ℕ) :
    (split₁ c).mapDomain (Fin.castAdd m) + (split₂ c).mapDomain (Fin.natAdd n) = c := by
  ext k
  rw [Finsupp.add_apply]
  rcases fin_add_cases k with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective n m), split₁_apply,
      mapDomain_natAdd_castAdd, add_zero]
  · rw [Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective m n), split₂_apply,
      mapDomain_castAdd_natAdd, zero_add]

private lemma map_add_eq_iff {n m : ℕ} (a : Fin n →₀ ℕ) (b : Fin m →₀ ℕ)
    (c : Fin (n + m) →₀ ℕ) :
    a.mapDomain (Fin.castAdd m) + b.mapDomain (Fin.natAdd n) = c ↔
      a = split₁ c ∧ b = split₂ c := by
  constructor
  · intro h
    constructor <;> ext idx
    · have hval := DFunLike.congr_fun h (Fin.castAdd m idx)
      simp only [Finsupp.add_apply,
        Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective n m),
        mapDomain_natAdd_castAdd, add_zero] at hval
      exact hval
    · have hval := DFunLike.congr_fun h (Fin.natAdd n idx)
      simp only [Finsupp.add_apply,
        Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective m n),
        mapDomain_castAdd_natAdd, zero_add] at hval
      exact hval
  · rintro ⟨rfl, rfl⟩
    exact map_split_eq c

private lemma coeff_tensor {n m : ℕ} (p : MvPolynomial (Fin n) ℝ) (q : MvPolynomial (Fin m) ℝ)
    (c : Fin (n + m) →₀ ℕ) :
    (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q).coeff c =
      p.coeff (split₁ c) * q.coeff (split₂ c) := by
  classical
  have hp : rename (Fin.castAdd m) p =
      ∑ a ∈ p.support, monomial (a.mapDomain (Fin.castAdd m)) (p.coeff a) := by
    conv_lhs => rw [p.as_sum, map_sum]
    simp [rename_monomial]
  have hq : rename (Fin.natAdd n) q =
      ∑ b ∈ q.support, monomial (b.mapDomain (Fin.natAdd n)) (q.coeff b) := by
    conv_lhs => rw [q.as_sum, map_sum]
    simp [rename_monomial]
  rw [hp, hq, Finset.sum_mul]
  simp only [Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial]
  by_cases hpc : split₁ c ∈ p.support
  · by_cases hqc : split₂ c ∈ q.support
    · rw [Finset.sum_eq_single (split₁ c)]
      · rw [Finset.sum_eq_single (split₂ c)]
        · simp [map_split_eq]
        · intro b _ hb
          simp [map_add_eq_iff, hb]
        · intro hb
          exact absurd hqc hb
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [map_add_eq_iff, ha]
      · intro ha
        exact absurd hpc ha
    · have h0 : q.coeff (split₂ c) = 0 := MvPolynomial.notMem_support_iff.mp hqc
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
      split_ifs with heq
      · rcases (map_add_eq_iff a b c).mp heq with ⟨-, rfl⟩
        exact absurd hb hqc
      · rfl
  · have h0 : p.coeff (split₁ c) = 0 := MvPolynomial.notMem_support_iff.mp hpc
    rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with heq
    · rcases (map_add_eq_iff a b c).mp heq with ⟨rfl, -⟩
      exact absurd ha hpc
    · rfl

private lemma pderiv_rename_of_injective {ι κ : Type*} (f : ι → κ) (hf : Function.Injective f)
    (p : MvPolynomial ι ℝ) (i : ι) :
    pderiv (f i) (rename f p) = rename f (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, rename_X, pderiv_mul, pderiv_X, Pi.single_apply, hp, hf.eq_iff]
    split_ifs <;> simp

private lemma pderiv_rename_eq_zero {ι κ : Type*} (f : ι → κ) {k : κ}
    (hk : k ∉ Set.range f)
    (p : MvPolynomial ι ℝ) :
    pderiv k (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    have hne : f j ≠ k := fun h => hk ⟨j, h⟩
    simp [map_mul, rename_X, pderiv_X, hne, hp]

private lemma pderiv_castAdd_tensor {n m : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin m) ℝ) (i : Fin n) :
    pderiv (Fin.castAdd m i)
        (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q) =
      rename (Fin.castAdd m) (pderiv i p) * rename (Fin.natAdd n) q := by
  have hdisj : Fin.castAdd m i ∉ Set.range (Fin.natAdd n) := by
    rintro ⟨j, hj⟩
    exact absurd (congrArg Fin.val hj) (by simp; omega)
  rw [pderiv_mul, pderiv_rename_of_injective _ (Fin.castAdd_injective n m),
    pderiv_rename_eq_zero _ hdisj, mul_zero, add_zero]

private lemma pderiv_natAdd_tensor {n m : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin m) ℝ) (j : Fin m) :
    pderiv (Fin.natAdd n j) (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q) =
      rename (Fin.castAdd m) p * rename (Fin.natAdd n) (pderiv j q) := by
  have hdisj : Fin.natAdd n j ∉ Set.range (Fin.castAdd m) := by
    rintro ⟨i, hi⟩
    exact absurd (congrArg Fin.val hi) (by simp; omega)
  rw [pderiv_mul, pderiv_rename_of_injective _ (Fin.natAdd_injective m n),
    pderiv_rename_eq_zero _ hdisj, zero_mul, zero_add]

private lemma isMConvex_tensor {n m : ℕ} {J₁ : Set (Fin n →₀ ℕ)}
    {J₂ : Set (Fin m →₀ ℕ)}
    (h₁ : MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex J₁)
    (h₂ : MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex J₂) :
    MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex
      {c : Fin (n + m) →₀ ℕ | split₁ c ∈ J₁ ∧ split₂ c ∈ J₂} := by
  intro α hα β hβ k hk
  rcases fin_add_cases k with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨i', hi', hmem⟩ := h₁ _ hα.1 _ hβ.1 i hk
    refine ⟨Fin.castAdd m i', hi', ?_, ?_⟩
    · have hsp :
          split₁ (α - single (Fin.castAdd m i) 1 + single (Fin.castAdd m i') 1) =
          split₁ α - single i 1 + single i' 1 := by
        ext t
        have h1 : (single (Fin.castAdd m i) 1) (Fin.castAdd m t) = single i 1 t := by
          simp [single_apply, (Fin.castAdd_injective n m).eq_iff]
        have h2 : (single (Fin.castAdd m i') 1) (Fin.castAdd m t) = single i' 1 t := by
          simp [single_apply, (Fin.castAdd_injective n m).eq_iff]
        simp [split₁_apply, h1, h2]
      rwa [hsp]
    · have hsp : split₂ (α - single (Fin.castAdd m i) 1 + single (Fin.castAdd m i') 1) =
          split₂ α := by
        ext t
        have h1 : (single (Fin.castAdd m i) 1) (Fin.natAdd n t) = 0 := by
          rw [single_eq_of_ne]
          intro h
          exact absurd (congrArg Fin.val h) (by simp; omega)
        have h2 : (single (Fin.castAdd m i') 1) (Fin.natAdd n t) = 0 := by
          rw [single_eq_of_ne]
          intro h
          exact absurd (congrArg Fin.val h) (by simp; omega)
        simp [split₂_apply, h1, h2]
      rw [hsp]
      exact hα.2
  · obtain ⟨j', hj', hmem⟩ := h₂ _ hα.2 _ hβ.2 j hk
    refine ⟨Fin.natAdd n j', hj', ?_, ?_⟩
    · have hsp : split₁ (α - single (Fin.natAdd n j) 1 + single (Fin.natAdd n j') 1) =
          split₁ α := by
        ext t
        have h1 : (single (Fin.natAdd n j) 1) (Fin.castAdd m t) = 0 := by
          rw [single_eq_of_ne]
          intro h
          exact absurd (congrArg Fin.val h) (by simp; omega)
        have h2 : (single (Fin.natAdd n j') 1) (Fin.castAdd m t) = 0 := by
          rw [single_eq_of_ne]
          intro h
          exact absurd (congrArg Fin.val h) (by simp; omega)
        simp [split₁_apply, h1, h2]
      rw [hsp]
      exact hα.1
    · have hsp : split₂ (α - single (Fin.natAdd n j) 1 + single (Fin.natAdd n j') 1) =
          split₂ α - single j 1 + single j' 1 := by
        ext t
        have h1 : (single (Fin.natAdd n j) 1) (Fin.natAdd n t) = single j 1 t := by
          simp [single_apply]
        have h2 : (single (Fin.natAdd n j') 1) (Fin.natAdd n t) = single j' 1 t := by
          simp [single_apply]
        simp [split₂_apply, h1, h2]
      rwa [hsp]

private lemma isStable_tensor {n m : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {q : MvPolynomial (Fin m) ℝ} (hp : IsStable p) (hq : IsStable q) :
    IsStable (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q) := by
  rcases hp with rfl | hp
  · exact Or.inl (by simp)
  rcases hq with rfl | hq
  · exact Or.inl (by simp)
  right
  intro z
  rw [map_mul, aeval_rename, aeval_rename]
  exact mul_ne_zero (hp (z ∘ Fin.castAdd m)) (hq (z ∘ Fin.natAdd n))

private lemma mem_L_tensor {n m : ℕ} :
    ∀ (k d e : ℕ), d + e = k → ∀ (f : H n d), f ∈ L n d →
      ∀ (g : H m e), g ∈ L m e →
      ∀ (fg : H (n + m) k),
        fg.1 =
          rename (Fin.castAdd m) f.1 * rename (Fin.natAdd n) g.1 →
        fg ∈ L (n + m) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro d e hde f hf g hg fg hfg
    have hcoeff : ∀ c, 0 ≤ fg.1.coeff c := by
      intro c
      rw [hfg, coeff_tensor]
      exact mul_nonneg (coeff_nonneg_of_mem hf _) (coeff_nonneg_of_mem hg _)
    match k with
    | 0 | 1 | 2 =>
      have hd2 : d ≤ 2 := by omega
      have he2 : e ≤ 2 := by omega
      have hsf : IsStable f.1 := by match d, hd2 with | 0, _ | 1, _ | 2, _ => exact hf.1
      have hsg : IsStable g.1 := by match e, he2 with | 0, _ | 1, _ | 2, _ => exact hg.1
      exact ⟨hfg ▸ isStable_tensor hsf hsg, hcoeff⟩
    | k' + 3 =>
      refine ⟨⟨?_, hcoeff⟩, fun idx => ?_⟩
      · have hsup : (fg.1.support : Set (Fin (n + m) →₀ ℕ)) =
            {c | split₁ c ∈ f.1.support ∧ split₂ c ∈ g.1.support} := by
          ext c
          simp only [MvPolynomial.mem_support_iff, hfg, coeff_tensor, ne_eq, mul_eq_zero,
            not_or, Set.mem_ofPred_eq, Finset.mem_coe]
        rw [hsup]
        exact isMConvex_tensor (isMConvex_support_of_mem_L hf) (isMConvex_support_of_mem_L hg)
      · rcases fin_add_cases idx with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · cases d with
          | zero =>
            refine zero_mem_L (n + m) (k' + 2) _ ?_
            change pderiv (Fin.castAdd m i) fg.1 = 0
            rw [hfg, pderiv_castAdd_tensor,
              totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 f.2),
              pderiv_C, map_zero, zero_mul]
          | succ d' =>
            exact ih (k' + 2) (by omega) d' e (by omega) ⟨pderiv i f.1, f.2.pderiv⟩
              (pderiv_mem_L_of_mem hf i) g hg ⟨pderiv (Fin.castAdd m i) fg.1, fg.2.pderiv⟩
              (by simpa [hfg] using pderiv_castAdd_tensor f.1 g.1 i)
        · cases e with
          | zero =>
            refine zero_mem_L (n + m) (k' + 2) _ ?_
            change pderiv (Fin.natAdd n j) fg.1 = 0
            rw [hfg, pderiv_natAdd_tensor,
              totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 g.2),
              pderiv_C, map_zero, mul_zero]
          | succ e' =>
            exact ih (k' + 2) (by omega) d e' (by omega) f hf ⟨pderiv j g.1, g.2.pderiv⟩
              (pderiv_mem_L_of_mem hg j) ⟨pderiv (Fin.natAdd n j) fg.1, fg.2.pderiv⟩
              (by simpa [hfg] using pderiv_natAdd_tensor f.1 g.1 j)

end Helpers

/-- **Products of Lorentzian polynomials** (Brändén and Huh, *Lorentzian polynomials*, Ann. of
Math. 192 (2020), proof of Corollary 2.32). If `f` lies in `L n d` and `g` lies in `L n e`,
then `f g` lies in `L n (d + e)`. -/
public theorem mem_L_mul {n d e : ℕ} (f : H n d) (hf : f ∈ L n d) (g : H n e) (hg : g ∈ L n e)
    (h : H n (d + e)) (hh : h.1 = f.1 * g.1) : h ∈ L n (d + e) := by
  let fg : H (n + n) (d + e) :=
    ⟨rename (Fin.castAdd n) f.1 * rename (Fin.natAdd n) g.1,
      (isHomogeneous_rename (Fin.castAdd n) f.2).mul
        (isHomogeneous_rename (Fin.natAdd n) g.2)⟩
  have hfg : fg ∈ L (n + n) (d + e) := mem_L_tensor (d + e) d e rfl f hf g hg fg rfl
  let A : Matrix (Fin (n + n)) (Fin n) ℝ :=
    Fin.addCases (fun i j => if i = j then 1 else 0) (fun i j => if i = j then 1 else 0)
  have hA : ∀ k j, 0 ≤ A k j := by
    intro k j
    rcases fin_add_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [A, Fin.addCases_left]
      split_ifs <;> norm_num
    · simp only [A, Fin.addCases_right]
      split_ifs <;> norm_num
  refine mem_L_comp_nonneg A hA fg hfg h ?_
  have hL : (fun i => ∑ j, A (Fin.castAdd n i) j • (X j : MvPolynomial (Fin n) ℝ)) = X := by
    funext i
    simp [A, Fin.addCases_left]
  have hR : (fun i => ∑ j, A (Fin.natAdd n i) j • (X j : MvPolynomial (Fin n) ℝ)) = X := by
    funext i
    dsimp only [A]
    rw [Fin.addCases_right]
    simp
  rw [hh]
  dsimp only [fg]
  rw [map_mul, aeval_rename, aeval_rename]
  change f.1 * g.1 =
    aeval (fun i => ∑ j, A (Fin.castAdd n i) j • (X j : MvPolynomial (Fin n) ℝ)) f.1 *
      aeval (fun i => ∑ j, A (Fin.natAdd n i) j • (X j : MvPolynomial (Fin n) ℝ)) g.1
  rw [hL, hR, aeval_X_left]
  rfl

end MathlibExt.Combinatorics.LorentzianToolboxWanted
