/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.Multiplicity

import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Multiplicity counts on full polynomials

`MetaMathlibExt.hFull`, `MetaMathlibExt.IsDegreeNondecreasing`, and
`MetaMathlibExt.HasNormalOrder` specify the full-polynomial normal-order problem.
`MetaMathlibExt.HasNormalOrder.nonnegative` records nonnegativity of a normal order.
`MetaMathlibExt.omegaMult_no_normalOrder_hFull` proves that multiplicity counts above `h`
have no normal order on `h`-full monic polynomials over a finite field, for `h ≥ 2`.

The proof bounds the number of full polynomials by products with exponents from `h` to `2h - 1`.
The `h`-th powers of squarefree monic polynomials give a positive proportion of exceptions
along degrees divisible by `h`.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 8.
-/

open Filter Polynomial UniqueFactorizationMonoid

namespace MetaMathlibExt

attribute [local instance] Classical.propDecidable

@[expose] public section

/--
**$h$-full polynomials.** Let $F$ be a field and $h \in \mathbb{N}$. The set $N_h$ of $h$-full
polynomials over $F$ consists of the monic polynomials $f$ such that $P^h$ divides $f$ for
every monic irreducible polynomial $P$ that divides $f$.

As in the source, theorem statements impose $h \ge 2$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Definitions.
-/
public def hFull (F : Type*) [Field F] (h : ℕ) : Set (Polynomial F) :=
  {f | f.Monic ∧ ∀ P ∈ monicIrreducible F, P ∣ f → P ^ h ∣ f}

/--
**Degree-nondecreasing functions.** Let $F$ be a field, $U$ a set of polynomials over $F$ and
$G$ a real-valued function on polynomials over $F$. Then $G$ is degree-nondecreasing on $U$
when for all $f_1, f_2 \in U$ with $\deg f_2 \le \deg f_1$ we have $G(f_2) \le G(f_1)$. Here
$\deg$ is the natural degree, with $\deg 0 = 0$.

In particular $G$ takes the same value on members of $U$ of equal degree. The natural degree is
adequate because $U$ will consist of monic, hence nonzero, polynomials.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 3 (definition preceding the requested normal-order results).
-/
public def IsDegreeNondecreasing (F : Type*) [Field F] (U : Set (Polynomial F))
    (G : Polynomial F → ℝ) : Prop :=
  ∀ ⦃f₁ f₂ : Polynomial F⦄, f₁ ∈ U → f₂ ∈ U → f₂.natDegree ≤ f₁.natDegree →
    G f₂ ≤ G f₁

/--
**Normal order on a set of polynomials.** Let $F$ be a finite field, let $U$ be a set of
polynomials over $F$, and let $g, G$ be real-valued functions on polynomials over $F$. For
$n \in \mathbb{N}$ let $M_n$ be the set of monic polynomials of degree $n$ over $F$. Then $g$
has normal order $G$ on $U$ when $g$ and $G$ are nonnegative on $U$, $G$ is
degree-nondecreasing on $U$ (for $f_1, f_2 \in U$, $\deg f_2 \le \deg f_1$ implies
$G(f_2) \le G(f_1)$, with $\deg$ the natural degree), and for every real $\varepsilon > 0$ the
number of $f \in U \cap M_n$ for which $(1 - \varepsilon)G(f) < g(f) < (1 + \varepsilon)G(f)$
fails is $o(|U \cap M_n|)$ as $n \to \infty$.

The paper takes $g, G : U \to \mathbb{R}_{\ge 0}$; here both are total real-valued functions,
with nonnegativity imposed on $U$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 3 (definition preceding the requested normal-order results).
-/
public noncomputable def HasNormalOrder (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (U : Set (Polynomial F)) (g G : Polynomial F → ℝ) : Prop := by
  classical
  exact
    (∀ f ∈ U, 0 ≤ g f) ∧ (∀ f ∈ U, 0 ≤ G f) ∧ IsDegreeNondecreasing F U G ∧
      ∀ ε : ℝ, 0 < ε →
        Asymptotics.IsLittleO atTop
          (fun n : ℕ =>
            (((fixedDegreeMonic F n).filter fun f =>
              f ∈ U ∧ ¬((1 - ε) * G f < g f ∧ g f < (1 + ε) * G f)).card : ℝ))
          (fun n : ℕ => (((fixedDegreeMonic F n).filter fun f => f ∈ U).card : ℝ))

/--
**Normal orders are nonnegative.** Let $F$ be a finite field, $U$ a set of polynomials over $F$,
and $g, G$ real-valued functions on polynomials over $F$. If $g$ has normal order $G$ on $U$, then
$G(f) \ge 0$ for every $f \in U$.

This is the second defining clause of a normal order.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 3 (definition preceding the requested normal-order results).
-/
public theorem HasNormalOrder.nonnegative (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (U : Set (Polynomial F)) (g G : Polynomial F → ℝ)
    (horder : HasNormalOrder F U g G) (f : Polynomial F) (hf : f ∈ U) :
    0 ≤ G f := by
  exact horder.2.1 f hf

private noncomputable def powerProducts (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    List ℕ → ℕ → Finset F[X]
  | [], n => if n = 0 then {1} else ∅
  | j :: js, n => (Finset.range (n + 1)).biUnion fun d =>
      if j * d ≤ n then
        ((fixedDegreeMonic F d).product (powerProducts F js (n - j * d))).image
          (fun ab => ab.1 ^ j * ab.2)
      else ∅

private theorem mem_powerProducts_cons {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {j n : ℕ} {js : List ℕ} {f : F[X]} :
    f ∈ powerProducts F (j :: js) n ↔
      ∃ d ≤ n, j * d ≤ n ∧ ∃ a ∈ fixedDegreeMonic F d,
        ∃ b ∈ powerProducts F js (n - j * d), a ^ j * b = f := by
  classical
  simp only [powerProducts, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨d, hd, hf⟩
    split_ifs at hf with hj
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hf
      exact ⟨d, hd, hj, a, (Finset.mem_product.mp hab).1,
        b, (Finset.mem_product.mp hab).2, rfl⟩
    · simp at hf
  · rintro ⟨d, hd, hj, a, ha, b, hb, rfl⟩
    refine ⟨d, hd, ?_⟩
    rw [ite_eq_left hj]
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

private theorem powerProducts_spec {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {js : List ℕ} {n : ℕ} {f : F[X]} (hf : f ∈ powerProducts F js n) :
    f.Monic ∧ f.natDegree = n := by
  induction js generalizing n f with
  | nil =>
    simp only [powerProducts] at hf
    split_ifs at hf with hn
    · subst n
      simp only [Finset.mem_singleton] at hf
      subst f
      exact ⟨monic_one, natDegree_one⟩
    · simp at hf
  | cons j js ih =>
    obtain ⟨d, _, hd, a, ha, b, hb, rfl⟩ := mem_powerProducts_cons.mp hf
    obtain ⟨hma, hda⟩ := mem_fixedDegreeMonic.mp ha
    obtain ⟨hmb, hdb⟩ := ih hb
    exact ⟨(hma.pow j).mul hmb, by
      rw [(hma.pow j).natDegree_mul hmb, natDegree_pow, hda, hdb]
      omega⟩

private theorem one_mem_powerProducts {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (js : List ℕ) : (1 : F[X]) ∈ powerProducts F js 0 := by
  induction js with
  | nil => simp [powerProducts]
  | cons j js ih =>
    exact mem_powerProducts_cons.mpr ⟨0, le_rfl, by simp, 1,
      mem_fixedDegreeMonic.mpr ⟨monic_one, natDegree_one⟩, 1, by simpa using ih, by simp⟩

private theorem mul_mem_powerProducts {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {js : List ℕ} {n m : ℕ} {f g : F[X]}
    (hf : f ∈ powerProducts F js n) (hg : g ∈ powerProducts F js m) :
    f * g ∈ powerProducts F js (n + m) := by
  induction js generalizing n m f g with
  | nil =>
    have hf' := powerProducts_spec hf
    have hg' := powerProducts_spec hg
    simp only [powerProducts] at hf hg ⊢
    split_ifs at hf with hn <;> simp_all
  | cons j js ih =>
    obtain ⟨d, hd, hjd, a, ha, b, hb, rfl⟩ := mem_powerProducts_cons.mp hf
    obtain ⟨e, he, hje, c, hc, d', hd', rfl⟩ := mem_powerProducts_cons.mp hg
    obtain ⟨hma, hda⟩ := mem_fixedDegreeMonic.mp ha
    obtain ⟨hmc, hdc⟩ := mem_fixedDegreeMonic.mp hc
    refine mem_powerProducts_cons.mpr ⟨d + e, by omega, by nlinarith,
      a * c, mem_fixedDegreeMonic.mpr ⟨hma.mul hmc, ?_⟩, b * d', ?_, ?_⟩
    · rw [hma.natDegree_mul hmc, hda, hdc]
    · have heq : n + m - j * (d + e) = (n - j * d) + (m - j * e) := by
        rw [Nat.mul_add]; omega
      rw [heq]
      exact ih hb hd'
    · simp only [mul_pow]; ring

private theorem pow_mem_powerProducts {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {js : List ℕ} {j : ℕ} (hj : j ∈ js) (hj0 : 0 < j) {f : F[X]} (hf : f.Monic) :
    f ^ j ∈ powerProducts F js (j * f.natDegree) := by
  induction js with
  | nil => simp at hj
  | cons i js ih =>
    rcases List.mem_cons.mp hj with rfl | hj
    · refine mem_powerProducts_cons.mpr ⟨f.natDegree, by nlinarith, le_rfl,
        f, mem_fixedDegreeMonic.mpr ⟨hf, rfl⟩, 1, ?_, by simp⟩
      simpa using one_mem_powerProducts (F := F) js
    · refine mem_powerProducts_cons.mpr ⟨0, by omega, by simp, 1,
        mem_fixedDegreeMonic.mpr ⟨monic_one, natDegree_one⟩, f ^ j, ?_, by simp⟩
      simpa using ih hj

private theorem full_exponent_mem {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {js : List ℕ} {h e : ℕ} (hh : 0 < h) (he : h ≤ e)
    (hjs : ∀ j, h ≤ j → j < 2 * h → j ∈ js) {P : F[X]} (hP : P.Monic) :
    P ^ e ∈ powerProducts F js (P ^ e).natDegree := by
  have hhmem : h ∈ js := hjs h le_rfl (by omega)
  have hmod := Nat.mod_lt e hh
  by_cases hz : e % h = 0
  · have heq : e = h * (e / h) := by
      have := Nat.mod_add_div e h
      omega
    rw [heq, mul_comm h, pow_mul]
    simpa only [natDegree_pow] using
      pow_mem_powerProducts hhmem hh (hP.pow (e / h))
  · have hquot : 0 < e / h := Nat.div_pos he hh
    have heq : e = (e / h - 1) * h + (h + e % h) := by
      have := Nat.mod_add_div e h
      have := Nat.sub_add_cancel (Nat.succ_le_of_lt hquot)
      nlinarith
    have ha := pow_mem_powerProducts hhmem hh (hP.pow (e / h - 1))
    have hb := pow_mem_powerProducts
      (hjs (h + e % h) (by omega) (by omega)) (by omega) hP
    have hab := mul_mem_powerProducts ha hb
    have hm := (hP.pow (e / h - 1)).pow h
    have hn := hP.pow (h + e % h)
    rw [heq, pow_add, pow_mul]
    rw [hm.natDegree_mul hn]
    simpa only [natDegree_pow] using hab

private theorem hFull_mem_powerProducts {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {js : List ℕ} {h : ℕ} (hh : 0 < h)
    (hjs : ∀ j, h ≤ j → j < 2 * h → j ∈ js)
    {f : F[X]} (hf : f ∈ hFull F h) : f ∈ powerProducts F js f.natDegree := by
  classical
  let s := (normalizedFactors f).toFinset
  have hp (P : F[X]) (hP : P ∈ s) : P.Monic ∧ Irreducible P := by
    have hm := Multiset.mem_toFinset.mp hP
    have hi := irreducible_of_normalized_factor P hm
    exact ⟨(normalize_normalized_factor P hm) ▸ monic_normalize hi.ne_zero, hi⟩
  have hc (P : F[X]) (hP : P ∈ s) : h ≤ (normalizedFactors f).count P := by
    have hd := hf.2 P (hp P hP)
      (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP))
    rw [dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero h (hp P hP).1.ne_zero) hf.1.ne_zero,
      (hp P hP).2.normalizedFactors_pow, (hp P hP).1.normalize_eq_self,
      ← Multiset.le_count_iff_replicate_le] at hd
    exact hd
  have hprod : ∏ P ∈ s, P ^ (normalizedFactors f).count P = f := by
    rw [← Finset.prod_multiset_count, prod_normalizedFactors_eq hf.1.ne_zero,
      hf.1.normalize_eq_self]
  rw [← hprod]
  have hmem (t : Finset F[X]) (ht : t ⊆ s) :
      (∏ P ∈ t, P ^ (normalizedFactors f).count P) ∈ powerProducts F js
        (∏ P ∈ t, P ^ (normalizedFactors f).count P).natDegree := by
    induction t using Finset.induction_on with
    | empty => simpa using one_mem_powerProducts (F := F) js
    | @insert P t hPt ih =>
      have hPs := ht (Finset.mem_insert_self P t)
      have hts : t ⊆ s := fun Q hQ => ht (Finset.mem_insert_of_mem hQ)
      have hma := (hp P hPs).1.pow ((normalizedFactors f).count P)
      have hmb := (powerProducts_spec (ih hts)).1
      rw [Finset.prod_insert hPt, hma.natDegree_mul hmb]
      exact mul_mem_powerProducts (full_exponent_mem hh (hc P hPs) hjs (hp P hPs).1)
        (ih hts)
  exact hmem s (fun _ hx => hx)

private theorem card_powerProducts_cons {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (j : ℕ) (js : List ℕ) (n : ℕ) :
    ((powerProducts F (j :: js) n).card : ℝ) ≤
      ∑ d ∈ Finset.range (n + 1), if j * d ≤ n then
        (Fintype.card F : ℝ) ^ d * (powerProducts F js (n - j * d)).card else 0 := by
  classical
  rw [powerProducts]
  calc
    _ ≤ ∑ d ∈ Finset.range (n + 1),
        ((if j * d ≤ n then
          ((fixedDegreeMonic F d).product (powerProducts F js (n - j * d))).image
            (fun ab => ab.1 ^ j * ab.2) else ∅).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      split_ifs with hj
      · have hc := Finset.card_image_le (s :=
          (fixedDegreeMonic F d).product (powerProducts F js (n - j * d)))
          (f := fun ab => ab.1 ^ j * ab.2)
        simp only [Finset.product_eq_sprod, Finset.card_product, card_fixedDegreeMonic] at hc
        exact_mod_cast hc
      · simp

private theorem card_powerProducts_single {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {h : ℕ} (hh : 0 < h) (n : ℕ) :
    (powerProducts F [h] n).card ≤ Fintype.card F ^ (n / h) := by
  classical
  calc
    _ ≤ ((fixedDegreeMonic F (n / h)).image (fun f => f ^ h)).card := by
      apply Finset.card_le_card
      intro f hf
      obtain ⟨d, _, hd, a, ha, b, hb, rfl⟩ := mem_powerProducts_cons.mp hf
      simp only [powerProducts] at hb
      split_ifs at hb with hn
      · have heq : h * d = n := by omega
        have hed : d = n / h := by rw [← heq, Nat.mul_div_cancel_left d hh]
        subst d
        simp only [Finset.mem_singleton] at hb
        subst b
        simpa using Finset.mem_image.mpr ⟨a, ha, rfl⟩
      · simp at hb
    _ ≤ (fixedDegreeMonic F (n / h)).card := Finset.card_image_le
    _ = _ := card_fixedDegreeMonic F _

private theorem geometric_step {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {js : List ℕ} {j : ℕ} {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hj : (Fintype.card F : ℝ) < r ^ j)
    (hbound : ∀ n, ((powerProducts F js n).card : ℝ) ≤ C * r ^ n) (n : ℕ) :
    ((powerProducts F (j :: js) n).card : ℝ) ≤
      (C * (1 - (Fintype.card F : ℝ) / r ^ j)⁻¹) * r ^ n := by
  let q : ℝ := Fintype.card F
  have hq : 0 ≤ q := by positivity
  have hx : 0 ≤ q / r ^ j := by positivity
  have hx1 : q / r ^ j < 1 := (div_lt_one (pow_pos hr _)).mpr hj
  have hs : (∑ d ∈ Finset.range (n + 1), (q / r ^ j) ^ d) ≤
      (1 - q / r ^ j)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hx hx1]
    exact (summable_geometric_of_lt_one hx hx1).sum_le_tsum _ (fun _ _ => by positivity)
  calc
    _ ≤ ∑ d ∈ Finset.range (n + 1), if j * d ≤ n then
        q ^ d * (powerProducts F js (n - j * d)).card else 0 :=
      card_powerProducts_cons j js n
    _ ≤ ∑ d ∈ Finset.range (n + 1), (C * r ^ n) * (q / r ^ j) ^ d := by
      apply Finset.sum_le_sum
      intro d hd
      split_ifs with hjd
      · calc
          _ ≤ q ^ d * (C * r ^ (n - j * d)) :=
            mul_le_mul_of_nonneg_left (hbound _) (pow_nonneg hq _)
          _ = _ := by
            rw [pow_sub₀ r hr.ne' hjd, div_pow, ← pow_mul]
            simp only [div_eq_mul_inv]
            ring
      · positivity
    _ = (C * r ^ n) * ∑ d ∈ Finset.range (n + 1), (q / r ^ j) ^ d := by
      rw [Finset.mul_sum]
    _ ≤ (C * r ^ n) * (1 - q / r ^ j)⁻¹ :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

private theorem powerProducts_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {h : ℕ} (hh : 0 < h) {r : ℝ} (hr : 1 < r) (hrq : r ^ h = Fintype.card F)
    (js : List ℕ) (hjs : ∀ j ∈ js, h < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ((powerProducts F (js ++ [h]) n).card : ℝ) ≤ C * r ^ n := by
  induction js with
  | nil =>
    refine ⟨1, zero_lt_one, fun n => ?_⟩
    simp only [List.nil_append, one_mul]
    calc
      _ ≤ (Fintype.card F : ℝ) ^ (n / h) := by
        exact_mod_cast card_powerProducts_single (F := F) hh n
      _ = r ^ (h * (n / h)) := by rw [← hrq, pow_mul]
      _ ≤ r ^ n := pow_le_pow_right₀ hr.le (Nat.mul_div_le n h)
  | cons j js ih =>
    obtain ⟨C, hC, hc⟩ := ih (fun i hi => hjs i (List.mem_cons_of_mem j hi))
    have hj := hjs j (List.mem_cons_self)
    have hqj : (Fintype.card F : ℝ) < r ^ j := by
      rw [← hrq]
      exact pow_lt_pow_right₀ hr hj
    refine ⟨C * (1 - (Fintype.card F : ℝ) / r ^ j)⁻¹, ?_, fun n => ?_⟩
    · exact mul_pos hC (inv_pos.mpr (sub_pos.mpr
        ((div_lt_one (pow_pos (lt_trans zero_lt_one hr) j)).mpr hqj)))
    · exact geometric_step (lt_trans zero_lt_one hr) hC hqj hc n

private theorem squarefree_split {F : Type*} [Field F] {f : F[X]} (hf : f.Monic) :
    ∃ a b : F[X], a.Monic ∧ b.Monic ∧ Squarefree b ∧ a ^ 2 * b = f := by
  obtain ⟨a, b, hab, hb⟩ := exists_sq_mul_squarefree f
  have ha0 : a ≠ 0 := by intro ha; simp [ha] at hab; exact hf.ne_zero hab.symm
  have hb0 : b ≠ 0 := by intro hb; simp [hb] at hab; exact hf.ne_zero hab.symm
  refine ⟨normalize a, normalize b, monic_normalize ha0, monic_normalize hb0,
    ?_, ?_⟩
  · exact (normalize_associated b).squarefree_iff.mpr hb
  · simpa only [pow_two, normalize_mul, hf.normalize_eq_self] using congrArg normalize hab

private theorem squarefree_split_unique {F : Type*} [Field F]
    {a b c d : F[X]} (ha : a.Monic) (hb : b.Monic) (hc : c.Monic) (hd : d.Monic)
    (hsb : Squarefree b) (hsd : Squarefree d) (he : a ^ 2 * b = c ^ 2 * d) :
    a = c ∧ b = d := by
  classical
  have hcb := (squarefree_iff_nodup_normalizedFactors hb.ne_zero).mp hsb
  have hcd := (squarefree_iff_nodup_normalizedFactors hd.ne_zero).mp hsd
  have hfac : normalizedFactors a = normalizedFactors c := by
    apply Multiset.ext.mpr
    intro P
    have eq := congrArg (fun f => (normalizedFactors f).count P) he
    simp only [normalizedFactors_mul (ha.pow 2).ne_zero hb.ne_zero,
      normalizedFactors_mul (hc.pow 2).ne_zero hd.ne_zero, normalizedFactors_pow,
      Multiset.count_add, Multiset.count_nsmul] at eq
    have hbP := Multiset.nodup_iff_count_le_one.mp hcb P
    have hdP := Multiset.nodup_iff_count_le_one.mp hcd P
    omega
  have hac := congrArg Multiset.prod hfac
  rw [prod_normalizedFactors_eq ha.ne_zero, prod_normalizedFactors_eq hc.ne_zero,
    ha.normalize_eq_self, hc.normalize_eq_self] at hac
  subst c
  exact ⟨rfl, mul_left_cancel₀ (ha.pow 2).ne_zero he⟩

private noncomputable def squareSet (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) : Finset F[X] := (fixedDegreeMonic F n).filter Squarefree

private theorem square_convolution (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) :
    Fintype.card F ^ n = ∑ d ∈ Finset.range (n + 1),
      if 2 * d ≤ n then Fintype.card F ^ d * (squareSet F (n - 2 * d)).card else 0 := by
  classical
  let pairs : Finset (Σ _ : ℕ, F[X] × F[X]) := (Finset.range (n + 1)).sigma fun d =>
    if 2 * d ≤ n then (fixedDegreeMonic F d).product (squareSet F (n - 2 * d)) else ∅
  have mem_pairs (x : Σ _ : ℕ, F[X] × F[X]) : x ∈ pairs ↔
      x.1 ≤ n ∧ 2 * x.1 ≤ n ∧
        (x.2.1.Monic ∧ x.2.1.natDegree = x.1) ∧
        (x.2.2.Monic ∧ x.2.2.natDegree = n - 2 * x.1) ∧ Squarefree x.2.2 := by
    simp only [pairs, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with hx
    · simp [hx, Finset.mem_product, squareSet, mem_fixedDegreeMonic, and_assoc]
    · simp [hx]
  have hcard : pairs.card = (fixedDegreeMonic F n).card := by
    apply Finset.card_bij (fun x _ => x.2.1 ^ 2 * x.2.2)
    · intro x hx
      obtain ⟨_, hxn, ⟨ha, hda⟩, ⟨hb, hdb⟩, _⟩ := (mem_pairs x).mp hx
      exact mem_fixedDegreeMonic.mpr ⟨(ha.pow 2).mul hb, by
        rw [(ha.pow 2).natDegree_mul hb, natDegree_pow, hda, hdb]; omega⟩
    · intro x hx y hy he
      obtain ⟨_, _, ⟨ha, hda⟩, ⟨hb, _⟩, hsb⟩ := (mem_pairs x).mp hx
      obtain ⟨_, _, ⟨hc, hdc⟩, ⟨hd, _⟩, hsd⟩ := (mem_pairs y).mp hy
      obtain ⟨hac, hbd⟩ := squarefree_split_unique ha hb hc hd hsb hsd he
      have hxy : x.1 = y.1 := hda.symm.trans ((congrArg natDegree hac).trans hdc)
      cases x; cases y
      simp_all only [Sigma.mk.injEq, heq_eq_eq]
      exact ⟨trivial, Prod.ext hac hbd⟩
    · intro f hf
      obtain ⟨hm, hdeg⟩ := mem_fixedDegreeMonic.mp hf
      obtain ⟨a, b, ha, hb, hs, he⟩ := squarefree_split hm
      have hd : 2 * a.natDegree + b.natDegree = n := by
        rw [← hdeg, ← he, (ha.pow 2).natDegree_mul hb, natDegree_pow]
      refine ⟨⟨a.natDegree, a, b⟩, (mem_pairs _).mpr ?_, he⟩
      dsimp only
      exact ⟨by omega, by omega, ⟨ha, rfl⟩, ⟨hb, by omega⟩, hs⟩
  rw [← card_fixedDegreeMonic F n, ← hcard]
  simp only [pairs, Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro d hd
  split_ifs <;> simp [Finset.card_product, card_fixedDegreeMonic]

private theorem square_count (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    (squareSet F (n + 2)).card + Fintype.card F ^ (n + 1) = Fintype.card F ^ (n + 2) := by
  have h0 := square_convolution F n
  have h2 := square_convolution F (n + 2)
  rw [Finset.sum_range_succ', Finset.sum_range_succ] at h2
  have hlast : ¬2 * (n + 1 + 1) ≤ n + 2 := by omega
  simp only [hlast, ↓reduceIte, Nat.mul_zero, Nat.zero_le, Nat.sub_zero,
    pow_zero, one_mul, add_zero] at h2
  have heq : (∑ d ∈ Finset.range (n + 1),
      if 2 * (d + 1) ≤ n + 2 then
        Fintype.card F ^ (d + 1) * (squareSet F (n + 2 - 2 * (d + 1))).card else 0) =
      Fintype.card F * Fintype.card F ^ n := by
    rw [h0, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hj : 2 * d ≤ n
    · have hj' : 2 * (d + 1) ≤ n + 2 := by omega
      have hsub : n + 2 - 2 * (d + 1) = n - 2 * d := by omega
      simp only [hj, hj', ite_eq_left, hsub, pow_succ]
      ring
    · have hj' : ¬2 * (d + 1) ≤ n + 2 := by omega
      simp [hj, hj']
  rw [heq, ← pow_succ'] at h2
  omega

private theorem full_count_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {h : ℕ} (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      (((fixedDegreeMonic F (h * n)).filter (· ∈ hFull F h)).card : ℝ) ≤
        C * (Fintype.card F : ℝ) ^ n := by
  classical
  let q : ℝ := Fintype.card F
  let r : ℝ := q ^ ((h : ℝ)⁻¹)
  have hq : 1 < q := by
    change 1 < (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hr : 1 < r := Real.one_lt_rpow hq (inv_pos.mpr (by exact_mod_cast hh))
  have hrq : r ^ h = Fintype.card F := Real.rpow_inv_natCast_pow (by positivity) hh.ne'
  let js := (List.range (2 * h)).filter (fun j => h < j)
  have hjs : ∀ j ∈ js, h < j := by
    intro j hj
    simpa only [js, List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp hj).2
  obtain ⟨C, hC, hc⟩ := powerProducts_bound (F := F) hh hr hrq js hjs
  refine ⟨C, hC, fun n => ?_⟩
  calc
    _ ≤ ((powerProducts F (js ++ [h]) (h * n)).card : ℝ) := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro f hf
      obtain ⟨hm, hfull⟩ := Finset.mem_filter.mp hf
      have hd := (mem_fixedDegreeMonic.mp hm).2
      rw [← hd]
      apply hFull_mem_powerProducts hh _ hfull
      intro j hj hj2
      by_cases he : j = h
      · simp [he]
      · apply List.mem_append.mpr
        left
        simp only [js, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hj2, by omega⟩
    _ ≤ C * r ^ (h * n) := hc _
    _ = _ := by rw [pow_mul, hrq]

private theorem monic_pow_injective {F : Type*} [Field F] {h : ℕ} (hh : 0 < h)
    {f g : F[X]} (hf : f.Monic) (hg : g.Monic) (he : f ^ h = g ^ h) : f = g := by
  classical
  have hfac : normalizedFactors f = normalizedFactors g := by
    apply Multiset.ext.mpr
    intro P
    have hc := congrArg (fun f => (normalizedFactors f).count P) he
    simp only [normalizedFactors_pow, Multiset.count_nsmul] at hc
    exact Nat.eq_of_mul_eq_mul_left hh hc
  have hp := congrArg Multiset.prod hfac
  simpa only [prod_normalizedFactors_eq hf.ne_zero, prod_normalizedFactors_eq hg.ne_zero,
    hf.normalize_eq_self, hg.normalize_eq_self] using hp

private theorem squarefree_power_zero {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (hs : Squarefree f) {h k : ℕ} (hhk : h < k) :
    omegaMult F k (f ^ h) = 0 := by
  classical
  have hc := Multiset.nodup_iff_count_le_one.mp
    ((squarefree_iff_nodup_normalizedFactors hf.ne_zero).mp hs)
  rw [omegaMult, ite_eq_right (pow_ne_zero h hf.ne_zero), Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro P hP
  have he := (Finset.mem_filter.mp hP).2
  simp only [normalizedFactors_pow, Multiset.count_nsmul] at he
  have := hc P
  nlinarith

private theorem squarefree_power_bad (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {h k : ℕ} (hh : 0 < h) (hhk : h < k) (G : F[X] → ℝ) (n : ℕ) :
    (squareSet F n).card ≤
      ((fixedDegreeMonic F (h * n)).filter fun f => f ∈ hFull F h ∧
        ¬((1 - (1 : ℝ)) * G f < (omegaMult F k f : ℝ) ∧
          (omegaMult F k f : ℝ) < (1 + 1) * G f)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun f => f ^ h)
  · intro f hf
    obtain ⟨hf, hs⟩ := Finset.mem_filter.mp hf
    obtain ⟨hm, hd⟩ := mem_fixedDegreeMonic.mp hf
    refine Finset.mem_filter.mpr ⟨mem_fixedDegreeMonic.mpr
      ⟨hm.pow h, by rw [natDegree_pow, hd]⟩, ?_, ?_⟩
    · refine ⟨hm.pow h, fun P hP hp => ?_⟩
      exact pow_dvd_pow_of_dvd (hP.2.prime.dvd_of_dvd_pow hp) h
    · simp [squarefree_power_zero hm hs hhk]
  · intro f hf g hg he
    exact monic_pow_injective hh
      (mem_fixedDegreeMonic.mp (Finset.mem_filter.mp hf).1).1
      (mem_fixedDegreeMonic.mp (Finset.mem_filter.mp hg).1).1 he

/--
**$\omega_k$ has no normal order on $h$-full polynomials for $k > h$.** Let $F$ be a finite
field, let $2 \le h < k$, and let $N_h$ be the set of $h$-full monic polynomials over $F$. Let
$G$ be a real-valued function on polynomials over $F$ that is nonnegative on $N_h$ and
degree-nondecreasing on $N_h$, that is, $G(f_2) \le G(f_1)$ whenever $f_1, f_2 \in N_h$ and
$\deg f_2 \le \deg f_1$. Then $\omega_k$, the number of monic irreducible factors of multiplicity
exactly $k$, viewed as a real-valued function, does not have normal order $G$ on $N_h$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 8.
-/
public theorem omegaMult_no_normalOrder_hFull
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h k : ℕ) (hh : 2 ≤ h) (hhk : h < k)
    (G : Polynomial F → ℝ)
    (hGnonneg : ∀ f ∈ hFull F h, 0 ≤ G f)
    (hGmono : IsDegreeNondecreasing F (hFull F h) G) :
    ¬HasNormalOrder F (hFull F h) (fun f => (omegaMult F k f : ℝ)) G
    := by
  classical
  intro horder
  replace horder : HasNormalOrder F (hFull F h)
      (fun f => (omegaMult F k f : ℝ)) G :=
    ⟨horder.1, hGnonneg, hGmono, horder.2.2.2⟩
  have hh0 : 0 < h := by omega
  obtain ⟨C, hC, hc⟩ := full_count_bound F hh0
  have hsmall := (horder.2.2.2 1 zero_lt_one).def (show 0 < 1 / (4 * C) by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsmall
  have hn : N ≤ h * (N + 2) := by nlinarith
  specialize hN (h * (N + 2)) hn
  simp only [Real.norm_natCast] at hN
  have hbad := squarefree_power_bad F hh0 hhk G (N + 2)
  have hbad' : ((squareSet F (N + 2)).card : ℝ) ≤
      (1 / (4 * C)) *
        (((fixedDegreeMonic F (h * (N + 2))).filter (· ∈ hFull F h)).card : ℝ) :=
    (Nat.cast_le.mpr hbad).trans hN
  have hupper := hbad'.trans (mul_le_mul_of_nonneg_left (hc (N + 2))
    (by positivity : (0 : ℝ) ≤ 1 / (4 * C)))
  have hs : ((squareSet F (N + 2)).card : ℝ) + (Fintype.card F : ℝ) ^ (N + 1) =
      (Fintype.card F : ℝ) ^ (N + 2) := by exact_mod_cast square_count F N
  have hq : (2 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hpos : 0 < (Fintype.card F : ℝ) ^ (N + 1) := by positivity
  have hcancel : (1 / (4 * C)) * (C * (Fintype.card F : ℝ) ^ (N + 2)) =
      (Fintype.card F : ℝ) ^ (N + 2) / 4 := by field_simp
  rw [hcancel] at hupper
  rw [pow_succ (Fintype.card F : ℝ) (N + 1)] at hs hupper
  nlinarith

end

end MetaMathlibExt
