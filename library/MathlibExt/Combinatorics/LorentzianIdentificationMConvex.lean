/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LorentzianPolynomials
import Mathlib.Tactic

/-! # Identifying two variables in a polynomial with M-convex support

This module proves that identifying the last variable of a homogeneous polynomial with an earlier
one preserves membership in `M n d`, i.e., nonnegative coefficients and M-convex support.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

open Finsupp MvPolynomial

private lemma mapDomain_apply_sum {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    (f : α → β) (x : α →₀ M) (b : β) :
    mapDomain f x b = ∑ a ∈ x.support with f a = b, x a := by
  rw [mapDomain, Finsupp.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [single_apply]

private lemma mapDomain_lastCases_apply_ne {n : ℕ} {i k : Fin n} (hk : k ≠ i)
    (α : Fin (n + 1) →₀ ℕ) :
    mapDomain (Fin.lastCases i id) α k = α k.castSucc := by
  have hmem : ∀ j : Fin (n + 1), Fin.lastCases i id j = k ↔ j = k.castSucc := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp [Ne.symm hk, (Fin.castSucc_ne_last k).symm]
    · intro l
      simp [Fin.castSucc_inj]
  rw [mapDomain_apply_sum]
  rw [show (α.support.filter fun j => Fin.lastCases i id j = k) =
      α.support.filter (· = k.castSucc) by
        ext j; simp [hmem j]]
  by_cases h : k.castSucc ∈ α.support
  · rw [Finset.filter_eq' α.support k.castSucc, ite_eq_left h, Finset.sum_singleton]
  · rw [Finset.filter_eq' α.support k.castSucc, ite_eq_right h, Finset.sum_empty]
    exact (notMem_support_iff.mp h).symm

private lemma mapDomain_lastCases_apply_self {n : ℕ} (i : Fin n)
    (α : Fin (n + 1) →₀ ℕ) :
    mapDomain (Fin.lastCases i id) α i = α i.castSucc + α (Fin.last n) := by
  have hmem : ∀ j : Fin (n + 1),
      Fin.lastCases i id j = i ↔ j = i.castSucc ∨ j = Fin.last n := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro l
      simp [Fin.castSucc_inj, Fin.castSucc_ne_last]
  have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
  rw [mapDomain_apply_sum]
  have hsub : (α.support.filter fun j => Fin.lastCases i id j = i) ⊆
      ({i.castSucc, Fin.last n} : Finset (Fin (n + 1))) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact (hmem j).mp hj.2
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
  · intro j hj hnj
    rw [Finset.mem_filter] at hnj
    rw [Finset.mem_insert, Finset.mem_singleton] at hj
    have hnot : j ∉ α.support := fun h => hnj ⟨h, (hmem j).mpr hj⟩
    exact notMem_support_iff.mp hnot

private lemma mapDomain_exchange {n : ℕ} {f : Fin (n + 1) → Fin n}
    {α : Fin (n + 1) →₀ ℕ} {t s : Fin (n + 1)} (ht : 1 ≤ α t) :
    mapDomain f (α - single t 1 + single s 1) =
      mapDomain f α - single (f t) 1 + single (f s) 1 := by
  have hadd : (α - single t 1) + single t 1 = α := by
    ext k
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have hmap : mapDomain f (α - single t 1) + single (f t) 1 = mapDomain f α := by
    rw [← mapDomain_single, ← mapDomain_add, hadd]
  have hsub : mapDomain f (α - single t 1) = mapDomain f α - single (f t) 1 := by
    ext k
    have hk := DFunLike.congr_fun hmap k
    simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hk ⊢
    omega
  rw [mapDomain_add, mapDomain_single, hsub]

private lemma exists_ne_of_mapDomain_gt {n : ℕ} {i : Fin n}
    {J : Set (Fin (n + 1) →₀ ℕ)}
    (hJ : MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex J)
    {α₀ β : Fin (n + 1) →₀ ℕ} (hα₀ : α₀ ∈ J) (hβ : β ∈ J)
    (hgt : mapDomain (Fin.lastCases i id) α₀ i > mapDomain (Fin.lastCases i id) β i) :
    ∃ q : Fin n, q ≠ i ∧
      mapDomain (Fin.lastCases i id) α₀ q < mapDomain (Fin.lastCases i id) β q ∧
      mapDomain (Fin.lastCases i id) α₀ - single i 1 + single q 1 ∈
        mapDomain (Fin.lastCases i id) '' J := by
  classical
  let f : Fin (n + 1) → Fin n := Fin.lastCases i id
  let π : (Fin (n + 1) →₀ ℕ) → (Fin n →₀ ℕ) := mapDomain f
  let dist : (Fin (n + 1) →₀ ℕ) → ℕ := fun α =>
    ((α i.castSucc : ℤ) - β i.castSucc).natAbs +
      ((α (Fin.last n) : ℤ) - β (Fin.last n)).natAbs
  have hex : ∃ k : ℕ, ∃ α ∈ J, π α = π α₀ ∧ dist α = k :=
    ⟨dist α₀, α₀, hα₀, rfl, rfl⟩
  let k := Nat.find hex
  obtain ⟨α, hαJ, hαπ, hαd⟩ := Nat.find_spec hex
  have hsum : α i.castSucc + α (Fin.last n) > β i.castSucc + β (Fin.last n) := by
    have h1 : π α i = α i.castSucc + α (Fin.last n) := mapDomain_lastCases_apply_self i α
    have h2 : π β i = β i.castSucc + β (Fin.last n) := mapDomain_lastCases_apply_self i β
    have h3 : π α i = π α₀ i := congrArg (fun x => x i) hαπ
    have hgt' : π α₀ i > π β i := hgt
    omega
  have hne_il : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
  have hfib : ∃ t : Fin (n + 1), (t = i.castSucc ∨ t = Fin.last n) ∧ α t > β t := by
    by_cases h1 : α i.castSucc > β i.castSucc
    · exact ⟨i.castSucc, Or.inl rfl, h1⟩
    · exact ⟨Fin.last n, Or.inr rfl, by omega⟩
  obtain ⟨t, ht_mem, ht_gt⟩ := hfib
  obtain ⟨s, hs_lt, hα'J⟩ := hJ α hαJ β hβ t ht_gt
  have hs_not : ¬ (s = i.castSucc ∨ s = Fin.last n) := by
    intro hs_mem
    have hst : s ≠ t := fun h => by subst h; omega
    have hft : f t = i := by rcases ht_mem with rfl | rfl <;> simp [f]
    have hfs : f s = i := by rcases hs_mem with rfl | rfl <;> simp [f]
    let α' := α - single t 1 + single s 1
    have hα'π : π α' = π α₀ := by
      have hexch : π α' = π α - single (f t) 1 + single (f s) 1 :=
        mapDomain_exchange (by omega : 1 ≤ α t)
      rw [hexch, hft, hfs, hαπ]
      have hpos : 1 ≤ π α₀ i := by
        have h1 : π α₀ i = α i.castSucc + α (Fin.last n) := by
          rw [← hαπ]; exact mapDomain_lastCases_apply_self i α
        omega
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, single_apply]
      split_ifs with hj
      · subst hj; omega
      · omega
    have hα'd : dist α' < k := by
      change dist α' < Nat.find hex
      rw [← hαd]
      rcases ht_mem with rfl | rfl <;> rcases hs_mem with rfl | rfl
      · exact (hst rfl).elim
      · have h1 : α' i.castSucc = α i.castSucc - 1 := by
          simp [α', Finsupp.add_apply, Finsupp.tsub_apply, hne_il]
        have h2 : α' (Fin.last n) = α (Fin.last n) + 1 := by
          simp [α', Finsupp.add_apply, Finsupp.tsub_apply, Ne.symm hne_il]
        dsimp only [dist]; rw [h1, h2]; omega
      · have h1 : α' i.castSucc = α i.castSucc + 1 := by
          simp [α', Finsupp.add_apply, Finsupp.tsub_apply, hne_il]
        have h2 : α' (Fin.last n) = α (Fin.last n) - 1 := by
          simp [α', Finsupp.add_apply, Finsupp.tsub_apply, Ne.symm hne_il]
        dsimp only [dist]; rw [h1, h2]; omega
      · exact (hst rfl).elim
    exact Nat.find_min hex hα'd ⟨α', hα'J, hα'π, rfl⟩
  let q := f s
  have hs_eq : s = q.castSucc := by
    rcases Fin.eq_castSucc_or_eq_last s with ⟨l, rfl⟩ | rfl
    · simp [q, f]
    · exact (hs_not (Or.inr rfl)).elim
  have hqi : q ≠ i := by
    intro hqi
    apply hs_not
    left
    rw [hs_eq, hqi]
  have hft : f t = i := by rcases ht_mem with rfl | rfl <;> simp [f]
  refine ⟨q, hqi, ?_, α - single t 1 + single s 1, hα'J, ?_⟩
  · change π α₀ q < π β q
    have h1 : π α q = α q.castSucc := mapDomain_lastCases_apply_ne hqi α
    have h2 : π β q = β q.castSucc := mapDomain_lastCases_apply_ne hqi β
    have h3 : π α q = π α₀ q := congrArg (fun x => x q) hαπ
    rw [← hs_eq] at h1 h2
    omega
  · change π (α - single t 1 + single s 1) = π α₀ - single i 1 + single q 1
    rw [show π (α - single t 1 + single s 1) = π α - single (f t) 1 + single (f s) 1 from
      mapDomain_exchange (f := f) (by omega : 1 ≤ α t), hft, hαπ]

private lemma isMConvex_mapDomain_lastCases {n : ℕ} (i : Fin n)
    {J : Set (Fin (n + 1) →₀ ℕ)}
    (hJ : MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex J) :
    MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex
      (mapDomain (Fin.lastCases i id) '' J) := by
  let f : Fin (n + 1) → Fin n := Fin.lastCases i id
  let π : (Fin (n + 1) →₀ ℕ) → (Fin n →₀ ℕ) := mapDomain f
  rintro μ ⟨α, hα, rfl⟩ ν ⟨β, hβ, rfl⟩ p hp
  by_cases hpi : p = i
  · subst hpi
    obtain ⟨q, -, hq_lt, hq_mem⟩ := exists_ne_of_mapDomain_gt hJ hα hβ hp
    exact ⟨q, hq_lt, hq_mem⟩
  · have hαβ : α p.castSucc > β p.castSucc := by
      rw [← mapDomain_lastCases_apply_ne hpi α, ← mapDomain_lastCases_apply_ne hpi β]
      exact hp
    obtain ⟨r, hr, hα'J⟩ := hJ α hα β hβ p.castSucc hαβ
    let α' := α - single p.castSucc 1 + single r 1
    have hfp : f p.castSucc = p := by simp [f]
    have hα'π : π α' = π α - single p 1 + single (f r) 1 := by
      have := mapDomain_exchange (f := f) (α := α) (t := p.castSucc) (s := r) (by omega)
      rwa [hfp] at this
    by_cases hri : f r = i
    · by_cases hi_lt : π α i < π β i
      · refine ⟨i, hi_lt, α', hα'J, ?_⟩
        rwa [hri] at hα'π
      · have hgt : π α' i > π β i := by
          have h1 := DFunLike.congr_fun (hri ▸ hα'π) i
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, single_apply,
            ite_eq_right hpi, ite_true] at h1
          omega
        obtain ⟨q, hqi, hq_lt, γ, hγJ, hγπ⟩ := exists_ne_of_mapDomain_gt hJ hα'J hβ hgt
        change π α' q < π β q at hq_lt
        have hqp : q ≠ p := by
          intro hqp
          subst hqp
          have h1 := DFunLike.congr_fun (hri ▸ hα'π) q
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, single_apply,
            ite_eq_right (Ne.symm hpi), ite_true] at h1
          have hp' : π α q > π β q := hp
          omega
        refine ⟨q, ?_, γ, hγJ, ?_⟩
        · have h1 := DFunLike.congr_fun (hri ▸ hα'π) q
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, single_apply,
            ite_eq_right (Ne.symm hqp), ite_eq_right (Ne.symm hqi)] at h1
          change π α q < π β q
          omega
        · change π γ = π α - single p 1 + single q 1
          change π γ = π α' - single i 1 + single q 1 at hγπ
          rw [hγπ, hα'π, hri]
          ext k
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, single_apply]
          by_cases hk : k = i
          · subst hk
            simp only [ite_eq_right hpi, ite_eq_right hqi]
            omega
          · simp only [ite_eq_right (Ne.symm hk)]
            omega
    · have hr_eq : r = (f r).castSucc := by
        rcases Fin.eq_castSucc_or_eq_last r with ⟨l, rfl⟩ | rfl
        · simp [f]
        · exact (hri (by simp [f])).elim
      refine ⟨f r, ?_, α', hα'J, hα'π⟩
      rw [mapDomain_lastCases_apply_ne hri α, mapDomain_lastCases_apply_ne hri β, ← hr_eq]
      exact hr

private lemma rename_coeff_eq_sum {n : ℕ} (f : Fin (n + 1) → Fin n)
    (p : MvPolynomial (Fin (n + 1)) ℝ) (μ : Fin n →₀ ℕ) :
    (rename f p).coeff μ =
      ∑ α ∈ p.support, if mapDomain f α = μ then p.coeff α else 0 := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, show (∑ α ∈ p.support, rename f (monomial α (p.coeff α))).coeff μ =
      ∑ α ∈ p.support, (rename f (monomial α (p.coeff α))).coeff μ from
    map_sum (coeffAddMonoidHom μ) _ _]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [rename_monomial, coeff_monomial]

/-- **Identifying two variables preserves M-convex supports.** Let $n \ge 1$ and $d \ge 0$ be
natural numbers. Let $w_1, \ldots, w_{n+1}$ be indeterminates and choose $i \in \{1, \ldots, n\}$.
For $k = n$ or $k = n+1$, let $M^d_k$ be the set of real homogeneous polynomials of degree $d$
in $w_1, \ldots, w_k$ with nonnegative coefficients and M-convex support.

The support consists of the exponent vectors of the terms with nonzero coefficient. It is
M-convex if, for any two of its vectors $\alpha, \beta$ and any coordinate where $\alpha$
exceeds $\beta$, one can move a unit in $\alpha$ from that coordinate to one where $\alpha$
is smaller than $\beta$ and still obtain a vector in the support. The empty support qualifies,
so the zero polynomial is included for every $d$.

Given $g \in M^d_{n+1}$, replace $w_{n+1}$ by $w_i$ and leave the first $n$ variables fixed.
Then $g(w_1, \ldots, w_n, w_i) \in M^d_n$. The choice of $i$ already enforces $n \ge 1$.

Source: [P. Brändén and J. Huh, *Lorentzian polynomials* (arXiv:1902.03719v8, §2.1, pp. 9–10,
aggregation in the proof of Lemma 2.8, and proof of Theorem 2.10, case (III),
pp. 12–13)][brandenhuh2024lorentzian]. The direct minimality proof of aggregation is given here;
for aggregation they cite Kobayashi, Murota and Tanaka, their reference KMT07, Lemma 9
(not read; unverified). -/
theorem identification_mem_M {n d : ℕ} (i : Fin n) (g : H (n + 1) d)
    (hg : g ∈ M (n + 1) d) :
    ⟨MvPolynomial.rename (Fin.lastCases i id) g.1, g.2.rename_isHomogeneous⟩ ∈ M n d := by
  let f : Fin (n + 1) → Fin n := Fin.lastCases i id
  let π : (Fin (n + 1) →₀ ℕ) → (Fin n →₀ ℕ) := mapDomain f
  rcases hg with ⟨hM, hnn⟩
  have hnn' : ∀ μ : Fin n →₀ ℕ, 0 ≤ (rename f g.1).coeff μ := by
    intro μ
    rw [rename_coeff_eq_sum]
    refine Finset.sum_nonneg fun α _ => ?_
    split_ifs
    · exact hnn α
    · exact le_rfl
  have hsupp : ((rename f g.1).support : Set (Fin n →₀ ℕ)) =
      π '' (g.1.support : Set (Fin (n + 1) →₀ ℕ)) := by
    ext μ
    constructor
    · intro hμ
      rw [Finset.mem_coe, MvPolynomial.mem_support_iff, rename_coeff_eq_sum] at hμ
      by_contra hnone
      apply hμ
      refine Finset.sum_eq_zero fun α hα => ?_
      rw [ite_eq_right]
      intro heq
      exact hnone ⟨α, Finset.mem_coe.mpr hα, heq⟩
    · rintro ⟨α, hα, rfl⟩
      rw [Finset.mem_coe, MvPolynomial.mem_support_iff, rename_coeff_eq_sum]
      have hpos : 0 < g.1.coeff α :=
        lt_of_le_of_ne (hnn α) (Ne.symm (MvPolynomial.mem_support_iff.mp (Finset.mem_coe.mp hα)))
      have hle : g.1.coeff α ≤
          ∑ β ∈ g.1.support, if π β = π α then g.1.coeff β else 0 := by
        calc g.1.coeff α
            = if π α = π α then g.1.coeff α else 0 := by simp
          _ ≤ ∑ β ∈ g.1.support, if π β = π α then g.1.coeff β else 0 :=
              Finset.single_le_sum (f := fun β => if π β = π α then g.1.coeff β else 0)
                (fun β _ => by split_ifs <;> [exact hnn β; exact le_rfl])
                (Finset.mem_coe.mp hα)
      exact ne_of_gt (lt_of_lt_of_le hpos hle)
  refine ⟨?_, hnn'⟩
  change MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex
    ((rename f g.1).support : Set (Fin n →₀ ℕ))
  rw [hsupp]
  exact isMConvex_mapDomain_lastCases i hM

end MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials
