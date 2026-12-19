/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DeficiencyOne

/-!
# Feinberg's deficiency-one theorem: uniqueness

`IsTerminalComplex N c` says that every complex reachable from the complex `c` along a directed
path of reactions of the network `N` reaches `c` back, that is, `c` lies in a terminal strong
linkage class. `OneTerminalClassPerLinkageClass N` says that each linkage class contains such a
complex and that any two such complexes of one linkage class are linked by a directed path of
reactions. Both are in the namespace `WantedExt.Biology.Biophysics.DeficiencyOneTheoremWanted`.

## Main results

`eq_of_pos_steadyState`, in the same namespace, is the uniqueness half of the deficiency-one
theorem: for a network with finitely many species, reactions and linkage classes, in which every
linkage class contains just one terminal strong linkage class and has deficiency at most one and
the linkage-class deficiencies sum to the deficiency of the network, two positive mass-action
steady states with the same positive rate constants whose difference lies in the stoichiometric
subspace are equal.

## Proof

The sum condition decouples the mass-action equations across linkage classes
(`massActionField_eq_zero_iff_of_sum_linkageClassDeficiency_eq`). Fix a linkage class with
complexes `C` and two positive steady states `x`, `y`; write `u_c = x ^ c`, `v_c = y ^ c` and
`A z = ∑_r k_r z_{src r} (e_{prod r} - e_{src r})` for the Laplacian on `ℝ^C`, and `Y` for the map
`e_c ↦ c`. Both `A u` and `A v` lie in `ker Y ∩ span {e_{prod r} - e_{src r}}`, whose dimension is
the deficiency of the class, at most one, so one is a multiple of the other, say `A u = α A v`.
Because the class has one terminal strong linkage class, a kernel vector of `A` has constant sign,
so `u = α v + σ e` with `e ≥ 0`, `A e = 0` and `σ = ±1`. By the second salt theorem the entries of
`A v` have a nonnegative sum over every superlevel set of `e / v`, and a positive sum over every
proper nonempty one. Since `Y (A v) = 0`, `∑_c (A v)_c log (u_c / v_c) = 0`. As `log (u / v)` is a
strictly monotone function of `e / v`, summation by parts over the superlevel sets of `e / v`
then forces `e / v`, and hence `u / v`, to be constant on `C`. So `log x - log y` is orthogonal
to the stoichiometric subspace of every linkage class, hence to the stoichiometric subspace, and
Birch's theorem (`eq_of_sub_mem_log_orthogonal`) gives `x = y`.

The decoupling, the dimension bound and the second salt theorem are the steps of Deshpande and
Müller's proof of their Theorem 18 (Fact 17, Lemma 19 and Lemma 20 there). The constant sign of
kernel vectors, the superlevel-set form of the second salt theorem with its proof, and the
summation by parts with the appeal to Birch's theorem, which replace their Corollary 15, are
derived here.

## References

* M. Feinberg, "Chemical reaction network structure and the stability of complex isothermal
  reactors — I. The deficiency zero and deficiency one theorems", Chem. Eng. Sci. 42 (1987)
  2229–2268, Theorem 6.2.1.
* M. D. Johnston, "A linear programming approach to dynamical equivalence, linear conjugacy, and
  the Deficiency One Theorem", J. Math. Chem. 54 (2016) 1612–1631, Section 2.4, Theorem 2.2
  (arXiv:1602.08396v2).
* A. Deshpande, S. Müller, "Decomposable and essentially univariate mass-action systems:
  Extensions of the deficiency one theorem", arXiv:2502.21167v2, Section 7.2, Lemma 20 (the
  second salt theorem for the rectangular graph Laplacian), and Section 7.3, the proof of
  Theorem 18. https://doi.org/10.48550/arXiv.2502.21167
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.DeficiencyOneTheoremWanted

open Finset
open MathlibExt.Biology.Dynamics.ComplexBalanced

variable {S ρ : Type*} (N : ReactionNetwork S ρ)

/-- A complex lies in a terminal strong linkage class: every complex reachable from it along a
directed path of reactions reaches it back. -/
def IsTerminalComplex (c : S → ℕ) : Prop :=
  ∀ c', Relation.ReflTransGen N.Reacts c c' → Relation.ReflTransGen N.Reacts c' c

/-- Each linkage class contains exactly one terminal strong linkage class: it contains a complex
of a terminal strong linkage class, and any two such complexes in it are linked by a directed path
of reactions (so they lie in the same strong linkage class). -/
def OneTerminalClassPerLinkageClass : Prop :=
  ∀ θ : N.linkageGraph.ConnectedComponent,
    (∃ c ∈ θ.supp, IsTerminalComplex N c.1) ∧
      ∀ c ∈ θ.supp, ∀ c' ∈ θ.supp,
        IsTerminalComplex N c.1 → IsTerminalComplex N c'.1 →
          Relation.ReflTransGen N.Reacts c.1 c'.1

/-! ### Abstract weighted Laplacian -/

section Laplacian

variable {K R : Type*} [Fintype K] [DecidableEq K] [Fintype R] (s t : R → K)

/-- For a finite family of reactions `r` from `s r` to `t r` with real weights `a r`, the
complex-space Laplacian sends a real vector `z` to `∑_r a_r z_{s r} (e_{t r} - e_{s r})`,
where `e_c` is the unit vector at complex `c`. -/
noncomputable def lap (a : R → ℝ) (z : K → ℝ) : K → ℝ := fun c =>
  ∑ r, a r * z (s r) * ((if t r = c then 1 else 0) - (if s r = c then 1 else 0))

variable {s t}

omit [Fintype K] in
private theorem sum_lap_finset (a : R → ℝ) (z : K → ℝ) (U : Finset K) :
    ∑ c ∈ U, lap s t a z c =
      ∑ r, a r * z (s r) * ((if t r ∈ U then 1 else 0) - (if s r ∈ U then 1 else 0)) := by
  unfold lap
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

/-- The weighted Laplacian has zero total over all complexes. -/
theorem sum_lap (a : R → ℝ) (z : K → ℝ) : ∑ c, lap s t a z c = 0 := by
  rw [sum_lap_finset]
  simp

omit [Fintype K] in
private theorem lap_sub_smul (a : R → ℝ) (u v : K → ℝ) (α : ℝ) :
    lap s t a (u - α • v) = lap s t a u - α • lap s t a v := by
  funext c
  simp only [lap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

omit [Fintype K] in
private theorem lap_neg (a : R → ℝ) (w : K → ℝ) : lap s t a (-w) = -lap s t a w := by
  funext c
  simp only [lap, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

omit [Fintype K] in
/-- For finitely many complexes and reactions with strictly positive weights, the positive
set of a Laplacian kernel vector is closed under reactions. -/
theorem pos_of_lap_eq_zero [Finite K] {a : R → ℝ} (ha : ∀ r, 0 < a r) {w : K → ℝ}
    (hw : lap s t a w = 0) (r : R) (hr : 0 < w (s r)) : 0 < w (t r) := by
  classical
  have := Fintype.ofFinite K
  set U := univ.filter fun c => 0 < w c with hU
  have h0 := sum_lap_finset (s := s) (t := t) a w U
  rw [hw] at h0
  simp only [Pi.zero_apply, Finset.sum_const_zero] at h0
  have hnp : ∀ r' ∈ (univ : Finset R),
      a r' * w (s r') * ((if t r' ∈ U then 1 else 0) - (if s r' ∈ U then 1 else 0)) ≤ 0 := by
    intro r' _
    have har := ha r'
    by_cases hs : s r' ∈ U <;> by_cases ht : t r' ∈ U <;> simp only [hs, ht, ite_true, ite_false]
    · simp
    · have : 0 < w (s r') := by simpa [hU] using hs
      nlinarith
    · have : w (s r') ≤ 0 := by simpa [hU] using hs
      nlinarith
    · simp
  have hall := (Finset.sum_eq_zero_iff_of_nonpos hnp).1 h0.symm r (mem_univ r)
  by_contra hneg
  have hs : s r ∈ U := by simpa [hU] using hr
  have ht : t r ∉ U := by simpa [hU] using hneg
  simp only [hs, ht, ite_true, ite_false] at hall
  have := ha r
  nlinarith

omit [Fintype K] in
/-- Under a terminal-class hypothesis, a Laplacian kernel vector has constant sign. -/
private theorem nonneg_or_nonpos_of_lap_eq_zero [Finite K] {a : R → ℝ} (ha : ∀ r, 0 < a r)
    (htc : ∀ U U' : Finset K, U.Nonempty → U'.Nonempty → (∀ r, s r ∈ U → t r ∈ U) →
      (∀ r, s r ∈ U' → t r ∈ U') → (U ∩ U').Nonempty)
    {w : K → ℝ} (hw : lap s t a w = 0) : (∀ c, 0 ≤ w c) ∨ (∀ c, w c ≤ 0) := by
  classical
  have := Fintype.ofFinite K
  by_contra h
  push Not at h
  obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := h
  have hw' : lap s t a (-w) = 0 := by rw [lap_neg, hw, neg_zero]
  obtain ⟨c, hc⟩ := htc (univ.filter fun c => w c < 0) (univ.filter fun c => 0 < w c)
    ⟨c₁, by simpa using hc₁⟩ ⟨c₂, by simpa using hc₂⟩
    (fun r hr => by
      have := pos_of_lap_eq_zero ha hw' r (by simpa using hr)
      simpa using this)
    (fun r hr => by
      have := pos_of_lap_eq_zero ha hw r (by simpa using hr)
      simpa using this)
  simp only [mem_inter, mem_filter, mem_univ, true_and] at hc
  linarith [hc.1, hc.2]

/-- **Second salt theorem** (superlevel-set form). Let `e ≥ 0` lie in the kernel of the
Laplacian and `v > 0`, with the reaction graph connected. For every threshold `τ`, the superlevel
set `U` of `e / v` above `τ` carries a nonnegative total of `lap v`, positive when `U` is a proper
nonempty subset. -/
private theorem salt {a : R → ℝ} (ha : ∀ r, 0 < a r) {v e : K → ℝ} (hv : ∀ c, 0 < v c)
    (he : ∀ c, 0 ≤ e c) (hle : lap s t a e = 0)
    (hconn : ∀ U : Finset K, (∀ r, s r ∈ U ↔ t r ∈ U) → U = ∅ ∨ U = univ) (τ : ℝ) :
    0 ≤ ∑ c ∈ univ.filter (fun c => τ < e c / v c), lap s t a v c ∧
      ((univ.filter (fun c => τ < e c / v c)).Nonempty →
        (∃ c, e c / v c ≤ τ) → 0 < ∑ c ∈ univ.filter (fun c => τ < e c / v c), lap s t a v c) := by
  classical
  set U := univ.filter (fun c => τ < e c / v c) with hU
  set q : K → ℝ := fun c => e c / v c with hq
  have hmemU : ∀ c, c ∈ U ↔ τ < q c := by intro c; simp [hU, hq]
  set d : R → ℝ := fun r => (if t r ∈ U then 1 else 0) - (if s r ∈ U then 1 else 0) with hd
  have hB : ∑ c ∈ U, lap s t a v c = ∑ r, a r * v (s r) * d r := sum_lap_finset a v U
  have hE : ∑ r, a r * v (s r) * q (s r) * d r = 0 := by
    have h := sum_lap_finset (s := s) (t := t) a e U
    rw [hle] at h
    simp only [Pi.zero_apply, Finset.sum_const_zero] at h
    rw [h]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hq, hd]
    have hvne := (hv (s r)).ne'
    congr 1
    field_simp
  have hqnn : ∀ c, 0 ≤ q c := fun c => div_nonneg (he c) (hv c).le
  have hav : ∀ r, 0 < a r * v (s r) := fun r => mul_pos (ha r) (hv (s r))
  -- the weighted identity τ B = ∑ a v d (τ - q)
  have hT : τ * ∑ r, a r * v (s r) * d r = ∑ r, a r * v (s r) * d r * (τ - q (s r)) := by
    have : ∑ r, a r * v (s r) * d r * (τ - q (s r)) =
        τ * ∑ r, a r * v (s r) * d r - ∑ r, a r * v (s r) * q (s r) * d r := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [this, hE, sub_zero]
  have hTnn : ∀ r, 0 ≤ a r * v (s r) * d r * (τ - q (s r)) := by
    intro r
    have := hav r
    by_cases hs : s r ∈ U <;> by_cases ht : t r ∈ U <;> simp only [hd, hs, ht, ite_true, ite_false]
    · simp
    · have : τ < q (s r) := (hmemU _).1 hs
      nlinarith
    · have : q (s r) ≤ τ := not_lt.1 fun h => hs ((hmemU _).2 h)
      nlinarith
    · simp
  by_cases hneg : ∃ r, s r ∈ U ∧ t r ∉ U
  · obtain ⟨r₀, hs₀, ht₀⟩ := hneg
    have hpos₀ : 0 < a r₀ * v (s r₀) * d r₀ * (τ - q (s r₀)) := by
      have := hav r₀
      have hτ : τ < q (s r₀) := (hmemU _).1 hs₀
      simp only [hd, hs₀, ht₀, ite_true, ite_false]
      nlinarith
    have hsum_pos : 0 < τ * ∑ r, a r * v (s r) * d r := by
      rw [hT]
      exact lt_of_lt_of_le hpos₀
        (Finset.single_le_sum (fun r _ => hTnn r) (mem_univ r₀))
    have hτ0 : 0 ≤ τ := by
      have : q (t r₀) ≤ τ := not_lt.1 fun h => ht₀ ((hmemU _).2 h)
      linarith [hqnn (t r₀)]
    have hB0 : 0 < ∑ r, a r * v (s r) * d r := by
      rcases hτ0.lt_or_eq with hτ | hτ
      · exact pos_of_mul_pos_right hsum_pos hτ.le
      · rw [← hτ, zero_mul] at hsum_pos
        exact absurd hsum_pos (lt_irrefl 0)
    rw [hB]
    exact ⟨hB0.le, fun _ _ => hB0⟩
  · push Not at hneg
    have hdnn : ∀ r, 0 ≤ a r * v (s r) * d r := by
      intro r
      have := hav r
      by_cases hs : s r ∈ U <;> by_cases ht : t r ∈ U <;>
        simp only [hd, hs, ht, ite_true, ite_false]
      · simp
      · exact absurd (hneg r hs) ht
      · linarith
      · simp
    rw [hB]
    refine ⟨Finset.sum_nonneg fun r _ => hdnn r, fun hne hnu => ?_⟩
    have hcross : ∃ r, ¬ (s r ∈ U ↔ t r ∈ U) := by
      by_contra hc
      push Not at hc
      rcases hconn U hc with h | h
      · rw [h] at hne
        exact Finset.not_nonempty_empty hne
      · obtain ⟨c, hc⟩ := hnu
        have : c ∈ U := h ▸ mem_univ c
        exact absurd ((hmemU c).1 this) (not_lt.2 hc)
    obtain ⟨r₀, hr₀⟩ := hcross
    have hs₀ : s r₀ ∉ U := fun hs => hr₀ ⟨fun _ => hneg r₀ hs, fun _ => hs⟩
    have ht₀ : t r₀ ∈ U := by
      by_contra ht
      exact hr₀ ⟨fun h => absurd h hs₀, fun h => absurd h ht⟩
    have hpos₀ : 0 < a r₀ * v (s r₀) * d r₀ := by
      simp only [hd, hs₀, ht₀, ite_true, ite_false]
      linarith [hav r₀]
    exact lt_of_lt_of_le hpos₀ (Finset.single_le_sum (fun r _ => hdnn r) (mem_univ r₀))

end Laplacian

/-! ### Abel summation over superlevel sets -/

section LayerCake

variable {K : Type*} [Fintype K]

omit [Fintype K] in
/-- Summation by parts over superlevel sets: if `b` has a nonnegative sum over every superlevel
set of `q` in `U`, and `g` is a monotone function of `q`, then `∑_{c ∈ U} b_c (g_c - g_{c₀}) ≥ 0`,
where `c₀` minimizes `q` on `U`. -/
private theorem layer_cake_nonneg (q b g : K → ℝ) (hg : ∀ c c', q c ≤ q c' → g c ≤ g c') :
    ∀ U : Finset K, (∀ τ, 0 ≤ ∑ c ∈ U.filter (fun c => τ < q c), b c) →
      ∀ c₀ ∈ U, (∀ c ∈ U, q c₀ ≤ q c) → 0 ≤ ∑ c ∈ U, b c * (g c - g c₀) := by
  classical
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hU c₀ hc₀ hmin
    set U' := U.filter (fun c => q c₀ < q c) with hU'
    have hsplit : ∑ c ∈ U, b c * (g c - g c₀) = ∑ c ∈ U', b c * (g c - g c₀) := by
      rw [hU', Finset.sum_filter]
      refine Finset.sum_congr rfl fun c hc => ?_
      split_ifs with h
      · rfl
      · have hqe : q c = q c₀ := le_antisymm (not_lt.1 h) (hmin c hc)
        have : g c = g c₀ := le_antisymm (hg _ _ hqe.le) (hg _ _ hqe.ge)
        rw [this, sub_self, mul_zero]
    rw [hsplit]
    rcases U'.eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty]
    obtain ⟨c₁, hc₁, hmin₁⟩ := U'.exists_min_image q hne
    have hsub : U' ⊂ U := by
      refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have := h hc₀
      simp [hU'] at this
    have hU'hyp : ∀ τ, 0 ≤ ∑ c ∈ U'.filter (fun c => τ < q c), b c := by
      intro τ
      have : U'.filter (fun c => τ < q c) = U.filter (fun c => max τ (q c₀) < q c) := by
        rw [hU', Finset.filter_filter]
        congr 1
        funext c
        simp only [max_lt_iff]
        exact propext and_comm
      rw [this]
      exact hU _
    have h1 := ih U' hsub hU'hyp c₁ hc₁ hmin₁
    have hc₁q : q c₀ < q c₁ := (Finset.mem_filter.1 hc₁).2
    have h2 : 0 ≤ (g c₁ - g c₀) * ∑ c ∈ U', b c :=
      mul_nonneg (sub_nonneg.2 (hg _ _ hc₁q.le)) (hU (q c₀))
    have : ∑ c ∈ U', b c * (g c - g c₀) =
        ∑ c ∈ U', b c * (g c - g c₁) + (g c₁ - g c₀) * ∑ c ∈ U', b c := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [this]
    exact add_nonneg h1 h2

/-- Summation by parts over superlevel sets, strict form: if `∑ b = 0`, `b` has a nonnegative sum
over every superlevel set of a nonconstant `q` and a positive sum over every proper nonempty one,
and `g` is a strictly monotone function of `q`, then `∑ b g > 0`. -/
private theorem layer_cake_pos (q b g : K → ℝ) (hg : ∀ c c', q c ≤ q c' → g c ≤ g c')
    (hgs : ∀ c c', q c < q c' → g c < g c') (hsum : ∑ c, b c = 0)
    (hnn : ∀ τ, 0 ≤ ∑ c ∈ univ.filter (fun c => τ < q c), b c)
    (hpos : ∀ τ, (univ.filter (fun c => τ < q c)).Nonempty → (∃ c, q c ≤ τ) →
      0 < ∑ c ∈ univ.filter (fun c => τ < q c), b c)
    (hnc : ∃ c c', q c ≠ q c') : 0 < ∑ c, b c * g c := by
  classical
  obtain ⟨c, c', hcc'⟩ := hnc
  have hne : (univ : Finset K).Nonempty := ⟨c, mem_univ c⟩
  obtain ⟨c₀, -, hmin⟩ := (univ : Finset K).exists_min_image q hne
  have hshift : ∑ x, b x * g x = ∑ x, b x * (g x - g c₀) := by
    have : ∑ x, b x * (g x - g c₀) = ∑ x, b x * g x - (∑ x, b x) * g c₀ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [this, hsum, zero_mul, sub_zero]
  rw [hshift]
  set U' := univ.filter (fun x => q c₀ < q x) with hU'
  have hsplit : ∑ x, b x * (g x - g c₀) = ∑ x ∈ U', b x * (g x - g c₀) := by
    rw [hU', Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    split_ifs with h
    · rfl
    · have hqe : q x = q c₀ := le_antisymm (not_lt.1 h) (hmin x hx)
      have : g x = g c₀ := le_antisymm (hg _ _ hqe.le) (hg _ _ hqe.ge)
      rw [this, sub_self, mul_zero]
  rw [hsplit]
  have hU'ne : U'.Nonempty := by
    by_cases h : q c₀ < q c
    · exact ⟨c, by simp [hU', h]⟩
    · have hc0 : q c = q c₀ := le_antisymm (not_lt.1 h) (hmin c (mem_univ c))
      refine ⟨c', ?_⟩
      simp only [hU', mem_filter, mem_univ, true_and]
      exact lt_of_le_of_ne (hmin c' (mem_univ c')) (fun h' => hcc' (hc0.trans h'))
  obtain ⟨c₁, hc₁, hmin₁⟩ := U'.exists_min_image q hU'ne
  have hU'hyp : ∀ τ, 0 ≤ ∑ x ∈ U'.filter (fun x => τ < q x), b x := by
    intro τ
    have : U'.filter (fun x => τ < q x) = univ.filter (fun x => max τ (q c₀) < q x) := by
      rw [hU', Finset.filter_filter]
      congr 1
      funext x
      simp only [max_lt_iff]
      exact propext and_comm
    rw [this]
    exact hnn _
  have h1 := layer_cake_nonneg q b g hg U' hU'hyp c₁ hc₁ hmin₁
  have hc₁q : q c₀ < q c₁ := (Finset.mem_filter.1 hc₁).2
  have h2 : 0 < (g c₁ - g c₀) * ∑ x ∈ U', b x :=
    mul_pos (sub_pos.2 (hgs _ _ hc₁q)) (hpos (q c₀) hU'ne ⟨c₀, le_rfl⟩)
  have : ∑ x ∈ U', b x * (g x - g c₀) =
      ∑ x ∈ U', b x * (g x - g c₁) + (g c₁ - g c₀) * ∑ x ∈ U', b x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [this]
  exact add_pos_of_nonneg_of_pos h1 h2

end LayerCake

/-! ### One class: the ratio of two positive equilibria is constant -/

section Ratio

variable {K R : Type*} [Fintype K] [DecidableEq K] [Fintype R] {s t : R → K}

/-- If `e ≥ 0` lies in the kernel of the Laplacian, `v > 0`, and `∑_c (lap v)_c g_c = 0` for a
strictly monotone function `g` of `e / v`, then `e / v` is constant. -/
private theorem div_const_of_lap {a : R → ℝ} (ha : ∀ r, 0 < a r)
    (hconn : ∀ U : Finset K, (∀ r, s r ∈ U ↔ t r ∈ U) → U = ∅ ∨ U = univ)
    {v e : K → ℝ} (hv : ∀ c, 0 < v c) (he : ∀ c, 0 ≤ e c) (hle : lap s t a e = 0)
    (g : K → ℝ) (hg : ∀ c c', e c / v c ≤ e c' / v c' → g c ≤ g c')
    (hgs : ∀ c c', e c / v c < e c' / v c' → g c < g c')
    (h0 : ∑ c, lap s t a v c * g c = 0) (c c' : K) : e c / v c = e c' / v c' := by
  classical
  by_contra hcc'
  have := layer_cake_pos (fun c => e c / v c) (lap s t a v) g hg hgs (sum_lap a v)
    (fun τ => (salt ha hv he hle hconn τ).1) (fun τ => (salt ha hv he hle hconn τ).2)
    ⟨c, c', hcc'⟩
  rw [h0] at this
  exact lt_irrefl 0 this

/-- Two positive vectors `u`, `v` with `lap u = α • lap v` and
`∑_c (lap v)_c log (u_c / v_c) = 0` have a constant ratio `u / v`, when the reaction graph is
connected and any two nonempty forward-closed sets of complexes meet. -/
private theorem ratio_const {a : R → ℝ} (ha : ∀ r, 0 < a r)
    (hconn : ∀ U : Finset K, (∀ r, s r ∈ U ↔ t r ∈ U) → U = ∅ ∨ U = univ)
    (htc : ∀ U U' : Finset K, U.Nonempty → U'.Nonempty → (∀ r, s r ∈ U → t r ∈ U) →
      (∀ r, s r ∈ U' → t r ∈ U') → (U ∩ U').Nonempty)
    {u v : K → ℝ} (hu : ∀ c, 0 < u c) (hv : ∀ c, 0 < v c) {α : ℝ}
    (huv : lap s t a u = α • lap s t a v)
    (htor : ∑ c, lap s t a v c * Real.log (u c / v c) = 0) (c c' : K) :
    u c / v c = u c' / v c' := by
  set w := u - α • v with hw
  have hlw : lap s t a w = 0 := by rw [hw, lap_sub_smul, huv, sub_self]
  have hrat : ∀ c, u c / v c = α + w c / v c := by
    intro c
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [(hv c).ne']
    ring
  have hpos : ∀ c, 0 < u c / v c := fun c => div_pos (hu c) (hv c)
  rcases nonneg_or_nonpos_of_lap_eq_zero ha htc hlw with hnn | hnp
  · have key := div_const_of_lap ha hconn hv hnn hlw (fun c => Real.log (u c / v c))
      (fun c c' h => Real.log_le_log (hpos c) (by rw [hrat, hrat]; linarith))
      (fun c c' h => Real.log_lt_log (hpos c) (by rw [hrat, hrat]; linarith))
      htor c c'
    rw [hrat, hrat, key]
  · have hnn : ∀ c, 0 ≤ (-w) c := fun c => by simp only [Pi.neg_apply]; linarith [hnp c]
    have hlw' : lap s t a (-w) = 0 := by rw [lap_neg, hlw, neg_zero]
    have hrat' : ∀ c, u c / v c = α - (-w) c / v c := by
      intro c
      rw [hrat]
      simp only [Pi.neg_apply, neg_div]
      ring
    have key := div_const_of_lap ha hconn hv hnn hlw' (fun c => -Real.log (u c / v c))
      (fun c c' h => neg_le_neg (Real.log_le_log (hpos c') (by rw [hrat', hrat']; linarith)))
      (fun c c' h => neg_lt_neg (Real.log_lt_log (hpos c') (by rw [hrat', hrat']; linarith)))
      (by simp only [mul_neg, Finset.sum_neg_distrib, htor, neg_zero]) c c'
    rw [hrat', hrat', key]

end Ratio

/-! ### Linkage classes -/

open MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork

section Concrete

variable {N} (θ : N.linkageGraph.ConnectedComponent)

/-- For a reaction `r` in linkage class `θ`, `sK θ r` is its source complex `N.src r.1`
viewed as an element of the support of `θ`. -/
def sK (r : {r // N.linkageClassOf r = θ}) : θ.supp :=
  ⟨⟨N.src r.1, src_mem_complexes r.1⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 r.2⟩

/-- For a reaction `r` in linkage class `θ`, `tK θ r` is its product complex `N.prod r.1`
viewed as an element of the support of `θ`. -/
def tK (r : {r // N.linkageClassOf r = θ}) : θ.supp :=
  ⟨⟨N.prod r.1, prod_mem_complexes r.1⟩,
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 ((linkageClassOf_prod r.1).trans r.2)⟩

variable {θ}

private theorem mk_sK {r : ρ} (c : θ.supp) (hr : N.src r = c.1.1) :
    sK θ ⟨r, linkageClassOf_eq_of_src_mem c.2 hr⟩ = c :=
  Subtype.ext (Subtype.ext hr)

private theorem mk_tK {r : ρ} (c : θ.supp) (hr : N.prod r = c.1.1) :
    tK θ ⟨r, linkageClassOf_eq_of_prod_mem c.2 hr⟩ = c :=
  Subtype.ext (Subtype.ext hr)

/-- Let `U` be a subset of the finitely many complexes of a linkage class `θ`. If the source
of each reaction in `θ` belongs to `U` exactly when its product does, then `U` is empty or
contains every complex of `θ`. -/
theorem class_hconn [Fintype θ.supp] (U : Finset θ.supp)
    (hU : ∀ r, sK θ r ∈ U ↔ tK θ r ∈ U) :
    U = ∅ ∨ U = Finset.univ := by
  classical
  rcases U.eq_empty_or_nonempty with h | ⟨c, hc⟩
  · exact .inl h
  refine .inr (Finset.eq_univ_of_forall fun c' => ?_)
  let P : (S → ℕ) → Prop := fun y => ∃ d ∈ U, d.1.1 = y
  have hP : ∀ y y', N.Reacts y y' → (P y ↔ P y') := by
    rintro y y' ⟨r, rfl, rfl⟩
    constructor
    · rintro ⟨d, hd, hdy⟩
      have hs := mk_sK d hdy.symm
      refine ⟨tK θ ⟨r, linkageClassOf_eq_of_src_mem d.2 hdy.symm⟩, (hU _).1 ?_, rfl⟩
      rw [hs]
      exact hd
    · rintro ⟨d, hd, hdy⟩
      have ht := mk_tK d hdy.symm
      refine ⟨sK θ ⟨r, linkageClassOf_eq_of_prod_mem d.2 hdy.symm⟩, (hU _).2 ?_, rfl⟩
      rw [ht]
      exact hd
  have hreach : N.linkageGraph.Reachable c.1 c'.1 :=
    SimpleGraph.ConnectedComponent.exact (c.2.trans c'.2.symm)
  obtain ⟨d, hd, hdc'⟩ := (reachable_imp_iff_of_reacts P hP hreach).1 ⟨c, hc, rfl⟩
  have : d = c' := Subtype.ext (Subtype.ext hdc')
  exact this ▸ hd

/-- Let `U` be a finite set of complexes of a linkage class `θ`. Suppose each reaction in `θ`
with source in `U` has its product in `U`. Then every directed reaction path in the network
starting at a complex of `U` ends at a complex of `U`, including paths of length zero. -/
theorem lift_reach (U : Finset θ.supp) (hU : ∀ r, sK θ r ∈ U → tK θ r ∈ U) {a b : S → ℕ}
    (h : Relation.ReflTransGen N.Reacts a b) : (∃ c ∈ U, c.1.1 = a) → ∃ d ∈ U, d.1.1 = b := by
  induction h with
  | refl => exact id
  | tail _ hbc ih =>
    intro ha
    obtain ⟨d, hd, hdm⟩ := ih ha
    obtain ⟨r, hr1, hr2⟩ := hbc
    have hs := mk_sK d (hr1.trans hdm.symm)
    refine ⟨tK θ ⟨r, linkageClassOf_eq_of_src_mem d.2 (hr1.trans hdm.symm)⟩, hU _ ?_, hr2⟩
    rw [hs]
    exact hd

/-- A nonempty forward-closed set of complexes of `θ` contains a terminal complex. -/
private theorem exists_terminal [Finite θ.supp] (U : Finset θ.supp) (hne : U.Nonempty)
    (hU : ∀ r, sK θ r ∈ U → tK θ r ∈ U) :
    ∃ c ∈ U, IsTerminalComplex N c.1.1 := by
  classical
  have := Fintype.ofFinite θ.supp
  let Reach : θ.supp → Finset θ.supp := fun c =>
    Finset.univ.filter fun d => Relation.ReflTransGen N.Reacts c.1.1 d.1.1
  obtain ⟨c, hc, hmin⟩ := U.exists_min_image (fun c => (Reach c).card) hne
  refine ⟨c, hc, fun c' hcc' => ?_⟩
  obtain ⟨d, hd, hdc'⟩ := lift_reach U hU hcc' ⟨c, hc, rfl⟩
  have hsub : Reach d ⊆ Reach c := by
    intro e he
    simp only [Reach, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact hcc'.trans (hdc' ▸ he)
  have heq := Finset.eq_of_subset_of_card_le hsub (hmin d hd)
  have hcmem : c ∈ Reach c := by simp [Reach, Relation.ReflTransGen.refl]
  rw [← heq] at hcmem
  simp only [Reach, Finset.mem_filter, Finset.mem_univ, true_and] at hcmem
  exact hdc' ▸ hcmem

/-- With one terminal strong linkage class in `θ`, two nonempty forward-closed sets of complexes
of `θ` meet. -/
private theorem class_htc [Finite θ.supp] [DecidableEq θ.supp]
    (hTθ : ∀ c ∈ θ.supp, ∀ c' ∈ θ.supp, IsTerminalComplex N c.1 → IsTerminalComplex N c'.1 →
      Relation.ReflTransGen N.Reacts c.1 c'.1)
    (U U' : Finset θ.supp) (hne : U.Nonempty) (hne' : U'.Nonempty)
    (hU : ∀ r, sK θ r ∈ U → tK θ r ∈ U) (hU' : ∀ r, sK θ r ∈ U' → tK θ r ∈ U') :
    (U ∩ U').Nonempty := by
  classical
  obtain ⟨c, hc, hct⟩ := exists_terminal U hne hU
  obtain ⟨c', hc', hc't⟩ := exists_terminal U' hne' hU'
  obtain ⟨d, hd, hdc'⟩ := lift_reach U hU (hTθ c.1 c.2 c'.1 c'.2 hct hc't) ⟨c, hc, rfl⟩
  have : d = c' := Subtype.ext (Subtype.ext hdc')
  exact ⟨c', Finset.mem_inter.2 ⟨this ▸ hd, hc'⟩⟩

/-- For finitely many species, `mono x c` is the monomial `∏_s x_s ^ c_s` at a complex `c`
of linkage class `θ`, with `c_s` the natural-number coefficient of species `s` in `c`.
The state `x` may be any real vector. -/
noncomputable def mono [Fintype S] (x : S → ℝ) (c : θ.supp) : ℝ := ∏ s, x s ^ c.1.1 s

/-- A positive state has positive monomial at every complex of the class. -/
theorem mono_pos [Fintype S] {x : S → ℝ} (hx : ∀ s, 0 < x s) (c : θ.supp) : 0 < mono x c :=
  Finset.prod_pos fun s _ => pow_pos (hx s) _

private theorem log_mono_div [Fintype S] {x y : S → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ s, 0 < y s)
    (c : θ.supp) :
    Real.log (mono x c / mono y c) = ∑ s, (c.1.1 s : ℝ) * (Real.log (x s) - Real.log (y s)) := by
  rw [Real.log_div (mono_pos hx c).ne' (mono_pos hy c).ne', mono, mono,
    Real.log_prod (fun s _ => pow_ne_zero _ (hx s).ne'),
    Real.log_prod (fun s _ => pow_ne_zero _ (hy s).ne'), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Real.log_pow, Real.log_pow]
  ring

/-- Let `θ` be a linkage class with finitely many complexes and reactions. Give each reaction
`r` in `θ` a real weight `a r` and each complex `c` in `θ` a real value `z c`, with no sign
restrictions. For each species `i`, the `i`-coordinate of the complex-composition map applied
to the class Laplacian of `z` is the sum of `a r * z (src r) * (prod r i - src r i)` over
reactions `r` in `θ`, with the difference taken in `ℝ`. -/
theorem sum_mul_lap [Fintype θ.supp] [DecidableEq θ.supp]
    [Fintype {r // N.linkageClassOf r = θ}] (a : {r // N.linkageClassOf r = θ} → ℝ)
    (z : θ.supp → ℝ) (i : S) :
    ∑ c, ((c.1.1 i : ℕ) : ℝ) * lap (sK θ) (tK θ) a z c =
      ∑ r, a r * z (sK θ r) * ((N.prod r.1 i : ℝ) - N.src r.1 i) := by
  unfold lap
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have : ∀ c : θ.supp, ((c.1.1 i : ℕ) : ℝ) *
      (a r * z (sK θ r) * ((if tK θ r = c then 1 else 0) - (if sK θ r = c then 1 else 0))) =
      a r * z (sK θ r) * ((if tK θ r = c then ((c.1.1 i : ℕ) : ℝ) else 0) -
        (if sK θ r = c then ((c.1.1 i : ℕ) : ℝ) else 0)) := by
    intro c
    split_ifs <;> ring
  simp_rw [this]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp [sK, tK]

open Classical in
/-- For a network with finitely many species and reactions, the `i`-coordinate of the
mass-action field of a linkage class `θ` at `x` with rates `k` is the sum over reactions `r`
in `θ` of `k r * (∏ s, x s ^ src r s) * (prod r i - src r i)`. The product is the monomial
of the source complex and the difference is taken in `ℝ`. The state and rates may be arbitrary
real vectors. -/
theorem linkageClassField_eq_sum [Fintype S] [Fintype ρ] (k : ρ → ℝ) (x : S → ℝ) (i : S) :
    N.linkageClassField θ k x i =
      ∑ r : {r // N.linkageClassOf r = θ},
        k r.1 * mono x (sK θ r) * ((N.prod r.1 i : ℝ) - N.src r.1 i) := by
  unfold linkageClassField
  rw [Finset.sum_subtype (Finset.univ.filter fun r => N.linkageClassOf r = θ)
    (p := fun r => N.linkageClassOf r = θ) (by simp)]
  rfl

/-- In a subspace of dimension at most one, of two vectors one is a multiple of the other. -/
private theorem smul_or_smul_of_finrank_le_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (P : Submodule ℝ V) (hP : Module.finrank ℝ P ≤ 1) {p₁ p₂ : V}
    (h₁ : p₁ ∈ P) (h₂ : p₂ ∈ P) : (∃ α : ℝ, p₁ = α • p₂) ∨ (∃ β : ℝ, p₂ = β • p₁) := by
  obtain ⟨v₀, hv₀⟩ := finrank_le_one_iff.1 hP
  obtain ⟨c₁, hc₁⟩ := hv₀ ⟨p₁, h₁⟩
  obtain ⟨c₂, hc₂⟩ := hv₀ ⟨p₂, h₂⟩
  have e₁ : p₁ = c₁ • (v₀ : V) := (congrArg Subtype.val hc₁).symm
  have e₂ : p₂ = c₂ • (v₀ : V) := (congrArg Subtype.val hc₂).symm
  by_cases hc : c₂ = 0
  · right
    exact ⟨0, by rw [e₂, hc, zero_smul, zero_smul]⟩
  · left
    refine ⟨c₁ / c₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hc]

/-- The toric identity: a vector annihilated by the complex-composition map is orthogonal to
`log (x ^ c / y ^ c)`. -/
private theorem sum_mul_log_mono_div [Fintype S] [Fintype θ.supp] (z : θ.supp → ℝ)
    (hz : ∀ i, ∑ c, ((c.1.1 i : ℕ) : ℝ) * z c = 0) {x y : S → ℝ} (hx : ∀ s, 0 < x s)
    (hy : ∀ s, 0 < y s) : ∑ c, z c * Real.log (mono x c / mono y c) = 0 := by
  simp_rw [log_mono_div hx hy, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := hz i
  calc ∑ c, z c * ((c.1.1 i : ℝ) * (Real.log (x i) - Real.log (y i)))
      = (∑ c, ((c.1.1 i : ℕ) : ℝ) * z c) * (Real.log (x i) - Real.log (y i)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
    _ = 0 := by rw [this, zero_mul]

/-- In a network with finitely many reactions, if the deficiency of a linkage class `θ` is at
most one, then so is the dimension of the intersection of the kernel of its complex-composition
map with the span of its incidence vectors `e_{tK θ r} - e_{sK θ r}`. -/
theorem finrank_ker_inf_le_one [Finite ρ] [Fintype θ.supp] [DecidableEq θ.supp]
    (hδθ : N.linkageClassDeficiency θ ≤ 1) :
    Module.finrank ℝ ↥(LinearMap.ker
        (Matrix.of fun i (c : θ.supp) => ((c.1.1 i : ℕ) : ℝ)).mulVecLin ⊓
      Submodule.span ℝ (Set.range fun r : {r // N.linkageClassOf r = θ} =>
        (Pi.single (tK θ r) 1 - Pi.single (sK θ r) 1 : θ.supp → ℝ))) ≤ 1 := by
  let G : SimpleGraph θ.supp := SimpleGraph.fromRel fun c c' => ∃ r, sK θ r = c ∧ tK θ r = c'
  have hG : ∀ c c', G.Adj c c' ↔
      c ≠ c' ∧ ∃ r, (sK θ r = c ∧ tK θ r = c') ∨ (sK θ r = c' ∧ tK θ r = c) := by
    intro c c'
    simp only [G, SimpleGraph.fromRel_adj, ← exists_or]
  have key := (N.linkageClassNetwork θ).card_sub_card_sub_finrank_eq_finrank_ker_inf
    (fun c : θ.supp => c.1.1) (sK θ) (tK θ) (fun r => rfl) (fun r => rfl) G hG
  have hpre : G.Preconnected := by
    intro c c'
    classical
    have h := class_hconn (Finset.univ.filter fun d => G.Reachable c d) (fun r => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases he : sK θ r = tK θ r
      · rw [he]
      · have hadj : G.Adj (sK θ r) (tK θ r) := (hG _ _).2 ⟨he, r, .inl ⟨rfl, rfl⟩⟩
        exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩)
    rcases h with h | h
    · have : c ∈ (Finset.univ.filter fun d => G.Reachable c d) := by simp
      rw [h] at this
      simp at this
    · have : c' ∈ (Finset.univ.filter fun d => G.Reachable c d) := by
        rw [h]
        exact Finset.mem_univ c'
      simpa using this
  have hcard : Nat.card G.ConnectedComponent = 1 := by
    have : Nonempty θ.supp := θ.nonempty_supp.to_subtype
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨hpre.subsingleton_connectedComponent, inferInstance⟩
  rw [hcard] at key
  have hδ' : (Nat.card θ.supp : ℤ) - 1 -
      Module.finrank ℝ (N.linkageClassStoichiometricSubspace θ) ≤ 1 := hδθ
  rw [Nat.card_eq_fintype_card] at hδ'
  have : (Module.finrank ℝ ↥(LinearMap.ker
        (Matrix.of fun i (c : θ.supp) => ((c.1.1 i : ℕ) : ℝ)).mulVecLin ⊓
      Submodule.span ℝ (Set.range fun r : {r // N.linkageClassOf r = θ} =>
        (Pi.single (tK θ r) 1 - Pi.single (sK θ r) 1 : θ.supp → ℝ))) : ℤ) ≤ 1 := by
    rw [← key]
    exact hδ'
  exact_mod_cast this

/-- **One linkage class.** Two positive states at which the field of a linkage class `θ`
vanishes have logarithms differing by a vector orthogonal to `𝒮_θ`, when `θ` has one terminal
strong linkage class and deficiency at most one. -/
private theorem class_orth [Fintype S] [Fintype ρ]
    (hTθ : ∀ c ∈ θ.supp, ∀ c' ∈ θ.supp, IsTerminalComplex N c.1 → IsTerminalComplex N c'.1 →
      Relation.ReflTransGen N.Reacts c.1 c'.1)
    (hδθ : N.linkageClassDeficiency θ ≤ 1) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {x y : S → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ s, 0 < y s)
    (hfx : N.linkageClassField θ k x = 0) (hfy : N.linkageClassField θ k y = 0) :
    ∀ v ∈ N.linkageClassStoichiometricSubspace θ,
      (fun s => Real.log (x s) - Real.log (y s)) ⬝ᵥ v = 0 := by
  classical
  have : Fintype θ.supp := Fintype.ofFinite _
  let a : {r // N.linkageClassOf r = θ} → ℝ := fun r => k r.1
  have ha : ∀ r, 0 < a r := fun r => hk r.1
  have hY : ∀ {z : S → ℝ}, N.linkageClassField θ k z = 0 →
      ∀ i, ∑ c, ((c.1.1 i : ℕ) : ℝ) * lap (sK θ) (tK θ) a (mono z) c = 0 := by
    intro z hz i
    rw [sum_mul_lap]
    have := congrFun hz i
    rw [linkageClassField_eq_sum] at this
    exact this
  have hmem : ∀ {z : S → ℝ}, N.linkageClassField θ k z = 0 →
      lap (sK θ) (tK θ) a (mono z) ∈ LinearMap.ker
        (Matrix.of fun i (c : θ.supp) => ((c.1.1 i : ℕ) : ℝ)).mulVecLin ⊓
      Submodule.span ℝ (Set.range fun r : {r // N.linkageClassOf r = θ} =>
        (Pi.single (tK θ r) 1 - Pi.single (sK θ r) 1 : θ.supp → ℝ)) := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.zero_apply]
      exact hY hz i
    · have : lap (sK θ) (tK θ) a (mono z) = ∑ r, (a r * mono z (sK θ r)) •
          (Pi.single (tK θ r) 1 - Pi.single (sK θ r) 1 : θ.supp → ℝ) := by
        funext c
        simp only [lap, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply,
          smul_eq_mul, eq_comm (a := c)]
      rw [SetLike.mem_coe, this]
      exact Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hcst : ∀ c c' : θ.supp, mono x c / mono y c = mono x c' / mono y c' := by
    rcases smul_or_smul_of_finrank_le_one _ (finrank_ker_inf_le_one hδθ) (hmem hfx) (hmem hfy)
      with ⟨α, hα⟩ | ⟨β, hβ⟩
    · exact ratio_const ha class_hconn (class_htc hTθ) (mono_pos hx) (mono_pos hy) hα
        (sum_mul_log_mono_div _ (hY hfy) hx hy)
    · intro c c'
      have := ratio_const ha class_hconn (class_htc hTθ) (mono_pos hy) (mono_pos hx) hβ
        (sum_mul_log_mono_div _ (hY hfx) hy hx) c c'
      rw [← inv_div, this, inv_div]
  have hlog : ∀ c c' : θ.supp,
      ∑ s, (c.1.1 s : ℝ) * (Real.log (x s) - Real.log (y s)) =
        ∑ s, (c'.1.1 s : ℝ) * (Real.log (x s) - Real.log (y s)) := by
    intro c c'
    rw [← log_mono_div hx hy, ← log_mono_div hx hy, hcst c c']
  intro v hv
  rw [linkageClassStoichiometricSubspace_eq] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r, rfl⟩ := hv
    have h1 : ∑ s, (Real.log (x s) - Real.log (y s)) * ((N.prod r.1 s : ℝ) - N.src r.1 s) =
        ∑ s, ((N.prod r.1 s : ℕ) : ℝ) * (Real.log (x s) - Real.log (y s)) -
          ∑ s, ((N.src r.1 s : ℕ) : ℝ) * (Real.log (x s) - Real.log (y s)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    simp only [dotProduct]
    rw [h1, sub_eq_zero]
    exact hlog (tK θ r) (sK θ r)
  | zero => simp
  | add u w _ _ hu hw => rw [dotProduct_add, hu, hw, add_zero]
  | smul c u _ hu => rw [dotProduct_smul, hu, smul_zero]

end Concrete

/-- **Deficiency-one theorem, uniqueness** (Feinberg 1987, Theorem 6.2.1). Let the network have
finitely many species (`[Fintype S]`), reactions (`[Fintype ρ]`) and linkage classes. Suppose
each linkage class contains just one terminal strong linkage class, every linkage-class
deficiency is at most one, and the linkage-class deficiencies sum to the deficiency of the
network. Then for all positive rate constants `k`, two positive steady states `x` and `y` of the
mass-action system whose difference lies in the stoichiometric subspace (the same positive
stoichiometric compatibility class) are equal.

Source: M. Feinberg, Chem. Eng. Sci. 42 (1987) 2229–2268, Theorem 6.2.1.

Source: M. D. Johnston, J. Math. Chem. 54 (2016) 1612–1631, Theorem 2.2 (arXiv:1602.08396v2), the
case of natural-number coefficients. -/
theorem eq_of_pos_steadyState [Fintype S] [Fintype ρ]
    (hT : OneTerminalClassPerLinkageClass N)
    [Fintype N.linkageGraph.ConnectedComponent] (hδ : ∀ θ, N.linkageClassDeficiency θ ≤ 1)
    (hsum : ∑ θ, N.linkageClassDeficiency θ = N.deficiency)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {x y : S → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ s, 0 < y s)
    (hxy : x - y ∈ N.stoichiometricSubspace) (hxe : N.massActionField k x = 0)
    (hye : N.massActionField k y = 0) :
    x = y := by
  have hdx := (massActionField_eq_zero_iff_of_sum_linkageClassDeficiency_eq hsum).1 hxe
  have hdy := (massActionField_eq_zero_iff_of_sum_linkageClassDeficiency_eq hsum).1 hye
  refine eq_of_sub_mem_log_orthogonal hx hy hxy fun v hv => ?_
  rw [stoichiometricSubspace_eq_iSup] at hv
  refine Submodule.iSup_induction _
    (motive := fun v => (fun s => Real.log (x s) - Real.log (y s)) ⬝ᵥ v = 0) hv
    (fun θ v hv => class_orth (hT θ).2 (hδ θ) hk hx hy (hdx θ) (hdy θ) v hv) (by simp)
    (fun u w hu hw => by rw [dotProduct_add, hu, hw, add_zero])

end WantedExt.Biology.Biophysics.DeficiencyOneTheoremWanted
