/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Coding.GoodLTC.BaseCodes.Agreement
public import MathlibExt.Combinatorics.Coding.TannerCode

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Tanner codes on expanding incidence structures are smooth

* `comp_port_mem_of_forall_isShortCheck`: a word orthogonal to every short check of a Tanner code
  that vanishes on a set `I` of coordinates has its local views in `C₀` at the vertices away
  from `I`.
* `isSmooth_code`: a variant of Lemma 3.11 of Dinur, Evra, Livne, Lubotzky and Mozes: on an
  expanding incidence structure, a Tanner code whose inner code has relative distance `δ₀` is
  smooth (`IsSmooth`). The closure of a set of vertices is
  `MathlibExt.Combinatorics.Coding.TannerCode.RegularIncidence.exists_closure`, a largest set
  satisfying the invariant of the iterative process of the source.

## References

* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*,
  arXiv:2207.11929, Definition 3.9 and Lemma 3.11.
-/

namespace MathlibExt.Combinatorics.GoodLTC.BaseCodes

open Finset MathlibExt.Combinatorics.Coding.TannerCode

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] {d : ℕ}
  (T : RegularIncidence ι V d)

/-- **Local views of words passing the short checks.** Let $T$ be a regular incidence structure of
degree $d$ with vertex set $V$, coordinate set $E$ and maps $p_v$, let
$C_0 \subseteq \mathbb{F}_2^d$ be a linear code, $x \in \mathbb{F}_2^E$, $I \subseteq E$ and $v$
a vertex none of whose attached coordinates lies in $I$. If $\sum_{e \in E} x_e k_e = 0$ for
every short check $k$ of degree $d$ of the Tanner code of $C_0$ on $T$ that vanishes on $I$, then
the local view $x \circ p_v = (x(p_v(t)))_{t < d}$ lies in $C_0$. -/
theorem comp_port_mem_of_forall_isShortCheck {C₀ : Submodule (ZMod 2) (Fin d → ZMod 2)}
    {x : ι → ZMod 2} {I : Finset ι} {v : V} (hvI : Disjoint (T.inc v) I)
    (hx : ∀ k, IsShortCheck (T.code C₀) d k → (∀ i ∈ I, k i = 0) → x ⬝ᵥ k = 0) :
    x ∘ T.port v ∈ C₀ := by
  classical
  by_contra h
  obtain ⟨φ, hφx, hφC⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  set a : Fin d → ZMod 2 := fun t => φ fun j => if t = j then 1 else 0 with ha
  have hφ : ∀ y, φ y = y ⬝ᵥ a := fun y => by
    rw [LinearMap.pi_apply_eq_sum_univ φ y]
    simp [dotProduct, ha]
  refine hφx ?_
  rw [hφ, ← T.dotProduct_liftCheck]
  refine hx _ ⟨fun c hc => ?_, T.hammingNorm_liftCheck_le v a⟩ fun i hi => ?_
  · rw [T.dotProduct_liftCheck, ← hφ]
    exact LinearMap.le_ker_iff_map.mpr hφC ((T.mem_code).mp hc v)
  · exact T.liftCheck_apply_eq_zero a (Finset.disjoint_right.mp hvI hi)

/-- **Tanner codes on expanding incidence structures are smooth.** Let $d \ge 1$, $\delta_0 > 0$ and
$\mu \le \delta_0 d / 4$, let $T$ be a regular incidence structure of degree $d$ that expands with
parameter $\mu$, and let $C_0 \subseteq \mathbb{F}_2^d$ be a linear code whose nonzero codewords
all have Hamming weight at least $\delta_0 d$. Then the Tanner code of $C_0$ on $T$ is smooth with
parameters $(d, \delta_0 / (16 d), 4 d, \delta_0^2 / 8)$.

Source's version: Lemma 3.11 of the source takes $\alpha = \delta_0 / (8 d)$ and assumes that its
graph has spectral expansion $\lambda < \delta_0 / 4$; here the second parameter is
$\delta_0 / (16 d)$, and expansion is the bound on coordinate counts above, with
$\mu \le \delta_0 d / 4$.

Source: after Lemma 3.11 of I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally
testable codes*, arXiv:2207.11929v1. -/
theorem isSmooth_code {μ : ℝ} (hE : T.Expands μ)
    {C₀ : Submodule (ZMod 2) (Fin d → ZMod 2)} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hd : 0 < d)
    (hμ : μ ≤ δ₀ * d / 4) (hC₀ : ∀ c ∈ C₀, c ≠ 0 → δ₀ * d ≤ hammingNorm c) :
    IsSmooth (T.code C₀) d (δ₀ / (16 * d)) (4 * d) (δ₀ ^ 2 / 8) := by
  classical
  intro I hI
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hNn : 2 * (Fintype.card ι : ℝ) = d * Fintype.card V := by exact_mod_cast T.two_mul_card
  -- the vertices met by `I`, and their closure `U`
  set U₀ := univ.filter fun v => ∃ e ∈ I, e ∈ T.inc v with hU₀
  have hU₀I : U₀.card ≤ 2 * I.card := by
    have : U₀ ⊆ I.biUnion T.ends := fun v hv => by
      obtain ⟨e, he, hev⟩ := (mem_filter.mp hv).2
      exact mem_biUnion.mpr ⟨e, he, T.mem_ends.mpr hev⟩
    refine (card_le_card this).trans (card_biUnion_le.trans (le_of_eq ?_))
    rw [sum_congr rfl fun e _ => T.card_ends_eq e, sum_const, smul_eq_mul, mul_comm]
  have hU₀n : (U₀.card : ℝ) ≤ δ₀ * Fintype.card V / 16 := by
    have h1 : (U₀.card : ℝ) ≤ 2 * I.card := by exact_mod_cast hU₀I
    calc (U₀.card : ℝ) ≤ 2 * I.card := h1
      _ ≤ 2 * (δ₀ / (16 * d) * Fintype.card ι) := by gcongr
      _ = δ₀ / (16 * d) * (2 * Fintype.card ι) := by ring
      _ = δ₀ * Fintype.card V / 16 := by rw [hNn]; field_simp
  have hsmall : 2 * d * U₀.card / Fintype.card V + μ < δ₀ / 2 * d := by
    have h1 : 2 * d * (U₀.card : ℝ) / Fintype.card V ≤ δ₀ * d / 8 := by
      rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card V)).lt_or_eq with hn | hn
      · rw [div_le_iff₀ hn]
        nlinarith
      · rw [← hn, div_zero]; positivity
    nlinarith
  obtain ⟨U, hU₀U, hUc, hUv⟩ :=
    T.exists_closure hE (by positivity : 0 < δ₀ / 2) hd U₀ hsmall
  refine ⟨T.touching U, fun e he => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨v, hv⟩ := T.exists_mem_inc e
    exact mem_filter.mpr ⟨mem_univ _, v, hU₀U (mem_filter.mpr ⟨mem_univ _, e, he, hv⟩), hv⟩
  · have := T.card_touching_le U
    have h : (T.touching U).card ≤ 4 * d * I.card := by
      calc (T.touching U).card ≤ d * U.card := this
        _ ≤ d * (2 * (2 * I.card)) := Nat.mul_le_mul_left _ (hUc.trans (by omega))
        _ = 4 * d * I.card := by ring
    exact_mod_cast h
  -- the support `S` of `x` outside the closure, and the vertices `R` it meets
  set S := univ.filter fun e => e ∉ T.touching U ∧ x e ≠ 0 with hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · left
    intro i hi
    by_contra hxi
    have : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi, hxi⟩
    rw [hSe] at this
    exact absurd this (notMem_empty _)
  right
  set R := univ.filter fun v => (T.inc v ∩ S).Nonempty with hR
  have hRv : ∀ v ∈ R, δ₀ * d / 2 ≤ ((T.inc v ∩ S).card : ℝ) := by
    intro v hv
    obtain ⟨e, he⟩ := (mem_filter.mp hv).2
    have hvU : v ∉ U := fun h => by
      have := (mem_filter.mp (mem_inter.mp he).2).2.1
      exact this (mem_filter.mpr ⟨mem_univ _, v, h, (mem_inter.mp he).1⟩)
    have hvI : Disjoint (T.inc v) I := by
      rw [disjoint_left]
      intro e' he' he'I
      exact hvU (hU₀U (mem_filter.mpr ⟨mem_univ _, e', he'I, he'⟩))
    have hy := comp_port_mem_of_forall_isShortCheck T hvI hx
    have hy0 : x ∘ T.port v ≠ 0 := by
      obtain ⟨t, ht⟩ := T.mem_inc.mp (mem_inter.mp he).1
      intro h0
      have := congrFun h0 t
      simp only [Function.comp_apply, ht, Pi.zero_apply] at this
      exact (mem_filter.mp (mem_inter.mp he).2).2.2 this
    have hw := hC₀ _ hy hy0
    rw [← T.card_filter_inc_ne_zero] at hw
    have hsub : ((T.inc v).filter fun e => x e ≠ 0) ⊆
        (T.inc v ∩ S) ∪ (T.inc v ∩ T.touching U) := by
      intro e he
      obtain ⟨hev, hxe⟩ := mem_filter.mp he
      by_cases heJ : e ∈ T.touching U
      · exact mem_union_right _ (mem_inter.mpr ⟨hev, heJ⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨hev, mem_filter.mpr ⟨mem_univ _, heJ, hxe⟩⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h1' : (((T.inc v).filter fun e => x e ≠ 0).card : ℝ) ≤
        (T.inc v ∩ S).card + (T.inc v ∩ T.touching U).card := by exact_mod_cast h1
    have h2 := hUv v hvU
    linarith
  have hsum : (R.card : ℝ) * (δ₀ * d / 2) ≤ 2 * S.card := by
    have h := T.sum_card_inc_inter S
    have h' : (2 * S.card : ℝ) = ∑ v, ((T.inc v ∩ S).card : ℝ) := by exact_mod_cast h.symm
    rw [h']
    calc (R.card : ℝ) * (δ₀ * d / 2) = ∑ v ∈ R, δ₀ * d / 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ R, ((T.inc v ∩ S).card : ℝ) := sum_le_sum hRv
      _ ≤ ∑ v, ((T.inc v ∩ S).card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  have hexp := hE S R fun e he v hv => mem_filter.mpr ⟨mem_univ _, e, mem_inter.mpr ⟨hv, he⟩⟩
  obtain ⟨e₀, he₀⟩ := hSne
  obtain ⟨v₀, hv₀⟩ := T.exists_mem_inc e₀
  have hRpos : (0 : ℝ) < R.card := by
    have : 0 < R.card :=
      card_pos.mpr ⟨v₀, mem_filter.mpr ⟨mem_univ _, e₀, mem_inter.mpr ⟨hv₀, he₀⟩⟩⟩
    exact_mod_cast this
  have hnpos : (0 : ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    exact_mod_cast this
  -- expansion makes `R` a constant fraction of the vertices
  have hRn : δ₀ * Fintype.card V / 4 ≤ R.card := by
    have h1 : (R.card : ℝ) * (δ₀ * d / 2) ≤ R.card * (d * R.card / Fintype.card V + μ) := by
      have : (d : ℝ) * R.card ^ 2 / Fintype.card V + μ * R.card =
          R.card * (d * R.card / Fintype.card V + μ) := by ring
      linarith
    have h2 := le_of_mul_le_mul_left h1 hRpos
    have h3 : δ₀ * d / 4 ≤ d * R.card / Fintype.card V := by linarith
    rw [le_div_iff₀ hnpos] at h3
    nlinarith
  have : δ₀ ^ 2 / 8 * Fintype.card ι = δ₀ ^ 2 / 16 * (d * Fintype.card V) := by
    rw [← hNn]; ring
  rw [this]
  nlinarith

end MathlibExt.Combinatorics.GoodLTC.BaseCodes

end
