/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassPValues
import MathlibExt.Analysis.SpecialFunctions.Elliptic.Liouville
import MathlibExt.Analysis.SpecialFunctions.Elliptic.DiscriminantNeZero
import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassCurveUniformizationMetric
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Products of translates of half periods

Let `b` preserve a period lattice and fix each half-period modulo that lattice. Choose one
representative of each nonzero pair `±v` in the kernel. For a half-period `u` we form a
product with the factor at `u` once and the factors at `u + v` twice. Comparing the orders
of these products for two different half-periods gives the rational coordinate formula
`legendre_product`. Its differential equation is `legendre_differential`.

`multiplier_lattice` constructs such a lattice for a nonreal quadratic integer of odd norm
`q` whose trace is congruent to `q + 1` modulo four. These proofs are derived here.
-/

open Complex Filter Topology
open MathlibExt.Analysis.SpecialFunctions.Elliptic.Liouville

namespace MetaMathlibExt.LegendrePeriods

noncomputable section

variable {L : PeriodPair} {z u w b : ℂ} {d : ℕ}

private lemma order_half (hz : z ∉ L.lattice) (ht : 2 * z ∈ L.lattice) :
    meromorphicOrderAt (fun y ↦ L.weierstrassP y - L.weierstrassP z) z = 2 := by
  let f := L.weierstrassP
  let c := f z
  let g := fun y ↦ 4 * (f y ^ 2 + c * f y + c ^ 2) - L.g₂
  have ha : AnalyticAt ℂ f z := L.analyticOnNhd_weierstrassP z hz
  have hd : deriv f z = 0 := by
    rw [show deriv f = L.derivWeierstrassP from L.deriv_weierstrassP]
    exact (L.derivWeierstrassP_eq_zero_iff hz).mpr ht
  have hc : 4 * c ^ 3 - L.g₂ * c - L.g₃ = 0 := by
    rw [← L.derivWeierstrassP_sq z hz, ← L.deriv_weierstrassP]
    exact congrArg (· ^ 2) hd |>.trans (zero_pow two_ne_zero)
  have hg : g z ≠ 0 := by
    intro h
    have h₂ : L.g₂ = 12 * c ^ 2 := by
      change 4 * (c ^ 2 + c * c + c ^ 2) - L.g₂ = 0 at h
      linear_combination -h
    have h₃ : L.g₃ = -8 * c ^ 3 := by rw [h₂] at hc; linear_combination -hc
    exact L.discriminant_ne_zero (by rw [h₂, h₃]; ring)
  have he : (deriv f) ^ 2 =ᶠ[𝓝 z] (fun y ↦ f y - f z) * g := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with y hy
    change deriv f y ^ 2 = (f y - c) * (4 * (f y ^ 2 + c * f y + c ^ 2) - L.g₂)
    rw [show deriv f = L.derivWeierstrassP from L.deriv_weierstrassP,
      L.derivWeierstrassP_sq y hy]
    change 4 * f y ^ 3 - L.g₂ * f y - L.g₃ = _
    linear_combination hc
  have hg' : AnalyticAt ℂ g z := by unfold g; fun_prop
  have ho := analyticOrderAt_congr he
  have hs : AnalyticAt ℂ (fun y ↦ f y - f z) z := ha.sub analyticAt_const
  rw [analyticOrderAt_pow (hf := ha.deriv), nsmul_eq_mul, analyticOrderAt_mul hs hg',
    hg'.analyticOrderAt_eq_zero.mpr hg, add_zero, ← ha.analyticOrderAt_deriv_add_one] at ho
  have hn : analyticOrderAt (deriv f) z ≠ ⊤ := by
    intro htop
    apply L.meromorphicOrderAt_weierstrassP_sub_ne_top (f z) z
    change meromorphicOrderAt (fun y ↦ f y - f z) z = ⊤
    rw [hs.meromorphicOrderAt_eq, ← ha.analyticOrderAt_deriv_add_one,
      htop, top_add]; rfl
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hn
  rw [← hn] at ho
  have hn' : n = 1 := by
    have h : 2 * n = n + 1 := by
      apply Nat.cast_injective (R := ℕ∞)
      push_cast
      simpa using! ho
    omega
  change meromorphicOrderAt (fun y ↦ f y - f z) z = 2
  rw [hs.meromorphicOrderAt_eq, ← ha.analyticOrderAt_deriv_add_one,
    ← hn, hn']
  rfl

private lemma order_simple (hz : z ∉ L.lattice) (ht : 2 * z ∉ L.lattice) :
    meromorphicOrderAt (fun y ↦ L.weierstrassP y - L.weierstrassP z) z = 1 := by
  have h := L.analyticOnNhd_weierstrassP z hz
  have hd : deriv L.weierstrassP z ≠ 0 := by rwa [L.deriv_weierstrassP,
    Ne, L.derivWeierstrassP_eq_zero_iff hz]
  rw [(L.analyticAt_weierstrassP_sub (L.weierstrassP z) hz).meromorphicOrderAt_eq,
    h.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd]
  rfl

private lemma order_regular (hz : z ∉ L.lattice) {c : ℂ} (h : L.weierstrassP z ≠ c) :
    meromorphicOrderAt (fun y ↦ L.weierstrassP y - c) z = 0 := by
  have h' := L.analyticAt_weierstrassP_sub c hz
  rw [h'.meromorphicOrderAt_eq, h'.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr h)]
  rfl

private def deltaP (L : PeriodPair) (u : ℂ) : ℂ → ℂ :=
  fun z ↦ L.weierstrassP z - L.weierstrassP u

private def branches (L : PeriodPair) (v : Fin d → ℂ) (u : ℂ) : ℂ → ℂ :=
  deltaP L u * (∏ i : Fin d, deltaP L (u + v i)) ^ 2

private lemma good_shift (hu : u ∉ L.lattice) (hbu : b * u - u ∈ L.lattice)
    (hb : ∀ z ∈ L.lattice, b * z ∈ L.lattice) {x : ℂ} (hbx : b * x ∈ L.lattice) :
    u + x ∉ L.lattice := by
  intro h
  apply hu
  have ht := sub_mem (sub_mem (hb _ h) hbx) hbu
  rwa [mul_add, add_sub_cancel_right, sub_sub_cancel] at ht

private lemma translate_eq (hu : 2 * u ∈ L.lattice) (hz : z ∉ L.lattice)
    {x : ℂ} (hx : u + x ∉ L.lattice) :
    L.weierstrassP z = L.weierstrassP (u + x) ↔
      z - u - x ∈ L.lattice ∨ z - u + x ∈ L.lattice := by
  rw [L.weierstrassP_eq_weierstrassP_iff hz hx,
    show u + x - z = -(z - u - x) by ring, neg_mem_iff,
    show u + x + z = z - u + x + 2 * u by ring, add_mem_cancel_right hu]

private lemma half_eq (hu : u ∉ L.lattice) (hu2 : 2 * u ∈ L.lattice)
    (hz : z ∉ L.lattice) : L.weierstrassP z = L.weierstrassP u ↔ z - u ∈ L.lattice := by
  simpa using translate_eq hu2 hz (x := 0) (by simpa using hu)

private lemma delta_mer (L : PeriodPair) (u z : ℂ) : MeromorphicAt (deltaP L u) z :=
  (L.isEllipticFunction_weierstrassP_sub _).meromorphic _

private lemma branches_mer (L : PeriodPair) (v : Fin d → ℂ) (u z : ℂ) :
    MeromorphicAt (branches L v u) z :=
  (delta_mer L u z).mul ((MeromorphicAt.prod fun _ _ ↦ delta_mer L _ z).pow 2)

open Classical in
private lemma branches_order (v : Fin d → ℂ) (hb : ∀ z ∈ L.lattice, b * z ∈ L.lattice)
    (hfix : ∀ z : ℂ, 2 * z ∈ L.lattice → b * z - z ∈ L.lattice)
    (hv : ∀ i, v i ∉ L.lattice ∧ b * v i ∈ L.lattice)
    (hf : ∀ y ∉ L.lattice, b * y ∈ L.lattice →
      ∃! i : Fin d, y - v i ∈ L.lattice ∨ y + v i ∈ L.lattice)
    (hu : u ∉ L.lattice) (hu2 : 2 * u ∈ L.lattice) (z : ℂ) :
    meromorphicOrderAt (branches L v u) z =
      if z ∈ L.lattice then -2 + (2 : ℕ) * ((d : ℕ) • (-2 : WithTop ℤ))
      else if b * z - u ∈ L.lattice then 2 else 0 := by
  have hbu := hfix u hu2
  have hs (i) := good_shift hu hbu hb (hv i).2
  have hme (i : Fin d) (_ : i ∈ Finset.univ) := delta_mer L (u + v i) z
  rw [branches, meromorphicOrderAt_mul (delta_mer L u z) ((MeromorphicAt.prod hme).pow 2),
    meromorphicOrderAt_pow (hf := MeromorphicAt.prod hme), meromorphicOrderAt_prod hme]
  split_ifs with hz hzu
  · unfold deltaP
    simp only [L.meromorphicOrderAt_weierstrassP_sub_of_mem _ hz, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
  · have hm : b * (z - u) ∈ L.lattice := by
      rw [mul_sub, show b * z - b * u = (b * z - u) - (b * u - u) by ring]
      exact sub_mem hzu hbu
    by_cases hz' : z - u ∈ L.lattice
    · have ht : 2 * z ∈ L.lattice := by
        have hh := add_mem (add_mem hz' hz') hu2
        rwa [show z - u + (z - u) + 2 * u = 2 * z by ring] at hh
      have he : meromorphicOrderAt (deltaP L u) z = 2 := by
        unfold deltaP; rw [← (half_eq hu hu2 hz).mpr hz']; exact order_half hz ht
      have hn (i) : L.weierstrassP z ≠ L.weierstrassP (u + v i) := by
        rw [Ne, translate_eq hu2 hz (hs i)]
        rintro (h | h)
        · exact (hv i).1 (by simpa using sub_mem hz' h)
        · exact (hv i).1 (by simpa using sub_mem h hz')
      rw [he]
      have he' (i : Fin d) (_ : i ∈ Finset.univ) :
          meromorphicOrderAt (deltaP L (u + v i)) z = 0 := order_regular hz (hn i)
      rw [Finset.sum_eq_zero he']; simp
    · have ht : 2 * z ∉ L.lattice := by
        intro h; exact hz' (by simpa using sub_mem hzu (hfix z h))
      obtain ⟨i, hi, huniq⟩ := hf _ hz' hm
      have he : meromorphicOrderAt (deltaP L u) z = 0 :=
        order_regular hz (mt (half_eq hu hu2 hz).mp hz')
      rw [he, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · have hei : meromorphicOrderAt (deltaP L (u + v i)) z = 1 := by
          unfold deltaP; rw [← (translate_eq hu2 hz (hs i)).mpr hi]; exact order_simple hz ht
        rw [hei]; norm_num
      · intro j _ hj
        exact order_regular hz (fun h ↦ hj (huniq j ((translate_eq hu2 hz (hs j)).mp h)))
  · have hn (x : ℂ) (hx : b * x ∈ L.lattice) :
        meromorphicOrderAt (deltaP L (u + x)) z = 0 := by
      apply order_regular hz
      rw [Ne, translate_eq hu2 hz (good_shift hu hbu hb hx)]
      rintro (h | h) <;> apply hzu
      · have hh := add_mem (add_mem (hb _ h) hx) hbu
        rwa [show b * (z - u - x) + b * x + (b * u - u) = b * z - u by ring] at hh
      · have hh := add_mem (sub_mem (hb _ h) hx) hbu
        rwa [show b * (z - u + x) - b * x + (b * u - u) = b * z - u by ring] at hh
    rw [Finset.sum_eq_zero (fun i _ ↦ hn (v i) (hv i).2)]
    simpa using hn 0 (by simp)

private lemma multiplier_mer (L : PeriodPair) (b u z : ℂ) :
    MeromorphicAt (deltaP L u ∘ (b * ·)) z :=
  (delta_mer L u (b * z)).comp_analyticAt (by fun_prop)

open Classical in
private lemma multiplier_order (hb : b ≠ 0) (hu : u ∉ L.lattice) (hu2 : 2 * u ∈ L.lattice)
    (z : ℂ) : meromorphicOrderAt (deltaP L u ∘ (b * ·)) z =
      if b * z ∈ L.lattice then -2 else if b * z - u ∈ L.lattice then 2 else 0 := by
  rw [meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simpa using hb)]
  unfold deltaP
  split_ifs with h h'
  · exact L.meromorphicOrderAt_weierstrassP_sub_of_mem _ h
  · rw [← (half_eq hu hu2 h).mpr h']
    apply order_half h
    simpa only [show 2 * (b * z - u) + 2 * u = 2 * (b * z) by ring] using
      add_mem (show 2 * (b * z - u) ∈ L.lattice by rw [two_mul]; exact add_mem h' h') hu2
  · exact order_regular h (mt (half_eq hu hu2 h).mp h')

private lemma limit_ratio {f : ℂ → ℂ} (h : Tendsto f (𝓝[≠] 0) (Bornology.cobounded ℂ))
    (r s : ℂ) : Tendsto (fun y ↦ (f y - r) / (f y - s)) (𝓝[≠] 0) (𝓝 1) := by
  have hi : Tendsto (fun y ↦ (f y)⁻¹) (𝓝[≠] 0) (𝓝 0) := tendsto_inv₀_cobounded.comp h
  have hne : ∀ᶠ y in 𝓝[≠] (0 : ℂ), f y ≠ 0 := h.eventually (Bornology.eventually_ne_cobounded 0)
  have hh (a : ℂ) : Tendsto (fun y ↦ 1 - a * (f y)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (hi.const_mul a)
  have hr := (hh r).div (hh s) one_ne_zero
  rw [div_one] at hr
  apply hr.congr'
  filter_upwards [hne] with x hx
  have e (a : ℂ) : 1 - a * (f x)⁻¹ = (f x - a) / f x := by
    rw [sub_div, div_self hx, div_eq_mul_inv]
  simp only [Pi.div_apply, e, div_div_div_cancel_right₀ hx]

private lemma limit_branches (L : PeriodPair) (v : Fin d → ℂ) (u w : ℂ) :
    Tendsto (branches L v u / branches L v w) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto L.weierstrassP (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
    rw [tendsto_cobounded_iff_meromorphicOrderAt_neg (L.meromorphic_weierstrassP 0),
      L.order_weierstrassP 0 (zero_mem _)]
    norm_cast
  have ha := tendsto_finsetProd (a := fun _ : Fin d ↦ (1 : ℂ))
    (f := fun i ↦ deltaP L (u + v i) / deltaP L (w + v i)) Finset.univ
    (fun i _ ↦ limit_ratio h _ _)
  have hc : Tendsto (deltaP L u / deltaP L w) (𝓝[≠] 0) (𝓝 1) := limit_ratio h _ _
  have he := hc.mul (ha.pow 2)
  simp only [Pi.div_apply, Finset.prod_div_distrib, Finset.prod_const_one, one_pow,
    mul_one, div_pow, div_mul_div_comm] at he
  simpa only [branches, Pi.div_def, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply] using he

private lemma branches_periodic (v : Fin d → ℂ) (u : ℂ) (l : L.lattice) (z : ℂ) :
    branches L v u (z + l) = branches L v u z := by
  simp only [branches, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, deltaP,
    L.weierstrassP_add_coe]

private lemma product_relation (v : Fin d → ℂ) (hb0 : b ≠ 0)
    (hb : ∀ z ∈ L.lattice, b * z ∈ L.lattice)
    (hfix : ∀ z : ℂ, 2 * z ∈ L.lattice → b * z - z ∈ L.lattice)
    (hv : ∀ i, v i ∉ L.lattice ∧ b * v i ∈ L.lattice)
    (hf : ∀ y ∉ L.lattice, b * y ∈ L.lattice →
      ∃! i : Fin d, y - v i ∈ L.lattice ∨ y + v i ∈ L.lattice)
    (hu : u ∉ L.lattice) (hu2 : 2 * u ∈ L.lattice)
    (hw : w ∉ L.lattice) (hw2 : 2 * w ∈ L.lattice) :
    ∀ c : ℂ, ∀ᶠ z in 𝓝[≠] c,
      branches L v u z * deltaP L w (b * z) = branches L v w z * deltaP L u (b * z) := by
  classical
  let T := fun r s ↦ branches L v r * (deltaP L s ∘ (b * ·))
  have hm (r s z : ℂ) : MeromorphicAt (T r s) z :=
    (branches_mer L v r z).mul (multiplier_mer L b s z)
  have hper (r s : ℂ) (l : L.lattice) (z : ℂ) : T r s (z + l) = T r s z := by
    have hp := L.weierstrassP_add_coe (b * z) ⟨b * l, hb l l.2⟩
    simp only [T, Pi.mul_apply, Function.comp_apply, branches_periodic, mul_add, deltaP]
    rw [show L.weierstrassP (b * z + b * l) = L.weierstrassP (b * z) from hp]
  let R := T u w / T w u
  have hR : L.IsEllipticFunction R := by
    refine ⟨fun z ↦ (hm u w z).div (hm w u z), fun l z ↦ ?_⟩
    simp only [R, Pi.div_apply, hper]
  have ho (z : ℂ) : 0 ≤ meromorphicOrderAt R z := by
    have hp (r : ℂ) (hr : r ∉ L.lattice) (hr2 : 2 * r ∈ L.lattice)
        (hz : b * z ∈ L.lattice) : b * z - r ∉ L.lattice :=
      fun h ↦ hr (by simpa using sub_mem hz h)
    have eq : meromorphicOrderAt (T u w) z = meromorphicOrderAt (T w u) z := by
      unfold T
      rw [meromorphicOrderAt_mul (branches_mer ..) (multiplier_mer ..),
        meromorphicOrderAt_mul (branches_mer ..) (multiplier_mer ..),
        branches_order v hb hfix hv hf hu hu2, branches_order v hb hfix hv hf hw hw2,
        multiplier_order hb0 hu hu2, multiplier_order hb0 hw hw2]
      by_cases hz : b * z ∈ L.lattice
      · simp [hz, hp _ hu hu2 hz, hp _ hw hw2 hz]
      · have hn : z ∉ L.lattice := fun h ↦ hz (hb z h)
        simp only [hz, hn, ite_false]; exact add_comm _ _
    have ne : meromorphicOrderAt (T w u) z ≠ ⊤ := by
      have he (r : ℂ) : ∀ᶠ y in 𝓝[≠] z, deltaP L r y ≠ 0 :=
        (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (delta_mer L r z)).mp
          (L.meromorphicOrderAt_weierstrassP_sub_ne_top _ _)
      have hg : ∀ᶠ y in 𝓝[≠] z, (deltaP L u ∘ (b * ·)) y ≠ 0 := by
        rw [← meromorphicOrderAt_ne_top_iff_eventually_ne_zero (multiplier_mer ..),
          multiplier_order hb0 hu hu2]; split_ifs <;> norm_cast
      rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm ..)]
      filter_upwards [he w, hg, eventually_all.mpr (fun i ↦ he (w + v i))] with y hy hg' hi
      simp only [T, branches, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
      exact mul_ne_zero (mul_ne_zero hy (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
        fun i _ ↦ hi i))) hg'
    obtain ⟨m, hm'⟩ := WithTop.ne_top_iff_exists.mp ne
    rw [show R = T u w * (T w u)⁻¹ from div_eq_mul_inv _ _,
      meromorphicOrderAt_mul (hm ..) (hm w u z).inv, meromorphicOrderAt_inv, eq, ← hm']
    norm_cast; simp
  obtain ⟨c, hc⟩ := exists_eventuallyEq_const_of_nonneg_order L R hR ho
  have ht : Tendsto (L.weierstrassP ∘ (b * ·)) (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
    rw [tendsto_cobounded_iff_meromorphicOrderAt_neg
      ((L.meromorphic_weierstrassP _).comp_analyticAt (by fun_prop)),
      meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simpa using hb0), mul_zero,
      L.order_weierstrassP 0 (zero_mem _)]
    norm_cast
  have hlim : Tendsto R (𝓝[≠] 0) (𝓝 1) := by
    have e := (limit_branches L v u w).mul (limit_ratio ht (L.weierstrassP w) (L.weierstrassP u))
    simpa only [R, T, Pi.div_def, Pi.mul_apply, Function.comp_apply, deltaP,
      div_mul_div_comm, one_mul] using e
  have hc1 : c = 1 := (tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds (hc 0)).symm
  intro a
  filter_upwards [hc a] with z hz
  have h : T u w z / T w u z = 1 := hz.trans hc1
  have hn : T w u z ≠ 0 := by intro e; simp [e] at h
  exact (div_eq_one_iff_eq hn).mp h

open Polynomial

private lemma branches_scaled (u : ℂ) (v : Fin d → ℂ) (x : ℂ → ℂ) (s : ℂ)
    (hx : ∀ z w, L.weierstrassP z - L.weierstrassP w = s * (x z - x w)) (z : ℂ) :
    branches L v u z = s * (s ^ d) ^ 2 *
      ((X - C (x u)) * (∏ i, (X - C (x (u + v i)))) ^ 2).eval (x z) := by
  simp only [branches, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, deltaP, hx,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    eval_mul, eval_pow, eval_prod, eval_sub, eval_X, eval_C]
  ring

/-- Products over kernel pairs give $N(x(z))=x(bz)D(x(z))$ on punctured neighbourhoods. -/
public theorem legendre_product (v : Fin d → ℂ) (hb0 : b ≠ 0)
    (hb : ∀ z ∈ L.lattice, b * z ∈ L.lattice)
    (hfix : ∀ z : ℂ, 2 * z ∈ L.lattice → b * z - z ∈ L.lattice)
    (hv : ∀ i, v i ∉ L.lattice ∧ b * v i ∈ L.lattice)
    (hf : ∀ y ∉ L.lattice, b * y ∈ L.lattice →
      ∃! i : Fin d, y - v i ∈ L.lattice ∨ y + v i ∈ L.lattice)
    (hu : u ∉ L.lattice) (hu2 : 2 * u ∈ L.lattice)
    (hw : w ∉ L.lattice) (hw2 : 2 * w ∈ L.lattice)
    (x : ℂ → ℂ) (s : ℂ) (hs : s ≠ 0)
    (hx : ∀ z w, L.weierstrassP z - L.weierstrassP w = s * (x z - x w))
    (hx0 : x u = 0) (hx1 : x w = 1) :
    let N := X * (∏ i, (X - C (x (u + v i)))) ^ 2
    let D := N - (X - 1) * (∏ i, (X - C (x (w + v i)))) ^ 2
    ∀ c : ℂ, ∀ᶠ z in 𝓝[≠] c, N.eval (x z) = x (b * z) * D.eval (x z) := by
  dsimp only
  intro a
  filter_upwards [product_relation v hb0 hb hfix hv hf hu hu2 hw hw2 a] with z he
  unfold deltaP at he
  rw [branches_scaled _ _ x s hx, branches_scaled _ _ x s hx, hx, hx,
    hx0, hx1, C_0, C_1, sub_zero, sub_zero] at he
  rw [eval_sub]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hs (pow_ne_zero 2 (pow_ne_zero d hs))) hs)
  linear_combination -he

private lemma poly_ext_of_cobounded {x : ℂ → ℂ}
    (hx : Tendsto x (𝓝[≠] 0) (Bornology.cobounded ℂ)) {P Q : ℂ[X]}
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P.eval (x z) = Q.eval (x z)) : P = Q := by
  classical
  by_contra hn
  have hh := (P - Q).roots.toFinset.finite_toSet.isBounded
  have he' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x z ∉ (P - Q).roots.toFinset :=
    hx (show (↑(P - Q).roots.toFinset : Set ℂ)ᶜ ∈ Bornology.cobounded ℂ from hh)
  obtain ⟨z, hz, hne⟩ := (he.and he').exists
  apply hne
  simp [Polynomial.mem_roots (sub_ne_zero.mpr hn), IsRoot, hz]

private lemma avoid_lattice (L : PeriodPair) (hb : b ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), b * z ∉ L.lattice := by
  have h : Tendsto (b * ·) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := b) (f := 𝓝[≠] (0 : ℂ))).mul
      (show Tendsto id (𝓝[≠] (0 : ℂ)) (𝓝 0) from nhdsWithin_le_nhds))
  filter_upwards [h.eventually (L.compl_lattice_sdiff_singleton_mem_nhds 0),
    self_mem_nhdsWithin] with z h₁ h₂ h₃
  exact h₁ ⟨h₃, mul_ne_zero hb h₂⟩

private lemma differential_at {x : ℂ → ℂ} {N D : ℂ[X]} {s t : ℂ}
    (hs : s ≠ 0) {z : ℂ} (hx : DifferentiableAt ℂ x z) (hy : DifferentiableAt ℂ x (b * z))
    (h₁ : deriv x z ^ 2 = s * (x z * (x z - 1) * (x z - t)))
    (h₂ : deriv x (b * z) ^ 2 = s * (x (b * z) * (x (b * z) - 1) * (x (b * z) - t)))
    (he : (fun a ↦ N.eval (x a)) =ᶠ[𝓝 z] fun a ↦ x (b * a) * D.eval (x a)) :
    ((derivative N * D - N * derivative D) ^ 2 * (X * (X - 1) * (X - C t))).eval (x z) =
      (C (b ^ 2) * (N * (N - D) * (N - C t * D) * D)).eval (x z) := by
  have hb : HasDerivAt (fun a ↦ b * a) b z := by simpa using (hasDerivAt_id' z).const_mul b
  have hg := ((N.hasDerivAt _).comp z hx.hasDerivAt).congr_of_eventuallyEq he.symm
  have hd := hg.unique ((hy.hasDerivAt.comp z hb).mul ((D.hasDerivAt _).comp z hx.hasDerivAt))
  have hn : N.eval (x z) = x (b * z) * D.eval (x z) := he.eq_of_nhds
  simp only [Function.comp_apply] at hd
  have hw : (N.derivative.eval (x z) * D.eval (x z) -
      x (b * z) * D.eval (x z) * D.derivative.eval (x z)) * deriv x z =
      deriv x (b * z) * b * D.eval (x z) ^ 2 := by
    linear_combination D.eval (x z) * hd
  have hex := congrArg (· ^ 2) hw
  rw [mul_pow, h₁, mul_pow, mul_pow, h₂] at hex
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C, hn]
  apply mul_left_cancel₀ hs
  linear_combination hex

/-- The local Legendre multiplier identity implies a polynomial equation for $(N'D-ND')^2$. -/
public theorem legendre_differential {N D : ℂ[X]} {t r s : ℂ}
    (L : PeriodPair) (hb : b ≠ 0) (hs : s ≠ 0)
    (hc : ∀ z ∉ L.lattice, L.derivWeierstrassP z ^ 2 =
      4 * (L.weierstrassP z - r) * (L.weierstrassP z - r - s) * (L.weierstrassP z - r - s * t))
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), N.eval ((L.weierstrassP z - r) / s) =
      ((L.weierstrassP (b * z) - r) / s) * D.eval ((L.weierstrassP z - r) / s)) :
    (derivative N * D - N * derivative D) ^ 2 * (X * (X - 1) * (X - C t)) =
      C (b ^ 2) * (N * (N - D) * (N - C t * D) * D) := by
  let x := fun z ↦ (L.weierstrassP z - r) / s
  have ha (z : ℂ) (hz : z ∉ L.lattice) :
      DifferentiableAt ℂ x z ∧ deriv x z ^ 2 = 4 * s * (x z * (x z - 1) * (x z - t)) := by
    have hd :=
      (((L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt).sub_const r).div_const s
    refine ⟨hd.differentiableAt, ?_⟩
    unfold x
    rw [hd.deriv, L.deriv_weierstrassP, div_pow, hc z hz]
    field_simp
  have hl : Tendsto x (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
    have h := (L.isEllipticFunction_weierstrassP_sub r).meromorphic 0
    have h' := MeromorphicAt.const s (0 : ℂ)
    apply (tendsto_cobounded_iff_meromorphicOrderAt_neg (h.div h')).mpr
    rw [meromorphicOrderAt_div h h', L.meromorphicOrderAt_weierstrassP_sub_of_mem r (zero_mem _),
      meromorphicOrderAt_const, ite_eq_right hs]
    norm_cast
  apply poly_ext_of_cobounded hl
  have he' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (fun a ↦ N.eval (x a)) =ᶠ[𝓝 z]
      fun a ↦ x (b * a) * D.eval (x a) :=
    (eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_ne).mpr he
  filter_upwards [he', avoid_lattice L hb, avoid_lattice L (one_ne_zero : (1 : ℂ) ≠ 0)]
    with z hz hbz hz'
  rw [one_mul] at hz'
  exact differential_at (by exact mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hs)
    (ha z hz').1 (ha _ hbz).1 (ha z hz').2 (ha _ hbz).2 hz

private lemma small_multiple {q : ℕ} {n : ℤ} (h : (q : ℤ) ∣ n)
    (hl : -(q : ℤ) < n) (hu : n < q) : n = 0 := by
  obtain ⟨k, rfl⟩ := h
  rcases lt_trichotomy k 0 with h | h | h
  · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (Int.natCast_nonneg q)
    linarith
  · rw [h, mul_zero]
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.natCast_nonneg q)
    linarith

private lemma kernel_reps {q : ℕ} (hq : q = 2 * d + 1) (hb : b ≠ 0)
    (hper : ∀ n : ℤ, (n : ℂ) ∈ L.lattice)
    (hdiv : ∀ n : ℤ, (n : ℂ) / b ∈ L.lattice ↔ (q : ℤ) ∣ n)
    (hs : ∀ z, b * z ∈ L.lattice → ∃ n : ℤ, z - n / b ∈ L.lattice) :
    ∃ v : Fin d → ℂ, (∀ i, v i ∉ L.lattice ∧ b * v i ∈ L.lattice ∧
      (q : ℂ) * v i ∈ L.lattice) ∧
      ∀ y ∉ L.lattice, b * y ∈ L.lattice →
        ∃! i : Fin d, y - v i ∈ L.lattice ∨ y + v i ∈ L.lattice := by
  let v : Fin d → ℂ := fun i ↦ ((i.val : ℂ) + 1) / b
  refine ⟨v, ?_, ?_⟩
  · intro i
    have hi := i.isLt
    refine ⟨?_, ?_, ?_⟩
    · intro he
      have hd := (hdiv ((i.val : ℤ) + 1)).mp (by push_cast; exact he)
      have := small_multiple hd (by omega) (by omega)
      omega
    · dsimp [v]; rw [mul_div_cancel₀ _ hb]; simpa using hper (i.val + 1)
    · have h := (hdiv ((q : ℤ) * (i.val + 1))).mpr (dvd_mul_right _ _)
      push_cast at h
      simpa only [v, ← mul_div_assoc] using h
  intro y hy he
  obtain ⟨n, hn⟩ := hs y he
  let r := n % (q : ℤ)
  have hr : 0 ≤ r := Int.emod_nonneg n (by omega)
  have hr' : r < q := Int.emod_lt_of_pos n (by omega)
  have hnr : (q : ℤ) ∣ n - r := Int.dvd_self_sub_emod
  have hmem : y - (r : ℂ) / b ∈ L.lattice := by
    have h := add_mem hn ((hdiv _).mpr hnr)
    rw [Int.cast_sub, sub_div] at h
    simpa using h
  have hr0 : r ≠ 0 := by intro h; exact hy (by simpa [h] using hmem)
  have hiff (i : Fin d) : y - v i ∈ L.lattice ∨ y + v i ∈ L.lattice ↔
      r = (i.val : ℤ) + 1 ∨ r + ((i.val : ℤ) + 1) = q := by
    have hi := i.isLt
    have h₁ : y - v i ∈ L.lattice ↔ (q : ℤ) ∣ r - ((i.val : ℤ) + 1) := by
      rw [← hdiv, ← add_mem_cancel_right (neg_mem hmem)]
      push_cast
      dsimp [v]; ring_nf
    have h₂ : y + v i ∈ L.lattice ↔ (q : ℤ) ∣ r + ((i.val : ℤ) + 1) := by
      rw [← hdiv, ← add_mem_cancel_right (neg_mem hmem)]
      push_cast
      dsimp [v]; ring_nf
    rw [h₁, h₂]
    constructor
    · rintro (h | h)
      · exact .inl (sub_eq_zero.mp (small_multiple h (by omega) (by omega)))
      · exact .inr (sub_eq_zero.mp (small_multiple (dvd_sub h (dvd_refl _))
          (by omega) (by omega)))
    · rintro (h | h)
      · left; rw [h, sub_self]; exact dvd_zero _
      · right; rw [h]
  simp_rw [hiff]
  by_cases h : r ≤ d
  · refine ⟨⟨(r - 1).toNat, by omega⟩, Or.inl (by dsimp; omega), ?_⟩
    intro i hi
    apply Fin.ext
    dsimp; omega
  · refine ⟨⟨((q : ℤ) - r - 1).toNat, by omega⟩, Or.inr (by dsimp; omega), ?_⟩
    intro i hi
    apply Fin.ext
    dsimp; omega

/-- On some complex torus the given multiplier fixes two-torsion and has $d$ kernel pairs. -/
public theorem multiplier_lattice {q : ℕ} {k : ℤ} (hq : q = 2 * d + 1)
    (hbim : b.im ≠ 0) (he : b ^ 2 - ((q : ℂ) + 1 - 4 * k) * b + q = 0) :
    ∃ (L : PeriodPair) (v : Fin d → ℂ), (∀ z ∈ L.lattice, b * z ∈ L.lattice) ∧
      (∀ z : ℂ, 2 * z ∈ L.lattice → b * z - z ∈ L.lattice) ∧
      (∀ i, v i ∉ L.lattice ∧ b * v i ∈ L.lattice ∧ (q : ℂ) * v i ∈ L.lattice) ∧
      ∀ y ∉ L.lattice, b * y ∈ L.lattice →
        ∃! i : Fin d, y - v i ∈ L.lattice ∨ y + v i ∈ L.lattice := by
  let τ := (b - 1) / 2
  have ht : τ.im ≠ 0 := by simp [τ, hbim]
  have hb : b ≠ 0 := by intro h; exact hbim (by rw [h]; rfl)
  let L := PeriodPair.ofTau τ ht
  have hmem (z : ℂ) : z ∈ L.lattice ↔ ∃ m n : ℤ, (m : ℂ) + n * τ = z := by
    simp [PeriodPair.mem_lattice, L]
  have hh : (q : ℂ) = 2 * d + 1 := by exact_mod_cast hq
  have hτ : τ ^ 2 = (d - (2 : ℂ) * k) * τ - k := by
    unfold τ
    rw [hh] at he
    linear_combination he / 4
  have hbτ : b = 1 + 2 * τ := by unfold τ; ring
  have act (z : ℂ) (hz : z ∈ L.lattice) : τ * z ∈ L.lattice := by
    obtain ⟨m, n, rfl⟩ := (hmem _).mp hz
    refine (hmem _).mpr ⟨-n * k, m + n * (d - 2 * k), ?_⟩
    push_cast
    linear_combination -(n : ℂ) * hτ
  have hfix (z : ℂ) (hz : 2 * z ∈ L.lattice) : b * z - z ∈ L.lattice := by
    rw [show b * z - z = τ * (2 * z) by rw [hbτ]; ring]
    exact act _ hz
  have hmul (z : ℂ) (hz : z ∈ L.lattice) : b * z ∈ L.lattice := by
    simpa using add_mem (hfix z (by rw [two_mul]; exact add_mem hz hz)) hz
  have hper (n : ℤ) : (n : ℂ) ∈ L.lattice := (hmem _).mpr ⟨n, 0, by simp⟩
  have hdiv (n : ℤ) : (n : ℂ) / b ∈ L.lattice ↔ (q : ℤ) ∣ n := by
    rw [hmem]
    constructor
    · rintro ⟨i, j, heq⟩
      have h' := (eq_div_iff hb).mp heq
      have hc : (((i - 2 * k * j - n : ℤ) : ℂ)) +
          ((2 * i + (q - 4 * k) * j : ℤ) : ℂ) * τ = 0 := by
        rw [hbτ] at h'
        push_cast; rw [hh]
        linear_combination h' - 2 * (j : ℂ) * hτ
      have hi := congrArg Complex.im hc
      simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, zero_add, add_zero,
        zero_im] at hi
      have hj : 2 * i + (q - 4 * k) * j = 0 := by
        exact_mod_cast (mul_eq_zero.mp hi).resolve_right ht
      rw [hj, Int.cast_zero, zero_mul, add_zero] at hc
      have h₀ : i - 2 * k * j - n = 0 := by exact_mod_cast hc
      refine ⟨i + (d - 2 * k) * j, ?_⟩
      rw [hq] at hj ⊢
      push_cast at hj ⊢
      linear_combination -h₀ - (d : ℤ) * hj
    · rintro ⟨m, rfl⟩
      refine ⟨m * (q - 4 * k), -2 * m, ?_⟩
      rw [eq_div_iff hb]
      push_cast; unfold τ
      linear_combination -(m : ℂ) * he
  have hs (z : ℂ) (hz : b * z ∈ L.lattice) : ∃ n : ℤ, z - n / b ∈ L.lattice := by
    obtain ⟨m, n, hm⟩ := (hmem _).mp hz
    refine ⟨m + n * d, (hmem _).mpr ⟨n * (2 * k - d), n, ?_⟩⟩
    push_cast
    apply mul_right_cancel₀ hb
    rw [sub_mul, div_mul_cancel₀ _ hb, mul_comm z b, ← hm, hbτ]
    linear_combination 2 * (n : ℂ) * hτ
  obtain ⟨v, hv, hf⟩ := kernel_reps hq hb hper hdiv hs
  exact ⟨L, v, hmul, hfix, hv, hf⟩

end

end MetaMathlibExt.LegendrePeriods
