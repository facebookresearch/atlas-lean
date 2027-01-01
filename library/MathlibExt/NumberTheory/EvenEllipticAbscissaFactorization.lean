/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassPValues
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.AbelTheorem
import MathlibExt.Analysis.SpecialFunctions.Elliptic.FundamentalParallelogram
import MathlibExt.Analysis.SpecialFunctions.Elliptic.Liouville
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.Tactic

/-!
# Factoring even elliptic functions by their orders

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §3, proof of Proposition 3.11.
-/
open Complex Set Finset Filter Topology
open MathlibExt.Analysis.SpecialFunctions.Elliptic.Liouville
namespace PeriodPair
private noncomputable abbrev o (f : ℂ → ℂ) (z : ℂ) : ℤ :=
  (meromorphicOrderAt f z).untop₀

private abbrev Tor (L : PeriodPair) :=
  ℂ ⧸ L.lattice

private abbrev pt (L : PeriodPair) (z : ℂ) : Tor L :=
  Submodule.Quotient.mk z

private noncomputable abbrev W (L : PeriodPair) (v : ℂ) := fun z => L.weierstrassP z - v

private lemma finiteO {f : ℂ → ℂ} {z : ℂ} (nz : meromorphicOrderAt f z ≠ ⊤) :
    meromorphicOrderAt f z = (o f z : WithTop ℤ) :=
  (WithTop.coe_untop₀_of_ne_top nz).symm

private lemma per {L : PeriodPair} {f : ℂ → ℂ} (h : L.IsEllipticFunction f) {u z : ℂ}
    (eq : z - u ∈ L.lattice) : o f z = o f u := by
  have e := (h.periodic ⟨_, eq⟩).meromorphicOrderAt_add u
  simpa [o] using congrArg WithTop.untop₀ e

private lemma ordNeg {f : ℂ → ℂ} (e : Function.Even f) (z : ℂ) : o f (-z) = o f z := by
  have a :=
    meromorphicOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun z : ℂ => -z) (x := z)
      (by fun_prop) (by simp)
  rw [show f ∘ (fun z : ℂ => -z) = f from funext e] at a
  exact congrArg WithTop.untop₀ a.symm

private lemma atBranch {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsEllipticFunction f)
    (e : Function.Even f) (z : ℂ) (hh : 2 * z ∈ L.lattice)
    (nz : meromorphicOrderAt f z ≠ ⊤) : Even (o f z) := by
  let g := fun t : ℂ => 2 * z - t; have fix : g z = z := by dsimp [g]; ring
  have hcomp : f ∘ g = f := by
    funext t
    calc
      f (2 * z - t) = f (-t + 2 * z) := by ring_nf
      _ = f (-t) := (hf.periodic ⟨2 * z, hh⟩ (-t))
      _ = f t := e t
  have an : AnalyticAt ℂ g z := analyticAt_const.sub analyticAt_id
  have dv : deriv g z = -1 := by simp [g]
  have nc : ¬EventuallyConst g (𝓝 z) := by
    rw [eventuallyConst_iff_analyticOrderAt_sub_eq_top,
      an.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (dv.trans_ne (by norm_num))]
    decide
  have c := (hf.meromorphic (g z)).meromorphicTrailingCoeffAt_comp an nc
  rw [hcomp, fix] at c
  have t : (fun y => g y - z) = (fun y : ℂ => -(y - z)) := by funext y; dsimp [g]; ring
  rw [t, meromorphicTrailingCoeffAt_fun_neg,
    meromorphicTrailingCoeffAt_id_sub_const] at c
  simp only [ite_true, smul_eq_mul] at c
  have n := (hf.meromorphic z).meromorphicTrailingCoeffAt_ne_zero nz; by_contra no
  have odd := Int.not_even_iff_odd.mp no; rw [odd.neg_one_zpow] at c
  exact n (by linear_combination c / 2)

private lemma orderFiber {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsEllipticFunction f)
    (ev : Function.Even f) {a b : ℂ} (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (eq : L.weierstrassP a = L.weierstrassP b) : o f b = o f a := by
  rcases (L.weierstrassP_eq_weierstrassP_iff ha hb).mp eq with t | t
  · exact per hf t
  · exact
      (per hf (by simpa only [sub_neg_eq_add] using t : b - -a ∈ L.lattice)).trans
        (ordNeg ev a)

open Classical in
private lemma evalOrder {L : PeriodPair} (v : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    o (W L v) z =
      (if L.weierstrassP z = v then if 2 * z ∈ L.lattice then 2 else 1 else 0) := by
  classical
  let f := W L v; have hf := L.isEllipticFunction_weierstrassP_sub v
  have an := L.analyticAt_weierstrassP_sub v hz
  have nz := L.meromorphicOrderAt_weierstrassP_sub_ne_top v; change o f z = _
  by_cases e : L.weierstrassP z = v
  · rw [ite_eq_left e]; by_cases h : 2 * z ∈ L.lattice
    · rw [ite_eq_left h]; let q := pt L z
      have qn : q ≠ 0 := fun eq => hz ((Submodule.Quotient.mk_eq_zero L.lattice).mp eq)
      let D := Finsupp.single q (o f z) + Finsupp.single (0 : Tor L) (-2)
      have all (t : ℂ) : meromorphicOrderAt f t = (D (pt L t) : WithTop ℤ) := by
        by_cases ht : t ∈ L.lattice
        · have eq := (Submodule.Quotient.mk_eq_zero L.lattice).mpr ht
          rw [show pt L t = 0 from eq]
          simpa [D, qn] using L.meromorphicOrderAt_weierstrassP_sub_of_mem v ht
        · have tn : pt L t ≠ 0 := fun eq =>
            ht ((Submodule.Quotient.mk_eq_zero L.lattice).mp eq); by_cases qt : q = pt L t
          · rw [finiteO (nz t)]; congr 1
            simp only [D, Finsupp.add_apply, Finsupp.single_apply, ite_eq_left qt,
              ite_eq_right (Ne.symm tn), add_zero]
            exact
              per hf
                (by
                  simpa only [neg_sub] using
                    L.lattice.neg_mem ((Submodule.Quotient.eq L.lattice).mp qt))
          · have val : L.weierstrassP t ≠ v := by
              intro vt
              rcases (L.weierstrassP_eq_weierstrassP_iff ht hz).mp (vt.trans e.symm) with
                r | r
              · exact qt ((Submodule.Quotient.eq ..).mpr r)
              · apply qt; apply (Submodule.Quotient.eq ..).mpr
                convert L.lattice.sub_mem h r using 1; ring
            have ot := (L.analyticAt_weierstrassP_sub v ht)
            rw [ot.meromorphicOrderAt_eq,
              (ot.analyticOrderAt_eq_zero).mpr (sub_ne_zero.mpr val)]
            simp [D, qt, tn]
      have s := hf.sum_eq_zero_of_meromorphicOrderAt_eq all; dsimp only [D] at s
      rw [Finsupp.sum_add_index (by simp) (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)] at s
      omega
    · rw [ite_eq_right h]
      have n : L.derivWeierstrassP z ≠ 0 := fun eq =>
        h ((L.derivWeierstrassP_eq_zero_iff hz).mp eq)
      have d : deriv f z = L.derivWeierstrassP z := by
        change deriv (fun y => L.weierstrassP y - v) z = _
        rw [deriv_sub_const, L.deriv_weierstrassP]
      have ox :=
        an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_eq_zero.mpr e)
          (d.trans_ne n)
      dsimp only [o, f]; rw [an.meromorphicOrderAt_eq, ox]; rfl
  · rw [ite_eq_right e]; dsimp only [o, f]
    rw [an.meromorphicOrderAt_eq, (an.analyticOrderAt_eq_zero).mpr (sub_ne_zero.mpr e)]
    rfl

private noncomputable abbrev P (L : PeriodPair) (n : ℂ →₀ ℤ) : ℂ → ℂ :=
  ∏ a ∈ n.support, (W L a) ^ n a

private lemma prodEll (L : PeriodPair) (n : ℂ →₀ ℤ) : L.IsEllipticFunction (P L n) := by
  classical
    refine
    ⟨fun z =>
      MeromorphicAt.prod
        (fun a _ => (L.isEllipticFunction_weierstrassP_sub a).meromorphic z |>.zpow _),
      ?_⟩
  intro w z; simp only [P, Finset.prod_apply, Pi.pow_apply]; apply prod_congr rfl
  intro a _; change (L.weierstrassP (z + w.val) - a) ^ _ = _; rw [L.weierstrassP_add_coe]

open Classical in
private lemma productOrders (L : PeriodPair) (n : ℂ →₀ ℤ) (z : ℂ) :
    meromorphicOrderAt (P L n) z =
      ↑(if z ∈ L.lattice then -2 * n.sum (fun _ m => m)
          else (if 2 * z ∈ L.lattice then 2 else 1) * n (L.weierstrassP z) :
          ℤ) := by
  classical
  rw [P,
    meromorphicOrderAt_prod
      (fun a _ => ((L.isEllipticFunction_weierstrassP_sub a).meromorphic z).zpow _)]
  simp only [meromorphicOrderAt_zpow
        ((L.isEllipticFunction_weierstrassP_sub _).meromorphic z)]
  by_cases h : z ∈ L.lattice
  · rw [ite_eq_left h]; simp only [L.meromorphicOrderAt_weierstrassP_sub_of_mem _ h]
    dsimp only [Finsupp.sum]; rw [Finset.mul_sum, WithTop.coe_sum]; apply sum_congr rfl
    intro a _; rw [WithTop.coe_mul, mul_comm]; rfl
  · rw [ite_eq_right h]
    have e (a : ℂ) := finiteO (L.meromorphicOrderAt_weierstrassP_sub_ne_top a z)
    simp only [e, ← WithTop.coe_mul, ← WithTop.coe_sum]; congr 1
    change (∑ a ∈ n.support, n a * o (W L a) z) = _; simp only [evalOrder _ h]
    rw [sum_eq_single (L.weierstrassP z) (fun a _ ne => by simp [ne.symm])
        (fun ne => by simp [Finsupp.notMem_support_iff.mp ne])]
    simp [mul_comm]

private lemma finiteValues {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsEllipticFunction f)
    (nz : ∀ z, meromorphicOrderAt f z ≠ ⊤) :
    {v : ℂ | ∃ z ∉ L.lattice, L.weierstrassP z = v ∧ o f z ≠ 0}.Finite := by
  apply
    (hf.finite_closedParallelogram_inter_order_ne_zero nz 0 |>.image
        L.weierstrassP).subset
  rintro v ⟨z, _, rfl, n⟩; let t := ZSpan.fract L.basis z
  have td : t - z ∈ L.lattice := by
    dsimp only [t]
    rw [ZSpan.fract_apply, sub_sub_cancel_left, L.lattice_eq_span_range_basis]
    exact neg_mem (ZSpan.floor L.basis z).property
  have tp : t ∈ L.fundamentalParallelogram 0 := by
    rw [L.fundamentalParallelogram_zero]
    exact ZSpan.fract_mem_fundamentalDomain L.basis z
  obtain ⟨a, b, al, ar, bl, br, e⟩ := L.mem_fundamentalParallelogram_iff.mp tp
  refine ⟨t, ⟨a, b, al, ar.le, bl, br.le, e, ?_⟩, ?_⟩
  · intro eq; apply n; rw [← per hf td]; simp [o, eq]
  · have u := L.weierstrassP_add_coe z ⟨t - z, td⟩; simpa using u

open Classical in
private lemma make {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsEllipticFunction f)
    (ev : Function.Even f) (nz : ∀ z, meromorphicOrderAt f z ≠ ⊤) :
    ∃ n : ℂ →₀ ℤ,
      ∀ z ∉ L.lattice,
        o f z = (if 2 * z ∈ L.lattice then 2 else 1) * n (L.weierstrassP z) := by
  classical
  choose r hr eq using L.exists_weierstrassP_eq
  let coeff (v : ℂ) := if 2 * r v ∈ L.lattice then o f (r v) / 2 else o f (r v)
  have fin : (Function.support coeff).Finite :=
    (finiteValues hf nz).subset
      (by intro v hv; refine ⟨r v, hr v, eq v, ?_⟩; intro no; apply hv; simp [coeff, no])
  refine ⟨Finsupp.ofSupportFinite coeff fin, ?_⟩; intro z hz; let v := L.weierstrassP z
  change o f z = (if 2 * z ∈ L.lattice then 2 else 1) * coeff v
  have ef := orderFiber hf ev (hr v) hz (eq v); rw [ef]
  have branch : 2 * z ∈ L.lattice ↔ 2 * r v ∈ L.lattice := by
    rcases (L.weierstrassP_eq_weierstrassP_iff (hr v) hz).mp (eq v) with h | h
    · have t := add_mem h h; constructor <;> intro w
      · convert L.lattice.sub_mem w t using 1; ring
      · convert L.lattice.add_mem w t using 1; ring
    · have t := add_mem h h
      constructor <;> intro w <;> convert L.lattice.sub_mem t w using 1 <;> ring
  by_cases b : 2 * r v ∈ L.lattice
  · rw [ite_eq_left (branch.mpr b)]; dsimp only [coeff]; rw [ite_eq_left b]
    obtain ⟨k, hk⟩ := atBranch hf ev _ b (nz _); omega
  · rw [ite_eq_right (fun e => b (branch.mp e))]; simp [coeff, b]

private lemma oneOrbit {L : PeriodPair} {g : ℂ → ℂ} (eg : L.IsEllipticFunction g)
    (nz : ∀ z, meromorphicOrderAt g z ≠ ⊤)
    (off : ∀ z ∉ L.lattice, meromorphicOrderAt g z = 0) :
    ∀ z, meromorphicOrderAt g z = 0 := by
  intro z; by_cases h : z ∈ L.lattice
  · let D : Tor L →₀ ℤ := Finsupp.single 0 (o g 0)
    have e (x : ℂ) : meromorphicOrderAt g x = (D (pt L x) : WithTop ℤ) := by
      by_cases hx : x ∈ L.lattice
      · have t := (Submodule.Quotient.mk_eq_zero L.lattice).mpr hx; rw [finiteO (nz x)]
        congr 1; change o g x = Finsupp.single 0 (o g 0) (pt L x)
        rw [show pt L x = 0 from t, Finsupp.single_eq_same]
        exact per eg (by simpa using hx)
      · have ne : pt L x ≠ 0 := fun t =>
          hx ((Submodule.Quotient.mk_eq_zero L.lattice).mp t)
        simp [D, off x hx, ne]
    have s := eg.sum_eq_zero_of_meromorphicOrderAt_eq e
    rw [Finsupp.sum_single_index (by simp)] at s
    rw [finiteO (nz z), per eg (show z - 0 ∈ L.lattice by simpa using h), s]; rfl
  · exact off z h

open Classical in
private lemma classify {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsEllipticFunction f)
    (nz : ∀ z, meromorphicOrderAt f z ≠ ⊤) {n : ℂ →₀ ℤ}
    (matchO :
      ∀ z ∉ L.lattice,
        o f z = (if 2 * z ∈ L.lattice then 2 else 1) * n (L.weierstrassP z)) :
    (o f 0 = -2 * n.sum (fun _ m => m)) ∧
      ∃! c : ℂ, c ≠ 0 ∧ ∀ z, f =ᶠ[𝓝[≠] z] fun x => c * P L n x := by
  classical
  let a := P L n; let g := f / a; have ea := prodEll L n
  have eg : L.IsEllipticFunction g :=
    ⟨hf.meromorphic.div ea.meromorphic, fun w z => by
      change f (z + w) / a (z + w) = f z / a z
      rw [hf.periodic w z, show a (z + w) = a z from ea.periodic w z]⟩
  have ord (z : ℂ) := meromorphicOrderAt_div (hf.meromorphic z) (ea.meromorphic z)
  have equal (z : ℂ) : meromorphicOrderAt g z = 0 := by
    apply oneOrbit eg _ _ z
    · intro w; rw [ord, finiteO (nz w), productOrders]; exact WithTop.coe_ne_top
    · intro w hw; rw [ord, finiteO (nz w), productOrders, ite_eq_right hw, matchO w hw]
      let k : ℤ := (if 2 * w ∈ L.lattice then 2 else 1) * n (L.weierstrassP w)
      change ((k - k : ℤ) : WithTop ℤ) = 0; rw [sub_self]; rfl
  have zero := equal 0
  rw [ord, finiteO (nz 0), productOrders, ite_eq_left L.lattice.zero_mem] at zero
  have eq : o f 0 = -2 * n.sum (fun _ m => m) := by
    apply sub_eq_zero.mp
    apply WithTop.coe_injective (a₂ := (0 : ℤ)); exact zero
  obtain ⟨c, hc⟩ :=
    exists_eventuallyEq_const_of_nonneg_order
      L g eg (fun z => (equal z).ge)
  have cn : c ≠ 0 := by
    intro h; have e := meromorphicOrderAt_congr (hc 0)
    rw [equal] at e; simp [h, meromorphicOrderAt_const] at e
  have nza (z : ℂ) : ∀ᶠ x in 𝓝[≠] z, a x ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (ea.meromorphic z)).mp
      ((productOrders L n z).trans_ne WithTop.coe_ne_top)
  refine ⟨eq, ⟨c, ⟨cn, fun z => ?_⟩, ?_⟩⟩
  · filter_upwards [hc z, nza z] with x e n; exact (div_eq_iff n).mp e
  · rintro b ⟨_, hb⟩; have ex := ((hc 0).and ((hb 0).and (nza 0))).exists
    obtain ⟨x, e, en, nn⟩ := ex
    exact mul_right_cancel₀ nn (en.symm.trans ((div_eq_iff nn).mp e))

open Classical in
/-- **Factoring an even elliptic function from its zeros and poles.**
Let $f$ be an even elliptic function for a lattice $\Lambda$ with finite meromorphic order at
every point. For $a\notin\Lambda$ let $m_a$ be the order of $f$ at $a$, and put $n_a=m_a/2$ if
$a$ is a half-period and $n_a=m_a$ otherwise; take one $a$ from each pair $\pm a$ modulo
$\Lambda$. Then, on a punctured neighbourhood of each point, $f=c\prod_a(\wp-\wp(a))^{n_a}$
for a unique constant $c\ne0$, and $f$ has order $-2\sum_a n_a$ at $0$.

Source: J. S. Milne, [*Modular Functions and Modular
Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §3, proof of Proposition
3.11, p. 46.
-/
public theorem even_elliptic_function_factorization_by_abscissa_orders (L : PeriodPair) :
    let g (n : ℂ →₀ ℤ) : ℂ → ℂ := ∏ a ∈ n.support, (fun z => L.weierstrassP z - a) ^ n a
    (∀ (n : ℂ →₀ ℤ),
        L.IsEllipticFunction (g n) ∧
          Function.Even (g n) ∧
            ∀ z,
              meromorphicOrderAt (g n) z =
                ↑(if z ∈ L.lattice then -2 * n.sum (fun _ m => m)
                    else (if 2 * z ∈ L.lattice then 2 else 1) * n (L.weierstrassP z) :
                    ℤ)) ∧
      ∀ (f : ℂ → ℂ),
        L.IsEllipticFunction f →
          Function.Even f →
            (∀ z, meromorphicOrderAt f z ≠ ⊤) →
              ∃! n : ℂ →₀ ℤ,
                (∀ z ∉ L.lattice,
                    (meromorphicOrderAt f z).untop₀ =
                      (if 2 * z ∈ L.lattice then 2 else 1) * n (L.weierstrassP z)) ∧
                  (meromorphicOrderAt f 0).untop₀ = -2 * n.sum (fun _ m => m) ∧
                    ∃! c : ℂ, c ≠ 0 ∧ ∀ z, f =ᶠ[𝓝[≠] z] fun x => c * g n x := by
  classical
  intro g; constructor
  · intro n; refine ⟨prodEll L n, ?_, productOrders L n⟩; intro z
    simp only [g, Finset.prod_apply, Pi.pow_apply, L.weierstrassP_neg]
  · intro f hf ev nz; obtain ⟨n, m⟩ := make hf ev nz
    refine ⟨n, ⟨m, classify hf nz m⟩, ?_⟩; rintro n' ⟨m', _⟩; ext a
    obtain ⟨z, hz, eq⟩ := L.exists_weierstrassP_eq a
    have t := (m' z hz).symm.trans (m z hz); rw [eq] at t; split_ifs at t <;> omega


end PeriodPair
