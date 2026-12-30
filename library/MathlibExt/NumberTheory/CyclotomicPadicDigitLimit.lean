/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HenselFactorization
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Analysis.Normed.Field.Krasner
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Tactic

/-!
# Cyclotomic digit series outside the algebraic closure

## References

* J. S. Milne, *Algebraic Number Theory*, Exercise 7-7.
-/
open Polynomial IntermediateField Module Filter Topology
open scoped IntermediateField
namespace Padic
variable {p : ℕ} [Fact p.Prime]
private abbrev K (p : ℕ) [Fact p.Prime] :=
  ℚ_[p]

private lemma redIrr {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R) [I.IsMaximal]
    [IsAdicComplete I R] (f : R[X]) (m : f.Monic) (ir : Irreducible f)
    (sep : (f.map (Ideal.Quotient.mk I)).Separable) :
    Irreducible (f.map (Ideal.Quotient.mk I)) := by
  let r := Ideal.Quotient.mk I; apply (m.map r).irreducible_iff_natDegree.mpr
  refine ⟨?_, ?_⟩
  · intro e; have eq := congrArg natDegree e; rw [m.natDegree_map, natDegree_one] at eq
    exact ir.not_isUnit (m.isUnit_iff.mpr (eq_one_of_monic_natDegree_zero m eq))
  · intro g h mg mh eq
    have cop : IsCoprime g h := by rw [← eq] at sep; exact sep.isCoprime
    obtain ⟨G, H, gm, hm, gh, _, _, gd, hd⟩ :=
      exists_monic_coprime_factorization_of_isAdicComplete_natDegree I f m g h mg mh
        eq.symm cop
    rw [← gd, ← hd]; exact (m.irreducible_iff_natDegree.mp ir).2 G H gm hm gh.symm

private lemma localDegree {E : Type*} [Field E] [CharZero E] [Algebra (K p) E] {n : ℕ}
    (nz : 0 < n) (cp : p.Coprime n) {z : E} (hz : IsPrimitiveRoot z n) :
    finrank (K p) ((K p)⟮z⟯) = orderOf (p : ZMod n) := by
  let R := ℤ_[p]; let I := IsLocalRing.maximalIdeal R; let r := Ideal.Quotient.mk I
  let w := (algebraMap (K p) E).comp (algebraMap R (K p))
  let alg : Algebra R E := w.toAlgebra
  have tower : IsScalarTower R (K p) E := IsScalarTower.of_algebraMap_eq' rfl
  have iz : IsIntegral R z := (hz.isIntegral nz).tower_top
  have ia : Function.Injective (algebraMap R E) :=
    (algebraMap (K p) E).injective.comp (IsFractionRing.injective R (K p))
  have tor : IsTorsionFree R E := by apply (isTorsionFree_iff_algebraMap_injective).mpr ia
  let f := minpoly R z; have mf := minpoly.monic iz; have irr := minpoly.irreducible iz
  have cf : f ∣ cyclotomic n R :=
    minpoly.isIntegrallyClosed_dvd iz
      (by rw [← eval_map_algebraMap, map_cyclotomic]; exact hz.isRoot_cyclotomic nz)
  have d := Polynomial.map_dvd r cf; rw [map_cyclotomic] at d
  have im : I.IsMaximal := IsLocalRing.maximalIdeal.isMaximal _
  let fld := Ideal.Quotient.field I
  let e : R ⧸ I ≃+* ZMod p := PadicInt.residueField (p := p)
  have nn : NeZero (n : R ⧸ I) := by
    constructor; intro hn
    have eq : (n : ZMod p) = 0 := by
      simpa only [map_natCast, map_zero] using congrArg e hn
    exact
      (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mp cp
        ((ZMod.natCast_eq_zero_iff ..).mp eq)
  have ir := redIrr I f mf irr ((separable_cyclotomic n (R ⧸ I)).of_dvd d)
  have eqdeg := (mf.map r).natDegree_map e.toRingHom
  have sqIrr : Irreducible ((f.map r).map e.toRingHom) :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv e).toMulEquiv).mpr ir
  have cf' := Polynomial.map_dvd e.toRingHom d; rw [map_cyclotomic] at cf'
  have deg :=
    Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible (f := 1) (p := p)
      (by simp : Fintype.card (ZMod p) = p ^ 1) cp cf' sqIrr
  have m := minpoly.isIntegrallyClosed_eq_field_fractions (K p) E iz
  change minpoly (K p) z = f.map (algebraMap R (K p)) at m
  have zk : IsIntegral (K p) z := (hz.isIntegral nz).tower_top
  rw [adjoin.finrank zk, m]; change (f.map (algebraMap R (K p))).natDegree = _
  rw [mf.natDegree_map, ← mf.natDegree_map r, ← eqdeg, deg, ← orderOf_units]; simp

private def indices (p N : ℕ) :=
  ((Finset.range (N + 1)).filter fun n => 0 < n ∧ p.Coprime n)

private noncomputable abbrev digits {E : Type*} [Field E] (p : ℕ) (z : ℕ → E) (i : ℕ) :
    E :=
  if (0 < i ∧ p.Coprime i) then z i else 0

private noncomputable abbrev sm {E : Type*} [Field E] (p : ℕ) (z : ℕ → E) (N : ℕ) :=
  ∑ i ∈ Finset.range (N + 1), (p : E) ^ i * digits p z i

variable {E : Type*} [NormedField E] [NormedAlgebra (K p) E] [IsAlgClosed E]
  [Algebra.IsAlgebraic (K p) E] [IsUltrametricDist E]

omit [IsAlgClosed E] [Algebra.IsAlgebraic (K p) E] in
private lemma noClose {a b : E} {n : ℕ} (hn : 0 < n) (h : p.Coprime n) (ha : a ^ n = 1)
    (hb : b ^ n = 1) (lt : ‖a - b‖ < 1) : a = b := by
  have norm1 {x : E} (e : x ^ n = 1) : ‖x‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
      (by rw [← norm_pow, e, norm_one, one_pow])
  have nb := norm1 hb
  let u := a / b; have ub : u ^ n = 1 := by simp [u, div_pow, ha, hb]
  have nu : ‖u‖ = 1 := norm1 ub; have bn : b ≠ 0 := by intro z; simp [z] at nb
  have small : ‖u - 1‖ < 1 := by
    rw [show u - 1 = (a - b) / b by
    dsimp [u]; field_simp, norm_div, nb, div_one]
    exact lt
  by_contra ne; have un : u ≠ 1 := fun e => ne ((div_eq_one_iff_eq bn).mp e)
  have all (j : ℕ) : ‖u ^ j - 1‖ < 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show u ^ (j + 1) - 1 = u * (u ^ j - 1) + (u - 1) by ring]
      exact
        (IsUltrametricDist.norm_add_le_max ..).trans_lt
          (max_lt (by simpa only [norm_mul, nu, one_mul] using ih) small)
  have sums (j : ℕ) : ‖∑ i ∈ Finset.range j, (u ^ i - 1)‖ < 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ih (all _))
  have eq : ∑ i ∈ Finset.range n, u ^ i = 0 := by
    apply
      (mul_eq_zero.mp ((geom_sum_mul u n).trans (by rw [ub, sub_self]))).resolve_right
        (sub_ne_zero.mpr un)
  have e := sums n; rw [Finset.sum_sub_distrib, eq] at e
  simp only [Finset.sum_const, Finset.card_range, nsmul_one, zero_sub, norm_neg] at e
  rw [show (n : E) = algebraMap (K p) E (n : K p) by simp, norm_algebraMap',
    Padic.norm_natCast_eq_one_iff.mpr h] at e
  exact lt_irrefl _ e

private noncomputable abbrev δ (p : ℕ) : ℝ :=
  (p : ℝ)⁻¹

private lemma delta (p : ℕ) [Fact p.Prime] : 0 < δ p ∧ δ p < 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  exact ⟨by dsimp [δ]; positivity, inv_lt_one_of_one_lt₀ hp⟩

omit [IsAlgClosed E] [Algebra.IsAlgebraic (K p) E] [IsUltrametricDist E] in
private lemma pnorm : ‖(p : E)‖ = δ p := by
  rw [show (p : E) = algebraMap (K p) E (p : K p) by
  simp, norm_algebraMap']
  exact Padic.norm_p

omit [Fact p.Prime] [NormedAlgebra (K p) E] [IsAlgClosed E] [Algebra.IsAlgebraic (K p) E]
    [IsUltrametricDist E] in
private lemma dnorm (z : ℕ → E) (hz : ∀ n, 0 < n → p.Coprime n → IsPrimitiveRoot (z n) n)
    (i : ℕ) : ‖digits p z i‖ ≤ 1 := by
  by_cases h : 0 < i ∧ p.Coprime i
  · rw [show digits p z i = z i from ite_eq_left h]
    have e := congrArg norm (hz i h.1 h.2).pow_eq_one; rw [norm_pow, norm_one] at e
    exact
      le_of_eq ((pow_left_inj₀ (norm_nonneg _) zero_le_one h.1.ne').mp (by simpa using e))
  · simp [digits, h]

omit [IsAlgClosed E] [Algebra.IsAlgebraic (K p) E] in
private lemma tail (z : ℕ → E) (hz : ∀ n, 0 < n → p.Coprime n → IsPrimitiveRoot (z n) n)
    (i j : ℕ) (ij : i ≤ j) : ‖sm p z j - sm p z i‖ ≤ δ p ^ (i + 1) := by
  induction j, ij using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [show
        sm p z (n + 1) - sm p z i =
          (sm p z n - sm p z i) + (p : E) ^ (n + 1) * digits p z (n + 1)
        by
    dsimp [sm]; rw [Finset.sum_range_succ]; ring]
    apply (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih ?_)
    rw [norm_mul, norm_pow, pnorm]
    exact
      (mul_le_mul_of_nonneg_left (dnorm z hz _) (by positivity)).trans
        (by
          rw [mul_one]
          exact pow_le_pow_of_le_one (delta p).1.le (delta p).2.le (by omega))

private lemma extract (z : ℕ → E)
    (hz : ∀ n, 0 < n → p.Coprime n → IsPrimitiveRoot (z n) n) {b : E} (i : ℕ)
    (hi : ∀ j ≤ i, ‖b - sm p z j‖ < δ p ^ j) : ∀ j ≤ i, digits p z j ∈ (K p)⟮b⟯ := by
  have clos : IsAlgClosure (K p) E := ⟨inferInstance, inferInstance⟩
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let A := (K p)⟮b⟯; by_cases v : 0 < j ∧ p.Coprime j
    · rw [show digits p z j = z j from ite_eq_left v]
      let prev := ∑ t ∈ Finset.range j, (p : E) ^ t * digits p z t
      have pin : prev ∈ A :=
        A.sum_mem fun t ht =>
          A.mul_mem (A.toSubalgebra.pow_mem (A.natCast_mem p) _)
            (ih t (Finset.mem_range.mp ht) (by have := Finset.mem_range.mp ht; omega))
      let y := (b - prev) / (p : E) ^ j
      have yn : y ∈ A :=
        A.div_mem (A.sub_mem (mem_adjoin_simple_self (K p) b) pin)
          (A.toSubalgebra.pow_mem (A.natCast_mem p) _)
      have pn : (p : E) ≠ 0 := norm_pos_iff.mp (pnorm (E := E) (p := p) ▸ (delta p).1)
      have near : ‖z j - y‖ < 1 := by
        rw [norm_sub_rev]
        have e : y - z j = (b - sm p z j) / (p : E) ^ j := by
          dsimp [y, sm, prev]
          rw [Finset.sum_range_succ]; rw [show digits p z j = z j from ite_eq_left v]
          field_simp; ring
        rw [e, norm_div, norm_pow, pnorm, div_lt_one (pow_pos (delta p).1 _)]
        exact hi j hj
      have sep := Algebra.IsSeparable.isSeparable (K p) (z j)
      have kk :=
        IsKrasner.krasner sep (IsAlgClosed.splits _)
          (Algebra.IsIntegral.isIntegral (R := K p) y)
          (fun x conj ne =>
            near.trans_le
              (le_of_not_gt
                (fun h =>
                  ne
                    (noClose v.1 v.2 (hz j v.1 v.2).pow_eq_one
                      (by
                        obtain ⟨g, hg⟩ := isConjRoot_iff_exists_algEquiv.mp conj
                        apply g.injective
                        rw [map_pow, map_one, hg, (hz j v.1 v.2).pow_eq_one])
                      h))))
      exact (adjoin_simple_le_iff.mpr yn) kk
    · simp [digits, v]

private lemma oneField (z : ℕ → E)
    (hz : ∀ n, 0 < n → p.Coprime n → IsPrimitiveRoot (z n) n) (N : ℕ) :
    (K p)⟮sm p z N⟯ = adjoin (K p) (z '' (indices p N : Set ℕ)) := by
  let A := adjoin (K p) (z '' (indices p N : Set ℕ))
  refine le_antisymm (adjoin_simple_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
  · apply A.sum_mem; intro i hi
    apply A.mul_mem (A.toSubalgebra.pow_mem (A.natCast_mem p) _)
    by_cases h : 0 < i ∧ p.Coprime i
    · rw [show digits p z i = z i from ite_eq_left h]
      exact subset_adjoin _ _ ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩, rfl⟩
    · simp [digits, h]
  · rintro x ⟨j, hj, rfl⟩; obtain ⟨jN, h⟩ := Finset.mem_filter.mp hj
    have key :=
      extract z hz (b := sm p z N) N
        (fun i ih =>
          (tail z hz i N ih).trans_lt
            (by
              rw [pow_succ]
              exact mul_lt_of_lt_one_right (pow_pos (delta p).1 _) (delta p).2))
        j (by have := Finset.mem_range.mp jN; omega)
    exact (show digits p z j = z j from ite_eq_left h) ▸ key

private lemma periodDiv (p n j : ℕ) [Fact p.Prime] :
    orderOf (p : ZMod n) ∣ j ↔ n ∣ p ^ j - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod n),
    ZMod.natCast_eq_natCast_iff]
  exact
    Nat.ModEq.comm.trans
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos))

private lemma finiteLayer {W : Type*} [Field W] [CharZero W] [Algebra (K p) W] (z : ℕ → W)
    (s : Finset ℕ) (hi : ∀ i ∈ s, 0 < i ∧ p.Coprime i ∧ IsPrimitiveRoot (z i) i) :
    finrank (K p) (adjoin (K p) (z '' (s : Set ℕ))) =
      s.lcm (fun i => orderOf (p : ZMod i)) := by
  classical
  have ex :
    ∃ w : W,
      IsPrimitiveRoot w (s.lcm id) ∧
        adjoin (K p) (z '' (s : Set ℕ)) = (K p)⟮w⟯ ∧
          0 < s.lcm id ∧ p.Coprime (s.lcm id) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp, by simp, by simp⟩
    | @insert i s h
      ih =>
      obtain ⟨u, hu, eq, pos, cp⟩ := ih (fun t ht => hi _ (Finset.mem_insert_of_mem ht))
      obtain ⟨ip, ic, iz⟩ := hi i (Finset.mem_insert_self ..)
      obtain ⟨w, hw⟩ : ∃ w : W, IsPrimitiveRoot w (i.lcm (s.lcm id)) :=
        ⟨_, iz.pow_mul_pow_lcm hu ip.ne' pos.ne'⟩
      rw [Finset.lcm_insert]
      change
        ∃ w : W,
          IsPrimitiveRoot w (i.lcm (s.lcm id)) ∧
            _ ∧ 0 < i.lcm (s.lcm id) ∧ p.Coprime (i.lcm (s.lcm id))
      refine
        ⟨w, hw, ?_, Nat.lcm_pos ip pos,
          (ic.mul_right cp).coprime_dvd_right
            (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))⟩
      rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union, adjoin_union, eq,
        ← adjoin_union, Set.singleton_union]
      apply toSubalgebra_injective
      have ints : ∀ x ∈ ({z i, u} : Set W), IsAlgebraic (K p) x := by
        intro x hx; rcases hx with h | h
        · exact h ▸ (iz.isIntegral ip).tower_top.isAlgebraic
        · exact (Set.mem_singleton_iff.mp h) ▸ (hu.isIntegral pos).tower_top.isAlgebraic
      rw [adjoin_toSubalgebra_of_isAlgebraic ints,
        adjoin_simple_toSubalgebra_of_isAlgebraic
          (hw.isIntegral (Nat.lcm_pos ip pos)).tower_top.isAlgebraic]
      exact iz.adjoin_pair_eq (K p) hu ip.ne' pos.ne' hw
  obtain ⟨w, hw, eq, pos, cp⟩ := ex; rw [eq, localDegree pos cp hw]
  apply Nat.dvd_antisymm
  · rw [periodDiv]; apply Finset.lcm_dvd; intro i h
    exact (periodDiv ..).mp (Finset.dvd_lcm (f := fun i => orderOf (p : ZMod i)) h)
  · apply Finset.lcm_dvd; intro i h
    exact
      (periodDiv ..).mpr
        ((Finset.dvd_lcm (f := id) h).trans ((periodDiv ..).mp (dvd_refl _)))

/-- **A Cauchy series with no algebraic limit over the p-adics.**
For each $n\ge1$ prime to $p$ let $\zeta_n$ be a primitive $n$th root of unity, and let
$s_N=\sum_{n\le N,\ p\nmid n}\zeta_np^n$. Then $\mathbb Q_p(s_N)=\mathbb Q_p(\zeta_n: n\le N,\
p\nmid n)$, of degree the lcm of the orders of $p$ modulo those $n$. The $s_N$ are Cauchy but have
no limit in an algebraic closure of $\mathbb Q_p$.

Source: posed as an exercise in J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08, Exercise 7-7, p. 134, with Milne’s solution on pp. 157–158. The finite-stage equality of fields and exact degree formula are derived here.
-/
public theorem prime_to_p_cyclotomic_digit_series_has_no_algebraic_limit (p : ℕ)
    [Fact p.Prime] (E : Type*) [NormedField E] [NormedAlgebra ℚ_[p] E] [IsAlgClosed E]
    [Algebra.IsAlgebraic ℚ_[p] E] (z : ℕ → E)
    (hz : ∀ n, 0 < n → p.Coprime n → IsPrimitiveRoot (z n) n) :
    let I (N : ℕ) := (Finset.range (N + 1)).filter fun n => 0 < n ∧ p.Coprime n
    let s (N : ℕ) := ∑ n ∈ I N, (p : E) ^ n * z n
    (∀ N,
        (ℚ_[p])⟮s N⟯ = adjoin ℚ_[p] (z '' (I N : Set ℕ)) ∧
          finrank ℚ_[p] ((ℚ_[p])⟮s N⟯) = (I N).lcm fun n => orderOf (p : ZMod n)) ∧
      CauchySeq s ∧ ¬∃ b : E, Tendsto s atTop (𝓝 b) := by
  intro I s
  have ch : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  have ul : IsUltrametricDist E := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have val (n) : s n = sm p z n := by
    simp only [s, I, sm, digits, Finset.sum_filter, mul_ite, mul_zero]
  have zero : Tendsto (fun n : ℕ => δ p ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (delta p).1.le (delta p).2
  refine
    ⟨fun n =>
      ⟨by rw [val]; exact oneField z hz n, by
        rw [val, oneField z hz]
        exact
          finiteLayer z _
            (fun i hi => by
              have h := (Finset.mem_filter.mp hi).2
              exact ⟨h.1, h.2, hz i h.1 h.2⟩)⟩,
      ?_, ?_⟩
  · apply Metric.cauchySeq_iff'.mpr; intro ε ep
    obtain ⟨N, hN⟩ := eventually_atTop.mp (zero.eventually_lt_const ep)
    refine ⟨N, fun n hn => ?_⟩; rw [dist_eq_norm, val, val]
    exact (tail z hz N n hn).trans_lt (hN _ (by omega))
  · rintro ⟨b, lim⟩; let A := (ℚ_[p])⟮b⟯
    have finiteA :=
      adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) b)
    have near (i) : ‖b - sm p z i‖ ≤ δ p ^ (i + 1) := by
      apply le_of_tendsto ((lim.sub_const (sm p z i)).norm)
      filter_upwards [eventually_ge_atTop i] with n hn; rw [val]; exact tail z hz i n hn
    have digitsIn (i : ℕ) (ip : 0 < i) (c : p.Coprime i) : z i ∈ A := by
      have e :=
        extract z hz (b := b) i
          (fun j _ =>
            (near j).trans_lt
              (by
                rw [pow_succ]
                exact mul_lt_of_lt_one_right (pow_pos (delta p).1 _) (delta p).2))
          i le_rfl
      exact (show digits p z i = z i from ite_eq_left ⟨ip, c⟩) ▸ e
    let d := finrank ℚ_[p] A; let n := p ^ (d + 1) - 1
    have hp := (Fact.out : p.Prime).one_lt
    have pd : 1 < p ^ (d + 1) := Nat.one_lt_pow (by omega) hp
    have nn : 0 < n := by dsimp [n]; omega
    have cop : p.Coprime n := by
      apply (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr; intro H
      have d1 := Nat.dvd_sub (dvd_pow_self p (by omega : d + 1 ≠ 0)) H
      have eq : p ^ (d + 1) - n = 1 := by dsimp [n]; omega
      rw [eq] at d1; exact (Fact.out : Nat.Prime p).not_dvd_one d1
    have deg := finrank_le_of_le_right (adjoin_simple_le_iff.mpr (digitsIn n nn cop))
    rw [localDegree nn cop (hz n nn cop)] at deg; have dpos : 0 < d := Module.finrank_pos
    have ordpos : 0 < orderOf (p : ZMod n) := by
      let nz : NeZero n := ⟨nn.ne'⟩
      rw [show (p : ZMod n) = (ZMod.unitOfCoprime p cop : (ZMod n)ˣ) from rfl,
        orderOf_units]
      exact orderOf_pos _
    have dvd := (periodDiv p n _).mp (dvd_refl (orderOf (p : ZMod n)))
    change orderOf (p : ZMod n) ≤ d at deg; have hh := Nat.pow_le_pow_right hp.le deg
    have less := Nat.pow_lt_pow_right hp (show d < d + 1 by omega)
    have bound := Nat.le_of_dvd (by have h := Nat.one_lt_pow ordpos.ne' hp; omega) dvd
    dsimp only [n] at bound; omega


end Padic
