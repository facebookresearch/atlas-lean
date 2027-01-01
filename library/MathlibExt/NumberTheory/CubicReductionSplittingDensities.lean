/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FrobeniusDensity
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Discriminant
import Mathlib.Tactic

/-!
# The three splitting densities of an irreducible cubic

## References

* J. S. Milne, *Class Field Theory*, Chapter VI, Example 3.7.
-/
open NumberField Polynomial Filter Topology Asymptotics FrobeniusDensity
namespace Polynomial
private noncomputable def count (f : ℤ[X]) (p : ℕ) : ℕ :=
  if hp : p.Prime then
    letI _cubicCountPrime : Fact p.Prime := ⟨hp⟩
    (f.map (Int.castRingHom (ZMod p))).roots.toFinset.card
  else 0

private noncomputable abbrev castQ (f : ℤ[X]) :=
  f.map (Int.castRingHom ℚ)

private noncomputable abbrev red (f : ℤ[X]) (p : ℕ) :=
  f.map (Int.castRingHom (ZMod p))

private lemma exponentNZ {K : Type*} [Field K] [NumberField K] (pb : PowerBasis ℚ K)
    (a : 𝓞 K) (eq : pb.gen = a.val) : NumberField.RingOfIntegers.exponent a ≠ 0 := by
  let D := Algebra.discr ℚ pb.basis
  have nz : D ≠ 0 := (Algebra.discr_isUnit_of_basis ℚ pb.basis).ne_zero
  have int : IsIntegral ℤ D :=
    Algebra.discr_isIntegral ℚ fun i => by rw [pb.basis_eq_pow, eq]; exact a.prop.pow _
  obtain ⟨d, dd⟩ := (IsIntegralClosure.isIntegral_iff (A := ℤ)).mp int
  change (d : ℚ) = D at dd
  have inside : d ∈ (conductor ℤ a).under ℤ := by
    change (d : 𝓞 K) ∈ conductor ℤ a; rw [mem_conductor_iff]; intro y
    have h :=
      Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := pb)
        (by rw [eq]; exact a.prop : IsIntegral ℤ pb.gen) y.prop
    change D • (y : K) ∈ Algebra.adjoin ℤ ({ pb.gen } : Set K) at h
    rw [eq, ← dd, Algebra.smul_def] at h
    let ι : 𝓞 K →ₐ[ℤ] K := IsScalarTower.toAlgHom ℤ (𝓞 K) K
    have h' : ι ((d : 𝓞 K) * y) ∈ (Algebra.adjoin ℤ ({ a } : Set (𝓞 K))).map ι := by
      rw [AlgHom.map_adjoin, Set.image_singleton, map_mul, map_intCast]
      change (d : K) * (y : K) ∈ Algebra.adjoin ℤ ({(a : K)} : Set K)
      simpa only [eq_intCast, map_intCast] using h
    obtain ⟨v, hv, he⟩ := h'; exact (Subtype.val_injective he) ▸ hv
  intro h
  have bot : (conductor ℤ a).under ℤ = ⊥ := by
    rw [← Int.ideal_span_absNorm_eq_self ((conductor ℤ a).under ℤ)]
    change Ideal.span {((NumberField.RingOfIntegers.exponent a : ℕ) : ℤ)} = ⊥; simp [h]
  rw [bot, Ideal.mem_bot] at inside; exact nz (by rw [← dd, inside, Int.cast_zero])

private lemma countGood {K : Type*} [Field K] [NumberField K] (a : 𝓞 K) (p : ℕ)
    [Fact p.Prime] (good : ¬p ∣ NumberField.RingOfIntegers.exponent a) :
    degOneCount K p = count (minpoly ℤ a) p := by
  classical
  let q := ratPrimeIdeal p; let primes := q.primesOver (𝓞 K)
  let M := NumberField.RingOfIntegers.monicFactorsMod a p
  let φ := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod good
  let f := red (minpoly ℤ a) p
  have nz : f ≠ 0 := ((minpoly.monic a.isIntegral).map _).ne_zero
  have pp := (Fact.out : p.Prime)
  have ok (x : primes) : Nat.card ((𝓞 K) ⧸ x.val) = p ↔ (φ x).val.natDegree = 1 := by
    have lp := x.prop.2; have pr := x.prop.1
    have m := Ideal.natAbs_pow_inertiaDeg (p : ℤ) x.val
    rw [Int.natAbs_natCast,
      NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply good x] at m
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at m; rw [← m]
    simpa only [pow_one] using
      (pow_right_inj₀ (m := (φ x).val.natDegree) (n := 1) pp.pos pp.ne_one)
  let A := { x : primes // Nat.card ((𝓞 K) ⧸ x.val) = p }
  let B := { x : M // x.val.natDegree = 1 }
  let α : A ≃ B := φ.subtypeEquiv ok
  let β : B ≃ ↥f.roots.toFinset :=
    { toFun := fun x =>
        ⟨-x.val.val.coeff 0, by
          apply Multiset.mem_toFinset.mpr; apply (mem_roots nz).mpr
          apply
            Polynomial.IsRoot.dvd (hpq :=
              NumberField.RingOfIntegers.monicFactorsMod_dvd_map_minpoly x.val)
          rw [(NumberField.RingOfIntegers.monic_monicFactorsMod x.val).eq_X_add_C x.prop]
          simp⟩
      invFun := fun x =>
        ⟨⟨X - C x.val,
            NumberField.RingOfIntegers.mem_monicFactorsMod_iff.mpr
              ⟨irreducible_X_sub_C _, monic_X_sub_C _,
                dvd_iff_isRoot.mpr
                  ((mem_roots nz).mp (Multiset.mem_toFinset.mp x.prop))⟩⟩,
          natDegree_X_sub_C _⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext
        change X - C (-x.val.val.coeff 0) = x.val.val; rw [C_neg, sub_neg_eq_add]
        exact
          ((NumberField.RingOfIntegers.monic_monicFactorsMod x.val).eq_X_add_C
              x.prop).symm
      right_inv := fun x => by apply Subtype.ext; simp }
  have r := Nat.card_congr (α.trans β); rw [degOneCount_of_prime K pp]; unfold count
  rw [dite_eq_left pp]; convert r using 1
  · exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter ..).symm
  · exact (Nat.card_eq_fintype_card.trans (Fintype.card_coe _)).symm

private lemma models (f : ℤ[X]) (fm : f.Monic) (ir : Irreducible (castQ f)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (D : ℕ),
      D ≠ 0 ∧ ∀ p : ℕ, ¬p ∣ D → degOneCount K p = count f p := by
  let g := castQ f; let fg : Fact (Irreducible g) := ⟨ir⟩; let K := AdjoinRoot g
  let b := AdjoinRoot.powerBasis ir.ne_zero; let z := AdjoinRoot.root g
  have nf : NumberField K := NumberField.of_module_finite ℚ K
  have val : aeval z f = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    change aeval (AdjoinRoot.root g) g = 0
    exact (AdjoinRoot.aeval_eq g).trans (AdjoinRoot.mk_self)
  let a : 𝓞 K := ⟨z, f, fm, val⟩; have gen : b.gen = a.val := AdjoinRoot.powerBasis_gen _
  have min : minpoly ℤ a = f := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have eq := minpoly.isIntegrallyClosed_eq_field_fractions ℚ K a.isIntegral
    change (minpoly ℤ a).map (algebraMap ℤ ℚ) = g; rw [← eq]; change minpoly ℚ z = g
    exact
      (minpoly.eq_of_irreducible_of_monic ir
          (by exact (AdjoinRoot.aeval_eq g).trans (AdjoinRoot.mk_self)) (fm.map _)).symm
  refine
    ⟨K, inferInstance, nf, NumberField.RingOfIntegers.exponent a, exponentNZ b a gen, ?_⟩
  intro p good; by_cases hp : p.Prime
  · have pf : Fact p.Prime := ⟨hp⟩; simpa only [min] using countGood a p good
  · rw [degOneCount_of_not_prime K hp]; simp [count, hp]

private abbrev atOne :=
  𝓝[>] (1 : ℝ)

private noncomputable abbrev scale (s : ℝ) :=
  -Real.log (s - 1)

private noncomputable abbrev series (a : ℕ → ℝ) (s : ℝ) (p : ℕ) :=
  a p * (p : ℝ) ^ (-s)

private def HasD (a : ℕ → ℝ) (d : ℝ) :=
  (∀ s : ℝ, 1 < s → Summable (series a s)) ∧
    Tendsto (fun s => (∑' p, series a s p) / scale s) atOne (𝓝 d)

private lemma grows : Tendsto scale atOne atTop := by
  apply Filter.tendsto_neg_atBot_atTop.comp; apply Real.tendsto_log_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr; refine ⟨?_, ?_⟩
  · simpa only [sub_self] using
      ((show Tendsto (fun s : ℝ => s) atOne (𝓝 1) from nhdsWithin_le_nhds).sub_const
        (1 : ℝ))
  · filter_upwards [self_mem_nhdsWithin (a := 1) (s := Set.Ioi (1 : ℝ))] with x hx
    exact sub_pos.mpr hx

private lemma densityModel (K : Type*) [Field K] [NumberField K] (S : Finset ℕ) :
    HasD (fun p => if p ∈ S then 0 else (degOneCount K p : ℝ)) 1 := by
  let a (p : ℕ) : ℝ := if p ∈ S then 0 else degOneCount K p
  refine ⟨fun _ hs => summable_degOne_term K S hs, ?_⟩
  have g : Tendsto (fun s => ‖scale s‖) atOne atTop :=
    tendsto_atTop_mono (fun _ => le_abs_self _) grows
  have b :=
    ((degOneSum_add_log_isBigO K S).trans_isLittleO
        ((isLittleO_one_left_iff ℝ).mpr g)).tendsto_div_nhds_zero
  change
    Tendsto (fun s => ((∑' p, series a s p) + Real.log (s - 1)) / scale s) atOne
      (𝓝 0) at b
  have t := b.add_const 1; rw [zero_add] at t; apply t.congr'
  filter_upwards [grows.eventually_gt_atTop 0] with s hs
  change
    (((∑' p, series a s p) + Real.log (s - 1)) / scale s) + 1 =
      (∑' p, series a s p) / scale s
  exact
    (show ∀ a z : ℝ, z ≠ 0 → (a + z) / (-z) + 1 = a / (-z) by
        intro a z nz; field_simp
        ring)
      _ _ (fun eq => (ne_of_gt hs) (by simp only [scale, eq, neg_zero]))

private lemma densitySub {a b : ℕ → ℝ} {x y : ℝ} (ha : HasD a x) (hb : HasD b y) :
    HasD (fun p => a p - b p) (x - y) := by
  refine ⟨fun s hs => ?_, (ha.2.sub hb.2).congr' ?_⟩
  · change Summable (fun p => (a p - b p) * (p : ℝ) ^ (-s))
    simpa only [series, sub_mul] using (ha.1 s hs).sub (hb.1 s hs)
  · filter_upwards [self_mem_nhdsWithin (a := 1) (s := Set.Ioi (1 : ℝ))] with s hs
    simp only [series, sub_mul, (ha.1 s hs).tsum_sub (hb.1 s hs), sub_div]

private lemma densityMul (k : ℝ) {a : ℕ → ℝ} {x : ℝ} (h : HasD a x) :
    HasD (fun p => k * a p) (k * x) := by
  refine ⟨fun s hs => ?_, (h.2.const_mul k).congr' ?_⟩
  · change Summable (fun p => k * a p * (p : ℝ) ^ (-s))
    simpa only [series, mul_assoc] using (h.1 s hs).mul_left k
  · filter_upwards [self_mem_nhdsWithin (a := 1) (s := Set.Ioi (1 : ℝ))] with s hs
    simp only [series, mul_assoc, (h.1 s hs).tsum_mul_left k, mul_div_assoc]

private lemma finiteChange {a b : ℕ → ℝ} (S : Finset ℕ) (hEq : ∀ n ∉ S, a n = b n) {d : ℝ}
    (h : HasD a d) : HasD b d := by
  let z (n : ℕ) := b n - a n
  have outside (s : ℝ) (n : ℕ) (hn : n ∉ S) : series z s n = 0 := by
    simp only [z, series, hEq n hn, sub_self, zero_mul]
  have sm (s : ℝ) : Summable (series z s) :=
    summable_of_ne_finset_zero fun n hn => outside s n hn
  have eq (s : ℝ) (hs : 1 < s) :
    ∑' n, series b s n = (∑' n, series a s n) + ∑ n ∈ S, series z s n := by
    have fin : ∑' n, series z s n = ∑ n ∈ S, series z s n :=
      tsum_eq_sum (fun n hn => outside s n hn)
    rw [← fin, ← (h.1 s hs).tsum_add (sm s)]; congr 1; apply _root_.funext; intro n
    dsimp [series, z]; ring
  have cont :
    Tendsto (fun s : ℝ => ∑ n ∈ S, series z s n) atOne (𝓝 (∑ n ∈ S, series z 1 n)) := by
    apply tendsto_finsetSum; intro n hn; by_cases e : n = 0
    · subst n; apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (a := 1) (s := Set.Ioi (1 : ℝ))] with s hs
      simp [series, Real.zero_rpow (by linarith [show 1 < s from hs] : -s ≠ 0)]
    · change Tendsto (fun s : ℝ => z n * (n : ℝ) ^ (-s)) atOne _
      exact
        (continuous_const.mul
              ((Real.continuous_const_rpow (by positivity : (n : ℝ) ≠ 0)).comp
                continuous_neg)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
  refine ⟨fun s hs => ?_, ?_⟩
  · exact ((h.1 s hs).add (sm s)).congr (fun n => by dsimp [series, z]; ring)
  · have t := h.2.add (cont.div_atTop grows); rw [add_zero] at t
    exact
      t.congr'
        (by
          filter_upwards [self_mem_nhdsWithin (a := 1) (s := Set.Ioi (1 : ℝ))] with s hs
          rw [eq s hs, add_div])

private lemma densityCount {f : ℤ[X]} (fm : f.Monic) (ir : Irreducible (castQ f)) :
    HasD (fun p => (count f p : ℝ)) 1 := by
  obtain ⟨K, fld, nf, D, nz, h⟩ := models f fm ir
  classical refine finiteChange D.divisors (fun n hn => ?_) (densityModel K ∅)
  rw [ite_eq_right (Finset.notMem_empty _),
    h _ (fun d => hn (Nat.mem_divisors.mpr ⟨d, nz⟩))]

private def fixedCount (π : Equiv.Perm (Fin 3)) :=
  (Finset.univ.filter (fun i => π i = i)).card

private lemma perm3 {T : Type*} [Field T] [NeZero (2 : T)] (v : Fin 3 → T)
    (inj : Function.Injective v) (π : Equiv.Perm (Fin 3)) :
    let V (a b c : T) := (a - b) * (a - c) * (b - c)
    (fixedCount π = 0 ∨ fixedCount π = 1 ∨ fixedCount π = 3) ∧
      (V (v (π 0)) (v (π 1)) (v (π 2)) = V (v 0) (v 1) (v 2) ↔ fixedCount π ≠ 1) := by
  intro V
  have nz : V (v 0) (v 1) (v 2) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr (inj.ne (by decide)))
        (sub_ne_zero.mpr (inj.ne (by decide))))
      (sub_ne_zero.mpr (inj.ne (by decide)))
  have opp : -V (v 0) (v 1) (v 2) ≠ V (v 0) (v 1) (v 2) := by
    intro eq; have h : (2 : T) * V (v 0) (v 1) (v 2) = 0 := by linear_combination -eq
    exact nz ((mul_eq_zero.mp h).resolve_left (NeZero.ne _))
  have cards :
    fixedCount π =
      (if π 0 = 0 then 1 else 0) + (if π 1 = 1 then 1 else 0) +
        (if π 2 = 2 then 1 else 0) := by
    unfold fixedCount
    have eq := Finset.sum_boole (R := ℕ) (fun i : Fin 3 => π i = i) Finset.univ
    simpa only [Nat.cast_id, Fin.sum_univ_three, add_assoc] using eq.symm
  have ne01 := π.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have ne02 := π.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have ne12 := π.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have choices :=
    (by decide +kernel :
        ∀ a b c : Fin 3,
          a ≠ b →
            a ≠ c →
              b ≠ c →
                (a = 0 ∧ b = 1 ∧ c = 2) ∨
                  (a = 0 ∧ b = 2 ∧ c = 1) ∨
                    (a = 1 ∧ b = 0 ∧ c = 2) ∨
                      (a = 1 ∧ b = 2 ∧ c = 0) ∨
                        (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0))
      _ _ _ ne01 ne02 ne12
  rcases choices with ⟨e, f, g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ |
    ⟨e, f, g⟩
  · rw [e, f, g] at cards ⊢; norm_num at cards; rw [cards]; refine ⟨by decide, ?_⟩
    rw [iff_true_intro (by decide : (3 : ℕ) ≠ 1), iff_true]
  · rw [e, f, g] at cards ⊢; norm_num at cards; rw [cards]; refine ⟨by decide, ?_⟩
    simp only [ne_eq, not_true_eq_false, iff_false]; intro he; apply opp; dsimp [V] at *
    linear_combination he
  · rw [e, f, g] at cards ⊢; norm_num at cards; rw [cards]; refine ⟨by decide, ?_⟩
    simp only [ne_eq, not_true_eq_false, iff_false]; intro he; apply opp; dsimp [V] at *
    linear_combination he
  · rw [e, f, g] at cards ⊢; norm_num at cards; rw [cards]; refine ⟨by decide, ?_⟩
    rw [iff_true_intro (by decide : (0 : ℕ) ≠ 1), iff_true]; dsimp [V]; ring
  · rw [e, f, g] at cards ⊢; norm_num at cards; rw [cards]; refine ⟨by decide, ?_⟩
    rw [iff_true_intro (by decide : (0 : ℕ) ≠ 1), iff_true]; dsimp [V]; ring
  · rw [e, f, g] at cards ⊢; norm_num at cards; rw [cards]; refine ⟨by decide, ?_⟩
    simp only [ne_eq, not_true_eq_false, iff_false]; intro he; apply opp; dsimp [V] at *
    linear_combination he

private lemma frobFix {p : ℕ} [Fact p.Prime] {T : Type*} [Field T] [Algebra (ZMod p) T]
    (x : T) : x ^ p = x ↔ ∃ u : ZMod p, algebraMap (ZMod p) T u = x := by
  classical
  let g : T[X] := X ^ p - X; have pp := (Fact.out : Nat.Prime p)
  have deg : g.natDegree = p := natDegree_X_pow_sub_X pp.one_lt
  have nz : g ≠ 0 := by intro e; rw [e, natDegree_zero] at deg; exact pp.ne_zero deg.symm
  let u (a : ZMod p) : ↥g.roots.toFinset :=
    ⟨algebraMap _ _ a,
      Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (by simp [IsRoot.def, g, ← map_pow]))⟩
  have inj : Function.Injective u := fun _ _ e =>
    (algebraMap (ZMod p) T).injective (congrArg Subtype.val e)
  have ca := Fintype.card_le_of_injective u inj
  have up := g.roots.toFinset_card_le.trans (card_roots' g); rw [deg] at up
  rw [Fintype.card_coe, ZMod.card] at ca
  have onto :=
    ((Fintype.bijective_iff_injective_and_card u).mpr
        ⟨inj, by rw [ZMod.card, Fintype.card_coe]; omega⟩).2
  constructor
  · intro hx
    let t : ↥g.roots.toFinset :=
      ⟨x, Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (by simp [g, IsRoot.def, hx]))⟩
    obtain ⟨a, h⟩ := onto t; exact ⟨a, congrArg Subtype.val h⟩
  · rintro ⟨a, rfl⟩; rw [← map_pow, ZMod.pow_card]

private lemma finiteShape {p : ℕ} [Fact p.Prime] [NeZero (2 : ZMod p)]
    (g : Cubic (ZMod p)) (m : g.a = 1) (nz : g.discr ≠ 0) :
    let n := g.toPoly.roots.toFinset.card
    (n = 0 ∨ n = 1 ∨ n = 3) ∧ (IsSquare g.discr ↔ n ≠ 1) := by
  classical
  let F := ZMod p; let T := g.toPoly.SplittingField; let φ := algebraMap F T
  have gc : g.a ≠ 0 := m.trans_ne one_ne_zero
  have split := SplittingField.splits g.toPoly
  obtain ⟨a, b, c, roots⟩ := (Cubic.splits_iff_roots_eq_three (φ := φ) gc).mp split
  have ds := Cubic.discr_eq_prod_three_roots gc roots
  rw [m, map_one, one_mul, one_mul] at ds
  have ⟨ab, ac, bc⟩ := (Cubic.discr_ne_zero_iff_roots_ne gc roots).mp nz
  let v : Fin 3 → T := ![a, b, c]
  have inj : Function.Injective v := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all [v, ne_comm]
  let A := (g.map φ).roots.toFinset
  let v' (i : Fin 3) : A := ⟨v i, by fin_cases i <;> simp [A, roots, v]⟩
  have bij : Function.Bijective v' :=
    ⟨fun _ _ h => inj (congrArg Subtype.val h),
      by
      rintro ⟨x, hx⟩; have e : x = a ∨ x = b ∨ x = c := by simpa [A, roots] using hx
      rcases e with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩⟩
  let label := Equiv.ofBijective v' bij
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F T
  have σpow (x : T) : σ x = x ^ p := by
    change x ^ (Fintype.card (ZMod p)) = x ^ p
    rw [ZMod.card]
  have stable (i : Fin 3) : σ (v i) ∈ A := by
    have hi := (v' i).prop
    rw [Multiset.mem_toFinset, Cubic.map_roots,
      mem_roots (map_ne_zero (Cubic.ne_zero_of_a_ne_zero gc))] at hi ⊢
    change (g.toPoly.map φ).eval _ = 0 at hi ⊢; rw [eval_map] at hi ⊢
    change aeval (v i) g.toPoly = 0 at hi; change aeval (σ (v i)) g.toPoly = 0
    rw [aeval_algHom_apply, hi, map_zero]
  let πf (i : Fin 3) := label.symm ⟨σ (v i), stable i⟩
  have piInj : Function.Injective πf := fun i j h =>
    inj (σ.injective (congrArg Subtype.val (label.symm.injective h)))
  let π := Equiv.ofBijective πf (Finite.injective_iff_bijective.mp piInj)
  have move (i : Fin 3) : v (π i) = σ (v i) :=
    congrArg Subtype.val (label.apply_symm_apply _)
  have root_iff (y : F) : y ∈ g.toPoly.roots.toFinset ↔ φ y ∈ A := by
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset, Cubic.map_roots,
      mem_roots (Cubic.ne_zero_of_a_ne_zero gc),
      mem_roots (map_ne_zero (Cubic.ne_zero_of_a_ne_zero gc))]
    rw [IsRoot.def, IsRoot.def, eval_map_apply]
    exact (map_eq_zero_iff φ φ.injective).symm
  let U := Finset.univ.filter fun i : Fin 3 => π i = i
  let u (x : ↥g.toPoly.roots.toFinset) := label.symm ⟨φ x, (root_iff x).mp x.prop⟩
  have ux (x : ↥g.toPoly.roots.toFinset) : v (u x) = φ x :=
    congrArg Subtype.val (label.apply_symm_apply _)
  let f (x : ↥g.toPoly.roots.toFinset) : U :=
    ⟨u x,
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, inj (by rw [move, ux]; exact σ.commutes _)⟩⟩
  have fb : Function.Bijective f := by
    constructor
    · intro x y e; apply Subtype.ext; apply φ.injective; rw [← ux, ← ux]
      exact congrArg v (congrArg Subtype.val e)
    · rintro ⟨i, hi⟩; have h : π i = i := (Finset.mem_filter.mp hi).2
      obtain ⟨y, hy⟩ := (frobFix (v i)).mp (by rw [← σpow, ← move, h])
      have mem := (root_iff y).mpr (hy ▸ (v' i).prop)
      exact ⟨⟨y, mem⟩, Subtype.ext (inj ((ux _).trans hy))⟩
  have card := Fintype.card_congr (Equiv.ofBijective f fb)
  rw [Fintype.card_coe, Fintype.card_coe] at card
  change g.toPoly.roots.toFinset.card = fixedCount π at card
  let w := (a - b) * (a - c) * (b - c); have sq : w ^ 2 = φ g.discr := ds.symm
  have sqiff : IsSquare g.discr ↔ σ w = w := by
    constructor
    · rintro ⟨t, eq⟩
      have v : w = φ t ∨ w = -φ t :=
        sq_eq_sq_iff_eq_or_eq_neg.mp (sq.trans (by rw [eq, map_mul, pow_two]))
      rcases v with v | v
      · rw [v]; exact σ.commutes t
      · rw [v, map_neg, σ.commutes]
    · intro e; obtain ⟨t, ht⟩ := (frobFix w).mp ((σpow _).symm.trans e)
      refine ⟨t, φ.injective ?_⟩; rw [map_mul, ht, ← sq, pow_two]
  have nn : NeZero (2 : T) :=
    ⟨fun eq => (NeZero.ne (2 : F)) (φ.injective (by rw [map_ofNat, map_zero, eq]))⟩
  obtain ⟨cases, crit⟩ := perm3 v inj π; rw [card, sqiff]; refine ⟨cases, ?_⟩
  simp only [move] at crit
  change ((σ a - σ b) * (σ a - σ c) * (σ b - σ c) = w ↔ _) at crit
  simpa only [w, map_mul, map_sub] using crit

private noncomputable abbrev primes (n : ℕ) : ℝ :=
  if n.Prime then 1 else 0

private lemma allPrimes : HasD primes 1 := by
  have eq : (fun p => (count (X : ℤ[X]) p : ℝ)) = primes := by
    apply _root_.funext; intro p; by_cases hp : Nat.Prime p
    · have pf : Fact p.Prime := ⟨hp⟩; simp [count, primes, hp]
    · simp [count, primes, hp]
  rw [← eq]; exact densityCount monic_X (by simpa [castQ] using (irreducible_X (R := ℚ)))

private noncomputable abbrev discrQuad (δ : ℤ) : ℤ[X] :=
  X ^ 2 - C δ

open Classical in
private lemma quadRoots {F : Type*} [Field F] [DecidableEq F] [NeZero (2 : F)] {x : F}
    (nx : x ≠ 0) : (X ^ 2 - C x).roots.toFinset.card = if IsSquare x then 2 else 0 := by
  classical
  have hn : X ^ 2 - C x ≠ 0 := X_pow_sub_C_ne_zero (by decide) x; by_cases h : IsSquare x
  · rw [ite_eq_left h]; obtain ⟨y, hy⟩ := h
    have yn : y ≠ 0 := fun e => nx (by simpa [e] using hy)
    have neg : y ≠ -y := fun e =>
      yn
        ((mul_eq_zero.mp (show (2 : F) * y = 0 by linear_combination e)).resolve_left
          (NeZero.ne _))
    rw [show (X ^ 2 - C x) = (X - C y) * (X - C (-y)) by rw [hy, C_mul, C_neg]; ring,
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))]
    simp [neg]
  · rw [ite_eq_right h]; apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr; intro y hy; apply h
    have h := (mem_roots hn).mp (Multiset.mem_toFinset.mp hy)
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, pow_two] at h
    exact ⟨y, h.symm⟩

private lemma remPr (δ : ℤ) (n : ℕ) (h : n ∉ (2 * δ.natAbs).divisors) (nz : δ ≠ 0)
    (_pr : Nat.Prime n) : ¬(n : ℤ) ∣ δ ∧ ¬n ∣ 2 := by
  have z : 2 * δ.natAbs ≠ 0 := by positivity
  have no := fun d => h (Nat.mem_divisors.mpr ⟨d, z⟩)
  exact
    ⟨fun d => no ((Int.natAbs_dvd_natAbs.mpr d).mul_left 2), fun d => no (d.mul_right _)⟩

private noncomputable def flags (δ : ℤ) (f : ℤ[X]) (k p : ℕ) : ℝ :=
  if p.Prime ∧ ¬(p : ℤ) ∣ δ ∧ count f p = k then 1 else 0

private lemma oneDensity (g : Cubic ℤ) (hm : g.a = 1) (nz : g.discr ≠ 0) :
    HasD (flags g.discr g.toPoly 1) (if IsSquare g.discr then 0 else 1 / 2) := by
  classical
  let d := g.discr; let f := g.toPoly; let S := (2 * d.natAbs).divisors
  have case1 (p : ℕ) (hp : p.Prime) (hS : p ∉ S) :
    flags d f 1 p = (if IsSquare (d : ZMod p) then 0 else 1) := by
    have pf : Fact p.Prime := ⟨hp⟩; obtain ⟨np, n2⟩ := remPr d p hS nz hp
    have nn : NeZero (2 : ZMod p) := ⟨fun e => n2 ((ZMod.natCast_eq_zero_iff 2 p).mp e)⟩
    have nd : (d : ZMod p) ≠ 0 := fun e =>
      np ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
    let v := g.map (Int.castRingHom (ZMod p))
    have e : v.discr = (d : ZMod p) := by simp [v, d, Cubic.map, Cubic.discr]
    have m : v.a = 1 := by simp [v, Cubic.map, hm]
    have h := (finiteShape v m (e.trans_ne nd)).2; rw [e] at h
    have ct : count f p = v.toPoly.roots.toFinset.card := by
      simp only [count, dite_eq_left hp, v, Cubic.map_toPoly, f]
    dsimp [flags]; rw [ct]; by_cases ss : IsSquare (d : ZMod p) <;> simp_all
  by_cases sq : IsSquare d
  · rw [ite_eq_left sq]
    apply finiteChange (a := fun _ => 0) S _ (by simpa using densityMul 0 allPrimes)
    intro p hS; by_cases hp : p.Prime
    · rw [case1 p hp hS]
      have sqp : IsSquare (d : ZMod p) := sq.map (Int.castRingHom (ZMod p))
      simp only [ite_eq_left sqp]
    · simp [flags, hp]
  · rw [ite_eq_right sq]
    have ir : Irreducible (castQ (discrQuad d)) := by
      rw [castQ, discrQuad, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      apply irreducible_X_pow_sub_C_of_prime Nat.prime_two; intro y hy; apply sq
      apply Rat.isSquare_intCast_iff.mp
      exact ⟨y, by change y ^ 2 = (d : ℚ) at hy; rw [← pow_two]; exact hy.symm⟩
    have den :=
      densitySub allPrimes
        (densityMul (1 / 2) (densityCount (monic_X_pow_sub_C d (by decide)) ir))
    norm_num at den; apply finiteChange S _ den; intro p hS; by_cases hp : p.Prime
    · have pf : Fact p.Prime := ⟨hp⟩; obtain ⟨np, n2⟩ := remPr d p hS nz hp
      have nn : NeZero (2 : ZMod p) :=
        ⟨fun e => n2 ((ZMod.natCast_eq_zero_iff 2 p).mp e)⟩
      have nd : (d : ZMod p) ≠ 0 := fun e =>
        np ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
      rw [case1 p hp hS]
      have pol : red (discrQuad d) p = X ^ 2 - C (d : ZMod p) := by
        simp only [red, discrQuad, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
        rfl
      have cq : count (discrQuad d) p = (X ^ 2 - C (d : ZMod p)).roots.toFinset.card := by
        unfold count; rw [dite_eq_left hp]
        exact congrArg (fun f : (ZMod p)[X] => f.roots.toFinset.card) pol
      change primes p - 1 / 2 * (count (discrQuad d) p : ℝ) = _; rw [cq, quadRoots nd]
      simp only [primes, ite_eq_left hp]; split <;> norm_num
    · simp [count, primes, flags, hp]

/-- **The three splitting densities of a monic integer cubic irreducible over $\mathbb Q$.**
Away from the discriminant, the three possible numbers of linear factors are three, one and
zero. If the discriminant is square, their Dirichlet densities are respectively one third,
zero and two thirds. Otherwise they are one sixth, one half and one third.

Source: J. S. Milne, [*Class Field
Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), VI, Example 3.7, p. 193, gives
the density of complete splitting. The other two limits are derived here.
-/
public theorem irreducible_cubic_reduction_three_splitting_densities (g : Cubic ℤ)
    (hm : g.a = 1) (hi : Irreducible (g.toPoly.map (Int.castRingHom ℚ))) :
    let n (p : ℕ) :=
      if hp : p.Prime then
        letI _cubicReductionPrime : Fact p.Prime := ⟨hp⟩
        (g.toPoly.map (Int.castRingHom (ZMod p))).roots.toFinset.card
      else 0
    let density (k : ℕ) (r : ℝ) :=
      Tendsto
        (fun s : ℝ =>
          (∑' p : ℕ,
              if p.Prime ∧ ¬(p : ℤ) ∣ g.discr ∧ n p = k then (p : ℝ) ^ (-s) else 0) /
            (-Real.log (s - 1)))
        (𝓝[>] 1) (𝓝 r)
    density 3 (if IsSquare g.discr then 1 / 3 else 1 / 6) ∧
      density 1 (if IsSquare g.discr then 0 else 1 / 2) ∧
        density 0 (if IsSquare g.discr then 2 / 3 else 1 / 3) := by
  intro n density
  classical
  let f := g.toPoly; let d := g.discr
  have fm : f.Monic := by
    change f.leadingCoeff = 1
    rw [Cubic.leadingCoeff_of_a_ne_zero (hm.trans_ne one_ne_zero), hm]
  have nz : d ≠ 0 := by
    let T := (castQ f).SplittingField; let φ := (algebraMap ℚ T).comp (Int.castRingHom ℚ)
    let gg := g.map (Int.castRingHom ℚ); have m : gg.a ≠ 0 := by simp [gg, Cubic.map, hm]
    have sp : (gg.toPoly.map (algebraMap ℚ T)).Splits := by
      rw [Cubic.map_toPoly]
      exact SplittingField.splits (castQ f)
    have eq :=
      (Cubic.discr_ne_zero_iff_roots_nodup m sp).mpr
        (by rw [Cubic.map_roots, Cubic.map_toPoly]; exact nodup_roots hi.separable.map)
    intro e; apply eq
    have castD : gg.discr = (d : ℚ) := by simp [gg, Cubic.map, Cubic.discr, d]
    rw [castD, e, Int.cast_zero]
  let r : ℝ := if IsSquare d then 0 else 1 / 2
  have c1 : HasD (flags d f 1) r := oneDensity g hm nz
  have cf : HasD (fun p => (count f p : ℝ)) 1 := densityCount fm hi
  let S := (2 * d.natAbs).divisors
  have off (p : ℕ) (hS : p ∉ S) (hp : p.Prime) :
    ¬(p : ℤ) ∣ d ∧ (count f p = 0 ∨ count f p = 1 ∨ count f p = 3) := by
    have pf : Fact p.Prime := ⟨hp⟩; obtain ⟨np, n2⟩ := remPr d p hS nz hp
    have nn : NeZero (2 : ZMod p) := ⟨fun e => n2 ((ZMod.natCast_eq_zero_iff 2 p).mp e)⟩
    let v := g.map (Int.castRingHom (ZMod p))
    have e : v.discr = (d : ZMod p) := by simp [v, d, Cubic.discr, Cubic.map]
    have m : v.a = 1 := by simp [v, Cubic.map, hm]
    refine ⟨np, ?_⟩
    have ct : count f p = v.toPoly.roots.toFinset.card := by
      simp only [count, dite_eq_left hp, v, Cubic.map_toPoly, f]
    rw [ct]
    exact
      (finiteShape v m
          (e.trans_ne (fun z => np ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z)))).1
  have all (k : ℕ) (x : ℝ) (h : HasD (flags d f k) x) : density k x := by
    apply h.2.congr'; filter_upwards with s; congr 1; apply tsum_congr; intro p
    change
      (if p.Prime ∧ ¬(p : ℤ) ∣ d ∧ count f p = k then (1 : ℝ) else 0) * (p : ℝ) ^ (-s) =
        if p.Prime ∧ ¬(p : ℤ) ∣ d ∧ count f p = k then _ else _
    split <;> simp
  have a3 : HasD (flags d f 3) ((1 - r) / 3) := by
    have den := densityMul (1 / 3) (densitySub cf c1)
    apply finiteChange S _ (by convert den using 1; ring); intro p hS
    by_cases hp : p.Prime
    · obtain ⟨np, z | z | z⟩ := off p hS hp <;> simp [flags, np, hp, z]
    · simp [count, flags, hp]
  have a0 : HasD (flags d f 0) (1 - r - (1 - r) / 3) := by
    apply finiteChange S _ (densitySub (densitySub allPrimes c1) a3); intro p hS
    by_cases hp : p.Prime
    · obtain ⟨np, z | z | z⟩ := off p hS hp <;> simp [flags, primes, np, hp, z]
    · simp [flags, primes, hp]
  refine ⟨?_, ?_, ?_⟩
  · apply all; convert a3 using 1; by_cases hδ : IsSquare g.discr <;> norm_num [r, d, hδ]
  · exact all _ _ c1
  · apply all; convert a0 using 1; by_cases hδ : IsSquare g.discr <;> norm_num [r, d, hδ]


end Polynomial
