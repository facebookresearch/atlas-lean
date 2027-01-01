/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.Normed.Field.Krasner
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Tactic

/-!
# The three ramified factors of a five-adic sextic

## References

* J. S. Milne, *Algebraic Number Theory*, Exercise 7-8(b).
-/
namespace Padic
open Polynomial IntermediateField Module
open scoped IntermediateField
public local instance threeFactorsFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev K :=
  ℚ_[5]

private noncomputable def F (R : Type*) [CommRing R] : R[X] :=
  X ^ 6 + 15 * X ^ 5 + 15 * X ^ 4 + 1875 * X ^ 3 + 1875 * X ^ 2 + 5859375 * X + 5859375

private lemma mon (R : Type*) [Field R] : (F R).Monic := by dsimp [F]; monicity!

private lemma degreeF (R : Type*) [Field R] : (F R).natDegree = 6 := by
  dsimp [F]
  compute_degree!

private lemma ratIrr : Irreducible (F ℚ) := by
  let f := F ℤ; have hm : f.Monic := by dsimp [f, F]; monicity!
  have pr :=
    (Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide))
  have ir : Irreducible f := by
    apply Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(3 : ℤ)}) pr
    · rw [hm.leadingCoeff]; simp [Ideal.mem_span_singleton]
    · intro i hi; have dg : f.degree = 6 := by dsimp [f, F]; compute_degree!
      rw [dg] at hi; have ii : i < 6 := WithBot.coe_lt_coe.mp hi
      interval_cases i <;> norm_num [f, F, coeff_X_pow, coeff_X, Ideal.mem_span_singleton]
    · have dg : f.degree = 6 := by dsimp [f, F]; compute_degree!
      rw [dg]; decide
    · rw [Ideal.span_singleton_pow]; norm_num [f, F, Ideal.mem_span_singleton]
    · exact hm.isPrimitive
  simpa [f, F] using
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp ir

variable {E : Type*} [NormedField E] [NormedAlgebra K E] [IsUltrametricDist E]

private def rad : Fin 3 → ℕ :=
  ![10, 5, 5]

private def aa : Fin 3 → ℕ :=
  ![734750444504680, 743781464675000, 5435606884765625]

private def bb : Fin 3 → ℕ :=
  ![4289216472001, 416971831370410, 165615082498925]

private def cen (u : Fin 3 → E) (i : Fin 3) (s : Bool) :=
  (aa i : E) + (bb i : E) * (if s then -u i else u i)

private def vals : Fin 3 → ℕ :=
  ![1, 3, 5]

private noncomputable abbrev ε : ℝ :=
  1 / 125

omit [IsUltrametricDist E] in
private lemma scalarNorm (n : ℕ) : ‖(n : E)‖ = ‖(n : K)‖ := by
  rw [show (n : E) = algebraMap K E (n : K) by simp, norm_algebraMap']

omit [IsUltrametricDist E] in
private lemma numNorm (a k m : ℕ) (e : a = 5 ^ k * m) (odd : ¬5 ∣ m) :
    ‖(a : E)‖ = (1 / 5 : ℝ) ^ k := by
  rw [scalarNorm, e, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow,
    Padic.norm_p (p := 5),
    (Padic.norm_natCast_eq_one_iff (p := 5) (n := m)).mpr
      ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr odd)]
  norm_num

omit [IsUltrametricDist E] in
private lemma sqn (u : Fin 3 → E) (hu : ∀ i, u i ^ 2 = (rad i : E)) (i) :
    ‖u i‖ ^ 2 = 1 / 5 := by
  rw [← norm_pow, hu]; fin_cases i
  · exact (numNorm (E := E) 10 1 2 (by decide) (by decide)).trans (pow_one _)
  · exact (numNorm (E := E) 5 1 1 (by decide) (by decide)).trans (pow_one _)
  · exact (numNorm (E := E) 5 1 1 (by decide) (by decide)).trans (pow_one _)

omit [NormedAlgebra K E] in
private lemma ultraRight {x y : E} (h : ‖x‖ < ‖y‖) : ‖x + y‖ = ‖y‖ := by
  have l := IsUltrametricDist.norm_add_le_max x y; rw [max_eq_right h.le] at l
  refine le_antisymm l ?_; have m := IsUltrametricDist.norm_add_le_max (x + y) (-x)
  rw [add_neg_cancel_comm, norm_neg] at m; exact (le_max_iff.mp m).resolve_right h.not_ge

private lemma size (u : Fin 3 → E) (hu : ∀ i, u i ^ 2 = (rad i : E)) (i s) :
    ‖cen u i s‖ ^ 2 = (1 / 5 : ℝ) ^ (vals i) := by
  have bs : ‖(bb i : E)‖ = (1 / 5 : ℝ) ^ i.val := by
    fin_cases i
    · exact numNorm (E := E) 4289216472001 0 4289216472001 (by decide) (by decide)
    · exact numNorm (E := E) 416971831370410 1 83394366274082 (by decide) (by decide)
    · exact numNorm (E := E) 165615082498925 2 6624603299957 (by decide) (by decide)
  have as : ‖(aa i : E)‖ ≤ (1 / 5 : ℝ) ^ (i.val + 1) := by
    fin_cases i
    · change ‖(aa 0 : E)‖ ≤ (1 / 5 : ℝ) ^ 1
      rw [show ‖(aa 0 : E)‖ = (1 / 5 : ℝ) ^ 1 from
          numNorm (E := E) 734750444504680 1 146950088900936 (by decide) (by decide)]
    · change ‖(aa 1 : E)‖ ≤ (1 / 5 : ℝ) ^ 2
      rw [show ‖(aa 1 : E)‖ = (1 / 5 : ℝ) ^ 5 from
          numNorm (E := E) 743781464675000 5 238010068696 (by decide) (by decide)]
      norm_num
    · change ‖(aa 2 : E)‖ ≤ (1 / 5 : ℝ) ^ 3
      rw [show ‖(aa 2 : E)‖ = (1 / 5 : ℝ) ^ 11 from
          numNorm (E := E) 5435606884765625 11 111321229 (by decide) (by decide)]
      norm_num
  have uv := sqn u hu i; have un := norm_nonneg (u i)
  have ut : (1 / 5 : ℝ) < ‖u i‖ := by nlinarith
  have lt : ‖(aa i : E)‖ < ‖(bb i : E)‖ * ‖u i‖ :=
    as.trans_lt (by rw [bs, pow_succ]; exact mul_lt_mul_of_pos_left ut (by positivity))
  dsimp only [cen]; have sn : ‖(if s then -(u i) else u i)‖ = ‖u i‖ := by cases s <;> simp
  rw [ultraRight (by rw [norm_mul, sn]; exact lt), norm_mul, sn, mul_pow, bs, uv]
  fin_cases i <;> norm_num [vals]

private lemma errorBound (u : Fin 3 → E) (hu : ∀ i, u i ^ 2 = (rad i : E)) (i s) :
    ‖(F E).eval (cen u i s)‖ < ε ^ 6 := by
  let v := if s then -(u i) else u i
  have h : v ^ 2 = (rad i : E) := by cases s <;> simpa [v] using hu i
  have hv : ‖v‖ ≤ 1 := by
    have sq := sqn u hu i; have e : ‖v‖ = ‖u i‖ := by cases s <;> simp [v]
    rw [e]; nlinarith [norm_nonneg (u i)]
  obtain ⟨a, b, e⟩ :
    ∃ a b : ℕ, (F E).eval (cen u i s) = 5 ^ 20 * ((a : E) + (b : E) * v) := by
    fin_cases i
    · refine
        ⟨1658265823282553166901791522524074887445020006589985974949056629237695335625,
          57852418420663004916633414012819979862979287540778583126847758480778047625, ?_⟩
      change v ^ 2 = (10 : E) at h
      change (F E).eval ((734750444504680 : E) + 4289216472001 * v) = _; simp [F]
      ring_nf
      simp only [show v ^ 6 = (v ^ 2) ^ 3 by ring, show v ^ 5 = (v ^ 2) ^ 2 * v by ring,
        show v ^ 4 = (v ^ 2) ^ 2 by ring, show v ^ 3 = v ^ 2 * v by
      ring, h]
      ring
    · refine
        ⟨116268429318333389352599427311250971594878838107718036275696018191087529921875,
          51996611306015875312043144743152605054480044693268060427041185082711412968750,
          ?_⟩
      change v ^ 2 = (5 : E) at h
      change (F E).eval ((743781464675000 : E) + 416971831370410 * v) = _; simp [F]
      ring_nf
      simp only [show v ^ 6 = (v ^ 2) ^ 3 by ring, show v ^ 5 = (v ^ 2) ^ 2 * v by ring,
        show v ^ 4 = (v ^ 2) ^ 2 by ring, show v ^ 3 = v ^ 2 * v by
      ring, h]
      ring
    · refine
        ⟨289368278221888830314450193845063593351780991600109956550158452599312535125000000,
          50207489662494735669914231764967002055822000869480476587350836514690234603515625,
          ?_⟩
      change v ^ 2 = (5 : E) at h
      change (F E).eval ((5435606884765625 : E) + 165615082498925 * v) = _; simp [F]
      ring_nf
      simp only [show v ^ 6 = (v ^ 2) ^ 3 by ring, show v ^ 5 = (v ^ 2) ^ 2 * v by ring,
        show v ^ 4 = (v ^ 2) ^ 2 by ring, show v ^ 3 = v ^ 2 * v by
      ring, h]
      ring
  rw [e, norm_mul, norm_pow,
    show ‖(5 : E)‖ = 1 / 5 from
      (numNorm (E := E) 5 1 1 (by decide) (by decide)).trans (pow_one _)]
  have sm := IsUltrametricDist.norm_add_le_max (a : E) ((b : E) * v)
  have hf : ‖(a : E) + (b : E) * v‖ ≤ 1 :=
    sm.trans
      (max_le (IsUltrametricDist.norm_natCast_le_one E _)
        (by
          rw [norm_mul]
          exact
            (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one E _)
                  (norm_nonneg _)).trans
              (by simpa using hv)))
  change _ < (1 / 125 : ℝ) ^ 6; linarith

private abbrev J :=
  Fin 3 × Bool

omit [NormedAlgebra K E] in
private lemma diffSmall {a b : E} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have hn : ‖-(a - b)‖ < ‖a‖ := by rwa [norm_neg]
  have e := ultraRight hn; simpa [sub_eq_add_neg, add_comm] using e

private lemma sizeMin (u : Fin 3 → E) (hu : ∀ i, u i ^ 2 = (rad i : E)) (t : J) :
    ε < ‖cen u t.1 t.2‖ := by
  have h := size u hu t.1 t.2
  have bound : ε ^ 2 < (1 / 5 : ℝ) ^ (vals t.1) := by
    rcases t with ⟨i, s⟩
    fin_cases i <;> norm_num [ε, vals]
  rw [← h] at bound
  exact lt_of_not_ge (fun bad => bound.not_ge (pow_le_pow_left₀ (norm_nonneg _) bad 2))

private lemma sepC (u : Fin 3 → E) (hu : ∀ i, u i ^ 2 = (rad i : E)) {a b : J}
    (ne : a ≠ b) : ε ≤ ‖cen u a.1 a.2 - cen u b.1 b.2‖ := by
  rcases a with ⟨i, s⟩; rcases b with ⟨j, t⟩; by_contra! small
  have eq := diffSmall (small.trans (sizeMin u hu (i, s)))
  have sv := congrArg (fun y : ℝ => y ^ 2) eq
  change ‖cen u j t‖ ^ 2 = ‖cen u i s‖ ^ 2 at sv; rw [size u hu, size u hu] at sv
  have ij : i = j := by
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | norm_num [vals] at sv
  subst j
  have bs : ‖(bb i : E)‖ = (1 / 5 : ℝ) ^ i.val := by
    fin_cases i
    · exact numNorm (E := E) 4289216472001 0 4289216472001 (by decide) (by decide)
    · exact numNorm (E := E) 416971831370410 1 83394366274082 (by decide) (by decide)
    · exact numNorm (E := E) 165615082498925 2 6624603299957 (by decide) (by decide)
  have twice : ‖(2 : E)‖ = 1 := numNorm (E := E) 2 0 2 (by decide) (by decide)
  have low : (1 / 5 : ℝ) < ‖u i‖ := by nlinarith [sqn u hu i, norm_nonneg (u i)]
  have pp : (1 / 25 : ℝ) ≤ (1 / 5 : ℝ) ^ i.val := by fin_cases i <;> norm_num
  have gt : ε < ‖(2 : E) * (bb i : E) * u i‖ := by
    rw [norm_mul, norm_mul, twice, one_mul, bs]
    exact
      lt_of_lt_of_le (show ε < 1 / 25 * ‖u i‖ by dsimp [ε]; linarith)
        (mul_le_mul_of_nonneg_right pp (norm_nonneg _))
  cases s <;> cases t <;> try exact ne rfl
  · dsimp [cen] at small
    rw [show (aa i : E) + bb i * u i - ((aa i : E) + bb i * (-u i)) = 2 * (bb i : E) * u i
        by
    ring] at small
    exact gt.not_ge small.le
  · dsimp [cen] at small
    rw [show
        (aa i : E) + bb i * (-u i) - ((aa i : E) + bb i * u i) = -(2 * (bb i : E) * u i)
        by ring,
      norm_neg] at small
    exact gt.not_ge small.le

omit [NormedAlgebra K E] [IsUltrametricDist E] in
private lemma prodBound (l : Multiset E) (c : E) (h : ∀ x ∈ l, ε ≤ ‖c - x‖) :
    ε ^ l.card ≤ ‖(l.map (c - ·)).prod‖ := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul,
      pow_succ']
    exact
      mul_le_mul (h _ (Multiset.mem_cons_self ..))
        (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)) (by positivity) (norm_nonneg _)

variable [IsAlgClosed E] [Algebra.IsAlgebraic K E]

omit [Algebra.IsAlgebraic K E] in
private lemma matchRoots (u : Fin 3 → E) (hu : ∀ i, u i ^ 2 = (rad i : E)) :
    ∃ b : J ≃ (F E).rootSet E, ∀ t, ‖cen u t.1 t.2 - (b t).val‖ < ε := by
  classical
  let f := F E; let centers (t : J) := cen u t.1 t.2
  have ex (t : J) : ∃ x : f.rootSet E, ‖centers t - x.val‖ < ε := by
    by_contra! no
    have all (x) (hx : x ∈ f.roots) : ε ≤ ‖centers t - x‖ :=
      no ⟨x, by simpa [rootSet, aroots] using hx⟩
    have bound := prodBound f.roots (centers t) all
    rw [← (IsAlgClosed.splits f).eval_eq_prod_roots_of_monic (mon E), ←
      (IsAlgClosed.splits f).natDegree_eq_card_roots, degreeF] at bound
    exact (errorBound u hu t.1 t.2).not_ge bound
  choose b near using ex
  have inj : Function.Injective b := by
    intro i j eq; by_contra neq
    have h :=
      IsUltrametricDist.norm_add_le_max (centers i - (b i).val) ((b j).val - centers j)
    rw [eq, sub_add_sub_cancel, norm_sub_rev (b j).val] at h
    exact (sepC u hu neq).not_gt (h.trans_lt (max_lt (eq ▸ near i) (near j)))
  have n : Nat.card J = 6 := by simp [J]
  have le : Nat.card (f.rootSet E) ≤ Nat.card J := by
    rw [n, ← degreeF E]
    exact f.ncard_rootSet_le E
  exact ⟨Equiv.ofBijective b (inj.bijective_of_nat_card_le le), near⟩

omit [IsUltrametricDist E] in
private lemma sameField {x y : E} (near : ‖x - y‖ < ε)
    (sep : ∀ a : E, IsConjRoot K x a → x ≠ a → ε ≤ ‖x - a‖) : x ∈ K⟮y⟯ :=
  IsKrasner.krasner (Algebra.IsSeparable.isSeparable K x) (IsAlgClosed.splits _)
    (Algebra.IsIntegral.isIntegral y) (fun a h ne => near.trans_le (sep a h ne))

omit [IsUltrametricDist E] [IsAlgClosed E] [Algebra.IsAlgebraic K E] in
private lemma dquad (i : Fin 3) (v : E) (hv : v ^ 2 = (rad i : E)) :
    finrank K (K⟮v⟯) = 2 := by
  let f : K[X] := X ^ 2 - C (rad i : K)
  have nn (b : K) : b ^ 2 ≠ (rad i : K) := by
    intro eq; have neq : b ≠ 0 := by rintro rfl; fin_cases i <;> norm_num [rad] at eq
    have v := congrArg Padic.valuation eq; rw [Padic.valuation_pow] at v
    have h5 : (5 : K).valuation = 1 := Padic.valuation_p
    have h2 : (2 : K).valuation = 0 := by
      change ((2 : ℕ) : K).valuation = 0
      rw [Padic.valuation_natCast 2,
        multiplicity_eq_zero_of_not_dvd (by decide : ¬5 ∣ 2)]
      rfl
    have one : (rad i : K).valuation = 1 := by
      fin_cases i <;>
        first
        | exact h5
        |
          (change (10 : K).valuation = 1;
            rw [show (10 : K) = 5 * 2 by norm_num,
              Padic.valuation_mul (by norm_num) (by norm_num), h5, h2];
            rfl)
    rw [one] at v; omega
  have irr := irreducible_X_pow_sub_C_of_prime Nat.prime_two nn
  have mon := monic_X_pow_sub_C (rad i : K) (by decide : 2 ≠ 0)
  have root : aeval v f = 0 := by simp [f, hv]
  rw [adjoin.finrank ⟨_, mon, root⟩, ← minpoly.eq_of_irreducible_of_monic irr root mon,
    natDegree_X_pow_sub_C]

omit [IsUltrametricDist E] [IsAlgClosed E] [Algebra.IsAlgebraic K E] in
private lemma centerConj (u : Fin 3 → E) (hu : ∀ i, u i ^ 2 = (rad i : E)) (g : Gal(E/K))
    (i s) : ∃ t, g (cen u i s) = cen u i t := by
  have h : (g (u i)) ^ 2 = (u i) ^ 2 := by rw [← map_pow, hu, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨s, by cases s <;> simp [cen, h]⟩
  · exact ⟨!s, by cases s <;> simp [cen, h]⟩

omit [IsUltrametricDist E] [IsAlgClosed E] [Algebra.IsAlgebraic K E] in
private lemma radicalField (u : Fin 3 → E) (i : Fin 3) : K⟮cen u i false⟯ = K⟮u i⟯ := by
  have ch : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let L := K⟮cen u i false⟯; have nz : (bb i : E) ≠ 0 := by fin_cases i <;> norm_num [bb]
  apply le_antisymm
  · apply adjoin_simple_le_iff.mpr; change (aa i : E) + (bb i : E) * u i ∈ K⟮u i⟯
    exact
      add_mem (IntermediateField.natCast_mem ..)
        (mul_mem (IntermediateField.natCast_mem ..) (mem_adjoin_simple_self K _))
  · apply adjoin_simple_le_iff.mpr
    have eq : u i = (cen u i false - aa i) / bb i := by dsimp [cen]; field_simp; ring
    rw [eq]
    exact
      L.div_mem (L.sub_mem (mem_adjoin_simple_self K _) (L.natCast_mem _))
        (L.natCast_mem _)

omit [IsUltrametricDist E] in
private lemma conjNorm {x y : E} (e : IsConjRoot K x y) : ‖x‖ = ‖y‖ := by
  have clos : IsAlgClosure K E := ⟨inferInstance, inferInstance⟩
  obtain ⟨g, hg⟩ := isConjRoot_iff_exists_algEquiv.mp e; rw [← hg]
  simp only [NormedAlgebra.norm_eq_spectralNorm K]
  exact (spectralNorm_eq_of_equiv g y).symm

private lemma localFactors (u : Fin 3 → E) (hu : ∀ i, u i ^ 2 = (rad i : E)) :
    ∃ f : Fin 3 → K[X],
      F K = ∏ i, f i ∧
        ∀ i,
          (f i).Monic ∧
            Irreducible (f i) ∧
              (f i).natDegree = 2 ∧
                ∀ x : E,
                  aeval x (f i) = 0 → ‖x‖ ^ 2 = (1 / 5 : ℝ) ^ (vals i) ∧ K⟮x⟯ = K⟮u i⟯ := by
  classical
  have clos : IsAlgClosure K E := ⟨inferInstance, inferInstance⟩
  obtain ⟨b, near⟩ := matchRoots u hu; let a (t : J) := cen u t.1 t.2
  let y (t : J) := (b t).val
  have yn (t) : ‖a t - y t‖ < ε := near t
  have tri {x y z : E} (h : ‖x - y‖ < ε) (h' : ‖y - z‖ < ε) : ‖x - z‖ < ε := by
    have t := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
    rw [sub_add_sub_cancel] at t; exact t.trans_lt (max_lt h h')
  have sy (t t' : J) (e : t ≠ t') : ε ≤ ‖y t - y t'‖ := by
    by_contra! lt
    exact
      (sepC u hu e).not_gt
        (tri (tri (yn t) lt) (by simpa only [norm_sub_rev] using yn t'))
  have vy (t) : ‖y t‖ = ‖a t‖ := diffSmall ((yn t).trans (sizeMin u hu t))
  have root (t) : aeval (y t) (F K) = 0 := by
    have h := (mem_rootSet.mp (b t).prop).2
    simpa [F, y, map_ofNat] using h
  have ef (t) : K⟮y t⟯ = K⟮a t⟯ := by
    apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
    · apply sameField (by simpa only [norm_sub_rev] using yn t); intro x hc ne
      obtain ⟨g, hg⟩ := isConjRoot_iff_exists_algEquiv.mp hc.symm
      have hx : aeval x (F K) = 0 := by rw [← hg, aeval_algHom_apply]; rw [root, map_zero]
      have inF : x ∈ (F E).rootSet E :=
        mem_rootSet.mpr ⟨(mon E).ne_zero, by simpa [F, map_ofNat] using hx⟩
      obtain ⟨t', e⟩ := b.surjective ⟨x, inF⟩
      have val : y t' = x := congrArg Subtype.val e
      exact val ▸ sy t t' (fun h => ne (h ▸ val))
    · apply sameField (yn t); intro x hc ne
      obtain ⟨g, hg⟩ := isConjRoot_iff_exists_algEquiv.mp hc.symm
      obtain ⟨s, e⟩ := centerConj u hu g t.1 t.2; have eq : x = a (t.1, s) := hg ▸ e
      rw [eq]; exact sepC u hu (fun he => ne (eq ▸ congrArg a he))
  let z (i : Fin 3) := y (i, false); let f (i : Fin 3) := minpoly K (z i)
  have int (i) := Algebra.IsIntegral.isIntegral (R := K) (z i)
  have fld (i) : K⟮z i⟯ = K⟮u i⟯ := (ef (i, false)).trans (radicalField u i)
  have dg (i) : (f i).natDegree = 2 :=
    (adjoin.finrank (int i)).symm.trans (by rw [fld, dquad i (u i) (hu i)])
  have sz (i) : ‖z i‖ ^ 2 = (1 / 5 : ℝ) ^ (vals i) := by
    change ‖y (i, false)‖ ^ 2 = _
    rw [vy]; exact size u hu i false
  have inj : Function.Injective f := by
    intro i j e
    have en :=
      congrArg (fun r : ℝ => r ^ 2)
        (conjNorm (isConjRoot_def.mpr e : IsConjRoot K (z i) (z j)))
    change ‖z i‖ ^ 2 = ‖z j‖ ^ 2 at en; rw [sz, sz] at en
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | norm_num [vals] at en
  have cop (i j : Fin 3) (ij : i ≠ j) : IsCoprime (f i) (f j) := by
    apply (minpoly.irreducible (int i)).coprime_iff_not_dvd.mpr; intro d; apply ij
    apply inj
    exact
      (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (int i)) (minpoly.monic (int j))
          d (by rw [dg, dg])).symm
  have dv :=
    Finset.prod_dvd_of_coprime (s := f) (t := Finset.univ) (fun i _ j _ => cop i j)
      (fun i _ => minpoly.dvd K (z i) (root (i, false)))
  refine
    ⟨f,
      eq_of_monic_of_dvd_of_natDegree_le
        (monic_prod_of_monic _ _ fun i _ => minpoly.monic (int i)) (mon K) dv
        (by
          change (F K).natDegree ≤ (∏ i, f i).natDegree
          rw [degreeF, natDegree_prod _ _ (fun i _ => (minpoly.monic (int i)).ne_zero)]
          change 6 ≤ ∑ i : Fin 3, (f i).natDegree; simp [dg]),
      ?_⟩
  intro i; refine ⟨minpoly.monic (int i), minpoly.irreducible (int i), dg i, ?_⟩
  intro x hx
  have hc :=
    (isConjRoot_iff_mem_minpoly_rootSet (int i)).mpr
      (mem_rootSet.mpr ⟨(minpoly.monic (int i)).ne_zero, hx⟩)
  refine ⟨by rw [← conjNorm hc]; exact sz i, ?_⟩
  obtain ⟨g, hg⟩ := isConjRoot_iff_exists_algEquiv.mp hc.symm
  have e := congrArg (IntermediateField.map g.toAlgHom) (fld i)
  simp only [adjoin_map, Set.image_singleton, AlgEquiv.coe_toAlgHom, hg] at e
  have q : (g (u i)) ^ 2 = (u i) ^ 2 := by rw [← map_pow, hu, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with h | h
  · simpa only [h] using e
  · rw [h] at e
    refine
      e.trans
        (le_antisymm (adjoin_simple_le_iff.mpr (neg_mem (mem_adjoin_simple_self K _)))
          (adjoin_simple_le_iff.mpr ?_))
    simpa only [neg_neg] using (K⟮-u i⟯).neg_mem (mem_adjoin_simple_self K (-u i))

/-- **The sextic of Milne's Exercise 7-8(b), Eisenstein at $3$, splits over $\mathbb Q_5$ into three
ramified quadratics.** The polynomial $X^6+15X^5+15X^4+1875X^3+1875X^2+5859375X+5859375$ is
irreducible over $\mathbb Q$ and is a product of three quadratics over $\mathbb Q_5$. The six roots
occur in pairs of normalized valuations $1/2,3/2,5/2$. The first pair generates the field obtained
by adjoining a square root of ten, and each of the other pairs generates the field obtained by
adjoining a square root of five.

Source: posed as an exercise in J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08, Exercise 7-8(b), p. 134, with Milne’s solution on p. 158. The identifications of the quadratic fields are derived here.
-/
public theorem eisenstein_sextic_three_ramified_quadratics_at_five (E : Type*)
    [NormedField E] [NormedAlgebra ℚ_[5] E] [IsAlgClosed E]
    [Algebra.IsAlgebraic ℚ_[5] E] :
    let f {R : Type} [Field R] : R[X] :=
      X ^ 6 + 15 * X ^ 5 + 15 * X ^ 4 + 1875 * X ^ 3 + 1875 * X ^ 2 + 5859375 * X +
        5859375
    Irreducible (f (R := ℚ)) ∧
      ∃ g : Fin 3 → (ℚ_[5])[X],
        f (R := ℚ_[5]) = ∏ i, g i ∧
          ∃ u : Fin 3 → E,
            (∀ i, u i ^ 2 = (![10, 5, 5] : Fin 3 → E) i) ∧
              ∀ i,
                (g i).Monic ∧
                  Irreducible (g i) ∧
                    (g i).natDegree = 2 ∧
                      ∀ x : E,
                        aeval x (g i) = 0 →
                          ‖x‖ ^ 2 = (1 / 5 : ℝ) ^ (![1, 3, 5] : Fin 3 → ℕ) i ∧
                            (ℚ_[5])⟮x⟯ = (ℚ_[5])⟮u i⟯ := by
  intro f
  have ultra : IsUltrametricDist E := IsUltrametricDist.of_normedAlgebra ℚ_[5]
  choose u hu using fun i =>
    IsAlgClosed.exists_pow_nat_eq (rad i : E) (by decide : 0 < 2)
  obtain ⟨g, eq, rest⟩ := localFactors u hu
  exact ⟨ratIrr, g, eq, u, fun i => by fin_cases i <;> exact hu _, rest⟩


end Padic
