/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
public import MathlibExt.NumberTheory.DirichletCharacter.KroneckerJacobiOdd
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic

/-!
# Ordinary and narrow prime classes in the real quadratic field of discriminant twenty-four
-/

namespace RootSixNarrow
open NumberField Module Ideal FractionalIdeal InfinitePlace
open scoped nonZeroDivisors Real
variable {K : Type*} [Field K] [NumberField K]
private abbrev O (K : Type*) [Field K] :=
  NumberField.RingOfIntegers K

private abbrev Pid {A : Type*} [CommRing A] (x : A) : Ideal A :=
  Ideal.span { x }

private lemma sf : Squarefree (6 : ℤ) := by
  rw [← Int.squarefree_natAbs]
  change Squarefree (6 : ℕ); decide +kernel

private lemma data (hK : finrank ℚ K = 2) (s : O K) (hs : s ^ 2 = 6) :
    discr K = 24 ∧
      nrComplexPlaces K = 0 ∧
        (∀ x : O K, ∃ a b : ℤ, x = (a : O K) + b * s) ∧
          (∀ a b : ℤ, Algebra.norm ℤ ((a : O K) + b * s) = a ^ 2 - 6 * b ^ 2) ∧
            ∀ u : (O K)ˣ, Algebra.norm ℤ u.val = 1 := by
  have h : (s : K) ^ 2 = ((6 : ℤ) : K) := by
    simpa only [map_pow, map_ofNat, Int.cast_ofNat] using congrArg (algebraMap (O K) K) hs
  have hd : discr K = 24 := by simpa using discr_eq_of_sq_eq hK h sf (by decide)
  have hc : nrComplexPlaces K = 0 := by
    have r := card_add_two_mul_card_eq_rank K; rw [hK] at r; by_contra n
    have e : nrComplexPlaces K = 1 := by omega
    have d := sign_discr K; rw [hd, e] at d; norm_num at d
  have rep (x : O K) : ∃ a b : ℤ, x = (a : O K) + b * s := by
    obtain ⟨a, b, e⟩ := (mem_integralClosure_iff_of_sq_eq hK h sf (by decide) x).mp x.2
    exact ⟨a, b, RingOfIntegers.ext (by simpa using e)⟩
  let v : Fin 2 → O K := ![1, s]
  have span : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    obtain ⟨a, b, ha⟩ := rep x; rw [ha]
    simpa [v, zsmul_eq_mul] using
      (add_mem
        (Submodule.smul_mem _ a (Submodule.subset_span (s := Set.range v) ⟨0, rfl⟩))
        (Submodule.smul_mem _ b (Submodule.subset_span (s := Set.range v) ⟨1, rfl⟩)))
  let E := basisOfTopLeSpanOfCardEqFinrank v span (by simp [RingOfIntegers.rank, hK])
  have B (i : Fin 2) : E i = v i := by simp [E]
  have N (a b : ℤ) : Algebra.norm ℤ ((a : O K) + b * s) = a ^ 2 - 6 * b ^ 2 := by
    let x : O K := a + b * s
    have h0 : x * E 0 = a • E 0 + b • E 1 := by simp [B, x, v, zsmul_eq_mul]
    have h1 : x * E 1 = (6 * b) • E 0 + a • E 1 := by
      simp only [B, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat, x]
      linear_combination (b : O K) * hs
    change Algebra.norm ℤ x = _; rw [Algebra.norm_eq_matrix_det E, Matrix.det_fin_two]
    simp only [Algebra.leftMulMatrix_eq_repr_mul, h0, h1, map_add, map_smul,
      Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self_apply]
    norm_num; ring
  refine ⟨hd, hc, rep, N, ?_⟩; intro u
  rcases (Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ))) with e | e
  · exact e
  · exfalso
    obtain ⟨a, b, ab⟩ := rep u.val; rw [ab, N] at e
    have r := congrArg (fun x : ℤ => (x : ZMod 3)) e; push_cast at r
    exact (show ∀ a b : ZMod 3, a ^ 2 - 6 * b ^ 2 ≠ -1 by decide) _ _ r

private lemma small (hK : finrank ℚ K = 2) (s : O K) (hs : s ^ 2 = 6) :
    NumberField.classNumber K = 1 ∧
      (Pid (2 + s)) ^ 2 = Pid 2 ∧
        (Pid (3 + s)) ^ 2 = Pid 3 ∧
          (Pid (2 + s)).absNorm = 2 ∧ (Pid (3 + s)).absNorm = 3 := by
  obtain ⟨hd, hc, _, norm, _⟩ := data hK s hs
  have un : IsUnit (5 + 2 * s) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨5 - 2 * s, ?_⟩; linear_combination -4 * hs
  have square (x p : O K) (eq : x ^ 2 = p * (5 + 2 * s)) : (Pid x) ^ 2 = Pid p := by
    rw [sq, Ideal.span_singleton_mul_span_singleton, ← sq, eq, ←
      Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_top.mpr un,
      Ideal.mul_top]
  have b : (Pid (2 + s)) ^ 2 = Pid 2 := square _ _ (by linear_combination hs)
  have t : (Pid (3 + s)) ^ 2 = Pid 3 := square _ _ (by linear_combination hs)
  have n2 : Algebra.norm ℤ (2 + s) = -2 := by simpa using norm 2 1
  have n3 : Algebra.norm ℤ (3 + s) = 3 := by simpa using norm 3 1
  have nb : (Pid (2 + s)).absNorm = 2 := by rw [Ideal.absNorm_span_singleton, n2]; decide
  have nt : (Pid (3 + s)).absNorm = 3 := by rw [Ideal.absNorm_span_singleton, n3]; decide
  refine ⟨NumberField.classNumber_eq_one_iff.mpr ?_, b, t, nb, nt⟩
  apply
    NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hi h
  unfold NumberField.minkowskiNormBound at h
  rw [hK, hd, hc] at h
  norm_num at h
  have hlt : (I : Ideal (O K)).absNorm < 3 := by
    have sqr : Real.sqrt 24 < 6 :=
      (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact_mod_cast (show ((I : Ideal (O K)).absNorm : ℝ) < 3 by linarith)
  have hp := absNorm_pos_of_nonZeroDivisors I
  have size : (I : Ideal (O K)).absNorm = 2 := by
    have n : (I : Ideal (O K)).absNorm ≠ 1 := fun eq =>
      hi.ne_top (Ideal.absNorm_eq_one_iff.mp eq)
    omega
  have inc : Pid (2 + s) ≤ (I : Ideal (O K)) := by
    intro x hx
    apply hi.mem_of_pow_mem (n := 2)
    apply
      (show (Pid (2 + s)) ^ 2 ≤ (I : Ideal (O K)) by
        rw [b, Ideal.span_singleton_le_iff_mem]
        simpa [size] using Ideal.absNorm_mem (I : Ideal (O K)))
    exact Ideal.pow_mem_pow hx _
  have pb : (Pid (2 + s)).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [nb]; decide)
  have ne : Pid (2 + s) ≠ 0 := by intro z; rw [z] at nb; simp at nb
  have eq : Pid (2 + s) = (I : Ideal (O K)) := (pb.isMaximal ne).eq_of_le hi.ne_top inc
  exact ⟨2 + s, eq.symm⟩

private lemma splitSign (p : ℕ) (hp : p.Prime) (p2 : p ≠ 2) :
    MetaMathlibExt.kroneckerSym 24 p = 1 ↔
      p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 19 ∨ p % 24 = 23 := by
  have odd := hp.odd_of_ne_two p2
  have cop : (2 : ℤ).gcd p = 1 := by
    exact
      Nat.coprime_comm.mp
        (hp.coprime_iff_not_dvd.mpr
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)))
  rw [MetaMathlibExt.kroneckerSym_eq_jacobiSym_of_odd _ _ odd,
    show (24 : ℤ) = 2 ^ 2 * 6 by decide, jacobiSym.mul_left, jacobiSym.sq_one' cop,
    one_mul, jacobiSym.mod_right (6 : ℤ) odd]
  change jacobiSym 6 (p % 24) = 1 ↔ _
  have res (r : Fin 24) (h : Odd r.val) :
    jacobiSym 6 r.val = 1 ↔ r.val = 1 ∨ r.val = 5 ∨ r.val = 19 ∨ r.val = 23 := by
    fin_cases r <;>
      first
      | decide +kernel
      | norm_num [Nat.odd_iff] at h
  exact
    res ⟨p % 24, Nat.mod_lt _ (by decide)⟩
      (Nat.odd_iff.mpr (by change p % 24 % 2 = 1; have e := Nat.odd_iff.mp odd; omega))

private abbrev L (K : Type*) [Field K] :=
  (FractionalIdeal (O K)⁰ K)ˣ

private def pos (K : Type*) [Field K] [NumberField K] : Subgroup Kˣ
    where
  carrier := {x | 0 < Algebra.norm ℚ x.val}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy; change 0 < Algebra.norm ℚ (x.val * y.val); rw [map_mul]
    exact mul_pos hx hy
  inv_mem' := by
    intro x hx; change 0 < Algebra.norm ℚ (x⁻¹).val
    rw [Units.val_inv_eq_inv_val, Algebra.norm_inv]; exact inv_pos.mpr hx

private noncomputable def narrow (K : Type*) [Field K] [NumberField K] : Subgroup (L K) :=
  (pos K).map (toPrincipalIdeal (O K) K)

private lemma signatures (hK : finrank ℚ K = 2) (hc : nrComplexPlaces K = 0) (x : Kˣ) :
    0 < Algebra.norm ℚ x.val ↔
      (∀ f : K →+* ℝ, 0 < f x.val) ∨ (∀ f : K →+* ℝ, f x.val < 0) := by
  classical
  let _sixTotallyReal : IsTotallyReal K := nrComplexPlaces_eq_zero_iff.mp hc
  let e : Fin 2 ≃ (K →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card, hK])
  let r (i : Fin 2) : K →+* ℝ :=
    (IsTotallyReal.complexEmbedding_isReal (e i).toRingHom).embedding
  have allr (f : K →+* ℝ) : ∃ i, r i = f := by
    obtain ⟨i, hi⟩ := e.surjective (Complex.ofRealHom.comp f).toRatAlgHom; refine ⟨i, ?_⟩
    ext a
    have h : ((r i a : ℝ) : ℂ) = (e i) a :=
      (IsTotallyReal.complexEmbedding_isReal _).coe_embedding_apply _
    rw [hi] at h; exact Complex.ofReal_injective h
  have prod : ((Algebra.norm ℚ x.val : ℚ) : ℝ) = r 0 x.val * r 1 x.val := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,
      show ((r 0 x.val : ℝ) : ℂ) = e 0 x.val from
        (IsTotallyReal.complexEmbedding_isReal _).coe_embedding_apply _,
      show ((r 1 x.val : ℝ) : ℂ) = e 1 x.val from
        (IsTotallyReal.complexEmbedding_isReal _).coe_embedding_apply _]
    change algebraMap ℚ ℂ (Algebra.norm ℚ x.val) = _
    rw [Algebra.norm_eq_prod_embeddings, ← e.prod_comp, Fin.prod_univ_two]
  rw [← Rat.cast_pos (K := ℝ), prod, mul_pos_iff]; constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · left; intro f; obtain ⟨i, rfl⟩ := allr f; fin_cases i <;> assumption
    · right; intro f; obtain ⟨i, rfl⟩ := allr f; fin_cases i <;> assumption
  · rintro (h | h)
    · exact Or.inl ⟨h _, h _⟩
    · exact Or.inr ⟨h _, h _⟩

private lemma signInvariant (us : ∀ u : (O K)ˣ, Algebra.norm ℤ u.val = 1) {a b : Kˣ}
    (h : toPrincipalIdeal (O K) K a = toPrincipalIdeal (O K) K b) :
    Algebra.norm ℚ a.val = Algebra.norm ℚ b.val := by
  rw [Units.ext_iff, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
    spanSingleton_eq_spanSingleton] at h
  obtain ⟨u, h⟩ := h; change (u.val : K) * a.val = b.val at h
  rw [← h, map_mul, ← Algebra.coe_norm_int, us, Int.cast_one, one_mul]

private lemma belongs (us : ∀ u : (O K)ˣ, Algebra.norm ℤ u.val = 1) (x : Kˣ) :
    toPrincipalIdeal (O K) K x ∈ narrow K ↔ 0 < Algebra.norm ℚ x.val := by
  constructor
  · rintro ⟨u, hu, e⟩; change 0 < Algebra.norm ℚ u.val at hu
    rwa [signInvariant us e] at hu
  · intro h; exact ⟨x, h, rfl⟩

private lemma positiveGenerators (hK : finrank ℚ K = 2) (hc : nrComplexPlaces K = 0)
    (I : L K) :
    I ∈ narrow K ↔
      ∃ x : Kˣ, toPrincipalIdeal (O K) K x = I ∧ ∀ f : K →+* ℝ, 0 < f x.val := by
  constructor
  · rintro ⟨x, hx, rfl⟩; rcases (signatures hK hc x).mp hx with h | h
    · exact ⟨x, rfl, h⟩
    · refine ⟨-x, ?_, ?_⟩
      · rw [Units.ext_iff, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
          spanSingleton_eq_spanSingleton]
        exact ⟨-1, by simp⟩
      · intro f; simpa using h f
  · rintro ⟨x, rfl, h⟩; exact ⟨x, (signatures hK hc x).mpr (.inl h), rfl⟩

private lemma onto (cl : classNumber K = 1) :
    Function.Surjective (toPrincipalIdeal (O K) K) := by
  obtain ⟨c, hc⟩ :=
    Fintype.card_eq_one_iff.mp (show Fintype.card (ClassGroup (O K)) = 1 from cl)
  intro I
  have eq : (I : Submodule (O K) K).IsPrincipal :=
    ClassGroup.mk_eq_one_iff.mp ((hc _).trans (hc 1).symm)
  obtain ⟨a, ha⟩ := ((FractionalIdeal.isPrincipal_iff _).mp eq)
  exact (mem_principal_ideals_iff).mpr ⟨a, ha.symm⟩

private lemma indexTwo (cl : classNumber K = 1)
    (us : ∀ u : (O K)ˣ, Algebra.norm ℤ u.val = 1) (d : Kˣ)
    (neg : Algebra.norm ℚ d.val < 0) : (narrow K).index = 2 := by
  apply Subgroup.index_eq_two_iff_exists_notMem_and.mpr
  refine ⟨toPrincipalIdeal (O K) K d, ?_, ?_⟩
  · rw [belongs us]; exact not_lt.mpr neg.le
  · intro I; obtain ⟨b, rfl⟩ := onto cl I; rw [← map_mul, belongs us, belongs us]
    change 0 < Algebra.norm ℚ (b.val * d.val) ∨ _; rw [map_mul]
    rcases
      lt_or_gt_of_ne
        (show Algebra.norm ℚ b.val ≠ 0 from Algebra.norm_ne_zero_iff.mpr b.ne_zero) with
      l | h
    · exact Or.inl (mul_pos_of_neg_of_neg l neg)
    · exact Or.inr h

private lemma chooseGenerator (cl : classNumber K = 1) (I : (Ideal (O K))⁰) :
    ∃ a : O K, I.val = Pid a := by
  let _rootSixPrincipal : IsPrincipalIdealRing (O K) := classNumber_eq_one_iff.mp cl
  exact Submodule.IsPrincipal.principal I.val

private lemma signAt (hK : finrank ℚ K = 2) (s : O K) (hs : s ^ 2 = 6) (p : ℕ)
    (r : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 19 ∨ p % 24 = 23) (a : O K)
    (abs : (Pid a).absNorm = p) :
    Algebra.norm ℤ a = if p % 24 = 1 ∨ p % 24 = 19 then (p : ℤ) else -(p : ℤ) := by
  obtain ⟨_, _, rep, N, _⟩ := data hK s hs; obtain ⟨i, j, e⟩ := rep a
  rw [Ideal.absNorm_span_singleton] at abs
  have sign :=
    Int.natAbs_eq_iff.mp (show (Algebra.norm ℤ a).natAbs = (p : ℤ).natAbs from abs)
  have residue : (Algebra.norm ℤ a) % 3 ≠ 2 := by
    rw [e, N]
    have h : (i ^ 2) % 3 = 0 ∨ (i ^ 2) % 3 = 1 := by
      rw [sq, Int.mul_emod]
      have hi := Int.emod_nonneg i (by decide : (3 : ℤ) ≠ 0)
      have hi' := Int.emod_lt_of_pos i (by decide : (0 : ℤ) < 3)
      interval_cases i % 3 <;> decide
    omega
  split_ifs with h <;> rcases r with r | r | r | r <;> rcases sign with z | z <;> omega

private lemma primeIff (hK : finrank ℚ K = 2) (s : O K) (hs : s ^ 2 = 6) (p : ℕ)
    (r : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 19 ∨ p % 24 = 23) (I : (Ideal (O K))⁰)
    (abs : I.val.absNorm = p) :
    FractionalIdeal.mk0 K I ∈ narrow K ↔ p % 24 = 1 ∨ p % 24 = 19 := by
  obtain ⟨cl, _⟩ := small hK s hs; obtain ⟨a, ha⟩ := chooseGenerator cl I
  have nz : (a : K) ≠ 0 := by
    intro eq
    have z : a = 0 := RingOfIntegers.ext (by simpa using eq); rw [z] at ha
    exact (mem_nonZeroDivisors_iff_ne_zero.mp I.2) (by simpa [Pid] using ha)
  let u := Units.mk0 (a : K) nz
  have e : FractionalIdeal.mk0 K I = toPrincipalIdeal (O K) K u := by
    apply Units.ext
    rw [FractionalIdeal.coe_mk0, ha, FractionalIdeal.coeIdeal_span_singleton,
      coe_toPrincipalIdeal]
    rfl
  have norm := signAt hK s hs p r a (ha ▸ abs); rw [e, belongs (data hK s hs).2.2.2.2]
  change 0 < Algebra.norm ℚ (a : K) ↔ _
  rw [← Algebra.coe_norm_int, Rat.intCast_pos, norm]; have hp : 0 < p := by omega
  split_ifs <;> omega

private lemma asPrincipal (x : O K) (hx : x ≠ 0) :
    let u : Kˣ := Units.mk0 (x : K) (by exact_mod_cast hx)
    let I : (Ideal (O K))⁰ :=
      ⟨Pid x, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Pid] using hx)⟩
    FractionalIdeal.mk0 K I = toPrincipalIdeal (O K) K u := by
  intro u I; apply Units.ext; rw [FractionalIdeal.coe_mk0, coe_toPrincipalIdeal]
  exact FractionalIdeal.coeIdeal_span_singleton _

/-- **Ordinary and narrow prime classes in the square-root-six field.**
In the quadratic field generated by the square root of six, the ordinary
class number is one, whereas the narrow class number is two. Narrow
principality means having a generator positive at both real embeddings.
The ramified dyadic prime has generator two plus the square root of six and
represents the nontrivial narrow class: its generator has norm minus two.
The ramified prime over three has a totally positive generator, three plus
the square root of six. Every integral unit has norm one.

Away from two and three the splitting character is one precisely at the
residues $1,5,19,23$ modulo twenty-four. In the split case both primes have
a totally positive generator for residues $1,19$, and neither does for
$5,23$. Of the two signs of the prime exactly the positive one is an
integral norm in the first case and exactly the negative one in the second.

Source: Robert B. Ash, [*A Course in Algebraic Number Theory*](https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter5.pdf#page=7),
§5.3, problem 4, p. 7; see also §6.3, problem 1 (not read; unverified). The first exercise poses
the class-number calculation. The narrow classes and sign distinction are
derived here. -/
public theorem ordinary_and_narrow_prime_classes_in_the_root_six_field
    (hK : finrank ℚ K = 2) (s : 𝓞 K) (hs : s ^ 2 = 6) :
    NumberField.classNumber K = 1 ∧
      (∀ u : (𝓞 K)ˣ, Algebra.norm ℤ u.val = 1) ∧
        ∃ H : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ,
          H.index = 2 ∧
            (∀ I,
                I ∈ H ↔
                  ∃ x : Kˣ, toPrincipalIdeal (𝓞 K) K x = I ∧ ∀ f : K →+* ℝ, 0 < f x.val) ∧
              (∃ D T : (Ideal (𝓞 K))⁰,
                  D.val = Ideal.span {2 + s} ∧
                    T.val = Ideal.span {3 + s} ∧
                      D.val ^ 2 = Ideal.span { 2 } ∧
                        T.val ^ 2 = Ideal.span { 3 } ∧
                          D.val.absNorm = 2 ∧
                            T.val.absNorm = 3 ∧
                              FractionalIdeal.mk0 K D ∉ H ∧
                                FractionalIdeal.mk0 K T ∈ H ∧
                                  ∀ f : K →+* ℝ, 0 < f (3 + (s : K))) ∧
                ∀ p : ℕ,
                  p.Prime →
                    p ≠ 2 →
                      p ≠ 3 →
                        let split := p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 19 ∨ p % 24 = 23
                        let plus := p % 24 = 1 ∨ p % 24 = 19
                        (MetaMathlibExt.kroneckerSym (discr K) p = 1 ↔ split) ∧
                          (split →
                            (∃ P Q : Ideal (𝓞 K),
                                P ≠ Q ∧
                                  P.IsPrime ∧
                                    Q.IsPrime ∧
                                      Ideal.span {(p : 𝓞 K)} = P * Q ∧
                                        P.absNorm = p ∧ Q.absNorm = p) ∧
                              (∀ I : (Ideal (𝓞 K))⁰,
                                  I.val.absNorm = p →
                                    (FractionalIdeal.mk0 K I ∈ H ↔ plus)) ∧
                                (∀ n : ℤ,
                                  n = (p : ℤ) ∨ n = -(p : ℤ) →
                                    ((∃ a : 𝓞 K, Algebra.norm ℤ a = n) ↔
                                      n = if plus then (p : ℤ) else -(p : ℤ)))) := by
  obtain ⟨cl, sq2, sq3, N2, N3⟩ := small hK s hs
  obtain ⟨hd, hc, _, N, us⟩ := data hK s hs
  let d : O K := 2 + s; let t : O K := 3 + s
  have nd : Algebra.norm ℤ d = -2 := by simpa [d] using N 2 1
  have nt : Algebra.norm ℤ t = 3 := by simpa [t] using N 3 1
  have dz : d ≠ 0 := fun e => by rw [e, Algebra.norm_zero] at nd; contradiction
  have tz : t ≠ 0 := fun e => by rw [e, Algebra.norm_zero] at nt; contradiction
  let D : (Ideal (O K))⁰ :=
    ⟨Pid d, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Pid] using dz)⟩
  let T : (Ideal (O K))⁰ :=
    ⟨Pid t, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Pid] using tz)⟩
  let du : Kˣ := Units.mk0 (d : K) (by exact_mod_cast dz)
  let tu : Kˣ := Units.mk0 (t : K) (by exact_mod_cast tz)
  have neg : Algebra.norm ℚ du.val < 0 := by
    change Algebra.norm ℚ (d : K) < 0
    rw [← Algebra.coe_norm_int, nd]; norm_num
  have pos : 0 < Algebra.norm ℚ tu.val := by
    change 0 < Algebra.norm ℚ (t : K)
    rw [← Algebra.coe_norm_int, nt]; norm_num
  refine
    ⟨cl, us, narrow K, indexTwo cl us du neg, positiveGenerators hK hc,
      ⟨D, T, rfl, rfl, sq2, sq3, N2, N3, ?_, ?_, ?_⟩, ?_⟩
  · rw [show FractionalIdeal.mk0 K D = toPrincipalIdeal (O K) K du from asPrincipal d dz,
      belongs us]
    exact not_lt.mpr neg.le
  · rw [show FractionalIdeal.mk0 K T = toPrincipalIdeal (O K) K tu from asPrincipal t tz,
      belongs us]
    exact pos
  · intro f; rw [map_add, map_ofNat]; have eq := congrArg (fun x : O K => f (x : K)) hs
    change f ((s : K) ^ 2) = f 6 at eq; rw [map_pow, map_ofNat] at eq
    nlinarith [sq_nonneg (f (s : K) + 3)]
  · intro p hp two _ split plus; rw [hd]; refine ⟨splitSign p hp two, ?_⟩; intro r
    obtain ⟨P, Q, hne, hP, hQ, fac, np, nq, _⟩ :=
      (primeDecomposition_kroneckerSym_discr hK hp).2.1 (hd ▸ (splitSign p hp two).mpr r)
    refine ⟨⟨P, Q, hne, hP, hQ, fac, np, nq⟩, fun I hn => primeIff hK s hs p r I hn, ?_⟩
    intro n nn; constructor
    · rintro ⟨a, rfl⟩; apply signAt hK s hs p r; rw [Ideal.absNorm_span_singleton]
      rcases nn with eq | eq <;> simp [eq]
    · intro eq
      have nz : P ≠ 0 := by intro z; rw [z] at np; simp at np; exact hp.ne_zero np.symm
      obtain ⟨a, ha⟩ := chooseGenerator cl ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr nz⟩
      exact ⟨a, (signAt hK s hs p r a (ha ▸ np)).trans eq.symm⟩


end RootSixNarrow
