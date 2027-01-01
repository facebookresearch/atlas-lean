/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-! # The congruence filtration between consecutive cyclotomic layers -/

namespace MetaMathlibExt
open NumberField Polynomial Ideal Finset IsCyclotomicExtension.Rat
private abbrev width (k r i : ℕ) :=
  k / r + if i < k % r then 1 else 0

private lemma budget {r : ℕ} (R : 0 < r) (k : ℕ) : ∑ i : Fin r, width k r i = k := by
  simp only [width, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_boole, Fin.card_filter_val_lt, min_eq_right (Nat.mod_lt k R).le];
  exact Nat.div_add_mod k r

private lemma enough {r i : ℕ} (R : 0 < r) (I : i < r) (k j : ℕ) :
    width k r i ≤ j ↔ k ≤ r * j + i := by
  have D := Nat.div_add_mod k r; have V := Nat.mod_lt k R; dsimp [width];
  split_ifs with T <;> constructor <;> intro H
  · have M := Nat.mul_le_mul_left r H; rw [Nat.mul_add, Nat.mul_one] at M; omega
  · by_contra! J; have M := Nat.mul_le_mul_left r (show j ≤ k / r by omega); omega
  · simp only [add_zero] at H; have M := Nat.mul_le_mul_left r H; omega
  · by_contra! J; have M := Nat.mul_le_mul_left r (show j + 1 ≤ k / r by omega);
    rw [Nat.mul_add, Nat.mul_one] at M; omega

private abbrev Q {A : Type*} [CommRing A] (s : A) (k : ℕ) :=
  A ⧸ Ideal.span {s ^ k}

private noncomputable abbrev mk {A : Type*} [CommRing A] (s : A) (k : ℕ) :=
  Ideal.Quotient.mk (Ideal.span {s ^ k})

section General
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (s : A) (t : B) (r p : ℕ)
    (R : 0 < r) (P : 0 < p)
variable (Sp : ∀ x : B, ∃ a : Fin r → A, ∑ i, a i • t ^ (i : ℕ) = x)
    (Ram : t ^ r ∣ algebraMap A B s)
    (ca : ∀ n, Nat.card (Q s n) = p ^ n) (cb : ∀ n, Nat.card (Q t n) = p ^ n)
include R Ram in
private noncomputable def part (k : ℕ) (i : Fin r) : Q s (width k r i) →ₗ[A] Q t k := by
  let n := width k r i;
  let f : A →ₗ[A] Q t k := (LinearMap.id (R := A)).smulRight (mk t k (t ^ (i : ℕ)))
  refine (Ideal.span {s ^ n}).liftQ f ?_; intro x X;
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp X;
  change (s ^ n * q) • mk t k (t ^ (i : ℕ)) = 0
  change (s ^ n * q) • Ideal.Quotient.mkₐ A (Ideal.span {t ^ k}) (t ^ (i : ℕ)) = 0;
  rw [← map_smul (Ideal.Quotient.mkₐ A (Ideal.span {t ^ k}))];
  apply Ideal.Quotient.eq_zero_iff_mem.mpr; apply Ideal.mem_span_singleton.mpr;
  rw [Algebra.smul_def, map_mul, map_pow, mul_right_comm];
  have L := (enough R i.isLt k n).mp le_rfl; apply (pow_dvd_pow t L).trans;
  rw [pow_add, pow_mul];
  exact dvd_mul_of_dvd_left (mul_dvd_mul (pow_dvd_pow_of_dvd Ram n) (dvd_refl _)) _

private noncomputable def assemble (k : ℕ) : ((i : Fin r) → Q s (width k r i)) →ₗ[A] Q t k :=
  ∑ i, (part s t r R Ram k i).comp (LinearMap.proj i)

private lemma evaluation (k : ℕ) (a : Fin r → A) :
    assemble s t r R Ram k (fun i ↦ mk s (width k r i) (a i)) =
      mk t k (∑ i, a i • t ^ (i : ℕ)) :=
  by
  rw [map_sum];
  simp only [assemble, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply];
  apply Finset.sum_congr rfl; intro i _;
  change
    a i • Ideal.Quotient.mkₐ A (Ideal.span {t ^ k}) (t ^ (i : ℕ)) =
      Ideal.Quotient.mkₐ A _ (a i • t ^ (i : ℕ));
  rw [map_smul]

include P Sp ca cb in
private lemma bijection (k : ℕ) : Function.Bijective (assemble s t r R Ram k) := by
  classical
  let _ (i : Fin r) : Fintype (Q s (width k r i)) :=
    @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by rw [ca]; positivity))
  let _ : Fintype (Q t k) :=
    @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by rw [cb]; positivity));
  apply (Fintype.bijective_iff_surjective_and_card _).mpr; constructor
  · intro x; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨a, Am⟩ := Sp y;
    exact ⟨_, (evaluation s t r R Ram k a).trans (congrArg _ Am)⟩
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_pi]; simp_rw [ca];
    rw [Finset.prod_pow_eq_pow_sum, budget R, cb]

include R P Sp Ram ca cb in
private lemma level (k : ℕ) (a : Fin r → A) :
    t ^ k ∣ ∑ i, a i • t ^ (i : ℕ) ↔ ∀ i : Fin r, s ^ (width k r i) ∣ a i := by
  have J := (bijection s t r p R P Sp Ram ca cb k).1;
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]; change mk t k _ = 0 ↔ _;
  rw [← evaluation s t r R Ram, ← map_zero (assemble s t r R Ram k), J.eq_iff, funext_iff];
  simp [mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

include R P Sp Ram ca cb in
private lemma imageSize (k : ℕ) :
    (Set.range (fun a : A ↦ mk t k (algebraMap A B a))).ncard = p ^ (width k r 0) := by
  classical
  let z : Fin r := ⟨0, R⟩; let E := assemble s t r R Ram k;
  let f (w : Q s (width k r 0)) := E (Pi.single z w)
  have inj : Function.Injective f := by
    intro u v H;
    have J := (bijection s t r p R P Sp Ram ca cb k).1 H; simpa using congrFun J z
  have V (a : A) : f (mk s (width k r 0) a) = mk t k (algebraMap A B a) := by
    have H :
      Pi.single z (mk s (width k r 0) a) =
        (fun i : Fin r ↦ mk s (width k r i) (Pi.single (M := fun _ : Fin r ↦ A) z a i)) := by
      funext i; by_cases J : i = z
      · subst i; simp [z]
      · simp [J]
    dsimp only [f, E]; rw [H, evaluation]; congr 1; rw [Finset.sum_eq_single z]
    · simp [z, Algebra.smul_def]
    · intro i I J; simp [Pi.single_eq_of_ne J]
    · simp
  have W : Set.range (fun a : A ↦ mk t k (algebraMap A B a)) = Set.range f := by
    ext x; constructor
    · rintro ⟨a, rfl⟩; exact ⟨_, V a⟩
    · rintro ⟨w, rfl⟩; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w;
      exact ⟨a, (V a).symm⟩
  rw [W, Set.ncard_range_of_injective inj, ca]

end General
section Arithmetic
variable {F : Type*} [Field F] [NumberField F] {p n : ℕ} [hp : Fact p.Prime]
    [IsCyclotomicExtension {p ^ (n + 1)} ℚ F]
    {ζ : F} (h : IsPrimitiveRoot ζ (p ^ (n + 1)))
private noncomputable abbrev unif :=
  h.toInteger - 1

private lemma cardinal (k : ℕ) : Nat.card (Q (unif h) k) = p ^ k := by
  change (Ideal.span {(unif h) ^ k}).cardQuot = _;
  rw [← Ideal.absNorm_apply, ← Ideal.span_singleton_pow, map_pow,
    absNorm_span_zeta_sub_one p n h]

private lemma dividesP : unif h ^ ((p ^ (n + 1)).totient) ∣ (p : 𝓞 F) := by
  have E := map_eq_span_zeta_sub_one_pow p n h;
  rw [Ideal.map_span, Set.image_singleton, map_natCast, finrank (p ^ (n + 1)) F,
    Ideal.span_singleton_pow] at E;
  exact Ideal.span_singleton_le_span_singleton.mp E.le

private lemma spanInt (x : 𝓞 F) :
    ∃ a : Fin ((p ^ (n + 1)).totient) → ℤ, ∑ i, a i • unif h ^ (i : ℕ) = x := by
  let B := h.subOneIntegralPowerBasisOfPrimePow;
  have D : B.dim = (p ^ (n + 1)).totient := by
    rw [← B.finrank, RingOfIntegers.rank, finrank (p ^ (n + 1)) F]
  let e := finCongr D; let b := B.basis.reindex e; use b.repr x; convert b.sum_repr x using 1;
  apply sum_congr rfl; intro i _;
  rw [Module.Basis.reindex_apply, B.basis_eq_pow,
    show B.gen = unif h from h.subOneIntegralPowerBasisOfPrimePow_gen];
  rfl

private lemma rational (k : ℕ) :
    (Set.range (fun a : ℤ ↦ mk (unif h) k (a : 𝓞 F))).ncard =
      p ^ (width k (p ^ (n + 1)).totient 0) := by
  have C (v : ℕ) : Nat.card (Q (p : ℤ) v) = p ^ v := by
    rw [Nat.card_congr (Int.quotientSpanEquivZMod _).toEquiv, Nat.card_zmod, Int.natAbs_pow,
      Int.natAbs_natCast]
  exact
    imageSize (p : ℤ) (unif h) _ p (Nat.totient_pos.mpr (pow_pos hp.out.pos _)) hp.out.pos
      (spanInt h) (by simpa using dividesP h) C (cardinal h) k

end Arithmetic
section Relative
variable {L K : Type*} [Field L] [Field K] [NumberField L] [NumberField K] [Algebra L K]
variable {p n : ℕ} [hp : Fact p.Prime]
    [IsCyclotomicExtension {p ^ (n + 1)} ℚ L]
    [IsCyclotomicExtension {p ^ (n + 2)} ℚ K]
    {η : L} {ζ : K} (u : IsPrimitiveRoot η (p ^ (n + 1))) (v : IsPrimitiveRoot ζ (p ^ (n + 2)))
    (link : algebraMap L K η = ζ ^ p)
omit [IsCyclotomicExtension {p ^ (n + 1)} ℚ L]
    [IsCyclotomicExtension {p ^ (n + 2)} ℚ K] in
include link in
private lemma transition : algebraMap (𝓞 L) (𝓞 K) (unif u) = (1 + unif v) ^ p - 1 := by
  apply RingOfIntegers.ext; change algebraMap L K (η - 1) = (1 + (ζ - 1)) ^ p - 1;
  rw [map_sub, map_one, link, add_sub_cancel]

omit [IsCyclotomicExtension {p ^ (n + 1)} ℚ L] in
include link in
private lemma ramD : unif v ^ p ∣ algebraMap (𝓞 L) (𝓞 K) (unif u) := by
  let t := unif v; let B := Q t p; let π := mk t p;
  have C : Nat.card B = p ^ p := cardinal v p;
  have : Finite B := Nat.finite_of_card_ne_zero (C ▸ pow_ne_zero _ hp.out.ne_zero);
  have : Nontrivial B :=
    Finite.one_lt_card_iff_nontrivial.mp (C ▸ Nat.one_lt_pow hp.out.ne_zero hp.out.one_lt)
  have H : p ≤ (p ^ (n + 2)).totient := by
    rw [Nat.totient_prime_pow_succ hp.out];
    have D : 1 ≤ p - 1 := by have := hp.out.two_le; omega
    exact
      (le_self_pow₀ hp.out.one_lt.le (Nat.succ_ne_zero n)).trans
        (Nat.le_mul_of_pos_right _ (by omega))
  have Z : (p : B) = 0 := by
    rw [← map_natCast π];
    exact
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr ((pow_dvd_pow _ H).trans (dividesP v)))
  have _ : CharP B p := (CharP.charP_iff_prime_eq_zero hp.out).mpr Z
  have E : π (t ^ p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _));
  rw [map_pow] at E
  apply Ideal.mem_span_singleton.mp; apply Ideal.Quotient.eq_zero_iff_mem.mp;
  rw [transition u v link]; change π ((1 + t) ^ p - 1) = 0;
  rw [map_sub, map_pow, map_add, map_one, add_pow_char _ _ p, E, one_pow, add_zero, sub_self]

omit [NumberField L] [IsCyclotomicExtension {p ^ (n + 1)} ℚ L] in
include u link in
private lemma relativeSpan (x : 𝓞 K) : ∃ a : Fin p → 𝓞 L, ∑ i, a i • unif v ^ (i : ℕ) = x := by
  classical
  let t := unif v; let S := Algebra.adjoin (𝓞 L) ({ t } : Set (𝓞 K));
  have gen : t ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  obtain ⟨b, B⟩ := spanInt v x;
  have X : x ∈ S := by
    rw [← B]; apply S.toSubmodule.sum_mem; intro i _; rw [zsmul_eq_mul];
    exact S.mul_mem (S.intCast_mem _) (S.pow_mem gen _)
  let f : (𝓞 L)[X] := (Polynomial.X + 1) ^ p - Polynomial.C (unif u + 1);
  have M : ((Polynomial.X + 1 : (𝓞 L)[X]) ^ p).Monic :=
    (show (Polynomial.X + 1 : (𝓞 L)[X]).Monic by simpa using monic_X_add_C (1 : 𝓞 L)).pow p
  have D : ((Polynomial.X + 1 : (𝓞 L)[X]) ^ p).natDegree = p := by rw [natDegree_pow]; simp
  have Y :
    (Polynomial.C (unif u + 1)).natDegree < ((Polynomial.X + 1 : (𝓞 L)[X]) ^ p).natDegree :=
    by rw [D, natDegree_C]; exact hp.out.pos
  have fm : f.Monic := M.sub_of_left (degree_lt_degree Y);
  have fd : f.natDegree = p := (natDegree_sub_eq_left_of_natDegree_lt Y).trans D
  have E : aeval t f = 0 := by
    simp only [f, map_sub, map_pow, map_add, aeval_X, map_one, aeval_C];
    rw [add_comm t, sub_add_cancel]; apply sub_eq_zero.mpr; apply RingOfIntegers.ext;
    change (1 + (ζ - 1)) ^ p = algebraMap L K η; rw [add_sub_cancel, link]
  change x ∈ S.toSubmodule at X;
  rw [show S.toSubmodule = Submodule.span (𝓞 L) ((Finset.range f.natDegree).image (t ^ ·))
      from (Submodule.span_range_natDegree_eq_adjoin fm E).symm,
    fd] at X
  have L :
    (((Finset.range p).image (t ^ ·)) : Set (𝓞 K)) =
      Set.range (fun i : Fin p ↦ t ^ (i : ℕ)) :=
    by
    ext y; simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range, Set.mem_range];
    exact ⟨fun ⟨i, I, T⟩ ↦ ⟨⟨i, I⟩, T⟩, fun ⟨i, T⟩ ↦ ⟨i, i.isLt, T⟩⟩
  rw [L, Submodule.mem_span_range_iff_exists_fun] at X; exact X

include link in
private lemma approxLevel (k : ℕ) (a : Fin p → 𝓞 L) :
    let t := unif v;
    let x := ∑ i, a i • t ^ (i : ℕ);
    let z : Fin p := ⟨0, hp.out.pos⟩
    ((∃ b : 𝓞 L, t ^ k ∣ x - algebraMap _ _ b) ↔ t ^ k ∣ x - algebraMap _ _ (a z)) ∧
      ((t ^ k ∣ x - algebraMap _ _ (a z)) ↔
        ∀ i : Fin p, i ≠ z → a i ≠ 0 → k ≤ p * multiplicity (unif u) (a i) + i) := by
  let z : Fin p := ⟨0, hp.out.pos⟩; let t := unif v; let x := ∑ i, a i • t ^ (i : ℕ)
  have E (b : 𝓞 L) :
    x - algebraMap _ _ b =
      ∑ i, (a i - Pi.single (M := fun _ : Fin p ↦ 𝓞 L) z b i) • t ^ (i : ℕ) := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]; congr 1; rw [Finset.sum_eq_single z]
    · simp [z, Algebra.smul_def]
    · intro i _ I; simp [Pi.single_eq_of_ne I]
    · simp
  have V (b : 𝓞 L) :=
    level (unif u) t p p hp.out.pos hp.out.pos (relativeSpan u v link) (ramD u v link)
      (cardinal u) (cardinal v) k (fun i ↦ a i - Pi.single (M := fun _ : Fin p ↦ 𝓞 L) z b i)
  have J (i : Fin p) (A : a i ≠ 0) :
    unif u ^ width k p i ∣ a i ↔ k ≤ p * multiplicity (unif u) (a i) + i :=
    (FiniteMultiplicity.of_not_isUnit u.zeta_sub_one_prime.not_isUnit
          A).pow_dvd_iff_le_multiplicity.trans
      (enough hp.out.pos i.isLt ..)
  change ((∃ b : 𝓞 L, t ^ k ∣ x - algebraMap _ _ b) ↔ t ^ k ∣ x - algebraMap _ _ (a z)) ∧ _;
  rw [E (a z), V]; constructor
  · constructor
    · rintro ⟨b, B⟩; rw [E, V] at B; intro i; by_cases I : i = z
      · subst i; simp
      · simpa [Pi.single_eq_of_ne I] using B i
    · intro H; exact ⟨a z, by rw [E, V]; exact H⟩
  · constructor
    · intro H i I A; change i ≠ z at I; apply (J i A).mp;
      simpa [Pi.single_eq_of_ne I] using H i
    · intro H i; by_cases I : i = z
      · subst i; simp
      · by_cases A : a i = 0
        · simp [Pi.single_eq_of_ne I, A]
        · simpa [Pi.single_eq_of_ne I] using (J i A).mpr (H i I A)

include link in
/-- **Congruence coordinates between consecutive cyclotomic layers.**

Let $p$ be a prime and $n\ge0$. The lower layer is the cyclotomic field of a primitive
$p^{n+1}$-th root of unity $\eta$, the upper one that of a primitive $p^{n+2}$-th root of unity
$\zeta$, with $\eta$ mapped to $\zeta^p$; the first step from $\mathbb Q$, of degree $p-1$, is not
included. Put $s=\eta-1$ and $t=\zeta-1$, and write $O$ and $B$ for the integers of the lower and
the upper field. At precision $k$, a natural number, elements of $B$ are read modulo $t^k$, and
for $0\le i<p$ the coefficient of $t^i$ is read modulo $s^{w_i}$, where
$w_i=\lfloor k/p\rfloor+[i<k\bmod p]$. This is $\max(0,\lceil(k-i)/p\rceil)$. The constant
coordinate is precisely the lower-layer image; discarding it gives the quotient by that image. Its
size before discarding is $p^{w_0}$, whereas the image of the rational integers in the residues of
the upper field modulo $t^k$ has size $p^{\lceil k/\varphi(p^{n+2})\rceil}$.

The constant coefficient is a best approximation from the lower layer. The highest attainable
precision is the least $p v_s(a_i)+i$ for a nonzero higher coefficient; with no such coefficient
the element itself lies in the lower layer.

Source: Keith Conrad, [Kummer's Lemma](https://kconrad.math.uconn.edu/blurbs/gradnumthy/kummer.pdf#page=7),
Appendix A, pp. 7–8 (uniformizer digits). The relative layer and approximation are derived here. -/
public theorem wild_cyclotomic_lower_layer_approximation (k : ℕ) :
    let s := u.toInteger - 1;
    let t := v.toInteger - 1;
    let B := 𝓞 K ⧸ Ideal.span {t ^ k};
    let π := Ideal.Quotient.mk (Ideal.span {t ^ k})
    let w (d i : ℕ) := k / d + if i < k % d then 1 else 0
    let C (i : Fin p) := 𝓞 L ⧸ Ideal.span {s ^ (w p i)};
    let z : Fin p := ⟨0, hp.out.pos⟩
    (∀ x : 𝓞 K, ∃ a : Fin p → 𝓞 L, ∑ i, a i • t ^ (i : ℕ) = x) ∧
      (∃ e : ((i : Fin p) → C i) ≃ₗ[𝓞 L] B,
          ∀ a : Fin p → 𝓞 L,
            e (fun i ↦ Ideal.Quotient.mk _ (a i)) = π (∑ i, a i • t ^ (i : ℕ))) ∧
        (Set.range (fun a : 𝓞 L ↦ π (algebraMap (𝓞 L) (𝓞 K) a))).ncard = p ^ (w p 0) ∧
          (Set.range (fun a : ℤ ↦ π (a : 𝓞 K))).ncard = p ^ (w ((p ^ (n + 2)).totient) 0) ∧
            ∀ a : Fin p → 𝓞 L,
              let x := ∑ i, a i • t ^ (i : ℕ)
              ((∃ b : 𝓞 L, t ^ k ∣ x - algebraMap _ _ b) ↔ t ^ k ∣ x - algebraMap _ _ (a z)) ∧
                ((t ^ k ∣ x - algebraMap _ _ (a z)) ↔
                  ∀ i : Fin p, i ≠ z → a i ≠ 0 → k ≤ p * multiplicity s (a i) + i) := by
  let E := assemble (unif u) (unif v) p hp.out.pos (ramD u v link) k
  have V :=
    bijection (unif u) (unif v) p p hp.out.pos hp.out.pos (relativeSpan u v link)
      (ramD u v link) (cardinal u) (cardinal v) k
  refine
    ⟨relativeSpan u v link, ⟨LinearEquiv.ofBijective E V, evaluation _ _ _ _ _ k⟩,
      imageSize _ _ p p hp.out.pos hp.out.pos (relativeSpan u v link) (ramD u v link)
        (cardinal u) (cardinal v) k,
      rational v k, approxLevel u v link k⟩

include link in
/-- **The quotient after removing lower-layer residues.**

Take $\eta$ and $\zeta$ of orders $p^{n+1}$ and $p^{n+2}$ as above, with $\eta$ mapped to
$\zeta^p$, put $s=\eta-1$ and $t=\zeta-1$, and let $k$ be a natural number. As a module over the
integers of the lower field, the residues of the integers of the upper field modulo $t^k$, modulo
the image of the lower ring, are the direct sum of the coefficient quotients with indices $1$ to
$p-1$. The modulus of coordinate $i$ is $s^{\max(0,\lceil(k-i)/p\rceil)}$.
-/
public theorem wild_cyclotomic_quotient_by_lower_residues (k : ℕ) :
    let s := u.toInteger - 1;
    let t := v.toInteger - 1;
    let B := 𝓞 K ⧸ Ideal.span {t ^ k};
    let z : Fin p := ⟨0, hp.out.pos⟩
    let w (i : Fin p) := k / p + if (i : ℕ) < k % p then 1 else 0
    Nonempty
      ((B ⧸ LinearMap.range (Algebra.linearMap (𝓞 L) B)) ≃ₗ[𝓞 L]
        ((i : { i : Fin p // i ≠ z }) → 𝓞 L ⧸ Ideal.span {s ^ (w i)})) := by
  classical
  let z : Fin p := ⟨0, hp.out.pos⟩; let C (i : Fin p) := Q (unif u) (width k p i);
  let B := Q (unif v) k
  obtain ⟨e, E⟩ := (wild_cyclotomic_lower_layer_approximation u v link k).2.1
  let f : B →ₗ[𝓞 L] ((i : { i : Fin p // i ≠ z }) → C i) :=
    LinearMap.pi (fun i ↦ (LinearMap.proj i.val).comp e.symm.toLinearMap)
  have F (x : B) (i : { i : Fin p // i ≠ z }) : f x i = e.symm x i.val := rfl
  have S : Function.Surjective f := by
    intro y;
    let a (i : Fin p) : C i := if h : i = z then 0 else y ⟨i, h⟩; use e a; funext i;
    rw [F, e.symm_apply_apply]; simp [a, i.prop]
  have G (a : 𝓞 L) :
    e.symm (algebraMap (𝓞 L) B a) = Pi.single z (mk (unif u) (width k p z) a) := by
    let b := Pi.single (M := fun _ : Fin p ↦ 𝓞 L) z a; have V := E b
    have H : ∑ i : Fin p, b i • unif v ^ (i : ℕ) = algebraMap (𝓞 L) (𝓞 K) a := by
      rw [Finset.sum_eq_single z]
      · simp [b, z, Algebra.smul_def]
      · intro i _ I; simp [b, Pi.single_eq_of_ne I]
      · simp
    rw [H] at V; change e.symm (mk (unif v) k (algebraMap _ _ a)) = _;
    rw [← V, e.symm_apply_apply]; funext i
    change
      mk (unif u) (width k p i) (b i) = Pi.single (M := C) z (mk (unif u) (width k p z) a) i
    by_cases J : i = z
    · subst i; rw [Pi.single_eq_same]; dsimp only [b]; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne J]; dsimp only [b]; rw [Pi.single_eq_of_ne J, map_zero]
  have K : LinearMap.range (Algebra.linearMap (𝓞 L) B) = f.ker := by
    ext x; constructor
    · rintro ⟨a, rfl⟩; apply LinearMap.mem_ker.mpr; funext i; rw [F];
      change e.symm (algebraMap _ _ a) i.val = 0; rw [G, Pi.single_eq_of_ne i.prop]
    · intro H; have W := LinearMap.mem_ker.mp H;
      obtain ⟨a, A⟩ := Ideal.Quotient.mk_surjective (e.symm x z); use a;
      apply e.symm.injective;
      rw [show (Algebra.linearMap (𝓞 L) B) a = algebraMap _ _ a from rfl, G]; funext i;
      by_cases I : i = z
      · subst i; simpa [mk] using A
      · rw [Pi.single_eq_of_ne I]; exact (congrFun W ⟨i, I⟩).symm
  exact ⟨(Submodule.quotEquivOfEq _ _ K).trans (f.quotKerEquivOfSurjective S)⟩

end Relative
end MetaMathlibExt
