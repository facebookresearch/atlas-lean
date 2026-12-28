/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

UnsolvedMath record UM-00700264 (`KOU-4.57`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.HopkinsLevitzki
import MathlibExt.GroupTheory.ProductLocallyCyclicTorsionFreeKourovka2Problem70

/-!
# Normal cores in products of two abelian minimax groups

If a group with more than one element is the product of two abelian minimax subgroups, then one of
the two contains a normal subgroup of the whole group other than the trivial one
(`productAbelianMinimaxCoreNontrivial_holds`). The module also holds the definitions of minimax
subgroups and of products of two abelian minimax subgroups.
-/

namespace MathlibExt.GroupTheory.ProductAbelianMinimaxKourovka4Problem57Wanted

@[expose] public section

/-- **Minimax subgroups.** Call a subgroup $K$ of a group $G$ minimax if there are a natural number
$n$ and subgroups $H_0, \dots, H_n$ of $G$ with $H_0 = 1$ and $H_n = K$ such that for all $i < n$
the subgroup $H_i$ is contained and normal in $H_{i+1}$, and the subgroups of $G$ that contain $H_i$
and lie in $H_{i+1}$, ordered by inclusion, obey the ascending or the descending chain condition.
These are the preimages of the subgroups of $H_{i+1}/H_i$, so the last requirement is that each of
these quotients obeys one of the two chain conditions for its own subgroups. -/
def IsMinimax {G : Type*} [Group G] (K : Subgroup G) : Prop :=
  ∃ (n : ℕ) (H : ℕ → Subgroup G), H 0 = ⊥ ∧ H n = K ∧
    ∀ i < n, H i ≤ H (i + 1) ∧ ((H i).subgroupOf (H (i + 1))).Normal ∧
      (WellFoundedGT (Set.Icc (H i) (H (i + 1))) ∨ WellFoundedLT (Set.Icc (H i) (H (i + 1))))

/-- **Factorizations by two abelian minimax subgroups.** The property of a pair of subgroups $A$,
$B$ of a group $G$ that both are commutative, both are minimax (`IsMinimax`), and together they
factorize $G$: for each $g \in G$ there are $a \in A$ and $b \in B$ with $g = ab$. -/
def IsProductOfAbelianMinimax {G : Type*} [Group G] (A B : Subgroup G) : Prop :=
  (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) ∧ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
    (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) ∧ IsMinimax A ∧ IsMinimax B

/-- **Normal subgroups inside the factors of a product of two abelian minimax groups.** The
proposition that for every group $G$ with more than one element and all abelian minimax subgroups
$A$ and $B$ of $G$ such that each $g \in G$ can be written as $ab$ with $a \in A$ and $b \in B$, the
join of the normal cores of $A$ and $B$ is not the trivial subgroup. The normal core of a subgroup
is the largest normal subgroup of $G$ contained in it, so this says that $A$ or $B$ contains a
normal subgroup of $G$ other than the trivial one. Here a subgroup is minimax if finitely many steps
lead to it from the trivial subgroup, each from a subgroup to one in which it is normal and such
that the quotient obeys the ascending or the descending chain condition for subgroups.

Source: Kourovka Notebook, 21st issue, Problem 4.57 (N. F. Sesekin), part (a)
(not read; unverified). -/
def productAbelianMinimaxCoreNontrivial : Prop :=
  ∀ (G : Type) [Group G] [Nontrivial G] (A B : Subgroup G), IsProductOfAbelianMinimax A B →
    A.normalCore ⊔ B.normalCore ≠ ⊥

end

open Cardinal Polynomial
open scoped IsMulCommutative
open ProductLocallyCyclicTorsionFreeKourovka2Problem70Wanted (ito normal_of_centralizes)

/-! ### Euclid's recursion in a commutative ring -/

section Euclid

variable {S : Type*} [CommRing S]

/-- The products `P₀ = 1`, `Pₙ₊₁ = Pₙ (1 + t Pₙ)` of Euclid's recursion. -/
private def euclidProd (t : S) : ℕ → S
  | 0 => 1
  | n + 1 => euclidProd t n * (1 + t * euclidProd t n)

/-- The terms `1 + t Pₙ` of Euclid's recursion. -/
private def euclidSeq (t : S) (n : ℕ) : S := 1 + t * euclidProd t n

private lemma map_euclidProd {S' : Type*} [CommRing S'] (φ : S →+* S') (t : S) (n : ℕ) :
    φ (euclidProd t n) = euclidProd (φ t) n := by
  induction n with
  | zero => simp [euclidProd]
  | succ n ih => simp [euclidProd, ih]

private lemma map_euclidSeq {S' : Type*} [CommRing S'] (φ : S →+* S') (t : S) (n : ℕ) :
    φ (euclidSeq t n) = euclidSeq (φ t) n := by
  simp [euclidSeq, map_euclidProd]

private lemma euclidSeq_dvd (t : S) {i j : ℕ} (h : i < j) : euclidSeq t i ∣ euclidProd t j := by
  induction j, h using Nat.le_induction with
  | base => exact Dvd.intro_left _ rfl
  | succ j _ ih => exact ih.mul_right _

private lemma isCoprime_euclidSeq (t : S) {i j : ℕ} (h : i ≠ j) :
    IsCoprime (euclidSeq t i) (euclidSeq t j) := by
  wlog hij : i < j generalizing i j
  · exact (this h.symm (by omega)).symm
  obtain ⟨c, hc⟩ := euclidSeq_dvd t hij
  exact ⟨-(t * c), 1, by rw [euclidSeq.eq_def t j, hc]; ring⟩

/-- Products of powers of the terms of Euclid's recursion with disjoint supports differ when no
term is a unit. -/
private lemma prod_euclidSeq_ne {t : S} (hu : ∀ i, ¬ IsUnit (euclidSeq t i)) {s : Finset ℕ}
    {e : ℕ → ℤ} (he : ∃ i ∈ s, e i ≠ 0) :
    ∏ i ∈ s, euclidSeq t i ^ (e i).toNat ≠ ∏ i ∈ s, euclidSeq t i ^ (-e i).toNat := by
  intro heq
  have hc : IsCoprime (∏ i ∈ s, euclidSeq t i ^ (e i).toNat)
      (∏ i ∈ s, euclidSeq t i ^ (-e i).toNat) := by
    refine IsCoprime.prod_left fun i _ => IsCoprime.prod_right fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      obtain h | h : (e i).toNat = 0 ∨ (-e i).toNat = 0 := by omega
      · rw [h, pow_zero]; exact isCoprime_one_left
      · rw [h, pow_zero]; exact isCoprime_one_right
    · exact (isCoprime_euclidSeq t hij).pow
  rw [← heq, isCoprime_self] at hc
  obtain ⟨i, hi, hei⟩ := he
  have hdvd : ∀ a : ℕ → ℕ, a i ≠ 0 → euclidSeq t i ∣ ∏ i ∈ s, euclidSeq t i ^ a i := fun a ha =>
    (dvd_pow_self _ ha).trans (Finset.dvd_prod_of_mem (fun i => euclidSeq t i ^ a i) hi)
  obtain h | h : (e i).toNat ≠ 0 ∨ (-e i).toNat ≠ 0 := by omega
  · exact hu i (isUnit_of_dvd_unit (hdvd _ h) hc)
  · exact hu i (isUnit_of_dvd_unit (heq ▸ hdvd _ h) hc)

/-- In a polynomial ring over a domain no term of Euclid's recursion started at `X` is a unit. -/
private lemma not_isUnit_euclidSeq_X [IsDomain S] (i : ℕ) : ¬ IsUnit (euclidSeq (X : S[X]) i) := by
  intro h
  have h0 : ∀ n, euclidProd (0 : S) n = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [euclidProd, ih]
  have h1 : euclidProd (X : S[X]) i ≠ 0 := fun h' => by
    have := congrArg (evalRingHom (0 : S)) h'
    rw [map_euclidProd] at this
    simp [h0] at this
  have h2 := natDegree_eq_zero_of_isUnit h
  rw [euclidSeq, ← C_1, natDegree_C_add, natDegree_X_mul h1] at h2
  omega

/-- For an integer `c > 0` no term of Euclid's recursion started at `c` is a unit. -/
private lemma not_isUnit_euclidSeq_int {c : ℤ} (hc : 0 < c) (i : ℕ) : ¬ IsUnit (euclidSeq c i) := by
  have h : ∀ n, 0 < euclidProd c n := fun n => by
    induction n with
    | zero => exact one_pos
    | succ n ih => exact mul_pos ih (by positivity)
  have := mul_pos hc (h i)
  rw [Int.isUnit_iff, euclidSeq]
  omega

end Euclid

/-! ### Ideals `J` for which `1 + J` embeds in an abelian group of finite rank

In this section `f` is injective on the ideal `J` and carries the operation `x + y + x * y` on `J`,
which is the multiplication of `1 + J`, to the addition of an abelian group `M` of finite
torsion-free rank. -/

section Ring

variable {T M : Type*} [CommRing T] [AddCommGroup M] {J : Ideal T} {f : T → M}
  (hf : Set.InjOn f J) (hfm : ∀ x ∈ J, ∀ y ∈ J, f (x + y + x * y) = f x + f y)
  (hM : Module.rank ℤ M < ℵ₀)
include hf hfm hM

/-- Any infinite sequence of elements of `1 + J` satisfies a non-trivial multiplicative
relation. -/
private lemma exists_relation {r : ℕ → T} (hr : ∀ i, r i ∈ J) :
    ∃ (s : Finset ℕ) (e : ℕ → ℤ), (∃ i ∈ s, e i ≠ 0) ∧
      ∏ i ∈ s, (1 + r i) ^ (e i).toNat = ∏ i ∈ s, (1 + r i) ^ (-e i).toNat := by
  have hf0 : f 0 = 0 := by simpa using hfm 0 J.zero_mem 0 J.zero_mem
  -- the submonoid of pairs `(1 + x, f x)`
  let W : Submonoid (T × Multiplicative M) :=
    { carrier := {w | ∃ x ∈ J, w = (1 + x, Multiplicative.ofAdd (f x))}
      one_mem' := ⟨0, J.zero_mem, Prod.ext (by simp) (by simp [hf0])⟩
      mul_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        refine ⟨x + y + x * y, J.add_mem (J.add_mem hx hy) (J.mul_mem_right y hx), ?_⟩
        rw [hfm x hx y hy, ofAdd_add, Prod.mk_mul_mk]
        ring_nf }
  obtain ⟨s, e, hsum, he⟩ := not_linearIndependent_iff.mp
    fun h : LinearIndependent ℤ fun i => f (r i) => hM.not_ge h.aleph0_le_rank
  have hprod : ∀ n : ℕ → ℕ, ∃ x ∈ J, ∏ i ∈ s, (1 + r i) ^ n i = 1 + x ∧
      ∑ i ∈ s, n i • f (r i) = f x := by
    intro n
    have hw : ∏ i ∈ s, (1 + r i, Multiplicative.ofAdd (f (r i))) ^ n i ∈ W :=
      W.prod_mem fun i _ => W.pow_mem ⟨r i, hr i, rfl⟩ (n i)
    obtain ⟨x, hx, hxe⟩ := hw
    refine ⟨x, hx, ?_, ?_⟩
    · simpa [Prod.fst_prod] using congrArg Prod.fst hxe
    · simpa [Prod.snd_prod] using congrArg (fun w => Multiplicative.toAdd w.2) hxe
  obtain ⟨x, hx, hxe, hfx⟩ := hprod fun i => (e i).toNat
  obtain ⟨y, hy, hye, hfy⟩ := hprod fun i => (-e i).toNat
  refine ⟨s, e, he, ?_⟩
  rw [hxe, hye, hf hx hy]
  rw [← hfx, ← hfy, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]

/-- If `φ t` and the image of `x ∈ J` agree in `E` and no term of Euclid's recursion started at
`t` is a unit, then `φ` is not injective. -/
private lemma exists_ne_zero_map_eq_zero {x : T} (hx : x ∈ J) {S E : Type*} [CommRing S]
    [CommRing E] (ψ : T →+* E) (φ : S →+* E) {t : S} (ht : φ t = ψ x)
    (hu : ∀ i, ¬ IsUnit (euclidSeq t i)) : ∃ F : S, F ≠ 0 ∧ φ F = 0 := by
  obtain ⟨s, e, he, hrel⟩ := exists_relation hf hfm hM fun i => J.mul_mem_right (euclidProd x i) hx
  refine ⟨_, sub_ne_zero.mpr (prod_euclidSeq_ne hu he), ?_⟩
  have h := congrArg ψ hrel
  change ψ (∏ i ∈ s, euclidSeq x i ^ _) = ψ (∏ i ∈ s, euclidSeq x i ^ _) at h
  rw [map_sub, sub_eq_zero]
  simpa only [map_prod, map_pow, map_euclidSeq, ht] using h

/-- If `J` has no additive torsion, an element of `J` never acts on a non-zero element of `J` as
multiplication by a non-zero integer. -/
private lemma eq_zero_of_intCast_mul_eq (htf : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ J, (n : T) * x = 0 → x = 0)
    {c : ℤ} (hc : c ≠ 0) {s z : T} (hs : s ∈ J) (hz : z ∈ J) (h : c * z = s * z) : z = 0 := by
  wlog hc0 : 0 < c generalizing c s
  · exact this (c := -c) (s := -s) (by simpa) (J.neg_mem hs) (by simp [h]) (by omega)
  let I := Ideal.torsionOf T T z
  obtain ⟨n, hn, hn0⟩ := exists_ne_zero_map_eq_zero hf hfm hM hs (Ideal.Quotient.mk I)
    (Int.castRingHom (T ⧸ I)) (t := c) (by
      rw [eq_intCast, ← map_intCast (Ideal.Quotient.mk I), Ideal.Quotient.eq,
        Ideal.mem_torsionOf_iff, smul_eq_mul, sub_mul, h, sub_self])
    (not_isUnit_euclidSeq_int hc0)
  rw [eq_intCast, ← map_intCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_torsionOf_iff, smul_eq_mul] at hn0
  exact htf n hn z hz hn0

/-- The image of `x ∈ J` in `E` satisfies an equation `xᵏ (c + x h) = 0` with `c ≠ 0` in `𝕜`. -/
private lemma exists_pow_mul_eq_zero {x : T} (hx : x ∈ J) {𝕜 E : Type*} [CommRing 𝕜] [IsDomain 𝕜]
    [CommRing E] (ψ : T →+* E) (φ : 𝕜 →+* E) :
    ∃ (k : ℕ) (c : 𝕜) (h : E), c ≠ 0 ∧ ψ x ^ k * (φ c + ψ x * h) = 0 := by
  obtain ⟨F, hF, hF0⟩ := exists_ne_zero_map_eq_zero hf hfm hM hx ψ (eval₂RingHom φ (ψ x))
    (t := X) (by simp) not_isUnit_euclidSeq_X
  obtain ⟨H, hH, hX⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF 0
  rw [C_0, sub_zero] at hH hX
  refine ⟨F.rootMultiplicity 0, H.coeff 0, H.divX.eval₂ φ (ψ x), fun h => hX (X_dvd_iff.mpr h), ?_⟩
  have h : H.eval₂ φ (ψ x) = φ (H.coeff 0) + ψ x * H.divX.eval₂ φ (ψ x) := by
    conv_lhs => rw [← H.divX_mul_X_add]
    simp only [eval₂_add, eval₂_mul_X, eval₂_C]
    ring
  rw [← h]
  rw [hH] at hF0
  simpa using hF0

/-- If `J` has no additive torsion, then its elements are nilpotent. -/
private lemma isNilpotent_of_torsionFree
    (htf : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ J, (n : T) * x = 0 → x = 0) {x : T} (hx : x ∈ J) :
    IsNilpotent x := by
  obtain ⟨k, c, h, hc, hk⟩ := exists_pow_mul_eq_zero hf hfm hM hx (RingHom.id T)
    (Int.castRingHom T)
  rw [RingHom.id_apply, eq_intCast] at hk
  exact ⟨k + 1, eq_zero_of_intCast_mul_eq hf hfm hM htf hc (J.mul_mem_right (-h) hx)
    (J.pow_mem_of_mem hx _ k.succ_pos) (by linear_combination x * hk)⟩

/-- If `1 + J` consists of units, the elements of `J` of prime additive order are nilpotent. -/
private lemma isNilpotent_of_natCast_mul_eq_zero (hu : ∀ x ∈ J, IsUnit (1 + x)) {p : ℕ}
    (hp : p.Prime) {x : T} (hx : x ∈ J) (hpx : (p : T) * x = 0) : IsNilpotent x := by
  let I := Ideal.torsionOf T T x
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpp.ne_zero).mpr hpp
  obtain ⟨k, c, h, hc, hk⟩ := exists_pow_mul_eq_zero hf hfm hM hx (Ideal.Quotient.mk I)
    (Ideal.Quotient.lift (Ideal.span {(p : ℤ)}) (Int.castRingHom (T ⧸ I)) fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [eq_intCast, ← map_intCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_torsionOf_iff, smul_eq_mul]
      push_cast
      linear_combination (b : T) * hpx)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective h
  rw [Ideal.Quotient.lift_mk, eq_intCast, ← map_intCast (Ideal.Quotient.mk I), ← map_mul,
    ← map_add, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_torsionOf_iff,
    smul_eq_mul] at hk
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    ← hpp.coprime_iff_not_dvd] at hc
  obtain ⟨a, b, hab⟩ := hc
  have hab' : (a : T) * p + b * c = 1 := by exact_mod_cast congrArg (Int.cast (R := T)) hab
  refine ⟨k + 1, (hu _ (J.mul_mem_right (b * h) hx)).mul_left_eq_zero.mp ?_⟩
  linear_combination b * hk + a * x ^ k * hpx - x ^ (k + 1) * hab'

/-- `f` is additive on an ideal generated by an element of `J` with square zero. -/
private def addHomOfSqZero {x : T} (hx : x ∈ J) (hxx : x * x = 0) : Ideal.span {x} →+ M :=
  AddMonoidHom.mk' (fun u => f u) fun u v => by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp u.2
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp v.2
    have huv : (u : T) * v = 0 := by rw [← ha, ← hb]; linear_combination a * b * hxx
    have hle := (Ideal.span_singleton_le_iff_mem J).mpr hx
    simpa [huv] using hfm u (hle u.2) v (hle v.2)

end Ring

/-! ### Annihilators in commutative radical rings -/

section Annihilator

variable {T M : Type*} [CommRing T] [AddCommGroup M] {J : Ideal T}

/-- If no non-zero element of `J` annihilates `J`, then multiplying repeatedly by elements of `J`
gives an infinite sequence of non-zero multiples of a given `x ≠ 0` in `J`. -/
private lemma exists_chain (H : ∀ z ∈ J, z ≠ 0 → ∃ y ∈ J, z * y ≠ 0) {x : T} (hx : x ∈ J)
    (h0 : x ≠ 0) : ∃ z : ℕ → T, (∀ n, z n ∈ J ∧ z n ≠ 0 ∧ z n ∈ Ideal.span {x}) ∧
      ∀ i j, i < j → ∃ s ∈ J, z j = z i * s := by
  choose! g hgJ hg using H
  let z : ℕ → T := Nat.rec x fun _ w => w * g w
  have hz : ∀ n, z n ∈ J ∧ z n ≠ 0 ∧ z n ∈ Ideal.span {x} := fun n => by
    induction n with
    | zero => exact ⟨hx, h0, Ideal.mem_span_singleton_self x⟩
    | succ n ih => exact ⟨J.mul_mem_right _ ih.1, hg _ ih.1 ih.2.1, Ideal.mul_mem_right _ _ ih.2.2⟩
  refine ⟨z, hz, fun i j hij => ?_⟩
  induction j, hij using Nat.le_induction with
  | base => exact ⟨g (z i), hgJ _ (hz i).1 (hz i).2.1, rfl⟩
  | succ j _ ih =>
    obtain ⟨s, hs, hsj⟩ := ih
    exact ⟨s * g (z j), J.mul_mem_right _ hs, by rw [← mul_assoc, ← hsj]⟩

/-- A non-zero nilpotent element has a power that is non-zero and has square zero. -/
private lemma exists_pow_sq_zero {x : T} (hx : IsNilpotent x) (h0 : x ≠ 0) :
    ∃ n, x ^ (n + 1) ≠ 0 ∧ x ^ (n + 1) * x ^ (n + 1) = 0 := by
  classical
  have hm := Nat.find_spec hx
  have hmin : ∀ k < Nat.find hx, x ^ k ≠ 0 := fun k => Nat.find_min hx
  generalize Nat.find hx = m at hm hmin
  obtain _ | _ | n := m
  · exact absurd (by rw [← mul_one x, ← pow_zero x, hm, mul_zero]) h0
  · exact absurd (by simpa using hm) h0
  · exact ⟨n, hmin _ (by omega), by
      rw [← pow_add, show n + 1 + (n + 1) = n + 2 + n by ring, pow_add, hm, zero_mul]⟩

/-- Let `J ≠ 0` be an ideal of a commutative ring such that `1 + J` consists of units. If the group
`1 + J` embeds in an abelian group of finite torsion-free rank with finitely many elements of each
prime order, then some non-zero element of `J` annihilates `J`. -/
private theorem exists_ne_zero_forall_mul_eq_zero {f : T → M} (hJ : J ≠ ⊥)
    (hu : ∀ x ∈ J, IsUnit (1 + x)) (hf : Set.InjOn f J)
    (hfm : ∀ x ∈ J, ∀ y ∈ J, f (x + y + x * y) = f x + f y)
    (hM : Module.rank ℤ M < ℵ₀) (hp : ∀ p : ℕ, p.Prime → {m : M | p • m = 0}.Finite) :
    ∃ z ∈ J, z ≠ 0 ∧ ∀ y ∈ J, z * y = 0 := by
  by_contra! H
  by_cases htor : ∃ p : ℕ, p.Prime ∧ ∃ x ∈ J, x ≠ 0 ∧ (p : T) * x = 0
  · -- a chain of elements of order `p` would give infinitely many elements of order `p` in `M`
    obtain ⟨p, hpp, x, hx, hx0, hpx⟩ := htor
    obtain ⟨n, hn, hnn⟩ := exists_pow_sq_zero
      (isNilpotent_of_natCast_mul_eq_zero hf hfm hM hu hpp hx hpx) hx0
    have hxJ : x ^ (n + 1) ∈ J := J.pow_mem_of_mem hx _ n.succ_pos
    obtain ⟨z, hz, hzz⟩ := exists_chain H hxJ hn
    have hinj : Function.Injective fun i => f (z i) := by
      refine .of_lt_imp_ne fun i j hij h => ?_
      obtain ⟨s, hs, hsj⟩ := hzz i j hij
      refine (hz i).2.1 ((hu _ (J.neg_mem hs)).mul_left_eq_zero.mp ?_)
      linear_combination hf (hz i).1 (hz j).1 h + hsj
    refine Set.infinite_range_of_injective hinj ((hp p hpp).subset ?_)
    rintro _ ⟨i, rfl⟩
    have h0 : p • (⟨z i, (hz i).2.2⟩ : Ideal.span {x ^ (n + 1)}) = 0 := by
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hz i).2.2
      ext
      simp only [nsmul_eq_mul, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, ← ha]
      linear_combination a * x ^ n * hpx
    have h1 := congrArg (addHomOfSqZero hfm hxJ hnn) h0
    rw [map_nsmul, map_zero] at h1
    exact h1
  · -- a chain would be linearly independent
    push Not at htor
    have htf : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ J, (n : T) * x = 0 → x = 0 := by
      have h : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ J, (n : T) * x = 0 → x = 0 := by
        intro n
        induction n using induction_on_primes with
        | zero => exact fun h => absurd rfl h
        | one => exact fun _ x _ h => by simpa using h
        | prime_mul p a hpp ih =>
          intro h x hx hx0
          rw [Nat.cast_mul, mul_assoc] at hx0
          refine ih (right_ne_zero_of_mul h) x hx (by_contra fun h' => ?_)
          exact htor p hpp _ (J.mul_mem_left _ hx) h' hx0
      intro n hn x hx hx0
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · exact h m (by simpa using hn) x hx (by simpa using hx0)
      · exact h m (by simpa using hn) x hx (by simpa using hx0)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    obtain ⟨n, hn, hnn⟩ := exists_pow_sq_zero (isNilpotent_of_torsionFree hf hfm hM htf hx) hx0
    have hxJ : x ^ (n + 1) ∈ J := J.pow_mem_of_mem hx _ n.succ_pos
    obtain ⟨z, hz, hzz⟩ := exists_chain H hxJ hn
    let F := addHomOfSqZero hfm hxJ hnn
    obtain ⟨s, e, hsum, he⟩ := not_linearIndependent_iff.mp
      fun h : LinearIndependent ℤ fun i => f (z i) => hM.not_ge h.aleph0_le_rank
    have hsum' : ∑ i ∈ s, (e i : T) * z i = 0 := by
      have h1 : F (∑ i ∈ s, e i • ⟨z i, (hz i).2.2⟩) = F 0 := by
        rw [map_sum, map_zero, ← hsum]
        exact Finset.sum_congr rfl fun i _ => map_zsmul F _ _
      have h2 := hf ?_ J.zero_mem h1
      · simpa using h2
      · exact (Ideal.span_singleton_le_iff_mem J).mpr hxJ (Subtype.prop _)
    -- the term of least index in the relation
    obtain ⟨i₀, hi₀, hei₀⟩ := he
    obtain ⟨j, hj, hmin⟩ := (s.filter (e · ≠ 0)).exists_min_image id ⟨i₀, by simp [hi₀, hei₀]⟩
    rw [Finset.mem_filter] at hj
    obtain ⟨w, hw, hwj⟩ : ∃ w ∈ J, ∑ i ∈ s.erase j, (e i : T) * z i = z j * w := by
      refine Finset.sum_induction _ (fun t => ∃ w ∈ J, t = z j * w) ?_ ⟨0, J.zero_mem, by simp⟩ ?_
      · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, J.add_mem ha hb, (mul_add _ _ _).symm⟩
      · intro i hi
        obtain ⟨hij, his⟩ := Finset.mem_erase.mp hi
        by_cases hei : e i = 0
        · exact ⟨0, J.zero_mem, by simp [hei]⟩
        · have hji : j ≤ i := hmin i (by simp [his, hei])
          obtain ⟨w, hw, hwi⟩ := hzz j i (lt_of_le_of_ne hji hij.symm)
          exact ⟨e i * w, J.mul_mem_left _ hw, by rw [hwi]; ring⟩
    rw [← Finset.add_sum_erase s _ hj.1, hwj] at hsum'
    exact (hz j).2.1 (eq_zero_of_intCast_mul_eq hf hfm hM htf hj.2 (J.neg_mem hw) (hz j).1
      (by linear_combination hsum'))

/-- Let `R ≠ 0` be a commutative radical ring: every `x` has a `y` with `x + y + x * y = 0`. If its
adjoint group, `R` with the operation `x + y + x * y`, embeds in an abelian group of finite
torsion-free rank with finitely many elements of each prime order, then some non-zero element of `R`
annihilates `R`. -/
private theorem exists_ne_zero_forall_mul_eq_zero_of_radical {R M : Type*} [NonUnitalCommRing R]
    [Nontrivial R] [AddCommGroup M] {f : R → M} (hR : ∀ x : R, ∃ y, x + y + x * y = 0)
    (hf : Function.Injective f) (hfm : ∀ x y, f (x + y + x * y) = f x + f y)
    (hM : Module.rank ℤ M < ℵ₀) (hp : ∀ p : ℕ, p.Prime → {m : M | p • m = 0}.Finite) :
    ∃ z : R, z ≠ 0 ∧ ∀ y, z * y = 0 := by
  let J : Ideal (Unitization ℤ R) := RingHom.ker (Unitization.fstHom ℤ R)
  have hJ : ∀ x ∈ J, ∃ v : R, x = v := fun x hx =>
    ⟨x.snd, Unitization.ext (show x.fst = 0 from hx) rfl⟩
  have hinr : ∀ v : R, (v : Unitization ℤ R) ∈ J := fun v => Unitization.fst_inr ℤ v
  obtain ⟨z, hz, hz0, hzJ⟩ : ∃ z ∈ J, z ≠ 0 ∧ ∀ y ∈ J, z * y = 0 := by
    refine exists_ne_zero_forall_mul_eq_zero (f := fun x : Unitization ℤ R => f x.snd) ?_ ?_ ?_ ?_
      hM hp
    · obtain ⟨v, hv⟩ := exists_ne (0 : R)
      exact fun h =>
        hv (Unitization.inr_injective (R := ℤ) ((Submodule.eq_bot_iff _).mp h _ (hinr v)))
    · intro x hx
      obtain ⟨v, rfl⟩ := hJ x hx
      obtain ⟨w, hw⟩ := hR v
      have h := congrArg (Unitization.inr (R := ℤ)) hw
      rw [Unitization.inr_add, Unitization.inr_add, Unitization.inr_mul, Unitization.inr_zero] at h
      exact ⟨⟨1 + v, 1 + w, by linear_combination h, by linear_combination h⟩, rfl⟩
    · intro x hx y hy h
      obtain ⟨v, rfl⟩ := hJ x hx
      obtain ⟨w, rfl⟩ := hJ y hy
      exact congrArg _ (hf h)
    · intro x hx y hy
      obtain ⟨v, rfl⟩ := hJ x hx
      obtain ⟨w, rfl⟩ := hJ y hy
      simpa using hfm v w
  obtain ⟨v, rfl⟩ := hJ z hz
  refine ⟨v, fun h => hz0 (by rw [h, Unitization.inr_zero]), fun y =>
    Unitization.inr_injective (R := ℤ) ?_⟩
  rw [Unitization.inr_mul, hzJ y (hinr y), Unitization.inr_zero]

end Annihilator

/-! ### Injective cocycles with values in an abelian group -/

section Cocycle

variable {A V : Type*} [CommGroup A] [AddCommGroup V] [DistribMulAction A V] {α : V → A}

/-- The commutative ring structure `x * y = α x • y - y` on `V`, when `α` is injective and
satisfies `α (x + α x • y) = α x * α y`. -/
private abbrev ringOfCocycle (hα : Function.Injective α)
    (hmul : ∀ x y : V, α (x + α x • y) = α x * α y) : NonUnitalCommRing V :=
  have hcomm : ∀ x y : V, α x • y - y = α y • x - x := fun x y => by
    have h := hα ((hmul x y).trans ((mul_comm _ _).trans (hmul y x).symm))
    rw [sub_eq_sub_iff_add_eq_add, add_comm, h, add_comm]
  have hleft : ∀ x y z : V, α x • (y + z) - (y + z) = (α x • y - y) + (α x • z - z) :=
    fun x y z => by rw [smul_add]; abel
  { (inferInstance : AddCommGroup V) with
    mul := fun x y => α x • y - y
    left_distrib := hleft
    right_distrib := fun x y z => by
      change α (x + y) • z - z = (α x • z - z) + (α y • z - z)
      rw [hcomm, hleft, hcomm z x, hcomm z y]
    zero_mul := fun x => by
      change α 0 • x - x = 0
      rw [hcomm, smul_zero, sub_zero]
    mul_zero := fun x => by
      change α x • (0 : V) - 0 = 0
      rw [smul_zero, sub_zero]
    mul_assoc := fun x y z => by
      change α (α x • y - y) • z - z = α x • (α y • z - z) - (α y • z - z)
      rw [hcomm, hcomm y z]
      simp only [smul_sub, smul_smul, mul_comm (α z)]
      abel
    mul_comm := hcomm }

/-- Let an abelian group `A` of finite torsion-free rank with finitely many elements of each prime
order act on an abelian group `V ≠ 0`, and let `α : V → A` be injective with
`α (x + α x • y) = α x * α y`. Then `α z` acts trivially for some `z ≠ 0`. -/
private theorem exists_ne_zero_forall_smul_eq [Nontrivial V] (hα : Function.Injective α)
    (hmul : ∀ x y : V, α (x + α x • y) = α x * α y) (hrank : Module.rank ℤ (Additive A) < ℵ₀)
    (htors : ∀ p : ℕ, p.Prime → {a : Additive A | p • a = 0}.Finite) :
    ∃ z : V, z ≠ 0 ∧ ∀ y : V, α z • y = y := by
  let _ : NonUnitalCommRing V := ringOfCocycle hα hmul
  have hm : ∀ x y : V, x + y + x * y = x + α x • y := fun x y => by
    change x + y + (α x • y - y) = _
    abel
  obtain ⟨z, hz, hzV⟩ := exists_ne_zero_forall_mul_eq_zero_of_radical (R := V)
    (f := fun x => Additive.ofMul (α x)) (fun x => ⟨-((α x)⁻¹ • x), by
      rw [hm, smul_neg, smul_inv_smul, add_neg_cancel]⟩) hα
    (fun x y => congrArg Additive.ofMul ((congrArg α (hm x y)).trans (hmul x y))) hrank htors
  exact ⟨z, hz, fun y => sub_eq_zero.mp (hzV y)⟩

end Cocycle

/-! ### Finiteness conditions on abelian minimax groups -/

section Finiteness

/-- An abelian group with the maximal or the minimal condition on subgroups has finitely many
elements of each prime order. -/
private lemma finite_nsmul_eq_zero {Q : Type*} [AddCommGroup Q]
    (hQ : IsNoetherian ℤ Q ∨ IsArtinian ℤ Q) {p : ℕ} (hp : p.Prime) :
    {q : Q | p • q = 0}.Finite := by
  have := Fact.mk hp
  let P := AddSubgroup.torsionBy Q p
  let : Module (ZMod p) P := AddSubgroup.torsionBy.zmodModule
  have hinj : Function.Injective P.subtype.toIntLinearMap := P.subtype_injective
  have hfin : Module.Finite (ZMod p) P := by
    obtain h | h := hQ
    · have := isNoetherian_of_tower (R := ℤ) (S := ZMod p) (isNoetherian_of_injective _ hinj)
      infer_instance
    · have := isArtinian_of_tower ℤ (S := ZMod p) (isArtinian_of_injective _ hinj)
      exact IsSemiprimaryRing.finite_of_isArtinian (ZMod p) (ZMod p) P
  have := Module.finite_of_finite (ZMod p) (M := P)
  refine (Set.toFinite (P : Set Q)).subset fun q hq => ?_
  change (p : ℤ) • q = 0
  rw [natCast_zsmul]
  exact hq

/-- An abelian group with the maximal or the minimal condition on subgroups has finite torsion-free
rank. -/
private lemma rank_lt_aleph0_of_or {Q : Type*} [AddCommGroup Q]
    (hQ : IsNoetherian ℤ Q ∨ IsArtinian ℤ Q) : Module.rank ℤ Q < ℵ₀ := by
  obtain h | h := hQ
  · exact Module.rank_lt_aleph0 ℤ Q
  · have h0 : Module.rank ℤ Q = 0 := by
      rw [rank_eq_zero_iff]
      intro x
      obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd (2 : ℤ)
        (⟨x, Submodule.mem_span_singleton_self x⟩ : Submodule.span ℤ {x})
      obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.mp y.2
      refine ⟨2 ^ n.succ * m - 2 ^ n, ?_, ?_⟩
      · rw [pow_succ, mul_assoc, ← mul_sub_one]
        refine mul_ne_zero (by positivity) ?_
        omega
      · have := congrArg Subtype.val hy
        simp only [Submodule.coe_smul] at this
        rw [sub_smul, mul_smul, hm, this, sub_self]
    rw [h0]
    exact aleph0_pos

/-- Finite torsion-free rank and finiteness of the elements of each prime order pass to extensions
by an abelian group with the maximal or the minimal condition on subgroups. -/
private lemma finiteness_of_extension {N M : Type*} [AddCommGroup N] [AddCommGroup M]
    (g : N →ₗ[ℤ] M) (hg : Function.Injective g)
    (hN : Module.rank ℤ N < ℵ₀ ∧ ∀ p : ℕ, p.Prime → {x : N | p • x = 0}.Finite)
    (hQ : IsNoetherian ℤ (M ⧸ g.range) ∨ IsArtinian ℤ (M ⧸ g.range)) :
    Module.rank ℤ M < ℵ₀ ∧ ∀ p : ℕ, p.Prime → {x : M | p • x = 0}.Finite := by
  refine ⟨?_, fun p hp => ?_⟩
  · rw [← rank_quotient_add_rank_of_isDomain g.range]
    refine add_lt_aleph0 (rank_lt_aleph0_of_or hQ) ?_
    have := (LinearEquiv.ofInjective g hg).lift_rank_eq
    rw [← lift_lt_aleph0, ← this, lift_lt_aleph0]
    exact hN.1
  · refine Set.Finite.of_finite_fibers g.range.mkQ
      ((finite_nsmul_eq_zero hQ hp).subset ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [Set.mem_ofPred_eq, ← map_nsmul, hx, map_zero]
    · rintro _ ⟨x, hx, rfl⟩
      refine ((hN.2 p hp).image fun n => x + g n).subset ?_
      rintro y ⟨hy, hyx⟩
      obtain ⟨n, hn⟩ : y - x ∈ g.range := (Submodule.Quotient.eq _).mp hyx
      refine ⟨n, hg ?_, by simp [hn]⟩
      rw [Set.mem_ofPred_eq] at hx hy
      rw [map_nsmul, hn, smul_sub, hx, hy, sub_self, map_zero]

/-- An abelian minimax subgroup has finite torsion-free rank and finitely many elements of each
prime order. -/
private lemma finiteness_of_isMinimax {G : Type*} [Group G] {A : Subgroup G} [IsMulCommutative A]
    (hA : IsMinimax A) : Module.rank ℤ (Additive A) < ℵ₀ ∧
      ∀ p : ℕ, p.Prime → {x : Additive A | p • x = 0}.Finite := by
  obtain ⟨n, H, h0, rfl, hH⟩ := hA
  -- every term of the series has the two properties
  suffices h : ∀ i ≤ n, ∀ [IsMulCommutative (H i)], Module.rank ℤ (Additive (H i)) < ℵ₀ ∧
      ∀ p : ℕ, p.Prime → {x : Additive (H i) | p • x = 0}.Finite from h n le_rfl
  intro i
  induction i with
  | zero =>
    intro _ _
    have : Subsingleton (Additive (H 0)) := by
      rw [h0]
      exact inferInstanceAs (Subsingleton (⊥ : Subgroup G))
    exact ⟨by rw [rank_subsingleton']; exact aleph0_pos, fun p _ => Set.toFinite _⟩
  | succ i ih =>
    intro hi _
    obtain ⟨hle, -, hcond⟩ := hH i hi
    have : IsMulCommutative (H i) := .of_setLike_mul_comm fun x hx y hy =>
      congrArg Subtype.val (mul_comm (⟨x, hle hx⟩ : H (i + 1)) ⟨y, hle hy⟩)
    let g : Additive (H i) →ₗ[ℤ] Additive (H (i + 1)) :=
      (Subgroup.inclusion hle).toAdditive.toIntLinearMap
    refine finiteness_of_extension g (Subgroup.inclusion_injective hle) (ih (by omega)) ?_
    -- the subgroups of the factor embed in the interval `[H i, H (i + 1)]`
    let Φ : Submodule ℤ (Additive (H (i + 1)) ⧸ g.range) → Subgroup G := fun L =>
      (AddSubgroup.toSubgroup' (L.comap g.range.mkQ).toAddSubgroup).map (H (i + 1)).subtype
    have hΦ : StrictMono Φ := fun L L' h => Subgroup.map_subtype_lt_map_subtype.mpr <|
      (OrderIso.strictMono _) <| Submodule.toAddSubgroup_strictMono <|
        Submodule.comap_strictMono_of_surjective g.range.mkQ_surjective h
    have hΦi : ∀ L, Φ L ∈ Set.Icc (H i) (H (i + 1)) := by
      refine fun L => ⟨fun x hx => ⟨⟨x, hle hx⟩, ?_, rfl⟩, Subgroup.map_subtype_le _⟩
      have h : g.range.mkQ (Additive.ofMul ⟨x, hle hx⟩) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨Additive.ofMul ⟨x, hx⟩, rfl⟩
      exact (congrArg (· ∈ L) h).mpr L.zero_mem
    have hΦ' : StrictMono (Set.codRestrict Φ _ hΦi) := hΦ
    exact hcond.imp (fun h => isNoetherian_iff.mpr (@StrictMono.wellFoundedGT _ _ _ _ _ h hΦ'))
      fun h => @StrictMono.wellFoundedLT _ _ _ _ _ h hΦ'

end Finiteness

/-! ### Normal subgroups in the factors -/

/-- If `G = AB ≠ 1` with `A` and `B` abelian and `A` minimax, then `A` or `B` contains a
non-trivial normal subgroup of `G`. -/
private theorem exists_normal_of_isMinimax {G : Type} [Group G] [Nontrivial G] {A B : Subgroup G}
    (hfac : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) (hAc : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hBc : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x) (hA : IsMinimax A) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ (N ≤ A ∨ N ≤ B) := by
  by_contra hno
  -- no non-trivial element of `A` or of `B` centralizes the derived subgroup
  have hAK : ∀ a ∈ A, (∀ d ∈ commutator G, a * d = d * a) → a = 1 := by
    intro a ha had
    by_contra ha1
    have hfac' : ∀ g : G, ∃ b ∈ B, ∃ a ∈ A, g = b * a := fun g => by
      obtain ⟨a, ha, b, hb, h⟩ := hfac g⁻¹
      exact ⟨b⁻¹, B.inv_mem hb, a⁻¹, A.inv_mem ha, by rw [← mul_inv_rev, ← h, inv_inv]⟩
    obtain ⟨N, hN, hN1, hle⟩ := normal_of_centralizes hBc hAc hfac' ha ha1 had
    exact hno ⟨N, hN, hN1, hle.symm⟩
  have hBK : ∀ b ∈ B, (∀ d ∈ commutator G, b * d = d * b) → b = 1 := fun b hb hbd =>
    by_contra fun hb1 => hno (normal_of_centralizes hAc hBc hfac hb hb1 hbd)
  have hK := ito hAc hBc hfac
  have hKB : ∀ k ∈ commutator G, k ∈ B → k = 1 := fun k hk hkB => hBK k hkB (hK k hk)
  have hAB : ∀ g ∈ A, g ∈ B → g = 1 := by
    refine fun g hgA hgB => hAK g hgA fun d _ => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := hfac d
    rw [← mul_assoc, hAc g hgA a ha, mul_assoc, hBc g hgB b hb, mul_assoc]
  choose a ha b hb hab using hfac
  -- the `A`-component of a product
  have hcomp : ∀ x ∈ A, ∀ y ∈ B, a (x * y) = x := by
    intro x hx y hy
    have h : x⁻¹ * a (x * y) = y * (b (x * y))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hab, inv_mul_cancel_left]
    have h1 := hAB _ (A.mul_mem (A.inv_mem hx) (ha _)) (h ▸ B.mul_mem hy (B.inv_mem (hb _)))
    rw [inv_mul_eq_one] at h1
    exact h1.symm
  have ha1 : ∀ k ∈ commutator G, a k = 1 → k = 1 := fun k hk h =>
    hKB k hk (by rw [hab k, h, one_mul]; exact hb k)
  have : IsMulCommutative A := .of_setLike_mul_comm hAc
  have : IsMulCommutative (commutator G) := .of_setLike_mul_comm hK
  have hKn : (commutator G).Normal := inferInstance
  let _ : DistribMulAction A (Additive (commutator G)) :=
    { smul := fun x k => .ofMul ⟨x * k.toMul * (x : G)⁻¹, hKn.conj_mem _ k.toMul.2 _⟩
      one_smul := fun k => Subtype.ext
        (show (1 : G) * k.toMul * (1 : G)⁻¹ = k.toMul by group)
      mul_smul := fun x y k => Subtype.ext
        (show ((x : G) * y) * _ * ((x : G) * y)⁻¹ = x * (y * _ * (y : G)⁻¹) * (x : G)⁻¹ by group)
      smul_zero := fun x => Subtype.ext (show (x : G) * 1 * (x : G)⁻¹ = 1 by group)
      smul_add := fun x k l => Subtype.ext
        (show (x : G) * (k.toMul * l.toMul) * (x : G)⁻¹ =
          (x * k.toMul * (x : G)⁻¹) * (x * l.toMul * (x : G)⁻¹) by group) }
  have : Nontrivial (Additive (commutator G)) := by
    -- otherwise `G` is abelian
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h1 : ∀ d ∈ commutator G, d = 1 := fun d hd =>
      congrArg (fun k : Additive (commutator G) => (k.toMul : G)) (h.elim (.ofMul ⟨d, hd⟩) 0)
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    refine hg ?_
    rw [hab g, hAK _ (ha g) fun d hd => by simp [h1 d hd],
      hBK _ (hb g) fun d hd => by simp [h1 d hd], one_mul]
  let α : Additive (commutator G) → A := fun k => ⟨a k.toMul, ha _⟩
  obtain ⟨hrank, htors⟩ := finiteness_of_isMinimax hA
  obtain ⟨z, hz, hzK⟩ : ∃ z : Additive (commutator G), z ≠ 0 ∧ ∀ y, α z • y = y := by
    refine exists_ne_zero_forall_smul_eq (fun x y h => ?_) (fun x y => Subtype.ext ?_) hrank htors
    · -- `x⁻¹ * y` lies in `B`
      have h1 : a x.toMul = a y.toMul := congrArg Subtype.val h
      have h2 : (b x.toMul)⁻¹ * b y.toMul = (x.toMul : G)⁻¹ * y.toMul := by
        calc (b x.toMul)⁻¹ * b y.toMul
            = (a x.toMul * b x.toMul)⁻¹ * (a x.toMul * b y.toMul) := by group
          _ = _ := by rw [← hab, h1, ← hab]
      have h3 := hKB _ (mul_mem (inv_mem x.toMul.2) y.toMul.2)
        (h2 ▸ mul_mem (inv_mem (hb _)) (hb _))
      exact Subtype.ext (inv_mul_eq_one.mp h3)
    · have h : ((x + α x • y).toMul : G) = a x.toMul * a y.toMul * (b y.toMul * b x.toMul) := by
        calc (x.toMul : G) * (a x.toMul * y.toMul * (a x.toMul)⁻¹)
            = a x.toMul * y.toMul * (a x.toMul)⁻¹ * x.toMul :=
              hK _ x.toMul.2 _ (hKn.conj_mem _ y.toMul.2 _)
          _ = a x.toMul * y.toMul * (a x.toMul)⁻¹ * (a x.toMul * b x.toMul) := by
              rw [← hab x.toMul]
          _ = a x.toMul * (a y.toMul * b y.toMul) * b x.toMul := by
              rw [← hab y.toMul]; group
          _ = _ := by group
      change a (x + α x • y).toMul = a x.toMul * a y.toMul
      rw [h]
      exact hcomp _ (mul_mem (ha _) (ha _)) _ (mul_mem (hb _) (hb _))
  -- the element `α z` of `A` centralizes the derived subgroup
  have h1 : a z.toMul = 1 := hAK _ (ha _) fun d hd =>
    mul_inv_eq_iff_eq_mul.mp (congrArg (fun k : Additive (commutator G) => (k.toMul : G))
      (hzK (.ofMul ⟨d, hd⟩)))
  exact hz (Subtype.ext (ha1 _ z.toMul.2 h1))

/-- **A factor of a product of two abelian minimax groups contains a non-trivial normal subgroup.**
Let $G$ be a group with more than one element, and let $A$ and $B$ be abelian minimax subgroups of
$G$ such that each $g \in G$ can be written as $ab$ with $a \in A$ and $b \in B$. Then the join of
the normal cores of $A$ and $B$ is not the trivial subgroup: $A$ or $B$ contains a normal subgroup
of $G$ other than the trivial one. Here a subgroup is minimax if finitely many steps lead to it from
the trivial subgroup, each from a subgroup to one in which it is normal and such that the quotient
obeys the ascending or the descending chain condition for subgroups.

This answers part (a) of the Kourovka problem cited below; the result is credited to D. I. Zaitsev.

Sources:
- Kourovka Notebook, 21st issue, Problem 4.57 (N. F. Sesekin), part (a) (not read; unverified).
- D. I. Zaitsev, Products of abelian groups, Algebra and Logic 19 (1980), 94-106,
  https://doi.org/10.1007/BF01669835. -/
public theorem productAbelianMinimaxCoreNontrivial_holds :
    productAbelianMinimaxCoreNontrivial := by
  rintro G _ _ A B ⟨hfac, hAc, hBc, hA, -⟩ hbot
  obtain ⟨N, hN, hN1, hle⟩ := exists_normal_of_isMinimax hfac hAc hBc hA
  refine hN1 (le_bot_iff.mp (hbot ▸ ?_))
  exact hle.elim (fun h => (Subgroup.normal_le_normalCore.mpr h).trans le_sup_left)
    fun h => (Subgroup.normal_le_normalCore.mpr h).trans le_sup_right

end MathlibExt.GroupTheory.ProductAbelianMinimaxKourovka4Problem57Wanted
