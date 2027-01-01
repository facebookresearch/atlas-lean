/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.RealPoints
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Gluing approximations over perfect rings with enough real points

Fix a prime `p`. The structure `IsPointed p D t val h` records a commutative ring `A` with `p = 0`
in which every element has exactly one `p`-th root, a subring `D` closed under `p`-th roots, a unit
`t` of `A` lying in `D` such that every element of `A` lies in `D` after multiplication by some
power of `t`, and a family of homomorphisms `h y` from `A` to fields with real valuations `val y`
which gives exactly the real points of `(A, D, t)`.

The main result is `IsPointed.glue`. Let finitely many elements of `A` be given, and suppose that a
function on the points is approximated, on each of the pieces cut out by comparing the values of
these elements with `1`, by a fraction whose denominator is a unit or one of the given elements
whose value is at least `1` on the piece. Then the function is approximated by one element of `A`,
and each comparison weakens the bound by a factor `4`.
-/

@[expose] public noncomputable section

open NNReal

namespace MathlibExt.AlgebraicGeometry.PerfectoidVDescent

universe u v

/-! ### Closure under `p`-power roots -/

section RootClosure
variable {A : Type u} [CommRing A] {p : ℕ} [hp : Fact p.Prime]

/-- Let `p` be a prime. In a commutative ring in which `p = 0`, the zero ring included,
`(a + b) ^ p ^ k = a ^ p ^ k + b ^ p ^ k` for all `a` and `b` and every natural number `k`. -/
theorem add_pow_prime_pow (hpA : (p : A) = 0) (a b : A) (k : ℕ) :
    (a + b) ^ p ^ k = a ^ p ^ k + b ^ p ^ k := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact Subsingleton.elim _ _
  · have : CharP A p := (CharP.charP_iff_prime_eq_zero hp.out).2 hpA
    exact add_pow_char_pow a b p k

/-- Let `p` be a prime. In a commutative ring in which `p = 0`, the zero ring included,
`(-a) ^ p ^ k = -a ^ p ^ k` for every element `a` and every natural number `k`. -/
theorem neg_pow_prime_pow (hpA : (p : A) = 0) (a : A) (k : ℕ) :
    (-a) ^ p ^ k = -a ^ p ^ k := by
  have h := add_pow_prime_pow hpA a (-a) k
  rw [add_neg_cancel, zero_pow (pow_ne_zero _ hp.out.ne_zero)] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- For a prime `p` and a subring `R` of a commutative ring in which `p = 0`, the subring of the
elements `a` with `a ^ p ^ k ∈ R` for some natural number `k`. -/
def rootClosure (hpA : (p : A) = 0) (R : Subring A) : Subring A where
  carrier := {a | ∃ k : ℕ, a ^ p ^ k ∈ R}
  mul_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [mul_pow, pow_add, pow_mul, mul_comm (p ^ k), pow_mul b]
    exact R.mul_mem (R.pow_mem hk _) (R.pow_mem hl _)
  one_mem' := ⟨0, by simp [R.one_mem]⟩
  add_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [add_pow_prime_pow hpA, pow_add, pow_mul, mul_comm (p ^ k), pow_mul b]
    exact R.add_mem (R.pow_mem hk _) (R.pow_mem hl _)
  zero_mem' := ⟨0, by simp [R.zero_mem]⟩
  neg_mem' := by
    rintro a ⟨k, hk⟩
    exact ⟨k, by rw [neg_pow_prime_pow hpA]; exact R.neg_mem hk⟩

/-- Let `p` be a prime. A subring of a commutative ring in which `p = 0` is contained in its closure
under `p`-power roots. -/
theorem le_rootClosure (hpA : (p : A) = 0) (R : Subring A) : R ≤ rootClosure hpA R :=
  fun a ha ↦ ⟨0, by simpa using ha⟩

private theorem mem_rootClosure_of_pow {hpA : (p : A) = 0} {R : Subring A} {a : A} (k : ℕ)
    (h : a ^ p ^ k ∈ rootClosure hpA R) : a ∈ rootClosure hpA R := by
  obtain ⟨l, hl⟩ := h
  exact ⟨k + l, by rwa [pow_add, pow_mul]⟩

/-- Let `p` be a prime, and let `R` be a subring of a commutative ring in which `p = 0`. If `a ^ p`
lies in the closure of `R` under `p`-power roots, then so does `a`. -/
theorem mem_rootClosure_of_pow_one {hpA : (p : A) = 0} {R : Subring A} {a : A}
    (h : a ^ p ∈ rootClosure hpA R) : a ∈ rootClosure hpA R :=
  mem_rootClosure_of_pow 1 (by simpa using h)

omit hp in
/-- Let `p` be a natural number. If every element of a commutative ring has exactly one `p`-th root,
then every element has exactly one `p ^ k`-th root, for every natural number `k`. -/
theorem bijective_pow_prime_pow (h : Function.Bijective fun a : A ↦ a ^ p) (k : ℕ) :
    Function.Bijective fun a : A ↦ a ^ p ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, pow_one]
    exact Function.bijective_id
  | succ k ih =>
    have : (fun a : A ↦ a ^ p ^ (k + 1)) = (fun a ↦ a ^ p) ∘ fun a ↦ a ^ p ^ k := by
      ext a; simp [pow_succ, pow_mul]
    rw [this]
    exact h.comp ih

/-- Let `p` be a prime and let `A` be a commutative ring with `p = 0` in which every element has
exactly one `p`-th root. Then every element of a localization of `A` away from an element `f` has
exactly one `p`-th root. -/
theorem bijective_pow_of_isLocalization_away (hpA : (p : A) = 0)
    (h : Function.Bijective fun a : A ↦ a ^ p)
    (f : A) (B : Type v) [CommRing B] [Algebra A B] [IsLocalization.Away f B] :
    Function.Bijective fun b : B ↦ b ^ p := by
  have hpB : (p : B) = 0 := by
    rw [← map_natCast (algebraMap A B), hpA, map_zero]
  have hf : IsUnit (algebraMap A B f) := IsLocalization.Away.algebraMap_isUnit f
  constructor
  · intro x y hxy
    have h0 : (x - y) ^ p = 0 := by
      have h1 := add_pow_prime_pow hpB (x - y) y 1
      rw [pow_one, sub_add_cancel] at h1
      have hxy' : x ^ p = y ^ p := hxy
      rw [hxy'] at h1
      exact left_eq_add.1 (by rw [add_comm]; exact h1)
    rw [← sub_eq_zero]
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f (x - y)
    have h2 : algebraMap A B (a ^ p) = 0 := by
      rw [map_pow, ← ha, mul_pow, h0, zero_mul]
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers f)] at h2
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := h2
    have h3 : f ^ m * a = 0 := by
      apply h.1
      change (f ^ m * a) ^ p = 0 ^ p
      obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_prime hp.out).symm⟩
      rw [zero_pow hp.out.ne_zero, mul_pow]
      have : (f ^ m) ^ p * a ^ p = (f ^ m) ^ q * (f ^ m * a ^ p) := by
        rw [← mul_assoc, ← pow_succ, ← hq]
      rw [this]
      simp only at hm
      rw [hm, mul_zero]
    have h4 : (x - y) * algebraMap A B f ^ n * algebraMap A B f ^ m = 0 := by
      rw [ha, ← map_pow, ← map_mul, mul_comm, h3, map_zero]
    rwa [mul_assoc, ← pow_add, (hf.pow _).mul_left_eq_zero] at h4
  · intro b
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f b
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_prime hp.out).symm⟩
    obtain ⟨c, hc⟩ := h.2 (a * f ^ (n * q))
    obtain ⟨g, hg⟩ := hf.exists_right_inv
    refine ⟨algebraMap A B c * g ^ n, ?_⟩
    change (algebraMap A B c * g ^ n) ^ p = b
    have hc' : c ^ p = a * f ^ (n * q) := hc
    rw [mul_pow, ← map_pow, hc', map_mul, ← ha, map_pow, ← pow_mul]
    have h5 : algebraMap A B f ^ n * algebraMap A B f ^ (n * q) * g ^ (n * p) = 1 := by
      rw [← pow_add, hq, mul_add, mul_one, add_comm (n * q), ← mul_pow, hg, one_pow]
    rw [mul_assoc, mul_assoc, ← mul_assoc _ _ (g ^ (n * p)), h5, mul_one]

end RootClosure

/-! ### Rings with enough real points -/

/-- `IsPointed p D t val h` means the following. In the commutative ring `A` we have `p = 0`, and
every element has exactly one `p`-th root. The subring `D` contains `t`, and contains `a` whenever
it contains `a ^ p`. The element `t` is a unit of `A`, and every element of `A` lies in `D` after
multiplication by some power of `t`. The real points of `(A, D, t)` are exactly the valuations
`a ↦ val y (h y a)` given by the ring homomorphisms `h y` from `A` to the fields `L y` with real
valuations `val y`. -/
structure IsPointed (p : ℕ) {A : Type u} [CommRing A] (D : Subring A) (t : A) {Y : Type v}
    {L : Y → Type u} [∀ y, Field (L y)] (val : ∀ y, Valuation (L y) ℝ≥0)
    (h : ∀ y, A →+* L y) : Prop where
  char : (p : A) = 0
  perfect : Function.Bijective fun a : A ↦ a ^ p
  root : ∀ a, a ^ p ∈ D → a ∈ D
  t_mem : t ∈ D
  t_unit : IsUnit t
  bounded : ∀ a, ∃ m : ℕ, t ^ m * a ∈ D
  le_one : ∀ y, ∀ d ∈ D, val y (h y d) ≤ 1
  val_t : ∀ y, val y (h y t) = 1 / 2
  enough : ∀ w ∈ realPoints D t, ∃ y, ∀ a, w a = val y (h y a)

section Localize
variable {p : ℕ} [hp : Fact p.Prime] {A : Type u} [CommRing A] {D : Subring A} {t : A} {Y : Type v}
  {L : Y → Type u} [∀ y, Field (L y)] {val : ∀ y, Valuation (L y) ℝ≥0} {h : ∀ y, A →+* L y}

/-- For a prime `p`, a commutative ring in which `p = 0`, a subring `D` and an element `f`, the
closure under `p`-power roots of the subring generated by `D` and `f`. -/
def adjoinRoots (hpA : (p : A) = 0) (D : Subring A) (f : A) : Subring A :=
  rootClosure hpA (Algebra.adjoin D {f}).toSubring

/-- Let `p` be a prime, let `D` be a subring of a commutative ring in which `p = 0`, and let `f` be
an element of the ring. Then `D` is contained in `adjoinRoots _ D f`. -/
theorem le_adjoinRoots (hpA : (p : A) = 0) (D : Subring A) (f : A) : D ≤ adjoinRoots hpA D f :=
  fun d hd ↦ le_rootClosure hpA _ ((Algebra.adjoin D {f}).algebraMap_mem ⟨d, hd⟩)

/-- Let `p` be a prime, let `D` be a subring of a commutative ring in which `p = 0`, and let `f` be
an element of the ring. Then `f` lies in `adjoinRoots _ D f`. -/
theorem self_mem_adjoinRoots (hpA : (p : A) = 0) (D : Subring A) (f : A) :
    f ∈ adjoinRoots hpA D f :=
  le_rootClosure hpA _ (Algebra.self_mem_adjoin_singleton D f)

/-- Let `p` be a prime, let `D` and `R` be subrings of a commutative ring in which `p = 0`, and let
`f ∈ R`. If `R` contains `D`, and contains `a` whenever it contains `a ^ p`, then `R` contains
`adjoinRoots _ D f`. -/
theorem adjoinRoots_le {hpA : (p : A) = 0} {D : Subring A} {f : A} {R : Subring A}
    (hR : ∀ a, a ^ p ∈ R → a ∈ R) (hD : D ≤ R) (hf : f ∈ R) : adjoinRoots hpA D f ≤ R := by
  have hR' : ∀ (k : ℕ) (a : A), a ^ p ^ k ∈ R → a ∈ R := by
    intro k
    induction k with
    | zero => intro a ha; simpa using ha
    | succ k ih =>
      intro a ha
      rw [pow_succ, pow_mul] at ha
      exact ih a (hR _ ha)
  rintro a ⟨k, hk⟩
  refine hR' k a ?_
  have hk' : a ^ p ^ k ∈ Algebra.adjoin D {f} := hk
  generalize a ^ p ^ k = b at hk'
  induction hk' using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact hf
  | algebraMap r => exact hD r.2
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | mul x y _ _ hx hy => exact R.mul_mem hx hy

private theorem mem_integer_of_pow_mem {A : Type*} [CommRing A] (v : Valuation A ℝ≥0) (a : A)
    (h : a ^ p ∈ v.integer) : a ∈ v.integer := by
  rw [Valuation.mem_integer_iff] at h ⊢
  rw [map_pow] at h
  by_contra hlt
  exact absurd h (not_le.2 (one_lt_pow₀ (not_le.1 hlt) hp.out.ne_zero))

/-- Let `p` be a prime. If `IsPointed p D t val h` holds and `f : A`, then it also holds for the
closure under `p`-power roots of the subring generated by `D` and `f`, the same `t`, and the points
`y` with `val y (h y f) ≤ 1`. -/
theorem IsPointed.le_one_locus (H : IsPointed p D t val h) (f : A) :
    IsPointed p (adjoinRoots H.char D f) t (fun y : {y // val y (h y f) ≤ 1} ↦ val y)
      (fun y ↦ h y) where
  char := H.char
  perfect := H.perfect
  root _ := mem_rootClosure_of_pow_one
  t_mem := le_adjoinRoots _ _ _ H.t_mem
  t_unit := H.t_unit
  bounded a := (H.bounded a).imp fun _ hm ↦ le_adjoinRoots _ _ _ hm
  le_one y d hd :=
    (adjoinRoots_le (R := ((val y).comap (h y)).integer) (mem_integer_of_pow_mem _)
      (fun d hd ↦ H.le_one y d hd) y.2 : _ ≤ _) hd
  val_t y := H.val_t y
  enough w hw := by
    obtain ⟨y, hy⟩ := H.enough w ⟨fun d hd ↦ hw.1 d (le_adjoinRoots _ _ _ hd), hw.2⟩
    exact ⟨⟨y, by rw [← hy]; exact hw.1 f (self_mem_adjoinRoots _ _ _)⟩, hy⟩

variable {B : Type u} [CommRing B] [Algebra A B]

omit hp in
/-- If the natural number `p` is zero in a commutative ring `A`, then it is zero in every
commutative `A`-algebra `B`. -/
theorem algebraMap_natCast_eq_zero (B : Type u) [CommRing B] [Algebra A B] (hpA : (p : A) = 0) :
    (p : B) = 0 := by
  rw [← map_natCast (algebraMap A B), hpA, map_zero]

/-- Let `v` be a valuation with nonnegative real values on a field. An element `x` with `1 ≤ v x` is
a unit. -/
theorem isUnit_of_one_le {K : Type*} [Field K] {v : Valuation K ℝ≥0} {x : K} (hx : 1 ≤ v x) :
    IsUnit x := by
  refine isUnit_iff_ne_zero.2 fun h ↦ ?_
  rw [h, map_zero] at hx
  exact absurd hx (not_le.2 one_pos)

private theorem lift_mul_lift_invSelf {K : Type*} [CommRing K] (f : A) [IsLocalization.Away f B]
    {g : A →+* K} (hg : IsUnit (g f)) :
    g f * IsLocalization.Away.lift (S := B) f hg (IsLocalization.Away.invSelf f) = 1 := by
  rw [← IsLocalization.Away.lift_eq (S := B) f hg f, ← map_mul,
    IsLocalization.Away.mul_invSelf, map_one]

variable (B) in
/-- For a prime `p`, a commutative ring `A` in which `p = 0`, a subring `D` of `A` and a
localization `B` of `A` away from `f`, the closure under `p`-power roots of the subring of `B`
generated by the image of `D` and the inverse of `f`. -/
def invLocusRing (hpA : (p : A) = 0) (D : Subring A) (f : A) [IsLocalization.Away f B] :
    Subring B :=
  adjoinRoots (algebraMap_natCast_eq_zero B hpA) (D.map (algebraMap A B))
    (IsLocalization.Away.invSelf f)

/-- Let `p` be a prime. If `IsPointed p D t val h` holds, `f : A`, and `B` is a localization of `A`
away from `f`, then it also holds for the ring `B`, its subring `invLocusRing B _ D f`, the image of
`t`, and the extensions to `B` of the homomorphisms `h y` at the points `y` with
`1 ≤ val y (h y f)`. -/
theorem IsPointed.one_le_locus (H : IsPointed p D t val h) (f : A) [IsLocalization.Away f B] :
    IsPointed p (invLocusRing B H.char D f) (algebraMap A B t)
      (fun y : {y // 1 ≤ val y (h y f)} ↦ val y)
      (fun y ↦ IsLocalization.Away.lift f (isUnit_of_one_le y.2)) where
  char := algebraMap_natCast_eq_zero B H.char
  perfect := bijective_pow_of_isLocalization_away H.char H.perfect f B
  root _ ha := mem_rootClosure_of_pow_one (hpA := algebraMap_natCast_eq_zero B H.char) ha
  t_mem := le_adjoinRoots _ _ _ ⟨t, H.t_mem, rfl⟩
  t_unit := H.t_unit.map _
  bounded b := by
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f b
    obtain ⟨m, hm⟩ := H.bounded a
    refine ⟨m, ?_⟩
    have h1 : algebraMap A B t ^ m * b =
        algebraMap A B (t ^ m * a) * IsLocalization.Away.invSelf f ^ n := by
      rw [map_mul, map_pow, ← ha, mul_assoc, mul_assoc, ← mul_pow,
        IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    rw [h1]
    exact Subring.mul_mem _ (le_adjoinRoots _ _ _ ⟨_, hm, rfl⟩)
      (Subring.pow_mem _ (self_mem_adjoinRoots _ _ _) _)
  le_one y d hd := by
    refine (adjoinRoots_le (R := ((val y).comap
      (IsLocalization.Away.lift f (isUnit_of_one_le y.2))).integer) (mem_integer_of_pow_mem _)
      ?_ ?_ : _ ≤ _) hd
    · rintro _ ⟨d, hd, rfl⟩
      rw [Valuation.mem_integer_iff, Valuation.comap_apply, IsLocalization.Away.lift_eq]
      exact H.le_one y d hd
    · rw [Valuation.mem_integer_iff, Valuation.comap_apply]
      have h1 := lift_mul_lift_invSelf (B := B) f (isUnit_of_one_le y.2)
      have h2 := congrArg (val y) h1
      rw [map_mul, map_one] at h2
      by_contra h3
      rw [not_le] at h3
      exact absurd h2 (one_lt_mul_of_le_of_lt y.2 h3).ne'
  val_t y := by
    rw [IsLocalization.Away.lift_eq]
    exact H.val_t y
  enough w hw := by
    obtain ⟨y, hy⟩ := H.enough (w.comap (algebraMap A B))
      ⟨fun d hd ↦ hw.1 _ (le_adjoinRoots _ _ _ ⟨d, hd, rfl⟩), hw.2⟩
    have h1 : w (algebraMap A B f) * w (IsLocalization.Away.invSelf f) = 1 := by
      rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    have h2 : w (IsLocalization.Away.invSelf f) ≤ 1 := hw.1 _ (self_mem_adjoinRoots _ _ _)
    have h3 : 1 ≤ val y (h y f) := by
      rw [← hy, Valuation.comap_apply, ← h1]
      exact mul_le_of_le_one_right' h2
    refine ⟨⟨y, h3⟩, fun b ↦ ?_⟩
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f b
    have h4 : w (algebraMap A B f) ^ n ≠ 0 := by
      refine pow_ne_zero _ fun h ↦ ?_
      rw [h, zero_mul] at h1
      exact zero_ne_one h1
    refine mul_right_cancel₀ h4 ?_
    rw [← map_pow, ← map_mul, ha]
    have h5 := hy a
    have h6 := hy f
    rw [Valuation.comap_apply] at h5 h6
    rw [map_pow, h5, h6, ← map_pow, ← map_mul, ← IsLocalization.Away.lift_eq (S := B) f
      (isUnit_of_one_le h3) a, ← ha, map_mul, map_pow, IsLocalization.Away.lift_eq]

end Localize

/-! ### Splitting on the overlap -/

section Split
variable {p : ℕ} [hp : Fact p.Prime] {A : Type u} [CommRing A] {D : Subring A}
  {B : Type u} [CommRing B] [Algebra A B]

private theorem exists_eq_add_mul_of_mem_adjoin {E : Subring B} {g b : B}
    (hb : b ∈ Algebra.adjoin E {g}) :
    ∃ c ∈ E, ∃ b' ∈ Algebra.adjoin E {g}, b = c + g * b' := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    exact ⟨0, E.zero_mem, 1, one_mem _, by ring⟩
  | algebraMap r => exact ⟨r, r.2, 0, zero_mem _, by rw [mul_zero, add_zero]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, b, hb, rfl⟩ := hx
    obtain ⟨c', hc', b', hb', rfl⟩ := hy
    exact ⟨c + c', E.add_mem hc hc', b + b', add_mem hb hb', by ring⟩
  | mul x y hx' hy' hx hy =>
    obtain ⟨c, hc, b, hb, rfl⟩ := hx
    obtain ⟨c', hc', b', hb', rfl⟩ := hy
    refine ⟨c * c', E.mul_mem hc hc', c * b' + b * (c' + g * b'), ?_, by ring⟩
    exact add_mem (mul_mem ((Algebra.adjoin E {g}).algebraMap_mem ⟨c, hc⟩) hb')
      (mul_mem hb hy')

/-- Sums of a polynomial in `f` and a polynomial in `f⁻¹`. -/
private def IsLaurentSum (D : Subring A) (f : A) [IsLocalization.Away f B] (x : B) : Prop :=
  ∃ a ∈ Algebra.adjoin D {f},
    ∃ b ∈ Algebra.adjoin (D.map (algebraMap A B)) {IsLocalization.Away.invSelf f},
      x = algebraMap A B a + b

variable {f : A} [IsLocalization.Away f B]

private theorem IsLaurentSum.add {x y : B} (hx : IsLaurentSum D f x) (hy : IsLaurentSum D f y) :
    IsLaurentSum D f (x + y) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨a', ha', b', hb', rfl⟩ := hy
  exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by rw [map_add]; ring⟩

private theorem IsLaurentSum.mul_left {a : A} (ha : a ∈ Algebra.adjoin D {f}) {x : B}
    (hx : IsLaurentSum D f x) : IsLaurentSum D f (algebraMap A B a * x) := by
  induction ha using Algebra.adjoin_induction generalizing x with
  | mem a ha =>
    rw [Set.mem_singleton_iff.1 ha]
    obtain ⟨a', ha', b', hb', rfl⟩ := hx
    obtain ⟨_, ⟨c, hc, rfl⟩, b'', hb'', rfl⟩ := exists_eq_add_mul_of_mem_adjoin hb'
    refine ⟨f * a' + f * c, add_mem (mul_mem (Algebra.self_mem_adjoin_singleton D f) ha')
      (mul_mem (Algebra.self_mem_adjoin_singleton D f)
        ((Algebra.adjoin D {f}).algebraMap_mem ⟨c, hc⟩)), b'', hb'', ?_⟩
    have h1 := IsLocalization.Away.mul_invSelf (S := B) f
    rw [map_add, map_mul, map_mul]
    linear_combination b'' * h1
  | algebraMap r =>
    obtain ⟨a', ha', b', hb', rfl⟩ := hx
    refine ⟨r * a', mul_mem ((Algebra.adjoin D {f}).algebraMap_mem r) ha',
      algebraMap A B r * b', mul_mem ((Algebra.adjoin (D.map (algebraMap A B))
        {IsLocalization.Away.invSelf f}).algebraMap_mem ⟨_, r, r.2, rfl⟩) hb', ?_⟩
    rw [map_mul, mul_add]
    rfl
  | add a b _ _ ha hb =>
    rw [map_add, add_mul]
    exact (ha hx).add (hb hx)
  | mul a b _ _ ha hb =>
    rw [map_mul, mul_assoc]
    exact ha (hb hx)

private theorem IsLaurentSum.mul {x y : B} (hx : IsLaurentSum D f x) (hy : IsLaurentSum D f y) :
    IsLaurentSum D f (x * y) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨a', ha', b', hb', rfl⟩ := hy
  have h1 : IsLaurentSum D f (algebraMap A B a * (algebraMap A B a' + b')) :=
    IsLaurentSum.mul_left ha ⟨a', ha', b', hb', rfl⟩
  have h2 : IsLaurentSum D f (algebraMap A B a' * b) :=
    IsLaurentSum.mul_left ha' ⟨0, zero_mem _, b, hb, by rw [map_zero, zero_add]⟩
  have h3 : IsLaurentSum D f (b * b') :=
    ⟨0, zero_mem _, b * b', mul_mem hb hb', by rw [map_zero, zero_add]⟩
  have : (algebraMap A B a + b) * (algebraMap A B a' + b') =
      algebraMap A B a * (algebraMap A B a' + b') + algebraMap A B a' * b + b * b' := by ring
  rw [this]
  exact (h1.add h2).add h3

variable (B) in
/-- The subring of sums of a polynomial in `f` and a polynomial in `f⁻¹`. -/
private def laurentSubring (D : Subring A) (f : A) [IsLocalization.Away f B] : Subring B where
  carrier := {x | IsLaurentSum D f x}
  mul_mem' := IsLaurentSum.mul
  one_mem' := ⟨1, one_mem _, 0, zero_mem _, by rw [map_one, add_zero]⟩
  add_mem' := IsLaurentSum.add
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by rw [map_zero, add_zero]⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, neg_mem ha, -b, neg_mem hb, by rw [map_neg]; ring⟩

/-- Let `p` be a prime and let `A` be a commutative ring with `p = 0` in which every element has
exactly one `p`-th root. Let `D` be a subring of `A`, let `f : A`, and let `B` be a localization of
`A` away from `f`. Every element of the closure under `p`-power roots of the subring of `B`
generated by `invLocusRing B _ D f` and the image of `f` is the sum of the image of an element of
`adjoinRoots _ D f` and an element of `invLocusRing B _ D f`. -/
theorem exists_split (hpA : (p : A) = 0) (hperf : Function.Bijective fun a : A ↦ a ^ p) {x : B}
    (hx : x ∈ adjoinRoots (algebraMap_natCast_eq_zero B hpA) (invLocusRing B hpA D f)
      (algebraMap A B f)) :
    ∃ a ∈ adjoinRoots hpA D f, ∃ b ∈ invLocusRing B hpA D f, x = algebraMap A B a + b := by
  have hpB := algebraMap_natCast_eq_zero B hpA
  have hx' : x ∈ rootClosure hpB (laurentSubring B D f) := by
    refine adjoinRoots_le (R := rootClosure hpB (laurentSubring B D f))
      (fun a ha ↦ mem_rootClosure_of_pow_one ha) ?_ ?_ hx
    · rintro b ⟨k, hk⟩
      exact ⟨k, 0, zero_mem _, _, hk, by rw [map_zero, zero_add]⟩
    · exact le_rootClosure hpB _
        ⟨f, Algebra.self_mem_adjoin_singleton D f, 0, zero_mem _, by rw [add_zero]⟩
  obtain ⟨k, a, ha, b, hb, hab⟩ := hx'
  obtain ⟨a', ha'⟩ := (bijective_pow_prime_pow hperf k).2 a
  have hperfB := bijective_pow_prime_pow (bijective_pow_of_isLocalization_away hpA hperf f B) k
  obtain ⟨b', hb'⟩ := hperfB.2 b
  simp only at ha' hb'
  refine ⟨a', ⟨k, by rw [ha']; exact ha⟩, b', ⟨k, by rw [hb']; exact hb⟩, hperfB.1 ?_⟩
  simp only
  rw [hab, add_pow_prime_pow hpB, ← map_pow, ha', hb']

end Split

/-! ### Gluing approximations -/

section Glue
variable {p : ℕ} [hp : Fact p.Prime]

private theorem map_units_zpow {A : Type*} [CommRing A] {K : Type*} [Field K] (φ : A →+* K) (τ : Aˣ)
    (n : ℤ) : φ ((τ ^ n : Aˣ) : A) = φ τ ^ n := by
  have h1 : ((Units.map (φ : A →* K) (τ ^ n) : Kˣ) : K) = φ ((τ ^ n : Aˣ) : A) := rfl
  rw [← h1, map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

omit hp in
/-- Assume `IsPointed p D t val h`, and let `τ` be the unit of `A` with underlying element `t`. Then
`val y (h y (τ ^ n)) = (1 / 2) ^ n` for every integer `n` and every point `y`. -/
theorem IsPointed.val_zpow {A : Type u} [CommRing A] {D : Subring A} {t : A} {Y : Type v}
    {L : Y → Type u} [∀ y, Field (L y)] {val : ∀ y, Valuation (L y) ℝ≥0} {h : ∀ y, A →+* L y}
    (H : IsPointed p D t val h) {τ : Aˣ} (hτ : (τ : A) = t) (n : ℤ) (y : Y) :
    val y (h y ((τ ^ n : Aˣ) : A)) = (1 / 2) ^ n := by
  rw [map_units_zpow, map_zpow₀, hτ, H.val_t]

/-- If `m ≤ n` are integers, then `(1 / 2) ^ n ≤ (1 / 2) ^ m` in the nonnegative real numbers. -/
theorem half_zpow_le {m n : ℤ} (h : m ≤ n) : (1 / 2 : ℝ≥0) ^ n ≤ (1 / 2) ^ m :=
  zpow_le_zpow_right_of_le_one₀ (by norm_num) (by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num) h

/-- Let `p` be a prime and `N` an integer. Assume `IsPointed p D t val h`, let `f : A`, let `B` be a
localization of `A` away from `f`, and let `c y : L y` for every point `y`. Suppose that `u₁ : A`
satisfies `val y (c y - h y u₁) ≤ (1 / 2) ^ N` at every point `y` with `val y (h y f) ≤ 1`, and that
`u₂ : B` satisfies the same inequality, with the extension of `h y` to `B` in place of `h y`, at
every point `y` with `1 ≤ val y (h y f)`. Then some `u : A` satisfies
`val y (c y - h y u) ≤ (1 / 2) ^ (N - 2)` at every point `y`. -/
theorem IsPointed.glue_step {A : Type u} [CommRing A] {D : Subring A} {t : A} {Y : Type v}
    {L : Y → Type u} [∀ y, Field (L y)] {val : ∀ y, Valuation (L y) ℝ≥0} {h : ∀ y, A →+* L y}
    (H : IsPointed p D t val h) (f : A) {B : Type u} [CommRing B] [Algebra A B]
    [IsLocalization.Away f B] (c : ∀ y, L y) (N : ℤ)
    (u₁ : A) (hu₁ : ∀ y, val y (h y f) ≤ 1 → val y (c y - h y u₁) ≤ (1 / 2) ^ N)
    (u₂ : B) (hu₂ : ∀ y (hy : 1 ≤ val y (h y f)),
      val y (c y - IsLocalization.Away.lift f (isUnit_of_one_le hy) u₂) ≤ (1 / 2) ^ N) :
    ∃ u : A, ∀ y, val y (c y - h y u) ≤ (1 / 2) ^ (N - 2) := by
  obtain ⟨τ, hτ⟩ := H.t_unit
  have H2 := H.one_le_locus (B := B) f
  have H12 := H2.le_one_locus (algebraMap A B f)
  have hhalf : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hx : ∀ w ∈ realPoints (adjoinRoots H2.char (invLocusRing B H.char D f) (algebraMap A B f))
      (algebraMap A B t),
      w (algebraMap A B ((τ ^ (-N) : Aˣ) : A) * (algebraMap A B u₁ - u₂)) ≤ 1 := by
    intro w hw
    obtain ⟨⟨⟨y, hy1⟩, hy2⟩, hy⟩ := H12.enough w hw
    simp only [IsLocalization.Away.lift_eq] at hy2
    rw [hy, map_mul, map_mul, IsLocalization.Away.lift_eq, H.val_zpow hτ, map_sub,
      IsLocalization.Away.lift_eq]
    have h1 : val y (h y u₁ - IsLocalization.Away.lift f (isUnit_of_one_le hy1) u₂) ≤
        (1 / 2) ^ N := by
      have h2 := (val y).map_sub (c y - IsLocalization.Away.lift f (isUnit_of_one_le hy1) u₂)
        (c y - h y u₁)
      rw [sub_sub_sub_cancel_left] at h2
      exact h2.trans (max_le (hu₂ y hy1) (hu₁ y hy2))
    calc (1 / 2 : ℝ≥0) ^ (-N) * _ ≤ (1 / 2) ^ (-N) * (1 / 2) ^ N := mul_le_mul_right h1 _
      _ = 1 := by rw [← zpow_add₀ hhalf.ne', neg_add_cancel, zpow_zero]
  have hmem := sq_mul_mem_of_realPoints hp.out.one_lt H12.root H12.t_mem H12.t_unit H12.bounded hx
  obtain ⟨a, ha, b, hb, hab⟩ := exists_split H.char H.perfect hmem
  have h1 : algebraMap A B u₁ - u₂ = algebraMap A B ((τ ^ (N - 2) : Aˣ) : A) *
      (algebraMap A B a + b) := by
    rw [← hab, ← hτ, ← map_pow, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    have : ((τ ^ (N - 2) : Aˣ) : A) * (τ : A) ^ 2 * ((τ ^ (-N) : Aˣ) : A) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← zpow_natCast,
        ← zpow_add, ← zpow_add]
      simp
    rw [this, map_one, one_mul]
  refine ⟨u₁ - ((τ ^ (N - 2) : Aˣ) : A) * a, fun y ↦ ?_⟩
  have hN : (1 / 2 : ℝ≥0) ^ N ≤ (1 / 2) ^ (N - 2) := half_zpow_le (by omega)
  rcases le_total (val y (h y f)) 1 with hy | hy
  · have h2 : c y - h y (u₁ - ((τ ^ (N - 2) : Aˣ) : A) * a) =
        (c y - h y u₁) + h y ((τ ^ (N - 2) : Aˣ) : A) * h y a := by
      rw [map_sub, map_mul]; ring
    rw [h2]
    refine ((val y).map_add _ _).trans (max_le ((hu₁ y hy).trans hN) ?_)
    rw [map_mul, H.val_zpow hτ]
    exact mul_le_of_le_one_right' ((H.le_one_locus f).le_one ⟨y, hy⟩ a ha)
  · have h2 : c y - h y (u₁ - ((τ ^ (N - 2) : Aˣ) : A) * a) =
        (c y - IsLocalization.Away.lift f (isUnit_of_one_le hy) u₂) -
          h y ((τ ^ (N - 2) : Aˣ) : A) * IsLocalization.Away.lift f (isUnit_of_one_le hy) b := by
      have h3 : algebraMap A B (u₁ - ((τ ^ (N - 2) : Aˣ) : A) * a) =
          u₂ + algebraMap A B ((τ ^ (N - 2) : Aˣ) : A) * b := by
        rw [map_sub, map_mul]
        linear_combination h1
      rw [← IsLocalization.Away.lift_eq (S := B) f (isUnit_of_one_le hy)
        (u₁ - ((τ ^ (N - 2) : Aˣ) : A) * a), h3, map_add, map_mul, IsLocalization.Away.lift_eq]
      ring
    rw [h2]
    refine ((val y).map_sub _ _).trans (max_le ((hu₂ y hy).trans hN) ?_)
    rw [map_mul, H.val_zpow hτ]
    exact mul_le_of_le_one_right' (H2.le_one ⟨y, hy⟩ b hb)

/-- Let `p` be a prime, `n` a natural number and `N` an integer. Assume `IsPointed p D t val h`, let
`ℓ i`, for `i : Fin n`, be elements of `A`, and let `c y : L y` for every point `y`. Suppose that
for every `σ : Fin n → Bool` there are `a s : A`, where `s` is a unit or `s = ℓ i` for some `i` with
`σ i = true`, such that `val y (h y s * c y - h y a) ≤ (1 / 2) ^ N * val y (h y s)` at every point
`y` which satisfies `1 ≤ val y (h y (ℓ i))` whenever `σ i = true` and `val y (h y (ℓ i)) ≤ 1`
whenever `σ i = false`. Then some `u : A` satisfies `val y (c y - h y u) ≤ (1 / 2) ^ (N - 2 * n)` at
every point. -/
theorem IsPointed.glue (n : ℕ) : ∀ {A : Type u} [CommRing A] {D : Subring A} {t : A} {Y : Type v}
    {L : Y → Type u} [∀ y, Field (L y)] {val : ∀ y, Valuation (L y) ℝ≥0} {h : ∀ y, A →+* L y}
    (_ : IsPointed p D t val h) (ℓ : Fin n → A) (c : ∀ y, L y) (N : ℤ)
    (_ : ∀ σ : Fin n → Bool, ∃ a s : A, (IsUnit s ∨ ∃ i, ℓ i = s ∧ σ i = true) ∧
      ∀ y, (∀ i, if σ i then 1 ≤ val y (h y (ℓ i)) else val y (h y (ℓ i)) ≤ 1) →
        val y (h y s * c y - h y a) ≤ (1 / 2) ^ N * val y (h y s)),
    ∃ u : A, ∀ y, val y (c y - h y u) ≤ (1 / 2) ^ (N - 2 * n) := by
  induction n with
  | zero =>
    intro A _ D t Y L _ val h H ℓ c N hloc
    obtain ⟨a, s, hs, hy⟩ := hloc Fin.elim0
    have hs' : IsUnit s := hs.resolve_right fun ⟨i, _⟩ ↦ i.elim0
    obtain ⟨s, rfl⟩ := hs'
    refine ⟨a * ((s⁻¹ : Aˣ) : A), fun y ↦ ?_⟩
    have h1 := hy y fun i ↦ i.elim0
    have h2 : h y (s : A) * (c y - h y (a * ((s⁻¹ : Aˣ) : A))) = h y s * c y - h y a := by
      rw [mul_sub, ← map_mul]
      congr 2
      rw [mul_left_comm, Units.mul_inv, mul_one]
    have h3 : 0 < val y (h y (s : A)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (s.isUnit.map (h y)).ne_zero)
    rw [← h2, map_mul, mul_comm] at h1
    simpa using le_of_mul_le_mul_right h1 h3
  | succ n ih =>
    intro A _ D t Y L _ val h H ℓ c N hloc
    obtain ⟨u₁, hu₁⟩ := ih (H.le_one_locus (ℓ 0)) (fun i ↦ ℓ i.succ) (fun y ↦ c y) N (by
      intro σ
      obtain ⟨a, s, hs, hy⟩ := hloc (Fin.cons false σ)
      refine ⟨a, s, hs.imp_right ?_, fun y hy' ↦ hy y ?_⟩
      · rintro ⟨i, hi, hi'⟩
        induction i using Fin.cases with
        | zero => simp at hi'
        | succ i => exact ⟨i, hi, by simpa using hi'⟩
      · intro i
        induction i using Fin.cases with
        | zero => simpa using y.2
        | succ i => simpa using hy' i)
    obtain ⟨u₂, hu₂⟩ := ih (H.one_le_locus (B := Localization.Away (ℓ 0)) (ℓ 0))
      (fun i ↦ algebraMap A _ (ℓ i.succ)) (fun y ↦ c y) N (by
      intro σ
      obtain ⟨a, s, hs, hy⟩ := hloc (Fin.cons true σ)
      refine ⟨algebraMap A _ a, algebraMap A _ s, ?_, fun y hy' ↦ ?_⟩
      · rcases hs with hs | ⟨i, hi, hi'⟩
        · exact Or.inl (hs.map _)
        · induction i using Fin.cases with
          | zero =>
            rw [← hi]
            exact Or.inl (IsLocalization.Away.algebraMap_isUnit _)
          | succ i => exact Or.inr ⟨i, by rw [hi], by simpa using hi'⟩
      · simp only [IsLocalization.Away.lift_eq] at hy' ⊢
        refine hy y fun i ↦ ?_
        induction i using Fin.cases with
        | zero => simpa using y.2
        | succ i => simpa using hy' i)
    obtain ⟨u, hu⟩ := H.glue_step (ℓ 0) c (N - 2 * n) u₁ (fun y hy ↦ hu₁ ⟨y, hy⟩) u₂
      (fun y hy ↦ hu₂ ⟨y, hy⟩)
    refine ⟨u, fun y ↦ (hu y).trans (le_of_eq ?_)⟩
    congr 1
    push_cast
    ring

end Glue

end MathlibExt.AlgebraicGeometry.PerfectoidVDescent
