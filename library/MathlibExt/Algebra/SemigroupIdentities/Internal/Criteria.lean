/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.LeftGatherEnd
public import MathlibExt.Algebra.SemigroupIdentities.Internal.Permutative
public import MathlibExt.Algebra.SemigroupIdentities.Internal.Search

/-!
# Criteria for multiplication tables

Boolean versions, for multiplication tables, of the hypotheses of the theorems on permutative
semigroups and on semigroups with one of the laws `x y x = x x y` and `x y x b = x x y b`, with
their proofs of soundness.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S : Type} [Semigroup S]

/-! ### Tables with a unit -/

-- The multiplication given by the table `f`, with `0` as a unit.
def mm (f : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  bif Nat.beq a 0 then b else bif Nat.beq b 0 then a else f a b

-- The power of `x` with exponent `k` for the multiplication given by `f`, with `0` as a unit.
def pw (f : ℕ → ℕ → ℕ) (x k : ℕ) : ℕ := Nat.rec 0 (fun _ r => mm f r x) k

-- The element of `WithOne S` with the number `i`, where `0` is the number of the unit.
def num (e : ℕ → S) (i : ℕ) : WithOne S := if i = 0 then 1 else e i

omit [Semigroup S] in
private theorem num_zero (e : ℕ → S) : num e 0 = 1 := rfl

omit [Semigroup S] in
-- For `i ≥ 1` the element of `WithOne S` with the number `i` is `e i`.
theorem num_of_pos (e : ℕ → S) {i : ℕ} (hi : 1 ≤ i) : num e i = e i :=
  ite_eq_right (by omega)

-- Whether `p i` holds for `i = 0, …, n`.
def all0 (p : ℕ → Bool) (n : ℕ) : Bool := p 0 && allN p n

-- `all0 p n` is true if and only if `p i` holds for `i = 0, …, n`.
theorem all0_iff {p : ℕ → Bool} {n : ℕ} : all0 p n = true ↔ ∀ i, i ≤ n → p i = true := by
  rw [all0, Bool.and_eq_true_iff, allN_iff]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    by_cases hi0 : i = 0
    · rw [hi0, h1]
    · exact h2 i (by omega) hi
  · exact fun h => ⟨h 0 (by omega), fun i _ hi => h i hi⟩

section

variable {f : ℕ → ℕ → ℕ} {n : ℕ} {e : ℕ → S}

-- For a multiplication table `Tab f n e` and numbers `i, j ≤ n`, the product `mm f i j` is at most
-- `n`.
theorem Tab.mm_le (h : Tab f n e) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) : mm f i j ≤ n := by
  unfold mm
  by_cases h1 : i = 0
  · subst h1
    exact hj
  · by_cases h2 : j = 0
    · subst h2
      rw [show Nat.beq i 0 = false from by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1]
      exact hi
    · rw [show Nat.beq i 0 = false from by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1,
        show Nat.beq j 0 = false from by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h2]
      exact h.le i j (by omega) hi (by omega) hj

-- For a multiplication table `Tab f n e` and numbers `i, j ≤ n`, the product of the elements of
-- `WithOne S` with the numbers `i` and `j` has the number `mm f i j`.
theorem Tab.num_mm (h : Tab f n e) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    num e (mm f i j) = num e i * num e j := by
  unfold mm
  by_cases h1 : i = 0
  · subst h1
    rw [num_zero, one_mul]
    rfl
  · by_cases h2 : j = 0
    · subst h2
      rw [show Nat.beq i 0 = false from by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1, num_zero,
        mul_one]
      rfl
    · rw [show Nat.beq i 0 = false from by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1,
        show Nat.beq j 0 = false from by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h2]
      have h3 := h.pos i j (by omega) hi (by omega) hj
      rw [Bool.cond_false, Bool.cond_false, num_of_pos e h3, num_of_pos e (by omega),
        num_of_pos e (by omega), ← h.mul i j (by omega) hi (by omega) hj, WithOne.coe_mul]

-- For a multiplication table `Tab f n e`, different numbers up to `n` belong to different elements
-- of `WithOne S`.
theorem Tab.num_inj (h : Tab f n e) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (hij : num e i = num e j) : i = j := by
  by_cases h1 : i = 0
  · by_cases h2 : j = 0
    · rw [h1, h2]
    · rw [h1, num_zero, num_of_pos e (by omega)] at hij
      exact absurd hij WithOne.one_ne_coe
  · by_cases h2 : j = 0
    · rw [h2, num_zero, num_of_pos e (by omega)] at hij
      exact absurd hij WithOne.coe_ne_one
    · rw [num_of_pos e (by omega), num_of_pos e (by omega)] at hij
      exact h.inj i j (by omega) hi (by omega) hj (WithOne.coe_injective hij)

-- For a multiplication table `Tab f n e` and a number `i ≤ n`, all powers `pw f i k` are at most
-- `n`.
theorem Tab.pw_le (h : Tab f n e) {i : ℕ} (hi : i ≤ n) (k : ℕ) : pw f i k ≤ n := by
  induction k with
  | zero => exact Nat.zero_le n
  | succ k ih => exact h.mm_le ih hi

-- For a multiplication table `Tab f n e` and a number `i ≤ n`, the power with exponent `k` of the
-- element of `WithOne S` with the number `i` has the number `pw f i k`.
theorem Tab.num_pw (h : Tab f n e) {i : ℕ} (hi : i ≤ n) (k : ℕ) :
    num e (pw f i k) = num e i ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : pw f i (k + 1) = mm f (pw f i k) i := rfl
    rw [h1, h.num_mm (h.pw_le hi k) hi, ih, pow_succ]

private theorem Tab.exists_num (h : Tab f n e) (s : S) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ (s : WithOne S) = num e i := by
  obtain ⟨i, h1, h2, h3⟩ := h.surj s
  exact ⟨i, h1, h2, by rw [num_of_pos e h1, h3]⟩

-- For a multiplication table `Tab f n e`, every element of `WithOne S` has a number up to `n`,
-- where `0` is the number of the unit.
theorem Tab.exists_num' (h : Tab f n e) (a : WithOne S) : ∃ i, i ≤ n ∧ a = num e i := by
  induction a using WithOne.cases_on with
  | one => exact ⟨0, Nat.zero_le n, rfl⟩
  | coe s =>
    obtain ⟨i, -, h2, h3⟩ := h.exists_num s
    exact ⟨i, h2, h3⟩

-- For a multiplication table `Tab f n e` and `1 ≤ i ≤ n`, the element `e i` of `S` is idempotent if
-- and only if `f i i = i`.
theorem Tab.idem_iff (h : Tab f n e) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ n) :
    f i i = i ↔ e i * e i = e i := by
  rw [h.mul i i hi hi' hi hi']
  exact ⟨fun h => by rw [h], fun h' => h.inj _ _ (h.pos _ _ hi hi' hi hi') (h.le _ _ hi hi' hi hi')
    hi hi' h'⟩

end

/-! ### Permutative semigroups -/

-- Whether `p` is a product of two of the numbers `1, …, n` in the table `f`.
def isProd (f : ℕ → ℕ → ℕ) (n p : ℕ) : Bool :=
  anyN (fun a => anyN (fun b => Nat.beq (f a b) p) n) n

-- Whether `p (x y) q = p (y x) q` in the table `f` for all `x`, `y` and all products `p`, `q` among
-- the numbers `1, …, n`.
def permB (f : ℕ → ℕ → ℕ) (n : ℕ) : Bool :=
  allN (fun x => allN (fun y => Nat.beq (f x y) (f y x) ||
    allN (fun p => !isProd f n p || Nat.beq (f p (f x y)) (f p (f y x)) ||
      allN (fun q => !isProd f n q ||
        Nat.beq (f (f p (f x y)) q) (f (f p (f y x)) q)) n) n) n) n

-- If a multiplication table of `S` passes the test `permB`, then `S` satisfies `PermLaw 2`.
theorem permLaw_of_permB {f : ℕ → ℕ → ℕ} {n : ℕ} {e : ℕ → S} (h : Tab f n e)
    (hB : permB f n = true) : PermLaw 2 S := by
  have hprod : ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → isProd f n (f a b) = true := by
    intro a b h1 h2 h3 h4
    rw [isProd, anyN_iff]
    exact ⟨a, h1, h2, anyN_iff.2 ⟨b, h3, h4, Nat.beq_refl _⟩⟩
  have key : ∀ a₁ a₂ x y b₁ b₂ : S, a₁ * a₂ * (x * y) * (b₁ * b₂) =
      a₁ * a₂ * (y * x) * (b₁ * b₂) := by
    intro a₁ a₂ x y b₁ b₂
    obtain ⟨i₁, h1, h1', rfl⟩ := h.surj a₁
    obtain ⟨i₂, h2, h2', rfl⟩ := h.surj a₂
    obtain ⟨i, h3, h3', rfl⟩ := h.surj x
    obtain ⟨j, h4, h4', rfl⟩ := h.surj y
    obtain ⟨j₁, h5, h5', rfl⟩ := h.surj b₁
    obtain ⟨j₂, h6, h6', rfl⟩ := h.surj b₂
    have p1 := h.pos i₁ i₂ h1 h1' h2 h2'
    have p2 := h.le i₁ i₂ h1 h1' h2 h2'
    have q1 := h.pos j₁ j₂ h5 h5' h6 h6'
    have q2 := h.le j₁ j₂ h5 h5' h6 h6'
    have u1 := h.pos i j h3 h3' h4 h4'
    have u2 := h.le i j h3 h3' h4 h4'
    have v1 := h.pos j i h4 h4' h3 h3'
    have v2 := h.le j i h4 h4' h3 h3'
    have k1 := allN_iff.1 (allN_iff.1 hB i h3 h3') j h4 h4'
    rw [Bool.or_eq_true_iff, Nat.beq_eq, allN_iff] at k1
    rw [h.mul _ _ h1 h1' h2 h2', h.mul _ _ h3 h3' h4 h4', h.mul _ _ h4 h4' h3 h3',
      h.mul _ _ h5 h5' h6 h6', h.mul _ _ p1 p2 u1 u2, h.mul _ _ p1 p2 v1 v2,
      h.mul _ _ (h.pos _ _ p1 p2 u1 u2) (h.le _ _ p1 p2 u1 u2) q1 q2,
      h.mul _ _ (h.pos _ _ p1 p2 v1 v2) (h.le _ _ p1 p2 v1 v2) q1 q2]
    rcases k1 with k1 | k1
    · rw [k1]
    · have k2 := k1 _ p1 p2
      rw [hprod _ _ h1 h1' h2 h2', Bool.not_true, Bool.false_or, Bool.or_eq_true_iff, Nat.beq_eq,
        allN_iff] at k2
      rcases k2 with k2 | k2
      · rw [k2]
      · have k3 := k2 _ q1 q2
        rw [hprod _ _ h5 h5' h6 h6', Bool.not_true, Bool.false_or, Nat.beq_eq] at k3
        rw [k3]
  intro z P Q x y hP hQ
  obtain ⟨a₁, a₂, rfl⟩ := List.length_eq_two.1 hP
  obtain ⟨b₁, b₂, rfl⟩ := List.length_eq_two.1 hQ
  have := congrArg (WithOne.coe : S → WithOne S) (key (z a₁) (z a₂) (z x) (z y) (z b₁) (z b₂))
  simpa [mul_assoc] using this

/-! ### Powers -/

-- Whether `x ^ (K + 1) = x ^ (j + 1)` in the table `f` for `x = 1, …, n`.
def powB (f : ℕ → ℕ → ℕ) (n K j : ℕ) : Bool :=
  allN (fun x => Nat.beq (pw f x (Nat.succ K)) (pw f x (Nat.succ j))) n

-- If all elements satisfy `s ^ (K + 1) = s ^ (j + 1)` with `j < K`, then for each `k` there is some
-- `l < K` with `s ^ (k + 1) = s ^ (l + 1)` for all `s`, where `l = k` or `j ≤ l`.
theorem exists_exponent {K j : ℕ} (hj : j < K)
    (h : ∀ s : S, (s : WithOne S) ^ (K + 1) = (s : WithOne S) ^ (j + 1)) (k : ℕ) :
    ∃ l, l < K ∧ (l = k ∨ j ≤ l) ∧
      ∀ s : S, (s : WithOne S) ^ (k + 1) = (s : WithOne S) ^ (l + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < K
    · exact ⟨k, hk, Or.inl rfl, fun _ => rfl⟩
    · obtain ⟨d, rfl⟩ : ∃ d, k = K + d := ⟨k - K, by omega⟩
      obtain ⟨l, h1, h2, h3⟩ := ih (j + d) (by omega)
      refine ⟨l, h1, Or.inr (by omega), fun s => ?_⟩
      rw [← h3, show K + d + 1 = K + 1 + d by omega, pow_add, h, ← pow_add]
      congr 1
      omega

-- If a multiplication table of `S` passes the test `powB` for `K` and `j`, then
-- `s ^ (K + 1) = s ^ (j + 1)` for all `s` in `S`.
theorem pow_of_powB {f : ℕ → ℕ → ℕ} {n : ℕ} {e : ℕ → S} (h : Tab f n e) {K j : ℕ}
    (hB : powB f n K j = true) (s : S) :
    (s : WithOne S) ^ (K + 1) = (s : WithOne S) ^ (j + 1) := by
  obtain ⟨i, h1, h2, h3⟩ := h.exists_num s
  have h4 := Nat.eq_of_beq_eq_true (allN_iff.1 hB i h1 h2)
  rw [h3, ← h.num_pw h2, ← h.num_pw h2]
  exact congrArg _ h4

/-! ### The law `x y x = x x y` -/

-- Whether `p` holds for the right contexts that the flag `F` selects: only the unit `0` if `F` is
-- true, and the numbers `1, …, n` otherwise.
def allB (F : Bool) (n : ℕ) (p : ℕ → Bool) : Bool := bif F then p 0 else allN p n

-- Whether `a x ^ k b = a x ^ l b` in the table `f` for `x = 1, …, n` and the right contexts `b`
-- that `allB F n` tests: only `0` if `F` is true, and `1, …, n` otherwise.
def multB (f : ℕ → ℕ → ℕ) (n : ℕ) (F : Bool) (k l a : ℕ) : Bool :=
  allN (fun x => Nat.beq (pw f x k) (pw f x l) ||
    allB F n fun b => Nat.beq (mm f (mm f a (pw f x k)) b) (mm f (mm f a (pw f x l)) b)) n

-- Whether `x ^ k a b = x ^ l a b` in the table `f` for `x = 1, …, n` and the right contexts `b`
-- that `allB F n` tests: only `0` if `F` is true, and `1, …, n` otherwise.
def multLeftB (f : ℕ → ℕ → ℕ) (n : ℕ) (F : Bool) (k l a : ℕ) : Bool :=
  allN (fun x => Nat.beq (pw f x k) (pw f x l) ||
    allB F n fun b => Nat.beq (mm f (mm f (pw f x k) a) b) (mm f (mm f (pw f x l) a) b)) n

-- Whether `a (x ^ k y ^ l) b = a (y ^ l x ^ k) b` in the table `f` for `x, y = 1, …, n` and the
-- right contexts `b` that `allB F n` tests: only `0` if `F` is true, and `1, …, n` otherwise.
def swapB (f : ℕ → ℕ → ℕ) (n : ℕ) (F : Bool) (k l a : ℕ) : Bool :=
  allN (fun x => allN (fun y =>
    Nat.beq (mm f (pw f x k) (pw f y l)) (mm f (pw f y l) (pw f x k)) ||
      allB F n fun b => Nat.beq (mm f (mm f a (mm f (pw f x k) (pw f y l))) b)
        (mm f (mm f a (mm f (pw f y l) (pw f x k))) b)) n) n

-- Whether `(x ^ k y ^ l) a b = (y ^ l x ^ k) a b` in the table `f` for `x, y = 1, …, n` and the
-- right contexts `b` that `allB F n` tests: only `0` if `F` is true, and `1, …, n` otherwise.
def swapLeftB (f : ℕ → ℕ → ℕ) (n : ℕ) (F : Bool) (k l a : ℕ) : Bool :=
  allN (fun x => allN (fun y =>
    Nat.beq (mm f (pw f x k) (pw f y l)) (mm f (pw f y l) (pw f x k)) ||
      allB F n fun b => Nat.beq (mm f (mm f (mm f (pw f x k) (pw f y l)) a) b)
        (mm f (mm f (mm f (pw f y l) (pw f x k)) a) b)) n) n

-- Whether `p` holds for all numbers `1, …, n`, or fails for some `e` among them with `f e e = e`.
def fromIdem (f : ℕ → ℕ → ℕ) (n : ℕ) (p : ℕ → Bool) : Bool :=
  allN p n || !allN (fun e => !Nat.beq (f e e) e || p e) n

-- Whether `j < K`, the table `f` of order `n` satisfies `x ^ (K + 1) = x ^ (j + 1)` for all `x`,
-- and it passes the tests for the conditions of `LocalGather (F = true)` with the exponents
-- `1, …, K`.
def gatherB (f : ℕ → ℕ → ℕ) (n : ℕ) (F : Bool) (K j : ℕ) : Bool :=
  Nat.blt j K && powB f n K j &&
    allN (fun x => all0 (fun y => allB F n fun b =>
      Nat.beq (mm f (mm f (mm f x y) x) b) (mm f (mm f (mm f x x) y) b)) n) n &&
    anyN (fun e => Nat.beq (f e e) e && anyN (fun s => anyN (fun b =>
      allN (fun k => !Nat.beq (mm f (mm f e (pw f s k)) b) (mm f e b)) K) n) n) n &&
    allN (fun k => allN (fun l =>
      fromIdem f n (multB f n F k l) && fromIdem f n (swapB f n F k l) &&
        fromIdem f n (multLeftB f n F k l) && fromIdem f n (swapLeftB f n F k l)) K) K

section

variable {f : ℕ → ℕ → ℕ} {n : ℕ} {e : ℕ → S}

private theorem allB_iff (h : Tab f n e) {F : Bool} {u v : ℕ} (hu : u ≤ n) (hv : v ≤ n) :
    (allB F n fun b => Nat.beq (mm f u b) (mm f v b)) = true ↔
      ∀ b : WithOne S, Ok (F = true) b → num e u * b = num e v * b := by
  cases F with
  | true =>
    have h1 : (allB true n fun b => Nat.beq (mm f u b) (mm f v b)) =
        Nat.beq (mm f u 0) (mm f v 0) := rfl
    rw [h1, Nat.beq_eq]
    constructor
    · intro h2 b _
      have h3 := congrArg (num e) h2
      rw [h.num_mm hu (Nat.zero_le n), h.num_mm hv (Nat.zero_le n), num_zero, mul_one,
        mul_one] at h3
      rw [h3]
    · intro h2
      refine h.num_inj (h.mm_le hu (Nat.zero_le n)) (h.mm_le hv (Nat.zero_le n)) ?_
      rw [h.num_mm hu (Nat.zero_le n), h.num_mm hv (Nat.zero_le n), num_zero]
      exact h2 1 (Or.inr rfl)
  | false =>
    have h1 : (allB false n fun b => Nat.beq (mm f u b) (mm f v b)) =
        allN (fun b => Nat.beq (mm f u b) (mm f v b)) n := rfl
    rw [h1, allN_iff]
    constructor
    · intro h2 b hb
      obtain ⟨c, rfl⟩ := WithOne.ne_one_iff_exists.1 (hb.resolve_right (by simp))
      obtain ⟨i, h3, h4, h5⟩ := h.exists_num c
      have h6 := congrArg (num e) (Nat.eq_of_beq_eq_true (h2 i h3 h4))
      rw [h.num_mm hu h4, h.num_mm hv h4] at h6
      rw [h5, h6]
    · intro h2 i h3 h4
      rw [Nat.beq_eq]
      refine h.num_inj (h.mm_le hu h4) (h.mm_le hv h4) ?_
      rw [h.num_mm hu h4, h.num_mm hv h4, num_of_pos e h3]
      exact h2 _ (Or.inl WithOne.coe_ne_one)

private theorem fromIdem_sound {p : ℕ → Bool} (h : fromIdem f n p = true) (h1 : ∀ i, 1 ≤ i → i ≤ n →
    f i i = i → p i = true) : ∀ i, 1 ≤ i → i ≤ n → p i = true := by
  rw [fromIdem, Bool.or_eq_true_iff, Bool.not_iff_not, allN_iff, allN_iff] at h
  rcases h with h | h
  · exact h
  · exact absurd (fun i hi hi' => by
      rw [Bool.or_eq_true_iff, Bool.not_iff_not, ← imp_iff_not_or, Nat.beq_eq]
      exact h1 i hi hi') h

private theorem multB_iff (h : Tab f n e) {F : Bool} {k l a : ℕ} (ha : a ≤ n) :
    multB f n F k l a = true ↔ ∀ (x : S) (b : WithOne S), Ok (F = true) b →
      num e a * (x : WithOne S) ^ k * b = num e a * (x : WithOne S) ^ l * b := by
  rw [multB, allN_iff]
  constructor
  · intro h1 x b hb
    obtain ⟨i, h2, h3, h4⟩ := h.exists_num x
    have h5 := h1 i h2 h3
    rw [h4, ← h.num_pw h3, ← h.num_pw h3]
    rw [Bool.or_eq_true_iff, Nat.beq_eq,
      allB_iff h (h.mm_le ha (h.pw_le h3 k)) (h.mm_le ha (h.pw_le h3 l))] at h5
    rcases h5 with h5 | h5
    · rw [h5]
    · rw [← h.num_mm ha (h.pw_le h3 k), ← h.num_mm ha (h.pw_le h3 l)]
      exact h5 b hb
  · intro h1 i h2 h3
    rw [Bool.or_eq_true_iff, allB_iff h (h.mm_le ha (h.pw_le h3 k)) (h.mm_le ha (h.pw_le h3 l))]
    right
    intro b hb
    rw [h.num_mm ha (h.pw_le h3 k), h.num_mm ha (h.pw_le h3 l), h.num_pw h3, h.num_pw h3,
      num_of_pos e h2]
    exact h1 _ b hb

private theorem multLeftB_iff (h : Tab f n e) {F : Bool} {k l a : ℕ} (ha : a ≤ n) :
    multLeftB f n F k l a = true ↔ ∀ (x : S) (b : WithOne S), Ok (F = true) b →
      (x : WithOne S) ^ k * num e a * b = (x : WithOne S) ^ l * num e a * b := by
  rw [multLeftB, allN_iff]
  constructor
  · intro h1 x b hb
    obtain ⟨i, h2, h3, h4⟩ := h.exists_num x
    have h5 := h1 i h2 h3
    rw [h4, ← h.num_pw h3, ← h.num_pw h3]
    rw [Bool.or_eq_true_iff, Nat.beq_eq,
      allB_iff h (h.mm_le (h.pw_le h3 k) ha) (h.mm_le (h.pw_le h3 l) ha)] at h5
    rcases h5 with h5 | h5
    · rw [h5]
    · rw [← h.num_mm (h.pw_le h3 k) ha, ← h.num_mm (h.pw_le h3 l) ha]
      exact h5 b hb
  · intro h1 i h2 h3
    rw [Bool.or_eq_true_iff, allB_iff h (h.mm_le (h.pw_le h3 k) ha) (h.mm_le (h.pw_le h3 l) ha)]
    right
    intro b hb
    rw [h.num_mm (h.pw_le h3 k) ha, h.num_mm (h.pw_le h3 l) ha, h.num_pw h3, h.num_pw h3,
      num_of_pos e h2]
    exact h1 _ b hb

private theorem swapB_iff (h : Tab f n e) {F : Bool} {k l a : ℕ} (ha : a ≤ n) :
    swapB f n F k l a = true ↔ ∀ (x y : S) (b : WithOne S), Ok (F = true) b →
      num e a * ((x : WithOne S) ^ k * (y : WithOne S) ^ l) * b =
        num e a * ((y : WithOne S) ^ l * (x : WithOne S) ^ k) * b := by
  rw [swapB, allN_iff]
  constructor
  · intro h1 x y b hb
    obtain ⟨i, h2, h3, h4⟩ := h.exists_num x
    obtain ⟨j, h2', h3', h4'⟩ := h.exists_num y
    have h5 := allN_iff.1 (h1 i h2 h3) j h2' h3'
    have u1 := h.mm_le (h.pw_le h3 k) (h.pw_le h3' l)
    have u2 := h.mm_le (h.pw_le h3' l) (h.pw_le h3 k)
    rw [h4, h4', ← h.num_pw h3, ← h.num_pw h3', ← h.num_mm (h.pw_le h3 k) (h.pw_le h3' l),
      ← h.num_mm (h.pw_le h3' l) (h.pw_le h3 k)]
    rw [Bool.or_eq_true_iff, Nat.beq_eq, allB_iff h (h.mm_le ha u1) (h.mm_le ha u2)] at h5
    rcases h5 with h5 | h5
    · rw [h5]
    · rw [← h.num_mm ha u1, ← h.num_mm ha u2]
      exact h5 b hb
  · intro h1 i h2 h3
    rw [allN_iff]
    intro j h2' h3'
    have u1 := h.mm_le (h.pw_le h3 k) (h.pw_le h3' l)
    have u2 := h.mm_le (h.pw_le h3' l) (h.pw_le h3 k)
    rw [Bool.or_eq_true_iff, allB_iff h (h.mm_le ha u1) (h.mm_le ha u2)]
    right
    intro b hb
    rw [h.num_mm ha u1, h.num_mm ha u2, h.num_mm (h.pw_le h3 k) (h.pw_le h3' l),
      h.num_mm (h.pw_le h3' l) (h.pw_le h3 k), h.num_pw h3, h.num_pw h3', num_of_pos e h2,
      num_of_pos e h2']
    exact h1 _ _ b hb

private theorem swapLeftB_iff (h : Tab f n e) {F : Bool} {k l a : ℕ} (ha : a ≤ n) :
    swapLeftB f n F k l a = true ↔ ∀ (x y : S) (b : WithOne S), Ok (F = true) b →
      (x : WithOne S) ^ k * (y : WithOne S) ^ l * num e a * b =
        (y : WithOne S) ^ l * (x : WithOne S) ^ k * num e a * b := by
  rw [swapLeftB, allN_iff]
  constructor
  · intro h1 x y b hb
    obtain ⟨i, h2, h3, h4⟩ := h.exists_num x
    obtain ⟨j, h2', h3', h4'⟩ := h.exists_num y
    have h5 := allN_iff.1 (h1 i h2 h3) j h2' h3'
    have u1 := h.mm_le (h.pw_le h3 k) (h.pw_le h3' l)
    have u2 := h.mm_le (h.pw_le h3' l) (h.pw_le h3 k)
    rw [h4, h4', ← h.num_pw h3, ← h.num_pw h3', ← h.num_mm (h.pw_le h3 k) (h.pw_le h3' l),
      ← h.num_mm (h.pw_le h3' l) (h.pw_le h3 k)]
    rw [Bool.or_eq_true_iff, Nat.beq_eq, allB_iff h (h.mm_le u1 ha) (h.mm_le u2 ha)] at h5
    rcases h5 with h5 | h5
    · rw [h5]
    · rw [← h.num_mm u1 ha, ← h.num_mm u2 ha]
      exact h5 b hb
  · intro h1 i h2 h3
    rw [allN_iff]
    intro j h2' h3'
    have u1 := h.mm_le (h.pw_le h3 k) (h.pw_le h3' l)
    have u2 := h.mm_le (h.pw_le h3' l) (h.pw_le h3 k)
    rw [Bool.or_eq_true_iff, allB_iff h (h.mm_le u1 ha) (h.mm_le u2 ha)]
    right
    intro b hb
    rw [h.num_mm u1 ha, h.num_mm u2 ha, h.num_mm (h.pw_le h3 k) (h.pw_le h3' l),
      h.num_mm (h.pw_le h3' l) (h.pw_le h3 k), h.num_pw h3, h.num_pw h3', num_of_pos e h2,
      num_of_pos e h2']
    exact h1 _ _ b hb

-- If a multiplication table of `S` passes the test `gatherB` with the flag `F`, then `S` satisfies
-- `LocalGather (F = true)`.
theorem localGather_of_gatherB (h : Tab f n e) {F : Bool} {K j : ℕ}
    (hB : gatherB f n F K j = true) : LocalGather (F = true) S := by
  simp only [gatherB, Bool.and_eq_true_iff, and_assoc] at hB
  obtain ⟨hj, hp, h1, h2, h3⟩ := hB
  have hj' : j < K := Nat.le_of_ble_eq_true hj
  have hpow := pow_of_powB h hp
  have hred := exists_exponent hj' hpow
  have hidem : ∀ i, 1 ≤ i → i ≤ n → f i i = i → e i * e i = e i := fun i hi hi' =>
    (h.idem_iff hi hi').1
  have h4 : ∀ k l, k < K → l < K → _ := fun k l hk hl =>
    allN_iff.1 (allN_iff.1 h3 (k + 1) (by omega) hk) (l + 1) (by omega) hl
  simp only [Bool.and_eq_true_iff, and_assoc] at h4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y b hb
    obtain ⟨i, hi, hi', hx⟩ := h.exists_num x
    obtain ⟨j, hj, hy⟩ := h.exists_num' y
    have h5 := all0_iff.1 (allN_iff.1 h1 i hi hi') j hj
    rw [allB_iff h (h.mm_le (h.mm_le hi' hj) hi') (h.mm_le (h.mm_le hi' hi') hj)] at h5
    have h6 := h5 b hb
    rw [h.num_mm (h.mm_le hi' hj) hi', h.num_mm hi' hj, h.num_mm (h.mm_le hi' hi') hj,
      h.num_mm hi' hi'] at h6
    rw [hx, hy]
    exact h6
  · obtain ⟨i, hi, hi', h5⟩ := anyN_iff.1 h2
    rw [Bool.and_eq_true_iff, Nat.beq_eq, anyN_iff] at h5
    obtain ⟨h5, s, hs, hs', h6⟩ := h5
    obtain ⟨b, hb, hb', h7⟩ := anyN_iff.1 h6
    refine ⟨e i, e s, e b, hidem i hi hi' h5, fun k hk => ?_⟩
    obtain ⟨l, hl, -, hl'⟩ := hred k
    have h8 := allN_iff.1 h7 (l + 1) (by omega) hl
    rw [Bool.not_iff_not, Nat.beq_eq] at h8
    refine h8 (h.num_inj (h.mm_le (h.mm_le hi' (h.pw_le hs' _)) hb') (h.mm_le hi' hb') ?_)
    rw [h.num_mm (h.mm_le hi' (h.pw_le hs' _)) hb', h.num_mm hi' (h.pw_le hs' _), h.num_pw hs',
      h.num_mm hi' hb', num_of_pos e hi, num_of_pos e hs, num_of_pos e hb]
    rw [hl'] at hk
    exact hk
  · intro k l hkl a x b hb
    obtain ⟨k', hk1, -, hk2⟩ := hred k
    obtain ⟨l', hl1, -, hl2⟩ := hred l
    obtain ⟨i, hi, hi', ha⟩ := h.exists_num a
    rw [hk2, hl2, ha]
    refine (multB_iff h hi').1 (fromIdem_sound (h4 k' l' hk1 hl1).1 (fun c hc hc' hcc => ?_) i hi
      hi') x b hb
    rw [multB_iff h hc']
    intro x b hb
    have h5 := hkl (e c) x b hb (hidem c hc hc' hcc)
    rw [hk2, hl2] at h5
    rw [num_of_pos e hc]
    exact h5
  · intro k l hkl a x y b hb
    obtain ⟨k', hk1, -, hk2⟩ := hred k
    obtain ⟨l', hl1, -, hl2⟩ := hred l
    obtain ⟨i, hi, hi', ha⟩ := h.exists_num a
    rw [hk2, hl2, ha]
    have h6 := (swapB_iff h hi').1 (fromIdem_sound (h4 k' l' hk1 hl1).2.1 (fun c hc hc' hcc => ?_) i
      hi hi') x y b hb
    · simpa only [mul_assoc] using h6
    rw [swapB_iff h hc']
    intro x y b hb
    have h5 := hkl (e c) x y b hb (hidem c hc hc' hcc)
    rw [hk2, hl2] at h5
    rw [num_of_pos e hc, ← mul_assoc, ← mul_assoc]
    exact h5
  · intro k l hkl x a b hb
    obtain ⟨k', hk1, -, hk2⟩ := hred k
    obtain ⟨l', hl1, -, hl2⟩ := hred l
    obtain ⟨i, hi, hi', ha⟩ := h.exists_num a
    rw [hk2, hl2, ha]
    refine (multLeftB_iff h hi').1 (fromIdem_sound (h4 k' l' hk1 hl1).2.2.1
      (fun c hc hc' hcc => ?_) i hi hi') x b hb
    rw [multLeftB_iff h hc']
    intro x b hb
    have h5 := hkl (e c) x b hb (hidem c hc hc' hcc)
    rw [hk2, hl2] at h5
    rw [num_of_pos e hc]
    exact h5
  · intro k l hkl x y a b hb
    obtain ⟨k', hk1, -, hk2⟩ := hred k
    obtain ⟨l', hl1, -, hl2⟩ := hred l
    obtain ⟨i, hi, hi', ha⟩ := h.exists_num a
    rw [hk2, hl2, ha]
    refine (swapLeftB_iff h hi').1 (fromIdem_sound (h4 k' l' hk1 hl1).2.2.2
      (fun c hc hc' hcc => ?_) i hi hi') x y b hb
    rw [swapLeftB_iff h hc']
    intro x y b hb
    have h5 := hkl (e c) x y b hb (hidem c hc hc' hcc)
    rw [hk2, hl2] at h5
    rw [num_of_pos e hc]
    exact h5

/-! ### The law `x y x b = x x y b` -/

-- Whether the table `f` of order `n` passes the test `gatherB` with the flag `false`, which
-- includes `j < K` and `x ^ (K + 1) = x ^ (j + 1)`, and the tests for the other conditions of
-- `EndGather 6`, with the exponents `1, …, K`. The last condition is tested as a law if `v = 0`,
-- and otherwise for `p`, `q` and the function given by the bits of `v`.
def endB (f : ℕ → ℕ → ℕ) (n K j p q v : ℕ) : Bool :=
  gatherB f n false K j &&
    allN (fun x => allN (fun b => Nat.beq (mm f (mm f x b) x)
      (mm f (mm f (mm f x b) x) (pw f x 6))) n) n &&
    allN (fun a => allN (fun x => Nat.beq (mm f (mm f a x) x)
      (mm f (mm f (mm f a x) x) (pw f x 6))) n) n &&
    (allN (fun a => allN (fun b => allN (fun x => Nat.beq (mm f (mm f a b) x)
        (mm f (mm f (mm f a b) x) (pw f x 6))) n) n) n ||
      allN (fun k =>
        !(allN (fun e => !Nat.beq (f e e) e ||
            allN (fun x => Nat.beq (mm f e x) (mm f (mm f e (pw f x k)) x)) n) n ||
          allN (fun e => !Nat.beq (f e e) e ||
            allN (fun x => Nat.beq (mm f e x) (mm f (mm f e (pw f x k)) e)) n) n)) K) &&
    (bif Nat.beq v 0 then
      allN (fun x => allN (fun y => all0 (fun a => all0 (fun b =>
        Nat.beq (mm f (mm f (mm f (mm f (mm f x a) y) b) (pw f x 6)) (pw f y 6))
          (mm f (mm f (mm f (mm f (mm f x a) y) b) (pw f y 6)) (pw f x 6))) n) n) n) n
    else
      inRange n p && inRange n q && (v.testBit p != v.testBit q) &&
        allN (fun a => v.testBit (f p a) == v.testBit a && v.testBit (f q a) == v.testBit a) n)

-- If a multiplication table of `S` passes the test `endB`, then `S` satisfies `EndGather 6`.
theorem endGather_of_endB (h : Tab f n e) {K j p q v : ℕ} (hB : endB f n K j p q v = true) :
    EndGather 6 S := by
  simp only [endB, Bool.and_eq_true_iff, and_assoc] at hB
  obtain ⟨h0, h1, h2, h3, h4⟩ := hB
  have hloc := localGather_of_gatherB h h0
  rw [Bool.false_eq_true] at hloc
  simp only [gatherB, Bool.and_eq_true_iff, and_assoc] at h0
  have hred := exists_exponent (Nat.le_of_ble_eq_true h0.1) (pow_of_powB h h0.2.1)
  refine ⟨by omega, hloc, fun x b => ?_, fun a x => ?_, fun k hk => ?_, ?_⟩
  · obtain ⟨i, hi, hi', hx⟩ := h.exists_num x
    obtain ⟨j, hj, hj', hb⟩ := h.exists_num b
    have h5 := congrArg (num e)
      (Nat.eq_of_beq_eq_true (allN_iff.1 (allN_iff.1 h1 i hi hi') j hj hj'))
    rw [h.num_mm (h.mm_le (h.mm_le hi' hj') hi') (h.pw_le hi' 6), h.num_mm (h.mm_le hi' hj') hi',
      h.num_mm hi' hj', h.num_pw hi'] at h5
    rw [hx, hb]
    exact h5
  · obtain ⟨i, hi, hi', hx⟩ := h.exists_num x
    obtain ⟨j, hj, hj', ha⟩ := h.exists_num a
    have h5 := congrArg (num e)
      (Nat.eq_of_beq_eq_true (allN_iff.1 (allN_iff.1 h2 j hj hj') i hi hi'))
    rw [h.num_mm (h.mm_le (h.mm_le hj' hi') hi') (h.pw_le hi' 6), h.num_mm (h.mm_le hj' hi') hi',
      h.num_mm hj' hi', h.num_pw hi'] at h5
    rw [hx, ha]
    exact h5
  · rw [Bool.or_eq_true_iff] at h3
    rcases h3 with h3 | h3
    · intro a b x
      obtain ⟨i, hi, hi', hx⟩ := h.exists_num x
      obtain ⟨j, hj, hj', ha⟩ := h.exists_num a
      obtain ⟨l, hl, hl', hb⟩ := h.exists_num b
      have h5 := congrArg (num e) (Nat.eq_of_beq_eq_true
        (allN_iff.1 (allN_iff.1 (allN_iff.1 h3 j hj hj') l hl hl') i hi hi'))
      rw [h.num_mm (h.mm_le (h.mm_le hj' hl') hi') (h.pw_le hi' 6), h.num_mm (h.mm_le hj' hl') hi',
        h.num_mm hj' hl', h.num_pw hi'] at h5
      rw [hx, ha, hb]
      exact h5
    · exfalso
      obtain ⟨l, hl, -, hl'⟩ := hred k
      have h5 := allN_iff.1 h3 (l + 1) (by omega) hl
      rw [Bool.not_iff_not, Bool.or_eq_true_iff, allN_iff, allN_iff] at h5
      refine h5 (hk.imp (fun hk i hi hi' => ?_) fun hk i hi hi' => ?_)
      · rw [Bool.or_eq_true_iff, Bool.not_iff_not, ← imp_iff_not_or, Nat.beq_eq, allN_iff]
        intro hii x hx hx'
        rw [Nat.beq_eq]
        refine h.num_inj (h.mm_le hi' hx') (h.mm_le (h.mm_le hi' (h.pw_le hx' _)) hx') ?_
        have h6 := hk (e i) (e x) ((h.idem_iff hi hi').1 hii)
        rw [hl'] at h6
        rw [h.num_mm hi' hx', h.num_mm (h.mm_le hi' (h.pw_le hx' _)) hx',
          h.num_mm hi' (h.pw_le hx' _), h.num_pw hx', num_of_pos e hi, num_of_pos e hx]
        exact h6
      · rw [Bool.or_eq_true_iff, Bool.not_iff_not, ← imp_iff_not_or, Nat.beq_eq, allN_iff]
        intro hii x hx hx'
        rw [Nat.beq_eq]
        refine h.num_inj (h.mm_le hi' hx') (h.mm_le (h.mm_le hi' (h.pw_le hx' _)) hi') ?_
        have h6 := hk (e i) (e x) ((h.idem_iff hi hi').1 hii)
        rw [hl'] at h6
        rw [h.num_mm hi' hx', h.num_mm (h.mm_le hi' (h.pw_le hx' _)) hi',
          h.num_mm hi' (h.pw_le hx' _), h.num_pw hx', num_of_pos e hi, num_of_pos e hx]
        exact h6
  · cases hv : Nat.beq v 0 with
    | true =>
      right
      rw [hv, Bool.cond_true] at h4
      intro x y a b
      obtain ⟨i, hi, hi', hx⟩ := h.exists_num x
      obtain ⟨j, hj, hj', hy⟩ := h.exists_num y
      obtain ⟨k, hk, ha⟩ := h.exists_num' a
      obtain ⟨l, hl, hb⟩ := h.exists_num' b
      have h5 := congrArg (num e) (Nat.eq_of_beq_eq_true (all0_iff.1 (all0_iff.1
        (allN_iff.1 (allN_iff.1 h4 i hi hi') j hj hj') k hk) l hl))
      have l1 := h.mm_le (h.mm_le (h.mm_le hi' hk) hj') hl
      rw [h.num_mm (h.mm_le l1 (h.pw_le hi' 6)) (h.pw_le hj' 6), h.num_mm l1 (h.pw_le hi' 6),
        h.num_mm (h.mm_le l1 (h.pw_le hj' 6)) (h.pw_le hi' 6), h.num_mm l1 (h.pw_le hj' 6),
        h.num_mm (h.mm_le (h.mm_le hi' hk) hj') hl, h.num_mm (h.mm_le hi' hk) hj', h.num_mm hi' hk,
        h.num_pw hi', h.num_pw hj'] at h5
      rw [hx, hy, ha, hb]
      exact h5
    | false =>
      left
      rw [hv, Bool.cond_false] at h4
      simp only [Bool.and_eq_true_iff, and_assoc, inRange_iff, bne_iff_ne, allN_iff,
        beq_iff_eq] at h4
      obtain ⟨hp, hp', hq, hq', h5, h6⟩ := h4
      choose N hN using h.surj
      have hNe : ∀ i, 1 ≤ i → i ≤ n → N (e i) = i := fun i hi hi' =>
        h.inj _ _ (hN _).1 (hN _).2.1 hi hi' (hN _).2.2
      refine ⟨e p, e q, fun s => v.testBit (N s), ?_, fun a => ?_⟩
      · change v.testBit (N (e p)) ≠ v.testBit (N (e q))
        rwa [hNe p hp hp', hNe q hq hq']
      · obtain ⟨a1, a2, a3⟩ := hN a
        have h9 : ∀ i, 1 ≤ i → i ≤ n → N (e i * a) = f i (N a) := by
          intro i hi hi'
          nth_rewrite 1 [← a3]
          rw [h.mul i _ hi hi' a1 a2,
            hNe _ (h.pos _ _ hi hi' a1 a2) (h.le _ _ hi hi' a1 a2)]
        simp only [h9 p hp hp', h9 q hq hq']
        exact h6 (N a) a1 a2

end

end MathlibExt.Algebra.SemigroupIdentities.Internal
