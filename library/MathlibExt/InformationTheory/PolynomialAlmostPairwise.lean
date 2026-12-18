/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Almost pairwise independent hashing of long bit strings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4(1), pp. 74–75; asks for a short-seed family with pair probabilities
≤(1+ε)/2²ᵐ; here the evaluation-and-rehash hint is implemented and counted. -/

namespace InformationTheory.PolynomialAlmostPairwise

open Finset Polynomial

private abbrev Bits (n : ℕ) := Fin n → Bool
private def split (a b : ℕ) : Bits (a + b) ≃ Bits a × Bits b :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow ..)

variable {F : Type*} [Field F] {n m w k : ℕ}

private def chunks (φ : F ≃ Bits (m + w)) (k : ℕ) (x : Bits n) (i : Fin k) : F :=
  φ.symm fun j ↦ if h : (finProdFinEquiv (i,j)).val < n then x ⟨_, h⟩ else false

omit [Field F] in
private lemma chunks_inj (φ : F ≃ Bits (m + w)) (hk : n ≤ k * (m + w)) :
    Function.Injective (chunks (n := n) φ k) := by
  intro x y he
  funext j
  let u := j.castLE hk
  let ij := finProdFinEquiv.symm u
  have h := congrFun (congrArg φ (congrFun he ij.1)) ij.2
  simpa only [chunks, Equiv.apply_symm_apply, Prod.mk.eta, ij, Equiv.apply_symm_apply, u,
    Fin.val_castLE, dite_eq_left j.isLt] using h

/-- **Polynomial of padded input blocks.** A labeling $φ:F≃\{0,1\}^{m + w}$ turns each block
into a coefficient of a polynomial of degree below $k$. Read the $n$ input bits in order,
using false for padding; $n≤k(m + w)$ ensures that no input bits are lost. Block zero supplies
the constant coefficient.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4(1), pp. 74–75; the hint treats field vectors as coefficients; here n bits are
packed injectively under n≤k(m+w), with false padding and the first block constant. -/
public noncomputable def message (φ : F ≃ (Fin (m + w) → Bool)) (k : ℕ) (x : Fin n → Bool) : F[X] :=
  ((degreeLTEquiv F k).symm (chunks φ k x)).val

/-- **Evaluation in terms of the input bits.** For any $n$-bit input $x$ and labeling of the
field by $m+w$ bits, evaluate the polynomial of $k$ blocks at $a$. Coefficient $i$ is the
field label of the consecutive bits starting at offset $i(m+w)$, with entries at and beyond
$n$ set to false. Each coefficient is multiplied by $a^i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4(1), pp. 74–75; the hint evaluates ∑xᵢaⁱ for field inputs; here that formula is
proved for labeled consecutive bit blocks, including a padded last block. -/
public theorem message_eval (φ : F ≃ (Fin (m + w) → Bool)) (k : ℕ) (x : Fin n → Bool) (a : F) :
    (message φ k x).eval a = ∑ i : Fin k,
      φ.symm (fun j ↦ if h : (finProdFinEquiv (i,j)).val < n then x ⟨_, h⟩ else false) *
        a ^ i.val := by
  let p := (degreeLTEquiv F k).symm (chunks φ k x)
  have h := eval_eq_sum_degreeLTEquiv p.property a
  change p.val.eval a = ∑ i, degreeLTEquiv F k p i * a ^ i.val at h
  simpa only [p, LinearEquiv.apply_symm_apply, message, chunks] using h

private def label (φ : F ≃ Bits (m + w)) := φ.trans (split m w)

private def keys (φ : F ≃ Bits (m + w)) : Bits (3 * (m + w)) ≃ F × (F × F) :=
  let s := m + w
  ((finCongr (show 3 * s = s + (s + s) by omega)).arrowCongr (Equiv.refl Bool)).trans
    ((split s (s + s)).trans (φ.symm.prodCongr ((split s s).trans (φ.symm.prodCongr φ.symm))))

/-- **Seeded polynomial hash with a fresh affine second stage.** Over a field labeled by
$m + w$ bits, split the seed into three independent blocks $a,b,c$. Evaluate the polynomial
of $k$ padded blocks of the input at $a$. Return the first $m$ label bits of $bP_x(a)+c$.
The coefficient map is injective on $n$-bit inputs when $n≤k(m + w)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4(1), pp. 74–75; suggests a pairwise-independent hash after evaluation; here it
is an independent affine map followed by an m-bit projection, using three field blocks. -/
public noncomputable def hash (φ : F ≃ (Fin (m + w) → Bool)) (k : ℕ)
    (u : Fin (3 * (m + w)) → Bool) (x : Fin n → Bool) : Fin m → Bool :=
  let (a,b,c) := keys φ u
  (label φ (b * (message φ k x).eval a + c)).1

private def affinePair {z z' : F} (hz : z ≠ z') : F × F ≃ F × F where
  toFun p := (p.1 * z + p.2, p.1 * z' + p.2)
  invFun p := ((p.1 - p.2) / (z - z'), p.1 - ((p.1 - p.2) / (z - z')) * z)
  left_inv p := by ext <;> dsimp <;> field_simp [sub_ne_zero.mpr hz] <;> ring
  right_inv p := by ext <;> dsimp <;> field_simp [sub_ne_zero.mpr hz] <;> ring

private lemma reindex {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (P : B → Prop)
    [DecidablePred P] : (univ.filter fun a ↦ P (e a)).card = (univ.filter P).card :=
  card_equiv e (fun _ ↦ by simp)

private lemma fibers {Y D : Type*} [Fintype Y] [Fintype D] [DecidableEq Y] (y : Y) :
    (univ.filter fun p : Y × D ↦ p.1 = y).card = Fintype.card D := by
  have h : (univ.filter fun p : Y × D ↦ p.1 = y) = {y} ×ˢ univ := by
    ext p; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
  rw [h, card_product, card_singleton, one_mul, card_univ]

variable [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
private lemma single (φ : F ≃ Bits (m + w)) (z : F) (y : Bits m) :
    (univ.filter fun p : F × F ↦ (label φ (p.1 * z + p.2)).1 = y).card =
      Fintype.card F * 2 ^ w := by
  let e := (Equiv.refl F).prodShear fun b ↦ (Equiv.addLeft (b * z)).trans (label φ)
  refine (reindex e (fun p ↦ p.2.1 = y)).trans ?_
  rw [card_filter, Fintype.sum_prod_type]
  simp only [sum_boole, fibers, sum_const, card_univ, Nat.nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_id]

private lemma double (φ : F ≃ Bits (m + w)) (z z' : F) (y y' : Bits m) :
    (univ.filter fun p : F × F ↦ (label φ (p.1 * z + p.2)).1 = y ∧
      (label φ (p.1 * z' + p.2)).1 = y').card =
      if z = z' then (if y = y' then Fintype.card F * 2 ^ w else 0) else 2 ^ w * 2 ^ w := by
  classical
  by_cases hz : z = z'
  · subst z'; simp only [ite_true, eq_self]
    by_cases hy : y = y'
    · subst y'; simpa only [and_self, eq_self, ite_true] using single φ z y
    · simp only [ite_eq_right hy, show ∀ a : Bits m, (a = y ∧ a = y') ↔ False from
        fun _ ↦ ⟨fun ⟨h,h'⟩ ↦ hy (h.symm.trans h'), False.elim⟩, filter_false, card_empty]
  · rw [ite_eq_right hz]
    let e := (affinePair hz).trans ((label φ).prodCongr (label φ))
    refine (reindex e (fun p ↦ p.1.1 = y ∧ p.2.1 = y')).trans ?_
    rw [← univ_product_univ, filter_product (fun p : Bits m × Bits w ↦ p.1 = y)
      (fun p : Bits m × Bits w ↦ p.1 = y'), card_product, fibers, fibers]
    simp [Bits]

omit [Field F] [DecidableEq F] in
private lemma count_keys (φ : F ≃ Bits (m + w)) (P : F → F × F → Prop) [DecidableRel P] :
    (univ.filter fun u ↦ P (keys φ u).1 (keys φ u).2).card =
      ∑ a, (univ.filter (P a)).card := by
  refine (reindex (keys φ) (Function.uncurry P)).trans ?_
  simp only [card_filter, Fintype.sum_prod_type, Function.uncurry_apply_pair]

omit [DecidableEq F] in
private lemma marginal (φ : F ≃ Bits (m + w)) (k : ℕ) (x : Bits n) (y : Bits m) :
    (univ.filter fun u ↦ hash φ k u x = y).card = Fintype.card F * (Fintype.card F * 2 ^ w) := by
  refine (count_keys φ (fun a bc ↦
    (label φ (bc.1 * (message φ k x).eval a + bc.2)).1 = y)).trans ?_
  simp only [single, sum_const, card_univ, Nat.nsmul_eq_mul]

/-- **Exact one- and two-output counts.** For two distinct $n$-bit inputs packed into $k$
blocks without truncation, let $C$ count the field points at which their polynomials agree.
With $Q=|F|=2^{m + w}$ and $D=2^w$, each target output occurs on $Q^2D$ seeds. For target
pair $(y,y')$, the exact seed count is $(Q-C)D^2$ plus $CQD$ if $y=y'$ (zero extra
otherwise). Moreover $C<k$, and $Q-C$ is nonnegative. The counts refer to uniform bit seeds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4(1), pp. 74–75; asks for a pair-probability upper bound. Here exact marginal
and joint seed counts separate the C<k collision points and their extra diagonal mass. -/
public theorem counts (φ : F ≃ (Fin (m + w) → Bool)) (hk : n ≤ k * (m + w)) {x x' : Fin n → Bool}
    (hx : x ≠ x') (y y' : Fin m → Bool) :
    let Q := Fintype.card F
    let C := (univ.filter fun a ↦ (message φ k x).eval a = (message φ k x').eval a).card
    C < k ∧ (univ.filter fun u ↦ hash φ k u x = y).card = Q * (Q * 2 ^ w) ∧
      (univ.filter fun u ↦ hash φ k u x = y ∧ hash φ k u x' = y').card =
        C * (if y = y' then Q * 2 ^ w else 0) + (Q - C) * (2 ^ w * 2 ^ w) := by
  classical
  intro Q C
  let p := message φ k x - message φ k x'
  have hp : p ≠ 0 := fun he ↦ hx (chunks_inj φ hk ((degreeLTEquiv F k).symm.injective
    (Subtype.ext (sub_eq_zero.mp he))))
  have hdeg : p.degree < k := (degree_sub_le ..).trans_lt (max_lt
    (mem_degreeLT.mp ((degreeLTEquiv F k).symm (chunks φ k x)).property)
    (mem_degreeLT.mp ((degreeLTEquiv F k).symm (chunks φ k x')).property))
  have hroots : C ≤ p.natDegree := card_le_degree_of_subset_roots (fun a ha ↦ (mem_roots hp).mpr
    (show p.eval a = 0 by dsimp only [p]; rw [eval_sub, (mem_filter.mp ha).2, sub_self]))
  refine ⟨hroots.trans_lt ((natDegree_lt_iff_degree_lt hp).mpr hdeg), ?_, ?_⟩
  · exact marginal φ k x y
  · rw [show (univ.filter fun u ↦ hash φ k u x = y ∧ hash φ k u x' = y').card = _ from
      count_keys φ (fun a bc ↦ (label φ (bc.1 * (message φ k x).eval a + bc.2)).1 = y ∧
        (label φ (bc.1 * (message φ k x').eval a + bc.2)).1 = y')]
    simp only [double]
    rw [sum_ite]
    simp only [sum_const, Nat.nsmul_eq_mul]
    have hh := card_filter_add_card_filter_not (s := (univ : Finset F))
      (fun a ↦ (message φ k x).eval a = (message φ k x').eval a)
    rw [card_univ] at hh
    congr 2; omega

omit [Fintype F] [DecidableEq F] in
/-- **Uniform marginals and almost independent output pairs.** Let $F$ be a finite field
labeled by $s=m+w$ bits. Read each $n$-bit input in $k$ blocks of $s$ bits, padding as needed
with $n≤ks$. For $ε≥0$ suppose $k-1≤ε2^w$, using zero if $k=0$. Uniformly sampling the $3s$
seed bits makes each output uniform on $m$ bits. For distinct inputs and any two target
outputs, the joint point probability is at most $(1+ε)/2^{2m}$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4(1), pp. 74–75; asks for the pointwise upper bound, not a TV bound. Here
uniform marginals and the pair bound follow when k−1≤ε2ʷ and the packing does not truncate. -/
public theorem almost (φ : F ≃ (Fin (m + w) → Bool)) (hk : n ≤ k * (m + w)) {ε : ℝ}
    (hsize : ((k - 1 : ℕ) : ℝ) ≤ ε * 2 ^ w) :
    (∀ x : Fin n → Bool, ∀ y : Fin m → Bool,
      ((univ.filter fun u ↦ hash φ k u x = y).card : ℝ) / 2 ^ (3 * (m + w)) = 1 / 2 ^ m) ∧
    ∀ x x' : Fin n → Bool, x ≠ x' → ∀ y y' : Fin m → Bool,
      ((univ.filter fun u ↦ hash φ k u x = y ∧ hash φ k u x' = y').card : ℝ) / 2 ^ (3 * (m + w)) ≤
        (1 + ε) / 2 ^ (2 * m) := by
  classical
  let := Fintype.ofEquiv (Bits (m + w)) φ.symm
  let D : ℝ := 2 ^ w
  let M : ℝ := 2 ^ m
  have hM : 0 < M := by dsimp [M]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hQ : (Fintype.card F : ℝ) = M * D := by rw [Fintype.card_congr φ]; simp [M, D, pow_add]
  have hpow : (2 : ℝ) ^ (3 * (m + w)) = (M * D) ^ 3 := by rw [Nat.mul_comm 3, pow_mul, pow_add]
  have hpair : (2 : ℝ) ^ (2 * m) = M ^ 2 := by rw [Nat.mul_comm 2, pow_mul]
  constructor
  · intro x y
    rw [marginal, hpow, Nat.cast_mul, Nat.cast_mul, hQ, Nat.cast_pow, Nat.cast_ofNat]
    change _ * (_ * D) / _ = 1 / M
    field_simp
  · intro x x' hx y y'
    obtain ⟨hc, _, hn⟩ := counts φ hk hx y y'
    let c := (univ.filter fun a ↦ (message φ k x).eval a = (message φ k x').eval a).card
    have hc' : (c : ℝ) ≤ ε * D := (show c ≤ k - 1 from Nat.le_sub_one_of_lt hc) |> fun h ↦
      (show (c : ℝ) ≤ ((k - 1 : ℕ) : ℝ) by exact_mod_cast h).trans hsize
    have hmax : (univ.filter fun u ↦ hash φ k u x = y ∧ hash φ k u x' = y').card ≤
        c * (Fintype.card F * 2 ^ w) + Fintype.card F * (2 ^ w * 2 ^ w) := by
      rw [hn]
      apply Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (Nat.mul_le_mul_right _ (Nat.sub_le ..))
      split <;> omega
    have hnum : (((univ.filter fun u ↦ hash φ k u x = y ∧ hash φ k u x' = y').card : ℕ) : ℝ) ≤
        (c : ℝ) * ((Fintype.card F : ℝ) * 2 ^ w) + Fintype.card F * (2 ^ w * 2 ^ w) := by
      exact_mod_cast hmax
    rw [hQ] at hnum
    change _ ≤ (c : ℝ) * (M * D * D) + M * D * (D * D) at hnum
    rw [hpow, hpair]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h' := (mul_le_mul_of_nonneg_right hc' (show 0 ≤ M * D * D by positivity))
    nlinarith [mul_le_mul_of_nonneg_right (hnum.trans (add_le_add h' (le_refl _))) (sq_nonneg M)]

/-- **Bit budget for arbitrary input length and error.** Given $n,m$ and $ε>0$, take
$w=1+\lceil\log_2 n\rceil+\lceil\log_2\lceil1/ε\rceil\rceil$ and $s=m+w$; the natural
ceiling logarithm is zero at zero. Over the field of $2^s$ elements, $k=\lfloor n/s\rfloor+1$
padded coefficients suffice. The displayed polynomial-then-affine family uses exactly $3s$
uniform seed bits, gives uniform marginals and satisfies the pointwise $(1+ε)/2^{2m}$ bound
for all distinct inputs. Field labeling is a fixed bijection, not additional random advice.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4(1), pp. 74–75; asks for O(m+log n+log(1/ε)) random bits. Here the exact count
is 3(m+w) for the stated rounded width and padding, without an evaluation-time bound. -/
public theorem family (n m : ℕ) {ε : ℝ} (he : 0 < ε) :
    let w := 1 + Nat.clog 2 n + Nat.clog 2 ⌈1 / ε⌉₊
    let s := m + w
    let k := n / s + 1
    ∃ φ : GaloisField 2 s ≃ (Fin s → Bool),
      (∀ x : Fin n → Bool, ∀ y : Fin m → Bool,
        ((univ.filter fun u ↦ hash (m := m) (w := w) φ k u x = y).card : ℝ) / 2 ^ (3 * s) =
          1 / 2 ^ m) ∧
      ∀ x x' : Fin n → Bool, x ≠ x' → ∀ y y' : Fin m → Bool,
        ((univ.filter fun u ↦ hash φ k u x = y ∧ hash φ k u x' = y').card : ℝ) / 2 ^ (3 * s) ≤
          (1 + ε) / 2 ^ (2 * m) := by
  classical
  intro w s k
  have hs : 0 < s := by dsimp [s, w]; omega
  let F := GaloisField 2 s
  let := Fintype.ofFinite F
  let φ : F ≃ Bits s := Fintype.equivOfCardEq (by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 s hs.ne']; simp [Bits])
  have hn := Nat.le_pow_clog (by decide : 1 < 2) n
  have hi := Nat.le_pow_clog (by decide : 1 < 2) ⌈1 / ε⌉₊
  have hprod : n * ⌈1 / ε⌉₊ ≤ 2 ^ w := (Nat.mul_le_mul hn hi).trans (by
    rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); dsimp [w]; omega)
  have hreal : (n : ℝ) * ⌈1 / ε⌉₊ ≤ 2 ^ w := by exact_mod_cast hprod
  have hbound : (n : ℝ) / ε ≤ 2 ^ w := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)).trans hreal
  have hks : n ≤ k * s := le_of_lt (by simpa only [Nat.mul_comm s] using Nat.lt_mul_div_succ n hs)
  refine ⟨φ, almost φ hks ?_⟩
  have hk : k - 1 ≤ n := by dsimp [k]; simp [Nat.div_le_self]
  exact (show ((k - 1 : ℕ) : ℝ) ≤ n by exact_mod_cast hk).trans
    (by linarith [(div_le_iff₀ he).mp hbound])

end InformationTheory.PolynomialAlmostPairwise
