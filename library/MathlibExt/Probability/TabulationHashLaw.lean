/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Exact joint law of simple tabulation

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.5.5, Definition 3.31 and Proposition 3.33, p. 72. The textbook
defines limited independence and proves it for a polynomial construction.
M. Pătraşcu and M. Thorup, *The Power of Simple Tabulation Hashing*, arXiv:1011.5200v2, abstract,
p. 1, §1, p. 2, and §6.1, p. 33, for simple tabulation, its 3-independence and its failure to be
4-independent (not read; unverified); they attribute 3-independence to M. N. Wegman and J. L.
Carter, *New classes and applications of hash functions*, J. Comput. System Sci. 22(3) (1981)
(not read; unverified). The same paper, §6.1, p. 34, splits four distinct keys by whether some
position-character is used by only one key, and §6.3, p. 37, uses the per-position cancellation
behind the rectangle identity (not read; unverified). The exact fiber law and the parity-check
and rank criteria are derived here.
-/

open Matrix Finset

namespace MathlibExt.Probability.TabulationHashLaw

variable {P A J : Type*} [Fintype P] [Fintype A] [Fintype J] [DecidableEq A]
local notation "F" => ZMod 2

/-- **Hash the selected tuple keys.** A seed assigns one bit to each position/character
cell. For each index $j$, XOR the bits reached by the tuple $k_j$; key indices need not
represent distinct tuples. With no positions every output is the empty sum, zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, describes a joint-output test. The table-XOR construction here is
distinct from the polynomial family of Proposition 3.33. -/
@[expose] public def hash (k : J → P → A) (s : P × A → F) (j : J) := ∑ i, s (i, k j i)

/-- **Incidence matrix over the binary field.** Row $j$ has a one in precisely the cells
used by tuple $k_j$. Equal characters at different positions still name different cells.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64, compares fixed outputs with the uniform law. This matrix encodes
the different joint-output experiment analyzed here. -/
@[expose] public def incidence (k : J → P → A) : Matrix J (P × A) F :=
  Matrix.of fun j c ↦ if k j c.1 = c.2 then 1 else 0

omit [Fintype J] in
/-- **The binary incidence action computes the hashes.** For finitely many positions and
characters and any requested tuple indices, multiplying the incidence matrix by a table of
cell bits gives the same outputs as summing one selected cell per position.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, specifies independent outputs. The linear action here is for
tabulation, not for the book's polynomial family. -/
public theorem action (k : J → P → A) (s : P × A → F) : (incidence k).mulVecLin s = hash k s := by
  funext j; simp [mulVec, dotProduct, incidence, hash, Fintype.sum_prod_type, ite_mul]

/-- **Even cell use.** An index subset $U$ is dependent in the parity test when every
position and character occurs an even number of times among the keys indexed by $U$.
This counts indices, so repetitions in the key list are not silently removed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, specifies uniform marginals. This parity test describes the
obstructions for tabulation rather than polynomial interpolation. -/
@[expose] public def EvenUse (k : J → P → A) (U : Finset J) :=
  ∀ i a, Even (U.filter fun j ↦ k j i = a).card

omit [Fintype P] [Fintype A] [Fintype J] in
private theorem parity (k : J → P → A) (U : Finset J) : EvenUse k U ↔
    ∀ c, ∑ j ∈ U, incidence k j c = 0 := by
  simp [EvenUse, incidence, sum_boole, ZMod.natCast_eq_zero_iff, even_iff_two_dvd, Prod.forall]

private theorem bitcases (a : F) : a = 0 ∨ a = 1 := (by decide : ∀ b : F, b = 0 ∨ b = 1) a

omit [Fintype A] [Fintype J] in
/-- **Compatibility of an arbitrary prescribed output vector.** For finite positions, cells
and key indices, the binary target $t$ has a seed if and only if it sums to zero on each
index subset with even use of every cell. The range need not be the whole output space.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, interpolates polynomial values. The parity-check description
here follows instead from the binary incidence linear map. -/
public theorem compatibility [Finite A] [Finite J] (k : J → P → A) (t : J → F) :
    (∃ s, hash k s = t) ↔ ∀ U : Finset J, EvenUse k U → ∑ j ∈ U, t j = 0 := by
  classical
  let := Fintype.ofFinite A; let := Fintype.ofFinite J
  let M := incidence k
  constructor
  · rintro ⟨s, rfl⟩ U h
    simp_rw [← action, mulVecLin_apply, mulVec, dotProduct]; rw [sum_comm]
    simp_rw [← sum_mul, (parity k U).mp h, zero_mul]; simp
  · intro h; suffices ht : t ∈ M.mulVecLin.range by
      obtain ⟨s, hs⟩ := ht; exact ⟨s, (action ..).symm.trans hs⟩
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    let g (j : J) := φ (Pi.single j 1)
    let U := univ.filter fun j ↦ g j = 1
    have rep (v : J → F) : φ v = ∑ j ∈ U, v j := by
      have hv : (∑ j, v j • Pi.single (M := fun _ : J ↦ F) j 1) = v := by
        simp_rw [← Pi.single_smul, smul_eq_mul, mul_one]; exact univ_sum_single _
      calc _ = ∑ j, v j * g j := by conv_lhs => rw [← hv, map_sum]; simp [g]
           _ = _ := by rw [sum_filter]; apply Finset.sum_congr rfl; intro j _
                       rcases bitcases (g j) with hz | hz <;> simp [hz]
    apply (rep t).trans; apply h U; rw [parity]; intro c
    have hc : M.col c ∈ M.mulVecLin.range := ⟨Pi.single c 1, M.mulVec_single_one c⟩
    exact (rep (M.col c)).symm.trans (((Submodule.mem_dualAnnihilator φ).mp hφ) _ hc)

omit [Fintype A] [Fintype J] in
/-- **Independence criterion.** The tabulation map on the finite key list takes every
binary output vector exactly when the incidence rows are linearly independent, equivalently
when no nonempty subset uses every cell evenly.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§§3.5.2, 3.5.5, Definitions 3.21 and 3.31, pp. 64, 72, prescribe uniformity on fixed distinct
inputs. The incidence-row criterion for XOR tables is proved here. -/
public theorem criterion [Finite A] [Finite J] (k : J → P → A) :
    (Function.Surjective (hash k) ↔ ∀ U, EvenUse k U → U = ∅) ∧
    (Function.Surjective (hash k) ↔ LinearIndependent F (incidence k).row) := by
  classical
  let := Fintype.ofFinite A; let := Fintype.ofFinite J
  have H : Function.Surjective (hash k) ↔ ∀ U, EvenUse k U → U = ∅ := by
    constructor
    · intro hs U hu; apply eq_empty_iff_forall_notMem.mpr; intro j hj
      have z := (compatibility k (Pi.single j 1)).mp (hs _) U hu; simp [Pi.single_apply, hj] at z
    · intro h t; apply (compatibility k t).mpr; intro U hu; simp [h U hu]
  refine ⟨H, ⟨fun hs ↦ ?_, fun hl ↦ ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]; intro g hg j
    let U := univ.filter fun i ↦ g i = 1
    have he : EvenUse k U := by
      rw [parity]; intro c; have hh := congrFun hg c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, Pi.zero_apply] at hh
      rw [sum_filter]; convert hh using 1; apply Finset.sum_congr rfl; intro i _
      rcases bitcases (g i) with hi | hi <;> simp [hi]
    rcases bitcases (g j) with hj | hj; · exact hj
    have hj' : j ∈ U := mem_filter.mpr ⟨mem_univ _, hj⟩; rw [H.mp hs U he] at hj'; simp at hj'
  · intro t; obtain ⟨s, hs⟩ := (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hl.rank_matrix) t
    exact ⟨s, (action k s).symm.trans hs⟩

omit [Fintype J] in
private theorem ker_card (k : J → P → A) : Nat.card (incidence k).mulVecLin.ker =
    2 ^ (Fintype.card (P × A) - (incidence k).rank) := by
  let L := (incidence k).mulVecLin
  have hr := L.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hr
  have hd : Module.finrank F L.ker = Fintype.card (P × A) - (incidence k).rank := by
    rw [← Matrix.finrank_range_mulVecLin (incidence k)]
    change Module.finrank F L.ker = Fintype.card (P × A) - Module.finrank F L.range
    omega
  rw [Module.natCard_eq_pow_finrank (K := F), hd, Nat.card_eq_fintype_card, ZMod.card]

open scoped Classical in
/-- **Exact finite joint law.** For $m$ position/character cells and incidence rank $r$,
exactly $2^r$ output patterns occur. Each compatible target has $2^{m-r}$ seeds and mass
$2^{-r}$ under uniform cell bits. Every incompatible target has zero seeds and mass zero.
Repeated keys, no requests and unused cells obey the same formula.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, proves fixed-key uniformity for polynomial tables. The ranks,
support and masses here concern the tabulation incidence map. -/
public theorem joint (k : J → P → A) (t : J → F) :
    let r := (incidence k).rank
    let n := Fintype.card (P × A)
    let fits := ∀ U, EvenUse k U → ∑ j ∈ U, t j = 0
    let C := (univ.filter fun s ↦ hash k s = t).card
    Nat.card (incidence k).mulVecLin.range = 2 ^ r ∧ C = (if fits then 2 ^ (n - r) else 0) ∧
      (C : ℚ) / Fintype.card (P × A → F) = if fits then 1 / (2 : ℚ) ^ r else 0 := by
  classical
  intro r n fits C
  refine ⟨?_, ?_⟩
  · rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, ZMod.card,
      Matrix.finrank_range_mulVecLin] <;> rfl
  have hc : C = if fits then 2 ^ (n - r) else 0 := by
    by_cases h : fits
    · obtain ⟨s, hs⟩ := (compatibility k t).mpr h
      let L := (incidence k).mulVecLin
      have he : {u // hash k u = t} ≃ L.ker :=
        { toFun := fun u ↦ ⟨u.val - s, by
            change L (u.val - s) = 0; rw [map_sub, action, action, u.2, hs, sub_self]⟩
          invFun := fun v ↦ ⟨v.val + s, by
            rw [← action, map_add]; change L v.val + L s = t; rw [v.2, action, hs, zero_add]⟩
          left_inv := fun u ↦ Subtype.ext (sub_add_cancel ..)
          right_inv := fun v ↦ Subtype.ext (add_sub_cancel_right ..) }
      rw [ite_eq_left h, ← ker_card k, ← Nat.card_congr he,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    · have hem : (univ.filter fun s ↦ hash k s = t) = ∅ :=
        filter_eq_empty_iff.mpr fun s _ he ↦ h ((compatibility k t).mp ⟨s, he⟩)
      simp [C, hem, h]
  refine ⟨hc, ?_⟩; rw [hc, Fintype.card_fun, ZMod.card]; split_ifs with h
  · have hpow : n - r + r = n := Nat.sub_add_cancel (incidence k).rank_le_card_width
    push_cast; change (2 : ℚ) ^ (n - r) / 2 ^ n = 1 / 2 ^ r
    nth_rw 2 [← hpow]; rw [pow_add]; field_simp
  · simp

open scoped Classical in
/-- **Joint uniformity iff row independence.** Uniformly random cells on the finite table
give each binary assignment on the requested indices probability $2^{-|J|}$ exactly when
the incidence rows are independent. This applies to a prescribed list by taking $J$ to
be its type of positions, even if two positions ask the same key.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, specifies fixed-coordinate uniformity. The equivalence here
identifies exactly which tabulation query lists pass that test. -/
public theorem uniform_iff (k : J → P → A) :
    (∀ t : J → F, ((univ.filter fun s ↦ hash k s = t).card : ℚ) / Fintype.card (P × A → F) =
      1 / (2 : ℚ) ^ Fintype.card J) ↔ LinearIndependent F (incidence k).row := by
  classical
  rw [← (criterion k).2]; constructor
  · intro h t; by_contra hn
    have h0 : (univ.filter fun s ↦ hash k s = t) = ∅ :=
      filter_eq_empty_iff.mpr fun s _ he ↦ hn ⟨s, he⟩
    have hz := h t; simp [h0] at hz; exact (by positivity : (2 : ℚ) ^ Fintype.card J ≠ 0) hz.symm
  · intro onto t; have hr := ((criterion k).2.mp onto).rank_matrix
    have hh := (joint k t).2.2
    rw [ite_eq_left ((compatibility k t).mp (onto t)), hr] at hh; exact hh

omit [Fintype P] [Fintype J] [Fintype A] in
private theorem short_empty [Finite A] [Nonempty P] (k : J → P → A) (hk : Function.Injective k)
    (U : Finset J) (hle : U.card ≤ 3) (hu : EvenUse k U) : U = ∅ := by
  classical
  let := Fintype.ofFinite A
  by_contra hn
  obtain ⟨i⟩ := ‹Nonempty P›
  have ev := even_sum (s := univ) _ (fun a _ ↦ hu i a)
  have cnt : (∑ a, (U.filter fun j ↦ k j i = a).card) = U.card := by
    simpa using sum_card_fiberwise_eq_card_filter U univ (fun j ↦ k j i)
  have h2 : U.card = 2 := by
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    rw [cnt, Nat.even_iff] at ev; omega
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp h2
  obtain ⟨a, ha⟩ := Function.ne_iff.mp (hk.ne huv)
  have hh := hu a (k u a)
  have he : ({u, v} : Finset J).filter (fun j ↦ k j a = k u a) = {u} := by ext j; simp; grind
  rw [he, card_singleton] at hh; exact (by decide : ¬Even 1) hh

open scoped Classical in
/-- **Three distinct keys suffice for uniformity.** For any nonempty finite position set
and finite character alphabet, all lists of at most three distinct tuple keys have fully
uniform independent binary outputs.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, for limited independence.
M. Pătraşcu and M. Thorup, *The Power of Simple Tabulation Hashing*, arXiv:1011.5200v2, §1, p. 2,
and §6.1, p. 33, for the 3-independence of simple tabulation (not read; unverified), which they
attribute to M. N. Wegman and J. L. Carter, *New classes and applications of hash functions*, J.
Comput. System Sci. 22(3) (1981) (not read; unverified). -/
public theorem three [Nonempty P] (k : J → P → A) (hk : Function.Injective k)
    (hJ : Fintype.card J ≤ 3) (t : J → F) :
    ((univ.filter fun s ↦ hash k s = t).card : ℚ) / Fintype.card (P × A → F) =
      1 / (2 : ℚ) ^ Fintype.card J := by
  classical
  apply (uniform_iff k).mpr _ t; apply (criterion k).2.mp; apply (criterion k).1.mpr
  exact fun U hU ↦ short_empty k hk U ((card_le_univ U).trans hJ) hU

omit [Fintype A] in
/-- **Four-key dichotomy.** At four distinct tuple keys on a nonempty set of positions,
every output pattern on the four keys has a seed unless the four rows together use every
cell evenly. In that case a pattern has a seed exactly when its four outputs XOR to zero.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, for joint uniformity.
M. Pătraşcu and M. Thorup, *The Power of Simple Tabulation Hashing*, arXiv:1011.5200v2, abstract,
p. 1, for the failure of 4-independence of simple tabulation (not read; unverified). Pătraşcu and
Thorup, §6.1, p. 34, split four distinct keys the same way: a key with a position-character that
no other key uses hashes independently of the other three; otherwise each position carries one
character in all four keys, or two characters in two keys each (not read; unverified). -/
public theorem quartet [Finite A] [Nonempty P] (k : J → P → A) (hk : Function.Injective k)
    (hJ : Fintype.card J = 4) (t : J → F) :
    (∃ s, hash k s = t) ↔ (EvenUse k univ → ∑ j, t j = 0) := by
  classical
  rw [compatibility]; constructor
  · intro h; exact h univ
  · intro h U hu; by_cases he : U = univ
    · subst U; exact h hu
    · have lt := card_lt_card (ssubset_of_subset_of_ne (subset_univ U) he)
      rw [card_univ, hJ] at lt; rw [short_empty k hk U (by omega) hu]; simp

open scoped Classical in
/-- **Independent word bits.** Store $d$ independently sampled binary planes on the same
position/character cells. A prescribed word per queried key is stored here as its $d$ bit
vectors. If every plane obeys all even-cell parity checks, the joint word mass is
$2^{-dr}$ at incidence rank $r$; a failed check in any plane gives zero. Zero width is allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64, permits an output alphabet larger than binary. This word-valued
extension factors over independent tabulation planes. -/
public theorem words (k : J → P → A) (d : ℕ) (t : Fin d → J → F) :
    let r := (incidence k).rank
    ((univ.filter fun s : Fin d → P × A → F ↦ ∀ i, hash k (s i) = t i).card : ℚ) /
      Fintype.card (Fin d → P × A → F) =
      if ∀ i U, EvenUse k U → ∑ j ∈ U, t i j = 0 then 1 / (2 : ℚ) ^ (d * r) else 0 := by
  classical
  intro r
  let T (i : Fin d) := univ.filter fun s ↦ hash k s = t i
  have he : (univ.filter fun s : Fin d → P × A → F ↦ ∀ i, hash k (s i) = t i) =
      Fintype.piFinset T := by
    ext; simp [T, Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset, Nat.cast_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    ← Fin.prod_const d (Fintype.card (P × A → F) : ℚ), ← prod_div_distrib]
  have H (i : Fin d) := (joint k (t i)).2.2
  change (∏ i, ((univ.filter fun s ↦ hash k s = t i).card : ℚ) / Fintype.card (P × A → F)) = _
  simp_rw [H]; split_ifs with h
  · simp_rw [ite_eq_left (h _)]; simp [pow_mul, r, mul_comm d]
  · push Not at h; obtain ⟨i, U, hu, ht⟩ := h
    exact prod_eq_zero (mem_univ i) (ite_eq_right (fun h ↦ ht (h U hu)))

omit [Fintype A] [DecidableEq A] in
/-- **Rectangle parity.** Index four tuple keys by two bits. If each position depends on
only the first bit, only the second, or neither, their four hash values XOR to zero for
*every* cell table.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, for four-wise independence.
M. Pătraşcu and M. Thorup, *The Power of Simple Tabulation Hashing*, arXiv:1011.5200v2, abstract,
p. 1, for the failure of 4-independence of simple tabulation (not read; unverified). Pătraşcu and
Thorup, §6.3, p. 37, use the same cancellation for four keys whose positions each split two
against two: the entries cancel at each position, and the four hash codes XOR to zero (not read;
unverified). -/
public theorem rectangle (k : Bool × Bool → P → A) (s : P × A → F)
    (sep : ∀ i, (∀ a b, k (a, b) i = k (a, false) i) ∨ (∀ a b, k (a, b) i = k (false, b) i)) :
    ∑ j, hash k s j = 0 := by
  simp only [hash]; rw [sum_comm]; apply sum_eq_zero; intro i _
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; rcases sep i with h | h
  · simp only [h true true, h false true, CharTwo.add_self_eq_zero]
  · simp only [h true true, h true false, CharTwo.add_self_eq_zero]

end MathlibExt.Probability.TabulationHashLaw
