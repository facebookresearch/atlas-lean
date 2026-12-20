/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint law of two maximum registers reading the same finite random table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan discusses static hashing and asks about
estimating a stream frequency moment. The exact joint law of maximum registers for overlapping
distinct-key sets is derived here; no general performance claim for a cardinality estimator is
made.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Probability.MaximumRegisterOverlapLaw

open Finset

/-- **Uniform finite event mass.** Count the satisfying outcomes and divide by the alphabet
size, used below on nonempty finite word alphabets and on finite function tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67, considers a random function. This counting convention specifies the fully uniform
table law in the present model. -/
noncomputable def prob {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] : ℝ :=
  (#{x | P x} : ℝ) / Fintype.card X

private lemma prob_congr {X : Type*} [Fintype X] {P Q : X → Prop} [d : DecidablePred P]
    [e : DecidablePred Q] (h : P = Q) : prob P = prob Q := by
  subst Q; rw [Subsingleton.elim d e]

variable {K W : Type*} [DecidableEq K]

/-- **Register value on distinct keys.** For a table from keys to words and a natural-valued
rank, return the maximum rank seen on the finite set, using zero for the empty set.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §3.6, Problem 3.6, pp. 75–76, considers frequency-sensitive signed
counters. Vadhan's chapter notes credit Problem 3.6 to N. Alon, Y. Matias and M. Szegedy, *The space
complexity of approximating the frequency moments*, J. Comput. System Sci. 58 (1999), 137–147, whose
§2.3 F₀ estimator keeps the largest rank seen over a stream; `reg` is that statistic on a finite key
set, with zero for the empty set. -/
def reg (rank : W → ℕ) (S : Finset K) (h : K → W) : ℕ := S.sup fun i ↦ rank (h i)

/-- **Merge, duplicates and reordering.** Concatenating two finite streams takes the maximum
of their register values. More generally any lists with the same membership give the same
register, regardless of multiplicities or order, for each fixed table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 3.6, pp. 75–76, gives stream context only. The merge rule below follows from set union
and pointwise maximum. -/
theorem stream (rank : W → ℕ) (u v : List K) (h : K → W) :
    reg rank (u++v).toFinset h = max (reg rank u.toFinset h) (reg rank v.toFinset h) ∧
      ((∀ k, k ∈ u ↔ k ∈ v) → reg rank u.toFinset h = reg rank v.toFinset h) := by
  refine ⟨by simp [reg,sup_union],fun he ↦ ?_⟩; congr 1; ext; simpa using he _

variable [Fintype K] [Fintype W] [Nonempty W]

omit [Nonempty W] in
open scoped Classical in
private lemma rectangle (C : K → Finset W) : prob (fun h : K → W ↦ ∀ i, h i ∈ C i) =
    ∏ i, ((C i).card : ℝ) / Fintype.card W := by
  classical
  have he : univ.filter (fun h : K → W ↦ ∀ i, h i ∈ C i) = Fintype.piFinset C := by ext; simp
  rw [prob,he,Fintype.card_piFinset,Nat.cast_prod, Fintype.card_fun, Nat.cast_pow, prod_div_distrib]
  simp

/-- **Joint cumulative law on a shared table.** For finite keys and nonempty finite words,
the sets of keys unique to each register contribute their own rank CDF factors; the shared
keys contribute the CDF at the smaller threshold, exactly once per distinct key. Both cutoffs
are natural numbers so the convention for the empty register gives CDF one at every cutoff.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, discusses hashing for set membership. This joint maximum law is a distinct
finite-table calculation, not a pairwise-independence bound. -/
theorem joint (rank : W → ℕ) (A B : Finset K) (r s : ℕ) :
    let F := fun t ↦ prob (fun x ↦ rank x ≤ t)
    prob (fun h ↦ reg rank A h ≤ r ∧ reg rank B h ≤ s) =
      F r ^ (A \ B).card * F s ^ (B \ A).card * F (min r s) ^ (A ∩ B).card := by
  classical
  intro F; let D t := univ.filter fun x ↦ rank x ≤ t
  let C i := if i ∈ A then (if i ∈ B then D (min r s) else D r) else (if i ∈ B then D s else univ)
  have he : (fun h ↦ reg rank A h ≤ r ∧ reg rank B h ≤ s) = (fun h ↦ ∀ i, h i ∈ C i) := by
    funext h; simp only [reg,Finset.sup_le_iff]; apply propext; constructor
    · rintro ⟨ha,hb⟩ i; by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [C,D,a,b] <;> grind
    · intro hh; constructor
      · intro i hi; specialize hh i; by_cases b : i ∈ B <;> simp_all [C,D]
      · intro i hi; specialize hh i; by_cases a : i ∈ A <;> simp_all [C,D]
  have factor i : ((C i).card : ℝ) / Fintype.card W =
      ((if i ∈ A \ B then F r else 1) * (if i ∈ B \ A then F s else 1)) *
        (if i ∈ A ∩ B then F (min r s) else 1) := by
    by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [C,F,D,prob,a,b,Fintype.card_ne_zero]
  rw [prob_congr he, rectangle]; simp_rw [factor]
  simp only [prod_mul_distrib,Finset.prod_ite_mem_eq,prod_const]

/-- **Single register and equal thresholds.** For finite keys and nonempty finite words, the
marginal CDF is the one-key CDF raised to the distinct-key count. At a common threshold the
joint CDF instead uses the size of the union.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, discusses random hashing. These exact powers refer to fully independent
per-key words, with a shared word for each common key. -/
theorem powers (rank : W → ℕ) (A B : Finset K) (r : ℕ) :
    let F := prob (fun x ↦ rank x ≤ r)
    prob (fun h ↦ reg rank A h ≤ r) = F^A.card ∧
      prob (fun h ↦ reg rank A h ≤ r ∧ reg rank B h ≤ r) = F^(A ∪ B).card := by
  intro F
  have marg (S : Finset K) : prob (fun h ↦ reg rank S h ≤ r) = F^S.card := by
    simpa [reg,F] using joint rank S ∅ r 0
  refine ⟨marg A,?_⟩; rw [← marg (A ∪ B)]
  congr 1; funext h; simp [reg,sup_union]

/-- **Independence for arbitrary register events on disjoint keys.** On a fully uniform table
from finite keys to nonempty finite words, disjoint key sets give independent register values,
not just factorization at a chosen threshold. Swapping the table entries off one key set
between two full tables is a measure-preserving bijection.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, discusses random functions for hash tables. This factorization uses disjoint
subsets of one fully independent table, not a collision bound. -/
theorem disjoint_events (rank : W → ℕ) {A B : Finset K} (hd : Disjoint A B)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    prob (fun h ↦ P (reg rank A h) ∧ Q (reg rank B h)) =
      prob (fun h ↦ P (reg rank A h)) * prob (fun h ↦ Q (reg rank B h)) := by
  classical
  let X := K → W
  let mix (h k : X) : X := fun i ↦ if i ∈ A then h i else k i
  let sw (z : X × X) := (mix z.1 z.2, mix z.2 z.1)
  have invol (z : X × X) : sw (sw z) = z := by ext i <;> by_cases h : i ∈ A <;> simp [sw,mix,h]
  have left (h k : X) : reg rank A (mix h k) = reg rank A h := by
    unfold reg; apply sup_congr rfl; intro i hi; simp [mix,hi]
  have right (h k : X) : reg rank B (mix h k) = reg rank B k := by
    unfold reg; apply sup_congr rfl; intro i hi; simp [mix,disjoint_right.mp hd hi]
  let U := univ.filter (fun h : X ↦ P (reg rank A h))
  let V := univ.filter (fun h : X ↦ Q (reg rank B h))
  let S := univ.filter (fun h : X ↦ P (reg rank A h) ∧ Q (reg rank B h))
  have he : (S ×ˢ (univ : Finset X)).card = (U ×ˢ V).card := by
    apply card_nbij' sw sw
    · intro z; simp [sw,S,U,V,left,right]
    · intro z; simp [sw,S,U,V,left,right]
    · intro z _; exact invol z
    · intro z _; exact invol z
  rw [card_product,card_product,card_univ] at he
  change (S.card : ℝ)/Fintype.card X = ((U.card : ℝ)/Fintype.card X) * (V.card/Fintype.card X)
  have hN : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp; exact_mod_cast he

/-- **Sharp dependence criterion.** For finite keys and nonempty finite words, at any threshold
with one-key mass strictly between zero and one, the lower-threshold indicators on overlapping
sets have strictly positive covariance: the joint probability is greater than the product of the
marginal probabilities. Combined with arbitrary-event factorization on disjoint sets, this
detects exactly the overlaps.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76, asks about a second-moment stream counter. This strict threshold
comparison for maxima on shared words is derived here. -/
theorem strict_overlap (rank : W → ℕ) (A B : Finset K) (t : ℕ)
    (ht : prob (fun x ↦ rank x ≤ t) ∈ Set.Ioo 0 1) :
    prob (fun h ↦ reg rank A h ≤ t) * prob (fun h ↦ reg rank B h ≤ t) <
      prob (fun h ↦ reg rank A h ≤ t ∧ reg rank B h ≤ t) ↔ (A ∩ B).Nonempty := by
  rw [(powers rank A B t).1,(powers rank B A t).1,(powers rank A B t).2,← pow_add]
  rw [(pow_right_strictAnti₀ ht.1 ht.2).lt_iff_gt,← card_pos]
  have h := card_union_add_card_inter A B; omega

/-- **Identification from exact threshold laws.** For finite keys, a finite nonempty word
alphabet and an interior one-key CDF value, equality of both marginal CDFs and the
common-threshold joint CDF for two pairs of key sets implies equal distinct counts, union sizes,
and intersection sizes. This is identification from probabilities, not recovery of a count from
one observed maximum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76, studies frequencies. This invertibility uses strictly decreasing
powers of a known CDF value, not that exercise's counter. -/
theorem identify (rank : W → ℕ) (A B C D : Finset K) (t : ℕ)
    (ht : prob (fun x ↦ rank x ≤ t) ∈ Set.Ioo 0 1) :
    let M := fun S ↦ prob (fun h ↦ reg rank S h ≤ t)
    let J := fun S T ↦ prob (fun h ↦ reg rank S h ≤ t ∧ reg rank T h ≤ t)
    M A = M C → M B = M D → J A B = J C D →
      A.card = C.card ∧ B.card = D.card ∧ (A ∪ B).card = (C ∪ D).card ∧
        (A ∩ B).card = (C ∩ D).card := by
  intro M J ha hb hj; let F := prob (fun x ↦ rank x ≤ t)
  have hm (S : Finset K) : M S = F^S.card := (powers rank S ∅ t).1
  have hJ S T : J S T = F^(S ∪ T).card := (powers rank S T t).2
  rw [hm,hm] at ha hb; rw [hJ,hJ] at hj
  have inj : Function.Injective (fun n : ℕ ↦ F^n) := (pow_right_strictAnti₀ ht.1 ht.2).injective
  refine ⟨inj ha,inj hb,inj hj,?_⟩
  have := card_union_add_card_inter A B; have := card_union_add_card_inter C D
  have := inj ha; have := inj hb; have := inj hj; omega

/-- **Saturated leading-zero rank.** A word has $w$ bits in order from the front. Return the
zero-based index of the first true bit, or $w$ if all bits are zero. The zero-width word has
rank zero, and ranks have not been shifted up by one.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §3.5.3, pp. 66–67, discusses hashing into finite tables. Alon,
Matias and Szegedy, J. Comput. System Sci. 58 (1999), §2.3, rank a word by its run of zero bits at
one end; `leading` counts the zero bits from the front. -/
def leading (w : ℕ) (x : Fin w → Bool) : ℕ :=
  (insert w ((univ.filter (fun i ↦ x i)).image Fin.val)).min' ⟨w,mem_insert_self ..⟩

private lemma cutoff (w r : ℕ) (x : Fin w → Bool) : r < leading w x ↔
    r < w ∧ ∀ i : Fin w, i.val ≤ r → x i = false := by
  let T := insert w ((univ.filter (fun i ↦ x i)).image Fin.val)
  apply Iff.trans (Finset.lt_min'_iff T ⟨w,mem_insert_self ..⟩)
  simp only [T,mem_insert,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · intro h; refine ⟨h _ (.inl rfl),?_⟩; intro i hi; cases hx : x i with
    | false => rfl
    | true => exact False.elim (hi.not_gt (h _ (.inr ⟨i,hx,rfl⟩)))
  · rintro ⟨hw,h⟩ j (rfl|⟨i,hi,rfl⟩)
    · exact hw
    · by_contra! hc; simp [h i hc] at hi

/-- **Finite-word CDF with saturation.** For a uniform $w$-bit word the rank CDF at cutoff
$r<w$ is $1-2^{-(r+1)}$; for $r\ge w$ it is one. The tail is a fixed prefix of $r+1$ zeros,
so all-zero words are included at the terminal rank and no infinite-word limit is assumed.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §3.5.3, pp. 66–67, uses uniform finite hash outputs. Alon, Matias
and Szegedy, J. Comput. System Sci. 58 (1999), §2.3, note that a uniform word has rank at least $r$
with probability $2^{-r}$; for $r<w$ the CDF here is the complement of that tail at $r+1$. -/
theorem leading_cdf (w r : ℕ) : prob (fun x ↦ leading w x ≤ r) =
    if r < w then 1 - ((2 : ℝ)^(r+1))⁻¹ else 1 := by
  classical
  split_ifs with hr
  · let S : Finset (Fin w) := Iic ⟨r,hr⟩
    let C (i : Fin w) := if i ∈ S then ({false} : Finset Bool) else univ
    have hS : S.card = r+1 := Fin.card_Iic _
    have eqv : (fun x ↦ r < leading w x) = (fun x ↦ ∀ i, x i ∈ C i) := by
      funext x; rw [cutoff]; simp only [hr,true_and]; apply propext; constructor
      · intro h i; by_cases hi : i ∈ S
        · simpa [C,hi] using h i (show i ≤ (⟨r,hr⟩ : Fin w) from mem_Iic.mp hi)
        · simp [C,hi]
      · intro h i hi; have hm : i ∈ S := mem_Iic.mpr hi; simpa [C,hm] using h i
    have htail : prob (fun x ↦ r < leading w x) = ((2 : ℝ)^(r+1))⁻¹ := by
      have hset : univ.filter (fun x ↦ r < leading w x) = Fintype.piFinset C := by
        ext x; simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
        exact iff_of_eq (congrFun eqv x)
      unfold prob; rw [hset,Fintype.card_piFinset,Nat.cast_prod,Fintype.card_fun,Nat.cast_pow]
      have den : (Fintype.card Bool : ℝ)^Fintype.card (Fin w) =
          ∏ _ : Fin w, (Fintype.card Bool : ℝ) := by simp
      rw [den,← prod_div_distrib]
      have hC i : ((C i).card : ℝ)/Fintype.card Bool =
          if i ∈ S then (2 : ℝ)⁻¹ else 1 := by by_cases hi : i ∈ S <;> simp [C,hi]
      simp_rw [hC]; rw [prod_ite_mem_eq,prod_const,hS,inv_pow]
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin w → Bool)))
      (fun x ↦ leading w x ≤ r)
    simp only [not_le, card_univ] at hsum
    have H : (#{x | leading w x ≤ r} : ℝ) + #{x | r < leading w x} = Fintype.card (Fin w → Bool) :=
      by exact_mod_cast hsum
    rw [← htail]; unfold prob; field_simp; linarith
  · have hh (x : Fin w → Bool) : leading w x ≤ r := le_of_not_gt (fun h ↦ hr ((cutoff ..).mp h).1)
    simp [prob,hh]

omit [Nonempty W] in
/-- **Every joint atom from four CDF values.** With finite keys, finite word alphabet
and the same table in both streams, the mass at $(r,s)$ is a mixed finite difference. Here
$H(i,j)$ uses strict cutoffs, so $H(r+1,s+1)$ is the joint cumulative probability at inclusive
cutoffs $r,s$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, treats random hash tables. The finite difference for the law of two maximum
registers is included here, not attributed to the hash-table bound. -/
theorem atom (rank : W → ℕ) (A B : Finset K) (r s : ℕ) :
    let H := fun i j ↦ prob (fun h ↦ reg rank A h < i ∧ reg rank B h < j)
    prob (fun h ↦ reg rank A h = r ∧ reg rank B h = s) =
      H (r+1) (s+1) + H r s - H r (s+1) - H (r+1) s := by
  intro H; dsimp only [H,prob]; simp only [← add_div,← sub_div]; congr 1
  simp only [← sum_boole (R := ℝ),← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl; intro h _; split_ifs <;> first | omega | norm_num

/-- **Independence iff the key sets are disjoint.** Assume the rank on the nonempty finite
word alphabet has some threshold with CDF strictly between zero and one. Then independence
for all pairs of register events on the common uniform finite table is equivalent to having
no shared keys. A single such threshold suffices for the necessary direction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, pp. 66–67, discusses hashing, not maxima on overlapping streams. This criterion uses the
exact shared-table law above. -/
theorem independent_iff (rank : W → ℕ) (A B : Finset K) {t : ℕ}
    (ht : prob (fun x ↦ rank x ≤ t) ∈ Set.Ioo 0 1) :
    (∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q],
      prob (fun h ↦ P (reg rank A h) ∧ Q (reg rank B h)) =
        prob (fun h ↦ P (reg rank A h)) * prob (fun h ↦ Q (reg rank B h))) ↔ Disjoint A B := by
  constructor
  · intro h; by_contra hd
    have H := (strict_overlap rank A B t ht).mpr (not_disjoint_iff_nonempty_inter.mp hd)
    exact H.ne' (h (· ≤ t) (· ≤ t))
  · intro hd P Q _ _; exact disjoint_events rank hd P Q

end MathlibExt.Probability.MaximumRegisterOverlapLaw
