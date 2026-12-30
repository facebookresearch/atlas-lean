/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.Combinatorics.Words.RelativePositionFrequency
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.TFAE

/-!
# Letter frequencies and position growth in binary words

For an infinite binary word in which both letters occur infinitely often and $0 < d < 1$,
the frequency of $b$ being $d$ is equivalent to the frequency of $a$ being $1-d$ and to
each letter's normalized occurrence position tending to the reciprocal of its frequency.

For a fixed point of a primitive binary substitution, a positive incidence-matrix eigenvector
determines the frequency of $a$. The proof contracts the letter-count discrepancy normalized by a
positive left eigenvector, with a bounded error at incomplete blocks.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, pp. 1–36,
  Theorem 30 and Lemma 28(a), p. 14.
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf
* The complementary-count argument follows `tendsto_relativePosition_div_of_frequency` in
  `MathlibExt.Combinatorics.Words.RelativePositionFrequency`, which also proves Lemma 28.
-/

namespace MetaMathlibExt

open Filter Topology in
/-- **Letter frequencies and the growth of the position functions.** Let $w$ be an infinite
binary word over the letters $a$ and $b$ in which both letters occur infinitely often, and let
$0 < d < 1$. For a letter $\alpha$, let $\#_\alpha(m)$ be the number of letters $\alpha$ among the
first $m$ letters of $w$, and let $p_\alpha(n)$ be the position (counting from $0$) of the $n$-th
occurrence of $\alpha$ in $w$. Then the following are equivalent: $\#_b(m)/m \to d$ as
$m \to \infty$; $\#_a(m)/m \to 1 - d$; $p_b(n)/n \to 1/d$ as $n \to \infty$;
$p_a(n)/n \to 1/(1 - d)$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 30
(`jis-2025-25.1.5-thm-30`). -/
public theorem letter_frequency_tfae {w : ℕ → Bool} (hw : BothLettersInfinite w) {d : ℝ}
    (hd₀ : 0 < d) (hd₁ : d < 1) :
    [Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 d),
      Tendsto (fun m : ℕ => (letterCount w true m : ℝ) / m) atTop (𝓝 (1 - d)),
      Tendsto (fun n : ℕ => (letterPosition w false n : ℝ) / n) atTop (𝓝 (1 / d)),
      Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 (1 / (1 - d)))].TFAE := by
  have hsum : ∀ᶠ m : ℕ in atTop,
      (letterCount w true m : ℝ) / m + (letterCount w false m : ℝ) / m = 1 := by
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
    have hcount : letterCount w true m + letterCount w false m = m := by
      simpa [letterCount] using
        (Finset.range m).card_filter_add_card_filter_not (fun i => w i = true)
    rw [← add_div, ← Nat.cast_add, hcount, div_self (Nat.cast_ne_zero.mpr hm)]
  tfae_have 1 → 2 := fun h =>
    (tendsto_const_nhds.sub h).congr' (hsum.mono fun _ hm => (eq_sub_of_add_eq hm).symm)
  tfae_have 2 → 1 := fun h => by
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_sub_cancel] at h'
    exact h'.congr' (hsum.mono fun _ hm => (eq_sub_of_add_eq' hm).symm)
  tfae_have 1 ↔ 3 :=
    (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw false).1 d hd₀ hd₁.le
  tfae_have 2 ↔ 4 :=
    (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw true).1 (1 - d)
      (sub_pos.mpr hd₁) (sub_le_self _ hd₀.le)
  tfae_finish

section

open Filter Topology

-- On a constant tail, counts and occurrence positions are affine up to index shifts
-- for the tail letter, whereas for the other letter counts stabilise and positions vanish.
private theorem letter_limits_of_constant_tail {w : ℕ → Bool} {b : Bool} {N : ℕ}
    (h : ∀ n ≥ N, w n = b) (α : Bool) :
    Tendsto (fun m : ℕ => (letterCount w α m : ℝ) / m) atTop (𝓝 (if α = b then 1 else 0)) ∧
    Tendsto (fun n : ℕ => (letterPosition w α n : ℝ) / n) atTop
      (𝓝 (if α = b then 1 else 0)) := by
  let c := letterCount w α N
  have hcount (n : ℕ) : letterCount w α (n + N) = c + if α = b then n else 0 := by
    rw [Nat.add_comm n N, letterCount_eq_count, Nat.count_add, ← letterCount_eq_count]
    by_cases hα : α = b
    · rw [ite_eq_left hα, Nat.count_of_forall
        (fun i _ => (h _ (Nat.le_add_right N i)).trans hα.symm)]
    · rw [ite_eq_right hα, Nat.count_of_forall_not
        (fun i _ hi => hα (hi.symm.trans (h _ (Nat.le_add_right N i))))]
  have hratio (a k : ℕ) : Tendsto (fun n : ℕ => ((n + a : ℕ) : ℝ) / (n + k : ℕ))
      atTop (𝓝 1) := by
    simpa only [Nat.cast_add, one_mul, div_self one_ne_zero, add_comm] using
      tendsto_add_mul_div_add_mul_atTop_nhds (a : ℝ) (k : ℝ) 1 one_ne_zero
  by_cases hα : α = b
  · rw [ite_eq_left hα]
    have hcount' (n : ℕ) : letterCount w α (n + N) = n + c := by
      simpa only [ite_eq_left hα, add_comm] using hcount n
    have hpos (n : ℕ) : letterPosition w α (n + (c + 1)) = n + N := by
      rw [← Nat.add_assoc, letterPosition_succ, ← hcount', letterCount_eq_count]
      exact Nat.nth_count ((h _ (Nat.le_add_left N n)).trans hα.symm)
    exact ⟨(tendsto_add_atTop_iff_nat N).mp (by simpa only [hcount'] using hratio c N),
      (tendsto_add_atTop_iff_nat (c + 1)).mp (by simpa only [hpos] using hratio N (c + 1))⟩
  · rw [ite_eq_right hα]
    have hpos (n : ℕ) : letterPosition w α (n + (N + 1)) = 0 := by
      rw [← Nat.add_assoc, letterPosition_succ]
      exact Nat.nth_of_forall_not fun i hi hw =>
        hα (hw.symm.trans (h i ((Nat.le_add_left N n).trans hi)))
    refine ⟨(tendsto_add_atTop_iff_nat N).mp ?_, (tendsto_add_atTop_iff_nat (N + 1)).mp ?_⟩
    · simp only [hcount, ite_eq_right hα, add_zero]
      exact (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).comp (tendsto_add_atTop_nat N)
    · simp only [hpos, Nat.cast_zero, zero_div]
      exact tendsto_const_nhds

/-- **Letter frequencies and position limits for arbitrary infinite binary words.** Let $w$ be a
one-sided infinite word over $\{a,b\}$ and let $0 < d < 1$. For a letter $\alpha$, let
$C_\alpha(m)$ count its occurrences among the first $m$ letters. For $n \ge 1$, let $p_\alpha(n)$
be the zero-based position of its $n$-th occurrence, or $0$ if it has fewer than $n$ occurrences.
Then the following four assertions are equivalent:

* $C_b(m)/m \to d$ as $m \to \infty$;
* $C_a(m)/m \to 1-d$ as $m \to \infty$;
* $p_b(n)/n \to 1/d$ as $n \to \infty$;
* $p_a(n)/n \to 1/(1-d)$ as $n \to \infty$.

Source: [Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
Substitutions* (Theorem 30, p. 14)][coons2025relativeposition] states the equivalence when both
letters occur infinitely often; the extension to words with a letter of finite occurrence is
proved here using the zero-position convention above. -/
public theorem letter_frequency_tfae_all_words {w : ℕ → Bool} {d : ℝ}
    (hd₀ : 0 < d) (hd₁ : d < 1) :
    [Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 d),
      Tendsto (fun m : ℕ => (letterCount w true m : ℝ) / m) atTop (𝓝 (1 - d)),
      Tendsto (fun n : ℕ => (letterPosition w false n : ℝ) / n) atTop (𝓝 (1 / d)),
      Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 (1 / (1 - d)))].TFAE := by
  by_cases hw : BothLettersInfinite w
  · exact letter_frequency_tfae hw hd₀ hd₁
  rw [bothLettersInfinite_iff] at hw
  obtain ⟨b, hb⟩ := not_forall.mp hw
  obtain ⟨N, hN⟩ := (Set.not_infinite.mp hb).bddAbove
  have htail (n : ℕ) (hn : N + 1 ≤ n) : w n = !b := by
    apply Eq.symm (Bool.not_eq_iff.mpr ?_)
    intro he
    exact (Nat.not_le_of_lt hn) (hN (show n ∈ {i | w i = b} from he.symm))
  have hne (α : Bool) (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      (¬ Tendsto (fun m : ℕ => (letterCount w α m : ℝ) / m) atTop (𝓝 x)) ∧
      (¬ Tendsto (fun n : ℕ => (letterPosition w α n : ℝ) / n) atTop (𝓝 (1 / x))) := by
    have hlimits := letter_limits_of_constant_tail htail α
    by_cases hα : α = !b
    · rw [ite_eq_left hα] at hlimits
      have hrecip : (1 : ℝ) < 1 / x := (lt_div_iff₀ hx).mpr (by simpa only [one_mul] using hx')
      exact ⟨fun hc => hx'.ne (tendsto_nhds_unique hc hlimits.1),
        fun hp => hrecip.ne' (tendsto_nhds_unique hp hlimits.2)⟩
    · rw [ite_eq_right hα] at hlimits
      exact ⟨fun hc => hx.ne' (tendsto_nhds_unique hc hlimits.1),
        fun hp => (one_div_pos.mpr hx).ne' (tendsto_nhds_unique hp hlimits.2)⟩
  obtain ⟨hbc, hbp⟩ := hne false d hd₀ hd₁
  obtain ⟨hac, hap⟩ := hne true (1 - d) (sub_pos.mpr hd₁) (sub_lt_self _ hd₀)
  apply List.tfae_of_forall (b := False)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact iff_false_intro hbc
  · exact iff_false_intro hac
  · exact iff_false_intro hbp
  · exact iff_false_intro hap

/-- **Letters in the images of a primitive binary substitution.** Let $\varrho$ be a substitution
on the letters $a, b$ with substitution matrix $M$, where $M_{11} = |\varrho(a)|_a$,
$M_{12} = |\varrho(b)|_a$, $M_{21} = |\varrho(a)|_b$ and $M_{22} = |\varrho(b)|_b$ ($|v|_x$ is
the number of letters $x$ in $v$). If all entries of some power of $M$ are positive, then $a$
occurs in $\varrho(b)$ and $b$ occurs in $\varrho(a)$. -/
public theorem count_pos_of_primitive_substitution (ϱ : Bool → List Bool)
    (hprim : ∃ p, ∀ i j, 0 < ((!![(ϱ true).count true, (ϱ false).count true;
      (ϱ true).count false, (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j) :
    0 < (ϱ false).count true ∧ 0 < (ϱ true).count false := by
  -- If an off-diagonal entry vanished, then every power would be triangular too.
  obtain ⟨p, hp⟩ := hprim
  constructor <;> refine Nat.pos_of_ne_zero fun h => ?_
  · refine (hp 0 1).ne' (Matrix.BlockTriangular.pow (b := OrderDual.toDual) ?_ p (by decide))
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)
  · refine (hp 1 0).ne' (Matrix.BlockTriangular.pow (b := id) ?_ p (by decide))
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)

private theorem bounded_contraction (f e : ℕ → ℝ) (j : ℕ → ℕ) (q B : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ B)
    (hj : Tendsto j atTop atTop) (he : Tendsto e atTop (𝓝 0))
    (hrec : ∀ᶠ n in atTop, f n ≤ q * f (j n) + e n) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (hf n).1
  · intro ε hε
    have hsmall : ∀ᶠ n in atTop, e n ≤ ε * (1 - q) / 2 :=
      (he.eventually (gt_mem_nhds (by positivity : 0 < ε * (1 - q) / 2))).mono
        fun _ hn => hn.le
    have hb (k : ℕ) : ∀ᶠ n in atTop, f n ≤ q ^ k * B + ε / 2 := by
      induction k with
      | zero => exact Eventually.of_forall fun n => by simpa using (hf n).2.trans (by linarith)
      | succ k ih =>
        filter_upwards [hrec, hj.eventually ih, hsmall] with n hn hjn hen
        have hmul := mul_le_mul_of_nonneg_left hjn hq₀
        rw [pow_succ]
        nlinarith
    have hpow : Tendsto (fun k : ℕ => q ^ k * B) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const B
    obtain ⟨k, hk⟩ := ((hpow.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))).exists)
    exact (hb k).mono fun n hn => by linarith

/-- **Letter frequency in a fixed point of a primitive binary substitution.** Let $\varrho$ be a
substitution on the letters $a, b$ with substitution matrix $M$, where $M_{11} = |\varrho(a)|_a$,
$M_{12} = |\varrho(b)|_a$, $M_{21} = |\varrho(a)|_b$ and $M_{22} = |\varrho(b)|_b$ ($|v|_x$ is
the number of letters $x$ in $v$). Suppose that all entries of some power of $M$ are positive, and
let $u > 0$ and $\lambda$ be real numbers with $M (u, 1)^T = \lambda (u, 1)^T$. Let $w$ be a
one-sided infinite word with $\varrho(w) = w$, and let $N_a(n)$ be the number of letters $a$ among
its first $n$ letters. Then $N_a(n)/n \to u/(u + 1)$ as $n \to \infty$.

Source: [Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
Substitutions* (Lemma 32)][coons2025relativeposition] (not read; unverified). -/
public theorem tendsto_letterCount_div_of_primitive_substitution (ϱ : Bool → List Bool)
    (hprim : ∃ p, ∀ i j, 0 < ((!![(ϱ true).count true, (ϱ false).count true;
      (ϱ true).count false, (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j)
    {u c : ℝ} (hu : 0 < u)
    (heig : ((!![(ϱ true).count true, (ϱ false).count true;
      (ϱ true).count false, (ϱ false).count false] :
        Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![u, 1] = c • ![u, 1])
    {w : ℕ → Bool} (hfix : IsSubstitutionImage ϱ w w) :
    Tendsto (fun n : ℕ => (letterCount w true n : ℝ) / n) atTop (𝓝 (u / (u + 1))) := by
  obtain ⟨hb, hg⟩ := count_pos_of_primitive_substitution ϱ hprim
  have heiga : (ϱ true).count true * u + (ϱ false).count true = c * u := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 0
  have heigb : (ϱ true).count false * u + (ϱ false).count false = c := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 1
  have hnonerase (α : Bool) : 0 < (ϱ α).length := by
    apply List.length_pos_iff_ne_nil.mpr
    cases α
    · intro h; simp [h] at hb
    · intro h; simp [h] at hg
  -- A fixed point starts with a letter that occurs in its own image, so the trace is positive.
  have htrace : 0 < (ϱ true).count true + (ϱ false).count false := by
    have hhead : w 0 ∈ ϱ (w 0) := by
      have h := hfix.2 1 0 (by simpa using hnonerase (w 0))
      simp only [List.ofFn_succ, List.ofFn_zero, List.flatMap_singleton] at h
      rw [List.getD_eq_getElem _ _ (hnonerase _)] at h
      exact List.mem_of_getElem h.symm
    have h := List.count_pos_iff.mpr hhead
    cases hw : w 0 <;> rw [hw] at h <;> omega
  let a : ℝ := (ϱ true).count true
  let b : ℝ := (ϱ false).count true
  let s : ℝ := (ϱ true).count false
  let d : ℝ := (ϱ false).count false
  let t : ℝ := b / u
  let v : ℝ := a - s * u
  have hs : 0 < s := Nat.cast_pos.mpr hg
  have ht : 0 < t := div_pos (Nat.cast_pos.mpr hb) hu
  have htu : t * u = b := div_mul_cancel₀ _ hu.ne'
  have hae : a + t = c := by
    apply mul_right_cancel₀ hu.ne'
    change a * u + b = c * u at heiga
    nlinarith [htu]
  have hde : s * u + d = c := heigb
  have hc : 0 < c := by have hd : 0 ≤ d := Nat.cast_nonneg _; nlinarith
  have hv : |v| < c := by
    apply abs_lt.mpr
    have htr : 0 < a + d := by dsimp [a, d]; exact_mod_cast htrace
    dsimp [v]
    constructor <;> nlinarith
  let A (n : ℕ) : ℝ := letterCount w true n
  let B (n : ℕ) : ℝ := letterCount w false n
  let D (n : ℕ) := A n - u * B n
  let T (n : ℕ) := s * A n + t * B n
  let source (n : ℕ) := List.ofFn fun i : Fin n => w i
  let image (n : ℕ) := (source n).flatMap ϱ
  let ℓ (n : ℕ) := (image n).length
  have hsource (n : ℕ) (α : Bool) : (source n).count α = letterCount w α n := by
    induction n with
    | zero => simp [source, letterCount_zero]
    | succ n ih =>
      change (List.ofFn fun i : Fin n => w i).count α = _ at ih
      change (List.ofFn fun i : Fin (n + 1) => w i).count α = _
      rw [List.ofFn_succ']
      simp only [List.concat_eq_append, List.count_append, Fin.val_castSucc, Fin.val_last]
      rw [ih, letterCount_succ]
      cases w n <;> cases α <;> rfl
  have hsum (n : ℕ) : A n + B n = n := by
    dsimp [A, B]
    exact_mod_cast letterCount_true_add_false w n
  have hnonneg (n : ℕ) : 0 ≤ A n ∧ 0 ≤ B n := ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩
  have hbound (n : ℕ) : A n ≤ n ∧ B n ≤ n := by
    have := hsum n
    have := hnonneg n
    constructor <;> linarith
  have hmono (α : Bool) : Monotone (letterCount w α) := by
    intro k n hkn
    simpa only [letterCount, ← Nat.count_eq_card_filter_range] using
      Nat.count_monotone (fun i => w i = α) hkn
  have hdiff (k n : ℕ) (hkn : k ≤ n) :
      0 ≤ A n - A k ∧ A n - A k ≤ (n : ℝ) - k ∧
      0 ≤ B n - B k ∧ B n - B k ≤ (n : ℝ) - k := by
    have ha : A k ≤ A n := Nat.cast_le.mpr (hmono true hkn)
    have hb' : B k ≤ B n := Nat.cast_le.mpr (hmono false hkn)
    have := hsum k
    have := hsum n
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have hstep (n : ℕ) : ℓ (n + 1) = ℓ n + (ϱ (w n)).length := by
    change ((List.ofFn fun i : Fin (n + 1) => w i).flatMap ϱ).length = _
    rw [List.ofFn_succ']
    simp only [List.concat_eq_append, List.flatMap_append, List.flatMap_singleton,
      List.length_append, Fin.val_last, Fin.val_castSucc]
    rfl
  have hzero : ℓ 0 = 0 := by simp [ℓ, image, source]
  have hstrict : StrictMono ℓ := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [hstep]
    exact Nat.lt_add_of_pos_right (hnonerase (w n))
  have himage (n : ℕ) : (List.ofFn fun i : Fin (ℓ n) => w i) = image n := by
    have h (i : Fin (ℓ n)) : w i = (image n)[i] :=
      (hfix.2 n i i.isLt).trans (List.getD_eq_getElem _ _ i.isLt)
    simp only [h]
    exact List.ofFn_getElem
  have hweights (k : Bool → ℕ) (n : ℕ) :
      ((source n).map k).sum = (source n).count true * k true +
        (source n).count false * k false := by
    rw [Finset.sum_list_map_count]
    have h : ∑ x ∈ (source n).toFinset, (source n).count x • k x =
        ∑ x : Bool, (source n).count x • k x := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      simp only [List.mem_toFinset] at hx
      simp [List.count_eq_zero_of_not_mem hx]
    rw [h]
    simp [add_comm]
  have hcuts (α : Bool) (n : ℕ) :
      letterCount w α (ℓ n) = (ϱ true).count α *
        letterCount w true n + (ϱ false).count α *
        letterCount w false n := by
    rw [← hsource]
    change (List.ofFn fun i : Fin (ℓ n) => w i).count α = _
    rw [himage]
    change ((source n).flatMap ϱ).count α = _
    rw [List.count_flatMap]
    simpa only [image, Function.comp_def, hsource, Nat.mul_comm] using
      hweights (fun x => (ϱ x).count α) n
  have hA (n : ℕ) : A (ℓ n) = a * A n + b * B n := by
    dsimp [A, B, a, b]
    exact_mod_cast hcuts true n
  have hB (n : ℕ) : B (ℓ n) = s * A n + d * B n := by
    dsimp [A, B, s, d]
    exact_mod_cast hcuts false n
  have hT (n : ℕ) : T (ℓ n) = c * T n := by
    dsimp [T]
    rw [hA, hB]
    have hleft : s * a + t * s = c * s := by rw [← hae]; ring
    have hright : s * b + t * d = c * t := by
      calc
        s * b + t * d = s * (t * u) + t * d := by rw [htu]
        _ = t * (s * u + d) := by ring
        _ = c * t := by rw [hde]; ring
    calc
      _ = (s * a + t * s) * A n + (s * b + t * d) * B n := by ring
      _ = _ := by rw [hleft, hright]; ring
  have hD (n : ℕ) : D (ℓ n) = v * D n := by
    dsimp [D, v]
    rw [hA, hB]
    have hab : b - u * d = -(a - s * u) * u := by
      change a * u + b = c * u at heiga
      nlinarith [congrArg (fun x => u * x) hde]
    calc
      _ = (a - u * s) * A n + (b - u * d) * B n := by ring
      _ = _ := by rw [hab]; ring
  let j (m : ℕ) := Nat.findGreatest (fun n => ℓ n ≤ m) m
  have hjcuts (m : ℕ) : ℓ (j m) ≤ m ∧ m < ℓ (j m + 1) := by
    refine ⟨Nat.findGreatest_spec (P := fun n => ℓ n ≤ m) (Nat.zero_le m)
      (hzero ▸ Nat.zero_le m), ?_⟩
    apply lt_of_not_ge
    intro h
    exact Nat.findGreatest_is_greatest (P := fun n => ℓ n ≤ m) (Nat.lt_succ_self (j m))
      ((hstrict.id_le (j m + 1)).trans h) h
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨ℓ k, fun m hm => ?_⟩
    exact Nat.le_findGreatest (P := fun n => ℓ n ≤ m) ((hstrict.id_le k).trans hm) hm
  let L : ℕ := (ϱ true).length + (ϱ false).length
  have hgap (m : ℕ) : (m : ℝ) - ℓ (j m) ≤ L := by
    have hlen : (ϱ (w (j m))).length ≤ L := by cases w (j m) <;> dsimp [L] <;> omega
    have h := (hjcuts m).2
    rw [hstep] at h
    have : m ≤ ℓ (j m) + L := by omega
    have hr : (m : ℝ) ≤ (ℓ (j m) : ℝ) + (L : ℝ) := by exact_mod_cast this
    linarith
  let k : ℝ := min s t
  have hk : 0 < k := lt_min hs ht
  have hlower (n : ℕ) : k * n ≤ T n := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left s t) (hnonneg n).1
    have h2 := mul_le_mul_of_nonneg_right (min_le_right s t) (hnonneg n).2
    dsimp [T, k]
    nlinarith [hsum n]
  have hupper (n : ℕ) : T n ≤ (s + t) * n := by
    have h1 := mul_le_mul_of_nonneg_left (hbound n).1 hs.le
    have h2 := mul_le_mul_of_nonneg_left (hbound n).2 ht.le
    dsimp [T]
    nlinarith
  have hTpos (n : ℕ) (hn : 0 < n) : 0 < T n :=
    (mul_pos hk (Nat.cast_pos.mpr hn)).trans_le (hlower n)
  have hDbound (n : ℕ) : |D n| ≤ (1 + u) * n := by
    have h := abs_sub (A n) (u * B n)
    rw [abs_of_nonneg (hnonneg n).1, abs_of_nonneg (mul_nonneg hu.le (hnonneg n).2)] at h
    dsimp [D]
    nlinarith [h, mul_le_mul_of_nonneg_left (hbound n).2 hu.le, (hbound n).1]
  let f (n : ℕ) := |D n| / T n
  let q := |v| / c
  let E := (1 + u) * L
  let e (n : ℕ) := E / (k * n)
  have hq₀ : 0 ≤ q := div_nonneg (abs_nonneg _) hc.le
  have hq₁ : q < 1 := (div_lt_one hc).2 hv
  have hf (n : ℕ) : 0 ≤ f n ∧ f n ≤ (1 + u) / k := by
    have htn : 0 ≤ T n := (mul_nonneg hk.le (Nat.cast_nonneg n)).trans (hlower n)
    refine ⟨div_nonneg (abs_nonneg _) htn, ?_⟩
    cases n with
    | zero =>
      have hzeroD : D 0 = 0 := by simp [D, A, B, letterCount_zero]
      change |D 0| / T 0 ≤ (1 + u) / k
      rw [hzeroD, abs_zero, zero_div]
      exact div_nonneg (by linarith) hk.le
    | succ n =>
      apply (div_le_iff₀ (hTpos _ (Nat.succ_pos n))).2
      have h1 := hDbound (n + 1)
      have h2 := mul_le_mul_of_nonneg_left (hlower (n + 1))
        (by positivity : 0 ≤ (1 + u) / k)
      have heq : (1 + u) / k * (k * (n + 1 : ℕ)) = (1 + u) * (n + 1 : ℕ) := by
        field_simp
      rw [heq] at h2
      exact h1.trans h2
  have he : Tendsto e atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (E / k)
    simpa only [mul_zero, zero_mul, e, div_mul_eq_div_div, div_eq_mul_inv, mul_inv_rev,
      mul_comm, mul_left_comm, mul_assoc, Function.comp_apply] using h
  have hrec : ∀ᶠ m in atTop, f m ≤ q * f (j m) + e m := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), tendsto_atTop.1 hj 1] with m hm hjm
    have hdist := hdiff (ℓ (j m)) m (hjcuts m).1
    have herr : |D m - D (ℓ (j m))| ≤ E := by
      have h := abs_sub (A m - A (ℓ (j m))) (u * (B m - B (ℓ (j m))))
      rw [abs_of_nonneg hdist.1, abs_of_nonneg (mul_nonneg hu.le hdist.2.2.1)] at h
      have h1 := mul_le_mul_of_nonneg_left hdist.2.2.2 hu.le
      have h2 := mul_le_mul_of_nonneg_left (hgap m) (by positivity : 0 ≤ 1 + u)
      have heq : D m - D (ℓ (j m)) =
          (A m - A (ℓ (j m))) - u * (B m - B (ℓ (j m))) := by dsimp [D]; ring
      rw [heq]
      dsimp [E]
      nlinarith [hdist.2.1]
    have hnum : |D m| ≤ |v| * |D (j m)| + E := by
      have h := abs_add_le (D (ℓ (j m))) (D m - D (ℓ (j m)))
      rw [hD] at herr
      rw [add_sub_cancel, hD, abs_mul] at h
      linarith
    have hden : c * T (j m) ≤ T m := by
      rw [← hT]
      dsimp [T]
      have h1 := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (hmono true (hjcuts m).1) : A (ℓ (j m)) ≤ A m) hs.le
      have h2 := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (hmono false (hjcuts m).1) : B (ℓ (j m)) ≤ B m) ht.le
      linarith
    have hterm : |v| * |D (j m)| ≤ q * f (j m) * T m := by
      have h := mul_le_mul_of_nonneg_left hden (mul_nonneg hq₀ (hf (j m)).1)
      have heq : q * f (j m) * (c * T (j m)) = |v| * |D (j m)| := by
        dsimp [q, f]
        field_simp [(hTpos (j m) hjm).ne', hc.ne']
      rw [heq] at h
      exact h
    have heterm : E ≤ e m * T m := by
      have hE : 0 ≤ E := by dsimp [E]; positivity
      have hen : 0 ≤ e m := div_nonneg hE (mul_nonneg hk.le (Nat.cast_nonneg m))
      have h := mul_le_mul_of_nonneg_left (hlower m) hen
      have heq : e m * (k * m) = E := by
        dsimp [e]
        exact div_mul_cancel₀ _ (mul_ne_zero hk.ne' (Nat.cast_ne_zero.mpr hm.ne'))
      rw [heq] at h
      exact h
    apply (div_le_iff₀ (hTpos m hm)).2
    nlinarith
  have hfzero := bounded_contraction f e j q ((1 + u) / k) hq₀ hq₁ hf hj he hrec
  have hdis : Tendsto (fun n : ℕ => D n / n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _
      (by simpa only [mul_zero] using hfzero.const_mul (s + t))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).2
    have h := mul_le_mul_of_nonneg_left (hupper n) (hf n).1
    have heq : f n * T n = |D n| := div_mul_cancel₀ _ (hTpos n hn).ne'
    rw [heq] at h
    nlinarith
  have hfreq := (hdis.add_const u).div_const (u + 1)
  have heqfreq : (fun n : ℕ => (D n / n + u) / (u + 1)) =ᶠ[atTop]
      (fun n : ℕ => (letterCount w true n : ℝ) / n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change (D n / n + u) / (u + 1) = A n / n
    dsimp [D]
    field_simp [hn.ne', (by positivity : (u + 1 : ℝ) ≠ 0)]
    nlinarith [hsum n]
  simpa only [zero_add] using hfreq.congr' heqfreq

end

end MetaMathlibExt
