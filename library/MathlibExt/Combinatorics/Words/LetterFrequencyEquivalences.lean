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
    cases α
    · exact hb.trans_le List.count_le_length
    · exact hg.trans_le List.count_le_length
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
    rw [add_mul, htu]
    exact heiga
  have hde : s * u + d = c := heigb
  have hv : |v| < c := by
    have htr : 0 < a + d := by dsimp [a, d]; exact_mod_cast htrace
    dsimp [v]
    exact abs_lt.mpr ⟨by linarith only [htr, hde], by linarith only [hae, ht, mul_pos hs hu]⟩
  have hc : 0 < c := (abs_nonneg v).trans_lt hv
  let A (n : ℕ) : ℝ := letterCount w true n
  let B (n : ℕ) : ℝ := letterCount w false n
  let D (n : ℕ) := A n - u * B n
  let T (n : ℕ) := s * A n + t * B n
  have hsum (n : ℕ) : A n + B n = n := by
    dsimp [A, B]
    exact_mod_cast letterCount_true_add_false w n
  have hmono (α : Bool) : Monotone (fun n => (letterCount w α n : ℝ)) := by
    simp_rw [letterCount_eq_count]
    exact Nat.mono_cast.comp (Nat.count_monotone _)
  have hTmono : Monotone T := ((hmono true).const_mul hs.le).add ((hmono false).const_mul ht.le)
  -- The same discrepancy estimate applies to a whole prefix and to its last partial block.
  have hdiff {i n : ℕ} (hin : i ≤ n) : |D n - D i| ≤ (1 + u) * ((n : ℝ) - i) := by
    have ha : A i ≤ A n := hmono true hin
    have hb' : B i ≤ B n := hmono false hin
    rw [← hsum n, ← hsum i]
    dsimp [D]
    apply abs_le.mpr
    constructor <;> linarith only [ha, hb', mul_le_mul_of_nonneg_left ha hu.le,
      mul_le_mul_of_nonneg_left hb' hu.le]
  -- At the nth cut the prefix consists of exactly the first n substitution blocks.
  let image (n : ℕ) := (List.ofFn fun i : Fin n => w i).flatMap ϱ
  let ℓ (n : ℕ) := (image n).length
  have hstep (n : ℕ) : image (n + 1) = image n ++ ϱ (w n) := by
    simp only [image, List.ofFn_succ', List.concat_eq_append, List.flatMap_append,
      List.flatMap_singleton, Fin.val_last, Fin.val_castSucc]
  have hcount (α : Bool) (n : ℕ) : letterCount w α (ℓ n) = (image n).count α := by
    have himage : (List.range (ℓ n)).map w = image n := by
      refine List.ext_getElem (by simp [ℓ]) ?_
      intro i _ hi
      simpa using (hfix.2 n i hi).trans (List.getD_eq_getElem _ _ hi)
    rw [← himage, letterCount_eq_count]
    simp [Nat.count, List.count_eq_countP, Function.comp_def, Bool.beq_eq_decide_eq]
  have hcuts (α : Bool) (n : ℕ) :
      letterCount w α (ℓ n) = (ϱ true).count α * letterCount w true n +
        (ϱ false).count α * letterCount w false n := by
    rw [hcount]
    induction n with
    | zero => simp [image, letterCount_zero]
    | succ n ih =>
      rw [hstep, List.count_append, ih, letterCount_succ, letterCount_succ]
      cases w n <;> simp [Nat.mul_add, add_assoc, add_left_comm, add_comm]
  have hA (n : ℕ) : A (ℓ n) = a * A n + b * B n := by
    dsimp [A, B, a, b]
    exact_mod_cast hcuts true n
  have hB (n : ℕ) : B (ℓ n) = s * A n + d * B n := by
    dsimp [A, B, s, d]
    exact_mod_cast hcuts false n
  -- At cuts the discrepancy scales by v and the weighted length by c, with |v| < c.
  have hscale (n : ℕ) : D (ℓ n) = v * D n ∧ T (ℓ n) = c * T n := by
    dsimp [D, T, v]
    rw [hA, hB, eq_sub_of_add_eq hae, ← htu, eq_sub_of_add_eq' hde]
    constructor <;> ring
  -- Cut just before the unfinished block, whose length is bounded independently of m.
  have hlength (n : ℕ) : ℓ (n + 1) = ℓ n + (ϱ (w n)).length := by
    simp only [ℓ, hstep, List.length_append]
  have hstrict : StrictMono ℓ := strictMono_nat_of_lt_succ fun n => by
    rw [hlength]
    exact Nat.lt_add_of_pos_right (hnonerase (w n))
  have hzero (m : ℕ) : ℓ 0 ≤ m := by simp [ℓ, image]
  choose j _ hle hlt using fun m => hstrict.tendsto_atTop.exists_le_lt_succ (hzero m)
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun k => (eventually_ge_atTop (ℓ k)).mono fun m hm => ?_
    exact Nat.le_of_lt_succ (hstrict.lt_iff_lt.mp (hm.trans_lt (hlt m)))
  let L : ℕ := (ϱ true).length + (ϱ false).length
  have hgap (m : ℕ) : (m : ℝ) - ℓ (j m) ≤ L := by
    have hlen : (ϱ (w (j m))).length ≤ L := by cases w (j m) <;> dsimp [L] <;> omega
    have h := hlt m
    rw [hlength] at h
    apply sub_le_iff_le_add'.mpr
    exact_mod_cast h.le.trans (Nat.add_le_add_left hlen _)
  -- Bound T between two positive multiples of the prefix length to control both ratios.
  let k : ℝ := min s t
  have hk : 0 < k := lt_min hs ht
  have hlower (n : ℕ) : k * n ≤ T n := by
    rw [← hsum n, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left s t) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right s t) (Nat.cast_nonneg _))
  have hupper (n : ℕ) : T n ≤ (s + t) * n := by
    rw [← hsum n, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht.le) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hs.le) (Nat.cast_nonneg _))
  have hTpos (n : ℕ) (hn : 0 < n) : 0 < T n :=
    (mul_pos hk (Nat.cast_pos.mpr hn)).trans_le (hlower n)
  let f (n : ℕ) := |D n| / T n
  let q := |v| / c
  let E := (1 + u) * L
  let e (n : ℕ) := E / T n
  have hq₀ : 0 ≤ q := div_nonneg (abs_nonneg _) hc.le
  have hq₁ : q < 1 := (div_lt_one hc).2 hv
  have hf (n : ℕ) : 0 ≤ f n ∧ f n ≤ (1 + u) / k := by
    have htn := (mul_nonneg hk.le (Nat.cast_nonneg n)).trans (hlower n)
    have hbound : 0 ≤ (1 + u) / k := by positivity
    refine ⟨div_nonneg (abs_nonneg _) htn, div_le_of_le_mul₀ htn hbound ?_⟩
    calc
      |D n| ≤ (1 + u) * n := by
        simpa [D, A, B, letterCount_zero] using hdiff (Nat.zero_le n)
      _ = (1 + u) / k * (k * n) := by rw [← mul_assoc, div_mul_cancel₀ _ hk.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlower n) hbound
  have he : Tendsto e atTop (𝓝 0) :=
    (tendsto_atTop_mono hlower (tendsto_natCast_atTop_atTop.const_mul_atTop hk)).const_div_atTop E
  have hrec : ∀ᶠ m in atTop, f m ≤ q * f (j m) + e m := by
    filter_upwards [hj.eventually (eventually_gt_atTop 0)] with m hm
    have hpos := hTpos (ℓ (j m)) (hm.trans_le (hstrict.id_le _))
    have hden := hTmono (hle m)
    have herr : |D m - D (ℓ (j m))| ≤ E :=
      (hdiff (hle m)).trans (mul_le_mul_of_nonneg_left (hgap m) (by positivity))
    calc
      f m ≤ (|D (ℓ (j m))| + E) / T m :=
        div_le_div_of_nonneg_right
          (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans herr)) (hpos.le.trans hden)
      _ ≤ f (ℓ (j m)) + e m := by
        rw [add_div]
        exact add_le_add_left (div_le_div_of_nonneg_left (abs_nonneg _) hpos hden) _
      _ = q * f (j m) + e m := by
        obtain ⟨hD, hT⟩ := hscale (j m)
        simp only [f, q, hD, hT, abs_mul, mul_div_mul_comm]
  have hfzero := bounded_contraction f e j q ((1 + u) / k) hq₀ hq₁ hf hj he hrec
  have hdis : Tendsto (fun n : ℕ => D n / n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _
      (by simpa only [zero_mul] using hfzero.mul_const (s + t))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have heq : f n * T n = |D n| := div_mul_cancel₀ _ (hTpos n hn).ne'
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
      div_le_iff₀ (Nat.cast_pos.mpr hn), ← heq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hupper n) (hf n).1
  have hfreq := (hdis.add_const u).div_const (u + 1)
  have heqfreq : (fun n : ℕ => (D n / n + u) / (u + 1)) =ᶠ[atTop]
      (fun n : ℕ => (letterCount w true n : ℝ) / n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change (D n / n + u) / (u + 1) = A n / n
    dsimp [D]
    field_simp [hn.ne', (by positivity : (u + 1 : ℝ) ≠ 0)]
    rw [← hsum n]
    ring
  simpa only [zero_add] using hfreq.congr' heqfreq

end

end MetaMathlibExt
