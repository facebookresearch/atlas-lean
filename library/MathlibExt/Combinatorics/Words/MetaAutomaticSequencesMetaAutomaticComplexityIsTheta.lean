/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.Combinatorics.Words.MetaAutomaticOne
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwo
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log
import MathlibExt.Combinatorics.Words.MetaAutomaticOneDFAO
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Linear factor complexity of the meta-automatic sequences

Upper bounds count factors by their offsets and two adjacent states in iterated uniform blocks.
Lower bounds exclude positive eventual periods using balance and invariance under an even dilation.
A plateau in factor complexity would force eventual periodicity.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Proposition 34 (`jis-2026-26.4.1-prop-34`).
-/

namespace MetaMathlibExt

open Filter Asymptotics

@[expose] public section


private theorem uniform_blocks {q : ℕ} (u : ℕ → Fin q)
    (T : Fin q → ℕ → Fin q)
    (hu : ∀ m d, d < 4 → u (4 * m + d) = T (u m) d) (k : ℕ) :
    ∃ F : Fin q → ℕ → Fin q,
      ∀ m j, j < 4 ^ k → u (4 ^ k * m + j) = F (u m) j := by
  induction k with
  | zero =>
    refine ⟨fun a _ => a, ?_⟩
    intro m j hj
    have : j = 0 := by simpa using hj
    simp [this]
  | succ k ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨fun a j => T (F a (j / 4)) (j % 4), ?_⟩
    intro m j hj
    have hd : j / 4 < 4 ^ k := by rw [pow_succ] at hj; omega
    have he : 4 ^ (k + 1) * m + j = 4 * (4 ^ k * m + j / 4) + j % 4 := by
      rw [pow_succ]
      have h := Nat.div_add_mod j 4
      calc
        4 ^ k * 4 * m + j = 4 * (4 ^ k * m) + j := by ring
        _ = 4 * (4 ^ k * m + j / 4) + j % 4 := by omega
    rw [he, hu _ _ (Nat.mod_lt _ (by decide)), hF _ _ hd]

private theorem uniform_factor_bound {q : ℕ} {B : Type*} [Finite B]
    (u : ℕ → Fin q) (g : Fin q → B)
    (T : Fin q → ℕ → Fin q)
    (hu : ∀ m d, d < 4 → u (4 * m + d) = T (u m) d)
    (n k : ℕ) (hn : n ≤ 4 ^ k) :
    wordFactorComplexity (fun i => g (u i)) n ≤ 4 ^ k * (q * q) := by
  classical
  obtain ⟨F, hF⟩ := uniform_blocks u T hu k
  let cover : Fin (4 ^ k) × Fin q × Fin q → Fin n → B := fun s j =>
    if s.1.val + j.val < 4 ^ k then g (F s.2.1 (s.1.val + j.val))
      else g (F s.2.2 (s.1.val + j.val - 4 ^ k))
  have hcover : InfiniteWord.factorSet (fun i => g (u i)) n ⊆
      cover '' Set.univ := by
    rintro v ⟨i, rfl⟩
    refine ⟨(⟨i % 4 ^ k, Nat.mod_lt _ (pow_pos (by decide) _)⟩, u (i / 4 ^ k),
      u (i / 4 ^ k + 1)), Set.mem_univ _, ?_⟩
    funext j
    dsimp [cover, InfiniteWord.factor]
    have hi := Nat.div_add_mod i (4 ^ k)
    have hr := Nat.mod_lt i (pow_pos (by decide) k : 0 < 4 ^ k)
    split_ifs with h
    · have he : i + j.val = 4 ^ k * (i / 4 ^ k) + (i % 4 ^ k + j.val) := by omega
      rw [he, hF _ _ h]
    · have he : i + j.val =
          4 ^ k * (i / 4 ^ k + 1) + (i % 4 ^ k + j.val - 4 ^ k) := by
        simp only [Nat.mul_add, Nat.mul_one]
        omega
      have hj : i % 4 ^ k + j.val - 4 ^ k < 4 ^ k := by omega
      rw [he, hF _ _ hj]
  calc
    wordFactorComplexity (fun i => g (u i)) n ≤ (cover '' Set.univ).ncard :=
      Set.ncard_le_ncard hcover
    _ ≤ (Set.univ : Set (Fin (4 ^ k) × Fin q × Fin q)).ncard := Set.ncard_image_le
    _ = 4 ^ k * (q * q) := by simp [Nat.card_eq_fintype_card]

private theorem uniform_linear_bound {q : ℕ} {B : Type*} [Finite B]
    (u : ℕ → Fin q) (g : Fin q → B)
    (T : Fin q → ℕ → Fin q)
    (hu : ∀ m d, d < 4 → u (4 * m + d) = T (u m) d)
    (n : ℕ) (hn : 0 < n) :
    wordFactorComplexity (fun i => g (u i)) n ≤ (4 * (q * q)) * n := by
  have h := uniform_factor_bound u g T hu n (Nat.log 4 n + 1)
    (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) n))
  have hp := Nat.pow_log_le_self 4 hn.ne'
  calc
    wordFactorComplexity (fun i => g (u i)) n ≤ 4 ^ (Nat.log 4 n + 1) * (q * q) := h
    _ ≤ (4 * (q * q)) * n := by
      rw [pow_succ]
      calc
        4 ^ Nat.log 4 n * 4 * (q * q) ≤ n * 4 * (q * q) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
        _ = (4 * (q * q)) * n := by ring

private theorem eventual_period_of_complexity_plateau {B : Type*} [Finite B]
    (w : ℕ → B) (n : ℕ)
    (h : wordFactorComplexity w (n + 1) ≤ wordFactorComplexity w n) :
    ∃ p, 0 < p ∧ ∃ N, ∀ i, N ≤ i → w (i + p) = w i := by
  classical
  let pre : (Fin (n + 1) → B) → Fin n → B := fun v j => v j.castSucc
  have hpre (i : ℕ) : pre (InfiniteWord.factor w (n + 1) i) =
      InfiniteWord.factor w n i := rfl
  have himage : pre '' InfiniteWord.factorSet w (n + 1) =
      InfiniteWord.factorSet w n := by
    ext v
    constructor
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, hpre i⟩
    · rintro ⟨i, rfl⟩
      exact ⟨InfiniteWord.factor w (n + 1) i, ⟨i, rfl⟩, hpre i⟩
  have hinj : Set.InjOn pre (InfiniteWord.factorSet w (n + 1)) := by
    refine Set.injOn_of_ncard_image_eq ?_ (InfiniteWord.finite_factorSet w (n + 1))
    have hle := Set.ncard_image_le (f := pre)
      (s := InfiniteWord.factorSet w (n + 1))
    rw [himage] at hle ⊢
    change wordFactorComplexity w n ≤ wordFactorComplexity w (n + 1) at hle
    change wordFactorComplexity w n = wordFactorComplexity w (n + 1)
    omega
  have hnext (i j : ℕ) (he : InfiniteWord.factor w n i = InfiniteWord.factor w n j) :
      InfiniteWord.factor w n (i + 1) = InfiniteWord.factor w n (j + 1) := by
    have hext := hinj ⟨i, rfl⟩ ⟨j, rfl⟩ he
    funext d
    have hd := congrFun hext (⟨d.val + 1, by omega⟩ : Fin (n + 1))
    simpa only [InfiniteWord.factor_apply, Nat.add_assoc, Nat.add_comm 1 d.val] using hd
  let r := wordFactorComplexity w n
  have hcard : (InfiniteWord.factorSet w n).ncard <
      (Set.univ : Set (Fin (r + 1))).ncard := by
    simp [r, wordFactorComplexity]
  obtain ⟨i, _, j, _, hne, he⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to hcard
    (f := fun i : Fin (r + 1) => InfiniteWord.factor w n i.val)
    (fun i _ => ⟨i.val, rfl⟩)
  have hij : i.val ≠ j.val := fun h => hne (Fin.ext h)
  obtain ⟨i, j, hlt, he⟩ : ∃ i j : Fin (r + 1), i.val < j.val ∧
      InfiniteWord.factor w n i.val = InfiniteWord.factor w n j.val := by
    by_cases hlt : i.val < j.val
    · exact ⟨i, j, hlt, he⟩
    · exact ⟨j, i, by omega, he.symm⟩
  refine ⟨j.val - i.val, by omega, i.val, ?_⟩
  have hshift (t : ℕ) : InfiniteWord.factor w n (i.val + t) =
      InfiniteWord.factor w n (j.val + t) := by
    induction t with
    | zero => simpa using he
    | succ t ih => simpa only [Nat.add_assoc] using hnext _ _ ih
  intro a ha
  have hext := hinj ⟨i.val + (a - i.val), rfl⟩
    ⟨j.val + (a - i.val), rfl⟩ (hshift (a - i.val))
  have hbit := congrFun hext (⟨0, by omega⟩ : Fin (n + 1))
  simp only [InfiniteWord.factor_apply, Nat.add_zero] at hbit
  have h1 : i.val + (a - i.val) = a := by omega
  have h2 : j.val + (a - i.val) = a + (j.val - i.val) := by omega
  rw [h1, h2] at hbit
  exact hbit.symm

private theorem complexity_lower_of_no_period {B : Type*} [Finite B]
    (w : ℕ → B)
    (hw : ¬ ∃ p, 0 < p ∧ ∃ N, ∀ i, N ≤ i → w (i + p) = w i)
    (n : ℕ) : n ≤ wordFactorComplexity w n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hs : wordFactorComplexity w n < wordFactorComplexity w (n + 1) := by
      by_contra h
      exact hw (eventual_period_of_complexity_plateau w n (by omega))
    omega

private theorem balanced_dilation_no_period (w : ℕ → Bool) (t : ℕ) (ht : 0 < t)
    (hb : ∀ n, (w (2 * n)).toNat + (w (2 * n + 1)).toNat = 1)
    (hd : ∀ n, 1 ≤ n → w (2 * t * n) = w n) :
    ¬ ∃ p, 0 < p ∧ ∃ N, ∀ i, N ≤ i → w (i + p) = w i := by
  classical
  intro hex
  let p := Nat.find hex
  obtain ⟨hp, N, hper⟩ := Nat.find_spec hex
  change 0 < p at hp
  change ∀ i, N ≤ i → w (i + p) = w i at hper
  have hmin (d : ℕ) (hdp : 0 < d) (hpd : ∃ N, ∀ i, N ≤ i → w (i + d) = w i) :
      p ≤ d := Nat.find_min' hex ⟨hdp, hpd⟩
  have hm (i k : ℕ) (hi : N ≤ i) : w (i + k * p) = w i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih]
  have hodd : p % 2 = 1 := by
    by_contra ho
    have heven : p = 2 * (p / 2) := by omega
    have hsmall : ∃ M, ∀ i, M ≤ i → w (i + p / 2) = w i := by
      refine ⟨N + 1, ?_⟩
      intro i hi
      rw [← hd (i + p / 2) (by omega), ← hd i (by omega)]
      have he : 2 * t * (i + p / 2) = 2 * t * i + t * p := by
        calc
          2 * t * (i + p / 2) = 2 * t * i + t * (2 * (p / 2)) := by ring
          _ = 2 * t * i + t * p := by rw [← heven]
      rw [he]
      exact hm _ _ ((by omega : N ≤ i).trans (Nat.le_mul_of_pos_left _ (by omega)))
    have := hmin (p / 2) (by omega) hsmall
    omega
  have hpair (i : ℕ) : w (2 * i + 1) = !w (2 * i) := by
    cases he : w (2 * i) <;> simpa [he] using hb i
  have halt (i : ℕ) (hi : N ≤ i) : w (i + 1) = !w i := by
    by_cases he : i % 2 = 0
    · have h := hpair (i / 2)
      have hi' : i = 2 * (i / 2) := by omega
      simpa only [← hi'] using h
    · have hj : i + p = 2 * ((i + p) / 2) := by omega
      have h := hpair ((i + p) / 2)
      rw [← hj, hper i hi] at h
      have h1 := hper (i + 1) (by omega)
      have h2 : i + p + 1 = i + 1 + p := by omega
      rw [h2, h1] at h
      exact h
  have htwo : ∃ M, ∀ i, M ≤ i → w (i + 2) = w i := by
    refine ⟨N, ?_⟩
    intro i hi
    have h := halt (i + 1) (by omega)
    simpa only [Nat.add_assoc, halt i hi, Bool.not_not] using h
  have hp2 := hmin 2 (by decide) htwo
  have hp1 : p = 1 := by omega
  have h := hper (2 * N) (by omega)
  rw [hp1, hpair] at h
  cases he : w (2 * N) <;> simp [he] at h

private theorem automatic_linear_bound (w : ℕ → Bool) (hw : IsKAutomaticSequence 4 w) :
    ∃ C : ℕ, ∀ n, 0 < n → wordFactorComplexity w n ≤ C * n := by
  obtain ⟨_, q, _, f, _, a, _, _, _, u, _, hu, g, hg⟩ :=
    (cobham_automatic_iff_uniform_morphic w (by decide)).1 hw
  have he : w = fun i => g (u i) := funext hg
  refine ⟨4 * (q * q), fun n hn => ?_⟩
  rw [he]
  exact uniform_linear_bound u g (fun s d => (f s).getD d a)
    (fun m d hd => (hu m d hd).symm) n hn

private theorem metaAutomaticTwo_bounds :
    (∀ n, n ≤ wordFactorComplexity metaAutomaticTwo n) ∧
      ∀ n, 0 < n → wordFactorComplexity metaAutomaticTwo n ≤ 64 * n := by
  obtain ⟨w, hw0, hw, hout⟩ := metaAutomaticTwo_morphism_coding
  let step (q d : ℕ) : ℕ :=
    ([[0, 1, 3, 2], [2, 3, 1, 0], [3, 2, 0, 1], [1, 0, 2, 3]].getD q []).getD d 0
  have hsmall (a d : Fin 4) : step a.val d.val < 4 := by
    fin_cases a <;> fin_cases d <;> decide
  have hlt (n : ℕ) : w n < 4 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hw0]; decide
      · have hq := ih (n / 4) (Nat.div_lt_self hn (by decide))
        have h := hw (n / 4) (n % 4) (Nat.mod_lt _ (by decide))
        rw [Nat.div_add_mod] at h
        rw [h]
        exact hsmall ⟨w (n / 4), hq⟩ ⟨n % 4, Nat.mod_lt _ (by decide)⟩
  let u (n : ℕ) : Fin 4 := ⟨w n, hlt n⟩
  let T (a : Fin 4) (d : ℕ) : Fin 4 :=
    ⟨step a.val (d % 4), hsmall a ⟨d % 4, Nat.mod_lt _ (by decide)⟩⟩
  have hu (n d : ℕ) (hd : d < 4) : u (4 * n + d) = T (u n) d := by
    apply Fin.ext
    dsimp [u, T]
    rw [Nat.mod_eq_of_lt hd]
    exact hw n d hd
  have he : metaAutomaticTwo = fun n => decide ((u n).val % 2 = 1) := funext hout
  have hz (n : ℕ) : u (4 * n) = T (u n) 0 := by simpa using hu n 0 (by decide)
  have hcycle (a : Fin 4) : T (T (T a 0) 0) 0 = a := by fin_cases a <;> rfl
  have hd (n : ℕ) : metaAutomaticTwo (64 * n) = metaAutomaticTwo n := by
    rw [he]
    have h : u (64 * n) = u n := by
      have hn : 64 * n = 4 * (4 * (4 * n)) := by ring
      rw [hn, hz, hz, hz, hcycle]
    simp only [h]
  constructor
  · exact complexity_lower_of_no_period metaAutomaticTwo
      (balanced_dilation_no_period metaAutomaticTwo 32 (by decide)
        metaAutomaticTwo_balanced (fun n _ => hd n))
  · intro n hn
    rw [he]
    exact uniform_linear_bound u (fun a => decide (a.val % 2 = 1)) T hu n hn

private theorem complexity_theta_of_bounds (w : ℕ → Bool)
    (hl : ∀ n, n ≤ wordFactorComplexity w n)
    (hu : ∃ C : ℕ, ∀ n, 0 < n → wordFactorComplexity w n ≤ C * n) :
    (fun n : ℕ => (wordFactorComplexity w n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ)) := by
  obtain ⟨C, hC⟩ := hu
  constructor
  · apply Asymptotics.IsBigO.of_bound (C : ℝ)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp only [Real.norm_natCast]
    exact_mod_cast hC n (by omega)
  · apply Asymptotics.IsBigO.of_bound'
    exact Filter.Eventually.of_forall fun n => by
      simp only [Real.norm_natCast]
      exact_mod_cast hl n


/-- **The meta-automatic sequences have linear factor complexity.** Let $p_{\mathcal{M}_1}$ and
$p_{\mathcal{M}_2}$ be the factor complexities of the meta-automatic sequences $\mathcal{M}_1$
and $\mathcal{M}_2$. Then $p_{\mathcal{M}_1}(n) = \Theta(n)$ and $p_{\mathcal{M}_2}(n) = \Theta(n)$
as $n \to \infty$: for each $i \in \{1, 2\}$ there are real constants $c, C > 0$ with
$c n \le p_{\mathcal{M}_i}(n) \le C n$ for all sufficiently large $n$.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Proposition 34 (`jis-2026-26.4.1-prop-34`). -/
public theorem metaAutomatic_complexity_isTheta :
    (fun n : ℕ => (wordFactorComplexity metaAutomaticOne n : ℝ)) =Θ[atTop]
        (fun n : ℕ => (n : ℝ)) ∧
      (fun n : ℕ => (wordFactorComplexity metaAutomaticTwo n : ℝ)) =Θ[atTop]
        (fun n : ℕ => (n : ℝ))
    := by
  constructor
  · apply complexity_theta_of_bounds metaAutomaticOne
    · apply complexity_lower_of_no_period metaAutomaticOne
      apply balanced_dilation_no_period metaAutomaticOne 2 (by decide) metaAutomaticOne_balanced
      exact fun n hn => (metaAutomaticOne_rec n).1 hn
    · exact automatic_linear_bound metaAutomaticOne metaAutomaticOne_dfao.1
  · exact complexity_theta_of_bounds metaAutomaticTwo metaAutomaticTwo_bounds.1
      ⟨64, metaAutomaticTwo_bounds.2⟩

end

end MetaMathlibExt
