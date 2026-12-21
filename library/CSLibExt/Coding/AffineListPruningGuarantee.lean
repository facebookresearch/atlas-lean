/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Repeated pruning of a low-dimensional candidate space

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.4(3)–(4), pp. 367–368; The exercise asks to turn random coordinate pruning of
a low-dimensional candidate subspace into an alphabet-independent list bound and a repeated
recovery guarantee. Here the proved radius is below minimum distance, as in the exercise's
containment hypothesis and trial filter. -/

public section

namespace Cslib.CodingTheory.AffineListPruningGuarantee

open Finset Module Real

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] {n t : ℕ}
private abbrev Space (F A : Type*) [Field F] [AddCommGroup A] [Module F A] (n : ℕ) :=
  Submodule F (Fin n → A)

private def directions (U : Space F A n) {ι : Type*} (f : ι → Fin n) : Space F A n where
  carrier := {v | v ∈ U ∧ ∀ i, v (f i) = 0}
  zero_mem' := by simp
  add_mem' := by rintro x y ⟨hx,h₁⟩ ⟨hy,h₂⟩; exact ⟨U.add_mem hx hy, fun i ↦ by simp [h₁,h₂]⟩
  smul_mem' := by rintro a x ⟨hx,h⟩; exact ⟨U.smul_mem a hx, fun i ↦ by simp [h]⟩

private def cut (U : Space F A n) (i : Fin n) := U ⊓ LinearMap.ker (LinearMap.proj (R := F) i)

variable [Fintype A] [DecidableEq A]

/-- **One filtered pruning trial.** Let $V$ be a candidate subspace of length-$n$ words over
a finite vector alphabet over a field. Given received word $y$, natural radius $e$, and $t$
coordinate draws $f$, retain the unique member of $V$ matching $y$ on every draw, provided its
Hamming distance to $y$ is at most $e$. Otherwise return no word. Repeated positions are allowed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.4(2)–(4), pp. 367–368; the exercise specifies selecting coordinates
independently, testing uniqueness in the subspace, and filtering by distance. Here a trial
returns that unique word only within the given radius, or no word; draws are with replacement.
-/
noncomputable def trial (V : Submodule F (Fin n → A)) (y : Fin n → A) (e : ℕ) (f : Fin t → Fin n) :
    Finset (Fin n → A) := by
  classical
  let H := univ.filter fun v : Fin n → A ↦ v ∈ V ∧ ∀ i, v (f i) = y (f i)
  exact if H.card = 1 then H.filter fun v ↦ hammingDist y v ≤ e else ∅

private theorem isolated (V : Space F A n) (y c : Fin n → A) (e : ℕ) (hc : c ∈ V)
    (hd : hammingDist y c ≤ e) (f : Fin t → Fin n) (hm : ∀ i, c (f i) = y (f i))
    (hbot : directions V f = ⊥) : c ∈ trial V y e f := by
  classical
  have eq : (univ.filter fun v : Fin n → A ↦ v ∈ V ∧ ∀ i, v (f i) = y (f i)) = {c} := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]; constructor
    · rintro ⟨hv,h⟩
      have hx : v - c ∈ directions V f := ⟨V.sub_mem hv hc, fun i ↦ by simp [h i, hm i]⟩
      rw [hbot] at hx; exact sub_eq_zero.mp hx
    · rintro rfl; exact ⟨hc,hm⟩
  simp [trial, eq, hd]

omit [DecidableEq A] in
private noncomputable def alive (U : Space F A n) (B : Finset (Fin n)) (t : ℕ) : ℕ := by
  classical exact (univ.filter fun f : Fin t → B ↦ directions U (fun j ↦ (f j).val) ≠ ⊥).card

omit [Fintype A] [DecidableEq A] in
private theorem alive_succ (U : Space F A n) (B : Finset (Fin n)) (t : ℕ) :
    alive U B (t + 1) = ∑ i : B, alive (cut U i) B t := by
  classical
  let cons := @Fin.cons t (fun _ ↦ ↥B)
  have he (i : B) (f : Fin t → B) : directions U (fun j ↦ (cons i f j).val) =
      directions (cut U i) (fun j ↦ (f j).val) := by
    ext v
    change (v ∈ U ∧ ∀ j, v (cons i f j).val = 0) ↔ (v ∈ U ∧ v i = 0) ∧ _
    rw [Fin.forall_fin_succ]; simp [cons, and_assoc]
  rw [alive, card_filter, ← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ B)).sum_comp]
  rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro i _
  change (∑ f : Fin t → B, if directions U (fun j ↦ (cons i f j).val) ≠ ⊥ then 1 else 0) = _
  simp_rw [he]; rw [sum_boole]; rfl

omit [Fintype A] in
private theorem drift [Finite A] (U : Space F A n) (B : Finset (Fin n)) (g : ℕ)
    (x : Fin n → A) (hx : x ∈ U)
    (hcount : g ≤ (B.filter fun i ↦ x i ≠ 0).card) :
    (∑ i : B, finrank F (cut U i)) + g ≤ B.card * finrank F U := by
  have step (i : Fin n) : finrank F (cut U i) + (if x i ≠ 0 then 1 else 0) ≤ finrank F U := by
    by_cases hi : x i = 0
    · simpa [hi] using Submodule.finrank_mono (show cut U i ≤ U from inf_le_left)
    · have hlt : cut U i < U := lt_of_le_of_ne inf_le_left (by
        intro eq; have hz : x ∈ cut U i := by rw [eq]; exact hx
        exact hi hz.2)
      simpa [hi] using Submodule.finrank_lt_finrank_of_lt hlt
  have h := sum_le_sum (s := B) fun i _ ↦ step i
  rw [sum_add_distrib, sum_boole, sum_const, smul_eq_mul] at h
  rw [← sum_subtype B (fun _ ↦ Iff.rfl) (fun i ↦ finrank F (cut U i))]
  exact (add_le_add le_rfl hcount).trans h

omit [Fintype A] in
private theorem alive_bound [Finite A] (V : Space F A n) (B : Finset (Fin n)) (g : ℕ)
    (hdrop : ∀ U ≤ V, U ≠ ⊥ → ∃ x ∈ U, g ≤ (B.filter fun i ↦ x i ≠ 0).card) (t : ℕ) :
    ∀ U ≤ V, t * g * alive U B t ≤ B.card ^ t * B.card * finrank F U := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
    intro U hU
    by_cases hbot : U = ⊥
    · subst U
      have he (f : Fin (t+1) → B) : directions (⊥ : Space F A n) (fun j ↦ (f j).val) = ⊥ :=
        bot_unique fun _ hx ↦ hx.1
      simp [alive, he]
    obtain ⟨x, hx, hg⟩ := hdrop U hU hbot
    have h1 := sum_le_sum (s := univ) fun i (_ : i ∈ (univ : Finset B)) ↦
      ih (cut U i.val) (le_trans inf_le_left hU)
    rw [← mul_sum, ← mul_sum, ← alive_succ] at h1
    have h2 : alive U B (t+1) ≤ B.card ^ (t+1) := by
      simpa [alive] using card_le_univ (univ.filter fun f : Fin (t+1) → B ↦
        directions U (fun j ↦ (f j).val) ≠ ⊥)
    have h3 := Nat.mul_le_mul_left (B.card ^ (t+1)) (drift U B g x hx hg)
    rw [pow_succ] at h3 ⊢
    nlinarith only [h1, Nat.mul_le_mul_left g h2, h3, pow_succ B.card t]

omit [Fintype A] in
private theorem agreement_counts (y c x : Fin n → A) {d e : ℕ} (hd : d ≤ hammingNorm x)
    (he : hammingDist y c ≤ e) :
    let B := univ.filter fun i ↦ c i = y i
    n - e ≤ B.card ∧ d - e ≤ (B.filter fun i ↦ x i ≠ 0).card := by
  let B := univ.filter fun i ↦ c i = y i
  let X := univ.filter fun i ↦ x i ≠ 0
  have hB : Bᶜ.card = hammingDist y c := by simp [B, hammingDist, eq_comm, compl_filter]
  have hX : (X \ B).card ≤ Bᶜ.card := card_le_card fun i hi ↦ mem_compl.mpr (mem_sdiff.mp hi).2
  have hsplit := card_sdiff_add_card_inter X B
  have hb := card_compl B
  have hsz : (B.filter fun i ↦ x i ≠ 0) = X ∩ B := by ext; simp [X, and_comm]
  change n - e ≤ B.card ∧ _; change d ≤ X.card at hd
  rw [hsz]; simp only [Fintype.card_fin] at hb; omega

/-- **Isolation probability near the minimum distance.** For a finite vector alphabet over a
field, let $V$ be a subspace of a length-$n$ linear code $C$; assume $0<n$, and every nonzero
codeword has weight at least $d\le n$. For $e<d$, fix $c\in V$ at distance at most $e$ from
$y$. Use $t>0$ uniform independent draws with replacement and $t(d-e)\ge2n\dim V$. Then $c$
is returned with probability at least $((n-e)/n)^t/2$. The bound is independent of alphabet
size. Natural subtractions here are exact. At $d/n=\delta$ and $e/n=\delta-\varepsilon$ the
threshold is $t\ge2\dim V/\varepsilon$ and the bound becomes $(1-\delta+\varepsilon)^t/2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.4(2)–(4), pp. 367–368; the exercise asks for an isolation estimate for a word
within radius δ−ε, using (17.20). Here a conditional dimension-drop argument instead gives
((n−e)/n)^t/2 when e<d and t(d−e)≥2n dim V; this finite bound is not equation (17.20). -/
theorem isolation (C V : Submodule F (Fin n → A)) (hV : V ≤ C) {d e : ℕ} (hn : 0 < n)
    (hdn : d ≤ n) (hed : e < d) (hC : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)
    (ht : 0 < t) (hdim : 2 * n * finrank F V ≤ t * (d - e))
    (y c : Fin n → A) (hc : c ∈ V) (hclose : hammingDist y c ≤ e) :
    ((n - e : ℕ) / (n : ℝ)) ^ t / 2 ≤
      ((univ.filter (fun f : Fin t → Fin n ↦ c ∈ trial V y e f)).card : ℝ) / n ^ t := by
  classical
  let B := univ.filter fun i ↦ c i = y i
  let G := univ.filter fun f : Fin t → B ↦ directions V (fun j ↦ (f j).val) = ⊥
  have hA : n - e ≤ B.card := by
    have h := card_filter_add_card_filter_not (s := univ) (fun i ↦ y i ≠ c i)
    simpa [B, hammingDist, eq_comm] using (show n - e ≤ B.card by
      change (univ.filter fun i ↦ y i ≠ c i).card ≤ e at hclose
      have hneg : (univ.filter fun i ↦ ¬y i ≠ c i) = B := by ext; simp [B,eq_comm]
      rw [hneg, card_univ, Fintype.card_fin] at h; omega)
  have hdrop (U : Space F A n) (hU : U ≤ V) (h₀ : U ≠ ⊥) :
      ∃ x ∈ U, d - e ≤ (B.filter fun i ↦ x i ≠ 0).card := by
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₀
    exact ⟨x, hx, (agreement_counts y c x (hC x (hV (hU hx)) hne) hclose).2⟩
  have hbal := alive_bound V B (d-e) hdrop t V le_rfl
  have hpart : G.card + alive V B t = B.card ^ t := by
    have h := card_filter_add_card_filter_not (s := univ) (fun f : Fin t → B ↦
      directions V (fun j ↦ (f j).val) = ⊥)
    simpa only [G, alive, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using h
  have hB : B.card ≤ n := by simpa using B.card_le_univ
  have htg : 0 < t * (d - e) := Nat.mul_pos ht (by omega)
  have half : B.card ^ t ≤ 2 * G.card := by
    apply Nat.le_of_mul_le_mul_left (c := t * (d - e)) _ htg
    have a := Nat.mul_le_mul_right (B.card ^ t) hdim
    have b := Nat.mul_le_mul_right (B.card ^ t * finrank F V) hB
    nlinarith only [a, b, hbal, congrArg (fun z ↦ t * (d-e) * z) hpart]
  let f (u : Fin t → B) (j : Fin t) := (u j).val
  have hgood : G.card ≤ (univ.filter (fun u : Fin t → Fin n ↦ c ∈ trial V y e u)).card := by
    apply card_le_card_of_injOn f (fun u hu ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩)
      (fun u _ v _ huv ↦ funext fun j ↦ Subtype.ext (congrFun huv j))
    exact isolated V y c e hc hclose (f u) (fun j ↦ (mem_filter.mp (u j).property).2)
      (mem_filter.mp hu).2
  rw [div_pow]; have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := (Nat.pow_le_pow_left hA t).trans (half.trans (Nat.mul_le_mul_left 2 hgood))
  have hr := Nat.cast_le (α := ℝ) |>.mpr h; push_cast at hr; field_simp; linarith

private theorem trial_properties (V : Space F A n) (y : Fin n → A) (e : ℕ) (f : Fin t → Fin n) :
    (trial V y e f).card ≤ 1 ∧ ∀ c ∈ trial V y e f, c ∈ V ∧ hammingDist y c ≤ e := by
  classical
  unfold trial; dsimp only; split_ifs with h
  · refine ⟨(card_filter_le ..).trans h.le, fun c hc ↦ ?_⟩
    exact ⟨(mem_filter.mp (mem_filter.mp hc).1).2.1, (mem_filter.mp hc).2⟩
  · simp

-- Disjoint single-output successes bound the actual list size, before amplification.
private theorem amplify {X O : Type*} [Fintype X] [Nonempty X] [DecidableEq O] (L : Finset O)
    (f : X → Finset O) (hsub : ∀ x, f x ⊆ L) (hone : ∀ x, (f x).card ≤ 1) {p : ℝ}
    (hp : 0 < p) (hs : ∀ c ∈ L, p ≤ ((univ.filter fun x ↦ c ∈ f x).card : ℝ) /
      Fintype.card X) (r : ℕ) :
    (L.card : ℝ) ≤ 1 / p ∧
    ((univ.filter (fun v : Fin r → X ↦ univ.biUnion (fun i ↦ f (v i)) ≠ L)).card : ℝ) /
      (Fintype.card X : ℝ) ^ r ≤ L.card * (1 - p) ^ r := by
  classical
  let N := Fintype.card X
  let H (c : O) := univ.filter fun x ↦ c ∈ f x
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ c ∈ L, (H c).card ≤ N := by
    simp only [H, card_filter]; rw [sum_comm]
    have hrow (x : X) : (∑ c ∈ L, if c ∈ f x then 1 else 0) ≤ 1 := by
      simpa [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub x)] using hone x
    simpa [N] using sum_le_sum (s := univ) fun x _ ↦ hrow x
  have hit (c : O) (hc : c ∈ L) : p * N ≤ (H c).card := (le_div_iff₀ hN).mp (hs c hc)
  constructor
  · have hh := (sum_le_sum hit).trans (by exact_mod_cast hsum : (∑ c ∈ L, ((H c).card : ℝ)) ≤ N)
    rw [sum_const, nsmul_eq_mul, ← mul_assoc] at hh
    exact (le_div_iff₀ hp).mpr (le_of_mul_le_mul_right (hh.trans_eq (one_mul _).symm) hN)
  · let miss (c : O) := Fintype.piFinset (fun _ : Fin r ↦ (H c)ᶜ)
    have sub : (univ.filter (fun v : Fin r → X ↦ univ.biUnion (fun i ↦ f (v i)) ≠ L)) ⊆
        L.biUnion miss := by
      intro v hv
      have hne := (mem_filter.mp hv).2
      have hnot : ¬L ⊆ univ.biUnion (fun i ↦ f (v i)) := fun hh ↦
        hne (Subset.antisymm (biUnion_subset.mpr (fun i _ ↦ hsub (v i))) hh)
      obtain ⟨c,hc,hm⟩ := not_subset.mp hnot
      refine mem_biUnion.mpr ⟨c,hc,Fintype.mem_piFinset.mpr (fun i ↦ mem_compl.mpr ?_)⟩
      exact fun h ↦ hm (mem_biUnion.mpr ⟨i, mem_univ _, (mem_filter.mp h).2⟩)
    have count := (card_le_card sub).trans card_biUnion_le
    apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (pow_nonneg hN.le r)).trans
    rw [Nat.cast_sum, sum_div]
    have term (c : O) (hc : c ∈ L) : ((miss c).card : ℝ) / (N : ℝ) ^ r ≤ (1 - p) ^ r := by
      simp only [miss, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_compl,
        Nat.cast_pow, Nat.cast_sub (card_le_univ _), ← div_pow]
      apply pow_le_pow_left₀ _ _ r
      · exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_univ _))) hN.le
      · apply (div_le_iff₀ hN).mpr; change (N : ℝ) - _ ≤ _; linarith only [hit c hc]
    simpa using (sum_le_sum term)

/-- **Simultaneous recovery by independent pruning trials.** Let $V\subseteq C$ be a subspace
containing all words of a linear code $C$ within Hamming radius $e$ of $y$, over a finite
vector alphabet. Suppose every nonzero codeword has weight at least $d$, with $e<d\le n$ and
$n>0$. Each trial picks $t>0$ coordinates uniformly with replacement, where
$t(d-e)\ge2n\dim V$. Put $p=((n-e)/n)^t/2$. The actual close list has at most $1/p$ elements.
After $r$ independent trials the probability of omitting any close word is at most
$|L|(1-p)^r$, where $L$ is the close list. If $rp\ge\ln(2/p)$ the union of returned words is
exactly $L$ with probability at least $1/2$. No runtime bound or independence between different
codewords' success events is needed. Subtraction of the natural radii is exact.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.4(3)–(4), pp. 367–368; The exercise asks to amplify isolation and remove
dependence of the list bound on alphabet size. Here at the filter radius e<d, single-trial
success p=((n−e)/n)^t/2 gives |L|≤1/p and miss probability at most |L|(1−p)^r; rp≥ln(2/p)
suffices for exact list recovery with probability at least one half. -/
theorem repeated_pruning (C V : Submodule F (Fin n → A)) (hV : V ≤ C) {d e : ℕ} (hn : 0 < n)
    (hdn : d ≤ n) (hed : e < d) (hC : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)
    (ht : 0 < t) (hdim : 2 * n * finrank F V ≤ t * (d - e)) (y : Fin n → A)
    (hcand : ∀ c ∈ C, hammingDist y c ≤ e → c ∈ V) (r : ℕ) :
    let L := (C : Set (Fin n → A)).toFinite.toFinset.filter fun c ↦ hammingDist y c ≤ e
    let p := ((n - e : ℕ) / (n : ℝ)) ^ t / 2
    let B := univ.filter (fun v : Fin r → Fin t → Fin n ↦
      univ.biUnion (fun i ↦ trial V y e (v i)) ≠ L)
    (L.card : ℝ) ≤ 1 / p ∧ (B.card : ℝ) / ((n : ℝ) ^ t) ^ r ≤ L.card * (1 - p) ^ r ∧
      (log (2 / p) ≤ r * p → (Bᶜ.card : ℝ) / ((n : ℝ) ^ t) ^ r ≥ 1 / 2) := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let L := (C : Set (Fin n → A)).toFinite.toFinset.filter fun c ↦ hammingDist y c ≤ e
  let f := trial (t := t) V y e
  let p := ((n - e : ℕ) / (n : ℝ)) ^ t / 2
  have hp : 0 < p := half_pos (pow_pos (div_pos (Nat.cast_pos.mpr (by omega))
    (Nat.cast_pos.mpr hn)) _)
  have hp₁ : p ≤ 1 := by
    have h : ((n - e : ℕ) : ℝ) / n ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn)).mpr
      (Nat.cast_le.mpr (Nat.sub_le ..))
    dsimp [p]; linarith [pow_le_one₀ (n := t)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h]
  have hsub (x) : f x ⊆ L := by
    intro c hc
    obtain ⟨h,h'⟩ := (trial_properties V y e x).2 c hc
    exact mem_filter.mpr ⟨by simpa using hV h, h'⟩
  have hsingle (c : Fin n → A) (hc : c ∈ L) := isolation C V hV hn hdn hed hC ht hdim y c
    (hcand c (by simpa using (mem_filter.mp hc).1) (mem_filter.mp hc).2) (mem_filter.mp hc).2
  obtain ⟨hL,hB⟩ := amplify L f hsub (fun x ↦ (trial_properties V y e x).1) hp
    (fun c hc ↦ by simpa [f] using hsingle c hc) r
  refine ⟨hL, by simpa [L,f] using hB, fun hlog ↦ ?_⟩
  let B := univ.filter (fun v : Fin r → Fin t → Fin n ↦ univ.biUnion (fun i ↦ f (v i)) ≠ L)
  let N := Fintype.card (Fin r → Fin t → Fin n)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfail : (B.card : ℝ) / N ≤ 1 / 2 := by
    apply (show (B.card : ℝ) / N ≤ L.card * (1-p)^r by simpa [B,N] using hB).trans
    have hpow : (1 - p) ^ r ≤ exp (-(r * p)) := by
      rw [show -(r * p) = r * (-p) by ring, exp_nat_mul]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hp₁) (by linarith only [add_one_le_exp (-p)]) _
    calc _ ≤ (1 / p) * exp (-(r * p)) :=
           mul_le_mul hL hpow (pow_nonneg (sub_nonneg.mpr hp₁) _) (by positivity)
         _ ≤ 1 / 2 := by
           rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by norm_num : (0 : ℝ) < 2)]
           change log (2 / p) ≤ r * p at hlog
           have h := (log_le_iff_le_exp (by positivity : 0 < 2 / p)).mp hlog
           simpa only [div_eq_mul_inv, one_mul, mul_comm (p⁻¹) 2] using h
  change (1 / 2 : ℝ) ≤ (Bᶜ.card : ℝ) / ((n : ℝ) ^ t) ^ r
  have eq : ((n : ℝ) ^ t) ^ r = N := by simp [N]
  rw [eq, card_compl, Nat.cast_sub (card_le_univ _), le_div_iff₀ hN]
  linarith only [(div_le_iff₀ hN).mp hfail]

end Cslib.CodingTheory.AffineListPruningGuarantee
