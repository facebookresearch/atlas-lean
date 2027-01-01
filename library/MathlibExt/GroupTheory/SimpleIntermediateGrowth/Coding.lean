/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleIntermediateGrowth.Passages
public import MathlibExt.GroupTheory.SimpleIntermediateGrowth.Patch
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counting the permutations given by words

This module bounds the number of permutations of the line of tiles which are given by a finite set
of words, in terms of the number of passages of these words through the tiles.

## Main definitions

* `lineAct`, `patchAct`: the action of the letters on the line of tiles and on a patch.
* `Star`: the condition that a trajectory in a patch reaches the far end of a neighbour.
* `restr`: the restriction of a permutation to the points of given classes, where the class of a
  point consists of its position in its tile and of the environment of the tile.

## Main results

* `card_star_le`: the number of classes for which a far end is reached is bounded in terms of the
  number of passages.
* `card_image_run_le`: a bound, for every level `k`, for the number of permutations given by a
  finite set of words of length `n`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SimpleIntermediateGrowth

open Equiv

universe v

variable {Λ : Type*} {W : Type v} (e : Bool ↪ W) (cn : Λ → Conn) (act : Λ → Perm W)

/-! ### The action on the line of tiles and on the patches -/

/-- A letter acts within each tile and then crosses the connectors it selects. -/
noncomputable def lineAct (l : Λ) : Perm (ℕ × W) := connPerm e (cn l) * diag ℕ (act l)

/- The action of the letters on the patch of a tile with environment `η`. -/
private noncomputable def patchAct (η : Env) (l : Λ) : Perm (Option Bool × W) :=
  patchStep e η (cn l) (act l)

/- The trajectory of the word `g` in the patch of environment `η` starting at the point `w` of the
first tile reaches the far end of a neighbour at a time `j ≤ n`. -/
private def Star (g : ℕ → Λ) (n : ℕ) (c : W × Env) : Prop :=
  ∃ j ≤ n, IsFar e c.2 (run (patchAct e cn act c.2) g j (none, c.1))

private lemma blockIso_lineAct (l : Λ) :
    blockIso W (lineAct (outerEnds e) cn (nextAct e cn act) l) = lineAct e cn act l := by
  rw [lineAct, lineAct, nextAct, map_mul (diag ℕ), ← mul_assoc, map_mul (blockIso W),
    blockIso_connPerm, blockIso_diag_diag]

private lemma blockIso_run (g : ℕ → Λ) (n : ℕ) :
    blockIso W (run (lineAct (outerEnds e) cn (nextAct e cn act)) g n) =
      run (lineAct e cn act) g n := by
  induction n with
  | zero => exact map_one _
  | succ n ih => rw [run, run, map_mul, ih, blockIso_lineAct]

/- As long as the trajectory in the patch does not reach a far end, it gives the trajectory in the
line of tiles. -/
private lemma run_lineAct (g : ℕ → Λ) (n t : ℕ) (w : W) (h : ¬ Star e cn act g n (w, env t)) :
    run (lineAct e cn act) g n (t, w) =
      toLine t (run (patchAct e cn act (env t)) g n (none, w)) := by
  have h' : ∀ j ≤ n, ¬ IsFar e (env t) (run (patchAct e cn act (env t)) g j (none, w)) :=
    fun j hj hf => h ⟨j, hj, hf⟩
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, Perm.mul_apply, ih fun j hj => h' j (by omega)]
    exact line_step_toLine e t (cn (g n)) (act (g n)) (h' (n + 1) le_rfl)

variable {e cn act}

/- If a trajectory in a patch first reaches a far end at time `j`, then it completes a passage
through a neighbour at that time. -/
private lemma mem_arrivals_of_isFar (h : FixesEnds e cn act) {g : ℕ → Λ} {η : Env}
    {x : ℕ → Option Bool × W}
    (hx : ∀ t, x (t + 1) = patchAct e cn act η (g t) (x t)) (h0 : (x 0).1 = none) {n j : ℕ}
    (hjn : j ≤ n) {b₀ b : Bool} (hj : x j = (some b₀, e b)) (hb : FarEnd η (some b₀, b))
    (hmin : ∀ m < j, ¬ IsFar e η (x m)) : j ∈ arrivals e act g b n := by
  classical
  -- the last time before `j` at which the trajectory is not in the neighbour `b₀`
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · rw [hj] at h0; simp at h0
    · exact h1
  obtain ⟨i, hi, himax⟩ : ∃ i ∈ (Finset.range j).filter (fun m => (x m).1 ≠ some b₀),
      ∀ m ∈ (Finset.range j).filter (fun m => (x m).1 ≠ some b₀), m ≤ i :=
    Finset.exists_max_image _ id ⟨0, by simp [hj0, h0]⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hi himax
  have hin : ∀ m, i < m → m ≤ j → (x m).1 = some b₀ := by
    intro m h1 h2
    rcases h2.lt_or_eq with h3 | rfl
    · by_contra h4
      have := himax m ⟨h3, h4⟩
      omega
    · rw [hj]
  have step : ∀ t, x (t + 1) = ((x t).1, act (g t) (x t).2) ∨
      ∃ c c' t' i, (x t).2 = e c ∧ (patchMatching η).edge ((x t).1, c) = some (i, (t', c')) ∧
        x (t + 1) = (t', e c') := by
    intro t
    rcases lift_mul_diag_apply (patchMatching η) h (g t) (x t).1 (x t).2 with h1 |
      ⟨c, c', t', i, h1, h2, -, -, h3⟩
    · left; rw [hx]; exact h1
    · right; exact ⟨c, c', t', i, h1, h2, by rw [hx]; exact h3⟩
  -- the neighbour is entered through its near end
  obtain ⟨c', l, hc, hxi⟩ : ∃ c' l, η b₀ = some (l, c') ∧ x (i + 1) = (some b₀, e c') := by
    have h1 := hin (i + 1) (by omega) hi.1
    rcases step i with h2 | ⟨c, c', t', l, -, h3, h4⟩
    · rw [h2] at h1; exact absurd h1 hi.2
    · rw [h4] at h1
      simp only at h1
      subst h1
      rcases hs : (x i).1 with _ | c₁
      · rw [hs] at h3
        simp only [patchMatching, Option.map_eq_some_iff, Prod.mk.injEq, Option.some.injEq] at h3
        obtain ⟨⟨l', c''⟩, h5, rfl, rfl, rfl⟩ := h3
        exact ⟨c'', l', h5, h4⟩
      · rw [hs] at h3
        simp only [patchMatching, Option.bind_eq_some_iff] at h3
        obtain ⟨y, -, h6⟩ := h3
        split_ifs at h6
        simp at h6
  have hcb : c' = !b := by
    have h1 : c' ≠ b := by
      rintro rfl
      exact hb l hc
    have h2 : ∀ c' b : Bool, c' ≠ b → c' = !b := by decide
    exact h2 _ _ h1
  have hy : ∀ t, i + 1 ≤ t → t ≤ j → (x t).2 = traj act g j (e b) t := by
    refine traj_eq (Z := fun t => (x t).2) (fun t h1 h2 => ?_) (by simp only [hj, traj_self])
    have h3 := hin t (by omega) h2.le
    have h4 := hin (t + 1) (by omega) h2
    rcases step t with h5 | ⟨c, c'', t', l', -, h6, h7⟩
    · simp only [h5]
    · rw [h7] at h4
      simp only at h4
      subst h4
      rw [h3] at h6
      simp only [patchMatching, Option.bind_eq_some_iff] at h6
      obtain ⟨y, -, h8⟩ := h6
      split_ifs at h8
      simp at h8
  have hij : i + 1 < j := by
    refine lt_of_le_of_ne hi.1 fun h1 => ?_
    rw [h1, hj, hcb] at hxi
    have := e.injective (congrArg Prod.snd hxi)
    simp at this
  simp only [arrivals, Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, i + 1, hij, ?_, fun m h1 h2 h3 => hmin m h2 ⟨b, ?_, ?_⟩⟩
  · rw [← hy _ le_rfl hij.le, hxi, hcb]
  · rw [hy m h1.le h2.le, h3]
  · rw [hin m (by omega) h2.le]; exact hb

/- The number of starting points and environments for which a far end is reached is controlled by
the number of passages. -/
private lemma card_star_le (h : FixesEnds e cn act) (g : ℕ → Λ) (n : ℕ)
    (B : Finset (W × Env)) (hB : ∀ c ∈ B, Star e cn act g n c) :
    B.card ≤ 162 * ((arrivals e act g false n).card + (arrivals e act g true n).card) := by
  classical
  have key : ∀ c ∈ B, ∃ p : (_ : Env × Bool × Bool) × ℕ, p.1.1 = c.2 ∧
      p.2 ∈ arrivals e act g p.1.2.2 n ∧
      run (patchAct e cn act c.2) g p.2 (none, c.1) = (some p.1.2.1, e p.1.2.2) := by
    intro c hc
    have hex := hB c hc
    obtain ⟨hj1, hj2⟩ := Nat.find_spec hex
    have hmin : ∀ m < Nat.find hex, ¬ IsFar e c.2 (run (patchAct e cn act c.2) g m (none, c.1)) :=
      fun m hm hf => Nat.find_min hex hm ⟨by omega, hf⟩
    generalize Nat.find hex = j at hj1 hj2 hmin
    obtain ⟨b, hb1, hb2⟩ := hj2
    rcases hs : (run (patchAct e cn act c.2) g j (none, c.1)).1 with _ | b₀
    · rw [hs] at hb2; exact hb2.elim
    · rw [hs] at hb2
      have h3 : run (patchAct e cn act c.2) g j (none, c.1) = (some b₀, e b) := Prod.ext hs hb1
      exact ⟨⟨(c.2, b₀, b), j⟩, rfl, mem_arrivals_of_isFar h
        (x := fun t => run (patchAct e cn act c.2) g t (none, c.1)) (fun t => rfl) rfl hj1 h3 hb2
          hmin, h3⟩
  choose! f hf1 hf2 hf3 using key
  have h1 : B.card ≤ ((Finset.univ : Finset (Env × Bool × Bool)).sigma
      fun p => arrivals e act g p.2.2 n).card := by
    refine Finset.card_le_card_of_injOn f (fun c hc => ?_) fun c hc c' hc' hcc' => ?_
    · simp only [Finset.coe_sigma, Finset.coe_univ, Set.mem_sigma_iff, Set.mem_univ, true_and]
      exact hf2 c hc
    · have h2 : c.2 = c'.2 := by rw [← hf1 c hc, ← hf1 c' hc', hcc']
      have h3 := hf3 c hc
      have h4 := hf3 c' hc'
      rw [← hcc', ← h2, ← h3] at h4
      have h5 := (run (patchAct e cn act c.2) g (f c).2).injective h4
      exact Prod.ext (congrArg Prod.snd h5).symm h2
  refine h1.trans_eq ?_
  rw [Finset.card_sigma, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]
  have h2 : Fintype.card Env = 81 := by simp [Fintype.card_prod]
  rw [h2, Fintype.card_bool]; ring

/-! ### Counting restrictions -/

section Images

variable {α β β' δ : Type*} [DecidableEq β] [DecidableEq β'] [DecidableEq δ]

/- If `F'` determines `F` on `G`, then `F` takes at most as many values on `G` as `F'`. -/
private lemma card_image_le_of_determined {G : Finset α} {F : α → β} {F' : α → β'}
    (h : ∀ a ∈ G, ∀ a' ∈ G, F' a = F' a' → F a = F a') :
    (G.image F).card ≤ (G.image F').card := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · simp
  have : Nonempty α := ⟨a₀⟩
  choose! r hr1 hr2 using fun (b : β) (hb : b ∈ G.image F) => Finset.mem_image.1 hb
  refine Finset.card_le_card_of_injOn (fun b => F' (r b))
    (fun b hb => Finset.mem_coe.2 (Finset.mem_image_of_mem F' (hr1 b hb)))
    fun b hb b' hb' hbb' => ?_
  rw [← hr2 b hb, ← hr2 b' hb']
  exact h _ (hr1 b hb) _ (hr1 b' hb') hbb'

private lemma card_image_le_mul [Fintype δ] {G : Finset α} (F : α → β) (D : α → δ) {M : ℝ}
    (h : ∀ d, (((G.filter fun a => D a = d).image F).card : ℝ) ≤ M) :
    ((G.image F).card : ℝ) ≤ Fintype.card δ * M := by
  have h1 : G.image F ⊆ Finset.univ.biUnion fun d => (G.filter fun a => D a = d).image F := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    exact ⟨D a, a, ⟨ha, rfl⟩, rfl⟩
  calc ((G.image F).card : ℝ)
      ≤ ((Finset.univ.biUnion fun d => (G.filter fun a => D a = d).image F).card : ℝ) := by
        exact_mod_cast Finset.card_le_card h1
    _ ≤ ∑ d : δ, (((G.filter fun a => D a = d).image F).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _d : δ, M := Finset.sum_le_sum fun d _ => h d
    _ = Fintype.card δ * M := by simp

end Images

open scoped Classical in
/- The restriction of a permutation of the line of tiles to the points whose class, that is, whose
position in the tile together with the environment of the tile, belongs to `A`. -/
private noncomputable def restr (A : Finset (W × Env)) (σ : Perm (ℕ × W)) (x : ℕ × W) :
    Option (ℕ × W) :=
  if (x.2, env x.1) ∈ A then some (σ x) else none

private lemma restr_eq_restr {A : Finset (W × Env)} {σ σ' : Perm (ℕ × W)} :
    restr A σ = restr A σ' ↔ ∀ t w, (w, env t) ∈ A → σ (t, w) = σ' (t, w) := by
  constructor
  · intro h t w hA
    have := congrFun h (t, w)
    simpa [restr, hA] using this
  · intro h
    funext ⟨t, w⟩
    by_cases hA : (w, env t) ∈ A
    · simp [restr, hA, h t w hA]
    · simp [restr, hA]

open scoped Classical in
/- The classes of points of a block whose class as points of a tile belongs to `B`. -/
private noncomputable def nextClasses [Fintype W] (B : Finset (W × Env)) :
    Finset ((Fin 8 × W) × Env) :=
  Finset.univ.filter fun c => (c.1.2, subEnv c.2 c.1.1) ∈ B

private lemma card_nextClasses_le [Fintype W] (B : Finset (W × Env)) :
    (nextClasses B).card ≤ 648 * B.card := by
  classical
  have h : (nextClasses B).card ≤ (B ×ˢ (Finset.univ : Finset (Fin 8 × Env))).card := by
    refine Finset.card_le_card_of_injOn
      (fun c => ((c.1.2, subEnv c.2 c.1.1), (c.1.1, c.2))) (fun c hc => ?_) fun c _ c' _ hcc' => ?_
    · simp only [nextClasses, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
      simpa using hc
    · simp only [Prod.mk.injEq] at hcc'
      exact Prod.ext (Prod.ext hcc'.2.1 hcc'.1.1) hcc'.2.2
  refine h.trans_eq ?_
  have h2 : Fintype.card Env = 81 := by simp [Fintype.card_prod]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, h2, Fintype.card_fin]
  ring

/- The restriction of a permutation to the points with class in `B` is determined by the
restriction of the corresponding permutation of the line of blocks. -/
private lemma restr_blockIso [Fintype W] {B : Finset (W × Env)} {σ σ' : Perm (ℕ × (Fin 8 × W))}
    (h : restr (nextClasses B) σ = restr (nextClasses B) σ') :
    restr B (blockIso W σ) = restr B (blockIso W σ') := by
  classical
  rw [restr_eq_restr] at h ⊢
  intro t w hB
  obtain ⟨⟨q, p, w'⟩, hx⟩ := (blockEquiv W).surjective (t, w)
  rw [blockEquiv_apply] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
  rw [← blockEquiv_apply, blockIso_apply, blockIso_apply, h q (p, w')]
  rw [env_block] at hB
  simpa [nextClasses] using hB

/-! ### The main estimate -/

open scoped Classical in
/- The code of the word `g`: for each class in `A`, the final position in the patch of the
trajectory starting in this class, unless this trajectory reaches a far end. -/
private noncomputable def code (e : Bool ↪ W) (cn : Λ → Conn) (act : Λ → Perm W) (n : ℕ)
    (A : Finset (W × Env)) (g : ℕ → Λ) (c : A) : Option (Option Bool × W) :=
  if Star e cn act g n c then none
  else some (run (patchAct e cn act c.1.2) g n (none, c.1.1))

private lemma code_eq_none {n : ℕ} {A : Finset (W × Env)} {g : ℕ → Λ} {c : A} :
    code e cn act n A g c = none ↔ Star e cn act g n c := by
  classical
  unfold code; split_ifs with h <;> simp [h]

private lemma run_patchAct_of_code_eq {n : ℕ} {A : Finset (W × Env)} {g g' : ℕ → Λ}
    (h : code e cn act n A g = code e cn act n A g') (c : A) (hc : ¬ Star e cn act g n c) :
    ¬ Star e cn act g' n c ∧ run (patchAct e cn act c.1.2) g n (none, c.1.1) =
      run (patchAct e cn act c.1.2) g' n (none, c.1.1) := by
  classical
  have h1 := congrFun h c
  have hc' : ¬ Star e cn act g' n c := by rwa [← code_eq_none, ← h1, code_eq_none]
  refine ⟨hc', ?_⟩
  simpa only [code, hc, hc', ite_false, Option.some.injEq] using h1

/- Two words with the same code act in the same way on the points with class in `A`, if they do so
on the points whose class has no code. -/
private lemma restr_eq_of_code_eq {n : ℕ} {A B : Finset (W × Env)} {g g' : ℕ → Λ}
    (h : code e cn act n A g = code e cn act n A g')
    (hB : ∀ c : A, code e cn act n A g c = none → c.1 ∈ B)
    (h' : restr B (run (lineAct e cn act) g n) = restr B (run (lineAct e cn act) g' n)) :
    restr A (run (lineAct e cn act) g n) = restr A (run (lineAct e cn act) g' n) := by
  classical
  rw [restr_eq_restr] at h' ⊢
  intro t w hA
  by_cases hs : Star e cn act g n (w, env t)
  · exact h' t w (hB ⟨(w, env t), hA⟩ (code_eq_none.2 hs))
  · obtain ⟨hs', h1⟩ := run_patchAct_of_code_eq h ⟨(w, env t), hA⟩ hs
    rw [run_lineAct e cn act g n t w hs, run_lineAct e cn act g' n t w hs']
    exact congrArg _ h1

private lemma one_le_card (e : Bool ↪ W) [Fintype W] : (1 : ℝ) ≤ Fintype.card W := by
  have : 0 < Fintype.card W := Fintype.card_pos_iff.2 ⟨e true⟩
  exact_mod_cast this

open scoped Classical in
/- The number of codes. -/
private lemma card_code_le [Fintype W] (e : Bool ↪ W) (A : Finset (W × Env)) :
    (Fintype.card (A → Option (Option Bool × W)) : ℝ) ≤
      Real.exp (A.card * Real.log (4 * Fintype.card W)) := by
  classical
  have hw := one_le_card e
  have h1 : Fintype.card (A → Option (Option Bool × W)) = (3 * Fintype.card W + 1) ^ A.card := by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_option,
      Fintype.card_bool, Fintype.card_coe]
  rw [h1, Real.exp_nat_mul, Real.exp_log (by positivity)]
  push_cast
  gcongr
  linarith

open scoped Classical in
/- The number of restrictions, to the points with class in `A`, of the permutations given by the
words in `G` is controlled by a bound `s` for the number of passages through the tiles. -/
private theorem card_image_restr_le (K : ℕ) {W : Type v} [Fintype W] {e : Bool ↪ W}
    {act : Λ → Perm W}
    (h : FixesEnds e cn act) (n : ℕ) (G : Finset (ℕ → Λ)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ g ∈ G, ∀ b, ((arrivals e act g b n).card : ℝ) ≤ s) (hK : (2 / 3 : ℝ) ^ K * s < 1)
    (A : Finset (W × Env)) :
    ((G.image fun g => restr A (run (lineAct e cn act) g n)).card : ℝ) ≤
      Real.exp (A.card * Real.log (4 * Fintype.card W) +
        209952 * s * (3 * Real.log (4 * Fintype.card W) + 9 * Real.log 8)) := by
  induction K generalizing W s G with
  | zero =>
    have hw := one_le_card e
    have hL : 0 ≤ Real.log (4 * Fintype.card W) := Real.log_nonneg (by linarith)
    have hl : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    rw [Real.exp_add]
    refine (card_image_le_mul _ (code e cn act n A) (fun d => ?_)).trans
      (mul_le_mul_of_nonneg_right (card_code_le e A) (Real.exp_pos _).le)
    refine le_trans ?_ (Real.one_le_exp (by positivity))
    have h1 : ∀ g ∈ G, ∀ c, ¬ Star e cn act g n c := by
      intro g hg c hc
      have h2 := card_star_le h g n {c} (by simpa using hc)
      have h3 : ∀ b, (arrivals e act g b n).card = 0 := by
        intro b
        have h4 := hs g hg b
        have h5 : ((arrivals e act g b n).card : ℝ) < 1 := by
          rw [pow_zero, one_mul] at hK; linarith
        exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast h5)
      rw [h3, h3] at h2
      simp at h2
    have h2 : ((G.filter fun g => code e cn act n A g = d).image
        fun g => restr A (run (lineAct e cn act) g n)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hy
      rw [Finset.mem_filter] at hg hg'
      refine restr_eq_of_code_eq (B := ∅) (hg.2.trans hg'.2.symm)
        (fun c hc => absurd (code_eq_none.1 hc) (h1 g hg.1 c)) ?_
      rw [restr_eq_restr]; simp
    exact_mod_cast h2
  | succ K ih =>
    have hw := one_le_card e
    have hL : 0 ≤ Real.log (4 * Fintype.card W) := Real.log_nonneg (by linarith)
    have hl : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    rw [Real.exp_add]
    refine (card_image_le_mul _ (code e cn act n A) (fun d => ?_)).trans
      (mul_le_mul_of_nonneg_right (card_code_le e A) (Real.exp_pos _).le)
    -- the classes without code
    let B : Finset (W × Env) :=
      (Finset.univ.filter fun c : A => d c = none).map (Function.Embedding.subtype _)
    have hB : ∀ c : A, d c = none → c.1 ∈ B := fun c hc => by
      simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨c, hc, rfl⟩
    rcases (G.filter fun g => code e cn act n A g = d).eq_empty_or_nonempty with h0 | ⟨g₀, hg₀⟩
    · rw [h0]; simp only [Finset.image_empty, Finset.card_empty, Nat.cast_zero]
      exact (Real.exp_pos _).le
    rw [Finset.mem_filter] at hg₀
    have hBcard : (B.card : ℝ) ≤ 324 * s := by
      have h1 := card_star_le h g₀ n B (fun c hc => by
        simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        obtain ⟨c', hc', rfl⟩ := hc
        rw [← hg₀.2] at hc'
        exact code_eq_none.1 hc')
      have h2 := hs g₀ hg₀.1 false
      have h3 := hs g₀ hg₀.1 true
      have h4 : (B.card : ℝ) ≤
          162 * (((arrivals e act g₀ false n).card : ℝ) +
            ((arrivals e act g₀ true n).card : ℝ)) := by
        exact_mod_cast h1
      linarith
    have hnext : ((nextClasses B).card : ℝ) ≤ 209952 * s := by
      have h1 : ((nextClasses B).card : ℝ) ≤ 648 * B.card := by exact_mod_cast card_nextClasses_le B
      linarith
    have h1 : ((G.filter fun g => code e cn act n A g = d).image
        fun g => restr A (run (lineAct e cn act) g n)).card ≤
        ((G.filter fun g => code e cn act n A g = d).image fun g => restr (nextClasses B)
          (run (lineAct (outerEnds e) cn (nextAct e cn act)) g n)).card := by
      refine card_image_le_of_determined fun g hg g' hg' hgg' => ?_
      rw [Finset.mem_filter] at hg hg'
      refine restr_eq_of_code_eq (B := B) (hg.2.trans hg'.2.symm)
        (fun c hc => hB c (by rw [← hg.2]; exact hc)) ?_
      rw [← blockIso_run e cn act g n, ← blockIso_run e cn act g' n]
      exact restr_blockIso hgg'
    have h2 := ih h.next (G := G.filter fun g => code e cn act n A g = d) (s := 2 / 3 * s)
      (by positivity) (fun g hg b => by
        rw [Finset.mem_filter] at hg
        have h3 := three_mul_card_arrivals_next_le h g b n
        have h4 := hs g hg.1 false
        have h5 : 3 * ((arrivals (outerEnds e) (nextAct e cn act) g b n).card : ℝ) ≤
          2 * ((arrivals e act g false n).card : ℝ) := by exact_mod_cast h3
        linarith) (by rw [pow_succ] at hK; linarith) (nextClasses B)
    refine le_trans (by exact_mod_cast h1) (h2.trans (Real.exp_le_exp.2 ?_))
    have hlog : Real.log (4 * (Fintype.card (Fin 8 × W) : ℝ)) =
        Real.log (4 * Fintype.card W) + Real.log 8 := by
      rw [← Real.log_mul (by positivity) (by norm_num), Fintype.card_prod, Fintype.card_fin]
      push_cast; ring_nf
    rw [hlog]
    have h3 := mul_le_mul_of_nonneg_right hnext (add_nonneg hL hl)
    nlinarith [h3]

open scoped Classical in
/-- For each `k`, under `FixesEnds`, an arrival bound for `G` bounds its number of permutations. -/
theorem card_image_run_le (k : ℕ) {W : Type v} [Fintype W] {e : Bool ↪ W} {act : Λ → Perm W}
    (h : FixesEnds e cn act) (n : ℕ) (G : Finset (ℕ → Λ)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ g ∈ G, ∀ b, ((arrivals e act g b n).card : ℝ) ≤ s) :
    ((G.image fun g => run (lineAct e cn act) g n).card : ℝ) ≤
      Real.exp (81 * (8 ^ k * Fintype.card W) * Real.log (4 * (8 ^ k * Fintype.card W)) +
        209952 * ((2 / 3) ^ k * s) *
          (3 * Real.log (4 * (8 ^ k * Fintype.card W)) + 9 * Real.log 8)) := by
  induction k generalizing W s with
  | zero =>
    obtain ⟨K, hK⟩ : ∃ K : ℕ, (2 / 3 : ℝ) ^ K * s < 1 := by
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (s + 1) by positivity)
        (show (2 / 3 : ℝ) < 1 by norm_num)
      refine ⟨K, ?_⟩
      have h1 : (2 / 3 : ℝ) ^ K * (s + 1) < 1 := by
        rwa [lt_div_iff₀ (by positivity)] at hK
      have h2 : 0 < (2 / 3 : ℝ) ^ K := by positivity
      linarith
    have h1 := card_image_restr_le K h n G hs0 hs hK Finset.univ
    have h2 : (G.image fun g => run (lineAct e cn act) g n).card ≤
        (G.image fun g => restr Finset.univ (run (lineAct e cn act) g n)).card := by
      refine card_image_le_of_determined fun g _ g' _ hgg' => ?_
      rw [restr_eq_restr] at hgg'
      ext x : 1
      exact hgg' x.1 x.2 (Finset.mem_univ _)
    refine le_trans (by exact_mod_cast h2) (h1.trans_eq ?_)
    have h3 : Fintype.card Env = 81 := by simp [Fintype.card_prod]
    rw [Finset.card_univ, Fintype.card_prod, h3]
    push_cast
    congr 1
    ring_nf
  | succ k ih =>
    have h1 := ih h.next (s := 2 / 3 * s) (by positivity) (fun g hg b => by
        have h3 := three_mul_card_arrivals_next_le h g b n
        have h4 := hs g hg false
        have h5 : 3 * ((arrivals (outerEnds e) (nextAct e cn act) g b n).card : ℝ) ≤
          2 * ((arrivals e act g false n).card : ℝ) := by exact_mod_cast h3
        linarith)
    have h2 : (G.image fun g => run (lineAct e cn act) g n).card ≤
        (G.image fun g => run (lineAct (outerEnds e) cn (nextAct e cn act)) g n).card := by
      refine card_image_le_of_determined fun g _ g' _ hgg' => ?_
      rw [← blockIso_run e cn act g n, ← blockIso_run e cn act g' n, hgg']
    refine le_trans (by exact_mod_cast h2) (h1.trans_eq ?_)
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have h3 : (8 : ℝ) ^ k * (8 * Fintype.card W) = 8 ^ (k + 1) * Fintype.card W := by ring
    have h4 : (2 / 3 : ℝ) ^ k * (2 / 3 * s) = (2 / 3) ^ (k + 1) * s := by ring
    rw [h3, h4]

end MathlibExt.GroupTheory.SimpleIntermediateGrowth
