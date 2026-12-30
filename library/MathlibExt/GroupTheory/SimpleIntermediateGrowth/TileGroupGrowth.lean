/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleIntermediateGrowth.Coding
public import MathlibExt.GroupTheory.SimpleIntermediateGrowth.Levels
public import MathlibExt.GroupTheory.GroupGrowthGenerators
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Growth of the tile group of the smallest tile

## Main definitions

* `baseGroup`: the tile group of the tile `Fin 8`.
* `baseGen`: a finite generating family of `baseGroup`.

## Main results

* `growth_baseGen_le`: a bound for the growth function of `baseGen`, for every level `k`.
* `subexponential_baseGen`: for every real `c > 1`, the growth function of `baseGen` is eventually
  bounded by `c ^ n`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SimpleIntermediateGrowth

open Equiv

/-! ### Products of letters -/

section Reach

variable {Λ X : Type*} (A : Λ → Perm X)

/- The permutations which are products of `m` letters. -/
private def Reach (m : ℕ) : Set (Perm X) := Set.range fun g : ℕ → Λ => run A g m

private lemma run_congr {g g' : ℕ → Λ} {m : ℕ} (h : ∀ t < m, g t = g' t) :
    run A g m = run A g' m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [run, run, h m (by omega), ih fun t ht => h t (by omega)]

variable {A}

private lemma one_mem_reach [Nonempty Λ] : (1 : Perm X) ∈ Reach A 0 :=
  ⟨fun _ => Classical.arbitrary Λ, rfl⟩

private lemma mul_mem_reach {m : ℕ} (l : Λ) {σ : Perm X} (hσ : σ ∈ Reach A m) :
    A l * σ ∈ Reach A (m + 1) := by
  classical
  obtain ⟨g, rfl⟩ := hσ
  refine ⟨fun t => if t < m then g t else l, ?_⟩
  simp only [run, lt_irrefl, ite_false]
  rw [run_congr A (g' := g) fun t ht => by simp [ht]]

private lemma reach_mono {l₀ : Λ} (h₀ : A l₀ = 1) : Monotone (Reach A) :=
  monotone_nat_of_le_succ fun m σ hσ => by
    have := mul_mem_reach l₀ hσ
    rwa [h₀, one_mul] at this

end Reach

/-! ### Generators of the tile group -/

/- The letters used for the tile group of the smallest tile: connectors and permutations of the
tile. -/
private abbrev Letter : Type := Conn ⊕ Perm (Fin 8)

/- The connectors crossed by a letter. -/
private def letterConn : Letter → Conn
  | Sum.inl u => u
  | Sum.inr _ => (false, false, false)

/- The permutation of the tile given by a letter. -/
private def letterAct : Letter → Perm (Fin 8)
  | Sum.inl _ => 1
  | Sum.inr a => a

private lemma fixesEnds_letter : FixesEnds baseEnds letterConn letterAct := by
  rintro (u | a)
  · exact Or.inr fun b => rfl
  · exact Or.inl rfl

private lemma lineAct_inl (u : Conn) :
    lineAct baseEnds letterConn letterAct (Sum.inl u) = connPerm baseEnds u := by
  simp [lineAct, letterConn, letterAct]

private lemma lineAct_inr (a : Perm (Fin 8)) :
    lineAct baseEnds letterConn letterAct (Sum.inr a) = diag ℕ a := by
  simp [lineAct, letterConn, letterAct, Matching.lift_one]

/-- The tile group of the smallest tile, which has eight points. -/
noncomputable abbrev baseGroup : Subgroup (Perm (ℕ × Fin 8)) := tileGroup baseEnds

/-- The generating family of connector conjugates of diagonal even permutations. -/
noncomputable def baseGen : Group.Generators baseGroup (Conn × alternatingGroup (Fin 8)) where
  val x := ⟨connPerm baseEnds x.1 * diag ℕ (x.2 : Perm (Fin 8)) * (connPerm baseEnds x.1)⁻¹,
    conj_diag_mem baseEnds x.1 x.2.2⟩
  closure_eq_top := by
    refine Eq.trans (congrArg _ (Set.ext fun y => ?_))
      (Subgroup.closure_closure_coe_preimage (k := Set.range fun x :
        Conn × alternatingGroup (Fin 8) =>
          connPerm baseEnds x.1 * diag ℕ (x.2 : Perm (Fin 8)) * (connPerm baseEnds x.1)⁻¹))
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩

private lemma baseGen_mul_mem_reach (i : Conn × alternatingGroup (Fin 8)) (b : Bool) {m : ℕ}
    {σ : Perm (ℕ × Fin 8)} (hσ : σ ∈ Reach (lineAct baseEnds letterConn letterAct) m) :
    ((cond b (baseGen.val i) (baseGen.val i)⁻¹ : baseGroup) : Perm (ℕ × Fin 8)) * σ ∈
      Reach (lineAct baseEnds letterConn letterAct) (m + 3) := by
  have key : ∀ a : Perm (Fin 8), connPerm baseEnds i.1 * diag ℕ a * (connPerm baseEnds i.1)⁻¹ * σ ∈
      Reach (lineAct baseEnds letterConn letterAct) (m + 3) := by
    intro a
    have h := mul_mem_reach (Sum.inl i.1) (mul_mem_reach (Sum.inr a)
      (mul_mem_reach (Sum.inl i.1) hσ))
    rw [lineAct_inl, lineAct_inr] at h
    rw [connPerm, Matching.lift_inv]
    simpa only [mul_assoc] using h
  cases b
  · have h1 : ((baseGen.val i)⁻¹ : baseGroup).1 =
        connPerm baseEnds i.1 * diag ℕ ((i.2 : Perm (Fin 8))⁻¹) * (connPerm baseEnds i.1)⁻¹ := by
      change (connPerm baseEnds i.1 * diag ℕ (i.2 : Perm (Fin 8)) * (connPerm baseEnds i.1)⁻¹)⁻¹ = _
      rw [map_inv]; group
    simp only [Bool.cond_false]
    rw [h1]; exact key _
  · exact key _

private lemma wordProd_mem_reach (l : List ((Conn × alternatingGroup (Fin 8)) × Bool)) :
    ((baseGen.wordProd l : baseGroup) : Perm (ℕ × Fin 8)) ∈
      Reach (lineAct baseEnds letterConn letterAct) (3 * l.length) := by
  induction l with
  | nil => rw [Group.Generators.wordProd_nil]; exact one_mem_reach
  | cons x l ih =>
    obtain ⟨i, b⟩ := x
    rw [Group.Generators.wordProd_cons, Subgroup.coe_mul]
    exact baseGen_mul_mem_reach i b ih

private lemma mem_reach_of_wordLength_le {x : baseGroup} {N : ℕ} (hx : baseGen.wordLength x ≤ N) :
    (x : Perm (ℕ × Fin 8)) ∈ Reach (lineAct baseEnds letterConn letterAct) (3 * N) := by
  obtain ⟨l, hl, rfl⟩ := (baseGen.wordLength_le_iff (g := x)).1 hx
  have h₀ : lineAct baseEnds letterConn letterAct (Sum.inr 1) = 1 := by rw [lineAct_inr, map_one]
  exact reach_mono h₀ (by omega) (wordProd_mem_reach l)

/- **An upper bound for the growth of the tile group**, for each level `k`. -/
private theorem growth_baseGen_le (k N : ℕ) :
    (baseGen.growth N : ℝ) ≤
      Real.exp (81 * (8 ^ k * 8) * Real.log (4 * (8 ^ k * 8)) +
        209952 * ((2 / 3) ^ k * (3 * N + 1)) *
          (3 * Real.log (4 * (8 ^ k * 8)) + 9 * Real.log 8)) := by
  classical
  have := Group.Generators.finite_wordLength_le baseGen N
  have := Fintype.ofFinite {x : baseGroup // baseGen.wordLength x ≤ N}
  choose g hg using fun x : {x : baseGroup // baseGen.wordLength x ≤ N} =>
    mem_reach_of_wordLength_le x.2
  have h1 := card_image_run_le k fixesEnds_letter (3 * N) (Finset.univ.image g)
    (s := 3 * N + 1) (by positivity) (fun g' _ b => by
      exact_mod_cast card_arrivals_le baseEnds letterAct g' b (3 * N))
  rw [Fintype.card_fin] at h1
  refine le_trans ?_ (h1.trans_eq (by push_cast; rfl))
  rw [Finset.image_image]
  have h2 : (baseGen.growth N : ℕ) = (Finset.univ : Finset
      {x : baseGroup // baseGen.wordLength x ≤ N}).card := by
    rw [Group.Generators.growth, Nat.card_eq_fintype_card, Finset.card_univ]
  rw [h2]
  have h3 := Finset.card_image_of_injective (Finset.univ : Finset
    {x : baseGroup // baseGen.wordLength x ≤ N}) (f := (fun g =>
      run (lineAct baseEnds letterConn letterAct) g (3 * N)) ∘ g) (fun x y hxy => by
        have h4 := (hg x).symm.trans ((show _ = _ from hxy).trans (hg y))
        exact Subtype.ext (Subtype.ext h4))
  rw [h3]

/-- For each real `c > 1`, the growth of `baseGen` is eventually at most `c ^ N` at radius `N`. -/
theorem subexponential_baseGen {c : ℝ} (hc : 1 < c) :
    ∀ᶠ N in Filter.atTop, (baseGen.growth N : ℝ) ≤ c ^ N := by
  have hb : 0 < Real.log c := Real.log_pos hc
  -- the coefficient of `N` in the exponent tends to zero with the level
  have hlim : Filter.Tendsto (fun k : ℕ => 209952 * 3 * ((2 / 3 : ℝ) ^ k *
      (3 * Real.log (4 * (8 ^ k * 8)) + 9 * Real.log 8))) Filter.atTop (nhds 0) := by
    have h1 : ∀ k : ℕ, 209952 * 3 * ((2 / 3 : ℝ) ^ k *
        (3 * Real.log (4 * (8 ^ k * 8)) + 9 * Real.log 8)) =
        209952 * 3 * (3 * Real.log 8 * ((k : ℝ) ^ 1 * (2 / 3 : ℝ) ^ k) +
          (3 * Real.log 32 + 9 * Real.log 8) * (2 / 3 : ℝ) ^ k) := by
      intro k
      have h2 : Real.log (4 * (8 ^ k * 8)) = k * Real.log 8 + Real.log 32 := by
        rw [show (4 : ℝ) * (8 ^ k * 8) = 8 ^ k * 32 by ring,
          Real.log_mul (by positivity) (by norm_num), Real.log_pow]
      rw [h2]; ring
    simp only [h1]
    have h3 : |(2 / 3 : ℝ)| < 1 := by rw [abs_of_pos] <;> norm_num
    have h4 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 h3
    have h5 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one h3
    have h6 := ((h4.const_mul (3 * Real.log 8)).add
      (h5.const_mul (3 * Real.log 32 + 9 * Real.log 8))).const_mul (209952 * 3)
    simpa using h6
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const (show (0 : ℝ) < Real.log c / 2 by linarith)).exists
  set E := 209952 * 3 * ((2 / 3 : ℝ) ^ k * (3 * Real.log (4 * (8 ^ k * 8)) + 9 * Real.log 8))
    with hE
  set A := 81 * (8 ^ k * 8) * Real.log (4 * (8 ^ k * 8)) with hA
  filter_upwards [Filter.eventually_ge_atTop ⌈(A + E) / (Real.log c / 2)⌉₊] with N hN
  refine (growth_baseGen_le k N).trans ?_
  have h1 : (A + E) / (Real.log c / 2) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  rw [div_le_iff₀ (by linarith)] at h1
  have hE0 : 0 ≤ E := by
    have h2 : 0 ≤ Real.log (4 * (8 ^ k * 8)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
      linarith)
    have h3 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    positivity
  have h2 : 209952 * ((2 / 3 : ℝ) ^ k * (3 * N + 1)) *
      (3 * Real.log (4 * (8 ^ k * 8)) + 9 * Real.log 8) = E * N + E / 3 := by
    rw [hE]; ring
  rw [h2]
  have h3 : c ^ N = Real.exp (N * Real.log c) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [h3]
  refine Real.exp_le_exp.2 ?_
  have h4 : E * N ≤ Real.log c / 2 * N := mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg N)
  linarith

end MathlibExt.GroupTheory.SimpleIntermediateGrowth
