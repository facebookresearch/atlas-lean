/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58.Internal.Corank
import Mathlib.GroupTheory.Schreier

/-!
# Groups of operators of class at most two on finite abelian groups

Let `G` be a finite group of prime power order with an automorphism `φ` of coprime prime order `p`
such that `moved φ = ⊤` and the fixed subgroup has rank at most `r`. Let `A` and `N` be
`φ`-invariant normal subgroups with `⁅A, A⁆ ≤ N` and `⁅⁅commutator G, ⊤⁆, A⁆ ≤ N`. Then some normal
subgroup `K` of corank bounded in terms of `p` and `r` satisfies
`actSeries A K (ClassTwoAction.shortLength p + 1) ≤ N` (`ClassTwoAction.class_two_mod`).
-/

namespace MathlibExt.GroupTheory.PrimeOrderAutomorphism.Internal

open MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58Wanted
  (RankLE fixedSubgroup)

open Subgroup

open scoped commutatorElement

variable {G H : Type} [Group G] [Group H] {p r c d : ℕ}

namespace CommutingAction

/-! ### Commuting operators on a finite abelian group -/

open RankTools

variable {M : Type} [CommGroup M]

/-- A product of differences, indexed by the conjugates removed in trace elimination. -/
private inductive Word (ρ : G →* (M ≃* M)) (φ : G ≃* G) : ℕ → (M →* M) → Prop
  | nil : Word ρ φ 0 (MonoidHom.id M)
  | step {n : ℕ} {f : M →* M} (hf : Word ρ φ n f) (x : G) :
      Word ρ φ (n + 1) (f.comp ((ρ x).toMonoidHom / (ρ ((φ ^ (n + 1)) x)).toMonoidHom))

variable {ρ : G →* (M ≃* M)} {φ : G ≃* G} {σ : M ≃* M}

/-- The operators of the action commute with one another. -/
private def Flat (ρ : G →* (M ≃* M)) := ∀ x y : G, Commute (ρ x) (ρ y)

/-- A subgroup of the module kept by the action. -/
private def StableUnder (ρ : G →* (M ≃* M)) (V : Subgroup M) := ∀ x : G, ∀ v ∈ V, ρ x v ∈ V

private lemma flat_action (hc : Flat ρ) (x y : G) (a : M) : ρ x (ρ y a) = ρ y (ρ x a) :=
  DFunLike.congr_fun (hc x y).eq a

private lemma word_commute (hc : Flat ρ) {n : ℕ} {f : M →* M} (h : Word ρ φ n f) (g : G) (a : M) :
    ρ g (f a) = f (ρ g a) := by
  induction h generalizing a with
  | nil => rfl
  | @step n f h x ih =>
    change ρ g (f (ρ x a / ρ ((φ ^ (n + 1)) x) a)) = f (_ / _)
    rw [ih, map_div, flat_action hc g x, flat_action hc g]
    rfl

private lemma word_stable (hc : Flat ρ) {n : ℕ} {f : M →* M} (h : Word ρ φ n f) :
    StableUnder ρ f.range := by
  rintro g _ ⟨a, rfl⟩
  exact ⟨_, (word_commute hc h g a).symm⟩

/-- The product of the first `p` iterates of an automorphism of an abelian group. -/
private def trace (σ : M ≃* M) (p : ℕ) : M →* M := ∏ i ∈ Finset.range p, (σ ^ i).toMonoidHom

private lemma trace_apply (σ : M ≃* M) (p : ℕ) (x : M) :
    trace σ p x = ∏ i ∈ Finset.range p, (σ ^ i) x := by
  simp [trace, MonoidHom.finsetProd_apply]

private lemma trace_mem (he : σ ^ p = 1) (a : M) : trace σ p a ∈ fixedSubgroup σ := by
  change σ (trace σ p a) = trace σ p a
  rw [trace_apply, map_prod]
  have eq (i : ℕ) : σ ((σ ^ i) a) = (σ ^ (i + 1)) a := by rw [pow_succ']; rfl
  simp_rw [eq]
  have h := Finset.prod_range_succ' (fun i => (σ ^ i) a) p
  rw [Finset.prod_range_succ, he, pow_zero] at h
  exact (mul_right_cancel h).symm

/-- Interpolation using the translates indexed by the powers `φ ^ j` for `0 ≤ j ≤ k`. -/
private def Test (ρ : G →* (M ≃* M)) (φ : G ≃* G) (k : ℕ) (V L : Subgroup M) : Prop :=
  ∀ a ∈ V, ∃ v : ℕ → M, v 0 = a ∧ ∀ x : G,
    (∏ j ∈ Finset.range (k + 1), ρ ((φ ^ j) x) (v j)) ∈ L

private lemma initial {k : ℕ} {V L : Subgroup M} (hv : StableUnder ρ V)
    (he : ∀ x a, σ (ρ x a) = ρ (φ x) (σ a)) (h : V.map (trace σ (k + 1)) ≤ L) :
    Test ρ φ k V L := by
  intro a ha
  refine ⟨fun j => (σ ^ j) a, by simp, fun x => ?_⟩
  have hh (j : ℕ) : (σ ^ j) (ρ x a) = ρ ((φ ^ j) x) ((σ ^ j) a) := by
    induction j with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ j ih =>
      rw [pow_succ', pow_succ']
      change σ ((σ ^ j) (ρ x a)) = ρ (φ ((φ ^ j) x)) (σ ((σ ^ j) a))
      rw [ih, he]
  have ht := h (mem_map_of_mem (trace σ (k + 1)) (hv x a ha))
  simpa only [trace_apply, hh] using ht

private lemma eliminate (hc : Flat ρ) {k : ℕ} {V L : Subgroup M} (ht : Test ρ φ (k + 1) V L)
    (x : G) :
    Test ρ φ k (V.map ((ρ x).toMonoidHom / (ρ ((φ ^ (k + 1)) x)).toMonoidHom))
      (L ⊔ L.map (ρ ((φ ^ (k + 1)) x)).toMonoidHom) := by
  let y := (φ ^ (k + 1)) x
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨v, hv, h⟩ := ht a ha
  refine ⟨fun j => ρ ((φ ^ j) x) (v j) / ρ y (v j), ?_, ?_⟩
  · simp only [pow_zero, hv]; rfl
  intro g
  let t (z : G) := ∏ j ∈ Finset.range (k + 2), ρ ((φ ^ j) z) (v j)
  have hh : t (g * x) / ρ y (t g) ∈ L ⊔ L.map (ρ y).toMonoidHom := by
    apply Subgroup.div_mem
    · exact (show L ≤ L ⊔ L.map (ρ y).toMonoidHom from le_sup_left) (h _)
    · exact (show L.map (ρ y).toMonoidHom ≤ L ⊔ L.map (ρ y).toMonoidHom from le_sup_right)
        (mem_map_of_mem _ (h g))
  have eq (j : ℕ) : ρ ((φ ^ j) (g * x)) (v j) / ρ y (ρ ((φ ^ j) g) (v j)) =
      ρ ((φ ^ j) g) (ρ ((φ ^ j) x) (v j) / ρ y (v j)) := by
    rw [map_mul, map_mul, map_div, flat_action hc y]
    rfl
  unfold t at hh
  rw [map_prod, ← Finset.prod_div_distrib] at hh
  simp_rw [eq] at hh
  rw [Finset.prod_range_succ] at hh
  simpa [y] using hh

private lemma test_zero {V L : Subgroup M} (h : Test ρ φ 0 V L) : V ≤ L := by
  intro a ha
  obtain ⟨v, hv, ht⟩ := h a ha
  simpa [hv] using ht 1

private lemma word_rank [Finite M] (hc : Flat ρ) {n : ℕ} {f : M →* M} (hw : Word ρ φ n f)
    (V L : Subgroup M) (ht : Test ρ φ n V L) (hl : RankLE L d) :
    RankLE (V.map f) (2 ^ n * d) := by
  induction hw generalizing V L d with
  | nil =>
    rw [Subgroup.map_id, pow_zero, one_mul]
    exact rank_mono (test_zero ht) hl
  | @step n f hf x ih =>
    have he := eliminate hc ht x
    let y := (φ ^ (n + 1)) x
    have h1 := rank_iso ((ρ y).subgroupMap L) hl
    have h2 := rank_join hl h1 (commutator_eq_bot_iff_le_centralizer.mpr
      (fun _ _ _ _ => mul_comm _ _))
    rw [← Subgroup.map_map, pow_succ (2 : ℕ) n, mul_assoc, two_mul]
    exact ih _ _ he h2

private lemma word_le (hc : Flat ρ) {n : ℕ} {f : M →* M} (hw : Word ρ φ n f)
    (V L : Subgroup M) (ht : Test ρ φ n V L) (hl : StableUnder ρ L) : V.map f ≤ L := by
  induction hw generalizing V with
  | nil => rw [Subgroup.map_id]; exact test_zero ht
  | @step n f hf x ih =>
    have he := eliminate hc ht x
    have hle : L.map (ρ ((φ ^ (n + 1)) x)).toMonoidHom ≤ L := by
      rintro _ ⟨a, ha, rfl⟩
      exact hl _ a ha
    rw [sup_eq_left.mpr hle] at he
    rw [← Subgroup.map_map]
    exact ih _ he

/-- The subgroup generated by the differences `ρ g x / x` with `x` in `V`. -/
private def stepSub (ρ : G →* (M ≃* M)) (V : Subgroup M) :=
  closure {z | ∃ g : G, ∃ x ∈ V, ρ g x / x = z}

/-- The iterates of `stepSub`. -/
private def iterSub (ρ : G →* (M ≃* M)) (V : Subgroup M) : ℕ → Subgroup M
  | 0 => V
  | n + 1 => iterSub ρ (stepSub ρ V) n

private lemma stable_closure {S : Set M} (h : ∀ g : G, ∀ a ∈ S, ρ g a ∈ S) :
    StableUnder ρ (closure S) := by
  intro g a ha
  have hl : closure S ≤ (closure S).comap (ρ g).toMonoidHom :=
    (Subgroup.closure_le _).mpr fun x hx => subset_closure (h g x hx)
  exact hl ha

private lemma step_stable (hc : Flat ρ) {V : Subgroup M} (hv : StableUnder ρ V) :
    StableUnder ρ (stepSub ρ V) := by
  apply stable_closure
  rintro g _ ⟨x, a, ha, rfl⟩
  exact ⟨x, ρ g a, hv g a ha, by rw [map_div, flat_action hc g x]⟩

private lemma iter_stable (hc : Flat ρ) {V : Subgroup M} (hv : StableUnder ρ V) (n : ℕ) :
    StableUnder ρ (iterSub ρ V n) := by
  induction n generalizing V with
  | zero => exact hv
  | succ n ih => exact ih (step_stable hc hv)

private lemma iter_add (ρ : G →* (M ≃* M)) (V : Subgroup M) (m n : ℕ) :
    iterSub ρ V (m + n) = iterSub ρ (iterSub ρ V m) n := by
  induction m generalizing V with
  | zero => rw [zero_add]; rfl
  | succ m ih => rw [Nat.succ_add, iterSub, ih]; rfl

private lemma moved_pow (hp : p.Prime) (ho : orderOf φ = p) (hm : moved φ = ⊤) (i : ℕ)
    (hi : 0 < i) (hl : i < p) : moved (φ ^ i) = ⊤ := by
  have hco := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi hl)).symm
  obtain ⟨m, _, h⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco hp.one_lt
  let ψ := φ ^ i
  have he : ψ ^ m = φ := by
    unfold ψ
    rw [← pow_mul, ← pow_mod_orderOf, ho, h, pow_one]
  have aux (n : ℕ) (x : G) : x / (ψ ^ n) x ∈ moved ψ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change x / ψ ((ψ ^ n) x) ∈ moved ψ
      rw [← div_mul_div_cancel _ ((ψ ^ n) x)]
      exact (moved ψ).mul_mem ih (mem_moved ψ _)
  apply top_unique
  rw [← hm]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x, rfl⟩
  have hh := aux m x
  rw [he] at hh
  exact hh

/-- If `φ` has prime order `p`, `moved φ = ⊤`, the action is commuting and `V` is stable, then for
`n < p` any subgroup containing the images of `V` under all words of length `n` contains
`iterSub ρ V n`. -/
private lemma by_words (hp : p.Prime) (ho : orderOf φ = p) (hm : moved φ = ⊤) (hc : Flat ρ)
    {V L : Subgroup M} (hv : StableUnder ρ V) (n : ℕ) (hn : n < p)
    (hw : ∀ f, Word ρ φ n f → V.map f ≤ L) : iterSub ρ V n ≤ L := by
  induction n generalizing V with
  | zero => simpa [iterSub] using hw _ .nil
  | succ n ih =>
    apply ih (step_stable hc hv) (by omega)
    intro f hf
    let T : Subgroup G := {
      carrier := {x | ∀ a ∈ V, f (ρ x a / a) ∈ L}
      one_mem' := by intro a _; simp
      mul_mem' := by
        intro x y hx hy a ha
        rw [map_mul]
        change f (ρ x (ρ y a) / a) ∈ L
        rw [← div_mul_div_cancel _ (ρ y a), map_mul]
        exact L.mul_mem (hx _ (hv y a ha)) (hy a ha)
      inv_mem' := by
        intro x hx a ha
        have hh := L.inv_mem (hx _ (hv x⁻¹ a ha))
        rwa [← map_inv, inv_div, map_inv, show ρ x ((ρ x)⁻¹ a) = a from (ρ x).apply_symm_apply a,
          ← map_inv] at hh }
    have ht : moved (φ ^ (n + 1)) ≤ T := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x, rfl⟩ a ha
      let y := (φ ^ (n + 1)) x
      let b := ρ y⁻¹ a
      have hz : ρ y b = a := by unfold b; rw [map_inv]; exact (ρ y).apply_symm_apply _
      have hh := hw _ (.step hf x) (mem_map_of_mem _ (hv y⁻¹ a ha))
      change f (ρ x b / ρ y b) ∈ L at hh
      rw [hz] at hh
      change f (ρ (x / y) a / a) ∈ L
      rw [div_eq_mul_inv x y, map_mul ρ]
      exact hh
    rw [moved_pow hp ho hm _ (Nat.succ_pos _) hn] at ht
    rw [Subgroup.map_le_iff_le_comap]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, a, ha, rfl⟩
    exact ht (mem_top x) a ha

private lemma stable_sup {V W : Subgroup M} (h : StableUnder ρ V) (k : StableUnder ρ W) :
    StableUnder ρ (V ⊔ W) := by
  intro g
  change V ⊔ W ≤ (V ⊔ W).comap (ρ g).toMonoidHom
  exact sup_le (fun a ha => (show V ≤ V ⊔ W from le_sup_left) (h g a ha))
    (fun a ha => (show W ≤ V ⊔ W from le_sup_right) (k g a ha))

private lemma stable_image {V : Subgroup M} (h : StableUnder ρ V)
    (he : ∀ x a, σ (ρ x a) = ρ (φ x) (σ a)) : StableUnder ρ (V.map σ.toMonoidHom) := by
  rintro g _ ⟨a, ha, rfl⟩
  exact ⟨_, h (φ.symm g) a ha, by simpa using he (φ.symm g) a⟩

private lemma rank_sup [Finite M] {V W : Subgroup M} (h : RankLE V d) (k : RankLE W r) :
    RankLE (V ⊔ W : Subgroup M) (d + r) :=
  rank_join h k (commutator_eq_bot_iff_le_centralizer.mpr (fun _ _ _ _ => mul_comm _ _))

/-- For finite `M` and `σ (ρ x a) = ρ (φ x) (σ a)` for all `x, a`, the trace of length `n` of a
stable subgroup of rank at most `d` lies in a stable subgroup of rank at most `n * d`. -/
private lemma trace_hull [Finite M] {V : Subgroup M} (hv : StableUnder ρ V) (hr : RankLE V d)
    (he : ∀ x a, σ (ρ x a) = ρ (φ x) (σ a)) (n : ℕ) :
    ∃ L : Subgroup M, StableUnder ρ L ∧ RankLE L (n * d) ∧ V.map (trace σ n) ≤ L := by
  induction n with
  | zero =>
    refine ⟨⊥, ?_, rank_bot _ _, ?_⟩
    · intro g a ha; simp_all only [Subgroup.mem_bot, map_one]
    · rintro _ ⟨a, ha, rfl⟩; simp [trace_apply]
  | succ n ih =>
    obtain ⟨L, hL, hrl, hvl⟩ := ih
    have hs (k : ℕ) : StableUnder ρ (V.map (σ ^ k).toMonoidHom) := by
      induction k with
      | zero =>
        rw [pow_zero]
        change StableUnder ρ (V.map (MonoidHom.id M))
        rwa [Subgroup.map_id]
      | succ k ih =>
        have hh := stable_image ih he
        rw [Subgroup.map_map] at hh
        rw [pow_succ']
        exact hh
    refine ⟨L ⊔ V.map (σ ^ n).toMonoidHom, stable_sup hL (hs n), ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact rank_sup hrl (rank_iso ((σ ^ n).subgroupMap V) hr)
    · rintro _ ⟨a, ha, rfl⟩
      rw [trace_apply, Finset.prod_range_succ, ← trace_apply]
      exact (L ⊔ V.map (σ ^ n).toMonoidHom).mul_mem
        ((show L ≤ L ⊔ V.map (σ ^ n).toMonoidHom from le_sup_left) (hvl (mem_map_of_mem _ ha)))
        ((show V.map (σ ^ n).toMonoidHom ≤ L ⊔ V.map (σ ^ n).toMonoidHom from le_sup_right)
          (mem_map_of_mem _ ha))

private lemma finite_hull [Finite M] (s : Finset M) (h : ∀ a ∈ s, ∃ L : Subgroup M,
    StableUnder ρ L ∧ RankLE L d ∧ a ∈ L) : ∃ L : Subgroup M, StableUnder ρ L ∧
      RankLE L (s.card * d) ∧ (s : Set M) ⊆ L := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊥, ?_, rank_bot _ _, by simp⟩
    intro g a ha; simpa using congrArg (ρ g) (Subgroup.mem_bot.mp ha)
  | @insert a s ha ih =>
    obtain ⟨L, hl, hr, hs⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    obtain ⟨V, hv, hr', ha'⟩ := h a (by simp)
    refine ⟨L ⊔ V, stable_sup hl hv, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
      exact rank_sup hr hr'
    · rw [Finset.coe_insert]
      exact Set.insert_subset ((show V ≤ L ⊔ V from le_sup_right) ha')
        (fun _ hx => (show L ≤ L ⊔ V from le_sup_left) (hs hx))

/-- The rank bound after `2 * (p - 1)` steps in `flat_bound`. -/
private def bound (p r : ℕ) := r * (p * (2 ^ (p - 1) * r))

/-- For a commuting action on a finite abelian `q`-group, let `φ` have prime order `p` with
`moved φ = ⊤`, and let `σ` be compatible with the action, satisfy `σ ^ p = 1` and have fixed
subgroup of rank at most `r`. After `p - 1 + (p - 1)` steps the image has rank at most
`bound p r`. -/
private theorem flat_bound {q : ℕ} [hq : Fact q.Prime] [Finite M] (hM : IsPGroup q M)
    (hp : p.Prime) (ho : orderOf φ = p) (hm : moved φ = ⊤) (hc : Flat ρ)
    (hs : σ ^ p = 1) (he : ∀ x a, σ (ρ x a) = ρ (φ x) (σ a))
    (hr : RankLE (fixedSubgroup σ) r) :
    RankLE (iterSub ρ ⊤ (p - 1 + (p - 1))) (bound p r) := by
  let k := p - 1
  have hk : k + 1 = p := Nat.sub_add_cancel hp.pos
  have hlt : k < p := hk ▸ Nat.lt_succ_self k
  let V := iterSub ρ ⊤ k
  let W : Set M := {a | ∃ f, Word ρ φ k f ∧ a ∈ f.range}
  have htop : StableUnder ρ ⊤ := fun _ _ _ => mem_top _
  have hv : V ≤ closure W := by
    apply by_words hp ho hm hc htop k hlt
    intro f hf
    rw [Subgroup.map_top]
    exact fun a ha => subset_closure (show a ∈ W from ⟨f, hf, ha⟩)
  have ht : Test ρ φ k ⊤ (fixedSubgroup σ) := by
    apply initial htop he
    rw [hk]
    rintro _ ⟨a, _, rfl⟩
    exact trace_mem hs _
  let S := trace σ p '' W
  let T := closure S
  have hle : T ≤ fixedSubgroup σ := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a, _, rfl⟩
    exact trace_mem hs _
  obtain ⟨s, hcard, hsub, hgen⟩ := select_generators hM S T rfl
    (index_of_rank (hM.to_subgroup T) (rank_mono hle hr))
  have ha (a : M) (h : a ∈ s) : ∃ L : Subgroup M, StableUnder ρ L ∧
      RankLE L (p * (2 ^ k * r)) ∧ a ∈ L := by
    obtain ⟨b, ⟨f, hf, hb⟩, rfl⟩ := hsub h
    have hfr := word_rank hc hf ⊤ _ ht hr
    rw [Subgroup.map_top] at hfr
    obtain ⟨L, hL, hrl, hl⟩ := trace_hull (word_stable hc hf) hfr he p
    exact ⟨L, hL, hrl, hl (mem_map_of_mem _ hb)⟩
  obtain ⟨L, hL, hR, hS⟩ := finite_hull s ha
  have htl : T ≤ L := by rw [← hgen, Subgroup.closure_le]; exact hS
  have ht' : Test ρ φ k V L := by
    apply initial (iter_stable hc htop k) he
    rw [hk]
    exact (Subgroup.map_mono hv).trans (by rw [MonoidHom.map_closure]; exact htl)
  rw [iter_add]
  exact rank_mono (by_words hp ho hm hc (iter_stable hc htop k) k hlt
    (fun f hf => word_le hc hf V L ht' hL)) (rank_weak hR (Nat.mul_le_mul_right _ hcard))

private lemma iter_shift (ρ : G →* (M ≃* M)) (V : Subgroup M) (n : ℕ) :
    iterSub ρ V (n + 1) = stepSub ρ (iterSub ρ V n) := by rw [iter_add]; rfl

/-- The number of steps in `relative_step` for a commuting action modulo a subgroup. -/
private def length (p : ℕ) := p - 1 + (p - 1) + 1

/-- The corank bound in `relative_step`. -/
private def cost (p r : ℕ) := SamePrime.autBound (bound p r)

end CommutingAction

namespace ClassTwoAction

/-! ### Groups of operators of class at most two -/

open RankTools CommutingAction Corank

variable {M : Type} [CommGroup M] {φ : G ≃* G} {ρ : G →* (M ≃* M)}

/-- Trace interpolation with a restricted set `W` of allowable translations. -/
private def Covers (ρ : G →* (M ≃* M)) (φ : G ≃* G) (n : ℕ) (W : Subgroup G) (L : Subgroup M)
    (a : M) : Prop :=
  ∃ v : ℕ → M, v 0 = a ∧ ∀ g ∈ W, (∏ j ∈ Finset.range (n + 1), ρ ((φ ^ j) g) (v j)) ∈ L

/-- The subgroup of the elements that satisfy `Covers`. -/
private def covered (ρ : G →* (M ≃* M)) (φ : G ≃* G) (n : ℕ) (W : Subgroup G) (L : Subgroup M) :
    Subgroup M where
  carrier := {a | Covers ρ φ n W L a}
  one_mem' := ⟨fun _ => 1, rfl, fun _ _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨v, hv, h⟩ ⟨u, hu, k⟩
    refine ⟨fun j => v j * u j, by simp [hv, hu], ?_⟩
    intro g hg
    simp only [map_mul, Finset.prod_mul_distrib]
    exact L.mul_mem (h _ hg) (k _ hg)
  inv_mem' := by
    rintro a ⟨v, hv, h⟩
    refine ⟨fun j => (v j)⁻¹, by simp [hv], ?_⟩
    intro g hg
    simp only [map_inv, Finset.prod_inv_distrib]
    exact L.inv_mem (h _ hg)

variable {n : ℕ} {W U : Subgroup G} {L R V : Subgroup M}

private lemma cov_mono (hu : U ≤ W) (hl : L ≤ R) :
    covered ρ φ n W L ≤ covered ρ φ n U R := by
  rintro a ⟨v, hv, h⟩
  exact ⟨v, hv, fun g hg => hl (h _ (hu hg))⟩

private lemma cov_translate (hu : U.map φ.toMonoidHom = U) {s : G} (hs : s ∈ centralizer U)
    {a : M} (ha : a ∈ covered ρ φ n U L) :
    ρ s a ∈ covered ρ φ n U (L.map (ρ s).toMonoidHom) := by
  obtain ⟨v, hv, h⟩ := ha
  refine ⟨fun j => ρ s (v j), congrArg (ρ s) hv, ?_⟩
  intro g hg
  have hmem (j : ℕ) : (φ ^ j) g ∈ U := by
    induction j with
    | zero => rwa [pow_zero]
    | succ j ih =>
      rw [pow_succ']
      exact hu.le (mem_map_of_mem φ.toMonoidHom ih)
  have hx (j : ℕ) : ρ s (ρ ((φ ^ j) g) (v j)) = ρ ((φ ^ j) g) (ρ s (v j)) := by
    have hc : Commute s ((φ ^ j) g) := (mem_centralizer_iff.mp hs _ (hmem j)).symm
    exact DFunLike.congr_fun (hc.map ρ).eq (v j)
  refine ⟨_, h g hg, ?_⟩
  rw [map_prod]
  exact Finset.prod_congr rfl (fun j _ => hx j)

private lemma eliminate (hu : U ≤ W) (hs : U.map φ.toMonoidHom = U)
    {x : G} (hx : x ∈ W) (hc : (φ ^ (n + 1)) x ∈ centralizer U)
    {a : M} (ha : a ∈ covered ρ φ (n + 1) W L) :
    ρ x a / ρ ((φ ^ (n + 1)) x) a ∈
      covered ρ φ n U (L ⊔ L.map (ρ ((φ ^ (n + 1)) x)).toMonoidHom) := by
  let y := (φ ^ (n + 1)) x
  obtain ⟨v, hv, h⟩ := ha
  refine ⟨fun j => ρ ((φ ^ j) x) (v j) / ρ y (v j), by simp [hv, y], ?_⟩
  intro g hg
  have hmem (j : ℕ) : (φ ^ j) g ∈ U := by
    induction j with
    | zero => rwa [pow_zero]
    | succ j ih => rw [pow_succ']; exact hs.le (mem_map_of_mem φ.toMonoidHom ih)
  let t (z : G) := ∏ j ∈ Finset.range (n + 2), ρ ((φ ^ j) z) (v j)
  have hh : t (g * x) / ρ y (t g) ∈ L ⊔ L.map (ρ y).toMonoidHom := by
    apply Subgroup.div_mem
    · exact (show L ≤ L ⊔ L.map (ρ y).toMonoidHom from le_sup_left) (h _ (W.mul_mem (hu hg) hx))
    · exact (show L.map (ρ y).toMonoidHom ≤ L ⊔ L.map (ρ y).toMonoidHom from le_sup_right)
        (mem_map_of_mem _ (h g (hu hg)))
  have eq (j : ℕ) : ρ ((φ ^ j) (g * x)) (v j) / ρ y (ρ ((φ ^ j) g) (v j)) =
      ρ ((φ ^ j) g) (ρ ((φ ^ j) x) (v j) / ρ y (v j)) := by
    have he : Commute y ((φ ^ j) g) := (mem_centralizer_iff.mp hc _ (hmem j)).symm
    have ht : ρ y (ρ ((φ ^ j) g) (v j)) = ρ ((φ ^ j) g) (ρ y (v j)) :=
      DFunLike.congr_fun (he.map ρ).eq _
    rw [map_mul, map_mul, map_div, ht]; rfl
  unfold t at hh
  rw [map_prod, ← Finset.prod_div_distrib] at hh
  simp_rw [eq] at hh
  rw [Finset.prod_range_succ] at hh
  simpa [y] using hh

/-- For `V` stable under `ρ`, the elements `x` with `ρ x a / a ∈ B` for every `a ∈ V`. No
invariance of `B` is needed. -/
private def sends (ρ : G →* (M ≃* M)) {V : Subgroup M} (hv : StableUnder ρ V) (B : Subgroup M) :
    Subgroup G where
  carrier := {x | ∀ a ∈ V, ρ x a / a ∈ B}
  one_mem' := by intro a _; simp
  mul_mem' := by
    intro x y hx hy a ha
    rw [map_mul]
    change ρ x (ρ y a) / a ∈ B
    rw [← div_mul_div_cancel _ (ρ y a)]
    exact B.mul_mem (hx _ (hv y a ha)) (hy a ha)
  inv_mem' := by
    intro x hx a ha
    have hh := B.inv_mem (hx _ (hv x⁻¹ a ha))
    rwa [inv_div, map_inv, show ρ x ((ρ x)⁻¹ a) = a from (ρ x).apply_symm_apply a, ← map_inv] at hh

private lemma sends_mono (hv : StableUnder ρ V) (hle : L ≤ R) : sends ρ hv L ≤ sends ρ hv R :=
  fun _ h a ha => hle (h a ha)

/-- Let `M` be finite, `V` stable under `ρ`, `V ≤ covered ρ φ (n + 1) W L` and `L` of rank at most
`d`. If `U ≤ W` is `φ`-invariant, `x ∈ W`, and `(φ ^ (n + 1)) x` and `y` centralize `U`, the
differences on `V` induced by `⁅x / (φ ^ (n + 1)) x, y⁆` lie in `covered ρ φ n U R` for some `R` of
rank at most `(d + d) + (d + d)`. -/
private lemma sends_pair [Finite M] (hv : StableUnder ρ V) (hV : V ≤ covered ρ φ (n + 1) W L)
    (hr : RankLE L d) (hu : U ≤ W) (hs : U.map φ.toMonoidHom = U)
    {x y : G} (hx : x ∈ W) (hc : (φ ^ (n + 1)) x ∈ centralizer U) (hy : y ∈ centralizer U) :
    ∃ R : Subgroup M, RankLE R ((d + d) + (d + d)) ∧
      ⁅x / (φ ^ (n + 1)) x, y⁆ ∈ sends ρ hv (covered ρ φ n U R) := by
  let z := (φ ^ (n + 1)) x
  let a := x / z
  let D := L ⊔ L.map (ρ z).toMonoidHom
  have hd : RankLE D (d + d) := rank_sup hr (rank_iso ((ρ z).subgroupMap L) hr)
  let E := D.map (ρ y).toMonoidHom
  refine ⟨D ⊔ E, rank_sup hd (rank_iso ((ρ y).subgroupMap D) hd), ?_⟩
  have ha : a ∈ sends ρ hv (covered ρ φ n U D) := by
    intro b hb
    let c := ρ z⁻¹ b
    have h1 := eliminate hu hs hx hc (hV (hv z⁻¹ b hb))
    change ρ x c / ρ z c ∈ covered ρ φ n U D at h1
    rw [show ρ z c = b by unfold c; rw [map_inv]; exact (ρ z).apply_symm_apply _] at h1
    unfold a
    rw [div_eq_mul_inv x z, map_mul ρ]
    exact h1
  have hh : y * a * y⁻¹ ∈ sends ρ hv (covered ρ φ n U E) := by
    intro b hb
    have ht := cov_translate hs hy (ha _ (hv y⁻¹ b hb))
    rw [map_div, show ρ y (ρ y⁻¹ b) = b by rw [map_inv]; exact (ρ y).apply_symm_apply _] at ht
    rw [map_mul, map_mul]
    exact ht
  change ⁅a, y⁆ ∈ sends ρ hv (covered ρ φ n U (D ⊔ E))
  rw [show ⁅a, y⁆ = a * (y * a * y⁻¹)⁻¹ by simp [commutatorElement_def, mul_assoc]]
  exact Subgroup.mul_mem _ (sends_mono hv (cov_mono le_rfl le_sup_left) ha)
    (Subgroup.inv_mem _ (sends_mono hv (cov_mono le_rfl le_sup_right) hh))

variable {q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

/-- The assumptions on the acting group only; the module may have arbitrary rank. -/
private structure Pairing (φ : G ≃* G) (r : ℕ) : Prop where
  central : _root_.commutator G ≤ center G
  fixed : _root_.commutator G ≤ fixedSubgroup φ
  moved_top : moved φ = ⊤
  rank : RankLE (fixedSubgroup φ) r

variable (h : Pairing φ r)

include h in
private lemma comm_central (x y : G) : ⁅x, y⁆ ∈ center G :=
  h.central (commutator_mem_commutator (mem_top _) (mem_top _))

/-- The homomorphism `x ↦ ⁅x, y⁆` for an arbitrary chosen element `y` under the `Pairing`
hypotheses. -/
private def pairHom (h : Pairing φ r) (y : G) : G →* G where
  toFun x := ⁅x, y⁆
  map_one' := commutatorElement_one_left _
  map_mul' x z := by
    rw [commutatorElement_mul_left_eq_conj_mul,
      mem_center_iff.mp (comm_central h z y) x, mul_inv_cancel_right]
    exact mem_center_iff.mp (comm_central h x y) _

include h in
private lemma fixed_central : fixedSubgroup φ ≤ center G := by
  intro a ha
  let e := pairHom h a
  have hle : moved φ ≤ e.ker := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    change e (x / φ x) = 1
    rw [map_div, div_eq_one]
    have hf := h.fixed (show ⁅x, a⁆ ∈ _root_.commutator G from
      commutator_mem_commutator (mem_top _) (mem_top _))
    change φ ⁅x, a⁆ = ⁅x, a⁆ at hf
    rw [map_commutatorElement, show φ a = a from ha] at hf
    exact hf.symm
  rw [h.moved_top] at hle
  exact mem_center_iff.mpr fun g => (commutatorElement_eq_one_iff_commute.mp
    (show ⁅g, a⁆ = 1 from hle (mem_top g))).eq

private lemma map_pow_eq (hs : W.map φ.toMonoidHom = W) (i : ℕ) :
    W.map (φ ^ i).toMonoidHom = W := by
  induction i with
  | zero => rw [pow_zero]; exact Subgroup.map_id W
  | succ i ih =>
    rw [pow_succ']
    change W.map (φ.toMonoidHom.comp (φ ^ i).toMonoidHom) = _
    rw [← Subgroup.map_map, ih, hs]

/-- The commutators `⁅x / (φ ^ i) x, y⁆` with both `x` and `y` in `W`. -/
private def commPairs (φ : G ≃* G) (i : ℕ) (W : Subgroup G) : Set G :=
  {z | ∃ x ∈ W, ∃ y ∈ W, ⁅x / (φ ^ i) x, y⁆ = z}

include hp hq h in
/-- For distinct primes `p` and `q`, let `G` be a finite `q`-group with `Pairing φ r` and
`orderOf φ = p`. If `W` is `φ`-invariant and `0 < i < p`, then `commPairs φ i W` generates
`⁅W, W⁆`. -/
private lemma gen [Finite G] (hG : IsPGroup q G) (hne : q ≠ p) (ho : orderOf φ = p)
    (hs : W.map φ.toMonoidHom = W) (i : ℕ) (hi : 0 < i) (hl : i < p) :
    closure (commPairs φ i W) = ⁅W, W⁆ := by
  have hpow : (φ ^ i) ^ p = 1 := by rw [pow_right_comm, ← ho, pow_orderOf_eq_one, one_pow]
  obtain ⟨ψ, he, hψ⟩ := restrictPower (φ ^ i) hpow W (map_pow_eq hs i)
  have hfix : ∀ a : fixedSubgroup ψ, a.val.val ∈ center G := by
    intro a
    have hh : (φ ^ i) a.val.val = a.val.val := by
      rw [← hψ, show ψ a.val = a.val from a.property]
    have hco := (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi hl)).symm
    obtain ⟨m, _, hx⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco hp.out.one_lt
    have hφ : (φ ^ i) ^ m = φ := by rw [← pow_mul, ← pow_mod_orderOf, ho, hx, pow_one]
    have hv (j : ℕ) : ((φ ^ i) ^ j) a.val.val = a.val.val := by
      induction j with
      | zero => rw [pow_zero]; rfl
      | succ j ih =>
        rw [pow_succ']
        change (φ ^ i) (((φ ^ i) ^ j) _) = _
        rw [ih, hh]
    apply fixed_central h
    exact (show φ a.val.val = a.val.val by rw [← hφ]; exact hv m)
  refine le_antisymm ?_ ?_
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact commutator_mem_commutator (W.div_mem hx ((map_pow_eq hs i).le
      (mem_map_of_mem (φ ^ i).toMonoidHom hx))) hy
  rw [commutator_le]
  intro x hx y hy
  let e := (pairHom h y).comp W.subtype
  let T := closure (commPairs φ i W)
  have hle : moved ψ ≤ T.comap e := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a, rfl⟩
    change ⁅(a / ψ a : W).val, y⁆ ∈ T
    rw [Subgroup.coe_div, hψ]
    exact subset_closure (show _ ∈ commPairs φ i W from ⟨a, a.property, y, hy, rfl⟩)
  let f := QuotientGroup.mk' (moved ψ)
  obtain ⟨a, ha⟩ := fixed_lift (hG.to_subgroup W) hne ψ he (moved ψ) (mem_moved ψ) (f ⟨x, hx⟩)
  have hm : (⟨x, hx⟩ : W) / a.val ∈ moved ψ := by
    apply (QuotientGroup.eq_one_iff _).mp
    change f (_ / _) = 1
    rw [map_div, div_eq_one]
    exact ha.symm
  have h1 : e a.val = 1 := commutatorElement_eq_one_iff_commute.mpr
    (show Commute a.val.val y from (mem_center_iff.mp (hfix a) y).symm)
  have hz : e ((⟨x, hx⟩ : W) / a.val) ∈ T := hle hm
  rw [map_div, h1, div_one] at hz
  exact hz

include h in
private lemma cost_one [Finite G] (x : G) : (centralizer {x} : Subgroup G).Normal ∧
    Cost (centralizer {x} : Subgroup G) r := by
  let e := pairHom h x
  have he : centralizer {x} = e.ker := by
    ext g
    rw [mem_centralizer_singleton_iff, MonoidHom.mem_ker]
    exact commutatorElement_eq_one_iff_commute.symm
  rw [he]
  refine ⟨inferInstance, cost_of_rank _ (rank_iso (QuotientGroup.quotientKerEquivRange e).symm ?_)⟩
  apply rank_mono _ h.rank
  rintro _ ⟨g, rfl⟩
  exact h.fixed (commutator_mem_commutator (mem_top g) (mem_top x))

include h in
private lemma cost_many [Finite G] (s : Finset G) : (centralizer (s : Set G)).Normal ∧
    Cost (centralizer (s : Set G)) (s.card * r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have ht : centralizer (↑(∅ : Finset G) : Set G) = ⊤ := by simp
    rw [ht]
    exact ⟨inferInstance, fun X _ e => ⟨∅, by simp⟩⟩
  | @insert x s hx ih =>
    have he : centralizer (↑(insert x s) : Set G) = centralizer (s : Set G) ⊓ centralizer {x} := by
      ext g
      simp only [Finset.coe_insert, mem_inf, mem_centralizer_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · exact fun h => ⟨fun a ha => h a (Or.inr ha), fun a ha => h a (Or.inl ha)⟩
      · exact fun h a ha => ha.elim (h.2 a) (h.1 a)
    obtain ⟨hn, hcost⟩ := ih
    obtain ⟨hn', hcost'⟩ := cost_one h x
    rw [he, Finset.card_insert_of_notMem hx, Nat.succ_mul]
    exact ⟨inferInstance, hcost.inf hcost'⟩

omit hp in
include h in
private lemma orbit_cost [Finite G] (ho : orderOf φ = p) (s : Finset G) :
    ∃ B : Subgroup G, B.Normal ∧ B.map φ.toMonoidHom = B ∧
      Cost B (p * s.card * r) ∧ ∀ x ∈ s, x ∈ centralizer B := by
  classical
  let _ := Fintype.ofFinite (zpowers φ)
  let F := fun z : zpowers φ × ↥s => z.1.val z.2.val
  let t := Finset.univ.image F
  let B := centralizer (t : Set G)
  obtain ⟨hn, hk⟩ := cost_many h t
  refine ⟨B, hn, SamePrime.invariant φ B ?_, hk.weaken ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨⟨a, z⟩, _, rfl⟩ := Finset.mem_image.mp hy
    let b : zpowers φ := ⟨φ, mem_zpowers φ⟩
    have hmem : F (b⁻¹ * a, z) ∈ t := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hc := mem_centralizer_iff.mp hx _ hmem
    have he : φ (F (b⁻¹ * a, z)) = F (a, z) := φ.apply_symm_apply _
    simpa only [map_mul, he] using congrArg φ hc
  · apply Nat.mul_le_mul_right
    exact Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, ← Nat.card_eq_fintype_card,
        Nat.card_zpowers, ho])
  · intro x hx g hg
    have hmem : x ∈ t := Finset.mem_image.mpr ⟨(1, ⟨x, hx⟩), Finset.mem_univ _, rfl⟩
    exact (mem_centralizer_iff.mp hg x hmem).symm

/-- The corank bound for one elimination step in `pick`. -/
private def budget (p r : ℕ) := p * (r + r) * r

/-- The rank bound for the exceptional subgroup in `pick`. -/
private def loss (r d : ℕ) := r * ((d + d) + (d + d))

/-- The rank bound after `n` elimination steps in `descend`. -/
private def endRank (r : ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | n + 1, d => endRank r n (loss r d)

private lemma merge [Finite M] (hv : StableUnder ρ V) (s : Finset G)
    (he : ∀ z ∈ s, ∃ B : Subgroup M, RankLE B d ∧ z ∈ sends ρ hv (covered ρ φ n W B)) :
    ∃ B : Subgroup M, RankLE B (s.card * d) ∧
      closure (s : Set G) ≤ sends ρ hv (covered ρ φ n W B) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, rank_bot _ _, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨D, hd, hs⟩ := ih fun z hz => he z (Finset.mem_insert_of_mem hz)
    obtain ⟨E, hE, he'⟩ := he x (by simp)
    rw [Finset.card_insert_of_notMem hx, Nat.succ_mul]
    refine ⟨D ⊔ E, rank_sup hd hE, ?_⟩
    rw [Subgroup.closure_le, Finset.coe_insert]
    exact Set.insert_subset (sends_mono hv (cov_mono le_rfl le_sup_right) he')
      (fun _ hz => sends_mono hv (cov_mono le_rfl le_sup_left) (hs (subset_closure hz)))

include h hp hq in
/-- For distinct primes `p` and `q`, let a finite `q`-group `G` with `Pairing φ r` and
`orderOf φ = p` act on a finite abelian group `M`. Suppose `W` is `φ`-invariant, `n + 1 < p`, `V`
is stable under `ρ`, `V ≤ covered ρ φ (n + 1) W L` and `L` has rank at most `d`. There are a
`φ`-invariant normal subgroup `B` of corank at most `budget p r` and a subgroup `R` of rank at most
`loss r d` such that the differences on `V` induced by `⁅W, W⁆` lie in
`covered ρ φ n (W ⊓ B) R`. -/
private lemma pick [Finite G] [Finite M] (hG : IsPGroup q G) (hne : q ≠ p) (ho : orderOf φ = p)
    (hs : W.map φ.toMonoidHom = W) (hlt : n + 1 < p)
    (hv : StableUnder ρ V) (hV : V ≤ covered ρ φ (n + 1) W L) (hr : RankLE L d) :
    ∃ B : Subgroup G, B.Normal ∧ B.map φ.toMonoidHom = B ∧ Cost B (budget p r) ∧
      ∃ R : Subgroup M, RankLE R (loss r d) ∧ ⁅W, W⁆ ≤ sends ρ hv (covered ρ φ n (W ⊓ B) R) := by
  classical
  have hcw : RankLE (⁅W, W⁆ : Subgroup G) r :=
    rank_mono ((commutator_mono le_top le_top).trans h.fixed) h.rank
  obtain ⟨s, hcard, hsub, hgen⟩ := select_generators hG _ _
    (gen h hG hne ho hs _ (Nat.succ_pos _) hlt) (index_of_rank (hG.to_subgroup _) hcw)
  choose x hx y hy he using fun z : s =>
    (show ∃ x ∈ W, ∃ y ∈ W, ⁅x / (φ ^ (n + 1)) x, y⁆ = (z : G) from hsub z.property)
  let t := Finset.univ.image (fun z : s => (φ ^ (n + 1)) (x z)) ∪ Finset.univ.image y
  obtain ⟨B, hn, hb, hcost, hcent⟩ := orbit_cost h ho t
  have hle : t.card ≤ r + r := (Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans (by simpa using hcard))
      (Finset.card_image_le.trans (by simpa using hcard)))
  refine ⟨B, hn, hb, hcost.weaken (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)), ?_⟩
  have hs' : (W ⊓ B).map φ.toMonoidHom = W ⊓ B := by
    apply SamePrime.invariant
    intro a ha
    exact ⟨hs.le (mem_map_of_mem _ ha.1), hb.le (mem_map_of_mem _ ha.2)⟩
  have hpair (a : G) (ha : a ∈ s) : ∃ R : Subgroup M, RankLE R ((d + d) + (d + d)) ∧
      a ∈ sends ρ hv (covered ρ φ n (W ⊓ B) R) := by
    let z : s := ⟨a, ha⟩
    have hl : centralizer (B : Set G) ≤ centralizer ((W ⊓ B : Subgroup G) : Set G) :=
      centralizer_le (show (W ⊓ B : Subgroup G) ≤ B from inf_le_right)
    have hx' : (φ ^ (n + 1)) (x z) ∈ centralizer (W ⊓ B : Subgroup G) := hl
      (hcent _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ z))))
    have hy' : y z ∈ centralizer (W ⊓ B : Subgroup G) := hl
      (hcent _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ z))))
    obtain ⟨R, hR, hh⟩ := sends_pair hv hV hr inf_le_left hs' (hx z) hx' hy'
    rw [he z] at hh
    exact ⟨_, hR, hh⟩
  obtain ⟨R, hR, hh⟩ := merge hv s hpair
  rw [hgen] at hh
  exact ⟨R, rank_weak hR (Nat.mul_le_mul_right _ hcard), hh⟩

/-- One step of the action of a subgroup on an external abelian module. -/
private def layer (ρ : G →* (M ≃* M)) (V : Subgroup M) (D : Subgroup G) :=
  closure {z | ∃ g ∈ D, ∃ v ∈ V, ρ g v / v = z}

private lemma layer_mono {S T : Subgroup M} {D E : Subgroup G} (hs : S ≤ T) (hd : D ≤ E) :
    layer ρ S D ≤ layer ρ T E := by
  apply closure_mono
  rintro _ ⟨g, hg, a, ha, rfl⟩
  exact ⟨g, hd hg, a, hs ha, rfl⟩

private lemma layer_stable (hv : StableUnder ρ V) (D : Subgroup G) [D.Normal] :
    StableUnder ρ (layer ρ V D) := by
  apply stable_closure
  rintro x _ ⟨g, hg, a, ha, rfl⟩
  refine ⟨x * g * x⁻¹, (inferInstance : D.Normal).conj_mem _ hg x, _, hv x a ha, ?_⟩
  rw [map_div, show ρ (x * g * x⁻¹) (ρ x a) = ρ x (ρ g a) by
    change (ρ (x * g * x⁻¹) * ρ x) a = (ρ x * ρ g) a
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]]

/-- The iterates of `layer`. -/
private def tower (ρ : G →* (M ≃* M)) (V : Subgroup M) (D : Subgroup G) : ℕ → Subgroup M
  | 0 => V
  | n + 1 => tower ρ (layer ρ V D) D n

private lemma tower_mono {S T : Subgroup M} {D E : Subgroup G} (hs : S ≤ T) (hd : D ≤ E) (n : ℕ) :
    tower ρ S D n ≤ tower ρ T E n := by
  induction n generalizing S T with
  | zero => exact hs
  | succ n ih => exact ih (layer_mono hs hd)

include h hp hq in
/-- For distinct primes `p` and `q`, let a finite `q`-group `G` with `Pairing φ r` and
`orderOf φ = p` act on a finite abelian group `M`. Suppose `W` is normal and `φ`-invariant,
`n < p`, `V` is stable under `ρ`, `V ≤ covered ρ φ n W L` and `L` has rank at most `d`. Some
subgroup `B` of corank at most `n * budget p r` gives a `φ`-invariant normal `U = W ⊓ B` with
`tower ρ V ⁅U, U⁆ n` of rank at most `endRank r n d`. -/
private lemma descend [Finite G] [Finite M] (hG : IsPGroup q G) (hne : q ≠ p) (ho : orderOf φ = p)
    [W.Normal] (hs : W.map φ.toMonoidHom = W) (hlt : n < p)
    (hv : StableUnder ρ V) (hV : V ≤ covered ρ φ n W L) (hr : RankLE L d) :
    ∃ U : Subgroup G, U.Normal ∧ U.map φ.toMonoidHom = U ∧ U ≤ W ∧
      ∃ B : Subgroup G, Cost B (n * budget p r) ∧ U = W ⊓ B ∧
      RankLE (tower ρ V ⁅U, U⁆ n) (endRank r n d) := by
  induction n generalizing W V L d with
  | zero =>
    refine ⟨W, inferInstance, hs, le_rfl, ⊤, fun _ _ _ => ⟨∅, by simp⟩, (inf_top_eq _).symm,
      rank_mono (show V ≤ L from ?_) hr⟩
    intro a ha
    obtain ⟨v, hv', ht⟩ := hV ha
    simpa [hv'] using ht 1 W.one_mem
  | succ n ih =>
    obtain ⟨B, hn, hb, hcost, R, hR, hsend⟩ := pick h hG hne ho hs hlt hv hV hr
    have hl : layer ρ V ⁅W, W⁆ ≤ covered ρ φ n (W ⊓ B) R := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨g, hg, a, ha, rfl⟩
      exact hsend hg a ha
    have hs' : (W ⊓ B).map φ.toMonoidHom = W ⊓ B := by
      apply SamePrime.invariant
      intro a ha
      exact ⟨hs.le (mem_map_of_mem _ ha.1), hb.le (mem_map_of_mem _ ha.2)⟩
    obtain ⟨U, hu, he, hle, C, hc, heq, hlast⟩ := ih hs' (by omega)
      (layer_stable hv _) hl hR
    have hw : U ≤ W := hle.trans inf_le_left
    refine ⟨U, hu, he, hw, B ⊓ C, ?_, by rw [heq, inf_assoc], ?_⟩
    · rw [Nat.succ_mul, add_comm]
      exact hcost.inf hc
    · rw [tower, endRank]
      exact rank_mono (tower_mono (layer_mono le_rfl (commutator_mono hw hw)) le_rfl _) hlast

include h hp hq in
/-- For a finite `q`-group with `Pairing φ r` and `φ` of prime order `p ≠ q`, acting on a finite
abelian group with a compatible `σ` satisfying `σ ^ p = 1` and fixed-subgroup rank at most `r`,
some invariant normal `U` of corank at most `(p - 1) * budget p r` leaves rank at most
`endRank r (p - 1) r` after `p - 1` steps with `⁅U, U⁆`. -/
private theorem orthogonal_bound [Finite G] [Finite M] (hG : IsPGroup q G) (hne : q ≠ p)
    (ho : orderOf φ = p) (ρ : G →* (M ≃* M)) (σ : M ≃* M) (hs : σ ^ p = 1)
    (he : ∀ x a, σ (ρ x a) = ρ (φ x) (σ a)) (hr : RankLE (fixedSubgroup σ) r) :
    ∃ U : Subgroup G, U.Normal ∧ U.map φ.toMonoidHom = U ∧ Cost U ((p - 1) * budget p r) ∧
      RankLE (tower ρ ⊤ ⁅U, U⁆ (p - 1)) (endRank r (p - 1) r) := by
  have hv : StableUnder ρ ⊤ := fun _ _ _ => mem_top _
  have ht : Test ρ φ (p - 1) ⊤ (fixedSubgroup σ) := by
    apply initial hv he
    rw [Nat.sub_add_cancel hp.out.pos]
    rintro _ ⟨a, _, rfl⟩
    exact trace_mem hs _
  have hh : (⊤ : Subgroup M) ≤ covered ρ φ (p - 1) ⊤ (fixedSubgroup σ) := by
    intro a ha
    obtain ⟨v, hv', hu⟩ := ht a ha
    exact ⟨v, hv', fun g _ => hu g⟩
  obtain ⟨U, hn, hu, _, B, hb, heq, hout⟩ := descend h hG hne ho
    (Subgroup.map_top_of_surjective _ φ.surjective) (Nat.sub_lt hp.out.pos Nat.one_pos) hv hh hr
  rw [top_inf_eq] at heq
  exact ⟨U, hn, hu, heq.symm ▸ hb, hout⟩

omit hp in
include h in
private lemma trim [Finite G] (ho : orderOf φ = p) [W.Normal] (hs : W.map φ.toMonoidHom = W)
    (hc : Cost W d) : ∃ T : Subgroup G, T.Normal ∧ T.map φ.toMonoidHom = T ∧ T ≤ W ∧
      Cost T (d + p * d * r) ∧ ⁅T, ⊤⁆ ≤ ⁅W, W⁆ := by
  classical
  obtain ⟨s, hs', hgen⟩ := hc G (MonoidHom.id G)
  rw [Subgroup.comap_id] at hgen
  obtain ⟨B, hn, hb, hcost, hcent⟩ := orbit_cost h ho s
  refine ⟨W ⊓ B, inferInstance, SamePrime.invariant φ _ ?_, inf_le_left,
    hc.inf (hcost.weaken (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs'))), ?_⟩
  · intro a ha
    exact ⟨hs.le (mem_map_of_mem _ ha.1), hb.le (mem_map_of_mem _ ha.2)⟩
  · have hl : closure (s : Set G) ≤ centralizer (W ⊓ B : Subgroup G) := by
      apply (Subgroup.closure_le _).mpr
      exact fun x hx => centralizer_le (show (W ⊓ B : Subgroup G) ≤ B from inf_le_right)
        (hcent x hx)
    rw [← hgen, commutator_sup_left, commutator_comm (W ⊓ B) (closure _),
      commutator_eq_bot_iff_le_centralizer.mpr hl, bot_sup_eq]
    exact commutator_mono inf_le_left le_rfl

private lemma tower_succ (n : ℕ) : tower ρ V U (n + 1) = layer ρ (tower ρ V U n) U := by
  induction n generalizing V with
  | zero => rfl
  | succ n ih => exact ih (V := layer ρ V U)

/-- If conjugation on a normal abelian subgroup `A` factors as an action `ρ` through a surjection
`e : G →* Q`, then for `D ≤ Q`, `actSeries A (D.comap e) n` is the image of `tower ρ ⊤ D n` in
`G`. -/
private lemma tower_series {A : Subgroup G} [A.Normal] (ha : A ≤ centralizer A)
    {Q : Type} [Group Q] (e : G →* Q) (hes : Function.Surjective e) (D : Subgroup Q)
    (n : ℕ) :
    let _ : CommGroup A := { (inferInstance : Group A) with
      mul_comm := fun x y => Subtype.ext (mem_centralizer_iff.mp (ha y.property) x x.property) }
    ∀ ρ : Q →* MulAut A, (∀ g, ρ (e g) = MulAut.conjNormal g) →
      actSeries A (D.comap e) n = (tower ρ ⊤ D n).map A.subtype := by
  let _ : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun x y => Subtype.ext (mem_centralizer_iff.mp (ha y.property) x x.property) }
  dsimp only
  intro ρ he
  induction n with
  | zero => rw [actSeries, tower, Subgroup.map_top, range_subtype]
  | succ n ih =>
    rw [actSeries, ih, tower_succ, commutator_comm]
    let V := tower ρ ⊤ D n
    apply le_antisymm
    · rw [commutator_le]
      rintro x hx _ ⟨a, ha', rfl⟩
      let z := ρ (e x) a / a
      have hz : z ∈ layer ρ V D := subset_closure (show _ ∈
        {w | ∃ g ∈ D, ∃ b ∈ V, ρ g b / b = w} from ⟨e x, hx, a, ha', rfl⟩)
      refine ⟨z, hz, ?_⟩
      change (ρ (e x) a / a : A).val = _
      rw [he, Subgroup.coe_div, div_eq_mul_inv, commutatorElement_def]; rfl
    · rw [Subgroup.map_le_iff_le_comap]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨g, hg, a, ha', rfl⟩
      obtain ⟨x, rfl⟩ := hes g
      change (ρ (e x) a / a : A).val ∈ ⁅D.comap e, V.map A.subtype⁆
      rw [he, Subgroup.coe_div, div_eq_mul_inv]
      exact commutator_mem_commutator (show x ∈ D.comap e from hg) (mem_map_of_mem _ ha')

/-- For normal abelian `A` and a homomorphism `f : H →* G`, `actSeries A f.range n` is the image in
`G` of the `n`-th iterate on `A` of the conjugation action through `f`. -/
private lemma iter_range {A : Subgroup G} [A.Normal] (ha : A ≤ centralizer A)
    (f : H →* G) (n : ℕ) :
    let _ : CommGroup A := { (inferInstance : Group A) with
      mul_comm := fun x y => Subtype.ext (mem_centralizer_iff.mp (ha y.property) x x.property) }
    actSeries A f.range n = (iterSub ((MulAut.conjNormal (H := A)).comp f) ⊤ n).map A.subtype := by
  let _ : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun x y => Subtype.ext (mem_centralizer_iff.mp (ha y.property) x x.property) }
  dsimp only
  induction n with
  | zero => rw [actSeries, iterSub, Subgroup.map_top, range_subtype]
  | succ n ih =>
    rw [actSeries, ih, iter_shift, commutator_comm]
    let ρ := (MulAut.conjNormal (H := A)).comp f
    let V := iterSub ρ ⊤ n
    apply le_antisymm
    · rw [commutator_le]
      rintro _ ⟨x, rfl⟩ _ ⟨a, ha', rfl⟩
      let z := ρ x a / a
      have hz : z ∈ stepSub ρ V := subset_closure (show _ ∈
        {w | ∃ g : H, ∃ b ∈ V, ρ g b / b = w} from ⟨x, a, ha', rfl⟩)
      refine ⟨z, hz, ?_⟩
      change (ρ x a / a : A).val = _
      rw [Subgroup.coe_div, div_eq_mul_inv, commutatorElement_def]; rfl
    · rw [Subgroup.map_le_iff_le_comap]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨g, a, ha', rfl⟩
      change (ρ g a / a : A).val ∈ ⁅f.range, V.map A.subtype⁆
      rw [Subgroup.coe_div, div_eq_mul_inv]
      exact commutator_mem_commutator (show f g ∈ f.range from ⟨g, rfl⟩) (mem_map_of_mem _ ha')

include hp hq in
/-- In a finite `q`-group with `φ ^ p = 1` for prime `p` and fixed-subgroup rank at most `r`, let
`A` be invariant, normal and abelian. Let `K` be normal with `⁅K, K⁆ ≤ centralizer A`. Suppose
`f : H →* G` intertwines `δ` with `φ`, `δ ^ p = 1`, `moved δ = ⊤` and
`f.range ≤ K ≤ f.range ⊔ centralizer A`. Then `actSeries A K (p - 1 + (p - 1))` has rank at most
`bound p r`. -/
private lemma relative_flat [Finite G] (hG : IsPGroup q G) (A : Subgroup G) [A.Normal]
    (he : φ ^ p = 1) (hr : RankLE (fixedSubgroup φ) r) (ha : A.map φ.toMonoidHom = A)
    (hab : ⁅A, A⁆ = ⊥) (K : Subgroup G) [K.Normal] (f : H →* G) (δ : H ≃* H)
    (hδ : δ ^ p = 1) (hm : moved δ = ⊤) (hδf : ∀ x, φ (f x) = f (δ x))
    (hf : f.range ≤ K) (hK : K ≤ f.range ⊔ centralizer A) (hc : ⁅K, K⁆ ≤ centralizer A) :
    RankLE (actSeries A K (p - 1 + (p - 1))) (bound p r) := by
  have hle := commutator_eq_bot_iff_le_centralizer.mp hab
  let _ : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun x y => Subtype.ext (mem_centralizer_iff.mp (hle y.property) x x.property) }
  let θ := (MulAut.conjNormal (H := A)).comp f
  have hflat : Flat θ := by
    intro x y
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    apply MulEquiv.ext
    intro a
    have hn := hc (commutator_mem_commutator (hf (show f x ∈ f.range from ⟨x, rfl⟩))
      (hf (show f y ∈ f.range from ⟨y, rfl⟩)))
    apply Subtype.ext
    change f ⁅x, y⁆ * a.val * (f ⁅x, y⁆)⁻¹ = a.val
    rw [map_commutatorElement]
    exact mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp hn _ a.property).symm
  have haK (n : ℕ) : actSeries A K n ≤ actSeries A f.range n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [actSeries, actSeries]
      apply (commutator_mono le_rfl hK).trans
      rw [commutator_sup_left]
      refine sup_le (commutator_mono ih le_rfl) ?_
      have hx : ⁅actSeries A K n, centralizer (A : Set G)⁆ = ⊥ := by
        rw [commutator_comm, commutator_eq_bot_iff_le_centralizer]
        exact centralizer_le (IteratedAction.act_le A K n)
      exact hx.le.trans bot_le
  apply rank_mono (haK _)
  rcases (Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one hδ) with h1 | h1
  · have ht : (⊤ : Subgroup H) ≤ ⊥ := (bot_eq_top_of_moved h1 hm).ge
    have hf' : f.range = ⊥ := bot_unique (by
      rintro _ ⟨x, rfl⟩
      rw [Subgroup.mem_bot, Subgroup.mem_bot.mp (ht (mem_top x)), map_one])
    have hp2 := hp.out.two_le
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show p - 1 + (p - 1) ≠ 0 by omega)
    rw [hf', hn, actSeries, commutator_bot_right]
    exact rank_bot _ _
  obtain ⟨σ, hσ, hr', hv⟩ := restrictAut φ he hr A ha
  have heq (x : H) (a : A) : σ (θ x a) = θ (δ x) (σ a) := by
    apply Subtype.ext
    rw [hv]
    change φ (f x * a.val * (f x)⁻¹) = f (δ x) * (σ a).val * (f (δ x))⁻¹
    rw [map_mul, map_mul, map_inv, hv, hδf]
  have hv' := flat_bound (hG.to_subgroup A) hp.out h1 hm hflat hσ heq hr'
  have hm' := iter_range hle f (p - 1 + (p - 1))
  dsimp only at hm'
  rw [hm']
  exact rank_iso ((iterSub θ ⊤ (p - 1 + (p - 1))).equivMapOfInjective A.subtype
    A.subtype_injective) hv'

include hp hq in
/-- For distinct primes `p` and `q`, let `G` be a finite `q`-group with `φ` of order `p`,
`moved φ = ⊤` and fixed-subgroup rank at most `r`. Let `A`, `K`, `D` be normal, with `A` abelian,
`A` and `D` invariant under `φ` and `⁅K, K⁆ ≤ D`. Suppose `f : H →* G` intertwines `δ` with `φ`,
`δ ^ p = 1`, `moved δ = ⊤` and `f.range ≤ K ≤ f.range ⊔ D`. Then there is a normal `J` of corank at
most `CommutingAction.cost p r` such that
`actSeries A (K ⊓ J) (CommutingAction.length p) ≤ ⁅A, D⁆`. -/
private lemma relative_step [Finite G] (hG : IsPGroup q G) (hne : q ≠ p)
    (ho : orderOf φ = p) (hm : moved φ = ⊤) (hr : RankLE (fixedSubgroup φ) r)
    (A : Subgroup G) [A.Normal] (ha : A.map φ.toMonoidHom = A) (hab : ⁅A, A⁆ = ⊥)
    (K D : Subgroup G) [K.Normal] [D.Normal] (hd : D.map φ.toMonoidHom = D)
    (f : H →* G) (δ : H ≃* H) (hδ : δ ^ p = 1) (hmδ : moved δ = ⊤)
    (hδf : ∀ x, φ (f x) = f (δ x)) (hf : f.range ≤ K) (hK : K ≤ f.range ⊔ D)
    (hc : ⁅K, K⁆ ≤ D) : ∃ J : Subgroup G, J.Normal ∧ Cost J (CommutingAction.cost p r) ∧
      actSeries A (K ⊓ J) (CommutingAction.length p) ≤ ⁅A, D⁆ := by
  let N := ⁅A, D⁆
  have hs : N.map φ.toMonoidHom = N := by unfold N; rw [map_commutator, ha, hd]
  obtain ⟨β, hβ, hmβ, hrβ, heq⟩ := quotient_automorphism hG hne φ (ho ▸ pow_orderOf_eq_one φ)
    hm hr N hs
  let e := QuotientGroup.mk' N
  have hes : Function.Surjective e := QuotientGroup.mk'_surjective _
  have hn : (A.map e).Normal := Normal.map inferInstance e hes
  have hk : (K.map e).Normal := Normal.map inferInstance e hes
  have hst : (A.map e).map β.toMonoidHom = A.map e := by
    have hv : β.toMonoidHom.comp e = e.comp φ.toMonoidHom := MonoidHom.ext heq
    rw [Subgroup.map_map, hv, ← Subgroup.map_map, ha]
  have hcomm : ⁅A.map e, A.map e⁆ = ⊥ := by rw [← map_commutator, hab, Subgroup.map_bot]
  have hcent : D.map e ≤ centralizer (A.map e) := by
    rw [← commutator_eq_bot_iff_le_centralizer, commutator_comm, ← map_commutator,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  let u := e.comp f
  have hu : ∀ a, β (u a) = u (δ a) := fun a => (heq (f a)).trans (congrArg e (hδf a))
  have hu1 : u.range ≤ K.map e := by
    rw [show u = e.comp f from rfl, MonoidHom.range_comp]
    exact Subgroup.map_mono hf
  have hu2 : K.map e ≤ u.range ⊔ centralizer (A.map e) := by
    have h1 := Subgroup.map_mono (f := e) hK
    rw [Subgroup.map_sup, ← MonoidHom.range_comp] at h1
    exact h1.trans (sup_le_sup le_rfl hcent)
  have hu3 : ⁅K.map e, K.map e⁆ ≤ centralizer (A.map e) := by
    rw [← map_commutator]
    exact (Subgroup.map_mono hc).trans hcent
  let T := actSeries (A.map e) (K.map e) (p - 1 + (p - 1))
  have hact : RankLE T (bound p r) := relative_flat (hG.to_quotient N) _ hβ hrβ hst hcomm
    _ u δ hδ hmδ hu hu1 hu2 hu3
  have hT : T ≤ A.map e := IteratedAction.act_le _ _ _
  have ht : ⁅T, T⁆ = ⊥ := bot_unique ((commutator_mono hT hT).trans hcomm.le)
  have hrk := SamePrime.centralizer_rank (hG.to_quotient N) T ht hact
  let J := (centralizer (T : Set (G ⧸ N))).comap e
  refine ⟨J, inferInstance, (cost_of_rank _ hrk).comap e, ?_⟩
  refine le_trans ?_ (show e.ker ≤ N from (QuotientGroup.ker_mk' _).le)
  rw [← Subgroup.map_eq_bot_iff, IteratedAction.map_actSeries, CommutingAction.length, actSeries,
    commutator_comm, commutator_eq_bot_iff_le_centralizer]
  have hJ : (K ⊓ J).map e ≤ centralizer (T : Set (G ⧸ N)) :=
    Subgroup.map_le_iff_le_comap.mpr inf_le_right
  exact hJ.trans (centralizer_le (IteratedAction.mono le_rfl (Subgroup.map_mono inf_le_left) _))

include hp hq in
private lemma relative_layers [Finite G] (hG : IsPGroup q G) (hne : q ≠ p)
    (ho : orderOf φ = p) (hm : moved φ = ⊤) (hr : RankLE (fixedSubgroup φ) r)
    (A : Subgroup G) [A.Normal] (ha : A.map φ.toMonoidHom = A) (hab : ⁅A, A⁆ = ⊥)
    (K D : Subgroup G) [K.Normal] [D.Normal] (hd : D.map φ.toMonoidHom = D)
    (f : H →* G) (δ : H ≃* H) (hδ : δ ^ p = 1) (hmδ : moved δ = ⊤)
    (hδf : ∀ x, φ (f x) = f (δ x)) (hf : f.range ≤ K) (hK : K ≤ f.range ⊔ D)
    (hc : ⁅K, K⁆ ≤ D) (hk : Cost K d) (n : ℕ) :
    ∃ J : Subgroup G, J.Normal ∧ Cost J (d + n * CommutingAction.cost p r) ∧ J ≤ K ∧
      actSeries A J (n * CommutingAction.length p) ≤ actSeries A D n := by
  induction n with
  | zero => exact ⟨K, inferInstance, by simpa using hk, le_rfl, by simp [actSeries]⟩
  | succ n ih =>
    obtain ⟨J, hJ, hj, hle, hact⟩ := ih
    let V := actSeries A D n
    have hV : V.map φ.toMonoidHom = V := by unfold V; rw [IteratedAction.map_actSeries, ha, hd]
    have hv : V ≤ A := IteratedAction.act_le A D n
    obtain ⟨Y, hY, hy, hstep⟩ := relative_step hG hne ho hm hr V hV
      (bot_unique ((commutator_mono hv hv).trans hab.le)) K D hd f δ hδ hmδ hδf hf hK hc
    rw [Nat.succ_mul, ← add_assoc, Nat.succ_mul]
    refine ⟨J ⊓ Y, inferInstance, hj.inf hy, inf_le_left.trans hle, ?_⟩
    rw [IteratedAction.add]
    exact (IteratedAction.mono ((IteratedAction.mono le_rfl inf_le_left _).trans hact)
      (inf_le_inf hle le_rfl) _).trans hstep

include hp hq in
/-- For distinct primes `p` and `q`, let `G` be a finite `q`-group with `φ` of order `p`,
`moved φ = ⊤` and fixed-subgroup rank at most `r`. Let `A` be a `φ`-invariant normal abelian
subgroup. For `φ`-invariant `T, D` with `D` normal, `⁅T, ⊤⁆ ≤ D` and `Cost T d`, some normal `J`
satisfies `Cost J (d + r + n * CommutingAction.cost p r)` and
`actSeries A J (n * CommutingAction.length p) ≤ actSeries A D n`. -/
private lemma lift_layers [Finite G] (hG : IsPGroup q G) (hne : q ≠ p)
    (ho : orderOf φ = p) (hm : moved φ = ⊤) (hr : RankLE (fixedSubgroup φ) r)
    (A : Subgroup G) [A.Normal] (ha : A.map φ.toMonoidHom = A) (hab : ⁅A, A⁆ = ⊥)
    (T D : Subgroup G) [D.Normal] (hd : D.map φ.toMonoidHom = D)
    (ht : T.map φ.toMonoidHom = T) (hc : ⁅T, ⊤⁆ ≤ D) (hk : Cost T d) (n : ℕ) :
    ∃ J : Subgroup G, J.Normal ∧ Cost J (d + r + n * CommutingAction.cost p r) ∧
      actSeries A J (n * CommutingAction.length p) ≤ actSeries A D n := by
  have he : φ ^ p = 1 := ho ▸ pow_orderOf_eq_one φ
  obtain ⟨ψ, hψ, hrψ, hval⟩ := restrictAut φ he hr T ht
  have hs := fixed_lift (hG.to_subgroup T) hne ψ hψ (moved ψ) (mem_moved ψ)
  obtain ⟨δ, hδ, hv⟩ := restrictPower ψ hψ _ (moved_stable ψ)
  let f := T.subtype.comp (moved ψ).subtype
  have hf : f.range = (moved ψ).map T.subtype := by
    unfold f
    rw [MonoidHom.range_comp, range_subtype]
  let K := f.range ⊔ D
  have h1 : f.range ≤ T := by rintro _ ⟨x, rfl⟩; exact x.val.property
  have h2 : ⁅K, ⊤⁆ ≤ D := by
    unfold K
    rw [commutator_sup_right]
    exact sup_le ((commutator_mono h1 le_rfl).trans hc) (commutator_le_left D ⊤)
  have hn : K.Normal := commutator_top_right_le_iff.mp (h2.trans le_sup_right)
  have hcost : Cost K (d + r) := by
    apply Cost.mono _ (show f.range ≤ K from le_sup_left)
    rw [hf]
    exact Corank.extend hk (cost_of_rank _ (rankLE_surj _ hs hrψ))
  have hfδ : ∀ x, φ (f x) = f (δ x) := by
    intro x
    change φ x.val.val = (δ x).val.val
    rw [hv, hval]
  obtain ⟨J, hJ, hj, _, hact⟩ := relative_layers hG hne ho hm hr A ha hab K D hd f δ hδ
    (moved_again ψ δ hv hs) hfδ le_sup_left le_rfl ((commutator_mono le_rfl le_top).trans h2)
    hcost n
  exact ⟨J, hJ, hj, hact⟩

/-- The corank bound for all `p - 1` elimination steps. -/
private def firstCost (p r : ℕ) := (p - 1) * budget p r

/-- The corank bound after centralizing a set of supplementary generators. -/
private def trimCost (p r : ℕ) := firstCost p r + p * firstCost p r * r

/-- The corank bound in `class_two_fixed`. -/
private def orthoCost (p r : ℕ) := trimCost p r + r + (p - 1) * CommutingAction.cost p r

/-- The number of steps in `class_two_fixed`. -/
private def orthoLength (p : ℕ) := (p - 1) * CommutingAction.length p

include hp hq in
/-- For distinct primes `p` and `q`, let `G` be a finite `q`-group with `φ` of order `p`,
`moved φ = ⊤` and fixed-subgroup rank at most `r`. Let `A` be a `φ`-invariant normal abelian
subgroup. Suppose a `φ`-invariant normal `N` centralizes `A` and contains `⁅commutator G, ⊤⁆` and
every `x / φ x` for `x ∈ commutator G`. Some normal `J` satisfies `Cost J (orthoCost p r)` with
`actSeries A J (orthoLength p)` of rank at most `endRank r (p - 1) r`. -/
private theorem class_two_fixed [Finite G] (hG : IsPGroup q G) (hne : q ≠ p)
    (ho : orderOf φ = p) (hm : moved φ = ⊤) (hr : RankLE (fixedSubgroup φ) r)
    (A : Subgroup G) [A.Normal] (ha : A.map φ.toMonoidHom = A) (hab : ⁅A, A⁆ = ⊥)
    (N : Subgroup G) [N.Normal] (hn : N.map φ.toMonoidHom = N)
    (hcentral : N ≤ centralizer A) (hclass : ⁅_root_.commutator G, ⊤⁆ ≤ N)
    (hfix : ∀ x ∈ _root_.commutator G, x / φ x ∈ N) :
    ∃ J : Subgroup G, J.Normal ∧ Cost J (orthoCost p r) ∧
      RankLE (actSeries A J (orthoLength p)) (endRank r (p - 1) r) := by
  let e := QuotientGroup.mk' N
  have hes : Function.Surjective e := QuotientGroup.mk'_surjective N
  have hker : e.ker = N := QuotientGroup.ker_mk' N
  have he : φ ^ p = 1 := ho ▸ pow_orderOf_eq_one φ
  obtain ⟨β, hβ, hmβ, hrβ, heq⟩ := quotient_automorphism hG hne φ he hm hr N hn
  have him : (_root_.commutator G).map e = _root_.commutator (G ⧸ N) :=
    map_commutator_of_surjective hes
  have hpair : Pairing β r := by
    refine ⟨?_, ?_, hmβ, hrβ⟩
    · have hh := Subgroup.map_mono (f := e) hclass
      rw [map_commutator, him, Subgroup.map_top_of_surjective e hes,
        (Subgroup.map_eq_bot_iff N).mpr hker.ge] at hh
      rw [← centralizer_univ, ← Subgroup.coe_top, ← commutator_eq_bot_iff_le_centralizer]
      exact bot_unique hh
    · rw [← him]
      rintro _ ⟨x, hx, rfl⟩
      change β (e x) = e x
      have hh := (QuotientGroup.eq_one_iff _).mpr (hfix x hx)
      change e (x / φ x) = 1 at hh
      rw [map_div, div_eq_one] at hh
      exact (heq x).trans hh.symm
  have hle := commutator_eq_bot_iff_le_centralizer.mp hab
  let _ : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun x y => Subtype.ext (mem_centralizer_iff.mp (hle y.property) x x.property) }
  have hconj : N ≤ (MulAut.conjNormal (H := A)).ker := by
    intro x hx
    apply MulEquiv.ext
    intro a
    exact Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp (hcentral hx)
      a a.property).symm)
  let ρ := QuotientGroup.lift N (MulAut.conjNormal (H := A)) hconj
  have hρ (x : G) : ρ (e x) = MulAut.conjNormal x := rfl
  obtain ⟨σ, hσ, hrσ, hval⟩ := restrictAut φ he hr A ha
  have hint (x : G ⧸ N) (a : A) : σ (ρ x a) = ρ (β x) (σ a) := by
    obtain ⟨g, rfl⟩ := hes x
    rw [show β (e g) = e (φ g) from heq g, hρ, hρ]
    apply Subtype.ext
    rw [hval, MulAut.conjNormal_apply, MulAut.conjNormal_apply, map_mul, map_mul, map_inv, hval]
  have aux : ∃ W : Subgroup (G ⧸ N), W.Normal ∧ W.map β.toMonoidHom = W ∧
      Cost W (firstCost p r) ∧ RankLE (tower ρ ⊤ ⁅W, W⁆ (p - 1)) (endRank r (p - 1) r) := by
    rcases (Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one hβ) with h1 | h1
    · have hb := bot_eq_top_of_moved h1 hmβ
      refine ⟨⊤, inferInstance, Subgroup.map_top_of_surjective _ β.surjective,
        fun X _ a => ⟨∅, by simp⟩, ?_⟩
      have hp2 := hp.out.two_le
      obtain ⟨n, h⟩ := Nat.exists_eq_succ_of_ne_zero (show p - 1 ≠ 0 by omega)
      have h0 : ⁅(⊤ : Subgroup (G ⧸ N)), ⊤⁆ = ⊥ := bot_unique (le_top.trans hb.ge)
      have h1 : ∀ m : ℕ, tower ρ ⊤ ⊥ (m + 1) = ⊥ := by
        intro m
        rw [tower_succ]
        apply bot_unique
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨g, hg, v, _, rfl⟩
        rw [Subgroup.mem_bot] at hg
        simp [hg]
      rw [h0, h, h1]
      exact rank_bot _ _
    · exact orthogonal_bound hpair (hG.to_quotient N) hne h1 ρ σ hσ hint hrσ
  obtain ⟨W, hw, hst, hc, hrw⟩ := aux
  obtain ⟨T, ht, hts, _, hct, htw⟩ := trim hpair (show orderOf β = orderOf β from rfl) hst hc
  let D := ⁅W, W⁆
  have hD : D.map β.toMonoidHom = D := by unfold D; rw [map_commutator, hst]
  have hstable (V : Subgroup (G ⧸ N)) (hv : V.map β.toMonoidHom = V) :
      (V.comap e).map φ.toMonoidHom = V.comap e := by
    apply SamePrime.invariant
    intro a ha
    change e (φ a) ∈ V
    rw [← show β (e a) = e (φ a) from heq a]
    exact hv.le (mem_map_of_mem β.toMonoidHom ha)
  have hbr : ⁅T.comap e, ⊤⁆ ≤ D.comap e := by
    rw [← Subgroup.map_le_iff_le_comap, map_commutator,
      Subgroup.map_top_of_surjective e hes, Subgroup.map_comap_eq_self_of_surjective hes]
    exact htw
  have hc' : Cost (T.comap e) (trimCost p r) := by
    apply (hct.comap e).weaken
    unfold trimCost
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_of_dvd hp.out.pos (orderOf_dvd_of_pow_eq_one hβ))))
  obtain ⟨J, hJ, hcost, hact⟩ := lift_layers hG hne ho hm hr A ha hab _ _ (hstable D hD)
    (hstable T hts) hbr hc' (p - 1)
  refine ⟨J, hJ, hcost, rank_mono hact ?_⟩
  rw [tower_series hle e hes D (p - 1) ρ hρ]
  exact rank_iso ((tower ρ ⊤ D (p - 1)).equivMapOfInjective A.subtype A.subtype_injective) hrw

/-- The corank bound in `fixed_factor` for one layer of the action. -/
private def stepCost (p r : ℕ) := orthoCost p r + SamePrime.autBound (endRank r (p - 1) r)

/-- One less than the number of commutators in `class_two_mod`; it depends on `p` alone. -/
public def shortLength (p : ℕ) := (p - 1 + (p - 1)) * (orthoLength p + 1)

/-- The common rank and corank bound in `class_two`. -/
private def shortRank (p r : ℕ) :=
  max ((p - 1 + (p - 1)) * stepCost p r) (CommutingAction.bound p r)

include hp hq in
/-- For distinct primes `p` and `q`, let `G` be a finite `q`-group with `φ` of order `p`,
`moved φ = ⊤` and fixed-subgroup rank at most `r`. Let `A` be a `φ`-invariant normal abelian
subgroup. If a `φ`-invariant normal `U` contains `⁅commutator G, ⊤⁆` and every `x / φ x` for
`x ∈ commutator G`, some normal `J` satisfies `Cost J (stepCost p r)` and
`actSeries A J (orthoLength p + 1) ≤ ⁅A, U⁆`. -/
private lemma fixed_factor [Finite G] (hG : IsPGroup q G) (hne : q ≠ p)
    (ho : orderOf φ = p) (hm : moved φ = ⊤) (hr : RankLE (fixedSubgroup φ) r)
    (A : Subgroup G) [A.Normal] (ha : A.map φ.toMonoidHom = A) (hab : ⁅A, A⁆ = ⊥)
    (U : Subgroup G) [U.Normal] (hu : U.map φ.toMonoidHom = U)
    (hclass : ⁅_root_.commutator G, ⊤⁆ ≤ U)
    (hfix : ∀ x ∈ _root_.commutator G, x / φ x ∈ U) :
    ∃ J : Subgroup G, J.Normal ∧ Cost J (stepCost p r) ∧
      actSeries A J (orthoLength p + 1) ≤ ⁅A, U⁆ := by
  let N := ⁅A, U⁆
  have ht : N.map φ.toMonoidHom = N := by unfold N; rw [map_commutator, ha, hu]
  obtain ⟨β, hβ, hmβ, hrβ, heq⟩ :=
    quotient_automorphism hG hne φ (ho ▸ pow_orderOf_eq_one φ) hm hr N ht
  let e := QuotientGroup.mk' N
  have hes : Function.Surjective e := QuotientGroup.mk'_surjective _
  have hn : (A.map e).Normal := Normal.map inferInstance e hes
  have hn' : (U.map e).Normal := Normal.map inferInstance e hes
  have hv : β.toMonoidHom.comp e = e.comp φ.toMonoidHom := MonoidHom.ext heq
  have hst : (A.map e).map β.toMonoidHom = A.map e := by
    rw [Subgroup.map_map, hv, ← Subgroup.map_map, ha]
  have hus : (U.map e).map β.toMonoidHom = U.map e := by
    rw [Subgroup.map_map, hv, ← Subgroup.map_map, hu]
  have hc : ⁅A.map e, A.map e⁆ = ⊥ := by rw [← map_commutator, hab, Subgroup.map_bot]
  have huc : U.map e ≤ centralizer (A.map e) := by
    rw [← commutator_eq_bot_iff_le_centralizer, commutator_comm, ← map_commutator,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have him : (_root_.commutator G).map e = _root_.commutator (G ⧸ N) :=
    map_commutator_of_surjective hes
  have hclass' : ⁅_root_.commutator (G ⧸ N), ⊤⁆ ≤ U.map e := by
    have hh := Subgroup.map_mono (f := e) hclass
    rwa [map_commutator, him, Subgroup.map_top_of_surjective _ hes] at hh
  have hfix' : ∀ x ∈ _root_.commutator (G ⧸ N), x / β x ∈ U.map e := by
    rw [← him]
    rintro _ ⟨x, hx, rfl⟩
    rw [show β (e x) = e (φ x) from heq x, ← map_div]
    exact mem_map_of_mem _ (hfix x hx)
  rcases (Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one hβ) with h1 | h1
  · have hbot := bot_eq_top_of_moved h1 hmβ
    refine ⟨⊤, inferInstance, fun X _ a => ⟨∅, by simp⟩, ?_⟩
    refine le_trans ?_ (show e.ker ≤ N from (QuotientGroup.ker_mk' N).le)
    exact (Subgroup.map_eq_bot_iff _).mp (bot_unique (le_top.trans hbot.ge))
  obtain ⟨J, hJ, hcost, hact⟩ := class_two_fixed (hG.to_quotient N) hne h1 hmβ hrβ
    (A.map e) hst hc (U.map e) hus huc hclass' hfix'
  let B := actSeries (A.map e) J (orthoLength p)
  have hB : B ≤ A.map e := IteratedAction.act_le _ _ _
  have hcomm : ⁅B, B⁆ = ⊥ := bot_unique ((commutator_mono hB hB).trans hc.le)
  have hrc := SamePrime.centralizer_rank (hG.to_quotient N) B hcomm hact
  let C := centralizer (B : Set (G ⧸ N))
  refine ⟨(J ⊓ C).comap e, inferInstance, (hcost.inf (cost_of_rank C hrc)).comap e, ?_⟩
  refine le_trans ?_ (show e.ker ≤ N from (QuotientGroup.ker_mk' N).le)
  rw [← Subgroup.map_eq_bot_iff, IteratedAction.map_actSeries,
    Subgroup.map_comap_eq_self_of_surjective hes, actSeries, commutator_comm,
    commutator_eq_bot_iff_le_centralizer]
  exact inf_le_right.trans (centralizer_le (IteratedAction.mono le_rfl inf_le_left _))

include hp hq in
/-- For distinct primes `p` and `q`, let `G` be a finite `q`-group with `φ` of order `p`,
`moved φ = ⊤` and fixed-subgroup rank at most `r`. Let `A` be a `φ`-invariant normal abelian
subgroup. If `⁅commutator G, ⊤⁆` centralizes `A`, there is a normal `J` of corank at most
`shortRank p r` such that `actSeries A J (shortLength p)` has rank at most `shortRank p r`. -/
private lemma class_two [Finite G] (hG : IsPGroup q G) (hne : q ≠ p)
    (ho : orderOf φ = p) (hm : moved φ = ⊤) (hr : RankLE (fixedSubgroup φ) r)
    (A : Subgroup G) [A.Normal] (ha : A.map φ.toMonoidHom = A) (hab : ⁅A, A⁆ = ⊥)
    (hclass : ⁅_root_.commutator G, ⊤⁆ ≤ centralizer (A : Set G)) :
    ∃ J : Subgroup G, J.Normal ∧ Cost J (shortRank p r) ∧
      RankLE (actSeries A J (shortLength p)) (shortRank p r) := by
  let D := _root_.commutator G
  have hd : D.map φ.toMonoidHom = D :=
    characteristic_iff_map_eq.mp (inferInstance : D.Characteristic) φ
  have he : φ ^ p = 1 := ho ▸ pow_orderOf_eq_one φ
  obtain ⟨ψ, hψ, hval⟩ := restrictPower φ he D hd
  have hs := fixed_lift (hG.to_subgroup D) hne ψ hψ (moved ψ) (mem_moved ψ)
  obtain ⟨δ, hδ, hv⟩ := restrictPower ψ hψ _ (moved_stable ψ)
  let f := D.subtype.comp (moved ψ).subtype
  have hfδ : ∀ x, φ (f x) = f (δ x) := by
    intro x
    change φ x.val.val = (δ x).val.val
    rw [hv, hval]
  let C := centralizer (A : Set G)
  let U := f.range ⊔ C
  have h1 : f.range ≤ D := by rintro _ ⟨x, rfl⟩; exact x.val.property
  have h2 : ⁅U, ⊤⁆ ≤ C := by
    unfold U
    rw [commutator_sup_right]
    exact sup_le ((commutator_mono h1 le_rfl).trans hclass) (commutator_le_left C ⊤)
  have hn : U.Normal := commutator_top_right_le_iff.mp (h2.trans le_sup_right)
  have hu : U.map φ.toMonoidHom = U := by
    apply eq_of_le_of_card_ge
    · unfold U
      rw [Subgroup.map_sup]
      refine sup_le_sup ?_ ?_
      · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨δ x, (hfδ x).symm⟩
      · rintro _ ⟨a, ha', rfl⟩ x hx
        obtain ⟨y, hy, rfl⟩ := (show x ∈ A.map φ.toMonoidHom from ha.ge hx)
        exact (map_mul φ _ _).symm.trans ((congrArg φ (ha' y hy)).trans (map_mul φ _ _))
    · rw [card_map_of_injective (f := φ.toMonoidHom) φ.injective]
  have hfix : ∀ x ∈ D, x / φ x ∈ U := by
    intro x hx
    let a : D := ⟨x, hx⟩
    apply (show f.range ≤ U from le_sup_left)
    refine ⟨⟨a / ψ a, mem_moved ψ a⟩, ?_⟩
    change (a / ψ a : D).val = _
    rw [Subgroup.coe_div, hval]
  have hrU := relative_flat hG A he hr ha hab U f δ hδ (moved_again ψ δ hv hs) hfδ
    le_sup_left le_rfl ((commutator_mono le_rfl le_top).trans h2)
  have aux (m : ℕ) : ∃ J : Subgroup G, J.Normal ∧ Cost J (m * stepCost p r) ∧
      actSeries A J (m * (orthoLength p + 1)) ≤ actSeries A U m := by
    induction m with
    | zero => exact ⟨⊤, inferInstance, fun X _ e => ⟨∅, by simp⟩, by simp [actSeries]⟩
    | succ m ih =>
      obtain ⟨J, hJ, hcost, hact⟩ := ih
      let B := actSeries A U m
      have hB : B.map φ.toMonoidHom = B := by unfold B; rw [IteratedAction.map_actSeries, ha, hu]
      have hb : B ≤ A := IteratedAction.act_le _ _ _
      obtain ⟨Y, hY, hy, ht⟩ := fixed_factor hG hne ho hm hr B hB
        (bot_unique ((commutator_mono hb hb).trans hab.le)) U hu (hclass.trans le_sup_right) hfix
      rw [Nat.succ_mul, Nat.succ_mul]
      refine ⟨J ⊓ Y, inferInstance, hcost.inf hy, ?_⟩
      rw [IteratedAction.add]
      exact (IteratedAction.mono ((IteratedAction.mono le_rfl inf_le_left _).trans hact)
        inf_le_right _).trans ht
  obtain ⟨J, hJ, hcost, hact⟩ := aux (p - 1 + (p - 1))
  exact ⟨J, hJ, hcost.weaken (le_max_left _ _), rank_weak (rank_mono hact hrU) (le_max_right _ _)⟩

/-- The corank bound for the subgroup found in `class_two_mod`. -/
public def fullCost (p r : ℕ) := shortRank p r + SamePrime.autBound (shortRank p r)

include hp hq in
/-- For distinct primes `p` and `q`, let `G` be a finite `q`-group with `φ` of order `p`,
`moved φ = ⊤` and fixed-subgroup rank at most `r`. If invariant normal subgroups `A, N` satisfy
`⁅A, A⁆ ≤ N` and `⁅⁅commutator G, ⊤⁆, A⁆ ≤ N`, there is a normal `K` of corank at most
`fullCost p r` with `actSeries A K (shortLength p + 1) ≤ N`. -/
public theorem class_two_mod [Finite G] (hG : IsPGroup q G) (hne : q ≠ p)
    (ho : orderOf φ = p) (hm : moved φ = ⊤) (hr : RankLE (fixedSubgroup φ) r)
    (A : Subgroup G) [A.Normal] (ha : A.map φ.toMonoidHom = A)
    (N : Subgroup G) [N.Normal] (hn : N.map φ.toMonoidHom = N) (hab : ⁅A, A⁆ ≤ N)
    (hclass : ⁅⁅_root_.commutator G, (⊤ : Subgroup G)⁆, A⁆ ≤ N) :
    ∃ K : Subgroup G, K.Normal ∧ Cost K (fullCost p r) ∧
      actSeries A K (shortLength p + 1) ≤ N := by
  obtain ⟨β, hβ, hmβ, hrβ, heq⟩ :=
    quotient_automorphism hG hne φ (ho ▸ pow_orderOf_eq_one φ) hm hr N hn
  let e := QuotientGroup.mk' N
  have hes : Function.Surjective e := QuotientGroup.mk'_surjective _
  have hk : e.ker = N := QuotientGroup.ker_mk' _
  have hn' : (A.map e).Normal := Normal.map inferInstance e hes
  have hv : β.toMonoidHom.comp e = e.comp φ.toMonoidHom := MonoidHom.ext heq
  have hst : (A.map e).map β.toMonoidHom = A.map e := by
    rw [Subgroup.map_map, hv, ← Subgroup.map_map, ha]
  have hc : ⁅A.map e, A.map e⁆ = ⊥ := by
    rw [← map_commutator, Subgroup.map_eq_bot_iff, hk]
    exact hab
  have him : (_root_.commutator G).map e = _root_.commutator (G ⧸ N) :=
    map_commutator_of_surjective hes
  have hclass' : ⁅_root_.commutator (G ⧸ N), ⊤⁆ ≤ centralizer (A.map e : Set (G ⧸ N)) := by
    have hh := (Subgroup.map_eq_bot_iff _).mpr (hclass.trans hk.ge)
    rw [map_commutator, map_commutator, him, Subgroup.map_top_of_surjective _ hes] at hh
    exact commutator_eq_bot_iff_le_centralizer.mp hh
  rcases (Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one hβ) with h1 | h1
  · have hbot := bot_eq_top_of_moved h1 hmβ
    refine ⟨⊤, inferInstance, fun X _ a => ⟨∅, by simp⟩, ?_⟩
    exact le_trans ((Subgroup.map_eq_bot_iff _).mp (bot_unique (le_top.trans hbot.ge))) hk.le
  obtain ⟨J, hJ, hcost, hact⟩ := class_two (hG.to_quotient N) hne h1 hmβ hrβ _ hst hc hclass'
  let B := actSeries (A.map e) J (shortLength p)
  have hB : B ≤ A.map e := IteratedAction.act_le _ _ _
  have hcomm : ⁅B, B⁆ = ⊥ := bot_unique ((commutator_mono hB hB).trans hc.le)
  have hrc := SamePrime.centralizer_rank (hG.to_quotient N) B hcomm hact
  let C := centralizer (B : Set (G ⧸ N))
  refine ⟨(J ⊓ C).comap e, inferInstance, (hcost.inf (cost_of_rank C hrc)).comap e, ?_⟩
  refine le_trans ?_ hk.le
  rw [← Subgroup.map_eq_bot_iff, IteratedAction.map_actSeries,
    Subgroup.map_comap_eq_self_of_surjective hes, actSeries, commutator_comm,
    commutator_eq_bot_iff_le_centralizer]
  exact inf_le_right.trans (centralizer_le (IteratedAction.mono le_rfl inf_le_left _))

end ClassTwoAction

end MathlibExt.GroupTheory.PrimeOrderAutomorphism.Internal
