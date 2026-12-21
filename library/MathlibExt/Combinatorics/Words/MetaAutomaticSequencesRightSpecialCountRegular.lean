/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import MathlibExt.Combinatorics.InfiniteWord.ThueMorse
public import MathlibExt.Combinatorics.InfiniteWord.ThueMorseFactors
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.Combinatorics.Words.BalancedDyadicNestedEventuallyPeriodic
public import MathlibExt.Combinatorics.Words.BalancedNestedXor
public import MathlibExt.Combinatorics.Words.CobhamUniformMorphism
public import MathlibExt.Combinatorics.Words.MetaAutomaticOne
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwo
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwoDigitMask
public import MathlibExt.Combinatorics.Words.RegularSequence
public import MathlibExt.Combinatorics.Words.RightSpecialFactors
public import MathlibExt.Combinatorics.Words.ThueMorseQuarto
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwoDigitFormula
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwoDFAO
public import MathlibExt.Combinatorics.Words.ThueMorseQuartoFactors
public import MathlibExt.Combinatorics.Words.MetaAutomaticOneDFAO
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesIsKAutomaticSequenceOfDigitRecurrence
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityFormula
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesThueMorseQuartoComplexityFormula
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticComplexityIsTheta
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesThueMorseQuartoComplexityTwoPow
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityTwoPow

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Right-special factor counts of automatic sequences are regular

This file proves `MetaMathlibExt.rightSpecial_count_regular`.
-/

namespace MetaMathlibExt

open Filter Asymptotics

@[expose] public section

section Helpers

private theorem kernel_map_finite {A B : Type*} {k : ℕ} {f : ℕ → A}
    (hf : (kKernel k f).Finite) (φ : A → B) :
    (kKernel k (fun n => φ (f n))).Finite := by
  apply (hf.image (fun g : ℕ → A => fun n => φ (g n))).subset
  rintro g ⟨e, r, hr, rfl⟩
  exact ⟨fun n => f (k ^ e * n + r), ⟨e, r, hr, rfl⟩, rfl⟩

private theorem regular_mod_kernel_finite {k : ℕ} {f : ℕ → ℤ}
    (hf : IsKRegularSequence k f) (C : ℕ) :
    (kKernel k (fun n => (f n : ZMod (C + 1)))).Finite := by
  classical
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hf.2
  let F : (Fin r → ZMod (C + 1)) → ℕ → ZMod (C + 1) :=
    fun c n => ∑ j, c j * (g j n : ZMod (C + 1))
  apply (Set.finite_range F).subset
  rintro b ⟨e, i, hi, rfl⟩
  have hmem : (fun n => f (k ^ e * n + i)) ∈ Submodule.span ℤ (Set.range g) := by
    rw [hg]
    exact Submodule.subset_span ⟨e, i, hi, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
  refine ⟨fun j => (c j : ZMod (C + 1)), funext fun n => ?_⟩
  have hn := congrArg (fun z : ℤ => (z : ZMod (C + 1))) (congrFun hc n)
  simpa only [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul] using hn

private theorem regular_nat_mod_automatic {k : ℕ} {f : ℕ → ℕ}
    (hf : IsKRegularSequence k (fun n => (f n : ℤ))) (C : ℕ) :
    IsKAutomaticSequence k (fun n => Fin.ofNat (C + 1) (f n)) := by
  have hfin := regular_mod_kernel_finite hf C
  have hm := kernel_map_finite hfin (fun z : ZMod (C + 1) => Fin.ofNat (C + 1) z.val)
  have heq : (fun n => Fin.ofNat (C + 1) (((f n : ℤ) : ZMod (C + 1)).val)) =
      fun n => Fin.ofNat (C + 1) (f n) := by
    funext n
    apply Fin.ext
    simp [ZMod.val_natCast, Fin.ofNat]
  rw [heq] at hm
  apply (isKAutomatic_iff_isKAutomaticSequence k _).1
  exact ⟨hf.1, hm.to_subtype⟩

private theorem rightSpecial_automatic_of_regular {k : ℕ} {a : ℕ → Bool}
    (hreg : IsKRegularSequence k (fun n => ((rightSpecialFactors a n).ncard : ℤ))) :
    ∀ C : ℕ, (∀ n, (rightSpecialFactors a n).ncard ≤ C) →
      IsKAutomaticSequence k (fun n => Fin.ofNat (C + 1) (rightSpecialFactors a n).ncard) := by
  intro C _
  exact regular_nat_mod_automatic hreg C

private theorem regular_sub {k : ℕ} {f g : ℕ → ℤ}
    (hf : IsKRegularSequence k f) (hg : IsKRegularSequence k g) :
    IsKRegularSequence k (fun n => f n - g n) := by
  refine ⟨hf.1, ?_⟩
  apply (hf.2.sup hg.2).of_le
  apply Submodule.span_le.2
  rintro _ ⟨e, i, hi, rfl⟩
  exact sub_mem
    (Submodule.mem_sup_left (Submodule.subset_span ⟨e, i, hi, rfl⟩))
    (Submodule.mem_sup_right (Submodule.subset_span ⟨e, i, hi, rfl⟩))

private theorem regular_shift {k : ℕ} {f : ℕ → ℤ}
    (hf : IsKRegularSequence k f) : IsKRegularSequence k (fun n => f (n + 1)) := by
  let T := LinearMap.funLeft ℤ ℤ (fun n : ℕ => n + 1)
  refine ⟨hf.1, ?_⟩
  apply (hf.2.sup (hf.2.map T)).of_le
  apply Submodule.span_le.2
  rintro _ ⟨e, i, hi, rfl⟩
  by_cases h : i + 1 < k ^ e
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨e, i + 1, h, by
      funext n
      simp only [Nat.add_assoc]⟩)
  · have he : i + 1 = k ^ e := by omega
    have hp : 0 < k ^ e := lt_of_le_of_lt (Nat.zero_le i) hi
    have hmem : (fun n => f (k ^ e * n)) ∈ Submodule.span ℤ (kKernel k f) :=
      Submodule.subset_span ⟨e, 0, hp, by simp⟩
    apply Submodule.mem_sup_right
    have ht := Submodule.mem_map_of_mem (f := T) hmem
    convert ht using 1
    funext n
    change f (k ^ e * n + i + 1) = f (k ^ e * (n + 1))
    congr 1
    rw [Nat.mul_add, Nat.mul_one]
    omega

private theorem complexity_succ_eq_add_rightSpecial (a : ℕ → Bool) (n : ℕ) :
    wordFactorComplexity a (n + 1) =
      wordFactorComplexity a n + (rightSpecialFactors a n).ncard := by
  let append (b : Bool) (u : Fin n → Bool) := Fin.snoc (α := fun _ => Bool) u b
  let prefixes (b : Bool) := append b ⁻¹' InfiniteWord.factorSet a (n + 1)
  have hUnion : prefixes false ∪ prefixes true = InfiniteWord.factorSet a n := by
    ext u
    constructor
    · rintro (hu | hu)
      all_goals
        obtain ⟨i, hi⟩ := hu
        refine ⟨i, funext fun j => ?_⟩
        simpa only [append, Fin.snoc_castSucc, InfiniteWord.factor_apply, Fin.val_castSucc]
          using congrFun hi j.castSucc
    · rintro ⟨i, rfl⟩
      have hsnoc : append (a (i + n)) (InfiniteWord.factor a n i) =
          InfiniteWord.factor a (n + 1) i :=
        Fin.snoc_init_self (α := fun _ => Bool) (InfiniteWord.factor a (n + 1) i)
      have hm : InfiniteWord.factor a n i ∈ prefixes (a (i + n)) := ⟨i, hsnoc.symm⟩
      cases hb : a (i + n) with
      | false => exact Or.inl (hb ▸ hm)
      | true => exact Or.inr (hb ▸ hm)
  have hInter : prefixes false ∩ prefixes true = rightSpecialFactors a n := by
    ext u
    constructor
    · rintro ⟨hfalse, htrue⟩ b
      cases b
      · exact hfalse
      · exact htrue
    · intro h
      exact ⟨h false, h true⟩
  have hFactors : append false '' prefixes false ∪ append true '' prefixes true =
      InfiniteWord.factorSet a (n + 1) := by
    ext v
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> exact hu
    · intro hv
      have hsnoc : append (v (Fin.last n)) (Fin.init (α := fun _ => Bool) v) = v :=
        Fin.snoc_init_self v
      have hprefix : Fin.init (α := fun _ => Bool) v ∈ prefixes (v (Fin.last n)) := by
        change append (v (Fin.last n)) (Fin.init (α := fun _ => Bool) v) ∈
          InfiniteWord.factorSet a (n + 1)
        rwa [hsnoc]
      have hm : v ∈ append (v (Fin.last n)) '' prefixes (v (Fin.last n)) :=
        ⟨_, hprefix, hsnoc⟩
      cases hb : v (Fin.last n) with
      | false => exact Or.inl (hb ▸ hm)
      | true => exact Or.inr (hb ▸ hm)
  have hDisjoint : Disjoint (append false '' prefixes false) (append true '' prefixes true) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨u, _, rfl⟩ ⟨v, _, hv⟩
    exact Bool.noConfusion (Fin.snoc_inj.mp hv).2
  have hCount := Set.ncard_union_add_ncard_inter (prefixes false) (prefixes true)
  unfold wordFactorComplexity
  rw [← hFactors, Set.ncard_union_eq hDisjoint]
  rw [Set.ncard_image_of_injective _ (Fin.snoc_left_injective (α := fun _ => Bool) false),
    Set.ncard_image_of_injective _ (Fin.snoc_left_injective (α := fun _ => Bool) true)]
  rw [hUnion, hInter] at hCount
  exact hCount.symm

private theorem rightSpecial_count_int_difference (a : ℕ → Bool) (n : ℕ) :
    ((rightSpecialFactors a n).ncard : ℤ) =
      (wordFactorComplexity a (n + 1) : ℤ) - (wordFactorComplexity a n : ℤ) := by
  have h := congrArg (fun x : ℕ => (x : ℤ))
    (complexity_succ_eq_add_rightSpecial a n)
  push_cast at h
  omega

/-- The multidimensional `k`-kernel of a function of `m` natural numbers. -/
private def mKernel (k : ℕ) {m : ℕ} {β : Type*} (F : (Fin m → ℕ) → β) :
    Set ((Fin m → ℕ) → β) :=
  {G | ∃ e : ℕ, ∃ r : Fin m → ℕ, (∀ j, r j < k ^ e) ∧
    G = fun x => F (fun j => k ^ e * x j + r j)}

private theorem mKernel_map {k m : ℕ} {β γ : Type*} {F : (Fin m → ℕ) → β}
    (hF : (mKernel k F).Finite) (φ : β → γ) :
    (mKernel k (fun x => φ (F x))).Finite := by
  apply (hF.image (fun G x => φ (G x))).subset
  rintro _ ⟨e, r, hr, rfl⟩
  exact ⟨_, ⟨e, r, hr, rfl⟩, rfl⟩

private theorem mKernel_combine {k m : ℕ} {β γ δ : Type*} {F : (Fin m → ℕ) → β}
    {G : (Fin m → ℕ) → γ} (hF : (mKernel k F).Finite) (hG : (mKernel k G).Finite)
    (φ : β → γ → δ) :
    (mKernel k (fun x => φ (F x) (G x))).Finite := by
  apply (hF.image2 (fun F' G' x => φ (F' x) (G' x)) hG).subset
  rintro _ ⟨e, r, hr, rfl⟩
  exact ⟨_, ⟨e, r, hr, rfl⟩, _, ⟨e, r, hr, rfl⟩, rfl⟩

private theorem mKernel_subst {k m m' : ℕ} {β : Type*} {F : (Fin m → ℕ) → β}
    (hF : (mKernel k F).Finite) (σ : Fin m → Fin m') :
    (mKernel k (fun x : Fin m' → ℕ => F (fun j => x (σ j)))).Finite := by
  apply (hF.image (fun G (x : Fin m' → ℕ) => G (fun j => x (σ j)))).subset
  rintro _ ⟨e, r, hr, rfl⟩
  exact ⟨_, ⟨e, fun j => r (σ j), fun j => hr (σ j), rfl⟩, rfl⟩

private theorem cons_affine {m : ℕ} (K y s : ℕ) (x r : Fin m → ℕ) :
    (Fin.cons (K * y + s) (fun j => K * x j + r j) : Fin (m + 1) → ℕ) =
      fun j => K * (Fin.cons y x : Fin (m + 1) → ℕ) j + (Fin.cons s r : Fin (m + 1) → ℕ) j := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

private theorem mKernel_exists {k m : ℕ} (hk : 0 < k) {P : (Fin (m + 1) → ℕ) → Prop}
    (hP : (mKernel k P).Finite) :
    (mKernel k (fun x : Fin m → ℕ => ∃ y, P (Fin.cons y x))).Finite := by
  apply (hP.finite_subsets.image
    (fun S (x : Fin m → ℕ) => ∃ R ∈ S, ∃ y, R (Fin.cons y x))).subset
  rintro _ ⟨e, r, hr, rfl⟩
  have hK : 0 < k ^ e := pow_pos hk e
  refine ⟨{R | ∃ s < k ^ e, R = fun z => P (fun j => k ^ e * z j +
    (Fin.cons s r : Fin (m + 1) → ℕ) j)}, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨e, Fin.cons s r, fun j => ?_, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using hs
    · simpa using hr i
  · funext x
    apply propext
    constructor
    · rintro ⟨_, ⟨s, _, rfl⟩, y, hy⟩
      refine ⟨k ^ e * y + s, ?_⟩
      rw [cons_affine]
      exact hy
    · rintro ⟨y, hy⟩
      refine ⟨_, ⟨y % k ^ e, Nat.mod_lt y hK, rfl⟩, y / k ^ e, ?_⟩
      rw [← cons_affine, Nat.div_add_mod]
      exact hy

private theorem mKernel_lt {k : ℕ} :
    (mKernel k (fun x : Fin 2 → ℕ => x 0 < x 1)).Finite := by
  apply (Set.toFinite ({fun x => x 0 ≤ x 1, fun x => x 0 < x 1} :
    Set ((Fin 2 → ℕ) → Prop))).subset
  rintro _ ⟨e, r, hr, rfl⟩
  have h0 := hr 0
  have h1 := hr 1
  by_cases h : r 0 < r 1
  · left
    funext x
    beta_reduce
    apply propext
    constructor
    · intro hx
      by_contra hc
      have : k ^ e * (x 1 + 1) ≤ k ^ e * x 0 := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · intro hx
      have : k ^ e * x 0 ≤ k ^ e * x 1 := Nat.mul_le_mul_left _ hx
      omega
  · right
    funext x
    beta_reduce
    apply propext
    constructor
    · intro hx
      by_contra hc
      have : k ^ e * x 1 ≤ k ^ e * x 0 := Nat.mul_le_mul_left _ (by omega)
      omega
    · intro hx
      have : k ^ e * (x 0 + 1) ≤ k ^ e * x 1 := Nat.mul_le_mul_left _ hx
      rw [Nat.mul_add, Nat.mul_one] at this
      omega

private theorem mKernel_add {k : ℕ} {β : Type*} {f : ℕ → β} (hf : (kKernel k f).Finite) :
    (mKernel k (fun x : Fin 2 → ℕ => f (x 0 + x 1))).Finite := by
  apply ((hf.prod (Set.finite_univ (α := Bool))).image
    (fun p (x : Fin 2 → ℕ) => p.1 (x 0 + x 1 + if p.2 then 1 else 0))).subset
  rintro _ ⟨e, r, hr, rfl⟩
  have h0 := hr 0
  have h1 := hr 1
  by_cases h : r 0 + r 1 < k ^ e
  · refine ⟨(fun n => f (k ^ e * n + (r 0 + r 1)), false), ⟨⟨e, _, h, rfl⟩, trivial⟩, ?_⟩
    funext x
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    congr 1
    rw [Nat.mul_add]
    omega
  · refine ⟨(fun n => f (k ^ e * n + (r 0 + r 1 - k ^ e)), true),
      ⟨⟨e, _, by omega, rfl⟩, trivial⟩, ?_⟩
    funext x
    simp only [↓reduceIte]
    congr 1
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

private theorem ncard_eq_sum_mod {P : ℕ → Prop} (hP : {i | P i}.Finite) {K : ℕ} (hK : 0 < K) :
    {i | P i}.ncard = ∑ s ∈ Finset.range K, {i | P (K * i + s)}.ncard := by
  classical
  have hfib : ∀ s ∈ Finset.range K, {i | P (K * i + s)}.ncard =
      (hP.toFinset.filter (fun i => i % K = s)).card := by
    intro s hs
    have hs' : s < K := Finset.mem_range.1 hs
    have hinj : Function.Injective (fun i => K * i + s) := fun a b hab =>
      Nat.eq_of_mul_eq_mul_left hK (Nat.add_right_cancel hab)
    rw [← Set.ncard_image_of_injective {i | P (K * i + s)} hinj, ← Set.ncard_coe_finset]
    refine congrArg Set.ncard ?_
    ext i
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨hj, ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs']
    · rintro ⟨hi, rfl⟩
      exact ⟨i / K, by rwa [Nat.div_add_mod], Nat.div_add_mod i K⟩
  rw [Finset.sum_congr rfl hfib, ← Finset.card_eq_sum_card_fiberwise
    (fun i _ => Finset.mem_range.2 (Nat.mod_lt i hK)), Set.ncard_eq_toFinset_card _ hP]

private theorem vec_affine (K i n s r : ℕ) :
    (fun j => K * (![i, n] : Fin 2 → ℕ) j + (![s, r] : Fin 2 → ℕ) j) = ![K * i + s, K * n + r] := by
  funext j
  fin_cases j <;> rfl

private theorem regular_of_count {k : ℕ} (hk : 2 ≤ k) {P : (Fin 2 → ℕ) → Prop}
    (hP : (mKernel k P).Finite) (hfin : ∀ n, {i | P ![i, n]}.Finite) :
    IsKRegularSequence k (fun n => ({i | P ![i, n]}.ncard : ℤ)) := by
  let g : ((Fin 2 → ℕ) → Prop) → ℕ → ℤ := fun R n => ({i | R ![i, n]}.ncard : ℤ)
  refine ⟨hk, ?_⟩
  apply Submodule.FG.of_le (Submodule.fg_span (hP.image g))
  apply Submodule.span_le.2
  rintro _ ⟨e, r, hr, rfl⟩
  have hK : 0 < k ^ e := pow_pos (by omega) e
  have hmem : ∀ s < k ^ e, (fun z => P (fun j => k ^ e * z j + (![s, r] : Fin 2 → ℕ) j)) ∈
      mKernel k P := by
    intro s hs
    refine ⟨e, ![s, r], fun j => ?_, rfl⟩
    fin_cases j
    · exact hs
    · exact hr
  have heq : (fun n => ({i | P ![i, k ^ e * n + r]}.ncard : ℤ)) =
      ∑ s ∈ Finset.range (k ^ e),
        g (fun z => P (fun j => k ^ e * z j + (![s, r] : Fin 2 → ℕ) j)) := by
    funext n
    rw [ncard_eq_sum_mod (hfin _) hK]
    simp only [Nat.cast_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have hset : {i | P (fun j => k ^ e * (![i, n] : Fin 2 → ℕ) j + (![s, r] : Fin 2 → ℕ) j)} =
        {i | P ![k ^ e * i + s, k ^ e * n + r]} := by
      ext i
      simp only [Set.mem_ofPred_eq]
      rw [vec_affine]
    simp only [g]
    rw [hset]
  change (fun n => ({i | P ![i, k ^ e * n + r]}.ncard : ℤ)) ∈ _
  rw [heq]
  refine Submodule.sum_mem _ (fun s hs => Submodule.subset_span ⟨_, hmem s ?_, rfl⟩)
  exact Finset.mem_range.1 hs

/-- Position `x 0` is the first occurrence of its length-`x 1` factor. -/
private def firstOcc (a : ℕ → Bool) (x : Fin 2 → ℕ) : Prop :=
  ∀ j, j < x 0 → ∃ t, t < x 1 ∧ a (x 0 + t) ≠ a (j + t)

private theorem mKernel_firstOcc {k : ℕ} (hk : 0 < k) {a : ℕ → Bool}
    (ha : (kKernel k a).Finite) : (mKernel k (firstOcc a)).Finite := by
  have hadd := mKernel_add ha
  have h1 : (mKernel k (fun x : Fin 4 → ℕ => x 0 < x 3)).Finite :=
    mKernel_subst mKernel_lt ![0, 3]
  have h2 : (mKernel k (fun x : Fin 4 → ℕ => a (x 2 + x 0))).Finite := mKernel_subst hadd ![2, 0]
  have h3 : (mKernel k (fun x : Fin 4 → ℕ => a (x 1 + x 0))).Finite := mKernel_subst hadd ![1, 0]
  have h4 := mKernel_exists hk (mKernel_combine h1 (mKernel_combine h2 h3 (fun b c => b ≠ c))
    (fun p q => p ∧ q))
  have h6 : (mKernel k (fun x : Fin 3 → ℕ => x 0 < x 1)).Finite :=
    mKernel_subst mKernel_lt ![0, 1]
  have h7 := mKernel_combine h6 h4 (fun p q => p → q)
  have h9 := mKernel_map (mKernel_exists hk (mKernel_map h7 Not)) Not
  convert h9 using 2
  funext x
  apply propext
  simp only [not_exists, not_not]
  exact Iff.rfl

private theorem firstOcc_finite_and_ncard (a : ℕ → Bool) (n : ℕ) :
    {i | firstOcc a ![i, n]}.Finite ∧
      wordFactorComplexity a n = {i | firstOcc a ![i, n]}.ncard := by
  classical
  have hinj : Set.InjOn (InfiniteWord.factor a n) {i | firstOcc a ![i, n]} := by
    have key : ∀ i i', i < i' → firstOcc a ![i', n] →
        InfiniteWord.factor a n i ≠ InfiniteWord.factor a n i' := by
      intro i i' hii' hi' heq
      obtain ⟨t, ht, hne⟩ := hi' i hii'
      exact hne (congrFun heq ⟨t, ht⟩).symm
    intro i hi i' hi' heq
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd heq (key i i' h hi')
    · exact h
    · exact absurd heq.symm (key i' i h hi)
  have himg : InfiniteWord.factor a n '' {i | firstOcc a ![i, n]} =
      InfiniteWord.factorSet a n := by
    ext v
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, rfl⟩
    · rintro hv
      have hex : ∃ i, InfiniteWord.factor a n i = v := hv
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
      intro j hj
      by_contra hc
      push Not at hc
      apply Nat.find_min hex hj
      rw [← Nat.find_spec hex]
      funext t
      exact (hc t.1 t.2).symm
  refine ⟨Set.Finite.of_finite_image (Set.toFinite _) hinj, ?_⟩
  unfold wordFactorComplexity
  rw [← himg, hinj.ncard_image]

private theorem complexity_regular {k : ℕ} {a : ℕ → Bool} (ha : IsKAutomaticSequence k a) :
    IsKRegularSequence k (fun n => (wordFactorComplexity a n : ℤ)) := by
  obtain ⟨hk, hfin⟩ := (isKAutomatic_iff_isKAutomaticSequence k a).2 ha
  have h := regular_of_count hk (mKernel_firstOcc (by omega) (Set.finite_coe_iff.1 hfin))
    (fun n => (firstOcc_finite_and_ncard a n).1)
  have heq : (fun n => (wordFactorComplexity a n : ℤ)) =
      fun n => ({i | firstOcc a ![i, n]}.ncard : ℤ) := by
    funext n
    rw [(firstOcc_finite_and_ncard a n).2]
  rw [heq]
  exact h

private theorem rightSpecial_count_regular_of_complexity_regular (k : ℕ) (a : ℕ → Bool)
    (hp : IsKRegularSequence k (fun n => (wordFactorComplexity a n : ℤ))) :
    IsKRegularSequence k (fun n => ((rightSpecialFactors a n).ncard : ℤ)) ∧
      ∀ C : ℕ, (∀ n, (rightSpecialFactors a n).ncard ≤ C) →
        IsKAutomaticSequence k (fun n => Fin.ofNat (C + 1) (rightSpecialFactors a n).ncard) := by
  have hreg := regular_sub (regular_shift hp) hp
  have heq : (fun n => (wordFactorComplexity a (n + 1) : ℤ) -
      (wordFactorComplexity a n : ℤ)) =
      fun n => ((rightSpecialFactors a n).ncard : ℤ) := by
    funext n
    exact (rightSpecial_count_int_difference a n).symm
  rw [heq] at hreg
  exact ⟨hreg, rightSpecial_automatic_of_regular hreg⟩

end Helpers

/-- **Right-special factor counts of automatic sequences are regular.** Let $k$ be a natural
number and $a$ an infinite binary word that is $k$-automatic, and for each $n$ let
$\mathrm{RS}_a(n)$ be the set of right-special factors of $a$ of length $n$. Then the integer
sequence $n \mapsto \#\mathrm{RS}_a(n)$ is $k$-regular. Moreover, for every natural number $C$
with $\#\mathrm{RS}_a(n) \le C$ for all $n$, the sequence $n \mapsto \#\mathrm{RS}_a(n)$, taken
with values in $\{0, 1, \ldots, C\}$, is $k$-automatic.

The source also states that this sequence is effectively computable from any automaton for
$a$; that algorithmic claim is not part of this statement.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Lemma 28 (`jis-2026-26.4.1-lem-28`). -/
public theorem rightSpecial_count_regular (k : ℕ) (a : ℕ → Bool)
    (ha : IsKAutomaticSequence k a) :
    IsKRegularSequence k (fun n => ((rightSpecialFactors a n).ncard : ℤ)) ∧
      ∀ C : ℕ, (∀ n, (rightSpecialFactors a n).ncard ≤ C) →
        IsKAutomaticSequence k (fun n => Fin.ofNat (C + 1) (rightSpecialFactors a n).ncard) := by
  exact rightSpecial_count_regular_of_complexity_regular k a (complexity_regular ha)

end

end MetaMathlibExt
