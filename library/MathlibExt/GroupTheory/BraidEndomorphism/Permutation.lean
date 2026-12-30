/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidEndomorphism.BinaryLinking
public import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.IntervalCases

/-!
# Low-degree permutation actions of braid groups

For `n ≥ 4`, given a nonconstant action of `n` braid generators on at most `n + 1` points,
restrict the last `n - 2` generators to the fixed points and to the set of
nontrivial cycles of the first. These actions force the generators to be
involutions. The Coxeter presentation and normal subgroup theorem for the
symmetric group then give the degree and faithfulness on permutations.
-/

public section

namespace CoxeterMatrix.ArtinGroup.Braid

open Equiv Equiv.Perm Subgroup

variable {n : ℕ} {G H : Type*} [Group G] [Group H]

local notation "B" => ArtinGroup (CoxeterMatrix.A n)
local notation "S" => Fin (n + 1)
local notation "σ" => ArtinGroup.of (CoxeterMatrix.A n)

/-- In a group, a chain of length `n` satisfies the braid relation on consecutive entries,
and entries at distance at least two commute. -/
structure Chain (a : Fin n → G) : Prop where
  /-- Consecutive entries braid. -/
  adj : ∀ i j : Fin n, i.val + 1 = j.val → a i * a j * a i = a j * a i * a j
  /-- Entries at distance at least two commute. -/
  far : ∀ i j : Fin n, i.val + 2 ≤ j.val → Commute (a i) (a j)

/-- The standard generators of the Artin group of type `A n` form a braid chain. -/
theorem generators (n : ℕ) : Chain (ArtinGroup.of (CoxeterMatrix.A n)) := by
  have entry (i j : Fin n) : (CoxeterMatrix.A n) i j = if i = j then 1 else
      if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2 := rfl
  constructor <;> intro i j h
  · have e : (CoxeterMatrix.A n) i j = 3 := by rw [entry]; split_ifs <;> omega
    have he := braid_relation (CoxeterMatrix.A n) (i := i) (j := j) (by omega) (by omega)
    simpa only [e, alternatingWord, mul_one, mul_assoc] using he
  · have e : (CoxeterMatrix.A n) i j = 2 := by rw [entry]; split_ifs <;> omega
    have he := braid_relation (CoxeterMatrix.A n) (i := i) (j := j) (by omega) (by omega)
    simpa only [e, alternatingWord, mul_one, commute_iff_eq] using he

variable {a : Fin n → G}

/-- Applying a group homomorphism to a braid chain preserves its relations. -/
theorem Chain.map (h : Chain a) (f : G →* H) : Chain (fun i => f (a i)) where
  adj i j hij := by simpa only [map_mul] using congrArg f (h.adj i j hij)
  far i j hij := (h.far i j hij).map f

private theorem adj_eq {x y : G} (h : x * y * x = y * x * y) (hc : Commute x y) : x = y := by
  rw [hc.eq] at h
  exact mul_left_cancel h

/-- If the differences of consecutive entries of a triple commute, the first two
entries braid, and both commute with the third, the first two are equal. -/
theorem eq_of_commuting_differences (x y z : G) (hxy : x * y * x = y * x * y)
    (hx : Commute x z) (hy : Commute y z) (h : Commute (x * y⁻¹) (y * z⁻¹)) : x = y := by
  have hc : Commute (x * y⁻¹) y := by
    have e := h.eq
    rw [mul_assoc y z⁻¹, (hx.mul_left hy.inv_left).inv_right.symm.eq,
      ← mul_assoc, ← mul_assoc] at e
    exact mul_right_cancel e
  exact adj_eq hxy (by simpa [mul_assoc] using hc.mul_left (Commute.refl y))

/-- In a nonempty braid chain, every entry is conjugate to the first. -/
theorem Chain.conj (h : Chain a) (h0 : 0 < n) (i : Fin n) : IsConj (a ⟨0, h0⟩) (a i) := by
  cases n with
  | zero => omega
  | succ n =>
    induction i using Fin.induction with
    | zero => exact IsConj.refl _
    | succ i ih =>
      apply ih.trans
      exact isConj_iff.mpr ⟨a i.castSucc * a i.succ, by
        rw [mul_inv_eq_iff_eq_mul, h.adj i.castSucc i.succ rfl, mul_assoc]⟩

private theorem power (h : Chain a) (h0 : 0 < n) {k : ℕ} (he : a ⟨0, h0⟩ ^ k = 1)
    (i : Fin n) : a i ^ k = 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.mp ((h.conj h0 i).pow k)
  simpa [he] using hg.symm

/-- A braid chain of length at least two with the first two entries equal is constant. -/
theorem Chain.constant (h : Chain a) (hn : 2 ≤ n)
    (he : a ⟨0, by omega⟩ = a ⟨1, by omega⟩) : ∀ i j, a i = a j := by
  have same (k : ℕ) (hk : k < n) : a ⟨0, by omega⟩ = a ⟨k, hk⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      by_cases h0 : k = 0
      · subst k; exact he
      have e := ih (by omega)
      apply e.trans
      apply adj_eq (h.adj _ _ rfl)
      rw [← e]
      exact h.far _ _ (by simp; omega)
  exact fun i j => (same i i.isLt).symm.trans (same j j.isLt)

/-- If every entry of a braid chain of length `n` has square one, there is a
homomorphism from the symmetric group on `n + 1` letters sending each adjacent
transposition to the corresponding entry. -/
theorem Chain.descend (h : Chain a) (hs : ∀ i, a i ^ 2 = 1) :
    ∃ f : Perm S →* G, ∀ i : Fin n, f (swap i.castSucc i.succ) = a i := by
  have sq' (i) : a i * a i = 1 := by rw [← sq, hs]
  have hl : (CoxeterMatrix.A n).IsLiftable a := by
    intro i j
    rw [show (CoxeterMatrix.A n).M i j = if i = j then 1 else
      if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2 from rfl]
    split_ifs with hij hnear
    · subst j; rw [pow_one, sq']
    · have e : a i * a j * a i = a j * a i * a j :=
        hnear.elim (fun ht => (h.adj j i ht).symm) (h.adj i j)
      rw [pow_succ, sq, ← mul_assoc (a i * a j) (a i) (a j), e, mul_assoc (a j * a i), sq', mul_one,
        mul_assoc, ← mul_assoc (a i), sq', one_mul, sq']
    · have hc : Commute (a i) (a j) := by
        rcases lt_or_gt_of_ne hij with h' | h'
        · exact h.far _ _ (by omega)
        · exact (h.far _ _ (by omega)).symm
      rw [hc.mul_pow, hs, hs, one_mul]
  refine ⟨(coxeterSystemPerm n).lift ⟨a, hl⟩, fun i => ?_⟩
  rw [← coxeterSystemPerm_simple, CoxeterSystem.lift_apply_simple]

private theorem faithful_perm {f : Perm S →* G} (hn : 4 ≤ n)
    (h : ¬ ∀ i j : Fin n, f (swap i.castSucc i.succ) = f (swap j.castSucc j.succ)) :
    Function.Injective f := by
  rw [← MonoidHom.ker_eq_bot_iff]
  by_contra he
  have hle := Perm.alternatingGroup_le_of_normal (α := S) (by simp; omega)
    ((Subgroup.nontrivial_iff_ne_bot _).mpr he)
  apply h
  intro i j
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  apply hle
  rw [mem_alternatingGroup, map_mul, map_inv, sign_swap Fin.castSucc_lt_succ.ne,
    sign_swap Fin.castSucc_lt_succ.ne, mul_inv_cancel]

section Cycles

variable {X : Type} [Fintype X] [DecidableEq X] {p : Perm X}
local notation "C" => Subgroup.centralizer (singleton p : Set (Perm X))

private def fixedAction (p : Perm X) : centralizer {p} →* Perm (Function.fixedPoints p) where
  toFun g := g.val.subtypePerm fun x => by
    change p (g.val x) = g.val x ↔ p x = x
    rw [← Perm.mul_apply, (mem_centralizer_singleton_iff.mp g.property).symm.eq,
      Perm.mul_apply, g.val.injective.eq_iff]
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem rotates (g : C) (hg : OnCycleFactors.toPermHom p g = 1)
    (x : X) (hx : p x ≠ x) : p.SameCycle x (g.val x) := by
  have hc := (OnCycleFactors.mem_ker_toPermHom_iff p g).mp hg _
    (cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx))
  apply (mem_support_cycleOf_iff.mp ?_).1
  rw [mem_support, ← Perm.mul_apply, hc.symm.eq, Perm.mul_apply,
    cycleOf_apply_self, g.val.injective.ne_iff]
  exact hx

private theorem commute_on_cycles (g h : C) (hg : OnCycleFactors.toPermHom p g = 1)
    (hh : OnCycleFactors.toPermHom p h = 1)
    (hf : Commute (fixedAction p g) (fixedAction p h)) : Commute g h := by
  change _ * _ = _ * _
  apply Subtype.ext
  apply Perm.ext
  intro x
  by_cases hx : p x = x
  · exact congrArg Subtype.val (DFunLike.congr_fun hf.eq (⟨x, hx⟩ : Function.fixedPoints p))
  obtain ⟨i, hi⟩ := rotates g hg x hx
  obtain ⟨j, hj⟩ := rotates h hh x hx
  have cg := mem_centralizer_singleton_iff.mp g.property
  have ch := mem_centralizer_singleton_iff.mp h.property
  change g.val (h.val x) = h.val (g.val x)
  rw [← hi, ← hj, ← Perm.mul_apply, ← Perm.mul_apply,
    (cg.zpow_right j).eq, (ch.zpow_right i).eq, Perm.mul_apply, Perm.mul_apply, ← hi, ← hj,
    ← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add, ← zpow_add, add_comm]

private theorem bounds (hp : p ^ 2 ≠ 1) :
    3 ≤ p.support.card ∧ 2 * p.cycleFactorsFinset.card < p.support.card := by
  have h : ¬ ∀ k ∈ p.cycleType, k ∣ 2 := by
    rw [← Multiset.lcm_dvd, lcm_cycleType, orderOf_dvd_iff_pow_eq_one]
    exact hp
  push Not at h
  obtain ⟨k, hk, hnd⟩ := h
  have hk' := two_le_of_mem_cycleType hk
  have hk3 : 3 ≤ k := by
    by_contra! he
    exact hnd (by rw [show k = 2 by omega])
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hk
  have low (t : Multiset ℕ) (ht : ∀ k ∈ t, 2 ≤ k) : 2 * t.card ≤ t.sum := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons b t ih =>
      have hb := ht b (by simp)
      have ht' := ih fun i hi => ht i (by simp [hi])
      rw [Multiset.card_cons, Multiset.sum_cons]
      omega
  have he := low s fun i hi => two_le_of_mem_cycleType (show i ∈ p.cycleType by
    rw [hs]; simp [hi])
  have hc : p.cycleFactorsFinset.card = p.cycleType.card := by
    rw [cycleType_def, Multiset.card_map]; rfl
  rw [hc, ← sum_cycleType, hs, Multiset.card_cons, Multiset.sum_cons]
  omega

private theorem small_cycles (hp : p ^ 2 ≠ 1) (hm : Fintype.card X ≤ 6)
    (g : C) (hg : p ^ 3 = 1 → g ^ 3 = 1) : OnCycleFactors.toPermHom p g = 1 := by
  let f := OnCycleFactors.toPermHom p
  have hcard := (bounds hp).2
  have hle := Finset.card_le_univ p.support
  apply Perm.ext
  intro x
  change f g x = x
  by_contra hx
  let y := f g x
  have hne : y.val ≠ x.val := fun e => hx (Subtype.ext e)
  have hs : p.cycleFactorsFinset = {y.val, x.val} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset y.property (Finset.singleton_subset_iff.mpr x.property)
    · rw [Finset.card_pair hne]; omega
  have he : y.val.support.card = x.val.support.card :=
    OnCycleFactors.mem_range_toPermHom_iff.mp ⟨g, rfl⟩ x
  have ht : p.cycleType = {x.val.support.card, x.val.support.card} := by
    rw [cycleType_def, congrArg Finset.val hs]
    simp [hne, he]
  have hd : x.val.support.card = 3 := by
    rw [hs, Finset.card_pair hne] at hcard
    have ht' := sum_cycleType p
    rw [ht, Multiset.sum_pair] at ht'
    omega
  have h3 : p ^ 3 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, ht, hd, Multiset.lcm_dvd]
    simp
  have hy : f g y = x := by
    have hy' := hs.subset (f g y).property
    rw [Finset.mem_insert, Finset.mem_singleton] at hy'
    exact Subtype.ext (hy'.resolve_left fun e => hx ((f g).injective (Subtype.ext e)))
  have hc : f g ^ 3 = 1 := by rw [← map_pow, hg h3, map_one]
  apply hx
  have hh := DFunLike.congr_fun hc x
  change (f g ^ 3) x = x at hh
  rw [pow_succ, sq, Perm.mul_apply, Perm.mul_apply, show f g (f g x) = x from hy] at hh
  exact hh

omit [DecidableEq X]

private theorem small_fixed (hp : p ^ 2 ≠ 1) (hm : Fintype.card X ≤ 6)
    (g h : C) (hg : p ^ 3 = 1 → g ^ 3 = 1) (hh : p ^ 3 = 1 → h ^ 3 = 1) :
    Commute (fixedAction p g) (fixedAction p h) := by
  classical
  have hs := (bounds hp).1
  have he := card_fixedPoints p
  rw [sum_cycleType] at he
  let Y := Function.fixedPoints p
  let f := Equiv.permCongrHom (Fintype.equivFin Y)
  let k := Fintype.card Y
  have hk : k ≤ 3 := by unfold k Y; omega
  suffices small : ∀ m : ℕ, m ≤ 3 → ∀ u v : Perm (Fin m),
      (m = 3 → u ^ 3 = 1 ∧ v ^ 3 = 1) → u * v = v * u by
    change _ * _ = _ * _
    apply f.injective
    rw [map_mul, map_mul]
    apply small k hk
    intro h3
    have ht : p.support.card = 3 := by unfold k Y at h3; omega
    have hp3 : p ^ 3 = 1 := by
      rw [← (card_support_eq_three_iff.mp ht).orderOf, pow_orderOf_eq_one]
    rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, hg hp3, hh hp3]
    simp
  intro m hle
  interval_cases m <;> decide +kernel

private theorem involutive {u : Fin n → Perm X} (hn : 4 ≤ n) (hm : Fintype.card X ≤ n + 1)
    (hu : Chain u) (hne : ¬ ∀ i j, u i = u j)
    (ih : ∀ (Y : Type) [Fintype Y], Fintype.card Y < n - 2 + 1 →
      ∀ v : Fin (n - 2) → Perm Y, Chain v → 4 ≤ n - 2 → ∀ i j, v i = v j) :
    ∀ i, u i ^ 2 = 1 := by
  classical
  let p := u ⟨0, by omega⟩
  apply power hu (by omega)
  by_contra hp
  change p ^ 2 ≠ 1 at hp
  let j : Fin (n - 2) → Fin n := fun i => ⟨i.val + 2, by omega⟩
  let v : Fin (n - 2) → centralizer {p} := fun i =>
    ⟨u (j i), mem_centralizer_singleton_iff.mpr (hu.far _ _ (by simp [j])).symm⟩
  have hv : Chain v := by
    constructor <;> intro k l h
    · exact Subtype.ext (hu.adj (j k) (j l) (by simp [j]; omega))
    · exact Subtype.ext (hu.far (j k) (j l) (by simp [j]; omega)).eq
  let r : Fin (n - 2) := ⟨0, by omega⟩
  let s : Fin (n - 2) := ⟨1, by omega⟩
  have hv' : v r = v s := by
    by_cases h6 : n < 6
    · have h3 (i) (ht : p ^ 3 = 1) : v i ^ 3 = 1 :=
        Subtype.ext (power hu (by omega) ht (j i))
      have hle : Fintype.card X ≤ 6 := by omega
      exact adj_eq (hv.adj r s rfl) (commute_on_cycles _ _ (small_cycles hp hle _ (h3 r))
        (small_cycles hp hle _ (h3 s)) (small_fixed hp hle _ _ (h3 r) (h3 s)))
    obtain ⟨h1, h2⟩ := bounds hp
    have h3 := Finset.card_le_univ p.support
    have hc := ih _ (by rw [Fintype.card_coe]; omega) _
      (hv.map (OnCycleFactors.toPermHom p)) (by omega)
    have hf := ih _ (by rw [card_fixedPoints, sum_cycleType]; omega) _
      (hv.map (fixedAction p)) (by omega)
    let t : Fin (n - 2) := ⟨3, by omega⟩
    apply eq_of_commuting_differences _ _ (v t) (hv.adj _ _ rfl)
      (hv.far _ _ (by simp [r, t])) (hv.far _ _ (by simp [s, t]))
    apply commute_on_cycles
    · rw [map_mul, map_inv, hc r s, mul_inv_cancel]
    · rw [map_mul, map_inv, hc s t, mul_inv_cancel]
    · rw [map_mul, map_inv, hf r s, mul_inv_cancel]; exact Commute.one_left _
  have e : u ⟨2, by omega⟩ = u ⟨3, by omega⟩ := congrArg Subtype.val hv'
  have e' : u ⟨1, by omega⟩ = u ⟨2, by omega⟩ := by
    apply adj_eq (hu.adj _ _ rfl)
    rw [e]
    exact hu.far _ _ (by simp)
  apply hne
  apply hu.constant (by omega)
  apply adj_eq (hu.adj _ _ rfl)
  rw [e']
  exact hu.far _ _ (by simp)

private theorem classify (hn : 4 ≤ n) (hm : Fintype.card X ≤ n + 1) (u : Fin n → Perm X)
    (hu : Chain u) (hne : ¬ ∀ i j, u i = u j) :
    Fintype.card X = n + 1 ∧ ∃ f : Perm S →* Perm X,
      Function.Injective f ∧ ∀ i : Fin n, f (swap i.castSucc i.succ) = u i := by
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    have hs := involutive hn hm hu hne (by
      intro Y _ hY v hv hn' i j
      by_contra he
      have e := (ih (n - 2) (by omega) hn' hY.le v hv (fun h => he (h i j))).1
      omega)
    obtain ⟨f, hf⟩ := hu.descend hs
    have hfi : Function.Injective f := faithful_perm hn fun he =>
      hne fun i j => (hf i).symm.trans ((he i j).trans (hf j))
    refine ⟨?_, f, hfi, hf⟩
    have hle := Nat.card_le_card_of_injective _ hfi
    rw [Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hle
    by_contra hlt
    have h1 := Nat.factorial_le (show Fintype.card X ≤ n by omega)
    exact (Nat.factorial_lt_of_lt (by omega) (Nat.lt_succ_self n)).not_ge (hle.trans h1)

end Cycles

/-- For a braid endomorphism on at least five strands, either all generators induce
the same permutation or there is a permutation-preserving endomorphism whose
injectivity implies that of the original endomorphism. -/
theorem permutation_cases (hn : 4 ≤ n) (φ : B →* B) :
    (∀ i j : Fin n, strand n (φ (σ i)) = strand n (φ (σ j))) ∨
      ∃ ψ : B →* B, (∀ x, strand n (ψ x) = strand n x) ∧
        (Function.Injective ψ → Function.Injective φ) := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨_, f, hf, he⟩ := classify hn (Fintype.card_fin (n + 1)).le _
    (((generators n).map φ).map (strand n)) h
  let e : Perm (Perm S) := Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
  have gen : closure (Set.range σ) = ⊤ := PresentedGroup.closure_range_of _
  have hφ : (strand n).comp φ = f.comp (strand n) := by
    apply MonoidHom.eq_of_eqOn_dense gen
    rintro _ ⟨i, rfl⟩
    simp [he]
  have step (k : ℕ) : ∃ ψ : B →* B, (∀ x, strand n (ψ x) = (e ^ k) (strand n x)) ∧
      (∀ x y, φ x = φ y → k ≠ 0 → ψ x = ψ y) := by
    induction k with
    | zero => exact ⟨MonoidHom.id _, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨ψ, hψ, _⟩ := ih
      refine ⟨ψ.comp φ, fun x => ?_, fun x y h _ => congrArg ψ h⟩
      rw [MonoidHom.comp_apply, hψ, pow_succ, Perm.mul_apply]
      exact congrArg (⇑(e ^ k)) (DFunLike.congr_fun hφ x)
  obtain ⟨ψ, hψ, hi⟩ := step (orderOf e)
  exact ⟨ψ, by simpa [pow_orderOf_eq_one] using hψ,
    fun hψ' x y hxy => hψ' (hi x y hxy (orderOf_pos e).ne')⟩

end CoxeterMatrix.ArtinGroup.Braid
