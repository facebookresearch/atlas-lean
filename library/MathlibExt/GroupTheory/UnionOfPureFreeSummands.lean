/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.SetTheory.Cardinal.Aleph
public import MathlibExt.GroupTheory.PureSubgroupSharedDefs
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic

/-!
# Unions of chains of pure free summands

We realize the ladder construction in a product of free abelian groups. At height `n`, the
ladder ending at `i` has a single entry, of weight `2^n`, at its `n`th rung. In addition to
these ladders we take their rescaled tails and all the single-coordinate vectors. Cutting off
ordinal coordinates retracts the group onto each stage. On a countable stage one can predict
each ladder's next rung eventually; consecutive differences then embed this stage into a free
abelian group. No such prediction is required globally. At a limit closed under the supports
of a hypothetical basis, a new ladder would be infinitely divisible modulo a basis summand.

Source: E. I. Khukhro and V. D. Mazurov (eds.), *The Kourovka Notebook*, 21st issue,
Archive of Solved Problems, Problem 2.4. UnsolvedMath record UM-00700083 (`KOU-2.4`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.UnionOfPureFreeSummandsKourovka2Problem4Wanted

open MathlibExt.GroupTheory.PureSubgroupShared (IsPureSubgroup)

/-- `S` is a direct summand of `T`: `T` is the internal direct sum of `S` and some `C`. -/
@[expose] public def IsDirectSummandOf {A : Type} [AddCommGroup A] (S T : AddSubgroup A) : Prop :=
  ∃ C : AddSubgroup A, S ⊓ C = ⊥ ∧ S ⊔ C = T

/-- Kourovka 2.4 (S. Chase; Yu. A. Bogan): if an abelian group `A` is the union of pure subgroups
`A_α`, `α < ω₁`, each free abelian of countably infinite rank, with `A_β` a direct summand of
`A_α` for `β < α`, then `A` is free abelian. -/
@[expose] public def unionOfPureFreeSummandsIsFree : Prop :=
  ∀ (A : Type) [AddCommGroup A] (S : Ordinal.{0} → AddSubgroup A),
    (∀ α < Ordinal.omega 1, IsPureSubgroup (S α) ∧ Module.Free ℤ (S α) ∧
      Module.rank ℤ (S α) = Cardinal.aleph0) →
    (∀ β α, β < α → α < Ordinal.omega 1 → IsDirectSummandOf (S β) (S α)) →
    (∀ a : A, ∃ α < Ordinal.omega 1, a ∈ S α) →
    Module.Free ℤ A

noncomputable section

open Cardinal Filter Set
open scoped Ordinal

private abbrev I := (ℵ₁ : Cardinal.{0}).ord.ToType
private abbrev height (i : I) : Ordinal.{0} := i.toOrd.val
private abbrev idx (o : Ordinal.{0}) (h : o < (ℵ₁ : Cardinal.{0}).ord) : I :=
  Ordinal.ToType.mk ⟨o, h⟩

private theorem height_idx (o : Ordinal.{0}) (ho : o < (ℵ₁ : Cardinal.{0}).ord) :
    height (idx o ho) = o := congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨o, ho⟩)

private theorem countable_initial (a : I) : Countable (Iic a) := by
  have hm : #(Iio a) < (ℵ₁ : Cardinal.{0}) :=
    (Cardinal.mk_Iio_lt a (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
      (Cardinal.mk_ord_toType _)
  have h : (Iio a).Countable := Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp hm)
  exact Set.countable_coe_iff.mpr (by simpa only [Set.insert_Iio] using h.insert a)

private instance : Nonempty I := Ordinal.nonempty_toType_iff.mpr isRegular_aleph_one.ord_pos.ne'
private instance : NoMaxOrder I := Cardinal.noMaxOrder isRegular_aleph_one.aleph0_le

private theorem bound_countable {J : Type} [Countable J] (s : J → I) : ∃ b, ∀ i, s i < b := by
  let o := ⨆ i, height (s i)
  have ho : o < (ℵ₁ : Cardinal.{0}).ord := Ordinal.iSup_lt_of_lt_cof
    (by rw [isRegular_aleph_one.cof_ord]
        exact (Cardinal.mk_le_aleph0_iff.mpr ‹Countable J›).trans_lt aleph0_lt_aleph_one)
    fun i => (s i).toOrd.property
  obtain ⟨b, hb⟩ := exists_gt (idx o ho)
  refine ⟨b, fun i => lt_of_le_of_lt ?_ hb⟩
  apply Ordinal.ToType.mk.symm.le_iff_le.mp
  change height (s i) ≤ height (idx o ho)
  rw [height_idx]
  exact Ordinal.le_iSup (fun i => height (s i)) i

private def Climbs (a : I) (s : ℕ → I) : Prop :=
  (∀ n, s n < a) ∧ ∀ b < a, ∀ᶠ n in atTop, b < s n

private def ladder (a : I) : ℕ → I := by
  classical
  exact if h : ∃ s, Climbs a s then h.choose else fun _ => a

private theorem ladder_le (a : I) (n : ℕ) : ladder a n ≤ a := by
  classical
  unfold ladder
  split
  next h => exact (h.choose_spec.1 n).le
  next => exact le_rfl

private theorem ladder_eventually {a b : I} (h : b < a) : ∀ᶠ n in atTop, b < ladder a n := by
  classical
  unfold ladder
  split
  next hs => exact hs.choose_spec.2 b h
  next => exact .of_forall fun _ => h

private theorem ladder_separates {a b : I} (h : a ≠ b) :
    ∀ᶠ n in atTop, ladder a n ≠ ladder b n := by
  rcases lt_or_gt_of_ne h with hab | hba
  · filter_upwards [ladder_eventually hab] with n hn using ((ladder_le _ _).trans_lt hn).ne
  · filter_upwards [ladder_eventually hba] with n hn using ((ladder_le _ _).trans_lt hn).ne'

private theorem limit_of_sequence (s : ℕ → I) (hs : StrictMono s) : ∃ a, Climbs a s := by
  let o := ⨆ n, height (s n)
  have ho : o < (ℵ₁ : Cardinal.{0}).ord := Ordinal.iSup_lt_of_lt_cof
    (by rw [Cardinal.mk_nat, isRegular_aleph_one.cof_ord]; exact aleph0_lt_aleph_one)
    fun n => (s n).toOrd.property
  let a := idx o ho
  have ha : height a = o := height_idx o ho
  have hle (n : ℕ) : s n ≤ a := by
    apply Ordinal.ToType.mk.symm.le_iff_le.mp
    change height (s n) ≤ height a
    rw [ha]
    exact Ordinal.le_iSup _ n
  refine ⟨a, fun n => (hs (Nat.lt_succ_self n)).trans_le (hle _), ?_⟩
  intro b hb
  have hex : ∃ n, b < s n := by
    by_contra! h
    have h' : o ≤ height b := Ordinal.iSup_le fun n => Ordinal.ToType.mk.symm.monotone (h n)
    have hba : height b < height a := Ordinal.ToType.mk.symm.strictMono hb
    exact (not_lt_of_ge h') (hba.trans_eq ha)
  obtain ⟨n, hn⟩ := hex
  exact eventually_atTop.2 ⟨n, fun m hm => hn.trans_le (hs.monotone hm)⟩

private abbrev Row := I →₀ ℤ
private abbrev V := ℕ → Row

private def point (a : I) (k : ℕ) : V := fun n => if n = k then Finsupp.single a 1 else 0

private def tail (a : I) (k : ℕ) : V := fun n =>
  if k ≤ n then Finsupp.single (ladder a n) (2 ^ (n - k)) else 0

private theorem tail_step (a : I) (k : ℕ) :
    tail a k = point (ladder a k) k + (2 : ℤ) • tail a (k + 1) := by
  ext n j
  rcases lt_trichotomy n k with h | rfl | h
  · simp [tail, point, h.ne, Nat.not_le_of_gt h, show ¬ k + 1 ≤ n by omega]
  · simp [tail, point]
  · have he : n - k = (n - (k + 1)) + 1 := by omega
    by_cases hj : ladder a n = j <;>
      simp [tail, point, h.ne', h.le, show k + 1 ≤ n by omega, he, hj, pow_succ, mul_comm]

private abbrev Gen (a : I) := Bool × Iic a × ℕ
private def generator {a : I} (g : Gen a) : V :=
  if g.1 then tail g.2.1.val g.2.2 else point g.2.1.val g.2.2
private def raw (a : I) := Submodule.span ℤ (Set.range (generator (a := a)))

private theorem point_mem {a b : I} (h : b ≤ a) (n : ℕ) : point b n ∈ raw a :=
  Submodule.subset_span ⟨(false, ⟨b, h⟩, n), rfl⟩
private theorem tail_mem {a b : I} (h : b ≤ a) (n : ℕ) : tail b n ∈ raw a :=
  Submodule.subset_span ⟨(true, ⟨b, h⟩, n), rfl⟩
private theorem raw_mono : Monotone raw := by
  intro a b h
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨t, j, n⟩, rfl⟩
  cases t
  · exact point_mem (j.property.trans h) n
  · exact tail_mem (j.property.trans h) n

private def whole : Submodule ℤ V where
  carrier := {x | ∃ i, x ∈ raw i}
  zero_mem' := ⟨Classical.arbitrary I, Submodule.zero_mem _⟩
  add_mem' := by
    rintro f g ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨max i j, (raw _).add_mem (raw_mono (le_max_left _ _) hi)
      (raw_mono (le_max_right _ _) hj)⟩
  smul_mem' := by rintro z f ⟨i, hi⟩; exact ⟨i, (raw i).smul_mem z hi⟩

private abbrev A := ↥whole
private def stage (i : I) : Submodule ℤ A := (raw i).comap whole.subtype
private theorem stage_mono {i j : I} (h : i ≤ j) : stage i ≤ stage j := fun _ hx => raw_mono h hx
private theorem covered (f : A) : ∃ i, f ∈ stage i := f.property

private def cutRow (a : I) : Row →ₗ[ℤ] Row := by
  classical
  exact Finsupp.linearCombination ℤ (fun i : I => if i ≤ a then Finsupp.single i 1 else 0)

private theorem cut_single (a i : I) (z : ℤ) :
    cutRow a (Finsupp.single i z) = if i ≤ a then Finsupp.single i z else 0 := by
  classical
  by_cases h : i ≤ a <;> ext j <;> by_cases hij : i = j <;>
    simp [cutRow, Finsupp.linearCombination_single, h, hij]

private def cut (a : I) : V →ₗ[ℤ] V where
  toFun f n := cutRow a (f n)
  map_add' f g := funext fun n => (cutRow a).map_add (f n) (g n)
  map_smul' z f := funext fun n => (cutRow a).map_smul z (f n)

private theorem cut_point (a i : I) (k : ℕ) :
    cut a (point i k) = if i ≤ a then point i k else 0 := by
  funext n
  by_cases hi : i ≤ a <;> by_cases hn : n = k <;> simp [cut, point, hi, hn, cut_single]

private theorem cut_tail_of_le {a i : I} (hi : i ≤ a) (k : ℕ) : cut a (tail i k) = tail i k := by
  funext n
  by_cases h : k ≤ n <;> simp [cut, tail, h, cut_single, (ladder_le i n).trans hi]

private theorem cut_point_mem (a i : I) (k : ℕ) : cut a (point i k) ∈ raw a := by
  rw [cut_point]
  split
  next h => exact point_mem h k
  next => exact Submodule.zero_mem _

private theorem cut_tail_mem (a i : I) (k : ℕ) : cut a (tail i k) ∈ raw a := by
  rcases le_or_gt i a with h | h
  · rw [cut_tail_of_le h]
    exact tail_mem h k
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ladder_eventually h)
  have base (j : ℕ) (hj : N ≤ j) : cut a (tail i j) = 0 := by
    funext n
    by_cases hn : j ≤ n
    · simp [cut, tail, hn, cut_single, (hN n (hj.trans hn)).not_ge]
    · simp [cut, tail, hn]
  have down (d j : ℕ) (hd : N ≤ j + d) : cut a (tail i j) ∈ raw a := by
    induction d generalizing j with
    | zero => rw [base j (by omega)]; exact Submodule.zero_mem _
    | succ d ih =>
      rw [tail_step i j, map_add, map_smul]
      exact (raw a).add_mem (cut_point_mem _ _ _) ((raw a).smul_mem _ (ih (j + 1) (by omega)))
  exact down N k (by omega)

private theorem cut_mem (a i : I) {f : V} (hf : f ∈ raw i) : cut a f ∈ raw a := by
  have h : raw i ≤ (raw a).comap (cut a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨t, j, n⟩, rfl⟩
    cases t
    · exact cut_point_mem a j.val n
    · exact cut_tail_mem a j.val n
  exact h hf

private theorem cut_fixed (a : I) {f : V} (hf : f ∈ raw a) : cut a f = f := by
  have h : raw a ≤ LinearMap.ker (cut a - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨t, j, n⟩, rfl⟩
    change cut a (generator (a := a) (t, j, n)) - generator (t, j, n) = 0
    rw [sub_eq_zero]
    cases t
    · change cut a (point j.val n) = point j.val n
      rw [cut_point, ite_eq_left (show j.val ≤ a from j.property)]
    · exact cut_tail_of_le j.property n
  exact sub_eq_zero.mp (h hf)

private def retractStage (a : I) : A →ₗ[ℤ] A :=
  (cut a).restrict (p := whole) (q := whole) (by
    rintro f ⟨i, hi⟩
    exact ⟨a, cut_mem _ _ hi⟩)
private theorem retract_mem (a : I) (x : A) : retractStage a x ∈ stage a := by
  obtain ⟨i, hi⟩ := covered x
  exact cut_mem _ i hi
private theorem retract_fixed {a : I} {x : A} (hx : x ∈ stage a) : retractStage a x = x :=
  Subtype.ext (cut_fixed a hx)

private theorem pure_stage (a : I) : IsPureSubgroup (stage a).toAddSubgroup := by
  intro n x hx
  exact ⟨retractStage a x, retract_mem a x, ((retractStage a).map_smul n x).symm.trans
    (retract_fixed hx)⟩

private theorem summand_stage {a b : I} (h : a ≤ b) :
    IsDirectSummandOf (stage a).toAddSubgroup (stage b).toAddSubgroup := by
  let C := (stage b ⊓ (retractStage a).ker).toAddSubgroup
  refine ⟨C, le_antisymm ?_ bot_le, le_antisymm (sup_le (stage_mono h) ?_) ?_⟩
  · intro x hx
    exact (retract_fixed hx.1).symm.trans (show retractStage a x = 0 from hx.2.2)
  · exact fun x hx => hx.1
  · intro x hx
    let y := retractStage a x
    have hy := retract_mem a x
    have hz : x - y ∈ C := ⟨(stage b).sub_mem hx (stage_mono h hy), by
      change retractStage a (x - y) = 0
      rw [map_sub, retract_fixed hy, sub_eq_zero]⟩
    exact AddSubgroup.mem_sup.mpr ⟨y, hy, x - y, hz, by abel⟩

-- On a countable list of ladders, predict the next rung using the least matching index.
private theorem predictor (a : I) : ∃ p : ℕ → I → I, ∀ i : Iic a,
    ∀ᶠ n in atTop, p n (ladder i.val n) = ladder i.val (n + 1) := by
  classical
  let : Countable (Iic a) := countable_initial a
  let : Nonempty (Iic a) := ⟨⟨a, Set.mem_Iic.mpr le_rfl⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Iic a)
  let p (n : ℕ) (x : I) := if h : ∃ t, ladder (e t).val n = x then
    ladder (e (Nat.find h)).val (n + 1) else x
  refine ⟨p, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := he i
  have hfin : ∀ᶠ n in atTop, ∀ t : Fin (j + 1), (e t.val).val ≠ (e j).val →
      ladder (e t.val).val n ≠ ladder (e j).val n := by
    rw [Filter.eventually_all]
    intro t
    by_cases ht : (e t.val).val = (e j).val
    · exact .of_forall fun _ h => (h ht).elim
    · filter_upwards [ladder_separates ht] with n hn using fun _ => hn
  filter_upwards [hfin] with n hn
  let H : ∃ t, ladder (e t).val n = ladder (e j).val n := ⟨j, rfl⟩
  have hle : Nat.find H ≤ j := Nat.find_min' H rfl
  have same : (e (Nat.find H)).val = (e j).val := by
    by_contra h
    exact hn ⟨Nat.find H, by omega⟩ h (Nat.find_spec H)
  simp [p, H, same]

private def advance (p : I → I) : Row →ₗ[ℤ] Row :=
  Finsupp.linearCombination ℤ (fun i => Finsupp.single (p i) 1)
private theorem advance_single (p : I → I) (i : I) (z : ℤ) :
    advance p (Finsupp.single i z) = Finsupp.single (p i) z := by
  classical
  ext j
  by_cases h : p i = j <;> simp [advance, Finsupp.linearCombination_single, h]

private def deltaFun (p : ℕ → I → I) (f : V) : V
  | 0 => f 0
  | n + 1 => f (n + 1) - (2 : ℤ) • advance (p n) (f n)
private def delta (p : ℕ → I → I) : V →ₗ[ℤ] V := AddMonoidHom.toIntLinearMap
  { toFun := deltaFun p
    map_zero' := by funext n; cases n <;> simp [deltaFun]
    map_add' := by
      intro f g
      funext n
      cases n with
      | zero => rfl
      | succ n => simp [deltaFun, Pi.add_apply, smul_add]; abel }

private theorem delta_injective (p : ℕ → I → I) : Function.Injective (delta p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext n
  induction n with
  | zero => exact congrFun hf 0
  | succ n ih =>
    have h : f (n + 1) - (2 : ℤ) • advance (p n) (f n) = 0 := congrFun hf (n + 1)
    change f n = 0 at ih
    simpa [ih] using h

private def eventuallyZero : Submodule ℤ V where
  carrier := {f | ∀ᶠ n in atTop, f n = 0}
  zero_mem' := .of_forall fun _ => rfl
  add_mem' hf hg := by filter_upwards [hf, hg] with n hn hn' using by simp [hn, hn']
  smul_mem' z f hf := by filter_upwards [hf] with n hn using by simp [hn]

private theorem delta_point (p : ℕ → I → I) (i : I) (k : ℕ) :
    delta p (point i k) ∈ eventuallyZero := by
  apply eventually_atTop.mpr
  refine ⟨k + 2, ?_⟩
  rintro (_ | n) hn
  · omega
  · change point i k (n + 1) - (2 : ℤ) • advance (p n) (point i k n) = 0
    simp [point, show n + 1 ≠ k by omega, show n ≠ k by omega]

private theorem delta_tail {p : ℕ → I → I} {i : I}
    (hp : ∀ᶠ n in atTop, p n (ladder i n) = ladder i (n + 1)) (k : ℕ) :
    delta p (tail i k) ∈ eventuallyZero := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  apply eventually_atTop.mpr
  refine ⟨max N k + 1, ?_⟩
  rintro (_ | n) hn
  · omega
  · have hk : k ≤ n := by omega
    have he : n + 1 - k = n - k + 1 := by omega
    change tail i k (n + 1) - (2 : ℤ) • advance (p n) (tail i k n) = 0
    rw [sub_eq_zero]
    ext j
    classical
    by_cases hj : ladder i (n + 1) = j <;>
      simp [tail, hk, show k ≤ n + 1 by omega, he, pow_succ, advance_single, hN n (by omega),
        hj, mul_comm]

private def pack : eventuallyZero →ₗ[ℤ] (ℕ →₀ Row) where
  toFun f := Finsupp.ofSupportFinite f.val (by
    obtain ⟨N, hN⟩ := eventually_atTop.mp f.property
    exact (Finset.range N).finite_toSet.subset fun n hn => Finset.mem_range.mpr
      (lt_of_not_ge fun h => hn (hN n h)))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

-- A subgroup of an arbitrarily ranked integral lattice is free: at each possible last
-- coordinate take a vector attaining the generator of the ideal of leading coefficients.
private theorem free_of_ordered_lattice {M W J : Type} [AddCommGroup M] [AddCommGroup W]
    [LinearOrder J] [WellFoundedLT J] (b : Module.Basis J ℤ W)
    (f : M →ₗ[ℤ] W) (hf : Function.Injective f) : Module.Free ℤ M := by
  classical
  let c (i : J) := (b.coord i).comp f
  let low (i : J) : Submodule ℤ M :=
    { carrier := {x | ∀ j, i < j → c j x = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun hx hy j h => by rw [map_add, hx j h, hy j h, add_zero]
      smul_mem' := fun z x hx j h => by rw [map_smul, hx j h, smul_zero] }
  let D (i : J) := (low i).map (c i)
  let g (i : J) := Submodule.IsPrincipal.generator (D i)
  have exists_pivot (i : J) : ∃ v ∈ low i, c i v = g i :=
    Submodule.IsPrincipal.generator_mem (D i)
  choose v hlow hlead using exists_pivot
  let K := {i : J // g i ≠ 0}
  let w (i : K) := v i.val
  have leading {x : M} (hx : x ≠ 0) : ∃ i, c i x ≠ 0 ∧ x ∈ low i := by
    let u := b.repr (f x)
    have hu : u ≠ 0 := fun h => hx (hf (b.repr.injective (by simpa [u] using h)))
    have hne : u.support.Nonempty := Finsupp.support_nonempty_iff.mpr hu
    let i := u.support.max' hne
    have hi : i ∈ u.support := Finset.max'_mem _ hne
    have hi' : u i ≠ 0 := Finsupp.mem_support_iff.mp hi
    refine ⟨i, hi', ?_⟩
    intro j hj
    change u j = 0
    by_contra h
    exact hj.not_ge (Finset.le_max' _ j (Finsupp.mem_support_iff.mpr h))
  have hind : LinearIndependent ℤ w := by
    refine linearIndependent_iff'.mpr fun s z he j hj => ?_
    by_contra h
    let t := s.filter fun i => z i ≠ 0
    have ht : t.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, h⟩⟩
    let m := t.max' ht
    have hm : m ∈ t := Finset.max'_mem _ ht
    obtain ⟨hms, hmz⟩ := Finset.mem_filter.mp hm
    have eqn := congrArg (c m.val) he
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem m hms] at eqn
    · apply mul_ne_zero hmz m.property
      change c m.val (z m • v m.val) = 0 at eqn
      simpa only [map_smul, hlead, smul_eq_mul] using eqn
    · intro i his him
      by_cases hi : z i = 0
      · simp [hi]
      · have him' : i < m := lt_of_le_of_ne
          (Finset.le_max' _ i (Finset.mem_filter.mpr ⟨his, hi⟩)) him
        have hv : c m.val (v i.val) = 0 := hlow i.val m.val him'
        change c m.val (z i • v i.val) = 0
        rw [map_smul, hv, smul_zero]
  let L := Submodule.span ℤ (Set.range w)
  have spans (i : J) : ∀ x : M, c i x ≠ 0 → x ∈ low i → x ∈ L := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro x hxi hx
      have hD : c i x ∈ D i := ⟨x, hx, rfl⟩
      rw [← Submodule.IsPrincipal.span_singleton_generator (D i)] at hD
      obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hD
      change z * g i = c i x at hz
      have hgi : g i ≠ 0 := fun h => hxi (by simpa [h] using hz.symm)
      have hvi : v i ∈ L := Submodule.subset_span ⟨(⟨i, hgi⟩ : K), rfl⟩
      let y := x - z • v i
      have hy : y ∈ low i := (low i).sub_mem hx ((low i).smul_mem _ (hlow i))
      have hyi : c i y = 0 := by
        change c i (x - z • v i) = 0
        rw [map_sub, map_smul, hlead, smul_eq_mul, hz, sub_self]
      have hyL : y ∈ L := by
        by_cases hy0 : y = 0
        · exact hy0 ▸ L.zero_mem
        obtain ⟨k, hk, hk'⟩ := leading hy0
        have hki : k < i := by
          rcases lt_trichotomy k i with h | rfl | h
          · exact h
          · exact (hk hyi).elim
          · exact (hk (hy k h)).elim
        exact ih k hki y hk hk'
      simpa only [y, sub_add_cancel] using L.add_mem hyL (L.smul_mem z hvi)
  apply Module.Free.of_basis (Module.Basis.mk hind ?_)
  intro x _
  by_cases hx : x = 0
  · exact hx ▸ L.zero_mem
  obtain ⟨i, hxi, hx'⟩ := leading hx
  exact spans i x hxi hx'

private theorem free_of_lattice_embedding {M W : Type} [AddCommGroup M] [AddCommGroup W]
    [Module.Free ℤ W] (f : M →ₗ[ℤ] W) (hf : Function.Injective f) : Module.Free ℤ M := by
  let J₀ := Module.Free.ChooseBasisIndex ℤ W
  let J := (Cardinal.mk J₀).ord.ToType
  let e : J₀ ≃ J := Classical.choice (Cardinal.eq.mp (Cardinal.mk_ord_toType (#J₀)).symm)
  exact free_of_ordered_lattice ((Module.Free.chooseBasis ℤ W).reindex e) f hf

private theorem free_stage (a : I) : Module.Free ℤ (stage a) := by
  obtain ⟨p, hp⟩ := predictor a
  have hz : raw a ≤ eventuallyZero.comap (delta p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨t, i, n⟩, rfl⟩
    cases t
    · exact delta_point p i.val n
    · exact delta_tail (hp i) n
  let f := pack.comp (((delta p).comp (whole.subtype.comp (stage a).subtype)).codRestrict
    eventuallyZero (fun x => hz x.property))
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    apply delta_injective p
    exact funext fun n => DFunLike.congr_fun h n
  exact free_of_lattice_embedding f hf

private theorem countable_stage (a : I) : Countable (stage a) := by
  let : Countable (Iic a) := countable_initial a
  let L := Finsupp.linearCombination ℤ (generator (a := a))
  have hr : LinearMap.range L = raw a := Finsupp.range_linearCombination _
  have hs : Function.Surjective L.rangeRestrict := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have hc : Countable (LinearMap.range L) := hs.countable
  rw [hr] at hc
  let f (x : stage a) : raw a := ⟨x.val.val, x.property⟩
  exact (show Function.Injective f from fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : raw a => z.val) h))).countable

private theorem rank_stage (a : I) : Module.rank ℤ (stage a) = ℵ₀ := by
  classical
  let := free_stage a
  let := countable_stage a
  let b := Module.Free.chooseBasis ℤ (stage a)
  apply le_antisymm
  · rw [← b.mk_eq_rank'']
    exact Cardinal.mk_le_aleph0_iff.mpr b.injective.countable
  · let v (k : ℕ) : stage a := ⟨⟨point a k, a, point_mem le_rfl k⟩, point_mem le_rfl k⟩
    have hv : LinearIndependent ℤ v := by
      apply linearIndependent_iff'.mpr
      intro s c he k hk
      let evalK : stage a →ₗ[ℤ] ℤ :=
        { toFun := fun x => x.val.val k a
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have h := congrArg evalK he
      rw [map_sum, map_zero] at h
      have hev (m : ℕ) : evalK (v m) = if k = m then 1 else 0 := by
        change (point a m k) a = _
        by_cases hkm : k = m <;> simp [point, hkm]
      simp only [map_smul, hev] at h
      rw [Finset.sum_eq_single_of_mem k hk] at h
      · simpa using h
      · intro m _ hm
        simp [hm.symm]
    simpa using hv.cardinal_le_rank

private def dot (i : I) (k : ℕ) : A := ⟨point i k, i, point_mem le_rfl k⟩
private def ray (i : I) (k : ℕ) : A := ⟨tail i k, i, tail_mem le_rfl k⟩
private theorem ray_step (i : I) (k : ℕ) :
    ray i k = dot (ladder i k) k + (2 : ℤ) • ray i (k + 1) := Subtype.ext (tail_step i k)

private theorem ray_new {a i : I} (h : a < i) : ray i 0 ∉ stage a := by
  intro hm
  have hf := cut_fixed a (f := tail i 0) hm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ladder_eventually h)
  have hv := DFunLike.congr_fun (congrFun hf N) (ladder i N)
  exact (pow_ne_zero N (by decide : (2 : ℤ) ≠ 0)) (by
    simpa [cut, tail, cut_single, (hN N le_rfl).not_ge] using hv.symm)

private theorem dyadic_zero (v : ℕ → ℤ) (hv : ∀ n, v n = 2 * v (n + 1)) : v 0 = 0 := by
  have H (n : ℕ) : v 0 = 2 ^ n * v n := by
    induction n with
    | zero => simp
    | succ n ih => calc
        v 0 = 2 ^ n * v n := ih
        _ = 2 ^ (n + 1) * v (n + 1) := by rw [hv n, pow_succ, mul_assoc]
  by_contra h
  let k := (v 0).natAbs
  have hb := Int.natAbs_le_of_dvd_ne_zero (show (2 : ℤ) ^ k ∣ v 0 from ⟨v k, H k⟩) h
  exact Nat.not_le_of_lt Nat.lt_two_pow_self (by simpa [Int.natAbs_pow, k] using hb)

private theorem not_free : ¬ Module.Free ℤ A := by
  classical
  intro H
  let b := Module.Free.chooseBasis ℤ A
  let J := Module.Free.ChooseBasisIndex ℤ A
  choose birth hbirth using (fun j : J => covered (b j))
  have step (a : I) : ∃ t > a, ∀ (x : stage a) (j : (b.repr x.val).support), birth j.val < t := by
    let := countable_stage a
    obtain ⟨c, hc⟩ := bound_countable
      (fun q : (x : stage a) × ↥(b.repr x.val).support => birth q.2.val)
    obtain ⟨t, ht⟩ := exists_gt (max a c)
    exact ⟨t, (le_max_left _ _).trans_lt ht, fun x j => (hc ⟨x, j⟩).trans
      ((le_max_right _ _).trans_lt ht)⟩
  choose next hnext hsupp using step
  let s : ℕ → I := Nat.rec (Classical.arbitrary I) (fun _ a => next a)
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun n => hnext (s n)
  obtain ⟨l, hl⟩ := limit_of_sequence s hs
  have hpath : ∀ n, ladder l n < l := by
    have hh : ∃ v, Climbs l v := ⟨s, hl⟩
    simpa [ladder, hh] using hh.choose_spec.1
  let y := ray l 0
  have hbad : ∃ j ∈ (b.repr y).support, ¬ birth j < l := by
    by_contra! hall
    have hfit : ∀ᶠ n in atTop, ∀ j : (b.repr y).support, birth j.val < s n := by
      rw [Filter.eventually_all]
      exact fun j => hl.2 _ (hall _ j.property)
    obtain ⟨n, hn⟩ := hfit.exists
    apply ray_new (hl.1 n)
    change y ∈ stage (s n)
    rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (stage_mono (hn ⟨j, hj⟩).le (hbirth j))
  obtain ⟨j, hj, hout⟩ := hbad
  let φ := b.coord j
  have hz (k : ℕ) : φ (dot (ladder l k) k) = 0 := by
    obtain ⟨n, hn⟩ := (hl.2 _ (hpath k)).exists
    let x : stage (s n) := ⟨dot (ladder l k) k, point_mem hn.le k⟩
    change b.repr x.val j = 0
    by_contra hh
    have ht := hsupp (s n) x ⟨j, Finsupp.mem_support_iff.mpr hh⟩
    exact hout (ht.trans (hl.1 (n + 1)))
  apply Finsupp.mem_support_iff.mp hj
  exact dyadic_zero (fun n => φ (ray l n)) fun n => by
    have h := congrArg φ (ray_step l n)
    simpa [map_add, map_smul, hz, smul_eq_mul] using h

/--
Resolved false: the Kourovka Archive answers 2.4 "Not always", citing Griffith (1969), whose Theorem
2.2 constructs, for every ring that is not left perfect (for instance `ℤ`), an `ℵ₁`-separable module
that is the union of an `ω₁`-chain of countably generated submodules, each successor term a direct
summand, and is not a direct sum of countably generated modules, hence (for `ℤ`) not free. Source:
E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook,
21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.4 (Yu. A. Bogan;
question of S. Chase); resolution: P. A. Griffith, A note on a theorem of Hill, Pacific J. Math. 29
(1969), 279-284, Kourovka Archive, Problem 2.4: Not always (Griffith); Griffith's Theorem 2.2 and
its proof: for a ring that is not left perfect, such as ℤ, the union of a chain G_α, α < Ω, of
countably generated submodules of a product of copies of R with each G_{γ+1} a direct summand of the
union, which is not a direct sum of countably generated modules,
https://msp.org/pjm/1969/29-2/pjm-v29-n2-p06-p.pdf.
-/
public theorem unionOfPureFreeSummandsIsFree_refuted : ¬ unionOfPureFreeSummandsIsFree := by
  classical
  intro h
  let S (o : Ordinal.{0}) : AddSubgroup A :=
    if ho : o < (ℵ₁ : Cardinal.{0}).ord then (stage (idx o ho)).toAddSubgroup else ⊥
  have hS (o : Ordinal.{0}) (ho : o < (ℵ₁ : Cardinal.{0}).ord) :
      S o = (stage (idx o ho)).toAddSubgroup := dite_eq_left ho
  apply not_free (h A S ?_ ?_ ?_)
  · intro o ho
    have h' : o < (ℵ₁ : Cardinal.{0}).ord := by simpa using ho
    rw [hS o h']
    exact ⟨pure_stage _, free_stage _, rank_stage _⟩
  · intro o u hou hu
    have hu' : u < (ℵ₁ : Cardinal.{0}).ord := by simpa using hu
    have ho' := hou.trans hu'
    rw [hS o ho', hS u hu']
    exact summand_stage
      (Ordinal.ToType.mk.monotone (show (⟨o, ho'⟩ : Iio _) ≤ ⟨u, hu'⟩ from hou.le))
  · intro x
    obtain ⟨i, hi⟩ := covered x
    refine ⟨height i, by simpa using i.toOrd.property, ?_⟩
    rw [hS (height i) i.toOrd.property]
    have he : idx (height i) i.toOrd.property = i := Ordinal.ToType.mk.apply_symm_apply i
    rw [he]
    exact hi

end

end MathlibExt.GroupTheory.UnionOfPureFreeSummandsKourovka2Problem4Wanted
