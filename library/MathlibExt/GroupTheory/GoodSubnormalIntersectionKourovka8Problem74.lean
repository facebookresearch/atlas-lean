/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.IsSubnormal
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Good subnormal subgroups with an intersection that is not good

A subnormal subgroup of a group is *good* if it generates a subnormal subgroup together with every
subnormal subgroup. `goodSubnormalInterGood_refuted` states that the intersection of two good
subnormal subgroups need not be good. This answers Kourovka Problem 8.74 in the negative.

The group of the counterexample is a semidirect product `G = G₀ ⋊ ⟨t⟩` with `t` of order two. The
good subgroups are `G₀` and a subgroup `A = B ⟨t⟩` with `B ≤ G₀` centralised by `t`, and
`A ⊓ G₀ = B` is not good.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Problem 8.74 (J. G. Thompson) (not read; unverified). UnsolvedMath
record UM-00700522 (`KOU-8.74`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Subnormality is Mathlib's `Subgroup.IsSubnormal` (a finite chain of successively normal subgroups)
and `⟨H, J⟩ = H ⊔ J`. Groups are arbitrary (not necessarily finite) groups in `Type`; in finite
groups every subnormal subgroup is good (Wielandt's join theorem), so a counterexample is infinite.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GoodSubnormalIntersectionKourovka8Problem74Wanted

/-- A good subnormal subgroup of a group `G` is a subnormal subgroup `H` whose join `H ⊔ J` with
each subnormal subgroup `J` of `G` is again subnormal in `G`. Subnormality is Mathlib's
`Subgroup.IsSubnormal` (a finite chain of successively normal subgroups). -/
def IsGoodSubnormal {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  H.IsSubnormal ∧ ∀ J : Subgroup G, J.IsSubnormal → (H ⊔ J).IsSubnormal

/-- The proposition that in every group the good subnormal subgroups are closed under pairwise
intersection (the question of Kourovka Problem 8.74, J. G. Thompson). -/
def goodSubnormalInterGood : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G), IsGoodSubnormal H → IsGoodSubnormal K →
    IsGoodSubnormal (H ⊓ K)

open Subgroup Finsupp
open scoped commutatorElement

/-! ### Joins of subnormal subgroups -/

section Subnormal

variable {G : Type*} [Group G]

/-- The iterated commutators `M, [M, X], [[M, X], X], …`. -/
private def iterComm (M X : Subgroup G) : ℕ → Subgroup G
  | 0 => M
  | n + 1 => ⁅iterComm M X n, X⁆

private lemma iterComm_mono (M : Subgroup G) {X Y : Subgroup G} (h : X ≤ Y) (n : ℕ) :
    iterComm M X n ≤ iterComm M Y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact commutator_mono ih h

/-- A subnormal subgroup `X` contains `[M, X, …, X]` for some number of commutators. -/
private lemma exists_iterComm_le (M : Subgroup G) {X : Subgroup G} (hX : X.IsSubnormal) :
    ∃ n, iterComm M X n ≤ X := by
  induction hX with
  | top => exact ⟨0, le_top⟩
  | step X Y hXY _ hN ih =>
    obtain ⟨n, hn⟩ := ih
    rw [normal_subgroupOf_iff_le_normalizer hXY, le_normalizer_iff_commutator_le_right] at hN
    exact ⟨n + 1, (commutator_mono_left ((iterComm_mono M hXY n).trans hn)).trans hN⟩

private lemma le_normalizer_sup {A B C : Subgroup G} (hA : C ≤ normalizer (A : Set G))
    (hB : C ≤ normalizer (B : Set G)) : C ≤ normalizer ((A ⊔ B : Subgroup G) : Set G) :=
  fun c hc => mem_normalizer_iff_map_conj_eq.mpr <| by
    rw [Subgroup.map_sup, mem_normalizer_iff_map_conj_eq.mp (hA hc),
      mem_normalizer_iff_map_conj_eq.mp (hB hc)]

private lemma le_normalizer_commutator {A B C : Subgroup G} (hA : C ≤ normalizer (A : Set G))
    (hB : C ≤ normalizer (B : Set G)) : C ≤ normalizer ((⁅A, B⁆ : Subgroup G) : Set G) :=
  fun c hc => mem_normalizer_iff_map_conj_eq.mpr <| by
    rw [map_commutator, mem_normalizer_iff_map_conj_eq.mp (hA hc),
      mem_normalizer_iff_map_conj_eq.mp (hB hc)]

/-- The subgroup `A` normalises `B ⊔ ⁅A, B⁆`. -/
private lemma le_normalizer_sup_commutator (A B : Subgroup G) :
    A ≤ normalizer ((B ⊔ ⁅A, B⁆ : Subgroup G) : Set G) := by
  have key {a : G} (ha : a ∈ A) : (B ⊔ ⁅A, B⁆).map (MulAut.conj a : G →* G) ≤ B ⊔ ⁅A, B⁆ := by
    rw [Subgroup.map_sup,
      mem_normalizer_iff_map_conj_eq.mp (normalizer_commutator_ge_left A B ha)]
    refine sup_le ?_ le_sup_right
    rintro _ ⟨b, hb, rfl⟩
    change MulAut.conj a b ∈ _
    rw [conj_eq_commutatorElement_mul]
    exact mul_mem (mem_sup_right (commutator_mem_commutator ha hb)) (mem_sup_left hb)
  rw [le_normalizer_iff_commutator_le_right, commutator_le]
  intro a ha b hb
  rw [commutatorElement_def]
  exact mul_mem (key ha ⟨b, hb, rfl⟩) (inv_mem hb)

/-- The join of a normal and a subnormal subgroup is subnormal. -/
private lemma isSubnormal_sup_of_normal {N K : Subgroup G} (hN : N.Normal) (hK : K.IsSubnormal) :
    (N ⊔ K).IsSubnormal := by
  have := (hK.quotient (K := N)).comap (QuotientGroup.mk' N)
  rwa [comap_map_eq, QuotientGroup.ker_mk', sup_comm] at this

/-- If `[M, X, …, X] ≤ X` and the subnormal subgroup `Y` normalises `M` and `X`, then `X ⊔ Y` is
subnormal as soon as `X ⊔ M ⊔ Y` is. -/
private lemma isSubnormal_sup_of_iterComm {M X Y : Subgroup G} {n : ℕ} (hn : iterComm M X n ≤ X)
    (hY : Y.IsSubnormal) (hYM : Y ≤ normalizer (M : Set G)) (hYX : Y ≤ normalizer (X : Set G))
    (h : (X ⊔ M ⊔ Y).IsSubnormal) : (X ⊔ Y).IsSubnormal := by
  have hY' (i : ℕ) : Y ≤ normalizer (iterComm M X i : Set G) := by
    induction i with
    | zero => exact hYM
    | succ i ih => exact le_normalizer_commutator ih hYX
  have key (i : ℕ) : (X ⊔ iterComm M X i ⊔ Y).IsSubnormal := by
    induction i with
    | zero => exact h
    | succ i ih =>
      have hle : X ⊔ iterComm M X (i + 1) ≤ X ⊔ iterComm M X i :=
        sup_le le_sup_left ((commutator_le_sup _ X).trans (sup_comm _ X).le)
      have hle' := sup_le_sup_right hle Y
      refine IsSubnormal.trans hle' ?_ ih
      rw [subgroupOf_sup (le_sup_left.trans hle') (le_sup_right.trans hle')]
      exact isSubnormal_sup_of_normal (normal_subgroupOf_of_le_normalizer (sup_le
        (sup_le (le_sup_left.trans le_normalizer) (le_normalizer_sup_commutator _ X))
        (le_normalizer_sup hYX (hY' (i + 1))))) hY.subgroupOf
  simpa [sup_eq_left.mpr hn] using key n

/-- If `K` is subnormal and normalises the subnormal subgroup `H`, then `H ⊔ K` is subnormal. -/
private lemma isSubnormal_sup {H K : Subgroup G} (hH : H.IsSubnormal) (hK : K.IsSubnormal)
    (hKH : K ≤ normalizer (H : Set G)) : (H ⊔ K).IsSubnormal := by
  obtain ⟨n, hn⟩ := exists_iterComm_le ⊤ hH
  exact isSubnormal_sup_of_iterComm hn hK (by rw [normalizer_eq_top]; exact le_top) hKH (by simp)

end Subnormal

/-! ### A ring of commuting operators -/

section Ring

/-- The finitely supported sequences over `ZMod 2`. -/
private abbrev V := ℕ →₀ ZMod 2

/-- The vector space over `ZMod 2` with basis the finite subsets of `ℕ`. -/
private abbrev E := Finset ℕ →₀ ZMod 2

/-- The operator of `E` removing `i` from the basis sets that contain it and killing the others. -/
private noncomputable def del (i : ℕ) : Module.End (ZMod 2) E :=
  linearCombination (ZMod 2) fun S => if i ∈ S then single (S.erase i) 1 else 0

private lemma del_single (i : ℕ) (S : Finset ℕ) :
    del i (single S 1) = if i ∈ S then single (S.erase i) 1 else 0 := by
  simp [del]

private lemma del_comm (i j : ℕ) : del i * del j = del j * del i := by
  refine lhom_ext' fun S => LinearMap.ext_ring ?_
  change del i (del j (single S 1)) = del j (del i (single S 1))
  rw [del_single, del_single]
  by_cases hij : i = j
  · rw [hij]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [hi, hj, del_single, hij, Ne.symm hij, Finset.erase_right_comm]

private lemma del_sq (i : ℕ) : del i * del i = 0 := by
  refine lhom_ext' fun S => LinearMap.ext_ring ?_
  change del i (del i (single S 1)) = 0
  rw [del_single]
  by_cases hi : i ∈ S <;> simp [hi, del_single]

/-- The commutative ring generated by the operators `del i`. -/
private def R : Type := Subring.closure (Set.range del)

private noncomputable instance instCommRingR : CommRing R :=
  { (inferInstance : Ring (Subring.closure (Set.range del))) with
    mul_comm := (Subring.isMulCommutative_closure (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
      exact del_comm i j)).is_comm.comm }

private noncomputable instance instModuleRE : Module R E :=
  (inferInstance : Module (Subring.closure (Set.range del)) E)

private instance instNontrivialR : Nontrivial R :=
  (inferInstance : Nontrivial (Subring.closure (Set.range del)))

/-- The operator `del i` as an element of `R`. -/
private noncomputable def z (i : ℕ) : R := ⟨del i, Subring.subset_closure ⟨i, rfl⟩⟩

private lemma z_single (i : ℕ) (S : Finset ℕ) :
    z i • (single S 1 : E) = if i ∈ S then single (S.erase i) 1 else 0 := del_single i S

private lemma R_induction {q : R → Prop} (hz : ∀ i, q (z i)) (h0 : q 0) (h1 : q 1)
    (hadd : ∀ r s, q r → q s → q (r + s)) (hneg : ∀ r, q r → q (-r))
    (hmul : ∀ r s, q r → q s → q (r * s)) (r : R) : q r := by
  obtain ⟨r, hr⟩ := r
  induction hr using Subring.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hz i
  | zero => exact h0
  | one => exact h1
  | neg x hx h => exact hneg ⟨x, hx⟩ h
  | add x y hx hy h1 h2 => exact hadd ⟨x, hx⟩ ⟨y, hy⟩ h1 h2
  | mul x y hx hy h1 h2 => exact hmul ⟨x, hx⟩ ⟨y, hy⟩ h1 h2

private lemma two_eq_zero : (2 : R) = 0 := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  change (2 : Module.End (ZMod 2) E) w = 0
  rw [Module.End.ofNat_apply]
  exact (two_nsmul w).trans (ZModModule.add_self w)

private instance instCharPR : CharP R 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero two_eq_zero

private noncomputable instance instAlgebraR : Algebra (ZMod 2) R := ZMod.algebra R 2

/-- The ideal generated by the `z i` with `i ∈ F`. -/
private noncomputable def 𝔣 (F : Set ℕ) : Ideal R := Ideal.span (z '' F)

private lemma z_mem {i : ℕ} {F : Set ℕ} (h : i ∈ F) : z i ∈ 𝔣 F := Ideal.subset_span ⟨i, h, rfl⟩

private lemma 𝔣_mono {F F' : Set ℕ} (h : F ⊆ F') : 𝔣 F ≤ 𝔣 F' := Ideal.span_mono (Set.image_mono h)

private lemma mul_self_of_mem_𝔣 {F : Set ℕ} {r : R} (h : r ∈ 𝔣 F) : r * r = 0 := by
  have key : 𝔣 F ≤ RingHom.ker (frobenius R 2) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, _, rfl⟩
    exact (pow_two (z i)).trans (Subtype.ext (del_sq i))
  exact (pow_two r).symm.trans (key h)

private lemma 𝔣_nilpotent {F : Set ℕ} (hF : F.Finite) : ∃ n, 𝔣 F ^ n = ⊥ :=
  (Ideal.FG.isNilpotent_iff_le_nilradical (Submodule.fg_span (hF.image z))).mpr fun r hr =>
    mem_nilradical.mpr ⟨2, (pow_two r).trans (mul_self_of_mem_𝔣 hr)⟩

/-- Every unit of `R` is `1` modulo the ideal generated by all `z i`. -/
private lemma units_sub_one_mem (p : Rˣ) : (p : R) - 1 ∈ 𝔣 Set.univ := by
  have key (r : R) : Ideal.Quotient.mk (𝔣 Set.univ) r = 0 ∨
      Ideal.Quotient.mk (𝔣 Set.univ) r = 1 := by
    have h2 : (1 + 1 : R ⧸ 𝔣 Set.univ) = 0 := by
      rw [one_add_one_eq_two, ← map_ofNat (Ideal.Quotient.mk (𝔣 Set.univ)) 2, two_eq_zero, map_zero]
    induction r using R_induction with
    | hz i => exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr (z_mem (Set.mem_univ i)))
    | h0 => exact Or.inl (map_zero _)
    | h1 => exact Or.inr (map_one _)
    | hadd r s hr hs => rcases hr with h | h <;> rcases hs with h' | h' <;> simp [h, h', h2]
    | hneg r hr => rcases hr with h | h <;> simp [h, neg_eq_of_add_eq_zero_left h2]
    | hmul r s hr hs => rcases hr with h | h <;> rcases hs with h' | h' <;> simp [h, h']
  refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (((key p).resolve_left fun h => ?_).trans
    (map_one _).symm)
  have h0 := mul_self_of_mem_𝔣 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  exact (p * p).ne_zero h0

/-- The units of `R` are involutions. -/
private lemma units_mul_self (p : Rˣ) : p * p = 1 := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_one]
  linear_combination mul_self_of_mem_𝔣 (units_sub_one_mem p) + ((p : R) - 1) * two_eq_zero

/-- An element of the ideal of all `z i` lies in the ideal of finitely many of them. -/
private lemma exists_finite_mem {r : R} (h : r ∈ 𝔣 Set.univ) : ∃ F : Set ℕ, F.Finite ∧ r ∈ 𝔣 F := by
  classical
  obtain ⟨T, hT, hr⟩ := Submodule.mem_span_finite_of_mem_span h
  obtain ⟨F, -, rfl⟩ := Finset.subset_set_image_iff.mp hT
  exact ⟨F, F.finite_toSet, by rwa [Finset.coe_image] at hr⟩

private lemma eq_one_of_mem_support {α : Type*} {w : α →₀ ZMod 2} {i : α} (h : i ∈ w.support) :
    w i = 1 := Fin.eq_one_of_ne_zero _ (mem_support_iff.mp h)

private lemma linearCombination_eq_sum (c : ℕ → R) (y : V) :
    linearCombination (ZMod 2) c y = ∑ i ∈ y.support, c i := by
  rw [linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eq_one_of_mem_support hi, one_smul]

/-- The linear map with `e_i ↦ z i`. -/
private noncomputable def σ : V →ₗ[ZMod 2] R := linearCombination (ZMod 2) z

/-- The linear map with `e_i ↦ z i * z (i + 1)`. -/
private noncomputable def ι : V →ₗ[ZMod 2] R := linearCombination (ZMod 2) fun i => z i * z (i + 1)

private lemma ι_mem_𝔣 (x : V) {F : Set ℕ} (h : (x.support : Set ℕ) ⊆ F) : ι x ∈ 𝔣 F := by
  rw [ι, linearCombination_eq_sum]
  exact sum_mem fun i hi => Ideal.mul_mem_right _ _ (z_mem (h hi))

private lemma ι_mul_self (x : V) : ι x * ι x = 0 := mul_self_of_mem_𝔣 (ι_mem_𝔣 x subset_rfl)

private lemma σ_mul_self (x : V) : σ x * σ x = 0 := by
  refine mul_self_of_mem_𝔣 (F := Set.univ) ?_
  rw [σ, linearCombination_eq_sum]
  exact sum_mem fun i _ => z_mem (Set.mem_univ i)

/-- The span in `E` of the sets with fewer than `m` elements. -/
private noncomputable def Fil (m : ℕ) : Submodule (ZMod 2) E :=
  supported (ZMod 2) (ZMod 2) {S : Finset ℕ | S.card < m}

private lemma mem_Fil {m : ℕ} {w : E} : w ∈ Fil m ↔ ∀ S ∈ w.support, S.card < m :=
  mem_supported _ _

private lemma eq_zero_of_mem_Fil {w : E} (h : w ∈ Fil 0) : w = 0 :=
  support_eq_empty.mp (Finset.eq_empty_of_forall_notMem fun S hS => by
    simpa using mem_Fil.mp h S hS)

private lemma Fil_mono {m n : ℕ} (h : m ≤ n) : Fil m ≤ Fil n := fun _ hw =>
  mem_Fil.mpr fun S hS => (mem_Fil.mp hw S hS).trans_le h

private lemma exists_mem_Fil (w : E) : ∃ m, w ∈ Fil m :=
  ⟨w.support.sup Finset.card + 1, mem_Fil.mpr fun _ hS =>
    Nat.lt_succ_of_le (Finset.le_sup (f := Finset.card) hS)⟩

private lemma z_smul_mem {i m : ℕ} {w : E} (hw : w ∈ Fil (m + 1)) : z i • w ∈ Fil m := by
  have key : Fil (m + 1) ≤ (Fil m).comap (del i) := by
    rw [Fil, supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    change del i (single S 1) ∈ Fil m
    rw [del_single]
    split_ifs with h
    · exact single_mem_supported _ _
        ((Finset.card_erase_lt_of_mem h).trans_le (Nat.le_of_lt_succ hS))
    · exact zero_mem _
  exact key hw

private lemma smul_mem_Fil (r : R) {m : ℕ} : ∀ {w : E}, w ∈ Fil m → r • w ∈ Fil m := by
  induction r using R_induction with
  | hz i => exact fun hw => z_smul_mem (Fil_mono m.le_succ hw)
  | h0 => intro w _; rw [zero_smul]; exact zero_mem _
  | h1 => intro w hw; rwa [one_smul]
  | hadd r s hr hs => intro w hw; rw [add_smul]; exact add_mem (hr hw) (hs hw)
  | hneg r hr => intro w hw; rw [neg_smul]; exact neg_mem (hr hw)
  | hmul r s hr hs => intro w hw; rw [mul_smul]; exact hr (hs hw)

/-- The ideal of the elements of `R` that map `Fil (m + 2)` into `Fil m` for every `m`. -/
private def I₂ : Ideal R where
  carrier := {r | ∀ m, ∀ w ∈ Fil (m + 2), r • w ∈ Fil m}
  add_mem' hr hs m w hw := by rw [add_smul]; exact add_mem (hr m w hw) (hs m w hw)
  zero_mem' m w _ := by rw [zero_smul]; exact zero_mem _
  smul_mem' r s hs m w hw := by
    rw [smul_eq_mul, mul_smul]
    exact smul_mem_Fil r (hs m w hw)

private lemma ι_mem (x : V) : ι x ∈ I₂ := by
  rw [ι, linearCombination_eq_sum]
  refine sum_mem fun i _ m w hw => ?_
  rw [mul_smul]
  exact z_smul_mem (z_smul_mem hw)

private lemma σ_smul_mem (y : V) {m : ℕ} {w : E} (hw : w ∈ Fil (m + 1)) : σ y • w ∈ Fil m := by
  rw [σ, linearCombination_eq_sum, Finset.sum_smul]
  exact sum_mem fun i _ => z_smul_mem hw

private lemma σ_mul_σ_mem (x y : V) : σ x * σ y ∈ I₂ := fun m w hw => by
  rw [mul_smul]
  exact σ_smul_mem x (σ_smul_mem y hw)

/-- For `w ∈ Fil m` there is a finite set `F` such that every `y ≠ 0` vanishing on `F` satisfies
`σ y • w' = w` for some `w' ∈ Fil (m + 1)`. -/
private lemma exists_σ_smul_eq (w : E) {m : ℕ} (hw : w ∈ Fil m) : ∃ F : Finset ℕ, ∀ y : V, y ≠ 0 →
    (∀ i ∈ F, y i = 0) → ∃ w' ∈ Fil (m + 1), σ y • w' = w := by
  refine ⟨w.support.biUnion id, fun y hy hF => ?_⟩
  obtain ⟨j, hj⟩ := support_nonempty_iff.mpr hy
  have hyS {i : ℕ} (hi : i ∈ y.support) {S : Finset ℕ} (hS : S ∈ w.support) : i ∉ S := fun h =>
    mem_support_iff.mp hi (hF i (Finset.mem_biUnion.mpr ⟨S, hS, h⟩))
  refine ⟨∑ S ∈ w.support, single (insert j S) 1, sum_mem fun S hS => ?_, ?_⟩
  · exact single_mem_supported _ _ ((Finset.card_insert_le j S).trans_lt
      (Nat.succ_lt_succ (mem_Fil.mp hw S hS)))
  · rw [Finset.smul_sum]
    conv_rhs => rw [← Finsupp.sum_single w, Finsupp.sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [eq_one_of_mem_support hS, σ, linearCombination_eq_sum,
      Finset.sum_smul, Finset.sum_eq_single_of_mem j hj]
    · rw [z_single, ite_eq_left (Finset.mem_insert_self j S), Finset.erase_insert (hyS hj hS)]
    · intro i hi hij
      rw [z_single, ite_eq_right]
      simp [hij, hyS hi hS]

/-- The basis vectors of `V`. -/
private noncomputable def e (i : ℕ) : V := single i 1

private lemma ι_smul_range (n : ℕ) :
    ι (e n) • (single (Finset.range (n + 2)) 1 : E) = single (Finset.range n) 1 := by
  have h : ι (e n) = z n * z (n + 1) := by simp [ι, e]
  rw [h, mul_smul, z_single, ite_eq_left (by simp), Finset.range_add_one,
    Finset.erase_insert (by simp), z_single, ite_eq_left (by simp), Finset.range_add_one,
    Finset.erase_insert (by simp)]

/-- The products `∏ k < n, ι (e (4 * k + 2)) * ι (e (4 * k))`. -/
private noncomputable def altProd : ℕ → R
  | 0 => 1
  | n + 1 => altProd n * (ι (e (4 * n)) * ι (e (4 * n + 2)))

/-- The product `altProd n` does not vanish on `E`. -/
private lemma altProd_smul (n : ℕ) :
    altProd n • (single (Finset.range (4 * n)) 1 : E) = single ∅ 1 := by
  induction n with
  | zero => simp [altProd]
  | succ n ih =>
    rw [altProd, mul_smul, mul_smul, show 4 * (n + 1) = 4 * n + 2 + 2 by ring,
      ι_smul_range, ι_smul_range, ih]

end Ring

/-! ### The group -/

section Group

/-- The involutory scalar `1 + ι x * ι a`. -/
private noncomputable def β (x a : V) : Rˣ where
  val := 1 + ι x * ι a
  inv := 1 + ι x * ι a
  val_inv := by linear_combination ι a * ι a * ι_mul_self x + ι x * ι a * two_eq_zero
  inv_val := by linear_combination ι a * ι a * ι_mul_self x + ι x * ι a * two_eq_zero

private lemma β_val (x a : V) : (β x a : R) = 1 + ι x * ι a := rfl

private lemma β_zero_left (a : V) : β 0 a = 1 := Units.ext (by simp [β_val])

private lemma β_zero_right (x : V) : β x 0 = 1 := Units.ext (by simp [β_val])

/-- The action on `E × E` of `p` times the product of the matrices `(1, ι a; 0, 1)` and
`(1, 0; ι x, 1)`. -/
private noncomputable def act (a x : V) (p : Rˣ) (w : E × E) : E × E :=
  ((p : R) • (w.1 + ι a • (w.2 + ι x • w.1)), (p : R) • (w.2 + ι x • w.1))

private lemma act_one (w : E × E) : act 0 0 1 w = w := by simp [act]

private lemma act_zero (a x : V) (p : Rˣ) : act a x p 0 = 0 := by simp [act]

private lemma act_add (a x : V) (p : Rˣ) (w w' : E × E) :
    act a x p (w + w') = act a x p w + act a x p w' := by
  refine Prod.ext ?_ ?_ <;> simp only [act, Prod.fst_add, Prod.snd_add] <;> module

/-- The composition of two of these actions is again one of them. -/
private lemma act_act (a x a' x' : V) (p p' : Rˣ) (w : E × E) :
    act a x p (act a' x' p' w) = act (a + a') (x + x') (p * p' * β x a') w := by
  have hx := ι_mul_self x
  have ha' := ι_mul_self a'
  refine Prod.ext ?_ ?_ <;> simp only [act, map_add, Units.val_mul, β_val] <;> match_scalars
  · linear_combination (p : R) * p' * (-(ι x * ι a') * two_eq_zero -
      (ι a * ι a' + ι a' * ι a') * hx - ι x * ι x' * ha')
  · linear_combination -((p : R) * p' * ι x) * ha'
  · ring
  · linear_combination -((p : R) * p' * ι a') * hx

private lemma β_mul (x x' a a' : V) (p p' p'' : Rˣ) :
    p * p' * β x a * p'' * β (x + x') a' = p * (p' * p'' * β x' a') * β x (a + a') := by
  refine Units.ext ?_
  simp only [Units.val_mul, β_val, map_add]
  linear_combination (p : R) * p' * p'' * (ι a * ι a' * ι_mul_self x - ι x * ι x' * ι_mul_self a')

private lemma mul_sub_mem {p p' : Rˣ} {x y y' a : V} (h : (p : R) - 1 - σ y ∈ I₂)
    (h' : (p' : R) - 1 - σ y' ∈ I₂) : ((p * p' * β x a : Rˣ) : R) - 1 - σ (y + y') ∈ I₂ := by
  have : ((p * p' * β x a : Rˣ) : R) - 1 - σ (y + y') =
      p' * (1 + ι x * ι a) * (p - 1 - σ y) + (1 + σ y) * (1 + ι x * ι a) * (p' - 1 - σ y') +
        ((1 + σ y) * (1 + σ y') * ι x * ι a + σ y * σ y') := by
    simp only [Units.val_mul, β_val, map_add]
    ring
  rw [this]
  exact add_mem (add_mem (I₂.mul_mem_left _ h) (I₂.mul_mem_left _ h'))
    (add_mem (I₂.mul_mem_left _ (ι_mem a)) (σ_mul_σ_mem y y'))

private lemma mul_β_sub_mem {p : Rˣ} {x y a : V} (h : (p : R) - 1 - σ y ∈ I₂) :
    ((p * β x a : Rˣ) : R) - 1 - σ y ∈ I₂ := by
  have : ((p * β x a : Rˣ) : R) - 1 - σ y = (p - 1 - σ y) + p * ι x * ι a := by
    rw [Units.val_mul, β_val]; ring
  rw [this]
  exact add_mem h (I₂.mul_mem_left _ (ι_mem a))

/-- The subgroup of index two of the group `G` below. An element acts on two copies of `E × E`,
indexed by `Bool`: on the copy `i` by `act a (x i) (p i)` followed by the translation by `u i`. The
unit `p i` is `1 + σ (x !i)` up to an element of `I₂`. -/
@[ext]
private structure G₀ where
  u : Bool → E × E
  a : V
  x : Bool → V
  p : Bool → Rˣ
  mem : ∀ i, (p i : R) - 1 - σ (x !i) ∈ I₂

private noncomputable instance instMulG₀ : Mul G₀ where
  mul g h :=
    { u i := g.u i + act g.a (g.x i) (g.p i) (h.u i)
      a := g.a + h.a
      x i := g.x i + h.x i
      p i := g.p i * h.p i * β (g.x i) h.a
      mem i := mul_sub_mem (g.mem i) (h.mem i) }

private noncomputable instance instOneG₀ : One G₀ where
  one := ⟨0, 0, 0, 1, by simp⟩

private noncomputable instance instInvG₀ : Inv G₀ where
  inv g :=
    { u i := act g.a (g.x i) (g.p i * β (g.x i) g.a) (g.u i)
      a := g.a
      x := g.x
      p i := g.p i * β (g.x i) g.a
      mem i := mul_β_sub_mem (g.mem i) }

private lemma mul_u (g h : G₀) (i : Bool) :
    (g * h).u i = g.u i + act g.a (g.x i) (g.p i) (h.u i) := rfl
private lemma mul_a (g h : G₀) : (g * h).a = g.a + h.a := rfl
private lemma mul_x (g h : G₀) (i : Bool) : (g * h).x i = g.x i + h.x i := rfl
private lemma mul_p (g h : G₀) (i : Bool) :
    (g * h).p i = g.p i * h.p i * β (g.x i) h.a := rfl
private lemma one_u (i : Bool) : (1 : G₀).u i = 0 := rfl
private lemma one_a : (1 : G₀).a = 0 := rfl
private lemma one_x (i : Bool) : (1 : G₀).x i = 0 := rfl
private lemma one_p (i : Bool) : (1 : G₀).p i = 1 := rfl
private lemma inv_u (g : G₀) (i : Bool) :
    g⁻¹.u i = act g.a (g.x i) (g.p i * β (g.x i) g.a) (g.u i) := rfl
private lemma inv_a (g : G₀) : g⁻¹.a = g.a := rfl
private lemma inv_x (g : G₀) (i : Bool) : g⁻¹.x i = g.x i := rfl
private lemma inv_p (g : G₀) (i : Bool) : g⁻¹.p i = g.p i * β (g.x i) g.a := rfl

private noncomputable instance instGroupG₀ : Group G₀ :=
  Group.ofLeftAxioms
    (fun g h k => G₀.ext
      (funext fun i => by simp only [mul_u, mul_a, mul_x, mul_p, act_add, act_act, add_assoc])
      (add_assoc _ _ _) (funext fun i => add_assoc _ _ _) (funext fun i => β_mul _ _ _ _ _ _ _))
    (fun g => G₀.ext
      (funext fun i => by simp only [mul_u, one_u, one_a, one_x, one_p, act_one, zero_add])
      (zero_add _) (funext fun i => zero_add _)
      (funext fun i => by simp only [mul_p, one_x, one_p, β_zero_left, mul_one, one_mul]))
    (fun g => G₀.ext (funext fun i => ZModModule.add_self _) (ZModModule.add_self _)
      (funext fun i => ZModModule.add_self _)
      (funext fun i => (mul_assoc _ _ _).trans (units_mul_self _)))

/-- Exchanging the two copies of `E × E`. -/
private noncomputable def swap : G₀ ≃* G₀ where
  toFun g := ⟨fun i => g.u !i, g.a, fun i => g.x !i, fun i => g.p !i, fun i => g.mem !i⟩
  invFun g := ⟨fun i => g.u !i, g.a, fun i => g.x !i, fun i => g.p !i, fun i => g.mem !i⟩
  left_inv g := by ext <;> simp
  right_inv g := by ext <;> simp
  map_mul' _ _ := rfl

private lemma swap_swap (g : G₀) : swap (swap g) = g := swap.left_inv g

/-- The action of `{1, -1}` on `G₀` by `swap`. -/
private noncomputable def φ : ℤˣ →* MulAut G₀ where
  toFun c := if c = 1 then 1 else swap
  map_one' := ite_eq_left rfl
  map_mul' c d := by
    have h : (swap * swap : MulAut G₀) = 1 := MulEquiv.ext swap_swap
    rcases Int.units_eq_one_or c with rfl | rfl <;> rcases Int.units_eq_one_or d with rfl | rfl <;>
      simp [h]

/-- The group of the counterexample. -/
private abbrev G := G₀ ⋊[φ] ℤˣ

/-- The inclusion of `G₀` in `G`. -/
private noncomputable abbrev incl : G₀ →* G := SemidirectProduct.inl

/-- The involution of `G` acting on `G₀` by `swap`. -/
private noncomputable def t : G := SemidirectProduct.inr (-1)

private lemma t_mul_t : t * t = 1 := by rw [t, ← map_mul]; simp

private lemma t_conj (g : G₀) : t * incl g * t⁻¹ = incl (swap g) := by
  have h : φ (-1) = swap := by simp [φ]
  rw [t, ← map_inv, incl, ← SemidirectProduct.inl_aut, h]

private lemma eq_incl_or (g : G) : ∃ h : G₀, g = incl h ∨ g = incl h * t := by
  refine ⟨g.left, ?_⟩
  rcases Int.units_eq_one_or g.right with h | h
  · exact Or.inl (SemidirectProduct.ext (by simp) (by simp [h]))
  · exact Or.inr (SemidirectProduct.ext (by simp [t]) (by simp [t, h]))

private instance instNormalRangeIncl : (incl.range).Normal := by
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance

end Group

/-! ### Subgroups acting nilpotently on the translations -/

section Subgroups

/-- The elements with `a = 0` and `x = 0`. -/
private def L : Subgroup G₀ where
  carrier := {g | g.a = 0 ∧ ∀ i, g.x i = 0}
  one_mem' := ⟨rfl, fun _ => rfl⟩
  mul_mem' hg hh := ⟨by rw [mul_a, hg.1, hh.1, add_zero],
    fun i => by rw [mul_x, hg.2, hh.2, add_zero]⟩
  inv_mem' hg := hg

/-- The translations. -/
private def M : Subgroup G₀ where
  carrier := {g | g ∈ L ∧ ∀ i, g.p i = 1}
  one_mem' := ⟨one_mem L, fun _ => rfl⟩
  mul_mem' hg hh := ⟨mul_mem hg.1 hh.1,
    fun i => by rw [mul_p, hg.2, hh.2, hg.1.2, β_zero_left, mul_one, mul_one]⟩
  inv_mem' hg := ⟨inv_mem hg.1, fun i => by rw [inv_p, hg.2, hg.1.2, β_zero_left, mul_one]⟩

/-- The translation by `u`. -/
private noncomputable def tr (u : Bool → E × E) : G₀ := ⟨u, 0, 0, 1, by simp⟩

private lemma tr_mem (u : Bool → E × E) : tr u ∈ M := ⟨⟨rfl, fun _ => rfl⟩, fun _ => rfl⟩

private lemma eq_tr {m : G₀} (hm : m ∈ M) : m = tr m.u :=
  G₀.ext rfl hm.1.1 (funext hm.1.2) (funext hm.2)

private lemma tr_mul (u : Bool → E × E) (g : G₀) :
    tr u * g = ⟨u + g.u, g.a, g.x, g.p, g.mem⟩ :=
  G₀.ext (funext fun i => congrArg (u i + ·) (act_one _)) (zero_add _) (zero_add _)
    (funext fun i => by
      simp only [mul_p, tr, Pi.zero_apply, Pi.one_apply, β_zero_left, one_mul, mul_one])

private lemma tr_mul_tr (u v : Bool → E × E) : tr u * tr v = tr (u + v) := tr_mul u _

/-- The commutator of a translation with an element of `G₀` is a translation. -/
private lemma commutator_tr (u : Bool → E × E) (g : G₀) :
    ⁅tr u, g⁆ = tr fun i => u i - act g.a (g.x i) (g.p i) (u i) := by
  rw [commutatorElement_def, mul_assoc, ← mul_inv_rev, mul_inv_eq_iff_eq_mul, tr_mul, tr_mul]
  refine G₀.ext (funext fun i => ?_) (add_zero _).symm (funext fun i => (add_zero _).symm)
    (funext fun i => ?_)
  · change u i + g.u i = u i - act g.a (g.x i) (g.p i) (u i) +
      (g.u i + act g.a (g.x i) (g.p i) (u i))
    abel
  · change _ = g.p i * 1 * β (g.x i) 0
    rw [β_zero_right, mul_one, mul_one]

private lemma commutator_mem_L (g h : G₀) : ⁅g, h⁆ ∈ L := by
  have key (x y : V) : x + y + x + y = 0 := (add_assoc _ x y).trans (ZModModule.add_self _)
  rw [commutatorElement_def]
  exact ⟨key _ _, fun i => key _ _⟩

private lemma commutator_mem_M {g : G₀} (hg : g ∈ L) (h : G₀) : ⁅g, h⁆ ∈ M := by
  refine ⟨commutator_mem_L g h, fun i => ?_⟩
  simp only [commutatorElement_def, mul_p, mul_x, inv_a, inv_x, inv_p, hg.1, hg.2, β_zero_left,
    β_zero_right, mul_one, zero_add, add_zero]
  rw [mul_assoc, mul_assoc _ (β _ _), units_mul_self, mul_one, mul_assoc, units_mul_self]

/-- Every subgroup of `G₀` containing `M` is subnormal. -/
private lemma isSubnormal_of_M_le {X : Subgroup G₀} (hX : M ≤ X) : X.IsSubnormal := by
  have h : (X ⊔ L).Normal := .of_commutator_le _
    ((commutator_le.mpr fun g _ h _ => commutator_mem_L g h).trans le_sup_right)
  refine .step X (X ⊔ L) le_sup_left h.isSubnormal
    (normal_subgroupOf_of_le_normalizer (sup_le le_normalizer ?_))
  rw [le_normalizer_iff_commutator_le_right]
  exact (commutator_le.mpr fun g hg h _ => commutator_mem_M hg h).trans hX

private lemma isSubnormal_of_iterComm {X : Subgroup G₀} {n : ℕ} (hn : iterComm M X n ≤ X) :
    X.IsSubnormal := by
  simpa using isSubnormal_sup_of_iterComm (Y := ⊥) hn IsSubnormal.bot bot_le bot_le
    (isSubnormal_of_M_le (le_sup_right.trans le_sup_left))

/-- The reduction of the units of `R` modulo `𝔣 F`. -/
private noncomputable def red (F : Set ℕ) : Rˣ →* (R ⧸ 𝔣 F)ˣ :=
  Units.map (Ideal.Quotient.mk (𝔣 F) : R →* R ⧸ 𝔣 F)

private lemma red_eq_one {F : Set ℕ} {p : Rˣ} : red F p = 1 ↔ (p : R) - 1 ∈ 𝔣 F := by
  rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, Units.ext_iff]
  rfl

private lemma red_β {F : Set ℕ} {x : V} (hx : x ∈ supported (ZMod 2) (ZMod 2) F) (a : V) :
    red F (β x a) = 1 := by
  rw [red_eq_one, β_val, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (ι_mem_𝔣 x ((mem_supported _ _).mp hx))

/-- The elements whose `x` is supported in `F`. -/
private def P (F : Set ℕ) : Subgroup G₀ where
  carrier := {g | ∀ i, g.x i ∈ supported (ZMod 2) (ZMod 2) F}
  one_mem' _ := zero_mem _
  mul_mem' hg hh i := add_mem (hg i) (hh i)
  inv_mem' hg := hg

/-- The elements of `P F` whose `p` is `1` modulo `𝔣 F`. -/
private def N (F : Set ℕ) : Subgroup G₀ where
  carrier := {g | g ∈ P F ∧ ∀ i, red F (g.p i) = 1}
  one_mem' := ⟨one_mem _, fun _ => map_one _⟩
  mul_mem' hg hh := ⟨mul_mem hg.1 hh.1,
    fun i => by rw [mul_p, map_mul, map_mul, hg.2, hh.2, red_β (hg.1 i), mul_one, mul_one]⟩
  inv_mem' hg := ⟨inv_mem hg.1, fun i => by rw [inv_p, map_mul, hg.2, red_β (hg.1 i), mul_one]⟩

/-- The subgroup `N F` contains the commutators of the elements of `P F`. -/
private lemma commutator_mem_N {F : Set ℕ} {g h : G₀} (hg : g ∈ P F) (hh : h ∈ P F) :
    ⁅g, h⁆ ∈ N F := by
  rw [commutatorElement_def]
  refine ⟨mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh), fun i => ?_⟩
  have h1 := mul_mem hg hh i
  have h2 := mul_mem (mul_mem hg hh) (inv_mem hg) i
  rw [mul_p, mul_p, mul_p, inv_p, inv_p]
  simp only [map_mul, red_β (hg i), red_β (hh i), red_β h1, red_β h2, mul_one]
  rw [mul_assoc, ← map_mul, ← map_mul, units_mul_self, map_one]

/-- Every element of `G₀` lies in `N F` for some finite `F`. -/
private lemma exists_mem_N (g : G₀) : ∃ F : Set ℕ, F.Finite ∧ g ∈ N F := by
  choose F hF hpF using fun i => exists_finite_mem (units_sub_one_mem (g.p i))
  have hsub (i : Bool) := Set.subset_iUnion (fun i => ((g.x i).support : Set ℕ) ∪ F i) i
  exact ⟨⋃ i, ((g.x i).support ∪ F i),
    Set.finite_iUnion fun i => (Finset.finite_toSet _).union (hF i),
    fun i => (mem_supported _ _).mpr (Set.subset_union_left.trans (hsub i)),
    fun i => red_eq_one.mpr (𝔣_mono (Set.subset_union_right.trans (hsub i)) (hpF i))⟩

private lemma mul_self_of_mem_M {m : G₀} (hm : m ∈ M) : m * m = 1 := by
  rw [eq_tr hm, tr_mul_tr, ZModModule.add_self]; rfl

/-- The translations with first components in `J i` and second components in `J' i`. -/
private def trIn (J J' : Bool → Submodule R E) : Subgroup G₀ where
  carrier := {m | m ∈ M ∧ ∀ i, (m.u i).1 ∈ J i ∧ (m.u i).2 ∈ J' i}
  one_mem' := ⟨one_mem _, fun _ => ⟨zero_mem _, zero_mem _⟩⟩
  mul_mem' {m n} hm hn := by
    refine ⟨mul_mem hm.1 hn.1, ?_⟩
    rw [eq_tr hm.1, eq_tr hn.1, tr_mul_tr]
    exact fun i => ⟨add_mem (hm.2 i).1 (hn.2 i).1, add_mem (hm.2 i).2 (hn.2 i).2⟩
  inv_mem' {m} hm := by rwa [inv_eq_of_mul_eq_one_left (mul_self_of_mem_M hm.1)]

/-- For finite `F` the subgroup `N F` acts nilpotently on `M`. -/
private lemma iterComm_N {F : Set ℕ} (hF : F.Finite) : ∃ n, iterComm M (N F) n = ⊥ := by
  let J (k : ℕ) : Submodule R E := 𝔣 F ^ k • ⊤
  have hJ {k l : ℕ} (h : k ≤ l) : J l ≤ J k := Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  have hmul {k l : ℕ} {r : R} (hr : r ∈ 𝔣 F) {w : E} (hw : w ∈ J k) (h : l ≤ k + 1) :
      r • w ∈ J l := by
    refine hJ h ?_
    change _ ∈ 𝔣 F ^ (k + 1) • _
    rw [pow_succ', Submodule.mul_smul]
    exact Submodule.smul_mem_smul hr hw
  have key (n : ℕ) : iterComm M (N F) n ≤
      trIn (fun _ => J (n / 2)) (fun _ => J ((n + 1) / 2)) := by
    induction n with
    | zero => exact fun m hm => ⟨hm, fun i => by simp [J]⟩
    | succ n ih =>
      refine commutator_le.mpr fun m hm g hg => ?_
      obtain ⟨hm, hu⟩ := ih hm
      rw [eq_tr hm, commutator_tr]
      refine ⟨tr_mem _, fun i => ?_⟩
      have hp : -((g.p i : R) - 1) ∈ 𝔣 F := neg_mem (red_eq_one.mp (hg.2 i))
      have hx := ι_mem_𝔣 _ ((mem_supported _ _).mp (hg.1 i))
      constructor
      · have : (m.u i - act g.a (g.x i) (g.p i) (m.u i)).1 = -((g.p i : R) - 1) • (m.u i).1 -
            (g.p i : R) • ι g.a • ((m.u i).2 + ι (g.x i) • (m.u i).1) := by
          simp only [act, Prod.fst_sub]; module
        change (m.u i - act g.a (g.x i) (g.p i) (m.u i)).1 ∈ _
        rw [this]
        exact sub_mem (hmul hp (hu i).1 (by omega)) (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (add_mem (hu i).2 (hmul hx (hu i).1 (by omega)))))
      · have : (m.u i - act g.a (g.x i) (g.p i) (m.u i)).2 = -((g.p i : R) - 1) • (m.u i).2 -
            (g.p i : R) • ι (g.x i) • (m.u i).1 := by
          simp only [act, Prod.snd_sub]; module
        change (m.u i - act g.a (g.x i) (g.p i) (m.u i)).2 ∈ _
        rw [this]
        exact sub_mem (hmul hp (hu i).2 (by omega))
          (Submodule.smul_mem _ _ (hmul hx (hu i).1 (by omega)))
  obtain ⟨k, hk⟩ := 𝔣_nilpotent hF
  refine ⟨2 * k, le_bot_iff.mp fun m hm => ?_⟩
  obtain ⟨hm, hu⟩ := key _ hm
  have h0 {l : ℕ} (h : k ≤ l) : J l = ⊥ := le_bot_iff.mp ((hJ h).trans (by
    change 𝔣 F ^ k • _ ≤ _; rw [hk, Submodule.bot_smul]))
  simp only [h0 (show k ≤ 2 * k / 2 by omega), h0 (show k ≤ (2 * k + 1) / 2 by omega)] at hu
  rw [mem_bot, eq_tr hm]
  exact G₀.ext (funext fun i => Prod.ext (hu i).1 (hu i).2) rfl rfl rfl

end Subgroups

/-! ### Joins with `B` in `G₀` -/

section Good

/-- The translations of the copy `i` of `E × E`. -/
private noncomputable def T (i : Bool) : Subgroup G₀ where
  carrier := Set.range fun w => tr (Pi.single i w)
  one_mem' := ⟨0, congrArg tr (Pi.single_zero i)⟩
  mul_mem' := by
    rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    refine ⟨w + w', ?_⟩
    change tr (Pi.single i (w + w')) = tr (Pi.single i w) * tr (Pi.single i w')
    rw [tr_mul_tr, Pi.single_add]
  inv_mem' := by
    rintro _ ⟨w, rfl⟩
    rw [inv_eq_of_mul_eq_one_left (mul_self_of_mem_M (tr_mem _))]
    exact ⟨w, rfl⟩

private lemma tr_single_mem (i : Bool) (w : E × E) : tr (Pi.single i w) ∈ T i := ⟨w, rfl⟩

private lemma commutator_tr_single (i : Bool) (w : E × E) (g : G₀) :
    ⁅tr (Pi.single i w), g⁆ = tr (Pi.single i (w - act g.a (g.x i) (g.p i) w)) := by
  rw [commutator_tr]
  refine congrArg tr (funext fun j => ?_)
  by_cases h : j = i
  · subst h; simp
  · simp [h, act_zero]

/-- If the coordinate `x !i` takes infinitely many values on `J`, then `[T i, J] = T i`. -/
private lemma T_le_commutator {J : Subgroup G₀} {i : Bool}
    (hJ : ((fun g : G₀ => g.x !i) '' J).Infinite) : T i ≤ ⁅T i, J⁆ := by
  have key (m : ℕ) : ∀ w : E × E, w.1 ∈ Fil m → w.2 ∈ Fil m →
      tr (Pi.single i w) ∈ ⁅T i, J⁆ := by
    induction m with
    | zero =>
      intro w h1 h2
      rw [show w = 0 from Prod.ext (eq_zero_of_mem_Fil h1) (eq_zero_of_mem_Fil h2), Pi.single_zero]
      exact one_mem _
    | succ m ih =>
      intro w h1 h2
      obtain ⟨F₁, hF₁⟩ := exists_σ_smul_eq w.1 h1
      obtain ⟨F₂, hF₂⟩ := exists_σ_smul_eq w.2 h2
      obtain ⟨_, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, hne, heq⟩ :=
        hJ.exists_ne_map_eq_of_mapsTo (f := fun y => fun j : ↥(F₁ ∪ F₂) => y j)
          (Set.mapsTo_univ _ _) Set.finite_univ
      obtain ⟨g, hg, hy0, hy⟩ : ∃ g ∈ J, g.x (!i) ≠ 0 ∧ ∀ j ∈ F₁ ∪ F₂, g.x (!i) j = 0 := by
        refine ⟨g₁ * g₂⁻¹, mul_mem hg₁ (inv_mem hg₂), fun h => hne ?_, fun j hj => ?_⟩
        · rwa [mul_x, inv_x, ← ZModModule.sub_eq_add, sub_eq_zero] at h
        · rw [mul_x, inv_x, Finsupp.add_apply, ← ZModModule.sub_eq_add, sub_eq_zero]
          exact congrFun heq ⟨j, hj⟩
      obtain ⟨w₁, hw₁, e₁⟩ := hF₁ _ hy0 fun j hj => hy j (Finset.mem_union_left _ hj)
      obtain ⟨w₂, hw₂, e₂⟩ := hF₂ _ hy0 fun j hj => hy j (Finset.mem_union_right _ hj)
      have hc := commutator_mem_commutator (tr_single_mem i (w₁, w₂)) hg
      rw [commutator_tr_single] at hc
      set c := (w₁, w₂) - act g.a (g.x i) (g.p i) (w₁, w₂) with hcdef
      have h₁ : -(w + c).1 = ((g.p i : R) - 1 - σ (g.x !i)) • w₁ +
          (g.p i : R) • ι g.a • (w₂ + ι (g.x i) • w₁) := by
        simp only [hcdef, act, Prod.fst_sub, Prod.fst_add]
        rw [← e₁]; module
      have h₂ : -(w + c).2 = ((g.p i : R) - 1 - σ (g.x !i)) • w₂ +
          (g.p i : R) • ι (g.x i) • w₁ := by
        simp only [hcdef, act, Prod.snd_sub, Prod.snd_add]
        rw [← e₂]; module
      have hwc := ih (w + c)
        (neg_mem_iff.mp (h₁ ▸ add_mem (g.mem i m _ hw₁) (smul_mem_Fil _
          (ι_mem _ m _ (add_mem hw₂ (smul_mem_Fil _ hw₁))))))
        (neg_mem_iff.mp (h₂ ▸ add_mem (g.mem i m _ hw₂) (smul_mem_Fil _ (ι_mem _ m _ hw₁))))
      have := mul_mem hwc hc
      rwa [tr_mul_tr, ← Pi.single_add, add_assoc, ZModModule.add_self, add_zero] at this
  rintro _ ⟨w, rfl⟩
  obtain ⟨m₁, h₁⟩ := exists_mem_Fil w.1
  obtain ⟨m₂, h₂⟩ := exists_mem_Fil w.2
  exact key (max m₁ m₂) w (Fil_mono (le_max_left _ _) h₁) (Fil_mono (le_max_right _ _) h₂)

/-- If the coordinate `x !i` takes infinitely many values on the subnormal subgroup `J`, then `J`
contains `T i`. -/
private lemma T_le {J : Subgroup G₀} (hJ : J.IsSubnormal) {i : Bool}
    (h : ((fun g : G₀ => g.x !i) '' J).Infinite) : T i ≤ J := by
  obtain ⟨n, hn⟩ := exists_iterComm_le M hJ
  refine le_trans ?_ hn
  clear hn
  induction n with
  | zero => rintro _ ⟨w, rfl⟩; exact tr_mem _
  | succ n ih => exact (T_le_commutator h).trans (commutator_mono_left ih)

private lemma M_le {X : Subgroup G₀} (h : ∀ i, T i ≤ X) : M ≤ X := by
  intro m hm
  have : m = tr (Pi.single false (m.u false)) * tr (Pi.single true (m.u true)) := by
    rw [tr_mul_tr]
    refine (eq_tr hm).trans (congrArg tr (funext fun i => ?_))
    cases i <;> simp
  rw [this]
  exact mul_mem (h _ (tr_single_mem _ _)) (h _ (tr_single_mem _ _))

/-- The elements that act by `act a 0 1` on both copies of `E × E`, for some `a`. -/
private def B : Subgroup G₀ where
  carrier := {g | (∀ i, g.u i = 0) ∧ (∀ i, g.x i = 0) ∧ ∀ i, g.p i = 1}
  one_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  mul_mem' hg hh := ⟨fun i => by rw [mul_u, hg.1, hh.1, act_zero, add_zero],
    fun i => by rw [mul_x, hg.2.1, hh.2.1, add_zero],
    fun i => by rw [mul_p, hg.2.2, hh.2.2, hg.2.1, β_zero_left, mul_one, mul_one]⟩
  inv_mem' hg := ⟨fun i => by rw [inv_u, hg.1, act_zero], hg.2.1,
    fun i => by rw [inv_p, hg.2.2, hg.2.1, β_zero_left, mul_one]⟩

private lemma swap_B {b : G₀} (hb : b ∈ B) : swap b = b :=
  G₀.ext (funext fun i => (hb.1 _).trans (hb.1 i).symm) rfl
    (funext fun i => (hb.2.1 _).trans (hb.2.1 i).symm)
    (funext fun i => (hb.2.2 _).trans (hb.2.2 i).symm)

private lemma B_le_N (F : Set ℕ) : B ≤ N F := fun g hg =>
  ⟨fun i => by rw [hg.2.1]; exact zero_mem _, fun i => by rw [hg.2.2, map_one]⟩

private lemma map_swap_map_swap (J : Subgroup G₀) :
    (J.map (swap : G₀ →* G₀)).map (swap : G₀ →* G₀) = J := by
  rw [Subgroup.map_map]
  exact (congrArg J.map (MonoidHom.ext swap_swap)).trans J.map_id

/-- The subgroup generated by `B`, `J`, `k` and their images under `swap`. -/
private noncomputable def gen (J : Subgroup G₀) (k : G₀) : Subgroup G₀ :=
  B ⊔ (zpowers k ⊔ zpowers (swap k)) ⊔ (J ⊔ J.map (swap : G₀ →* G₀))

private lemma map_swap_gen (J : Subgroup G₀) (k : G₀) :
    (gen J k).map (swap : G₀ →* G₀) = gen J k := by
  have hB : B.map (swap : G₀ →* G₀) = B :=
    SetLike.ext' ((Set.image_congr fun b hb => swap_B hb).trans (Set.image_id _))
  rw [gen, Subgroup.map_sup, Subgroup.map_sup, Subgroup.map_sup, Subgroup.map_sup, hB,
    map_swap_map_swap, sup_comm (J.map _), MonoidHom.map_zpowers, MonoidHom.map_zpowers,
    sup_comm (zpowers ((swap : G₀ →* G₀) k))]
  congr 3
  exact congrArg zpowers (swap_swap k)

private lemma swap_tr_single {i j : Bool} (h : j ≠ i) (w : E × E) :
    swap (tr (Pi.single i w)) = tr (Pi.single j w) :=
  congrArg tr (funext fun k => by
    change (Pi.single i w : Bool → E × E) (!k) = (Pi.single j w : Bool → E × E) k
    cases i <;> cases j <;> cases k <;> simp_all)

/-- The subgroup `gen J k` is subnormal if `J` is. -/
private lemma isSubnormal_gen {J : Subgroup G₀} (hJ : J.IsSubnormal) (k : G₀) :
    (gen J k).IsSubnormal := by
  have hle : J ≤ gen J k := le_sup_left.trans le_sup_right
  by_cases h : ∃ i, ((fun g : G₀ => g.x !i) '' J).Infinite
  · obtain ⟨i, hi⟩ := h
    have h1 := (T_le hJ hi).trans hle
    refine isSubnormal_of_M_le (M_le fun j => ?_)
    by_cases hj : j = i
    · rwa [hj]
    · rw [← map_swap_gen]
      rintro _ ⟨w, rfl⟩
      exact ⟨_, h1 (tr_single_mem i w), swap_tr_single hj w⟩
  · simp only [not_exists, Set.not_infinite] at h
    obtain ⟨F₁, hF₁, hk⟩ := exists_mem_N k
    set F : Set ℕ := (⋃ i, ⋃ y ∈ (fun g : G₀ => g.x !i) '' J, (y.support : Set ℕ)) ∪ F₁
    have hF : F.Finite := (Set.finite_iUnion fun i =>
      (h i).biUnion fun y _ => Finset.finite_toSet _).union hF₁
    have hJP : J ≤ P F := fun g hg i => (mem_supported _ _).mpr <| by
      refine Set.subset_union_left.trans' ?_
      refine Set.subset_iUnion_of_subset (!i) (Set.subset_biUnion_of_mem (u := fun y : V =>
        (y.support : Set ℕ)) ⟨g, hg, ?_⟩)
      simp
    have hkN : k ∈ N F := ⟨fun i => supported_mono Set.subset_union_right (hk.1 i), fun i =>
      red_eq_one.mpr (𝔣_mono Set.subset_union_right (red_eq_one.mp (hk.2 i)))⟩
    have hswap {X : Subgroup G₀} (hX : ∀ g ∈ X, swap g ∈ X) : X.map (swap : G₀ →* G₀) ≤ X := by
      rintro _ ⟨g, hg, rfl⟩; exact hX g hg
    have hJP' : J.map (swap : G₀ →* G₀) ≤ P F :=
      (Subgroup.map_mono hJP).trans (hswap fun g hg i => hg !i)
    have hJ' : (J.map (swap : G₀ →* G₀)).IsSubnormal := hJ.map swap.surjective
    set X := gen J k ⊓ N F
    have hXs : X.IsSubnormal := by
      obtain ⟨n, hn⟩ := iterComm_N hF
      exact isSubnormal_of_iterComm (((iterComm_mono M inf_le_right n).trans hn.le).trans bot_le)
    have hnorm {Y Z : Subgroup G₀} (h1 : X ≤ Y) (h2 : Y ≤ gen J k ⊓ P F) (h3 : Z ≤ gen J k ⊓ P F) :
        Z ≤ normalizer (Y : Set G₀) := by
      rw [le_normalizer_iff_commutator_le_right, commutator_le]
      intro g hg y hy
      refine h1 ⟨?_, commutator_mem_N (h3 hg).2 (h2 hy).2⟩
      exact commutator_le_of_le (h3.trans inf_le_left) (h2.trans inf_le_left)
        (commutator_mem_commutator hg hy)
    have hXP : X ≤ gen J k ⊓ P F := inf_le_inf_left _ fun g hg => hg.1
    have hJle : J ≤ gen J k ⊓ P F := le_inf hle hJP
    have hJle' : J.map (swap : G₀ →* G₀) ≤ gen J k ⊓ P F :=
      le_inf (le_sup_right.trans le_sup_right) hJP'
    have key := isSubnormal_sup (isSubnormal_sup hXs hJ (hnorm le_rfl hXP hJle)) hJ'
      (hnorm le_sup_left (sup_le hXP hJle) hJle')
    convert key using 1
    refine le_antisymm (sup_le (sup_le ?_ (sup_le ?_ ?_)) ?_)
      (sup_le (sup_le inf_le_left hle) (hJle'.trans inf_le_left))
    · exact (le_inf (le_sup_left.trans le_sup_left) (B_le_N F)).trans
        (le_sup_left.trans le_sup_left)
    · refine (le_inf ?_ ?_).trans (le_sup_left.trans le_sup_left)
      · exact le_sup_left.trans (le_sup_right.trans le_sup_left)
      · exact zpowers_le.mpr hkN
    · refine (le_inf ?_ ?_).trans (le_sup_left.trans le_sup_left)
      · exact le_sup_right.trans (le_sup_right.trans le_sup_left)
      · exact zpowers_le.mpr ⟨fun i => hkN.1 !i, fun i => hkN.2 !i⟩
    · exact sup_le (le_sup_right.trans le_sup_left) le_sup_right

end Good

/-! ### The counterexample -/

section Counterexample

private lemma isSubnormal_map_incl {X : Subgroup G₀} (hX : X.IsSubnormal) :
    (X.map incl).IsSubnormal := by
  induction hX with
  | top => rw [← MonoidHom.range_eq_map]; exact Normal.isSubnormal inferInstance
  | step X Y hXY _ hN ih =>
    refine .step _ _ (Subgroup.map_mono hXY) ih (normal_subgroupOf_of_le_normalizer ?_)
    rw [normal_subgroupOf_iff_le_normalizer hXY] at hN
    exact (Subgroup.map_mono hN).trans (le_normalizer_map _)

private lemma mem_zpowers_t {g : G} (hg : g ∈ zpowers t) : g = 1 ∨ g = t := by
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hg
  have h2 : t ^ (2 : ℤ) = 1 := by rw [zpow_two, t_mul_t]
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' n
  · left; rw [zpow_mul, h2, one_zpow]
  · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

private lemma zpowers_t_le_normalizer {X : Subgroup G₀} (hX : X.map (swap : G₀ →* G₀) = X) :
    zpowers t ≤ normalizer (X.map incl : Set G) := by
  have h : (MulAut.conj t : G →* G).comp incl = incl.comp (swap : G₀ →* G₀) :=
    MonoidHom.ext t_conj
  rw [zpowers_le, mem_normalizer_iff_map_conj_eq, Subgroup.map_map, h, ← Subgroup.map_map, hX]

private lemma commutator_t (g : G₀) : ⁅incl g, t⁆ = incl (g * (swap g)⁻¹) := by
  rw [map_mul, map_inv, ← t_conj, commutatorElement_def]; group

/-- If `W / W'` has exponent two, then `[[W, t], t] ≤ W'`. -/
private lemma commutator_commutator_t_le {W W' : Subgroup G₀} (hW' : W'.Normal)
    (hs : ∀ g ∈ W, swap g ∈ W) (h : ∀ g ∈ W, g * g ∈ W') :
    ⁅⁅W.map incl, zpowers t⁆, zpowers t⁆ ≤ W'.map incl := by
  let C : Subgroup G₀ :=
    { carrier := {g | g * (swap g)⁻¹ ∈ W'}
      one_mem' := by simp
      mul_mem' := fun {g h} hg hh => by
        have : g * h * (swap (g * h))⁻¹ =
            g * (h * (swap h)⁻¹) * g⁻¹ * (g * (swap g)⁻¹) := by rw [map_mul]; group
        change _ ∈ W'
        rw [this]
        exact mul_mem (hW'.conj_mem _ hh g) hg
      inv_mem' := fun {g} hg => by
        have : g⁻¹ * (swap g⁻¹)⁻¹ = g⁻¹ * (g * (swap g)⁻¹)⁻¹ * g⁻¹⁻¹ := by rw [map_inv]; group
        change _ ∈ W'
        rw [this]
        exact hW'.conj_mem _ (inv_mem hg) g⁻¹ }
  have h1 : ⁅W.map incl, zpowers t⁆ ≤ C.map incl := by
    refine commutator_le.mpr ?_
    rintro _ ⟨g, hg, rfl⟩ k hk
    rcases mem_zpowers_t hk with rfl | rfl
    · rw [commutatorElement_one_right]; exact one_mem _
    · refine ⟨_, ?_, (commutator_t g).symm⟩
      have : g * (swap g)⁻¹ * (swap (g * (swap g)⁻¹))⁻¹ = g * (swap g)⁻¹ * (g * (swap g)⁻¹) := by
        rw [map_mul, map_inv, swap_swap]; group
      change _ ∈ W'
      rw [this]
      exact h _ (mul_mem hg (inv_mem (hs g hg)))
  refine (commutator_mono_left h1).trans (commutator_le.mpr ?_)
  rintro _ ⟨g, hg, rfl⟩ k hk
  rcases mem_zpowers_t hk with rfl | rfl
  · rw [commutatorElement_one_right]; exact one_mem _
  · exact ⟨_, hg, (commutator_t g).symm⟩

/-- The subgroup generated by `t` is subnormal. -/
private lemma isSubnormal_zpowers_t : (zpowers t).IsSubnormal := by
  have hL : L.Normal := .of_commutator_le _ (commutator_le.mpr fun g _ h _ => commutator_mem_L g h)
  have hM : M.Normal := commutator_top_right_le_iff.mp
    (commutator_le.mpr fun g hg h _ => commutator_mem_M hg.1 h)
  have h1 : iterComm ⊤ (zpowers t) 1 ≤ (⊤ : Subgroup G₀).map incl := by
    rw [← MonoidHom.range_eq_map, SemidirectProduct.range_inl_eq_ker_rightHom]
    refine commutator_le.mpr fun g _ h _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have h2 : iterComm ⊤ (zpowers t) 3 ≤ L.map incl :=
    (commutator_mono_left (commutator_mono_left h1)).trans
      (commutator_commutator_t_le hL (fun _ _ => mem_top _)
        fun g _ => ⟨ZModModule.add_self _, fun i => ZModModule.add_self _⟩)
  have h3 : iterComm ⊤ (zpowers t) 5 ≤ M.map incl :=
    (commutator_mono_left (commutator_mono_left h2)).trans
      (commutator_commutator_t_le hM (fun g hg => ⟨hg.1, fun i => hg.2 !i⟩) fun g hg =>
        ⟨mul_mem hg hg, fun i => by rw [mul_p, hg.2, β_zero_left, mul_one, units_mul_self]⟩)
  have h4 : iterComm ⊤ (zpowers t) 7 ≤ (⊥ : Subgroup G₀).map incl :=
    (commutator_mono_left (commutator_mono_left h3)).trans
      (commutator_commutator_t_le inferInstance (fun g hg => ⟨⟨hg.1.1, fun i => hg.1.2 !i⟩,
        fun i => hg.2 !i⟩) fun g hg => mem_bot.mpr (mul_self_of_mem_M hg))
  simpa using isSubnormal_sup_of_iterComm (Y := ⊥) (h4.trans ((Subgroup.map_bot _).le.trans bot_le))
    IsSubnormal.bot bot_le bot_le (by simp)

private lemma φ_B (c : ℤˣ) {b : G₀} (hb : b ∈ B) : φ c b = b := by
  rcases Int.units_eq_one_or c with rfl | rfl
  · simp
  · simpa [φ] using swap_B hb

/-- The subgroup `B ⟨t⟩`. -/
private def A : Subgroup G where
  carrier := {g | g.left ∈ B}
  one_mem' := one_mem B
  mul_mem' {g h} hg hh := by
    change g.left * φ g.right h.left ∈ B
    rw [φ_B _ hh]
    exact mul_mem hg hh
  inv_mem' {g} hg := by
    change φ g.right⁻¹ g.left⁻¹ ∈ B
    rw [φ_B _ (inv_mem hg)]
    exact inv_mem hg

/-- The subgroup `A` generates a subnormal subgroup with every subnormal subgroup. -/
private lemma isSubnormal_A_sup {J : Subgroup G} (hJ : J.IsSubnormal) :
    (A ⊔ J).IsSubnormal := by
  have htA : t ∈ A ⊔ J := mem_sup_left (one_mem B)
  obtain ⟨k, hk, hJk⟩ : ∃ k : G₀, incl k ∈ A ⊔ J ∧
      ∀ g ∈ J, ∃ h : G₀, incl h ∈ J ∧ (g = incl h ∨ g = incl h * incl k * t) := by
    by_cases h : ∃ k, incl k * t ∈ J
    · obtain ⟨k, hk⟩ := h
      refine ⟨k, ?_, fun g hg => ?_⟩
      · rw [← mul_inv_cancel_right (incl k) t]
        exact mul_mem (mem_sup_right hk) (inv_mem htA)
      · obtain ⟨h, rfl | rfl⟩ := eq_incl_or g
        · exact ⟨h, hg, Or.inl rfl⟩
        · refine ⟨h * k⁻¹, ?_, Or.inr (by rw [map_mul, map_inv, inv_mul_cancel_right])⟩
          have : incl (h * k⁻¹) = incl h * t * (incl k * t)⁻¹ := by rw [map_mul, map_inv]; group
          exact this ▸ mul_mem hg (inv_mem hk)
    · refine ⟨1, one_mem _, fun g hg => ?_⟩
      obtain ⟨h', rfl | rfl⟩ := eq_incl_or g
      · exact ⟨h', hg, Or.inl rfl⟩
      · exact absurd ⟨h', hg⟩ h
  have key : A ⊔ J = (gen (J.comap incl) k).map incl ⊔ zpowers t := by
    refine le_antisymm (sup_le (fun g hg => ?_) fun g hg => ?_)
      (sup_le ?_ (zpowers_le.mpr htA))
    · obtain ⟨h, rfl | rfl⟩ := eq_incl_or g
      · exact mem_sup_left ⟨h, mem_sup_left (mem_sup_left hg), rfl⟩
      · have hh : h ∈ B := by
          have : (incl h * t).left ∈ B := hg
          simpa [t] using this
        exact mul_mem (mem_sup_left ⟨h, mem_sup_left (mem_sup_left hh), rfl⟩)
          (mem_sup_right (mem_zpowers t))
    · obtain ⟨h, hh, rfl | rfl⟩ := hJk g hg
      · exact mem_sup_left ⟨h, mem_sup_right (mem_sup_left hh), rfl⟩
      · refine mul_mem (mem_sup_left ?_) (mem_sup_right (mem_zpowers t))
        rw [← map_mul]
        exact ⟨_, mul_mem (mem_sup_right (mem_sup_left hh))
          (mem_sup_left (mem_sup_right (mem_sup_left (mem_zpowers k)))), rfl⟩
    · have hs {X : Subgroup G₀} (hX : X.map incl ≤ A ⊔ J) :
          (X.map (swap : G₀ →* G₀)).map incl ≤ A ⊔ J := by
        rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        change incl (swap g) ∈ _
        rw [← t_conj]
        exact mul_mem (mul_mem htA (hX ⟨g, hg, rfl⟩)) (inv_mem htA)
      have hk' : (zpowers k).map incl ≤ A ⊔ J := by
        rw [MonoidHom.map_zpowers]; exact zpowers_le.mpr hk
      have hk'' := hs hk'
      have hJ' : (J.comap incl).map incl ≤ A ⊔ J := (map_comap_le _ _).trans le_sup_right
      rw [MonoidHom.map_zpowers] at hk''
      rw [gen, Subgroup.map_sup, Subgroup.map_sup, Subgroup.map_sup, Subgroup.map_sup]
      refine sup_le (sup_le ?_ (sup_le hk' hk'')) (sup_le hJ' (hs hJ'))
      rintro _ ⟨b, hb, rfl⟩
      exact mem_sup_left hb
  rw [key]
  exact isSubnormal_sup (isSubnormal_map_incl (isSubnormal_gen (hJ.comap incl) k))
    isSubnormal_zpowers_t (zpowers_t_le_normalizer (map_swap_gen _ _))

/-- The elements with `u false = 0`, `a = 0`, `x true = 0` and `p false = 1`. -/
private def K : Subgroup G₀ where
  carrier := {g | g.u false = 0 ∧ g.a = 0 ∧ g.x true = 0 ∧ g.p false = 1}
  one_mem' := ⟨rfl, rfl, rfl, rfl⟩
  mul_mem' := by
    rintro g h ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    exact ⟨by rw [mul_u, h1, k1, act_zero, add_zero], by rw [mul_a, h2, k2, add_zero],
      by rw [mul_x, h3, k3, add_zero], by rw [mul_p, h4, k4, k2, β_zero_right, mul_one, mul_one]⟩
  inv_mem' := by
    rintro g ⟨h1, h2, h3, h4⟩
    exact ⟨by rw [inv_u, h1, act_zero], h2, h3, by rw [inv_p, h4, h2, β_zero_right, mul_one]⟩

/-- The subgroup `K` is subnormal. -/
private lemma isSubnormal_K : K.IsSubnormal := by
  refine isSubnormal_of_iterComm (n := 2) ?_
  have h1 : iterComm M K 1 ≤ trIn (fun i => if i then ⊤ else ⊥) fun _ => ⊤ := by
    refine commutator_le.mpr fun m hm k hk => ?_
    rw [eq_tr hm, commutator_tr]
    refine ⟨tr_mem _, fun i => ⟨?_, trivial⟩⟩
    cases i
    · change (m.u false - act k.a (k.x false) (k.p false) (m.u false)).1 ∈ (⊥ : Submodule R E)
      simp [act, hk.2.1, hk.2.2.2]
    · trivial
  refine (commutator_mono_left h1).trans (commutator_le.mpr fun m hm k hk => ?_)
  have h0 : (m.u false).1 = 0 := (hm.2 false).1
  rw [eq_tr hm.1, commutator_tr]
  refine ⟨?_, rfl, rfl, rfl⟩
  change m.u false - act k.a (k.x false) (k.p false) (m.u false) = 0
  rw [hk.2.1, hk.2.2.2]
  exact Prod.ext (by simp [act, h0]) (by simp [act, h0])

/-- The element acting by `act a 0 1` on both copies of `E × E`. -/
private noncomputable def bElt (a : V) : G₀ := ⟨0, a, 0, 1, by simp⟩

/-- An element of `K` acting by `act 0 x 1` on the first copy of `E × E`. -/
private noncomputable def kElt (x : V) : G₀ where
  u := 0
  a := 0
  x i := if i then 0 else x
  p i := if i then ⟨1 + σ x, 1 + σ x, by linear_combination σ_mul_self x + σ x * two_eq_zero,
    by linear_combination σ_mul_self x + σ x * two_eq_zero⟩ else 1
  mem i := by cases i <;> simp

/-- The subgroups `B` and `K` generate a subgroup that is not subnormal. -/
private lemma not_isSubnormal_B_sup_K : ¬ (B ⊔ K).IsSubnormal := by
  intro h
  obtain ⟨n, hn⟩ := exists_iterComm_le M h
  have hn' (k : ℕ) : iterComm M (B ⊔ K) (n + k) ≤ B ⊔ K := by
    induction k with
    | zero => exact hn
    | succ k ih => exact commutator_le_of_le ih le_rfl
  have key (w : E) (k : ℕ) : ∃ u, u false = (altProd k • w, 0) ∧
      tr u ∈ iterComm M (B ⊔ K) (2 * k) := by
    induction k with
    | zero => exact ⟨fun _ => (w, 0), by simp [altProd], tr_mem _⟩
    | succ k ih =>
      obtain ⟨u, hu, hmem⟩ := ih
      have hk : kElt (e (4 * k + 2)) ∈ B ⊔ K := mem_sup_right ⟨rfl, rfl, rfl, rfl⟩
      have hb : bElt (e (4 * k)) ∈ B ⊔ K := mem_sup_left ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      have := commutator_mem_commutator (commutator_mem_commutator hmem hk) hb
      rw [commutator_tr, commutator_tr] at this
      refine ⟨_, ?_, this⟩
      rw [hu, altProd]
      refine Prod.ext ?_ ?_ <;> simp [act, kElt, bElt]
      module
  obtain ⟨u, hu, hmem⟩ := key (single (Finset.range (4 * n)) 1) n
  let S : Subgroup G₀ :=
    { carrier := {g | g.u false = 0}
      one_mem' := rfl
      mul_mem' := fun {g h} hg hh => by
        change g.u false + act g.a (g.x false) (g.p false) (h.u false) = 0
        rw [show g.u false = 0 from hg, show h.u false = 0 from hh, act_zero, add_zero]
      inv_mem' := fun {g} hg => by
        change act g.a (g.x false) _ (g.u false) = 0
        rw [show g.u false = 0 from hg, act_zero] }
  have hS : B ⊔ K ≤ S := sup_le (fun g hg => hg.1 false) fun g hg => hg.1
  have h0 : u false = 0 := hS (hn' n (two_mul n ▸ hmem))
  rw [hu, altProd_smul] at h0
  simpa using congrArg Prod.fst h0

/-- Good subnormal subgroups need not be closed under intersection: there are a group `G`, good
subnormal subgroups `H` and `K` of `G` and a subnormal subgroup `J` of `G` such that the join of
`H ∩ K` and `J` is not subnormal in `G`. So Kourovka Problem 8.74 has a negative answer.
Muliarchyk (Theorem 1) gives such a `G` that is a countable locally finite `2`-group of derived
length at most `3`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Problem 8.74 (J. G. Thompson) (not read; unverified); resolution:
K. Muliarchyk, Intersections of good subnormal subgroups: a counterexample to Kourovka Notebook
Problem 8.74, preprint (14 September 2026), Theorem 1. -/
theorem goodSubnormalInterGood_refuted : ¬ goodSubnormalInterGood := by
  intro h
  have hA : IsGoodSubnormal A :=
    ⟨by simpa using isSubnormal_A_sup IsSubnormal.bot, fun J hJ => isSubnormal_A_sup hJ⟩
  have hG : IsGoodSubnormal incl.range :=
    ⟨Normal.isSubnormal inferInstance, fun J hJ => isSubnormal_sup_of_normal inferInstance hJ⟩
  have := (h G A incl.range hA hG).2 _ (isSubnormal_map_incl isSubnormal_K)
  refine not_isSubnormal_B_sup_K ?_
  have hB : A ⊓ incl.range = B.map incl := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨hg, g, rfl⟩
      exact ⟨g, hg, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨hg, g, rfl⟩
  rw [hB, ← Subgroup.map_sup] at this
  simpa [comap_map_eq_self_of_injective SemidirectProduct.inl_injective] using this.comap incl

end Counterexample

end MathlibExt.GroupTheory.GoodSubnormalIntersectionKourovka8Problem74Wanted
