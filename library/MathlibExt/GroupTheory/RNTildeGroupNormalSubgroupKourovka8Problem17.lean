/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import MathlibExt.GroupTheory.NZeroGroupNTildeGroupKourovka1Problem38
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Normal subgroups of R̃N-groups (Kourovka Notebook Problem 8.17)

A group all of whose quotients have a normal system with abelian factors can have a normal subgroup
with a quotient that has no such system.

Source: Kourovka Notebook, 21st issue, Archive of Solved Problems, Problem 8.17 (not read;
unverified). UnsolvedMath record UM-00700469 (`KOU-8.17`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Groups with such a system are the `RN`-groups of Kurosh and Chernikov, and `IsNormalSystem` comes
from `MathlibExt/GroupTheory/NZeroGroupNTildeGroupKourovka1Problem38.lean`. The letter `S` replaces
`R` in the English translation of Kurosh, The Theory of Groups, vol. II, §56 (normal systems) and
§58 (solvable ones) (not read; unverified), and in the title of the paper of Wilson cited below.

The counterexample in this file is derived here. Let `R` be the ring of real rational functions in
`x` without poles at rational numbers, and `Γ` the kernel of `SL(2, R) → SL(2, R / xR)`. The group
`Γ ⋊ ℚˣ`, in which `c` acts on `Γ` by `x ↦ c x`, is an `R̃N`-group, and its normal subgroup `Γ` is
not.
-/

namespace MathlibExt.GroupTheory.RNTildeGroupNormalSubgroupKourovka8Problem17Wanted

open MathlibExt.GroupTheory.NZeroGroupNTildeGroupKourovka1Problem38Wanted

@[expose] public section

/-- `G` is an `RN`-group, or `SN`-group in later notation, when it has a normal system in which any
two elements of the upper member of a jump commute modulo the lower member. -/
def IsRNGroup (G : Type) [Group G] : Prop :=
  ∃ S : Set (Subgroup G), IsNormalSystem S ∧ ∀ A ∈ S, ∀ B ∈ S, A < B →
    (∀ C ∈ S, ¬ (A < C ∧ C < B)) → ∀ x ∈ B, ∀ y ∈ B, x * y * x⁻¹ * y⁻¹ ∈ A

/-- `G` is an `R̃N`-group when its quotients by normal subgroups are all `RN`-groups. -/
def IsRNTildeGroup (G : Type) [Group G] : Prop :=
  ∀ (N : Subgroup G) (_ : N.Normal), IsRNGroup (G ⧸ N)

/-- The assertion that normal subgroups inherit the property `IsRNTildeGroup` from the whole group.
Whether it holds is Kourovka Problem 8.17 (Sh. S. Kemkhadze). -/
def rnTildeClosedUnderNormalSubgroups : Prop :=
  ∀ (G : Type) [Group G], IsRNTildeGroup G → ∀ N : Subgroup G, N.Normal → IsRNTildeGroup N

end

open Subgroup

section Criteria

variable {G : Type} [Group G]

/-- A group with a descending sequence of subgroups which starts at the whole group and has abelian
factors and trivial intersection is an `RN`-group. -/
private theorem IsRNGroup.of_antitone (K : ℕ → Subgroup G) (hK : Antitone K) (hzero : K 0 = ⊤)
    (hstep : ∀ i, ⁅K i, K i⁆ ≤ K (i + 1)) (hbot : ⨅ i, K i = ⊥) : IsRNGroup G := by
  classical
  have hS := IsNormalSystem.of_antitone K hK hzero fun i ↦
    (normal_subgroupOf_iff (hK i.le_succ)).2 fun a b ha hb ↦ by
      simpa [commutatorElement_def] using (K (i + 1)).mul_mem
        (hstep i (commutator_mem_commutator hb (hK i.le_succ ha))) ha
  refine ⟨_, hS, fun A hA B hB hAB hjump a ha b hb ↦ ?_⟩
  have hex : ∃ n, ¬ B ≤ K n := by
    by_contra! h
    exact (bot_le.trans_lt hAB).not_ge (hbot ▸ le_iInf h)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (n := Nat.find hex) fun h ↦
    Nat.find_spec hex (h ▸ hzero ▸ le_top)
  have hBn : B ≤ K n := not_not.1 (Nat.find_min hex (hn ▸ n.lt_succ_self))
  have hBn' : ¬ B ≤ K (n + 1) := hn ▸ Nat.find_spec hex
  have hmem : K (n + 1) ∈ insert ⊥ (insert (⨅ i, K i) (Set.range K)) :=
    .inr (.inr ⟨n + 1, rfl⟩)
  have hlt : K (n + 1) < B :=
    ((hS.1.total hmem hB).resolve_right hBn').lt_of_ne fun h ↦ hBn' h.ge
  have hle : K (n + 1) ≤ A := (hS.1.total hmem hA).elim id fun h ↦
    (h.eq_or_lt.resolve_right fun h ↦ hjump _ hmem ⟨h, hlt⟩).ge
  exact hle (hstep n (commutator_mem_commutator (hBn ha) (hBn hb)))

/-- Solvable groups are `RN`-groups. -/
private theorem IsRNGroup.of_isSolvable [Group.IsSolvable G] : IsRNGroup G := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  exact .of_antitone _ (Subgroup.derivedSeries_antitone G) rfl (fun _ ↦ le_rfl)
    (bot_unique (hn ▸ iInf_le _ n))

/-- Finitely generated perfect subgroups of `RN`-groups are trivial. -/
private theorem IsRNGroup.eq_bot_of_le_commutator (hG : IsRNGroup G) {P : Subgroup G} (hP : P.FG)
    (h : P ≤ ⁅P, P⁆) : P = ⊥ := by
  by_contra hne
  obtain ⟨S, ⟨hS, hsup, -⟩, hab⟩ := hG
  obtain ⟨F, rfl, hF⟩ := (fg_iff P).1 hP
  let T := {A ∈ S | ¬ closure F ≤ A}
  let T' := {B ∈ S | closure F ≤ B}
  have hT : sSup T ∈ S := (hsup T fun _ h ↦ h.1).1
  have hT' : sInf T' ∈ S := (hsup T' fun _ h ↦ h.1).2
  have hle : closure F ≤ sInf T' := le_sInf fun _ h ↦ h.2
  have hnle : ¬ closure F ≤ sSup T := fun hle' ↦ by
    have hTne : T.Nonempty :=
      ⟨⊥, by simpa using (hsup ∅ (Set.empty_subset _)).1, by simpa using hne⟩
    have hdir : DirectedOn (· ≤ ·) T := (hS.mono (show T ⊆ S from fun _ h ↦ h.1)).directedOn
    obtain ⟨A, hA, hFA⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
      (f := fun A : Subgroup G ↦ (A : Set G)) hTne hdir (s := hF.toFinset) fun g hg ↦ by
        simpa using (mem_sSup_of_directedOn hTne hdir).1
          (hle' (subset_closure (hF.mem_toFinset.1 hg)))
    exact hA.2 ((closure_le _).2 (by simpa using hFA))
  have hlt : sSup T < sInf T' := lt_of_le_not_ge
    ((hS.total hT hT').resolve_right fun h ↦ hnle (hle.trans h)) fun h ↦ hnle (hle.trans h)
  refine hnle (h.trans (commutator_le.2 fun a ha b hb ↦ ?_))
  refine hab _ hT _ hT' hlt (fun C hC hlt ↦ ?_) a (hle ha) b (hle hb)
  by_cases hFC : closure F ≤ C
  · exact hlt.2.not_ge (sInf_le ⟨hC, hFC⟩)
  · exact hlt.1.not_ge (le_sSup ⟨hC, hFC⟩)

private theorem commutator_comap_le {H : Type*} [Group H] (f : G →* H) (K : Subgroup H) :
    ⁅K.comap f, K.comap f⁆ ≤ ⁅K, K⁆.comap f := by
  rw [← map_le_iff_le_comap, map_commutator]
  exact commutator_mono (map_comap_le _ _) (map_comap_le _ _)

/-- A group with a descending sequence as in `IsRNGroup.of_antitone` is an `R̃N`-group when each
nontrivial normal subgroup contains the derived subgroup of some member of the sequence. -/
private theorem IsRNTildeGroup.of_antitone (K : ℕ → Subgroup G) (hK : Antitone K) (hzero : K 0 = ⊤)
    (hstep : ∀ i, ⁅K i, K i⁆ ≤ K (i + 1)) (hbot : ⨅ i, K i = ⊥)
    (h : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → ∃ i, ⁅K i, K i⁆ ≤ M) : IsRNTildeGroup G := by
  intro M hM
  by_cases hMbot : M = ⊥
  · subst hMbot
    let e : G ⧸ (⊥ : Subgroup G) →* G := QuotientGroup.quotientBot.toMonoidHom
    refine .of_antitone (fun i ↦ (K i).comap e) (fun i j hij ↦ comap_mono (hK hij))
      (by simp [hzero]) (fun i ↦ (commutator_comap_le e _).trans (comap_mono (hstep i))) ?_
    rw [← comap_iInf, hbot]
    exact (MonoidHom.ker_eq_bot_iff e).2 QuotientGroup.quotientBot.injective
  · obtain ⟨i, hi⟩ := h M hM hMbot
    have hd : ∀ j, Subgroup.derivedSeries G j ≤ K j := fun j ↦ by
      induction j with
      | zero => exact hzero.ge
      | succ j ih => exact (commutator_mono ih ih).trans (hstep j)
    have : Group.IsSolvable (G ⧸ M) := ⟨i + 1, by
      rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective M), Subgroup.map_eq_bot_iff,
        QuotientGroup.ker_mk']
      exact (commutator_mono (hd i) (hd i)).trans hi⟩
    exact .of_isSolvable

/-- A group is not an `R̃N`-group when one of its homomorphic images contains a nontrivial finitely
generated perfect subgroup. -/
private theorem not_isRNTildeGroup_of_hom {T : Type} [Group T] (f : G →* T) {P : Subgroup T}
    (hP : P.FG) (hf : P ≤ f.range) (h : P ≤ ⁅P, P⁆) (hne : P ≠ ⊥) : ¬ IsRNTildeGroup G := by
  intro hG
  obtain ⟨F, rfl, hF⟩ := (fg_iff P).1 hP
  have hinj := QuotientGroup.kerLift_injective f
  obtain ⟨F', hF'⟩ := Set.subset_range_iff_exists_image_eq.1
    (show F ⊆ Set.range (QuotientGroup.kerLift f) from fun t ht ↦ by
      obtain ⟨g, rfl⟩ := hf (subset_closure ht)
      exact ⟨g, rfl⟩)
  have hfin : F'.Finite := (hF' ▸ hF).of_finite_image hinj.injOn
  have hmap : (closure F').map (QuotientGroup.kerLift f) = closure F := by
    rw [MonoidHom.map_closure, hF']
  rw [← hmap, (hG f.ker inferInstance).eq_bot_of_le_commutator
    ((fg_iff _).2 ⟨F', rfl, hfin⟩) ?_, Subgroup.map_bot] at hne
  · exact hne rfl
  rwa [← map_le_map_iff_of_injective hinj, map_commutator, hmap]

end Criteria

open Matrix SpecialLinearGroup
open scoped MatrixGroups

section Congruence

variable {R : Type} [CommRing R] {x : R}

variable (x) in
/-- The principal congruence subgroup of `SL(2, R)` modulo `x ^ m`. -/
private def cong (m : ℕ) : Subgroup SL(2, R) :=
  (SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {x ^ m}))).ker

private theorem mem_cong {m : ℕ} {A : SL(2, R)} : A ∈ cong x m ↔
    x ^ m ∣ A 0 0 - 1 ∧ x ^ m ∣ A 0 1 ∧ x ^ m ∣ A 1 0 ∧ x ^ m ∣ A 1 1 - 1 := by
  simp [cong, MonoidHom.mem_ker, SpecialLinearGroup.ext_iff, Fin.forall_fin_two,
    ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, sub_eq_zero, and_assoc]

/-- The derived subgroup of `cong x m` lies in `cong x (m + 1)` for positive `m`. -/
private theorem commutator_cong_le {m : ℕ} (hm : 1 ≤ m) :
    ⁅cong x m, cong x m⁆ ≤ cong x (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine commutator_le.2 fun A hA B hB ↦ ?_
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := mem_cong.1 hA
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩, ⟨d', hd'⟩⟩ := mem_cong.1 hB
  rw [sub_eq_iff_eq_add] at ha hd ha' hd'
  rw [cong, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
    ← map_mul, ← map_mul]
  ext i j
  simp only [SpecialLinearGroup.map_apply_coe, Matrix.map_apply, Ideal.Quotient.eq,
    Ideal.mem_span_singleton]
  fin_cases i <;> fin_cases j <;>
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd, ha',
      hb', hc', hd', Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · exact ⟨x ^ k * (b * c' - b' * c), by ring⟩
  · exact ⟨x ^ k * (a * b' + b * d' - a' * b - b' * d), by ring⟩
  · exact ⟨x ^ k * (c * a' + d * c' - c' * a - d' * c), by ring⟩
  · exact ⟨x ^ k * (c * b' - c' * b), by ring⟩

variable (x) in
/-- The upper unitriangular matrix with entry `x * r`. -/
private def upper (r : R) : cong x 1 :=
  ⟨.mk !![1, x * r; 0, 1] (by simp), mem_cong.2 (by simp)⟩

variable (x) in
/-- The lower unitriangular matrix with entry `x * r`. -/
private def lower (r : R) : cong x 1 :=
  ⟨.mk !![1, 0; x * r, 1] (by simp), mem_cong.2 (by simp)⟩

/-- The diagonal matrix with entries `u` and `u⁻¹`. -/
private def torus (u : Rˣ) (hu : x ∣ u - 1) : cong x 1 :=
  ⟨.mk !![(u : R), 0; 0, ↑u⁻¹] (by simp), mem_cong.2 (by
    obtain ⟨y, hy⟩ := hu
    simpa [hy] using ⟨-(↑u⁻¹ * y), by linear_combination (-↑u⁻¹ : R) * hy + u.inv_mul⟩)⟩

private theorem upper_add (r s : R) : upper x (r + s) = upper x r * upper x s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]
  ring

private theorem lower_add (r s : R) : lower x (r + s) = lower x r * lower x s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower]
  ring

private theorem torus_mul_upper (u : Rˣ) (hu : x ∣ u - 1) (r : R) :
    torus u hu * upper x r = upper x (u ^ 2 * r) * torus u hu := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, torus]
  linear_combination (-(u : R) * x * r) * u.mul_inv

private theorem torus_mul_lower (u : Rˣ) (hu : x ∣ u - 1) (r : R) :
    torus u hu * lower x r = lower x (↑u⁻¹ ^ 2 * r) * torus u hu := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, torus]
  linear_combination (-(↑u⁻¹ : R) * x * r) * u.inv_mul

/-- A matrix in `cong x 1` whose first entry is a unit is the product of a lower unitriangular, a
diagonal and an upper unitriangular one. -/
private theorem eq_lower_mul_torus_mul_upper {A : cong x 1} {u : Rˣ} (hu : x ∣ u - 1) {b c : R}
    (ha : (A : SL(2, R)) 0 0 = u) (hb : (A : SL(2, R)) 0 1 = x * b)
    (hc : (A : SL(2, R)) 1 0 = x * c) :
    A = lower x (↑u⁻¹ * c) * torus u hu * upper x (↑u⁻¹ * b) := by
  have hdet := (Matrix.det_fin_two (A : SL(2, R)).1).symm.trans (A : SL(2, R)).2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, lower, torus, ha, hb, hc]
  · linear_combination (-x * b) * u.mul_inv
  · linear_combination (-x * c) * u.mul_inv
  · rw [ha, hb, hc] at hdet
    linear_combination
      (↑u⁻¹ : R) * hdet - ((A : SL(2, R)) 1 1 + ↑u⁻¹ * x * c * x * b) * u.mul_inv

private theorem upper_zero : upper x 0 = 1 := by
  simpa using upper_add (x := x) 0 0

private theorem lower_zero : lower x 0 = 1 := by
  simpa using lower_add (x := x) 0 0

private theorem upper_mul_lower {b c : R} {w : Rˣ} (hw : (w : R) = 1 + x * b * (x * c)) :
    upper x b * lower x c =
      lower x (↑w⁻¹ * c) * torus w ⟨b * (x * c), by rw [hw]; ring⟩ * upper x (↑w⁻¹ * b) :=
  eq_lower_mul_torus_mul_upper _ (by simp [upper, lower, hw]) (by simp [upper, lower])
    (by simp [upper, lower])

private theorem upper_neg (r : R) : upper x (-r) = (upper x r)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← upper_add, neg_add_cancel, upper_zero])

private theorem lower_neg (r : R) : lower x (-r) = (lower x r)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← lower_add, neg_add_cancel, lower_zero])

private theorem commute_torus {u v : Rˣ} (hu : x ∣ u - 1) (hv : x ∣ v - 1) :
    Commute (torus u hu) (torus v hv) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torus, mul_comm]

private theorem torus_eq_one {u : Rˣ} (hu : x ∣ u - 1) (h : (u : R) = 1) : torus u hu = 1 := by
  obtain rfl := Units.val_eq_one.1 h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torus]

private theorem commute_upper (r s : R) : Commute (upper x r) (upper x s) := by
  rw [Commute, SemiconjBy, ← upper_add, ← upper_add, add_comm]

private theorem commute_lower (r s : R) : Commute (lower x r) (lower x s) := by
  rw [Commute, SemiconjBy, ← lower_add, ← lower_add, add_comm]

private instance instNormalCong (m : ℕ) : (cong x m).Normal :=
  inferInstanceAs (MonoidHom.ker _).Normal

variable (x) in
/-- Conjugation by `!![0, 1; -1, 0]`, which exchanges the two kinds of unitriangular matrices. -/
private def swap : cong x 1 →* cong x 1 :=
  (MulAut.conjNormal (.mk !![0, 1; -1, 0] (by simp) : SL(2, R))).toMonoidHom

private theorem swap_upper (r : R) : swap x (upper x r) = lower x (-r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap, upper, lower, Matrix.adjugate_fin_two]

private theorem swap_lower (r : R) : swap x (lower x r) = upper x (-r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap, upper, lower, Matrix.adjugate_fin_two]

variable {R' : Type} [CommRing R'] {y : R'} {f : R →+* R'}

/-- The homomorphism of congruence subgroups induced by a ring homomorphism. -/
private def congMap (f : R →+* R') (hf : y ∣ f x) : cong x 1 →* cong y 1 :=
  ((SpecialLinearGroup.map f).comp (cong x 1).subtype).codRestrict _ fun A ↦ by
    have hdvd {r : R} (hr : x ^ 1 ∣ r) : y ^ 1 ∣ f r := by
      simpa using hf.trans (map_dvd f (by simpa using hr))
    obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_cong.1 A.2
    exact mem_cong.2 ⟨by simpa using hdvd h₁, by simpa using hdvd h₂, by simpa using hdvd h₃,
      by simpa using hdvd h₄⟩

private theorem congMap_upper (hf : y ∣ f x) {r : R} {s : R'} (h : f (x * r) = y * s) :
    congMap f hf (upper x r) = upper y s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [congMap, upper, ← h]

private theorem congMap_lower (hf : y ∣ f x) {r : R} {s : R'} (h : f (x * r) = y * s) :
    congMap f hf (lower x r) = lower y s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [congMap, lower, ← h]

end Congruence

section Perfect

private theorem mem_commutator_of_mul_eq {G : Type*} [Group G] {P : Subgroup G} {d g : G}
    (hd : d ∈ P) (hg : g ∈ P) (h : d * g = g * g * d) : g ∈ ⁅P, P⁆ := by
  convert commutator_mem_commutator hd hg using 1
  rw [commutatorElement_def, h]
  group

/-- A group which maps onto `cong x 1` is not an `R̃N`-group when some ring homomorphism
`f : R →+* ℝ` satisfies `f x = 1` and fixes the real scalars. -/
private theorem not_isRNTildeGroup_cong {R G : Type} [CommRing R] [Algebra ℝ R] [Group G] {x : R}
    {f : R →+* ℝ} (hx : f x = 1) (hf : ∀ t : ℝ, f (algebraMap ℝ R t) = t) {φ : G →* cong x 1}
    (hφ : Function.Surjective φ) : ¬ IsRNTildeGroup G := by
  let w : ℝˣ := Units.mk0 √2 (by simp)
  have hw2 : (w : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  let F : Set (cong (1 : ℝ) 1) :=
    {upper 1 1, upper 1 ((↑w⁻¹ : ℝ) * 1), lower 1 ((w : ℝ) - 1), lower 1 ((↑w⁻¹ : ℝ) * (w - 1))}
  have h₁ : upper 1 1 ∈ closure F := subset_closure (by simp [F])
  have h₂ : upper 1 ((↑w⁻¹ : ℝ) * 1) ∈ closure F := subset_closure (by simp [F])
  have h₃ : lower 1 ((w : ℝ) - 1) ∈ closure F := subset_closure (by simp [F])
  have h₄ : lower 1 ((↑w⁻¹ : ℝ) * (w - 1)) ∈ closure F := subset_closure (by simp [F])
  have hd : torus w (one_dvd _) ∈ closure F := by
    have := upper_mul_lower (x := (1 : ℝ)) (b := 1) (c := w - 1) (w := w) (by ring)
    rw [← mul_inv_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul] at this
    rw [← this]
    exact mul_mem (inv_mem h₄) (mul_mem (mul_mem h₁ h₃) (inv_mem h₂))
  have hupper {r : ℝ} (hr : upper 1 r ∈ closure F) : upper 1 r ∈ ⁅closure F, closure F⁆ := by
    refine mem_commutator_of_mul_eq hd hr ?_
    rw [torus_mul_upper, hw2, two_mul, upper_add]
  have hlower {r : ℝ} (hr : lower 1 r ∈ closure F) : lower 1 r ∈ ⁅closure F, closure F⁆ := by
    refine mem_commutator_of_mul_eq (inv_mem hd) hr ?_
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, ← lower_add, torus_mul_lower]
    congr 2
    linear_combination (r * (↑w⁻¹ : ℝ) ^ 2) * hw2 - (r * (w * ↑w⁻¹ + 1)) * w.mul_inv
  have hupper' (r : ℝ) : upper 1 r ∈ ((congMap f (one_dvd (f x))).comp φ).range := by
    obtain ⟨g, hg⟩ := hφ (upper x (algebraMap ℝ R r))
    exact ⟨g, by rw [MonoidHom.comp_apply, hg, congMap_upper _ (by rw [map_mul, hx, hf])]⟩
  have hlower' (r : ℝ) : lower 1 r ∈ ((congMap f (one_dvd (f x))).comp φ).range := by
    obtain ⟨g, hg⟩ := hφ (lower x (algebraMap ℝ R r))
    exact ⟨g, by rw [MonoidHom.comp_apply, hg, congMap_lower _ (by rw [map_mul, hx, hf])]⟩
  refine not_isRNTildeGroup_of_hom ((congMap f (one_dvd _)).comp φ)
    ((fg_iff _).2 ⟨F, rfl, Set.toFinite F⟩) ((closure_le _).2 ?_) ((closure_le _).2 ?_) fun h ↦ ?_
  · rintro _ (rfl | rfl | rfl | rfl)
    exacts [hupper' _, hupper' _, hlower' _, hlower' _]
  · rintro _ (rfl | rfl | rfl | rfl)
    exacts [hupper h₁, hupper h₂, hlower h₃, hlower h₄]
  · rw [h, mem_bot] at h₁
    simpa [upper] using congr_arg (fun A : cong (1 : ℝ) 1 ↦ (A : SL(2, ℝ)) 0 1) h₁

end Perfect

section Quotients

variable {R : Type} [CommRing R] {x : R} {Q : Type*} [Group Q]

/-- The elements `r` such that `π` is trivial on the unitriangular matrix `upper x r`. -/
private def upperKer (π : cong x 1 →* Q) : AddSubgroup R where
  carrier := {r | π (upper x r) = 1}
  add_mem' {r s} hr hs := by simp_all [upper_add]
  zero_mem' := by simp [upper_zero]
  neg_mem' {r} hr := by simp_all [upper_neg]

variable {π : cong x 1 →* Q}

private theorem mem_upperKer {r : R} : r ∈ upperKer π ↔ π (upper x r) = 1 := Iff.rfl

private theorem mem_upperKer_swap {r : R} : r ∈ upperKer (π.comp (swap x)) ↔ π (lower x r) = 1 := by
  rw [← neg_mem_iff, mem_upperKer, MonoidHom.comp_apply, swap_upper, neg_neg]

private theorem upperKer_swap_swap : upperKer ((π.comp (swap x)).comp (swap x)) = upperKer π := by
  ext r
  rw [mem_upperKer_swap, MonoidHom.comp_apply, swap_lower, ← mem_upperKer, neg_mem_iff]

private theorem sq_mul_mem_upperKer {u : R} (hu : IsUnit u) (hux : x ∣ u - 1) {r : R}
    (hr : r ∈ upperKer π) : u ^ 2 * r ∈ upperKer π := by
  obtain ⟨u, rfl⟩ := hu
  simpa [mem_upperKer.1 hr, mem_upperKer] using congr_arg π (torus_mul_upper u hux r)

private theorem sub_one_mul_mem_upperKer {u : Rˣ} (hu : x ∣ u - 1) {r : R}
    (hc : Commute (π (torus u hu)) (π (upper x r))) : ((u : R) ^ 2 - 1) * r ∈ upperKer π := by
  have h := congr_arg π (torus_mul_upper u hu r)
  rw [map_mul, map_mul, hc.eq, mul_left_inj] at h
  rw [mem_upperKer, sub_one_mul, sub_eq_add_neg, upper_add, upper_neg, map_mul, map_inv, ← h,
    mul_inv_cancel]

private theorem sub_one_mul_mem_upperKer_swap {u : Rˣ} (hu : x ∣ u - 1) {r : R}
    (hc : Commute (π (torus u hu)) (π (lower x r))) :
    ((↑u⁻¹ : R) ^ 2 - 1) * r ∈ upperKer (π.comp (swap x)) := by
  have h := congr_arg π (torus_mul_lower u hu r)
  rw [map_mul, map_mul, hc.eq, mul_left_inj] at h
  rw [mem_upperKer_swap, sub_one_mul, sub_eq_add_neg, lower_add, lower_neg, map_mul, map_inv, ← h,
    mul_inv_cancel]

private theorem commute_torus_of_commute {z : Q} (h₁ : ∀ r, Commute z (π (upper x r)))
    (h₂ : ∀ r, Commute z (π (lower x r))) {b c : R} {w : Rˣ} (hw : (w : R) = 1 + x * b * (x * c))
    (hwx : x ∣ w - 1) : Commute z (π (torus w hwx)) := by
  have h : π (torus w hwx) = (π (lower x (↑w⁻¹ * c)))⁻¹ * (π (upper x b) * π (lower x c)) *
      (π (upper x (↑w⁻¹ * b)))⁻¹ := by
    rw [← map_mul, upper_mul_lower hw, map_mul, map_mul]
    group
  rw [h]
  exact ((h₂ _).inv_right.mul_right ((h₁ _).mul_right (h₂ _))).mul_right (h₁ _).inv_right

variable [Algebra ℝ R] {σ : ℚˣ →* (R →ₐ[ℝ] R)}

/-- The nonzero nonunit `x` is multiplied by `c` under `σ c`, finitely many linear polynomials with
coprime coefficients take unit values at a common nonzero real number, and every nonzero ideal which
is stable under `σ` contains a power of `x`. -/
private structure IsRescaling (x : R) (σ : ℚˣ →* (R →ₐ[ℝ] R)) : Prop where
  map_self (c : ℚˣ) : σ c x = algebraMap ℝ R (c : ℚ) * x
  ne_zero : x ≠ 0
  not_isUnit : ¬ IsUnit x
  exists_forall_isUnit {n : ℕ} {a b : Fin n → R} : (∀ i, IsCoprime (a i) (b i)) →
    ∃ t : ℝ, t ≠ 0 ∧ ∀ i, IsUnit (a i + algebraMap ℝ R t * b i)
  exists_pow_mem {J : Ideal R} : J ≠ ⊥ → (∀ c, ∀ r ∈ J, σ c r ∈ J) → ∃ m, x ^ m ∈ J

namespace IsRescaling

variable (h : IsRescaling x σ)
include h

private theorem exists_isUnit {a b : R} (hab : IsCoprime a b) :
    ∃ t : ℝ, t ≠ 0 ∧ IsUnit (a + algebraMap ℝ R t * b) := by
  simpa using h.exists_forall_isUnit (n := 1) (a := fun _ ↦ a) (b := fun _ ↦ b) fun _ ↦ hab

private theorem sq_ne_one [IsDomain R] {u : Rˣ} (hu : x ∣ u - 1) (hne : (u : R) ≠ 1) :
    (u : R) ^ 2 ≠ 1 := fun hsq ↦ by
  have h₀ : ((u : R) - 1) * (u + 1) = 0 := by linear_combination hsq
  rw [eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h₀).resolve_left (sub_ne_zero.2 hne))] at hu
  refine h.not_isUnit (isUnit_of_dvd_unit hu ?_)
  convert (IsUnit.mk0 (-2 : ℝ) (by norm_num)).map (algebraMap ℝ R) using 1
  simp only [map_neg, map_ofNat]
  ring

private theorem mul_mem_upperKer {r : R} (hr : r ∈ upperKer π) (s : R) :
    x * s * r ∈ upperKer π := by
  obtain ⟨q, hq⟩ : ∃ q : R, 4 * q = 1 := ⟨algebraMap ℝ R (1 / 4), by
    rw [← map_ofNat (algebraMap ℝ R) 4, ← map_mul]
    norm_num⟩
  obtain ⟨t, -, ht⟩ := h.exists_forall_isUnit
    (a := ![1, 1, 1 - q * (x * s), 1 + q * (x * s)]) (b := ![x * s, -(x * s), x * s, -(x * s)])
    fun i ↦ by
      fin_cases i
      exacts [isCoprime_one_left, isCoprime_one_left, ⟨1, q, by simp⟩, ⟨1, q, by simp⟩]
  generalize algebraMap ℝ R t = t at ht
  have h₁ := sq_mul_mem_upperKer (ht 0) ⟨t * s, by simp; ring⟩ hr
  have h₂ := sq_mul_mem_upperKer (ht 1) ⟨-(t * s), by simp; ring⟩ hr
  have h₃ := sq_mul_mem_upperKer (ht 2) ⟨(t - q) * s, by simp; ring⟩ hr
  have h₄ := sq_mul_mem_upperKer (ht 3) ⟨-((t - q) * s), by simp; ring⟩ hr
  convert sub_mem (sub_mem h₁ h₂) (sub_mem h₃ h₄) using 1
  simp
  linear_combination (-(x * s * r)) * hq

private theorem exists_unit [IsDomain R] {b : R} (hb : b ≠ 0) : ∃ (t : ℝ) (w : Rˣ),
    (w : R) = 1 + x * b * (x * algebraMap ℝ R t) ∧ x ∣ w - 1 ∧ (w : R) ^ 2 ≠ 1 := by
  obtain ⟨t, ht, w, hw⟩ := h.exists_isUnit (a := 1) (b := x * b * x) isCoprime_one_left
  have hwx : x ∣ w - 1 := ⟨b * x * algebraMap ℝ R t, by rw [hw]; ring⟩
  refine ⟨t, w, by rw [hw]; ring, hwx, h.sq_ne_one hwx ?_⟩
  rw [hw]
  simpa using ⟨ht, ⟨h.ne_zero, hb⟩, h.ne_zero⟩

/-- A homomorphism which is injective on both kinds of unitriangular matrices is nontrivial on every
matrix `A ≠ 1` whose first entry is a unit. -/
private theorem eq_one_of_isUnit [IsDomain R] (h₁ : upperKer π = ⊥)
    (h₂ : upperKer (π.comp (swap x)) = ⊥) {A : cong x 1} (hA : π A = 1)
    (hu : IsUnit ((A : SL(2, R)) 0 0)) : A = 1 := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨hux, ⟨b, hb⟩, ⟨c, hc⟩, -⟩ := mem_cong.1 A.2
  rw [pow_one] at hux hb hc
  rw [← hu] at hux
  have hdec := eq_lower_mul_torus_mul_upper hux hu.symm hb hc
  generalize (↑u⁻¹ : R) * b = b at hdec
  generalize (↑u⁻¹ : R) * c = c at hdec
  obtain ⟨-, v, -, hvx, hv2⟩ := h.exists_unit one_ne_zero
  have e : torus v hvx * A =
      lower x (↑v⁻¹ ^ 2 * c) * torus u hux * upper x (v ^ 2 * b) * torus v hvx :=
    calc
      _ = torus v hvx * lower x c * (torus u hux * upper x b) := by simp only [hdec, mul_assoc]
      _ = lower x (↑v⁻¹ ^ 2 * c) * (torus v hvx * torus u hux) * upper x b := by
        simp only [torus_mul_lower, mul_assoc]
      _ = lower x (↑v⁻¹ ^ 2 * c) * torus u hux * (torus v hvx * upper x b) := by
        simp only [(commute_torus hvx hux).eq, mul_assoc]
      _ = _ := by rw [torus_mul_upper, ← mul_assoc]
  have e₁ := congr_arg π hdec
  have e₂ := congr_arg π e
  simp only [map_mul, hA, mul_one, right_eq_mul] at e₁ e₂
  have hz : π (upper x (-(v ^ 2 * b) + b)) = π (lower x (↑v⁻¹ ^ 2 * c + -c)) := by
    rw [upper_add, lower_add, upper_neg, lower_neg, map_mul, map_mul, map_inv, map_inv,
      eq_inv_of_mul_eq_one_right e₁.symm, eq_inv_of_mul_eq_one_right e₂]
    group
  have hz' (r : R) : Commute (π (upper x (-(v ^ 2 * b) + b))) (π (lower x r)) := by
    rw [hz]
    exact (commute_lower _ _).map π
  have hb0 : b = 0 := by
    obtain ⟨t, w, hw, hwx, hw2⟩ := h.exists_unit one_ne_zero
    have := sub_one_mul_mem_upperKer hwx
      (commute_torus_of_commute (fun r ↦ (commute_upper _ r).map π) hz' hw hwx).symm
    rw [h₁, AddSubgroup.mem_bot, mul_eq_zero, sub_eq_zero, or_iff_right hw2] at this
    have : ((v : R) ^ 2 - 1) * b = 0 := by linear_combination -this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hv2)
  subst hb0
  have hc0 : c = 0 := by
    have := mem_upperKer_swap.2 (hz.symm.trans (by simp [upper_zero]))
    rw [h₂, AddSubgroup.mem_bot] at this
    have : ((v : R) ^ 2 - 1) * c = 0 := by
      linear_combination (-(v : R) ^ 2) * this + (c * (v * ↑v⁻¹ + 1)) * v.mul_inv
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hv2)
  subst hc0
  have hu1 : (u : R) = 1 := by
    by_contra hu1
    have hu' := sub_one_mul_mem_upperKer hux (π := π) (r := 1) (by
      rw [show π (torus u hux) = 1 by simpa [upper_zero, lower_zero] using e₁.symm]
      exact .one_left _)
    rw [h₁, AddSubgroup.mem_bot, mul_one, sub_eq_zero] at hu'
    exact h.sq_ne_one hux hu1 hu'
  rw [hdec, torus_eq_one hux hu1, upper_zero, lower_zero, one_mul, one_mul]

/-- A homomorphism which is injective on both kinds of unitriangular matrices is injective. -/
private theorem eq_one_of_upperKer_eq_bot [IsDomain R] (h₁ : upperKer π = ⊥)
    (h₂ : upperKer (π.comp (swap x)) = ⊥) {A : cong x 1} (hA : π A = 1) : A = 1 := by
  obtain ⟨⟨y, hy⟩, -⟩ := mem_cong.1 A.2
  obtain ⟨t, -, ht⟩ := h.exists_isUnit (a := (A : SL(2, R)) 0 0) (b := x * (A : SL(2, R)) 1 0)
    (.mul_right ⟨1, -y, by linear_combination hy⟩ (isCoprime_col _ 0))
  refine conj_eq_one_iff.1 (h.eq_one_of_isUnit h₁ h₂ (A := upper x (algebraMap ℝ R t) * A *
    (upper x (algebraMap ℝ R t))⁻¹) (by simp [hA]) ?_)
  convert ht using 1
  simp [upper, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- A homomorphism which is trivial on some upper unitriangular matrix other than `1` is trivial on
some lower unitriangular matrix other than `1`. -/
private theorem upperKer_swap_ne_bot [IsDomain R] (hπ : upperKer π ≠ ⊥) :
    upperKer (π.comp (swap x)) ≠ ⊥ := by
  obtain ⟨⟨r, hr⟩, hr0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.1 hπ
  obtain ⟨t, w, hw, hwx, hw2⟩ := h.exists_unit (b := r) (by simpa using hr0)
  have e := congr_arg π (upper_mul_lower hw)
  have hwr : (↑w⁻¹ : R) * r ∈ upperKer π := by
    convert (upperKer π).add_mem hr
      (h.mul_mem_upperKer hr (-(↑w⁻¹ * r * x * algebraMap ℝ R t))) using 1
    linear_combination (-r * ↑w⁻¹) * hw + r * w.inv_mul
  simp only [map_mul, mem_upperKer.1 hr, mem_upperKer.1 hwr, one_mul, mul_one] at e
  have hcomm : Commute (π (torus w hwx)) (π (lower x 1)) := by
    rw [← inv_mul_eq_iff_eq_mul] at e
    rw [← e]
    exact (((commute_lower _ _).map π).inv_left).mul_left ((commute_lower _ _).map π)
  intro hbot
  have := sub_one_mul_mem_upperKer_swap hwx hcomm
  rw [hbot, AddSubgroup.mem_bot, mul_one, sub_eq_zero] at this
  refine hw2 ?_
  linear_combination (-(w : R) ^ 2) * this + (w * ↑w⁻¹ + 1) * w.mul_inv

/-- A nonzero additive subgroup which is stable under multiplication by multiples of `x` and under
`r ↦ c * σ c r` contains the multiples of a power of `x`. -/
private theorem exists_pow_mul_mem {N : AddSubgroup R} (h₁ : ∀ r ∈ N, ∀ s, x * s * r ∈ N)
    (h₂ : ∀ c : ℚˣ, ∀ r ∈ N, algebraMap ℝ R (c : ℚ) * σ c r ∈ N) (hN : N ≠ ⊥) :
    ∃ m, ∀ r, x ^ m * r ∈ N := by
  let J : Ideal R :=
    { carrier := {s | ∀ r, x * s * r ∈ N}
      add_mem' := fun {a b} ha hb r ↦ by simpa [mul_add, add_mul] using N.add_mem (ha r) (hb r)
      zero_mem' := by simp
      smul_mem' := fun a s hs r ↦ by
        convert hs (a * r) using 1
        simp only [smul_eq_mul]
        ring }
  obtain ⟨r₀, hr₀⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.1 hN
  have hJ : J ≠ ⊥ := fun hJ ↦ hr₀ (Subtype.ext ((Submodule.mem_bot R).1 (hJ ▸ fun r ↦ by
    convert h₁ r₀ r₀.2 r using 1; ring)))
  obtain ⟨m, hm⟩ := h.exists_pow_mem hJ fun c s hs r ↦ by
    have hc : algebraMap ℝ R (c : ℚ) * algebraMap ℝ R ((c : ℚ) : ℝ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (by simp), map_one]
    have hr : σ c (σ c⁻¹ r) = r := by
      rw [← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgHom.one_apply]
    convert h₂ c _ (hs (algebraMap ℝ R ((c : ℚ) : ℝ)⁻¹ ^ 2 * σ c⁻¹ r)) using 1
    simp only [map_mul, map_pow, AlgHom.commutes, h.map_self, hr]
    linear_combination (-x * σ c s * r * (algebraMap ℝ R (c : ℚ) *
      algebraMap ℝ R ((c : ℚ) : ℝ)⁻¹ + 1)) * hc
  exact ⟨m + 1, fun r ↦ by simpa [pow_succ'] using hm r⟩

/-- A homomorphism which is trivial on the unitriangular matrices with entries divisible by
`x ^ (m + 1)` agrees on each matrix of `cong x (m + 1)` with its value on a diagonal matrix. -/
private theorem exists_eq_torus {m : ℕ} (h₁ : ∀ r, x ^ m * r ∈ upperKer π)
    (h₂ : ∀ r, x ^ m * r ∈ upperKer (π.comp (swap x))) {A : cong x 1}
    (hA : (A : SL(2, R)) ∈ cong x (m + 1)) : ∃ u hu, π A = π (torus u hu) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, -⟩ := mem_cong.1 hA
  obtain ⟨t, -, u, hu⟩ := h.exists_isUnit (a := (A : SL(2, R)) 0 0)
    (b := x ^ (m + 1) * (A : SL(2, R)) 1 0)
    (.mul_right ⟨1, -a, by linear_combination ha⟩ (isCoprime_col _ 0))
  have hux : x ∣ u - 1 := ⟨x ^ m * (a + algebraMap ℝ R t * (A : SL(2, R)) 1 0), by
    rw [hu]
    linear_combination ha⟩
  have hdec := eq_lower_mul_torus_mul_upper (A := upper x (x ^ m * algebraMap ℝ R t) * A) hux
    (b := x ^ m * (b + algebraMap ℝ R t * (A : SL(2, R)) 1 1)) (c := x ^ m * c)
    (by simp [hu, upper, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring)
    (by simp [hb, upper, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring)
    (by simp [hc, upper, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring)
  rw [mul_left_comm, mul_left_comm _ (x ^ m)] at hdec
  refine ⟨u, hux, ?_⟩
  simpa [mem_upperKer.1 (h₁ _), mem_upperKer_swap.1 (h₂ _)] using congr_arg π hdec

/-- The rescaling action on the congruence subgroup. -/
private def rescale (c : ℚˣ) : cong x 1 →* cong x 1 :=
  congMap (σ c : R →+* R) ⟨algebraMap ℝ R (c : ℚ), by simp [h.map_self, mul_comm]⟩

private theorem rescale_upper (c : ℚˣ) (r : R) :
    h.rescale c (upper x r) = upper x (algebraMap ℝ R (c : ℚ) * σ c r) :=
  congMap_upper _ (by simp [h.map_self]; ring)

private theorem rescale_lower (c : ℚˣ) (r : R) :
    h.rescale c (lower x r) = lower x (algebraMap ℝ R (c : ℚ) * σ c r) :=
  congMap_lower _ (by simp [h.map_self]; ring)

private theorem rescale_mul (c d : ℚˣ) (A : cong x 1) :
    h.rescale (c * d) A = h.rescale c (h.rescale d A) := by
  ext i j
  simp [rescale, congMap]

private theorem rescale_one (A : cong x 1) : h.rescale 1 A = A := by
  ext i j
  simp [rescale, congMap]

/-- The kernel of a noninjective homomorphism contains the derived subgroup of some `cong x (m + 1)`
when it is stable under rescaling. -/
private theorem exists_commutator_le_ker [IsDomain R] (hσ : ∀ c A, π A = 1 → π (h.rescale c A) = 1)
    (hπ : ¬ Function.Injective π) : ∃ m, ⁅(cong x (m + 1)).subgroupOf (cong x 1),
      (cong x (m + 1)).subgroupOf (cong x 1)⁆ ≤ π.ker := by
  have h₀ : ¬ (upperKer π = ⊥ ∧ upperKer (π.comp (swap x)) = ⊥) := fun ⟨h₁, h₂⟩ ↦
    hπ ((injective_iff_map_eq_one π).2 fun A ↦ h.eq_one_of_upperKer_eq_bot h₁ h₂)
  have h₁ : upperKer π ≠ ⊥ := fun h₁ ↦
    h.upperKer_swap_ne_bot (fun h₂ ↦ h₀ ⟨h₁, h₂⟩) (upperKer_swap_swap.trans h₁)
  obtain ⟨m, hm⟩ := h.exists_pow_mul_mem (fun r hr ↦ h.mul_mem_upperKer hr)
    (fun c r hr ↦ by simpa [mem_upperKer, h.rescale_upper] using hσ c _ hr) h₁
  obtain ⟨n, hn⟩ := h.exists_pow_mul_mem (fun r hr ↦ h.mul_mem_upperKer hr)
    (fun c r hr ↦ by
      rw [mem_upperKer_swap] at hr ⊢
      simpa [h.rescale_lower] using hσ c _ hr) (h.upperKer_swap_ne_bot h₁)
  refine ⟨m + n, commutator_le.2 fun A hA B hB ↦ ?_⟩
  have h₁' (r : R) : x ^ (m + n) * r ∈ upperKer π := by
    simpa [pow_add, mul_assoc] using hm (x ^ n * r)
  have h₂' (r : R) : x ^ (m + n) * r ∈ upperKer (π.comp (swap x)) := by
    simpa [pow_add, mul_assoc, mul_left_comm] using hn (x ^ m * r)
  obtain ⟨u, hu, hAu⟩ := h.exists_eq_torus h₁' h₂' hA
  obtain ⟨v, hv, hBv⟩ := h.exists_eq_torus h₁' h₂' hB
  rw [MonoidHom.mem_ker, map_commutatorElement, hAu, hBv, commutatorElement_eq_one_iff_commute]
  exact (commute_torus hu hv).map π

private theorem eq_zero_of_forall_pow_dvd [IsDomain R] {r : R} (hr : ∀ m, x ^ (m + 1) ∣ r) :
    r = 0 := by
  by_contra hr0
  let J : Ideal R := ⨅ m, Ideal.span {x ^ (m + 1)}
  have hJ : ∀ {s}, s ∈ J ↔ ∀ m, x ^ (m + 1) ∣ s := by simp [J, Ideal.mem_span_singleton]
  obtain ⟨k, hk⟩ := h.exists_pow_mem (J := J) (fun h ↦ hr0 (by simpa [h] using hJ.2 hr))
    fun c s hs ↦ hJ.2 fun m ↦ by
      obtain ⟨y, hy⟩ := hJ.1 hs m
      exact ⟨algebraMap ℝ R (c : ℚ) ^ (m + 1) * σ c y, by
        rw [hy, map_mul, map_pow, h.map_self]; ring⟩
  simpa using (pow_dvd_pow_iff h.ne_zero h.not_isUnit).1 (hJ.1 hk k)

/-- The rescaling action, by automorphisms of the congruence subgroup. -/
private def act : ℚˣ →* MulAut (cong x 1) :=
  MonoidHom.mk' (fun c ↦ (h.rescale c).toMulEquiv (h.rescale c⁻¹)
    (MonoidHom.ext fun A ↦ by simp [← h.rescale_mul, h.rescale_one])
    (MonoidHom.ext fun A ↦ by simp [← h.rescale_mul, h.rescale_one]))
    fun c d ↦ MulEquiv.ext (h.rescale_mul c d)

/-- The sequence of subgroups `⊤, cong x 1, cong x 2, …` of the semidirect product. -/
private def series : ℕ → Subgroup (cong x 1 ⋊[h.act] ℚˣ)
  | 0 => ⊤
  | m + 1 => ((cong x (m + 1)).subgroupOf (cong x 1)).map SemidirectProduct.inl

/-- A nontrivial normal subgroup of the semidirect product meets `cong x 1` nontrivially. -/
private theorem not_injective_of_ne_bot [IsDomain R] {M : Subgroup (cong x 1 ⋊[h.act] ℚˣ)}
    [M.Normal] (hM : M ≠ ⊥) :
    ¬ Function.Injective ((QuotientGroup.mk' M).comp SemidirectProduct.inl) := by
  refine fun hinj ↦ hM (eq_bot_iff.2 fun g hg ↦ ?_)
  have hcomm (B : cong x 1) : g.left * h.rescale g.right B = B * g.left := by
    refine mul_inv_eq_iff_eq_mul.1 (hinj ?_)
    have e : (SemidirectProduct.inl (g.left * h.rescale g.right B * g.left⁻¹) :
        cong x 1 ⋊[h.act] ℚˣ) = g * SemidirectProduct.inl B * g⁻¹ := by
      ext <;> simp [show h.rescale g.right B = h.act g.right B from rfl]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, e, map_mul, map_mul, map_inv,
      show QuotientGroup.mk' M g = 1 from (QuotientGroup.eq_one_iff g).2 hg, one_mul, inv_one,
      mul_one]
  have hent (r : R) : (g.left : SL(2, R)) 0 0 * (x * (algebraMap ℝ R (g.right : ℚ) * σ g.right r)) =
      x * r * (g.left : SL(2, R)) 1 1 := by
    have := congr_arg (fun A : cong x 1 ↦ (A : SL(2, R)) 0 1) (hcomm (upper x r))
    simp only [h.rescale_upper] at this
    simp [upper, Matrix.mul_apply] at this
    linear_combination this
  have h₁ := hent 1
  have h₂ := hent x
  rw [map_one] at h₁
  rw [h.map_self] at h₂
  have hd : (g.left : SL(2, R)) 1 1 ≠ 0 := fun h₀ ↦ by
    have := (mem_cong.1 g.left.2).2.2.2
    rw [h₀, pow_one, zero_sub, dvd_neg] at this
    exact h.not_isUnit (isUnit_of_dvd_one this)
  have hc : g.right = 1 := by
    have h₃ : x * x * (g.left : SL(2, R)) 1 1 * (algebraMap ℝ R (g.right : ℚ) - 1) = 0 := by
      linear_combination h₂ - (algebraMap ℝ R (g.right : ℚ) * x) * h₁
    have := (mul_eq_zero.1 h₃).resolve_left (mul_ne_zero (mul_ne_zero h.ne_zero h.ne_zero) hd)
    rw [sub_eq_zero, ← map_one (algebraMap ℝ R), (algebraMap ℝ R).injective.eq_iff] at this
    exact Units.val_eq_one.1 (Rat.cast_injective (this.trans Rat.cast_one.symm))
  have hg' : g = SemidirectProduct.inl g.left := by ext <;> simp [hc]
  rw [hg'] at hg ⊢
  rw [hinj (a₁ := g.left) (a₂ := 1) (by simpa using (QuotientGroup.eq_one_iff _).2 hg)]
  simp

/-- The semidirect product of `cong x 1` with the group of rescalings is an `R̃N`-group. -/
private theorem isRNTildeGroup [IsDomain R] : IsRNTildeGroup (cong x 1 ⋊[h.act] ℚˣ) := by
  refine .of_antitone h.series (antitone_nat_of_succ_le ?_) rfl ?_ ?_ fun M hM hMbot ↦ ?_
  · rintro (_ | m)
    · exact le_top
    · refine map_mono (comap_mono fun A hA ↦ ?_)
      have hdvd := pow_dvd_pow x (m + 1).le_succ
      obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_cong.1 hA
      exact mem_cong.2 ⟨hdvd.trans h₁, hdvd.trans h₂, hdvd.trans h₃, hdvd.trans h₄⟩
  · rintro (_ | m)
    · rw [series, series, zero_add, subgroupOf_self, ← MonoidHom.range_eq_map,
        SemidirectProduct.range_inl_eq_ker_rightHom]
      exact Group.Abelianization.commutator_le_ker _
    · rw [series, series, ← map_commutator]
      exact map_mono ((commutator_comap_le _ _).trans
        (comap_mono (commutator_cong_le m.succ_pos)))
  · refine eq_bot_iff.2 fun g hg ↦ ?_
    rw [mem_iInf] at hg
    obtain ⟨A, -, rfl⟩ := hg 1
    have hA (m : ℕ) : (A : SL(2, R)) ∈ cong x (m + 1) := by
      obtain ⟨B, hB, hBA⟩ := hg (m + 1)
      exact SemidirectProduct.inl_injective hBA ▸ hB
    have h₀ := fun m ↦ mem_cong.1 (hA m)
    rw [show A = 1 from ?_]
    · simp
    ext i j
    have h₁ := h.eq_zero_of_forall_pow_dvd fun m ↦ (h₀ m).1
    have h₂ := h.eq_zero_of_forall_pow_dvd fun m ↦ (h₀ m).2.1
    have h₃ := h.eq_zero_of_forall_pow_dvd fun m ↦ (h₀ m).2.2.1
    have h₄ := h.eq_zero_of_forall_pow_dvd fun m ↦ (h₀ m).2.2.2
    fin_cases i <;> fin_cases j <;> simp_all [sub_eq_zero]
  · obtain ⟨m, hm⟩ := h.exists_commutator_le_ker
      (π := (QuotientGroup.mk' M).comp SemidirectProduct.inl) (fun c A hA ↦ by
        rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hA ⊢
        rw [show h.rescale c A = h.act c A from rfl, SemidirectProduct.inl_aut, map_inv]
        exact hM.conj_mem _ hA _) (h.not_injective_of_ne_bot hMbot)
    refine ⟨m + 1, ?_⟩
    rw [series, ← map_commutator, map_le_iff_le_comap]
    simpa [← MonoidHom.comap_ker] using hm

end IsRescaling

end Quotients

section Ring

open Polynomial

/-- The real polynomials without rational roots. -/
private def noRatRoots : Submonoid ℝ[X] where
  carrier := {p | ∀ q : ℚ, p.eval (q : ℝ) ≠ 0}
  mul_mem' ha hb q := by simpa using ⟨ha q, hb q⟩
  one_mem' q := by simp

/-- A nonzero ideal of real polynomials which is stable under `p(X) ↦ p(2X)` contains a power of
`X`. -/
private theorem exists_X_pow_mem {J : Ideal ℝ[X]} (hJ : ∀ p ∈ J, p.comp (C 2 * X) ∈ J) {p : ℝ[X]}
    (hp : p ∈ J) (hp0 : p ≠ 0) : ∃ m, X ^ m ∈ J := by
  induction hn : p.support.card using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  subst hn
  have hcoeff (i : ℕ) : (p.comp (C 2 * X) - C (2 ^ p.natDegree) * p).coeff i =
      (2 ^ i - 2 ^ p.natDegree) * p.coeff i := by
    rw [coeff_sub, comp_C_mul_X_coeff, coeff_C_mul]
    ring
  by_cases hq : p.comp (C 2 * X) - C (2 ^ p.natDegree) * p = 0
  · have key {i : ℕ} (hi : i ∈ p.support) : i = p.natDegree := by
      have := hcoeff i
      rw [hq, coeff_zero, eq_comm, mul_eq_zero, or_iff_left (mem_support_iff.1 hi),
        sub_eq_zero] at this
      exact pow_right_injective₀ two_pos (by norm_num) this
    have hp' : C p.leadingCoeff * X ^ p.natDegree ∈ J := by
      rwa [C_mul_X_pow_eq_self (Finset.card_le_one.2 fun i hi j hj ↦ (key hi).trans (key hj).symm)]
    have := J.mul_mem_left (C p.leadingCoeff⁻¹) hp'
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hp0), C_1, one_mul] at this
    exact ⟨_, this⟩
  · refine ih _ (Finset.card_lt_card ?_) (J.sub_mem (hJ p hp) (J.mul_mem_left _ hp)) hq rfl
    refine (Finset.ssubset_iff_of_subset fun i hi ↦ ?_).2
      ⟨p.natDegree, natDegree_mem_support_of_ne_zero hp0, by
        rw [notMem_support_iff, hcoeff, sub_self, zero_mul]⟩
    rw [mem_support_iff, hcoeff] at hi
    exact mem_support_iff.2 (right_ne_zero_of_mul hi)

/-- The rational functions without poles at the rational numbers. -/
private abbrev RegularRatFunc : Type := Localization noRatRoots

private theorem isDomain_regularRatFunc : IsDomain RegularRatFunc :=
  IsLocalization.isDomain_localization fun p hp ↦ mem_nonZeroDivisors_of_ne_zero fun h ↦
    hp 0 (by simp [h])

/-- Evaluation at a rational number. -/
private noncomputable def evalAt (q : ℚ) : RegularRatFunc →+* ℝ :=
  IsLocalization.lift (M := noRatRoots) (g := evalRingHom (q : ℝ)) fun s ↦ (s.2 q).isUnit

private theorem evalAt_algebraMap (q : ℚ) (p : ℝ[X]) :
    evalAt q (algebraMap ℝ[X] RegularRatFunc p) = p.eval (q : ℝ) :=
  IsLocalization.lift_eq _ _

private theorem evalAt_algebraMap_real (q : ℚ) (t : ℝ) :
    evalAt q (algebraMap ℝ RegularRatFunc t) = t := by
  rw [IsScalarTower.algebraMap_apply ℝ ℝ[X] RegularRatFunc, evalAt_algebraMap, algebraMap_eq,
    eval_C]

private theorem isUnit_of_evalAt_ne_zero {r : RegularRatFunc} (hr : ∀ q, evalAt q r ≠ 0) :
    IsUnit r := by
  obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq noRatRoots r
  have hs := IsLocalization.mk'_spec RegularRatFunc p s
  have hp : p ∈ noRatRoots := fun q ↦ by
    rw [← evalAt_algebraMap, ← hs, map_mul, evalAt_algebraMap]
    exact mul_ne_zero (hr q) (s.2 q)
  have := IsLocalization.map_units RegularRatFunc ⟨p, hp⟩
  rw [← hs] at this
  exact isUnit_of_mul_isUnit_left this

/-- Rescaling of the variable. -/
private noncomputable def scaleHom (c : ℚˣ) : RegularRatFunc →ₐ[ℝ] RegularRatFunc :=
  IsLocalization.liftAlgHom (M := noRatRoots)
    (f := (IsScalarTower.toAlgHom ℝ ℝ[X] RegularRatFunc).comp (aeval (C ((c : ℚ) : ℝ) * X))) fun s ↦
      IsLocalization.map_units RegularRatFunc (⟨s.1.comp (C ((c : ℚ) : ℝ) * X), fun q ↦ by
        simpa [eval_comp] using s.2 (c * q)⟩ : noRatRoots)

private theorem scaleHom_algebraMap (c : ℚˣ) (p : ℝ[X]) :
    scaleHom c (algebraMap ℝ[X] RegularRatFunc p) =
      algebraMap ℝ[X] RegularRatFunc (p.comp (C ((c : ℚ) : ℝ) * X)) :=
  IsLocalization.lift_eq _ _

private theorem scaleHom_X (c : ℚˣ) : scaleHom c (algebraMap ℝ[X] RegularRatFunc X) =
    algebraMap ℝ RegularRatFunc (c : ℚ) * algebraMap ℝ[X] RegularRatFunc X := by
  rw [scaleHom_algebraMap, X_comp, map_mul]
  rfl

private theorem algHom_ext_X {f g : RegularRatFunc →ₐ[ℝ] RegularRatFunc}
    (h : f (algebraMap ℝ[X] RegularRatFunc X) = g (algebraMap ℝ[X] RegularRatFunc X)) : f = g := by
  have : f.comp (IsScalarTower.toAlgHom ℝ ℝ[X] RegularRatFunc) =
      g.comp (IsScalarTower.toAlgHom ℝ ℝ[X] RegularRatFunc) := Polynomial.algHom_ext h
  exact AlgHom.toRingHom_injective (IsLocalization.ringHom_ext noRatRoots
    (RingHom.ext fun p ↦ DFunLike.congr_fun this p))

/-- Rescaling of the variable, as an action. -/
private noncomputable def scale : ℚˣ →* (RegularRatFunc →ₐ[ℝ] RegularRatFunc) where
  toFun := scaleHom
  map_one' := algHom_ext_X (by simp [scaleHom_X])
  map_mul' c d := algHom_ext_X (by simp [scaleHom_X, mul_left_comm, mul_assoc])

private theorem isRescaling_X : IsRescaling (algebraMap ℝ[X] RegularRatFunc X) scale where
  map_self := scaleHom_X
  ne_zero h := by simpa [evalAt_algebraMap] using congr_arg (evalAt 1) h
  not_isUnit h := by simpa [evalAt_algebraMap] using (h.map (evalAt 0)).ne_zero
  exists_forall_isUnit {n a b} hab := by
    have hroot (i : Fin n) (q : ℚ) :
        {t : ℝ | evalAt q (a i) + t * evalAt q (b i) = 0}.Countable := by
      refine Set.Subsingleton.countable fun t ht t' ht' ↦ ?_
      rw [Set.mem_ofPred_eq] at ht ht'
      have h₁ : (t - t') * evalAt q (b i) = 0 := by linear_combination ht - ht'
      refine sub_eq_zero.1 ((mul_eq_zero.1 h₁).resolve_right fun h₂ ↦ ?_)
      obtain ⟨u, v, huv⟩ := hab i
      have h₃ := congr_arg (evalAt q) huv
      have h₄ : evalAt q (a i) = 0 := by linear_combination ht - t * h₂
      simp [h₂, h₄] at h₃
    by_contra! H
    refine Cardinal.not_countable_real
      (((Set.countable_iUnion fun i ↦ Set.countable_iUnion (hroot i)).insert 0).mono fun t _ ↦ ?_)
    refine (eq_or_ne t 0).imp id fun ht ↦ ?_
    obtain ⟨i, hi⟩ := H t ht
    by_contra hq
    refine hi (isUnit_of_evalAt_ne_zero fun q hq' ↦ hq (Set.mem_iUnion₂.2 ⟨i, q, ?_⟩))
    rwa [map_add, map_mul, evalAt_algebraMap_real] at hq'
  exists_pow_mem {J} hJ h := by
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq noRatRoots f
    have hp : algebraMap ℝ[X] RegularRatFunc p ∈ J := by
      rw [← IsLocalization.mk'_spec RegularRatFunc p s]
      exact J.mul_mem_right _ hf
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact hf0 (IsLocalization.mk'_zero s)
    obtain ⟨m, hm⟩ := exists_X_pow_mem (J := J.comap (algebraMap ℝ[X] RegularRatFunc))
      (fun p hp ↦ by
        simpa [scale, scaleHom_algebraMap] using h (Units.mk0 2 two_ne_zero) _ hp) hp hp0
    exact ⟨m, by simpa using hm⟩

end Ring

/--
**Normal subgroups of `R̃N`-groups need not be `R̃N`-groups.** There are a group `G` whose quotients
are all `RN`-groups and a normal subgroup of `G` with a quotient which is not an `RN`-group, so
Kourovka Problem 8.17 has a negative answer. That answer is credited to J. S. Wilson; the Lean proof
uses a counterexample derived here.

Source: J. S. Wilson, On normal subgroups of SI-bar-groups, Arch. Math. 25 (1974), 574-577, §1
Theorem (p. 574) (not read; unverified), https://doi.org/10.1007/BF01238728; Kourovka Notebook, 21st
issue, Archive of Solved Problems, Problem 8.17 (not read; unverified).
-/
public theorem rnTildeClosedUnderNormalSubgroups_refuted :
    ¬ rnTildeClosedUnderNormalSubgroups := by
  intro h
  have := isDomain_regularRatFunc
  refine not_isRNTildeGroup_cong (f := evalAt 1) (by simp [evalAt_algebraMap])
    (evalAt_algebraMap_real 1)
    (φ := (MonoidHom.ofInjective SemidirectProduct.inl_injective).symm.toMonoidHom)
    (MulEquiv.surjective _) (h _ isRescaling_X.isRNTildeGroup SemidirectProduct.inl.range ?_)
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]
  infer_instance

end MathlibExt.GroupTheory.RNTildeGroupNormalSubgroupKourovka8Problem17Wanted
