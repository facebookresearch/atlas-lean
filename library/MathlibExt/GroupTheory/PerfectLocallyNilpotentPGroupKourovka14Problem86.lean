/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Nilpotent

import Mathlib.Combinatorics.Hindman
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Schreier

/-!
# Perfect locally nilpotent `p`-groups (Kourovka Notebook Problem 14.86)

An infinite locally nilpotent `p`-group that coincides with its commutator subgroup has a proper
subgroup that is not nilpotent. This is a Lean proof of the statement below, which answers a
question of J. Wiegold in the negative.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 14.86 (J.
Wiegold) (not read; unverified). UnsolvedMath record UM-00701071 (`KOU-14.86`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Locally nilpotent means that every finitely generated subgroup is nilpotent, and a `p`-group is a
group all of whose elements have `p`-power order (`IsPGroup`). The target asks for such a group for
some prime `p`, so its refutation covers every prime. Groups are taken in `Type`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PerfectLocallyNilpotentPGroupKourovka14Problem86Wanted

open Subgroup
open scoped commutatorElement

/-- A group is locally nilpotent if every finitely generated subgroup is nilpotent. -/
def IsLocallyNilpotent (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Group.IsNilpotent H

/-- **Kourovka 14.86: perfect locally nilpotent $p$-groups with nilpotent proper subgroups.** The
proposition that for some prime $p$ there is an infinite locally nilpotent $p$-group $G$ (every
element of $G$ has order a power of $p$) such that $G = [G, G]$ and every proper subgroup of $G$
is nilpotent. -/
def perfectLocallyNilpotentPGroupWithNilpotentProperSubgroups : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ (G : Type) (_ : Group G), Infinite G ∧ IsPGroup p G ∧
    IsLocallyNilpotent G ∧ commutator G = ⊤ ∧ ∀ H : Subgroup G, H ≠ ⊤ → Group.IsNilpotent H

/-! ### Filtrations of a group and their twists by an endomorphism -/

section Filtration

variable {E : Type*} [Group E]

/-- A decreasing sequence of subgroups in which commutators add levels. -/
private structure Filtration (E : Type*) [Group E] where
  level : ℕ → Subgroup E
  succ_le : ∀ s, level (s + 1) ≤ level s
  comm_mem : ∀ {s t : ℕ} {x y : E}, x ∈ level s → y ∈ level t → ⁅x, y⁆ ∈ level (s + t)

private theorem Filtration.le_zero (B : Filtration E) (s : ℕ) : B.level s ≤ B.level 0 := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => exact (B.succ_le s).trans ih

private theorem Filtration.conj_mem (B : Filtration E) {s : ℕ} {x y : E} (hx : x ∈ B.level 0)
    (hy : y ∈ B.level s) : x * y * x⁻¹ ∈ B.level s := by
  have h : ⁅x, y⁆ ∈ B.level s := by simpa using B.comm_mem hx hy
  simpa [commutatorElement_def] using mul_mem h hy

private theorem Filtration.conj_mem' (B : Filtration E) {s : ℕ} {x y : E} (hx : x ∈ B.level 0)
    (hy : y ∈ B.level s) : x⁻¹ * y * x ∈ B.level s := by
  simpa using B.conj_mem (inv_mem hx) hy

/-- The filtration of the elements `f` for which `f⁻¹ * τ f` lies one level deeper than `f`. -/
private def Filtration.twist (B : Filtration E) (τ : E →* E) : Filtration E where
  level s :=
    { carrier := {f | f ∈ B.level s ∧ f⁻¹ * τ f ∈ B.level (s + 1)}
      mul_mem' := by
        rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
        refine ⟨mul_mem hf hg, ?_⟩
        have h := mul_mem (B.conj_mem' (B.le_zero s hg) hf') hg'
        simpa [mul_assoc] using h
      one_mem' := by simp
      inv_mem' := by
        rintro f ⟨hf, hf'⟩
        refine ⟨inv_mem hf, ?_⟩
        have h := B.conj_mem (B.le_zero s hf) (inv_mem hf')
        simpa [mul_assoc] using h }
  succ_le s := fun _ hf ↦ ⟨B.succ_le s hf.1, B.succ_le (s + 1) hf.2⟩
  comm_mem := by
    rintro s t x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨B.comm_mem hx hy, ?_⟩
    have hx0 := B.le_zero s hx
    have hy0 := B.le_zero t hy
    have hxy0 : ⁅x, y⁆ ∈ B.level 0 := B.le_zero _ (B.comm_mem hx hy)
    have hτx : τ x ∈ B.level s := by simpa using mul_mem hx (B.succ_le s hx')
    have h1 : ⁅x⁻¹ * τ x, y⁆ ∈ B.level (s + t + 1) := by
      have := B.comm_mem hx' hy
      rwa [Nat.add_right_comm] at this
    have h2 : ⁅τ x, y⁻¹ * τ y⁆ ∈ B.level (s + t + 1) := by
      have := B.comm_mem hτx hy'
      rwa [← Nat.add_assoc] at this
    have h := mul_mem (B.conj_mem' hxy0 (B.conj_mem hx0 h1)) (B.conj_mem hy0 h2)
    have e : ⁅x, y⁆⁻¹ * (x * ⁅x⁻¹ * τ x, y⁆ * x⁻¹) * ⁅x, y⁆ * (y * ⁅τ x, y⁻¹ * τ y⁆ * y⁻¹) =
        ⁅x, y⁆⁻¹ * τ ⁅x, y⁆ := by
      simp only [commutatorElement_def, map_mul, map_inv]
      group
    rwa [e] at h

end Filtration

/-! ### Cubes of functions into a nilpotent group -/

section Cube

variable {G M : Type*} [Group G] [Group M]

private theorem commutator_lowerCentralSeries_le (N : Subgroup G) [N.Normal] (i j : ℕ) :
    ⁅N.lowerCentralSeries i, N.lowerCentralSeries j⁆ ≤ N.lowerCentralSeries (i + j + 1) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    set K := N.lowerCentralSeries (i + (j + 1) + 1) with hK
    have hK' : ∀ {A B C : Subgroup G}, ⁅⁅A, B⁆, C⁆ ≤ K →
        ⁅⁅A.map (QuotientGroup.mk' K), B.map (QuotientGroup.mk' K)⁆,
          C.map (QuotientGroup.mk' K)⁆ = ⊥ := by
      intro A B C h
      rw [← map_commutator, ← map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
      exact h
    have h1 : ⁅⁅N, N.lowerCentralSeries i⁆, N.lowerCentralSeries j⁆ ≤ K := by
      rw [commutator_comm N, ← lowerCentralSeries_succ]
      exact (ih (i + 1)).trans_eq (by rw [hK]; congr 1; omega)
    have h2 : ⁅⁅N.lowerCentralSeries i, N.lowerCentralSeries j⁆, N⁆ ≤ K :=
      commutator_mono (ih i) le_rfl
    have h3 := commutator_commutator_eq_bot_of_rotate (hK' h1) (hK' h2)
    rw [← map_commutator, ← map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h3
    rw [commutator_comm, lowerCentralSeries_succ]
    exact h3

/-- The filtration of the functions with values in the terms of the lower central series of `N`,
where levels `0` and `1` are both the functions with values in `N`. -/
private def pointwise (N : Subgroup G) [N.Normal] : Filtration (M → G) where
  level s := Subgroup.pi Set.univ fun _ ↦ N.lowerCentralSeries (s - 1)
  succ_le s := fun _ hf m hm ↦ N.lowerCentralSeries_antitone (by omega) (hf m hm)
  comm_mem := by
    intro s t x y hx hy m hm
    have h := commutator_mem_commutator (hx m hm) (hy m hm)
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact N.lowerCentralSeries_antitone (by omega)
        (commutator_lowerCentralSeries_le N _ _ h)
    · exact N.lowerCentralSeries_antitone (by omega)
        (commutator_lowerCentralSeries_le N _ _ h)

/-- Translation of functions by `y` on the left of the argument. -/
private def shift (y : M) : (M → G) →* (M → G) where
  toFun f z := f (y * z)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The filtration of functions obtained from `pointwise N` by twisting with the translations by the
entries of a list. -/
private def cube (N : Subgroup G) [N.Normal] : List M → Filtration (M → G)
  | [] => pointwise N
  | y :: l => (cube N l).twist (shift y)

private theorem const_mem_cube (N : Subgroup G) [N.Normal] {g : G} (hg : g ∈ N) {s : ℕ}
    (hs : s ≤ 1) (l : List M) : (fun _ ↦ g) ∈ (cube N l).level s := by
  induction l with
  | nil =>
    intro m _
    have : s - 1 = 0 := by omega
    simpa [this] using hg
  | cons y l ih =>
    refine ⟨ih, ?_⟩
    have : (fun _ : M ↦ g)⁻¹ * shift y (fun _ ↦ g) = 1 := by
      funext z
      simp [shift]
    rw [this]
    exact one_mem _

private theorem hom_mem_cube (N : Subgroup G) [N.Normal] (π : M →* G) (hπ : ∀ m, π m ∈ N)
    (l : List M) : ⇑π ∈ (cube N l).level 0 := by
  induction l with
  | nil => exact fun m _ ↦ hπ m
  | cons y l ih =>
    refine ⟨ih, ?_⟩
    have h := (cube N l).conj_mem' ih (const_mem_cube N (hπ y) le_rfl l)
    convert h using 1
    funext z
    simp [shift, mul_assoc]

/-- A function at level `s` of a cube filtration that is `1` at the products of all nonempty
sublists takes a value at `1` in a term of the lower central series that grows with the list. -/
private theorem corner (N : Subgroup G) [N.Normal] (l : List M) : ∀ (s : ℕ) (f : M → G),
    f ∈ (cube N l).level s → (∀ l' : List M, l'.Sublist l → l' ≠ [] → f l'.prod = 1) →
    f 1 ∈ N.lowerCentralSeries (s + l.length - 1) := by
  induction l with
  | nil => exact fun s f hf _ ↦ hf 1 (Set.mem_univ _)
  | cons y l ih =>
    rintro s f ⟨-, hf'⟩ h
    have h1 := ih (s + 1) (f⁻¹ * shift y f) hf' fun l' hl' hne ↦ by
      have e1 := h l' (hl'.cons y) hne
      have e2 := h (y :: l') (hl'.cons_cons y) (by simp)
      rw [List.prod_cons] at e2
      simp [shift, e1, e2]
    have e : f y = 1 := by simpa using h [y] (by simp) (by simp)
    have e' : (f⁻¹ * shift y f) 1 = (f 1)⁻¹ := by simp [shift, e]
    rw [e', inv_mem_iff] at h1
    rw [List.length_cons]
    exact (by omega : s + 1 + l.length - 1 = s + (l.length + 1) - 1) ▸ h1

private theorem FP_of_sublist (n : ℕ) : ∀ (a : Stream' M) (l : List M),
    l.Sublist (a.take n) → l ≠ [] → Hindman.FP a l.prod := by
  induction n with
  | zero =>
    intro a l hl hne
    simp only [Stream'.take_zero, List.sublist_nil] at hl
    exact absurd hl hne
  | succ n ih =>
    intro a l hl hne
    rw [Stream'.take_succ] at hl
    cases hl with
    | cons _ hl => exact Hindman.FP.of_tail _ _ (ih _ _ hl hne)
    | cons_cons _ hl =>
      rename_i l'
      rw [List.prod_cons]
      by_cases h : l' = []
      · subst h
        simpa using Hindman.FP.head a
      · exact Hindman.FP.cons _ _ (ih _ _ hl h)

/-- A function at level `0` of every cube filtration of a nilpotent normal subgroup that is `1` at
all finite products of a sequence is `1` at `1`. -/
private theorem eq_at_one (N : Subgroup G) [N.Normal] {k : ℕ} (hk : N.lowerCentralSeries k = ⊥)
    {f : M → G} (hf : ∀ l, f ∈ (cube N l).level 0) (a : Stream' M)
    (ha : ∀ m, Hindman.FP a m → f m = 1) : f 1 = 1 := by
  have h := corner N (a.take (k + 1)) 0 f (hf _) fun l' hl' hne ↦
    ha _ (FP_of_sublist _ _ _ hl' hne)
  rw [Stream'.length_take] at h
  have e : 0 + (k + 1) - 1 = k := by omega
  rwa [e, hk, mem_bot] at h

end Cube

/-! ### Finiteness of torsion nilpotent groups -/

section Torsion

variable {G : Type*} [Group G]

open scoped IsMulCommutative in
/-- A finitely generated nilpotent group all of whose elements have finite order is finite. -/
private theorem finite_of_nilpotent_torsion (H : Type*) [Group H] [Group.IsNilpotent H]
    (hfg : Group.FG H) (ht : ∀ x : H, IsOfFinOrder x) : Finite H := by
  revert hfg ht
  refine Group.nilpotent_center_quotient_ind
    (P := fun H _ _ ↦ Group.FG H → (∀ x : H, IsOfFinOrder x) → Finite H) H ?_ ?_
  · intro H _ _ _ _
    infer_instance
  · intro H _ _ ih hfg ht
    have : Finite (H ⧸ center H) := ih inferInstance fun x ↦ by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
      exact (QuotientGroup.mk' (center H)).isOfFinOrder (ht y)
    have : (center H).FiniteIndex := finiteIndex_of_finite_quotient
    have : Finite (center H) := CommGroup.finite_of_fg_isMulTorsion _ fun x ↦
      Submonoid.isOfFinOrder_coe.mp (ht x)
    exact Finite.of_equiv _ (groupEquivQuotientProdSubgroup (s := center H)).symm

private theorem commute_mk {K : Subgroup G} [K.Normal] {x y : G} (h : ⁅x, y⁆ ∈ K) :
    Commute (x : G ⧸ K) (y : G ⧸ K) := by
  rw [← commutatorElement_eq_one_iff_commute]
  exact (QuotientGroup.eq_one_iff _).mpr h

private theorem mul_pow_mem {K : Subgroup G} [K.Normal] {x y : G} {q : ℕ} (h : ⁅x, y⁆ ∈ K)
    (hx : x ^ q ∈ K) (hy : y ^ q ∈ K) : (x * y) ^ q ∈ K := by
  rw [← QuotientGroup.eq_one_iff] at hx hy ⊢
  rw [QuotientGroup.mk_pow] at hx hy ⊢
  rw [QuotientGroup.mk_mul, (commute_mk h).mul_pow, hx, hy, one_mul]

private theorem pow_mem_succ (N : Subgroup G) [N.Normal] {T : Set G} (hT : closure T = N)
    {q : ℕ} (hTq : ∀ t ∈ T, t ^ q = 1) (i : ℕ) :
    ∀ x ∈ N.lowerCentralSeries i, x ^ q ∈ N.lowerCentralSeries (i + 1) := by
  induction i with
  | zero =>
    intro x hx
    rw [lowerCentralSeries_zero, ← hT] at hx
    induction hx using closure_induction with
    | mem x hx => rw [hTq x hx]; exact one_mem _
    | one => rw [one_pow]; exact one_mem _
    | mul x y hx hy ihx ihy =>
      rw [hT] at hx hy
      exact mul_pow_mem (commutator_mem_commutator hx hy) ihx ihy
    | inv x _ ihx => rw [inv_pow]; exact inv_mem ihx
  | succ i ih =>
    intro x hx
    rw [lowerCentralSeries_succ, Subgroup.commutator_def] at hx
    induction hx using closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      have h1 : ⁅a ^ q, b⁆ ∈ N.lowerCentralSeries (i + 1 + 1) :=
        commutator_mem_commutator (ih a ha) hb
      have h2 : ⁅⁅a, b⁆, a⁆ ∈ N.lowerCentralSeries (i + 1 + 1) :=
        commutator_mem_commutator (commutator_mem_commutator ha hb)
          (N.lowerCentralSeries_le_self i ha)
      set K := N.lowerCentralSeries (i + 1 + 1)
      have h3 : Commute (QuotientGroup.mk' K a) ⁅QuotientGroup.mk' K a, QuotientGroup.mk' K b⁆ := by
        rw [← map_commutatorElement]
        exact (commute_mk h2).symm
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply] at h1 ⊢
      rwa [map_commutatorElement, map_pow, ← h3.commutatorElement_pow_left,
        ← map_commutatorElement, ← map_pow] at h1
    | one => rw [one_pow]; exact one_mem _
    | mul x y hx hy ihx ihy =>
      rw [← Subgroup.commutator_def, ← lowerCentralSeries_succ] at hx hy
      exact mul_pow_mem (commutator_mem_commutator hx (N.lowerCentralSeries_le_self _ hy)) ihx ihy
    | inv x _ ihx => rw [inv_pow]; exact inv_mem ihx

/-- A nilpotent normal subgroup generated by elements with a common exponent has finite exponent. -/
private theorem exists_exponent (N : Subgroup G) [N.Normal] {k : ℕ}
    (hk : N.lowerCentralSeries k = ⊥) (T : Set G) (hT : closure T = N) {q : ℕ} (hq : 0 < q)
    (hTq : ∀ t ∈ T, t ^ q = 1) : ∃ e, 0 < e ∧ ∀ x ∈ N, x ^ e = 1 := by
  have h : ∀ i, ∀ x ∈ N, x ^ q ^ i ∈ N.lowerCentralSeries i := by
    intro i
    induction i with
    | zero => intro x hx; simpa using hx
    | succ i ih =>
      intro x hx
      rw [pow_succ, pow_mul]
      exact pow_mem_succ N hT hTq i _ (ih x hx)
  exact ⟨q ^ k, pow_pos hq k, fun x hx ↦ by simpa [hk] using h k x hx⟩

end Torsion

/-! ### Avoiding an element along a finite-products set -/

section Avoid

variable {G M J : Type*} [Group G] [Group M] [Finite J]

/-- Let `N` be a nilpotent normal subgroup of finite exponent, let finitely many homomorphisms take
values in `N`, let `X` be a finite subset of `N`, and let `w ∈ N` lie outside the subgroup generated
by `X`. Every sequence has a finite product whose images together with `X` still generate a subgroup
without `w`. -/
private theorem exists_FP_notMem (N : Subgroup G) [N.Normal] {k : ℕ}
    (hk : N.lowerCentralSeries k = ⊥) {e : ℕ} (he : 0 < e) (hexp : ∀ x ∈ N, x ^ e = 1)
    (π : J → M →* G) (hπ : ∀ j m, π j m ∈ N) {X : Set G} (hX : X.Finite) (hXN : X ⊆ N) {w : G}
    (hw : w ∈ N) (hwX : w ∉ closure X) (a : Stream' M) :
    ∃ m, Hindman.FP a m ∧ w ∉ closure (X ∪ Set.range fun j ↦ π j m) := by
  by_contra! hcon
  set Y : Set (M → G) := (fun g _ ↦ g) '' X ∪ Set.range fun j ↦ ⇑(π j) with hY
  have hcube : ∀ l, ∀ f ∈ closure Y, f ∈ (cube N l).level 0 := by
    intro l
    change closure Y ≤ _
    rw [closure_le]
    rintro _ (⟨g, hg, rfl⟩ | ⟨j, rfl⟩)
    · exact const_mem_cube N (hXN hg) zero_le_one l
    · exact hom_mem_cube N (π j) (hπ j) l
  have hmem : closure Y ≤ Subgroup.pi Set.univ fun _ ↦ N := hcube []
  have hev : ∀ m, (closure Y).map (Pi.evalMonoidHom (fun _ ↦ G) m) =
      closure (X ∪ Set.range fun j ↦ π j m) := by
    intro m
    rw [MonoidHom.map_closure, hY, Set.image_union, Set.image_image, ← Set.range_comp]
    simp [Function.comp_def]
  have hfin : Finite (closure Y) := by
    have : Group.IsNilpotent (closure Y) := by
      refine isNilpotent_of_lowerCentralSeries_eq_bot (n := k) (eq_bot_iff.mpr ?_)
      refine ((lowerCentralSeries_mono k hmem).trans (lowerCentralSeries_pi_le _ k)).trans ?_
      intro f hf
      rw [mem_bot]
      funext m
      simpa [hk] using hf m (Set.mem_univ m)
    refine finite_of_nilpotent_torsion _ ?_ fun f ↦ ?_
    · exact (Group.fg_iff_subgroup_fg _).mpr
        ((Subgroup.fg_iff _).mpr ⟨Y, rfl, (hX.image _).union (Set.finite_range _)⟩)
    · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨e, he, ?_⟩
      ext m
      simpa using hexp _ (hmem f.2 m (Set.mem_univ m))
  obtain ⟨_, ⟨f, rfl⟩, b, hb⟩ := Hindman.FP_partition_regular a
    (Set.range fun f : closure Y ↦ {m | f.1 m = w}) (Set.finite_range _) fun m hm ↦ by
      have h := hcon m hm
      rw [← hev m] at h
      obtain ⟨f, hf, hfm⟩ := h
      exact ⟨_, ⟨⟨f, hf⟩, rfl⟩, hfm⟩
  have h1 : ((fun _ ↦ w)⁻¹ * f.1 : M → G) 1 = 1 := by
    refine eq_at_one N hk (fun l ↦ mul_mem (inv_mem ?_) (hcube l _ f.2)) b fun m hm ↦ ?_
    · exact const_mem_cube N hw zero_le_one l
    · have : f.1 m = w := hb m hm
      simp [this]
  have h2 : f.1 1 = w := by
    have h1' : w⁻¹ * f.1 1 = 1 := h1
    exact (inv_mul_eq_one.mp h1').symm
  have h3 : f.1 1 ∈ closure (X ∪ Set.range fun j ↦ π j 1) := by
    rw [← hev 1]
    exact mem_map_of_mem _ f.2
  rw [h2] at h3
  refine hwX ((closure_le _).mpr ?_ h3)
  rintro x (hx | ⟨j, rfl⟩)
  · exact subset_closure hx
  · simp

/-- If every finite set of left factors can be continued inside `P`, then `P` contains all finite
products of some sequence. -/
private theorem exists_stream (P : M → Prop)
    (h : ∀ T : Set M, T.Finite → ∃ a, ∀ s ∈ T, P (s * a)) :
    ∃ a : Stream' M, ∀ m, Hindman.FP a m → P m := by
  classical
  choose g hg using fun T : Finset M ↦ h T T.finite_toSet
  let T : ℕ → Finset M := fun n ↦ Nat.rec {1} (fun _ T ↦ T ∪ T.image (· * g T)) n
  have hT : ∀ n, T (n + 1) = T n ∪ (T n).image (· * g (T n)) := fun n ↦ rfl
  let a : Stream' M := fun n ↦ g (T n)
  have key : ∀ (b : Stream' M) (m : M), Hindman.FP b m → ∀ n, b = a.drop n → ∀ s ∈ T n,
      P (s * m) := by
    intro b m hm
    induction hm with
    | head b =>
      rintro n rfl s hs
      have : (a.drop n).head = g (T n) := by rw [Stream'.head_drop]; rfl
      rw [this]
      exact hg _ s hs
    | of_tail b m _ ih =>
      rintro n rfl s hs
      refine ih (n + 1) (Stream'.tail_drop' ..) s ?_
      rw [hT]
      exact Finset.mem_union_left _ hs
    | cons b m _ ih =>
      rintro n rfl s hs
      have : (a.drop n).head = g (T n) := by rw [Stream'.head_drop]; rfl
      rw [this, ← mul_assoc]
      refine ih (n + 1) (Stream'.tail_drop' ..) _ ?_
      rw [hT]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
  refine ⟨a, fun m hm ↦ ?_⟩
  simpa using key a m hm 0 rfl 1 (by simp [T])

/-- A subgroup whose intersection with `N` has infinite index in `N` misses all finite products of
some sequence in `N`. -/
private theorem exists_stream_of_relIndex (L N : Subgroup G) (h : L.relIndex N = 0) :
    ∃ a : Stream' N, ∀ m, Hindman.FP a m → (m : G) ∉ L := by
  refine exists_stream (fun m : N ↦ (m : G) ∉ L) fun T hT ↦ ?_
  by_contra! hcon
  have hinf : Infinite (N ⧸ L.subgroupOf N) := by
    rw [← not_finite_iff_infinite]
    intro hf
    exact (L.subgroupOf N).index_ne_zero_of_finite h
  have hfin : (Set.univ : Set (N ⧸ L.subgroupOf N)) ⊆
      (fun s : N ↦ ((s⁻¹ : N) : N ⧸ L.subgroupOf N)) '' T := by
    intro x _
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨s, hs, hsy⟩ := hcon y
    refine ⟨s, hs, ?_⟩
    rw [QuotientGroup.eq]
    simpa [mem_subgroupOf] using hsy
  exact Set.infinite_univ ((hT.image _).subset hfin)

end Avoid

/-! ### Iterated commutators along a sequence -/

section Iterated

variable {G : Type*} [Group G]

/-- The left-normed commutator of `u 0, …, u n`. -/
private def iter (u : ℕ → G) : ℕ → G
  | 0 => u 0
  | n + 1 => ⁅iter u n, u (n + 1)⁆

private theorem iter_mem (H : Subgroup G) (u : ℕ → G) (n : ℕ) (hu : ∀ i ≤ n, u i ∈ H) :
    iter u n ∈ H.lowerCentralSeries n := by
  induction n with
  | zero => exact hu 0 le_rfl
  | succ n ih =>
    exact commutator_mem_commutator (ih fun i hi ↦ hu i (by omega)) (hu (n + 1) le_rfl)

private theorem iter_congr {u v : ℕ → G} {n : ℕ} (h : ∀ i ≤ n, u i = v i) :
    iter u n = iter v n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => rw [iter, iter, ih fun i hi ↦ h i (by omega), h (n + 1) le_rfl]

private theorem commute_commutator {a x y : G} (hx : Commute a x)
    (hy : Commute a y) : Commute a ⁅x, y⁆ :=
  ((hx.mul_right hy).mul_right hx.inv_right).mul_right hy.inv_right

private theorem commutator_mul_mul {x y a b : G} (hxy : Commute x y) (hxb : Commute x b)
    (hay : Commute a y) (hab : Commute a b) : ⁅x * y, a * b⁆ = ⁅x, a⁆ * ⁅y, b⁆ := by
  have h1 : ⁅y, a * b⁆ = ⁅y, b⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj, hay.symm.commutator_eq, one_mul,
      (commute_commutator hay hab).eq, mul_inv_cancel_right]
  have h2 : ⁅x, a * b⁆ = ⁅x, a⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj, hxb.commutator_eq, mul_one, mul_inv_cancel_right]
  rw [commutatorElement_mul_left_eq_conj_mul, h1, h2, (commute_commutator hxy hxb).eq,
    mul_inv_cancel_right]
  exact (commute_commutator (commute_commutator hxy hxb).symm
    (commute_commutator hay hab).symm).eq

private theorem iter_mul {u v : ℕ → G} {n : ℕ}
    (h : ∀ i ≤ n, ∀ j ≤ n, Commute (u i) (v j)) : iter (u * v) n = iter u n * iter v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hu : ∀ x ∈ closure (u '' Set.Iic (n + 1)), ∀ y ∈ closure (v '' Set.Iic (n + 1)),
        Commute x y := by
      have h' : closure (u '' Set.Iic (n + 1)) ≤ centralizer (closure (v '' Set.Iic (n + 1))) := by
        rw [centralizer_closure, closure_le]
        rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
        exact (h i hi j hj).symm
      exact fun x hx y hy ↦ (h' hx y hy).symm
    have hiu : iter u n ∈ closure (u '' Set.Iic (n + 1)) :=
      lowerCentralSeries_le_self _ n (iter_mem _ u n fun i hi ↦
        subset_closure ⟨i, Set.mem_Iic.mpr (by omega), rfl⟩)
    have hiv : iter v n ∈ closure (v '' Set.Iic (n + 1)) :=
      lowerCentralSeries_le_self _ n (iter_mem _ v n fun i hi ↦
        subset_closure ⟨i, Set.mem_Iic.mpr (by omega), rfl⟩)
    have hsu : u (n + 1) ∈ closure (u '' Set.Iic (n + 1)) :=
      subset_closure ⟨n + 1, Set.mem_Iic.mpr le_rfl, rfl⟩
    have hsv : v (n + 1) ∈ closure (v '' Set.Iic (n + 1)) :=
      subset_closure ⟨n + 1, Set.mem_Iic.mpr le_rfl, rfl⟩
    rw [iter, iter, iter, ih fun i hi j hj ↦ h i (by omega) j (by omega), Pi.mul_apply]
    exact commutator_mul_mul (hu _ hiu _ hiv) (hu _ hiu _ hsv) (hu _ hsu _ hiv) (hu _ hsu _ hsv)

private theorem map_iter {K : Type*} [Group K] (f : G →* K) (u : ℕ → G) (n : ℕ) :
    f (iter u n) = iter (fun i ↦ f (u i)) n :=
  Nat.rec rfl (fun _ ih ↦ by rw [iter, iter, map_commutatorElement, ih]) n

/-- The terms of the lower central series are generated by left-normed commutators. -/
private theorem lowerCentralSeries_eq_closure_iter (H : Subgroup G) (n : ℕ) :
    H.lowerCentralSeries n = closure {x | ∃ u : ℕ → G, (∀ i, u i ∈ H) ∧ iter u n = x} := by
  refine le_antisymm ?_ ((closure_le _).mpr ?_)
  · induction n with
    | zero => exact fun x hx ↦ subset_closure ⟨fun _ ↦ x, fun _ ↦ hx, rfl⟩
    | succ n ih =>
      set C := closure {x | ∃ u : ℕ → G, (∀ i, u i ∈ H) ∧ iter u (n + 1) = x}
      have hC : ∀ g ∈ H, ∀ x ∈ C, g * x * g⁻¹ ∈ C := by
        intro g hg x hx
        have h : C ≤ C.comap (MulAut.conj g).toMonoidHom := by
          rw [closure_le]
          rintro _ ⟨u, hu, rfl⟩
          exact subset_closure ⟨fun i ↦ g * u i * g⁻¹,
            fun i ↦ mul_mem (mul_mem hg (hu i)) (inv_mem hg),
            (map_iter (MulAut.conj g).toMonoidHom u (n + 1)).symm⟩
        exact h hx
      rw [lowerCentralSeries_succ, commutator_le]
      intro a ha h hh
      have haH : ∀ a ∈ closure {x | ∃ u : ℕ → G, (∀ i, u i ∈ H) ∧ iter u n = x}, a ∈ H := by
        refine fun a ha ↦ (closure_le H).mpr ?_ ha
        rintro _ ⟨u, hu, rfl⟩
        exact H.lowerCentralSeries_le_self n (iter_mem H u n fun i _ ↦ hu i)
      have ha' := ih ha
      clear ha
      induction ha' using closure_induction with
      | mem x hx =>
        obtain ⟨u, hu, rfl⟩ := hx
        refine subset_closure ⟨fun i ↦ if i ≤ n then u i else h, fun i ↦ ?_, ?_⟩
        · dsimp only
          split_ifs
          exacts [hu i, hh]
        · rw [iter, iter_congr (v := u) fun i hi ↦ ite_eq_left hi, ite_eq_right (by omega)]
      | one => simp
      | mul x y hx hy ihx ihy =>
        rw [commutatorElement_mul_left_eq_conj_mul]
        exact mul_mem (hC x (haH x hx) _ ihy) ihx
      | inv x hx ihx =>
        rw [commutatorElement_inv_left, ← commutatorElement_inv]
        simpa using hC x⁻¹ (inv_mem (haH x hx)) _ (inv_mem ihx)
  · rintro _ ⟨u, hu, rfl⟩
    exact iter_mem H u n fun i _ ↦ hu i

end Iterated

/-! ### Perfect groups all of whose proper subgroups are nilpotent -/

section Critical

variable {p : ℕ} {G : Type*} [Group G]

/-- The hypotheses under study, with nontriviality in place of infiniteness so that they pass to
proper quotients. -/
private structure Critical (p : ℕ) (G : Type*) [Group G] : Prop where
  prime : p.Prime
  isPGroup : IsPGroup p G
  locallyNilpotent : IsLocallyNilpotent G
  perfect : commutator G = ⊤
  nontrivial : Nontrivial G
  proper : ∀ H : Subgroup G, H ≠ ⊤ → Group.IsNilpotent H

private theorem nilpotent_map {K : Type*} [Group K] (f : G →* K) (H : Subgroup G)
    (h : Group.IsNilpotent H) : Group.IsNilpotent (H.map f) :=
  Group.nilpotent_of_surjective (f.subgroupMap H) (f.subgroupMap_surjective H)

private theorem Critical.quotient (h : Critical p G) (K : Subgroup G) [K.Normal] (hK : K ≠ ⊤) :
    Critical p (G ⧸ K) where
  prime := h.prime
  isPGroup := h.isPGroup.to_quotient K
  locallyNilpotent H hH := by
    obtain ⟨S, rfl, hS⟩ := (Subgroup.fg_iff _).mp hH
    choose g hg using QuotientGroup.mk'_surjective K
    have := nilpotent_map (QuotientGroup.mk' K) _
      (h.locallyNilpotent _ ((Subgroup.fg_iff _).mpr ⟨g '' S, rfl, hS.image g⟩))
    have e : (closure (g '' S)).map (QuotientGroup.mk' K) = closure S := by
      rw [MonoidHom.map_closure, Set.image_image]
      simp only [hg, Set.image_id']
    rwa [e] at this
  perfect := by
    have : Group.IsPerfect G := ⟨h.perfect⟩
    exact Group.IsPerfect.commutator_eq_top
  nontrivial := QuotientGroup.nontrivial_iff.mpr hK
  proper H hH := by
    have := nilpotent_map (QuotientGroup.mk' K) _
      (h.proper (H.comap (QuotientGroup.mk' K)) fun e ↦ hH <| by
        rw [← map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) H, e,
          map_top_of_surjective _ (QuotientGroup.mk'_surjective K)])
    rwa [map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K)] at this

private theorem Critical.not_nilpotent (h : Critical p G) : ¬ Group.IsNilpotent G := by
  have : Group.IsPerfect G := ⟨h.perfect⟩
  have := h.nontrivial
  exact Group.IsPerfect.not_isNilpotent G

private theorem Critical.isOfFinOrder (h : Critical p G) (x : G) : IsOfFinOrder x := by
  obtain ⟨n, hn⟩ := h.isPGroup x
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ n, pow_pos h.prime.pos n, hn⟩

private theorem Critical.finite_closure (h : Critical p G) {S : Set G} (hS : S.Finite) :
    (closure S : Set G).Finite := by
  have hfg : (closure S).FG := (Subgroup.fg_iff _).mpr ⟨S, rfl, hS⟩
  have := h.locallyNilpotent _ hfg
  exact finite_of_nilpotent_torsion (closure S) ((Group.fg_iff_subgroup_fg _).mpr hfg)
    fun x ↦ Submonoid.isOfFinOrder_coe.mp (h.isOfFinOrder x)

/-- In a critical group a finite set never has the whole group as its normal closure. -/
private theorem Critical.normalClosure_ne_top (h : Critical p G) {S : Set G} (hS : S.Finite) :
    normalClosure S ≠ ⊤ := by
  classical
  intro htop
  let K : Finset G → Subgroup G := fun T ↦
    closure {x | ∃ g ∈ closure (T : Set G), ∃ s ∈ S, g * s * g⁻¹ = x}
  have hK : Monotone K := fun T T' hT ↦ closure_mono fun x ⟨g, hg, s, hs, e⟩ ↦
    ⟨g, closure_mono (Finset.coe_subset.mpr hT) hg, s, hs, e⟩
  have hdir : ∀ {f : Finset G → Subgroup G}, Monotone f → Directed (· ≤ ·) f := fun hf T T' ↦
    ⟨T ∪ T', hf Finset.subset_union_left, hf Finset.subset_union_right⟩
  have hK' : Monotone fun T ↦ ⁅K T, K T⁆ := fun T T' hT ↦ commutator_mono (hK hT) (hK hT)
  have h1 : ∀ x : G, ∃ T, x ∈ K T := by
    have : normalClosure S ≤ ⨆ T, K T := by
      refine (closure_le _).mpr fun x hx ↦ ?_
      obtain ⟨s, hs, hsx⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨g, rfl⟩ := isConj_iff.mp hsx
      exact mem_iSup_of_mem {g} (subset_closure ⟨g, subset_closure (by simp), s, hs, rfl⟩)
    intro x
    exact (mem_iSup_of_directed (hdir hK)).mp (this (htop ▸ mem_top x))
  have h2 : ∀ x : G, ∃ T, x ∈ ⁅K T, K T⁆ := by
    have : commutator G ≤ ⨆ T, ⁅K T, K T⁆ := by
      rw [_root_.commutator_def, commutator_le]
      intro x _ y _
      obtain ⟨T, hT⟩ := h1 x
      obtain ⟨T', hT'⟩ := h1 y
      exact mem_iSup_of_mem (T ∪ T') (commutator_mem_commutator
        (hK Finset.subset_union_left hT) (hK Finset.subset_union_right hT'))
    intro x
    exact (mem_iSup_of_directed (hdir hK')).mp (this (h.perfect ▸ mem_top x))
  choose T hT using h2
  let T₀ : Finset G := hS.toFinset ∪ hS.toFinset.biUnion T
  have hS₀ : S ⊆ (⁅K T₀, K T₀⁆ : Subgroup G) := fun s hs ↦ hK' ((Finset.subset_biUnion_of_mem T
    (hS.mem_toFinset.mpr hs)).trans Finset.subset_union_right) (hT s)
  have hKle : K T₀ ≤ closure (T₀ : Set G) := by
    refine (closure_le _).mpr ?_
    rintro _ ⟨g, hg, s, hs, rfl⟩
    exact mul_mem (mul_mem hg (subset_closure (by simp [T₀, hs]))) (inv_mem hg)
  have hnorm : ∀ g ∈ closure (T₀ : Set G), (K T₀).map (MulAut.conj g).toMonoidHom ≤ K T₀ := by
    intro g hg
    rw [MonoidHom.map_closure, closure_le]
    rintro _ ⟨_, ⟨g', hg', s, hs, rfl⟩, rfl⟩
    exact subset_closure ⟨g * g', mul_mem hg hg', s, hs, by simp [mul_assoc]⟩
  have hperf : K T₀ ≤ ⁅K T₀, K T₀⁆ := by
    refine (closure_le _).mpr ?_
    rintro _ ⟨g, hg, s, hs, rfl⟩
    have h3 := mem_map_of_mem (MulAut.conj g).toMonoidHom (hS₀ hs)
    rw [map_commutator] at h3
    exact commutator_mono (hnorm g hg) (hnorm g hg) h3
  have hnil : Group.IsNilpotent (closure (T₀ : Set G)) := h.locallyNilpotent _
    ((Subgroup.fg_iff _).mpr ⟨T₀, rfl, T₀.finite_toSet⟩)
  have hnil' : Group.IsNilpotent (K T₀) := by
    have := Subgroup.inclusion_injective hKle
    exact Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective this).symm
  have hperf' : Group.IsPerfect (K T₀) :=
    isPerfect_iff.mpr (le_antisymm (K T₀).commutator_le_self hperf)
  have hbot : K T₀ = ⊥ := by
    by_contra hne
    have := (nontrivial_iff_ne_bot _).mpr hne
    exact Group.IsPerfect.not_isNilpotent _ hnil'
  have hS1 : S ⊆ {1} := fun s hs ↦ by
    have := commutator_mono (le_of_eq hbot) (le_of_eq hbot) (hS₀ hs)
    simpa using this
  have := h.nontrivial
  refine bot_ne_top (α := Subgroup G) (htop ▸ eq_comm.mp (le_bot_iff.mp ?_))
  exact normalClosure_le_normal (by simpa using hS1)

private theorem Critical.normalClosure_bounds (h : Critical p G) {S : Set G} (hS : S.Finite) :
    (∃ k, (normalClosure S).lowerCentralSeries k = ⊥) ∧
      ∃ e, 0 < e ∧ ∀ x ∈ normalClosure S, x ^ e = 1 := by
  obtain ⟨k, hk⟩ := nilpotent_iff_lowerCentralSeries.mp
    (h.proper _ (h.normalClosure_ne_top hS))
  have hk' : (normalClosure S).lowerCentralSeries k = ⊥ := by
    rw [← top_subtype_lowerCentralSeries, hk, Subgroup.map_bot]
  refine ⟨⟨k, hk'⟩, exists_exponent _ hk' (Group.conjugatesOfSet S) rfl
    (q := ∏ s ∈ hS.toFinset, orderOf s)
    (Finset.prod_pos fun s _ ↦ (h.isOfFinOrder s).orderOf_pos) ?_⟩
  intro t ht
  obtain ⟨s, hs, hst⟩ := Group.mem_conjugatesOfSet_iff.mp ht
  obtain ⟨g, rfl⟩ := isConj_iff.mp hst
  rw [conj_pow, orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem _ (hS.mem_toFinset.mpr hs)),
    mul_one, mul_inv_cancel]

/-- Finite normal subgroups of a critical group are central. -/
private theorem Critical.finite_normal_le_center (h : Critical p G) (K : Subgroup G) [K.Normal]
    (hK : (K : Set G).Finite) : K ≤ center G := by
  have : Finite K := hK
  let f : G →* MulAut K := MulAut.conjNormal
  have htop : f.ker = ⊤ := by
    by_contra hne
    have hq := h.quotient f.ker hne
    have : Finite (G ⧸ f.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective f)
    have : Fact p.Prime := ⟨h.prime⟩
    exact hq.not_nilpotent hq.isPGroup.isNilpotent
  intro x hx
  rw [mem_center_iff]
  intro g
  have h1 : f g = 1 := by
    rw [← MonoidHom.mem_ker, htop]
    exact mem_top g
  have h2 : ((f g ⟨x, hx⟩ : K) : G) = x := by rw [h1]; rfl
  rw [MulAut.conjNormal_apply] at h2
  simpa using congrArg (· * g) h2

/-- For each `w ≠ 1` there are a finite set `F` and a bound `c` such that every finitely generated
subgroup that contains `F` and avoids `w` has nilpotency class at most `c`. -/
private theorem Critical.exists_bound (h : Critical p G) {w : G} (hw : w ≠ 1) :
    ∃ (F : Set G) (c : ℕ), F.Finite ∧ w ∉ closure F ∧ ∀ X : Set G, X.Finite → F ⊆ X →
      w ∉ closure X → ∀ u : ℕ → G, (∀ i, u i ∈ closure X) → iter u c = 1 := by
  by_contra! hcon
  let A := {F : Set G // F.Finite ∧ w ∉ closure F}
  have step : ∀ (F : A) (c : ℕ), ∃ X : A, F.1 ⊆ X.1 ∧
      ∃ u : ℕ → G, (∀ i, u i ∈ closure X.1) ∧ iter u c ≠ 1 := fun F c ↦ by
    obtain ⟨X, hX, hFX, hwX, u, hu, hne⟩ := hcon F.1 c F.2.1 F.2.2
    exact ⟨⟨X, hX, hwX⟩, hFX, u, hu, hne⟩
  choose g hg using step
  let s : ℕ → A := fun n ↦
    Nat.rec ⟨∅, Set.finite_empty, by simpa using hw⟩ (fun n F ↦ g F n) n
  have hs : Monotone fun n ↦ closure (s n).1 :=
    monotone_nat_of_le_succ fun n ↦ closure_mono (hg (s n) n).1
  have hwH : w ∉ ⨆ n, closure (s n).1 := fun hmem ↦ by
    obtain ⟨n, hn⟩ := (mem_iSup_of_directed hs.directed_le).mp hmem
    exact (s n).2.2 hn
  obtain ⟨k, hk⟩ := nilpotent_iff_lowerCentralSeries.mp
    (h.proper (⨆ n, closure (s n).1) fun e ↦ hwH (e ▸ mem_top w))
  obtain ⟨u, hu, hne⟩ := (hg (s k) k).2
  have h1 := iter_mem (⨆ n, closure (s n).1) u k fun i _ ↦ mem_iSup_of_mem (k + 1) (hu i)
  rw [← top_subtype_lowerCentralSeries, hk, Subgroup.map_bot, mem_bot] at h1
  exact hne h1

/-- The version of `exists_FP_notMem` for normal closures of finite sets in a critical group. -/
private theorem Critical.exists_FP (h : Critical p G) {M J : Type*} [Group M] [Finite J]
    {S : Set G} (hS : S.Finite) (π : J → M →* G) (hπ : ∀ j m, π j m ∈ normalClosure S)
    {X : Set G} (hX : X.Finite) {w : G} (hw : w ∉ closure X) (a : Stream' M) :
    ∃ m, Hindman.FP a m ∧ w ∉ closure (X ∪ Set.range fun j ↦ π j m) := by
  have hXN : X ⊆ normalClosure (S ∪ X) := Set.subset_union_right.trans subset_normalClosure
  have hπ' : ∀ j m, π j m ∈ normalClosure (S ∪ X) := fun j m ↦
    normalClosure_mono Set.subset_union_left (hπ j m)
  by_cases hwN : w ∈ normalClosure (S ∪ X)
  · obtain ⟨⟨k, hk⟩, e, he, hexp⟩ := h.normalClosure_bounds (hS.union hX)
    exact exists_FP_notMem _ hk he hexp π hπ' hX hXN hwN hw a
  · refine ⟨a.head, Hindman.FP.head a, fun hmem ↦ hwN ?_⟩
    refine (closure_le _).mpr (Set.union_subset hXN ?_) hmem
    rintro _ ⟨j, rfl⟩
    exact hπ' j _

/-! ### The central series of elements with centralizers of finite index -/

/-- The elements that commute with `x` modulo `K`. -/
private abbrev centralizerMod (K : Subgroup G) [K.Normal] (x : G) : Subgroup G :=
  (centralizer {(x : G ⧸ K)}).comap (QuotientGroup.mk' K)

private theorem mem_centralizerMod {K : Subgroup G} [K.Normal] {x y : G} :
    y ∈ centralizerMod K x ↔ Commute (x : G ⧸ K) (y : G ⧸ K) := by
  rw [mem_comap, mem_centralizer_singleton_iff]
  exact eq_comm

/-- The elements whose centralizer modulo `K` has finite index in the normal closure of every finite
set. -/
private def fcStep (K : Subgroup G) [K.Normal] : Subgroup G where
  carrier := {x | ∀ S : Set G, S.Finite →
    (centralizerMod K x).relIndex (normalClosure S) ≠ 0}
  mul_mem' := by
    intro x y hx hy S hS h0
    refine relIndex_inf_ne_zero (hx S hS) (hy S hS) (relIndex_eq_zero_of_le_left ?_ h0)
    exact fun g hg ↦ mem_centralizerMod.mpr
      ((mem_centralizerMod.mp hg.1).mul_left (mem_centralizerMod.mp hg.2))
  one_mem' := by
    intro S _
    have : centralizerMod K 1 = ⊤ := eq_top_iff.mpr fun g _ ↦
      mem_centralizerMod.mpr (Commute.one_left _)
    rw [this, relIndex_top_left]
    exact one_ne_zero
  inv_mem' := by
    intro x hx S hS h0
    exact hx S hS (relIndex_eq_zero_of_le_left
      (fun g hg ↦ mem_centralizerMod.mpr (mem_centralizerMod.mp hg).inv_left) h0)

private instance fcStep_normal (K : Subgroup G) [K.Normal] : (fcStep K).Normal := by
  refine ⟨fun x hx g S hS h0 ↦ hx S hS ?_⟩
  have h1 : centralizerMod K (g * x * g⁻¹) =
      (centralizerMod K x).comap (MulAut.conj g⁻¹).toMonoidHom := by
    ext y
    have e : (y : G ⧸ K) = (g : G ⧸ K) * ((g⁻¹ * y * g⁻¹⁻¹ : G) : G ⧸ K) * (g : G ⧸ K)⁻¹ := by
      simp [mul_assoc]
    refine mem_centralizerMod.trans (Iff.trans ?_ mem_centralizerMod.symm)
    rw [e, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, Commute.conj_iff]
    simp
  have h2 : (normalClosure S).map (MulAut.conj g⁻¹).toMonoidHom = normalClosure S := by
    refine le_antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact normalClosure_normal.conj_mem y hy g⁻¹
    · exact ⟨g * y * g⁻¹, normalClosure_normal.conj_mem y hy g, by simp [mul_assoc]⟩
  rwa [h1, relIndex_comap, h2] at h0

/-- The ascending series obtained from the trivial subgroup by iterating `fcStep`. -/
private def fcSeries (G : Type*) [Group G] : ℕ → {K : Subgroup G // K.Normal}
  | 0 => ⟨⊥, inferInstance⟩
  | n + 1 => letI := (fcSeries G n).2; ⟨fcStep (fcSeries G n).1, inferInstance⟩

private instance fcSeries_normal (n : ℕ) : (fcSeries G n).1.Normal := (fcSeries G n).2

private theorem Critical.iter_mem_fcSeries (h : Critical p G) {w : G} {F : Set G} {c : ℕ}
    (hF : ∀ X : Set G, X.Finite → F ⊆ X → w ∉ closure X → ∀ u : ℕ → G,
      (∀ i, u i ∈ closure X) → iter u c = 1) (i : ℕ) :
    ∀ j, j + i = c → ∀ X : Set G, X.Finite → F ⊆ X → w ∉ closure X → ∀ u : ℕ → G,
      (∀ i, u i ∈ closure X) → iter u j ∈ (fcSeries G i).1 := by
  induction i with
  | zero =>
    rintro j rfl X hX hFX hwX u hu
    rw [show j = j + 0 from rfl, hF X hX hFX hwX u hu]
    exact one_mem _
  | succ i ih =>
    intro j hj X hX hFX hwX u hu S hS h0
    obtain ⟨a, ha⟩ := exists_stream_of_relIndex _ _ h0
    obtain ⟨m, hm, hwm⟩ := h.exists_FP (J := Unit) hS (fun _ ↦ (normalClosure S).subtype)
      (fun _ m ↦ m.2) hX hwX a
    refine ha m hm (mem_centralizerMod.mpr (commute_mk ?_))
    have h1 := ih (j + 1) (by omega) _ (hX.union (Set.finite_range _))
      (hFX.trans Set.subset_union_left) hwm (fun i ↦ if i ≤ j then u i else m) fun i ↦ by
        split_ifs
        · exact closure_mono Set.subset_union_left (hu i)
        · exact subset_closure (Or.inr ⟨(), rfl⟩)
    rwa [iter, iter_congr (v := u) fun i hi ↦ ite_eq_left hi, ite_eq_right (by omega)] at h1

/-- In a critical group the series `fcSeries` reaches the whole group. -/
private theorem Critical.exists_fcSeries_eq_top (h : Critical p G) :
    ∃ n, (fcSeries G n).1 = ⊤ := by
  have := h.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (1 : G)
  obtain ⟨F, c, hFfin, hwF, hF⟩ := h.exists_bound hw
  have h1 : ∀ X : Set G, X.Finite → F ⊆ X → w ∉ closure X → closure X ≤ (fcSeries G c).1 :=
    fun X hX hFX hwX x hx ↦
      h.iter_mem_fcSeries hF c 0 (by omega) X hX hFX hwX (fun _ ↦ x) fun _ ↦ hx
  have h2 : ∀ S : Set G, S.Finite → (fcSeries G c).1.relIndex (normalClosure S) ≠ 0 := by
    intro S hS h0
    obtain ⟨a, ha⟩ := exists_stream_of_relIndex _ _ h0
    obtain ⟨m, hm, hwm⟩ := h.exists_FP (J := Unit) hS (fun _ ↦ (normalClosure S).subtype)
      (fun _ m ↦ m.2) hFfin hwF a
    exact ha m hm (h1 _ (hFfin.union (Set.finite_range _)) Set.subset_union_left hwm
      (subset_closure (Or.inr ⟨(), rfl⟩)))
  refine ⟨c, ?_⟩
  by_contra hne
  have hq := h.quotient _ hne
  have hcen : center (G ⧸ (fcSeries G c).1) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
    have h3 := h2 {x} (Set.finite_singleton x)
    rw [← QuotientGroup.ker_mk' (fcSeries G c).1, relIndex_ker] at h3
    have : ((normalClosure {x}).map (QuotientGroup.mk' (fcSeries G c).1)).Normal :=
      normalClosure_normal.map _ (QuotientGroup.mk'_surjective _)
    exact hq.finite_normal_le_center _ (Nat.finite_of_card_ne_zero h3)
      (mem_map_of_mem _ (subset_normalClosure rfl))
  have := QuotientGroup.subsingleton_iff.mpr hcen
  exact hq.not_nilpotent (Group.of_quotient_center_nilpotent inferInstance)

private theorem Critical.finite_closure_subtype (h : Critical p G) (N : Subgroup G) {A : Set N}
    (hA : A.Finite) : (closure A : Set N).Finite := by
  have h1 := h.finite_closure (hA.image N.subtype)
  rw [← MonoidHom.map_closure, coe_map] at h1
  exact h1.of_finite_image N.subtype_injective.injOn

/-- In a subgroup `N` of a critical group whose elements all have centralizers of finite index in
`N`, a term of the lower central series is finite as soon as the same term is finite for a subgroup
of finite index. -/
private theorem Critical.finite_lowerCentralSeries (h : Critical p G) (N : Subgroup G)
    (hfc : ∀ x : N, (centralizer {x}).FiniteIndex) (R : Subgroup N) [R.FiniteIndex] (n : ℕ)
    (hR : (R.lowerCentralSeries n : Set N).Finite) :
    ((⊤ : Subgroup N).lowerCentralSeries n : Set N).Finite := by
  have hconj : ∀ x : N, (conjugatesOf x).Finite := fun x ↦ by
    have := hfc x
    refine (Set.finite_range fun q : N ⧸ centralizer {x} ↦ q.out * x * q.out⁻¹).subset ?_
    intro y hy
    obtain ⟨g, rfl⟩ := isConj_iff.mp hy
    refine ⟨(g : N ⧸ centralizer {x}), ?_⟩
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (centralizer {x}) g
    have hzx : (z : N) * x = x * z := mem_centralizer_singleton_iff.mp z.2
    simp only [hz, mul_inv_rev]
    rw [mul_assoc g, hzx]
    group
  let t : Set N := Set.range fun q : N ⧸ R ↦ q.out
  have ht : (Group.conjugatesOfSet t).Finite :=
    (Set.finite_range _).biUnion fun x _ ↦ hconj x
  have hW : (normalClosure t : Set N).Finite := h.finite_closure_subtype N ht
  have hfin := h.finite_closure_subtype N (hW.union hR)
  refine hfin.subset ?_
  rw [lowerCentralSeries_eq_closure_iter]
  refine (closure_le _).mpr ?_
  rintro _ ⟨u, -, rfl⟩
  choose r hr using fun i ↦ QuotientGroup.mk_out_eq_mul R (u i)
  let f := QuotientGroup.mk' (normalClosure t)
  have hf : ∀ i, f (u i) = f (r i : N)⁻¹ := fun i ↦ by
    rw [map_inv]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← hr i]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure ⟨_, rfl⟩)
  have h1 : (iter (fun i ↦ (r i : N)⁻¹) n)⁻¹ * iter u n ∈ normalClosure t := by
    rw [← QuotientGroup.eq_one_iff]
    change f _ = 1
    rw [map_mul, map_inv, map_iter, map_iter, funext hf, inv_mul_cancel]
  have h2 := iter_mem R (fun i ↦ (r i : N)⁻¹) n fun i _ ↦ inv_mem (r i).2
  have h3 : (normalClosure t : Set N) ∪ R.lowerCentralSeries n ⊆
      closure ((normalClosure t : Set N) ∪ R.lowerCentralSeries n) := subset_closure
  simpa using mul_mem (h3 (Or.inr h2)) (h3 (Or.inl h1))

/-- In a critical group some centralizer of an element has infinite index in the normal closure of
some finite set. -/
private theorem Critical.false_of_fc (h : Critical p G)
    (hfc : ∀ (x : G) (S : Set G), S.Finite → (centralizer {x}).relIndex (normalClosure S) ≠ 0) :
    False := by
  have := h.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (1 : G)
  obtain ⟨F, c, hFfin, hwF, hF⟩ := h.exists_bound hw
  have key : ∀ S : Set G, S.Finite → (normalClosure S).lowerCentralSeries (c + 1) = ⊥ := by
    intro S hS
    set N := normalClosure S
    have hfcN : ∀ x : N, (centralizer {x}).FiniteIndex := fun x ↦ by
      refine ⟨?_⟩
      have e : (centralizer {(x : G)}).subgroupOf N = centralizer {x} := by
        ext y
        rw [mem_subgroupOf, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
        simp only [Commute, SemiconjBy, Subtype.ext_iff, coe_mul]
      rw [← e]
      exact hfc x S hS
    suffices hfin : ((⊤ : Subgroup N).lowerCentralSeries c : Set N).Finite by
      have h1 : (N.lowerCentralSeries c : Set G).Finite := by
        rw [← top_subtype_lowerCentralSeries, coe_map]
        exact hfin.image _
      exact lowerCentralSeries_succ_eq_bot _ (h.finite_normal_le_center _ h1)
    by_contra hinf
    have hinf' : ∀ U : Set N, U.Finite →
        {x | ∃ u : ℕ → N, (∀ i, u i ∈ centralizer U) ∧ iter u c = x}.Infinite := by
      intro U hU hfin
      have : (centralizer U).FiniteIndex := by
        have e : centralizer U = ⨅ x : U, centralizer {(x : N)} := by
          ext y
          simp [mem_iInf, mem_centralizer_iff]
        have := hU.to_subtype
        rw [e]
        exact finiteIndex_iInf fun x ↦ hfcN x
      refine hinf (h.finite_lowerCentralSeries N hfcN (centralizer U) c ?_)
      rw [lowerCentralSeries_eq_closure_iter]
      exact h.finite_closure_subtype N hfin
    obtain ⟨a, ha⟩ := exists_stream (M := ℕ → N) (fun m ↦ iter m c ≠ 1) fun T hT ↦ by
      obtain ⟨_, ⟨u, hu, rfl⟩, hne⟩ := (hinf' (⋃ s ∈ T, s '' Set.Iic c)
        (hT.biUnion fun s _ ↦ (Set.finite_Iic c).image s)).exists_notMem_finite
          (hT.image fun s ↦ (iter s c)⁻¹)
      refine ⟨u, fun s hs h1 ↦ hne ⟨s, hs, ?_⟩⟩
      rw [iter_mul fun i hi j _ ↦ hu j (s i)
        (Set.mem_biUnion hs ⟨i, Set.mem_Iic.mpr hi, rfl⟩)] at h1
      exact inv_eq_of_mul_eq_one_right h1
    obtain ⟨m, hm, hwm⟩ := h.exists_FP (J := Fin (c + 1)) hS
      (fun j ↦ N.subtype.comp (Pi.evalMonoidHom (fun _ ↦ N) (j : ℕ))) (fun j m ↦ (m j).2)
      hFfin hwF a
    refine ha m hm (N.subtype_injective ?_)
    rw [map_iter, map_one, ← hF _ (hFfin.union (Set.finite_range _)) Set.subset_union_left hwm
      (fun i ↦ (m (min i c) : G)) fun i ↦ subset_closure (Or.inr ⟨⟨min i c, by omega⟩, rfl⟩)]
    exact iter_congr fun i hi ↦ by simp [min_eq_left hi]
  refine h.not_nilpotent (nilpotent_iff_lowerCentralSeries.mpr ⟨c + 1, ?_⟩)
  rw [lowerCentralSeries_eq_closure_iter, eq_bot_iff, closure_le]
  rintro _ ⟨u, -, rfl⟩
  have h1 := iter_mem (normalClosure (u '' Set.Iic (c + 1))) u (c + 1) fun i hi ↦
    subset_normalClosure ⟨i, Set.mem_Iic.mpr hi, rfl⟩
  rwa [key _ ((Set.finite_Iic _).image u)] at h1

/-- There is no critical group. -/
private theorem Critical.false (h : Critical p G) : False := by
  classical
  have hex := h.exists_fcSeries_eq_top
  have hn := Nat.find_spec hex
  have hmin := fun m ↦ Nat.find_min hex (m := m)
  rcases hk : Nat.find hex with _ | k
  · rw [hk] at hn
    have := h.nontrivial
    exact bot_ne_top (α := Subgroup G) hn
  · rw [hk] at hn
    have hq := h.quotient _ (hmin k (by omega))
    refine hq.false_of_fc fun x S hS ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
    choose g hg using QuotientGroup.mk'_surjective (fcSeries G k).1
    have hx : x ∈ (fcSeries G (k + 1)).1 := hn ▸ mem_top x
    have h1 := hx (g '' S) (hS.image g)
    rw [relIndex_comap, map_normalClosure _ _ (QuotientGroup.mk'_surjective _),
      Set.image_image] at h1
    simp only [hg, Set.image_id'] at h1
    exact h1

end Critical

/--
**No infinite perfect locally nilpotent $p$-group has only nilpotent proper subgroups.** There is
no prime $p$ and no infinite locally nilpotent $p$-group $G$ (every element of $G$ has order a
power of $p$) such that $G = [G, G]$ and every proper subgroup of $G$ is nilpotent.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 14.86
(J. Wiegold) (not read; unverified); resolution, in the negative: A. O. Asar, Locally nilpotent
p-groups whose proper subgroups are hypercentral or nilpotent-by-Chernikov, J. London Math. Soc.
(2) 61 (2000), no. 2, 412-422 (not read; unverified), Kourovka Archive, Problem 14.86 (not read;
unverified).
-/
theorem perfectLocallyNilpotentPGroupWithNilpotentProperSubgroups_refuted :
    ¬ perfectLocallyNilpotentPGroupWithNilpotentProperSubgroups := by
  rintro ⟨p, hp, G, _, hinf, hpG, hln, hperf, hprop⟩
  exact Critical.false (p := p) (G := G) ⟨hp, hpG, hln, hperf, inferInstance, hprop⟩

end MathlibExt.GroupTheory.PerfectLocallyNilpotentPGroupKourovka14Problem86Wanted
