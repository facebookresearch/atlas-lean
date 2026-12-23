/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmenableGroup
public import MathlibExt.GroupTheory.ElementaryAmenableVirtuallySolvable

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Torsion

/-!
# An amenable group that is not elementary amenable (Kourovka Notebook Problem 8.6)

The Følner condition `IsAmenable` does not imply the inductive predicate `IsElementaryAmenable` of
`MathlibExt.GroupTheory.ElementaryAmenableVirtuallySolvable`. The first Grigorchuk group, an
infinite finitely generated torsion group of automorphisms of the binary rooted tree, satisfies the
former but not the latter.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 8.6 (not read; unverified). UnsolvedMath
record UM-00700458 (`KOU-8.6`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmenableNotElementaryAmenableKourovka8Problem6Wanted

open MathlibExt.GroupTheory.ElementaryAmenableVirtuallySolvableKourovka16Problem52Wanted
  (IsElementaryAmenable)

/-- **Kourovka Problem 8.6, as a proposition.** For every group $G$, the Følner condition holds for
$G$ if and only if $G$ is elementary amenable.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 8.6, posed by R. I. Grigorchuk after
M. M. Day (not read; unverified). -/
def amenableIffElementaryAmenable : Prop :=
  ∀ (G : Type) [Group G], IsAmenable G ↔ IsElementaryAmenable G

open Function
open scoped Pointwise symmDiff

/-! ### Torsion sections of elementary amenable groups -/

/-- A finitely generated torsion quotient `f : K → Q` of a subgroup `i : K → G` of an elementary
amenable group is finite. -/
private theorem finite_of_torsion_section {G : Type} [Group G] (hG : IsElementaryAmenable G) :
    ∀ {K Q : Type} [Group K] [Group Q] (i : K →* G) (f : K →* Q), Injective i → Surjective f →
      IsMulFG Q → IsMulTorsion Q → Finite Q := by
  induction hG with
  | of_finite G =>
    intro K Q _ _ i f hi hf _ _
    have := Finite.of_injective i hi
    exact Finite.of_surjective f hf
  | of_comm G h =>
    intro K Q _ _ i f hi hf _ ht
    let : CommGroup Q := { ‹Group Q› with
      mul_comm := hf.forall₂.mpr fun x y ↦ by
        rw [← map_mul, ← map_mul, hi (show i (x * y) = i (y * x) by rw [map_mul, map_mul, h])] }
    exact CommGroup.finite_of_fg_isMulTorsion Q ht
  | of_mulEquiv e _ ih =>
    intro K Q _ _ i f hi hf
    exact ih (e.symm.toMonoidHom.comp i) f (e.symm.injective.comp hi) hf
  | subgroup L _ ih =>
    intro K Q _ _ i f hi hf
    exact ih (L.subtype.comp i) f (L.subtype_injective.comp hi) hf
  | quotient N _ ih =>
    intro K Q _ _ i f hi hf
    let q := QuotientGroup.mk' N
    let e := (MonoidHom.ofInjective hi).symm
    exact ih (i.range.comap q).subtype ((f.comp e.toMonoidHom).comp (q.subgroupComap i.range))
      (Subgroup.subtype_injective _) ((hf.comp e.surjective).comp
        (q.subgroupComap_surjective _ (QuotientGroup.mk'_surjective N)))
  | extension N _ _ ihN ihQ =>
    intro K Q _ _ i f hi hf _ ht
    let M := N.comap i
    let L := M.map f
    have : L.Normal := Subgroup.Normal.map inferInstance f hf
    have : Finite (Q ⧸ L) := ihQ (QuotientGroup.map M N i le_rfl)
      (QuotientGroup.map M L f (M.le_comap_map f))
      ((QuotientGroup.map_injective_iff ..).mpr le_rfl)
      (QuotientGroup.map_surjective_of_surjective _ _ _ (Quot.mk_surjective.comp hf) _)
      inferInstance (ht.of_surjective (QuotientGroup.mk'_surjective L))
    have : L.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have : Finite L := ihN ((i.comp M.subtype).codRestrict N fun x ↦ x.2) (f.subgroupMap M)
      (fun x y h ↦ Subtype.ext (hi (congrArg Subtype.val h))) (f.subgroupMap_surjective M)
      L.fg_of_index_ne_zero (ht.subgroup L)
    exact Finite.of_subgroup_quotient L
  | @directedUnion G _ S hd _ hS ih =>
    intro K Q _ _ i f hi hf _ ht
    classical
    obtain ⟨T, hT⟩ := Group.exists_of_isMulFG Q
    choose r hr using hf
    obtain ⟨H, hHS, hH⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
      (f := fun H : Subgroup G ↦ (H : Set G)) (s := T.image fun q ↦ i (r q))
      ((hS 1).imp fun _ h ↦ h.1) hd fun g _ ↦ by simpa using hS g
    let M := H.comap i
    refine ih H hHS ((i.comp M.subtype).codRestrict H fun x ↦ x.2) (f.comp M.subtype)
      (fun x y h ↦ Subtype.ext (hi (congrArg Subtype.val h))) ?_ inferInstance ht
    rw [← MonoidHom.range_eq_top, ← top_le_iff, ← hT, Subgroup.closure_le]
    exact fun q hq ↦ ⟨⟨r q, hH (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq))⟩, hr q⟩

/-- A finitely generated torsion elementary amenable group is finite. -/
private theorem finite_of_isElementaryAmenable {G : Type} [Group G] [IsMulFG G]
    (hG : IsElementaryAmenable G) (ht : IsMulTorsion G) : Finite G :=
  finite_of_torsion_section hG (.id G) (.id G) injective_id surjective_id ‹_› ht

/-! ### Amenability from subexponential growth -/

/-- A group is amenable if it has a subadditive length function `len`, zero at the identity, such
that `∑ g, exp (-x * len g)` converges for every `x > 0`. -/
private theorem isAmenable_of_summable_exp {G : Type*} [Group G] (len : G → ℕ) (h1 : len 1 = 0)
    (hmul : ∀ g h, len (g * h) ≤ len g + len h)
    (hsum : ∀ x : ℝ, 0 < x → Summable fun g ↦ Real.exp (-x * len g)) : IsAmenable G := by
  intro K ε hε
  classical
  have hfin (n : ℕ) : {g | len g ≤ n}.Finite := by
    have h := (hsum 1 one_pos).tendsto_cofinite_zero.eventually_lt_const (Real.exp_pos (-1 * n))
    refine h.subset fun g hg ↦ ?_
    simpa using hg
  let B (n : ℕ) : Finset G := (hfin n).toFinset
  have hB {n : ℕ} {g : G} : g ∈ B n ↔ len g ≤ n := by simp [B]
  have hne (n : ℕ) : (B n).Nonempty := ⟨1, hB.mpr (h1 ▸ Nat.zero_le n)⟩
  let r := K.sup len + 1
  by_contra! hno
  -- Without a Følner set among the balls, each increase of the radius by `r` multiplies their size
  -- by at least `1 + ε / 2`.
  have hstep (n : ℕ) : (1 + ε / 2) * (B n).card ≤ (B (n + r)).card := by
    obtain ⟨s, hs, hle⟩ := hno (B n) (hne n)
    rw [le_div_iff₀ (by exact_mod_cast (hne n).card_pos), Finset.symmDiff_def,
      Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
      Finset.card_sdiff_comm (Finset.card_smul_finset s (B n)).symm] at hle
    have hsub : s • B n ∪ B n ⊆ B (n + r) := by
      refine Finset.union_subset (fun g hg ↦ ?_) fun g hg ↦ hB.mpr ((hB.mp hg).trans (by omega))
      obtain ⟨h, hh, rfl⟩ := Finset.mem_smul_finset.mp hg
      have := Finset.le_sup (f := len) hs
      exact hB.mpr ((hmul s h).trans (by have := hB.mp hh; omega))
    have h := Finset.card_le_card hsub
    rw [← Finset.card_sdiff_add_card] at h
    have h' : (((s • B n \ B n).card + (B n).card : ℕ) : ℝ) ≤ (B (n + r)).card :=
      Nat.cast_le.mpr h
    push_cast at h' hle
    linarith
  have hpow (n : ℕ) : (1 + ε / 2) ^ n ≤ (B (n * r)).card := by
    induction n with
    | zero => simpa using (hne 0).card_pos
    | succ n ih =>
      rw [pow_succ', Nat.succ_mul]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hstep _)
  let y := Real.log (1 + ε / 2)
  have hy : 0 < y := Real.log_pos (by linarith)
  have hr : (0 : ℝ) < r := by positivity
  let x := y / (2 * r)
  let z := ∑' g, Real.exp (-x * len g)
  obtain ⟨n, hn⟩ := exists_nat_gt (z / (y / 2))
  have hz : Real.exp (n * (y / 2)) ≤ z := calc
    _ = (1 + ε / 2) ^ n * Real.exp (-x * (n * r : ℕ)) := by
      rw [← Real.exp_log (show 0 < 1 + ε / 2 by positivity), ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      simp only [x, y]
      push_cast
      field_simp
      ring
    _ ≤ (B (n * r)).card * Real.exp (-x * (n * r : ℕ)) := by gcongr; exact hpow n
    _ = ∑ g ∈ B (n * r), Real.exp (-x * (n * r : ℕ)) := by simp
    _ ≤ ∑ g ∈ B (n * r), Real.exp (-x * len g) := by
      refine Finset.sum_le_sum fun g hg ↦ Real.exp_le_exp.mpr ?_
      have : (len g : ℝ) ≤ (n * r : ℕ) := Nat.cast_le.mpr (hB.mp hg)
      have : 0 < x := by positivity
      nlinarith
    _ ≤ z := (hsum x (by positivity)).sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le
  rw [div_lt_iff₀ (by positivity)] at hn
  linarith [Real.add_one_le_exp (n * (y / 2))]

/-! ### Automorphisms of the binary rooted tree -/

/-- The vertices of the binary rooted tree, as words in the letters `0` and `1`. -/
private abbrev Tree := List (ZMod 2)

private theorem eq_zero_or_one : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide

/-- The tree automorphism that adds `s` to the first letter `x` of a word and applies its section
`f x` to the rest. -/
private def node (s : ZMod 2) (f : ZMod 2 → Equiv.Perm Tree) : Equiv.Perm Tree where
  toFun
    | [] => []
    | x :: l => (x + s) :: f x l
  invFun
    | [] => []
    | x :: l => (x - s) :: (f (x - s)).symm l
  left_inv := by rintro (_ | ⟨x, l⟩) <;> simp
  right_inv := by rintro (_ | ⟨x, l⟩) <;> simp

private theorem node_one : node 0 1 = 1 := by
  ext1 (_ | ⟨x, l⟩) <;> simp [node]

private theorem node_mul (s t : ZMod 2) (f g : ZMod 2 → Equiv.Perm Tree) :
    node s f * node t g = node (t + s) fun x ↦ f (x + t) * g x := by
  ext1 (_ | ⟨x, l⟩)
  · rfl
  · simp [node, add_assoc]

private theorem node_inj {s t : ZMod 2} {f g : ZMod 2 → Equiv.Perm Tree}
    (h : node s f = node t g) : s = t ∧ f = g := by
  have hc (x : ZMod 2) (l : Tree) : x + s = x + t ∧ f x l = g x l :=
    List.cons.inj (Equiv.congr_fun h (x :: l))
  exact ⟨add_left_cancel (hc 0 []).1, funext fun x ↦ Equiv.ext fun l ↦ (hc x l).2⟩

/-- The automorphisms that fix the first letter, as a homomorphism in their two sections. -/
private def nodeHom : (ZMod 2 → Equiv.Perm Tree) →* Equiv.Perm Tree where
  toFun := node 0
  map_one' := node_one
  map_mul' f g := by simp [node_mul, Pi.mul_def]

/-- `toggle 1` is the generator `a`, which changes the first letter, and `toggle 0` is the
identity. -/
private abbrev toggle (s : ZMod 2) : Equiv.Perm Tree := node s 1

private theorem toggle_add (s t : ZMod 2) : toggle (s + t) = toggle s * toggle t := by
  rw [node_mul, add_comm]
  rfl

/-- The four-group `{1, b, c, d}`, with `b = (1, 0)`, `c = (0, 1)` and `d = (1, 1)`. -/
private abbrev V := ZMod 2 × ZMod 2

private def act : V → Tree → Tree
  | _, [] => []
  | v, x :: l => x :: if x = 0 then toggle (v.1 + v.2) l else act (v.2, v.1 + v.2) l

private theorem act_add (v w : V) (l : Tree) : act (v + w) l = act v (act w l) := by
  induction l generalizing v w with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x = 0
    · simp only [act, hx, ite_true]
      rw [← Equiv.Perm.mul_apply, ← toggle_add, add_add_add_comm]
      rfl
    · simp only [act, hx, ite_false, ← ih, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add,
        add_add_add_comm]

private theorem act_zero (l : Tree) : act 0 l = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x = 0
    · simp [act, hx, toggle, node_one]
    · simpa [act, hx, ← Prod.zero_eq_mk] using ih

/-- The generators `b`, `c` and `d`. They fix the first letter, and their sections below `0` and
`1` are `a` and `c` for `b`, `a` and `d` for `c`, and `1` and `b` for `d`. -/
private def dir (v : V) : Equiv.Perm Tree where
  toFun := act v
  invFun := act v
  left_inv l := by rw [← act_add, CharTwo.add_self_eq_zero, act_zero]
  right_inv l := by rw [← act_add, CharTwo.add_self_eq_zero, act_zero]

private theorem dir_add (v w : V) : dir (v + w) = dir v * dir w := Equiv.ext (act_add v w)

private theorem dir_zero : dir 0 = 1 := Equiv.ext act_zero

private def dirSection (v : V) (x : ZMod 2) : Equiv.Perm Tree :=
  if x = 0 then toggle (v.1 + v.2) else dir (v.2, v.1 + v.2)

private theorem dir_eq (v : V) : dir v = node 0 (dirSection v) := by
  ext1 (_ | ⟨x, l⟩)
  · rfl
  · by_cases hx : x = 0 <;> simp [dir, dirSection, act, node, hx]

/-! ### Weights

The letters `a`, `b`, `c` and `d` weigh `3`, `3`, `2` and `1`. -/

private def toggleWeight (s : ZMod 2) : ℕ := if s = 0 then 0 else 3

private def dirWeight (v : V) : ℕ :=
  if v = 0 then 0 else if v = (1, 0) then 3 else if v = (0, 1) then 2 else 1

private def dirSectionWeight (v : V) (x : ZMod 2) : ℕ :=
  if x = 0 then toggleWeight (v.1 + v.2) else dirWeight (v.2, v.1 + v.2)

private theorem dirWeight_add : ∀ v w : V, dirWeight (v + w) ≤ dirWeight v + dirWeight w := by
  decide

private theorem dirSectionWeight_le : ∀ (v : V) (s : ZMod 2),
    6 * (dirSectionWeight v (0 + s) + dirSectionWeight v (1 + s)) ≤ 5 * (3 + dirWeight v) := by
  decide

/-- `Word g n` says that `g` is a product of letters of total weight `n`. -/
private inductive Word : Equiv.Perm Tree → ℕ → Prop
  | one : Word 1 0
  | mul_toggle {g n} (s : ZMod 2) : Word g n → Word (g * toggle s) (n + toggleWeight s)
  | mul_dir {g n} (v : V) : Word g n → Word (g * dir v) (n + dirWeight v)

/-- `Alt g n` says that `g` is a product of blocks `a * v`, with `v` in the four-group, of total
weight `n`. -/
private inductive Alt : Equiv.Perm Tree → ℕ → Prop
  | one : Alt 1 0
  | mul_block {g n} (v : V) : Alt g n → Alt (g * (toggle 1 * dir v)) (n + (3 + dirWeight v))

private theorem Word.mul {g h : Equiv.Perm Tree} {n m : ℕ} (hg : Word g n) (hh : Word h m) :
    Word (g * h) (n + m) := by
  induction hh with
  | one => simpa using hg
  | mul_toggle s _ ih => simpa only [mul_assoc, add_assoc] using ih.mul_toggle s
  | mul_dir v _ ih => simpa only [mul_assoc, add_assoc] using ih.mul_dir v

private theorem Word.mul_dirSection {g : Equiv.Perm Tree} {n : ℕ} (hg : Word g n) (v : V)
    (x : ZMod 2) : Word (g * dirSection v x) (n + dirSectionWeight v x) := by
  unfold dirSection dirSectionWeight
  split_ifs
  · exact hg.mul_toggle _
  · exact hg.mul_dir _

/-- Every word is `v * h` with `v` in the four-group and `h` alternating, of no larger weight. -/
private theorem Word.normal {g : Equiv.Perm Tree} {n : ℕ} (hg : Word g n) :
    ∃ v h m, Alt h m ∧ g = dir v * h ∧ dirWeight v + m ≤ n := by
  induction hg with
  | one => exact ⟨0, 1, 0, .one, by simp [dir_zero], le_rfl⟩
  | @mul_toggle g n s _ ih =>
    obtain ⟨v, h, m, hh, rfl, hle⟩ := ih
    obtain rfl | rfl := eq_zero_or_one s
    · exact ⟨v, h, m, hh, by simp [toggle, node_one], hle⟩
    · refine ⟨v, _, _, hh.mul_block 0, by simp [dir_zero, mul_assoc], ?_⟩
      change dirWeight v + (m + 3) ≤ n + 3
      omega
  | @mul_dir g n w _ ih =>
    obtain ⟨v, h, m, hh, rfl, hle⟩ := ih
    cases hh with
    | one => exact ⟨v + w, 1, 0, .one, by simp [dir_add], (dirWeight_add v w).trans (by omega)⟩
    | @mul_block h m u hh =>
      refine ⟨v, _, _, hh.mul_block (u + w), by simp [dir_add, mul_assoc], ?_⟩
      have := dirWeight_add u w
      omega

/-- The sections of an alternating word weigh together at most `5 / 6` of the word. -/
private theorem Alt.sections {g : Equiv.Perm Tree} {n : ℕ} (hg : Alt g n) :
    ∃ s f, ∃ p : ZMod 2 → ℕ,
      g = node s f ∧ (∀ x, Word (f x) (p x)) ∧ 6 * (p 0 + p 1) ≤ 5 * n := by
  induction hg with
  | one => exact ⟨0, 1, 0, node_one.symm, fun _ ↦ .one, le_rfl⟩
  | @mul_block g n v _ ih =>
    obtain ⟨s, f, p, rfl, hp, hle⟩ := ih
    refine ⟨1 + s, fun x ↦ f (x + 1) * dirSection v x, fun x ↦ p (x + 1) + dirSectionWeight v x,
      ?_, fun x ↦ (hp _).mul_dirSection v x, ?_⟩
    · rw [dir_eq, node_mul, node_mul]
      simp
    · have := dirSectionWeight_le v 0
      have h : (1 : ZMod 2) + 1 = 0 := rfl
      simp only [zero_add, add_zero, h] at this ⊢
      omega

/-- The sections of a word of weight `n` weigh together at most `5 / 6 * (n + 3)`. -/
private theorem Word.sections {g : Equiv.Perm Tree} {n : ℕ} (hg : Word g n) :
    ∃ s f, ∃ p : ZMod 2 → ℕ,
      g = node s f ∧ (∀ x, Word (f x) (p x)) ∧ 6 * (p 0 + p 1) ≤ 5 * (n + 3) := by
  obtain ⟨v, h, m, hh, rfl, hle⟩ := hg.normal
  obtain ⟨s, f, p, rfl, hp, hle'⟩ := hh.sections
  refine ⟨s, fun x ↦ dirSection v (x + s) * f x, fun x ↦ dirSectionWeight v (x + s) + p x,
    ?_, fun x ↦ ?_, ?_⟩
  · rw [dir_eq, node_mul, add_zero]
  · simpa using (Word.one.mul_dirSection v (x + s)).mul (hp x)
  · have := dirSectionWeight_le v s
    dsimp only
    omega

/-- Every word has finite order. -/
private theorem Word.isOfFinOrder {g : Equiv.Perm Tree} {n : ℕ} (hg : Word g n) :
    IsOfFinOrder g := by
  induction n using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    obtain ⟨v, h, m, hh, rfl, hle⟩ := hg.normal
    -- The conjugate `h * v` is `v` or an alternating word, whose sections have less total weight.
    refine IsConj.isOfFinOrder (isConj_iff.mpr ⟨dir v, by group⟩ : IsConj (h * dir v) _) ?_
    cases hh with
    | one =>
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, ?_⟩
      rw [one_mul, sq, ← dir_add, CharTwo.add_self_eq_zero, dir_zero]
    | @mul_block h m u hh =>
      obtain ⟨s, f, p, he, hp, hle'⟩ := (hh.mul_block (u + v)).sections
      have := dirWeight_add u v
      have hlt : p 0 + p 1 < n := by omega
      rw [mul_assoc, mul_assoc, ← dir_add, he]
      obtain rfl | rfl := eq_zero_or_one s
      · refine nodeHom.isOfFinOrder (IsOfFinOrder.pi fun x ↦ ih (p x) ?_ (hp x))
        fin_cases x <;> dsimp <;> omega
      · refine IsOfFinOrder.of_pow (n := 2) ?_ two_ne_zero
        rw [sq, node_mul]
        refine nodeHom.isOfFinOrder (x := fun x ↦ f (x + 1) * f x) (IsOfFinOrder.pi fun x ↦
          ih (p (x + 1) + p x) ?_ ((hp _).mul (hp x)))
        fin_cases x
        · change p 1 + p 0 < n
          omega
        · exact hlt

/-! ### The first Grigorchuk group -/

/-- The first Grigorchuk group, generated by `a`, `b`, `c` and `d`. -/
private def grigorchuk : Subgroup (Equiv.Perm Tree) :=
  Subgroup.closure (Set.range toggle ∪ Set.range dir)

private theorem toggle_mem (s : ZMod 2) : toggle s ∈ grigorchuk :=
  Subgroup.subset_closure (.inl ⟨s, rfl⟩)

private theorem dir_mem (v : V) : dir v ∈ grigorchuk :=
  Subgroup.subset_closure (.inr ⟨v, rfl⟩)

private theorem toggle_inv (s : ZMod 2) : (toggle s)⁻¹ = toggle s := by
  rw [inv_eq_iff_mul_eq_one, ← toggle_add, CharTwo.add_self_eq_zero]
  exact node_one

private theorem dir_inv (v : V) : (dir v)⁻¹ = dir v := by
  rw [inv_eq_iff_mul_eq_one, ← dir_add, CharTwo.add_self_eq_zero, dir_zero]

private theorem Word.mem {g : Equiv.Perm Tree} {n : ℕ} (hg : Word g n) : g ∈ grigorchuk := by
  induction hg with
  | one => exact grigorchuk.one_mem
  | mul_toggle s _ ih => exact grigorchuk.mul_mem ih (toggle_mem s)
  | mul_dir v _ ih => exact grigorchuk.mul_mem ih (dir_mem v)

private theorem exists_word {g : Equiv.Perm Tree} (hg : g ∈ grigorchuk) : ∃ n, Word g n := by
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨0, .one⟩
  | mul_right g _ y hy ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨s, rfl⟩ | ⟨v, rfl⟩ := hy
    · exact ⟨_, hn.mul_toggle s⟩
    · exact ⟨_, hn.mul_dir v⟩
  | mul_inv_cancel g _ y hy ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨s, rfl⟩ | ⟨v, rfl⟩ := hy
    · exact ⟨_, toggle_inv s ▸ hn.mul_toggle s⟩
    · exact ⟨_, dir_inv v ▸ hn.mul_dir v⟩

private theorem grigorchuk_isMulTorsion : IsMulTorsion grigorchuk := fun g ↦
  (exists_word g.2).elim fun _ hn ↦ Submonoid.isOfFinOrder_coe.mp hn.isOfFinOrder

/-- Every element of the group is the section below `0` of an element of the group that fixes the
first letter. -/
private theorem grigorchuk_le_map :
    grigorchuk ≤ (grigorchuk.comap nodeHom).map (Pi.evalMonoidHom _ 0) := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ (⟨s, rfl⟩ | ⟨v, rfl⟩)
  · refine ⟨dirSection (s, 0), ?_, by simp [dirSection]⟩
    change node 0 _ ∈ grigorchuk
    rw [← dir_eq]
    exact dir_mem _
  · let u : V := (v.1 + v.2, v.1)
    have h : toggle 1 * dir u * toggle 1 = nodeHom fun x ↦ dirSection u (x + 1) := by
      rw [dir_eq, node_mul, node_mul]
      rfl
    refine ⟨fun x ↦ dirSection u (x + 1), ?_, ?_⟩
    · change nodeHom _ ∈ grigorchuk
      rw [← h]
      exact grigorchuk.mul_mem (grigorchuk.mul_mem (toggle_mem 1) (dir_mem u)) (toggle_mem 1)
    · change dir (v.1, v.1 + v.2 + v.1) = dir v
      rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]

private theorem grigorchuk_infinite : Infinite grigorchuk := by
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  -- An injective map from the group to its elements that fix the first letter misses `a`.
  choose f hf hfg using fun g : grigorchuk ↦ grigorchuk_le_map g.2
  have hinj : Injective fun g ↦ (⟨nodeHom (f g), hf g⟩ : grigorchuk) := fun g h he ↦ by
    apply Subtype.ext
    rw [← hfg g, ← hfg h, (node_inj (congrArg Subtype.val he)).2]
  obtain ⟨g, hg⟩ := Finite.surjective_of_injective hinj ⟨toggle 1, toggle_mem 1⟩
  exact absurd (node_inj (congrArg Subtype.val hg)).1 (by decide)

/-! ### Growth of the Grigorchuk group -/

/-- The least weight of a word that represents `g`. -/
private noncomputable def len (g : grigorchuk) : ℕ := sInf {n | Word g n}

private theorem word_len (g : grigorchuk) : Word g (len g) :=
  Nat.sInf_mem (s := {n | Word g n}) (exists_word g.2)

private theorem len_le {g : grigorchuk} {n : ℕ} (hg : Word g n) : len g ≤ n := Nat.sInf_le hg

private theorem exists_sections (g : grigorchuk) : ∃ (s : ZMod 2) (h : ZMod 2 → grigorchuk),
    g.1 = node s (fun x ↦ h x) ∧ 6 * (len (h 0) + len (h 1)) ≤ 5 * (len g + 3) := by
  obtain ⟨s, f, p, hg, hp, hle⟩ := (word_len g).sections
  refine ⟨s, fun x ↦ ⟨f x, (hp x).mem⟩, hg, ?_⟩
  have h (x : ZMod 2) : len ⟨f x, (hp x).mem⟩ ≤ p x := len_le (hp x)
  have := h 0
  have := h 1
  dsimp only
  omega

/-- Convergence of the growth series at `6 / 5 * x` implies its convergence at `x`. -/
private theorem summable_step {x : ℝ} (hx : 0 < x)
    (h : Summable fun g ↦ Real.exp (-(6 / 5 * x) * len g)) :
    Summable fun g ↦ Real.exp (-x * len g) := by
  -- An element is determined by its action on the first letter and its two sections.
  choose s k hk hle using exists_sections
  have hF := (Summable.of_finite (f := fun _ : ZMod 2 ↦ (1 : ℝ))).mul_of_nonneg
    (h.mul_of_nonneg h (fun _ ↦ (Real.exp_pos _).le) fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ zero_le_one) fun _ ↦ by positivity
  have hinj : Injective fun g ↦ (s g, k g 0, k g 1) := fun g h he ↦ by
    obtain ⟨hs, h0, h1⟩ : s g = s h ∧ k g 0 = k h 0 ∧ k g 1 = k h 1 := by simpa using he
    apply Subtype.ext
    rw [hk g, hk h, hs]
    congr 1
    funext x
    obtain rfl | rfl := eq_zero_or_one x
    · rw [h0]
    · rw [h1]
  refine .of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun g ↦ ?_)
    ((hF.comp_injective hinj).mul_left (Real.exp (3 * x)))
  simp only [comp_apply, one_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have : (6 * (len (k g 0) + len (k g 1)) : ℝ) ≤ 5 * (len g + 3) := by exact_mod_cast hle g
  nlinarith

/-- The growth series converges at every large enough `x`. -/
private theorem summable_large : ∃ X : ℝ, ∀ x, X ≤ x →
    Summable fun g ↦ Real.exp (-x * len g) := by
  classical
  let S : Finset (Equiv.Perm Tree) := Finset.univ.image toggle ∪ Finset.univ.image dir
  have htoggle (s : ZMod 2) : toggle s ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  have hdir (v : V) : dir v ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  -- There are at most `S.card ^ n` elements of length `n`.
  have hS {g : Equiv.Perm Tree} {n : ℕ} (hg : Word g n) : g ∈ S ^ n := by
    have key {g y : Equiv.Perm Tree} {n w : ℕ} (hg : g ∈ S ^ n) (hy : y ∈ S)
        (h : w = 0 → y = 1) : g * y ∈ S ^ (n + w) := by
      rw [pow_add]
      refine Finset.mul_mem_mul hg ?_
      obtain rfl | hw := eq_or_ne w 0
      · simp [h rfl]
      · exact Finset.subset_pow (dir_zero ▸ hdir 0) hw hy
    induction hg with
    | one => simp
    | mul_toggle s _ ih =>
      refine key ih (htoggle s) fun h ↦ ?_
      obtain rfl | rfl := eq_zero_or_one s
      · exact node_one
      · exact absurd h (by decide)
    | mul_dir v _ ih =>
      have h : ∀ v, dirWeight v = 0 → v = 0 := by decide
      exact key ih (hdir v) fun hv ↦ by rw [h v hv, dir_zero]
  refine ⟨Real.log (S.card + 1), fun x hx ↦ ?_⟩
  let r := S.card * Real.exp (-x)
  have hr : r < 1 := by
    have := (Real.log_le_iff_le_exp (by positivity)).mp hx
    rw [show r = S.card / Real.exp x by rw [div_eq_mul_inv, ← Real.exp_neg],
      div_lt_one (Real.exp_pos x)]
    linarith
  refine summable_of_sum_le (c := ∑' n, r ^ n) (fun _ ↦ (Real.exp_pos _).le) fun u ↦ ?_
  calc
    _ = ∑ g ∈ u, Real.exp (-x) ^ len g := by simp_rw [← Real.exp_nat_mul, mul_comm]
    _ = ∑ n ∈ u.image len, (u.filter (len · = n)).card • Real.exp (-x) ^ n := Finset.sum_comp _ _
    _ ≤ ∑ n ∈ u.image len, r ^ n := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have h : (u.filter (len · = n)).card ≤ S.card ^ n :=
        (Finset.card_le_card_of_injOn Subtype.val
          (fun g hg ↦ (Finset.mem_filter.mp hg).2 ▸ hS (word_len g))
          Subtype.val_injective.injOn).trans Finset.card_pow_le
      rw [nsmul_eq_mul, mul_pow]
      gcongr
      exact_mod_cast h
    _ ≤ ∑' n, r ^ n :=
      (summable_geometric_of_lt_one (by positivity) hr).sum_le_tsum _ fun _ _ ↦ by positivity

/-- The growth series converges at every `x > 0`. -/
private theorem summable_exp_len {x : ℝ} (hx : 0 < x) :
    Summable fun g ↦ Real.exp (-x * len g) := by
  obtain ⟨X, hX⟩ := summable_large
  have h (n : ℕ) : ∀ x : ℝ, 0 < x → X ≤ (6 / 5) ^ n * x →
      Summable fun g ↦ Real.exp (-x * len g) := by
    induction n with
    | zero => exact fun x _ h ↦ hX x (by simpa using h)
    | succ n ih =>
      exact fun x hx h ↦ summable_step hx (ih _ (by positivity) (by rwa [← mul_assoc, ← pow_succ]))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (X / x) (show (1 : ℝ) < 6 / 5 by norm_num)
  exact h n x hx ((div_lt_iff₀ hx).mp hn).le

private theorem grigorchuk_isAmenable : IsAmenable grigorchuk :=
  isAmenable_of_summable_exp len (Nat.le_zero.mp (len_le .one))
    (fun g h ↦ len_le ((word_len g).mul (word_len h))) fun _ ↦ summable_exp_len

private theorem grigorchuk_not_isElementaryAmenable : ¬ IsElementaryAmenable grigorchuk := fun h ↦
  have : IsMulFG grigorchuk := inferInstanceAs (IsMulFG (Subgroup.closure _))
  not_finite_iff_infinite.mpr grigorchuk_infinite
    (finite_of_isElementaryAmenable h grigorchuk_isMulTorsion)

/-- **The answer to Kourovka Problem 8.6 is negative.** The Følner condition is not equivalent to
elementary amenability: some group has exactly one of these two properties.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 8.6 (not read; unverified); resolution:
R. I. Grigorchuk, On the Milnor problem of group growth, Soviet Math. Dokl. 28 (1983), 23-26. -/
public theorem amenableIffElementaryAmenable_refuted : ¬ amenableIffElementaryAmenable := fun h ↦
  grigorchuk_not_isElementaryAmenable ((h grigorchuk).mp grigorchuk_isAmenable)

end MathlibExt.GroupTheory.AmenableNotElementaryAmenableKourovka8Problem6Wanted
