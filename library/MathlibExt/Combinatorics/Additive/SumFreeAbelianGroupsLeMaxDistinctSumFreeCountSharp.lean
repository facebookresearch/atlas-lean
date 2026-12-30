/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.Additive.DistinctLinkGraph
public import MathlibExt.Combinatorics.Additive.LargeSumFreeSets
public import MathlibExt.Combinatorics.Additive.MaximalDistinctSumFreeSets
public import MathlibExt.Combinatorics.SimpleGraph.MaximalIndependentSets
public import MathlibExt.GroupTheory.FiniteAbelian.SubgroupCount
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Sharp lower bound on maximal distinct sum-free sets

`MetaMathlibExt.le_maxDistinctSumFreeCount_sharp` gives the two-term lower bound of Hassler and
Treglown for finite abelian groups of sufficiently large order and sufficiently large index of
the subgroup of elements killed by two.

For each nonzero character to `ZMod 2` and each element `s` of its kernel killed by two,
take zero, `s`, and one representative from each orbit of negation and translation by `s` in
the odd coset. Most choices have witnesses that force every maximal extension to determine the
character, the element `s`, and the representatives. Singleton orbits account for the smaller
exponential term.
-/

namespace MetaMathlibExt

open Finset

namespace SharpDistinctSumFree

variable {G : Type*} [AddCommGroup G]

private lemma zmodTwo : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma negTwo (z : ZMod 2) : -z = z := by
  rcases zmodTwo z with rfl | rfl <;> decide

private abbrev TwoTorsion (G : Type*) [AddCommGroup G] := {x : G // x + x = 0}

private abbrev OddCoset (χ : G →+ ZMod 2) := {x : G // χ x = 1}

private structure Parameter (G : Type*) [AddCommGroup G] where
  χ : G →+ ZMod 2
  nonzero : χ ≠ 0
  s : G
  hs : s + s = 0
  hχs : χ s = 0

variable (p : Parameter G)

private theorem char_surjective {χ : G →+ ZMod 2} (hχ : χ ≠ 0) :
    Function.Surjective χ := by
  intro b
  rcases zmodTwo b with rfl | rfl
  · exact ⟨0, map_zero χ⟩
  · by_contra! h
    apply hχ
    ext x
    exact (zmodTwo (χ x)).resolve_right (h x)

private def oddNeg (x : OddCoset p.χ) : OddCoset p.χ :=
  ⟨-x.1, by rw [map_neg, negTwo, x.2]⟩

private def oddShift (x : OddCoset p.χ) : OddCoset p.χ :=
  ⟨x.1 + p.s, by rw [map_add, x.2, p.hχs, add_zero]⟩

/-- The orbit under negation and translation by an element killed by two. -/
private def blockRel (s x y : G) : Prop :=
  y = x ∨ y = -x ∨ y = x + s ∨ y = -x + s

private theorem neg_shift (x : G) : -(x + p.s) = -x + p.s := by
  have hs : -p.s = p.s := neg_eq_of_add_eq_zero_right p.hs
  rw [neg_add, hs]

private theorem shift_shift (x : G) : x + p.s + p.s = x := by
  rw [add_assoc, p.hs, add_zero]

private def blockSetoid : Setoid (OddCoset p.χ) where
  r x y := blockRel p.s x.1 y.1
  iseqv := by
    constructor
    · intro x
      exact Or.inl rfl
    · intro x y h
      change blockRel p.s x.1 y.1 at h
      rcases h with h | h | h | h <;>
        simp [blockRel, h, shift_shift]
    · intro x y z h k
      change blockRel p.s x.1 y.1 at h
      change blockRel p.s y.1 z.1 at k
      rcases h with h | h | h | h <;> rcases k with k | k | k | k <;>
        simp only [blockRel, k, h, neg_shift, neg_neg, shift_shift] <;> tauto

private abbrev Block := Quotient (blockSetoid p)

private noncomputable instance instLocalAuto1 : DecidableEq (Block p) := Classical.decEq _

private def block (x : OddCoset p.χ) : Block p := Quotient.mk _ x

private theorem block_eq {x y : OddCoset p.χ} :
    block p x = block p y ↔ blockRel p.s x.1 y.1 :=
  by
    change @Quotient.mk _ (blockSetoid p) x = Quotient.mk _ y ↔ (blockSetoid p).r x y
    exact Quotient.eq

private theorem block_neg (x : OddCoset p.χ) : block p (oddNeg p x) = block p x :=
  ((block_eq p).2 (Or.inr (Or.inl rfl))).symm

private theorem block_shift (x : OddCoset p.χ) : block p (oddShift p x) = block p x :=
  ((block_eq p).2 (Or.inr (Or.inr (Or.inl rfl)))).symm

private noncomputable def representative (b : Block p) : OddCoset p.χ := b.out

private theorem block_rep (b : Block p) : block p (representative p b) = b :=
  Quotient.out_eq b

private abbrev Fiber (b : Block p) := {x : OddCoset p.χ // block p x = b}

private abbrev Choice := (b : Block p) → Fiber p b

private def chosen (w : Choice p) (x : OddCoset p.χ) : Prop := (w (block p x)).1 = x

private def sample (w : Choice p) : Set G :=
  insert p.s (insert 0 {x | ∃ hx : p.χ x = 1, chosen p w ⟨x, hx⟩})

private theorem mem_sample_odd (w : Choice p) (x : OddCoset p.χ) :
    x.1 ∈ sample p w ↔ chosen p w x := by
  have hs : x.1 ≠ p.s := fun h => by simpa [h, p.hχs] using x.2
  have hz : x.1 ≠ 0 := fun h => by simpa [h] using x.2
  simp [sample, hs, hz, x.2]

private theorem mem_sample_even (w : Choice p) {x : G} (hx : p.χ x = 0) :
    x ∈ sample p w ↔ x = p.s ∨ x = 0 := by
  simp [sample, hx]

private theorem sample_injective : Function.Injective (sample p) := by
  intro w v he
  funext b
  let x := (w b).1
  have hb : block p x = b := (w b).2
  have hw : chosen p w x := by unfold chosen; rw [hb]
  have hv := (mem_sample_odd p v x).1 (he ▸ (mem_sample_odd p w x).2 hw)
  unfold chosen at hv
  rw [hb] at hv
  exact Subtype.ext hv.symm

private theorem sample_sumFree (w : Choice p) :
    IsDistinctSumFreeSet (sample p w) := by
  have unique {x y : OddCoset p.χ} (hx : x.1 ∈ sample p w) (hy : y.1 ∈ sample p w)
      (h : blockRel p.s x.1 y.1) : y.1 = x.1 := by
    have hb := (block_eq p).2 h
    have h1 := (mem_sample_odd p w x).1 hx
    have h2 := (mem_sample_odd p w y).1 hy
    unfold chosen at h1 h2
    rw [hb] at h1
    exact congrArg Subtype.val (h2.symm.trans h1)
  have mixed {x t : G} (hx : p.χ x = 1) (ht : p.χ t = 0) (hm : x ∈ sample p w)
      (htm : t ∈ sample p w) (hz : x + t ∈ sample p w) : x + t = x := by
    rcases (mem_sample_even p w ht).1 htm with rfl | rfl
    · exact unique (x := ⟨x, hx⟩) (y := ⟨_, by rw [map_add, hx, p.hχs, add_zero]⟩)
        hm hz (Or.inr (Or.inr (Or.inl rfl)))
    · exact add_zero x
  intro x hx y hy hxy hzx hzy hz
  rcases zmodTwo (p.χ x) with hx₀ | hx₁ <;> rcases zmodTwo (p.χ y) with hy₀ | hy₁
  · rcases (mem_sample_even p w hx₀).1 hx with rfl | rfl <;>
      rcases (mem_sample_even p w hy₀).1 hy with rfl | rfl <;> simp_all
  · exact hzy ((add_comm x y).trans (mixed hy₁ hx₀ hy hx (add_comm x y ▸ hz)))
  · exact hzx (mixed hx₁ hy₀ hx hy hz)
  · have h₀ : p.χ (x + y) = 0 := by rw [map_add, hx₁, hy₁]; decide
    apply hxy.symm
    apply unique (x := ⟨x, hx₁⟩) (y := ⟨y, hy₁⟩) hx hy
    rcases (mem_sample_even p w h₀).1 hz with hs | hs
    · exact Or.inr (Or.inr (Or.inr (by rw [← hs]; abel)))
    · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_right hs))

private theorem saturation (w : Choice p) {M : Set G}
    (hM : IsDistinctSumFreeSet M) (hsub : sample p w ⊆ M)
    {x : G} (hx : p.χ x = 1) (hm : x ∈ M) : x ∈ sample p w := by
  let a : OddCoset p.χ := ⟨x, hx⟩
  let y := (w (block p a)).1
  have hb : block p y = block p a := (w _).2
  have hy : y.1 ∈ sample p w := (mem_sample_odd p w y).2 (by unfold chosen; rw [hb])
  have he (t : G) (ht : p.χ t = 0) : y.1 ≠ t ∧ x ≠ t := by
    constructor <;> intro h
    · simpa [h, ht] using y.2
    · simp [h, ht] at hx
  have h₀ : (0 : G) ∈ M := hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hs : p.s ∈ M := hsub (Set.mem_insert _ _)
  by_contra hn
  have hne : x ≠ y.1 := fun h => hn (h ▸ hy)
  have bad (t : G) (ht : p.χ t = 0) (htM : t ∈ M) (hsum : x + y.1 = t) : False :=
    hM _ hm _ (hsub hy) hne (hsum.trans_ne (he t ht).2.symm)
      (hsum.trans_ne (he t ht).1.symm) (hsum ▸ htM)
  have rel := (block_eq p).1 hb
  change blockRel p.s y.1 x at rel
  rcases rel with h | h | h | h
  · exact hne h
  · exact bad 0 (map_zero _) h₀ (by rw [h, neg_add_cancel])
  · exact hM _ (hsub hy) _ hs (he _ p.hχs).1 (h.symm.trans_ne hne)
      (h.symm.trans_ne (he _ p.hχs).2) (h ▸ hm)
  · exact bad p.s p.hχs hs (by rw [h]; abel)

open scoped Classical in
private theorem card_filter_le (b : Block p) (S : Finset (OddCoset p.χ)) :
    (S.filter fun x => block p x = b).card ≤ 4 := by
  classical
  let a := representative p b
  let U : Finset G := {a.1, -a.1, a.1 + p.s, -a.1 + p.s}
  have hU : U.card ≤ 4 := by
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (by simp)))))
  refine (card_le_card_of_injOn (fun x : OddCoset p.χ => x.1) ?_ ?_).trans hU
  · intro x hx
    have h := (mem_filter.1 hx).2
    have hm := (block_eq p).1 ((block_rep p b).trans h.symm)
    simpa [U, blockRel] using hm
  · exact fun _ _ _ _ h => Subtype.ext h

variable [Fintype G]

private noncomputable instance instLocalAuto2 : Fintype (Block p) := by
  classical
  exact Fintype.ofSurjective (block p) Quotient.mk_surjective

private noncomputable instance instLocalAuto3 (b : Block p) : Fintype (Fiber p b) := by
  classical
  unfold Fiber
  infer_instance

private theorem odd_card {χ : G →+ ZMod 2} (hχ : χ ≠ 0) :
    2 * Fintype.card (OddCoset χ) = Fintype.card G := by
  classical
  obtain ⟨a, ha⟩ := char_surjective hχ 1
  let e : {x : G // χ x = 0} ≃ OddCoset χ :=
    { toFun := fun x => ⟨x.1 + a, by rw [map_add, x.2, ha, zero_add]⟩
      invFun := fun x => ⟨x.1 - a, by rw [map_sub, x.2, ha, sub_self]⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun x => Subtype.ext (sub_add_cancel _ _) }
  have h := Fintype.card_congr (Equiv.sumCompl (fun x : G => χ x = 0))
  have he := Fintype.card_congr e
  have hn : Fintype.card {x : G // ¬ χ x = 0} = Fintype.card (OddCoset χ) := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    rcases zmodTwo (χ x) with h | h <;> simp [h]
  rw [Fintype.card_sum, he, hn] at h
  omega

private theorem fiber_card_le (b : Block p) : Fintype.card (Fiber p b) ≤ 4 := by
  classical
  simpa only [Fiber, Fintype.card_subtype] using card_filter_le p b univ

private theorem fiber_card_pos (b : Block p) : 0 < Fintype.card (Fiber p b) :=
  Fintype.card_pos_iff.mpr ⟨⟨representative p b, block_rep p b⟩⟩

private theorem singleton_properties (b : Block p) (h : Fintype.card (Fiber p b) = 1) :
    p.s = 0 ∧ (representative p b).1 + (representative p b).1 = 0 := by
  let x := representative p b
  have hb : block p x = b := block_rep p b
  have hs : Subsingleton (Fiber p b) := (Fintype.card_le_one_iff_subsingleton).mp h.le
  have uniq (y : OddCoset p.χ) (hy : block p y = block p x) : y.1 = x.1 :=
    congrArg (fun t : Fiber p b => t.1.1) (hs.elim ⟨y, hy.trans hb⟩ ⟨x, hb⟩)
  have hshift : x.1 + p.s = x.1 := uniq _ (block_shift p x)
  have hneg : -x.1 = x.1 := uniq _ (block_neg p x)
  exact ⟨add_left_cancel (hshift.trans (add_zero x.1).symm), by
    simpa only [hneg] using neg_add_cancel x.1⟩

section Counting

variable {A I : Type*}

open scoped Classical in
/-- Select tests whose two coordinates are all distinct. -/
private theorem pack_tests [DecidableEq I] (f g : A → I) (m : ℕ) (S : Finset A)
    (hne : ∀ x ∈ S, f x ≠ g x)
    (hf : ∀ b, (S.filter fun x => f x = b).card ≤ 4)
    (hg : ∀ b, (S.filter fun x => g x = b).card ≤ 4)
    (hm : 16 * m ≤ S.card) :
    ∃ k : Fin m → A, (∀ i, k i ∈ S) ∧
      Function.Injective (fun j : Fin m × Bool => if j.2 then f (k j.1) else g (k j.1)) := by
  classical
  induction m generalizing S with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun a _ _ => a.1.elim0⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S.card)
    let U := (S.filter fun x => f x = f a) ∪ (S.filter fun x => f x = g a) ∪
      (S.filter fun x => g x = f a) ∪ (S.filter fun x => g x = g a)
    let T := S \ U
    have hU : U.card ≤ 16 := by
      have h₁ := card_union_le (S.filter fun x => f x = f a) (S.filter fun x => f x = g a)
      have h₂ := card_union_le
        ((S.filter fun x => f x = f a) ∪ (S.filter fun x => f x = g a))
        (S.filter fun x => g x = f a)
      have h₃ := card_union_le
        (((S.filter fun x => f x = f a) ∪ (S.filter fun x => f x = g a)) ∪
          (S.filter fun x => g x = f a)) (S.filter fun x => g x = g a)
      dsimp [U]
      have := hf (f a)
      have := hf (g a)
      have := hg (f a)
      have := hg (g a)
      omega
    have hT : T ⊆ S := sdiff_subset
    have hcard : 16 * m ≤ T.card := by
      have := card_le_card_sdiff_add_card (s := S) (t := U)
      change S.card ≤ T.card + U.card at this
      omega
    obtain ⟨k, hk, hinj⟩ := ih T (fun x hx => hne x (hT hx))
      (fun b => (card_le_card (filter_subset_filter _ hT)).trans (hf b))
      (fun b => (card_le_card (filter_subset_filter _ hT)).trans (hg b)) hcard
    have hd (x : A) (hx : x ∈ T) :
        f x ≠ f a ∧ f x ≠ g a ∧ g x ≠ f a ∧ g x ≠ g a := by
      have h := (mem_sdiff.1 hx).2
      simpa [U, hT hx, or_assoc] using h
    refine ⟨Fin.cons a k, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using hT (hk j)
    · rintro ⟨i, b⟩ ⟨j, c⟩
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · cases b <;> cases c <;> simp_all [ne_comm, hne a ha]
      · have := hd (k j') (hk j')
        cases b <;> cases c <;> simp_all [ne_comm]
        grind
      · have := hd (k i') (hk i')
        cases b <;> cases c <;> simp_all [ne_comm]
      · intro h
        have h' : (i', b) = (j', c) := hinj (by simpa using h)
        exact congrArg (fun z : Fin m × Bool => (z.1.succ, z.2)) h'

variable [Fintype I]

open scoped Classical in
/-- One forbidden pattern on each pair costs at least a sixteenth of the choices. -/
private theorem card_avoid_pairs [DecidableEq I] (U : I → Type*) [∀ i, Fintype (U i)]
    (hU : ∀ i, Fintype.card (U i) ≤ 4) (m : ℕ) (e : Fin m × Bool → I)
    (he : Function.Injective e) (c : ∀ i, U (e (i, true)) × U (e (i, false))) :
    (Fintype.card {w : ∀ i, U i // ∀ i, (w (e (i, true)), w (e (i, false))) ≠ c i} : ℝ) ≤
      (15 / 16 : ℝ) ^ m * Fintype.card ((i : I) → U i) := by
  classical
  let R := {j : I // j ∉ Set.range e}
  let E : (Fin m × Bool) ⊕ R ≃ I :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl R)).trans (Equiv.Set.sumCompl (Set.range e))
  let P (i : Fin m) := U (e (i, true)) × U (e (i, false))
  let Q (i : Fin m) := {u : P i // u ≠ c i}
  let W := {w : ∀ i, U i // ∀ i, (w (e (i, true)), w (e (i, false))) ≠ c i}
  let F (w : W) : (∀ i, Q i) × (∀ j : R, U j.1) :=
    (fun i => ⟨_, w.2 i⟩, fun j => w.1 j.1)
  have hF : Function.Injective F := by
    intro w v h
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨⟨i, b⟩, rfl⟩ := hj
      cases b
      · exact congrArg (fun z => (z.1 i).1.2) h
      · exact congrArg (fun z => (z.1 i).1.1) h
    · exact congrArg (fun z => z.2 ⟨j, hj⟩) h
  have full : Fintype.card ((i : I) → U i) =
      (∏ i, Fintype.card (P i)) * Fintype.card ((j : R) → U j.1) := by
    rw [Fintype.card_pi, ← Fintype.prod_equiv E _ (fun j => Fintype.card (U j)) (fun _ => rfl),
      Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, P, Fintype.card_prod, Fintype.card_pi]
    rfl
  have hq (i : Fin m) : (Fintype.card (Q i) : ℝ) ≤ 15 / 16 * Fintype.card (P i) := by
    have hi : Fintype.card (P i) ≤ 16 := by
      change Fintype.card (_ × _) ≤ 16
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul (hU _) (hU _)
    have hp : 0 < Fintype.card (P i) := Fintype.card_pos_iff.mpr ⟨c i⟩
    have hcard : Fintype.card (Q i) = Fintype.card (P i) - 1 := by
      simp [Q, Fintype.card_subtype_compl]
    rw [hcard, Nat.cast_sub hp, Nat.cast_one]
    linarith [show (Fintype.card (P i) : ℝ) ≤ 16 by exact_mod_cast hi]
  have bound := Fintype.card_le_of_injective F hF
  rw [Fintype.card_prod, Fintype.card_pi] at bound
  change (Fintype.card W : ℝ) ≤ _
  rw [full]
  push_cast
  calc
    _ ≤ (∏ i, (Fintype.card (Q i) : ℝ)) * Fintype.card ((j : R) → U j.1) := by
      exact_mod_cast bound
    _ ≤ (∏ i, (15 / 16 : ℝ) * Fintype.card (P i)) * Fintype.card ((j : R) → U j.1) := by
      gcongr with i
      exact hq i
    _ = _ := by rw [prod_mul_distrib]; simp [mul_assoc, div_pow]

end Counting

section Witnesses

private def shiftEven (t : G) (ht : p.χ t = 0) (x : OddCoset p.χ) : OddCoset p.χ :=
  ⟨x.1 + t, by rw [map_add, x.2, ht, add_zero]⟩

omit [Fintype G] in
private theorem shiftEven_injective (t : G) (ht : p.χ t = 0) :
    Function.Injective (shiftEven p t ht) :=
  fun _ _ h => Subtype.ext (add_right_cancel (congrArg Subtype.val h))

open scoped Classical in
private theorem double_fiber_le (a : G) (U : Finset (OddCoset p.χ)) :
    (U.filter fun x => x.1 + x.1 = a).card ≤ Fintype.card (TwoTorsion G) := by
  classical
  by_cases h : (U.filter fun x => x.1 + x.1 = a).Nonempty
  · obtain ⟨q, hq⟩ := h
    have hq' := (mem_filter.1 hq).2
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun x : ↥(U.filter fun x => x.1 + x.1 = a) =>
        (⟨x.1.1 - q.1, ?_⟩ : TwoTorsion G)) ?_
    · have hx := (mem_filter.1 x.2).2
      calc
        _ = (x.1.1 + x.1.1) - (q.1 + q.1) := by abel
        _ = 0 := by rw [hx, hq', sub_self]
    · exact fun x y hxy => Subtype.ext (Subtype.ext
        (sub_left_injective (congrArg Subtype.val hxy)))
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

omit [Fintype G] in
private theorem blocked_shift {t : G} (ht : p.χ t = 0)
    (ht₀ : t ≠ 0) (hts : t ≠ p.s) (x : OddCoset p.χ)
    (h : block p x = block p (shiftEven p t ht x)) :
    x.1 + x.1 = -t ∨ x.1 + x.1 = p.s - t := by
  have hh := (block_eq p).1 h
  change x.1 + t = x.1 ∨ x.1 + t = -x.1 ∨
    x.1 + t = x.1 + p.s ∨ x.1 + t = -x.1 + p.s at hh
  rcases hh with hh | hh | hh | hh
  · exact (ht₀ (add_left_cancel (hh.trans (add_zero _).symm))).elim
  · left
    calc
      x.1 + x.1 = x.1 + ((x.1 + t) - t) := by rw [add_sub_cancel_right]
      _ = -t := by rw [hh]; abel
  · exact (hts (add_left_cancel hh)).elim
  · right
    calc
      x.1 + x.1 = x.1 + ((x.1 + t) - t) := by rw [add_sub_cancel_right]
      _ = p.s - t := by rw [hh]; abel

private theorem card_le_of_imp {X : Type*} {P Q : X → Prop}
    [Fintype (Subtype P)] [Fintype (Subtype Q)] (h : ∀ x, P x → Q x) :
    Fintype.card {x // P x} ≤ Fintype.card {x // Q x} :=
  Fintype.card_le_of_injective (fun x => ⟨x.1, h x.1 x.2⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun z : Subtype Q => z.1) h))

set_option maxHeartbeats 1000000 in
-- Packing pairs involves dependent fibers over the quotient of the odd coset.
open scoped Classical in
private theorem failed_witness (m : ℕ) {t : G} (ht : p.χ t = 0)
    (ht₀ : t ≠ 0) (hts : t ≠ p.s) (U : Finset (OddCoset p.χ))
    (hU : 16 * m + 4 * Fintype.card (TwoTorsion G) ≤ U.card) :
    (Fintype.card {w : Choice p //
      ¬ ∃ x ∈ U, x.1 ∈ sample p w ∧ x.1 + t ∈ sample p w} : ℝ) ≤
        (15 / 16 : ℝ) ^ m * (Fintype.card (Choice p) : ℝ) := by
  classical
  let y := shiftEven p t ht
  let b (a : G) := U.filter (fun x => x.1 + x.1 = a)
  let D := b (-t) ∪ b (p.s - t)
  let S := U \ D
  have hD : D.card ≤ 4 * Fintype.card (TwoTorsion G) := by
    have h₁ := card_union_le (b (-t)) (b (p.s - t))
    have h₂ : (b (-t)).card ≤ _ := double_fiber_le p (-t) U
    have h₃ : (b (p.s - t)).card ≤ _ := double_fiber_le p (p.s - t) U
    dsimp only [D]
    omega
  have hS : 16 * m ≤ S.card := by
    have h := card_le_card_sdiff_add_card (s := U) (t := D)
    change U.card ≤ S.card + D.card at h
    omega
  let L (x : ↥S) := block p x.1
  let R (x : ↥S) := block p (y x.1)
  have hh (x : ↥S) : L x ≠ R x := by
    intro he
    have hx := mem_sdiff.1 x.2
    rcases blocked_shift p ht ht₀ hts x.1 he with hd | hd <;>
      exact hx.2 (by simp [D, b, hx.1, hd])
  have hL (q : Block p) : (univ.filter fun x => L x = q).card ≤ 4 := by
    refine (card_le_card_of_injOn (fun x : ↥S => x.1) ?_ Subtype.val_injective.injOn).trans
      (card_filter_le p q S)
    intro x hx
    exact mem_filter.2 ⟨x.2, (mem_filter.1 hx).2⟩
  have hR (q : Block p) : (univ.filter fun x => R x = q).card ≤ 4 := by
    refine (card_le_card_of_injOn (fun x : ↥S => y x.1) ?_
      ((shiftEven_injective p t ht).comp Subtype.val_injective).injOn).trans
      (card_filter_le p q univ)
    intro x hx
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
  obtain ⟨k, _, hk⟩ := pack_tests L R m univ (fun x _ => hh x) hL hR
    (by simpa only [card_univ, Fintype.card_coe] using hS)
  let e (j : Fin m × Bool) := if j.2 then L (k j.1) else R (k j.1)
  let c (i : Fin m) : Fiber p (e (i, true)) × Fiber p (e (i, false)) :=
    (⟨(k i).1, rfl⟩, ⟨y (k i).1, rfl⟩)
  let X := {w : Choice p // ¬ ∃ x ∈ U, x.1 ∈ sample p w ∧ x.1 + t ∈ sample p w}
  let Y := {w : Choice p // ∀ i, (w (e (i, true)), w (e (i, false))) ≠ c i}
  have avoid (w : X) (i : Fin m) :
      (w.1 (e (i, true)), w.1 (e (i, false))) ≠ c i := by
    intro he
    have hleft := congrArg (fun z : Fiber p (e (i, true)) × Fiber p (e (i, false)) => z.1.1) he
    have hright := congrArg (fun z : Fiber p (e (i, true)) × Fiber p (e (i, false)) => z.2.1) he
    exact w.2 ⟨(k i).1, (mem_sdiff.1 (k i).2).1, (mem_sample_odd p w.1 (k i).1).2 hleft,
      (mem_sample_odd p w.1 (y (k i).1)).2 hright⟩
  let f (w : X) : Y := ⟨w.1, avoid w⟩
  have hf : Function.Injective f := fun w v he => Subtype.ext (congrArg (fun z : Y => z.1) he)
  have hXY : Nat.card X ≤ Nat.card Y := Nat.card_le_card_of_injective f hf
  have bound := card_avoid_pairs (Fiber p) (fiber_card_le p) m e hk c
  simp only [← Nat.card_eq_fintype_card] at bound ⊢
  exact (Nat.cast_le.mpr hXY).trans bound

private theorem card_add_fiber {J : Type*} [AddCommGroup J] [Fintype J]
    (f : G →+ J) (hf : Function.Surjective f) (k : J) :
    Fintype.card J * Nat.card {x : G // f x = k} = Fintype.card G := by
  classical
  let e (j : J) : {x : G // f x = j} ≃ {x : G // f x = k} := by
    let a := Classical.choose (hf (k - j))
    have ha := Classical.choose_spec (hf (k - j))
    exact
      { toFun := fun x => ⟨x.1 + a, by rw [map_add, x.2, ha]; abel⟩
        invFun := fun x => ⟨x.1 - a, by rw [map_sub, x.2, ha, sub_sub_cancel]⟩
        left_inv := fun x => Subtype.ext (add_sub_cancel_right _ _)
        right_inv := fun x => Subtype.ext (sub_add_cancel _ _) }
  let E := (Equiv.sigmaCongrRight e).symm.trans (Equiv.sigmaFiberEquiv f)
  simpa [Nat.card_eq_fintype_card, Fintype.card_sigma] using Fintype.card_congr E

omit [Fintype G] in
private theorem exists_one_zero {χ ψ : G →+ ZMod 2}
    (hχ : χ ≠ 0) (hne : χ ≠ ψ) :
    ∃ x, χ x = 1 ∧ ψ x = 0 := by
  by_contra! h
  have hone (x : G) (hx : χ x = 1) : ψ x = 1 :=
    (zmodTwo (ψ x)).resolve_left (h x hx)
  obtain ⟨a, ha⟩ := char_surjective hχ 1
  apply hne
  ext x
  rcases zmodTwo (χ x) with hx | hx
  · have hxa : χ (x + a) = 1 := by rw [map_add, hx, ha, zero_add]
    have he := hone (x + a) hxa
    rw [map_add, hone a ha] at he
    rw [hx]
    exact (add_right_cancel (he.trans (zero_add (1 : ZMod 2)).symm)).symm
  · exact hx.trans (hone x hx).symm

omit [Fintype G] in
private theorem double_char_surjective {χ ψ : G →+ ZMod 2} (hχ : χ ≠ 0) (hψ : ψ ≠ 0)
    (hne : χ ≠ ψ) : Function.Surjective (χ.prod ψ) := by
  obtain ⟨a, ha, ha'⟩ := exists_one_zero hχ hne
  obtain ⟨b, hb, hb'⟩ := exists_one_zero hψ hne.symm
  rintro ⟨i, j⟩
  rcases zmodTwo i with rfl | rfl <;> rcases zmodTwo j with rfl | rfl
  · exact ⟨0, map_zero _⟩
  · exact ⟨b, Prod.ext hb' hb⟩
  · exact ⟨a, Prod.ext ha ha'⟩
  · exact ⟨a + b, by exact Prod.ext (by simp [ha, hb']) (by simp [ha', hb])⟩

private def trials (n : ℕ) := 12 * (n / 1024)

private abbrev Characters (G : Type*) [AddCommGroup G] := G →+ ZMod 2

/-- The first witnesses rule out additional nonzero kernel elements. The second distinguish
characters by exhibiting two chosen points in the other kernel. -/
private noncomputable def passes (D : Finset (Characters G)) (w : Choice p) :
    G ⊕ ↥D → Prop
  | Sum.inl t => p.χ t = 0 → t ≠ 0 → t ≠ p.s →
      ∃ x : OddCoset p.χ, x.1 ∈ sample p w ∧ x.1 + t ∈ sample p w
  | Sum.inr ψ => p.χ ≠ ψ.1 →
      ∃ x y : OddCoset p.χ, ψ.1 x.1 = 0 ∧ ψ.1 y.1 = 0 ∧
        x.1 ≠ y.1 ∧ x.1 ∈ sample p w ∧ y.1 ∈ sample p w

open scoped Classical in
private theorem failure_le (D : Finset (Characters G))
    (hD : ∀ χ ∈ D, χ ≠ 0)
    (hlarge : 64 ≤ Fintype.card G)
    (hsmall : 4096 * Fintype.card (TwoTorsion G) ≤ Fintype.card G) (test : G ⊕ ↥D) :
    (Fintype.card {w : Choice p // ¬ passes p D w test} : ℝ) ≤
      (15 / 16 : ℝ) ^ trials (Fintype.card G) * (Fintype.card (Choice p) : ℝ) := by
  classical
  let n := Fintype.card G
  let m := trials n
  have hsize : 16 * m + 4 * Fintype.card (TwoTorsion G) ≤ n / 4 := by
    dsimp only [m, trials, n]
    omega
  rcases test with t | ψ
  · by_cases ht : p.χ t = 0 ∧ t ≠ 0 ∧ t ≠ p.s
    · have he := odd_card p.nonzero
      have hu : 16 * m + 4 * Fintype.card (TwoTorsion G) ≤ (univ : Finset (OddCoset p.χ)).card := by
        simp only [card_univ]
        dsimp only [n] at hsize
        omega
      apply le_trans _ (failed_witness p m ht.1 ht.2.1 ht.2.2 univ hu)
      apply Nat.cast_le.mpr
      refine card_le_of_imp ?_
      intro w hw h
      exact hw (fun _ _ _ => by simpa using h)
    · have h0 : IsEmpty {w : Choice p // ¬ passes p D w (Sum.inl t)} :=
        ⟨fun w => w.2 (fun h₁ h₂ h₃ => (ht ⟨h₁, h₂, h₃⟩).elim)⟩
      rw [Fintype.card_of_isEmpty, Nat.cast_zero]
      positivity
  · by_cases hne : p.χ ≠ ψ.1
    · let χψ := p.χ.prod ψ.1
      have hχψ := double_char_surjective p.nonzero (hD ψ.1 ψ.2) hne
      have h₁ (k : ZMod 2 × ZMod 2) : 4 * Fintype.card {x : G // χψ x = k} = n := by
        simpa [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, n] using
          card_add_fiber χψ hχψ k
      let V : Finset G := univ.filter fun x => χψ x = 0
      have hV : 4 * V.card = n := by simpa [V, Fintype.card_subtype] using h₁ 0
      have hc : ({0, p.s} : Finset G).card < V.card := by
        have hl : ({0, p.s} : Finset G).card ≤ 2 :=
          (card_insert_le _ _).trans (by simp)
        omega
      obtain ⟨t, ht, hts⟩ := exists_mem_notMem_of_card_lt_card hc
      have ht' : p.χ t = 0 ∧ ψ.1 t = 0 := by
        have h := (mem_filter.1 ht).2
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      have ht₀ : t ≠ 0 := fun h => hts (by simp [h])
      have hts' : t ≠ p.s := fun h => hts (by simp [h])
      let U : Finset (OddCoset p.χ) := univ.filter fun x => ψ.1 x.1 = 0
      let E : ↥U ≃ {x : G // χψ x = (1, 0)} :=
        { toFun := fun x => ⟨x.1.1, Prod.ext x.1.2 (mem_filter.1 x.2).2⟩
          invFun := fun x => ⟨⟨x.1, congrArg Prod.fst x.2⟩,
            mem_filter.2 ⟨mem_univ _, congrArg Prod.snd x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have he := Fintype.card_congr E
      rw [Fintype.card_coe] at he
      have hu : 16 * m + 4 * Fintype.card (TwoTorsion G) ≤ U.card := by
        have := h₁ (1, 0)
        omega
      apply le_trans _ (failed_witness p m ht'.1 ht₀ hts' U hu)
      apply Nat.cast_le.mpr
      apply card_le_of_imp
      intro w hw h
      obtain ⟨x, hx, hxw, hyw⟩ := h
      have hx' := (mem_filter.1 hx).2
      apply hw
      intro _
      refine ⟨x, shiftEven p t ht'.1 x, hx', ?_, ?_, hxw, hyw⟩
      · change ψ.1 (x.1 + t) = 0
        rw [map_add, hx', ht'.2, add_zero]
      · exact fun hh => ht₀ (add_left_cancel (hh.symm.trans (add_zero _).symm))
    · have h0 : IsEmpty {w : Choice p // ¬ passes p D w (Sum.inr ψ)} :=
        ⟨fun w => w.2 (fun h => (hne h).elim)⟩
      rw [Fintype.card_of_isEmpty, Nat.cast_zero]
      positivity

private abbrev Good (D : Finset (Characters G)) :=
  {w : Choice p // ∀ i, passes p D w i}

open scoped Classical in
private theorem good_count (D : Finset (Characters G)) (hD : ∀ χ ∈ D, χ ≠ 0)
    (hlarge : 64 ≤ Fintype.card G)
    (hsmall : 4096 * Fintype.card (TwoTorsion G) ≤ Fintype.card G)
    (hd : D.card ≤ Fintype.card G) :
    (1 - (2 * Fintype.card G) * (15 / 16 : ℝ) ^ trials (Fintype.card G)) *
      (Fintype.card (Choice p) : ℝ) ≤ (Fintype.card (Good p D) : ℝ) := by
  classical
  let W := Choice p
  let B (i : G ⊕ ↥D) : Finset W := univ.filter fun w => ¬ passes p D w i
  let bad : Finset W := univ.biUnion B
  let good : Finset W := univ.filter fun w => ∀ i, passes p D w i
  have hb (i : G ⊕ ↥D) : ((B i).card : ℝ) ≤
      (15 / 16 : ℝ) ^ trials (Fintype.card G) * (Fintype.card (Choice p) : ℝ) := by
    simpa [B, Fintype.card_subtype] using failure_le p D hD hlarge hsmall i
  have hbad : (bad.card : ℝ) ≤
      (2 * Fintype.card G) * ((15 / 16 : ℝ) ^ trials (Fintype.card G) *
        (Fintype.card (Choice p) : ℝ)) := by
    calc
      (bad.card : ℝ) ≤ ∑ i, ((B i).card : ℝ) := by
        exact_mod_cast card_biUnion_le (s := univ) (t := B)
      _ ≤ ∑ _i : G ⊕ ↥D, (15 / 16 : ℝ) ^ trials (Fintype.card G) *
          (Fintype.card (Choice p) : ℝ) := sum_le_sum fun i _ => hb i
      _ ≤ _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_sum, Fintype.card_coe]
        gcongr
        exact_mod_cast (show Fintype.card G + D.card ≤ 2 * Fintype.card G by omega)
  have heq : univ \ bad = good := by
    ext w
    simp [bad, good, B]
  have hs := card_sdiff_add_card_eq_card (show bad ⊆ univ from subset_univ _)
  rw [heq, card_univ] at hs
  have hR : (good.card : ℝ) + bad.card = (Fintype.card (Choice p) : ℝ) := by exact_mod_cast hs
  have hg : good.card = Fintype.card (Good p D) := by
    rw [Fintype.card_subtype]
  rw [hg] at hR
  linarith

omit [Fintype G] in
private theorem extension_even {D : Finset (Characters G)} (w : Good p D) {M : Set G}
    (hM : IsDistinctSumFreeSet M) (hsub : sample p w.1 ⊆ M)
    {t : G} (ht : p.χ t = 0) (ht₀ : t ≠ 0) (hm : t ∈ M) : t = p.s := by
  by_contra hts
  obtain ⟨x, hx, hy⟩ := w.2 (Sum.inl t) ht ht₀ hts
  have hxt : x.1 ≠ t := fun h => by
    have h' := x.2
    simp [h, ht] at h'
  have hx₀ : x.1 ≠ 0 := fun h => by
    have h' := x.2
    simp [h] at h'
  exact hM x.1 (hsub hx) t hm hxt
    (fun h => ht₀ (add_left_cancel (h.trans (add_zero _).symm)))
    (fun h => hx₀ (add_right_cancel (h.trans (zero_add _).symm))) (hsub hy)

omit [Fintype G] in
private theorem parameter_ext {p q : Parameter G} (hχ : p.χ = q.χ) (hs : p.s = q.s) : p = q := by
  cases p
  cases q
  cases hχ
  cases hs
  rfl

open scoped Classical in
private theorem sum_good_le {J : Type*} [Fintype J] (D : Finset (Characters G))
    (P : J → Parameter G) (hP : Function.Injective P) (hD : ∀ i, (P i).χ ∈ D) :
    (∑ i, (Fintype.card (Good (P i) D) : ℝ)) ≤ maxDistinctSumFreeCount G := by
  classical
  let X := Σ i, Good (P i) D
  have hmax (x : X) : ∃ M : Set G,
      sample (P x.1) x.2.1 ⊆ M ∧ Maximal IsDistinctSumFreeSet M :=
    Finite.exists_le_maximal (sample_sumFree (P x.1) x.2.1)
  choose M hsub hM using hmax
  let f (x : X) : {M : Set G // Maximal IsDistinctSumFreeSet M} := ⟨M x, hM x⟩
  have hinj : Function.Injective f := by
    intro x y h
    have hxy : M x = M y := congrArg (fun T : {M : Set G // Maximal IsDistinctSumFreeSet M} =>
      T.1) h
    have hsubx : sample (P x.1) x.2.1 ⊆ M y := hxy ▸ hsub x
    have hχ : (P x.1).χ = (P y.1).χ := by
      by_contra hne
      obtain ⟨a, b, ha, hb, hab, haw, hbw⟩ := x.2.2 (Sum.inr ⟨_, hD y.1⟩) hne
      have ha₀ : a.1 ≠ 0 := fun h => by have he := a.2; simp [h] at he
      have hb₀ : b.1 ≠ 0 := fun h => by have he := b.2; simp [h] at he
      exact hab ((extension_even (P y.1) y.2 (hM y).prop (hsub y) ha ha₀ (hsubx haw)).trans
        (extension_even (P y.1) y.2 (hM y).prop (hsub y) hb hb₀ (hsubx hbw)).symm)
    have hs : (P x.1).s = (P y.1).s := by
      by_cases hx : (P x.1).s = 0
      · by_cases hy : (P y.1).s = 0
        · exact hx.trans hy.symm
        · exact (extension_even (P x.1) x.2 (hM x).prop (hsub x)
            (hχ ▸ (P y.1).hχs) hy (hxy.symm ▸ hsub y (Set.mem_insert _ _))).symm
      · exact extension_even (P y.1) y.2 (hM y).prop (hsub y)
          (hχ ▸ (P x.1).hχs) hx (hsubx (Set.mem_insert _ _))
    have hi : x.1 = y.1 := hP (parameter_ext hχ hs)
    obtain ⟨i, w⟩ := x
    obtain ⟨j, v⟩ := y
    change i = j at hi
    subst j
    apply congrArg (Sigma.mk i)
    apply Subtype.ext
    apply sample_injective (P i)
    ext z
    rcases zmodTwo ((P i).χ z) with hz | hz
    · rw [mem_sample_even _ _ hz, mem_sample_even _ _ hz]
    · exact ⟨fun h => saturation (P i) v.1 (hM ⟨i, v⟩).prop (hsub ⟨i, v⟩) hz (hsubx h),
        fun h => saturation (P i) w.1 (hM ⟨i, w⟩).prop (hsub ⟨i, w⟩) hz (hxy.symm ▸ hsub ⟨i, v⟩ h)⟩
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_sigma] at hc
  change _ ≤ Fintype.card (↑{M : Set G | Maximal IsDistinctSumFreeSet M} : Type _) at hc
  rw [Set.fintypeCard_eq_ncard] at hc
  exact_mod_cast hc

end Witnesses

section Product

variable {r₁ : ℕ}

private abbrev ProductGroup {r₁ : ℕ} (α : Fin r₁ → ℕ) (r₂ : ℕ) (K : Type*) :=
  ((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K

private abbrev Coefficients (r₁ r₂ : ℕ) := (Fin r₁ → ZMod 2) × (Fin r₂ → ZMod 2)

private theorem card_double_zmod (m : ℕ) [NeZero m] (hm : 2 ∣ m) :
    Fintype.card (TwoTorsion (ZMod m)) = 2 := by
  calc
    _ = Nat.card ((nsmulAddMonoidHom (α := ZMod m) 2).ker) := by
      rw [← Nat.card_eq_fintype_card]
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight (fun x => by
        change x + x = 0 ↔ (2 : ℕ) • x = 0
        rw [two_nsmul])
    _ = 2 := by
      rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.gcd_eq_right hm]

open scoped Classical in
private theorem torsion_card_prod (α : Fin r₁ → ℕ) (hα : ∀ i, 2 ≤ α i) (r₂ : ℕ)
    (K : Type*) [AddCommGroup K] [Fintype K] (hK : Odd (Fintype.card K)) :
    Fintype.card (TwoTorsion (ProductGroup α r₂ K)) = 2 ^ (r₁ + r₂) := by
  classical
  have ht (k : K) (hk : k + k = 0) : k = 0 := by
    have h₂ : addOrderOf k ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by simpa [two_nsmul] using hk)
    have hcard : addOrderOf k ∣ Fintype.card K := addOrderOf_dvd_card
    have h := Nat.dvd_gcd hcard h₂
    rw [Nat.coprime_two_right.mpr hK, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h
    exact h
  let instLocalAuto4 : Unique (TwoTorsion K) :=
    ⟨⟨⟨0, zero_add 0⟩⟩, fun x => Subtype.ext (ht x.1 x.2)⟩
  let e : TwoTorsion (ProductGroup α r₂ K) ≃
      (∀ i, TwoTorsion (ZMod (2 ^ α i))) × (Fin r₂ → TwoTorsion (ZMod 2)) × TwoTorsion K :=
    (Equiv.subtypeEquivRight (fun x => by
      change x + x = 0 ↔
        (∀ i, x.1 i + x.1 i = 0) ∧ (∀ i, x.2.1 i + x.2.1 i = 0) ∧ x.2.2 + x.2.2 = 0
      simp only [Prod.ext_iff, funext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
        Prod.snd_zero, Pi.add_apply, Pi.zero_apply])).trans
      (Equiv.subtypeProdEquivProd.trans (Equiv.prodCongr Equiv.subtypePiEquivPi
        (Equiv.subtypeProdEquivProd.trans
          (Equiv.prodCongr Equiv.subtypePiEquivPi (Equiv.refl _)))))
  have ha (i : Fin r₁) : Fintype.card (TwoTorsion (ZMod (2 ^ α i))) = 2 :=
    card_double_zmod _ (dvd_pow_self 2 (by have := hα i; omega))
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_pi,
    Fintype.card_fun, Fintype.card_unique (α := TwoTorsion K), mul_one, Fintype.card_fin,
    card_double_zmod 2 dvd_rfl,
    Finset.prod_congr rfl (fun i _ => ha i), Finset.prod_const, card_univ, Fintype.card_fin,
    pow_add]

private def modTwo (a : ℕ) (ha : 2 ≤ a) : ZMod (2 ^ a) →+ ZMod 2 :=
  (ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)).toAddMonoidHom

private theorem modTwo_one (a : ℕ) (ha : 2 ≤ a) : modTwo a ha 1 = 1 :=
  map_one (ZMod.castHom (dvd_pow_self 2 (by omega : a ≠ 0)) (ZMod 2))

private theorem modTwo_torsion (a : ℕ) (ha : 2 ≤ a) (z : ZMod (2 ^ a))
    (hz : z + z = 0) : modTwo a ha z = 0 := by
  have hd : 2 ^ a ∣ z.val + z.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val]
    exact hz
  have hd' : 4 ∣ z.val + z.val := (pow_dvd_pow 2 ha).trans hd
  have h₂ : 2 ∣ z.val := by
    obtain ⟨k, hk⟩ := hd'
    exact ⟨k, by omega⟩
  rw [← ZMod.natCast_zmod_val z]
  change (ZMod.castHom (dvd_pow_self 2 (by omega : a ≠ 0)) (ZMod 2)) (z.val : ZMod (2 ^ a)) = 0
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  exact h₂

private noncomputable def coefficientChar (α : Fin r₁ → ℕ) (hα : ∀ i, 2 ≤ α i)
    {r₂ : ℕ} {K : Type*} [AddCommGroup K] (v : Coefficients r₁ r₂) :
    Characters (ProductGroup α r₂ K) where
  toFun x := (∑ i, v.1 i * modTwo (α i) (hα i) (x.1 i)) + ∑ j, v.2 j * x.2.1 j
  map_zero' := by simp
  map_add' x y := by simp [mul_add, sum_add_distrib, add_add_add_comm]

private theorem coefficientChar_zero (α : Fin r₁ → ℕ) (hα : ∀ i, 2 ≤ α i)
    {r₂ : ℕ} {K : Type*} [AddCommGroup K] :
    coefficientChar α hα (0 : Coefficients r₁ r₂) = (0 : Characters (ProductGroup α r₂ K)) := by
  ext x
  simp [coefficientChar]

set_option maxHeartbeats 650000 in
-- Evaluation on a coordinate vector reduces a sum over varying cyclic factors.
private theorem coefficientChar_injective (α : Fin r₁ → ℕ) (hα : ∀ i, 2 ≤ α i)
    (r₂ : ℕ) (K : Type*) [AddCommGroup K] :
    Function.Injective (coefficientChar α hα (r₂ := r₂) (K := K)) := by
  classical
  intro v w h
  apply Prod.ext <;> funext i
  · have he := DFunLike.congr_fun h (Pi.single i 1, 0, 0)
    have hsingle (u : Coefficients r₁ r₂) :
        coefficientChar α hα u (Pi.single i 1, 0, (0 : K)) = u.1 i := by
      unfold coefficientChar
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply, mul_zero, sum_const_zero,
        add_zero]
      rw [sum_eq_single i]
      · simp [Pi.single_eq_same, modTwo_one]
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    simpa only [hsingle] using he
  · have he := DFunLike.congr_fun h (0, Pi.single i 1, 0)
    simpa [coefficientChar, Pi.single_apply, mul_ite] using he

private def VanishesOnTorsion (χ : Characters G) : Prop :=
  ∀ x : TwoTorsion G, χ x.1 = 0

private theorem coefficientChar_vanishes (α : Fin r₁ → ℕ) (hα : ∀ i, 2 ≤ α i)
    {r₂ : ℕ} {K : Type*} [AddCommGroup K] (v : Coefficients r₁ r₂) :
    VanishesOnTorsion (coefficientChar α hα (K := K) v) ↔ v.2 = 0 := by
  classical
  constructor
  · intro h
    funext i
    let s : ProductGroup α r₂ K := (0, Pi.single i 1, 0)
    have hs : s + s = 0 := by
      refine Prod.ext (by simp [s]) (Prod.ext (funext fun j => ?_) (by simp [s]))
      change (Pi.single i 1 : Fin r₂ → ZMod 2) j + (Pi.single i 1 : Fin r₂ → ZMod 2) j = 0
      simp only [Pi.single_apply]
      split <;> decide
    simpa [s, coefficientChar, Pi.single_apply, mul_ite] using h ⟨s, hs⟩
  · intro h x
    have ht (i : Fin r₁) : x.1.1 i + x.1.1 i = 0 :=
      congrArg (fun z : ProductGroup α r₂ K => z.1 i) x.2
    simp [coefficientChar, h, modTwo_torsion _ _ _ (ht _)]

open scoped Classical in
private theorem exists_characters (α : Fin r₁ → ℕ) (hα : ∀ i, 2 ≤ α i) (r₂ : ℕ)
    (K : Type*) [AddCommGroup K] :
    ∃ D : Finset (Characters (ProductGroup α r₂ K)), (∀ χ ∈ D, χ ≠ 0) ∧
      D.card = 2 ^ (r₁ + r₂) - 1 ∧
      (D.filter VanishesOnTorsion).card = 2 ^ r₁ - 1 := by
  classical
  let f := coefficientChar α hα (r₂ := r₂) (K := K)
  have hf : Function.Injective f := coefficientChar_injective α hα r₂ K
  let U : Finset (Coefficients r₁ r₂) := univ.erase 0
  let D := U.image f
  have hz : f 0 = 0 := coefficientChar_zero α hα
  refine ⟨D, ?_, ?_, ?_⟩
  · intro χ hχ h
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hχ
    exact (mem_erase.1 hv).1 (hf (h.trans hz.symm))
  · rw [card_image_of_injective _ hf]
    simp [U, Coefficients, Fintype.card_prod, ZMod.card, pow_add]
  · have hfilter : D.filter VanishesOnTorsion =
        ((univ.erase (0 : Fin r₁ → ZMod 2)).image (fun a => f (a, 0))) := by
      ext χ
      constructor
      · intro h
        obtain ⟨hv, ha⟩ := mem_filter.1 h
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 hv
        have hb : b = 0 := (coefficientChar_vanishes α hα (a, b)).1 ha
        subst b
        refine mem_image.2 ⟨a, mem_erase.2 ⟨?_, mem_univ _⟩, rfl⟩
        exact fun h => (mem_erase.1 hab).1 (by simp [h])
      · intro h
        obtain ⟨a, ha, rfl⟩ := mem_image.1 h
        refine mem_filter.2 ⟨mem_image.2 ⟨(a, 0), ?_, rfl⟩,
          (coefficientChar_vanishes α hα (a, 0)).2 rfl⟩
        exact mem_erase.2 ⟨fun h => (mem_erase.1 ha).1
          (congrArg Prod.fst h), mem_univ _⟩
    rw [hfilter, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst (hf h))]
    simp [ZMod.card]

end Product

section Aggregate

open Filter Topology

private abbrev TorsionFiber (χ : Characters G) (z : ZMod 2) :=
  {x : TwoTorsion G // χ x.1 = z}

open scoped Classical in
private theorem torsion_fiber_sizes (χ : Characters G) :
    if VanishesOnTorsion χ then
      Nat.card (TorsionFiber χ 0) = Fintype.card (TwoTorsion G) ∧
        Nat.card (TorsionFiber χ 1) = 0
    else
      2 * Nat.card (TorsionFiber χ 0) = Fintype.card (TwoTorsion G) ∧
        2 * Nat.card (TorsionFiber χ 1) = Fintype.card (TwoTorsion G) := by
  classical
  split_ifs with h
  · let e : TorsionFiber χ 0 ≃ TwoTorsion G :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, h x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have : IsEmpty (TorsionFiber χ 1) := ⟨fun x => zero_ne_one ((h x.1).symm.trans x.2)⟩
    exact ⟨(Nat.card_congr e).trans Nat.card_eq_fintype_card, by simp⟩
  · let T : AddSubgroup G := (nsmulAddMonoidHom (α := G) 2).ker
    let e : T ≃ TwoTorsion G :=
      Equiv.subtypeEquivRight (fun x => by
        change (2 : ℕ) • x = 0 ↔ x + x = 0
        rw [two_nsmul])
    let f : T →+ ZMod 2 := χ.comp T.subtype
    have hf : f ≠ 0 := by
      intro he
      apply h
      intro x
      exact DFunLike.congr_fun he (e.symm x)
    have h' (z : ZMod 2) : Nat.card {x : T // f x = z} = Nat.card (TorsionFiber χ z) := by
      apply Nat.card_congr
      exact Equiv.subtypeEquiv e (fun _ => Iff.rfl)
    have ha (z : ZMod 2) := card_add_fiber f (char_surjective hf) z
    have he := Fintype.card_congr e
    simpa only [Fintype.card_fin, ZMod.card, h', he] using And.intro (ha 0) (ha 1)

private noncomputable abbrev largeWeight (n : ℕ) : ℝ := (2 : ℝ) ^ ((n : ℝ) / 4)

private noncomputable abbrev smallWeight (n a : ℕ) : ℝ := (2 : ℝ) ^ ((n : ℝ) / 4 - (a : ℝ) / 4)

open scoped Classical in
private noncomputable def weight (p : Parameter G) : ℝ :=
  if p.s = 0 then
    (2 : ℝ) ^ ((Fintype.card G : ℝ) / 4 - (Nat.card (TorsionFiber p.χ 1) : ℝ) / 2)
  else largeWeight (Fintype.card G)

/-- A block of size two, three, or four has at least two to the power of half its size many
choices. Each singleton loses a factor of the square root of two. -/
private theorem weight_le (p : Parameter G) :
    weight p ≤ (Fintype.card (Choice p) : ℝ) := by
  classical
  let k (b : Block p) := Fintype.card (Fiber p b)
  let T := univ.filter fun b => k b = 1
  let t := if p.s = 0 then Nat.card (TorsionFiber p.χ 1) else 0
  have ht : T.card ≤ t := by
    by_cases hs : p.s = 0
    · let f (b : ↥T) : TorsionFiber p.χ 1 :=
        ⟨⟨(representative p b.1).1, (singleton_properties p _ (mem_filter.1 b.2).2).2⟩,
          (representative p b.1).2⟩
      have hinj : Function.Injective f := by
        intro b c h
        have he : representative p b.1 = representative p c.1 :=
          Subtype.ext (congrArg (fun z : TorsionFiber p.χ 1 => z.1.1) h)
        exact Subtype.ext (by simpa only [block_rep] using congrArg (block p) he)
      simpa [t, hs, Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hinj
    · have hT : T = ∅ := eq_empty_iff_forall_notMem.mpr fun b hb =>
        hs (singleton_properties p b (mem_filter.1 hb).2).1
      simp [hT]
  have hsum : Fintype.card (OddCoset p.χ) = ∑ b, k b := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (block p)).symm
  have hprod : Fintype.card (Choice p) = ∏ b, k b := Fintype.card_pi
  have localBound (j : ℕ) (hj : 0 < j) (hj' : j ≤ 4) :
      2 ^ j ≤ j ^ 2 * (if j = 1 then 2 else 1) := by interval_cases j <;> decide
  have hn : 2 ^ Fintype.card (OddCoset p.χ) ≤ Fintype.card (Choice p) ^ 2 * 2 ^ t := by
    calc
      _ = ∏ b, 2 ^ k b := by rw [prod_pow_eq_pow_sum, hsum]
      _ ≤ ∏ b, (k b ^ 2 * (if k b = 1 then 2 else 1)) :=
        Finset.prod_le_prod fun b _ =>
          localBound _ (fiber_card_pos p b) (fiber_card_le p b)
      _ = Fintype.card (Choice p) ^ 2 * 2 ^ T.card := by
        rw [prod_mul_distrib, prod_pow, ← hprod]
        congr 1
        rw [← prod_filter, prod_const]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht)
  have hn' : (2 : ℝ) ^ Fintype.card (OddCoset p.χ) ≤
      (Fintype.card (Choice p) : ℝ) ^ 2 * 2 ^ t := by exact_mod_cast hn
  have he : ((Fintype.card G : ℝ) / 4 - t / 2) * (2 : ℕ) = Fintype.card (OddCoset p.χ) - t := by
    have h : (2 : ℝ) * Fintype.card (OddCoset p.χ) = Fintype.card G := by
      exact_mod_cast odd_card p.nonzero
    push_cast
    linarith
  have hweight : weight p = (2 : ℝ) ^ ((Fintype.card G : ℝ) / 4 - t / 2) := by
    by_cases hs : p.s = 0 <;> simp [weight, t, hs, largeWeight]
  rw [hweight]
  apply (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num), he, Real.rpow_sub (by norm_num),
    Real.rpow_natCast, Real.rpow_natCast]
  exact (div_le_iff₀ (by positivity)).2 hn'

private def mkParameter (χ : Characters G) (hχ : χ ≠ 0) (x : TorsionFiber χ 0) :
    Parameter G := ⟨χ, hχ, x.1.1, x.1.2, x.2⟩

open scoped Classical in
private theorem sum_weight_fiber (χ : Characters G) (hχ : χ ≠ 0) :
    (∑ x : TorsionFiber χ 0, weight (mkParameter χ hχ x)) =
      if VanishesOnTorsion χ then
        Fintype.card (TwoTorsion G) * largeWeight (Fintype.card G)
      else
        ((Fintype.card (TwoTorsion G) : ℝ) / 2 - 1) * largeWeight (Fintype.card G) +
          smallWeight (Fintype.card G) (Fintype.card (TwoTorsion G)) := by
  classical
  let z : TorsionFiber χ 0 := ⟨⟨0, zero_add 0⟩, map_zero χ⟩
  rw [← sum_erase_add _ _ (mem_univ z)]
  have hsz (x : TorsionFiber χ 0) (hx : x ∈ univ.erase z) :
      weight (mkParameter χ hχ x) = largeWeight (Fintype.card G) := by
    have h : x.1.1 ≠ 0 := fun hz =>
      (mem_erase.1 hx).1 (Subtype.ext (Subtype.ext hz))
    simp [weight, mkParameter, h]
  rw [Finset.sum_congr rfl hsz, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ z), card_univ,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨z⟩), Nat.cast_one]
  have hz : (mkParameter χ hχ z).s = 0 := rfl
  simp only [weight, hz, ite_true]
  change _ + (2 : ℝ) ^ ((Fintype.card G : ℝ) / 4 - (Nat.card (TorsionFiber χ 1) : ℝ) / 2) = _
  have hf := torsion_fiber_sizes χ
  split_ifs at hf ⊢ with h
  · rw [← Nat.card_eq_fintype_card, hf.1, hf.2]
    simp only [Nat.cast_zero, zero_div, sub_zero, largeWeight]
    ring
  · rw [← Nat.card_eq_fintype_card]
    have h0 : (2 : ℝ) * Nat.card (TorsionFiber χ 0) = Fintype.card (TwoTorsion G) := by
      exact_mod_cast hf.1
    have h1 : (2 : ℝ) * Nat.card (TorsionFiber χ 1) = Fintype.card (TwoTorsion G) := by
      exact_mod_cast hf.2
    rw [show (Nat.card (TorsionFiber χ 0) : ℝ) = Fintype.card (TwoTorsion G) / 2 by linarith,
      show (Nat.card (TorsionFiber χ 1) : ℝ) / 2 = Fintype.card (TwoTorsion G) / 4 by linarith]

private theorem loss_tends_to_zero {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n a : ℕ, n₀ ≤ n → 4096 * a ≤ n →
      2 * (n : ℝ)^3 * (15 / 16 : ℝ) ^ trials n * (2 : ℝ) ^ ((a : ℝ) / 4) ≤ min 1 η := by
  let q : ℝ := 2 ^ (-(1 / 2048) : ℝ)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one 3 hq0 hq1
  have hpos : 0 < min 1 η / 4 := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually_le_const hpos)
  refine ⟨n₀, fun n a hn ha => ?_⟩
  have h1 : (15 / 16 : ℝ) ^ trials n ≤ (2 : ℝ) ^ (1 - (n : ℝ) / 1024) := by
    unfold trials
    rw [pow_mul]
    calc
      _ ≤ (2 : ℝ) ^ (-(n / 1024 : ℕ) : ℝ) := by
        rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h : n < 1024 * (n / 1024 + 1) := by omega
        have h' : (n : ℝ) < 1024 * ((n / 1024 : ℕ) + (1 : ℝ)) := by exact_mod_cast h
        linarith
  have ha' : (4096 : ℝ) * a ≤ n := by exact_mod_cast ha
  have h2 : (2 : ℝ) ^ (1 - (n : ℝ) / 1024) * 2 ^ ((a : ℝ) / 4) ≤ 2 * q ^ n := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    dsimp [q]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    conv_rhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc
    _ ≤ 2 * (n : ℝ)^3 * ((2 : ℝ) ^ (1 - (n : ℝ) / 1024) * 2 ^ ((a : ℝ) / 4)) := by
      rw [← mul_assoc]
      gcongr
    _ ≤ 2 * (n : ℝ)^3 * (2 * q ^ n) := by gcongr
    _ = 4 * ((n : ℝ)^3 * q ^ n) := by ring
    _ ≤ _ := by linarith [hn₀ n hn]

open scoped Classical in
/-- Sum the contributions of all character and torsion-element pairs. -/
private theorem total_weight_bound (D : Finset (Characters G)) (hD : ∀ χ ∈ D, χ ≠ 0)
    (hd : D.card ≤ Fintype.card G) (hn : 64 ≤ Fintype.card G)
    (ha : 4096 * Fintype.card (TwoTorsion G) ≤ Fintype.card G) :
    let n := Fintype.card G
    let a := Fintype.card (TwoTorsion G)
    let v := (D.filter VanishesOnTorsion).card
    (v : ℝ) * (a * largeWeight n) +
        ((D.card : ℝ) - v) * (((a : ℝ) / 2 - 1) * largeWeight n + smallWeight n a) ≤
      maxDistinctSumFreeCount G + 2 * (n : ℝ) ^ 3 * (15 / 16 : ℝ) ^ trials n * largeWeight n := by
  classical
  intro n a v
  let J := Σ χ : D, TorsionFiber χ.1 0
  let P (j : J) := mkParameter j.1.1 (hD _ j.1.2) j.2
  have hP : Function.Injective P := by
    rintro ⟨χ, x⟩ ⟨ψ, y⟩ he
    have hc : χ = ψ := Subtype.ext (congrArg Parameter.χ he)
    subst ψ
    exact congrArg (Sigma.mk χ) (Subtype.ext (Subtype.ext (congrArg Parameter.s he)))
  have hJ : Fintype.card J ≤ n * n := by
    change Fintype.card (Σ χ : D, TorsionFiber χ.1 0) ≤ n * n
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _χ : D, n := sum_le_sum fun χ _ =>
        (Fintype.card_subtype_le _).trans (Fintype.card_subtype_le (fun x : G => x + x = 0))
      _ ≤ _ := by simpa using Nat.mul_le_mul_right n hd
  let E := (2 * (n : ℝ)) * (15 / 16 : ℝ) ^ trials n
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hL : 0 ≤ largeWeight n := Real.rpow_nonneg (by norm_num) _
  have per (j : J) : weight (P j) ≤ (Fintype.card (Good (P j) D) : ℝ) + E * largeWeight n := by
    have hw : weight (P j) ≤ largeWeight n := by
      unfold weight
      split_ifs
      · apply Real.rpow_le_rpow_of_exponent_le one_le_two
        change _ - _ ≤ (Fintype.card G : ℝ) / 4
        exact sub_le_self _ (by positivity)
      · exact le_rfl
    by_cases h : 0 ≤ 1 - E
    · have hg := (mul_le_mul_of_nonneg_left (weight_le (P j)) h).trans
          (good_count (P j) D hD hn ha hd)
      change (1 - E) * weight (P j) ≤ _ at hg
      linarith [mul_le_mul_of_nonneg_left hw hE]
    · have he : largeWeight n ≤ E * largeWeight n := by
        simpa using mul_le_mul_of_nonneg_right (show 1 ≤ E by linarith) hL
      exact (hw.trans he).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  let A := (a : ℝ) * largeWeight n
  let B := ((a : ℝ) / 2 - 1) * largeWeight n + smallWeight n a
  have hsum : (∑ j, weight (P j)) = (v : ℝ) * A + ((D.card : ℝ) - v) * B := by
    calc
      _ = ∑ χ : D, if VanishesOnTorsion χ.1 then A else B := by
        rw [Fintype.sum_sigma]
        exact sum_congr rfl fun χ _ => sum_weight_fiber χ.1 (hD χ.1 χ.2)
      _ = _ := by
        rw [D.sum_coe_sort (fun χ => if VanishesOnTorsion χ then A else B), sum_ite]
        simp only [sum_const, nsmul_eq_mul]
        have hc := D.card_filter_add_card_filter_not VanishesOnTorsion
        have hc' : (v : ℝ) + (D.filter fun χ => ¬ VanishesOnTorsion χ).card = D.card := by
          exact_mod_cast hc
        rw [show ((D.filter fun χ => ¬ VanishesOnTorsion χ).card : ℝ) = D.card - v by linarith]
  rw [← hsum]
  calc
    _ ≤ ∑ j, ((Fintype.card (Good (P j) D) : ℝ) + E * largeWeight n) :=
      sum_le_sum fun j _ => per j
    _ = (∑ j, (Fintype.card (Good (P j) D) : ℝ)) + Fintype.card J * (E * largeWeight n) := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ maxDistinctSumFreeCount G + ((n : ℝ) * n) * (E * largeWeight n) := by
      apply add_le_add (sum_good_le D P hP (fun j => j.1.2))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (mul_nonneg hE hL)
    _ = _ := by dsimp only [E]; ring

end Aggregate

end SharpDistinctSumFree

open SharpDistinctSumFree

/-- **Sharp lower bound on maximal distinct sum-free sets.** Write $f^*_{\max}(G)$ for the number
of maximal distinct sum-free subsets of an abelian group $G$. There is a natural number $C$ such
that for every real $\eta > 0$ there is $n_0$ with the following property. Let $r_1, r_2 \ge 0$
with $r = r_1 + r_2 \ge 1$, let $\alpha_1, \dots, \alpha_{r_1} \ge 2$, let $K$ be a finite
abelian group of odd order, and let
$G = \mathbb{Z}_{2^{\alpha_1}} \oplus \dots \oplus \mathbb{Z}_{2^{\alpha_{r_1}}} \oplus
\mathbb{Z}_2^{r_2} \oplus K$ have order $n$. If $n \ge n_0$ and $n / 2^r \ge C$, then
$$(2^{2r-1} + 2^{r+r_1-1} - 2^{r+1} + 2^{r_1})\, 2^{n/4} +
(2^r - 2^{r_1} - \eta)\, 2^{n/4 - 2^{r-2}} \le f^*_{\max}(G).$$

Source: Nathanaël Hassler and Andrew Treglown, *Notes on Sum-Free Sets in Abelian Groups*,
INTEGERS 26 (2026), Article A97, Theorem 6 (`integers-2026-A97-thm-6`). -/
public theorem le_maxDistinctSumFreeCount_sharp :
    ∃ C : ℕ, ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ (r₁ r₂ : ℕ) (α : Fin r₁ → ℕ) (K : Type)
      [AddCommGroup K] [Fintype K], 1 ≤ r₁ + r₂ → (∀ i, 2 ≤ α i) → Odd (Fintype.card K) →
      n₀ ≤ Fintype.card (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) →
      (C : ℝ) ≤ (Fintype.card (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) : ℝ) /
        2 ^ (r₁ + r₂) →
      ((2 : ℝ) ^ (2 * (r₁ + r₂) - 1) + 2 ^ (r₁ + r₂ + r₁ - 1) - 2 ^ (r₁ + r₂ + 1) + 2 ^ r₁) *
            (2 : ℝ) ^ ((Fintype.card
              (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) : ℝ) / 4) +
          ((2 : ℝ) ^ (r₁ + r₂) - 2 ^ r₁ - η) *
            (2 : ℝ) ^ ((Fintype.card
              (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) : ℝ) / 4 -
                (2 : ℝ) ^ ((r₁ + r₂ : ℝ) - 2)) ≤
        (maxDistinctSumFreeCount
          (((i : Fin r₁) → ZMod (2 ^ α i)) × (Fin r₂ → ZMod 2) × K) : ℝ) := by
  classical
  refine ⟨4096, fun η hη => ?_⟩
  obtain ⟨n₁, hloss⟩ := loss_tends_to_zero hη
  refine ⟨max 64 n₁, ?_⟩
  intro r₁ r₂ α K _ _ hr hα hK hn hratio
  let G := ProductGroup α r₂ K
  let n := Fintype.card G
  let r := r₁ + r₂
  let a := 2 ^ r
  let b := 2 ^ r₁
  have htor : Fintype.card (TwoTorsion G) = a := torsion_card_prod α hα r₂ K hK
  have hratio' : (4096 : ℝ) * (2 : ℝ) ^ r ≤ n := (le_div_iff₀ (by positivity)).1 hratio
  have ha : 4096 * a ≤ n := by exact_mod_cast hratio'
  have h64 : 64 ≤ n := (le_max_left _ _).trans hn
  have hl := (hloss n a ((le_max_right _ _).trans hn) ha).trans (min_le_right _ _)
  have hL : largeWeight n = 2 ^ ((a : ℝ) / 4) * smallWeight n a := by
    unfold largeWeight smallWeight
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have herr : 2 * (n : ℝ) ^ 3 * (15 / 16 : ℝ) ^ trials n * largeWeight n ≤ η * smallWeight n a :=
    calc
      _ = (2 * (n : ℝ) ^ 3 * (15 / 16 : ℝ) ^ trials n * 2 ^ ((a : ℝ) / 4)) *
          smallWeight n a := by rw [hL]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg (by norm_num) _)
  obtain ⟨D, hD, hc, hv⟩ := exists_characters α hα r₂ K
  change D.card = a - 1 at hc
  change (D.filter VanishesOnTorsion).card = b - 1 at hv
  have hd : D.card ≤ n := by omega
  have htorN : Nat.card (TwoTorsion G) = a := Nat.card_eq_fintype_card.trans htor
  have ht (ft : Fintype (TwoTorsion G)) : @Fintype.card _ ft = a :=
    (@Nat.card_eq_fintype_card _ ft).symm.trans htorN
  have htot := total_weight_bound (G := G) D hD hd h64 (by rw [ht]; exact ha)
  dsimp only at htot
  rw [ht, hc, hv, Nat.cast_sub (show 1 ≤ a from pow_pos (by decide : 0 < (2 : ℕ)) _),
    Nat.cast_sub (show 1 ≤ b from pow_pos (by decide : 0 < (2 : ℕ)) _), Nat.cast_one] at htot
  change ((b : ℝ) - 1) * (a * largeWeight n) +
      (a - 1 - (b - 1)) * (((a : ℝ) / 2 - 1) * largeWeight n + smallWeight n a) ≤
      maxDistinctSumFreeCount G + 2 * (n : ℝ) ^ 3 * (15 / 16 : ℝ) ^ trials n * largeWeight n
    at htot
  have hhalf (k : ℕ) (hk : 1 ≤ k) : (2 : ℝ) ^ (k - 1) = 2 ^ k / 2 := by
    apply (eq_div_iff (by norm_num)).2
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have har : (2 : ℝ) ^ r = a := by simp [a]
  have hbr : (2 : ℝ) ^ r₁ = b := by simp [b]
  have hsmall : (2 : ℝ) ^ ((r₁ + r₂ : ℝ) - 2) = (a : ℝ) / 4 := by
    rw [← Nat.cast_add, Real.rpow_sub (by norm_num), Real.rpow_natCast]
    norm_num [a, r]
  change ((2 : ℝ) ^ (2 * r - 1) + 2 ^ (r + r₁ - 1) - 2 ^ (r + 1) + 2 ^ r₁) *
      largeWeight n + (2 ^ r - 2 ^ r₁ - η) *
      (2 : ℝ) ^ ((n : ℝ) / 4 - 2 ^ ((r₁ + r₂ : ℝ) - 2)) ≤ maxDistinctSumFreeCount G
  rw [hsmall, hhalf (2 * r) (by dsimp [r]; omega), hhalf (r + r₁) (by dsimp [r]; omega),
    two_mul r, pow_add (2 : ℝ) r r, pow_add (2 : ℝ) r r₁, pow_succ (2 : ℝ) r, har, hbr]
  change _ * largeWeight n + _ * smallWeight n a ≤ _
  linarith only [htot, herr]

end MetaMathlibExt
