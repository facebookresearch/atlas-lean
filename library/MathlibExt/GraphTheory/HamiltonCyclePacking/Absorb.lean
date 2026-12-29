/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Jumbled
public import MathlibExt.GraphTheory.HamiltonCyclePacking.RotationCount
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import MathlibExt.GraphTheory.HamiltonCyclePacking.CloseUp
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

/-!
# Turning a permutation into one cycle with few changes
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {V : Type*}

/-- Pairs that cost nothing: arcs of the permutation, and pairs of `Q` between active vertices. -/
def FreePair (σ : Equiv.Perm V) (Q : V → V → Prop) (A : Set V) (x y : V) : Prop :=
  y = σ x ∨ x = σ y ∨ (x ∈ A ∧ y ∈ A ∧ (Q x y ∨ Q y x))

/-- Pairs that a cycle may use: free pairs, and closing pairs between active vertices. -/
def UsePair (σ : Equiv.Perm V) (Q Qc : V → V → Prop) (A : Set V) (x y : V) : Prop :=
  FreePair σ Q A x y ∨ (x ∈ A ∧ y ∈ A ∧ (Qc x y ∨ Qc y x))

private theorem FreePair.symm {σ : Equiv.Perm V} {Q : V → V → Prop} {A : Set V}
    {x y : V} (h : FreePair σ Q A x y) : FreePair σ Q A y x := by
  rcases h with h | h | ⟨h1, h2, h3⟩
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr ⟨h2, h1, h3.symm⟩)

/-- The relation allowing free and closing pairs is symmetric. -/
theorem UsePair.symm {σ : Equiv.Perm V} {Q Qc : V → V → Prop} {A : Set V}
    {x y : V} (h : UsePair σ Q Qc A x y) : UsePair σ Q Qc A y x :=
  h.imp FreePair.symm fun h => ⟨h.2.1, h.1, h.2.2.symm⟩

open Classical in
/-- The number of consecutive pairs of a list that are not in the relation `R`. -/
noncomputable def badCount (R : V → V → Prop) : List V → ℕ
  | x :: y :: l => (if R x y then 0 else 1) + badCount R (y :: l)
  | _ => 0

open Classical in
private theorem badCount_append (R : V → V → Prop) (l : List V) (z p : V) (l' : List V) :
    badCount R (l ++ z :: p :: l') =
      badCount R (l ++ [z]) + (if R z p then 0 else 1) + badCount R (p :: l') := by
  induction l with
  | nil => simp [badCount]
  | cons x l ih =>
    cases l with
    | nil => simp only [List.nil_append, List.cons_append, badCount]; ring
    | cons y l =>
      simp only [List.cons_append, badCount] at ih ⊢
      rw [ih]; ring

private theorem badCount_reverse {R : V → V → Prop} (hR : ∀ x y, R x y → R y x) (l : List V) :
    badCount R l.reverse = badCount R l := by
  classical
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      have h1 : (x :: y :: l).reverse = l.reverse ++ y :: [x] := by simp
      have h2 : l.reverse ++ [y] = (y :: l).reverse := by simp
      have h3 : R y x ↔ R x y := ⟨hR _ _, hR _ _⟩
      rw [h1, badCount_append, h2, ih]
      simp only [badCount, h3]
      ring

/-- A chain for `R` has no consecutive pair outside `R`. -/
theorem badCount_eq_zero {R : V → V → Prop} {l : List V} (h : l.IsChain R) :
    badCount R l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      rw [List.isChain_cons_cons] at h
      simp only [badCount]
      rw [ite_eq_left h.1, ih h.2]

private theorem badCount_append_le (R : V → V → Prop) (A B : List V) :
    badCount R (A ++ B) ≤ badCount R A + badCount R B + 1 ∧
      badCount R A + badCount R B ≤ badCount R (A ++ B) := by
  classical
  rcases List.eq_nil_or_concat A with rfl | ⟨l, z, rfl⟩
  · simp [badCount]
  · cases B with
    | nil => simp [badCount]
    | cons p l' =>
      have h1 : l.concat z ++ p :: l' = l ++ z :: p :: l' := by simp
      rw [h1, badCount_append, List.concat_eq_append]
      split_ifs <;> constructor <;> omega

/- Rotations with a free pair do not increase the number of closing pairs. -/
private theorem RotStep.badCount_le {Q R : V → V → Prop} {W : Set V} (hR : ∀ x y, R x y → R y x)
    {P P' : List V} (h : RotStep Q W P P')
    (hQ : ∀ a p, P.head? = some a → p ∈ W → Q a p → R a p) : badCount R P' ≤ badCount R P := by
  classical
  obtain ⟨l, z, p, l', a, rfl, ha, hp, hap, rfl⟩ := h
  have h0 : l ++ z :: p :: l' = (l ++ [z]) ++ p :: l' := by simp
  have h3 : (l ++ z :: p :: l').head? = some a := by rw [h0, List.head?_append, ha]; rfl
  have h4 := hQ a p h3 hp hap
  obtain ⟨t, ht⟩ : ∃ t, l ++ [z] = a :: t := by
    cases h : l ++ [z] with
    | nil => simp at h
    | cons b t => rw [h] at ha; exact ⟨t, by rw [Option.some.inj ha]⟩
  have h5 : z :: (l.reverse ++ p :: l') = t.reverse ++ a :: p :: l' := by
    have : z :: l.reverse = t.reverse ++ [a] := by
      have := congrArg List.reverse ht
      simpa using this
    rw [← List.cons_append, this]; simp
  have h6 : t.reverse ++ [a] = (l ++ [z]).reverse := by rw [ht]; simp
  rw [h5, badCount_append, badCount_append R l, h6, badCount_reverse hR, ite_eq_left h4]
  omega

/- Rotations break no pair without a pivot. -/
private theorem RotStep.consec_of_notMem {Q : V → V → Prop} {W : Set V} {P P' : List V}
    (h : RotStep Q W P P') {x y : V} (hxy : Consec P x y) (hx : x ∉ W) (hy : y ∉ W) :
    Consec P' x y := by
  obtain ⟨l, z, p, l', a, rfl, -, hp, -, rfl⟩ := h
  have key : ∀ x y : V, x ∉ W → y ∉ W → [x, y] <:+: l ++ z :: p :: l' →
      Consec (z :: (l.reverse ++ p :: l')) x y := by
    intro x y hx hy h
    have h0 : l ++ z :: p :: l' = (l ++ [z]) ++ p :: l' := by simp
    rw [h0] at h
    rcases infix_pair_of_append h (fun h => hx (h ▸ hp)) (fun h => hy (h ▸ hp)) with h | h
    · refine .inr ?_
      have h1 : [y, x] <:+: (l ++ [z]).reverse := by simpa using List.reverse_infix.mpr h
      exact h1.trans ⟨[], p :: l', by simp⟩
    · exact .inl (h.trans ⟨z :: (l.reverse ++ [p]), [], by simp⟩)
  rcases hxy with h | h
  · exact key x y hx hy h
  · exact (key y x hy hx h).symm

/- The cycle through a point that is not fixed, as a list from the point to its preimage. -/
private theorem exists_cycle_list [Finite V] (σ : Equiv.Perm V) {x : V} (hx : σ x ≠ x) :
    ∃ K : List V, K.Nodup ∧ K.IsChain (fun a b => b = σ a) ∧ K.head? = some x ∧
      K.getLast? = some (σ⁻¹ x) ∧ (∀ v, v ∈ K ↔ σ v ∈ K) ∧ ∀ v, v ∈ K ↔ σ.SameCycle x v := by
  classical
  let := Fintype.ofFinite V
  have hs : x ∈ σ.support := Equiv.Perm.mem_support.mpr hx
  have hmem : ∀ v, v ∈ σ.toList x ↔ σ.SameCycle x v := fun v => by
    rw [Equiv.Perm.mem_toList_iff]; exact ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
  have hlen : 0 < (σ.toList x).length := Equiv.Perm.length_toList_pos_of_mem_support _ _ hs
  refine ⟨σ.toList x, Equiv.Perm.nodup_toList σ x, ?_, ?_, ?_, fun v => ?_, hmem⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [Equiv.Perm.getElem_toList, Equiv.Perm.getElem_toList, pow_succ', Equiv.Perm.mul_apply]
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen, Equiv.Perm.getElem_toList]
    rfl
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Equiv.Perm.getElem_toList]
    congr 1
    rw [Equiv.Perm.eq_inv_iff_eq, ← Equiv.Perm.mul_apply, ← pow_succ',
      Nat.sub_add_cancel hlen, Equiv.Perm.length_toList]
    have h1 := Equiv.Perm.pow_mod_card_support_cycleOf_self_apply σ (σ.cycleOf x).support.card x
    rw [Nat.mod_self, pow_zero, Equiv.Perm.one_apply] at h1
    exact h1.symm
  · rw [hmem, hmem, Equiv.Perm.sameCycle_apply_right]

private theorem perm_apply_inv (σ : Equiv.Perm V) (x : V) : σ (σ⁻¹ x) = x :=
  Equiv.apply_symm_apply σ x

/-- Applying the inverse permutation to `σ x` recovers `x`. -/
theorem perm_inv_apply (σ : Equiv.Perm V) (x : V) : σ⁻¹ (σ x) = x :=
  Equiv.symm_apply_apply σ x

/-- Membership in a set invariant under `σ` is constant along each cycle of `σ`. -/
theorem mem_of_sameCycle {σ : Equiv.Perm V} {P : List V} (hP : ∀ v, v ∈ P ↔ σ v ∈ P) {x y : V}
    (h : σ.SameCycle x y) : x ∈ P ↔ y ∈ P := by
  have key : ∀ (n : ℕ) v, v ∈ P ↔ (σ ^ n) v ∈ P := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih => intro v; rw [pow_succ', Equiv.Perm.mul_apply, ← hP, ← ih]
  obtain ⟨i, rfl⟩ := h
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · rw [zpow_natCast]; exact key n x
  · rw [key n ((σ ^ (-(n : ℤ))) x), zpow_neg, zpow_natCast, perm_apply_inv]

variable [DecidableEq V]

/-- A path that covers whole cycles of the permutation, with active ends. All arcs without a
pivot that do not start at a vertex of `Ds` are kept, and the number of closing pairs is smaller
than the number of vertices of `Ds` on the path. -/
structure CyclePath (σ : Equiv.Perm V) (Q Qc : V → V → Prop) (A : Set V) (U Ds : Finset V)
    (P : List V) : Prop where
  nodup : P.Nodup
  ne : P ≠ []
  chain : P.IsChain (UsePair σ Q Qc A)
  head : ∀ a, P.head? = some a → a ∈ A
  last : ∀ b, P.getLast? = some b → b ∈ A
  inv : ∀ v, v ∈ P ↔ σ v ∈ P
  keep : ∀ x ∈ P, x ∉ U → σ x ∉ U → x ∉ Ds → Consec P x (σ x)
  count : badCount (FreePair σ Q A) P + 1 ≤ #{x ∈ Ds | x ∈ P}

variable {σ : Equiv.Perm V} {Q Qc : V → V → Prop} {A : Set V} {U Ds : Finset V}

/-- Rotations and reversals preserve `CyclePath` if the pivots and both final endpoints are active.
-/
theorem CyclePath.rotRev {P P' : List V} (hUA : ∀ p ∈ U, p ∈ A) (h : CyclePath σ Q Qc A U Ds P)
    (hr : RotRev Q U A P P') (h1 : ∀ a, P'.head? = some a → a ∈ A)
    (h2 : ∀ b, P'.getLast? = some b → b ∈ A) : CyclePath σ Q Qc A U Ds P' := by
  have hp := hr.perm
  have hI := hr.invariant (I := fun R => R.IsChain (UsePair σ Q Qc A) ∧
      (∀ x ∈ P, x ∉ U → σ x ∉ U → x ∉ Ds → Consec R x (σ x)) ∧
      badCount (FreePair σ Q A) R ≤ badCount (FreePair σ Q A) P)
    ⟨h.chain, h.keep, le_rfl⟩
    (fun P₁ P₂ hP₁ hhead hstep => by
      have hfree : ∀ a p, P₁.head? = some a → p ∈ (U : Set V) → Q a p → FreePair σ Q A a p :=
        fun a p ha hp hap => .inr (.inr ⟨hhead a ha, hUA p hp, .inl hap⟩)
      refine ⟨hstep.isChain (fun _ _ h => h.symm) hP₁.1 fun a p ha hp hap =>
        .inl (hfree a p ha hp hap), fun x hx h3 h4 h5 => ?_, ?_⟩
      · exact hstep.consec_of_notMem (hP₁.2.1 x hx h3 h4 h5) (by simpa using h3) (by simpa using h4)
      · exact (hstep.badCount_le (fun _ _ h => h.symm) hfree).trans hP₁.2.2)
    (fun P₁ hP₁ => by
      refine ⟨?_, fun x hx h3 h4 h5 => (hP₁.2.1 x hx h3 h4 h5).reverse, ?_⟩
      · rw [List.isChain_reverse]; exact hP₁.1.imp fun _ _ h => h.symm
      · rw [badCount_reverse fun _ _ h => h.symm]; exact hP₁.2.2)
  refine ⟨hp.nodup_iff.mpr h.nodup, fun h' => h.ne (by rw [h'] at hp; exact List.nil_perm.mp hp),
    hI.1, h1, h2, fun v => by rw [hp.mem_iff, hp.mem_iff]; exact h.inv v,
    fun x hx => hI.2.1 x (hp.mem_iff.mp hx), ?_⟩
  have h3 : #{x ∈ Ds | x ∈ P'} = #{x ∈ Ds | x ∈ P} := by
    congr 1; ext x; simp only [mem_filter, hp.mem_iff]
  have := h.count
  omega

omit [DecidableEq V] in
/-- For a fixed-point-free permutation, the cycle through `y` has a duplicate-free listing from `y`
to `σ y` in reverse cyclic order. -/
theorem exists_opened_cycle [Finite V] (hσ : ∀ x, σ x ≠ x) (y : V) :
    ∃ K : List V, K.Nodup ∧ K ≠ [] ∧ K.IsChain (fun a b => a = σ b) ∧ K.head? = some y ∧
      K.getLast? = some (σ y) ∧ (∀ v, v ∈ K ↔ σ v ∈ K) ∧ (∀ v, v ∈ K ↔ σ.SameCycle y v) ∧
      ∀ x ∈ K, x ≠ y → Consec K x (σ x) := by
  classical
  have hi : σ⁻¹ y ≠ y := fun h' => hσ y (by rw [Equiv.Perm.inv_eq_iff_eq] at h'; exact h'.symm)
  obtain ⟨K, k1, k2, k3, k4, k5, k6⟩ := exists_cycle_list σ⁻¹ hi
  rw [inv_inv] at k4
  have k2' : K.IsChain (fun a b => a = σ b) := k2.imp fun a b h => by rw [h, perm_apply_inv]
  refine ⟨K, k1, fun h' => by rw [h'] at k3; simp at k3, k2', k3, k4, fun v => ?_, fun v => ?_,
    fun x hx hxy => ?_⟩
  · rw [k5 (σ v), perm_inv_apply]
  · rw [k6, Equiv.Perm.sameCycle_inv]
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
    rcases List.eq_nil_or_concat s with rfl | ⟨s, z, rfl⟩
    · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at k3
      exact absurd k3 hxy
    · have h1 : s.concat z ++ x :: t = s ++ z :: x :: t := by simp
      rw [h1] at k2' ⊢
      have h2 := (List.isChain_append.mp k2').2.1
      rw [List.isChain_cons_cons] at h2
      rw [← h2.1]
      exact .inr ⟨s, t, by simp⟩

/-- Under the endpoint, activity and designation hypotheses, adjoining another cycle strictly
increases both the path length and the number of designated vertices on the path. -/
theorem CyclePath.append [Finite V] (hσ : ∀ x, σ x ≠ x)
    (hDs : ∀ v, ∃ x ∈ Ds, σ.SameCycle v x) {P : List V}
    (h : CyclePath σ Q Qc A U Ds P) {p y : V} (hp : P.getLast? = some p) (hpy : Q p y ∨ Q y p)
    (hy : y ∈ A) (hσy : σ y ∈ A) (hyU : y ∈ U ∨ y ∈ Ds) (hyP : y ∉ P) :
    ∃ P', CyclePath σ Q Qc A U Ds P' ∧ P.length < P'.length ∧
      #{x ∈ Ds | x ∈ P} < #{x ∈ Ds | x ∈ P'} := by
  obtain ⟨K, k1, hK, k2, k3, k4, k5, k6, k7⟩ := exists_opened_cycle hσ y
  have hdisj : ∀ v ∈ P, ∀ w ∈ K, v ≠ w := by
    rintro v hv w hw rfl
    exact hyP ((mem_of_sameCycle h.inv ((k6 v).mp hw)).mpr hv)
  have hfree : FreePair σ Q A p y := .inr (.inr ⟨h.last _ hp, hy, hpy⟩)
  have hmore : #{x ∈ Ds | x ∈ P} + 1 ≤ #{x ∈ Ds | x ∈ P ++ K} := by
    obtain ⟨x, hx, hxy⟩ := hDs y
    have hxK := (k6 x).mpr hxy
    have h2 : insert x ({x ∈ Ds | x ∈ P} : Finset V) ⊆ {x ∈ Ds | x ∈ P ++ K} := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨hx, List.mem_append_right _ hxK⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hz).1, List.mem_append_left _ (mem_filter.mp hz).2⟩
    exact (card_insert_of_notMem fun h => hdisj x (mem_filter.mp h).2 x hxK rfl).symm.le.trans
      (card_le_card h2)
  refine ⟨P ++ K, ⟨?_, by simp [hK], ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hmore⟩
  · rw [List.nodup_append]
    exact ⟨h.nodup, k1, hdisj⟩
  · rw [List.isChain_append]
    refine ⟨h.chain, k2.imp fun a b hab => .inl (.inr (.inl hab)), ?_⟩
    intro a ha b hb
    rw [hp] at ha
    rw [k3] at hb
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hb
    exact .inl hfree
  · intro a ha
    rw [List.head?_append_of_ne_nil _ h.ne] at ha
    exact h.head a ha
  · intro b hb
    rw [List.getLast?_append_of_ne_nil _ hK, k4] at hb
    obtain rfl := Option.some.inj hb
    exact hσy
  · intro v
    rw [List.mem_append, List.mem_append, ← h.inv v, ← k5 v]
  · intro x hx h1 h2 h3
    rcases List.mem_append.mp hx with hx | hx
    · exact (h.keep x hx h1 h2 h3).of_infix ⟨[], K, by simp⟩
    · refine (k7 x hx ?_).of_infix ⟨P, [], by simp⟩
      rintro rfl
      exact hyU.elim h1 h3
  · have h1 : badCount (FreePair σ Q A) (P ++ K) = badCount (FreePair σ Q A) P := by
      classical
      have h2 : badCount (FreePair σ Q A) K = 0 :=
        badCount_eq_zero (k2.imp fun a b hab => .inr (.inl hab))
      obtain ⟨l, rfl⟩ : ∃ l, P = l ++ [p] := by
        rcases List.eq_nil_or_concat P with h3 | ⟨l, z, rfl⟩
        · exact absurd h3 h.ne
        · rw [List.concat_eq_append] at hp ⊢
          rw [List.getLast?_append] at hp
          simp only [List.getLast?_singleton, Option.some_or, Option.some.injEq] at hp
          exact ⟨l, by rw [hp]⟩
      obtain ⟨t, rfl⟩ : ∃ t, K = y :: t := by
        cases K with
        | nil => exact absurd rfl hK
        | cons z t =>
          simp only [List.head?_cons, Option.some.injEq] at k3
          exact ⟨t, by rw [k3]⟩
      have h4 : l ++ [p] ++ y :: t = l ++ p :: y :: t := by simp
      rw [h4, badCount_append, ite_eq_left hfree, h2, add_zero, add_zero]
    have := h.count
    omega
  · rw [List.length_append]
    have := List.length_pos_of_ne_nil hK
    omega

/-- Under the pivot, activity and designation hypotheses, a closed cycle path extends to a longer
cycle path containing more designated vertices. -/
theorem CyclePath.open_append [Finite V] (hσ : ∀ x, σ x ≠ x) (hDs : ∀ v, ∃ x ∈ Ds, σ.SameCycle v x)
    (hUA : ∀ p ∈ U, p ∈ A ∧ σ p ∈ A ∧ σ⁻¹ p ∈ A) {C : List V} (h : CyclePath σ Q Qc A U Ds C)
    (hcl : ∀ a b, C.head? = some a → C.getLast? = some b → Qc a b) {p y : V} (hpC : p ∈ C)
    (hpU : p ∈ U) (hpy : Q y p) (hy : y ∈ A) (hσy : σ y ∈ A) (hyU : y ∈ U ∨ y ∈ Ds)
    (hyC : y ∉ C) : ∃ P', CyclePath σ Q Qc A U Ds P' ∧ C.length < P'.length ∧
      #{x ∈ Ds | x ∈ C} < #{x ∈ Ds | x ∈ P'} := by
  obtain ⟨hpA, hpσ, hpσ'⟩ := hUA p hpU
  have hnb : ∀ q, UsePair σ Q Qc A q p → q ∈ A := by
    rintro q ((h1 | h1 | h1) | h1)
    · rw [h1, perm_inv_apply] at hpσ'; exact hpσ'
    · rw [h1]; exact hpσ
    · exact h1.1
    · exact h1.1
  obtain ⟨K, k1, hK, k2, k3, k4, k5, k6, k7⟩ := exists_opened_cycle hσ y
  obtain ⟨l, l', rfl⟩ := List.append_of_mem hpC
  have hC := h.chain
  rw [List.isChain_append] at hC
  have hperm : (p :: l' ++ l).Perm (l ++ p :: l') := List.perm_append_comm
  have hclose : ∀ a b, (l ++ p :: l').head? = some a → (l ++ p :: l').getLast? = some b →
      UsePair σ Q Qc A b a := fun a b ha hb =>
    .inr ⟨h.last b hb, h.head a ha, .inr (hcl a b ha hb)⟩
  have hch : (p :: l' ++ l).IsChain (UsePair σ Q Qc A) := by
    rw [List.isChain_append]
    refine ⟨hC.2.1, hC.1, fun b hb a ha => hclose a b ?_ ?_⟩
    · rw [List.head?_append, ha]; rfl
    · rw [List.getLast?_append, hb]; rfl
  have hlast : ∀ b, (p :: l' ++ l).getLast? = some b → b ∈ A := by
    intro b hb
    refine hnb b ?_
    rcases List.eq_nil_or_concat l with rfl | ⟨l₀, c, rfl⟩
    · rw [List.append_nil] at hb
      exact hclose p b rfl (by simpa using hb)
    · have h1 : (p :: l' ++ l₀.concat c).getLast? = some c := by
        rw [List.concat_eq_append, List.getLast?_append]; simp
      have h2 : some c = some b := h1.symm.trans hb
      obtain rfl := Option.some.inj h2
      exact hC.2.2 c (by simp) p rfl
  have hdisj : ∀ v ∈ (l ++ p :: l'), ∀ w ∈ K, v ≠ w := by
    rintro v hv w hw rfl
    exact hyC ((mem_of_sameCycle h.inv ((k6 v).mp hw)).mpr hv)
  have hfree : FreePair σ Q A p y := .inr (.inr ⟨hpA, hy, .inr hpy⟩)
  -- the reversed opened cycle, followed by the new cycle
  have hRl : (p :: l' ++ l).reverse = l.reverse ++ (l'.reverse ++ [p]) := by simp
  have hmore : #{x ∈ Ds | x ∈ l ++ p :: l'} + 1 ≤ #{x ∈ Ds | x ∈ (p :: l' ++ l).reverse ++ K} := by
    obtain ⟨x, hx, hxy⟩ := hDs y
    have hxK := (k6 x).mpr hxy
    have h2 : insert x ({x ∈ Ds | x ∈ l ++ p :: l'} : Finset V) ⊆
        {x ∈ Ds | x ∈ (p :: l' ++ l).reverse ++ K} := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨hx, List.mem_append_right _ hxK⟩
      · refine mem_filter.mpr ⟨(mem_filter.mp hz).1, List.mem_append_left _ ?_⟩
        exact List.mem_reverse.mpr (hperm.mem_iff.mpr (mem_filter.mp hz).2)
    exact (card_insert_of_notMem fun h => hdisj x (mem_filter.mp h).2 x hxK rfl).symm.le.trans
      (card_le_card h2)
  refine ⟨(p :: l' ++ l).reverse ++ K, ⟨?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hmore⟩
  · rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr (hperm.nodup_iff.mpr h.nodup), k1, fun v hv w hw => ?_⟩
    exact hdisj v (hperm.mem_iff.mp (List.mem_reverse.mp hv)) w hw
  · rw [List.isChain_append]
    refine ⟨by rw [List.isChain_reverse]; exact hch.imp fun _ _ h => h.symm,
      k2.imp fun a b hab => .inl (.inr (.inl hab)), ?_⟩
    intro a ha b hb
    rw [List.getLast?_reverse] at ha
    rw [k3] at hb
    obtain rfl : p = a := Option.some.inj ha
    obtain rfl := Option.some.inj hb
    exact .inl hfree
  · intro a ha
    rw [List.head?_append_of_ne_nil _ (by simp), List.head?_reverse] at ha
    exact hlast a ha
  · intro b hb
    rw [List.getLast?_append_of_ne_nil _ hK, k4] at hb
    obtain rfl := Option.some.inj hb
    exact hσy
  · intro v
    rw [List.mem_append, List.mem_append, List.mem_reverse, List.mem_reverse, hperm.mem_iff,
      hperm.mem_iff, ← h.inv v, ← k5 v]
  · intro x hx h1 h2 h3
    rcases List.mem_append.mp hx with hx | hx
    · have hx' := hperm.mem_iff.mp (List.mem_reverse.mp hx)
      have h4 := h.keep x hx' h1 h2 h3
      have h5 : Consec (p :: l' ++ l) x (σ x) := by
        have key : ∀ x y : V, x ∉ U → y ∉ U → [x, y] <:+: l ++ p :: l' →
            [x, y] <:+: p :: l' ++ l := by
          intro x y hx hy h
          rcases infix_pair_of_append h (fun h => hx (h ▸ hpU)) (fun h => hy (h ▸ hpU)) with h | h
          · exact h.trans ⟨p :: l', [], by simp⟩
          · exact h.trans ⟨[p], l, by simp⟩
        exact h4.imp (key _ _ h1 h2) (key _ _ h2 h1)
      exact h5.reverse.of_infix ⟨[], K, by simp⟩
    · refine (k7 x hx ?_).of_infix ⟨(p :: l' ++ l).reverse, [], by simp⟩
      rintro rfl
      exact hyU.elim h1 h3
  · have h1 : badCount (FreePair σ Q A) ((p :: l' ++ l).reverse ++ K) ≤
        badCount (FreePair σ Q A) (l ++ p :: l') + 1 := by
      classical
      have h2 : badCount (FreePair σ Q A) K = 0 :=
        badCount_eq_zero (k2.imp fun a b hab => .inr (.inl hab))
      obtain ⟨t, rfl⟩ : ∃ t, K = y :: t := by
        cases K with
        | nil => exact absurd rfl hK
        | cons z t =>
          simp only [List.head?_cons, Option.some.injEq] at k3
          exact ⟨t, by rw [k3]⟩
      have h4 : (p :: l' ++ l).reverse ++ y :: t = (l.reverse ++ l'.reverse) ++ p :: y :: t := by
        simp
      have h5 : (l.reverse ++ l'.reverse) ++ [p] = (p :: l' ++ l).reverse := by simp
      rw [h4, badCount_append, ite_eq_left hfree, h2, h5, badCount_reverse fun _ _ h => h.symm]
      have h6 := (badCount_append_le (FreePair σ Q A) (p :: l') l).1
      have h7 := (badCount_append_le (FreePair σ Q A) l (p :: l')).2
      omega
    have := h.count
    omega
  · have h8 := List.length_pos_of_ne_nil hK
    have h9 := hperm.length_eq
    simp only [List.length_append, List.length_reverse, List.length_cons] at h9 ⊢
    omega

/- There is such a path with the largest number of vertices. -/
private theorem exists_max_cyclePath [Finite V] (hσ : ∀ x, σ x ≠ x) {x : V}
    (hx : x ∈ A) (hx' : σ x ∈ A) (hxD : x ∈ Ds) :
    ∃ P, CyclePath σ Q Qc A U Ds P ∧ ∀ P', CyclePath σ Q Qc A U Ds P' → P'.length ≤ P.length := by
  let := Fintype.ofFinite V
  obtain ⟨K, k1, hK, k2, k3, k4, k5, k6, k7⟩ := exists_opened_cycle hσ x
  have h0 : CyclePath σ Q Qc A U Ds K := by
    refine ⟨k1, hK, k2.imp fun a b hab => .inl (.inr (.inl hab)), fun a ha => ?_,
      fun b hb => ?_, k5, fun z hz _ _ h3 => k7 z hz fun h => h3 (h ▸ hxD), ?_⟩
    · rw [k3] at ha; obtain rfl := Option.some.inj ha; exact hx
    · rw [k4] at hb; obtain rfl := Option.some.inj hb; exact hx'
    · rw [badCount_eq_zero (k2.imp fun a b hab => .inr (.inl hab)), zero_add,
        Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
      exact ⟨x, mem_filter.mpr ⟨hxD, (k6 x).mpr (Equiv.Perm.SameCycle.refl _ _)⟩⟩
  let S : Set ℕ := {l | ∃ P, CyclePath σ Q Qc A U Ds P ∧ P.length = l}
  have hb : BddAbove S := by
    refine ⟨Fintype.card V, ?_⟩
    rintro l ⟨P, hP, rfl⟩
    exact hP.nodup.length_le_card
  obtain ⟨P, hP, hPl⟩ := Nat.sSup_mem (s := S) ⟨_, K, h0, rfl⟩ hb
  exact ⟨P, hP, fun P' hP' => by rw [hPl]; exact le_csSup hb ⟨P', hP', rfl⟩⟩

open Classical in
/-- Under the permutation, designation, degree, cut and size hypotheses, there is a spanning cycle
path whose endpoints are joined by the closing relation. -/
theorem exists_ham_of_active [Fintype V] [Nonempty V] {β τ : ℝ} {κ κ' m m' k j c : ℕ}
    (h1 : UpperPairs Q β τ)
    (h2 : ∀ X Y : Finset V, κ' ≤ #X → κ' ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, Qc x y)
    (h3 : ∀ C ⊆ U, c ≤ #C → #{v | #{p ∈ C | Q v p} < 2 * m'} ≤ κ)
    (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hκ0 : 0 < κ) (hσ : ∀ x, σ x ≠ x)
    (hUA : ∀ p ∈ U, p ∈ A ∧ σ p ∈ A ∧ σ⁻¹ p ∈ A)
    (hDs : ∀ v, ∃ x ∈ Ds, σ.SameCycle v x) (hDA : ∀ x ∈ Ds, x ∈ A ∧ σ x ∈ A)
    (hdeg : ∀ v ∈ A, m + 2 ≤ #{p ∈ U | Q v p}) (hU : k * (c + 2) + c ≤ #U)
    (hk : 2 * j + 2 ≤ k) (hj : 2 * (k * κ) < 2 ^ j) (hm0 : 0 < m')
    (hm : 10 * β * (k * κ) + 6 * τ < m) (hmc : β * c + 2 * τ < m)
    (hm' : 6 * β * (k * κ) + 7 * τ < m') (hm'' : 5 * β * κ' + 6 * τ < m') :
    ∃ C, CyclePath σ Q Qc A U Ds C ∧ (∀ v, v ∈ C) ∧
      ∀ a b, C.head? = some a → C.getLast? = some b → Qc a b := by
  obtain ⟨x₀, hx₀D, -⟩ := hDs (Classical.arbitrary V)
  obtain ⟨P, hP, hmax⟩ := exists_max_cyclePath (Q := Q) (Qc := Qc) (A := A) (U := U) hσ
    (hDA x₀ hx₀D).1 (hDA x₀ hx₀D).2 hx₀D
  have hUA' : ∀ p ∈ U, p ∈ A := fun p hp => (hUA p hp).1
  have hE : ∀ x y, UsePair σ Q Qc A x y → UsePair σ Q Qc A y x := fun x y h => h.symm
  have hnb : ∀ p ∈ U, ∀ s, UsePair σ Q Qc A s p → s ∈ A := by
    rintro p hp s ((h | h | h) | h)
    · have := (hUA p hp).2.2; rwa [h, perm_inv_apply] at this
    · rw [h]; exact (hUA p hp).2.1
    · exact h.1
    · exact h.1
  have hUn : ∀ p ∈ U, ∀ s, Consec P s p → s ∈ A := fun p hp s hs =>
    hnb p hp s (hs.of_isChain hE hP.chain)
  -- all neighbours of a head are on the path
  have hon : ∀ (P' : List V) v, RotRev Q U A P P' → P'.head? = some v → v ∈ A →
      (∀ b, P'.getLast? = some b → b ∈ A) → ∀ p ∈ U, Q v p → p ∈ P := by
    intro P' v hr h5 h6 h8 p hp hvp
    by_contra hpP
    have h9 : CyclePath σ Q Qc A U Ds P'.reverse := hP.rotRev hUA' hr.rev
      (fun a ha => h8 a (by rwa [List.head?_reverse] at ha))
      (fun a ha => by
        rw [List.getLast?_reverse, h5] at ha
        exact Option.some.inj ha ▸ h6)
    obtain ⟨P'', h10, h11, -⟩ := h9.append hσ hDs (p := v) (y := p)
      (by rw [List.getLast?_reverse, h5]) (.inl hvp) (hUA p hp).1 (hUA p hp).2.1 (.inl hp)
      (by rw [List.mem_reverse, hr.perm.mem_iff]; exact hpP)
    have h12 := hmax P'' h10
    rw [List.length_reverse, hr.perm.length_eq] at h11
    omega
  have hchain' : P.IsChain (NearActive U A) :=
    hP.chain.imp fun x y h => ⟨fun hy => hnb y hy x h, fun hx => hnb x hx y (hE _ _ h)⟩
  have hends : ∀ P' : List V, RotRev Q U A P P' → P'.IsChain (NearActive U A) ∧
      (∀ a, P'.head? = some a → a ∈ A) ∧ (∀ b, P'.getLast? = some b → b ∈ A) := by
    intro P' hr
    refine hr.invariant (I := fun R => R.IsChain (NearActive U A) ∧
      (∀ a, R.head? = some a → a ∈ A) ∧ (∀ b, R.getLast? = some b → b ∈ A))
      ⟨hchain', hP.head, hP.last⟩ (fun P₁ P₂ hP₁ hhead hstep => ⟨?_, ?_, ?_⟩)
      fun P₁ hP₁ => ⟨?_, ?_, ?_⟩
    · exact hstep.isChain (fun _ _ h => ⟨h.2, h.1⟩) hP₁.1 fun a p ha hp _ =>
        ⟨fun _ => hhead a ha, fun _ => hUA' p hp⟩
    · obtain ⟨l, z, p, l', a, rfl, -, hp, -, rfl⟩ := hstep
      intro b hb
      obtain rfl := Option.some.inj hb
      have h4 := (List.isChain_append.mp hP₁.1).2.1
      rw [List.isChain_cons_cons] at h4
      exact h4.1.1 hp
    · rw [hstep.getLast?]; exact hP₁.2.2
    · rw [List.isChain_reverse]; exact hP₁.1.imp fun _ _ h => ⟨h.2, h.1⟩
    · rw [List.head?_reverse]; exact hP₁.2.2
    · rw [List.getLast?_reverse]; exact hP₁.2.1
  have hdegP : ∀ (P' : List V) v, RotRev Q U A P P' → P'.head? = some v → v ∈ A →
      m + 2 ≤ #{p ∈ U | p ∈ P ∧ Q v p} := by
    intro P' v hr h5 h6
    refine (hdeg v h6).trans (card_le_card fun p hp => ?_)
    obtain ⟨h9, h10⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h9, hon P' v hr h5 h6 (hends P' hr).2.2 p h9 h10, h10⟩
  have hk0 : 0 < k := by omega
  have hkκ : κ ≤ k * κ := Nat.le_mul_of_pos_left κ hk0
  have hkκ' : (κ : ℝ) ≤ k * κ := by exact_mod_cast hkκ
  have hβκ : β * κ ≤ β * (k * κ) := by gcongr
  have hβκ0 : 0 ≤ β * κ := by positivity
  -- few pivots are missed
  set Z : Finset V := {p ∈ U | p ∉ P} with hZ
  have hmiss : #Z < c := by
    by_contra hno
    push Not at hno
    obtain ⟨H, hH, hH'⟩ := exists_head_set (M := κ) (j := j) (m := m) h1 hβ hτ hUA' hP.nodup
      hP.ne hchain' hP.head (fun P' v h3 h4 h5 => by convert hdegP P' v h3 h4 h5) (by omega)
      (by linarith)
    obtain ⟨h, hh, hh'⟩ := exists_mem_notMem_of_card_lt_card
      ((h3 Z (filter_subset _ _) hno).trans_lt hH)
    rw [mem_filter, not_and] at hh'
    have h4 := hh' (mem_univ _)
    obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < #{p ∈ Z | Q h p})
    obtain ⟨h5, h6⟩ := mem_filter.mp hp
    obtain ⟨h7, h8⟩ := mem_filter.mp h5
    obtain ⟨i, -, P₂, -, h9, -, h10, h11⟩ := hH' h hh
    exact h8 (hon P₂ h h9 h10 h11 (hends P₂ h9).2.2 p h7 h6)
  have hUP : k * (c + 2) ≤ #{p ∈ U | p ∈ P} := by
    have h3 : #{p ∈ U | p ∈ P} + #Z = #U := by
      rw [hZ]; convert card_filter_add_card_filter_not (s := U) (· ∈ P)
    omega
  obtain ⟨C, hCr, a, b, hCa, hCb, haA, hbA, hab⟩ := exists_cycle_of_path h1 h2 h3 hβ hτ hκ0 hUA'
    hP.nodup hP.ne hP.head hP.last hUn (fun P' v h3 h4 h5 => by convert hdegP P' v h3 h4 h5)
    (by convert hUP) hk hj hm hm' hm''
  have hC : CyclePath σ Q Qc A U Ds C := hP.rotRev hUA' hCr (hends C hCr).2.1 (hends C hCr).2.2
  have hCl : ∀ a b, C.head? = some a → C.getLast? = some b → Qc a b := by
    intro a' b' ha' hb'
    rw [hCa] at ha'; rw [hCb] at hb'
    obtain rfl := Option.some.inj ha'
    obtain rfl := Option.some.inj hb'
    exact hab
  refine ⟨C, hC, fun v₀ => ?_, hCl⟩
  by_contra hv₀
  obtain ⟨x, hxD, hx⟩ := hDs v₀
  have hxC : x ∉ C := fun h => hv₀ ((mem_of_sameCycle hC.inv hx).mpr h)
  have hlen : C.length = P.length := hCr.perm.length_eq
  -- all neighbours of missed active vertices are missed
  have hout : ∀ y, y ∉ C → y ∈ A → σ y ∈ A → (y ∈ U ∨ y ∈ Ds) → ∀ p ∈ U, Q y p → p ∉ C := by
    intro y hyP hyA hyA' hyU p hp hyp hpP
    obtain ⟨P', h10, h11, -⟩ := hC.open_append hσ hDs hUA hCl hpP hp hyp hyA hyA' hyU hyP
    have h12 := hmax P' h10
    omega
  have hX : ∀ y ∈ insert x Z, m + 2 ≤ #{p ∈ Z | Q y p} := by
    intro y hy
    have h3 : y ∉ C ∧ y ∈ A ∧ σ y ∈ A ∧ (y ∈ U ∨ y ∈ Ds) := by
      rcases mem_insert.mp hy with rfl | hy
      · exact ⟨hxC, (hDA y hxD).1, (hDA y hxD).2, .inr hxD⟩
      · obtain ⟨h4, h5⟩ := mem_filter.mp hy
        exact ⟨fun h => h5 (hCr.perm.mem_iff.mp h), (hUA y h4).1, (hUA y h4).2.1, .inl h4⟩
    refine (hdeg y h3.2.1).trans (card_le_card fun p hp => ?_)
    obtain ⟨h9, h10⟩ := mem_filter.mp hp
    have h11 := hout y h3.1 h3.2.1 h3.2.2.1 h3.2.2.2 p h9 h10
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h9, fun h => h11 (hCr.perm.mem_iff.mpr h)⟩, h10⟩
  have h4 : (m + 2) * #(insert x Z) ≤ pairCount Q (insert x Z) Z := by
    rw [pairCount_eq_sum, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hX
  have h5 := h1 (insert x Z) Z
  have h6 : ((m : ℝ) + 2) * #(insert x Z) ≤ pairCount Q (insert x Z) Z := by exact_mod_cast h4
  have h7 : (#Z : ℝ) ≤ c := by exact_mod_cast hmiss.le
  have h8 : (#Z : ℝ) ≤ #(insert x Z) := by exact_mod_cast card_le_card (subset_insert x Z)
  have h9 : (0 : ℝ) < #(insert x Z) := by exact_mod_cast card_pos.mpr ⟨x, mem_insert_self x Z⟩
  have h10 : ((m : ℝ) + 2) * #(insert x Z) ≤ (β * c + 2 * τ) * #(insert x Z) := by
    calc ((m : ℝ) + 2) * #(insert x Z) ≤
        β * #(insert x Z) * #Z + τ * (#(insert x Z) + #Z) := h6.trans h5
      _ ≤ β * #(insert x Z) * c + τ * (#(insert x Z) + #(insert x Z)) := by gcongr
      _ = _ := by ring
  have h11 := le_of_mul_le_mul_right h10 h9
  linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
