/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Halving
public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat

/-!
# Teaching sets and the teaching dimension

A teacher who knows the target concept shows labelled examples to a learner who knows the class of
possible concepts. How many examples are needed before the target is the only concept of the class
that agrees with all of them? A set of points whose labels rule out every other concept is a
teaching set; the least size of a teaching set is the teaching number of the concept, and the
largest teaching number in the class is its teaching dimension.

**Setting.** $X$ is a finite set of points and $C$ a finite class of concepts $c : X \to \{0, 1\}$.
A set $T \subseteq X$ is a teaching set for $c$ in $C$ when every concept of $C$ that agrees with
$c$ on $T$ is $c$.

* `IsTeachingSet`, `teachingNumber`, `teachingDimension`: teaching sets, the least size $t(c)$ of
  a teaching set, and the largest teaching number $\mathrm{TD}(C)$ in the class.
* `teachingNumber_le_card_sub_one`: for every finite set $X$, every finite class $C$ and every
  concept $c$, $t(c)$ is the least size of a teaching set for $c$; if $c \in C$, then
  $t(c) \le |C| - 1$; and $\mathrm{TD}(C) \le \max(|C| - 1, 0)$.
* `teachingNumber_thresholds`: for $n \ge 1$ points $0, \dots, n - 1$ and the $n + 1$ thresholds
  $x \mapsto [k \le x]$, $0 \le k \le n$, the threshold $k$ has teaching number $2$ when
  $0 < k < n$ and $1$ when $k = 0$ or $k = n$; for $n \ge 2$ the teaching dimension is $2$.
* `teachingNumber_singletons`: for $n$ points, the class of the $n$ singletons
  $x \mapsto [x = j]$ and the empty concept has $n + 1$ concepts; every singleton has teaching
  number $1$, the empty concept has teaching number $n$, and the teaching dimension is
  $n = |C| - 1$; for $n \ge 1$ the class has VC dimension $1$.

**Reading.** The class of the singletons and the empty concept is a class whose concepts are all
taught with one example except one, which needs all $n$: its teaching dimension is the largest that
a class of $n + 1$ concepts can have, while for $n \ge 1$ its VC dimension is $1$.

## References

* S. A. Goldman and M. J. Kearns, *On the complexity of teaching*, Journal of Computer and System
  Sciences 50 (1995).
* A. Shinohara and S. Miyano, *Teachability in computational learning*, New Generation
  Computing 8 (1991).
-/

@[expose] public section

namespace Cslib.MachineLearning.TeachingDimension

open Cslib.MachineLearning.Halving (versionSpace)
open Cslib.MachineLearning.PACLearning (SetShatters vcDim)

variable {X : Type*}

/-- **Teaching set.** For a finite class $C$ of concepts $X \to \{0, 1\}$, a concept $c$ and a
finite set $T \subseteq X$ of points, $T$ is a teaching set for $c$ in $C$ when the version space of
$C$ on the points of $T$ labelled by $c$, the set of concepts of $C$ that agree with $c$ on $T$,
holds no concept other than $c$.

Source: the teaching sets of S. A. Goldman and M. J. Kearns, *On the complexity of teaching*,
Journal of Computer and System Sciences 50 (1995). -/
def IsTeachingSet (C : Finset (X → Bool)) (c : X → Bool) (T : Finset X) : Prop :=
  versionSpace C (T.toList.map fun x => (x, c x)) ⊆ {c}

/-- **Teaching number.** For a finite class $C$ of concepts $X \to \{0, 1\}$ and a concept $c$, the
teaching number $t(c)$ is the least size of a teaching set for $c$ in $C$, and $0$ when there is
none; on a finite set $X$ the whole of $X$ is a teaching set.

Source: the teaching dimension of a concept in S. A. Goldman and M. J. Kearns, *On the complexity of
teaching*, Journal of Computer and System Sciences 50 (1995). -/
noncomputable def teachingNumber (C : Finset (X → Bool)) (c : X → Bool) : ℕ :=
  sInf {m | ∃ T : Finset X, T.card = m ∧ IsTeachingSet C c T}

/-- **Teaching dimension.** For a finite class $C$ of concepts $X \to \{0, 1\}$, the teaching
dimension $\mathrm{TD}(C)$ is the largest teaching number $t(c)$ of a concept $c \in C$, and $0$ for
the empty class.

Source: the teaching dimension of S. A. Goldman and M. J. Kearns, *On the complexity of teaching*,
Journal of Computer and System Sciences 50 (1995). -/
noncomputable def teachingDimension (C : Finset (X → Bool)) : ℕ :=
  C.sup (teachingNumber C)

-- A teaching set in terms of agreement.
private theorem isTeachingSet_iff {C : Finset (X → Bool)} {c : X → Bool} {T : Finset X} :
    IsTeachingSet C c T ↔ ∀ c' ∈ C, (∀ x ∈ T, c' x = c x) → c' = c := by
  simp only [IsTeachingSet, versionSpace, Finset.subset_iff, Finset.mem_filter,
    Finset.mem_singleton, List.all_eq_true, List.mem_map, Finset.mem_toList, decide_eq_true_eq,
    forall_exists_index, and_imp]
  constructor
  · intro h c' hc' hag
    exact h hc' fun e x hx he => he ▸ hag x hx
  · intro h c' hc' hag
    exact h c' hc' fun x hx => hag (x, c x) x hx rfl

-- Every concept on a finite set has a teaching set: the whole set.
private theorem isTeachingSet_univ [Fintype X] (C : Finset (X → Bool)) (c : X → Bool) :
    IsTeachingSet C c Finset.univ :=
  isTeachingSet_iff.2 fun _ _ hag => funext fun x => hag x (Finset.mem_univ x)

-- The teaching number is the least size of a teaching set.
private theorem isLeast_teachingNumber [Finite X] (C : Finset (X → Bool)) (c : X → Bool) :
    IsLeast {m | ∃ T : Finset X, T.card = m ∧ IsTeachingSet C c T} (teachingNumber C c) := by
  let _ : Fintype X := Fintype.ofFinite X
  exact ⟨Nat.sInf_mem ⟨_, Finset.univ, rfl, isTeachingSet_univ C c⟩, fun _ hm => Nat.sInf_le hm⟩

-- The teaching number from a teaching set of size `m` and the bound `m` on all teaching sets.
private theorem teachingNumber_eq [Finite X] {C : Finset (X → Bool)} {c : X → Bool} {m : ℕ}
    (T : Finset X) (hT : T.card = m) (hTt : IsTeachingSet C c T)
    (hlow : ∀ T' : Finset X, IsTeachingSet C c T' → m ≤ T'.card) : teachingNumber C c = m := by
  obtain ⟨⟨T', hT', hT't⟩, hle⟩ := isLeast_teachingNumber C c
  exact le_antisymm (hle ⟨T, hT, hTt⟩) (hT' ▸ hlow T' hT't)

/-- **Every concept of a finite class $C$ on a finite set of points has a teaching set of at most
$|C| - 1$ points.** Let $X$ be a finite set and $C$ a finite class of concepts $X \to \{0, 1\}$; a
teaching set for a concept $c$ is a set $T \subseteq X$ such that every concept of $C$ that agrees
with $c$ on $T$ is $c$. Then:

1. for every concept $c$, the teaching number $t(c)$ is the least size of a teaching set for $c$;
2. if $c \in C$, then $t(c) \le |C| - 1$;
3. the teaching dimension, the largest teaching number of a concept of $C$ and $0$ for the empty
   class, is at most $\max(|C| - 1, 0)$.

Source: in substance, S. A. Goldman and M. J. Kearns, *On the complexity of teaching*, Journal of
Computer and System Sciences 50 (1995); the proof is derived here. -/
theorem teachingNumber_le_card_sub_one [Finite X] (C : Finset (X → Bool)) :
    (∀ c, IsLeast {m | ∃ T : Finset X, T.card = m ∧ IsTeachingSet C c T}
      (teachingNumber C c)) ∧
    (∀ c ∈ C, teachingNumber C c ≤ C.card - 1) ∧
    teachingDimension C ≤ C.card - 1 := by
  have h2 : ∀ c ∈ C, teachingNumber C c ≤ C.card - 1 := by
    intro c hc
    let _ : Fintype X := Fintype.ofFinite X
    let _ : DecidableEq X := (Fintype.equivFin X).decidableEq
    -- one point of disagreement with every other concept
    have hne : ∀ c' ∈ C.erase c, ∃ x, c' x ≠ c x := fun c' hc' =>
      Function.ne_iff.1 (Finset.ne_of_mem_erase hc')
    choose f hf using hne
    let T : Finset X := (C.erase c).attach.image fun p => f p.1 p.2
    have hT : IsTeachingSet C c T := by
      refine isTeachingSet_iff.2 fun c' hc' hag => ?_
      by_contra hne'
      have hmem : c' ∈ C.erase c := Finset.mem_erase.2 ⟨hne', hc'⟩
      exact hf c' hmem (hag _ (Finset.mem_image.2 ⟨⟨c', hmem⟩, Finset.mem_attach _ _, rfl⟩))
    have hcard : T.card ≤ C.card - 1 := by
      calc T.card ≤ (C.erase c).attach.card := Finset.card_image_le
        _ = C.card - 1 := by rw [Finset.card_attach, Finset.card_erase_of_mem hc]
    exact ((isLeast_teachingNumber C c).2 ⟨T, rfl, hT⟩).trans hcard
  exact ⟨isLeast_teachingNumber C, h2, Finset.sup_le h2⟩

-- Two thresholds that differ at a point are different.
private theorem threshold_ne {n a b : ℕ} (i : Fin n) (h : decide (a ≤ (i : ℕ)) ≠
    decide (b ≤ (i : ℕ))) :
    (fun x : Fin n => decide (a ≤ (x : ℕ))) ≠ fun x : Fin n => decide (b ≤ (x : ℕ)) :=
  fun he => h (congrFun he i)

/-- **For $n \ge 1$ points on a line, a threshold between the ends has teaching number $2$ and the
two end thresholds have teaching number $1$.** Let $n \ge 1$, let the points be $0, \dots, n - 1$
and let $C$ be the class of the $n + 1$ thresholds $x \mapsto [k \le x]$ for $0 \le k \le n$. Then:

1. for every $0 \le k \le n$, the threshold $k$ has teaching number $2$ if $0 < k < n$ and teaching
   number $1$ if $k = 0$ or $k = n$;
2. for $n \ge 2$, the teaching dimension of $C$ is $2$.

Source: derived here. -/
theorem teachingNumber_thresholds {n : ℕ} (hn : 1 ≤ n) :
    (∀ k ≤ n, teachingNumber ((Finset.range (n + 1)).image
        fun j (x : Fin n) => decide (j ≤ (x : ℕ))) (fun x : Fin n => decide (k ≤ (x : ℕ))) =
      if 0 < k ∧ k < n then 2 else 1) ∧
    (2 ≤ n → teachingDimension ((Finset.range (n + 1)).image
        fun j (x : Fin n) => decide (j ≤ (x : ℕ))) = 2) := by
  set C : Finset (Fin n → Bool) := (Finset.range (n + 1)).image
    fun j (x : Fin n) => decide (j ≤ (x : ℕ)) with hC
  have hmem : ∀ c ∈ C, ∃ j ≤ n, c = fun x : Fin n => decide (j ≤ (x : ℕ)) := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), rfl⟩
  have hin : ∀ j ≤ n, (fun x : Fin n => decide (j ≤ (x : ℕ))) ∈ C := fun j hj =>
    Finset.mem_image.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩
  -- a set of at most one point teaches no threshold between the ends
  have hvalues : ∀ k ≤ n, teachingNumber C (fun x : Fin n => decide (k ≤ (x : ℕ))) =
      if 0 < k ∧ k < n then 2 else 1 := by
    intro k hk
    by_cases hmid : 0 < k ∧ k < n
    · simp only [hmid, and_self, ↓reduceIte]
      obtain ⟨hk0, hkn⟩ := hmid
      refine teachingNumber_eq {⟨k - 1, by omega⟩, ⟨k, hkn⟩} ?_ ?_ ?_
      · rw [Finset.card_pair]
        intro h
        have := congrArg Fin.val h
        simp only at this
        omega
      · refine isTeachingSet_iff.2 fun c' hc' hag => ?_
        obtain ⟨j, hj, rfl⟩ := hmem c' hc'
        have h1 := hag ⟨k - 1, by omega⟩ (by simp)
        have h2 := hag ⟨k, hkn⟩ (by simp)
        simp only [decide_eq_decide] at h1 h2
        have : j = k := by omega
        rw [this]
      · intro T hT
        by_contra hlt
        push Not at hlt
        have hT1 : T.card ≤ 1 := by omega
        rcases T.eq_empty_or_nonempty with hT0 | ⟨y, hyT⟩
        · subst hT0
          have := (isTeachingSet_iff.1 hT) _ (hin (k + 1) (by omega))
            fun x hx => absurd hx (by simp)
          exact threshold_ne ⟨k, hkn⟩ (by simp) this
        · have hy : ∀ x ∈ T, x = y := fun x hx => Finset.card_le_one.1 hT1 x hx y hyT
          -- the point `y` does not separate `k` from `k + 1` or from `k - 1`
          by_cases hyk : (y : ℕ) < k
          · have := (isTeachingSet_iff.1 hT) _ (hin (k + 1) (by omega)) fun x hx => by
              rw [hy x hx]
              simp only [decide_eq_decide]
              omega
            exact threshold_ne ⟨k, hkn⟩ (by simp) this
          · have := (isTeachingSet_iff.1 hT) _ (hin (k - 1) (by omega)) fun x hx => by
              rw [hy x hx]
              simp only [decide_eq_decide]
              omega
            exact threshold_ne ⟨k - 1, by omega⟩ (by simp; omega) this
    · simp only [hmid, ↓reduceIte]
      -- the end thresholds are taught by the adjacent point
      have hend : k = 0 ∨ k = n := by omega
      have hother : ∃ j ≤ n, j ≠ k := ⟨if k = 0 then n else 0, by split_ifs <;> omega,
        by split_ifs <;> omega⟩
      obtain ⟨j0, hj0, hj0k⟩ := hother
      refine teachingNumber_eq {⟨if k = 0 then 0 else n - 1, by split_ifs <;> omega⟩} rfl ?_ ?_
      · refine isTeachingSet_iff.2 fun c' hc' hag => ?_
        obtain ⟨j, hj, rfl⟩ := hmem c' hc'
        have h1 := hag ⟨if k = 0 then 0 else n - 1, by split_ifs <;> omega⟩ (by simp)
        simp only [decide_eq_decide] at h1
        have : j = k := by split_ifs at h1 <;> omega
        rw [this]
      · intro T hT
        by_contra hlt
        push Not at hlt
        have hT0 : T = ∅ := Finset.card_eq_zero.1 (by omega)
        subst hT0
        have := (isTeachingSet_iff.1 hT) _ (hin j0 hj0) fun x hx => absurd hx (by simp)
        rcases hend with h0 | hkn'
        · exact threshold_ne ⟨j0 - 1, by omega⟩ (by simp; omega) this
        · exact threshold_ne ⟨j0, by omega⟩ (by simp; omega) this
  refine ⟨hvalues, fun hn2 => ?_⟩
  apply le_antisymm
  · refine Finset.sup_le fun c hc => ?_
    obtain ⟨j, hj, rfl⟩ := hmem c hc
    rw [hvalues j hj]
    split_ifs <;> omega
  · have h := Finset.le_sup (f := teachingNumber C) (hin 1 (by omega))
    have h1 := hvalues 1 (by omega)
    simp only [show 0 < 1 ∧ 1 < n from ⟨by omega, by omega⟩] at h1
    rw [h1] at h
    exact h

/-- **The class of the $n$ singletons and the empty concept has teaching dimension $n = |C| - 1$,
while every singleton has teaching number $1$ and, for $n \ge 1$, the VC dimension is $1$.** Let the
points be $0, \dots, n - 1$ and let $C$ be the class of the $n$ singletons $x \mapsto [x = j]$ and
the empty concept $x \mapsto 0$. Then:

1. $C$ has $n + 1$ concepts;
2. every singleton has teaching number $1$;
3. the empty concept has teaching number $n$;
4. the teaching dimension of $C$ is $n$, which is $|C| - 1$;
5. for $n \ge 1$, the VC dimension of $C$, the largest size of a set of points on which the concepts
   of $C$ take every pattern of values, is $1$.

Source: in substance, the class and its teaching dimension are in S. A. Goldman and M. J. Kearns,
*On the complexity of teaching*, Journal of Computer and System Sciences 50 (1995); the proofs are
derived here. -/
theorem teachingNumber_singletons (n : ℕ) :
    (insert (fun _ => false) ((Finset.univ : Finset (Fin n)).image
        fun j (x : Fin n) => decide (x = j))).card = n + 1 ∧
    (∀ j : Fin n, teachingNumber (insert (fun _ => false) ((Finset.univ : Finset (Fin n)).image
        fun j (x : Fin n) => decide (x = j))) (fun x => decide (x = j)) = 1) ∧
    teachingNumber (insert (fun _ => false) ((Finset.univ : Finset (Fin n)).image
        fun j (x : Fin n) => decide (x = j))) (fun _ => false) = n ∧
    teachingDimension (insert (fun _ => false) ((Finset.univ : Finset (Fin n)).image
        fun j (x : Fin n) => decide (x = j))) = n ∧
    (1 ≤ n → vcDim (↑(insert (fun _ => false) ((Finset.univ : Finset (Fin n)).image
        fun j (x : Fin n) => decide (x = j))) : Set (Fin n → Bool)) = 1) := by
  set C : Finset (Fin n → Bool) := insert (fun _ => false) ((Finset.univ : Finset (Fin n)).image
    fun j (x : Fin n) => decide (x = j)) with hC
  have hsingle_ne : ∀ j : Fin n, (fun x : Fin n => decide (x = j)) ≠ fun _ => false :=
    fun j h => by simpa using congrFun h j
  have hmem : ∀ c ∈ C, c = (fun _ => false) ∨ ∃ j : Fin n, c = fun x => decide (x = j) := by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact Or.inl rfl
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
      exact Or.inr ⟨j, rfl⟩
  have hin0 : (fun _ : Fin n => false) ∈ C := Finset.mem_insert_self _ _
  have hin : ∀ j : Fin n, (fun x : Fin n => decide (x = j)) ∈ C := fun j =>
    Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
  have hcard : C.card = n + 1 := by
    rw [hC, Finset.card_insert_of_notMem, Finset.card_image_of_injective, Finset.card_univ,
      Fintype.card_fin]
    · intro j j' h
      simpa using (congrFun h j).symm
    · intro h
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
      exact hsingle_ne j hj
  have hsingle : ∀ j : Fin n, teachingNumber C (fun x => decide (x = j)) = 1 := by
    intro j
    refine teachingNumber_eq {j} rfl ?_ ?_
    · refine isTeachingSet_iff.2 fun c' hc' hag => ?_
      have h1 := hag j (Finset.mem_singleton_self j)
      rcases hmem c' hc' with rfl | ⟨j', rfl⟩
      · simp at h1
      · simp only [decide_true, decide_eq_true_eq] at h1
        rw [h1]
    · intro T hT
      by_contra hlt
      push Not at hlt
      have hT0 : T = ∅ := Finset.card_eq_zero.1 (by omega)
      subst hT0
      exact hsingle_ne j ((isTeachingSet_iff.1 hT) _ hin0 fun x hx => absurd hx (by simp)).symm
  have hempty : teachingNumber C (fun _ => false) = n := by
    refine teachingNumber_eq Finset.univ (by simp) (isTeachingSet_univ C _) ?_
    intro T hT
    -- a missing point leaves its singleton consistent
    have huniv : T = Finset.univ := by
      by_contra hne
      obtain ⟨j, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (Finset.card_lt_card (Finset.ssubset_univ_iff.2 hne))
      have := (isTeachingSet_iff.1 hT) _ (hin j) fun x hx => by
        simp only [decide_eq_false_iff_not]
        rintro rfl
        exact hj.2 hx
      exact hsingle_ne j this
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard, hsingle, hempty, ?_, fun hn => ?_⟩
  · apply le_antisymm
    · refine Finset.sup_le fun c hc => ?_
      rcases hmem c hc with rfl | ⟨j, rfl⟩
      · rw [hempty]
      · rw [hsingle j]
        exact Nat.one_le_iff_ne_zero.2 (Fin.pos j).ne'
    · calc n = teachingNumber C (fun _ => false) := hempty.symm
        _ ≤ teachingDimension C := Finset.le_sup hin0
  · -- the singletons shatter one point and no two points
    have hshat : ∀ W : Finset (Fin n), SetShatters (↑C : Set (Fin n → Bool)) ↑W → W.card ≤ 1 := by
      intro W hW
      by_contra hlt
      push Not at hlt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hlt
      obtain ⟨c, hc, hcW⟩ := hW ({a, b} : Set (Fin n)) (by
        intro x hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hb)
      have hca : c a = true := by
        have : a ∈ c ⁻¹' {true} ∩ ↑W := by rw [hcW]; exact Or.inl rfl
        exact this.1
      have hcb : c b = true := by
        have : b ∈ c ⁻¹' {true} ∩ ↑W := by rw [hcW]; exact Or.inr rfl
        exact this.1
      rcases hmem c hc with rfl | ⟨j, rfl⟩
      · simp at hca
      · simp only [decide_eq_true_eq] at hca hcb
        exact hab (hca.trans hcb.symm)
    apply IsGreatest.csSup_eq
    refine ⟨⟨{⟨0, hn⟩}, rfl, ?_⟩, fun m ⟨W, hWm, hW⟩ => hWm ▸ hshat W hW⟩
    intro W' hW'
    rcases Set.subset_singleton_iff_eq.1 (by simpa using hW') with rfl | rfl
    · refine ⟨fun _ => false, hin0, ?_⟩
      ext x
      simp
    · refine ⟨fun x => decide (x = ⟨0, hn⟩), hin _, ?_⟩
      ext x
      simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, decide_eq_true_eq]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, h⟩

end Cslib.MachineLearning.TeachingDimension
