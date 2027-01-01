/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Reachability of lateral-inhibition patterns

A set records the cells with **low** Notch. In a full state `(U, V)`, `V` records the
cells with **high** Delta. Thus a Delta update copies membership of `U`, while a Notch
update sets membership precisely when no neighbor belongs to `V`. At a fixed state the
two sets coincide. All paths below change one bit at a time and may have length zero.
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology.Lateral

open Relation

/-- A Boolean layer on `n` cells, represented by the set of cells with the designated value. -/
abbrev Bits (n : ℕ) := Set (Fin n)

/-- The low-Notch output at `i` for the set `V` of high-Delta cells. -/
def enabled {n : ℕ} (G : SimpleGraph (Fin n)) (V : Bits n) (i : Fin n) : Prop :=
  ∀ j, G.Adj i j → j ∉ V

/-- Each low-Notch bit already agrees with its reduced output. -/
def fixed {n : ℕ} (G : SimpleGraph (Fin n)) (X : Bits n) : Prop :=
  ∀ i, i ∈ X ↔ enabled G X i

/-- A single change from `U` to `W` in the Notch layer with input `V`. -/
def update {n : ℕ} (G : SimpleGraph (Fin n)) (V U W : Bits n) : Prop :=
  ∃ i, (∀ k, k ≠ i → (k ∈ W ↔ k ∈ U)) ∧ (i ∈ W ↔ enabled G V i) ∧ W ≠ U

/-- A reduced asynchronous step, using the current low-Notch cells as input. -/
def red {n : ℕ} (G : SimpleGraph (Fin n)) (X Y : Bits n) := update G X X Y

/-- A full asynchronous step changes one Notch bit or copies one low-Notch bit to Delta.
The other layer is unchanged, and an unchanged bit does not count as a step. -/
def full {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Bits n × Bits n) : Prop :=
  (update G x.2 x.1 y.1 ∧ y.2 = x.2) ∨
  (y.1 = x.1 ∧ ∃ i, (∀ k, k ≠ i → (k ∈ y.2 ↔ k ∈ x.2)) ∧
    (i ∈ y.2 ↔ i ∈ x.1) ∧ y.2 ≠ x.2)

/-- A collection of states is closed if no single step can leave it. -/
def closed {α : Type} (r : α → α → Prop) (T : Set α) : Prop :=
  ∀ x ∈ T, ∀ y, r x y → y ∈ T

/-- Every nonempty closed communicating class is a singleton. -/
def terminal {α : Type} (r : α → α → Prop) : Prop :=
  ∀ T : Set α, T.Nonempty → closed r T →
    (∀ x ∈ T, ∀ y ∈ T, ReflTransGen r x y) → T.Subsingleton

/-- Subcube with free coordinates `I` and all other coordinates prescribed by `X`. -/
def cube {n : ℕ} (X I : Bits n) := {Y : Bits n | ∀ i, i ∉ I → (i ∈ Y ↔ i ∈ X)}

/-- The target `A` meets every nonempty union of components of the graph induced on `X`.
Such a union contains all neighbors in `X` of its members. -/
def hits {n : ℕ} (G : SimpleGraph (Fin n)) (X A : Bits n) : Prop :=
  ∀ C ⊆ X, C.Nonempty → (∀ i ∈ C, ∀ j ∈ X, G.Adj i j → j ∈ C) → (C ∩ A).Nonempty

/-- The diagonal state `(A, A)` lies in the intersection of all closed product cubes
containing `x`, that is, in the smallest trap space through `x`. -/
def minimumTrap {n : ℕ} (G : SimpleGraph (Fin n)) (x : Bits n × Bits n) (A : Bits n) : Prop :=
  ∀ X I Y J : Bits n, x ∈ cube X I ×ˢ cube Y J → closed (full G) (cube X I ×ˢ cube Y J) →
    (A, A) ∈ cube X I ×ˢ cube Y J

-- Change exactly the differing coordinates. The intermediate layer stays inside `X ∪ Y`.
private lemma sweep {n : ℕ} {α : Type} {r : α → α → Prop} (f : Bits n → α) (X Y : Bits n)
    (step : ∀ U V, U ⊆ X ∪ Y → ∀ i, ¬ (i ∈ X ↔ i ∈ Y) →
      (∀ k, k ≠ i → (k ∈ V ↔ k ∈ U)) → (i ∈ V ↔ i ∈ Y) → V ≠ U → r (f U) (f V)) :
    ReflTransGen r (f X) (f Y) := by
  let Z := fun J : Bits n => (Y ∩ J) ∪ (X \ J)
  have path (J : Bits n) : ReflTransGen r (f X) (f (Z J)) := by
    refine Set.Finite.induction_on (motive := fun S _ => ReflTransGen r (f X) (f (Z S)))
      J J.toFinite ?_ ?_
    · simpa [Z] using (ReflTransGen.refl : ReflTransGen r (f X) (f X))
    intro i S hi _ ih
    by_cases he : Z (insert i S) = Z S
    · rwa [he]
    have keep (k) (hk : k ≠ i) : k ∈ Z (insert i S) ↔ k ∈ Z S := by simp [Z, hk]
    refine ih.tail (step _ _ ?_ i ?_ keep (by simp [Z]) he)
    · rintro k (h | h)
      · exact Or.inr h.1
      · exact Or.inl h.1
    · intro h
      apply he
      ext k
      by_cases hk : k = i
      · subst k; simp [Z, hi, h]
      · exact keep k hk
  simpa [Z] using path Set.univ

private lemma writeNotch {n : ℕ} {G : SimpleGraph (Fin n)} {U V W : Bits n}
    (h : ∀ i, ¬ (i ∈ U ↔ i ∈ W) → (i ∈ W ↔ enabled G V i)) :
    ReflTransGen (full G) (U, V) (W, V) := by
  apply sweep (fun X => (X, V)) U W
  intro X Y _ i hd keep hi ne
  exact Or.inl ⟨⟨i, keep, hi.trans (h i hd), ne⟩, rfl⟩

private lemma writeDelta {n : ℕ} {G : SimpleGraph (Fin n)} {U V W : Bits n}
    (h : ∀ i, ¬ (i ∈ V ↔ i ∈ W) → (i ∈ W ↔ i ∈ U)) :
    ReflTransGen (full G) (U, V) (U, W) := by
  apply sweep (fun X => (U, X)) V W
  intro X Y _ i hd keep hi ne
  exact Or.inr ⟨rfl, i, keep, hi.trans (h i hd), ne⟩

private lemma neighbor {n : ℕ} {G : SimpleGraph (Fin n)} {A : Bits n} (ha : fixed G A)
    {i : Fin n} (hi : i ∉ A) : ∃ j ∈ A, G.Adj i j := by
  by_contra! hn
  exact hi ((ha i).mpr fun j hij hj => hn j hj hij)

-- A cell present in both layers with every neighbor absent is frozen in a closed cube.
private lemma support {n : ℕ} {G : SimpleGraph (Fin n)} {U V A : Bits n}
    (h : minimumTrap G (U, V) A) {i : Fin n} (hu : i ∈ U) (hv : i ∈ V) (ha : i ∉ A) :
    ∃ j ∈ U ∪ V, G.Adj i j := by
  by_contra! he
  let F := {j | j ≠ i ∧ ¬ G.Adj i j}
  let T := cube ({i} : Bits n) F
  have mem (X : Bits n) : X ∈ T ↔ i ∈ X ∧ enabled G X i := by
    constructor
    · intro m
      refine ⟨(m i (fun f => f.1 rfl)).mpr rfl, fun j hij hj => ?_⟩
      exact hij.ne ((m j (fun f => f.2 hij)).mp hj).symm
    · rintro ⟨hi, hh⟩ j hj
      by_cases hji : j = i
      · subst j; simpa using hi
      · have hij : G.Adj i j := Classical.byContradiction fun hn => hj ⟨hji, hn⟩
        simp [hji, hh j hij]
  have init : (U, V) ∈ T ×ˢ T :=
    ⟨(mem U).mpr ⟨hu, fun j hij hj => he j (Or.inl hj) hij⟩,
     (mem V).mpr ⟨hv, fun j hij hj => he j (Or.inr hj) hij⟩⟩
  have stable : closed (full G) (T ×ˢ T) := by
    rintro ⟨X, Y⟩ ⟨hx, hy⟩ ⟨Z, W⟩ (⟨⟨k, keep, hk, _⟩, rfl⟩ | ⟨rfl, k, keep, hk, _⟩)
    · obtain ⟨xi, xe⟩ := (mem _).mp hx
      obtain ⟨yi, ye⟩ := (mem _).mp hy
      refine ⟨(mem Z).mpr ⟨?_, ?_⟩, hy⟩
      · by_cases hh : i = k
        · subst k; exact hk.mpr ye
        · exact (keep i hh).mpr xi
      · intro j hij hj
        by_cases hh : j = k
        · subst k; exact hk.mp hj i hij.symm yi
        · exact xe j hij ((keep j hh).mp hj)
    · obtain ⟨xi, xe⟩ := (mem _).mp hx
      obtain ⟨yi, ye⟩ := (mem _).mp hy
      refine ⟨hx, (mem W).mpr ⟨?_, ?_⟩⟩
      · by_cases hh : i = k
        · subst k; exact hk.mpr xi
        · exact (keep i hh).mpr yi
      · intro j hij hj
        by_cases hh : j = k
        · subst k; exact xe j hij (hk.mp hj)
        · exact ye j hij ((keep j hh).mp hj)
  exact ha ((mem A).mp (h _ _ _ _ init stable).1).1

-- Copy helpers before clearing any low-Notch bit. Copying the whole layer here can
-- destroy reachability, since the two initial layers need not agree.
private lemma route {n : ℕ} {G : SimpleGraph (Fin n)} {U V A : Bits n} (ha : fixed G A)
    (help : ∀ i ∈ U, i ∈ V → i ∉ A → ∃ j ∈ U ∪ V, G.Adj i j) :
    ReflTransGen (full G) (U, V) (A, A) := by
  let B := V ∪ {j | j ∈ U ∧ ∃ i ∈ U ∩ V, G.Adj j i}
  let C := U \ (B \ A)
  have first : ReflTransGen (full G) (U, V) (U, B) := by
    apply writeDelta
    intro i hd
    change ¬ (i ∈ V ↔ i ∈ V ∨ (i ∈ U ∧ ∃ j ∈ U ∩ V, G.Adj i j)) at hd
    have hi : i ∈ U ∧ ∃ j ∈ U ∩ V, G.Adj i j := by tauto
    exact iff_of_true (Or.inr hi) hi.1
  have second : ReflTransGen (full G) (U, B) (C, B) := by
    apply writeNotch
    intro i hd
    have hui : i ∈ U := Classical.byContradiction fun h => hd ⟨fun hi => (h hi).elim,
      fun hi => hi.1⟩
    have hi : i ∈ U ∧ i ∈ B ∧ i ∉ A :=
      ⟨hui, Classical.byContradiction fun h => hd ⟨fun _ => ⟨hui, h⟩, fun h' => h'.1⟩⟩
    have hblock : ¬ enabled G B i := by
      intro he
      rcases hi.2.1 with hv | ⟨_, j, hj, hij⟩
      · obtain ⟨j, hju | hjv, hij⟩ := help i hi.1 hv hi.2.2
        · exact he j hij (Or.inr ⟨hju, i, ⟨hi.1, hv⟩, hij.symm⟩)
        · exact he j hij (Or.inl hjv)
      · exact he j hij (Or.inl hj.2)
    exact iff_of_false (fun h => h.2 hi.2) hblock
  have third : ReflTransGen (full G) (C, B) (C, B ∩ A) := by
    apply writeDelta
    intro i hd
    simp only [C, Set.mem_sdiff, Set.mem_inter_iff] at hd ⊢
    tauto
  have fourth : ReflTransGen (full G) (C, B ∩ A) (C ∪ A, B ∩ A) := by
    apply writeNotch
    intro i hd
    have hi : i ∈ A := by simp only [Set.mem_union] at hd; tauto
    exact iff_of_true (Or.inr hi) (fun j hij hj => (ha i).mp hi j hij hj.2)
  have fifth : ReflTransGen (full G) (C ∪ A, B ∩ A) (C ∪ A, A) := by
    apply writeDelta
    intro i hd
    simp only [Set.mem_inter_iff, Set.mem_union] at hd ⊢
    tauto
  exact first.trans (second.trans (third.trans (fourth.trans (fifth.trans
    (writeNotch fun i _ => ha i)))))

private lemma addLow {n : ℕ} {G : SimpleGraph (Fin n)} {X : Bits n} {i : Fin n}
    (hi : i ∉ X) (he : enabled G X i) : red G X (insert i X) := by
  refine ⟨i, fun k hk => by simp [hk], iff_of_true (Set.mem_insert _ _) he, ?_⟩
  intro h
  exact hi (h ▸ Set.mem_insert i X)

private lemma removeLow {n : ℕ} {G : SimpleGraph (Fin n)} {X : Bits n} {i : Fin n}
    (hi : i ∈ X) (he : ¬ enabled G X i) : red G X (X \ {i}) := by
  refine ⟨i, fun k hk => by simp [hk], iff_of_false (by simp) he, ?_⟩
  intro h
  have : i ∈ X \ {i} := h.symm ▸ hi
  exact this.2 rfl

-- Minimize among reachable sets to eliminate conflicts; maximize among the remaining
-- independent reachable sets to fill any unblocked cell.
private lemma redFixed {n : ℕ} (G : SimpleGraph (Fin n)) (X : Bits n) :
    ∃ A, fixed G A ∧ ReflTransGen (red G) X A := by
  let R := {Y | ReflTransGen (red G) X Y}
  obtain ⟨Y, hy, hmin⟩ := R.toFinite.exists_minimal ⟨X, .refl⟩
  have hind : ∀ i ∈ Y, enabled G Y i := by
    intro i hi
    by_contra he
    have h : ReflTransGen (red G) X (Y \ {i}) := ReflTransGen.tail hy (removeLow hi he)
    have hsub : Y ⊆ Y \ {i} := hmin h Set.sdiff_subset
    exact (hsub hi).2 rfl
  let S := {Z ∈ R | ∀ i ∈ Z, enabled G Z i}
  obtain ⟨A, ⟨hr, ha⟩, hmax⟩ := S.toFinite.exists_maximal ⟨Y, hy, hind⟩
  refine ⟨A, fun i => ⟨ha i, ?_⟩, hr⟩
  intro he
  by_contra hi
  have h : insert i A ∈ S := by
    refine ⟨ReflTransGen.tail hr (addLow hi he), ?_⟩
    intro j hj k hjk hk
    rcases Set.mem_insert_iff.mp hj with rfl | hjA
    · exact he k hjk (Set.mem_of_mem_insert_of_ne hk hjk.ne.symm)
    rcases Set.mem_insert_iff.mp hk with rfl | hkA
    · exact he j hjk.symm hjA
    · exact ha j hjA k hjk hkA
  exact hi (hmax h (Set.subset_insert i A) (Set.mem_insert i A))

-- A reduced change lifts to one Notch change followed by its Delta copy.
private lemma liftPath {n : ℕ} {G : SimpleGraph (Fin n)} {X A : Bits n}
    (h : ReflTransGen (red G) X A) : ReflTransGen (full G) (X, X) (A, A) := by
  refine ReflTransGen.lift' (r := red G) (p := full G) (fun Y => (Y, Y)) ?_ X A h
  intro Y Z e
  have a : full G (Y, Y) (Z, Y) := Or.inl ⟨e, rfl⟩
  obtain ⟨i, keep, _, ne⟩ := e
  exact (ReflTransGen.single a).tail (Or.inr ⟨rfl, i, keep, Iff.rfl, ne⟩)

private lemma fullFixed {n : ℕ} (G : SimpleGraph (Fin n)) (x : Bits n × Bits n) :
    ∃ A, fixed G A ∧ ReflTransGen (full G) x (A, A) := by
  obtain ⟨A, ha, hr⟩ := redFixed G x.1
  have sync : ReflTransGen (full G) x (x.1, x.1) := writeDelta fun _ _ => Iff.rfl
  exact ⟨A, ha, sync.trans (liftPath hr)⟩

private lemma stay {α : Type} {r : α → α → Prop} {T : Set α} (hc : closed r T)
    {x y : α} (hx : x ∈ T) (h : ReflTransGen r x y) : y ∈ T := by
  induction h with
  | refl => exact hx
  | tail _ step ih => exact hc _ ih _ step

private lemma terminal_of_sinks {α : Type} {r : α → α → Prop}
    (h : ∀ x, ∃ y, ReflTransGen r x y ∧ ∀ z, ¬ r y z) : terminal r := by
  rintro T ⟨x, hx⟩ hc hreach
  obtain ⟨y, hp, hs⟩ := h x
  have hy := stay hc hx hp
  have eq : ∀ z ∈ T, z = y := fun z hz => (reflTransGen_iff_eq hs).mp (hreach y hy z hz)
  exact fun z hz w hw => (eq z hz).trans (eq w hw).symm

private lemma noStep {n : ℕ} {G : SimpleGraph (Fin n)} {A : Bits n} (ha : fixed G A)
    (Y : Bits n) : ¬ red G A Y := by
  rintro ⟨i, keep, hi, ne⟩
  apply ne
  ext k
  rcases eq_or_ne k i with rfl | hk
  · exact hi.trans (ha k).symm
  · exact keep k hk

private lemma fullNoStep {n : ℕ} {G : SimpleGraph (Fin n)} {A : Bits n} (ha : fixed G A)
    (y : Bits n × Bits n) : ¬ full G (A, A) y := by
  rintro (⟨h, _⟩ | ⟨_, i, keep, hi, ne⟩)
  · exact noStep ha _ h
  apply ne
  ext k
  rcases eq_or_ne k i with rfl | hk
  · exact hi
  · exact keep k hk

/-- The closed-subset test is equivalent to requiring that the component of every vertex
in the induced graph on the initial low-Notch cells contains a target low-Notch cell. -/
theorem hits_iff_components {n : ℕ} (G : SimpleGraph (Fin n)) (X A : Bits n) :
    hits G X A ↔ ∀ i : X, ∃ j : X, (G.induce X).Reachable i j ∧ j.val ∈ A := by
  constructor
  · intro h i
    let C := {k | ∃ j : X, (G.induce X).Reachable i j ∧ j.val = k}
    have sub : C ⊆ X := by rintro _ ⟨j, _, rfl⟩; exact j.property
    have non : C.Nonempty := ⟨i.val, i, .rfl, rfl⟩
    have cl : ∀ k ∈ C, ∀ j ∈ X, G.Adj k j → j ∈ C := by
      rintro _ ⟨z, hz, rfl⟩ j hj e
      have adj : (G.induce X).Adj z ⟨j, hj⟩ := e
      exact ⟨_, hz.trans adj.reachable, rfl⟩
    obtain ⟨_, ⟨j, hj, rfl⟩, hjA⟩ := h C sub non cl
    exact ⟨j, hj, hjA⟩
  · rintro h C sub ⟨i, hi⟩ cl
    obtain ⟨j, hj, ha⟩ := h ⟨i, sub hi⟩
    refine ⟨j.val, ?_, ha⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hj
    clear ha
    induction hj with
    | refl => exact hi
    | tail _ e ih => exact cl _ ih _ (Subtype.property _) e

-- A deletion needs a retained neighbor. An insertion has no old neighbor. Thus the
-- intersection with the new state is still a nonempty union of components.
private lemma hits_step {n : ℕ} {G : SimpleGraph (Fin n)} {X Y A : Bits n}
    (step : red G X Y) (h : hits G Y A) : hits G X A := by
  obtain ⟨i, keep, bit, _⟩ := step
  rintro C sub ⟨k, hk⟩ cl
  have non : (C ∩ Y).Nonempty := by
    by_cases hky : k ∈ Y
    · exact ⟨k, hk, hky⟩
    have he : k = i := Classical.byContradiction fun ne => hky ((keep k ne).mpr (sub hk))
    subst k
    by_contra hn
    apply hky
    refine bit.mpr fun j hij hj => ?_
    exact hn ⟨j, cl i hk j hj hij, (keep j hij.ne.symm).mpr hj⟩
  have conn : ∀ u ∈ C ∩ Y, ∀ v ∈ Y, G.Adj u v → v ∈ C ∩ Y := by
    intro u hu v hv e
    refine ⟨cl u hu.1 v ?_ e, hv⟩
    by_cases he : v = i
    · subst v; exact (bit.mp hv u e.symm (sub hu.1)).elim
    · exact (keep v he).mp hv
  obtain ⟨z, hz, ha⟩ := h _ Set.inter_subset_right non conn
  exact ⟨z, hz.1, ha⟩

private lemma fill {n : ℕ} {G : SimpleGraph (Fin n)} {X A : Bits n}
    (ha : fixed G A) (sub : X ⊆ A) : ReflTransGen (red G) X A := by
  apply sweep id X A
  intro U V hu i hd keep hi ne
  have hia : i ∈ A := Classical.byContradiction fun hn =>
    hd (iff_of_false (fun h => hn (sub h)) hn)
  have hU : U ⊆ A := hu.trans (Set.union_subset sub (Set.Subset.refl _))
  exact ⟨i, keep, iff_of_true (hi.mpr hia) (fun j e hj => (ha i).mp hia j e (hU hj)), ne⟩

private lemma red_iff_hits {n : ℕ} {G : SimpleGraph (Fin n)} {X A : Bits n}
    (ha : fixed G A) : ReflTransGen (red G) X A ↔ hits G X A := by
  constructor
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact fun _ sub ⟨i, hi⟩ _ => ⟨i, hi, sub hi⟩
    | head e _ ih => exact hits_step e ih
  intro hh
  -- Grow a set backwards from the target. A vertex adjoining it can be deleted
  -- immediately in a forward path, so a maximal such set has no boundary in X.
  let S := {Y | X ∩ A ⊆ Y ∧ Y ⊆ X ∧ ReflTransGen (red G) Y A}
  have start : X ∩ A ∈ S := ⟨Set.Subset.refl _, Set.inter_subset_left,
    fill ha Set.inter_subset_right⟩
  obtain ⟨Y, ⟨inc, sub, path⟩, hmax⟩ := S.toFinite.exists_maximal ⟨_, start⟩
  have cl : ∀ i ∈ X \ Y, ∀ j ∈ X, G.Adj i j → j ∈ X \ Y := by
    intro i hi j hj e
    refine ⟨hj, fun hjy => hi.2 ?_⟩
    have del : red G (insert i Y) Y := by
      refine ⟨i, fun k hk => by simp [hk], iff_of_false hi.2 ?_, ?_⟩
      · exact fun he => he j e (Set.mem_insert_of_mem i hjy)
      · intro hy
        exact hi.2 (hy.symm ▸ Set.mem_insert i Y)
    have hy : insert i Y ∈ S :=
      ⟨inc.trans (Set.subset_insert i Y), Set.insert_subset_iff.mpr ⟨hi.1, sub⟩, path.head del⟩
    exact hmax hy (Set.subset_insert i Y) (Set.mem_insert i Y)
  have eq : X = Y := by
    refine Set.Subset.antisymm (fun i hi => ?_) sub
    by_contra hn
    obtain ⟨j, hj, hjA⟩ := hh _ Set.sdiff_subset ⟨i, hi, hn⟩ cl
    exact hj.2 (inc ⟨hj.1, hjA⟩)
  exact eq.symm ▸ path

private lemma recenter {n : ℕ} {X Y I : Bits n} (h : Y ∈ cube X I) :
    cube X I = cube Y I := by
  ext Z
  exact ⟨fun hz i hi => (hz i hi).trans (h i hi).symm,
    fun hz i hi => (hz i hi).trans (h i hi)⟩

-- Closedness means that no state in the cube can change a prescribed coordinate.
private lemma prescribed {n : ℕ} {G : SimpleGraph (Fin n)} {X I : Bits n} :
    closed (red G) (cube X I) ↔
      ∀ Y ∈ cube X I, ∀ i, i ∉ I → (i ∈ X ↔ enabled G Y i) := by
  classical
  constructor
  · intro hc Y hy i hi
    let Z := {k | if k = i then enabled G Y i else k ∈ Y}
    have bit : i ∈ Z ↔ enabled G Y i := by simp [Z]
    have hz : Z ∈ cube X I := by
      by_cases he : Z = Y
      · exact he.symm ▸ hy
      · exact hc Y hy Z ⟨i, fun k hk => by simp [Z, hk], bit, he⟩
    exact (hz i hi).symm.trans bit
  · rintro h Y hy Z ⟨i, keep, bit, _⟩ k hk
    rcases eq_or_ne k i with rfl | ne
    · exact bit.trans (h Y hy k hk).symm
    · exact (keep k ne).trans (hy k hk)

private lemma cubeCriterion {n : ℕ} {G : SimpleGraph (Fin n)} {X I : Bits n} (fx : fixed G X) :
    closed (red G) (cube X I) ↔
      ∀ i, i ∉ I → (∃ j ∈ I, G.Adj i j) → ∃ j ∈ X, j ∉ I ∧ G.Adj i j := by
  rw [prescribed]
  constructor
  · rintro h i hi ⟨j, hj, e⟩
    have ins : insert j X ∈ cube X I := by
      intro k hk
      have ne : k ≠ j := fun eq => hk (eq.symm ▸ hj)
      simp [ne]
    have out : i ∉ X := fun hix => (h _ ins i hi).mp hix j e (Set.mem_insert _ _)
    have rem : X \ I ∈ cube X I := fun k hk => ⟨fun hz => hz.1, fun hz => ⟨hz, hk⟩⟩
    by_contra! hn
    exact out ((h _ rem i hi).mpr fun k hik hmem => hn k hmem.1 hmem.2 hik)
  · intro h Y hy i hi
    by_cases free : ∃ j ∈ I, G.Adj i j
    · obtain ⟨j, hj, hjI, e⟩ := h i hi free
      exact iff_of_false (fun hx => (fx i).mp hx j e hj)
        (fun he => he j e ((hy j hjI).mpr hj))
    have outside (j) (e : G.Adj i j) : j ∉ I := fun hj => free ⟨j, hj, e⟩
    rw [fx i]
    exact ⟨fun he j e hj => he j e ((hy j (outside j e)).mp hj),
      fun he j e hj => he j e ((hy j (outside j e)).mpr hj)⟩

/-- The intersection defining `minimumTrap` is a closed product cube. Its free coordinates
are those left free in every closed product cube through the starting state. -/
theorem leastTrap {n : ℕ} (G : SimpleGraph (Fin n)) (x : Bits n × Bits n) :
    ∃ I J, closed (full G) (cube x.1 I ×ˢ cube x.2 J) ∧
      (∀ U S V T, x ∈ cube U S ×ˢ cube V T → closed (full G) (cube U S ×ˢ cube V T) →
        cube x.1 I ×ˢ cube x.2 J ⊆ cube U S ×ˢ cube V T) ∧
      ∀ A, minimumTrap G x A ↔ (A, A) ∈ cube x.1 I ×ˢ cube x.2 J := by
  let ok := fun S T => closed (full G) (cube x.1 S ×ˢ cube x.2 T)
  let I := {i | ∀ S T, ok S T → i ∈ S}
  let J := {i | ∀ S T, ok S T → i ∈ T}
  have member (y : Bits n × Bits n) : y ∈ cube x.1 I ×ˢ cube x.2 J ↔
      ∀ S T, ok S T → y ∈ cube x.1 S ×ˢ cube x.2 T := by
    constructor
    · intro hy S T hc
      exact ⟨fun i hi => hy.1 i (fun h => hi (h S T hc)),
        fun i hi => hy.2 i (fun h => hi (h S T hc))⟩
    · intro hy
      constructor
      · intro i hi
        by_contra h
        exact hi fun S T hc => Classical.byContradiction fun hn => h ((hy S T hc).1 i hn)
      · intro i hi
        by_contra h
        exact hi fun S T hc => Classical.byContradiction fun hn => h ((hy S T hc).2 i hn)
  have hc : ok I J := fun y hy z e =>
    (member z).mpr fun S T h => h _ ((member y).mp hy S T h) _ e
  have least : ∀ U S V T, x ∈ cube U S ×ˢ cube V T → closed (full G) (cube U S ×ˢ cube V T) →
      cube x.1 I ×ˢ cube x.2 J ⊆ cube U S ×ˢ cube V T := by
    intro U S V T hx h y hy
    rw [recenter hx.1, recenter hx.2] at h ⊢
    exact (member y).mp hy S T h
  refine ⟨I, J, hc, least, fun A => ⟨fun h => h _ _ _ _ ?_ hc, ?_⟩⟩
  · exact ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  · exact fun ha U S V T hx h => least U S V T hx h ha

/-- **Reachability of lateral-inhibition patterns.** On any finite simple cell graph, with
low Notch and high Delta encoded by set membership and zero-step paths allowed:

* Every reduced or full state can reach a fixed point. Every nonempty closed communicating
  class of either dynamics is a singleton.
* Each fixed pattern is reachable from either constant reduced state and from any full
  state with at least one constant layer.
* A reduced fixed pattern is reachable exactly when its low-Notch set meets each connected
  component induced by the initial low-Notch set, as in `hits_iff_components`.
* The closed reduced cubes are precisely those centered at a fixed pattern where every
  prescribed cell adjacent to a free cell has a prescribed low-Notch neighbor. Every full
  fixed pattern in the smallest closed product cube through a state is reachable from it.

Source: [E. Tonello and H. Siebert, *Boolean analysis of lateral inhibition*,
Journal of Mathematical Biology 81(2) (2020) 463–486, PMCID PMC7427764
(Theorems 3.2–3.3 and 4.1–4.6)][tonello2020boolean] (not read; unverified). -/
theorem reachable {n : ℕ} (G : SimpleGraph (Fin n)) :
  (∀ X, ∃ A, fixed G A ∧ ReflTransGen (red G) X A) ∧
  (∀ x, ∃ A, fixed G A ∧ ReflTransGen (full G) x (A,A)) ∧
  terminal (red G) ∧ terminal (full G) ∧
  (∀ A, fixed G A → (∀ X, X = ∅ ∨ X = Set.univ → ReflTransGen (red G) X A) ∧
    (∀ U V, U = ∅ ∨ U = Set.univ ∨ V = ∅ ∨ V = Set.univ →
      ReflTransGen (full G) (U,V) (A,A))) ∧
  (∀ X A, fixed G A → (ReflTransGen (red G) X A ↔ hits G X A)) ∧
  (∀ T : Set (Bits n), (∃ X I, T = cube X I ∧ closed (red G) T) ↔
    ∃ X I, T = cube X I ∧ fixed G X ∧
      ∀ i, i ∉ I → (∃ j ∈ I, G.Adj i j) → ∃ j ∈ X, j ∉ I ∧ G.Adj i j) ∧
  ∀ x A, fixed G A → minimumTrap G x A → ReflTransGen (full G) x (A,A) := by
  refine ⟨redFixed G, fullFixed G, terminal_of_sinks ?_, terminal_of_sinks ?_, ?_,
    fun _ _ ha => red_iff_hits ha, ?_, ?_⟩
  · intro X
    obtain ⟨A, ha, hp⟩ := redFixed G X
    exact ⟨A, hp, noStep ha⟩
  · intro x
    obtain ⟨A, ha, hp⟩ := fullFixed G x
    exact ⟨(A, A), hp, fullNoStep ha⟩
  · intro A ha
    constructor
    · rintro X (rfl | rfl)
      · exact fill ha (Set.empty_subset _)
      apply (red_iff_hits ha).mpr
      rintro C _ ⟨i, hi⟩ cl
      by_cases he : i ∈ A
      · exact ⟨i, hi, he⟩
      obtain ⟨j, hj, e⟩ := neighbor ha he
      exact ⟨j, cl i hi j (Set.mem_univ _) e, hj⟩
    · intro U V hc
      apply route ha
      intro i hu hv hi
      obtain ⟨j, _, e⟩ := neighbor ha hi
      refine ⟨j, ?_, e⟩
      rcases hc with rfl | rfl | rfl | rfl
      · exact (Set.notMem_empty _ hu).elim
      · exact Or.inl (Set.mem_univ _)
      · exact (Set.notMem_empty _ hv).elim
      · exact Or.inr (Set.mem_univ _)
  · intro T
    constructor
    · rintro ⟨X, I, rfl, hc⟩
      obtain ⟨A, ha, hp⟩ := redFixed G X
      have mem : X ∈ cube X I := fun _ _ => Iff.rfl
      have eq := recenter (stay hc mem hp)
      exact ⟨A, I, eq, ha, (cubeCriterion ha).mp (eq ▸ hc)⟩
    · rintro ⟨X, I, rfl, fx, cond⟩
      exact ⟨X, I, rfl, (cubeCriterion fx).mpr cond⟩
  · rintro ⟨U, V⟩ A ha h
    exact route ha (fun _ hu hv hi => support h hu hv hi)

end Domains.Biology.SystemsBiology.Lateral
