/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreeMinorContainmentDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Combinatorics.Graph.MinorBranchSets
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to TREE MINOR CONTAINMENT

Reduce from EXACT COVER BY 3-SETS. Each row of the host carries three tags. A tag is a
root with a second center and a fixed number of leaves split between them according to
the element. The pattern asks for one tag per element and a path of length four for each
unused row. Two extra rows with a reserved label ensure that there are always at least
two such paths. Their length forces the pattern hub to cover the host hub. The paths
then reserve distinct rows, leaving exactly enough slots for the requested tags.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreeMinorContainment

open TreewidthDuality SimpleGraph GraphMinorTesting
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)
open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding

private def bundle (T : ParentTree.{0}) : FinGraph where
  V := T.Node
  fin := T.finite
  G := T.graph

/-! ### Orienting a minor model away from the root -/

section

variable {P H : ParentTree.{0}}

-- The path from any vertex of a branch up to its shallowest vertex stays in the branch.
private theorem branchTop {S : Set H.Node} (h : (H.graph.induce S).Connected) :
    ∃ t ∈ S, ∀ x ∈ S, x ≠ t → H.parent x ∈ S ∧ H.depth t < H.depth x := by
  classical
  let _ := H.finite
  obtain ⟨s⟩ := h.nonempty
  obtain ⟨t, ht, hmin⟩ := S.exists_min_image H.depth S.toFinite ⟨s, s.property⟩
  refine ⟨t, ht, ?_⟩
  let r : S → S → Prop := fun x y => H.parent y = x.val ∧ y.val ≠ x.val
  have desc (x : S) : Relation.ReflTransGen r ⟨t, ht⟩ x := by
    have hr := (reachable_iff_reflTransGen _ _).mp (h.preconnected ⟨t, ht⟩ x)
    induction hr with
    | refl => exact .refl
    | @tail a b _ e ih =>
      change H.graph.Adj a.val b.val at e
      rcases e with ⟨hne, ha | hb⟩
      · cases ih with
        | refl =>
          change t ≠ b.val at hne
          change H.parent t = b.val at ha
          have hn : t ≠ H.root := fun he => hne (by rw [← ha, he, H.fixed])
          exact ((H.down t hn).not_ge (ha.symm ▸ hmin _ b.property)).elim
        | @tail c _ hc he =>
          have eq : c = b := Subtype.ext (he.1.symm.trans ha)
          exact eq ▸ hc
      · exact ih.tail ⟨hb, hne.symm⟩
  intro x hx hn
  have finish (v : S) (hv : Relation.ReflTransGen r ⟨t, ht⟩ v) (hne : v.val ≠ t) :
      H.parent v.val ∈ S ∧ H.depth t < H.depth v.val := by
    cases hv with
    | refl => exact (hne rfl).elim
    | @tail a _ _ e =>
      have hp : H.parent v.val ∈ S := e.1.symm ▸ a.property
      have hb : v.val ≠ H.root := fun he => e.2 (by rw [← e.1, he, H.fixed])
      exact ⟨hp, (hmin _ hp).trans_lt (H.down _ hb)⟩
  exact finish ⟨x, hx⟩ (desc ⟨x, hx⟩) hn

private structure Tops (P H : ParentTree.{0}) where
  B : P.Node → Set H.Node
  model : (bundle P).IsBranchSetModel (bundle H) B
  top : P.Node → H.Node
  mem : ∀ i, top i ∈ B i
  up : ∀ {i x}, x ∈ B i → x ≠ top i → H.parent x ∈ B i ∧ H.depth (top i) < H.depth x

namespace Tops

variable (M : Tops P H) {i j k : P.Node} {x : H.Node}

private theorem unique (hi : x ∈ M.B i) (hj : x ∈ M.B j) : i = j :=
  by_contra fun h => Set.disjoint_left.mp (M.model.disjoint h) hi hj

private theorem inj : Function.Injective M.top := fun i j h =>
  M.unique (M.mem i) (h.symm ▸ M.mem j)

private def Down (i j : P.Node) := H.parent (M.top j) ∈ M.B i

private theorem orient (h : P.graph.Adj i j) : M.Down i j ∨ M.Down j i := by
  obtain ⟨a, ha, b, hb, e⟩ := M.model.edge h
  change H.graph.Adj a b at e
  rcases e with ⟨_, e | e⟩
  · right
    have he : H.parent a ∈ M.B j := e.symm ▸ hb
    by_cases ht : a = M.top i
    · unfold Down
      rwa [ht] at he
    · exact (h.ne (M.unique (M.up ha ht).1 he)).elim
  · left
    have he : H.parent b ∈ M.B i := e.symm ▸ ha
    by_cases ht : b = M.top j
    · unfold Down
      rwa [ht] at he
    · exact (h.ne (M.unique he (M.up hb ht).1)).elim

private theorem next (h : M.Down i j) (e : P.graph.Adj j k) (hne : i ≠ k) : M.Down j k :=
  (M.orient e).resolve_right fun hr => hne (M.unique h hr)

private theorem lt (h : M.Down i j) (hne : i ≠ j) : H.depth (M.top i) < H.depth (M.top j) := by
  have hj : M.top j ≠ H.root := by
    intro he
    apply hne (M.unique _ (M.mem j))
    unfold Down at h
    rwa [he, H.fixed, ← he] at h
  by_cases he : H.parent (M.top j) = M.top i
  · exact he ▸ H.down _ hj
  · exact (M.up h he).2.trans (H.down _ hj)

end Tops

end

/-! ### The two trees -/

private abbrev Tag (n : ℕ) := Option (Option (Fin (n + 1)))
private abbrev Slot (m : ℕ) := Fin m × Fin 3
private abbrev Host (m n : ℕ) := Option (Fin m ⊕ Slot m × Tag n)
private abbrev Pattern (d n : ℕ) := Option (Fin d × Fin 4 ⊕ Fin n × Tag n)

variable {m n d : ℕ}

private abbrev row (i : Fin m) : Host m n := some (.inl i)
private abbrev tag (s : Slot m) (t : Tag n) : Host m n := some (.inr (s, t))
private abbrev path (a : Fin d) (j : Fin 4) : Pattern d n := some (.inl (a, j))
private abbrev elem (x : Fin n) (t : Tag n) : Pattern d n := some (.inr (x, t))
private abbrev mid : Tag n := some none
private abbrev leaf (i : Fin (n + 1)) : Tag n := some (some i)

private abbrev host (L : Slot m → ℕ) (n : ℕ) : ParentTree.{0} where
  Node := Host m n
  root := none
  parent
    | none | some (.inl _) => none
    | some (.inr (s, none)) => row s.1
    | some (.inr (s, some none)) => tag s none
    | some (.inr (s, some (some i))) => tag s (if i.val < L s then none else mid)
  depth
    | none => 0
    | some (.inl _) => 1
    | some (.inr (_, none)) => 2
    | some (.inr (_, some none)) => 3
    | some (.inr (_, some (some _))) => 4
  fixed := rfl
  down := by
    rintro (_ | (i | ⟨s, _ | _ | i⟩)) h
    · exact (h rfl).elim
    · exact Nat.zero_lt_one
    · exact Nat.lt_succ_self 1
    · exact Nat.lt_succ_self 2
    · dsimp only
      split_ifs <;> simp

private abbrev pattern (d n : ℕ) : ParentTree.{0} where
  Node := Pattern d n
  root := none
  parent
    | none => none
    | some (.inl (a, j)) => if j = 0 then none else path a (j - 1)
    | some (.inr (_, none)) => none
    | some (.inr (x, some none)) => elem x none
    | some (.inr (x, some (some i))) => elem x (if i.val < x.val then none else mid)
  depth
    | none => 0
    | some (.inl (_, j)) => j.val + 1
    | some (.inr (_, none)) => 1
    | some (.inr (_, some none)) => 2
    | some (.inr (_, some (some _))) => 3
  fixed := rfl
  down := by
    rintro (_ | (⟨a, j⟩ | ⟨x, _ | _ | i⟩)) h
    · exact (h rfl).elim
    · fin_cases j
      · exact Nat.zero_lt_one
      · exact Nat.lt_succ_self 1
      · exact Nat.lt_succ_self 2
      · exact Nat.lt_succ_self 3
    · exact Nat.zero_lt_one
    · exact Nat.lt_succ_self 1
    · dsimp only
      split_ifs <;> simp

/-! ### Depth and tag rigidity -/

section

variable {L : Slot m → ℕ} (M : Tops (pattern d n) (host L n))

private theorem depth_le (v : Host m n) : (host L n).depth v ≤ 4 := by
  rcases v with _ | (i | ⟨s, _ | _ | i⟩) <;> simp

private theorem longPath (a : Fin d) (ha : M.Down none (path a 0)) :
    M.top none = none ∧ ∃ r, M.top (path a 0) = row r := by
  have h₁ : M.Down (path a 0) (path a 1) :=
    M.next ha ⟨by simp [path], .inr rfl⟩ (by simp [path])
  have h₂ : M.Down (path a 1) (path a 2) :=
    M.next h₁ ⟨by simp [path], .inr rfl⟩ (by simp [path])
  have h₃ : M.Down (path a 2) (path a 3) :=
    M.next h₂ ⟨by simp [path], .inr rfl⟩ (by simp [path])
  have e₀ := M.lt ha (by simp [path])
  have e₁ := M.lt h₁ (by simp [path])
  have e₂ := M.lt h₂ (by simp [path])
  have e₃ := M.lt h₃ (by simp [path])
  have e₄ := depth_le (L := L) (M.top (path a 3))
  have t : (host L n).depth (M.top none) = 0 := by omega
  have u : (host L n).depth (M.top (path a 0)) = 1 := by omega
  constructor
  · generalize M.top none = v at t ⊢
    change Host m n at v
    rcases v with _ | (i | ⟨s, _ | _ | i⟩) <;> simp [host] at t ⊢
  · generalize M.top (path a 0) = v at u ⊢
    change Host m n at v
    rcases v with _ | (i | ⟨s, _ | _ | i⟩) <;> simp [host, row] at u ⊢

private theorem hub (hd : 2 ≤ d) : M.top none = none := by
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  rcases M.orient (i := none) (j := path a 0) ⟨by simp [path], .inr rfl⟩ with h | h
  · exact (longPath M a h).1
  · have hab : a ≠ b := by simp [a, b]
    exact (longPath M b (M.next h ⟨by simp [path], .inr rfl⟩ (by simp [path, hab]))).1

private theorem first (ht : M.top none = none) {v : Pattern d n}
    (e : (pattern d n).graph.Adj none v) : M.Down none v := by
  refine (M.orient e).resolve_right fun h => e.ne (M.unique (M.mem none) ?_)
  unfold Tops.Down at h
  rw [ht] at h ⊢
  exact h

private theorem centers (ht : M.top none = none) (x : Fin n) :
    M.Down none (elem x none) ∧ M.Down (elem x none) (elem x mid) ∧
    (host L n).depth (M.top (elem x none)) ≤ 2 ∧
    (host L n).depth (M.top (elem x mid)) ≤ 3 := by
  have h := first M ht (v := elem x none) ⟨by simp [elem], .inr rfl⟩
  have k : M.Down (elem x none) (elem x mid) :=
    M.next h ⟨by simp [elem, mid], .inr rfl⟩ (by simp [elem])
  let v := elem (d := d) x (leaf (Fin.last n))
  have hv : (pattern d n).parent v = elem x mid := by
    change elem x (if (Fin.last n).val < x.val then none else mid) = _
    simp [not_lt.mpr x.isLt.le]
  have l : M.Down (elem x mid) v :=
    M.next k ⟨by simp [v, elem, leaf, mid], .inr hv⟩ (by simp [v, elem, leaf])
  have ek := M.lt k (by simp [elem, mid])
  have el := M.lt l (by simp [v, elem, leaf, mid])
  have ev := depth_le (L := L) (M.top v)
  exact ⟨h, k, by omega, by omega⟩

-- Above a host tag, the two centers are forced. A leaf can only use a leaf attached
-- to the corresponding center: neither center can be contracted into the other.
private theorem rigid (ht : M.top none = none) (x : Fin n) (s : Slot m)
    (hs : M.top (elem x none) = tag s none) (hL : L s ≤ n) : L s = x.val := by
  obtain ⟨h, k, _, hk⟩ := centers M ht x
  have ha : ∀ {u : Slot m}, tag u none ∈ M.B (elem x none) → u = s := by
    intro u hu
    by_cases he : tag u none = M.top (elem x none)
    · simpa [hs, tag] using he
    · have z := (M.up hu he).2
      rw [hs] at z
      exact (lt_irrefl 2 z).elim
  have hm : M.top (elem x mid) = tag s mid := by
    have lo := M.lt k (by simp [elem, mid])
    rw [hs] at lo
    unfold Tops.Down at k
    generalize M.top (elem x mid) = v at lo hk k ⊢
    change Host m n at v
    rcases v with _ | (i | ⟨u, _ | _ | i⟩) <;> simp at lo hk
    exact congrArg (fun t => tag t mid) (ha k)
  have hb : ∀ {u : Slot m}, tag u mid ∈ M.B (elem x mid) → u = s := by
    intro u hu
    by_cases he : tag u mid = M.top (elem x mid)
    · simpa [hm, tag] using he
    · have z := (M.up hu he).2
      rw [hm] at z
      exact (lt_irrefl 3 z).elim
  have neq : elem (d := d) x none ≠ elem x mid := by simp [elem, mid]
  have noMid {u : Slot m} (hu : tag u mid ∈ M.B (elem x none)) : False := by
    have he : tag u mid ≠ M.top (elem x none) := by simp [hs, tag, mid]
    have eq : u = s := ha (M.up hu he).1
    subst u
    exact neq (M.unique hu (hm ▸ M.mem (elem x mid)))
  have leaves (i : Fin (n + 1)) : ∃ j : Fin (n + 1),
      M.top (elem x (leaf i)) = tag s (leaf j) ∧ (i.val < x.val ↔ j.val < L s) := by
    let t : Tag n := if i.val < x.val then none else mid
    have hl : M.Down (elem x t) (elem x (leaf i)) := by
      have e : (pattern d n).graph.Adj (elem x t) (elem x (leaf i)) :=
        ⟨by simp [t, elem, leaf, mid], .inr rfl⟩
      unfold t at e ⊢
      split_ifs at e ⊢
      · exact M.next h e (by simp [elem])
      · exact M.next k e (by simp [elem, leaf])
    have lo : 2 < (host L n).depth (M.top (elem x (leaf i))) := by
      have w := M.lt hl (by unfold t; split <;> simp [elem, leaf, mid])
      unfold t at w
      split_ifs at w
      · rwa [hs] at w
      · rw [hm] at w
        exact lt_trans (by exact Nat.lt_succ_self 2) w
    have owner {u : Slot m} {b : Tag n} (hu : tag u b ∈ M.B (elem x t))
        (hb' : b = none ∨ b = mid) : u = s ∧ b = t := by
      unfold t at hu ⊢
      split_ifs at hu ⊢
      · rcases hb' with rfl | rfl
        · exact ⟨ha hu, rfl⟩
        · exact (noMid hu).elim
      · rcases hb' with rfl | rfl
        · have z := M.up hu (by simp [hm, tag, mid])
          rw [hm] at z
          exact (Nat.not_lt_of_le (by exact Nat.le_succ 2) z.2).elim
        · exact ⟨hb hu, rfl⟩
    unfold Tops.Down at hl
    generalize hv : M.top (elem x (leaf i)) = v at lo hl ⊢
    change Host m n at v
    rcases v with _ | (r | ⟨u, _ | _ | j⟩) <;> simp at lo
    · obtain ⟨rfl, _⟩ := owner (u := u) (b := none) hl (.inl rfl)
      have he := M.inj (hm.trans hv.symm)
      simp [elem, mid, leaf] at he
    · have hh := owner (u := u) (b := if j.val < L u then none else mid) hl
        (by split <;> simp)
      obtain ⟨rfl, he⟩ := hh
      refine ⟨j, rfl, ?_⟩
      unfold t at he
      split_ifs at he <;> simp_all only [mid, iff_self]
  choose f hf hiff using leaves
  have hi : Function.Injective f := by
    intro i j he
    have htop := (hf i).trans ((congrArg (fun a => tag s (leaf a)) he).trans (hf j).symm)
    simpa [elem, leaf] using M.inj htop
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, rfl⟩).2
  let b : Fin (n + 1) := ⟨L s, Nat.lt_succ_of_le hL⟩
  suffices (Finset.Iio x.castSucc).card = (Finset.Iio b).card by
    simpa [Fin.card_Iio, b] using this.symm
  apply Finset.card_bij (fun i _ => f i)
  · intro i h
    have hi' := Finset.mem_Iio.mp h
    exact Finset.mem_Iio.mpr ((hiff i).mp hi')
  · exact fun _ _ _ _ he => hi he
  · intro j hj
    obtain ⟨i, rfl⟩ := sur j
    have hj' := Finset.mem_Iio.mp hj
    exact ⟨i, Finset.mem_Iio.mpr ((hiff i).mpr hj'), rfl⟩

end

/-! ### Saturation of the host rows -/

private def Packing (n : ℕ) (L : Slot m → ℕ) : Prop :=
  ∃ S : Fin m → Prop, ∃ f : Fin n ≃ (Subtype S × Fin 3),
    ∀ x, L ((f x).1, (f x).2) = x.val

section

variable {L : Slot m → ℕ} (M : Tops (pattern d n) (host L n))

private def Fits (x : Fin n) (s : Slot m) : Prop :=
  M.top (elem x none) = row s.1 ∨ M.top (elem x none) = tag s none

private theorem fits_unique (ht : M.top none = none) {x y : Fin n} {s : Slot m}
    (hx : Fits M x s) (hy : Fits M y s) : x = y := by
  have exclude (a b : Fin n) (ha : M.top (elem a none) = row s.1)
      (hb : M.top (elem b none) = tag s none) : False := by
    have e := (centers M ht b).1
    unfold Tops.Down at e
    rw [hb] at e
    have eq := M.unique (M.mem (elem a none)) (show M.top (elem a none) ∈ M.B none by
      rw [ha]; exact e)
    simp [elem] at eq
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · simpa [elem] using M.inj (hx.trans hy.symm)
  · exact (exclude x y hx hy).elim
  · exact (exclude y x hy hx).elim
  · simpa [elem] using M.inj (hx.trans hy.symm)

private theorem packing_of_model (hd : 2 ≤ d) (size : n + 3 * d = 3 * m)
    (hL : ∀ s, L s ≤ n) (M : Tops (pattern d n) (host L n)) : Packing n L := by
  classical
  have ht := hub M hd
  have reserve (a : Fin d) : ∃ r, M.top (path a 0) = row r :=
    (longPath M a (first M ht ⟨by simp [path], .inr rfl⟩)).2
  choose g hg using reserve
  have ginj : Function.Injective g := by
    intro a b e
    have h := M.inj ((hg a).trans ((congrArg row e).trans (hg b).symm))
    simpa [path] using h
  let S := fun i => i ∉ Set.range g
  have count : Fintype.card (Subtype S) = m - d := by
    unfold S
    rw [Fintype.card_subtype_compl]
    have ce := Fintype.card_congr (Equiv.ofInjective g ginj).symm
    rw [Fintype.card_fin] at ce
    rw [Fintype.card_fin, show Fintype.card {i // i ∈ Set.range g} = d from ce]
  have free (x : Fin n) (s : Slot m) (h : Fits M x s) : S s.1 := by
    rintro ⟨a, ha⟩
    have hrow := hg a
    rw [ha] at hrow
    rcases h with h | h
    · have e := M.inj (hrow.trans h.symm)
      simp [path, elem] at e
    · have e := (centers M ht x).1
      unfold Tops.Down at e
      rw [h] at e
      have eq := M.unique (M.mem (path a 0)) (show M.top (path a 0) ∈ M.B none by
        rw [hrow]; exact e)
      simp [path] at eq
  have place (x : Fin n) : ∃ s : Slot m, Fits M x s := by
    obtain ⟨h, _, hi, _⟩ := centers M ht x
    have lo := M.lt h (by simp [elem])
    rw [ht] at lo
    unfold Fits
    generalize M.top (elem x none) = v at lo hi ⊢
    change Host m n at v
    rcases v with _ | (r | ⟨u, _ | _ | i⟩) <;> simp at lo hi
    · exact ⟨(r, 0), .inl rfl⟩
    · exact ⟨u, .inr rfl⟩
  choose p hp using place
  let f (x : Fin n) : Subtype S × Fin 3 := (⟨(p x).1, free x _ (hp x)⟩, (p x).2)
  have fi : Function.Injective f := by
    intro x y e
    have he : p x = p y := congrArg (fun a : Subtype S × Fin 3 => (a.1.val, a.2)) e
    exact fits_unique M ht (hp x) (he.symm ▸ hp y)
  have fb : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨fi, ?_⟩
    rw [Fintype.card_prod, count, Fintype.card_fin, Fintype.card_fin]
    omega
  refine ⟨S, Equiv.ofBijective f fb, fun x => ?_⟩
  change L (p x) = x.val
  apply rigid M ht x _ _ (hL _)
  refine (hp x).resolve_left fun hr => ?_
  have all (j : Fin 3) : (p x).2 = j := by
    obtain ⟨y, hy⟩ := fb.2 (⟨(p x).1, free x _ (hp x)⟩, j)
    have he : p y = ((p x).1, j) := congrArg (fun a : Subtype S × Fin 3 => (a.1.val, a.2)) hy
    have eq := fits_unique M ht (hp y) (show Fits M x (p y) by rw [he]; exact .inl hr)
    subst y
    exact congrArg Prod.snd he
  exact zero_ne_one ((all 0).symm.trans (all 1))

end

/-! ### Contract the selected rows and shorten the others to paths -/

private def arm (n : ℕ) (r : Fin m) (j : Fin 4) : Host m n :=
  if j = 0 then row r else if j = 1 then tag (r, 0) none else
    if j = 2 then tag (r, 0) mid else tag (r, 0) (leaf (Fin.last n))

private theorem arm_eq {r r' : Fin m} {i j : Fin 4} :
    arm n r i = arm n r' j ↔ r = r' ∧ i = j := by
  fin_cases i <;> fin_cases j <;> simp [arm, row, tag, mid, leaf]

private theorem build_model {L : Slot m → ℕ} (hL : ∀ s, L s ≤ n)
    (f : Fin n → Slot m) (g : Fin d → Fin m) (fi : Function.Injective f)
    (gi : Function.Injective g) (sep : ∀ x a, (f x).1 ≠ g a) (lab : ∀ x, L (f x) = x.val) :
    IsMinor (bundle (pattern d n)) (bundle (host L n)) := by
  let F : Pattern d n → Host m n
    | none => none
    | some (.inl (a, j)) => arm n (g a) j
    | some (.inr (x, t)) => tag (f x) t
  have diff (a : Fin d) (j : Fin 4) (x : Fin n) (t : Tag n) : arm n (g a) j ≠ tag (f x) t := by
    unfold arm
    have hne : (g a, (0 : Fin 3)) ≠ f x := fun h => sep x a (congrArg Prod.fst h.symm)
    split_ifs <;> simp [row, tag, hne]
  have inj : Function.Injective F := by
    have nn (a : Fin d) (j : Fin 4) : arm n (g a) j ≠ none := by
      unfold arm
      split_ifs <;> simp [row, tag]
    rintro (_ | (⟨a, i⟩ | ⟨x, t⟩)) (_ | (⟨b, j⟩ | ⟨y, u⟩)) <;>
      simp [F, arm_eq, gi.eq_iff, nn, Ne.symm (nn _ _), diff, Ne.symm (diff _ _ _ _), tag,
        fi.eq_iff]
  let B (v : Pattern d n) : Set (Host m n) :=
    {w | w = F v ∨ v = none ∧ ∃ x, w = row (f x).1}
  have mem (v : Pattern d n) : F v ∈ B v := .inl rfl
  have nr (v : Pattern d n) (x : Fin n) : F v ≠ row (f x).1 := by
    rcases v with _ | (⟨a, j⟩ | ⟨y, t⟩)
    · simp [F, row]
    · change arm n (g a) j ≠ _
      unfold arm
      split_ifs <;> simp [tag, row, (sep x a).symm]
    · simp [F, tag, row]
  have parent (v : Pattern d n) (hn : v ≠ none) :
      (host L n).parent (F v) ∈ B ((pattern d n).parent v) := by
    rcases v with _ | (⟨a, j⟩ | ⟨x, _ | _ | i⟩)
    · exact (hn rfl).elim
    · left
      fin_cases j
      · rfl
      · rfl
      · rfl
      · change tag (g a, 0) (if (Fin.last n).val < L (g a, 0) then none else mid) =
          tag (g a, 0) mid
        simp [not_lt.mpr (hL (g a, 0))]
    · exact .inr ⟨rfl, x, rfl⟩
    · exact .inl rfl
    · left
      change tag (f x) (if i.val < L (f x) then none else mid) =
        tag (f x) (if i.val < x.val then none else mid)
      rw [lab]
  have edge (v : Pattern d n) (hn : v ≠ none) :
      (host L n).graph.Adj (F v) ((host L n).parent (F v)) :=
    (host L n).adj_parent (inj.ne hn)
  apply (isMinor_iff_exists_branchSetModel _ _).mpr
  refine ⟨B, ?_, ?_, ?_⟩
  · intro v
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨⟨F v, mem v⟩, ?_⟩
    rintro ⟨w, hw⟩
    change w = F v ∨ v = none ∧ ∃ x, w = row (f x).1 at hw
    rcases hw with rfl | ⟨rfl, x, rfl⟩
    · exact .rfl
    · exact Adj.reachable ⟨by simp [F, row], .inr rfl⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro w (rfl | ⟨hi, x, rfl⟩) (he | ⟨hj, y, hy⟩)
    · exact hij (inj he)
    · exact nr i y hy
    · exact nr j x he.symm
    · exact hij (hi.trans hj.symm)
  · intro i j h
    change (pattern d n).graph.Adj i j at h
    rcases h with ⟨hn, rfl | rfl⟩
    · have hi : i ≠ none := by rintro rfl; exact hn rfl
      exact ⟨_, mem i, _, parent i hi, edge i hi⟩
    · have hj : j ≠ none := by rintro rfl; exact hn rfl
      exact ⟨_, parent j hj, _, mem j, (edge j hj).symm⟩

private theorem minor_iff_packing (L : Slot m → ℕ) (hL : ∀ s, L s ≤ n) (hd : 2 ≤ d)
    (size : n + 3 * d = 3 * m) :
    IsMinor (bundle (pattern d n)) (bundle (host L n)) ↔ Packing n L := by
  classical
  constructor
  · intro h
    obtain ⟨B, hB⟩ := (isMinor_iff_exists_branchSetModel _ _).mp h
    choose top hm hu using fun i => branchTop (H := host L n) (hB.connected i)
    exact packing_of_model hd size hL ⟨B, hB, top, hm, fun {_ _} => hu _ _⟩
  · rintro ⟨S, f, lab⟩
    have size' := Fintype.card_congr f
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at size'
    let g : Fin d ≃ {i // ¬ S i} := Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl S, Fintype.card_fin, Fintype.card_fin]
      have eq : Fintype.card (Subtype S) = Fintype.card {x // S x} :=
        Fintype.card_congr (Equiv.refl _)
      omega)
    refine build_model hL (fun x => ((f x).1.val, (f x).2)) (fun a => (g a).val)
      (fun x y h => f.injective (Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (congrArg (@Prod.snd (Fin m) (Fin 3)) h))) (fun a b h => g.injective (Subtype.ext h)) ?_ lab
    exact fun x a h => (g a).property (h ▸ (f x).1.property)

/-! ### Exact covers, including repeated rows in the input -/

private abbrev Rows := List (List ℕ)

private def value (n : ℕ) (C : Rows) (r j : ℕ) :=
  if r < C.length then (C.getD r []).getD j 0 else n

private def labels (n : ℕ) (C : Rows) (s : Slot (C.length + 2)) := value n C s.1 s.2

section

variable {q : ℕ} {C : Rows} (hw : ExactCoverBy3Sets.WellFormed (q, C))

include hw in
private theorem triple (r : ℕ) (hr : r < C.length) :
    (∀ j : Fin 3, value (3 * q) C r j < 3 * q) ∧
    Function.Injective (fun j : Fin 3 => value (3 * q) C r j) ∧
    ∀ x, x ∈ C.getD r [] ↔ ∃ j : Fin 3, value (3 * q) C r j = x := by
  have h := hw C[r] (List.getElem_mem hr)
  obtain ⟨hl, hn, hb⟩ := h
  have lt (j : Fin 3) : j.val < C[r].length := by rw [hl]; exact j.isLt
  have he (j : Fin 3) : value (3 * q) C r j = C[r][j.val]'(lt j) := by
    simp [value, hr, lt j]
  refine ⟨fun j => (he j).symm ▸ hb _ (List.getElem_mem (lt j)), ?_, ?_⟩
  · intro i j e
    dsimp only at e
    rw [he, he] at e
    exact Fin.ext (congrArg (@Fin.val C[r].length) (hn.get_inj_iff.mp
      (show C[r].get ⟨i, lt i⟩ = C[r].get ⟨j, lt j⟩ from e)))
  · intro x
    rw [List.getD_eq_getElem _ _ hr]
    constructor
    · intro hx
      obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem hx
      exact ⟨⟨i, hl ▸ hi⟩, (he _).trans hi'⟩
    · rintro ⟨j, rfl⟩
      rw [he]
      exact List.getElem_mem _

include hw in
private theorem bounds (s : Slot (C.length + 2)) : labels (3 * q) C s ≤ 3 * q := by
  by_cases hr : s.1.val < C.length
  · exact ((triple hw _ hr).1 s.2).le
  · simp [labels, value, hr]

-- Pick only one index per list value. Uniqueness in the source language counts
-- lists, not occurrences of a list.
include hw in
private theorem toPacking (h : ExactCoverBy3SetsFeasible (q, C)) :
    q ≤ C.length ∧ Packing (3 * q) (labels (3 * q) C) := by
  classical
  obtain ⟨sub, hsub, cover⟩ := h
  let S (i : Fin (C.length + 2)) := i.val < C.length ∧ C.getD i.val [] ∈ sub ∧
    C.idxOf (C.getD i.val []) = i.val
  let read (p : Subtype S × Fin 3) : Fin (3 * q) :=
    ⟨value (3 * q) C p.1.val p.2, (triple hw _ p.1.property.1).1 _⟩
  have bij : Function.Bijective read := by
    constructor
    · rintro ⟨i, j⟩ ⟨r, k⟩ he
      have v : value (3 * q) C i.val j = value (3 * q) C r.val k := congrArg Fin.val he
      have hi := triple hw _ i.property.1
      have hr := triple hw _ r.property.1
      have eq := (cover _ (hi.1 j)).unique
        ⟨i.property.2.1, (hi.2.2 _).mpr ⟨j, rfl⟩⟩ ⟨r.property.2.1, (hr.2.2 _).mpr ⟨k, v.symm⟩⟩
      have ir : i = r := Subtype.ext (Fin.ext (i.property.2.2.symm.trans
        ((congrArg C.idxOf eq).trans r.property.2.2)))
      subst r
      exact Prod.ext rfl (hi.2.1 v)
    · intro x
      obtain ⟨s, ⟨hs, hx⟩, _⟩ := cover x x.isLt
      have hc := hsub.subset hs
      have hi : C.idxOf s < C.length := List.idxOf_lt_length_iff.mpr hc
      have he : C.getD (C.idxOf s) [] = s := by simp [hi, List.getElem_idxOf]
      let i : Subtype S := ⟨⟨C.idxOf s, by omega⟩, hi, he.symm ▸ hs, congrArg C.idxOf he⟩
      obtain ⟨j, hj⟩ := (triple hw _ hi).2.2 x |>.mp (by rwa [he])
      exact ⟨(i, j), Fin.ext hj⟩
  have cnt := Fintype.card_congr (Equiv.ofBijective read bij)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at cnt
  let idx (i : Subtype S) : Fin C.length := ⟨i.val, i.property.1⟩
  have le := Fintype.card_le_of_injective idx (fun _ _ e => Subtype.ext (Fin.ext
    (congrArg (@Fin.val C.length) e)))
  rw [Fintype.card_fin] at le
  let e := Equiv.ofBijective read bij
  exact ⟨by omega, S, e.symm, fun x => congrArg Fin.val (e.apply_symm_apply x)⟩

include hw in
private theorem ofPacking (h : Packing (3 * q) (labels (3 * q) C)) :
    ExactCoverBy3SetsFeasible (q, C) := by
  classical
  obtain ⟨S, f, hf⟩ := h
  let entry (r : Subtype S) := C.getD r.val.val []
  have lab (r : Subtype S) (j : Fin 3) : value (3 * q) C r.val j = (f.symm (r, j)).val := by
    simpa only [f.apply_symm_apply, labels] using hf (f.symm (r, j))
  have valid (r : Subtype S) : r.val.val < C.length := by
    by_contra hn
    have he := lab r 0
    simp only [value, hn, ite_false] at he
    exact (f.symm (r, 0)).isLt.ne he.symm
  let sub := C.filter fun s => decide (s ∈ Set.range entry)
  refine ⟨sub, List.filter_sublist, fun x hx => ?_⟩
  let u : Fin (3 * q) := ⟨x, hx⟩
  refine ⟨entry (f u).1, ⟨?_, ?_⟩, ?_⟩
  · apply List.mem_filter.mpr
    exact ⟨by simp [entry, valid, List.getElem_mem], decide_eq_true ⟨_, rfl⟩⟩
  · apply ((triple hw _ (valid _)).2.2 x).mpr
    exact ⟨(f u).2, hf u⟩
  · rintro s ⟨hs, hx'⟩
    obtain ⟨r, rfl⟩ := of_decide_eq_true (List.mem_filter.mp hs).2
    obtain ⟨j, hj⟩ := ((triple hw _ (valid r)).2.2 x).mp hx'
    have eq : f.symm (r, j) = u := Fin.ext ((lab r j).symm.trans hj)
    rw [← eq, f.apply_symm_apply]

end

/-! ### Numbering a parent tree as a simple edge list -/

private def edges (k : ℕ) (p : ℕ → ℕ) := (List.range k).map fun j => (j + 1, p j)

private structure Numbering (T : ParentTree.{0}) (k : ℕ) (p : ℕ → ℕ) where
  code : T.Node ≃ Fin (k + 1)
  root : code T.root = 0
  par : ∀ v, v ≠ T.root → (code (T.parent v)).val = p ((code v).val - 1)

namespace Numbering

variable {T : ParentTree.{0}} {k : ℕ} {p : ℕ → ℕ} (N : Numbering T k p)

private theorem mem (i j : ℕ) : (i, j) ∈ edges k p ↔
    ∃ v, v ≠ T.root ∧ (N.code v).val = i ∧ (N.code (T.parent v)).val = j := by
  simp only [edges, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩
    obtain ⟨v, hv⟩ := N.code.surjective ⟨a + 1, by omega⟩
    have hn : v ≠ T.root := by rintro rfl; simp [N.root, Fin.ext_iff] at hv
    exact ⟨v, hn, by rw [hv], by rw [N.par v hn, hv]; simp⟩
  · rintro ⟨v, hn, rfl, rfl⟩
    have he : (N.code v).val ≠ 0 := fun h => hn (N.code.injective
      ((Fin.ext h).trans N.root.symm))
    exact ⟨(N.code v).val - 1, by omega, by omega, (N.par _ hn).symm⟩

include N in
private theorem valid : (edges k p).Nodup ∧ ∀ e ∈ edges k p,
    e.1 < k + 1 ∧ e.2 < k + 1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ edges k p := by
  constructor
  · exact List.nodup_range.map fun _ _ e => Nat.succ.inj (congrArg Prod.fst e)
  · rintro ⟨i, j⟩ he
    obtain ⟨v, hn, rfl, rfl⟩ := (N.mem i j).mp he
    refine ⟨(N.code v).isLt, (N.code _).isLt, ?_, ?_⟩
    · exact fun h => (T.down v hn).ne (congrArg T.depth (N.code.injective (Fin.ext h)).symm)
    · intro hr
      obtain ⟨u, hu, e, f⟩ := (N.mem _ _).mp hr
      have h := T.down u hu
      rw [N.code.injective (Fin.ext f), N.code.injective (Fin.ext e)] at h
      exact (T.down v hn).not_ge h.le

private def iso : T.graph ≃g Cslib.Complexity.Karp.edgeGraph (k + 1) (edges k p) where
  toEquiv := N.code
  map_rel_iff' := by
    intro x y
    have h (a b : T.Node) (hne : a ≠ b) :
        ((N.code a).val, (N.code b).val) ∈ edges k p ↔ T.parent a = b := by
      rw [N.mem]
      simp only [← Fin.ext_iff, N.code.injective.eq_iff]
      constructor
      · rintro ⟨_, _, rfl, e⟩; exact e
      · exact fun e => ⟨a, fun he => hne (by rw [← e, he, T.fixed]), rfl, e⟩
    change (N.code x ≠ N.code y ∧ (_ ∨ _)) ↔ (x ≠ y ∧ (_ ∨ _))
    rw [N.code.injective.ne_iff]
    exact and_congr_right fun hn => or_congr (h x y hn) (h y x hn.symm)

end Numbering

-- A block starts with the tag root and the second center, followed by its n+1 leaves.
private def number {α β : Type} {a b : ℕ} (A : α ≃ Fin a) (B : β ≃ Fin b) (n : ℕ) :
    Option (α ⊕ β × Tag n) ≃ Fin (a + b * (n + 3) + 1) :=
  let t := (Equiv.optionCongr (finSuccEquiv (n + 1)).symm).trans (finSuccEquiv (n + 2)).symm
  let u := (Equiv.prodCongr B t).trans finProdFinEquiv
  (Equiv.optionCongr ((Equiv.sumCongr A u).trans finSumFinEquiv)).trans (finSuccEquiv _).symm

private def block (a n : ℕ) (base label : ℕ → ℕ) (k : ℕ) : ℕ :=
  let r := (k - a) / (n + 3)
  let t := (k - a) % (n + 3)
  if t = 0 then base r else
    a + (n + 3) * r + (if t < label r + 2 then 1 else 2)

private theorem block_eq (a n : ℕ) (base label : ℕ → ℕ) (r t : ℕ) (ht : t < n + 3) :
    block a n base label (a + (t + (n + 3) * r)) =
      if t = 0 then base r else a + (n + 3) * r + (if t < label r + 2 then 1 else 2) := by
  simp [block, Nat.add_mul_div_left _ _ (show 0 < n + 3 by omega), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]

private def hostPar (m n : ℕ) (C : Rows) (k : ℕ) : ℕ :=
  if k < m then 0 else block m n (fun s => s / 3 + 1) (fun s => value n C (s / 3) (s % 3)) k

private def patPar (d n k : ℕ) : ℕ :=
  if k < d * 4 then (if k % 4 = 0 then 0 else k) else block (d * 4) n (fun _ => 0) id k

private def hostNum (C : Rows) (n : ℕ) : Numbering (host (labels n C) n)
    (C.length + 2 + (C.length + 2) * 3 * (n + 3)) (hostPar (C.length + 2) n C) where
  code := number (Equiv.refl _) finProdFinEquiv n
  root := rfl
  par := by
    let m := C.length + 2
    let N : Host m n ≃ _ := number (Equiv.refl _) finProdFinEquiv n
    rintro (_ | (r | ⟨⟨r, j⟩, t⟩)) hn
    · exact (hn rfl).elim
    · change 0 = hostPar m n C (r.val + 1 - 1)
      simp [hostPar, r.isLt, m]
    · let s := j.val + 3 * r.val
      have div : s / 3 = r.val := by
        simp [s, Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.div_eq_of_lt j.isLt]
      have mod : s % 3 = j.val := by simp [s, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      have H (k : ℕ) (hk : k < n + 3) :
          hostPar m n C (m + (k + (n + 3) * s) + 1 - 1) =
            if k = 0 then r.val + 1 else m + (n + 3) * s +
              (if k < value n C r j + 2 then 1 else 2) := by
        simp [hostPar, block_eq _ _ _ _ _ _ hk, div, mod]
      rcases t with _ | _ | i
      · exact (H 0 (by omega)).symm
      · change m + (0 + (n + 3) * s) + 1 = hostPar m n C (m + (1 + (n + 3) * s) + 1 - 1)
        rw [H 1 (by omega)]
        simp
      · change (N (tag (r, j) (if i.val < value n C r j then none else mid))).val =
          hostPar m n C (m + (i.val + 2 + (n + 3) * s) + 1 - 1)
        rw [H _ (by omega)]
        have hi : i.val + 2 ≠ 0 := by omega
        simp only [hi, ite_false, Nat.add_lt_add_iff_right]
        split
        · change m + (0 + (n + 3) * s) + 1 = _
          omega
        · change m + (1 + (n + 3) * s) + 1 = _
          omega

private def patNum (d n : ℕ) : Numbering (pattern d n)
    (d * 4 + n * (n + 3)) (patPar d n) where
  code := number finProdFinEquiv (Equiv.refl _) n
  root := rfl
  par := by
    let N : Pattern d n ≃ _ := number finProdFinEquiv (Equiv.refl _) n
    rintro (_ | (⟨a, j⟩ | ⟨x, t⟩)) hn
    · exact (hn rfl).elim
    · change (N (if j = 0 then none else path a (j - 1))).val =
        patPar d n (j.val + 4 * a.val + 1 - 1)
      have ha : j.val + 4 * a.val < d * 4 := by omega
      simp only [patPar, Nat.add_sub_cancel, ha, ite_true, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt j.isLt, Fin.val_eq_zero_iff]
      split_ifs with h
      · rfl
      · change (j - 1).val + 4 * a.val + 1 = _
        omega
    · let a := d * 4
      have H (k : ℕ) (hk : k < n + 3) : patPar d n (a + (k + (n + 3) * x.val) + 1 - 1) =
          if k = 0 then 0 else a + (n + 3) * x.val + (if k < x.val + 2 then 1 else 2) := by
        simp [patPar, a, block_eq _ _ _ _ _ _ hk]
      rcases t with _ | _ | i
      · exact (H 0 (by omega)).symm
      · change a + (0 + (n + 3) * x.val) + 1 = patPar d n (a + (1 + (n + 3) * x.val) + 1 - 1)
        rw [H 1 (by omega)]
        simp
      · change (N (elem x (if i.val < x.val then none else mid))).val =
          patPar d n (a + (i.val + 2 + (n + 3) * x.val) + 1 - 1)
        rw [H _ (by omega)]
        have hi : i.val + 2 ≠ 0 := by omega
        simp only [hi, ite_false, Nat.add_lt_add_iff_right]
        split
        · change a + (0 + (n + 3) * x.val) + 1 = _
          omega
        · change a + (1 + (n + 3) * x.val) + 1 = _
          omega

/-! ### Reduction on decoded inputs -/

private def trees (n d : ℕ) (C : Rows) : GraphMinorTestingInstance :=
  let m := C.length + 2
  let a := m + m * 3 * (n + 3)
  let b := d * 4 + n * (n + 3)
  (a + 1, edges a (hostPar m n C), b + 1, edges b (patPar d n))

private theorem trees_iff {q : ℕ} {C : Rows} (hw : ExactCoverBy3Sets.WellFormed (q, C))
    (hle : q ≤ C.length) :
    let I := trees (3 * q) (C.length + 2 - q) C
    WellFormed I ∧ GraphMinorTestingFeasible I ↔ ExactCoverBy3SetsFeasible (q, C) := by
  let n := 3 * q
  let d := C.length + 2 - q
  let I := trees n d C
  let H := host (labels n C) n
  let P := pattern d n
  let h : H.graph ≃g (hostGraph I).G := (hostNum C n).iso
  let p : P.graph ≃g (patternGraph I).G := (patNum d n).iso
  have wf : WellFormed I := ⟨⟨(hostNum C n).valid, (patNum d n).valid⟩,
    h.isTree_iff.mp H.isTree, p.isTree_iff.mp P.isTree⟩
  have core : IsMinor (bundle P) (bundle H) ↔ Packing n (labels n C) :=
    minor_iff_packing _ (bounds hw) (by omega) (by omega)
  constructor
  · rintro ⟨_, hm⟩
    apply ofPacking hw
    exact core.mp ((IsMinor.of_iso (H := bundle P) (G := patternGraph I) p).trans
      (IsMinor.trans hm (IsMinor.of_iso (H := hostGraph I) (G := bundle H) h.symm)))
  · intro hf
    have hm := core.mpr (toPacking hw hf).2
    exact ⟨wf, (IsMinor.of_iso (H := patternGraph I) (G := bundle P) p.symm).trans
      (hm.trans (IsMinor.of_iso (G := hostGraph I) h))⟩

private def okRow (n : ℕ) (s : List ℕ) : Bool :=
  let a := s.getD 0 0
  let b := s.getD 1 0
  let c := s.getD 2 0
  decide (s.length = 3) && !decide (a = b) && !decide (a = c) && !decide (b = c) &&
    decide (a < n) && decide (b < n) && decide (c < n)

private theorem okRow_iff (n : ℕ) (s : List ℕ) :
    okRow n s ↔ s.length = 3 ∧ s.Nodup ∧ ∀ x ∈ s, x < n := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨z, zs⟩⟩⟩⟩ <;> simp [okRow, List.getD]
  tauto

private def valid (I : ExactCoverBy3SetsInstance) : Bool :=
  !decide (I.2.length < I.1) && I.2.all (okRow (3 * I.1))

private def bad : GraphMinorTestingInstance := (0, [(0, 0)], 0, [])

-- Cap the binary parameter even before the test: the edge enumerations have
-- polynomial size on the entire domain of the construction.
private def reduction (I : ExactCoverBy3SetsInstance) : GraphMinorTestingInstance :=
  let q := if I.2.length < I.1 then 0 else I.1
  if valid I then trees (3 * q) (I.2.length + 2 - q) I.2 else bad

private theorem correct (I : ExactCoverBy3SetsInstance) :
    WellFormed (reduction I) ∧ GraphMinorTestingFeasible (reduction I) ↔
    ExactCoverBy3Sets.WellFormed I ∧ ExactCoverBy3SetsFeasible I := by
  obtain ⟨q, C⟩ := I
  have hv : valid (q, C) ↔ q ≤ C.length ∧ ExactCoverBy3Sets.WellFormed (q, C) := by
    simp [valid, List.all_eq_true, okRow_iff, ExactCoverBy3Sets.WellFormed]
  by_cases h : valid (q, C) = true
  · obtain ⟨hle, hw⟩ := hv.mp h
    simpa only [reduction, h, ite_true, not_lt.mpr hle, ite_false, hw, true_and] using
      trees_iff hw hle
  · have hn : ¬(ExactCoverBy3Sets.WellFormed (q, C) ∧ ExactCoverBy3SetsFeasible (q, C)) :=
      fun ⟨hw, hf⟩ => h (hv.mpr ⟨(toPacking hw hf).1, hw⟩)
    simp [hn, reduction, h, bad, WellFormed, GraphMinorTesting.WellFormed]

/-! ### Polynomial time on canonical encodings -/

open Computability FrameLoop StreamScan

section

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
  {a b c e : α → ℕ}

-- Both default values used for indexing (zero and the empty list) encode as no bits.
private theorem getRaw (z : β) (hz : bitEncode z = []) :
    PolyRaw fun p : List β × ℕ => p.1.getD p.2 z := by
  refine ⟨_, polyFrameAt polyAfterFrame polyFirstFrame, ?_⟩
  rintro ⟨l, j⟩
  rw [PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit, PolyRaw.encode_list,
    PolyRaw.encode_nat]
  simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
  by_cases h : j < l.length <;> simp [h, hz]

private theorem modRaw (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw fun x => a x % b x :=
  (ha.pair hb).comp BinaryNatArith.natMod_raw

private theorem ifLt (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c) (he : PolyRaw e) :
    PolyRaw fun x => if a x < b x then c x else e x :=
  (PolyRaw.ite ((ha.pair hb).comp PolyRaw.natLt) hc he).congr fun x => by simp

private theorem ifZero (ha : PolyRaw a) (hc : PolyRaw c) (he : PolyRaw e) :
    PolyRaw fun x => if a x = 0 then c x else e x :=
  (PolyRaw.ite ((ha.pair (.const 0)).comp PolyRaw.natEq) hc he).congr fun x => by simp

private theorem rawValue {C : α → Rows} {r j : α → ℕ} (hn : PolyRaw a) (hC : PolyRaw C)
    (hr : PolyRaw r) (hj : PolyRaw j) : PolyRaw fun x => value (a x) (C x) (r x) (j x) :=
  ifLt hr (hC.comp .length)
    ((((hC.pair hr).comp (getRaw [] rfl)).pair hj).comp (getRaw 0 rfl)) hn

private theorem rawBlock {base label : α → ℕ → ℕ} (ha : PolyRaw a) (hn : PolyRaw b)
    (hk : PolyRaw c) (hb : ∀ {s : α → ℕ}, PolyRaw s → PolyRaw fun x => base x (s x))
    (hl : ∀ {s : α → ℕ}, PolyRaw s → PolyRaw fun x => label x (s x)) :
    PolyRaw fun x => block (a x) (b x) (base x) (label x) (c x) := by
  have w := hn.natAdd (.const 3)
  have r := (hk.natSub ha).natDiv w
  have t := modRaw (hk.natSub ha) w
  exact ifZero t (hb r) ((ha.natAdd (w.natMul r)).natAdd
    (ifLt t ((hl r).natAdd (.const 2)) (.const 1) (.const 2)))

private theorem rawHost {C : α → Rows} (hm : PolyRaw a) (hn : PolyRaw b) (hC : PolyRaw C)
    (hk : PolyRaw c) : PolyRaw fun x => hostPar (a x) (b x) (C x) (c x) := by
  unfold hostPar
  refine ifLt hk hm (.const 0) (rawBlock hm hn hk ?_ ?_)
  · exact fun hs => (hs.natDiv (.const 3)).natAdd (.const 1)
  · exact fun hs => rawValue hn hC (hs.natDiv (.const 3)) (modRaw hs (.const 3))

private theorem rawPat (hd : PolyRaw a) (hn : PolyRaw b) (hk : PolyRaw c) :
    PolyRaw fun x => patPar (a x) (b x) (c x) := by
  unfold patPar
  have w := hd.natMul (.const 4)
  exact ifLt hk w (ifZero (modRaw hk (.const 4)) (.const 0) hk)
    (rawBlock w hn hk (fun _ => .const 0) (fun hs => hs))

private theorem rawRow {s : α → List ℕ} (hn : PolyRaw a) (hs : PolyRaw s) :
    PolyRaw fun x => okRow (a x) (s x) := by
  have get (i : ℕ) := (hs.pair (.const i)).comp (getRaw 0 rfl)
  have ne {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun x => !decide (f x = g x) :=
    PolyRaw.boolOp (fun x _ => !x) ((hf.pair hg).comp .natEq) (.const false)
  have len := ((hs.comp .length).pair (.const 3)).comp PolyRaw.natEq
  have lt (i : ℕ) := ((get i).pair hn).comp PolyRaw.natLt
  unfold okRow
  exact .boolOp Bool.and (.boolOp Bool.and (.boolOp Bool.and (.boolOp Bool.and
    (.boolOp Bool.and (.boolOp Bool.and len (ne (get 0) (get 1))) (ne (get 0) (get 2)))
    (ne (get 1) (get 2))) (lt 0)) (lt 1)) (lt 2)

end

private abbrev Input := ExactCoverBy3SetsInstance

private theorem rawValid : PolyRaw valid := by
  have al : PolyRaw fun i : Input => i.2.all (okRow (3 * i.1)) := by
    let failures (i : Input) := i.2.flatMap fun s => if okRow (3 * i.1) s then [] else [true]
    have hf : PolyRaw failures := PolyRaw.listFlatMap (h := fun i : Input => i.2)
      (f := fun i s => if okRow (3 * i.1) s then [] else [true]) .snd
      (.ite (rawRow (.natMul (.const 3) (.comp .fst .fst)) .snd) .nil (.const [true]))
    refine (((hf.comp .length).pair (.const 0)).comp PolyRaw.natEq).congr fun i => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.length_eq_zero_iff, failures, List.flatMap_eq_nil_iff,
      List.all_eq_true]
    simp
  exact .boolOp Bool.and (.boolOp (fun x _ => !x)
    (.comp (.pair (.comp .snd .length) .fst) .natLt) (.const false)) al

private theorem rawReduction : PolyRaw reduction := by
  let q (I : Input) := if I.2.length < I.1 then 0 else I.1
  let m (I : Input) := I.2.length + 2
  let n (I : Input) := 3 * q I
  let d (I : Input) := m I - q I
  let a (I : Input) := m I + m I * 3 * (n I + 3)
  let b (I : Input) := d I * 4 + n I * (n I + 3)
  have len : PolyRaw fun I : Input => I.2.length := .comp .snd .length
  have hq : PolyRaw q := ifLt len .fst (.const 0) .fst
  have hm : PolyRaw m := len.natAdd (.const 2)
  have hn : PolyRaw n := .natMul (.const 3) hq
  have hd : PolyRaw d := hm.natSub hq
  have ha : PolyRaw a := hm.natAdd ((hm.natMul (.const 3)).natMul (hn.natAdd (.const 3)))
  have hb : PolyRaw b := (hd.natMul (.const 4)).natAdd (hn.natMul (hn.natAdd (.const 3)))
  have cap (I : Input) : m I ≤ (bitEncode I).length + 2 ∧
      d I ≤ (bitEncode I).length + 2 ∧ n I ≤ 3 * (bitEncode I).length := by
    have hl : I.2.length ≤ (bitEncode I).length :=
      decoded_snd_list_length_le (bitDecode_bitEncode (I.1, I.2))
    simp only [m, d, n, q]
    split <;> omega
  have ra : PolyRaw fun I => List.range (a I) := by
    refine ha.range (let x := Polynomial.X; (x + 2) + (x + 2) * 3 * (3 * x + 3)) ?_
    intro I
    obtain ⟨hm', _, hn'⟩ := cap I
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, a]
    exact Nat.add_le_add hm' (Nat.mul_le_mul (Nat.mul_le_mul_right _ hm')
      (Nat.add_le_add_right hn' _))
  have rb : PolyRaw fun I => List.range (b I) := by
    refine hb.range (let x := Polynomial.X; (x + 2) * 4 + 3 * x * (3 * x + 3)) ?_
    intro I
    obtain ⟨_, hd', hn'⟩ := cap I
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, b]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hd')
      (Nat.mul_le_mul hn' (Nat.add_le_add_right hn' _))
  have he : PolyRaw fun I : Input => edges (a I) (hostPar (m I) (n I) I.2) :=
    PolyRaw.listMap (f := fun I j => (j + 1, hostPar (m I) (n I) I.2 j)) ra
      (.pair (.comp .snd .succ) (rawHost (.comp .fst hm) (.comp .fst hn) (.comp .fst .snd) .snd))
  have hp : PolyRaw fun I : Input => edges (b I) (patPar (d I) (n I)) :=
    PolyRaw.listMap (f := fun I j => (j + 1, patPar (d I) (n I) j)) rb
      (.pair (.comp .snd .succ) (rawPat (.comp .fst hd) (.comp .fst hn) .snd))
  exact .ite rawValid ((ha.comp .succ).pair (he.pair ((hb.comp .succ).pair hp))) (.const bad)

/-- **SAT reduces to TREE MINOR CONTAINMENT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Matoušek and Thomas (1992); Gima, Kumabe, Kurita, Okada and
Otachi (2024), Section 1; Johnson (1987), Section 1. -/
public theorem satDec_polyManyOneRed_treeMinorContainment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec treeMinorContainmentDec := by
  apply Cslib.Complexity.PolyManyOneRed.trans
    ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets
  refine ⟨fun x => bitEncode ((bitDecode (α := Input) x).elim bad reduction),
    ComplexityTheory.IsPolyTime.comp (PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat
        (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
      rawReduction bad) MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, ?_⟩
  intro x
  cases hx : bitDecode (α := Input) x with
  | none =>
    simp [exactCoverBy3SetsDec, treeMinorContainmentDec, hx, bitDecode_bitEncode, bad,
      WellFormed, GraphMinorTesting.WellFormed]
  | some I =>
    simp only [exactCoverBy3SetsDec, treeMinorContainmentDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (correct I).symm

end MetaMathlibExt.Complexity.NPComplete.TreeMinorContainment
