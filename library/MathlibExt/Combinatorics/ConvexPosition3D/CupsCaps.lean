/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Cups versus caps as paths of consecutive turns

The binomial bound only uses the turns of consecutive triples. Red paths are read forward and
blue paths backward, so a common endpoint permits one of the two paths to be extended.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

/-- **Path with prescribed turns.** For a vertex set $S$ and relations $D$ on pairs and $T$ on
triples, a path with $n$ turns ending in $x,y$ is a sequence of $n+2$ vertices of $S$ ending in
$x,y$. Every successive pair satisfies $D$, and every successive triple satisfies $T$. -/
public inductive TurnPath {A : Type*} (S : Set A) (D : A → A → Prop) (T : A → A → A → Prop) :
    ℕ → A → A → Prop where
  | pair {x y} (hx : x ∈ S) (hy : y ∈ S) (hxy : D x y) : TurnPath S D T 0 x y
  | extend {n x y z} (path : TurnPath S D T n x y) (hz : z ∈ S) (hyz : D y z)
      (ht : T x y z) : TurnPath S D T (n + 1) y z

private theorem TurnPath.mono {A : Type*} {S U : Set A} {D : A → A → Prop} {T : A → A → A → Prop}
    {n : ℕ} {x y : A} (h : TurnPath S D T n x y) (hs : S ⊆ U) : TurnPath U D T n x y := by
  induction h with
  | pair hx hy hxy => exact .pair (hs hx) (hs hy) hxy
  | extend _ hz hyz ht ih => exact ih.extend (hs hz) hyz ht

private theorem TurnPath.ends {A : Type*} {S : Set A} {D : A → A → Prop} {T : A → A → A → Prop}
    {n : ℕ} {x y : A} (h : TurnPath S D T n x y) : x ∈ S ∧ y ∈ S ∧ D x y := by
  induction h with
  | pair hx hy hxy => exact ⟨hx, hy, hxy⟩
  | extend _ hz hyz _ ih => exact ⟨ih.2.1, hz, hyz⟩

private theorem no_pair_card_le_one {A : Type*} [LinearOrder A] {S : Finset A}
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → False) : S.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact le_antisymm (le_of_not_gt (h y hy x hx)) (le_of_not_gt (h x hx y hy))

private theorem card_le_choose_of_no_paths {A : Type*} [LinearOrder A] (T : A → A → A → Prop)
    (a b : ℕ) (S : Finset A) (hr : ∀ x y, ¬ TurnPath (S : Set A) (· < ·) T a x y)
    (hb : ∀ x y, ¬ TurnPath (S : Set A) (· > ·) (fun u v w ↦ ¬ T w v u) b x y) :
    S.card ≤ (a + b).choose a := by
  classical
  induction a generalizing b S with
  | zero =>
    simpa using no_pair_card_le_one (S := S) (fun x hx y hy hxy ↦ hr x y (.pair hx hy hxy))
  | succ a iha =>
    induction b generalizing S with
    | zero =>
      simpa using no_pair_card_le_one (S := S) (fun x hx y hy hxy ↦ hb y x (.pair hy hx hxy))
    | succ b ihb =>
      let U := S.filter fun y ↦ ∃ x, TurnPath (S : Set A) (· < ·) T a x y
      have hUS : U ⊆ S := Finset.filter_subset _ _
      have hDS := Finset.sdiff_subset (s := S) (t := U)
      have hleft := iha (b + 1) (S \ U) (fun x y h ↦ by
        have hy := Finset.mem_sdiff.mp h.ends.2.1
        exact hy.2 (Finset.mem_filter.mpr ⟨hy.1, x, h.mono hDS⟩))
        (fun x y h ↦ hb x y (h.mono hDS))
      have hright := ihb U (fun x y h ↦ hr x y (h.mono hUS)) (fun v y h ↦ by
        obtain ⟨x, hxy⟩ := (Finset.mem_filter.mp h.ends.2.1).2
        by_cases ht : T x y v
        · exact hr y v (hxy.extend (hUS h.ends.1) h.ends.2.2 ht)
        · exact hb y x ((h.mono hUS).extend hxy.ends.1 hxy.ends.2.2 ht))
      rw [← Finset.card_sdiff_add_card_eq_card hUS, Nat.succ_add, Nat.choose_succ_succ]
      rw [Nat.succ_add a b] at hright
      exact Nat.add_le_add hleft hright

/-- **Binomial cups-versus-caps bound for consecutive turns.** Color each increasing triple
of a finite linearly ordered set red or blue. More than $\binom{a+b}{a}$ vertices force an
increasing path on $a+2$ vertices with all consecutive triples red or an increasing path on
$b+2$ vertices with all consecutive triples blue. The blue path is enumerated in reverse. -/
public theorem exists_monochromatic_turn_path {A : Type*} [LinearOrder A] (T : A → A → A → Prop)
    (a b : ℕ) (S : Finset A) (hsize : (a + b).choose a < S.card) :
    (∃ x y, TurnPath (S : Set A) (· < ·) T a x y) ∨
      ∃ x y, TurnPath (S : Set A) (· > ·) (fun u v w ↦ ¬ T w v u) b x y := by
  by_contra! h
  exact hsize.not_ge (card_le_choose_of_no_paths T a b S h.1 h.2)

end MathlibExt.Combinatorics.ConvexPosition3D
