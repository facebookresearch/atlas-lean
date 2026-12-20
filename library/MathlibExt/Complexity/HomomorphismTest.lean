/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-!
# The plurality correction for finite abelian groups

The test rejects a pair when additivity fails. To recover the value at a fixed input, each
uniform translate votes by its difference. This uses the additive notation for the collision
and three-translate arguments in Blum, Luby and Rubinfeld, *Self-testing/correcting with
applications to numerical problems*, JCSS 47 (1993), §4.2, Lemmas 9–10.
-/

@[expose] public section

namespace MathlibExt.Complexity.HomomorphismTest

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [DecidableEq H]

/-- For a map $f : G \to H$ from a finite abelian group to an abelian group, the independent uniform
pairs on which the addition equation fails: $\{(x,y) \mid f(x+y) \ne f(x)+f(y)\}$. -/
def rejects (f : G → H) : Finset (G × G) :=
  Finset.univ.filter fun p => f (p.1 + p.2) ≠ f p.1 + f p.2

/-- For a map $f : G \to H$ from a finite abelian group, the rejection probability of the
homomorphism test on two independent inputs:
$\lvert \mathrm{rejects}(f) \rvert / \lvert G \rvert^2$. -/
def rejectionRate (f : G → H) : ℚ := ((rejects f).card : ℚ) / Fintype.card (G × G)

/-- For a map $f : G \to H$, the vote from translate `y` for the corrected value at `x`:
$f(x+y) - f(y)$. -/
def vote (f : G → H) (x y : G) : H := f (x + y) - f y

/-- For a map $f : G \to H$, an input $x \in G$ and a value $v \in H$, the inputs casting the
vote $v$ at $x$: $\{y \mid \mathrm{vote} = v\}$. -/
def voters (f : G → H) (x : G) (v : H) : Finset G := Finset.univ.filter fun y => vote f x y = v

/-- For maps $f, g : G \to H$, `g` is a plurality choice for `f`: for every `x` and `v`,
$\lvert \mathrm{voters}(f, x, v) \rvert \le \lvert \mathrm{voters}(f, x, g(x)) \rvert$.
Any most frequent value is allowed; no order or tie breaker on the codomain is required. -/
def IsPlurality (f : G → H) (g : G → H) : Prop :=
  ∀ x v, (voters f x v).card ≤ (voters f x (g x)).card

/-- A plurality selection always exists for a finite codomain, even in the presence of ties. -/
theorem exists_plurality [Finite H] (f : G → H) : ∃ g, IsPlurality f g := by
  classical
  let _ := Fintype.ofFinite H
  have h (x : G) : ∃ w, ∀ v, (voters f x v).card ≤ (voters f x w).card := by
    obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ (fun v => (voters f x v).card)
      Finset.univ_nonempty
    exact ⟨w, fun v => hw v (Finset.mem_univ _)⟩
  exact ⟨fun x => (h x).choose, fun x => (h x).choose_spec⟩

/-- Fraction of inputs on which two functions $f, g : G \to H$ disagree:
$\lvert \{x \mid f(x) \ne g(x)\} \rvert / \lvert G \rvert$. -/
def distance (f g : G → H) : ℚ :=
  ((Finset.univ.filter fun x => f x ≠ g x).card : ℚ) / Fintype.card G

private def disagreementCount (f : G → H) (φ : G →+ H) : ℕ :=
  (Finset.univ.filter fun x => f x ≠ φ x).card

private theorem attainable (f : G → H) : ∃ c : ℕ, ∃ φ : G →+ H, disagreementCount f φ = c :=
  ⟨_, 0, rfl⟩

/-- For a map $f : G \to H$, the relative distance to the closest additive homomorphism: the
minimum of
$\lvert \{x \mid f(x) \ne \varphi(x)\} \rvert / \lvert G \rvert$ over additive homomorphisms
$\varphi : G \to H$. -/
noncomputable def distanceToHom (f : G → H) : ℚ := by
  classical
  exact (Nat.find (show ∃ c : ℕ, ∃ φ : G →+ H,
    (Finset.univ.filter fun x => f x ≠ φ x).card = c from ⟨_, 0, rfl⟩) : ℚ) / Fintype.card G

/-- The distance infimum is attained by a genuine additive homomorphism, not an arbitrary
candidate correction. -/
theorem exists_closest (f : G → H) : ∃ φ : G →+ H, distance f φ = distanceToHom f := by
  classical
  obtain ⟨φ, hφ⟩ := Nat.find_spec (attainable f)
  exact ⟨φ, congrArg (fun m : ℕ => (m : ℚ) / Fintype.card G) hφ⟩

/-- Any additive homomorphism `φ` bounds the optimal distance from above. -/
theorem distanceToHom_le (f : G → H) (φ : G →+ H) : distanceToHom f ≤ distance f φ := by
  classical
  have h := Nat.find_min' (attainable f) (show ∃ ψ, disagreementCount f ψ = disagreementCount f φ
    from ⟨φ, rfl⟩)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast h

/-- An actual homomorphism passes every pair test and receives unanimity at every input. -/
theorem votes_of_hom (φ : G →+ H) (x : G) :
    rejects (⇑φ) = ∅ ∧ voters (⇑φ) x (φ x) = Finset.univ := by
  simp [rejects, voters, vote, map_add]

private theorem disagreeing_votes_bound (f : G → H) (x : G) :
    (Finset.univ.filter fun p : G × G => vote f x p.1 ≠ vote f x p.2).card ≤
      2 * (rejects f).card := by
  classical
  let L (p : G × G) : G × G := (x + p.1, p.2)
  let R (p : G × G) : G × G := (p.1, x + p.2)
  let bad (v : G × G → G × G) := Finset.univ.filter fun p => v p ∈ rejects f
  have small (v : G × G → G × G) (hv : Function.Injective v) :
      (bad v).card ≤ (rejects f).card :=
    Finset.card_le_card_of_injOn v (fun _ hp => (Finset.mem_filter.mp hp).2) hv.injOn
  have lh : Function.Injective L := by
    rintro ⟨a, b⟩ ⟨c, d⟩ he
    have h := Prod.mk.inj (show (x + a, b) = (x + c, d) from he)
    exact Prod.ext (add_left_cancel h.1) h.2
  have rh : Function.Injective R := by
    rintro ⟨a, b⟩ ⟨c, d⟩ he
    have h := Prod.mk.inj (show (a, x + b) = (c, x + d) from he)
    exact Prod.ext h.1 (add_left_cancel h.2)
  have cover : (Finset.univ.filter fun p : G × G => vote f x p.1 ≠ vote f x p.2) ⊆
      bad L ∪ bad R := by
    rintro ⟨y, z⟩ hp
    rw [Finset.mem_union]
    by_contra! hh
    have l : f (x + y + z) = f (x + y) + f z := by simpa [bad, L, rejects] using hh.1
    have r : f (y + (x + z)) = f y + f (x + z) := by simpa [bad, R, rejects] using hh.2
    have eq : f (x + y) + f z = f y + f (x + z) := by
      rw [← l, ← r, add_comm x y, add_assoc]
    apply (Finset.mem_filter.mp hp).2
    change f (x + y) - f y = f (x + z) - f z
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm (f y) (f (x + z))] using eq
  calc
    _ ≤ (bad L ∪ bad R).card := Finset.card_le_card cover
    _ ≤ (bad L).card + (bad R).card := Finset.card_union_le _ _
    _ ≤ 2 * (rejects f).card := by simpa [two_mul] using Nat.add_le_add (small L lh) (small R rh)

private theorem agreeing_votes_bound (f : G → H) {g : G → H} (hg : IsPlurality f g) (x : G) :
    (Finset.univ.filter fun p : G × G => vote f x p.1 = vote f x p.2).card ≤
      Fintype.card G * (voters f x (g x)).card := by
  classical
  let A := Finset.univ.filter fun p : G × G => vote f x p.1 = vote f x p.2
  have split := Finset.card_eq_sum_card_fiberwise (s := A) (t := Finset.univ) (f := Prod.fst)
    (fun _ _ => Finset.mem_univ _)
  calc
    A.card = _ := split
    _ ≤ ∑ _ : G, (voters f x (g x)).card := by
      refine Finset.sum_le_sum fun y _ => le_trans ?_ (hg x (vote f x y))
      apply Finset.card_le_card_of_injOn Prod.snd
      · rintro ⟨a,b⟩ hp
        obtain ⟨hab, rfl⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2.symm⟩
      · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq hbd
        exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hbd
    _ = _ := by simp

/-- For a map $f : G \to H$, a plurality choice `g` ($\mathrm{IsPlurality}(f, g)$) and every fixed
input `x`, the winning vote $g(x)$ has frequency at least $1 - 2\varepsilon$, where
$\varepsilon = \mathrm{rejectionRate}(f)$, even when the error is large and plurality values can
tie. -/
theorem plurality_frequency (f : G → H) {g : G → H} (hg : IsPlurality f g) (x : G) :
    1 - 2 * rejectionRate f ≤ ((voters f x (g x)).card : ℚ) / Fintype.card G := by
  classical
  let N := Fintype.card G
  have heq := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (G × G)))
    (p := fun p => vote f x p.1 = vote f x p.2)
  have hn : N * N ≤ N * (voters f x (g x)).card + 2 * (rejects f).card := by
    calc N * N = _ := by simpa [N, Fintype.card_prod] using heq.symm
         _ ≤ _ := Nat.add_le_add (agreeing_votes_bound f hg x) (disagreeing_votes_bound f x)
  have hN : (0 : ℚ) < N := by exact_mod_cast Fintype.card_pos
  unfold rejectionRate
  rw [Fintype.card_prod]
  change 1 - 2 * ((rejects f).card / ((N * N : ℕ) : ℚ)) ≤ (voters f x (g x)).card / (N : ℚ)
  push_cast
  field_simp
  have hc : (N : ℚ) * N ≤ N * (voters f x (g x)).card + 2 * (rejects f).card := by
    exact_mod_cast hn
  nlinarith only [hc]

private theorem minority_small (f : G → H) {g : G → H} (hg : IsPlurality f g)
    (he : rejectionRate f < 1 / 6) (x : G) :
    3 * (Finset.univ.filter fun u => vote f x u ≠ g x).card < Fintype.card G := by
  classical
  have h := plurality_frequency f hg x
  have hfrac : (2 : ℚ) / 3 < (voters f x (g x)).card / (Fintype.card G : ℚ) := by linarith
  have hN : (0 : ℚ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hc := (div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 3) hN).mp hfrac
  have hn : 2 * Fintype.card G < (voters f x (g x)).card * 3 := by exact_mod_cast hc
  have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
    (p := fun u => vote f x u = g x)
  change (voters f x (g x)).card + _ = _ at hs
  rw [Finset.card_univ] at hs
  change (voters f x (g x)).card +
    (Finset.univ.filter fun u => vote f x u ≠ g x).card = Fintype.card G at hs
  omega

/-- With rejection rate strictly below one sixth the plurality map is additive: for a common
translate all three votes can simultaneously equal their respective plurality winners. -/
theorem plurality_add (f : G → H) {g : G → H} (hg : IsPlurality f g)
    (he : rejectionRate f < 1 / 6) (x z : G) : g (x + z) = g x + g z := by
  classical
  let A := Finset.univ.filter fun u => vote f x (z + u) ≠ g x
  let B := Finset.univ.filter fun u => vote f z u ≠ g z
  let C := Finset.univ.filter fun u => vote f (x + z) u ≠ g (x + z)
  have ha : A.card ≤ (Finset.univ.filter fun u => vote f x u ≠ g x).card := by
    apply Finset.card_le_card_of_injOn (fun u : G => z + u)
    · exact fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
    · exact fun _ _ _ _ h => add_left_cancel h
  have hb := minority_small f hg he z
  have hc := minority_small f hg he (x + z)
  have ha' := minority_small f hg he x
  have hcover : ((A ∪ B) ∪ C).card < (Finset.univ : Finset G).card := by
    have ab := Finset.card_union_le A B
    have abc := Finset.card_union_le (A ∪ B) C
    change 3 * B.card < _ at hb
    change 3 * C.card < _ at hc
    rw [Finset.card_univ]
    omega
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hcover
  have hun : vote f x (z + u) = g x ∧ vote f z u = g z ∧ vote f (x + z) u = g (x + z) := by
    simpa only [A, B, C, Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_univ,
      true_and, not_ne_iff, and_assoc] using hu
  rw [← hun.1, ← hun.2.1, ← hun.2.2]
  simp only [vote, add_assoc]
  abel

private theorem miscorrected_bound (f : G → H) {g : G → H} (hg : IsPlurality f g)
    (he : rejectionRate f < 1 / 6) : distance f g ≤ 2 * rejectionRate f := by
  classical
  let D := Finset.univ.filter fun x => f x ≠ g x
  let N := Fintype.card G
  let row (x : G) := Finset.univ.filter fun y => (x, y) ∈ rejects f
  have split : ∑ x, (row x).card = (rejects f).card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := rejects f) (t := Finset.univ)
      (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
    rw [h]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.card_bij (fun y _ => (x, y))
    · exact fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩
    · exact fun _ _ _ _ h => (Prod.mk.inj h).2
    · rintro ⟨a,b⟩ hp
      obtain ⟨hb, rfl⟩ := Finset.mem_filter.mp hp
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  have large (x : G) (hx : x ∈ D) : N ≤ 2 * (row x).card := by
    have hsub : voters f x (g x) ⊆ row x := by
      intro y hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro heq
      apply (Finset.mem_filter.mp hx).2
      exact (show vote f x y = f x by simp [vote, heq]).symm.trans (Finset.mem_filter.mp hy).2
    have hcard := Finset.card_le_card hsub
    have hsmall := minority_small f hg he x
    have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
      (p := fun u => vote f x u = g x)
    change (voters f x (g x)).card +
      (Finset.univ.filter fun u => vote f x u ≠ g x).card = _ at hs
    rw [Finset.card_univ] at hs
    change Fintype.card G ≤ _
    omega
  have hcard : D.card * N ≤ 2 * (rejects f).card := by
    calc D.card * N = ∑ _ ∈ D, N := by simp
         _ ≤ ∑ x ∈ D, 2 * (row x).card := Finset.sum_le_sum large
         _ ≤ ∑ x, 2 * (row x).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
         _ = _ := by rw [← Finset.mul_sum, split]
  have hN : (0 : ℚ) < N := by exact_mod_cast Fintype.card_pos
  unfold distance rejectionRate
  rw [Fintype.card_prod]
  change (D.card : ℚ) / N ≤ 2 * ((rejects f).card / ((N * N : ℕ) : ℚ))
  push_cast
  field_simp
  exact_mod_cast hcard

/-- Below rejection rate `1/6`, every plurality correction is a homomorphism and differs
from the original function on at most twice its fraction of rejecting pairs. -/
theorem corrected_hom (f : G → H) {g : G → H} (hg : IsPlurality f g)
    (he : rejectionRate f < 1 / 6) :
    ∃ φ : G →+ H, (⇑φ : G → H) = g ∧ distance f φ ≤ 2 * rejectionRate f :=
  ⟨AddMonoidHom.mk' g (plurality_add f hg he), rfl, miscorrected_bound f hg he⟩

/-- For a finite codomain `H`, without a small-error assumption the test rejects with probability
at least the minimum of one sixth and half the distance to the closest additive homomorphism. -/
theorem rejectionRate_ge_min [Finite H] (f : G → H) :
    min (1 / 6) (distanceToHom f / 2) ≤ rejectionRate f := by
  by_cases he : rejectionRate f < 1 / 6
  · obtain ⟨g, hg⟩ := exists_plurality f
    obtain ⟨φ, _, hφ⟩ := corrected_hom f hg he
    exact (min_le_right _ _).trans (by linarith [distanceToHom_le f φ])
  · exact (min_le_left _ _).trans (le_of_not_gt he)

end MathlibExt.Complexity.HomomorphismTest
