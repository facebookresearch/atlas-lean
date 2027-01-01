/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.IncidenceSums
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Vertex differences and face differences

Assign rational values to vertices and faces. Their differences
along and across a directed side are orthogonal when summed over a
disk. On any reversal-closed selection of sides, the sum of these
differences gives a dimension bound if it detects all allowed values.
In case of equality it represents every antisymmetric assignment.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
open scoped Fin.CommRing

variable {V : Finset ℕ} {F : Multiset (List Step)} {e : Dart}

/-- Difference of vertex values in the direction of the dart. -/
def rise (f : ℕ → ℚ) (e : Dart) : ℚ := f e.dst - f e.src

/-- Value on the face to the left minus that on the face to the right. -/
def jump (F : Multiset (List Step)) (g : List Step → ℚ) (e : Dart) : ℚ :=
  g (owner F e) - g (owner F e.rev)

/-- Sum of vertex and face differences. -/
def current (F : Multiset (List Step)) (f : ℕ → ℚ) (g : List Step → ℚ) (e : Dart) : ℚ :=
  rise f e + jump F g e

/-- Reversing a dart negates the sum of the two differences. -/
theorem current_rev (F : Multiset (List Step)) (f : ℕ → ℚ) (g : List Step → ℚ) (e : Dart) :
    current F f g e.rev = -current F f g e := by
  simp only [current, jump, Dart.rev_rev, rise]
  simp only [Dart.rev]
  ring

private theorem telescope {l : List Step} {x y : ℕ × Fin 4} (h : Trace l x y)
    (f : ℕ → ℚ) (r : ℚ) : (l.map fun a => rise f a.edge * r).sum = (f y.1 - f x.1) * r := by
  induction l generalizing x with
  | nil =>
    rw [Trace] at h
    simp [h]
  | cons a l ih =>
    rw [Trace] at h
    rw [List.map_cons, List.sum_cons, ih h.2.2, h.1, Step.start, Step.finish, rise]
    ring

/-- Vertex and face differences on a disk are orthogonal for the
sum over all directed incidences. -/
theorem Disk.orthogonal (h : Disk V F) (f : ℕ → ℚ) (g : List Step → ℚ) :
    ∑ e ∈ sides F, rise f e * jump F g e = 0 := by
  have hl : ∑ e ∈ sides F, rise f e * g (owner F e) = 0 := by
    rw [h.sum_faces (fun l e => rise f e * g l)]
    apply Finset.sum_eq_zero
    intro l hl
    obtain ⟨x, hx⟩ := (h.face _ (Multiset.mem_toFinset.mp hl)).cycle
    simp [telescope hx]
  have hr := (h.sum_reverse (fun e => rise f e * g (owner F e))).trans hl
  have he (e : Dart) : rise f e.rev = -rise f e := by simp [rise, Dart.rev]
  simp only [he, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at hr
  simp only [jump, mul_sub, Finset.sum_sub_distrib, hr, hl, sub_zero]

/-- If the current pairs to zero with its own vertex difference, the
vertex difference vanishes on every side of the disk. -/
theorem Disk.rise_zero (h : Disk V F) {f : ℕ → ℚ} {g : List Step → ℚ}
    (hz : ∑ e ∈ sides F, rise f e * current F f g e = 0) :
    ∀ e ∈ sides F, rise f e = 0 := by
  simp only [current, mul_add, Finset.sum_add_distrib, h.orthogonal, add_zero] at hz
  exact fun _ he => mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (rise f i))).mp hz _ he)

/-- Keep just the eastward and northward darts of `B`. -/
def primary (B : Finset Dart) : Finset Dart := B.filter fun e => e.dir.val < 2

/-- A reversal-closed set of darts has twice as many members as
its eastward and northward darts. -/
theorem card_primary {B : Finset Dart} (hb : ∀ e ∈ B, e.rev ∈ B) :
    2 * (primary B).card = B.card := by
  have he : (primary B).card = (B.filter fun e => ¬e.dir.val < 2).card := by
    have ht : ∀ i : Fin 4, (i + 2).val < 2 ↔ ¬i.val < 2 := by decide
    refine Finset.card_bij' (fun e _ => e.rev) (fun e _ => e.rev) ?_ ?_
      (fun _ _ => Dart.rev_rev _) (fun _ _ => Dart.rev_rev _)
    · intro e h
      obtain ⟨hm, hd⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hb e hm, fun q => (ht _).mp q hd⟩
    · intro e h
      obtain ⟨hm, hd⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hb e hm, (ht _).mpr hd⟩
  rw [two_mul]
  exact (congrArg ((primary B).card + ·) he).trans
    (Finset.card_filter_add_card_filter_not _)

private def supported {α : Type} [DecidableEq α] (A : Finset α) (x : A → ℚ) (a : α) : ℚ :=
  if h : a ∈ A then x ⟨a, h⟩ else 0

private def evaluation (F : Multiset (List Step)) (U : Finset ℕ) (A : Finset (List Step))
    (E : Finset Dart) : ((U → ℚ) × (A → ℚ)) →ₗ[ℚ] (E → ℚ) where
  toFun x e := current F (supported U x.1) (supported A x.2) e
  map_add' x y := by
    funext e
    have ha {α : Type} [DecidableEq α] (S : Finset α) (f g : S → ℚ) :
        supported S (f + g) = supported S f + supported S g := by
      ext a; by_cases h : a ∈ S <;> simp [supported, h]
    simp only [Prod.fst_add, Prod.snd_add, ha, Pi.add_apply, current, rise, jump]
    ring
  map_smul' r x := by
    funext e
    have ha {α : Type} [DecidableEq α] (S : Finset α) (f : S → ℚ) :
        supported S (r • f) = r • supported S f := by
      ext a; by_cases h : a ∈ S <;> simp [supported, h]
    simp only [Prod.smul_fst, Prod.smul_snd, ha, Pi.smul_apply, smul_eq_mul, current, rise, jump,
      RingHom.id_apply]
    ring

/-- Let `B` be closed under reversal. If zero current on `B` forces
every pair of vertex and face values supported in `U` and `A` to
vanish, then the number of allowed values is at most half the size
of `B`. In case of equality every antisymmetric rational assignment
on `B` is a current. This is finite-dimensional rank comparison. -/
theorem current_count {U : Finset ℕ} {A : Finset (List Step)} {B : Finset Dart}
    (hb : ∀ e ∈ B, e.rev ∈ B)
    (hk : ∀ (f : ℕ → ℚ) (g : List Step → ℚ), (∀ x ∉ U, f x = 0) →
      (∀ l ∉ A, g l = 0) → (∀ e ∈ B, current F f g e = 0) → f = 0 ∧ g = 0) :
    2 * (U.card + A.card) ≤ B.card ∧
      (2 * (U.card + A.card) = B.card → ∀ p : Dart → ℚ, (∀ e ∈ B, p e.rev = -p e) →
        ∃ f g, ∀ e ∈ B, current F f g e = p e) := by
  let T := evaluation F U A (primary B)
  have he (p : Dart → ℚ) (hp : ∀ e ∈ B, p e.rev = -p e) (x)
      (h : T x = fun e : primary B => p e) :
      ∀ e ∈ B, current F (supported U x.1) (supported A x.2) e = p e := by
    intro e hm
    by_cases hd : e.dir.val < 2
    · exact congrFun h ⟨e, Finset.mem_filter.mpr ⟨hm, hd⟩⟩
    have hd' := (by decide : ∀ d : Fin 4, ¬d.val < 2 → (d + 2).val < 2) e.dir hd
    have hh : current F (supported U x.1) (supported A x.2) e.rev = p e.rev :=
      congrFun h ⟨e.rev, Finset.mem_filter.mpr ⟨hb _ hm, hd'⟩⟩
    rwa [current_rev, hp e hm, neg_inj] at hh
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    obtain ⟨h₁, h₂⟩ := hk _ _ (by intro a ha; simp [supported, ha])
      (by intro a ha; simp [supported, ha]) (he (fun _ => 0) (by simp) x hx)
    apply Prod.ext
    · funext a; simpa [supported, a.property] using congrFun h₁ a
    · funext a; simpa [supported, a.property] using congrFun h₂ a
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_coe] at hl
  have hc := card_primary hb
  refine ⟨by omega, fun h p hp => ?_⟩
  have hs : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_coe]
      omega)).mp hi
  obtain ⟨x, hx⟩ := hs fun e : primary B => p e
  exact ⟨_, _, he p hp x hx⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
