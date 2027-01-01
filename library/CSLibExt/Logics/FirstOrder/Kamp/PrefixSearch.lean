/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.Kamp.LocalProduct
public import CSLibExt.Logics.FirstOrder.Kamp.Temporal

/-!
# Searching for a prefix with prescribed product

Remove a nonidentity label `c` from the alphabet. Paths avoiding it use fewer labels.
Between the first and last consumed `c`, jumps between marks use a smaller monoid.
-/

@[expose] public section

namespace Cslib.LTL.Word.Kamp

variable {S M : Type} [Monoid M] {R : S → S → Prop} {f : S → M} {c m : M}
  {D : Tests S} {Q : S → Prop} {x y z : S}

private def marked (f : S → M) (c : M) (x : S) := f x = c

private def interior (R : S → S → Prop) (f : S → M) (c b : M) :=
  Next R (Search (avoid R (marked f c)) f b (marked f c))

open Classical in
private noncomputable def label (R : S → S → Prop) (f : S → M) (c : M) (x : S) : Divisor c :=
  if h : ∃ b, interior R f c b x then Divisor.block c h.choose else 1

private lemma label_eq (d : Relator.RightUnique R) {b : M} (h : interior R f c b x) :
    label R f c x = Divisor.block c b := by
  have ex : ∃ b, interior R f c b x := ⟨b, h⟩
  rw [label, dite_eq_left ex]
  obtain ⟨u, eu, v, p, hv⟩ := ex.choose_spec
  obtain ⟨s, es, t, q, ht⟩ := h
  obtain rfl := d eu es
  exact congrArg (Divisor.block c) (p.first d hv q ht).2

private lemma expand (d : Relator.RightUnique R) {a : Divisor c}
    (p : Walk (jump R (marked f c)) (label R f c) x a y) (hy : marked f c y) (e : R y z) :
    Walk R f x a.val z := by
  induction p with
  | stop x =>
    change Walk R f x c z
    simpa only [mul_one, show f x = c from hy] using Walk.step e (Walk.stop (f := f) z)
  | @step x y t m j _ ih =>
    obtain ⟨hx, cy, u, eu, path⟩ := j
    obtain ⟨b, h⟩ := Walk.lift f path
    have he : interior R f c b x := ⟨u, eu, y, h, cy⟩
    rw [label_eq d he, Divisor.mul_left _ _ (a := c * b) rfl, mul_assoc]
    simpa only [show f x = c from hx] using Walk.step eu (h.includeAvoid.join (ih hy e))

private lemma factor (d : Relator.RightUnique R) (p : Walk R f x m y) (c : M) :
    Walk (avoid R (marked f c)) f x m y ∨
    ∃ (a : M) (t : Divisor c) (b : M), a * t.val * b = m ∧
      ∃ u, Walk (avoid R (marked f c)) f x a u ∧ marked f c u ∧
        ∃ v, Walk (jump R (marked f c)) (label R f c) u t v ∧ marked f c v ∧
          ∃ z, R v z ∧ Walk (avoid R (marked f c)) f z b y := by
  induction p with
  | stop x => exact .inl (.stop x)
  | @step x y z m e _ ih =>
    rcases ih with p | ⟨a, t, b, hab, u, p, hu, v, q, hv, s, es, r⟩
    · by_cases hx : marked f c x
      · exact .inr ⟨1, 1, m, by rw [one_mul]; exact congrArg (· * m) (Eq.symm hx),
          x, .stop x, hx, x, .stop x, hx, y, e, p⟩
      · exact .inl (.step ⟨hx, e⟩ p)
    · by_cases hx : marked f c x
      · have he : interior R f c a x := ⟨y, e, u, p, hu⟩
        refine .inr ⟨1, label R f c x * t, b, ?_, x, .stop x, hx, v,
          .step ⟨hx, hu, y, e, p.forget⟩ q, hv, s, es, r⟩
        rw [one_mul, label_eq d he, Divisor.mul_left _ _ (a := c * a) rfl,
          ← hab, show f x = c from hx, mul_assoc c, mul_assoc c]
      · exact .inr ⟨f x * a, t, b, by simp only [← hab, mul_assoc],
          u, .step ⟨hx, e⟩ p, hu, v, q, hv, s, es, r⟩

private def CanSearch (D : Tests S) (R : S → S → Prop) (f : S → M) :=
  ∀ (m : M) ⦃Q⦄, D.test Q → D.test (Search R f m Q)

private lemma combine [Finite M] (d : Relator.RightUnique R) (u : Modal D R)
    (hc : D.test (marked f c)) (small : CanSearch D (avoid R (marked f c)) f)
    (jumps : CanSearch D (jump R (marked f c)) (label R f c)) : CanSearch D R f := by
  intro m Q hq
  have pieces := D.any fun a : M => D.any fun t : Divisor c => D.any fun b : M =>
    D.conj (D.const (a * t.val * b = m))
      (small a (D.conj hc (jumps t (D.conj hc (u.next (small b hq))))))
  apply D.of_iff (D.disj (small m hq) pieces)
  intro x
  constructor
  · rintro (⟨y, p, hy⟩ | ⟨a, t, b, rfl, u, p, _, v, q, hv, s, es, y, r, hy⟩)
    · exact ⟨y, p.includeAvoid, hy⟩
    · exact ⟨y, (p.includeAvoid.join (expand d q hv es)).join r.includeAvoid, hy⟩
  · rintro ⟨y, p, hy⟩
    rcases factor d p c with h | ⟨a, t, b, e, u, p, hu, v, q, hv, s, es, r⟩
    · exact .inl ⟨y, h, hy⟩
    · exact .inr ⟨a, t, b, e, u, p, hu, v, q, hv, s, es, y, r, hy⟩

private lemma label_test [Finite M] (d : Relator.RightUnique R) (u : Modal D R)
    (hc : D.test (marked f c)) (small : CanSearch D (avoid R (marked f c)) f)
    (a : Divisor c) : D.test (fun x => label R f c x = a) := by
  have hb (b : M) : D.test (interior R f c b) := u.next (small b hc)
  have seen := D.any fun b => D.conj (hb b) (D.const (Divisor.block c b = a))
  apply D.of_iff (D.disj seen (D.conj (D.neg (D.any hb)) (D.const (1 = a))))
  intro x
  constructor
  · rintro (⟨b, h, e⟩ | ⟨h, e⟩)
    · exact (label_eq d h).trans e
    · simpa only [label, dite_eq_right h] using e
  · intro e
    by_cases h : ∃ b, interior R f c b x
    · exact .inl ⟨_, h.choose_spec, (label_eq d h.choose_spec).symm.trans e⟩
    · exact .inr ⟨h, by simpa only [label, dite_eq_right h] using e⟩

private lemma trivial_search (u : Modal D R) (h : ∀ x y, R x y → f x = 1) :
    CanSearch D R f := by
  have unit {x y m} (p : Walk R f x m y) : m = 1 := by
    induction p with
    | stop => rfl
    | step e _ ih => rw [h _ _ e, one_mul, ih]
  intro m Q hq
  apply D.of_iff (D.conj (D.const (m = 1)) (u.reach D.top hq))
  intro x
  simp only [Until, true_and]
  constructor
  · rintro ⟨rfl, y, p, hy⟩
    obtain ⟨b, q⟩ := Walk.lift f p
    exact ⟨y, unit q ▸ q, hy⟩
  · rintro ⟨y, p, hy⟩
    exact ⟨unit p, y, p.forget, hy⟩

/-- On a deterministic step admitting next and until, tests for source labels in a finite
aperiodic monoid suffice to test for a finite path of any given product to any test `Q`.
The path may be empty. -/
theorem search_test [Finite M] (ap : Language.IsAperiodic M) (d : Relator.RightUnique R)
    (u : Modal D R) (hf : ∀ a, D.test (fun x => f x = a)) (m : M) (hq : D.test Q) :
    D.test (Search R f m Q) := by
  classical
  suffices main : ∀ (N : Type) [Monoid N] [Finite N], Language.IsAperiodic N →
      ∀ (E : S → S → Prop) (g : S → N), Relator.RightUnique E → Modal D E →
        (∀ a, D.test (fun x => g x = a)) → CanSearch D E g from main M ap R f d u hf m hq
  intro N mon fin
  generalize hn : Nat.card N = n
  induction n using Nat.strong_induction_on generalizing N with
  | ind n outer =>
    intro h E g de ue hg
    let _ := Fintype.ofFinite N
    suffices aux : ∀ s : Finset N, ∀ B : S → S → Prop, Relator.RightUnique B → Modal D B →
        (∀ x y, B x y → g x ≠ 1 → g x ∈ s) → CanSearch D B g from
      aux Finset.univ E de ue fun _ _ _ _ => Finset.mem_univ _
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro B _ ub hs
      exact trivial_search ub fun x y e =>
        Classical.byContradiction fun ne => Finset.notMem_empty _ (hs x y e ne)
    | @insert c s _ inner =>
      intro B db ub hs
      by_cases hc : c = 1
      · exact inner B db ub fun x y e ne =>
          (Finset.mem_insert.mp (hs x y e ne)).resolve_left fun eq => ne (eq.trans hc)
      have test : D.test (marked g c) := hg c
      have small := inner (avoid B (marked g c)) (fun _ _ _ p q => db p.2 q.2) (ub.avoid test)
        fun x y e ne => (Finset.mem_insert.mp (hs x y e.2 ne)).resolve_left e.1
      apply combine db ub test small
      have lt := Divisor.smaller h hc
      rw [hn] at lt
      exact outer _ lt (Divisor c) rfl (Divisor.aperiodic h c) _ _ (jump_unique db _)
        (ub.jump test) (label_test db ub test small)

end Cslib.LTL.Word.Kamp
