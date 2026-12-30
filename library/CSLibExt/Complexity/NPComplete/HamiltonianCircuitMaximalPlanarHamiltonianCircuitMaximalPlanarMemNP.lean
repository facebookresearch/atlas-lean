/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitMaximalPlanarDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeMemNP
import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBoundMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Interval.Finset.Nat

/-!
# HAMILTONIAN CIRCUIT on maximal planar graphs belongs to NP

This module proves
`HamiltonianCircuitMaximalPlanar.hamiltonianCircuitMaximalPlanar_mem_NP`.

A certificate numbers the vertices along a Hamiltonian tour and assigns each non-adjacent edge
(including the closing tour edge `(0, n - 1)`) to exactly one of two pages: chords on one page
do not cross as tour intervals, and every chord of a page (and the closing tour edge) has a
vertex between its ends joined to both ends by tour sides or chords of the same page.

* A tour with two such pages gives a crossing-free straight-line drawing with the tour position
  as abscissa; the triangles force at least `3n - 6` edges, so by
  `SimpleGraph.IsPlanar.degree_sum_bounds` no edge can be added.
* Conversely, a straight-line drawing of a maximal planar graph with a Hamiltonian tour puts each
  chord on the side of the tour polygon given by a crossing parity; maximality forces the
  triangles.

The check of a certificate is built from the polynomial-time tests on decoded inputs of
`MetaMathlibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14Free`.

## Main results

* `HamiltonianCircuitMaximalPlanar.hamiltonianCircuitMaximalPlanar_mem_NP`

Source: A. Wigderson, "The complexity of the Hamiltonian circuit problem for maximal planar
graphs", Technical Report 298, EECS Dept., Princeton Univ. (1982) (not read; unverified);
C. Chen, "Any maximal planar graph with only one separating triangle is Hamiltonian", J. Comb.
Optim. 7(1) (2003), 79-86 (not read; unverified); F. R. K. Chung, F. T. Leighton and
A. L. Rosenberg, "Embedding graphs in books: a layout problem with applications to VLSI design",
SIAM J. Algebraic Discrete Methods 8 (1987), 33-58 (not read; unverified); M. R. Garey and
D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*,
W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitMaximalPlanar

/-! ### Drawing a two-page book -/

/-- The height of the chord from `a` to `c` over `b`, scaled by `c - a`. -/
private def bend (y : ℕ → ℝ) (a b c : ℕ) : ℝ :=
  ((c : ℝ) - b) * y a + ((b : ℝ) - a) * y c - ((c : ℝ) - a) * y b

private def sg (s : Bool) : ℝ := if s then 1 else -1

private theorem sg_not (s : Bool) : sg (!s) = -sg s := by cases s <;> simp [sg]

private structure Book (S : Finset ℕ) (P : Bool → ℕ → ℕ → Prop) : Prop where
  cross : ∀ s, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d → P s a c → ¬P s b d
  disj : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → P true a c → ¬P false a c

private def Drawn (S : Finset ℕ) (P : Bool → ℕ → ℕ → Prop) (y : ℕ → ℝ) : Prop :=
  ∀ s, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → P s a c → 0 < sg s * bend y a b c

variable {S : Finset ℕ} {P : Bool → ℕ → ℕ → Prop}

private theorem Book.mono {R : Finset ℕ} (h : Book S P) (hR : R ⊆ S) : Book R P :=
  ⟨fun s a ha b hb c hc d hd => h.cross s a (hR ha) b (hR hb) c (hR hc) d (hR hd),
    fun a ha b hb c hc => h.disj a (hR ha) b (hR hb) c (hR hc)⟩

/-- Drawings on both sides of a triangle `z o b` fit together. -/
private theorem glue (h : Book S P) {z o b : ℕ} (hz : z ∈ S) (ho : o ∈ S) (hb : b ∈ S)
    (hzo : z < o) (hob : o < b) (hmin : ∀ m ∈ S, m = z ∨ o ≤ m) {s : Bool} (h₀ : P s z b)
    (h₁ : P (!s) o b) {u v : ℕ → ℝ} (hu : Drawn {m ∈ S | m ≤ o ∨ b ≤ m} P u)
    (hv : Drawn {m ∈ S | m ≤ b} P v) : ∃ y, Drawn S P y := by
  have zo : (z : ℝ) < o := by exact_mod_cast hzo
  have ob : (o : ℝ) < b := by exact_mod_cast hob
  have hTu : 0 < sg s * bend u z o b := hu s z (by simp [hz, hzo.le]) o (by simp [ho]) b
    (by simp [hb]) hzo hob h₀
  have hTv : 0 < sg s * bend v z o b := hv s z (by simp [hz]; omega) o (by simp [ho, hob.le]) b
    (by simp [hb]) hzo hob h₀
  have hv0 : bend v z o b ≠ 0 := fun e => by simp [e] at hTv
  obtain ⟨α, hα, hαe⟩ : ∃ α : ℝ, 0 < α ∧ α * bend v z o b = bend u z o b := by
    refine ⟨bend u z o b / bend v z o b, ?_, div_mul_cancel₀ _ hv0⟩
    have := div_pos hTu hTv
    rwa [mul_div_mul_left _ _ (by cases s <;> simp [sg])] at this
  obtain ⟨β, hβ⟩ : ∃ β, β * ((b : ℝ) - z) = (u b - α * v b) - (u z - α * v z) :=
    ⟨_, div_mul_cancel₀ _ (by linarith)⟩
  let g : ℕ → ℝ := fun m => α * v m + β * ((m : ℝ) - z) + (u z - α * v z)
  have hg (a m c : ℕ) : bend g a m c = α * bend v a m c := by
    simp only [bend, g]
    ring
  have g0 : g z = u z := by simp [g]
  have gb : g b = u b := by simp only [g]; linarith
  have g1 : g o = u o := by
    have h := hg z o b
    rw [hαe] at h
    simp only [bend, g0, gb] at h
    have : ((b : ℝ) - z) * (g o - u o) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> linarith
  let y : ℕ → ℝ := fun m => if o < m ∧ m < b then g m else u m
  have yu {m : ℕ} (hm : ¬(o < m ∧ m < b)) : y m = u m := by simp only [y, ite_eq_right hm]
  have yg {m : ℕ} (hS : m ∈ S) (hm : m ≤ b) : y m = g m := by
    by_cases hi : o < m ∧ m < b
    · simp only [y, ite_eq_left hi]
    · rw [yu hi]
      rcases hmin m hS with rfl | hm'
      · exact g0.symm
      · rcases (by omega : m = o ∨ m = b) with rfl | rfl
        · exact g1.symm
        · exact gb.symm
  have hin (t : Bool) (a m c : ℕ) (ha : a ∈ S) (hm : m ∈ S) (hc : c ∈ S) (ham : a < m)
      (hmc : m < c) (hcb : c ≤ b) (hP : P t a c) : 0 < sg t * bend y a m c := by
    have e : bend y a m c = α * bend v a m c := by
      rw [← hg]
      simp only [bend, yg ha (by omega), yg hm (by omega), yg hc hcb]
    have := hv t a (by simp [ha]; omega) m (by simp [hm]; omega) c (by simp [hc, hcb]) ham hmc hP
    rw [e]
    nlinarith [mul_pos hα this]
  have hout (t : Bool) (a m c : ℕ) (ha : a ∈ S) (hm : m ∈ S) (hc : c ∈ S) (ham : a < m)
      (hmc : m < c) (ha' : a ≤ o ∨ b ≤ a) (hm' : m ≤ o ∨ b ≤ m) (hcb : b ≤ c) (hP : P t a c) :
      0 < sg t * bend y a m c := by
    have e : bend y a m c = bend u a m c := by
      simp only [bend, yu (show ¬(o < a ∧ a < b) by omega), yu (show ¬(o < m ∧ m < b) by omega),
        yu (show ¬(o < c ∧ c < b) by omega)]
    rw [e]
    exact hu t a (by simp [ha, ha']) m (by simp [hm, hm']) c (by simp [hc, hcb]) ham hmc hP
  refine ⟨y, fun t a ha m hm c hc ham hmc hP => ?_⟩
  rcases le_or_gt c b with hcb | hbc
  · exact hin t a m c ha hm hc ham hmc hcb hP
  have bc : (b : ℝ) < c := by exact_mod_cast hbc
  have am : (a : ℝ) < m := by exact_mod_cast ham
  have hts : t = s ∨ t = !s := by cases t <;> cases s <;> simp
  have hanot : ¬(o < a ∧ a < b) := by
    rintro ⟨h₂, h₃⟩
    rcases hts with rfl | rfl
    · exact h.cross _ z hz a ha b hb c hc (by omega) h₃ hbc h₀ hP
    · exact h.cross _ o ho a ha b hb c hc h₂ h₃ hbc h₁ hP
  by_cases hi : o < m ∧ m < b
  · have hma : (m : ℝ) < b := by exact_mod_cast hi.2
    have hom : (o : ℝ) < m := by exact_mod_cast hi.1
    rcases hmin a ha with rfl | hao
    · rcases hts with rfl | rfl
      · have h₂ := hin t a m b hz hm hb ham hi.2 le_rfl h₀
        have h₃ := hout t a b c hz hb hc (by omega) hbc (by omega) (by omega) hbc.le hP
        have e : ((b : ℝ) - a) * bend y a m c =
          ((c : ℝ) - a) * bend y a m b + ((m : ℝ) - a) * bend y a b c := by
          unfold bend
          ring
        have : 0 < ((b : ℝ) - a) * (sg t * bend y a m c) := by
          have := add_pos (mul_pos (show (0 : ℝ) < (c : ℝ) - a by linarith) h₂)
            (mul_pos (show (0 : ℝ) < (m : ℝ) - a by linarith) h₃)
          linear_combination this - sg t * e
        exact pos_of_mul_pos_right this (by linarith)
      · have h₂ := hin _ o m b ho hm hb hi.1 hi.2 le_rfl h₁
        have h₃ := hout _ a o c hz ho hc hzo (by omega) (by omega) (by omega) hbc.le hP
        have h₄ := hout _ a b c hz hb hc (by omega) hbc (by omega) (by omega) hbc.le hP
        have e : ((b : ℝ) - o) * bend y a m c = ((c : ℝ) - a) * bend y o m b +
          ((b : ℝ) - m) * bend y a o c + ((m : ℝ) - o) * bend y a b c := by
          unfold bend
          ring
        have : 0 < ((b : ℝ) - o) * (sg (!s) * bend y a m c) := by
          have := add_pos (add_pos (mul_pos (show (0 : ℝ) < (c : ℝ) - a by linarith) h₂)
            (mul_pos (show (0 : ℝ) < (b : ℝ) - m by linarith) h₃))
            (mul_pos (show (0 : ℝ) < (m : ℝ) - o by linarith) h₄)
          linear_combination this - sg (!s) * e
        exact pos_of_mul_pos_right this (by linarith)
    · obtain rfl : a = o := by omega
      rcases hts with rfl | rfl
      · exact absurd hP (h.cross _ z hz a ha b hb c hc hzo hob hbc h₀)
      · have h₂ := hin _ a m b ho hm hb hi.1 hi.2 le_rfl h₁
        have h₃ := hout _ a b c ho hb hc hob hbc (by omega) (by omega) hbc.le hP
        have e : ((b : ℝ) - a) * bend y a m c =
          ((c : ℝ) - a) * bend y a m b + ((m : ℝ) - a) * bend y a b c := by
          unfold bend
          ring
        have : 0 < ((b : ℝ) - a) * (sg (!s) * bend y a m c) := by
          have := add_pos (mul_pos (show (0 : ℝ) < (c : ℝ) - a by linarith) h₂)
            (mul_pos (show (0 : ℝ) < (m : ℝ) - a by linarith) h₃)
          linear_combination this - sg (!s) * e
        exact pos_of_mul_pos_right this (by linarith)
  · exact hout t a m c ha hm hc ham hmc (by omega) (by omega) hbc.le hP

/-- For `z < b < c`, the height at `z` of the line through `b` and `c` (collinearity threshold
for chord `(z, c)` at `b`, totalized via division by `c - b`). -/
private noncomputable def cut (y : ℕ → ℝ) (z b c : ℕ) : ℝ :=
  (((c : ℝ) - z) * y b - ((b : ℝ) - z) * y c) / ((c : ℝ) - b)

private theorem cut_le {y : ℕ → ℝ} {z o b c : ℕ} (hzo : z < o) (hob : o < b) (hbc : b < c)
    (h : 0 < bend y o b c) : cut y z b c < cut y z o c := by
  have h₁ : (z : ℝ) < o := by exact_mod_cast hzo
  have h₂ : (o : ℝ) < b := by exact_mod_cast hob
  have h₃ : (b : ℝ) < c := by exact_mod_cast hbc
  unfold cut
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  unfold bend at h
  linear_combination mul_pos (show (0 : ℝ) < (c : ℝ) - z by linarith) h

private theorem cut_lt {y : ℕ → ℝ} {z o b c : ℕ} (hzo : z < o) (hob : o < b) (hbc : b < c)
    (h : 0 < bend y o b c) : cut y z o c < cut y z o b := by
  have h₁ : (z : ℝ) < o := by exact_mod_cast hzo
  have h₂ : (o : ℝ) < b := by exact_mod_cast hob
  have h₃ : (b : ℝ) < c := by exact_mod_cast hbc
  unfold cut
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  unfold bend at h
  linear_combination mul_pos (show (0 : ℝ) < (o : ℝ) - z by linarith) h

private theorem cut_neg (y : ℕ → ℝ) (z b c : ℕ) : cut (fun m => -y m) z b c = -cut y z b c := by
  unfold cut
  ring

private theorem bend_neg (y : ℕ → ℝ) (a b c : ℕ) :
    bend (fun m => -y m) a b c = -bend y a b c := by
  unfold bend
  ring

/-- The pages after contracting the first vertex `z` into its successor `o`. -/
private def merged (P : Bool → ℕ → ℕ → Prop) (z o : ℕ) (s : Bool) (a c : ℕ) : Prop :=
  P s a c ∨ (a = o ∧ P s z c ∧ ¬P (!s) o c)

private theorem Book.merge (h : Book S P) {z o : ℕ} (hz : z ∈ S) (hzo : z < o)
    (hmin : ∀ m ∈ S, m = z ∨ o ≤ m) : Book (S.erase z) (merged P z o) := by
  have mem {m : ℕ} (hm : m ∈ S.erase z) : m ∈ S ∧ o ≤ m := by
    rw [Finset.mem_erase] at hm
    exact ⟨hm.2, (hmin m hm.2).resolve_left hm.1⟩
  constructor
  · intro s a ha b hb c hc d hd hab hbc hcd hac hbd
    have ha := mem ha
    have hbd' : P s b d := hbd.resolve_right fun h => by omega
    rcases hac with hac | ⟨-, hac, -⟩
    · exact h.cross s a ha.1 b (mem hb).1 c (mem hc).1 d (mem hd).1 hab hbc hcd hac hbd'
    · exact h.cross s z hz b (mem hb).1 c (mem hc).1 d (mem hd).1 (by omega) hbc hcd hac hbd'
  · intro a ha b hb c hc hab hbc h₁ h₂
    have ha := mem ha
    rcases h₁ with h₁ | ⟨rfl, h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂e, h₂, h₂'⟩
    · exact h.disj a ha.1 b (mem hb).1 c (mem hc).1 hab hbc h₁ h₂
    · exact h₂' (h₂e ▸ h₁)
    · exact h₁' h₂
    · exact h.disj z hz b (mem hb).1 c (mem hc).1 (by omega) hbc h₁ h₂

/-- The first vertex goes back when no proper triangle `z o b` separates vertices. -/
private theorem reinsert (h : Book S P) {z o : ℕ} (hz : z ∈ S) (ho : o ∈ S) (hzo : z < o)
    (hmin : ∀ m ∈ S, m = z ∨ o ≤ m)
    (hsep : ∀ s, ∀ m ∈ S, ∀ b ∈ S, ∀ d ∈ S, o < m → m < b → b < d → P s z b → ¬P (!s) o b)
    {y : ℕ → ℝ} (hy : Drawn (S.erase z) (merged P z o) y) : ∃ y, Drawn S P y := by
  classical
  have mem {m : ℕ} (hm : m ∈ S) (hom : o ≤ m) : m ∈ S.erase z :=
    Finset.mem_erase.mpr ⟨by omega, hm⟩
  let pairs (s : Bool) := {q ∈ S ×ˢ S | o ≤ q.1 ∧ q.1 < q.2 ∧ P s z q.2}
  obtain ⟨v, hlo, hhi⟩ := Order.exists_between_finsets
    (lo := (pairs true).image fun q => cut y z q.1 q.2)
    (hi := (pairs false).image fun q => cut y z q.1 q.2) (by
      simp only [Finset.mem_image, pairs, Finset.mem_filter, Finset.mem_product]
      rintro _ ⟨⟨b, c⟩, ⟨⟨hb, hc⟩, hob, hbc, hP⟩, rfl⟩ _
        ⟨⟨b', c'⟩, ⟨⟨hb', hc'⟩, hob', hbc', hP'⟩, rfl⟩
      dsimp only at *
      have hne : c ≠ c' := by
        rintro rfl
        exact h.disj z hz b hb c hc (by omega) hbc hP hP'
      have t₁ (ho' : o < b ∨ c' < c) : merged P z o true o c := by
        by_cases hf : P false o c
        · exfalso
          rcases lt_or_gt_of_ne hne with hcc | hcc
          · exact hsep true b hb c hc c' hc' (by omega) hbc hcc hP hf
          · exact h.cross false z hz o ho c' hc' c hc hzo (by omega) hcc hP' hf
        · exact .inr ⟨rfl, hP, hf⟩
      have t₂ (ho' : o < b' ∨ c < c') : merged P z o false o c' := by
        by_cases hf : P true o c'
        · exfalso
          rcases lt_or_gt_of_ne hne with hcc | hcc
          · exact h.cross true z hz o ho c hc c' hc' hzo (by omega) hcc hP hf
          · exact hsep false b' hb' c' hc' c hc (by omega) hbc' hcc hP' hf
        · exact .inr ⟨rfl, hP', hf⟩
      have e₁ : cut y z b c ≤ cut y z o c := by
        rcases hob.eq_or_lt with rfl | hob
        · exact le_rfl
        · have := hy true o (mem ho le_rfl) b (mem hb hob.le) c (mem hc (by omega)) hob hbc
            (t₁ (.inl hob))
          exact (cut_le hzo hob hbc (by simpa [sg] using this)).le
      have e₂ : cut y z o c' ≤ cut y z b' c' := by
        rcases hob'.eq_or_lt with rfl | hob
        · exact le_rfl
        · have := hy false o (mem ho le_rfl) b' (mem hb' hob.le) c' (mem hc' (by omega)) hob hbc'
            (t₂ (.inl hob))
          have := cut_le (y := fun m => -y m) hzo hob hbc' (by
            rw [bend_neg]
            simpa [sg] using this)
          rw [cut_neg, cut_neg] at this
          linarith
      have e₃ : cut y z o c < cut y z o c' := by
        rcases lt_or_gt_of_ne hne with hcc | hcc
        · have := hy false o (mem ho le_rfl) c (mem hc (by omega)) c' (mem hc' (by omega))
            (by omega) hcc (t₂ (.inr hcc))
          have := cut_lt (y := fun m => -y m) hzo (by omega) hcc (by
            rw [bend_neg]
            simpa [sg] using this)
          rw [cut_neg, cut_neg] at this
          linarith
        · have := hy true o (mem ho le_rfl) c' (mem hc' (by omega)) c (mem hc (by omega))
            (by omega) hcc (t₁ (.inr hcc))
          exact cut_lt hzo (by omega) hcc (by simpa [sg] using this)
      linarith)
  refine ⟨Function.update y z v, fun s a ha b hb c hc hab hbc hP => ?_⟩
  have up {m : ℕ} (hm : m ∈ S) (hzm : z < m) : Function.update y z v m = y m :=
    Function.update_of_ne (by omega) _ _
  rcases hmin a ha with rfl | hoa
  · have hob : o ≤ b := (hmin b hb).resolve_left (by omega)
    have hq : (b, c) ∈ pairs s := by simp [pairs, hb, hc, hob, hbc, hP]
    have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
    have e : bend (Function.update y a v) a b c = ((c : ℝ) - b) * (v - cut y a b c) := by
      unfold bend cut
      rw [up hb hab, up hc (by omega), Function.update_self]
      have : (c : ℝ) - b ≠ 0 := by linarith
      field_simp
      ring
    rw [e]
    cases s with
    | true =>
      have := hlo _ (Finset.mem_image_of_mem _ hq)
      simpa [sg] using mul_pos (sub_pos.mpr hbc') (sub_pos.mpr this)
    | false =>
      have := hhi _ (Finset.mem_image_of_mem _ hq)
      have := mul_pos (sub_pos.mpr hbc') (sub_pos.mpr this)
      rw [show sg false = -1 by simp [sg]]
      linear_combination this
  · have := hy s a (mem ha hoa) b (mem hb (by omega)) c (mem hc (by omega)) hab hbc (.inl hP)
    simpa only [bend, up ha (by omega), up hb (by omega), up hc (by omega)] using this

/-- **Drawing the pages.** Vertices at integer abscissae can be given heights so that each chord
of the first page is above, and each chord of the second page below, the vertices between its
ends. -/
private theorem exists_drawn (S : Finset ℕ) {P : Bool → ℕ → ℕ → Prop} (h : Book S P) :
    ∃ y, Drawn S P y := by
  classical
  induction hk : S.card using Nat.strong_induction_on generalizing S P with
  | _ k ih =>
    subst hk
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun s a ha => by simp at ha⟩
    let z := S.min' hne
    have hz : z ∈ S := S.min'_mem hne
    rcases (S.erase z).eq_empty_or_nonempty with he | hne'
    · refine ⟨0, fun s a ha b hb c hc hab hbc => ?_⟩
      have hS (m : ℕ) (hm : m ∈ S) : m = z := by
        by_contra hmz
        have : m ∈ S.erase z := Finset.mem_erase.mpr ⟨hmz, hm⟩
        simp [he] at this
      have := hS a ha
      have := hS b hb
      omega
    let o := (S.erase z).min' hne'
    have ho' : o ∈ S.erase z := (S.erase z).min'_mem hne'
    have ho : o ∈ S := Finset.mem_of_mem_erase ho'
    have hzo : z < o := lt_of_le_of_ne (S.min'_le _ ho) (Finset.ne_of_mem_erase ho').symm
    have hmin : ∀ m ∈ S, m = z ∨ o ≤ m := fun m hm => by
      by_cases hmz : m = z
      · exact .inl hmz
      · exact .inr ((S.erase z).min'_le _ (Finset.mem_erase.mpr ⟨hmz, hm⟩))
    by_cases hsep : ∀ s, ∀ m ∈ S, ∀ b ∈ S, ∀ d ∈ S, o < m → m < b → b < d →
        P s z b → ¬P (!s) o b
    · obtain ⟨y, hy⟩ := ih _ (Finset.card_erase_lt_of_mem hz) _ (h.merge hz hzo hmin) rfl
      exact reinsert h hz ho hzo hmin hsep hy
    · push Not at hsep
      obtain ⟨s, m, hm, b, hb, d, hd, hom, hmb, hbd, h₀, h₁⟩ := hsep
      obtain ⟨u, hu⟩ := ih _ (Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨m, hm, by omega⟩))
        {m ∈ S | m ≤ o ∨ b ≤ m} (h.mono (Finset.filter_subset _ _)) rfl
      obtain ⟨v, hv⟩ := ih _ (Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨d, hd, by omega⟩))
        {m ∈ S | m ≤ b} (h.mono (Finset.filter_subset _ _)) rfl
      exact glue h hz ho hb hzo (by omega) hmin h₀ h₁ hu hv

private def pt (y : ℕ → ℝ) (m : ℕ) : ℝ × ℝ := (m, y m)

/-- The scaled height of the line through the points at `a` and `c` over `q`. -/
private def over (y : ℕ → ℝ) (a c : ℕ) (q : ℝ × ℝ) : ℝ :=
  ((c : ℝ) - q.1) * y a + (q.1 - (a : ℝ)) * y c - ((c : ℝ) - a) * q.2

private theorem over_eq_zero {y : ℕ → ℝ} {a c : ℕ} {q : ℝ × ℝ}
    (hq : q ∈ SimpleGraph.Segment (pt y a) (pt y c)) : over y a c q = 0 := by
  obtain ⟨t, -, -, h₁, h₂⟩ := hq
  simp only [pt] at h₁ h₂
  unfold over
  rw [h₁, h₂]
  ring

private theorem abscissa {y : ℕ → ℝ} {a c : ℕ} (hac : a < c) {q : ℝ × ℝ}
    (hq : q ∈ SimpleGraph.Segment (pt y a) (pt y c)) : (a : ℝ) ≤ q.1 ∧ q.1 ≤ c := by
  obtain ⟨t, h₀, h₁, h, -⟩ := hq
  have : (a : ℝ) < c := by exact_mod_cast hac
  simp only [pt] at h
  constructor <;> nlinarith

/-- Two edges with nested spans, where inner endpoints strictly inside the outer span lie on the
same strict side (`0 < σ * bend`) of the outer chord, meet only at a shared endpoint. -/
private theorem nested {y : ℕ → ℝ} {a b c d : ℕ} {q : ℝ × ℝ} {σ : ℝ} (hab : a ≤ b) (hbd : b < d)
    (hdc : d ≤ c) (hne : a < b ∨ d < c) (hσ : ∀ m, a < m → m < c → (m = b ∨ m = d) →
      0 < σ * bend y a m c)
    (h₁ : q ∈ SimpleGraph.Segment (pt y a) (pt y c))
    (h₂ : q ∈ SimpleGraph.Segment (pt y b) (pt y d)) :
    ∃ m, q = pt y m ∧ (m = a ∨ m = c) ∧ (m = b ∨ m = d) := by
  have h₀ := over_eq_zero h₁
  obtain ⟨t, ht₀, ht₁, e₁, e₂⟩ := h₂
  simp only [pt] at e₁ e₂
  have key : (1 - t) * bend y a b c + t * bend y a d c = 0 := by
    rw [← h₀]
    unfold over bend
    rw [e₁, e₂]
    ring
  have hB : a < b ∨ bend y a b c = 0 := by
    rcases hab.lt_or_eq with h | rfl
    · exact .inl h
    · right; unfold bend; ring
  have hD : d < c ∨ bend y a d c = 0 := by
    rcases hdc.lt_or_eq with h | rfl
    · exact .inl h
    · right; unfold bend; ring
  have key' : (1 - t) * (σ * bend y a b c) + t * (σ * bend y a d c) = 0 := by
    linear_combination σ * key
  rcases hab.lt_or_eq with h | rfl
  · have hb := hσ b h (by omega) (.inl rfl)
    have hd : 0 ≤ σ * bend y a d c := by
      rcases hD with hd | hd
      · exact (hσ d (by omega) hd (.inr rfl)).le
      · simp [hd]
    have h₃ : t = 1 := by
      have := mul_nonneg ht₀ hd
      have h₄ := mul_nonneg (sub_nonneg.mpr ht₁) hb.le
      have h₅ : (1 - t) * (σ * bend y a b c) = 0 := by linarith
      rcases mul_eq_zero.mp h₅ with h₅ | h₅ <;> linarith
    subst h₃
    refine ⟨d, Prod.ext (by simp only [pt]; linarith) (by simp only [pt]; linarith), .inr ?_,
      .inr rfl⟩
    by_contra hdc'
    have := hσ d (by omega) (by omega) (.inr rfl)
    linarith
  · have hdc' : d < c := by omega
    have hd := hσ d (by omega) hdc' (.inr rfl)
    have h₃ : t = 0 := by
      have h₄ : bend y a a c = 0 := by unfold bend; ring
      rw [h₄, mul_zero, mul_zero, zero_add] at key'
      rcases mul_eq_zero.mp key' with h₅ | h₅ <;> linarith
    subst h₃
    exact ⟨a, Prod.ext (by simp only [pt]; linarith) (by simp only [pt]; linarith), .inl rfl,
      .inl rfl⟩

/-- Interleaved edges on opposite pages are disjoint. -/
private theorem interleaved {y : ℕ → ℝ} {a b c d : ℕ} {q : ℝ × ℝ} {σ : ℝ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (h₃ : 0 < σ * bend y a b c) (h₄ : 0 < -σ * bend y b c d)
    (h₁ : q ∈ SimpleGraph.Segment (pt y a) (pt y c))
    (h₂ : q ∈ SimpleGraph.Segment (pt y b) (pt y d)) : False := by
  have e₁ := over_eq_zero h₁
  have e₂ := over_eq_zero h₂
  have hb := (abscissa (by omega) h₂).1
  have hc := (abscissa (by omega) h₁).2
  have ab : (a : ℝ) < b := by exact_mod_cast hab
  have bc : (b : ℝ) < c := by exact_mod_cast hbc
  have cd : (c : ℝ) < d := by exact_mod_cast hcd
  have key : ((c : ℝ) - q.1) * (((d : ℝ) - b) * (σ * bend y a b c)) +
      (q.1 - (b : ℝ)) * (((c : ℝ) - a) * (-σ * bend y b c d)) = 0 := by
    have : ((c : ℝ) - b) * σ * (((d : ℝ) - b) * over y a c q - ((c : ℝ) - a) * over y b d q) =
        0 := by rw [e₁, e₂]; ring
    rw [← this]
    unfold over bend
    ring
  have h₅ := mul_pos (show (0 : ℝ) < (d : ℝ) - b by linarith) h₃
  have h₆ := mul_pos (show (0 : ℝ) < (c : ℝ) - a by linarith) h₄
  have h₇ := mul_nonneg (sub_nonneg.mpr hc) h₅.le
  have h₈ := mul_nonneg (sub_nonneg.mpr hb) h₆.le
  have h₉ : (c : ℝ) - q.1 = 0 := by
    have : ((c : ℝ) - q.1) * (((d : ℝ) - b) * (σ * bend y a b c)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right h₅.ne'
  have h₁₀ : q.1 - (b : ℝ) = 0 := by
    have : (q.1 - (b : ℝ)) * (((c : ℝ) - a) * (-σ * bend y b c d)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right h₆.ne'
  linarith

/-- Edges of the book: consecutive positions and chords of the two pages. -/
private def Leaf (P : Bool → ℕ → ℕ → Prop) (a c : ℕ) : Prop := a < c ∧ (a + 1 = c ∨ ∃ s, P s a c)

private theorem leaf_ordered (h : Book S P) {y : ℕ → ℝ} (hy : Drawn S P y) {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (h₁ : Leaf P a c) (h₂ : Leaf P b d)
    (hne : ¬(a = b ∧ c = d)) (hle : c ≤ b ∨ (a ≤ b ∧ d ≤ c) ∨ (a < b ∧ b < c ∧ c < d))
    {q : ℝ × ℝ} (hq₁ : q ∈ SimpleGraph.Segment (pt y a) (pt y c))
    (hq₂ : q ∈ SimpleGraph.Segment (pt y b) (pt y d)) :
    ∃ m, q = pt y m ∧ (m = a ∨ m = c) ∧ (m = b ∨ m = d) := by
  obtain ⟨hac, h₁⟩ := h₁
  obtain ⟨hbd, h₂⟩ := h₂
  rcases hle with hcb | ⟨hab, hdc⟩ | ⟨hab, hbc, hcd⟩
  · have hc' := (abscissa hac hq₁).2
    have hb' := (abscissa hbd hq₂).1
    have hcb' : (c : ℝ) ≤ b := by exact_mod_cast hcb
    have e : (c : ℝ) = b := by linarith
    obtain rfl : c = b := by exact_mod_cast e
    have hac' : (a : ℝ) < c := by exact_mod_cast hac
    have hx : q.1 = c := by linarith
    refine ⟨c, Prod.ext hx ?_, .inr rfl, .inl rfl⟩
    have h₃ := over_eq_zero hq₁
    unfold over at h₃
    rw [hx] at h₃
    have h₄ : ((c : ℝ) - a) * (y c - q.2) = 0 := by linear_combination h₃
    have := (mul_eq_zero.mp h₄).resolve_left (by linarith)
    simp only [pt]
    linarith
  · obtain ⟨s, hs⟩ := h₁.resolve_left (by omega)
    refine nested (σ := sg s) hab hbd hdc (by omega) (fun m h₃ h₄ h₅ => ?_) hq₁ hq₂
    have hm : m ∈ S := by rcases h₅ with rfl | rfl <;> assumption
    exact hy s a ha m hm c hc h₃ h₄ hs
  · obtain ⟨s, hs⟩ := h₁.resolve_left (by omega)
    obtain ⟨t, ht⟩ := h₂.resolve_left (by omega)
    have hst : t = !s := by
      have : t ≠ s := by
        rintro rfl
        exact h.cross t a ha b hb c hc d hd hab hbc hcd hs ht
      revert this
      cases s <;> cases t <;> simp
    subst hst
    have h₃ := hy s a ha b hb c hc hab hbc hs
    have h₄ := hy _ b hb c hc d hd hbc hcd ht
    rw [sg_not] at h₄
    exact (interleaved hab hbc hcd h₃ h₄ hq₁ hq₂).elim

private theorem leaf_meet (h : Book S P) {y : ℕ → ℝ} (hy : Drawn S P y) {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (h₁ : Leaf P a c) (h₂ : Leaf P b d)
    (hne : ¬(a = b ∧ c = d)) {q : ℝ × ℝ} (hq₁ : q ∈ SimpleGraph.Segment (pt y a) (pt y c))
    (hq₂ : q ∈ SimpleGraph.Segment (pt y b) (pt y d)) :
    ∃ m, q = pt y m ∧ (m = a ∨ m = c) ∧ (m = b ∨ m = d) := by
  by_cases hle : c ≤ b ∨ (a ≤ b ∧ d ≤ c) ∨ (a < b ∧ b < c ∧ c < d)
  · exact leaf_ordered h hy ha hb hc hd h₁ h₂ hne hle hq₁ hq₂
  · have := h₁.1
    have := h₂.1
    obtain ⟨m, e, h₃, h₄⟩ := leaf_ordered h hy hb ha hd hc h₂ h₁ (by omega) (by omega) hq₂ hq₁
    exact ⟨m, e, h₄, h₃⟩

private theorem segment_symm (p q : ℝ × ℝ) : SimpleGraph.Segment p q = SimpleGraph.Segment q p := by
  have (p q : ℝ × ℝ) : SimpleGraph.Segment p q ⊆ SimpleGraph.Segment q p := by
    rintro x ⟨t, h₀, h₁, e₁, e₂⟩
    exact ⟨1 - t, by linarith, by linarith, by rw [e₁]; ring, by rw [e₂]; ring⟩
  exact Set.Subset.antisymm (this p q) (this q p)

/-- **Books are planar.** If every edge joins consecutive positions or is a chord of one of two
non-crossing pages, then the graph has a straight-line drawing. -/
private theorem planar_of_book {n : ℕ} {G : SimpleGraph (Fin n)} (f : Equiv.Perm (Fin n))
    (h : Book (Finset.range n) P)
    (hG : ∀ i j : Fin n, i < j → G.Adj (f i) (f j) → Leaf P i j) : G.IsPlanar := by
  obtain ⟨y, hy⟩ := exists_drawn _ h
  have key (v w : Fin n) (hvw : G.Adj v w) : ∃ a c : ℕ, a ∈ Finset.range n ∧ c ∈ Finset.range n ∧
      Leaf P a c ∧ SimpleGraph.Segment (pt y (f.symm v)) (pt y (f.symm w)) =
        SimpleGraph.Segment (pt y a) (pt y c) ∧
      ((a = (f.symm v).val ∧ c = (f.symm w).val) ∨ (a = (f.symm w).val ∧ c = (f.symm v).val)) := by
    have hne : f.symm v ≠ f.symm w := f.symm.injective.ne hvw.ne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨_, _, by simp, by simp, hG _ _ hlt (by simpa using hvw), rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, by simp, by simp, hG _ _ hlt (by simpa using hvw.symm), segment_symm _ _,
        .inr ⟨rfl, rfl⟩⟩
  have inj : Function.Injective fun v : Fin n => pt y (f.symm v) := by
    intro v w e
    have : ((f.symm v).val : ℝ) = (f.symm w).val := congrArg Prod.fst e
    exact f.symm.injective (Fin.ext (by exact_mod_cast this))
  refine .inr ⟨fun v => pt y (f.symm v), inj, fun v w hvw => inj.ne hvw.ne, ?_⟩
  rintro v w x z hvw hxz hne q ⟨hq₁, hq₂⟩
  obtain ⟨a, c, ha, hc, h₁, e₁, hv⟩ := key v w hvw
  obtain ⟨b, d, hb, hd, h₂, e₂, hx⟩ := key x z hxz
  dsimp only at hq₁ hq₂
  rw [e₁] at hq₁
  rw [e₂] at hq₂
  have inj' {u t : Fin n} (e : (f.symm u).val = (f.symm t).val) : u = t :=
    f.symm.injective (Fin.ext e)
  obtain ⟨m, rfl, hm₁, hm₂⟩ := leaf_meet h hy ha hb hc hd h₁ h₂ (by
    rintro ⟨rfl, rfl⟩
    apply hne
    rcases hv with ⟨hv, hv'⟩ | ⟨hv, hv'⟩ <;> rcases hx with ⟨hx, hx'⟩ | ⟨hx, hx'⟩
    · rw [inj' (hv.symm.trans hx), inj' (hv'.symm.trans hx')]
    · rw [inj' (hv.symm.trans hx), inj' (hv'.symm.trans hx'), Set.pair_comm]
    · rw [inj' (hv.symm.trans hx), inj' (hv'.symm.trans hx'), Set.pair_comm]
    · rw [inj' (hv.symm.trans hx), inj' (hv'.symm.trans hx')]) hq₁ hq₂
  constructor
  · rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hm₁ with rfl | rfl <;> simp
  · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hm₂ with rfl | rfl <;> simp

/-! ### Crossing parity -/

private abbrev Pt := ℝ × ℝ

/-- Twice the signed area of the triangle `p q r`. -/
private def area (p q r : Pt) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private theorem area_swap (p q r : Pt) : area q p r = -area p q r := by
  unfold area
  ring

open Classical in
private noncomputable def bit (A : Prop) : ZMod 2 := if A then 1 else 0

private theorem bit_true {A : Prop} (h : A) : bit A = 1 := by simp [bit, h]
private theorem bit_false {A : Prop} (h : ¬A) : bit A = 0 := by simp [bit, h]

private theorem two : (2 : ZMod 2) = 0 := by decide

private theorem bit_congr {A B : Prop} (h : A ↔ B) : bit A + bit B = 0 := by
  rw [propext h, ← two_mul, two, zero_mul]

private theorem bit_or {A B : Prop} (h : A → ¬B) : bit A + bit B = bit (A ∨ B) := by
  by_cases hA : A <;> by_cases hB : B <;> simp_all [bit]

/-- Indicator in `ZMod 2` that `r.1` lies in the half-open x-interval of `p q` (left-closed,
right-open) and `r` lies strictly below the left-to-right oriented segment (`area < 0`). -/
private noncomputable def hit (r p q : Pt) : ZMod 2 :=
  bit ((p.1 ≤ r.1 ∧ r.1 < q.1 ∧ area p q r < 0) ∨ (q.1 ≤ r.1 ∧ r.1 < p.1 ∧ area q p r < 0))

/-- Whether `p` is above the segment `s t`, with the matching convention at the two ends. -/
private noncomputable def top (s t p : Pt) : ZMod 2 :=
  bit ((s.1 < p.1 ∧ p.1 ≤ t.1 ∧ 0 < area s t p) ∨ (t.1 < p.1 ∧ p.1 ≤ s.1 ∧ 0 < area t s p))

private theorem hit_symm (r p q : Pt) : hit r p q = hit r q p := by
  unfold hit
  rw [or_comm]

private theorem top_symm (s t p : Pt) : top s t p = top t s p := by
  unfold top
  rw [or_comm]

private def Apart (s t p q : Pt) : Prop :=
  ∀ x ∈ SimpleGraph.Segment s t, x ∉ SimpleGraph.Segment p q

private theorem Apart.symm {s t p q : Pt} (h : Apart s t p q) : Apart p q s t :=
  fun x h₁ h₂ => h x h₂ h₁

private theorem left_mem (s t : Pt) : s ∈ SimpleGraph.Segment s t :=
  ⟨0, le_rfl, zero_le_one, by simp, by simp⟩

private theorem segment_swap {s t x : Pt} (h : x ∈ SimpleGraph.Segment s t) :
    x ∈ SimpleGraph.Segment t s := by
  obtain ⟨r, h₀, h₁, e₁, e₂⟩ := h
  exact ⟨1 - r, by linarith, by linarith, by rw [e₁]; ring, by rw [e₂]; ring⟩

private theorem Apart.swap_left {s t p q : Pt} (h : Apart s t p q) : Apart t s p q :=
  fun x h₁ => h x (segment_swap h₁)

private theorem Apart.swap_right {s t p q : Pt} (h : Apart s t p q) : Apart s t q p :=
  fun x h₁ h₂ => h x h₁ (segment_swap h₂)

/-- A segment within the strip of `p q` and apart from `p q` stays on one side of it. -/
private theorem same_side {s t p q : Pt} (h : Apart s t p q) (hpq : p.1 < q.1) (h₁ : p.1 ≤ s.1)
    (h₂ : s.1 ≤ q.1) (h₃ : p.1 ≤ t.1) (h₄ : t.1 ≤ q.1) : 0 < area p q s * area p q t := by
  have on (x : Pt) (hx : x ∈ SimpleGraph.Segment s t) (hp : p.1 ≤ x.1) (hq : x.1 ≤ q.1) :
      area p q x ≠ 0 := by
    intro h₀
    have hne : q.1 - p.1 ≠ 0 := by linarith
    refine h x hx ⟨(x.1 - p.1) / (q.1 - p.1), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith), ?_, ?_⟩
    · field_simp
      ring
    · unfold area at h₀
      field_simp
      linear_combination h₀
  by_contra hneg
  have hs := on s (left_mem s t) h₁ h₂
  have hle : area p q s * area p q t ≤ 0 := not_lt.mp hneg
  have hd : area p q s - area p q t ≠ 0 := by
    intro e
    have : area p q s = area p q t := by linarith
    rw [← this] at hle
    exact hs (by nlinarith)
  let r := area p q s / (area p q s - area p q t)
  have hr : r * (area p q s - area p q t) = area p q s := div_mul_cancel₀ _ hd
  have hr₀ : 0 ≤ r := by
    have : 0 ≤ r * (area p q s - area p q t) * (area p q s - area p q t) := by
      rw [hr]
      nlinarith [sq_nonneg (area p q s)]
    have h₂ : 0 < (area p q s - area p q t) * (area p q s - area p q t) :=
      mul_self_pos.mpr hd
    nlinarith
  have hr₁ : r ≤ 1 := by
    have : 0 ≤ (1 - r) * (area p q s - area p q t) * (area p q s - area p q t) := by
      rw [sub_mul, hr]
      nlinarith [sq_nonneg (area p q t)]
    have h₂ : 0 < (area p q s - area p q t) * (area p q s - area p q t) :=
      mul_self_pos.mpr hd
    nlinarith
  refine on (s.1 + r * (t.1 - s.1), s.2 + r * (t.2 - s.2)) ⟨r, hr₀, hr₁, rfl, rfl⟩ ?_ ?_ ?_
  · dsimp only
    nlinarith
  · dsimp only
    nlinarith
  · unfold area at hr ⊢
    linear_combination -hr

private theorem sub_segment {s t x u : Pt} (hx : x ∈ SimpleGraph.Segment s t)
    (hu : u ∈ SimpleGraph.Segment s x) : u ∈ SimpleGraph.Segment s t := by
  obtain ⟨a, ha₀, ha₁, h₁, h₂⟩ := hx
  obtain ⟨b, hb₀, hb₁, h₃, h₄⟩ := hu
  refine ⟨b * a, mul_nonneg hb₀ ha₀, by nlinarith, ?_, ?_⟩
  · rw [h₃, h₁]; ring
  · rw [h₄, h₂]; ring

private theorem parity_ordered {s t p q : Pt} (h : Apart s t p q) (hst : s.1 ≤ t.1)
    (hpq : p.1 ≤ q.1) : hit s p q + hit t p q + top s t p + top s t q = 0 := by
  have hh (r : Pt) : hit r p q = bit (p.1 ≤ r.1 ∧ r.1 < q.1 ∧ area p q r < 0) := by
    unfold hit
    congr 1
    exact propext (or_iff_left fun ⟨h₁, h₂, _⟩ => by linarith)
  have ht (r : Pt) : top s t r = bit (s.1 < r.1 ∧ r.1 ≤ t.1 ∧ 0 < area s t r) := by
    unfold top
    congr 1
    exact propext (or_iff_left fun ⟨h₁, h₂, _⟩ => by linarith)
  rw [hh, hh, ht, ht]
  -- the point of `s t` with a given abscissa
  have cross (z : Pt) (h₁ : s.1 < t.1) (h₂ : s.1 ≤ z.1) (h₃ : z.1 ≤ t.1) :
      ∃ r ∈ SimpleGraph.Segment s t, r.1 = z.1 ∧ area s t z = (t.1 - s.1) * (z.2 - r.2) := by
    have hne : t.1 - s.1 ≠ 0 := by linarith
    refine ⟨(z.1, s.2 + (z.1 - s.1) / (t.1 - s.1) * (t.2 - s.2)), ⟨(z.1 - s.1) / (t.1 - s.1),
      div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith), ?_,
      rfl⟩, rfl, ?_⟩
    · field_simp
      ring
    · unfold area
      field_simp
      ring
  rcases le_or_gt p.1 s.1 with h₁ | h₁
  · rcases lt_or_ge t.1 q.1 with h₂ | h₂
    · have hs := same_side h (by linarith) h₁ (by linarith) (by linarith) h₂.le
      rw [bit_false (A := s.1 < p.1 ∧ _) (fun h => by linarith [h.1]),
        bit_false (A := s.1 < q.1 ∧ _) (fun h => by linarith [h.2.1]), add_zero, add_zero]
      refine bit_congr ⟨fun ⟨_, _, h₃⟩ => ⟨by linarith, h₂, ?_⟩,
        fun ⟨_, _, h₃⟩ => ⟨h₁, by linarith, ?_⟩⟩ <;> nlinarith
    · rcases lt_or_ge s.1 q.1 with h₃ | h₃
      · obtain ⟨r, hr, hr₁, hr₂⟩ := cross q (by linarith) h₃.le h₂
        have hs := same_side (t := r) (fun x hx => h x (sub_segment hr hx)) (by linarith) h₁ h₃.le
          (by linarith) hr₁.le
        have e : area p q r = (q.1 - p.1) * (r.2 - q.2) := by
          unfold area
          rw [hr₁]
          ring
        rw [e] at hs
        have a₁ : 0 < q.1 - p.1 := by linarith
        have a₂ : 0 < t.1 - s.1 := by linarith
        have hs' : 0 < area p q s * (r.2 - q.2) := by
          by_contra hn
          have := mul_nonneg a₁.le (neg_nonneg.mpr (not_lt.mp hn))
          nlinarith
        rw [bit_false (A := s.1 < p.1 ∧ _) (fun h => by linarith [h.1]),
          bit_false (A := p.1 ≤ t.1 ∧ _) (fun h => by linarith [h.2.1]), add_zero, add_zero, hr₂]
        refine bit_congr ⟨fun ⟨_, _, h₄⟩ => ⟨h₃, h₂, mul_pos a₂ ?_⟩,
          fun ⟨_, _, h₄⟩ => ⟨h₁, h₃, ?_⟩⟩
        · by_contra hn
          nlinarith
        · have := (pos_iff_pos_of_mul_pos h₄).mp a₂
          by_contra hn
          nlinarith
      · rw [bit_false (A := s.1 < p.1 ∧ _) (fun h => by linarith [h.1]),
          bit_false (A := p.1 ≤ t.1 ∧ _) (fun h => by linarith [h.2.1]),
          bit_false (A := p.1 ≤ s.1 ∧ _) (fun h => by linarith [h.2.1]),
          bit_false (A := s.1 < q.1 ∧ _) (fun h => by linarith [h.1])]
        simp
  · rw [bit_false (A := p.1 ≤ s.1 ∧ _) (fun h => by linarith [h.1]), zero_add]
    rcases lt_or_ge t.1 p.1 with h₂ | h₂
    · rw [bit_false (A := s.1 < p.1 ∧ _) (fun h => by linarith [h.2.1]),
        bit_false (A := p.1 ≤ t.1 ∧ _) (fun h => by linarith [h.1]),
        bit_false (A := s.1 < q.1 ∧ _) (fun h => by linarith [h.2.1])]
      simp
    · rcases lt_or_ge t.1 q.1 with h₃ | h₃
      · obtain ⟨r, hr, hr₁, hr₂⟩ := cross p (by linarith) h₁.le h₂
        have hs := same_side (s := t) (t := r)
          (fun x hx => h x (segment_swap (sub_segment (segment_swap hr) hx))) (by linarith) h₂
          h₃.le hr₁.ge (by linarith)
        have e : area p q r = (q.1 - p.1) * (r.2 - p.2) := by
          unfold area
          rw [hr₁]
          ring
        rw [e] at hs
        have a₁ : 0 < q.1 - p.1 := by linarith
        have a₂ : 0 < t.1 - s.1 := by linarith
        have hs' : 0 < area p q t * (r.2 - p.2) := by
          by_contra hn
          have := mul_nonneg a₁.le (neg_nonneg.mpr (not_lt.mp hn))
          nlinarith
        rw [bit_false (A := s.1 < q.1 ∧ _) (fun h => by linarith [h.2.1]), add_zero, hr₂]
        refine bit_congr ⟨fun ⟨_, _, h₄⟩ => ⟨h₁, h₂, mul_pos a₂ ?_⟩,
          fun ⟨_, _, h₄⟩ => ⟨h₂, h₃, ?_⟩⟩
        · by_contra hn
          nlinarith
        · have := (pos_iff_pos_of_mul_pos h₄).mp a₂
          by_contra hn
          nlinarith
      · have hs := same_side h.symm (by linarith) h₁.le h₂ (by linarith) h₃
        rw [bit_false (A := p.1 ≤ t.1 ∧ _) (fun h => by linarith [h.2.1]), zero_add]
        refine bit_congr ⟨fun ⟨_, _, h₄⟩ => ⟨by linarith, h₃, ?_⟩,
          fun ⟨_, _, h₄⟩ => ⟨h₁, h₂, ?_⟩⟩
        · exact (pos_iff_pos_of_mul_pos hs).mp h₄
        · exact (pos_iff_pos_of_mul_pos hs).mpr h₄

/-- **Parity balance.** For disjoint segments `s t` and `p q`, the crossings of `p q` with the
upward rays from `s` and `t` balance the ends of `p q` above `s t`. -/
private theorem parity {s t p q : Pt} (h : Apart s t p q) :
    hit s p q + hit t p q + top s t p + top s t q = 0 := by
  rcases le_total s.1 t.1 with hst | hst <;> rcases le_total p.1 q.1 with hpq | hpq
  · exact parity_ordered h hst hpq
  · have := parity_ordered h.swap_right hst hpq
    rw [hit_symm s, hit_symm t] at this
    linear_combination this
  · have := parity_ordered h.swap_left hst hpq
    rw [top_symm t, top_symm t] at this
    linear_combination this
  · have := parity_ordered h.swap_left.swap_right hst hpq
    rw [top_symm t, top_symm t, hit_symm s, hit_symm t] at this
    linear_combination this

private noncomputable def mid (p q : Pt) : Pt := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

private theorem mid_symm (p q : Pt) : mid p q = mid q p := by
  unfold mid
  rw [add_comm p.1, add_comm p.2]

private theorem mid_mem (p q : Pt) : mid p q ∈ SimpleGraph.Segment p q :=
  ⟨1 / 2, by norm_num, by norm_num, by simp only [mid]; ring, by simp only [mid]; ring⟩

/-- The direction from `o` to `u` points right, or straight down. -/
private def Right (o u : Pt) : Prop := o.1 < u.1 ∨ (o.1 = u.1 ∧ u.2 < o.2)

private theorem fork_pos {o u v : Pt} (h : 0 < area o u v) :
    hit (mid o u) o v + top o (mid o u) v + (hit (mid o v) o u + top o (mid o v) u) =
      bit (Right o u ↔ Right o v) := by
  have e₁ : area o v (mid o u) = -area o u v / 2 := by unfold area mid; ring
  have e₂ : area v o (mid o u) = area o u v / 2 := by unfold area mid; ring
  have e₃ : area o (mid o u) v = area o u v / 2 := by unfold area mid; ring
  have e₄ : area (mid o u) o v = -area o u v / 2 := by unfold area mid; ring
  have e₅ : area o u (mid o v) = area o u v / 2 := by unfold area mid; ring
  have e₆ : area u o (mid o v) = -area o u v / 2 := by unfold area mid; ring
  have e₇ : area o (mid o v) u = -area o u v / 2 := by unfold area mid; ring
  have e₈ : area (mid o v) o u = area o u v / 2 := by unfold area mid; ring
  have h₁ : hit (mid o u) o v + top o (mid o u) v = bit (o.1 ≤ u.1 ∧ o.1 < v.1) := by
    unfold hit top
    rw [e₁, e₂, e₃, e₄, bit_or]
    · congr 1
      simp only [mid, eq_iff_iff]
      constructor
      · rintro ((h | h) | (h | h)) <;> constructor <;> linarith [h.1, h.2.1, h.2.2]
      · rintro ⟨h₁, h₂⟩
        rcases lt_or_ge ((o.1 + u.1) / 2) v.1 with h₃ | h₃
        · exact .inl (.inl ⟨by linarith, h₃, by linarith⟩)
        · exact .inr (.inl ⟨h₂, h₃, by linarith⟩)
    · simp only [mid]
      rintro (h | h) (h' | h') <;> linarith [h.1, h.2.1, h.2.2, h'.1, h'.2.1, h'.2.2]
  have h₂ : hit (mid o v) o u + top o (mid o v) u = bit (u.1 ≤ o.1 ∧ v.1 < o.1) := by
    unfold hit top
    rw [e₅, e₆, e₇, e₈, bit_or]
    · congr 1
      simp only [mid, eq_iff_iff]
      constructor
      · rintro ((h | h) | (h | h)) <;> constructor <;> linarith [h.1, h.2.1, h.2.2]
      · rintro ⟨h₁, h₂⟩
        rcases lt_or_ge ((o.1 + v.1) / 2) u.1 with h₃ | h₃
        · exact .inr (.inr ⟨h₃, h₁, by linarith⟩)
        · exact .inl (.inr ⟨h₃, by linarith, by linarith⟩)
    · simp only [mid]
      rintro (h | h) (h' | h') <;> linarith [h.1, h.2.1, h.2.2, h'.1, h'.2.1, h'.2.2]
  rw [h₁, h₂, bit_or fun h h' => by linarith [h.1, h.2, h'.1, h'.2]]
  congr 1
  unfold area at h
  unfold Right
  rw [eq_iff_iff]
  rcases lt_trichotomy u.1 o.1 with hu | hu | hu <;>
    rcases lt_trichotomy v.1 o.1 with hv | hv | hv
  · simp [hu.le, hv, hu.not_gt, hv.not_gt, hu.ne', hv.ne']
  · have : v.2 < o.2 := by
      rw [hv] at h
      nlinarith
    simp [hu.not_gt, hu.ne', hv, this, hu.not_ge]
  · simp [hu.not_ge, hu.not_gt, hv, hv.not_gt, hu.ne']
  · have : ¬u.2 < o.2 := by
      rw [hu] at h
      intro hn
      nlinarith
    simp [hu, hv, hv.not_gt, hv.ne', this]
  · rw [hu, hv] at h
    linarith
  · have : u.2 < o.2 := by
      rw [hu] at h
      nlinarith
    simp [hu, hv, this]
  · simp [hu, hu.not_ge, hv.not_gt, hv.ne', hv]
  · have : ¬v.2 < o.2 := by
      rw [hv] at h
      intro hn
      nlinarith
    simp [hu, hv, hu.not_ge, this]
  · simp [hu, hv, hu.le]

/-- Two edges leaving `o` see each other above exactly once when they leave on the same side. -/
private theorem fork {o u v : Pt} (hu : u ≠ o) (hv : v ≠ o)
    (h : ∀ x ∈ SimpleGraph.Segment o u, x ∈ SimpleGraph.Segment o v → x = o) :
    hit (mid o u) o v + top o (mid o u) v + (hit (mid o v) o u + top o (mid o v) u) =
      bit (Right o u ↔ Right o v) := by
  have e : area o v u = -area o u v := by unfold area; ring
  rcases lt_trichotomy (area o u v) 0 with h₀ | h₀ | h₀
  · rw [add_comm, fork_pos (by linarith)]
    congr 1
    exact propext iff_comm
  · -- collinear edges leave in opposite directions
    have right_mem (p q : Pt) : q ∈ SimpleGraph.Segment p q :=
      ⟨1, zero_le_one, le_rfl, by ring, by ring⟩
    -- a common ray would put the nearer end on the other edge
    have ray (p q : Pt) (r : ℝ) (hr : 0 ≤ r) (hp : p ≠ o) (hq : q ≠ o)
        (e₁ : q.1 - o.1 = r * (p.1 - o.1)) (e₂ : q.2 - o.2 = r * (p.2 - o.2))
        (hpq : ∀ x ∈ SimpleGraph.Segment o p, x ∈ SimpleGraph.Segment o q → x = o) : False := by
      rcases le_or_gt r 1 with h₁ | h₁
      · exact hq (hpq q ⟨r, hr, h₁, by linarith, by linarith⟩ (right_mem _ _))
      · refine hp (hpq p (right_mem _ _) ⟨1 / r, by positivity,
          (div_le_one (by linarith)).mpr h₁.le, ?_, ?_⟩)
        · rw [e₁]; field_simp; ring
        · rw [e₂]; field_simp; ring
    unfold area at h₀
    have opp : ¬(Right o u ↔ Right o v) := by
      intro hR
      unfold Right at hR
      rcases lt_trichotomy u.1 o.1 with hu₁ | hu₁ | hu₁
      · have hne : u.1 - o.1 ≠ 0 := by linarith
        have hv₁ : v.1 ≤ o.1 := by
          by_contra hn
          simp [hu₁.not_gt, hu₁.ne', not_le.mp hn] at hR
        refine ray u v ((v.1 - o.1) / (u.1 - o.1))
          (div_nonneg_of_nonpos (by linarith) (by linarith)) hu hv ?_ ?_ h
        · field_simp
        · field_simp
          linear_combination h₀
      · have hu₂ : u.2 - o.2 ≠ 0 := fun h' => hu (Prod.ext hu₁ (by linarith))
        have hv₁ : v.1 = o.1 := by
          have : (u.2 - o.2) * (v.1 - o.1) = 0 := by
            rw [hu₁] at h₀
            linarith
          linarith [(mul_eq_zero.mp this).resolve_left hu₂]
        have hv₂ : v.2 - o.2 ≠ 0 := fun h' => hv (Prod.ext hv₁ (by linarith))
        simp only [hu₁, hv₁, lt_irrefl, true_and, false_or] at hR
        refine ray u v ((v.2 - o.2) / (u.2 - o.2)) ?_ hu hv ?_ ?_ h
        · rcases lt_or_gt_of_ne hu₂ with h₁ | h₁
          · exact div_nonneg_of_nonpos (by linarith [hR.mp (by linarith)]) h₁.le
          · refine div_nonneg ?_ h₁.le
            by_contra hn
            linarith [hR.mpr (by linarith)]
        · rw [hu₁, hv₁]; ring
        · field_simp
      · have hne : u.1 - o.1 ≠ 0 := by linarith
        have hv₁ : o.1 ≤ v.1 := by
          rcases hR.mp (.inl hu₁) with h₁ | h₁
          · exact h₁.le
          · exact h₁.1.le
        refine ray u v ((v.1 - o.1) / (u.1 - o.1))
          (div_nonneg (by linarith) (by linarith)) hu hv ?_ ?_ h
        · field_simp
        · field_simp
          linear_combination h₀
    rw [bit_false opp]
    have e₁ : area o v (mid o u) = 0 := by unfold area mid; linear_combination -h₀ / 2
    have e₂ : area v o (mid o u) = 0 := by unfold area mid; linear_combination h₀ / 2
    have e₃ : area o (mid o u) v = 0 := by unfold area mid; linear_combination h₀ / 2
    have e₄ : area (mid o u) o v = 0 := by unfold area mid; linear_combination -h₀ / 2
    have e₅ : area o u (mid o v) = 0 := by unfold area mid; linear_combination h₀ / 2
    have e₆ : area u o (mid o v) = 0 := by unfold area mid; linear_combination -h₀ / 2
    have e₇ : area o (mid o v) u = 0 := by unfold area mid; linear_combination -h₀ / 2
    have e₈ : area (mid o v) o u = 0 := by unfold area mid; linear_combination h₀ / 2
    simp [hit, top, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, bit]
  · exact fork_pos h₀

/-- The crossing parity of the path `q a, …, q b` with the upward ray from `r`. -/
private noncomputable def run (q : ℕ → Pt) (a b : ℕ) (r : Pt) : ZMod 2 :=
  ∑ i ∈ Finset.Ico a b, hit r (q i) (q (i + 1))

private theorem run_succ {q : ℕ → Pt} {a b : ℕ} (h : a ≤ b) (r : Pt) :
    run q a (b + 1) r = run q a b r + hit r (q b) (q (b + 1)) :=
  Finset.sum_Ico_succ_top h _

private theorem run_head {q : ℕ → Pt} {a b : ℕ} (h : a < b) (r : Pt) :
    run q a b r = hit r (q a) (q (a + 1)) + run q (a + 1) b r :=
  Finset.sum_eq_sum_Ico_succ_bot h _

private theorem run_add {q : ℕ → Pt} {a b c : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c) (r : Pt) :
    run q a b r + run q b c r = run q a c r :=
  Finset.sum_Ico_consecutive _ h₁ h₂

private theorem run_parity {q : ℕ → Pt} {s t : Pt} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → Apart s t (q i) (q (i + 1))) :
    run q a b t = run q a b s + top s t (q a) + top s t (q b) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [run, Finset.Ico_self, Finset.sum_empty]
    linear_combination -top s t (q a) * two
  | succ b hab ih =>
    rw [run_succ hab, run_succ hab, ih fun i h₁ h₂ => h i h₁ (by omega)]
    linear_combination parity (h b hab (by omega)) -
      (top s t (q (b + 1)) + hit s (q b) (q (b + 1))) * two

/-- The crossing parity of a path closed by the edge between its ends. -/
private noncomputable def loop (q : ℕ → Pt) (a b : ℕ) (r : Pt) : ZMod 2 :=
  run q a b r + hit r (q a) (q b)

private theorem loop_const {q : ℕ → Pt} {s t : Pt} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → Apart s t (q i) (q (i + 1))) (h' : Apart s t (q a) (q b)) :
    loop q a b t = loop q a b s := by
  unfold loop
  rw [run_parity hab h]
  linear_combination parity h' - hit s (q a) (q b) * two

private theorem loop_walk {q : ℕ → Pt} {a b i j : ℕ} (hab : a ≤ b) (hij : i ≤ j)
    (h : ∀ k, i ≤ k → k < j → (∀ l, a ≤ l → l < b → Apart (q k) (q (k + 1)) (q l) (q (l + 1))) ∧
      Apart (q k) (q (k + 1)) (q a) (q b)) : loop q a b (q j) = loop q a b (q i) := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    obtain ⟨h₁, h₂⟩ := h j hij (by omega)
    rw [loop_const hab h₁ h₂, ih fun k h₁ h₂ => h k h₁ (by omega)]

/-- A polygonal chart (representing a closed `n`-gon for `n ≥ 3`) with periodic vertex
coordinates `q` and symmetric edge relation `E`. -/
private structure Chart (n : ℕ) (q : ℕ → Pt) (E : ℕ → ℕ → Prop) : Prop where
  per : ∀ i, q (i + n) = q i
  inj : ∀ i j, q i = q j → i % n = j % n
  symm : ∀ i j, E i j → E j i
  wrap : ∀ i j, E i (j + n) ↔ E i j
  step : ∀ i, E i (i + 1)
  meet : ∀ i j k l, E i j → E k l → i % n ≠ k % n → i % n ≠ l % n →
    ∀ x ∈ SimpleGraph.Segment (q i) (q j), x ∈ SimpleGraph.Segment (q k) (q l) →
      x = q j ∧ (j % n = k % n ∨ j % n = l % n)

variable {n : ℕ} {q : ℕ → Pt} {E : ℕ → ℕ → Prop}

private theorem mod_ne {i j : ℕ} (h₁ : i < j) (h₂ : j < i + n) : i % n ≠ j % n := by
  intro h
  have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h₁.le).mp h)
  omega

private theorem Chart.half (h : Chart n q E) {i j k l : ℕ} (hij : E i j) (hkl : E k l)
    (hne : i % n ≠ j % n) (h₁ : i % n ≠ k % n) (h₂ : i % n ≠ l % n) :
    Apart (q i) (mid (q i) (q j)) (q k) (q l) := by
  intro x hx hx'
  obtain ⟨rfl, -⟩ := h.meet i j k l hij hkl h₁ h₂ x (sub_segment (mid_mem _ _) hx) hx'
  obtain ⟨t, ht₀, ht₁, e₁, e₂⟩ := hx
  apply hne
  apply h.inj
  simp only [mid] at e₁ e₂
  have h₃ : ((q j).1 - (q i).1) * (1 - t / 2) = 0 := by linear_combination e₁
  have h₄ : ((q j).2 - (q i).2) * (1 - t / 2) = 0 := by linear_combination e₂
  have h₅ : 1 - t / 2 ≠ 0 := by linarith
  exact Prod.ext (by linarith [(mul_eq_zero.mp h₃).resolve_right h₅])
    (by linarith [(mul_eq_zero.mp h₄).resolve_right h₅])

private theorem Chart.full (h : Chart n q E) {i j k l : ℕ} (hij : E i j) (hkl : E k l)
    (h₁ : i % n ≠ k % n) (h₂ : i % n ≠ l % n) (h₃ : j % n ≠ k % n) (h₄ : j % n ≠ l % n) :
    Apart (q i) (q j) (q k) (q l) := fun x hx hx' => by
  obtain ⟨-, h | h⟩ := h.meet i j k l hij hkl h₁ h₂ x hx hx'
  · exact h₃ h
  · exact h₄ h

private theorem Chart.fork (h : Chart n q E) {o u v : ℕ} (hu : E o u) (hv : E o v)
    (hou : o % n ≠ u % n) (hov : o % n ≠ v % n) (huv : u % n ≠ v % n) :
    hit (mid (q o) (q u)) (q o) (q v) + top (q o) (mid (q o) (q u)) (q v) +
      (hit (mid (q o) (q v)) (q o) (q u) + top (q o) (mid (q o) (q v)) (q u)) =
      bit (Right (q o) (q u) ↔ Right (q o) (q v)) := by
  refine HamiltonianCircuitMaximalPlanar.fork (fun e => hou (h.inj _ _ e).symm)
    (fun e => hov (h.inj _ _ e).symm) fun x hx hx' => ?_
  exact (h.meet u o v o (h.symm _ _ hu) (h.symm _ _ hv) huv hou.symm x (segment_swap hx)
    (segment_swap hx')).1

/-- **Theta-curve parity.** For two polygon arcs and a chord sharing endpoints, the three
`ZMod 2` winding/betweenness indicators sum to `1`. -/
private theorem Chart.theta (h : Chart n q E) {a c e : ℕ} (hac : a + 1 < c) (hce : c < e)
    (he : e + 1 = a + n) (hE : E a c) :
    loop q c (e + 1) (mid (q a) (q (a + 1))) + loop q a c (mid (q a) (q e)) +
      run q a (e + 1) (mid (q a) (q c)) = 1 := by
  have hqe : q (e + 1) = q a := by rw [he, h.per]
  have hEe : E a e := h.symm _ _ ((h.wrap _ _).mp (he ▸ h.step e))
  have n₁ : a % n ≠ (a + 1) % n := mod_ne (by omega) (by omega)
  have n₂ : a % n ≠ e % n := mod_ne (by omega) (by omega)
  have n₃ : a % n ≠ c % n := mod_ne (by omega) (by omega)
  have t₁ := run_parity (q := q) (s := q a) (t := mid (q a) (q (a + 1))) hce.le fun i h₁ h₂ =>
    h.half (h.step a) (h.step i) n₁ (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))
  have t₂ := run_parity (q := q) (s := q a) (t := mid (q a) (q e)) hac.le fun i h₁ h₂ =>
    h.half hEe (h.step i) n₂ (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))
  have t₃ := run_parity (q := q) (s := q a) (t := mid (q a) (q c)) hac.le fun i h₁ h₂ =>
    h.half hE (h.step i) n₃ (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))
  have t₄ := run_parity (q := q) (s := q a) (t := mid (q a) (q c)) hce.le fun i h₁ h₂ =>
    h.half hE (h.step i) n₃ (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))
  have f₁ := h.fork (h.step a) hEe n₁ n₂ (mod_ne (by omega) (by omega))
  have f₂ := h.fork (h.step a) hE n₁ n₃ (mod_ne (by omega) (by omega))
  have f₃ := h.fork hEe hE n₂ n₃ (mod_ne (by omega) (by omega)).symm
  have hb (A B C : Prop) : bit (A ↔ B) + bit (A ↔ C) + bit (B ↔ C) = 1 := by
    by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;>
      simp [bit, hA, hB, hC, one_add_one_eq_two, two]
  have hb := hb (Right (q a) (q (a + 1))) (Right (q a) (q e)) (Right (q a) (q c))
  rw [← run_add (show a ≤ c by omega) (show c ≤ e + 1 by omega)]
  unfold loop
  rw [run_succ hce.le, run_succ hce.le, run_head (show a < c by omega),
    run_head (show a < c by omega), hqe, hit_symm _ (q e), hit_symm _ (q e), hit_symm _ (q c)]
  linear_combination t₁ + t₂ + t₃ + t₄ + f₁ + f₂ + f₃ + hb +
    (run q c e (q a) + run q (a + 1) c (q a) + top (q a) (mid (q a) (q c)) (q c)) * two

/-- **Interleaved chords lie on opposite sides of the polygon.** -/
private theorem Chart.opposite (h : Chart n q E) {a b c d : ℕ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hda : d < a + n) (hac : E a c) (hbd : E b d) :
    run q a (a + n) (mid (q a) (q c)) + run q a (a + n) (mid (q b) (q d)) = 1 := by
  obtain ⟨e, he⟩ : ∃ e, e + 1 = a + n := ⟨a + n - 1, by omega⟩
  have hqe : q (e + 1) = q a := by rw [he, h.per]
  have hEe : E e a := (h.wrap _ _).mp (he ▸ h.step e)
  have hce : E c (e + 1) := he ▸ (h.wrap _ _).mpr (h.symm _ _ hac)
  have k₁ : loop q a c (mid (q b) (q d)) = loop q a c (mid (q a) (q e)) := by
    have s₁ : loop q a c (mid (q d) (q b)) = loop q a c (q d) :=
      loop_const (by omega) (fun i h₁ h₂ => h.half (h.symm _ _ hbd) (h.step i)
        (mod_ne (by omega) (by omega)).symm (mod_ne (by omega) (by omega)).symm
        (mod_ne (by omega) (by omega)).symm)
        (h.half (h.symm _ _ hbd) hac (mod_ne (by omega) (by omega)).symm
          (mod_ne (by omega) (by omega)).symm (mod_ne (by omega) (by omega)).symm)
    have s₂ : loop q a c (q e) = loop q a c (q d) :=
      loop_walk (by omega) (by omega) fun k h₁ h₂ => ⟨fun l h₃ h₄ =>
        h.full (h.step k) (h.step l) (mod_ne (by omega) (by omega)).symm
          (mod_ne (by omega) (by omega)).symm (mod_ne (by omega) (by omega)).symm
          (mod_ne (by omega) (by omega)).symm,
        h.full (h.step k) hac (mod_ne (by omega) (by omega)).symm
          (mod_ne (by omega) (by omega)).symm (mod_ne (by omega) (by omega)).symm
          (mod_ne (by omega) (by omega)).symm⟩
    have s₃ : loop q a c (mid (q e) (q a)) = loop q a c (q e) :=
      loop_const (by omega) (fun i h₁ h₂ => h.half hEe (h.step i)
        (mod_ne (by omega) (by omega)).symm (mod_ne (by omega) (by omega)).symm
        (mod_ne (by omega) (by omega)).symm)
        (h.half hEe hac (mod_ne (by omega) (by omega)).symm
          (mod_ne (by omega) (by omega)).symm (mod_ne (by omega) (by omega)).symm)
    rw [mid_symm (q b), mid_symm (q a), s₁, s₃, s₂]
  have k₂ : loop q c (e + 1) (mid (q b) (q d)) = loop q c (e + 1) (mid (q a) (q (a + 1))) := by
    have s₁ : loop q c (e + 1) (mid (q b) (q d)) = loop q c (e + 1) (q b) :=
      loop_const (by omega) (fun i h₁ h₂ => h.half hbd (h.step i)
        (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))
        (mod_ne (by omega) (by omega)))
        (h.half hbd hce (mod_ne (by omega) (by omega))
          (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega)))
    have s₂ : loop q c (e + 1) (q b) = loop q c (e + 1) (q (a + 1)) :=
      loop_walk (by omega) (by omega) fun k h₁ h₂ => ⟨fun l h₃ h₄ =>
        h.full (h.step k) (h.step l) (mod_ne (by omega) (by omega))
          (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))
          (mod_ne (by omega) (by omega)),
        h.full (h.step k) hce (mod_ne (by omega) (by omega))
          (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))
          (mod_ne (by omega) (by omega))⟩
    have s₃ : loop q c (e + 1) (mid (q (a + 1)) (q a)) = loop q c (e + 1) (q (a + 1)) :=
      loop_const (by omega) (fun i h₁ h₂ => h.half (h.symm _ _ (h.step a)) (h.step i)
        (mod_ne (by omega) (by omega)).symm (mod_ne (by omega) (by omega))
        (mod_ne (by omega) (by omega)))
        (h.half (h.symm _ _ (h.step a)) hce (mod_ne (by omega) (by omega)).symm
          (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega)))
    rw [mid_symm (q a), s₁, s₃, s₂]
  have t := h.theta (show a + 1 < c by omega) (show c < e by omega) he hac
  rw [← k₁, ← k₂, he] at t
  rw [← run_add (r := mid (q b) (q d)) (show a ≤ c by omega) (show c ≤ a + n by omega)]
  unfold loop at t
  rw [show q (a + n) = q a from h.per a, hit_symm _ (q c)] at t
  linear_combination t - hit (mid (q b) (q d)) (q a) (q c) * two

/-- The parity of the whole polygon does not depend on the first vertex. -/
private theorem run_rotate (hq : ∀ i, q (i + n) = q i) (a : ℕ) (r : Pt) :
    run q a (a + n) r = run q 0 n r := by
  have shift : run q n (a + n) r = run q 0 a r := by
    have h := Finset.sum_Ico_add' (fun i => hit r (q i) (q (i + 1))) 0 a n
    rw [zero_add] at h
    unfold run
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq, show i + n + 1 = i + 1 + n by omega, hq]
  have h₁ := run_add (q := q) (r := r) (Nat.zero_le a) (Nat.le_add_right a n)
  have h₂ := run_add (q := q) (r := r) (Nat.zero_le n) (Nat.le_add_left n a)
  linear_combination h₁ - h₂ + shift

/-! ### Hamiltonian tours and their pages -/

variable {G : SimpleGraph (Fin n)} {f : Equiv.Perm (Fin n)}

private def Tour (G : SimpleGraph (Fin n)) (f : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = (i.val + 1) % n → G.Adj (f i) (f j)

private theorem exists_tour (hn : 3 ≤ n) : G.IsHamiltonian ↔ ∃ f, Tour G f := by
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp; omega), Fintype.card_fin]
  have sub (i j : Fin n) : (j - i).val = 1 ↔ j.val = (i.val + 1) % n := by
    rcases lt_or_ge j i with h | h
    · rw [Fin.coe_sub_iff_lt.mpr h]
      rcases (by omega : i.val + 1 = n ∨ i.val + 1 < n) with h' | h'
      · rw [h', Nat.mod_self]
        omega
      · rw [Nat.mod_eq_of_lt h']
        omega
    · rw [Fin.sub_val_of_le h]
      rcases (by omega : i.val + 1 = n ∨ i.val + 1 < n) with h' | h'
      · rw [h', Nat.mod_self]
        omega
      · rw [Nat.mod_eq_of_lt h']
        omega
  constructor
  · rintro ⟨c⟩
    exact ⟨Equiv.ofBijective c (Finite.injective_iff_bijective.mp c.injective'), fun i j h =>
      c.toHom.map_rel' (SimpleGraph.cycleGraph_adj'.mpr (.inr ((sub i j).mpr h)))⟩
  · rintro ⟨e, he⟩
    refine ⟨⟨⟨e, fun {i j} h => ?_⟩, e.injective⟩⟩
    rcases SimpleGraph.cycleGraph_adj'.mp h with h | h
    · exact (he j i ((sub j i).mp h)).symm
    · exact he i j ((sub i j).mp h)

/-- A drawing, read along a tour. -/
private theorem chart_of_drawing (hn : 0 < n) (hf : Tour G f) {g : Fin n → Pt}
    (hg : Function.Injective g)
    (hG : ∀ ⦃v w x y⦄, G.Adj v w → G.Adj x y → ({v, w} : Set (Fin n)) ≠ {x, y} →
      SimpleGraph.Segment (g v) (g w) ∩ SimpleGraph.Segment (g x) (g y) ⊆
        ({g v, g w} : Set (ℝ × ℝ)) ∩ {g x, g y}) :
    Chart n (fun i => g (f ⟨i % n, Nat.mod_lt _ hn⟩))
      (fun i j => G.Adj (f ⟨i % n, Nat.mod_lt _ hn⟩) (f ⟨j % n, Nat.mod_lt _ hn⟩)) := by
  have inj {i j : ℕ} (h : f ⟨i % n, Nat.mod_lt _ hn⟩ = f ⟨j % n, Nat.mod_lt _ hn⟩) :
      i % n = j % n := congrArg Fin.val (f.injective h)
  refine ⟨fun i => by simp, fun i j h => inj (hg h), fun i j h => h.symm, fun i j => by simp,
    fun i => hf _ _ (by simp), fun i j k l hij hkl h₁ h₂ x hx hx' => ?_⟩
  obtain ⟨h₃, h₄⟩ := hG hij hkl (fun e => by
    have : f ⟨i % n, Nat.mod_lt _ hn⟩ ∈ ({f ⟨k % n, Nat.mod_lt _ hn⟩, f ⟨l % n, Nat.mod_lt _ hn⟩} :
        Set (Fin n)) := e ▸ Set.mem_insert _ _
    rcases this with h | h
    · exact h₁ (inj h)
    · exact h₂ (inj h)) ⟨hx, hx'⟩
  rcases h₃ with rfl | rfl
  · rcases h₄ with h | h
    · exact (h₁ (inj (hg h))).elim
    · exact (h₂ (inj (hg h))).elim
  · refine ⟨rfl, ?_⟩
    rcases h₄ with h | h
    · exact .inl (inj (hg h))
    · exact .inr (inj (hg h))

/-- **The pages of a planar graph with a Hamiltonian tour.** The chords inside and outside the
tour form two pages without crossings. -/
private theorem exists_book (hn : 3 ≤ n) (hf : Tour G f) (hG : G.IsPlanar) :
    ∃ P : Bool → ℕ → ℕ → Prop, Book (Finset.range n) P ∧
      (∀ s i j, P s i j → i + 2 ≤ j ∧ ∃ (hi : i < n) (hj : j < n), G.Adj (f ⟨i, hi⟩) (f ⟨j, hj⟩)) ∧
      ∀ i j : Fin n, i < j → G.Adj (f i) (f j) → Leaf P i j := by
  have hn₀ : 0 < n := by omega
  obtain ⟨g, hg, -, hG⟩ := hG.resolve_left (not_not.mpr ⟨⟨0, hn₀⟩⟩)
  have h := chart_of_drawing hn₀ hf hg hG
  let q : ℕ → Pt := fun i => g (f ⟨i % n, Nat.mod_lt _ hn₀⟩)
  let color (i j : ℕ) : ZMod 2 := run q 0 n (mid (q i) (q j))
  refine ⟨fun s i j => (i + 2 ≤ j ∧ ∃ (hi : i < n) (hj : j < n), G.Adj (f ⟨i, hi⟩) (f ⟨j, hj⟩)) ∧
    (color i j = 1 ↔ s = true), ⟨?_, ?_⟩, fun s i j h => h.1, fun i j hij hadj => ⟨hij, ?_⟩⟩
  · rintro s a - b - c - d - hab hbc hcd ⟨⟨-, ha, hc, h₁⟩, e₁⟩ ⟨⟨-, hb, hd, h₂⟩, e₂⟩
    have key := h.opposite hab hbc hcd (by omega)
      (by simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] using h₁)
      (by simpa [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] using h₂)
    rw [run_rotate h.per, run_rotate h.per] at key
    change color a c + color b d = 1 at key
    have e := e₁.trans e₂.symm
    revert key e
    generalize color a c = x
    generalize color b d = y
    revert x y
    decide
  · rintro a - b - c - hab hbc ⟨-, h₁⟩ ⟨-, h₂⟩
    exact absurd (h₂.mp (h₁.mpr rfl)) (by simp)
  · by_cases hj : i.val + 1 = j.val
    · exact .inl hj
    · refine .inr ⟨decide (color i j = 1), ⟨by omega, i.isLt, j.isLt, hadj⟩, by simp⟩

/-! ### Maximality -/

/-- Every chord `a c` of a page, and the closing side of the tour, has a third vertex `b` between
its ends such that `a b` and `b c` are sides of the tour or chords of the same page. -/
private def Apex (n : ℕ) (P : Bool → ℕ → ℕ → Prop) : Prop :=
  ∀ s a c, (P s a c ∨ (a = 0 ∧ c + 1 = n)) →
    ∃ b, a < b ∧ b < c ∧ (a + 1 = b ∨ P s a b) ∧ (b + 1 = c ∨ P s b c)

/-- The two pages of a tour of `G`. -/
private structure Pages (G : SimpleGraph (Fin n)) (f : Equiv.Perm (Fin n))
    (P : Bool → ℕ → ℕ → Prop) : Prop where
  book : Book (Finset.range n) P
  chord : ∀ s i j, P s i j →
    i + 2 ≤ j ∧ ∃ (hi : i < n) (hj : j < n), G.Adj (f ⟨i, hi⟩) (f ⟨j, hj⟩)
  cover : ∀ i j : Fin n, i < j → G.Adj (f i) (f j) → Leaf P i j

open Classical in
/-- A page with the closing side of the tour. -/
private noncomputable def page (n : ℕ) (P : Bool → ℕ → ℕ → Prop) (s : Bool) : Finset (ℕ × ℕ) :=
  {e ∈ Finset.range n ×ˢ Finset.range n | P s e.1 e.2 ∨ (e.1 = 0 ∧ e.2 + 1 = n)}

private theorem card_page {P : Bool → ℕ → ℕ → Prop} (hP : ∀ s i j, P s i j → i + 2 ≤ j)
    (hA : Apex n P) (s : Bool) (k : ℕ) : ∀ a c, c ≤ a + k → a + 2 ≤ c → (a, c) ∈ page n P s →
      c ≤ a + 1 + {e ∈ page n P s | a ≤ e.1 ∧ e.2 ≤ c}.card := by
  classical
  induction k with
  | zero => intro a c h₁ h₂; omega
  | succ k ih =>
    intro a c hk h₂ hac
    simp only [page, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hac
    obtain ⟨b, hab, hbc, h₃, h₄⟩ := hA s a c hac.2
    have part (i j : ℕ) (hi : i < n) (hj : j < n) (hij : j ≤ i + k) (h : i + 1 = j ∨ P s i j) :
        j ≤ i + 1 + {e ∈ page n P s | i ≤ e.1 ∧ e.2 ≤ j}.card := by
      rcases h with h | h
      · omega
      · exact ih i j hij (hP s i j h) (by simp [page, hi, hj, h])
    have h₅ := part a b hac.1.1 (by omega) (by omega) h₃
    have h₆ := part b c (by omega) hac.1.2 (by omega) h₄
    have hdisj : Disjoint {e ∈ page n P s | a ≤ e.1 ∧ e.2 ≤ b}
        {e ∈ page n P s | b ≤ e.1 ∧ e.2 ≤ c} := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_filter, page]
      rintro ⟨i, j⟩ ⟨⟨-, h⟩, h₇, h₈⟩ ⟨-, h₉, -⟩
      dsimp only at *
      rcases h with h | h
      · have := hP s i j h
        omega
      · omega
    have hnot : (a, c) ∉ {e ∈ page n P s | a ≤ e.1 ∧ e.2 ≤ b} ∪
        {e ∈ page n P s | b ≤ e.1 ∧ e.2 ≤ c} := by
      simp only [Finset.mem_union, Finset.mem_filter]
      omega
    have hsub : insert (a, c) ({e ∈ page n P s | a ≤ e.1 ∧ e.2 ≤ b} ∪
        {e ∈ page n P s | b ≤ e.1 ∧ e.2 ≤ c}) ⊆ {e ∈ page n P s | a ≤ e.1 ∧ e.2 ≤ c} := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter] at he ⊢
      rcases he with rfl | he | he
      · exact ⟨by simp [page, hac.1, hac.2], le_rfl, le_rfl⟩
      · exact ⟨he.1, he.2.1, by omega⟩
      · exact ⟨he.1, by omega, he.2.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj] at this
    omega

open Classical in
/-- Pages with apexes carry the edges of a triangulation. -/
private theorem edges_ge {P : Bool → ℕ → ℕ → Prop} (hn : 3 ≤ n) (hf : Tour G f) (h : Pages G f P)
    (hA : Apex n P) : 3 * n ≤ G.edgeFinset.card + 6 := by
  have hP (s : Bool) (i j : ℕ) (hs : P s i j) : i + 2 ≤ j := (h.chord s i j hs).1
  have cp (s : Bool) : n ≤ (page n P s).card + 2 := by
    have h₁ := card_page hP hA s n 0 (n - 1) (by omega) (by omega) (by simp [page]; omega)
    have h₂ := Finset.card_filter_le (page n P s) fun e => 0 ≤ e.1 ∧ e.2 ≤ n - 1
    omega
  let sides : Finset (ℕ × ℕ) := (Finset.range (n - 1)).image fun i => (i, i + 1)
  have hsides : sides.card = n - 1 := by
    rw [Finset.card_image_of_injective _ fun i j h => congrArg Prod.fst h, Finset.card_range]
  have hinter : (page n P true ∩ page n P false).card ≤ 1 := by
    refine Finset.card_le_one_iff_subset_singleton.mpr ⟨(0, n - 1), fun e he => ?_⟩
    simp only [page, Finset.mem_inter, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at he
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, -, h₄⟩ := he
    have outer (h : e.1 = 0 ∧ e.2 + 1 = n) : e ∈ ({(0, n - 1)} : Finset (ℕ × ℕ)) :=
      Finset.mem_singleton.mpr (Prod.ext h.1 (by simp only; omega))
    rcases h₃ with h₃ | h₃
    · rcases h₄ with h₄ | h₄
      · have := hP _ _ _ h₃
        exact (h.book.disj e.1 (by simp [h₁]) (e.1 + 1) (by simp; omega) e.2 (by simp [h₂])
          (by omega) (by omega) h₃ h₄).elim
      · exact outer h₄
    · exact outer h₃
  have hdisj : Disjoint sides (page n P true ∪ page n P false) := by
    rw [Finset.disjoint_left]
    simp only [sides, Finset.mem_image, Finset.mem_union, page, Finset.mem_filter]
    rintro _ ⟨i, -, rfl⟩ (⟨-, h₁ | h₁⟩ | ⟨-, h₁ | h₁⟩)
    · have := hP _ _ _ h₁
      omega
    · omega
    · have := hP _ _ _ h₁
      omega
    · omega
  have hall : (sides ∪ (page n P true ∪ page n P false)).card ≤ G.edgeFinset.card := by
    have key : ∀ e ∈ sides ∪ (page n P true ∪ page n P false), e.1 < e.2 ∧
        ∃ (hi : e.1 < n) (hj : e.2 < n), G.Adj (f ⟨e.1, hi⟩) (f ⟨e.2, hj⟩) := by
      have hp (s : Bool) (e : ℕ × ℕ) (he : e ∈ page n P s) : e.1 < e.2 ∧
          ∃ (hi : e.1 < n) (hj : e.2 < n), G.Adj (f ⟨e.1, hi⟩) (f ⟨e.2, hj⟩) := by
        simp only [page, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at he
        rcases he.2 with he' | he'
        · obtain ⟨h₁, h₂⟩ := h.chord s _ _ he'
          exact ⟨by omega, h₂⟩
        · exact ⟨by omega, he.1.1, he.1.2, (hf _ _ (by simp [he'.1, he'.2])).symm⟩
      intro e he
      simp only [Finset.mem_union] at he
      rcases he with he | he | he
      · simp only [sides, Finset.mem_image, Finset.mem_range] at he
        obtain ⟨i, hi, rfl⟩ := he
        exact ⟨by simp, by omega, by omega,
          hf _ _ (by simp [Nat.mod_eq_of_lt (by omega : i + 1 < n)])⟩
      · exact hp _ e he
      · exact hp _ e he
    refine Finset.card_le_card_of_injOn
      (fun e => if he : e.1 < n ∧ e.2 < n then s(f ⟨e.1, he.1⟩, f ⟨e.2, he.2⟩)
        else s(f ⟨0, by omega⟩, f ⟨0, by omega⟩))
      (fun e he => ?_) fun e he e' he' heq => ?_
    · obtain ⟨-, hi, hj, h₁⟩ := key e he
      simpa [hi, hj] using h₁
    · obtain ⟨h₀, hi, hj, h₁⟩ := key e he
      obtain ⟨h₀', hi', hj', h₁'⟩ := key e' he'
      simp only [hi, hj, hi', hj', and_self, dite_true, Sym2.eq_iff, f.injective.eq_iff,
        Fin.mk.injEq] at heq
      exact Prod.ext (by omega) (by omega)
  rw [Finset.card_union_of_disjoint hdisj] at hall
  have := Finset.card_union_add_card_inter (page n P true) (page n P false)
  have := cp true
  have := cp false
  omega

/-- **Pages with apexes are maximal.** By Euler's bound no further edge fits. -/
private theorem maximal_of_apex {P : Bool → ℕ → ℕ → Prop} (hn : 3 ≤ n) (hf : Tour G f)
    (h : Pages G f P) (hA : Apex n P) {u v : Fin n} (huv : u ≠ v) (hadj : ¬G.Adj u v) :
    ¬(G ⊔ SimpleGraph.edge u v).IsPlanar := by
  classical
  intro hplanar
  have h₁ := (SimpleGraph.IsPlanar.degree_sum_bounds _ hplanar (by simpa using hn)).1
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, Fintype.card_fin] at h₁
  have h₂ : G.edgeFinset.card < (G ⊔ SimpleGraph.edge u v).edgeFinset.card :=
    Finset.card_lt_card (SimpleGraph.edgeFinset_ssubset_edgeFinset.mpr
      (SimpleGraph.lt_sup_edge _ _ _ huv hadj))
  have h₃ := edges_ge hn hf h hA
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at h₁ h₂ h₃
  omega

/-- In a maximal planar graph every absent chord crosses a chord of each page. -/
private theorem crossed_of_maximal {P : Bool → ℕ → ℕ → Prop} (h : Pages G f P)
    (hmax : ∀ u v : Fin n, u ≠ v → ¬G.Adj u v → ¬(G ⊔ SimpleGraph.edge u v).IsPlanar)
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < n) (hout : ¬(i = 0 ∧ j + 1 = n)) (hP : ∀ s, ¬P s i j)
    (s : Bool) :
    ∃ p q, P s p q ∧ ((p < i ∧ i < q ∧ q < j) ∨ (i < p ∧ p < j ∧ j < q)) := by
  by_contra hno
  push Not at hno
  have hi : i < n := by omega
  have hadj : ¬G.Adj (f ⟨i, hi⟩) (f ⟨j, hj⟩) := fun hadj => by
    rcases (h.cover ⟨i, hi⟩ ⟨j, hj⟩ (by simp only [Fin.mk_lt_mk]; omega) hadj).2 with h' | ⟨t, h'⟩
    · dsimp only at h'
      omega
    · exact hP t h'
  refine hmax _ _ (f.injective.ne (by simp only [ne_eq, Fin.mk.injEq]; omega)) hadj
    (planar_of_book (P := fun t p q => P t p q ∨ (t = s ∧ p = i ∧ q = j)) f ⟨?_, ?_⟩ ?_)
  · rintro t a ha b hb c hc d hd hab hbc hcd (h₁ | ⟨rfl, rfl, rfl⟩) (h₂ | ⟨h₂, rfl, rfl⟩)
    · exact h.book.cross t a ha b hb c hc d hd hab hbc hcd h₁ h₂
    · subst h₂
      exact absurd hbc ((hno a c h₁).1 hab |> fun h' => by omega)
    · exact absurd hcd ((hno b d h₂).2 hab |> fun h' => by omega)
    · omega
  · rintro a ha b hb c hc hab hbc (h₁ | ⟨rfl, rfl, rfl⟩) (h₂ | ⟨h₂, h₃, h₄⟩)
    · exact h.book.disj a ha b hb c hc hab hbc h₁ h₂
    · subst h₃ h₄
      exact hP _ h₁
    · exact hP _ h₂
    · cases h₂
  · intro a b hab hG'
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hG'
    rcases hG' with hG' | ⟨⟨h₁, h₂⟩ | ⟨h₁, h₂⟩, -⟩
    · obtain ⟨h₁, h₂ | ⟨t, h₂⟩⟩ := h.cover a b hab hG'
      · exact ⟨h₁, .inl h₂⟩
      · exact ⟨h₁, .inr ⟨t, .inl h₂⟩⟩
    · rw [f.injective h₁, f.injective h₂]
      exact ⟨by simp only; omega, .inr ⟨s, .inr ⟨rfl, rfl, rfl⟩⟩⟩
    · rw [f.injective h₁, f.injective h₂, Fin.mk_lt_mk] at hab
      omega

/-- **Maximal planar graphs have apexes.** Otherwise a face of a page has at least four corners,
yielding four boundary vertices whose two interleaving diagonals cannot both lie on the other
page, so one is absent from the graph. -/
private theorem apex_of_maximal {P : Bool → ℕ → ℕ → Prop} (hn : 3 ≤ n) (h : Pages G f P)
    (hmax : ∀ u v : Fin n, u ≠ v → ¬G.Adj u v → ¬(G ⊔ SimpleGraph.edge u v).IsPlanar) :
    Apex n P := by
  classical
  intro s a c hac
  have hac' : a + 2 ≤ c ∧ c < n ∧ ∀ p q, P s p q → q < n →
      ¬(p < a ∧ a < q ∧ q < c) ∧ ¬(a < p ∧ p < c ∧ c < q) := by
    rcases hac with hac | hac
    · obtain ⟨h₁, h₂, h₃, -⟩ := h.chord s a c hac
      refine ⟨h₁, h₃, fun p q hpq hq => ⟨fun h' => ?_, fun h' => ?_⟩⟩
      · exact h.book.cross s p (by simp; omega) a (by simp; omega) q (by simpa) c (by simpa) h'.1
          h'.2.1 h'.2.2 hpq hac
      · exact h.book.cross s a (by simp; omega) p (by simp; omega) c (by simpa) q (by simpa) h'.1
          h'.2.1 h'.2.2 hac hpq
    · exact ⟨by omega, by omega, fun p q _ hq => ⟨by omega, by omega⟩⟩
  obtain ⟨h₂, hc, hcross⟩ := hac'
  have lt (p q : ℕ) (hpq : P s p q) : p < q ∧ q < n := by
    obtain ⟨h₁, -, h₂, -⟩ := h.chord s p q hpq
    exact ⟨by omega, h₂⟩
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image
    {b ∈ Finset.Ioo a c | a + 1 = b ∨ P s a b} id ⟨a + 1, by simp; omega⟩
  simp only [Finset.mem_filter, Finset.mem_Ioo, id] at hb hbmax
  obtain ⟨⟨hab, hbc⟩, hb⟩ := hb
  refine ⟨b, hab, hbc, hb, ?_⟩
  by_contra hn'
  obtain ⟨d, hd, hdmin⟩ := Finset.exists_min_image
    {d ∈ Finset.Ioo b c | d + 1 = c ∨ P s d c} id ⟨c - 1, by
      simp only [Finset.mem_filter, Finset.mem_Ioo]
      omega⟩
  simp only [Finset.mem_filter, Finset.mem_Ioo, id] at hd hdmin
  obtain ⟨⟨hbd, hdc⟩, hd⟩ := hd
  have cr (p q r t : ℕ) (h₁ : p < q) (h₃ : q < r) (h₄ : r < t) (h₅ : P s p r) (h₆ : P s q t) :
      False := by
    have := (lt q t h₆).2
    exact h.book.cross s p (by simp; omega) q (by simp; omega) r (by simp; omega) t (by simpa)
      h₁ h₃ h₄ h₅ h₆
  have hbP (p : ℕ) (h₁ : a < p) (h₃ : p < b) : P s a b := hb.resolve_left (by omega)
  have had : ∃ t, P t a d := by
    by_contra hP
    push Not at hP
    obtain ⟨p, q, hpq, ⟨h₃, h₄, h₅⟩ | ⟨h₃, h₄, h₅⟩⟩ :=
      crossed_of_maximal h hmax (i := a) (j := d) (by omega) (by omega) (by omega) hP s
    · exact (hcross p q hpq (lt p q hpq).2).1 (by omega)
    · rcases lt_trichotomy q c with hqc | rfl | hqc
      · exact cr p d q c h₄ h₅ hqc hpq (hd.resolve_left (by omega))
      · rcases lt_trichotomy p b with hpb | rfl | hpb
        · exact cr a p b q h₃ hpb hbc (hbP p h₃ hpb) hpq
        · exact hn' (.inr hpq)
        · have := hdmin p ⟨⟨hpb, by omega⟩, .inr hpq⟩
          omega
      · exact (hcross p q hpq (lt p q hpq).2).2 (by omega)
  have hbc' : ∃ t, P t b c := by
    by_contra hP
    push Not at hP
    obtain ⟨p, q, hpq, ⟨h₃, h₄, h₅⟩ | ⟨h₃, h₄, h₅⟩⟩ :=
      crossed_of_maximal h hmax (i := b) (j := c) (by omega) (by omega) (by omega) hP s
    · rcases lt_trichotomy p a with hpa | rfl | hpa
      · exact (hcross p q hpq (lt p q hpq).2).1 (by omega)
      · have := hbmax q ⟨⟨by omega, h₅⟩, .inr hpq⟩
        omega
      · exact cr a p b q hpa h₃ h₄ (hbP p hpa h₃) hpq
    · exact (hcross p q hpq (lt p q hpq).2).2 (by omega)
  obtain ⟨t, ht⟩ := had
  obtain ⟨t', ht'⟩ := hbc'
  have e₁ : t ≠ s := by
    rintro rfl
    have := hbmax d ⟨⟨by omega, hdc⟩, .inr ht⟩
    omega
  have e₂ : t' ≠ s := by
    rintro rfl
    exact hn' (.inr ht')
  obtain rfl : t = t' := by
    revert e₁ e₂
    cases s <;> cases t <;> cases t' <;> simp
  exact h.book.cross t a (by simp; omega) b (by simp; omega) d (by simp; omega) c (by simpa) hab
    hbd hdc ht ht'

/-- **Certificates.** A graph is maximal planar and Hamiltonian exactly when some tour has two
pages with apexes. -/
private theorem maximal_hamiltonian_iff (hn : 3 ≤ n) :
    (G.IsPlanar ∧ ∀ u v : Fin n, u ≠ v → ¬G.Adj u v → ¬(G ⊔ SimpleGraph.edge u v).IsPlanar) ∧
      G.IsHamiltonian ↔ ∃ f P, Tour G f ∧ Pages G f P ∧ Apex n P := by
  rw [exists_tour hn]
  constructor
  · rintro ⟨⟨hG, hmax⟩, f, hf⟩
    obtain ⟨P, hB, hc, hl⟩ := exists_book hn hf hG
    have h : Pages G f P := ⟨hB, hc, hl⟩
    exact ⟨f, P, hf, h, apex_of_maximal hn h hmax⟩
  · rintro ⟨f, P, hf, h, hA⟩
    exact ⟨⟨planar_of_book f h.book h.cover, fun u v => maximal_of_apex hn hf h hA⟩, f, hf⟩

/-! ### Certificates as lists -/

open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)
open DominatingSetGirthNineHX85K14Free (Reads Test Link readsId readsConst testSimple)

private abbrev Rows := List (ℕ × ℕ)

/-- The numbered tour and its two pages. -/
private abbrev Cert := Rows × Rows × Rows

private def leaves (c : Cert) (s : Bool) : Rows := if s then c.2.1 else c.2.2

/-- For `0 < n`, the rows pair the numbers below `n` bijectively with the vertices below `n`
(requiring a row at `0`, so false for `n = 0`). -/
private def Numbering (n : ℕ) (T : Rows) : Prop :=
  (∃ r ∈ T, r.1 = 0) ∧ (∀ r ∈ T, r.1 < n ∧ r.2 < n) ∧
    (∀ r ∈ T, ∀ t ∈ T, (r.1 = t.1 → r.2 = t.2) ∧ (r.2 = t.2 → r.1 = t.1)) ∧
      ∀ r ∈ T, r.1 + 1 = n ∨ ∃ t ∈ T, r.1 + 1 = t.1

private def PageOk (n : ℕ) (es T M : Rows) : Prop :=
  (∀ e ∈ M, (∃ m ∈ T, e.1 < m.1 ∧ m.1 < e.2) ∧
    ∃ r ∈ T, ∃ t ∈ T, r.1 = e.1 ∧ t.1 = e.2 ∧ Link es r.2 t.2) ∧
  (∀ e ∈ M, ∀ g ∈ M, ¬(e.1 < g.1 ∧ g.1 < e.2 ∧ e.2 < g.2)) ∧
  ∀ r ∈ T, ∀ t ∈ T, ((r.1, t.1) ∈ M ∨ (r.1 = 0 ∧ t.1 + 1 = n)) →
    ∃ m ∈ T, r.1 < m.1 ∧ m.1 < t.1 ∧ (r.1 + 1 = m.1 ∨ (r.1, m.1) ∈ M) ∧
      (m.1 + 1 = t.1 ∨ (m.1, t.1) ∈ M)

private def Valid (n : ℕ) (es : Rows) (c : Cert) : Prop :=
  Numbering n c.1 ∧
  (∀ r ∈ c.1, ∀ t ∈ c.1, (r.1 + 1 = t.1 ∨ (r.1 + 1 = n ∧ t.1 = 0)) → Link es r.2 t.2) ∧
  (∀ r ∈ c.1, ∀ t ∈ c.1, r.1 < t.1 → Link es r.2 t.2 →
    r.1 + 1 = t.1 ∨ ((r.1, t.1) ∈ leaves c false ∨ (r.1, t.1) ∈ leaves c true)) ∧
  (∀ e ∈ leaves c true, ¬(e.1, e.2) ∈ leaves c false) ∧
  PageOk n es c.1 (leaves c false) ∧ PageOk n es c.1 (leaves c true)

private def Check (i : HamiltonianCycleUndirectedInstance) (c : Cert) : Prop :=
  2 < i.1 ∧ DominatingSet.WellFormed (i.1, i.2, i.1) ∧ Valid i.1 i.2 c

/-- The rows list the graph of `f`. -/
private def Lists (T : Rows) (f : Equiv.Perm (Fin n)) : Prop :=
  ∀ r : ℕ × ℕ, r ∈ T ↔ ∃ i : Fin n, r = (i.val, (f i).val)

private theorem Lists.all {T : Rows} (h : Lists T f) {Q : ℕ × ℕ → Prop} :
    (∀ r ∈ T, Q r) ↔ ∀ i : Fin n, Q (i.val, (f i).val) := by
  simp [h _]

private theorem Lists.ex {T : Rows} (h : Lists T f) {Q : ℕ × ℕ → Prop} :
    (∃ r ∈ T, Q r) ↔ ∃ i : Fin n, Q (i.val, (f i).val) := by
  simp [h _]

private theorem Numbering.exists_perm {T : Rows} (h : Numbering n T) :
    ∃ f : Equiv.Perm (Fin n), Lists T f := by
  obtain ⟨⟨r₀, hr₀, h₀⟩, hb, hi, hs⟩ := h
  have total : ∀ a, a < n → ∃ b, (a, b) ∈ T := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨r₀.2, by rwa [← h₀]⟩
    | succ a ih =>
      intro ha
      obtain ⟨b, hb'⟩ := ih (by omega)
      rcases hs _ hb' with h | ⟨t, ht, h⟩
      · exact absurd h (by simp only; omega)
      · exact ⟨t.2, by rwa [show a + 1 = t.1 from h]⟩
  choose g hg using fun i : Fin n => total i i.isLt
  let e : Fin n → Fin n := fun i => ⟨g i, (hb _ (hg i)).2⟩
  have inj : Function.Injective e := fun i j h =>
    Fin.ext ((hi _ (hg i) _ (hg j)).2 (congrArg Fin.val h))
  refine ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp inj), fun r => ⟨fun hr => ?_, ?_⟩⟩
  · exact ⟨⟨r.1, (hb r hr).1⟩, Prod.ext rfl ((hi _ hr _ (hg ⟨r.1, (hb r hr).1⟩)).1 rfl)⟩
  · rintro ⟨i, rfl⟩
    exact hg i

private theorem Lists.numbering {T : Rows} (hn : 0 < n) (h : Lists T f) : Numbering n T := by
  refine ⟨h.ex.mpr ⟨⟨0, hn⟩, rfl⟩, h.all.mpr fun i => ⟨i.isLt, (f i).isLt⟩,
    h.all.mpr fun i => h.all.mpr fun j => ⟨fun e => ?_, fun e => ?_⟩, h.all.mpr fun i => ?_⟩
  · rw [Fin.ext e]
  · exact congrArg Fin.val (f.injective (Fin.ext e))
  · by_cases hi : i.val + 1 = n
    · exact .inl hi
    · exact .inr (h.ex.mpr ⟨⟨i.val + 1, by omega⟩, rfl⟩)

private theorem link_iff {es : Rows} {i j : Fin n} :
    Link es i.val j.val ↔ (Graph (n, es)).Adj i j := by
  simp only [Link, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
    Fin.ext_iff]

private theorem next_iff {i j : Fin n} :
    j.val = (i.val + 1) % n ↔ i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0) := by
  rcases (by omega : i.val + 1 = n ∨ i.val + 1 < n) with h | h
  · rw [h, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt h]
    omega

private theorem pageOk_iff {es T M : Rows} (h : Lists T f) :
    PageOk n es T M ↔
      (∀ i j, (i, j) ∈ M → i + 2 ≤ j ∧
        ∃ (hi : i < n) (hj : j < n), (Graph (n, es)).Adj (f ⟨i, hi⟩) (f ⟨j, hj⟩)) ∧
      (∀ a b c d, a < b → b < c → c < d → (a, c) ∈ M → (b, d) ∉ M) ∧
      ∀ a c, ((a, c) ∈ M ∨ (a = 0 ∧ c + 1 = n)) →
        ∃ b, a < b ∧ b < c ∧ (a + 1 = b ∨ (a, b) ∈ M) ∧ (b + 1 = c ∨ (b, c) ∈ M) := by
  unfold PageOk
  simp only [h.all, h.ex, link_iff]
  have h₁ : (∀ e ∈ M, (∃ i : Fin n, e.1 < i.val ∧ i.val < e.2) ∧ ∃ i j : Fin n,
      i.val = e.1 ∧ j.val = e.2 ∧ (Graph (n, es)).Adj (f i) (f j)) ↔
      ∀ i j, (i, j) ∈ M → i + 2 ≤ j ∧
        ∃ (hi : i < n) (hj : j < n), (Graph (n, es)).Adj (f ⟨i, hi⟩) (f ⟨j, hj⟩) := by
    constructor
    · intro h i j hij
      obtain ⟨⟨m, hm₁, hm₂⟩, a, b, ha, hb, hab⟩ := h _ hij
      dsimp only at *
      subst ha hb
      exact ⟨by omega, a.isLt, b.isLt, hab⟩
    · rintro h ⟨i, j⟩ hij
      obtain ⟨h₁, hi, hj, hadj⟩ := h i j hij
      exact ⟨⟨⟨i + 1, by omega⟩, by simp only; omega, by simp only; omega⟩, _, _, rfl, rfl, hadj⟩
  refine (and_congr_left' h₁).trans (and_congr_right fun h₂ => and_congr ?_ ?_)
  · constructor
    · exact fun h a b c d h₃ h₄ h₅ hac hbd => h _ hac _ hbd ⟨h₃, h₄, h₅⟩
    · exact fun h e he g hg ⟨h₃, h₄, h₅⟩ => h _ _ _ _ h₃ h₄ h₅ he hg
  · constructor
    · intro h a c hac
      have hlt : a < n ∧ c < n := by
        rcases hac with hac | hac
        · obtain ⟨-, h₃, h₄, -⟩ := h₂ a c hac
          exact ⟨h₃, h₄⟩
        · omega
      obtain ⟨m, hm⟩ := h ⟨a, hlt.1⟩ ⟨c, hlt.2⟩ hac
      exact ⟨m, hm⟩
    · intro h a c hac
      obtain ⟨m, h₃, h₄, h₅⟩ := h a c hac
      exact ⟨⟨m, by omega⟩, h₃, h₄, h₅⟩

private theorem valid_iff {es : Rows} {c : Cert} (hn : 0 < n) (h : Lists c.1 f) :
    Valid n es c ↔ Tour (Graph (n, es)) f ∧
      Pages (Graph (n, es)) f (fun s i j => (i, j) ∈ leaves c s) ∧
      Apex n fun s i j => (i, j) ∈ leaves c s := by
  unfold Valid
  rw [pageOk_iff h, pageOk_iff h]
  simp only [h.all, link_iff, and_iff_right (h.numbering hn), ← next_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃, ⟨p₁, p₂, p₃⟩, q₁, q₂, q₃⟩
    refine ⟨h₁, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · rintro (_ | _) a - b - c' - d - hab hbc hcd
      · exact p₂ a b c' d hab hbc hcd
      · exact q₂ a b c' d hab hbc hcd
    · exact fun a _ b _ c' _ _ _ h => h₃ _ h
    · rintro (_ | _)
      · exact p₁
      · exact q₁
    · exact fun i j hij hadj => ⟨hij, (h₂ i j hij hadj).imp_right fun h => by
        rcases h with h | h
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩⟩
    · rintro (_ | _)
      · exact p₃
      · exact q₃
  · rintro ⟨h₁, ⟨⟨h₂, h₃⟩, h₄, h₅⟩, h₆⟩
    have cr (s : Bool) (a b c' d : ℕ) (hab : a < b) (hbc : b < c') (hcd : c' < d)
        (hac : (a, c') ∈ leaves c s) (hbd : (b, d) ∈ leaves c s) : False := by
      obtain ⟨-, -, hd, -⟩ := h₄ s b d hbd
      exact h₂ s a (by simp; omega) b (by simp; omega) c' (by simp; omega) d (by simpa) hab hbc hcd
        hac hbd
    refine ⟨h₁, fun i j hij hadj => (h₅ i j hij hadj).2.imp_right ?_, ?_,
      ⟨h₄ false, cr false, h₆ false⟩, h₄ true, cr true, h₆ true⟩
    · rintro ⟨_ | _, h⟩
      · exact .inl h
      · exact .inr h
    · rintro ⟨a, c'⟩ hac
      obtain ⟨h₇, ha, hc, -⟩ := h₄ true a c' hac
      exact h₃ a (by simpa) (a + 1) (by simp; omega) c' (by simpa) (by omega) (by omega) hac

/-! ### The polynomial-time check -/

section Tests

variable {X : Type} [BitstringEncoding X]

private theorem test_iff {P Q : X → Prop} (h : Test P) (he : ∀ x, P x ↔ Q x) : Test Q := by
  rwa [← show P = Q from funext fun x => propext (he x)]

private theorem test_imp {P Q : X → Prop} (hp : Test P) (hq : Test Q) :
    Test (fun x => P x → Q x) :=
  test_iff (hp.neg.either hq) fun _ => imp_iff_not_or.symm

private theorem succEqT {a b : X → ℕ} (ha : Reads a) (hb : Reads b) :
    Test (fun x => a x + 1 = b x) :=
  CodeGenerationUnfixedVariableLocationsFixedBound.Reads.addEq ha (readsConst 1) hb

private theorem memT {l : X → Rows} {u v : X → ℕ} (hl : Reads l) (hu : Reads u)
    (hv : Reads v) : Test (fun x => (u x, v x) ∈ l x) := by
  have e := (readsId (X := X × (ℕ × ℕ))).snd
  refine test_iff (hl.someEntry (R := fun x r => r.1 = u x ∧ r.2 = v x)
    ((e.fst.eq hu.weaken).both (e.snd.eq hv.weaken))) fun x => ⟨?_, fun h => ⟨_, h, rfl, rfl⟩⟩
  rintro ⟨⟨a, b⟩, h, h₁, h₂⟩
  simp only at h₁ h₂
  rwa [← h₁, ← h₂]

private theorem testNumbering {n : X → ℕ} {T : X → Rows} (hn : Reads n) (hT : Reads T) :
    Test (fun x => Numbering (n x) (T x)) := by
  have r := (readsId (X := X × (ℕ × ℕ))).snd
  have r' := (readsId (X := (X × (ℕ × ℕ)) × (ℕ × ℕ))).fst.snd
  have t := (readsId (X := (X × (ℕ × ℕ)) × (ℕ × ℕ))).snd
  have h₁ := hT.someEntry (R := fun _ r => r.1 = 0) (r.fst.eq (readsConst 0))
  have h₂ := hT.allEntries (R := fun x r => r.1 < n x ∧ r.2 < n x)
    ((r.fst.lt hn.weaken).both (r.snd.lt hn.weaken))
  have h₃ := hT.allEntries
    (R := fun x r => ∀ t ∈ T x, (r.1 = t.1 → r.2 = t.2) ∧ (r.2 = t.2 → r.1 = t.1))
    (hT.weaken.allEntries
      (R := fun (y : X × (ℕ × ℕ)) t => (y.2.1 = t.1 → y.2.2 = t.2) ∧ (y.2.2 = t.2 → y.2.1 = t.1))
      ((test_imp (r'.fst.eq t.fst) (r'.snd.eq t.snd)).both
        (test_imp (r'.snd.eq t.snd) (r'.fst.eq t.fst))))
  have h₄ := hT.allEntries (R := fun x r => r.1 + 1 = n x ∨ ∃ t ∈ T x, r.1 + 1 = t.1)
    ((succEqT r.fst hn.weaken).either
      (hT.weaken.someEntry (R := fun (y : X × (ℕ × ℕ)) t => y.2.1 + 1 = t.1)
        (succEqT r'.fst t.fst)))
  exact h₁.both (h₂.both (h₃.both h₄))

private theorem testPage {n : X → ℕ} {es T M : X → Rows} (hn : Reads n) (he : Reads es)
    (hT : Reads T) (hM : Reads M) : Test (fun x => PageOk (n x) (es x) (T x) (M x)) := by
  have a₂ := (readsId (X := (X × (ℕ × ℕ)) × (ℕ × ℕ))).fst.snd
  have b₂ := (readsId (X := (X × (ℕ × ℕ)) × (ℕ × ℕ))).snd
  have a₃ := (readsId (X := ((X × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ))).fst.fst.snd
  have b₃ := (readsId (X := ((X × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ))).fst.snd
  have c₃ := (readsId (X := ((X × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ))).snd
  have p₁ := hM.allEntries (R := fun x e => (∃ m ∈ T x, e.1 < m.1 ∧ m.1 < e.2) ∧
      ∃ r ∈ T x, ∃ t ∈ T x, r.1 = e.1 ∧ t.1 = e.2 ∧ Link (es x) r.2 t.2)
    ((hT.weaken.someEntry (R := fun (y : X × (ℕ × ℕ)) m => y.2.1 < m.1 ∧ m.1 < y.2.2)
      ((a₂.fst.lt b₂.fst).both (b₂.fst.lt a₂.snd))).both
      (hT.weaken.someEntry
        (R := fun (y : X × (ℕ × ℕ)) r =>
          ∃ t ∈ T y.1, r.1 = y.2.1 ∧ t.1 = y.2.2 ∧ Link (es y.1) r.2 t.2)
        (hT.weaken.weaken.someEntry
          (R := fun (z : (X × (ℕ × ℕ)) × (ℕ × ℕ)) t =>
            z.2.1 = z.1.2.1 ∧ t.1 = z.1.2.2 ∧ Link (es z.1.1) z.2.2 t.2)
          ((b₃.fst.eq a₃.fst).both ((c₃.fst.eq a₃.snd).both
            (he.weaken.weaken.weaken.link b₃.snd c₃.snd))))))
  have p₂ := hM.allEntries (R := fun x e => ∀ g ∈ M x, ¬(e.1 < g.1 ∧ g.1 < e.2 ∧ e.2 < g.2))
    (hM.weaken.allEntries
      (R := fun (y : X × (ℕ × ℕ)) g => ¬(y.2.1 < g.1 ∧ g.1 < y.2.2 ∧ y.2.2 < g.2))
      ((a₂.fst.lt b₂.fst).both ((b₂.fst.lt a₂.snd).both (a₂.snd.lt b₂.snd))).neg)
  have p₃ := hT.allEntries (R := fun x r => ∀ t ∈ T x,
      ((r.1, t.1) ∈ M x ∨ (r.1 = 0 ∧ t.1 + 1 = n x)) →
        ∃ m ∈ T x, r.1 < m.1 ∧ m.1 < t.1 ∧ (r.1 + 1 = m.1 ∨ (r.1, m.1) ∈ M x) ∧
          (m.1 + 1 = t.1 ∨ (m.1, t.1) ∈ M x))
    (hT.weaken.allEntries (R := fun (y : X × (ℕ × ℕ)) t =>
      ((y.2.1, t.1) ∈ M y.1 ∨ (y.2.1 = 0 ∧ t.1 + 1 = n y.1)) →
        ∃ m ∈ T y.1, y.2.1 < m.1 ∧ m.1 < t.1 ∧ (y.2.1 + 1 = m.1 ∨ (y.2.1, m.1) ∈ M y.1) ∧
          (m.1 + 1 = t.1 ∨ (m.1, t.1) ∈ M y.1))
      (test_imp ((memT hM.weaken.weaken a₂.fst b₂.fst).either
          ((a₂.fst.eq (readsConst 0)).both (succEqT b₂.fst hn.weaken.weaken)))
        (hT.weaken.weaken.someEntry (R := fun (z : (X × (ℕ × ℕ)) × (ℕ × ℕ)) m =>
            z.1.2.1 < m.1 ∧ m.1 < z.2.1 ∧
            (z.1.2.1 + 1 = m.1 ∨ (z.1.2.1, m.1) ∈ M z.1.1) ∧
              (m.1 + 1 = z.2.1 ∨ (m.1, z.2.1) ∈ M z.1.1))
          ((a₃.fst.lt c₃.fst).both ((c₃.fst.lt b₃.fst).both
            (((succEqT a₃.fst c₃.fst).either (memT hM.weaken.weaken.weaken a₃.fst c₃.fst)).both
              ((succEqT c₃.fst b₃.fst).either (memT hM.weaken.weaken.weaken c₃.fst b₃.fst))))))))
  exact p₁.both (p₂.both p₃)

private theorem testValid {n : X → ℕ} {es : X → Rows} {c : X → Cert} (hn : Reads n)
    (he : Reads es) (hc : Reads c) : Test (fun x => Valid (n x) (es x) (c x)) := by
  have hT := hc.fst
  have hU : Reads (fun x => leaves (c x) true) := hc.snd.fst
  have hL : Reads (fun x => leaves (c x) false) := hc.snd.snd
  have a₁ := (readsId (X := X × (ℕ × ℕ))).snd
  have a₂ := (readsId (X := (X × (ℕ × ℕ)) × (ℕ × ℕ))).fst.snd
  have b₂ := (readsId (X := (X × (ℕ × ℕ)) × (ℕ × ℕ))).snd
  have v₂ := hT.allEntries (R := fun x r => ∀ t ∈ (c x).1,
      (r.1 + 1 = t.1 ∨ (r.1 + 1 = n x ∧ t.1 = 0)) → Link (es x) r.2 t.2)
    (hT.weaken.allEntries (R := fun (y : X × (ℕ × ℕ)) t =>
      (y.2.1 + 1 = t.1 ∨ (y.2.1 + 1 = n y.1 ∧ t.1 = 0)) → Link (es y.1) y.2.2 t.2)
      (test_imp ((succEqT a₂.fst b₂.fst).either
          ((succEqT a₂.fst hn.weaken.weaken).both (b₂.fst.eq (readsConst 0))))
        (he.weaken.weaken.link a₂.snd b₂.snd)))
  have v₃ := hT.allEntries (R := fun x r => ∀ t ∈ (c x).1, r.1 < t.1 →
      Link (es x) r.2 t.2 → r.1 + 1 = t.1 ∨
        ((r.1, t.1) ∈ leaves (c x) false ∨ (r.1, t.1) ∈ leaves (c x) true))
    (hT.weaken.allEntries (R := fun (y : X × (ℕ × ℕ)) t => y.2.1 < t.1 → Link (es y.1) y.2.2 t.2 →
      y.2.1 + 1 = t.1 ∨
        ((y.2.1, t.1) ∈ leaves (c y.1) false ∨ (y.2.1, t.1) ∈ leaves (c y.1) true))
      (test_imp (a₂.fst.lt b₂.fst) (test_imp (he.weaken.weaken.link a₂.snd b₂.snd)
        ((succEqT a₂.fst b₂.fst).either ((memT hL.weaken.weaken a₂.fst b₂.fst).either
          (memT hU.weaken.weaken a₂.fst b₂.fst))))))
  have v₄ := hU.allEntries (R := fun x e => ¬(e.1, e.2) ∈ leaves (c x) false)
    (memT hL.weaken a₁.fst a₁.snd).neg
  exact (testNumbering hn hT).both (v₂.both (v₃.both (v₄.both
    ((testPage hn he hT hL).both (testPage hn he hT hU)))))

end Tests

private theorem testCheck :
    Test (fun p : HamiltonianCycleUndirectedInstance × Cert => Check p.1 p.2) := by
  have hn := (readsId (X := HamiltonianCycleUndirectedInstance × Cert)).fst.fst
  have he := (readsId (X := HamiltonianCycleUndirectedInstance × Cert)).fst.snd
  exact ((readsConst 2).lt hn).both ((testSimple hn he).both (testValid hn he readsId.snd))

/-! ### Soundness and completeness of the check -/

private theorem check_sound {i : HamiltonianCycleUndirectedInstance} {c : Cert}
    (h : Check i c) : WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hn, hw, hv⟩ := h
  obtain ⟨f, hf⟩ := Numbering.exists_perm hv.1
  obtain ⟨ht, hp, ha⟩ := (valid_iff (by omega) hf).mp hv
  have key := (maximal_hamiltonian_iff (G := Graph (n, es)) (by omega)).mpr ⟨f, _, ht, hp, ha⟩
  exact ⟨⟨⟨by omega, hw.1, hw.2⟩, key.1⟩, by omega, key.2⟩

/-! ### Certificates of polynomial size -/

open Classical in
/-- The rows of the positions `a, b < n` on page `s`. -/
private noncomputable def pageRows (n : ℕ) (P : Bool → ℕ → ℕ → Prop) (s : Bool) : Rows :=
  ((List.range n).flatMap fun a => (List.range n).map fun b => (a, b)).filter
    fun r => P s r.1 r.2

private theorem mem_pageRows {n : ℕ} {P : Bool → ℕ → ℕ → Prop} {s : Bool} {a b : ℕ} :
    (a, b) ∈ pageRows n P s ↔ a < n ∧ b < n ∧ P s a b := by
  simp [pageRows, List.mem_flatMap, and_assoc]

private theorem length_pageRows (n : ℕ) (P : Bool → ℕ → ℕ → Prop) (s : Bool) :
    (pageRows n P s).length ≤ n * n :=
  (List.length_filter_le _ _).trans (by simp [List.length_flatMap])

private theorem le_of_tour {n : ℕ} {es : Rows} {f : Equiv.Perm (Fin n)}
    (ht : Tour (Graph (n, es)) f) : n ≤ 2 * es.length := by
  have hsub : ∀ v : Fin n, v.val ∈ es.flatMap fun e => [e.1, e.2] := by
    intro v
    have hn : 0 < n := v.pos
    have h := ht (f.symm v) ⟨((f.symm v).val + 1) % n, Nat.mod_lt _ hn⟩ rfl
    rw [Equiv.apply_symm_apply] at h
    obtain ⟨-, h | h⟩ := h
    · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
    · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
  calc n = (Finset.range n).card := (Finset.card_range n).symm
    _ ≤ (es.flatMap fun e => [e.1, e.2]).toFinset.card := Finset.card_le_card fun a ha =>
        List.mem_toFinset.mpr (hsub ⟨a, Finset.mem_range.mp ha⟩)
    _ ≤ (es.flatMap fun e => [e.1, e.2]).length := List.toFinset_card_le _
    _ = 2 * es.length := by simp [List.length_flatMap, mul_comm]

private theorem check_complete {i : HamiltonianCycleUndirectedInstance} (hw : WellFormed i)
    (hf : HamiltonianCycleUndirectedFeasible i) :
    ∃ c : Cert, Check i c ∧
      (BitstringEncoding.bitEncode c).length ≤ 5 * (i.1 * i.1) * (6 * i.1 + 3) + 2 := by
  obtain ⟨n, es⟩ := i
  have h3 : 3 ≤ n := hf.1
  obtain ⟨f, P, ht, hp, ha⟩ := (maximal_hamiltonian_iff (G := Graph (n, es)) h3).mp ⟨hw.2, hf.2⟩
  let T : Rows := (List.finRange n).map fun i => (i.val, (f i).val)
  let c : Cert := (T, pageRows n P true, pageRows n P false)
  have hl : Lists c.1 f := fun r => by simp [c, T, eq_comm]
  have hP : ∀ s a b, (a, b) ∈ leaves c s ↔ P s a b := by
    intro s a b
    have : (a, b) ∈ pageRows n P s ↔ P s a b := mem_pageRows.trans ⟨fun h => h.2.2, fun h => by
      obtain ⟨-, ha, hb, -⟩ := hp.chord s a b h
      exact ⟨ha, hb, h⟩⟩
    cases s <;> exact this
  have hP' : (fun s i j => (i, j) ∈ leaves c s) = P :=
    funext fun s => funext fun a => funext fun b => propext (hP s a b)
  refine ⟨c, ⟨by omega, ⟨hw.1.2.1, hw.1.2.2⟩, (valid_iff (by omega) hl).mpr ⟨ht, ?_⟩⟩, ?_⟩
  · rw [hP']
    exact ⟨hp, ha⟩
  · have e₁ : ∀ r ∈ T, r.1 < n ∧ r.2 < n := by
      intro r hr
      obtain ⟨i, rfl⟩ := (hl r).mp hr
      exact ⟨i.isLt, (f i).isLt⟩
    have e₂ : ∀ s, ∀ r ∈ pageRows n P s, r.1 < n ∧ r.2 < n := by
      rintro s ⟨a, b⟩ hr
      exact ⟨(mem_pageRows.mp hr).1, (mem_pageRows.mp hr).2.1⟩
    have l₁ := GraphColoring.Verification.witness_length_le _ n e₁
    have l₂ := GraphColoring.Verification.witness_length_le _ n (e₂ true)
    have l₃ := GraphColoring.Verification.witness_length_le _ n (e₂ false)
    have k₁ : T.length = n := by simp [T]
    have m₁ : T.length * (6 * n + 3) ≤ n * n * (6 * n + 3) :=
      Nat.mul_le_mul_right _ (by rw [k₁]; nlinarith)
    have m₂ : (pageRows n P true).length * (6 * n + 3) ≤ n * n * (6 * n + 3) :=
      Nat.mul_le_mul_right _ (length_pageRows n P true)
    have m₃ : (pageRows n P false).length * (6 * n + 3) ≤ n * n * (6 * n + 3) :=
      Nat.mul_le_mul_right _ (length_pageRows n P false)
    change (BitstringEncoding.delimit (BitstringEncoding.bitEncode T) ++
      (BitstringEncoding.delimit (BitstringEncoding.bitEncode (pageRows n P true)) ++
        BitstringEncoding.bitEncode (pageRows n P false))).length ≤ _
    simp only [List.length_append, BitstringEncoding.length_delimit]
    linarith

/-! ### Membership in NP -/

open BitstringEncoding Computability ComplexityTheory in
open Cslib.Complexity.PolynomialEncoding.FrameLoop in
open Cslib.Complexity.PolynomialEncoding (decoded_snd_list_length_le) in
open DirectedTwoDisjointConnectingPaths (mem_NP_of_check) in
/-- **HAMILTONIAN CIRCUIT on maximal planar graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitMaximalPlanar_mem_NP :
    hamiltonianCircuitMaximalPlanarDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨F, hF, hd⟩ := testCheck
  have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hinst : PolyDecodable HamiltonianCycleUndirectedInstance :=
    polyDecodable_prod polyDecodable_nat rows
  have hcert : PolyDecodable Cert := polyDecodable_prod rows (polyDecodable_prod rows rows)
  refine mem_NP_of_check (P := fun i => WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
    (check := fun i c => decide (Check i c)) (R := fun x w => F (delimit x ++ w))
    (fun x => ?_) (fun {x w i c} hx hw => ?_) hinst hcert (fun hX hW => (polyPack hX hW).comp hF)
    (Polynomial.C 400 * (Polynomial.X + 1) ^ 3) (fun _ _ h => check_sound (of_decide_eq_true h)) ?_
  · cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x <;>
      simp [hamiltonianCircuitMaximalPlanarDec, hx]
  · have h := hd (delimit x ++ w) (i, c) (by
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
      simp [hx, hw])
    exact Bool.eq_iff_iff.mpr (h.trans decide_eq_true_iff.symm)
  · rintro x ⟨n, es⟩ hx ⟨hw, hf⟩
    obtain ⟨c, hc, hlen⟩ := check_complete hw hf
    obtain ⟨f, ht⟩ := (exists_tour hf.1).mp hf.2
    have h₁ := le_of_tour ht
    have h₂ := decoded_snd_list_length_le hx
    refine ⟨c, decide_eq_true hc, hlen.trans ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have hn : n ≤ 2 * (x.length + 1) := by omega
    have h₃ : n * n ≤ 2 * (x.length + 1) * (2 * (x.length + 1)) := Nat.mul_le_mul hn hn
    have h₄ : 6 * n + 3 ≤ 15 * (x.length + 1) := by omega
    calc 5 * (n * n) * (6 * n + 3) + 2
        ≤ 5 * (2 * (x.length + 1) * (2 * (x.length + 1))) * (15 * (x.length + 1)) + 2 := by
          gcongr
      _ ≤ 400 * (x.length + 1) ^ 3 := by nlinarith [pow_pos (Nat.succ_pos x.length) 3]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitMaximalPlanar
